import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.ZMod.Basic
import ShorAndStrongTriangle.SimdDualCheck
import ShorAndStrongTriangle.ActiveRUPCheck
import ShorAndStrongTriangle.CyclicTiling

/-!
# Divisor Graphs, Ordinary Partitions, and Kernel `CliqueRefute` (`ShorAndStrongTriangle`)

This module formalizes the divisor-graph reduction layer used for small-order complete
bayonet codes (`n ≤ 72`):

1. **Divisor Graphs & Cayley Adjacency (`DivisorGraphs`)**:
   - `properDivisors n`, bitmask encoding `maskHasDivisor n mask d`, `complementMask n mask`.
   - `adjMask n mask x y`: symmetric, shift-invariant Cayley adjacency on `Fin n` matching
     `divisor_reduction.py` / `graphs36.py`.
   - `IsClique`, `IsIndep`, `clique_inter_indep_le_one` (`|C ∩ I| ≤ 1`), and
     `clique_indep_zmodTiling` (`|C| * |I| = n → ZModTiling n C I` and all translates).
2. **Realization Predicate & Complement/Transpose Duality (`RealizationAndDuality`)**:
   - `pairConflict n mask a b`: exact pair-exclusion predicate matching `numeric_cert.py`.
   - `RealizesDivisorGraph n mask p q T`: exact rectangle-hitting + pair-exclusion contract.
   - `RealizesDivisorGraph.validTableFor` and direct bridges to `SimdDualCheck` and
     `ActiveRUPCheck`.
   - `RealizesDivisorGraph.transpose_complement` and `shortCells_image_swap`.
3. **Ordinary Partition Triangle Bound (`OrdinaryPartitions`)**:
   - `checkOrdinaryPartition n mask p q U V` and `ordinary_partition_triangle_bound`:
     any `(U, V)` with `U` a `p`-clique, `V` a `q`-indep, and `U + V = {0..n-1}` in `ℕ`
     (no wrap) forces `(shortCells k T).card ≤ min k n ≤ k` for every realizing `T`.
4. **Kernel-Fast `CliqueRefute` Branch-and-Bound Verifier (`CliqueRefuteVerifier`)**:
   - Inductive `CliqueRefute` (`colorBound` + `branch`) with pure structural recursion
     `checkCliqueRefute` and soundness `checkCliqueRefute_sound`, plus `0`-translated
     clique/indep/pair-clique refutation wrappers.
5. **Multiplier-Closure & Admissible-Lead Pruning (`MultiplierPruning`)**:
   - `checkTailMultiplierClosure`, `checkMultiplierPruned`, and `admissibleLeadMask`.
-/

set_option autoImplicit false

namespace ShorAndStrongTriangle

section DivisorGraphs

/-- Proper positive divisors of `n` in increasing order: `{d < n | 0 < d ∧ d ∣ n}`. -/
def properDivisors (n : ℕ) : List ℕ :=
  (List.range n).filter (fun d => 0 < d && n % d == 0)

/-- Bitmask with all proper-divisor bits set for order `n`. -/
def allClassesMask (n : ℕ) : ℕ :=
  (1 <<< (properDivisors n).length) - 1

/-- Complement divisor-class bitmask for order `n`. -/
def complementMask (n mask : ℕ) : ℕ :=
  allClassesMask n ^^^ mask

/-- Index of `d` inside `properDivisors n`, if present. -/
def divisorIndex? (n d : ℕ) : Option ℕ :=
  let rec go (i : ℕ) : List ℕ → Option ℕ
    | [] => none
    | x :: xs => if x == d then some i else go (i + 1) xs
  go 0 (properDivisors n)

/-- Whether divisor `d` is enabled in `mask` for order `n`. -/
def maskHasDivisor (n mask d : ℕ) : Bool :=
  match divisorIndex? n d with
  | some i => mask.testBit i
  | none => false

/-- Canonical residue of `(x - y) mod n` in `{0, ..., n - 1}`. -/
def modDiff (n x y : ℕ) : ℕ :=
  (x % n + n - y % n) % n

/-- Cayley adjacency predicate for divisor graph `(n, mask)` matching `divisor_reduction.py`. -/
def adjMask (n mask x y : ℕ) : Bool :=
  if n == 0 then false
  else
    let r := modDiff n x y
    r != 0 && maskHasDivisor n mask (Nat.gcd r n)

theorem mem_properDivisors_iff {n d : ℕ} :
    d ∈ properDivisors n ↔ d < n ∧ 0 < d ∧ d ∣ n := by
  simp only [properDivisors, List.mem_filter, List.mem_range, Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq, Nat.dvd_iff_mod_eq_zero]

private theorem divisorIndex?_go_spec (d : ℕ) (xs : List ℕ) (base : ℕ) :
    (∀ i, divisorIndex?.go d base xs = some i →
      base ≤ i ∧ i - base < xs.length ∧ xs[i - base]? = some d) ∧
    (divisorIndex?.go d base xs = none → d ∉ xs) := by
  induction xs generalizing base with
  | nil =>
    simp [divisorIndex?.go]
  | cons x xs ih =>
    simp only [divisorIndex?.go]
    by_cases hx : (x == d) = true
    · have hxd : x = d := by simpa using hx
      subst hxd
      rw [if_pos hx]
      constructor
      · intro i hi
        cases hi
        refine ⟨le_refl _, by simp, by simp⟩
      · intro hnone
        cases hnone
    · have hne : x ≠ d := fun h => by simp [h] at hx
      rw [if_neg hx]
      have ⟨h1, h2⟩ := ih (base + 1)
      constructor
      · intro i hi
        obtain ⟨hge, hlt, hget⟩ := h1 i hi
        have hsub : i - base = (i - (base + 1)) + 1 := by omega
        refine ⟨by omega, by simp; omega, ?_⟩
        rw [hsub]
        simpa using hget
      · intro hnone hmem
        rcases List.mem_cons.mp hmem with rfl | hmem'
        · exact hne rfl
        · exact h2 hnone hmem'

theorem divisorIndex?_some_lt {n d i : ℕ} (h : divisorIndex? n d = some i) :
    i < (properDivisors n).length ∧ (properDivisors n)[i]? = some d := by
  have ⟨_, hlt, hget⟩ := (divisorIndex?_go_spec d (properDivisors n) 0).1 i h
  simpa using ⟨hlt, hget⟩

theorem divisorIndex?_none_not_mem {n d : ℕ} (h : divisorIndex? n d = none) :
    d ∉ properDivisors n :=
  (divisorIndex?_go_spec d (properDivisors n) 0).2 h

theorem divisorIndex?_isSome_of_mem {n d : ℕ} (hd : d ∈ properDivisors n) :
    ∃ i, divisorIndex? n d = some i ∧ i < (properDivisors n).length := by
  cases h : divisorIndex? n d with
  | none => exact absurd hd (divisorIndex?_none_not_mem h)
  | some i => exact ⟨i, rfl, (divisorIndex?_some_lt h).1⟩

theorem maskHasDivisor_complement {n mask d : ℕ} (hd : d ∈ properDivisors n) :
    maskHasDivisor n (complementMask n mask) d = !(maskHasDivisor n mask d) := by
  obtain ⟨i, hi, hilt⟩ := divisorIndex?_isSome_of_mem hd
  simp only [maskHasDivisor, hi, complementMask, allClassesMask]
  rw [Nat.testBit_xor, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]
  simp [hilt]

theorem modDiff_lt {n x y : ℕ} (hn : 0 < n) : modDiff n x y < n :=
  Nat.mod_lt _ hn

theorem modDiff_self (n x : ℕ) : modDiff n x x = 0 := by
  by_cases hn : n = 0
  · subst hn; simp [modDiff]
  · unfold modDiff
    have hlt : x % n < n := Nat.mod_lt _ (Nat.pos_of_ne_zero hn)
    have heq : x % n + n - x % n = n := by omega
    rw [heq, Nat.mod_self]

theorem modDiff_mod (n x y : ℕ) : modDiff n (x % n) (y % n) = modDiff n x y := by
  simp [modDiff]

theorem modDiff_eq_zero_iff {n x y : ℕ} (hn : 0 < n) :
    modDiff n x y = 0 ↔ x % n = y % n := by
  have hx : x % n < n := Nat.mod_lt _ hn
  have hy : y % n < n := Nat.mod_lt _ hn
  unfold modDiff
  by_cases hle : y % n ≤ x % n
  · have hsub : x % n + n - y % n = (x % n - y % n) + n := by omega
    rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega
  · have hlt : x % n + n - y % n < n := by omega
    rw [Nat.mod_eq_of_lt hlt]
    omega

theorem modDiff_add_modDiff {n x y : ℕ} (hn : 0 < n) (hne : x % n ≠ y % n) :
    modDiff n x y + modDiff n y x = n := by
  have hx : x % n < n := Nat.mod_lt _ hn
  have hy : y % n < n := Nat.mod_lt _ hn
  unfold modDiff
  by_cases hlt : x % n < y % n
  · have h1 : x % n + n - y % n < n := by omega
    have h2 : y % n + n - x % n = (y % n - x % n) + n := by omega
    have h2' : y % n - x % n < n := by omega
    rw [Nat.mod_eq_of_lt h1, h2, Nat.add_mod_right, Nat.mod_eq_of_lt h2']
    omega
  · have hgt : y % n < x % n := by omega
    have h1 : x % n + n - y % n = (x % n - y % n) + n := by omega
    have h1' : x % n - y % n < n := by omega
    have h2 : y % n + n - x % n < n := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt h1', Nat.mod_eq_of_lt h2]
    omega

theorem modDiff_add_right {n x y s : ℕ} (hn : 0 < n) :
    modDiff n (x + s) (y + s) = modDiff n x y := by
  have hx : x % n < n := Nat.mod_lt _ hn
  have hy : y % n < n := Nat.mod_lt _ hn
  have hs : s % n < n := Nat.mod_lt _ hn
  unfold modDiff
  rw [Nat.add_mod x s n, Nat.add_mod y s n]
  have hz1 : (x % n + s % n) % n =
      if x % n + s % n < n then x % n + s % n else x % n + s % n - n := by
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · have hlt : x % n + s % n - n < n := by omega
      have heq : x % n + s % n = (x % n + s % n - n) + n := by omega
      conv_lhs => rw [heq]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
  have hz2 : (y % n + s % n) % n =
      if y % n + s % n < n then y % n + s % n else y % n + s % n - n := by
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · have hlt : y % n + s % n - n < n := by omega
      have heq : y % n + s % n = (y % n + s % n - n) + n := by omega
      conv_lhs => rw [heq]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
  rw [hz1, hz2]
  split_ifs with h1 h2 h2
  · have hsum : (x % n + s % n) + n - (y % n + s % n) = x % n + n - y % n := by omega
    rw [hsum]
  · have hsum : (x % n + s % n) + n - (y % n + s % n - n) = (x % n + n - y % n) + n := by omega
    rw [hsum, Nat.add_mod_right]
  · by_cases hle : y % n ≤ x % n
    · have hsum : (x % n + s % n - n) + n - (y % n + s % n) = x % n - y % n := by omega
      have hsum2 : x % n + n - y % n = (x % n - y % n) + n := by omega
      rw [hsum, hsum2, Nat.add_mod_right]
    · omega
  · have hsum : (x % n + s % n - n) + n - (y % n + s % n - n) = x % n + n - y % n := by omega
    rw [hsum]

theorem gcd_modDiff_mem_properDivisors {n x y : ℕ} (hn : 0 < n) (hne : x % n ≠ y % n) :
    Nat.gcd (modDiff n x y) n ∈ properDivisors n := by
  rw [mem_properDivisors_iff]
  have hr_pos : 0 < modDiff n x y :=
    Nat.pos_of_ne_zero (mt (modDiff_eq_zero_iff hn).mp hne)
  have hr_lt : modDiff n x y < n := modDiff_lt hn
  have hd_pos : 0 < Nat.gcd (modDiff n x y) n :=
    Nat.gcd_pos_of_pos_right _ hn
  have hd_le : Nat.gcd (modDiff n x y) n ≤ modDiff n x y :=
    Nat.le_of_dvd hr_pos (Nat.gcd_dvd_left _ _)
  exact ⟨lt_of_le_of_lt hd_le hr_lt, hd_pos, Nat.gcd_dvd_right _ _⟩

theorem gcd_sub_right_self {r n : ℕ} (hr : r ≤ n) :
    Nat.gcd (n - r) n = Nat.gcd r n := by
  apply Nat.dvd_antisymm
  · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _)
    have h1 : Nat.gcd (n - r) n ∣ n - r := Nat.gcd_dvd_left _ _
    have h2 : Nat.gcd (n - r) n ∣ n := Nat.gcd_dvd_right _ _
    have hsub : n - (n - r) = r := Nat.sub_sub_self hr
    conv_rhs => rw [← hsub]
    exact Nat.dvd_sub h2 h1
  · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _)
    exact Nat.dvd_sub (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)

theorem adjMask_irrefl (n mask x : ℕ) : adjMask n mask x x = false := by
  unfold adjMask
  split_ifs <;> simp [modDiff_self]

theorem adjMask_mod (n mask x y : ℕ) : adjMask n mask (x % n) (y % n) = adjMask n mask x y := by
  unfold adjMask
  split_ifs with h
  · rfl
  · simp [modDiff_mod]

theorem adjMask_symm (n mask x y : ℕ) : adjMask n mask x y = adjMask n mask y x := by
  unfold adjMask
  split_ifs with hn0
  · rfl
  · have hn : 0 < n := Nat.pos_of_ne_zero (by simpa using hn0)
    by_cases hxy : x % n = y % n
    · have h1 : modDiff n x y = 0 := (modDiff_eq_zero_iff hn).mpr hxy
      have h2 : modDiff n y x = 0 := (modDiff_eq_zero_iff hn).mpr hxy.symm
      simp [h1, h2]
    · have h1 : (modDiff n x y != 0) = true :=
        bne_iff_ne.mpr (mt (modDiff_eq_zero_iff hn).mp hxy)
      have h2 : (modDiff n y x != 0) = true :=
        bne_iff_ne.mpr (mt (modDiff_eq_zero_iff hn).mp (Ne.symm hxy))
      have hsum : modDiff n x y + modDiff n y x = n := modDiff_add_modDiff hn hxy
      have hyx_eq : modDiff n y x = n - modDiff n x y := by omega
      have hgcd : Nat.gcd (modDiff n y x) n = Nat.gcd (modDiff n x y) n := by
        rw [hyx_eq]
        exact gcd_sub_right_self (le_of_lt (modDiff_lt hn))
      simp [h1, h2, hgcd]

theorem adjMask_add (n mask x y s : ℕ) :
    adjMask n mask (x + s) (y + s) = adjMask n mask x y := by
  unfold adjMask
  split_ifs with hn0
  · rfl
  · have hn : 0 < n := Nat.pos_of_ne_zero (by simpa using hn0)
    simp [modDiff_add_right hn]

theorem adjMask_complement {n mask x y : ℕ} (hn : 0 < n) (hne : x % n ≠ y % n) :
    adjMask n (complementMask n mask) x y = !(adjMask n mask x y) := by
  have hn0 : (n == 0) = false := by simp [Nat.ne_of_gt hn]
  have hr0 : (modDiff n x y != 0) = true :=
    bne_iff_ne.mpr (mt (modDiff_eq_zero_iff hn).mp hne)
  have hd : Nat.gcd (modDiff n x y) n ∈ properDivisors n :=
    gcd_modDiff_mem_properDivisors hn hne
  simp [adjMask, hn0, hr0, maskHasDivisor_complement hd]

theorem adjMask_lt_pos {n mask x y : ℕ} (h : adjMask n mask x y = true) : 0 < n := by
  by_cases hn : n = 0
  · subst hn; simp [adjMask] at h
  · exact Nat.pos_of_ne_zero hn

/-- `S ⊆ {0..n-1}` is a clique in divisor graph `(n, mask)`. -/
def IsClique (n mask : ℕ) (S : Finset ℕ) : Prop :=
  (∀ x ∈ S, x < n) ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → adjMask n mask x y = true

/-- `S ⊆ {0..n-1}` is an independent set in divisor graph `(n, mask)`. -/
def IsIndep (n mask : ℕ) (S : Finset ℕ) : Prop :=
  (∀ x ∈ S, x < n) ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → adjMask n mask x y = false

theorem isIndep_iff_isClique_complement {n mask : ℕ} {S : Finset ℕ} :
    IsIndep n mask S ↔ IsClique n (complementMask n mask) S := by
  constructor <;> rintro ⟨hbnd, hadj⟩ <;> refine ⟨hbnd, fun x hx y hy hne => ?_⟩
  · have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le x) (hbnd x hx)
    have hmod : x % n ≠ y % n := by
      rw [Nat.mod_eq_of_lt (hbnd x hx), Nat.mod_eq_of_lt (hbnd y hy)]
      exact hne
    rw [adjMask_complement hn hmod, hadj x hx y hy hne]
    rfl
  · have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le x) (hbnd x hx)
    have hmod : x % n ≠ y % n := by
      rw [Nat.mod_eq_of_lt (hbnd x hx), Nat.mod_eq_of_lt (hbnd y hy)]
      exact hne
    have hcomp := hadj x hx y hy hne
    rw [adjMask_complement hn hmod] at hcomp
    cases hval : adjMask n mask x y <;> simp_all

theorem isIndep_complement_iff_isClique {n mask : ℕ} {S : Finset ℕ} :
    IsIndep n (complementMask n mask) S ↔ IsClique n mask S := by
  constructor <;> rintro ⟨hbnd, hadj⟩ <;> refine ⟨hbnd, fun x hx y hy hne => ?_⟩
  · have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le x) (hbnd x hx)
    have hmod : x % n ≠ y % n := by
      rw [Nat.mod_eq_of_lt (hbnd x hx), Nat.mod_eq_of_lt (hbnd y hy)]
      exact hne
    have hcomp := hadj x hx y hy hne
    rw [adjMask_complement hn hmod] at hcomp
    cases hval : adjMask n mask x y <;> simp_all
  · have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le x) (hbnd x hx)
    have hmod : x % n ≠ y % n := by
      rw [Nat.mod_eq_of_lt (hbnd x hx), Nat.mod_eq_of_lt (hbnd y hy)]
      exact hne
    rw [adjMask_complement hn hmod, hadj x hx y hy hne]
    rfl

theorem IsClique.translate_mod {n mask : ℕ} {C : Finset ℕ} (hC : IsClique n mask C) (s : ℕ) :
    IsClique n mask (C.image (fun x => (x + s) % n)) ∧
      (C.image (fun x => (x + s) % n)).card = C.card := by
  have hn : ∀ x ∈ C, 0 < n := fun x hx => Nat.lt_of_le_of_lt (Nat.zero_le x) (hC.1 x hx)
  have hinj : Set.InjOn (fun x => (x + s) % n) C := by
    intro x hx y hy heq
    have hxlt := hC.1 x hx
    have hylt := hC.1 y hy
    have hn0 : 0 < n := hn x hx
    have hmod : modDiff n (x + s) (y + s) = 0 :=
      (modDiff_eq_zero_iff hn0).mpr (by simpa [Nat.mod_mod] using heq)
    rw [modDiff_add_right hn0, modDiff_eq_zero_iff hn0,
      Nat.mod_eq_of_lt hxlt, Nat.mod_eq_of_lt hylt] at hmod
    exact hmod
  refine ⟨⟨?_, ?_⟩, Finset.card_image_of_injOn hinj⟩
  · intro z hz
    rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩
    exact Nat.mod_lt _ (hn x hx)
  · intro x' hx' y' hy' hne
    rcases Finset.mem_image.mp hx' with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.mp hy' with ⟨y, hy, rfl⟩
    have hxy : x ≠ y := fun h => hne (by rw [h])
    rw [adjMask_mod, adjMask_add]
    exact hC.2 x hx y hy hxy

theorem IsIndep.translate_mod {n mask : ℕ} {I : Finset ℕ} (hI : IsIndep n mask I) (s : ℕ) :
    IsIndep n mask (I.image (fun x => (x + s) % n)) ∧
      (I.image (fun x => (x + s) % n)).card = I.card := by
  rw [isIndep_iff_isClique_complement] at hI ⊢
  exact hI.translate_mod s

/-- Fundamental clique–independent set intersection bound: any clique and independent set
    in `(n, mask)` intersect in at most `1` vertex. -/
theorem clique_inter_indep_le_one {n mask : ℕ} {C I : Finset ℕ}
    (hC : IsClique n mask C) (hI : IsIndep n mask I) :
    (C ∩ I).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun x hx y hy => ?_
  rw [Finset.mem_inter] at hx hy
  by_contra hne
  have h1 := hC.2 x hx.1 y hy.1 hne
  have h2 := hI.2 x hx.2 y hy.2 hne
  rw [h1] at h2
  cases h2

/-- If `C` is a clique and `I` is an independent set with `C.card * I.card = n`,
    then their reductions in `ZMod n` form a cyclic tiling `ZModTiling n C_zmod I_zmod`,
    and every shift of `C_zmod` also tiles `ZMod n` with `I_zmod`. -/
theorem clique_indep_zmodTiling {n mask : ℕ} [NeZero n] {C I : Finset ℕ}
    (hC : IsClique n mask C) (hI : IsIndep n mask I) (hcard : C.card * I.card = n) :
    let Cz : Finset (ZMod n) := C.image (Nat.cast : ℕ → ZMod n)
    let Iz : Finset (ZMod n) := I.image (Nat.cast : ℕ → ZMod n)
    ZModTiling n Cz Iz ∧ ∀ s : ZMod n, ZModTiling n (Cz.image (· + s)) Iz := by
  intro Cz Iz
  have hinjC : Set.InjOn (Nat.cast : ℕ → ZMod n) C := by
    intro x hx y hy heq
    have hval := congrArg ZMod.val heq
    rw [ZMod.val_natCast, ZMod.val_natCast,
      Nat.mod_eq_of_lt (hC.1 x hx), Nat.mod_eq_of_lt (hC.1 y hy)] at hval
    exact hval
  have hinjI : Set.InjOn (Nat.cast : ℕ → ZMod n) I := by
    intro x hx y hy heq
    have hval := congrArg ZMod.val heq
    rw [ZMod.val_natCast, ZMod.val_natCast,
      Nat.mod_eq_of_lt (hI.1 x hx), Nat.mod_eq_of_lt (hI.1 y hy)] at hval
    exact hval
  have hcard_eq : Cz.card * Iz.card = n := by
    rw [Finset.card_image_of_injOn hinjC, Finset.card_image_of_injOn hinjI, hcard]
  have htiling : ZModTiling n Cz Iz := by
    rw [zmodTiling_iff_card_and_inj]
    refine ⟨hcard_eq, fun u₁ hu₁ u₂ hu₂ v₁ hv₁ v₂ hv₂ heq => ?_⟩
    rcases Finset.mem_image.mp hu₁ with ⟨a₁, ha₁, rfl⟩
    rcases Finset.mem_image.mp hu₂ with ⟨a₂, ha₂, rfl⟩
    rcases Finset.mem_image.mp hv₁ with ⟨b₁, hb₁, rfl⟩
    rcases Finset.mem_image.mp hv₂ with ⟨b₂, hb₂, rfl⟩
    have hdiff_z : ((a₁ : ZMod n) - (a₂ : ZMod n)) = ((b₂ : ZMod n) - (b₁ : ZMod n)) := by
      linear_combination heq
    have ha₁_lt := hC.1 a₁ ha₁
    have ha₂_lt := hC.1 a₂ ha₂
    have hb₁_lt := hI.1 b₁ hb₁
    have hb₂_lt := hI.1 b₂ hb₂
    have hn : 0 < n := NeZero.pos n
    have hmod_eq : modDiff n a₁ a₂ = modDiff n b₂ b₁ := by
      have ha_val : ((a₁ : ZMod n) - (a₂ : ZMod n)).val = modDiff n a₁ a₂ := by
        have hcast : ((a₁ : ZMod n) - (a₂ : ZMod n)) = ((a₁ + n - a₂ : ℕ) : ZMod n) := by
          have : a₂ ≤ a₁ + n := by omega
          rw [Nat.cast_sub this, Nat.cast_add, ZMod.natCast_self, add_zero]
        rw [hcast, ZMod.val_natCast, modDiff,
          Nat.mod_eq_of_lt ha₁_lt, Nat.mod_eq_of_lt ha₂_lt]
      have hb_val : ((b₂ : ZMod n) - (b₁ : ZMod n)).val = modDiff n b₂ b₁ := by
        have hcast : ((b₂ : ZMod n) - (b₁ : ZMod n)) = ((b₂ + n - b₁ : ℕ) : ZMod n) := by
          have : b₁ ≤ b₂ + n := by omega
          rw [Nat.cast_sub this, Nat.cast_add, ZMod.natCast_self, add_zero]
        rw [hcast, ZMod.val_natCast, modDiff,
          Nat.mod_eq_of_lt hb₂_lt, Nat.mod_eq_of_lt hb₁_lt]
      rw [← ha_val, ← hb_val, hdiff_z]
    by_cases ha : a₁ = a₂
    · subst ha
      have h0 : modDiff n b₂ b₁ = 0 := by rw [← hmod_eq, modDiff_self]
      rw [modDiff_eq_zero_iff hn, Nat.mod_eq_of_lt hb₂_lt, Nat.mod_eq_of_lt hb₁_lt] at h0
      rw [h0]
      exact ⟨rfl, rfl⟩
    · exfalso
      have hne_a_mod : a₁ % n ≠ a₂ % n := by
        rw [Nat.mod_eq_of_lt ha₁_lt, Nat.mod_eq_of_lt ha₂_lt]
        exact ha
      have hr0 : modDiff n a₁ a₂ ≠ 0 := mt (modDiff_eq_zero_iff hn).mp hne_a_mod
      have hb0 : modDiff n b₂ b₁ ≠ 0 := hmod_eq ▸ hr0
      have hb_ne : b₂ ≠ b₁ := by
        intro heqb
        rw [heqb, modDiff_self] at hb0
        exact hb0 rfl
      have hclique := hC.2 a₁ ha₁ a₂ ha₂ ha
      have hindep := hI.2 b₂ hb₂ b₁ hb₁ hb_ne
      have hadj_eq : adjMask n mask a₁ a₂ = adjMask n mask b₂ b₁ := by
        simp [adjMask, Nat.ne_of_gt hn, hmod_eq]
      rw [← hadj_eq, hclique] at hindep
      cases hindep
  exact ⟨htiling, fun s => htiling.translate_left s⟩

/-- Every translate `(C + s) mod n` intersects `I` in exactly `1` vertex when `C.card * I.card = n`. -/
theorem clique_indep_translate_inter_card_one {n mask : ℕ} [NeZero n] {C I : Finset ℕ}
    (hC : IsClique n mask C) (hI : IsIndep n mask I) (hcard : C.card * I.card = n) (s : ℕ) :
    (C.image (fun x => (x + s) % n) ∩ I).card = 1 := by
  have hn : 0 < n := NeZero.pos n
  have hinj : Set.InjOn (fun p : ℕ × ℕ => modDiff n p.2 p.1) (C ×ˢ I : Finset (ℕ × ℕ)) := by
    rintro ⟨x₁, y₁⟩ h1 ⟨x₂, y₂⟩ h2 heq
    rw [Finset.mem_coe, Finset.mem_product] at h1 h2
    have hx₁ := hC.1 x₁ h1.1
    have hx₂ := hC.1 x₂ h2.1
    have hy₁ := hI.1 y₁ h1.2
    have hy₂ := hI.1 y₂ h2.2
    have hz : ((y₁ : ZMod n) - (x₁ : ZMod n)) = ((y₂ : ZMod n) - (x₂ : ZMod n)) := by
      have hv : ∀ a b, a < n → b < n →
          (((a : ZMod n) - (b : ZMod n)).val = modDiff n a b) := by
        intro a b ha hb
        have hcast : ((a : ZMod n) - (b : ZMod n)) = ((a + n - b : ℕ) : ZMod n) := by
          have : b ≤ a + n := by omega
          rw [Nat.cast_sub this, Nat.cast_add, ZMod.natCast_self, add_zero]
        rw [hcast, ZMod.val_natCast, modDiff, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
      apply ZMod.val_injective n
      rw [hv y₁ x₁ hy₁ hx₁, hv y₂ x₂ hy₂ hx₂]
      exact heq
    have hdiff_z : ((y₁ : ZMod n) - (y₂ : ZMod n)) = ((x₁ : ZMod n) - (x₂ : ZMod n)) := by
      linear_combination hz
    have hmod_xy : modDiff n y₁ y₂ = modDiff n x₁ x₂ := by
      have hv : ∀ a b, a < n → b < n →
          (((a : ZMod n) - (b : ZMod n)).val = modDiff n a b) := by
        intro a b ha hb
        have hcast : ((a : ZMod n) - (b : ZMod n)) = ((a + n - b : ℕ) : ZMod n) := by
          have : b ≤ a + n := by omega
          rw [Nat.cast_sub this, Nat.cast_add, ZMod.natCast_self, add_zero]
        rw [hcast, ZMod.val_natCast, modDiff, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
      rw [← hv y₁ y₂ hy₁ hy₂, ← hv x₁ x₂ hx₁ hx₂, hdiff_z]
    by_cases hx : x₁ = x₂
    · subst hx
      have h0 : modDiff n y₁ y₂ = 0 := by rw [hmod_xy, modDiff_self]
      rw [modDiff_eq_zero_iff hn, Nat.mod_eq_of_lt hy₁, Nat.mod_eq_of_lt hy₂] at h0
      exact Prod.ext rfl h0
    · exfalso
      have hx_mod : x₁ % n ≠ x₂ % n := by
        rw [Nat.mod_eq_of_lt hx₁, Nat.mod_eq_of_lt hx₂]; exact hx
      have hr0 : modDiff n x₁ x₂ ≠ 0 := mt (modDiff_eq_zero_iff hn).mp hx_mod
      have hy0 : modDiff n y₁ y₂ ≠ 0 := hmod_xy.symm ▸ hr0
      have hy_ne : y₁ ≠ y₂ := by intro heqy; rw [heqy, modDiff_self] at hy0; exact hy0 rfl
      have hc := hC.2 x₁ h1.1 x₂ h2.1 hx
      have hi := hI.2 y₁ h1.2 y₂ h2.2 hy_ne
      have hadj : adjMask n mask y₁ y₂ = adjMask n mask x₁ x₂ := by
        simp [adjMask, Nat.ne_of_gt hn, hmod_xy]
      rw [hadj, hc] at hi
      cases hi
  have himg : (C ×ˢ I).image (fun p : ℕ × ℕ => modDiff n p.2 p.1) = Finset.range n := by
    apply Finset.eq_of_subset_of_card_le
    · intro r hr
      rcases Finset.mem_image.mp hr with ⟨⟨x, y⟩, _, rfl⟩
      exact Finset.mem_range.mpr (modDiff_lt hn)
    · rw [Finset.card_image_of_injOn hinj, Finset.card_product, hcard, Finset.card_range]
  have hs_mem : s % n ∈ (C ×ˢ I).image (fun p : ℕ × ℕ => modDiff n p.2 p.1) := by
    rw [himg]
    exact Finset.mem_range.mpr (Nat.mod_lt s hn)
  rcases Finset.mem_image.mp hs_mem with ⟨⟨x, y⟩, hxy, hmod⟩
  rw [Finset.mem_product] at hxy
  have hx_lt := hC.1 x hxy.1
  have hy_lt := hI.1 y hxy.2
  have hxs_eq : (x + s) % n = y := by
    have hz : ((y : ZMod n) - (x : ZMod n)) = (s : ZMod n) := by
      apply ZMod.val_injective n
      have hcast : ((y : ZMod n) - (x : ZMod n)) = ((y + n - x : ℕ) : ZMod n) := by
        have : x ≤ y + n := by omega
        rw [Nat.cast_sub this, Nat.cast_add, ZMod.natCast_self, add_zero]
      rw [hcast, ZMod.val_natCast, ZMod.val_natCast]
      simpa [modDiff, Nat.mod_eq_of_lt hy_lt, Nat.mod_eq_of_lt hx_lt] using hmod
    have hz' : ((x + s : ℕ) : ZMod n) = (y : ZMod n) := by
      rw [Nat.cast_add, ← hz]
      ring
    have hval := congrArg ZMod.val hz'
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hy_lt] at hval
    exact hval
  have hne : (C.image (fun x => (x + s) % n) ∩ I).Nonempty :=
    ⟨y, Finset.mem_inter.mpr ⟨hxs_eq ▸ Finset.mem_image_of_mem _ hxy.1, hxy.2⟩⟩
  have hle := clique_inter_indep_le_one (hC.translate_mod s).1 hI
  have hge := Finset.card_pos.mpr hne
  omega

end DivisorGraphs

section RealizationAndDuality

/-- Exact pair-exclusion predicate matching `numeric_cert.py` (`(l == m or adj[l][m]) and not adj[r][t]`). -/
def pairConflict (n mask : ℕ) (a b : ℕ × ℕ) : Bool :=
  (a.1 == b.1 || adjMask n mask a.1 b.1) && !(adjMask n mask a.2 b.2)

theorem pairConflict_symm (n mask : ℕ) (a b : ℕ × ℕ) :
    pairConflict n mask a b = pairConflict n mask b a := by
  have h1eq : (a.1 == b.1) = (b.1 == a.1) := by simp [eq_comm]
  simp only [pairConflict, h1eq, adjMask_symm n mask a.1 b.1, adjMask_symm n mask a.2 b.2]

theorem pairConflict_swap_complement {n mask : ℕ} {a b : ℕ × ℕ}
    (ha1 : a.1 < n) (ha2 : a.2 < n) (hb1 : b.1 < n) (hb2 : b.2 < n) (hne : a ≠ b) :
    pairConflict n (complementMask n mask) a.swap b.swap = pairConflict n mask a b := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) ha1
  simp only [pairConflict, Prod.fst_swap, Prod.snd_swap]
  by_cases h1 : a.1 = b.1
  · have h2 : a.2 ≠ b.2 := fun h => hne (Prod.ext h1 h)
    have h2m : a.2 % n ≠ b.2 % n := by
      rw [Nat.mod_eq_of_lt ha2, Nat.mod_eq_of_lt hb2]; exact h2
    simp [h1, beq_false_of_ne h2, adjMask_irrefl, adjMask_complement hn h2m]
  · have h1m : a.1 % n ≠ b.1 % n := by
      rw [Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt hb1]; exact h1
    by_cases h2 : a.2 = b.2
    · simp [beq_false_of_ne h1, h2, adjMask_irrefl, adjMask_complement hn h1m]
    · have h2m : a.2 % n ≠ b.2 % n := by
        rw [Nat.mod_eq_of_lt ha2, Nat.mod_eq_of_lt hb2]; exact h2
      simp [beq_false_of_ne h1, beq_false_of_ne h2,
        adjMask_complement hn h1m, adjMask_complement hn h2m, Bool.and_comm]

/-- A table `T ⊆ {0..n-1} × {0..n-1}` of cardinality `n` realizes divisor graph `(n, mask, p, q)`
    (`p * q = n`) if every `p`-clique × `q`-independent-set rectangle intersects `T` in `1` cell
    and no two distinct cells of `T` violate the pair-exclusion rule `pairConflict n mask`. -/
structure RealizesDivisorGraph (n mask p q : ℕ) (T : Finset (ℕ × ℕ)) : Prop where
  prod_eq : p * q = n
  in_bounds : ∀ cell ∈ T, cell.1 < n ∧ cell.2 < n
  card_eq : T.card = n
  rect_hit_one : ∀ C : Finset ℕ, IsClique n mask C → C.card = p →
    ∀ I : Finset ℕ, IsIndep n mask I → I.card = q →
    (T.filter (fun cell => cell.1 ∈ C ∧ cell.2 ∈ I)).card = 1
  no_conflict : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → pairConflict n mask a b = false

/-- Check that every unordered pair of distinct elements in a list satisfies `pred`. -/
def checkAllPairs (pred : ℕ → ℕ → Bool) : List ℕ → Bool
  | [] => true
  | x :: xs => xs.all (pred x) && checkAllPairs pred xs

theorem checkAllPairs_sound {pred : ℕ → ℕ → Bool} (hsym : ∀ x y, pred x y = pred y x)
    {l : List ℕ} (h : checkAllPairs pred l = true) :
    ∀ x ∈ l, ∀ y ∈ l, x ≠ y → pred x y = true := by
  induction l with
  | nil => intro x hx; simp at hx
  | cons a xs ih =>
    simp only [checkAllPairs, Bool.and_eq_true, List.all_eq_true] at h
    intro x hx y hy hne
    rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
    · exact absurd rfl hne
    · exact h.1 y hy'
    · rw [hsym]; exact h.1 x hx'
    · exact ih h.2 x hx' y hy' hne

/-- Computable check that `c : List ℕ` represents a `p`-clique of `(n, mask)`. -/
def checkCliqueList (n mask p : ℕ) (c : List ℕ) : Bool :=
  validIndexList n c && (c.length == p) && checkAllPairs (adjMask n mask) c

/-- Computable check that `s : List ℕ` represents a `q`-independent set of `(n, mask)`. -/
def checkIndepList (n mask q : ℕ) (s : List ℕ) : Bool :=
  validIndexList n s && (s.length == q) && checkAllPairs (fun x y => !(adjMask n mask x y)) s

/-- Computable check that `cliques` are `p`-cliques and `selectors` are `q`-independent sets. -/
def checkGraphFamilies (n mask p q : ℕ) (cliques selectors : List (List ℕ)) : Bool :=
  (p * q == n) && cliques.all (checkCliqueList n mask p) && selectors.all (checkIndepList n mask q)

theorem checkCliqueList_sound {n mask p : ℕ} {c : List ℕ}
    (hc : checkCliqueList n mask p c = true) :
    c.Nodup ∧ IsClique n mask c.toFinset ∧ c.toFinset.card = p := by
  simp only [checkCliqueList, Bool.and_eq_true, beq_iff_eq] at hc
  rcases hc with ⟨⟨hval, hlen⟩, hpairs⟩
  obtain ⟨hnodup, hlt⟩ := validIndexList_spec hval
  have hclq : IsClique n mask c.toFinset := by
    refine ⟨fun x hx => hlt x (List.mem_toFinset.mp hx), fun x hx y hy hne => ?_⟩
    exact checkAllPairs_sound (adjMask_symm n mask) hpairs x
      (List.mem_toFinset.mp hx) y (List.mem_toFinset.mp hy) hne
  have hcard : c.toFinset.card = p := by
    rw [List.toFinset_card_of_nodup hnodup, hlen]
  exact ⟨hnodup, hclq, hcard⟩

theorem checkIndepList_sound {n mask q : ℕ} {s : List ℕ}
    (hs : checkIndepList n mask q s = true) :
    s.Nodup ∧ IsIndep n mask s.toFinset ∧ s.toFinset.card = q := by
  simp only [checkIndepList, Bool.and_eq_true, beq_iff_eq] at hs
  rcases hs with ⟨⟨hval, hlen⟩, hpairs⟩
  obtain ⟨hnodup, hlt⟩ := validIndexList_spec hval
  have hsym : ∀ x y, (!adjMask n mask x y) = (!adjMask n mask y x) := by
    intro x y; rw [adjMask_symm]
  have hind : IsIndep n mask s.toFinset := by
    refine ⟨fun x hx => hlt x (List.mem_toFinset.mp hx), fun x hx y hy hne => ?_⟩
    have h := checkAllPairs_sound hsym hpairs x
      (List.mem_toFinset.mp hx) y (List.mem_toFinset.mp hy) hne
    simpa using h
  have hcard : s.toFinset.card = q := by
    rw [List.toFinset_card_of_nodup hnodup, hlen]
  exact ⟨hnodup, hind, hcard⟩

/-- Any realizing table `T` satisfies `ValidTableFor n cliques selectors T` whenever
    `cliques` are valid `p`-cliques and `selectors` are valid `q`-independent sets. -/
theorem RealizesDivisorGraph.validTableFor
    {n mask p q : ℕ} {T : Finset (ℕ × ℕ)} (hT : RealizesDivisorGraph n mask p q T)
    {cliques selectors : List (List ℕ)}
    (hfam : checkGraphFamilies n mask p q cliques selectors = true) :
    ValidTableFor n cliques selectors T := by
  simp only [checkGraphFamilies, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hfam
  rcases hfam with ⟨⟨_, hclqs⟩, hsels⟩
  refine ⟨hT.in_bounds, fun c hc s hs => ?_⟩
  have hc_mem : cliques[c]?.getD [] ∈ cliques := by
    rw [List.getElem?_eq_getElem hc, Option.getD_some]
    exact List.getElem_mem hc
  have hs_mem : selectors[s]?.getD [] ∈ selectors := by
    rw [List.getElem?_eq_getElem hs, Option.getD_some]
    exact List.getElem_mem hs
  obtain ⟨_, hC, hCp⟩ := checkCliqueList_sound (hclqs _ hc_mem)
  obtain ⟨_, hI, hIq⟩ := checkIndepList_sound (hsels _ hs_mem)
  have hhit := hT.rect_hit_one _ hC hCp _ hI hIq
  simpa only [List.mem_toFinset] using hhit

/-- Array-indexed version of `ValidTableFor` matching `verifyActiveLRATWith_sound`. -/
theorem RealizesDivisorGraph.rect_card_one_array
    {n mask p q : ℕ} {T : Finset (ℕ × ℕ)} (hT : RealizesDivisorGraph n mask p q T)
    {cliques selectors : Array (List ℕ)}
    (hfam : checkGraphFamilies n mask p q cliques.toList selectors.toList = true) :
    ∀ (c : ℕ) (hc : c < cliques.size) (s : ℕ) (hs : s < selectors.size),
      (T.filter (fun cell => cell.1 ∈ cliques[c] ∧ cell.2 ∈ selectors[s])).card = 1 := by
  have hvt := hT.validTableFor hfam
  intro c hc s hs
  have hc' : c < cliques.toList.length := by simpa using hc
  have hs' : s < selectors.toList.length := by simpa using hs
  have hrect := hvt.2 c hc' s hs'
  have hc_eq : cliques.toList[c]?.getD [] = cliques[c] := by
    rw [List.getElem?_eq_getElem hc', Option.getD_some]
    rfl
  have hs_eq : selectors.toList[s]?.getD [] = selectors[s] := by
    rw [List.getElem?_eq_getElem hs', Option.getD_some]
    rfl
  rw [hc_eq, hs_eq] at hrect
  exact hrect

/-- Transpose + complement duality for `RealizesDivisorGraph`:
    if `T` realizes `(n, mask, p, q)`, then `T.image Prod.swap` realizes
    `(n, complementMask n mask, q, p)`. -/
theorem RealizesDivisorGraph.transpose_complement
    {n mask p q : ℕ} {T : Finset (ℕ × ℕ)} (hT : RealizesDivisorGraph n mask p q T) :
    RealizesDivisorGraph n (complementMask n mask) q p (T.image Prod.swap) := by
  refine ⟨by rw [Nat.mul_comm, hT.prod_eq], ?_, ?_, ?_, ?_⟩
  · intro cell hcell
    rcases Finset.mem_image.mp hcell with ⟨orig, horig, rfl⟩
    have hb := hT.in_bounds orig horig
    exact ⟨hb.2, hb.1⟩
  · rw [Finset.card_image_of_injective T Prod.swap_injective, hT.card_eq]
  · intro C hC hCq I hI hIp
    rw [← isIndep_iff_isClique_complement] at hC
    have hI_orig : IsClique n mask I := isIndep_complement_iff_isClique.mp hI
    have hhit := hT.rect_hit_one I hI_orig hIp C hC hCq
    have himg : (T.image Prod.swap).filter (fun cell => cell.1 ∈ C ∧ cell.2 ∈ I) =
        (T.filter (fun cell => cell.1 ∈ I ∧ cell.2 ∈ C)).image Prod.swap := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_image, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨a, b, hab, h1, h2⟩, hx, hy⟩
        exact ⟨a, b, ⟨hab, h2 ▸ hy, h1 ▸ hx⟩, h1, h2⟩
      · rintro ⟨a, b, ⟨hab, ha, hb⟩, h1, h2⟩
        exact ⟨⟨a, b, hab, h1, h2⟩, h1 ▸ hb, h2 ▸ ha⟩
    rw [himg, Finset.card_image_of_injective _ Prod.swap_injective, hhit]
  · intro a ha b hb hne
    rcases Finset.mem_image.mp ha with ⟨a₀, ha₀, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨b₀, hb₀, rfl⟩
    have hne₀ : a₀ ≠ b₀ := fun h => hne (by rw [h])
    have ha_b := hT.in_bounds a₀ ha₀
    have hb_b := hT.in_bounds b₀ hb₀
    rw [pairConflict_swap_complement ha_b.1 ha_b.2 hb_b.1 hb_b.2 hne₀]
    exact hT.no_conflict a₀ ha₀ b₀ hb₀ hne₀

/-- Transposing `T` preserves `shortCells k T` cardinality identically. -/
theorem shortCells_image_swap (k : ℕ) (T : Finset (ℕ × ℕ)) :
    (shortCells k (T.image Prod.swap)).card = (shortCells k T).card := by
  have himg : shortCells k (T.image Prod.swap) = (shortCells k T).image Prod.swap := by
    ext ⟨x, y⟩
    simp only [shortCells, Finset.mem_filter, Finset.mem_image, Prod.exists, Prod.swap_prod_mk,
      Prod.mk.injEq]
    constructor
    · rintro ⟨⟨a, b, hab, h1, h2⟩, hlen⟩
      exact ⟨a, b, ⟨hab, by omega⟩, h1, h2⟩
    · rintro ⟨a, b, ⟨hab, hlen⟩, h1, h2⟩
      exact ⟨⟨a, b, hab, h1, h2⟩, by omega⟩
  rw [himg, Finset.card_image_of_injective _ Prod.swap_injective]

/-- Bridge from `RealizesDivisorGraph` to `SimdDualCheck.checkDualBoundSIMD_sound`. -/
theorem realizes_dualBound_lt
    {n mask p q k scale bound : ℕ}
    {cliques selectors : List (List ℕ)} {deltas : List DualDelta}
    (hfam : checkGraphFamilies n mask p q cliques selectors = true)
    (hcheck : checkDualBoundSIMD n k scale bound cliques selectors deltas = true)
    {T : Finset (ℕ × ℕ)} (hT : RealizesDivisorGraph n mask p q T) :
    (shortCells k T).card < bound :=
  checkDualBoundSIMD_sound hcheck (hT.validTableFor hfam)

/-- Bridge from `RealizesDivisorGraph` to `SimdDualCheck.checkDualAllowedSIMD_sound`. -/
theorem realizes_dualAllowed_mem
    {n mask p q k scale targetCount : ℕ}
    {cliques selectors : List (List ℕ)} {deltas : List DualDelta} {allowed : List (ℕ × ℕ)}
    (hfam : checkGraphFamilies n mask p q cliques selectors = true)
    (hcheck : checkDualAllowedSIMD n k scale targetCount cliques selectors deltas allowed = true)
    {T : Finset (ℕ × ℕ)} (hT : RealizesDivisorGraph n mask p q T)
    (htarget : targetCount ≤ (shortCells k T).card) :
    ∀ cell ∈ T, cell ∈ allowed :=
  checkDualAllowedSIMD_sound hcheck (hT.validTableFor hfam) htarget

/-- Bridge from `RealizesDivisorGraph` to `SimdDualCheck.checkExcessTraceSIMD_sound`. -/
theorem realizes_excessTrace_le
    {n mask p q scale targetEnd : ℕ}
    {cliques selectors : List (List ℕ)} {steps : List ExcessStep}
    (hfam : checkGraphFamilies n mask p q cliques selectors = true)
    (hcheck : checkExcessTraceSIMD n scale targetEnd cliques selectors steps = true)
    {T : Finset (ℕ × ℕ)} (hT : RealizesDivisorGraph n mask p q T) :
    ∀ m, 1 ≤ m → m ≤ targetEnd → (shortCells m T).card ≤ m + 2 :=
  checkExcessTraceSIMD_sound hcheck (hT.validTableFor hfam)

/-- Bridge from `RealizesDivisorGraph` to `ActiveRUPCheck.verifyActiveLRATWith_sound`
    using `pairConflict n mask` as the external conflict predicate. -/
theorem realizes_verifyActiveLRAT_lt
    {n mask p q k target : ℕ}
    {cliques selectors : Array (List ℕ)}
    {allowed : Array Cell}
    {tree : ThreshTree}
    {activeClauses : List (List Lit)}
    {clauseProofs : List ClauseProof}
    {lratSteps : List (List Lit × List Nat)}
    (hfam : checkGraphFamilies n mask p q cliques.toList selectors.toList = true)
    (hver : verifyActiveLRATWith n k cliques selectors allowed tree target
      (pairConflict n mask) activeClauses clauseProofs lratSteps = true)
    {T : Finset (ℕ × ℕ)} (hT : RealizesDivisorGraph n mask p q T)
    (hsub : ∀ cell ∈ T, cell ∈ allowed.toList) :
    (shortCells k T).card < target := by
  by_contra hge
  push Not at hge
  refine verifyActiveLRATWith_sound hver
    ⟨T, hsub, hT.rect_card_one_array hfam, ?_, hge⟩
  intro p₁ hp₁ p₂ hp₂ hne htrue
  have hfalse := hT.no_conflict p₁ hp₁ p₂ hp₂ hne
  rw [hfalse] at htrue
  cases htrue

end RealizationAndDuality

section OrdinaryPartitions

/-- Check that all integer sums `u + v` for `(u, v) ∈ U × V` lie in `{0..n-1}`,
    are pairwise distinct, and total `n`. -/
def checkOrdinarySums (n : ℕ) (U V : List ℕ) : Bool :=
  (U.length * V.length == n) &&
  (U.all fun u => V.all fun v => u + v < n) &&
  checkUniqueNat (U.flatMap fun u => V.map fun v => u + v)

/-- Computable certificate checker for an ordinary partition `(U, V)` of `{0..n-1}`
    in divisor graph `(n, mask, p, q)`. -/
def checkOrdinaryPartition (n mask p q : ℕ) (U V : List ℕ) : Bool :=
  (p * q == n) &&
  checkCliqueList n mask p U &&
  checkIndepList n mask q V &&
  checkOrdinarySums n U V

private theorem inj_of_flatMap_add_nodup (U V : List ℕ)
    (hnodup : (U.flatMap fun u => V.map fun v => u + v).Nodup) :
    ∀ u₁ ∈ U, ∀ u₂ ∈ U, ∀ v₁ ∈ V, ∀ v₂ ∈ V,
      u₁ + v₁ = u₂ + v₂ → u₁ = u₂ ∧ v₁ = v₂ := by
  induction U with
  | nil => intro u₁ hu₁; simp at hu₁
  | cons u₀ us ih =>
    rw [List.flatMap_cons, List.nodup_append] at hnodup
    rcases hnodup with ⟨_, hrest, hdisj⟩
    intro u₁ hu₁ u₂ hu₂ v₁ hv₁ v₂ hv₂ heq
    rcases List.mem_cons.mp hu₁ with rfl | hu₁' <;> rcases List.mem_cons.mp hu₂ with rfl | hu₂'
    · exact ⟨rfl, by omega⟩
    · exfalso
      have h1 : u₁ + v₁ ∈ V.map (fun v => u₁ + v) := List.mem_map.mpr ⟨v₁, hv₁, rfl⟩
      have h2 : u₂ + v₂ ∈ us.flatMap (fun u => V.map fun v => u + v) :=
        List.mem_flatMap.mpr ⟨u₂, hu₂', List.mem_map.mpr ⟨v₂, hv₂, rfl⟩⟩
      exact hdisj (u₁ + v₁) h1 (u₂ + v₂) h2 heq
    · exfalso
      have h1 : u₂ + v₂ ∈ V.map (fun v => u₂ + v) := List.mem_map.mpr ⟨v₂, hv₂, rfl⟩
      have h2 : u₁ + v₁ ∈ us.flatMap (fun u => V.map fun v => u + v) :=
        List.mem_flatMap.mpr ⟨u₁, hu₁', List.mem_map.mpr ⟨v₁, hv₁, rfl⟩⟩
      exact hdisj (u₂ + v₂) h1 (u₁ + v₁) h2 heq.symm
    · exact ih hrest u₁ hu₁' u₂ hu₂' v₁ hv₁ v₂ hv₂ heq

/-- **Ordinary Partition Triangle Bound**:
    If `(n, mask, p, q)` admits an ordinary partition `(U, V)` (no wrap mod `n`), then
    every realizing table `T` satisfies `(shortCells k T).card ≤ min k n` (and hence `≤ k`)
    for every length cutoff `k`. -/
theorem ordinary_partition_triangle_bound
    {n mask p q : ℕ} {U V : List ℕ}
    (hord : checkOrdinaryPartition n mask p q U V = true)
    {T : Finset (ℕ × ℕ)} (hT : RealizesDivisorGraph n mask p q T) (k : ℕ) :
    (shortCells k T).card ≤ min k n := by
  simp only [checkOrdinaryPartition, checkOrdinarySums, Bool.and_eq_true,
    beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hord
  rcases hord with ⟨⟨⟨hpq, hclq⟩, hind⟩, ⟨⟨huv_len, hlt_n⟩, huniq⟩⟩
  obtain ⟨hUnodup, hUclq, hUp⟩ := checkCliqueList_sound hclq
  obtain ⟨hVnodup, hVind, hVq⟩ := checkIndepList_sound hind
  have hsums_nodup : (U.flatMap fun u => V.map fun v => u + v).Nodup :=
    checkUniqueNat_sound huniq
  have hinj_list := inj_of_flatMap_add_nodup U V hsums_nodup
  let U₀ : Finset ℕ := U.toFinset
  let V₀ : Finset ℕ := V.toFinset
  have hinj_fin : Set.InjOn (fun p : ℕ × ℕ => p.1 + p.2) (U₀ ×ˢ V₀ : Finset (ℕ × ℕ)) := by
    rintro ⟨u₁, v₁⟩ h1 ⟨u₂, v₂⟩ h2 heq
    rw [Finset.mem_coe, Finset.mem_product] at h1 h2
    obtain ⟨hu, hv⟩ := hinj_list u₁ (List.mem_toFinset.mp h1.1) u₂ (List.mem_toFinset.mp h2.1)
      v₁ (List.mem_toFinset.mp h1.2) v₂ (List.mem_toFinset.mp h2.2) heq
    exact Prod.ext hu hv
  have hadd_lt : ∀ u ∈ U₀, ∀ v ∈ V₀, u + v < n := fun u hu v hv =>
    hlt_n u (List.mem_toFinset.mp hu) v (List.mem_toFinset.mp hv)
  have himg_range : (U₀ ×ˢ V₀).image (fun p : ℕ × ℕ => p.1 + p.2) = Finset.range n := by
    apply Finset.eq_of_subset_of_card_le
    · intro m hm
      rcases Finset.mem_image.mp hm with ⟨⟨u, v⟩, huv, rfl⟩
      rw [Finset.mem_product] at huv
      exact Finset.mem_range.mpr (hadd_lt u huv.1 v huv.2)
    · rw [Finset.card_image_of_injOn hinj_fin, Finset.card_product, hUp, hVq, hpq, Finset.card_range]
  let rect : ℕ × ℕ → Finset (ℕ × ℕ) := fun p =>
    T.filter (fun cell =>
      cell.1 ∈ U₀.image (fun u => u + p.2) ∧ cell.2 ∈ V₀.image (fun v => v + p.1))
  have hrect_card : ∀ p ∈ U₀ ×ˢ V₀, (rect p).card = 1 := by
    rintro ⟨u₀, v₀⟩ hp
    rw [Finset.mem_product] at hp
    have hCv : IsClique n mask (U₀.image (fun u => u + v₀)) := by
      refine ⟨?_, ?_⟩
      · intro x hx
        rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
        exact hadd_lt u hu v₀ hp.2
      · intro x hx y hy hne
        rcases Finset.mem_image.mp hx with ⟨u₁, hu₁, rfl⟩
        rcases Finset.mem_image.mp hy with ⟨u₂, hu₂, rfl⟩
        rw [adjMask_add]
        exact hUclq.2 u₁ hu₁ u₂ hu₂ (fun h => hne (by rw [h]))
    have hCv_card : (U₀.image (fun u => u + v₀)).card = p := by
      rw [Finset.card_image_of_injOn (fun a _ b _ h => by omega), hUp]
    have hIu : IsIndep n mask (V₀.image (fun v => v + u₀)) := by
      refine ⟨?_, ?_⟩
      · intro y hy
        rcases Finset.mem_image.mp hy with ⟨v, hv, rfl⟩
        have := hadd_lt u₀ hp.1 v hv
        omega
      · intro x hx y hy hne
        rcases Finset.mem_image.mp hx with ⟨v₁, hv₁, rfl⟩
        rcases Finset.mem_image.mp hy with ⟨v₂, hv₂, rfl⟩
        rw [adjMask_add]
        exact hVind.2 v₁ hv₁ v₂ hv₂ (fun h => hne (by rw [h]))
    have hIu_card : (V₀.image (fun v => v + u₀)).card = q := by
      rw [Finset.card_image_of_injOn (fun a _ b _ h => by omega), hVq]
    exact hT.rect_hit_one _ hCv hCv_card _ hIu hIu_card
  let shortPairs : Finset (ℕ × ℕ) := (U₀ ×ˢ V₀).filter (fun p => p.1 + p.2 + 1 ≤ k)
  have hcover : shortCells k T ⊆ shortPairs.biUnion rect := by
    intro ⟨x, y⟩ hxy
    simp only [shortCells, Finset.mem_filter] at hxy
    rcases hxy with ⟨hxyT, hxy_le⟩
    have hbounds := hT.in_bounds (x, y) hxyT
    have hx_mem : x ∈ (U₀ ×ˢ V₀).image (fun p : ℕ × ℕ => p.1 + p.2) := by
      rw [himg_range]; exact Finset.mem_range.mpr hbounds.1
    have hy_mem : y ∈ (U₀ ×ˢ V₀).image (fun p : ℕ × ℕ => p.1 + p.2) := by
      rw [himg_range]; exact Finset.mem_range.mpr hbounds.2
    rcases Finset.mem_image.mp hx_mem with ⟨⟨u, v₀⟩, huv₀, hux⟩
    rcases Finset.mem_image.mp hy_mem with ⟨⟨u₀, v⟩, hu₀v, huy⟩
    rw [Finset.mem_product] at huv₀ hu₀v
    refine Finset.mem_biUnion.mpr ⟨(u₀, v₀), ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu₀v.1, huv₀.2⟩, ?_⟩
      dsimp only at hux huy ⊢
      omega
    · refine Finset.mem_filter.mpr ⟨hxyT, ?_, ?_⟩
      · exact hux ▸ Finset.mem_image_of_mem _ huv₀.1
      · exact Finset.mem_image.mpr ⟨v, hu₀v.2, by dsimp only at huy; omega⟩
  have hle_sum : (shortCells k T).card ≤ ∑ p ∈ shortPairs, (rect p).card :=
    le_trans (Finset.card_le_card hcover) Finset.card_biUnion_le
  have hsum_eq : (∑ p ∈ shortPairs, (rect p).card) = shortPairs.card := by
    calc
      ∑ p ∈ shortPairs, (rect p).card
          = ∑ _p ∈ shortPairs, 1 := Finset.sum_congr rfl fun p hp =>
              hrect_card p (Finset.mem_filter.mp hp).1
      _ = shortPairs.card := by simp
  have hshort_le : shortPairs.card ≤ (Finset.range (min k n)).card := by
    have hinj_sub : Set.InjOn (fun p : ℕ × ℕ => p.1 + p.2) shortPairs :=
      hinj_fin.mono (Finset.filter_subset _ _)
    rw [← Finset.card_image_of_injOn hinj_sub]
    refine Finset.card_le_card fun m hm => ?_
    rcases Finset.mem_image.mp hm with ⟨⟨u₀, v₀⟩, hp, rfl⟩
    rw [Finset.mem_filter, Finset.mem_product] at hp
    have hlt := hadd_lt u₀ hp.1.1 v₀ hp.1.2
    rw [Finset.mem_range]
    omega
  rw [Finset.card_range] at hshort_le
  omega

theorem ordinary_partition_triangle_le
    {n mask p q : ℕ} {U V : List ℕ}
    (hord : checkOrdinaryPartition n mask p q U V = true)
    {T : Finset (ℕ × ℕ)} (hT : RealizesDivisorGraph n mask p q T) (k : ℕ) :
    (shortCells k T).card ≤ k :=
  le_trans (ordinary_partition_triangle_bound hord hT k) (min_le_left k n)

end OrdinaryPartitions

section CliqueRefuteVerifier

/-- Bitmask of neighbors of `v` in divisor graph `(n, mask)`. -/
def adjBitmask (n mask v : ℕ) : ℕ :=
  (List.range n).foldl (fun acc u => if adjMask n mask v u then acc ||| (1 <<< u) else acc) 0

/-- Precomputed adjacency bitmask array for divisor graph `(n, mask)`. -/
def adjArray (n mask : ℕ) : Array ℕ :=
  (Array.range n).map (adjBitmask n mask)

/-- Bitmask of all vertices `{0, ..., n - 1}`. -/
def fullMask (n : ℕ) : ℕ :=
  (1 <<< n) - 1

private theorem foldl_bitset_testBit (p : ℕ → Bool) (m init k : ℕ) :
    ((List.range m).foldl (fun acc u => if p u then acc ||| (1 <<< u) else acc) init).testBit k =
      (init.testBit k || (decide (k < m) && p k)) := by
  induction m generalizing k with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    by_cases hpm : p m = true
    · rw [if_pos hpm, Nat.testBit_or, ih k, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]
      by_cases hkm : k = m
      · subst hkm; simp [hpm]
      · have hlt_iff : (k < m + 1) ↔ (k < m) := by omega
        simp [Ne.symm hkm, hlt_iff]
    · have hpf : p m = false := Bool.eq_false_iff.mpr hpm
      rw [if_neg hpm, ih k]
      by_cases hkm : k = m
      · subst hkm; simp [hpf]
      · have hlt_iff : (k < m + 1) ↔ (k < m) := by omega
        simp [hlt_iff]

theorem testBit_adjBitmask {n mask v u : ℕ} :
    (adjBitmask n mask v).testBit u = (decide (u < n) && adjMask n mask v u) := by
  unfold adjBitmask
  rw [foldl_bitset_testBit]
  simp

theorem adjArray_size (n mask : ℕ) : (adjArray n mask).size = n := by
  simp [adjArray]

theorem adjArray_getElem? {n mask v : ℕ} (hv : v < n) :
    (adjArray n mask)[v]? = some (adjBitmask n mask v) := by
  simp [adjArray, hv]

/-- Structural helper checking that `c` is an independent set w.r.t. `adj`,
    using `fuel` starting at `adj.size` and scanning bit positions via `rem / 2`. -/
def isIndepMaskAux (adj : Array ℕ) (c : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, rem => rem == 0
  | fuel + 1, v, rem =>
    if rem == 0 then true
    else
      let ok := if rem % 2 == 1 then
          match adj[v]? with
          | some nb => (c &&& nb) == 0
          | none => false
        else true
      ok && isIndepMaskAux adj c fuel (v + 1) (rem / 2)

/-- Check that bitmask `c` is an independent set with respect to `adj`. -/
def isIndepMask (adj : Array ℕ) (c : ℕ) : Bool :=
  isIndepMaskAux adj c adj.size 0 c

private theorem isIndepMaskAux_sound {adj : Array ℕ} {c : ℕ} :
    ∀ fuel v rem : ℕ,
      (∀ k : ℕ, rem.testBit k = c.testBit (v + k)) →
      isIndepMaskAux adj c fuel v rem = true →
      ∀ w : ℕ, v ≤ w → c.testBit w = true →
        ∃ nb, adj[w]? = some nb ∧ (c &&& nb) = 0 := by
  intro fuel
  induction fuel with
  | zero =>
    intro v rem hshift hok w hw hcw
    simp only [isIndepMaskAux, beq_iff_eq] at hok
    subst hok
    have h0 : c.testBit (v + (w - v)) = (0 : ℕ).testBit (w - v) := (hshift (w - v)).symm
    have hw_eq : v + (w - v) = w := by omega
    rw [hw_eq, Nat.zero_testBit] at h0
    rw [hcw] at h0
    cases h0
  | succ f ih =>
    intro v rem hshift hok w hw hcw
    simp only [isIndepMaskAux] at hok
    split_ifs at hok with hrem0 hmod1
    · have hrz : rem = 0 := by simpa using hrem0
      subst hrz
      have h0 : c.testBit (v + (w - v)) = (0 : ℕ).testBit (w - v) := (hshift (w - v)).symm
      have hw_eq : v + (w - v) = w := by omega
      rw [hw_eq, Nat.zero_testBit] at h0
      rw [hcw] at h0
      cases h0
    · simp only [Bool.and_eq_true] at hok
      rcases hok with ⟨hok_v, hok_rest⟩
      by_cases hwv : w = v
      · subst hwv
        cases hget : adj[w]? with
        | none => rw [hget] at hok_v; cases hok_v
        | some nb =>
          rw [hget] at hok_v
          exact ⟨nb, rfl, by simpa using hok_v⟩
      · have hw_gt : v + 1 ≤ w := by omega
        refine ih (v + 1) (rem / 2) ?_ hok_rest w hw_gt hcw
        intro k
        rw [← Nat.pow_one 2, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]
        rw [show v + 1 + k = v + (1 + k) by omega]
        exact hshift (1 + k)
    · simp only [Bool.and_eq_true] at hok
      rcases hok with ⟨_, hok_rest⟩
      by_cases hwv : w = v
      · subst hwv
        have hbit0 : rem.testBit 0 = true := by
          simpa using (hshift 0).trans hcw
        rw [Nat.testBit_zero] at hbit0
        simp only [beq_iff_eq] at hmod1
        simp only [decide_eq_true_eq] at hbit0
        exact absurd hbit0 hmod1
      · have hw_gt : v + 1 ≤ w := by omega
        refine ih (v + 1) (rem / 2) ?_ hok_rest w hw_gt hcw
        intro k
        rw [← Nat.pow_one 2, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]
        rw [show v + 1 + k = v + (1 + k) by omega]
        exact hshift (1 + k)

theorem isIndepMask_sound {adj : Array ℕ} {c : ℕ} (h : isIndepMask adj c = true) :
    ∀ w : ℕ, c.testBit w = true → ∃ nb, adj[w]? = some nb ∧ (c &&& nb) = 0 :=
  fun w hw => isIndepMaskAux_sound adj.size 0 c (fun k => by simp) h w (Nat.zero_le w) hw

/-- Inductive branch-and-bound refutation tree proving no clique of size `need`
    exists inside candidate vertex bitmask `cand` with respect to `adj`. -/
inductive CliqueRefute where
  /-- Color bound: `colors` is a list of `< need` independent-set bitmasks covering `cand`. -/
  | colorBound (colors : List ℕ)
  /-- Branch on `v ∈ cand`: `withV` refutes `need - 1` inside `cand ∩ N(v)`,
      `withoutV` refutes `need` inside `cand \ {v}`. -/
  | branch (v : ℕ) (withV : CliqueRefute) (withoutV : CliqueRefute)
  deriving Repr, DecidableEq

/-- Kernel-fast verifier for `CliqueRefute`. -/
def checkCliqueRefute (adj : Array ℕ) (need cand : ℕ) : CliqueRefute → Bool
  | .colorBound colors =>
    (colors.length < need) &&
    ((cand &&& colors.foldl (· ||| ·) 0) == cand) &&
    colors.all (isIndepMask adj)
  | .branch v withV withoutV =>
    (0 < need) &&
    cand.testBit v &&
    match adj[v]? with
    | none => false
    | some nb =>
      checkCliqueRefute adj (need - 1) (cand &&& nb) withV &&
      checkCliqueRefute adj need (cand ^^^ (1 <<< v)) withoutV

/-- Clique property with respect to an adjacency bitmask array `adj`. -/
def ArrayClique (adj : Array ℕ) (K : Finset ℕ) : Prop :=
  ∀ x ∈ K, ∀ y ∈ K, x ≠ y → ∃ nb, adj[x]? = some nb ∧ nb.testBit y = true

private theorem foldl_or_testBit (init : ℕ) (cs : List ℕ) (x : ℕ) :
    (cs.foldl (· ||| ·) init).testBit x = true ↔
      init.testBit x = true ∨ ∃ c ∈ cs, c.testBit x = true := by
  induction cs generalizing init with
  | nil => simp
  | cons c cs ih =>
    rw [List.foldl_cons, ih (init ||| c), Nat.testBit_or, Bool.or_eq_true]
    constructor
    · rintro ((hinit | hc) | ⟨d, hd, hdx⟩)
      · exact Or.inl hinit
      · exact Or.inr ⟨c, List.mem_cons_self, hc⟩
      · exact Or.inr ⟨d, List.mem_cons_of_mem c hd, hdx⟩
    · rintro (hinit | ⟨d, hd, hdx⟩)
      · exact Or.inl (Or.inl hinit)
      · rcases List.mem_cons.mp hd with rfl | hd'
        · exact Or.inl (Or.inr hdx)
        · exact Or.inr ⟨d, hd', hdx⟩

private theorem clique_card_le_colors {adj : Array ℕ} {K : Finset ℕ} (hK : ArrayClique adj K) :
    ∀ colors : List ℕ,
      (∀ c ∈ colors, isIndepMask adj c = true) →
      (∀ x ∈ K, ∃ c ∈ colors, c.testBit x = true) →
      K.card ≤ colors.length := by
  intro colors hind hcov
  induction colors generalizing K with
  | nil =>
    have hK0 : K = ∅ := by
      ext x
      simp only [Finset.notMem_empty, iff_false]
      intro hx
      obtain ⟨c, hc, _⟩ := hcov x hx
      simp at hc
    subst hK0
    simp
  | cons c cs ih =>
    let K1 := K.filter (fun x => c.testBit x)
    let K2 := K.filter (fun x => !(c.testBit x))
    have hc_ind := hind c List.mem_cons_self
    have hK1_le : K1.card ≤ 1 := by
      refine Finset.card_le_one.mpr fun x hx y hy => ?_
      rw [Finset.mem_filter] at hx hy
      by_contra hne
      obtain ⟨nb, hget, hzero⟩ := isIndepMask_sound hc_ind x hx.2
      obtain ⟨nb', hget', hnb'⟩ := hK x hx.1 y hy.1 hne
      rw [hget] at hget'
      cases hget'
      have hbit : (c &&& nb).testBit y = true := by
        rw [Nat.testBit_and, hy.2, hnb']
        rfl
      rw [hzero, Nat.zero_testBit] at hbit
      cases hbit
    have hK2_clq : ArrayClique adj K2 := fun x hx y hy hne =>
      hK x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1 hne
    have hK2_cov : ∀ x ∈ K2, ∃ d ∈ cs, d.testBit x = true := by
      intro x hx
      rw [Finset.mem_filter] at hx
      obtain ⟨d, hd, hdx⟩ := hcov x hx.1
      rcases List.mem_cons.mp hd with rfl | hd'
      · simp [hdx] at hx
      · exact ⟨d, hd', hdx⟩
    have hK2_le : K2.card ≤ cs.length :=
      ih hK2_clq (fun d hd => hind d (List.mem_cons_of_mem c hd)) hK2_cov
    have hsub : K ⊆ K1 ∪ K2 := by
      intro x hx
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      by_cases hcx : c.testBit x = true
      · exact Or.inl ⟨hx, hcx⟩
      · exact Or.inr ⟨hx, by simp [Bool.eq_false_iff.mpr hcx]⟩
    have hcard_union : K.card ≤ K1.card + K2.card :=
      le_trans (Finset.card_le_card hsub) (Finset.card_union_le K1 K2)
    simp only [List.length_cons]
    omega

/-- **Soundness of `checkCliqueRefute`**:
    If `checkCliqueRefute adj need cand tree = true`, no `ArrayClique` of size `≥ need`
    is contained in `cand`. -/
theorem checkCliqueRefute_sound {adj : Array ℕ} {need cand : ℕ} {tree : CliqueRefute}
    (hok : checkCliqueRefute adj need cand tree = true) :
    ¬ ∃ K : Finset ℕ, ArrayClique adj K ∧ (∀ x ∈ K, cand.testBit x = true) ∧ need ≤ K.card := by
  induction tree generalizing need cand with
  | colorBound colors =>
    simp only [checkCliqueRefute, Bool.and_eq_true, decide_eq_true_eq,
      beq_iff_eq, List.all_eq_true] at hok
    rcases hok with ⟨⟨hneed, hcand_eq⟩, hcolors⟩
    rintro ⟨K, hKclq, hKcand, hKcard⟩
    have hcov : ∀ x ∈ K, ∃ c ∈ colors, c.testBit x = true := by
      intro x hx
      have h1 := hKcand x hx
      rw [← hcand_eq, Nat.testBit_and, Bool.and_eq_true] at h1
      have h2 := (foldl_or_testBit 0 colors x).mp h1.2
      rcases h2 with h0 | hex
      · simp at h0
      · exact hex
    have hle := clique_card_le_colors hKclq colors hcolors hcov
    omega
  | branch v withV withoutV ihV ihNo =>
    simp only [checkCliqueRefute, Bool.and_eq_true, decide_eq_true_eq] at hok
    rcases hok with ⟨⟨hneed_pos, hcand_v⟩, hmatch⟩
    cases hget : adj[v]? with
    | none => rw [hget] at hmatch; cases hmatch
    | some nb =>
      rw [hget] at hmatch
      dsimp only at hmatch
      rw [Bool.and_eq_true] at hmatch
      rcases hmatch with ⟨hwith, hwithout⟩
      rintro ⟨K, hKclq, hKcand, hKcard⟩
      by_cases hv : v ∈ K
      · refine ihV hwith ⟨K.erase v, ?_, ?_, ?_⟩
        · exact fun x hx y hy hne =>
            hKclq x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy) hne
        · intro x hx
          have hx_ne : x ≠ v := (Finset.mem_erase.mp hx).1
          have hx_K : x ∈ K := (Finset.mem_erase.mp hx).2
          obtain ⟨nb', hget', hnb'⟩ := hKclq v hv x hx_K hx_ne.symm
          rw [hget] at hget'
          cases hget'
          rw [Nat.testBit_and, hKcand x hx_K, hnb']
          rfl
        · rw [Finset.card_erase_of_mem hv]
          omega
      · refine ihNo hwithout ⟨K, hKclq, ?_, hKcard⟩
        intro x hx
        have hne : x ≠ v := fun h => hv (h ▸ hx)
        rw [Nat.testBit_xor, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]
        simp [Ne.symm hne, hKcand x hx]

/-- Refute existence of a `p`-clique in `(n, mask)` by translating a putative clique to `0`
    and running `checkCliqueRefute` on `adjBitmask n mask 0` for size `p - 1`. -/
def checkNoCliqueFromZero (n mask p : ℕ) (tree : CliqueRefute) : Bool :=
  (0 < n) && (0 < p) &&
  checkCliqueRefute (adjArray n mask) (p - 1) (adjBitmask n mask 0) tree

theorem checkNoCliqueFromZero_sound {n mask p : ℕ} {tree : CliqueRefute}
    (hok : checkNoCliqueFromZero n mask p tree = true) :
    ¬ ∃ C : Finset ℕ, IsClique n mask C ∧ C.card = p := by
  simp only [checkNoCliqueFromZero, Bool.and_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨⟨hn, hp⟩, href⟩
  rintro ⟨C, hC, hCcard⟩
  have hne : C.Nonempty := Finset.card_pos.mp (hCcard ▸ hp)
  obtain ⟨v₀, hv₀⟩ := hne
  have hv₀_lt := hC.1 v₀ hv₀
  let s := (n - v₀) % n
  let C' := C.image (fun x => (x + s) % n)
  have ⟨hC'_clq, hC'_card⟩ := hC.translate_mod s
  have h0_mem : 0 ∈ C' := by
    refine Finset.mem_image.mpr ⟨v₀, hv₀, ?_⟩
    change (v₀ + (n - v₀) % n) % n = 0
    by_cases h0 : v₀ = 0
    · subst h0; simp
    · have hlt : n - v₀ < n := by omega
      rw [Nat.mod_eq_of_lt hlt, Nat.add_sub_of_le (le_of_lt hv₀_lt), Nat.mod_self]
  let K := C'.erase 0
  have hK_arr : ArrayClique (adjArray n mask) K := by
    intro x hx y hy hxy
    have hx' := Finset.mem_of_mem_erase hx
    have hy' := Finset.mem_of_mem_erase hy
    refine ⟨adjBitmask n mask x, adjArray_getElem? (hC'_clq.1 x hx'), ?_⟩
    rw [testBit_adjBitmask, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hC'_clq.1 y hy', hC'_clq.2 x hx' y hy' hxy⟩
  have hK_cand : ∀ x ∈ K, (adjBitmask n mask 0).testBit x = true := by
    intro x hx
    have hne0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
    have hx' := Finset.mem_of_mem_erase hx
    rw [testBit_adjBitmask, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hC'_clq.1 x hx', hC'_clq.2 0 h0_mem x hx' hne0.symm⟩
  have hK_card : p - 1 ≤ K.card := by
    rw [Finset.card_erase_of_mem h0_mem, hC'_card, hCcard]
  exact checkCliqueRefute_sound href ⟨K, hK_arr, hK_cand, hK_card⟩

/-- Refute existence of a `q`-independent set in `(n, mask)` via `complementMask`. -/
def checkNoIndepFromZero (n mask q : ℕ) (tree : CliqueRefute) : Bool :=
  checkNoCliqueFromZero n (complementMask n mask) q tree

theorem checkNoIndepFromZero_sound {n mask q : ℕ} {tree : CliqueRefute}
    (hok : checkNoIndepFromZero n mask q tree = true) :
    ¬ ∃ I : Finset ℕ, IsIndep n mask I ∧ I.card = q := by
  rintro ⟨I, hI, hIq⟩
  rw [isIndep_iff_isClique_complement] at hI
  exact checkNoCliqueFromZero_sound hok ⟨I, hI, hIq⟩

/-- Refute existence of a `p`-clique in `(n, mask)` containing both `0` and `d`. -/
def checkNoPairClique (n mask p d : ℕ) (tree : CliqueRefute) : Bool :=
  (0 < n) && (2 ≤ p) && (d < n) && adjMask n mask 0 d &&
  checkCliqueRefute (adjArray n mask) (p - 2) (adjBitmask n mask 0 &&& adjBitmask n mask d) tree

theorem checkNoPairClique_sound {n mask p d : ℕ} {tree : CliqueRefute}
    (hok : checkNoPairClique n mask p d tree = true) :
    ¬ ∃ C : Finset ℕ, IsClique n mask C ∧ C.card = p ∧ 0 ∈ C ∧ d ∈ C := by
  simp only [checkNoPairClique, Bool.and_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨⟨⟨⟨_, hp2⟩, hd_lt⟩, h0d⟩, href⟩
  rintro ⟨C, hC, hCcard, h0C, hdC⟩
  have hd_ne : d ≠ 0 := by
    intro h0
    subst h0
    rw [adjMask_irrefl] at h0d
    cases h0d
  let K := (C.erase 0).erase d
  have hK_arr : ArrayClique (adjArray n mask) K := by
    intro x hx y hy hxy
    have hx' := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)
    have hy' := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy)
    refine ⟨adjBitmask n mask x, adjArray_getElem? (hC.1 x hx'), ?_⟩
    rw [testBit_adjBitmask, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hC.1 y hy', hC.2 x hx' y hy' hxy⟩
  have hK_cand : ∀ x ∈ K, (adjBitmask n mask 0 &&& adjBitmask n mask d).testBit x = true := by
    intro x hx
    have hxd : x ≠ d := (Finset.mem_erase.mp hx).1
    have hx0 : x ≠ 0 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hx)).1
    have hxC : x ∈ C := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)
    rw [Nat.testBit_and, testBit_adjBitmask, testBit_adjBitmask, Bool.and_eq_true]
    refine ⟨?_, ?_⟩ <;> rw [Bool.and_eq_true, decide_eq_true_eq]
    · exact ⟨hC.1 x hxC, hC.2 0 h0C x hxC hx0.symm⟩
    · exact ⟨hC.1 x hxC, hC.2 d hdC x hxC hxd.symm⟩
  have hd_mem' : d ∈ C.erase 0 := Finset.mem_erase.mpr ⟨hd_ne, hdC⟩
  have hK_card : p - 2 ≤ K.card := by
    rw [Finset.card_erase_of_mem hd_mem', Finset.card_erase_of_mem h0C, hCcard]
    omega
  exact checkCliqueRefute_sound href ⟨K, hK_arr, hK_cand, hK_card⟩

end CliqueRefuteVerifier

section MultiplierPruning

/-- Check whether the divisor set `mask` of order `n` is closed under all multipliers
    `u < n` coprime to `p` (matching `divisor_reduction.py` lines 105-107). -/
def checkTailMultiplierClosure (n mask p : ℕ) : Bool :=
  (properDivisors n).all fun d =>
    !(maskHasDivisor n mask d) ||
    (List.range n).all fun u =>
      !(decide (Nat.Coprime u p)) || maskHasDivisor n mask (Nat.gcd (u * d) n)

/-- Graph `(n, mask)` is pruned by Cordero tail-multiplier closure for orientation `(p, q)`. -/
def checkMultiplierPruned (n mask p : ℕ) : Bool :=
  !(checkTailMultiplierClosure n mask p)

theorem checkTailMultiplierClosure_spec {n mask p : ℕ}
    (h : checkTailMultiplierClosure n mask p = true) :
    ∀ d ∈ properDivisors n, maskHasDivisor n mask d = true →
      ∀ u < n, Nat.Coprime u p → maskHasDivisor n mask (Nat.gcd (u * d) n) = true := by
  simp only [checkTailMultiplierClosure, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, List.mem_range] at h
  intro d hd hmd u hu hcop
  have h1 := h d hd
  rcases h1 with hfalse | hall
  · rw [hmd] at hfalse; cases hfalse
  · have h2 := hall u hu
    rcases h2 with hnot | hok
    · exact absurd hcop hnot
    · exact hok

/-- Admissible lead-graph bitmask `h` matching `divisor_reduction.py` lines 108-109 and
    `saturations.py` lines 37-38: proper divisors `d` of `n` such that every `u`-multiple
    with `Nat.Coprime u q` stays `< n` and outside `mask`. -/
def admissibleLeadMask (n mask q : ℕ) : ℕ :=
  (List.range (properDivisors n).length).foldl (fun acc i =>
    match (properDivisors n)[i]? with
    | none => acc
    | some d =>
      let ok := (List.range n).all fun u =>
        !(decide (Nat.Coprime u q)) ||
        (Nat.gcd (u * d) n < n && !(maskHasDivisor n mask (Nat.gcd (u * d) n)))
      if ok then acc ||| (1 <<< i) else acc) 0

private theorem admissibleLeadMask_foldl_testBit (n mask q : ℕ) (m init k : ℕ) :
    ((List.range m).foldl (fun acc i =>
      match (properDivisors n)[i]? with
      | none => acc
      | some d =>
        let ok := (List.range n).all fun u =>
          !(decide (Nat.Coprime u q)) ||
          (Nat.gcd (u * d) n < n && !(maskHasDivisor n mask (Nat.gcd (u * d) n)))
        if ok then acc ||| (1 <<< i) else acc) init).testBit k =
    (init.testBit k ||
      (decide (k < m) &&
        match (properDivisors n)[k]? with
        | none => false
        | some d =>
          (List.range n).all fun u =>
            !(decide (Nat.Coprime u q)) ||
            (Nat.gcd (u * d) n < n && !(maskHasDivisor n mask (Nat.gcd (u * d) n))))) := by
  induction m generalizing k with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    dsimp only
    cases hm : (properDivisors n)[m]? with
    | none =>
      rw [ih k]
      by_cases hkm : k = m
      · subst hkm; simp [hm]
      · have hlt_iff : (k < m + 1) ↔ (k < m) := by omega
        simp [hlt_iff]
    | some d =>
      dsimp only
      by_cases hok : ((List.range n).all fun u =>
          !(decide (Nat.Coprime u q)) ||
          (Nat.gcd (u * d) n < n && !(maskHasDivisor n mask (Nat.gcd (u * d) n)))) = true
      · rw [if_pos hok, Nat.testBit_or, ih k, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]
        by_cases hkm : k = m
        · subst hkm; simp [hm, hok]
        · have hlt_iff : (k < m + 1) ↔ (k < m) := by omega
          simp [Ne.symm hkm, hlt_iff]
      · have hokf : ((List.range n).all fun u =>
            !(decide (Nat.Coprime u q)) ||
            (Nat.gcd (u * d) n < n && !(maskHasDivisor n mask (Nat.gcd (u * d) n)))) = false :=
          Bool.eq_false_iff.mpr hok
        rw [if_neg hok, ih k]
        by_cases hkm : k = m
        · subst hkm; simp [hm, hokf]
        · have hlt_iff : (k < m + 1) ↔ (k < m) := by omega
          simp [hlt_iff]

theorem maskHasDivisor_admissibleLeadMask_iff {n mask q d : ℕ} :
    maskHasDivisor n (admissibleLeadMask n mask q) d = true ↔
      d ∈ properDivisors n ∧
      ∀ u < n, Nat.Coprime u q →
        Nat.gcd (u * d) n < n ∧ maskHasDivisor n mask (Nat.gcd (u * d) n) = false := by
  unfold maskHasDivisor admissibleLeadMask
  cases hidx : divisorIndex? n d with
  | none =>
    simp only [Bool.false_eq_true, false_iff]
    intro ⟨hd, _⟩
    exact divisorIndex?_none_not_mem hidx hd
  | some k =>
    dsimp only
    obtain ⟨hk_lt, hk_get⟩ := divisorIndex?_some_lt hidx
    have hd_mem : d ∈ properDivisors n := List.mem_of_getElem? hk_get
    rw [admissibleLeadMask_foldl_testBit]
    simp only [Nat.zero_testBit, Bool.false_or, hk_lt, decide_true, Bool.true_and, hk_get]
    simp only [List.all_eq_true, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, List.mem_range]
    constructor
    · intro h
      refine ⟨hd_mem, fun u hu hcop => ?_⟩
      rcases h u hu with hnot | ⟨hlt, hmask⟩
      · exact absurd hcop hnot
      · exact ⟨by simpa using hlt, hmask⟩
    · rintro ⟨_, h⟩ u hu
      by_cases hcop : Nat.Coprime u q
      · right
        have ⟨hlt, hmask⟩ := h u hu hcop
        exact ⟨by simpa using hlt, hmask⟩
      · exact Or.inl hcop

/-- Refute existence of a `q`-clique in the admissible lead graph `admissibleLeadMask n mask q`. -/
def checkAdmissibleLeadRefute (n mask q : ℕ) (tree : CliqueRefute) : Bool :=
  checkNoCliqueFromZero n (admissibleLeadMask n mask q) q tree

theorem checkAdmissibleLeadRefute_sound {n mask q : ℕ} {tree : CliqueRefute}
    (hok : checkAdmissibleLeadRefute n mask q tree = true) :
    ¬ ∃ I : Finset ℕ, IsClique n (admissibleLeadMask n mask q) I ∧ I.card = q :=
  checkNoCliqueFromZero_sound hok

end MultiplierPruning

section SmokeTests

/-!
  Pure `decide +kernel` smoke tests covering:
  1. Divisor-graph adjacency & complement symmetry at `n = 6` (`properDivisors 6 = [1, 2, 3]`).
  2. Ordinary partition check at `n = 6` (`U = [0, 3]` clique for `{3}` (`mask = 4`), `V = [0, 1, 2]` indep).
  3. `CliqueRefute` with `colorBound` + `branch` refuting a `3`-clique in `C₆` (`n = 6`, `mask = 1`, i.e., `gcd(diff, 6) = 1`, which is bipartite, no `3`-clique!).
  4. Multiplier pruning at `n = 6`, `p = 2`: `mask = 2` (`D = {2}`) is pruned (`gcd(3 * 2, 6) = 6`), `mask = 1` (`D = {1}`) is pruned (`gcd(3 * 1, 6) = 3`), whereas `mask = 5` (`D = {1, 3}`) is closed!
-/

example : properDivisors 6 = [1, 2, 3] := by decide +kernel
example : properDivisors 36 = [1, 2, 3, 4, 6, 9, 12, 18] := by decide +kernel
example : complementMask 6 4 = 3 := by decide +kernel
example : adjMask 6 4 0 3 = true := by decide +kernel
example : adjMask 6 4 0 1 = false := by decide +kernel
example : checkGraphFamilies 6 4 2 3 [[0, 3], [1, 4], [2, 5]] [[0, 1, 2], [3, 4, 5]] = true := by
  decide +kernel
example : checkOrdinaryPartition 6 4 2 3 [0, 3] [0, 1, 2] = true := by decide +kernel

-- C₆ (`n = 6`, `mask = 1`, edges at difference `±1`) has no 3-clique:
-- N(0) = {1, 5}, which is an independent set, so 1 color class suffices to refute a 2-clique in N(0)!
private def smokeRefuteC6 : CliqueRefute :=
  .colorBound [0b100010]  -- vertices {1, 5} form a single independent set, length 1 < 2

-- Also test branching on vertex 1 in C₆:
private def smokeRefuteC6Branch : CliqueRefute :=
  .branch 1
    (.colorBound [])         -- N(0) ∩ N(1) = ∅, 0 colors < 1
    (.colorBound [0b100000]) -- {5} is 1 color < 2

example : checkNoCliqueFromZero 6 1 3 smokeRefuteC6 = true := by decide +kernel
example : checkNoCliqueFromZero 6 1 3 smokeRefuteC6Branch = true := by decide +kernel
example : checkNoIndepFromZero 6 6 3 smokeRefuteC6 = true := by decide +kernel
example : checkMultiplierPruned 6 2 2 = true := by decide +kernel
example : checkMultiplierPruned 6 1 2 = true := by decide +kernel
example : checkTailMultiplierClosure 6 5 2 = true := by decide +kernel

end SmokeTests

#print axioms ShorAndStrongTriangle.clique_inter_indep_le_one
#print axioms ShorAndStrongTriangle.clique_indep_zmodTiling
#print axioms ShorAndStrongTriangle.RealizesDivisorGraph.validTableFor
#print axioms ShorAndStrongTriangle.RealizesDivisorGraph.transpose_complement
#print axioms ShorAndStrongTriangle.ordinary_partition_triangle_bound
#print axioms ShorAndStrongTriangle.checkCliqueRefute_sound
#print axioms ShorAndStrongTriangle.checkNoCliqueFromZero_sound
#print axioms ShorAndStrongTriangle.checkNoPairClique_sound

end ShorAndStrongTriangle
