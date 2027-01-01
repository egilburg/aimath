module

public import FullCyclesInPrefixCodes.Defs
public import FullCyclesInPrefixCodes.ThreeCycleGen
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.FieldTheory.Separable
public import Mathlib.FieldTheory.SplittingField.Construction
public import Mathlib.GroupTheory.Solvable
public import Mathlib.GroupTheory.Sylow
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Finset.Card

@[expose] public section

set_option autoImplicit false

/-!
# Condition (4) normalization, affine test (5), and primitive solvable normal subgroups (§§9–10)

Formalizes:
- **§9 Normalization**: Any Condition (4) witness `(m, F, s)` for `G ≤ Perm Ω` (`Ω` finite
  nonempty) normalizes to `(n, F', s')` with:
  - `∀ x, F' (s' x) = x` (so `s'` is injective),
  - `∃ x₀, s' x₀ = 0`,
  - `AddSubgroup.closure (Set.range s') = ⊤`,
  - `F'` has least period `n`,
  - `∀ t : ZMod n, ∃ g ∈ G, ∀ x, g x = F' (t + s' x)`,
  - `Fintype.card Ω ∣ n` (with exact fiber count `n = |Ω| * |F'⁻¹(w)|`).
- **§9 Affine test (5)**: If `G` acts affinely on `V = Fin r → K` over a finite field `K`
  of characteristic `p ∣ n`, write `n = p^a * h` (`a ≥ 1`, `¬ p ∣ h`), `P = p^{a-1}`.
  There exist a finite field extension `E` of `K` (`Algebra K E`, `Field E`) and `α : E`
  with `α ^ h = 1`, `α ≠ 0`, such that the map
  `x ↦ (fun j : Fin (P + 1) => α^(s' x).val * ((s' x).val.choose j : E))`
  (the coefficients of `α^{s'_x} (1 + v)^{s'_x} mod v^{P+1}`) extends to a `K`-affine map
  `V → (Fin (P + 1) → E)`.
- **§10 Affine corollary**: If `G` acts affinely on `Fin r → ZMod p` (`p` prime, `r ≥ 2`) and
  satisfies Condition (4), then `p = 2` and `r = 2` (so `|Ω| = 4`).
- **§10 Main theorem (non-degree-4 part)**: If `G ≤ Perm Ω` is primitive, has a nontrivial
  solvable normal subgroup, satisfies Condition (4), and `|Ω| ≠ 4`, then `HasFullCycle G`.
-/

namespace FullCyclesInPrefixCodes

open Equiv Equiv.Perm
open scoped Polynomial

/-! ### §9: Normalization of Condition (4) -/

/-- Normalized form of Condition (4) on `ZMod n`. -/
structure NormCond4 {Ω : Type*} (G : Subgroup (Perm Ω)) where
  n : ℕ
  neZero : NeZero n
  F : ZMod n → Ω
  s : Ω → ZMod n
  F_s : ∀ x : Ω, F (s x) = x
  has_zero : ∃ x₀ : Ω, s x₀ = 0
  s_generates : AddSubgroup.closure (Set.range s) = ⊤
  least_period : ∀ p : ZMod n, (∀ i : ZMod n, F (i + p) = F i) → p = 0
  shift_mem : ∀ t : ZMod n, ∃ g ∈ G, ∀ x : Ω, g x = F (t + s x)

/-- Every normalized Condition (4) witness satisfies `n = |Ω| * |F⁻¹(w)|` for every `w : Ω`,
hence `|Ω| ∣ n`. -/
theorem NormCond4.card_fiber {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {G : Subgroup (Perm Ω)} (C : NormCond4 G) (w : Ω) :
    letI : NeZero C.n := C.neZero
    C.n = Fintype.card Ω * (Finset.univ.filter (fun i : ZMod C.n => C.F i = w)).card := by
  have : NeZero C.n := C.neZero
  let pairs : Finset (ZMod C.n × Ω) :=
    Finset.univ.filter (fun p => C.F (p.1 + C.s p.2) = w)
  have hcount1 : pairs.card = C.n := by
    have hbij : pairs.card = (Finset.univ : Finset (ZMod C.n)).card := by
      refine Finset.card_bij (fun p _ => p.1) (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro p₁ hp₁ p₂ hp₂ heq
        simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
        obtain ⟨g, _, hg⟩ := C.shift_mem p₁.1
        have h1 : g p₁.2 = w := (hg p₁.2).trans hp₁
        have h2 : g p₂.2 = w := (hg p₂.2).trans (heq ▸ hp₂)
        exact Prod.ext heq (g.injective (h1.trans h2.symm))
      · intro t _
        obtain ⟨g, _, hg⟩ := C.shift_mem t
        refine ⟨(t, g⁻¹ w), ?_, rfl⟩
        simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and]
        have := hg (g⁻¹ w)
        simpa [Equiv.Perm.inv_def] using this.symm
    simpa [ZMod.card] using hbij
  have hcount2 : pairs.card = Fintype.card Ω * (Finset.univ.filter (fun i : ZMod C.n => C.F i = w)).card := by
    have hsum : pairs.card = ∑ x : Ω, (Finset.univ.filter (fun i : ZMod C.n => C.F (i + C.s x) = w)).card := by
      have : pairs = Finset.univ.biUnion fun x : Ω =>
          (Finset.univ.filter (fun i : ZMod C.n => C.F (i + C.s x) = w)).image (fun i => (i, x)) := by
        ext ⟨i, x⟩; simp [pairs]
      rw [this, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun x _ => ?_
        exact Finset.card_image_of_injective _ fun a b h => congrArg Prod.fst h
      · intro x₁ _ x₂ _ hne
        exact Finset.disjoint_left.mpr fun p h1 h2 => by
          obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
          obtain ⟨_, _, heq⟩ := Finset.mem_image.mp h2
          exact hne (congrArg Prod.snd heq).symm
    rw [hsum]
    have hconst : ∀ x : Ω,
        (Finset.univ.filter (fun i : ZMod C.n => C.F (i + C.s x) = w)).card =
        (Finset.univ.filter (fun i : ZMod C.n => C.F i = w)).card := fun x =>
      Finset.card_bij (fun i _ => i + C.s x)
        (fun i hi => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi)
        (fun _ _ _ _ h => add_right_cancel h)
        (fun j hj => ⟨j - C.s x, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          simpa using hj, sub_add_cancel j (C.s x)⟩)
    simp [hconst]
  exact hcount1.symm.trans hcount2

theorem NormCond4.card_dvd {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {G : Subgroup (Perm Ω)} (C : NormCond4 G) : Fintype.card Ω ∣ C.n := by
  classical
  obtain ⟨w⟩ := ‹Nonempty Ω›
  exact ⟨_, C.card_fiber w⟩

/-- **§9 Normalization**: Every `SatisfiesCond4` witness normalizes to a `NormCond4`. -/
theorem satisfiesCond4_normalize {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {G : Subgroup (Perm Ω)} (h : SatisfiesCond4 G) : Nonempty (NormCond4 G) := by
  classical
  obtain ⟨m, hm, F, s, hFs, hshift⟩ := h
  have : NeZero m := hm
  obtain ⟨x₀⟩ := ‹Nonempty Ω›
  -- Shift so `s₁ x₀ = 0`.
  let s₁ : Ω → ZMod m := fun x => s x - s x₀
  let F₁ : ZMod m → Ω := fun t => F (t + s x₀)
  have hF₁s₁ : ∀ x, F₁ (s₁ x) = x := fun x => by simp [F₁, s₁, hFs]
  have hshift₁ : ∀ t : ZMod m, ∃ g ∈ G, ∀ x, g x = F₁ (t + s₁ x) := fun t => by
    obtain ⟨g, hg, hgx⟩ := hshift t
    exact ⟨g, hg, fun x => by simp [F₁, s₁, add_assoc, hgx]⟩
  -- Restrict to the additive subgroup `H = closure (range s₁)` (which is cyclic since `ZMod m` is!).
  let H : AddSubgroup (ZMod m) := AddSubgroup.closure (Set.range s₁)
  let posMem : ℕ → Prop := fun k => 0 < k ∧ (k : ZMod m) ∈ H
  have hex_d : ∃ k, posMem k := ⟨m, NeZero.pos m, by simp [H.zero_mem]⟩
  let d := Nat.find hex_d
  have hd_spec : posMem d := Nat.find_spec hex_d
  have hd_min : ∀ k : ℕ, k < d → ¬ posMem k := fun k hk => Nat.find_min hex_d hk
  have hd_dvd_m : d ∣ m := by
    have hrem_zero : m % d = 0 := by
      by_contra hne
      have hmem : ((m % d : ℕ) : ZMod m) ∈ H := by
        have hdiv := Nat.div_add_mod m d
        have : ((m % d : ℕ) : ZMod m) = (m : ZMod m) - (m / d) • (d : ZMod m) := by
          rw [eq_sub_iff_add_eq, add_comm]
          have hc := congrArg (fun k : ℕ => (k : ZMod m)) hdiv
          rw [Nat.cast_add, Nat.cast_mul, mul_comm ((d : ℕ) : ZMod m)] at hc
          simpa [nsmul_eq_mul, mul_comm] using hc
        rw [this, ZMod.natCast_self, zero_sub]
        exact H.neg_mem (H.nsmul_mem hd_spec.2 _)
      exact hd_min (m % d) (Nat.mod_lt m hd_spec.1) ⟨Nat.pos_of_ne_zero hne, hmem⟩
    exact Nat.dvd_of_mod_eq_zero hrem_zero
  have hH_eq : ∀ z : ZMod m, z ∈ H ↔ ∃ k : ℕ, (k : ZMod m) * (d : ZMod m) = z := fun z => by
    constructor
    · intro hz
      have hrem_zero : z.val % d = 0 := by
        by_contra hne
        have hmem : ((z.val % d : ℕ) : ZMod m) ∈ H := by
          have hdiv := Nat.div_add_mod z.val d
          have : ((z.val % d : ℕ) : ZMod m) = z - (z.val / d) • (d : ZMod m) := by
            rw [eq_sub_iff_add_eq, add_comm]
            have hc := congrArg (fun k : ℕ => (k : ZMod m)) hdiv
            rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val] at hc
            simpa [nsmul_eq_mul, mul_comm] using hc
          rw [this]
          exact H.sub_mem hz (H.nsmul_mem hd_spec.2 _)
        exact hd_min (z.val % d) (Nat.mod_lt _ hd_spec.1) ⟨Nat.pos_of_ne_zero hne, hmem⟩
      refine ⟨z.val / d, ?_⟩
      have := Nat.div_add_mod z.val d
      rw [hrem_zero, add_zero] at this
      have hc := congrArg (fun k : ℕ => (k : ZMod m)) this
      simpa [ZMod.natCast_zmod_val, mul_comm] using hc
    · rintro ⟨k, rfl⟩
      simpa [nsmul_eq_mul] using H.nsmul_mem hd_spec.2 k
  -- Define `q = m / d > 0`, `F₂ : ZMod q → Ω` by `F₂ t = F₁ (t.val * d)`.
  let q := m / d
  have hdq : d * q = m := Nat.mul_div_cancel' hd_dvd_m
  have hq_pos : 0 < q := by
    by_contra h0
    have : q = 0 := Nat.eq_zero_of_not_pos h0
    rw [this, mul_zero] at hdq; exact NeZero.ne m hdq.symm
  have : NeZero q := ⟨hq_pos.ne'⟩
  -- Least positive period `n` of `F₂` in `ZMod q` (must divide `q`!).
  let F₂ : ZMod q → Ω := fun t => F₁ ((t.val : ZMod m) * (d : ZMod m))
  have hF₂_add : ∀ t₁ t₂ : ZMod q,
      F₂ (t₁ + t₂) = F₁ ((t₁.val : ZMod m) * d + (t₂.val : ZMod m) * d) := fun t₁ t₂ => by
    dsimp [F₂]
    congr 1
    have hval : (t₁ + t₂).val = (t₁.val + t₂.val) % q := ZMod.val_add t₁ t₂
    rw [hval]
    have hdiv := Nat.div_add_mod (t₁.val + t₂.val) q
    have hmul : (q * ((t₁.val + t₂.val) / q) + (t₁.val + t₂.val) % q) * d =
        m * ((t₁.val + t₂.val) / q) + ((t₁.val + t₂.val) % q) * d := by
      calc _ = (q * d) * ((t₁.val + t₂.val) / q) + ((t₁.val + t₂.val) % q) * d := by ring
        _ = m * ((t₁.val + t₂.val) / q) + ((t₁.val + t₂.val) % q) * d := by rw [mul_comm q d, hdq]
    have h1 : (t₁.val + t₂.val) * d = m * ((t₁.val + t₂.val) / q) + ((t₁.val + t₂.val) % q) * d := by
      conv_lhs => rw [← hdiv]
      exact hmul
    have hc := congrArg (fun k : ℕ => (k : ZMod m)) h1
    rw [Nat.cast_mul, Nat.cast_add, add_mul, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self,
      zero_mul, zero_add, Nat.cast_mul] at hc
    exact hc.symm
  let perPred : ℕ → Prop := fun k => 0 < k ∧ ∀ i : ZMod q, F₂ (i + (k : ZMod q)) = F₂ i
  have hex_n : ∃ k, perPred k := ⟨q, hq_pos, fun i => by simp⟩
  let n := Nat.find hex_n
  have hn_spec : perPred n := Nat.find_spec hex_n
  have hn_min : ∀ k : ℕ, k < n → ¬ perPred k := fun k hk => Nat.find_min hex_n hk
  have : NeZero n := ⟨hn_spec.1.ne'⟩
  have hn_dvd_q : n ∣ q := by
    have hrem : q % n = 0 := by
      by_contra hne
      have hper : ∀ i : ZMod q, F₂ (i + ((q % n : ℕ) : ZMod q)) = F₂ i := fun i => by
        have hdiv := Nat.div_add_mod q n
        have hstep : ∀ k : ℕ, ∀ j : ZMod q, F₂ (j + (k * n : ℕ)) = F₂ j := fun k => by
          induction k with
          | zero => intro j; simp
          | succ k ih =>
            intro j
            rw [show (k + 1) * n = k * n + n by ring, Nat.cast_add, ← add_assoc,
              hn_spec.2, ih]
        have := hstep (q / n) (i + ((q % n : ℕ) : ZMod q))
        have heq : (i + ((q % n : ℕ) : ZMod q)) + ((q / n * n : ℕ) : ZMod q) = i := by
          rw [add_assoc, ← Nat.cast_add, add_comm (q % n), mul_comm (q / n) n, hdiv,
            ZMod.natCast_self, add_zero]
        rw [heq] at this
        exact this.symm
      exact hn_min (q % n) (Nat.mod_lt q hn_spec.1) ⟨Nat.pos_of_ne_zero hne, hper⟩
    exact Nat.dvd_of_mod_eq_zero hrem
  -- Define `F₃ : ZMod n → Ω` and `s₃ : Ω → ZMod n`.
  let F₃ : ZMod n → Ω := fun t => F₂ (t.val : ZMod q)
  have hF₃_add : ∀ t₁ t₂ : ZMod n, F₃ (t₁ + t₂) = F₂ ((t₁.val : ZMod q) + (t₂.val : ZMod q)) := fun t₁ t₂ => by
    dsimp [F₃]
    rw [ZMod.val_add]
    have hdiv := Nat.div_add_mod (t₁.val + t₂.val) n
    have hstep : ∀ k : ℕ, ∀ j : ZMod q, F₂ (j + (k * n : ℕ)) = F₂ j := fun k => by
      induction k with
      | zero => intro j; simp
      | succ k ih =>
        intro j
        rw [show (k + 1) * n = k * n + n by ring, Nat.cast_add, ← add_assoc,
          hn_spec.2, ih]
    conv_rhs => rw [← Nat.cast_add, ← hdiv, Nat.cast_add, add_comm, mul_comm n, hstep]
  have hs₂_ex : ∀ x : Ω, ∃ k : ℕ, (k : ZMod m) * d = s₁ x := fun x =>
    (hH_eq (s₁ x)).mp (AddSubgroup.subset_closure ⟨x, rfl⟩)
  let s₂ : Ω → ZMod q := fun x => ((Classical.choose (hs₂_ex x) : ℕ) : ZMod q)
  let s₃ : Ω → ZMod n := fun x => ((s₂ x).val : ZMod n)
  have hF₂_s₂ : ∀ x : Ω, F₂ (s₂ x) = x := fun x => by
    dsimp [F₂, s₂]
    have hk := Classical.choose_spec (hs₂_ex x)
    have hdiv := Nat.div_add_mod (Classical.choose (hs₂_ex x)) q
    have hmul : (((Classical.choose (hs₂_ex x)) % q : ℕ) : ZMod m) * (d : ZMod m) =
        ((Classical.choose (hs₂_ex x) : ℕ) : ZMod m) * (d : ZMod m) := by
      have hc := congrArg (fun t : ℕ => (t : ZMod m) * (d : ZMod m)) hdiv
      have hqm : (q : ZMod m) * (d : ZMod m) = 0 := by
        rw [← Nat.cast_mul, mul_comm, hdq, ZMod.natCast_self]
      have hmul0 : (q : ZMod m) * ((Classical.choose (hs₂_ex x) / q : ℕ) : ZMod m) * (d : ZMod m) = 0 := by
        calc _ = (Classical.choose (hs₂_ex x) / q : ℕ) * ((q : ZMod m) * (d : ZMod m)) := by ring
          _ = 0 := by rw [hqm, mul_zero]
      rw [Nat.cast_add, Nat.cast_mul, add_mul, hmul0, zero_add] at hc
      exact hc
    rw [ZMod.val_natCast, hmul, hk, hF₁s₁]
  refine ⟨{
    n := n
    neZero := inferInstance
    F := F₃
    s := s₃
    F_s := fun x => by
      dsimp [F₃, s₃]
      rw [ZMod.val_natCast]
      have hdiv := Nat.div_add_mod (s₂ x).val n
      have hstep : ∀ k : ℕ, ∀ j : ZMod q, F₂ (j + (k * n : ℕ)) = F₂ j := fun k => by
        induction k with
        | zero => intro j; simp
        | succ k ih =>
          intro j
          rw [show (k + 1) * n = k * n + n by ring, Nat.cast_add, ← add_assoc, hn_spec.2, ih]
      have : F₂ (((s₂ x).val % n : ℕ) : ZMod q) = F₂ (s₂ x) := by
        conv_rhs => rw [← ZMod.natCast_zmod_val (s₂ x), ← hdiv, Nat.cast_add, add_comm,
          mul_comm n, hstep]
      rw [this, hF₂_s₂]
    has_zero := ⟨x₀, by
      dsimp [s₃, s₂]
      have h0 : ((Classical.choose (hs₂_ex x₀) : ℕ) : ZMod m) * (d : ZMod m) = 0 :=
        (Classical.choose_spec (hs₂_ex x₀)).trans (sub_self _)
      have hdvd_k : q ∣ Classical.choose (hs₂_ex x₀) := by
        have hm_dvd : m ∣ Classical.choose (hs₂_ex x₀) * d := by
          rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul]; exact h0
        have hm_dvd' : q * d ∣ Classical.choose (hs₂_ex x₀) * d := by
          rw [mul_comm q d, hdq]; exact hm_dvd
        exact Nat.dvd_of_mul_dvd_mul_right hd_spec.1 hm_dvd'
      change ((((Classical.choose (hs₂_ex x₀) : ℕ) : ZMod q).val : ℕ) : ZMod n) = 0
      have h0q : ((Classical.choose (hs₂_ex x₀) : ℕ) : ZMod q) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).mpr hdvd_k
      rw [h0q, ZMod.val_zero, Nat.cast_zero]⟩
    s_generates := by
      -- Since `s₂` generates `ZMod q` (as `s₁` generates `H = d · ZMod q`), its image mod `n` generates `ZMod n`.
      have hgen_q : AddSubgroup.closure (Set.range s₂) = ⊤ := by
        rw [eq_top_iff]
        intro t _
        have ht_in_H : (t.val : ZMod m) * (d : ZMod m) ∈ H := (hH_eq _).mpr ⟨t.val, rfl⟩
        have hqm : (q : ZMod m) * (d : ZMod m) = 0 := by
          rw [← Nat.cast_mul, mul_comm, hdq, ZMod.natCast_self]
        let φ : ZMod q →+ ZMod m :=
          { toFun := fun u => (u.val : ZMod m) * (d : ZMod m)
            map_zero' := by simp
            map_add' := fun u v => by
              have hval := ZMod.val_add u v
              rw [hval]
              have hdiv := Nat.div_add_mod (u.val + v.val) q
              have hc := congrArg (fun k : ℕ => (k : ZMod m) * (d : ZMod m)) hdiv
              have hmul0 : (q : ZMod m) * (((u.val + v.val) / q : ℕ) : ZMod m) * (d : ZMod m) = 0 := by
                calc _ = ((u.val + v.val) / q : ℕ) * ((q : ZMod m) * (d : ZMod m)) := by ring
                  _ = 0 := by rw [hqm, mul_zero]
              rw [Nat.cast_add, Nat.cast_mul, add_mul, hmul0, zero_add, Nat.cast_add, add_mul] at hc
              exact hc }
        have hφ_inj : Function.Injective φ := fun u v huv => by
          have hab : (u.val : ZMod m) * (d : ZMod m) = (v.val : ZMod m) * (d : ZMod m) := huv
          have heq : u.val = v.val := by
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hlt
            · have hdvd' : m ∣ (v.val - u.val) * d := by
                rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, Nat.cast_sub hlt.le, sub_mul, hab, sub_self]
              rw [← hdq] at hdvd'
              have : q ∣ v.val - u.val := Nat.dvd_of_mul_dvd_mul_right hd_spec.1 (by rwa [mul_comm q d])
              have := Nat.le_of_dvd (by omega) this; have := v.val_lt; omega
            · have hdvd' : m ∣ (u.val - v.val) * d := by
                rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, Nat.cast_sub hlt.le, sub_mul, hab, sub_self]
              rw [← hdq] at hdvd'
              have : q ∣ u.val - v.val := Nat.dvd_of_mul_dvd_mul_right hd_spec.1 (by rwa [mul_comm q d])
              have := Nat.le_of_dvd (by omega) this; have := u.val_lt; omega
          exact ZMod.val_injective q heq
        have hφ_s₂ : ∀ x : Ω, φ (s₂ x) = s₁ x := fun x => by
          dsimp [φ, s₂]
          have hk := Classical.choose_spec (hs₂_ex x)
          rw [ZMod.val_natCast]
          have hdiv := Nat.div_add_mod (Classical.choose (hs₂_ex x)) q
          have hc := congrArg (fun k : ℕ => (k : ZMod m) * (d : ZMod m)) hdiv
          have hmul0 : (q : ZMod m) * ((Classical.choose (hs₂_ex x) / q : ℕ) : ZMod m) * (d : ZMod m) = 0 := by
            calc _ = (Classical.choose (hs₂_ex x) / q : ℕ) * ((q : ZMod m) * (d : ZMod m)) := by ring
              _ = 0 := by rw [hqm, mul_zero]
          rw [Nat.cast_add, Nat.cast_mul, add_mul, hmul0, zero_add] at hc
          exact hc.trans hk
        have hmap_le : (AddSubgroup.closure (Set.range s₂)).map φ = H := by
          rw [AddMonoidHom.map_closure]
          congr 1; ext z
          constructor
          · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
            exact ⟨x, (hφ_s₂ x).symm⟩
          · rintro ⟨x, rfl⟩
            exact ⟨s₂ x, ⟨x, rfl⟩, hφ_s₂ x⟩
        have : φ t ∈ (AddSubgroup.closure (Set.range s₂)).map φ := hmap_le ▸ ht_in_H
        obtain ⟨u, hu, hφu⟩ := this
        exact hφ_inj hφu ▸ hu
      let π : ZMod q →+ ZMod n := (ZMod.castHom hn_dvd_q (ZMod n)).toAddMonoidHom
      rw [eq_top_iff]
      intro z _
      have hz_surj : π (z.val : ZMod q) = z := by
        change (ZMod.castHom hn_dvd_q (ZMod n)) (z.val : ZMod q) = z
        rw [map_natCast, ZMod.natCast_zmod_val]
      have hgen_n : (AddSubgroup.closure (Set.range s₂)).map π = AddSubgroup.closure (Set.range s₃) := by
        rw [AddMonoidHom.map_closure]
        congr 1; ext u; simp only [Set.mem_image, Set.mem_range, s₃]
        constructor
        · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
          exact ⟨x, by
            change ((s₂ x).val : ZMod n) = (ZMod.castHom hn_dvd_q (ZMod n)) (s₂ x)
            rw [← ZMod.natCast_zmod_val (s₂ x), map_natCast, ZMod.natCast_zmod_val]⟩
        · rintro ⟨x, rfl⟩
          exact ⟨s₂ x, ⟨x, rfl⟩, by
            change (ZMod.castHom hn_dvd_q (ZMod n)) (s₂ x) = ((s₂ x).val : ZMod n)
            conv_lhs => rw [← ZMod.natCast_zmod_val (s₂ x)]
            rw [map_natCast]⟩
      rw [← hgen_n, hgen_q]
      exact ⟨(z.val : ZMod q), AddSubgroup.mem_top _, hz_surj⟩
    least_period := fun p hp => by
      by_contra hne
      have hp_pos : 0 < p.val := ZMod.val_pos.mpr hne
      have hp_lt : p.val < n := p.val_lt
      have hper : ∀ i : ZMod q, F₂ (i + (p.val : ZMod q)) = F₂ i := fun i => by
        have hstep : ∀ k : ℕ, ∀ j : ZMod q, F₂ (j + (k * n : ℕ)) = F₂ j := fun k => by
          induction k with
          | zero => intro j; simp
          | succ k ih =>
            intro j
            rw [show (k + 1) * n = k * n + n by ring, Nat.cast_add, ← add_assoc, hn_spec.2, ih]
        have hF₃_i : F₃ (i.val : ZMod n) = F₂ i := by
          dsimp [F₃]; rw [ZMod.val_natCast]
          conv_rhs => rw [← ZMod.natCast_zmod_val i, ← Nat.div_add_mod i.val n,
            Nat.cast_add, add_comm, mul_comm n, hstep]
        have hF₃_ip : F₃ ((i.val : ZMod n) + p) = F₂ (i + (p.val : ZMod q)) := by
          rw [hF₃_add, ZMod.val_natCast]
          conv_rhs =>
            rw [← ZMod.natCast_zmod_val i, ← Nat.div_add_mod i.val n,
              show ((n * (i.val / n) + i.val % n : ℕ) : ZMod q) + (p.val : ZMod q) =
                (((i.val % n : ℕ) : ZMod q) + (p.val : ZMod q)) + ((i.val / n * n : ℕ) : ZMod q) by
                push_cast; ring,
              hstep]
        rw [← hF₃_ip, hp (i.val : ZMod n), hF₃_i]
      exact hn_min p.val hp_lt ⟨hp_pos, hper⟩
    shift_mem := fun t => by
      obtain ⟨g, hg, hgx⟩ := hshift₁ ((t.val : ZMod m) * (d : ZMod m))
      refine ⟨g, hg, fun x => ?_⟩
      rw [hgx x, hF₃_add t (s₃ x)]
      have hstep : ∀ k : ℕ, ∀ j : ZMod q, F₂ (j + (k * n : ℕ)) = F₂ j := fun k => by
        induction k with
        | zero => intro j; simp
        | succ k ih =>
          intro j
          rw [show (k + 1) * n = k * n + n by ring, Nat.cast_add, ← add_assoc, hn_spec.2, ih]
      have hper : F₂ ((t.val : ZMod q) + ((s₃ x).val : ZMod q)) = F₂ ((t.val : ZMod q) + s₂ x) := by
        dsimp [s₃]
        rw [ZMod.val_natCast]
        conv_rhs => rw [← ZMod.natCast_zmod_val (s₂ x), ← Nat.div_add_mod (s₂ x).val n,
          Nat.cast_add,
          show (t.val : ZMod q) + ((n * ((s₂ x).val / n) : ℕ) + ((s₂ x).val % n : ℕ)) =
            ((t.val : ZMod q) + ((s₂ x).val % n : ℕ)) + (((s₂ x).val / n * n : ℕ) : ZMod q) by
            push_cast; ring,
          hstep]
      rw [hper, hF₂_add]
      congr 1
      have hqm : (q : ZMod m) * (d : ZMod m) = 0 := by
        rw [← Nat.cast_mul, mul_comm, hdq, ZMod.natCast_self]
      have h1 : (((t.val : ZMod q).val : ZMod m) * (d : ZMod m)) = (t.val : ZMod m) * (d : ZMod m) := by
        rw [ZMod.val_natCast]
        have hdiv := Nat.div_add_mod t.val q
        have hc := congrArg (fun k : ℕ => (k : ZMod m) * (d : ZMod m)) hdiv
        have hmul0 : (q : ZMod m) * ((t.val / q : ℕ) : ZMod m) * (d : ZMod m) = 0 := by
          calc _ = (t.val / q : ℕ) * ((q : ZMod m) * (d : ZMod m)) := by ring
            _ = 0 := by rw [hqm, mul_zero]
        rw [Nat.cast_add, Nat.cast_mul, add_mul, hmul0, zero_add] at hc
        exact hc
      have h2 : (((s₂ x).val : ZMod m) * (d : ZMod m)) = s₁ x := by
        dsimp [s₂]
        have hk := Classical.choose_spec (hs₂_ex x)
        rw [ZMod.val_natCast]
        have hdiv := Nat.div_add_mod (Classical.choose (hs₂_ex x)) q
        have hc := congrArg (fun k : ℕ => (k : ZMod m) * (d : ZMod m)) hdiv
        have hmul0 : (q : ZMod m) * ((Classical.choose (hs₂_ex x) / q : ℕ) : ZMod m) * (d : ZMod m) = 0 := by
          calc _ = (Classical.choose (hs₂_ex x) / q : ℕ) * ((q : ZMod m) * (d : ZMod m)) := by ring
            _ = 0 := by rw [hqm, mul_zero]
        rw [Nat.cast_add, Nat.cast_mul, add_mul, hmul0, zero_add] at hc
        exact hc.trans hk
      rw [h1, h2]
  }⟩

/-! ### §9: Affine test (5) -/

/-- A map `f : V → M` between `K`-modules is `K`-affine if `f v = L v + c`. -/
def IsAffineMap (K : Type*) [Semiring K] {V M : Type*}
    [AddCommMonoid V] [Module K V] [AddCommMonoid M] [Module K M] (f : V → M) : Prop :=
  ∃ (L : V →ₗ[K] M) (c : M), ∀ v : V, f v = L v + c

/-- Helper: `f` is `K`-affine iff it restricts from a linear map plus constant. -/
theorem IsAffineMap.comp_linear {K V M N : Type*} [Semiring K]
    [AddCommMonoid V] [Module K V] [AddCommMonoid M] [Module K M] [AddCommMonoid N] [Module K N]
    {f : V → M} (hf : IsAffineMap K f) (T : M →ₗ[K] N) :
    IsAffineMap K (fun v => T (f v)) := by
  obtain ⟨L, c, hL⟩ := hf
  exact ⟨T.comp L, T c, fun v => by dsimp only; rw [hL v, map_add]; rfl⟩

/-- **§9 Affine test (5)**: Let `K` be a finite field of prime characteristic `p`, `V` a
`K`-vector space, and `ι : Ω → V` an injection such that every `g ∈ G` extends to a `K`-affine
map `V → V`. If `C : NormCond4 G` with `C.n = p ^ a * h` (`a ≥ 1`, `¬ p ∣ h`), let `P = p ^ (a - 1)`.
Then there exist a field extension `E` of `K` and `α : E` (`α ≠ 0`, `α ^ h = 1`) such that
`x ↦ (fun j : Fin (P + 1) => α ^ (C.s x).val * ((C.s x).val.choose j.val : E))`
extends to a `K`-affine map `V → (Fin (P + 1) → E)`. -/
theorem affine_test_mod_vP_succ.{uK, uV, uΩ} {K : Type uK} {V : Type uV} {Ω : Type uΩ}
    [Field K] [Fintype K] [AddCommGroup V] [Module K V]
    [Fintype Ω] [DecidableEq Ω]
    {G : Subgroup (Perm Ω)} (C : NormCond4 G)
    (ι : Ω → V) (hι : Function.Injective ι)
    (haff : ∀ g ∈ G, ∃ (L : V →ₗ[K] V) (c : V), ∀ x : Ω, ι (g x) = L (ι x) + c)
    {p a h : ℕ} (hp : p.Prime) [CharP K p] (ha : 1 ≤ a) (hndvd : ¬ p ∣ h)
    (hn : C.n = p ^ a * h) :
    letI : NeZero C.n := C.neZero
    let P := p ^ (a - 1)
    ∃ (E : Type uK) (_ : Field E) (_ : Algebra K E) (α : E),
      α ≠ 0 ∧ α ^ h = 1 ∧
      ∃ (L : V →ₗ[K] (Fin (P + 1) → E)) (c : Fin (P + 1) → E),
        ∀ (x : Ω) (j : Fin (P + 1)),
          L (ι x) j + c j = α ^ (C.s x).val * (((C.s x).val.choose j.val : ℕ) : E) := by
  have : NeZero C.n := C.neZero
  let P := p ^ (a - 1)
  have hP_pos : 0 < P := pow_pos hp.pos _
  have hP_mul : P * p = p ^ a := by
    rw [show P = p ^ (a - 1) from rfl, ← pow_succ, show a - 1 + 1 = a by omega]
  have hn_div : C.n / p = P * h := by
    rw [hn, show p ^ a * h = (P * h) * p by rw [← hP_mul]; ring, Nat.mul_div_cancel _ hp.pos]
  -- Shift operator `S` on `ZMod C.n → V`.
  let S_lin : (ZMod C.n → V) →ₗ[K] (ZMod C.n → V) :=
    { toFun := fun f i => f (i + 1)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hS_pow : ∀ (k : ℕ) (f : ZMod C.n → V) (i : ZMod C.n),
      (S_lin ^ k) f i = f (i + (k : ZMod C.n)) := fun k => by
    induction k with
    | zero => intro f i; simp
    | succ k ih =>
      intro f i
      rw [pow_succ', mul_apply_eq_comp]
      change (S_lin ^ k) f (i + 1) = f (i + ((k + 1 : ℕ) : ZMod C.n))
      rw [ih]; congr 1; push_cast; ring
  let f₀ : ZMod C.n → V := fun i => ι (C.F i)
  let ev : K[X] →ₗ[K] (ZMod C.n → V) :=
    { toFun := fun L => Polynomial.aeval S_lin L f₀
      map_add' := fun L₁ L₂ => by simp [map_add]
      map_smul' := fun r L => by simp [map_smul] }
  let I : Ideal K[X] :=
    { carrier := {L | ev L = 0}
      zero_mem' := map_zero ev
      add_mem' := fun {x y} hx hy => by change ev (x + y) = 0; rw [map_add, hx, hy, add_zero]
      smul_mem' := fun r L hL => by
        change ev (r * L) = 0
        dsimp [ev]
        rw [map_mul, mul_apply_eq_comp, show (Polynomial.aeval S_lin L) f₀ = 0 from hL, map_zero] }
  have hXn_mem : (Polynomial.X ^ C.n - 1 : K[X]) ∈ I := by
    change ev (Polynomial.X ^ C.n - 1) = 0
    funext i
    simp [ev, map_sub, map_pow, hS_pow]
  have hI_ne : I ≠ ⊥ := fun hbot => by
    have : (Polynomial.X ^ C.n - Polynomial.C (1 : K) : K[X]) = 0 := by
      rw [Polynomial.C_1]; rwa [hbot, Ideal.mem_bot] at hXn_mem
    have hdeg := congrArg Polynomial.natDegree this
    have hn_pos : 0 < C.n := NeZero.pos C.n
    rw [Polynomial.natDegree_X_pow_sub_C, Polynomial.natDegree_zero] at hdeg
    omega
  -- Generator `Q` of the principal ideal `I`.
  obtain ⟨Q₀, hQ₀⟩ := (IsPrincipalIdealRing.principal I).principal
  have hQ₀_ne : Q₀ ≠ 0 := fun h0 => by
    apply hI_ne; rw [hQ₀, h0, Ideal.submodule_span_eq, Ideal.span_singleton_zero]
  let Q : K[X] := Q₀ * Polynomial.C Q₀.leadingCoeff⁻¹
  have hQ_monic : Q.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      mul_inv_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hQ₀_ne)]
  have hI_eq : I = Ideal.span {Q} := by
    rw [hQ₀, Ideal.submodule_span_eq]
    have hne : Q₀.leadingCoeff⁻¹ ≠ 0 := inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hQ₀_ne)
    apply le_antisymm
    · rw [Ideal.span_singleton_le_span_singleton]
      exact ⟨Polynomial.C Q₀.leadingCoeff, by
        dsimp [Q]; rw [mul_assoc, ← map_mul, inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hQ₀_ne),
          map_one, mul_one]⟩
    · rw [Ideal.span_singleton_le_span_singleton]
      exact ⟨Polynomial.C Q₀.leadingCoeff⁻¹, rfl⟩
  have hQ_dvd_iff : ∀ L : K[X], ev L = 0 ↔ Q ∣ L := fun L => by
    change L ∈ I ↔ Q ∣ L
    rw [hI_eq, Ideal.mem_span_singleton]
  have hQ_dvd_n : Q ∣ (Polynomial.X ^ C.n - 1 : K[X]) := (hQ_dvd_iff _).mp hXn_mem
  have hQ_not_dvd_div : ¬ (Q ∣ (Polynomial.X ^ (C.n / p) - 1 : K[X])) := by
    intro hdvd
    have h0 := (hQ_dvd_iff _).mpr hdvd
    have hper : ∀ i : ZMod C.n, C.F (i + ((C.n / p : ℕ) : ZMod C.n)) = C.F i := fun i => by
      have hi := congrFun h0 i
      simp [ev, map_sub, map_pow, hS_pow] at hi
      exact hι (sub_eq_zero.mp hi)
    have hzero := C.least_period ((C.n / p : ℕ) : ZMod C.n) hper
    have hdiv_dvd := (ZMod.natCast_eq_zero_iff (C.n / p) C.n).mp hzero
    have hpos_div : 0 < C.n / p := by rw [hn_div]; exact Nat.mul_pos hP_pos (Nat.pos_of_ne_zero (fun h0 => hndvd (by simp [h0])))
    have hle := Nat.le_of_dvd hpos_div hdiv_dvd
    have hlt : C.n / p < C.n := Nat.div_lt_self (NeZero.pos C.n) hp.one_lt
    omega
  have : Fact p.Prime := ⟨hp⟩
  -- Linear map `Ψ : K[X] ⧸ span {Q} →ₗ[K] (ZMod C.n → V)` is injective, hence has a left inverse!
  let Ψ : (K[X] ⧸ Ideal.span {Q}) →ₗ[K] (ZMod C.n → V) :=
    Submodule.liftQ ((Ideal.span {Q}).restrictScalars K) ev (fun L hL => by
      change ev L = 0
      exact (hQ_dvd_iff L).mpr (Ideal.mem_span_singleton.mp hL))
  have hΨ_inj : Function.Injective Ψ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro q hq
    induction q using Submodule.Quotient.induction_on with
    | H L =>
      rw [LinearMap.mem_ker] at hq
      have h0 : ev L = 0 := hq
      have hd : Q ∣ L := (hQ_dvd_iff L).mp h0
      exact (Submodule.Quotient.mk_eq_zero _).mpr (Ideal.mem_span_singleton.mpr hd)
  obtain ⟨Λ, hΛ⟩ := Ψ.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hΨ_inj)
  -- Express `mk (X ^ (C.s x).val)` as a `K`-affine map of `ι x`!
  have hshift_aff : ∀ i : ZMod C.n, ∃ (L : V →ₗ[K] V) (c : V),
      ∀ x : Ω, ι (C.F (i + C.s x)) = L (ι x) + c := fun i => by
    obtain ⟨g, hg, hgx⟩ := C.shift_mem i
    obtain ⟨L, c, hLc⟩ := haff g hg
    exact ⟨L, c, fun x => by rw [← hgx x, hLc x]⟩
  let L_i : ZMod C.n → (V →ₗ[K] V) := fun i => Classical.choose (hshift_aff i)
  let c_i : ZMod C.n → V := fun i => Classical.choose (Classical.choose_spec (hshift_aff i))
  have hLc_i : ∀ (i : ZMod C.n) (x : Ω), ι (C.F (i + C.s x)) = L_i i (ι x) + c_i i :=
    fun i => Classical.choose_spec (Classical.choose_spec (hshift_aff i))
  let L_all : V →ₗ[K] (ZMod C.n → V) := LinearMap.pi L_i
  have hmk_aff : ∀ x : Ω,
      Ideal.Quotient.mk (Ideal.span {Q}) (Polynomial.X ^ (C.s x).val) =
      (Λ.comp L_all) (ι x) + Λ c_i := fun x => by
    have hev_eq : Ψ (Ideal.Quotient.mk (Ideal.span {Q}) (Polynomial.X ^ (C.s x).val)) =
        L_all (ι x) + c_i := by
      funext i
      change (Polynomial.aeval S_lin (Polynomial.X ^ (C.s x).val) f₀) i = L_i i (ι x) + c_i i
      rw [map_pow, Polynomial.aeval_X, hS_pow, ZMod.natCast_zmod_val]
      exact hLc_i i x
    have := congrArg Λ hev_eq
    rw [map_add] at this
    have hleft : Λ (Ψ (Ideal.Quotient.mk (Ideal.span {Q}) (Polynomial.X ^ (C.s x).val))) =
        Ideal.Quotient.mk (Ideal.span {Q}) (Polynomial.X ^ (C.s x).val) :=
      LinearMap.congr_fun hΛ _
    rwa [hleft] at this
  -- Work in the splitting field `E` of `X ^ C.n - 1` over `K`.
  let f_n : K[X] := Polynomial.X ^ C.n - 1
  let E : Type uK := f_n.SplittingField
  have : CharP E p := charP_of_injective_algebraMap (algebraMap K E).injective p
  have hsplits_n : (f_n.map (algebraMap K E)).Splits := Polynomial.SplittingField.splits f_n
  let QE : E[X] := Q.map (algebraMap K E)
  have hQE_monic : QE.Monic := hQ_monic.map _
  have hQE_dvd_n : QE ∣ (Polynomial.X ^ C.n - 1 : E[X]) := by
    have := Polynomial.map_dvd (algebraMap K E) hQ_dvd_n
    simpa [QE, Polynomial.map_sub, Polynomial.map_pow] using this
  have hfn_ne : f_n.map (algebraMap K E) ≠ 0 := by
    dsimp only [f_n]
    rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one, ← Polynomial.C_1]
    exact Polynomial.X_pow_sub_C_ne_zero (NeZero.pos C.n) (1 : E)
  have hQE_dvd_fn : QE ∣ f_n.map (algebraMap K E) := by
    simpa [f_n, Polynomial.map_sub, Polynomial.map_pow] using hQE_dvd_n
  have hsplits_Q : QE.Splits := hsplits_n.of_dvd hfn_ne hQE_dvd_fn
  -- Factor `X ^ C.n - 1 = (X ^ h - 1) ^ (p ^ a)` and `X ^ (C.n / p) - 1 = (X ^ h - 1) ^ P` in `E[X]`.
  have hXh_eq : (Polynomial.X ^ C.n - 1 : E[X]) = (Polynomial.X ^ h - 1 : E[X]) ^ (p ^ a) := by
    rw [hn, mul_comm (p ^ a) h, pow_mul, sub_pow_char_pow, one_pow]
  have hXh_div_eq : (Polynomial.X ^ (C.n / p) - 1 : E[X]) = (Polynomial.X ^ h - 1 : E[X]) ^ P := by
    rw [hn_div, mul_comm P h, pow_mul, sub_pow_char_pow, one_pow]
  have hh_pos : 0 < h := Nat.pos_of_ne_zero (fun h0 => hndvd (by simp [h0]))
  have hXh_ne : (Polynomial.X ^ h - 1 : E[X]) ≠ 0 := by
    rw [← Polynomial.C_1]; exact Polynomial.X_pow_sub_C_ne_zero hh_pos (1 : E)
  have hXh_sep : (Polynomial.X ^ h - 1 : E[X]).Separable := by
    have hch : (h : E) ≠ 0 := fun h0 => hndvd ((CharP.cast_eq_zero_iff E p h).mp h0)
    rw [Polynomial.Separable, Polynomial.derivative_sub, Polynomial.derivative_X_pow,
      Polynomial.derivative_one, sub_zero]
    refine ⟨-1, Polynomial.C (h : E)⁻¹ * Polynomial.X, ?_⟩
    calc -1 * (Polynomial.X ^ h - 1) + Polynomial.C (h : E)⁻¹ * Polynomial.X * (Polynomial.C (h : E) * Polynomial.X ^ (h - 1))
        = 1 - Polynomial.X ^ h + (Polynomial.C ((h : E)⁻¹ * (h : E))) * (Polynomial.X * Polynomial.X ^ (h - 1)) := by
            rw [map_mul]; ring
      _ = 1 - Polynomial.X ^ h + Polynomial.X ^ h := by
            rw [inv_mul_cancel₀ hch, map_one, one_mul, ← pow_succ', show h - 1 + 1 = h by omega]
      _ = 1 := by ring
  classical
  -- Helper: `(X - C α) ^ k ∣ f ↔ k ≤ f.rootMultiplicity α` (for `f ≠ 0`).
  have hmult_dvd : ∀ {f : E[X]} {α : E} {k : ℕ}, f ≠ 0 →
      ((Polynomial.X - Polynomial.C α) ^ k ∣ f ↔ k ≤ f.rootMultiplicity α) :=
    fun {_ _ _} hf => (Polynomial.le_rootMultiplicity_iff hf).symm
  -- Some root `α` of `QE` has multiplicity `≥ P + 1`!
  have hex_root : ∃ α : E, α ≠ 0 ∧ α ^ h = 1 ∧ (Polynomial.X - Polynomial.C α) ^ (P + 1) ∣ QE := by
    by_contra hall
    push Not at hall
    have hQE_dvd_div : QE ∣ (Polynomial.X ^ (C.n / p) - 1 : E[X]) := by
      have hprod_Q : QE = (QE.roots.map fun a => Polynomial.X - Polynomial.C a).prod := by
        simpa [hQE_monic.leadingCoeff] using hsplits_Q.eq_prod_roots
      have hdiv_mon : (Polynomial.X ^ (C.n / p) - 1 : E[X]).Monic := by
        have hpos_div : C.n / p ≠ 0 := by rw [hn_div]; exact (Nat.mul_pos hP_pos hh_pos).ne'
        have := Polynomial.monic_X_pow_sub_C (1 : E) hpos_div
        rwa [Polynomial.C_1] at this
      have hsplits_h : (Polynomial.X ^ h - 1 : E[X]).Splits :=
        hsplits_n.of_dvd hfn_ne (by
          have h1 : (Polynomial.X ^ h - 1 : E[X]) ∣ (Polynomial.X ^ C.n - 1 : E[X]) := by
            rw [hXh_eq]; exact dvd_pow_self _ (pow_pos hp.pos a).ne'
          simpa [f_n, Polynomial.map_sub, Polynomial.map_pow] using h1)
      have hsplits_div : (Polynomial.X ^ (C.n / p) - 1 : E[X]).Splits := by
        rw [hXh_div_eq]; exact hsplits_h.pow P
      have hprod_div : (Polynomial.X ^ (C.n / p) - 1 : E[X]) =
          ((Polynomial.X ^ (C.n / p) - 1 : E[X]).roots.map fun a => Polynomial.X - Polynomial.C a).prod := by
        simpa [hdiv_mon.leadingCoeff] using hsplits_div.eq_prod_roots
      rw [hprod_Q, hprod_div]
      refine Multiset.prod_dvd_prod_of_le (Multiset.map_le_map ?_)
      rw [Multiset.le_iff_count]; intro α
      by_cases hmem : α ∈ QE.roots
      · have hroot_Q : Polynomial.IsRoot QE α := (Polynomial.mem_roots hQE_monic.ne_zero).mp hmem
        have hroot_n : Polynomial.IsRoot ((Polynomial.X ^ h - 1 : E[X]) ^ (p ^ a)) α := by
          obtain ⟨r, hr⟩ := hQE_dvd_n
          rw [← hXh_eq, hr, Polynomial.IsRoot.def, Polynomial.eval_mul, hroot_Q.eq_zero, zero_mul]
        have hroot_h : Polynomial.IsRoot (Polynomial.X ^ h - 1 : E[X]) α := by
          have : (α ^ h - 1) ^ (p ^ a) = 0 := by simpa [Polynomial.IsRoot] using hroot_n
          simpa [Polynomial.IsRoot] using eq_zero_of_pow_eq_zero this
        have hα_pow : α ^ h = 1 := sub_eq_zero.mp (by simpa [Polynomial.IsRoot] using hroot_h)
        have hα_ne : α ≠ 0 := fun h0 => by
          rw [h0, zero_pow hh_pos.ne'] at hα_pow; exact zero_ne_one hα_pow
        have hmult_le : QE.rootMultiplicity α ≤ P := by
          by_contra hgt; push Not at hgt
          exact hall α hα_ne hα_pow ((hmult_dvd hQE_monic.ne_zero).mpr hgt)
        have hmult_div : P ≤ (Polynomial.X ^ (C.n / p) - 1 : E[X]).rootMultiplicity α := by
          rw [← hmult_dvd hdiv_mon.ne_zero, hXh_div_eq]
          exact pow_dvd_pow_of_dvd (Polynomial.dvd_iff_isRoot.mpr hroot_h) P
        rw [Polynomial.count_roots, Polynomial.count_roots]
        exact hmult_le.trans hmult_div
      · simp [Multiset.count_eq_zero.mpr hmem]
    have hK_dvd : Q ∣ (Polynomial.X ^ (C.n / p) - 1 : K[X]) := by
      have hdiv_map : (Polynomial.X ^ (C.n / p) - 1 : K[X]).map (algebraMap K E) =
          (Polynomial.X ^ (C.n / p) - 1 : E[X]) := by
        simp [Polynomial.map_sub, Polynomial.map_pow]
      rw [← hdiv_map] at hQE_dvd_div
      have hrem : ((Polynomial.X ^ (C.n / p) - 1 : K[X]) %ₘ Q).map (algebraMap K E) = 0 := by
        rw [Polynomial.map_modByMonic _ hQ_monic]
        exact (Polynomial.modByMonic_eq_zero_iff_dvd hQE_monic).mpr hQE_dvd_div
      exact (Polynomial.modByMonic_eq_zero_iff_dvd hQ_monic).mp
        (Polynomial.map_injective _ (algebraMap K E).injective (by simpa using hrem))
    exact hQ_not_dvd_div hK_dvd
  obtain ⟨α, hα_ne, hα_pow, hα_dvd⟩ := hex_root
  -- Define `Φ : K[X] ⧸ span {Q} →ₗ[K] (Fin (P + 1) → E)` by substituting `X = α (1 + v) mod v^{P+1}`.
  let subPoly : E[X] := Polynomial.C α * (1 + Polynomial.X)
  let Φ_raw : K[X] →ₗ[K] (Fin (P + 1) → E) :=
    { toFun := fun f j => ((f.map (algebraMap K E)).comp subPoly).coeff j.val
      map_add' := fun f g => by funext j; simp [Polynomial.add_comp]
      map_smul' := fun r f => by
        funext j
        change (((r • f).map (algebraMap K E)).comp subPoly).coeff j.val =
          r • (((f.map (algebraMap K E)).comp subPoly).coeff j.val)
        rw [Polynomial.smul_eq_C_mul, Polynomial.map_mul, Polynomial.map_C,
          Polynomial.mul_comp, Polynomial.C_comp, Polynomial.coeff_C_mul, Algebra.smul_def] }
  let Φ : (K[X] ⧸ Ideal.span {Q}) →ₗ[K] (Fin (P + 1) → E) :=
    Submodule.liftQ ((Ideal.span {Q}).restrictScalars K) Φ_raw (fun f hf => by
      obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton.mp hf
      obtain ⟨r, hr⟩ := hα_dvd
      funext j
      change (((Q * g).map (algebraMap K E)).comp subPoly).coeff j.val = 0
      rw [Polynomial.map_mul, show Q.map (algebraMap K E) = QE from rfl, hr,
        show (Polynomial.X - Polynomial.C α) ^ (P + 1) * r * g.map (algebraMap K E) =
          (Polynomial.X - Polynomial.C α) ^ (P + 1) * (r * g.map (algebraMap K E)) by ring,
        Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp]
      have hsub : subPoly - Polynomial.C α = Polynomial.C α * Polynomial.X := by
        dsimp [subPoly]; ring
      rw [hsub, mul_pow, mul_assoc, ← Polynomial.C_pow, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow_mul', ite_eq_right (by omega), mul_zero])
  refine ⟨E, inferInstance, inferInstance, α, hα_ne, hα_pow, Φ.comp (Λ.comp L_all), Φ (Λ c_i), ?_⟩
  intro x j
  have h1 : (Φ.comp (Λ.comp L_all)) (ι x) + Φ (Λ c_i) =
      Φ (Ideal.Quotient.mk (Ideal.span {Q}) (Polynomial.X ^ (C.s x).val)) := by
    rw [hmk_aff x, map_add]; rfl
  have h2 := congrFun h1 j
  rw [show ((Φ.comp (Λ.comp L_all)) (ι x) + Φ (Λ c_i)) j =
      (Φ.comp (Λ.comp L_all)) (ι x) j + Φ (Λ c_i) j from rfl] at h2
  rw [h2]
  change (((Polynomial.X ^ (C.s x).val : K[X]).map (algebraMap K E)).comp subPoly).coeff j.val =
    α ^ (C.s x).val * (((C.s x).val.choose j.val : ℕ) : E)
  rw [Polynomial.map_pow, Polynomial.map_X, Polynomial.pow_comp, Polynomial.X_comp]
  dsimp [subPoly]
  rw [mul_pow, ← Polynomial.C_pow, Polynomial.coeff_C_mul]
  congr 1
  rw [add_comm, add_pow]
  change (Polynomial.lcoeff E j.val) _ = _
  rw [map_sum]
  simp only [Polynomial.lcoeff_apply, one_pow, mul_one, Polynomial.coeff_mul_natCast, Polynomial.coeff_X_pow]
  rw [Finset.sum_eq_single j.val]
  · simp []
  · intro b _ hb; simp [hb.symm]
  · intro hj; by_cases hle : j.val ≤ (C.s x).val
    · exact absurd (Finset.mem_range.mpr (by omega)) hj
    · simp [Nat.choose_eq_zero_of_lt (by omega : (C.s x).val < j.val)]

/-! ### §10: Affine corollary (`d = 4`) and primitive solvable normal subgroups -/

/-- A subgroup of `Perm (Fin r → ZMod p)` acting by affine maps and satisfying Condition (4)
with `r ≥ 2` must have `p = 2` and `r = 2` (so `|Ω| = 4`). -/
theorem affine_cond4_eq_four {p r : ℕ} [Fact p.Prime] (hr : 2 ≤ r)
    {G : Subgroup (Perm (Fin r → ZMod p))}
    (haff : ∀ g ∈ G, ∃ (L : (Fin r → ZMod p) →ₗ[ZMod p] (Fin r → ZMod p))
        (c : Fin r → ZMod p), ∀ v, g v = L v + c)
    (hcond : SatisfiesCond4 G) : p = 2 ∧ r = 2 := by
  classical
  have hp : p.Prime := Fact.out
  obtain ⟨C⟩ := satisfiesCond4_normalize hcond
  have : NeZero C.n := C.neZero
  have hdvd : p ^ r ∣ C.n := by
    have := C.card_dvd
    simpa [Fintype.card_fun, ZMod.card] using this
  -- Factor `C.n = p ^ a * h` with `a ≥ r ≥ 2` and `¬ p ∣ h`.
  have hex_fac : ∀ (m : ℕ), 0 < m → ∃ b h : ℕ, ¬ p ∣ h ∧ m = p ^ b * h := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro hm
      by_cases hpm : p ∣ m
      · obtain ⟨m', hm'⟩ := hpm
        have hpos' : 0 < m' := by nlinarith [hp.pos]
        have hlt' : m' < m := by nlinarith [hp.one_lt]
        obtain ⟨b, h, hnd, heq⟩ := ih m' hlt' hpos'
        exact ⟨b + 1, h, hnd, by rw [hm', heq, pow_succ']; ring⟩
      · exact ⟨0, m, hpm, by simp⟩
  obtain ⟨q_r, hqr⟩ := hdvd
  have hqr_pos : 0 < q_r := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, mul_zero] at hqr; exact NeZero.ne C.n hqr
  obtain ⟨b, h, hndvd, hq_eq⟩ := hex_fac q_r hqr_pos
  let a := r + b
  have ha_ge : r ≤ a := Nat.le_add_right r b
  have hn_eq : C.n = p ^ a * h := by
    rw [hqr, hq_eq, show a = r + b from rfl, pow_add]; ring
  let P := p ^ (a - 1)
  have hP_gt1 : 1 < P := one_lt_pow₀ hp.one_lt (by omega)
  have hP_pos : 0 < P := by omega
  have hP_mul : P * p = p ^ a := by
    change p ^ (a - 1) * p = p ^ a
    rw [← pow_succ, show a - 1 + 1 = a by omega]
  have ha1 : 1 ≤ a := by omega
  obtain ⟨E, _, _, α, hα_ne, hα_pow, L, c, hLc⟩ :=
    affine_test_mod_vP_succ (K := ZMod p) (V := Fin r → ZMod p) (Ω := Fin r → ZMod p)
      C id Function.injective_id haff hp ha1 hndvd hn_eq
  -- Reduce modulo `v ^ P`: the map `x ↦ α^{s_x} (1 + v)^{s_x mod P}` is `K`-affine!
  let coef (x : Fin r → ZMod p) (j : Fin P) : E :=
    if (C.s x).val % P = j.val then α ^ (C.s x).val else 0
  have hcoef_aff : ∀ j : Fin P, ∃ (Lj : (Fin r → ZMod p) →ₗ[ZMod p] E) (cj : E),
      ∀ x, Lj x + cj = coef x j := fun j => by
    -- Express `(1 + v)^m mod v^P` in the basis `{1, v, ..., v^{P-1}}` and change basis to `{(1+v)^0, ..., (1+v)^{P-1}}`!
    -- The coordinate of `(1 + v)^j` in `{(1 + v)^0, ..., (1 + v)^{P-1}}` is the linear combination
    -- `∑_{k=0}^{P-1} (-1)^{k-j} (k.choose j) * [v^k] p(v)` — wait, check!
    -- Write `p(v) = ∑_j d_j (1 + v)^j = ∑_j d_j (1 + v)^j`. Set `u = 1 + v`, so `v = u - 1`!
    -- Then `[u^j] p(u - 1) = ∑_{k=j}^{P-1} (-1)^{k-j} (k.choose j) * [v^k] p(v)`!
    let coeff_lin (k : Fin P) : (Fin r → ZMod p) →ₗ[ZMod p] E :=
      (LinearMap.proj (R := ZMod p) (⟨k.val, by omega⟩ : Fin (P + 1))).comp L
    let Lj : (Fin r → ZMod p) →ₗ[ZMod p] E :=
      ∑ k ∈ Finset.univ.filter (fun k : Fin P => j.val ≤ k.val),
        ((-1 : E) ^ (k.val - j.val) * ((k.val.choose j.val : ℕ) : E)) • coeff_lin k
    let cj : E :=
      ∑ k ∈ Finset.univ.filter (fun k : Fin P => j.val ≤ k.val),
        ((-1 : E) ^ (k.val - j.val) * ((k.val.choose j.val : ℕ) : E)) * c ⟨k.val, by omega⟩
    refine ⟨Lj, cj, fun x => ?_⟩
    have hsum_eq : Lj x + cj =
        ∑ k ∈ Finset.univ.filter (fun k : Fin P => j.val ≤ k.val),
          ((-1 : E) ^ (k.val - j.val) * ((k.val.choose j.val : ℕ) : E)) *
          (α ^ (C.s x).val * (((C.s x).val.choose k.val : ℕ) : E)) := by
      simp only [Lj, cj, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
        ← Finset.sum_add_distrib, ← mul_add]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← hLc x ⟨k.val, by omega⟩]; rfl
    rw [hsum_eq]
    -- Use the fact that `(1 + X)^s ≡ (1 + X)^{s mod P} (mod X^P)` in `E[X]`!
    have hmod_poly : ∀ (s : ℕ) (k : ℕ), k < P →
        (((s.choose k : ℕ) : E)) = ((((s % P).choose k : ℕ) : E)) := fun s k hk => by
      have : CharP E p := charP_of_injective_algebraMap (algebraMap (ZMod p) E).injective p
      have hs : s = P * (s / P) + s % P := (Nat.div_add_mod s P).symm
      have hpoly : ((1 + Polynomial.X : E[X]) ^ s).coeff k =
          ((1 + Polynomial.X : E[X]) ^ (s % P)).coeff k := by
        have hP_pow : (1 + Polynomial.X : E[X]) ^ P = 1 + Polynomial.X ^ P := by
          have : (1 + Polynomial.X : E[X]) ^ (p ^ (a - 1)) =
              1 ^ (p ^ (a - 1)) + Polynomial.X ^ (p ^ (a - 1)) := by
            rw [add_pow_char_pow]
          simpa [P] using this
        conv_lhs => rw [hs, pow_add, pow_mul, hP_pow]
        -- `((1 + X^P)^{s/P} * (1 + X)^{s%P}).coeff k = (1 + X)^{s%P}.coeff k` for `k < P`!
        rw [Polynomial.coeff_mul]
        rw [Finset.sum_eq_single (0, k)]
        · have h0 : ((1 + Polynomial.X ^ P : E[X]) ^ (s / P)).coeff 0 = 1 := by
            rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow, Polynomial.eval_add,
              Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X, zero_pow hP_pos.ne',
              add_zero, one_pow]
          rw [h0, one_mul]
        · rintro ⟨i, l⟩ hmem hne
          have hsum := Finset.mem_antidiagonal.mp hmem
          by_cases hi : i = 0
          · subst hi; exfalso; exact hne (Prod.ext rfl (by dsimp at hsum; omega : l = k))
          · have : ((1 + Polynomial.X ^ P : E[X]) ^ (s / P)).coeff i = 0 := by
              rw [add_comm 1, add_pow]
              change (Polynomial.lcoeff E i) _ = 0
              rw [map_sum]
              apply Finset.sum_eq_zero; intro b _
              simp only [Polynomial.lcoeff_apply, one_pow, mul_one, ← pow_mul,
                Polynomial.coeff_mul_natCast, Polynomial.coeff_X_pow]
              by_cases hb0 : b = 0
              · subst hb0; simp [hi]
              · have hge : P ≤ P * b := Nat.le_mul_of_pos_right P (Nat.pos_of_ne_zero hb0)
                have hi_lt : i < P := by dsimp at hsum; omega
                have hne_i : i ≠ P * b := by omega
                simp [hne_i]
            rw [this, zero_mul]
        · intro h; exact absurd (Finset.mem_antidiagonal.mpr (by omega)) h
      have hcoeff : ∀ m : ℕ, ((1 + Polynomial.X : E[X]) ^ m).coeff k = ((m.choose k : ℕ) : E) :=
        fun m => by
          rw [add_comm, add_pow]
          change (Polynomial.lcoeff E k) _ = _
          rw [map_sum]
          simp only [Polynomial.lcoeff_apply, one_pow, mul_one, Polynomial.coeff_mul_natCast,
            Polynomial.coeff_X_pow]
          rw [Finset.sum_eq_single k]
          · simp
          · intro b _ hb; simp [Ne.symm hb]
          · intro hk_not
            have : m < k := by
              by_contra hle; exact hk_not (Finset.mem_range.mpr (by omega))
            simp [Nat.choose_eq_zero_of_lt this]
      rwa [hcoeff s, hcoeff (s % P)] at hpoly
    -- Substitute `hmod_poly` and compute `[u^j] (u^{s % P})` via `((X - 1) + 1)^{s % P}`!
    let m := (C.s x).val % P
    have hm_lt : m < P := Nat.mod_lt _ hP_pos
    have hcoeff_shift : ∀ (d : ℕ), d < P →
        ∑ k ∈ Finset.univ.filter (fun k : Fin P => j.val ≤ k.val),
          ((-1 : E) ^ (k.val - j.val) * ((k.val.choose j.val : ℕ) : E)) * ((d.choose k.val : ℕ) : E) =
        if d = j.val then 1 else 0 := fun d hd => by
      have hp_eq : ((Polynomial.X - 1 + 1 : E[X]) ^ d).coeff j.val =
          ((Polynomial.X ^ d : E[X]).coeff j.val) := by simp
      rw [show (Polynomial.X ^ d : E[X]).coeff j.val = if d = j.val then 1 else 0 by
        rw [Polynomial.coeff_X_pow]; simp [eq_comm]] at hp_eq
      rw [← hp_eq]
      -- Expand `(X - 1 + 1)^d = ∑_k d.choose k * (X - 1)^k` and extract coeff of `X^j`.
      rw [add_pow]
      change _ = (Polynomial.lcoeff E j.val) _
      rw [map_sum]
      simp only [Polynomial.lcoeff_apply, one_pow, mul_one, Polynomial.coeff_mul_natCast]
      have hterm : ∀ k : ℕ, ((Polynomial.X - 1 : E[X]) ^ k).coeff j.val =
          if j.val ≤ k then (-1 : E) ^ (k - j.val) * ((k.choose j.val : ℕ) : E) else 0 := fun k => by
        rw [sub_eq_add_neg, add_pow]
        change (Polynomial.lcoeff E j.val) _ = _
        rw [map_sum]
        have hstep : ∀ b : ℕ,
            (Polynomial.X ^ b * (-1 : E[X]) ^ (k - b) * (k.choose b : E[X])).coeff j.val =
            if j.val = b then (-1 : E) ^ (k - b) * ((k.choose b : ℕ) : E) else 0 := fun b => by
          have : (-1 : E[X]) ^ (k - b) = Polynomial.C ((-1 : E) ^ (k - b)) := by simp
          have hch : (k.choose b : E[X]) = Polynomial.C ((k.choose b : ℕ) : E) := by simp
          rw [this, hch, show Polynomial.X ^ b * Polynomial.C ((-1 : E) ^ (k - b)) * Polynomial.C ((k.choose b : ℕ) : E) =
              Polynomial.C ((-1 : E) ^ (k - b) * ((k.choose b : ℕ) : E)) * Polynomial.X ^ b by
              rw [map_mul]; ring,
            Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
          split_ifs <;> simp
        simp only [Polynomial.lcoeff_apply, hstep]
        by_cases hjle : j.val ≤ k
        · rw [ite_eq_left hjle, Finset.sum_eq_single j.val]
          · simp
          · intro b _ hb; simp [Ne.symm hb]
          · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
        · rw [ite_eq_right hjle]
          apply Finset.sum_eq_zero; intro b hb
          have : b < j.val := by have := Finset.mem_range.mp hb; omega
          simp [Ne.symm (by omega : b ≠ j.val)]
      have hsum_full : ∑ k ∈ Finset.univ.filter (fun k : Fin P => j.val ≤ k.val),
            ((-1 : E) ^ (k.val - j.val) * ((k.val.choose j.val : ℕ) : E)) * ((d.choose k.val : ℕ) : E) =
          ∑ k : Fin P, ((Polynomial.X - 1 : E[X]) ^ k.val).coeff j.val * ((d.choose k.val : ℕ) : E) := by
        rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun k : Fin P => j.val ≤ k.val)]
        have hzero : ∑ k ∈ Finset.univ.filter (fun k : Fin P => ¬ j.val ≤ k.val),
            ((Polynomial.X - 1 : E[X]) ^ k.val).coeff j.val * ((d.choose k.val : ℕ) : E) = 0 :=
          Finset.sum_eq_zero fun k hk => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
            rw [hterm k.val, ite_eq_right hk, zero_mul]
        rw [hzero, add_zero]
        refine Finset.sum_congr rfl fun k hk => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        rw [hterm k.val, ite_eq_left hk]
      rw [hsum_full, Fin.sum_univ_eq_sum_range (fun k => ((Polynomial.X - 1 : E[X]) ^ k).coeff j.val * ((d.choose k : ℕ) : E))]
      refine (Finset.sum_subset (Finset.range_mono (by omega : d + 1 ≤ P)) fun k _ hk => ?_).symm
      have hgt : d < k := by rw [Finset.mem_range] at hk; omega
      rw [Nat.choose_eq_zero_of_lt hgt, Nat.cast_zero, mul_zero]
    have hfin : ∑ k ∈ Finset.univ.filter (fun k : Fin P => j.val ≤ k.val),
        ((-1 : E) ^ (k.val - j.val) * ((k.val.choose j.val : ℕ) : E)) *
        (α ^ (C.s x).val * (((C.s x).val.choose k.val : ℕ) : E)) =
        α ^ (C.s x).val * (if m = j.val then 1 else 0) := by
      have : ∀ k ∈ Finset.univ.filter (fun k : Fin P => j.val ≤ k.val),
          ((-1 : E) ^ (k.val - j.val) * ((k.val.choose j.val : ℕ) : E)) *
          (α ^ (C.s x).val * (((C.s x).val.choose k.val : ℕ) : E)) =
          α ^ (C.s x).val * (((-1 : E) ^ (k.val - j.val) * ((k.val.choose j.val : ℕ) : E)) *
            ((m.choose k.val : ℕ) : E)) := fun k _ => by
        rw [hmod_poly (C.s x).val k.val k.isLt]; ring
      rw [Finset.sum_congr rfl this, ← Finset.mul_sum, hcoeff_shift m hm_lt]
    rw [hfin]
    dsimp [coef]
    split_ifs <;> simp
  -- Every occupied residue class mod `P` has size `≥ p^r - p^{r-1}`.
  have hclass_ge : ∀ j : Fin P,
      (Finset.univ.filter (fun x : Fin r → ZMod p => (C.s x).val % P = j.val)).Nonempty →
      p ^ r - p ^ (r - 1) ≤
        (Finset.univ.filter (fun x : Fin r → ZMod p => (C.s x).val % P = j.val)).card := by
    intro j ⟨x₀, hx₀⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₀
    obtain ⟨Lj, cj, hLj⟩ := hcoef_aff j
    have hnonzero : Lj x₀ + cj ≠ 0 := by
      rw [hLj x₀]; dsimp [coef]; rw [ite_eq_left hx₀]; exact pow_ne_zero _ hα_ne
    -- The zero set of a nonzero `ZMod p`-affine map `(Fin r → ZMod p) → E` has card `≤ p^{r-1}`!
    have hzero_le : (Finset.univ.filter (fun x => Lj x + cj = 0)).card ≤ p ^ (r - 1) := by
      by_cases hempty : (Finset.univ.filter (fun x => Lj x + cj = 0)) = ∅
      · simp [hempty]
      · obtain ⟨z₀, hz₀⟩ := Finset.ne_empty_iff_nonempty.mp hempty
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz₀
        have hker_card : (Finset.univ.filter (fun x => Lj x + cj = 0)).card =
            (Finset.univ.filter (fun v => Lj v = 0)).card :=
          Finset.card_bij (fun x _ => x - z₀)
            (fun x hx => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
              rw [map_sub, show Lj x = -cj from eq_neg_of_add_eq_zero_left hx,
                show Lj z₀ = -cj from eq_neg_of_add_eq_zero_left hz₀, sub_self])
            (fun _ _ _ _ h => sub_left_injective h)
            (fun v hv => ⟨v + z₀, by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
              rw [map_add, hv, zero_add, hz₀], add_sub_cancel_right v z₀⟩)
        rw [hker_card]
        have hLj_ne : Lj ≠ 0 := fun h0 => by
          have h1 := hnonzero
          rw [h0, LinearMap.zero_apply, zero_add] at h1
          have h2 := hz₀
          rw [h0, LinearMap.zero_apply, zero_add] at h2
          exact h1 h2
        have hcard_ker : Fintype.card (LinearMap.ker Lj) ≤ p ^ (r - 1) := by
          have hpos_ran : 1 ≤ Module.finrank (ZMod p) (LinearMap.range Lj) := by
            have hne_bot : LinearMap.range Lj ≠ ⊥ := by
              intro hbot
              apply hLj_ne; refine LinearMap.ext fun v => ?_
              have : Lj v ∈ LinearMap.range Lj := ⟨v, rfl⟩
              rw [hbot, Submodule.mem_bot] at this
              exact this
            exact Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hne_bot)
          have hsum := LinearMap.finrank_range_add_finrank_ker Lj
          have hdom : Module.finrank (ZMod p) (Fin r → ZMod p) = r := by
            simp []
          have hker_lt : Module.finrank (ZMod p) (LinearMap.ker Lj) ≤ r - 1 := by omega
          have h1 : Fintype.card (LinearMap.ker Lj) =
              p ^ Module.finrank (ZMod p) (LinearMap.ker Lj) := by
            rw [Module.card_eq_pow_finrank (K := ZMod p), ZMod.card]
          rw [h1]
          exact Nat.pow_le_pow_right hp.pos hker_lt
        have heq_card : (Finset.univ.filter (fun v => Lj v = 0)).card =
            Fintype.card (LinearMap.ker Lj) := by
          rw [← Fintype.card_coe]
          exact Fintype.card_congr
            { toFun := fun ⟨v, hv⟩ => ⟨v, by simpa using hv⟩
              invFun := fun ⟨v, hv⟩ => ⟨v, by simpa using hv⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
        exact heq_card ▸ hcard_ker
    have hcomp : (Finset.univ.filter (fun x : Fin r → ZMod p => (C.s x).val % P = j.val)) =
        Finset.univ \ (Finset.univ.filter (fun x => Lj x + cj = 0)) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, hLj x, coef]
      split_ifs with he
      · simp [he, pow_ne_zero _ hα_ne]
      · simp [he]
    rw [hcomp, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin, ZMod.card]
    omega
  -- At least 2 occupied classes (since `0` is in `range C.s` and `range C.s` generates `ZMod C.n`)!
  let occ : Finset (Fin P) := Finset.univ.filter fun j =>
    (Finset.univ.filter fun x : Fin r → ZMod p => (C.s x).val % P = j.val).Nonempty
  have hocc_ge2 : 2 ≤ occ.card := by
    by_contra hlt
    have hall0 : ∀ x : Fin r → ZMod p, (C.s x).val % P = 0 := fun x => by
      obtain ⟨x₀, hx₀⟩ := C.has_zero
      have h0_mem : (⟨0, hP_pos⟩ : Fin P) ∈ occ :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, x₀, by simp [hx₀]⟩
      have hx_mem : (⟨(C.s x).val % P, Nat.mod_lt _ hP_pos⟩ : Fin P) ∈ occ :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, by simp⟩
      have heq_j : (⟨(C.s x).val % P, Nat.mod_lt _ hP_pos⟩ : Fin P) = ⟨0, hP_pos⟩ :=
        Finset.card_le_one.mp (by omega) _ hx_mem _ h0_mem
      exact congrArg Fin.val heq_j
    let H : AddSubgroup (ZMod C.n) :=
      { carrier := {t | P ∣ t.val}
        zero_mem' := by simp
        add_mem' := fun {u v} hu hv => by
          change P ∣ (u + v).val
          rw [ZMod.val_add]
          exact Nat.dvd_mod_iff (show P ∣ C.n by rw [hn_eq]; exact ⟨p * h, by rw [← hP_mul]; ring⟩) |>.mpr
            (dvd_add hu hv)
        neg_mem' := fun {u} hu => by
          change P ∣ (-u).val
          by_cases hu0 : u = 0
          · simp [hu0]
          · rw [ZMod.neg_val, ite_eq_right hu0]
            exact Nat.dvd_sub (show P ∣ C.n by rw [hn_eq]; exact ⟨p * h, by rw [← hP_mul]; ring⟩) hu }
    have hle : AddSubgroup.closure (Set.range C.s) ≤ H := by
      rw [AddSubgroup.closure_le]
      rintro _ ⟨x, rfl⟩
      exact Nat.dvd_of_mod_eq_zero (hall0 x)
    rw [C.s_generates] at hle
    have h1_mem : (1 : ZMod C.n) ∈ H := hle (AddSubgroup.mem_top 1)
    have h1_val : (1 : ZMod C.n).val = 1 := by
      have : Fact (1 < C.n) := ⟨by
        have : 1 < p ^ a := one_lt_pow₀ hp.one_lt (by omega)
        have : 1 ≤ h := Nat.pos_of_ne_zero (fun h0 => hndvd (by simp [h0]))
        nlinarith⟩
      exact ZMod.val_one C.n
    have hP_dvd1 : P ∣ 1 := by simpa [H, h1_val] using h1_mem
    have := Nat.le_of_dvd one_pos hP_dvd1
    omega
  -- Sum of class sizes = `p^r`, so `occ.card * (p^r - p^{r-1}) ≤ p^r` ⇒ `p = 2` and `occ.card = 2`!
  have hsum_eq : ∑ j ∈ occ, (Finset.univ.filter fun x : Fin r → ZMod p => (C.s x).val % P = j.val).card = p ^ r := by
    have : ∑ j : Fin P, (Finset.univ.filter fun x : Fin r → ZMod p => (C.s x).val % P = j.val).card =
        (Finset.univ : Finset (Fin r → ZMod p)).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext x; simp
        exact ⟨⟨(C.s x).val % P, Nat.mod_lt _ hP_pos⟩, rfl⟩
      · intro j₁ _ j₂ _ hne
        exact Finset.disjoint_left.mpr fun x h1 h2 => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          exact hne (Fin.ext (h1.symm.trans h2))
    rw [show (Finset.univ : Finset (Fin r → ZMod p)).card = p ^ r by
      simp [ZMod.card]] at this
    rw [← this]
    refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
    have hempty : (Finset.univ.filter fun x : Fin r → ZMod p => (C.s x).val % P = j.val) = ∅ := by
      simp only [occ, Finset.mem_filter, Finset.mem_univ, true_and, Finset.not_nonempty_iff_eq_empty] at hj
      exact hj
    rw [hempty, Finset.card_empty]
  have hbound : occ.card * (p ^ r - p ^ (r - 1)) ≤ p ^ r := by
    calc occ.card * (p ^ r - p ^ (r - 1))
        = ∑ _j ∈ occ, (p ^ r - p ^ (r - 1)) := by simp
      _ ≤ ∑ j ∈ occ, (Finset.univ.filter fun x : Fin r → ZMod p => (C.s x).val % P = j.val).card :=
          Finset.sum_le_sum fun j hj => hclass_ge j (Finset.mem_filter.mp hj).2
      _ = p ^ r := hsum_eq
  have hpr_eq : p ^ r = p * p ^ (r - 1) := by
    rw [mul_comm, ← pow_succ, show r - 1 + 1 = r by omega]
  have hsub_eq : p ^ r - p ^ (r - 1) = (p - 1) * p ^ (r - 1) := by
    rw [hpr_eq, Nat.sub_mul, one_mul]
  rw [hsub_eq, hpr_eq] at hbound
  have hmul_le : occ.card * (p - 1) ≤ p := by
    have hpos : 0 < p ^ (r - 1) := pow_pos hp.pos _
    nlinarith
  have hp2 : p = 2 := by
    have h2p : 2 ≤ p := hp.two_le
    have hle : 2 * (p - 1) ≤ occ.card * (p - 1) := Nat.mul_le_mul_right _ hocc_ge2
    omega
  have hocc2 : occ.card = 2 := by subst hp2; nlinarith
  subst hp2
  have hclass_size : ∀ j ∈ occ,
      (Finset.univ.filter fun x : Fin r → ZMod 2 => (C.s x).val % P = j.val).card = 2 ^ (r - 1) := by
    have hge : ∀ j ∈ occ, 2 ^ (r - 1) ≤
        (Finset.univ.filter fun x : Fin r → ZMod 2 => (C.s x).val % P = j.val).card := fun j hj => by
      have := hclass_ge j (Finset.mem_filter.mp hj).2
      have : 2 ^ r - 2 ^ (r - 1) = 2 ^ (r - 1) := by rw [hpr_eq]; omega
      omega
    intro j hj
    by_contra hne
    have hgt : 2 ^ (r - 1) < (Finset.univ.filter fun x : Fin r → ZMod 2 => (C.s x).val % P = j.val).card :=
      lt_of_le_of_ne (hge j hj) (Ne.symm hne)
    have hsum_gt : 2 ^ r < ∑ j' ∈ occ,
        (Finset.univ.filter fun x : Fin r → ZMod 2 => (C.s x).val % P = j'.val).card := by
      calc 2 ^ r = 2 * 2 ^ (r - 1) := hpr_eq
        _ = ∑ _j' ∈ occ, 2 ^ (r - 1) := by simp [hocc2]
        _ < ∑ j' ∈ occ, (Finset.univ.filter fun x : Fin r → ZMod 2 => (C.s x).val % P = j'.val).card :=
            Finset.sum_lt_sum hge ⟨j, hj, hgt⟩
    omega
  -- Count solutions to `C.F (i + C.s x) = w` with `i` a multiple of `P`: there are `2 * h`,
  -- and every occupied class contributes equally, so `2^{r-1} ∣ 2 * h`. Since `2 ∤ h`, `r = 2`!
  let w : Fin r → ZMod 2 := 0
  let sol : Finset (ZMod C.n × (Fin r → ZMod 2)) :=
    Finset.univ.filter fun q => P ∣ q.1.val ∧ C.F (q.1 + C.s q.2) = w
  have hsol_card : sol.card = 2 * h := by
    have hP_mults : (Finset.univ.filter fun i : ZMod C.n => P ∣ i.val).card = 2 * h := by
      rw [← Finset.card_range (2 * h)]
      refine Finset.card_bij (fun i _ => i.val / P) ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        refine Finset.mem_range.mpr ?_
        have hlt := i.val_lt
        have hn2 : C.n = P * (2 * h) := by rw [hn_eq, ← hP_mul]; ring
        have hlt' : i.val < P * (2 * h) := by rw [← hn2]; exact hlt
        exact Nat.div_lt_of_lt_mul hlt'
      · intro i₁ hi₁ i₂ hi₂ heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
        apply ZMod.val_injective
        rw [← Nat.mul_div_cancel' hi₁, ← Nat.mul_div_cancel' hi₂, heq]
      · intro k hk
        have hklt : k < 2 * h := Finset.mem_range.mp hk
        have hn2 : C.n = P * (2 * h) := by rw [hn_eq, ← hP_mul]; ring
        have hlt : P * k < C.n := by rw [hn2]; exact Nat.mul_lt_mul_of_pos_left hklt hP_pos
        refine ⟨((P * k : ℕ) : ZMod C.n), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]; exact dvd_mul_right P k
        · rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.mul_div_cancel_left _ hP_pos]
    rw [← hP_mults]
    refine Finset.card_bij (fun q _ => q.1)
      (fun q hq => by simp only [sol, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢; exact hq.1)
      (fun q₁ hq₁ q₂ hq₂ heq => by
        simp only [sol, Finset.mem_filter, Finset.mem_univ, true_and] at hq₁ hq₂
        obtain ⟨g, _, hg⟩ := C.shift_mem q₁.1
        have h1 : g q₁.2 = w := (hg q₁.2).trans hq₁.2
        have h2 : g q₂.2 = w := (hg q₂.2).trans (heq ▸ hq₂.2)
        exact Prod.ext heq (g.injective (h1.trans h2.symm)))
      (fun i hi => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        obtain ⟨g, _, hg⟩ := C.shift_mem i
        refine ⟨(i, g⁻¹ w), ?_, rfl⟩
        simp only [sol, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hi, by simpa [Equiv.Perm.inv_def] using (hg (g⁻¹ w)).symm⟩)
  have hdiv_sum : 2 ^ (r - 1) ∣ sol.card := by
    have hsplit : sol.card = ∑ j ∈ occ,
        (Finset.univ.filter fun q : ZMod C.n × (Fin r → ZMod 2) =>
          P ∣ q.1.val ∧ (C.s q.2).val % P = j.val ∧ C.F (q.1 + C.s q.2) = w).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext ⟨i, x⟩
        simp only [sol, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, occ]
        constructor
        · rintro ⟨hi, hw⟩
          refine ⟨⟨(C.s x).val % P, Nat.mod_lt _ hP_pos⟩,
            ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩, hi, rfl, hw⟩
        · rintro ⟨_, _, hi, _, hw⟩; exact ⟨hi, hw⟩
      · intro j₁ _ j₂ _ hne
        exact Finset.disjoint_left.mpr fun q h1 h2 => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          exact hne (Fin.ext (h1.2.1.symm.trans h2.2.1))
    rw [hsplit]
    refine Finset.dvd_sum fun j hj => ?_
    let fcount (x : Fin r → ZMod 2) : ℕ :=
      (Finset.univ.filter fun i : ZMod C.n => P ∣ i.val ∧ C.F (i + C.s x) = w).card
    have hfiber : (Finset.univ.filter fun q : ZMod C.n × (Fin r → ZMod 2) =>
          P ∣ q.1.val ∧ (C.s q.2).val % P = j.val ∧ C.F (q.1 + C.s q.2) = w).card =
        ∑ x ∈ Finset.univ.filter (fun x : Fin r → ZMod 2 => (C.s x).val % P = j.val), fcount x := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun q _ => ⟨q.2, q.1⟩)
        (fun q hq => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sigma] at hq ⊢
          exact ⟨hq.2.1, hq.1, hq.2.2⟩)
        (fun _ _ _ _ h => Prod.ext (by simpa using congrArg Sigma.snd h) (congrArg Sigma.fst h))
        (fun ⟨x, i⟩ h => by
          simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at h
          exact ⟨(i, x), by simp [h.1, h.2.1, h.2.2], rfl⟩)
    rw [hfiber]
    have hconst : ∀ x ∈ Finset.univ.filter (fun x : Fin r → ZMod 2 => (C.s x).val % P = j.val),
        fcount x = (Finset.univ.filter fun t : ZMod C.n => t.val % P = j.val ∧ C.F t = w).card := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      refine Finset.card_bij (fun i _ => i + C.s x) ?_ (fun _ _ _ _ h => add_right_cancel h) ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        refine ⟨?_, hi.2⟩
        have hPn : P ∣ C.n := by rw [hn_eq]; exact ⟨2 * h, by rw [← hP_mul]; ring⟩
        rw [ZMod.val_add, Nat.mod_mod_of_dvd _ hPn, Nat.add_mod, Nat.mod_eq_zero_of_dvd hi.1,
          zero_add, Nat.mod_mod, hx]
      · intro t ht
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
        refine ⟨t - C.s x, ?_, sub_add_cancel t (C.s x)⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, sub_add_cancel, ht.2, and_true]
        have hPn : P ∣ C.n := by rw [hn_eq]; exact ⟨2 * h, by rw [← hP_mul]; ring⟩
        have hsum : ((t - C.s x).val + (C.s x).val) % P = t.val % P := by
          have := congrArg (fun z : ZMod C.n => z.val % P) (sub_add_cancel t (C.s x))
          rwa [ZMod.val_add, Nat.mod_mod_of_dvd _ hPn] at this
        have hmod : ((t - C.s x).val % P + j.val) % P = j.val := by
          have h1 := hsum
          rw [Nat.add_mod, hx, ht.1] at h1
          exact h1
        have hr_lt : (t - C.s x).val % P < P := Nat.mod_lt _ hP_pos
        have hj_lt : j.val < P := j.isLt
        by_cases hsum_lt : (t - C.s x).val % P + j.val < P
        · rw [Nat.mod_eq_of_lt hsum_lt] at hmod
          exact Nat.dvd_of_mod_eq_zero (by omega)
        · have hsub_lt : (t - C.s x).val % P + j.val - P < P := by omega
          have hsub_eq : ((t - C.s x).val % P + j.val) % P = (t - C.s x).val % P + j.val - P := by
            conv_lhs => rw [show (t - C.s x).val % P + j.val = P + ((t - C.s x).val % P + j.val - P) by omega]
            rw [Nat.add_mod_left, Nat.mod_eq_of_lt hsub_lt]
          rw [hsub_eq] at hmod
          exact Nat.dvd_of_mod_eq_zero (by omega)
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, hclass_size j hj]
    exact dvd_mul_right _ _
  rw [hsol_card] at hdiv_sum
  have h2_dvd : 2 ^ (r - 1) ∣ 2 := by
    have hcop : Nat.Coprime (2 ^ (r - 1)) h := (Nat.Coprime.pow_left _ (Nat.prime_two.coprime_iff_not_dvd.mpr hndvd))
    exact hcop.dvd_of_dvd_mul_right hdiv_sum
  have hle_1 : r - 1 ≤ 1 := by
    have := Nat.le_of_dvd (by omega) h2_dvd
    by_contra hgt; push Not at hgt
    have : 4 ≤ 2 ^ (r - 1) := by calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (r - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  exact ⟨rfl, by omega⟩

/-- **§10 Theorem**: Any primitive permutation group `G ≤ Perm Ω` on a finite set `Ω` with
`|Ω| ≠ 4` that has a nontrivial solvable normal subgroup and satisfies Condition (4) contains a
full cycle. (For `|Ω| = 4`, a full cycle is also forced for finite maximal codes by §8.) -/
theorem primitive_solvable_normal_hasFullCycle {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {G : Subgroup (Perm Ω)} (hprim : IsPrimitivePerm G)
    (hsolv : ∃ N : Subgroup G, N ≠ ⊥ ∧ N.Normal ∧ Group.IsSolvable N)
    (hcond : SatisfiesCond4 G) (hne4 : Fintype.card Ω ≠ 4) :
    HasFullCycle G := by
  classical
  -- Trivial case `|Ω| ≤ 1`: identity is a full cycle.
  by_cases hcard1 : Fintype.card Ω ≤ 1
  · refine ⟨1, G.one_mem, fun x y => ⟨0, ?_⟩⟩
    exact (Fintype.card_le_one_iff.mp hcard1 x y)
  have hcard_gt1 : 1 < Fintype.card Ω := by omega
  have hΩ_ne : Nonempty Ω := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨x₀⟩ := hΩ_ne
  -- Step 1: Extract a nontrivial abelian normal subgroup `A₀` of `G` from `N`.
  obtain ⟨N, hN_ne, hN_norm, hN_solv⟩ := hsolv
  have hex_bot : ∃ m : ℕ, Subgroup.derivedSeries N m = ⊥ := hN_solv.solvable
  set m₀ := Nat.find hex_bot with hm₀_def
  have hm₀_bot : Subgroup.derivedSeries N m₀ = ⊥ := Nat.find_spec hex_bot
  have hm₀_pos : 0 < m₀ := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, Subgroup.derivedSeries_zero] at hm₀_bot
    exact hN_ne (by
      rw [eq_bot_iff]; intro g hg
      have : (⟨g, hg⟩ : N) ∈ (⊥ : Subgroup N) := hm₀_bot ▸ Subgroup.mem_top _
      exact congrArg Subtype.val (Subgroup.mem_bot.mp this))
  let k := m₀ - 1
  have hk_ne : Subgroup.derivedSeries N k ≠ ⊥ := Nat.find_min hex_bot (by omega)
  have hk_succ : Subgroup.derivedSeries N (k + 1) = ⊥ := by rwa [show k + 1 = m₀ by omega]
  let A₀ : Subgroup G := (Subgroup.derivedSeries N k).map N.subtype
  have hA₀_ne : A₀ ≠ ⊥ := fun h0 => hk_ne (by
    rw [eq_bot_iff]; intro x hx
    have : x.1 ∈ (⊥ : Subgroup G) := h0 ▸ ⟨x, hx, rfl⟩
    exact Subgroup.mem_bot.mpr (Subtype.ext (Subgroup.mem_bot.mp this)))
  have hA₀_comm : ∀ a b : G, a ∈ A₀ → b ∈ A₀ → a * b = b * a := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    have hc : a * b * a⁻¹ * b⁻¹ ∈ Subgroup.derivedSeries N (k + 1) := by
      rw [Subgroup.derivedSeries_succ]
      exact Subgroup.commutator_mem_commutator ha hb
    rw [hk_succ, Subgroup.mem_bot] at hc
    have hmul : a * b = b * a := by
      have := congrArg (· * (b * a)) hc
      simpa [mul_assoc] using this
    exact congrArg Subtype.val hmul
  have hA₀_norm : A₀.Normal := by
    refine ⟨fun g hg x => ?_⟩
    obtain ⟨a, ha, rfl⟩ := hg
    let φ : N ≃* N :=
      { toFun := fun n => ⟨x * n.1 * x⁻¹, hN_norm.conj_mem n.1 n.2 x⟩
        invFun := fun n => ⟨x⁻¹ * n.1 * x, by simpa using hN_norm.conj_mem n.1 n.2 x⁻¹⟩
        left_inv := fun n => Subtype.ext (by group)
        right_inv := fun n => Subtype.ext (by group)
        map_mul' := fun n₁ n₂ => Subtype.ext (by change x * (n₁.1 * n₂.1) * x⁻¹ = (x * n₁.1 * x⁻¹) * (x * n₂.1 * x⁻¹); group) }
    have hmem : φ a ∈ Subgroup.derivedSeries N k := by
      have hchar : (Subgroup.derivedSeries N k).comap φ.symm.toMonoidHom = Subgroup.derivedSeries N k :=
        (Subgroup.derivedSeries_characteristic N k).fixed φ.symm
      rw [← hchar]; exact show φ.symm (φ a) ∈ Subgroup.derivedSeries N k by rwa [φ.symm_apply_apply]
    exact ⟨φ a, hmem, rfl⟩
  -- Step 2: Take the `p`-torsion subgroup `M = {a ∈ A₀ | a ^ p = 1}` for a prime `p ∣ |A₀|`.
  have hA₀_card_gt1 : 1 < Fintype.card A₀ := by
    obtain ⟨a, ha, hane⟩ : ∃ a ∈ A₀, a ≠ 1 := by
      by_contra h; push Not at h
      exact hA₀_ne (eq_bot_iff.mpr fun a ha => Subgroup.mem_bot.mpr (h a ha))
    exact Fintype.one_lt_card_iff.mpr ⟨⟨a, ha⟩, 1, fun he => hane (congrArg Subtype.val he)⟩
  obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd (by omega : Fintype.card A₀ ≠ 1)
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨a_p, ha_p⟩ := exists_prime_orderOf_dvd_card p hpdvd
  let M : Subgroup G :=
    { carrier := {g | g ∈ A₀ ∧ g ^ p = 1}
      mul_mem' := fun {a b} ha hb =>
        ⟨A₀.mul_mem ha.1 hb.1, by
          have hc : Commute a b := hA₀_comm a b ha.1 hb.1
          rw [hc.mul_pow, ha.2, hb.2, mul_one]⟩
      one_mem' := ⟨A₀.one_mem, one_pow p⟩
      inv_mem' := fun {a} ha => ⟨A₀.inv_mem ha.1, by rw [inv_pow, ha.2, inv_one]⟩ }
  have hM_ne : M ≠ ⊥ := by
    intro h0
    have hmem : a_p.1 ∈ M := ⟨a_p.2, by
      have : a_p ^ p = 1 := by rw [← ha_p]; exact pow_orderOf_eq_one a_p
      exact congrArg Subtype.val this⟩
    have h1 : a_p = 1 := Subtype.ext (Subgroup.mem_bot.mp (h0 ▸ hmem))
    rw [h1, orderOf_one] at ha_p
    exact hp.ne_one ha_p.symm
  have hM_norm : M.Normal :=
    ⟨fun g hg x => ⟨hA₀_norm.conj_mem g hg.1 x, by
      rw [conj_pow, hg.2, mul_one, mul_inv_cancel]⟩⟩
  have hM_comm : ∀ a b : M, a * b = b * a := fun a b =>
    Subtype.ext (hA₀_comm a.1 b.1 a.2.1 b.2.1)
  have hM_pow : ∀ a : M, a ^ p = 1 := fun a => Subtype.ext a.2.2
  -- Step 3: `M` acts transitively (by primitivity) and hence regularly (since abelian) on `Ω`.
  have hM_trans : ∀ x y : Ω, ∃ m : M, m.1.1 x = y := by
    let B : Set Ω := {y | ∃ m : M, m.1.1 x₀ = y}
    have hB_block : ∀ g ∈ G, g '' B = B ∨ Disjoint (g '' B) B := by
      intro g hg
      by_cases hhit : ∃ y ∈ B, g y ∈ B
      · left
        obtain ⟨_, ⟨m₁, rfl⟩, ⟨m₂, hm₂⟩⟩ := hhit
        let gG : G := ⟨g, hg⟩
        have hpres : ∀ y ∈ B, g y ∈ B := by
          rintro _ ⟨m, rfl⟩
          refine ⟨⟨gG * m.1 * m₁.1⁻¹ * gG⁻¹ * m₂.1, ?_⟩, ?_⟩
          · have h1 : gG * (m.1 * m₁.1⁻¹) * gG⁻¹ ∈ M :=
              hM_norm.conj_mem _ (M.mul_mem m.2 (M.inv_mem m₁.2)) gG
            have := M.mul_mem h1 m₂.2
            rwa [← mul_assoc] at this
          · change ((gG * m.1 * m₁.1⁻¹ * gG⁻¹ * m₂.1).1) x₀ = g (m.1.1 x₀)
            calc (gG * m.1 * m₁.1⁻¹ * gG⁻¹ * m₂.1).1 x₀
                = (gG * m.1 * m₁.1⁻¹ * gG⁻¹).1 (m₂.1.1 x₀) := rfl
              _ = (gG * m.1 * m₁.1⁻¹ * gG⁻¹).1 (g (m₁.1.1 x₀)) := by rw [hm₂]
              _ = g (m.1.1 x₀) := by simp [gG, Equiv.Perm.mul_apply, Equiv.Perm.inv_def]
        let Bf : Finset Ω := Finset.univ.filter fun y => y ∈ B
        have hsf : Bf.image g ⊆ Bf := fun z hz => by
          obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpres y (Finset.mem_filter.mp hy).2⟩
        have heqf : Bf.image g = Bf :=
          Finset.eq_of_subset_of_card_le hsf (by rw [Finset.card_image_of_injective _ g.injective])
        ext z; constructor
        · rintro ⟨y, hy, rfl⟩; exact hpres y hy
        · intro hz
          have hzf : z ∈ Bf.image g := by
            rw [heqf]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩
          obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hzf
          exact ⟨y, (Finset.mem_filter.mp hy).2, rfl⟩
      · right
        rw [Set.disjoint_left]
        rintro _ ⟨y, hy, rfl⟩ hgB
        exact hhit ⟨y, hy, hgB⟩
    have hB_nt : B.Nontrivial := by
      obtain ⟨m, hm, hmne⟩ : ∃ m ∈ M, m ≠ 1 := by
        by_contra h; push Not at h
        exact hM_ne (eq_bot_iff.mpr fun m hm => Subgroup.mem_bot.mpr (h m hm))
      have hx_ne : ∃ x : Ω, m.1 x ≠ x := by
        by_contra h; push Not at h
        exact hmne (Subtype.ext (Equiv.Perm.ext h))
      obtain ⟨x, hx⟩ := hx_ne
      obtain ⟨g, hg, hgx⟩ := hprim.1 x₀ x
      let gG : G := ⟨g, hg⟩
      let m' : M := ⟨gG⁻¹ * m * gG, by simpa using hM_norm.conj_mem m hm gG⁻¹⟩
      refine ⟨x₀, ⟨1, rfl⟩, m'.1.1 x₀, ⟨m', rfl⟩, fun he => hx ?_⟩
      have h1 : g (m'.1.1 x₀) = g x₀ := congrArg g he.symm
      rw [hgx] at h1
      simpa [m', gG, Equiv.Perm.mul_apply, Equiv.Perm.inv_def, hgx] using h1
    have hB_univ : B = Set.univ := by
      by_contra hne
      obtain ⟨g, hg, hnot⟩ := hprim.2 B hB_nt hne
      exact hnot (hB_block g hg)
    intro x y
    obtain ⟨mx, hmx⟩ : x ∈ B := hB_univ ▸ Set.mem_univ x
    obtain ⟨my, hmy⟩ : y ∈ B := hB_univ ▸ Set.mem_univ y
    refine ⟨my * mx⁻¹, ?_⟩
    change my.1.1 (mx.1.1⁻¹ x) = y
    rw [← hmx, Equiv.Perm.inv_def, Equiv.symm_apply_apply, hmy]
  have hM_reg : ∀ m : M, m.1.1 x₀ = x₀ → m = 1 := fun m hm => by
    apply Subtype.ext; apply Subtype.ext; apply Equiv.Perm.ext
    intro y
    obtain ⟨m', rfl⟩ := hM_trans x₀ y
    calc m.1.1 (m'.1.1 x₀) = (m * m').1.1 x₀ := rfl
      _ = (m' * m).1.1 x₀ := by rw [hM_comm]
      _ = m'.1.1 (m.1.1 x₀) := rfl
      _ = m'.1.1 x₀ := by rw [hm]
  -- Step 4: Identify `Ω ≃ M ≃ Fin r → ZMod p`, making `G` act `ZMod p`-affinely.
  let : CommGroup M := ⟨hM_comm⟩
  let : Module (ZMod p) (Additive M) :=
    { smul := fun c m => Additive.ofMul (Additive.toMul m ^ c.val)
      one_smul := fun m => by
        change Additive.ofMul (Additive.toMul m ^ (1 : ZMod p).val) = m
        rw [ZMod.val_one p, pow_one]; rfl
      mul_smul := fun c₁ c₂ m => by
        change Additive.ofMul (Additive.toMul m ^ (c₁ * c₂).val) =
          Additive.ofMul ((Additive.toMul m ^ c₂.val) ^ c₁.val)
        rw [← pow_mul, mul_comm c₂.val c₁.val, ZMod.val_mul]
        congr 1
        conv_rhs => rw [← Nat.div_add_mod (c₁.val * c₂.val) p]
        rw [pow_add, pow_mul, hM_pow, one_pow, one_mul]
      smul_zero := fun c => by change Additive.ofMul ((1 : M) ^ c.val) = Additive.ofMul 1; simp
      smul_add := fun c m₁ m₂ => by
        change Additive.ofMul ((Additive.toMul m₁ * Additive.toMul m₂) ^ c.val) =
          Additive.ofMul (Additive.toMul m₁ ^ c.val * Additive.toMul m₂ ^ c.val)
        rw [mul_pow]
      add_smul := fun c₁ c₂ m => by
        change Additive.ofMul (Additive.toMul m ^ (c₁ + c₂).val) =
          Additive.ofMul (Additive.toMul m ^ c₁.val * Additive.toMul m ^ c₂.val)
        rw [← pow_add, ZMod.val_add]
        congr 1
        conv_rhs => rw [← Nat.div_add_mod (c₁.val + c₂.val) p]
        rw [pow_add, pow_mul, hM_pow, one_pow, one_mul]
      zero_smul := fun m => by
        change Additive.ofMul (Additive.toMul m ^ (0 : ZMod p).val) = Additive.ofMul 1
        rw [ZMod.val_zero, pow_zero] }
  let eM : M ≃ Ω :=
    Equiv.ofBijective (fun m => m.1.1 x₀)
      ⟨fun m₁ m₂ he => by
        have : (m₂⁻¹ * m₁).1.1 x₀ = x₀ := by
          change m₂.1.1⁻¹ (m₁.1.1 x₀) = x₀
          have he' : m₁.1.1 x₀ = m₂.1.1 x₀ := he
          rw [he', Equiv.Perm.inv_def, Equiv.symm_apply_apply]
        exact eq_of_inv_mul_eq_one (hM_reg _ this) |>.symm,
       fun y => hM_trans x₀ y⟩
  have hM_card : Fintype.card M = Fintype.card Ω := Fintype.card_congr eM
  let : Module.Finite (ZMod p) (Additive M) := Module.Finite.of_finite
  let b := Module.finBasis (ZMod p) (Additive M)
  let r := Module.finrank (ZMod p) (Additive M)
  let eRep : Additive M ≃ₗ[ZMod p] (Fin r → ZMod p) := b.equivFun
  have hcard_pr : Fintype.card Ω = p ^ r := by
    calc Fintype.card Ω = Fintype.card M := hM_card.symm
      _ = Fintype.card (Additive M) := Fintype.card_congr (Equiv.ofBijective Additive.ofMul
          ⟨fun _ _ h => Additive.ofMul.injective h, fun y => ⟨Additive.toMul y, rfl⟩⟩)
      _ = Fintype.card (Fin r → ZMod p) := Fintype.card_congr eRep.toEquiv
      _ = p ^ r := by simp [ZMod.card, Fintype.card_fin]
  -- Case split on `r`: `r = 0` impossible, `r = 1` gives full `p`-cycle, `r ≥ 2` contradicts `hne4`.
  by_cases hr0 : r = 0
  · rw [hr0, pow_zero] at hcard_pr; omega
  by_cases hr1 : r = 1
  · -- `|Ω| = p`: any nontrivial element of `M` is a full `p`-cycle!
    have hM_card_p : Fintype.card M = p := by rw [hM_card, hcard_pr, hr1, pow_one]
    obtain ⟨m, hm⟩ : ∃ m : M, m ≠ 1 := by
      by_contra h; push Not at h
      have : Fintype.card M ≤ 1 := Fintype.card_le_one_iff.mpr fun a b => by rw [h a, h b]
      have := hp.two_le; omega
    have hord : orderOf m = p := by
      have hd : orderOf m ∣ p := orderOf_dvd_of_pow_eq_one (hM_pow m)
      rcases hp.eq_one_or_self_of_dvd _ hd with h1 | hself
      · exact absurd (orderOf_eq_one_iff.mp h1) hm
      · exact hself
    refine ⟨m.1.1, m.1.2, fun x y => ?_⟩
    obtain ⟨mx, rfl⟩ := eM.surjective x
    obtain ⟨my, rfl⟩ := eM.surjective y
    have hinj : Function.Injective (fun n : Fin p => m ^ n.val) := by
      intro i j hij
      dsimp only at hij
      apply Fin.ext
      by_contra hne
      suffices hlt_imp : ∀ a b : Fin p, m ^ a.val = m ^ b.val → a.val < b.val → False by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hlt_imp i j hij hlt
        · exact hlt_imp j i hij.symm hgt
      intro a b hab hlt
      have hpow1 : m ^ (b.val - a.val) = 1 := by
        have h1 : m ^ b.val * (m ^ a.val)⁻¹ = 1 := by rw [← hab, mul_inv_cancel]
        rw [← Nat.sub_add_cancel (Nat.le_of_lt hlt), pow_add, mul_assoc, mul_inv_cancel, mul_one] at h1
        exact h1
      have hd := orderOf_dvd_of_pow_eq_one hpow1
      rw [hord] at hd
      have := Nat.le_of_dvd (by omega) hd
      omega
    have hpow_surj : Function.Surjective (fun n : Fin p => m ^ n.val) :=
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, by rw [Fintype.card_fin, hM_card_p]⟩).2
    obtain ⟨n, hn⟩ := hpow_surj (my * mx⁻¹)
    dsimp only at hn
    refine ⟨n.val, ?_⟩
    have hact : ∀ k : ℕ, (m.1.1 ^ k) (mx.1.1 x₀) = (m ^ k * mx).1.1 x₀ := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, ih, pow_succ', mul_assoc]; rfl
    change (m.1.1 ^ n.val) (mx.1.1 x₀) = my.1.1 x₀
    rw [hact, hn, mul_assoc, inv_mul_cancel, mul_one]
  · -- `r ≥ 2`: transport `G` to `Fin r → ZMod p` and invoke `affine_cond4_eq_four`!
    have hr2 : 2 ≤ r := by omega
    let eV : Ω ≃ (Fin r → ZMod p) := eM.symm.trans (Additive.ofMul.trans eRep.toEquiv)
    let G' : Subgroup (Perm (Fin r → ZMod p)) := G.map (Equiv.permCongrHom eV).toMonoidHom
    have haff : ∀ g' ∈ G', ∃ (L : (Fin r → ZMod p) →ₗ[ZMod p] (Fin r → ZMod p))
        (c : Fin r → ZMod p), ∀ v, g' v = L v + c := by
      rintro _ ⟨g, hg, rfl⟩
      let m₀ : M := eM.symm (g x₀)
      have hm₀ : m₀.1.1 x₀ = g x₀ := eM.apply_symm_apply (g x₀)
      let h : G := m₀.1⁻¹ * ⟨g, hg⟩
      have hh_fix : h.1 x₀ = x₀ := by
        change m₀.1.1⁻¹ (g x₀) = x₀
        rw [← hm₀, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
      let φh : M →* M :=
        { toFun := fun m => ⟨h * m.1 * h⁻¹, hM_norm.conj_mem m.1 m.2 h⟩
          map_one' := Subtype.ext (by simp)
          map_mul' := fun m₁ m₂ => Subtype.ext (by dsimp; group) }
      let L_add : Additive M →ₗ[ZMod p] Additive M :=
        { toFun := fun m => Additive.ofMul (φh (Additive.toMul m))
          map_add' := fun m₁ m₂ => by
            change Additive.ofMul (φh (Additive.toMul m₁ * Additive.toMul m₂)) = _
            rw [map_mul]; rfl
          map_smul' := fun c m => by
            change Additive.ofMul (φh (Additive.toMul m ^ c.val)) =
              Additive.ofMul (φh (Additive.toMul m) ^ c.val)
            rw [map_pow] }
      let L : (Fin r → ZMod p) →ₗ[ZMod p] (Fin r → ZMod p) :=
        eRep.toLinearMap.comp (L_add.comp eRep.symm.toLinearMap)
      let c : Fin r → ZMod p := eRep (Additive.ofMul m₀)
      refine ⟨L, c, fun v => ?_⟩
      let m : M := Additive.toMul (eRep.symm v)
      have hv_eq : eV.symm v = m.1.1 x₀ := by rfl
      have hgm : g (m.1.1 x₀) = (m₀ * φh m).1.1 x₀ := by
        have hstep : (m₀.1 * (h * m.1 * h⁻¹)).1 x₀ = g (m.1.1 x₀) := by
          have h1 : (h⁻¹).1 x₀ = x₀ := by
            change h.1⁻¹ x₀ = x₀
            exact h.1.symm_apply_eq.mpr hh_fix.symm
          change m₀.1.1 (h.1 (m.1.1 ((h⁻¹).1 x₀))) = g (m.1.1 x₀)
          rw [h1]
          change (m₀.1.1 * (m₀.1.1⁻¹ * g)) (m.1.1 x₀) = g (m.1.1 x₀)
          simp [Equiv.Perm.mul_apply, Equiv.Perm.inv_def]
        exact hstep.symm
      calc (Equiv.permCongrHom eV g) v
          = eV (g (eV.symm v)) := by simp [Equiv.permCongrHom, Equiv.permCongr_apply]
        _ = eV ((m₀ * φh m).1.1 x₀) := by rw [hv_eq, hgm]
        _ = eRep (Additive.ofMul (m₀ * φh m)) := by
            change eRep (Additive.ofMul (eM.symm (eM (m₀ * φh m)))) = _
            rw [eM.symm_apply_apply]
        _ = eRep (Additive.ofMul (φh m) + Additive.ofMul m₀) := by
            apply congrArg eRep
            change Additive.ofMul (m₀ * φh m) = Additive.ofMul (φh m * m₀)
            rw [mul_comm]
        _ = L v + c := by
            rw [map_add]; rfl
    have hcond' : SatisfiesCond4 G' := by
      obtain ⟨n, hn, F, s, hFs, hshift⟩ := hcond
      refine ⟨n, hn, fun i => eV (F i), fun v => s (eV.symm v),
        fun v => by dsimp only; rw [hFs, eV.apply_symm_apply], fun t => ?_⟩
      obtain ⟨g, hg, hgt⟩ := hshift t
      refine ⟨(Equiv.permCongrHom eV) g, ⟨g, hg, rfl⟩, fun v => ?_⟩
      change eV (g (eV.symm v)) = eV (F (t + s (eV.symm v)))
      rw [hgt]
    obtain ⟨hp2, hr_eq2⟩ := affine_cond4_eq_four hr2 haff hcond'
    rw [hp2, hr_eq2] at hcard_pr
    norm_num at hcard_pr
    exact absurd hcard_pr hne4

end FullCyclesInPrefixCodes
