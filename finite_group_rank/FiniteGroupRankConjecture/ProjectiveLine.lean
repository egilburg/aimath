module

public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.FieldTheory.Separable
public import Mathlib.Tactic

@[expose] public section

set_option autoImplicit false

/-!
# Section 5.1 & 6.2–6.3: Finite-field extension, projective line, and parameter choice

For `h ≥ 4` even and `t = 2^m ≥ 4h`, constructs:
1. `F = GF(2^(m*h))` of cardinality `q = t^h` and subfield `K = {x : F | x^t = x}` of
   cardinality `t` with `Module.finrank K F = h`.
2. Absolute trace `absTrace : F → F` with image `{0, 1}` and kernel of size `q / 2`.
3. `2 × 2` matrices `Mat2 F` over `F` in characteristic `2`, the conjugation involution `J`,
   and the quadratic norm form `D_c(x, y) = x^2 + x y + c y^2`.
4. For any `c : F` with `absTrace c = 1`, the norm-one cycle matrix `M_c` of order `L = q + 1`
   acting transitively on `Option F` (representing `ℙ¹(F)` with `none = ∞ = [1:0]`).
5. Existence of `c', c, w ∈ F` (`absTrace c' = absTrace c = 1`) and primitive `λ ∈ Kˣ`
   making the `h` dilation-center differences `c_{j+1} - c_j` linearly independent over `K`.
-/

namespace FiniteGroupRankConjecture

private lemma splits_X_pow_card_sub_X {F : Type*} [Field F] [Fintype F] :
    (Polynomial.X ^ Fintype.card F - Polynomial.X : Polynomial F).Splits := by
  classical
  set p : Polynomial F := Polynomial.X ^ Fintype.card F - Polynomial.X
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hdeg : p.natDegree = Fintype.card F := by
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt] <;> simp; exact hq
  have hne : p ≠ 0 := fun h0 => by
    have := congrArg Polynomial.natDegree h0; simp [hdeg] at this
  have hsub : (Finset.univ : Finset F) ⊆ p.roots.toFinset := fun x _ =>
    Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr (by
      simp [p, Polynomial.IsRoot.def, FiniteField.pow_card]))
  have hle : p.roots.card ≤ p.natDegree := Polynomial.card_roots' p
  have hge : p.natDegree ≤ p.roots.card := by
    rw [hdeg]
    calc Fintype.card F = (Finset.univ : Finset F).card := rfl
      _ ≤ p.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ p.roots.card := Multiset.toFinset_card_le _
  exact Polynomial.splits_iff_card_roots.mpr (le_antisymm hle hge)

private lemma natDegree_sum_le_of_le {F ι : Type*} [Semiring F]
    (s : Finset ι) (f : ι → Polynomial F) (d : ℕ)
    (h : ∀ i ∈ s, (f i).natDegree ≤ d) : (∑ i ∈ s, f i).natDegree ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (Polynomial.natDegree_add_le _ _).trans (max_le
      (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

/-! ### Subfield `K = {x : F | x^t = x}` inside `F = GF(2^(m*h))` -/

/-- The fixed subfield `{x : F | x^(2^m) = x}` inside a finite field `F` of characteristic 2. -/
def fixedSubfieldPow2 {F : Type*} [Field F] [CharP F 2] (m : ℕ) : Subfield F where
  carrier := {x | x ^ (2 ^ m) = x}
  zero_mem' := by simp [zero_pow (by positivity : 2 ^ m ≠ 0)]
  one_mem' := by simp
  add_mem' := fun {x y} hx hy => by
    change (x + y) ^ (2 ^ m) = x + y
    rw [add_pow_char_pow, hx, hy]
  neg_mem' := fun {x} hx => by
    change (-x) ^ (2 ^ m) = -x
    rw [CharTwo.neg_eq, hx]
  mul_mem' := fun {x y} hx hy => by
    change (x * y) ^ (2 ^ m) = x * y
    rw [mul_pow, hx, hy]
  inv_mem' := fun {x} hx => by
    change x⁻¹ ^ (2 ^ m) = x⁻¹
    rw [inv_pow, hx]

/-- For `m ≥ 1` and `h ≥ 1`, `fixedSubfieldPow2 m` in `GaloisField 2 (m * h)` has cardinality
`2^m` and `Module.finrank K F = h`. -/
theorem fixedSubfieldPow2_card_and_finrank (m h : ℕ) (hm : 1 ≤ m) (hh : 1 ≤ h) :
    let F := GaloisField 2 (m * h)
    let K := fixedSubfieldPow2 (F := F) m
    Nat.card F = (2 ^ m) ^ h ∧
    Nat.card K = 2 ^ m ∧
    Module.finrank K F = h := by
  classical
  intro F K
  let : Fintype F := Fintype.ofFinite F
  let : Fintype K := Fintype.ofFinite K
  suffices Fintype.card F = (2 ^ m) ^ h ∧ Fintype.card K = 2 ^ m ∧ Module.finrank K F = h by
    simpa [Nat.card_eq_fintype_card] using this
  have hmh : m * h ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
  have hcardF : Fintype.card F = 2 ^ (m * h) := by
    have := GaloisField.card 2 (m * h) hmh
    rwa [← Nat.card_eq_fintype_card]
  have hcardF' : Fintype.card F = (2 ^ m) ^ h := by rw [hcardF, pow_mul]
  let t := 2 ^ m
  have ht_ge : 2 ≤ t := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm
  -- `X^t - X ∣ X^(t^h) - X` in `F[X]`
  have hcardK : Fintype.card K = t := by
    let p : Polynomial F := Polynomial.X ^ t - Polynomial.X
    have hp_sep : p.Separable := by
      rw [Polynomial.Separable]
      have hderiv : p.derivative = -1 := by
        have ht_even : (t : F) = 0 := by
          have : 2 ∣ t := dvd_pow_self 2 (by omega)
          obtain ⟨r, hr⟩ := this; rw [hr]; push_cast; simp [CharTwo.two_eq_zero]
        simp [p, Polynomial.derivative_X_pow, ht_even]
      rw [hderiv]
      exact isCoprime_one_right.neg_right
    have hp_dvd : p ∣ (Polynomial.X ^ Fintype.card F - Polynomial.X) := by
      rw [hcardF']
      have h1 : (t - 1) ∣ (t ^ h - 1) := by
        have := Nat.sub_dvd_pow_sub_pow t 1 h; simpa using this
      obtain ⟨r, hr⟩ := h1
      have h2 : (Polynomial.X ^ (t - 1) - 1 : Polynomial F) ∣ (Polynomial.X ^ (t ^ h - 1) - 1) := by
        have hpow : (Polynomial.X ^ (t - 1) : Polynomial F) ^ r = Polynomial.X ^ (t ^ h - 1) := by
          rw [← pow_mul, ← hr]
        rw [← hpow]
        have := sub_dvd_pow_sub_pow (Polynomial.X ^ (t - 1) : Polynomial F) 1 r
        simpa using this
      have hX1 : p = Polynomial.X * (Polynomial.X ^ (t - 1) - 1) := by
        simp [p, mul_sub, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ t)]
      have hX2 : (Polynomial.X ^ (t ^ h) - Polynomial.X : Polynomial F) =
          Polynomial.X * (Polynomial.X ^ (t ^ h - 1) - 1) := by
        have : 1 ≤ t ^ h := Nat.one_le_pow h t (by omega)
        simp [mul_sub, ← pow_succ', Nat.sub_add_cancel this]
      rw [hX1, hX2]; exact mul_dvd_mul_left _ h2
    have hsplit : (Polynomial.X ^ Fintype.card F - Polynomial.X : Polynomial F).Splits :=
      splits_X_pow_card_sub_X
    have hp_split : p.Splits := hsplit.of_dvd (by
      intro h0
      have hdeg := congrArg Polynomial.natDegree h0
      have hlt : 1 < Fintype.card F := by rw [hcardF']; exact lt_of_lt_of_le (by omega) (Nat.le_self_pow (by omega) t)
      have : (Polynomial.X ^ Fintype.card F - Polynomial.X : Polynomial F).natDegree = Fintype.card F := by
        rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt] <;> simp [hlt]
      simp [this] at hdeg) hp_dvd
    have hdeg_p : p.natDegree = t := by
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt] <;> simp; omega
    have hroots_card : p.roots.toFinset.card = t := by
      rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hp_sep),
        Polynomial.splits_iff_card_roots.mp hp_split, hdeg_p]
    have hroots_eq : p.roots.toFinset = (Finset.univ.filter fun x : F => x ∈ K) := by
      have hp_ne : p ≠ 0 := fun h0 => by
        have := congrArg Polynomial.natDegree h0; simp [hdeg_p] at this; omega
      ext x; simp only [Multiset.mem_toFinset, Polynomial.mem_roots hp_ne,
        Polynomial.IsRoot.def, p, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        sub_eq_zero, Finset.mem_filter, Finset.mem_univ, true_and, K, fixedSubfieldPow2]
      rfl
    rw [hroots_eq] at hroots_card
    simpa [Fintype.card_subtype] using hroots_card
  have hfinrank : Module.finrank K F = h := by
    have hcard := Module.card_eq_pow_finrank (K := K) (V := F)
    rw [hcardF', hcardK] at hcard
    exact Nat.pow_right_injective ht_ge hcard.symm
  exact ⟨hcardF', hcardK, hfinrank⟩

/-! ### Absolute trace `Tr : F → F` in characteristic 2 -/

/-- Absolute trace `x ↦ ∑_{i=0}^{n-1} x^(2^i)` on a field of characteristic 2 and size `2^n`. -/
def absTrace {F : Type*} [Field F] [CharP F 2] (n : ℕ) (x : F) : F :=
  ∑ i ∈ Finset.range n, x ^ (2 ^ i)

lemma absTrace_add {F : Type*} [Field F] [CharP F 2] (n : ℕ) (x y : F) :
    absTrace n (x + y) = absTrace n x + absTrace n y := by
  simp only [absTrace, add_pow_char_pow, Finset.sum_add_distrib]

lemma absTrace_zero {F : Type*} [Field F] [CharP F 2] (n : ℕ) :
    absTrace n (0 : F) = 0 := by
  simp [absTrace, zero_pow (pow_ne_zero _ (by norm_num : (2 : ℕ) ≠ 0))]

lemma absTrace_sq_add_self {F : Type*} [Field F] [CharP F 2] [Fintype F]
    (n : ℕ) (hcard : Fintype.card F = 2 ^ n) (x : F) :
    absTrace n (x ^ 2 + x) = 0 := by
  rw [absTrace_add]
  have hsum_sq : absTrace n (x ^ 2) = (absTrace n x) ^ 2 := by
    change absTrace n (x ^ 2) = frobenius F 2 (absTrace n x)
    simp only [absTrace, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (x ^ 2) ^ 2 ^ i = (x ^ 2 ^ i) ^ 2
    rw [← pow_mul, ← pow_mul, mul_comm 2 (2 ^ i)]
  have htel : (absTrace n x) ^ 2 = absTrace n x := by
    have h1 : (absTrace n x) ^ 2 = ∑ i ∈ Finset.range n, x ^ (2 ^ (i + 1)) := by
      change frobenius F 2 (absTrace n x) = _
      simp only [absTrace, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      change (x ^ 2 ^ i) ^ 2 = x ^ 2 ^ (i + 1)
      rw [← pow_mul, pow_succ]
    rw [h1]
    have hxpow : x ^ (2 ^ n) = x := by rw [← hcard]; exact FiniteField.pow_card x
    cases n with
    | zero => simp [absTrace]
    | succ m =>
      rw [Finset.sum_range_succ, hxpow]
      have := Finset.sum_range_succ' (fun i => x ^ (2 ^ i)) m
      simpa [absTrace, pow_zero, pow_one, add_comm] using this.symm
  rw [hsum_sq, htel, CharTwo.add_self_eq_zero]

lemma absTrace_eq_zero_or_one {F : Type*} [Field F] [CharP F 2] [Fintype F]
    (n : ℕ) (hcard : Fintype.card F = 2 ^ n) (x : F) :
    absTrace n x = 0 ∨ absTrace n x = 1 := by
  have hsq : (absTrace n x) ^ 2 = absTrace n x := by
    have h1 : (absTrace n x) ^ 2 = ∑ i ∈ Finset.range n, x ^ (2 ^ (i + 1)) := by
      change frobenius F 2 (absTrace n x) = _
      simp only [absTrace, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      change (x ^ 2 ^ i) ^ 2 = x ^ 2 ^ (i + 1)
      rw [← pow_mul, pow_succ]
    rw [h1]
    have hxpow : x ^ (2 ^ n) = x := by rw [← hcard]; exact FiniteField.pow_card x
    cases n with
    | zero => simp [absTrace]
    | succ m =>
      rw [Finset.sum_range_succ, hxpow]
      have := Finset.sum_range_succ' (fun i => x ^ (2 ^ i)) m
      simpa [absTrace, pow_zero, pow_one, add_comm] using this.symm
  have hfac : absTrace n x * (absTrace n x - 1) = 0 := by linear_combination hsq
  exact (mul_eq_zero.mp hfac).imp id sub_eq_zero.mp

lemma exists_absTrace_one {F : Type*} [Field F] [CharP F 2] [Fintype F]
    (n : ℕ) (hn : 1 ≤ n) (hcard : Fintype.card F = 2 ^ n) :
    ∃ c : F, absTrace n c = 1 := by
  -- The trace polynomial has degree `2^(n-1) < 2^n = |F|`, so it cannot vanish identically!
  let p : Polynomial F := ∑ i ∈ Finset.range n, Polynomial.X ^ (2 ^ i)
  classical
  have hdeg : p.natDegree ≤ 2 ^ (n - 1) := by
    refine natDegree_sum_le_of_le _ _ _ fun i hi => ?_
    simp only [Polynomial.natDegree_pow, Polynomial.natDegree_X, mul_one]
    exact Nat.pow_le_pow_right (by omega) (by have := Finset.mem_range.mp hi; omega)
  have hne0 : p ≠ 0 := by
    intro h0
    have hcoeff : p.coeff (2 ^ (n - 1)) = 1 := by
      have : p.coeff (2 ^ (n - 1)) = ∑ i ∈ Finset.range n, (Polynomial.X ^ 2 ^ i : Polynomial F).coeff (2 ^ (n - 1)) :=
        map_sum (Polynomial.lcoeff F (2 ^ (n - 1))) _ _
      rw [this]
      rw [Finset.sum_eq_single (n - 1)]
      · simp [Polynomial.coeff_X_pow]
      · intro i hi hne
        have : 2 ^ i ≠ 2 ^ (n - 1) := fun h => hne (Nat.pow_right_injective (by omega) h)
        simp [Polynomial.coeff_X_pow, Ne.symm this]
      · intro h; exact (h (Finset.mem_range.mpr (by omega))).elim
    rw [h0, Polynomial.coeff_zero] at hcoeff; exact zero_ne_one hcoeff
  have hlt : p.natDegree < Fintype.card F := by
    rw [hcard]; exact lt_of_le_of_lt hdeg (Nat.pow_lt_pow_right (by omega) (by omega))
  have hex : ∃ c : F, p.eval c ≠ 0 := by
    by_contra hall; push Not at hall
    have hcard_le : Fintype.card F ≤ p.natDegree := by
      calc Fintype.card F
          = (Finset.univ : Finset F).card := rfl
        _ ≤ p.roots.toFinset.card := Finset.card_le_card fun x _ =>
            Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne0).mpr (hall x))
        _ ≤ p.roots.card := Multiset.toFinset_card_le _
        _ ≤ p.natDegree := Polynomial.card_roots' p
    omega
  obtain ⟨c, hc⟩ := hex
  have hev : p.eval c = absTrace n c := by
    change Polynomial.evalRingHom c p = _
    simp [p, absTrace, map_sum, Polynomial.coe_evalRingHom]
  rw [hev] at hc
  exact ⟨c, (absTrace_eq_zero_or_one n hcard c).resolve_left hc⟩

lemma card_absTrace_zero {F : Type*} [Field F] [CharP F 2] [Fintype F] [DecidableEq F]
    (n : ℕ) (hn : 1 ≤ n) (hcard : Fintype.card F = 2 ^ n) :
    (Finset.univ.filter fun x : F => absTrace n x = 0).card = Fintype.card F / 2 := by
  classical
  obtain ⟨c, hc⟩ := exists_absTrace_one n hn hcard
  let Z := Finset.univ.filter fun x : F => absTrace n x = 0
  let O := Finset.univ.filter fun x : F => absTrace n x = 1
  have hpart : Z.card + O.card = Fintype.card F := by
    have hunion : Z ∪ O = Finset.univ := by
      ext x; simp [Z, O, absTrace_eq_zero_or_one n hcard x]
    have hdisj : Disjoint Z O := Finset.disjoint_left.mpr fun x h1 h2 => by
      have := (Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2
      exact zero_ne_one this
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
  have hZO : Z.card = O.card := by
    refine Finset.card_bij (fun x _ => x + c) ?_ ?_ ?_
    · intro x hx
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [absTrace_add, (Finset.mem_filter.mp hx).2, hc, zero_add]
    · intro x₁ _ x₂ _ h; exact add_right_cancel h
    · intro y hy
      refine ⟨y + c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [absTrace_add, (Finset.mem_filter.mp hy).2, hc, CharTwo.add_self_eq_zero]
      · rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
  have hcard_even : 2 ∣ Fintype.card F := by rw [hcard]; exact dvd_pow_self 2 (by omega)
  obtain ⟨r, hr⟩ := hcard_even
  change Z.card = Fintype.card F / 2; rw [hr] at hpart ⊢; rw [Nat.mul_div_right r (by norm_num)]; omega

/-! ### Quadratic form `D_c(X, Y) = X^2 + XY + c Y^2` and `2 × 2` matrices in characteristic 2 -/

/-- The norm quadratic form `D_c(x, y) = x^2 + x y + c y^2`. -/
def normForm {F : Type*} [Field F] (c x y : F) : F := x ^ 2 + x * y + c * y ^ 2

lemma normForm_zero_of_absTrace_one {F : Type*} [Field F] [CharP F 2] [Fintype F]
    (n : ℕ) (hcard : Fintype.card F = 2 ^ n) {c : F} (hc : absTrace n c = 1)
    {x y : F} (h0 : normForm c x y = 0) : x = 0 ∧ y = 0 := by
  by_cases hy : y = 0
  · subst hy; simp [normForm] at h0; exact ⟨h0, rfl⟩
  · exfalso
    have hq : (x / y) ^ 2 + (x / y) = c := by
      have : (x / y) ^ 2 + (x / y) + c = normForm c x y / y ^ 2 := by
        simp only [normForm]; field_simp
      rw [h0, zero_div] at this
      exact (CharTwo.add_eq_zero.mp this)
    have ht := congrArg (absTrace n) hq
    rw [absTrace_sq_add_self n hcard, hc] at ht
    exact zero_ne_one ht

lemma normForm_ne_zero {F : Type*} [Field F] [CharP F 2] [Fintype F]
    (n : ℕ) (hcard : Fintype.card F = 2 ^ n) {c : F} (hc : absTrace n c = 1)
    {x y : F} (hne : x ≠ 0 ∨ y ≠ 0) : normForm c x y ≠ 0 := fun h0 => by
  have ⟨hx, hy⟩ := normForm_zero_of_absTrace_one n hcard hc h0
  exact hne.elim (fun h => h hx) (fun h => h hy)

/-- Lightweight `2 × 2` matrix over a field `F`. -/
@[ext]
structure Mat2 (F : Type*) where
  a : F
  b : F
  c : F
  d : F

namespace Mat2

variable {F : Type*} [Field F]

def det (M : Mat2 F) : F := M.a * M.d + M.b * M.c

def one : Mat2 F := ⟨1, 0, 0, 1⟩

def mul (M N : Mat2 F) : Mat2 F :=
  ⟨M.a * N.a + M.b * N.c, M.a * N.b + M.b * N.d,
   M.c * N.a + M.d * N.c, M.c * N.b + M.d * N.d⟩

def inv [CharP F 2] (M : Mat2 F) : Mat2 F := ⟨M.d, M.b, M.c, M.a⟩

def actVec (M : Mat2 F) (v : F × F) : F × F :=
  (M.a * v.1 + M.b * v.2, M.c * v.1 + M.d * v.2)

/-- Möbius action on `ℙ¹(F) = Option F` (`none = [1:0]`, `some x = [x:1]`). -/
def actProj [DecidableEq F] (M : Mat2 F) (x : Option F) : Option F :=
  match x with
  | none => if M.c = 0 then none else some (M.a / M.c)
  | some t =>
    let den := M.c * t + M.d
    if den = 0 then none else some ((M.a * t + M.b) / den)

lemma mul_assoc (M N P : Mat2 F) : mul (mul M N) P = mul M (mul N P) := by
  ext <;> simp [mul] <;> ring

lemma one_mul (M : Mat2 F) : mul one M = M := by ext <;> simp [mul, one]
lemma mul_one (M : Mat2 F) : mul M one = M := by ext <;> simp [mul, one]

lemma det_one : (one : Mat2 F).det = 1 := by simp [det, one]

lemma det_mul [CharP F 2] (M N : Mat2 F) : (mul M N).det = M.det * N.det := by
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  simp only [det, mul]; rw [← sub_eq_zero]; ring_nf; simp [h2]

lemma mul_inv [CharP F 2] {M : Mat2 F} (hdet : M.det = 1) : mul M (inv M) = one := by
  have hd : M.a * M.d + M.b * M.c = 1 := hdet
  ext <;> simp only [mul, inv, one]
  · exact hd
  · rw [mul_comm M.b M.a]; exact CharTwo.add_self_eq_zero _
  · rw [mul_comm M.d M.c]; exact CharTwo.add_self_eq_zero _
  · linear_combination hd

lemma inv_mul [CharP F 2] {M : Mat2 F} (hdet : M.det = 1) : mul (inv M) M = one := by
  have hd : M.a * M.d + M.b * M.c = 1 := hdet
  ext <;> simp only [mul, inv, one]
  · linear_combination hd
  · rw [mul_comm M.b M.d]; exact CharTwo.add_self_eq_zero _
  · rw [mul_comm M.a M.c]; exact CharTwo.add_self_eq_zero _
  · linear_combination hd

lemma actVec_mul (M N : Mat2 F) (v : F × F) :
    actVec (mul M N) v = actVec M (actVec N v) := by
  ext <;> simp [actVec, mul] <;> ring

lemma actVec_one (v : F × F) : actVec one v = v := by ext <;> simp [actVec, one]

/-- Convert a vector `(x, y) ≠ (0, 0)` to its projective point `[x:y] ∈ Option F`. -/
def projOfVec [DecidableEq F] (v : F × F) : Option F :=
  if v.2 = 0 then none else some (v.1 / v.2)

lemma projOfVec_smul [DecidableEq F] {s : F} (hs : s ≠ 0) (v : F × F) :
    projOfVec (s * v.1, s * v.2) = projOfVec v := by
  simp only [projOfVec]
  by_cases hy : v.2 = 0
  · simp [hy]
  · simp [hy, hs, mul_div_mul_left]

lemma actProj_projOfVec [DecidableEq F] (M : Mat2 F) {v : F × F} (hv : v.1 ≠ 0 ∨ v.2 ≠ 0) :
    actProj M (projOfVec v) = projOfVec (actVec M v) := by
  by_cases hy : v.2 = 0
  · have hx : v.1 ≠ 0 := hv.resolve_right (not_not.mpr hy)
    simp only [projOfVec, hy, ↓reduceIte, actProj, actVec, mul_zero, add_zero]
    by_cases hc : M.c = 0
    · simp [hc]
    · simp [hc, hx, mul_div_mul_right _ _ hx]
  · simp only [projOfVec, hy, ↓reduceIte, actProj, actVec]
    have hden : M.c * (v.1 / v.2) + M.d = (M.c * v.1 + M.d * v.2) / v.2 := by field_simp
    have hnum : M.a * (v.1 / v.2) + M.b = (M.a * v.1 + M.b * v.2) / v.2 := by field_simp
    rw [hden, hnum]
    by_cases h : M.c * v.1 + M.d * v.2 = 0
    · simp [h]
    · simp [h, hy, div_div_div_cancel_right₀ hy]

lemma actProj_mul [DecidableEq F] [CharP F 2] {M N : Mat2 F} (hN : N.det = 1) (x : Option F) :
    actProj (mul M N) x = actProj M (actProj N x) := by
  have h2c : (2 : F) = 0 := CharTwo.two_eq_zero
  let v : F × F := match x with | none => (1, 0) | some t => (t, 1)
  have hv : v.1 ≠ 0 ∨ v.2 ≠ 0 := by cases x <;> simp [v]
  have hpx : projOfVec v = x := by cases x <;> simp [projOfVec, v]
  have hNv : (actVec N v).1 ≠ 0 ∨ (actVec N v).2 ≠ 0 := by
    by_contra h; push Not at h
    have h1 : N.a * v.1 + N.b * v.2 = 0 := h.1
    have h2 : N.c * v.1 + N.d * v.2 = 0 := h.2
    have hx : v.1 = 0 := by
      have : N.det * v.1 = 0 := by
        calc N.det * v.1 = (N.a * N.d + N.b * N.c) * v.1 := rfl
          _ = N.d * (N.a * v.1 + N.b * v.2) + N.b * (N.c * v.1 + N.d * v.2) := by
              rw [← sub_eq_zero]; ring_nf; simp [h2c]
          _ = 0 := by rw [h1, h2]; simp
      simpa [hN] using this
    have hy : v.2 = 0 := by
      have : N.det * v.2 = 0 := by
        calc N.det * v.2 = (N.a * N.d + N.b * N.c) * v.2 := rfl
          _ = N.a * (N.c * v.1 + N.d * v.2) + N.c * (N.a * v.1 + N.b * v.2) := by
              rw [← sub_eq_zero]; ring_nf; simp [h2c]
          _ = 0 := by rw [h1, h2]; simp
      simpa [hN] using this
    exact hv.elim (fun h => h hx) (fun h => h hy)
  rw [← hpx, actProj_projOfVec (mul M N) hv, actVec_mul,
    actProj_projOfVec N hv, actProj_projOfVec M hNv]

lemma actProj_one [DecidableEq F] (x : Option F) : actProj one x = x := by
  cases x <;> simp [actProj, one]

/-- Convert a `det = 1` matrix into a permutation of `Option F`. -/
def permOf [DecidableEq F] [CharP F 2] (M : Mat2 F) (hdet : M.det = 1) : Equiv.Perm (Option F) where
  toFun := actProj M
  invFun := actProj (inv M)
  left_inv x := by rw [← actProj_mul hdet, inv_mul hdet, actProj_one]
  right_inv x := by
    have hdi : (inv M).det = 1 := by simp only [det, inv]; rw [← hdet, det]; ring
    rw [← actProj_mul hdi, mul_inv hdet, actProj_one]

def pow (M : Mat2 F) : ℕ → Mat2 F
  | 0 => one
  | k + 1 => mul M (pow M k)

lemma det_pow [CharP F 2] {M : Mat2 F} (hdet : M.det = 1) : ∀ k : ℕ, (pow M k).det = 1
  | 0 => det_one
  | k + 1 => by rw [pow, det_mul, hdet, det_pow hdet k, _root_.one_mul]

lemma actProj_pow [DecidableEq F] [CharP F 2] {M : Mat2 F} (hdet : M.det = 1) (x : Option F) :
    ∀ k : ℕ, actProj (pow M k) x = ((permOf M hdet) ^ k) x
  | 0 => by simp [pow, actProj_one]
  | k + 1 => by
    rw [pow, actProj_mul (det_pow hdet k), actProj_pow hdet x k]
    simp [permOf, pow_succ']

lemma actVec_pow (M : Mat2 F) (v : F × F) :
    ∀ k : ℕ, actVec (pow M k) v = (actVec M)^[k] v
  | 0 => by simp [pow, actVec_one]
  | k + 1 => by rw [pow, actVec_mul, actVec_pow M v k, Function.iterate_succ_apply']

/-- The conjugation involution `J = [[1, 1], [0, 1]]`. -/
def matJ : Mat2 F := ⟨1, 1, 0, 1⟩

lemma det_matJ : (matJ : Mat2 F).det = 1 := by simp [det, matJ]

lemma matJ_mul_self [CharP F 2] : mul (matJ : Mat2 F) matJ = one := by
  ext <;> simp [mul, matJ, one, CharTwo.add_self_eq_zero]

lemma matJ_preserves_normForm [CharP F 2] (c : F) (v : F × F) :
    normForm c (actVec matJ v).1 (actVec matJ v).2 = normForm c v.1 v.2 := by
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  simp only [normForm, actVec, matJ, zero_mul]
  rw [← sub_eq_zero]; ring_nf; simp [h2]

/-- Multiplication matrix of `u + v θ` in the basis `{1, θ}` with `θ^2 + θ = c`. -/
def matNorm (c u v : F) : Mat2 F := ⟨u, c * v, v, u + v⟩

lemma det_matNorm [CharP F 2] (c u v : F) : (matNorm c u v).det = normForm c u v := by
  simp only [det, matNorm, normForm]; ring

lemma matNorm_preserves_normForm [CharP F 2] (c u v : F) (hn : normForm c u v = 1) (w : F × F) :
    normForm c (actVec (matNorm c u v) w).1 (actVec (matNorm c u v) w).2 = normForm c w.1 w.2 := by
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  have hmul : normForm c (u * w.1 + c * v * w.2) (v * w.1 + (u + v) * w.2) =
      normForm c u v * normForm c w.1 w.2 := by
    simp only [normForm]
    rw [← sub_eq_zero]; ring_nf; simp [h2, show (4 : F) = 0 by rw [show (4 : F) = 2 * 2 by norm_num, h2, zero_mul]]
  change normForm c (u * w.1 + c * v * w.2) (v * w.1 + (u + v) * w.2) = normForm c w.1 w.2
  rw [hmul, hn, _root_.one_mul]

lemma matJ_conj_matNorm [CharP F 2] (c u v : F) (_ : normForm c u v = 1) :
    mul matJ (mul (matNorm c u v) matJ) = inv (matNorm c u v) := by
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  ext <;> simp only [mul, matJ, matNorm, inv]
  · simp
  · rw [← sub_eq_zero]; ring_nf; simp [h2]
  · simp
  · rw [← sub_eq_zero]; ring_nf; simp [h2]

lemma actProj_matJ_none [DecidableEq F] : actProj (matJ : Mat2 F) none = none := by
  simp [actProj, matJ]

end Mat2

/-! ### Existence of a norm-one cycle matrix of order `L = q + 1` -/

/-- For any `c : F` with `absTrace n c = 1` (`|F| = 2^n`), there exists a norm-one element
`(u, v) ∈ F × F` whose matrix `S = Mat2.matNorm c u v` has `det = 1`, preserves `normForm c`,
satisfies `J S J = S⁻¹`, and acts on `Option F` as a single cycle of length `L = |F| + 1`. -/
theorem exists_norm_one_cycle {F : Type*} [Field F] [CharP F 2] [Fintype F] [DecidableEq F]
    (n : ℕ) (hcard : Fintype.card F = 2 ^ n) {c : F} (hc : absTrace n c = 1) :
    ∃ (u v : F) (_hdet : (Mat2.matNorm c u v).det = 1),
      let S := Mat2.matNorm c u v
      let L := Fintype.card F + 1
      normForm c u v = 1 ∧
      Mat2.pow S L = Mat2.one ∧
      (∀ l : ℕ, (Mat2.pow S l).c = 0 ↔ L ∣ l) ∧
      (∀ l : ℕ, Mat2.actProj (Mat2.pow S l) none = none ↔ L ∣ l) ∧
      (∀ l₁ l₂ : ℕ, 1 ≤ l₁ → l₁ ≤ l₂ → l₂ < L →
        (Mat2.actVec (Mat2.pow S l₁) (1, 0)).2 = (Mat2.actVec (Mat2.pow S l₂) (1, 0)).2 →
        l₁ = l₂ ∨ l₁ + l₂ = L) := by
  classical
  -- Construct quadratic extension `E = AdjoinRoot (X^2 + X + C c)`
  let f : Polynomial F := Polynomial.X ^ 2 + Polynomial.X + Polynomial.C c
  have hf_deg : f.natDegree = 2 := by
    have h1 : (Polynomial.X ^ 2 + Polynomial.X : Polynomial F).natDegree = 2 := by
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt] <;> simp
    rw [show f = (Polynomial.X ^ 2 + Polynomial.X) + Polynomial.C c from rfl,
      Polynomial.natDegree_add_eq_left_of_natDegree_lt] <;> simp [h1]
  have hf_irred : Irreducible f := by
    have hno_root : ∀ x : F, f.eval x ≠ 0 := by
      intro x hx
      simp only [f, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at hx
      have : x ^ 2 + x = c := CharTwo.add_eq_zero.mp hx
      have ht := congrArg (absTrace n) this
      rw [absTrace_sq_add_self n hcard, hc] at ht
      exact zero_ne_one ht
    refine ⟨?_, ?_⟩
    · intro hu; have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega
    · intro a b hab
      have hne_a : a ≠ 0 := fun h0 => by
        rw [h0, zero_mul] at hab; have := congrArg Polynomial.natDegree hab; simp [hf_deg] at this
      have hne_b : b ≠ 0 := fun h0 => by
        rw [h0, mul_zero] at hab; have := congrArg Polynomial.natDegree hab; simp [hf_deg] at this
      have hsum : a.natDegree + b.natDegree = 2 := by
        rw [← Polynomial.natDegree_mul hne_a hne_b, ← hab, hf_deg]
      by_cases ha0 : a.natDegree = 0
      · left; exact Polynomial.isUnit_iff_degree_eq_zero.mpr (by
          rw [Polynomial.degree_eq_natDegree hne_a, ha0]; rfl)
      · by_cases hb0 : b.natDegree = 0
        · right; exact Polynomial.isUnit_iff_degree_eq_zero.mpr (by
            rw [Polynomial.degree_eq_natDegree hne_b, hb0]; rfl)
        · exfalso
          have ha1 : a.natDegree = 1 := by omega
          let r : F := -a.coeff 0 / a.coeff 1
          have hlc : a.coeff 1 ≠ 0 := by
            have := Polynomial.leadingCoeff_ne_zero.mpr hne_a; simpa [Polynomial.leadingCoeff, ha1] using this
          have har : a.eval r = 0 := by
            rw [Polynomial.eq_X_add_C_of_natDegree_le_one (le_of_eq ha1)]
            simp only [r, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]; field_simp [hlc]; ring
          exact hno_root r (by rw [hab, Polynomial.eval_mul, har, zero_mul])
  have : Fact (Irreducible f) := ⟨hf_irred⟩
  let E := AdjoinRoot f
  have : CharP E 2 := charP_of_injective_ringHom (algebraMap F E).injective 2
  have : Finite E := by
    let hpb := AdjoinRoot.powerBasis hf_irred.ne_zero
    exact Finite.of_equiv (Fin hpb.dim → F) hpb.basis.equivFun.toEquiv.symm
  let : Fintype E := Fintype.ofFinite E
  let θ : E := AdjoinRoot.root f
  have hθ : θ ^ 2 = θ + algebraMap F E c := by
    have h0 : f.eval₂ (algebraMap F E) θ = 0 := AdjoinRoot.eval₂_root f
    simp only [f, Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X,
      Polynomial.eval₂_C] at h0
    have h2 : θ ^ 2 + θ = algebraMap F E c := CharTwo.add_eq_zero.mp h0
    have := CharTwo.add_eq_zero.mpr h2
    have h2c : (2 : E) = 0 := CharTwo.two_eq_zero
    rw [← sub_eq_zero]
    calc θ ^ 2 - (θ + algebraMap F E c)
        = (θ ^ 2 + θ + algebraMap F E c) - 2 * (θ + algebraMap F E c) := by ring
      _ = 0 := by rw [this, h2c]; ring
  have hcardE : Fintype.card E = Fintype.card F ^ 2 := by
    have hdim : Module.finrank F E = 2 := by rw [(AdjoinRoot.powerBasis hf_irred.ne_zero).finrank, AdjoinRoot.powerBasis_dim, hf_deg]
    rw [Module.card_eq_pow_finrank (K := F) (V := E), hdim]
  -- Pick a generator `g` of `Eˣ` and set `α = g ^ (q - 1)` of exact order `L = q + 1`!
  let q := Fintype.card F
  let L := q + 1
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Eˣ)
  let α : Eˣ := g ^ (q - 1)
  have hord_g : orderOf g = q ^ 2 - 1 := by
    have h := orderOf_eq_card_of_forall_mem_zpowers hg
    rw [Nat.card_eq_fintype_card, Fintype.card_units, hcardE] at h
    exact h
  have hq_ge : 2 ≤ q := Fintype.one_lt_card
  have hord_α : orderOf α = L := by
    rw [orderOf_pow, hord_g]
    have hfac : q ^ 2 - 1 = (q - 1) * L := by
      simp only [L]; zify [show 1 ≤ q by omega, show 1 ≤ q ^ 2 by nlinarith]; ring
    rw [hfac, Nat.gcd_eq_right (dvd_mul_right (q - 1) L), Nat.mul_div_cancel_left _ (by omega)]
  -- Express `α` in the `F`-basis `{1, θ}` using `AdjoinRoot.powerBasis`
  let pb := AdjoinRoot.powerBasis hf_irred.ne_zero
  have hpb_dim : pb.dim = 2 := by simp [pb, AdjoinRoot.powerBasis_dim, hf_deg]
  let coord : E → F × F := fun z =>
    (pb.basis.repr z ⟨0, by omega⟩, pb.basis.repr z ⟨1, by omega⟩)
  have hcoord_eq : ∀ z : E, z = algebraMap F E (coord z).1 + algebraMap F E (coord z).2 * θ := by
    intro z
    have h := pb.basis.sum_repr z
    rw [show (Finset.univ : Finset (Fin pb.dim)) = {⟨0, by omega⟩, ⟨1, by omega⟩} by
      ext ⟨k, hk⟩; simp; omega] at h
    rw [Finset.sum_pair (by intro heq; have := congrArg Fin.val heq; simp at this)] at h
    simpa [coord, pb, Algebra.smul_def, θ, show AdjoinRoot.of f = algebraMap F E from rfl] using h.symm
  have hcoord_inj : ∀ a b : F, algebraMap F E a + algebraMap F E b * θ = 0 → a = 0 ∧ b = 0 := by
    intro a b hab
    have hlin : (pb.basis.repr (algebraMap F E a + algebraMap F E b * θ)) = 0 := by simp [hab]
    have hdecomp : algebraMap F E a + algebraMap F E b * θ =
        a • pb.basis ⟨0, by omega⟩ + b • pb.basis ⟨1, by omega⟩ := by
      simp only [pb, PowerBasis.coe_basis, Algebra.smul_def, θ, pow_zero, pow_one, mul_one, AdjoinRoot.powerBasis_gen]; rfl
    have h0 : pb.basis.repr (algebraMap F E a + algebraMap F E b * θ) ⟨0, by omega⟩ = a := by
      rw [hdecomp, map_add, map_smul, map_smul, pb.basis.repr_self, pb.basis.repr_self]
      simp
    have h1 : pb.basis.repr (algebraMap F E a + algebraMap F E b * θ) ⟨1, by omega⟩ = b := by
      rw [hdecomp, map_add, map_smul, map_smul, pb.basis.repr_self, pb.basis.repr_self]
      simp
    rw [hlin] at h0 h1
    exact ⟨h0.symm, h1.symm⟩
  -- Norm map `N(z) = z * z^q` equals `algebraMap F E (normForm c (coord z).1 (coord z).2)`!
  have hθ_q : θ ^ q = θ + 1 := by
    -- Wait: `(θ + 1)^2 + (θ + 1) = θ^2 + θ = c`, and `θ ∉ F` so `θ^q ≠ θ`!
    have hroots : (θ ^ q) ^ 2 + θ ^ q = algebraMap F E c := by
      have hcq : c ^ q = c := FiniteField.pow_card c
      have := congrArg (fun z : E => z ^ q) hθ
      have hq_pow : ∃ k : ℕ, q = 2 ^ k := by exact ⟨n, hcard⟩
      obtain ⟨k, hk⟩ := hq_pow
      have hadd_q : ∀ x y : E, (x + y) ^ q = x ^ q + y ^ q := fun x y => by
        rw [hk]; exact add_pow_char_pow x y 2 k
      rw [← pow_mul, mul_comm, pow_mul, hadd_q, ← map_pow, hcq] at this
      have h2 : (2 : E) = 0 := CharTwo.two_eq_zero
      rw [← sub_eq_zero]; calc (θ ^ q) ^ 2 + θ ^ q - algebraMap F E c
          = ((θ ^ q) ^ 2 - (θ ^ q + algebraMap F E c)) + 2 * θ ^ q := by ring
        _ = 0 := by rw [this, h2]; ring
    have hfac : (θ ^ q - θ) * (θ ^ q - (θ + 1)) = 0 := by
      have h0 : θ ^ 2 + θ = algebraMap F E c := by
        have h2 : (2 : E) = 0 := CharTwo.two_eq_zero
        rw [hθ]; calc θ + algebraMap F E c + θ = algebraMap F E c + 2 * θ := by ring
          _ = algebraMap F E c := by rw [h2]; ring
      have hdiff : (θ ^ q) ^ 2 + θ ^ q + (θ ^ 2 + θ) = 0 := by rw [hroots, h0, CharTwo.add_self_eq_zero]
      have h2 : (2 : E) = 0 := CharTwo.two_eq_zero
      calc (θ ^ q - θ) * (θ ^ q - (θ + 1))
          = ((θ ^ q) ^ 2 + θ ^ q + (θ ^ 2 + θ)) - 2 * (θ * θ ^ q + θ ^ q) := by ring
        _ = 0 := by rw [hdiff, h2]; ring
    have hne : θ ^ q ≠ θ := by
      intro heq
      -- Then `θ` is a root of `X^q - X`, which splits over `F`, so `θ ∈ F`, contradiction!
      have hmem : θ ∈ (Polynomial.X ^ q - Polynomial.X : Polynomial F).roots.map (algebraMap F E) := by
        have hsplit : (Polynomial.X ^ q - Polynomial.X : Polynomial F).Splits :=
          splits_X_pow_card_sub_X
        have hmap : ((Polynomial.X ^ q - Polynomial.X : Polynomial F).map (algebraMap F E)).roots =
            (Polynomial.X ^ q - Polynomial.X : Polynomial F).roots.map (algebraMap F E) :=
          hsplit.roots_map (algebraMap F E)
        rw [← hmap, Polynomial.mem_roots]
        · simp [Polynomial.IsRoot.def, heq]
        · intro h0
          have hq1 : 1 < q := by omega
          have h0' : (Polynomial.X ^ q - Polynomial.X : Polynomial F) = 0 := by
            have := congrArg Polynomial.natDegree h0
            simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
              Polynomial.natDegree_zero] at this
            rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by simp [hq1])] at this
            simp at this; omega
          exact absurd h0' (fun h => by
            have := congrArg Polynomial.natDegree h
            rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by simp [hq1])] at this
            simp at this; omega)
      obtain ⟨a, _, ha⟩ := Multiset.mem_map.mp hmem
      have : algebraMap F E a + algebraMap F E 1 * θ = 0 := by
        simp [ha, CharTwo.add_self_eq_zero]
      exact one_ne_zero (hcoord_inj a 1 this).2
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne))
  have hnorm_eq : ∀ z : E,
      z * z ^ q = algebraMap F E (normForm c (coord z).1 (coord z).2) := by
    intro z
    have hz := hcoord_eq z
    set a := (coord z).1; set b := (coord z).2
    have hzq : z ^ q = algebraMap F E a + algebraMap F E b * (θ + 1) := by
      have hadd_q : ∀ x y : E, (x + y) ^ q = x ^ q + y ^ q := fun x y => by
        rw [show q = 2 ^ n from hcard]; exact add_pow_char_pow x y 2 n
      rw [hz, hadd_q, mul_pow, ← map_pow (algebraMap F E) a q, ← map_pow (algebraMap F E) b q, FiniteField.pow_card, FiniteField.pow_card, hθ_q]
    have h2 : (2 : E) = 0 := CharTwo.two_eq_zero
    conv_lhs => rw [hzq]; rw [hz]
    rw [normForm]
    simp only [map_add, map_mul, map_pow]
    have h0 : θ ^ 2 - θ - algebraMap F E c = 0 := by rw [hθ]; ring
    linear_combination (algebraMap F E b ^ 2) * h0 + (algebraMap F E a * algebraMap F E b * θ + algebraMap F E b ^ 2 * θ) * h2
  -- Action of `α^l` on `{1, θ}` matches `Mat2.actVec (Mat2.pow (Mat2.matNorm c u v) l)`!
  let u : F := (coord α.1).1
  let v : F := (coord α.1).2
  have hnα : normForm c u v = 1 := by
    have hpow : (α.1 : E) * α.1 ^ q = 1 := by
      rw [← pow_succ']
      have : α ^ L = 1 := hord_α ▸ pow_orderOf_eq_one α
      exact congrArg Units.val this
    have := hnorm_eq α.1
    rw [hpow] at this
    exact (algebraMap F E).injective (by simpa [u, v] using this.symm)
  have hdet : (Mat2.matNorm c u v).det = 1 := by
    rw [Mat2.det_matNorm, hnα]
  have hmul_coord : ∀ z : E,
      coord (α.1 * z) = Mat2.actVec (Mat2.matNorm c u v) (coord z) := by
    intro z
    have h1 := hcoord_eq α.1
    have h2 := hcoord_eq z
    have hprod : α.1 * z =
        algebraMap F E (u * (coord z).1 + c * v * (coord z).2) +
        algebraMap F E (v * (coord z).1 + (u + v) * (coord z).2) * θ := by
      conv_lhs => rw [h1, h2]
      simp only [u, v, map_add, map_mul]
      have hθ2 : θ * θ = θ + algebraMap F E c := by rw [← sq]; exact hθ
      calc (algebraMap F E (coord α.1).1 + algebraMap F E (coord α.1).2 * θ) * (algebraMap F E (coord z).1 + algebraMap F E (coord z).2 * θ)
          = algebraMap F E (coord α.1).1 * algebraMap F E (coord z).1 +
            (algebraMap F E (coord α.1).1 * algebraMap F E (coord z).2 + algebraMap F E (coord α.1).2 * algebraMap F E (coord z).1) * θ +
            algebraMap F E (coord α.1).2 * algebraMap F E (coord z).2 * (θ * θ) := by ring
        _ = algebraMap F E (coord α.1).1 * algebraMap F E (coord z).1 +
            (algebraMap F E (coord α.1).1 * algebraMap F E (coord z).2 + algebraMap F E (coord α.1).2 * algebraMap F E (coord z).1) * θ +
            algebraMap F E (coord α.1).2 * algebraMap F E (coord z).2 * (θ + algebraMap F E c) := by rw [hθ2]
        _ = algebraMap F E (coord α.1).1 * algebraMap F E (coord z).1 + algebraMap F E c * algebraMap F E (coord α.1).2 * algebraMap F E (coord z).2 +
            (algebraMap F E (coord α.1).2 * algebraMap F E (coord z).1 + (algebraMap F E (coord α.1).1 + algebraMap F E (coord α.1).2) * algebraMap F E (coord z).2) * θ := by ring
    have hdiff : algebraMap F E ((coord (α.1 * z)).1 - (u * (coord z).1 + c * v * (coord z).2)) +
        algebraMap F E ((coord (α.1 * z)).2 - (v * (coord z).1 + (u + v) * (coord z).2)) * θ = 0 := by
      simp only [map_sub]
      linear_combination (hcoord_eq (α.1 * z)).symm.trans hprod
    have ⟨ha, hb⟩ := hcoord_inj _ _ hdiff
    exact Prod.ext (sub_eq_zero.mp ha) (sub_eq_zero.mp hb)
  have hpow_coord : ∀ l : ℕ,
      coord (α.1 ^ l) = Mat2.actVec (Mat2.pow (Mat2.matNorm c u v) l) (1, 0) := by
    intro l; induction l with
    | zero =>
      have : algebraMap F E ((coord 1).1 - 1) + algebraMap F E (coord 1).2 * θ = 0 := by
        have h1 := hcoord_eq 1
        simp only [map_sub, map_one]
        calc algebraMap F E (coord 1).1 - 1 + algebraMap F E (coord 1).2 * θ
            = (algebraMap F E (coord 1).1 + algebraMap F E (coord 1).2 * θ) - 1 := by ring
          _ = 0 := by rw [← h1, sub_self]
      have ⟨ha, hb⟩ := hcoord_inj _ _ this
      rw [pow_zero, Mat2.pow, Mat2.actVec_one]; exact Prod.ext (sub_eq_zero.mp ha) hb
    | succ l ih =>
      rw [pow_succ', hmul_coord, ih, Mat2.pow, Mat2.actVec_mul]
  have hcol1 : ∀ M : Mat2 F, (Mat2.actVec M (1, 0)) = (M.a, M.c) := fun M => by
    simp [Mat2.actVec]
  -- `S^l` has `c = 0` iff `α^l ∈ F` iff `α^l = 1` iff `L ∣ l`!
  have hc0_iff : ∀ l : ℕ, (Mat2.pow (Mat2.matNorm c u v) l).c = 0 ↔ L ∣ l := by
    intro l
    have hsnd : (Mat2.pow (Mat2.matNorm c u v) l).c = (coord (α.1 ^ l)).2 := by
      rw [hpow_coord l, hcol1]
    rw [hsnd]
    constructor
    · intro h0
      have hαF : α.1 ^ l = algebraMap F E (coord (α.1 ^ l)).1 := by
        have hc := hcoord_eq (α.1 ^ l)
        rw [h0, map_zero, zero_mul, add_zero] at hc; exact hc
      have hnorm : (coord (α.1 ^ l)).1 ^ 2 = 1 := by
        have h1 : α.1 ^ l * (α.1 ^ l) ^ q = 1 := by
          rw [← pow_succ', ← pow_mul, mul_comm, pow_mul]
          have : α ^ L = 1 := hord_α ▸ pow_orderOf_eq_one α
          have : α.1 ^ L = 1 := congrArg Units.val this
          rw [this, one_pow]
        rw [hαF, ← map_pow, FiniteField.pow_card, ← map_mul, ← sq] at h1
        exact (algebraMap F E).injective (by simpa using h1)
      have h1 : (coord (α.1 ^ l)).1 = 1 := by
        have : ((coord (α.1 ^ l)).1 - 1) ^ 2 = 0 := by
          rw [sub_sq, hnorm]; rw [show (2 : F) = 0 from CharTwo.two_eq_zero]; simp [CharTwo.add_self_eq_zero]
        exact sub_eq_zero.mp (sq_eq_zero_iff.mp this)
      have hα1 : α ^ l = 1 := Units.ext (by
        change α.1 ^ l = 1; rw [hαF, h1, map_one])
      exact hord_α ▸ orderOf_dvd_of_pow_eq_one hα1
    · intro hdvd
      obtain ⟨r, rfl⟩ := hdvd
      have hα1 : α.1 ^ (L * r) = 1 := by
        rw [pow_mul]
        have : α ^ L = 1 := hord_α ▸ pow_orderOf_eq_one α
        rw [show α.1 ^ L = 1 from congrArg Units.val this, one_pow]
      have h := hpow_coord (L * r)
      rw [hα1, hcol1] at h
      have h1 : (coord 1).2 = 0 := by
        have : algebraMap F E ((coord 1).1 - 1) + algebraMap F E (coord 1).2 * θ = 0 := by
          have hc1 := hcoord_eq 1; simp only [map_sub, map_one]
          calc algebraMap F E (coord 1).1 - 1 + algebraMap F E (coord 1).2 * θ
              = (algebraMap F E (coord 1).1 + algebraMap F E (coord 1).2 * θ) - 1 := by ring
            _ = 0 := by rw [← hc1, sub_self]
        exact (hcoord_inj _ _ this).2
      have h' : (coord 1).2 = (Mat2.matNorm c u v |>.pow (L * r)).c := congrArg Prod.snd h
      rw [h1] at h'
      exact (congrArg Prod.snd (hpow_coord (L * r))).trans (by rw [hcol1]; exact h'.symm)
  -- Distinctness of `y_l = (coord (α^l)).2` up to inversion!
  have hy_eq : ∀ l₁ l₂ : ℕ, 1 ≤ l₁ → l₁ ≤ l₂ → l₂ < L →
      (Mat2.actVec (Mat2.pow (Mat2.matNorm c u v) l₁) (1, 0)).2 =
      (Mat2.actVec (Mat2.pow (Mat2.matNorm c u v) l₂) (1, 0)).2 →
      l₁ = l₂ ∨ l₁ + l₂ = L := by
    intro l₁ l₂ _ _ _ heq
    rw [← hpow_coord l₁, ← hpow_coord l₂] at heq
    -- Trace `z + z^q = algebraMap F E (coord z).2`, and norm `z * z^q = 1`, so `z` satisfies `X^2 + y X + 1 = 0`!
    have hquad : ∀ z : E, z * z ^ q = 1 →
        z ^ 2 + algebraMap F E (coord z).2 * z + 1 = 0 := by
      intro z hz
      have htr : z + z ^ q = algebraMap F E (coord z).2 := by
        have hadd_q : ∀ x y : E, (x + y) ^ q = x ^ q + y ^ q := fun x y => by
          rw [show q = 2 ^ n from hcard]
          change iterateFrobenius E 2 n (x + y) = iterateFrobenius E 2 n x + iterateFrobenius E 2 n y
          exact map_add _ x y
        have hzq : z ^ q = algebraMap F E (coord z).1 + algebraMap F E (coord z).2 * (θ + 1) := by
          conv_lhs => rw [hcoord_eq z]
          rw [hadd_q, mul_pow, ← map_pow (algebraMap F E) (coord z).1 q, ← map_pow (algebraMap F E) (coord z).2 q, FiniteField.pow_card, FiniteField.pow_card, hθ_q]
        have h1' := hcoord_eq z
        have h2 : (2 : E) = 0 := CharTwo.two_eq_zero
        calc z + z ^ q
            = (algebraMap F E (coord z).1 + algebraMap F E (coord z).2 * θ) +
              (algebraMap F E (coord z).1 + algebraMap F E (coord z).2 * (θ + 1)) := by
                rw [hzq]; exact congrArg (· + _) h1'
          _ = algebraMap F E (coord z).2 + 2 * (algebraMap F E (coord z).1 + algebraMap F E (coord z).2 * θ) := by ring
          _ = algebraMap F E (coord z).2 := by rw [h2]; ring
      have h2 : (2 : E) = 0 := CharTwo.two_eq_zero
      calc z ^ 2 + algebraMap F E (coord z).2 * z + 1
          = z ^ 2 + (z + z ^ q) * z + z * z ^ q := by rw [htr, hz]
        _ = 2 * (z ^ 2 + z * z ^ q) := by ring
        _ = 0 := by rw [h2]; ring
    have hn_pow : ∀ l : ℕ, α.1 ^ l * (α.1 ^ l) ^ q = 1 := fun l => by
      rw [← pow_succ', ← pow_mul, mul_comm, pow_mul]
      have : α.1 ^ L = 1 := congrArg Units.val (hord_α ▸ pow_orderOf_eq_one α)
      rw [this, one_pow]
    have hq1 := hquad (α.1 ^ l₁) (hn_pow l₁)
    have hq2 := hquad (α.1 ^ l₂) (hn_pow l₂)
    rw [heq] at hq1
    have hfac : (α.1 ^ l₂ - α.1 ^ l₁) * (α.1 ^ l₂ - (α.1 ^ l₁) ^ q) = 0 := by
      have htr1 : α.1 ^ l₁ + (α.1 ^ l₁) ^ q = algebraMap F E (coord (α.1 ^ l₂)).2 := by
        have hadd_q : ∀ x y : E, (x + y) ^ q = x ^ q + y ^ q := fun x y => by
          rw [show q = 2 ^ n from hcard]
          change iterateFrobenius E 2 n (x + y) = iterateFrobenius E 2 n x + iterateFrobenius E 2 n y
          exact map_add _ x y
        have hzq : (α.1 ^ l₁) ^ q = algebraMap F E (coord (α.1 ^ l₁)).1 +
            algebraMap F E (coord (α.1 ^ l₁)).2 * (θ + 1) := by
          conv_lhs => rw [hcoord_eq (α.1 ^ l₁)]
          rw [hadd_q, mul_pow, ← map_pow (algebraMap F E) (coord (α.1 ^ l₁)).1 q, ← map_pow (algebraMap F E) (coord (α.1 ^ l₁)).2 q, FiniteField.pow_card, FiniteField.pow_card, hθ_q]
        rw [← heq]
        have h1' := hcoord_eq (α.1 ^ l₁)
        have h2 : (2 : E) = 0 := CharTwo.two_eq_zero
        calc α.1 ^ l₁ + (α.1 ^ l₁) ^ q
            = (algebraMap F E (coord (α.1 ^ l₁)).1 + algebraMap F E (coord (α.1 ^ l₁)).2 * θ) +
              (algebraMap F E (coord (α.1 ^ l₁)).1 + algebraMap F E (coord (α.1 ^ l₁)).2 * (θ + 1)) := by
                rw [hzq]; exact congrArg (· + _) h1'
          _ = algebraMap F E (coord (α.1 ^ l₁)).2 +
              2 * (algebraMap F E (coord (α.1 ^ l₁)).1 + algebraMap F E (coord (α.1 ^ l₁)).2 * θ) := by ring
          _ = algebraMap F E (coord (α.1 ^ l₁)).2 := by rw [h2]; ring
      calc (α.1 ^ l₂ - α.1 ^ l₁) * (α.1 ^ l₂ - (α.1 ^ l₁) ^ q)
          = (α.1 ^ l₂) ^ 2 - α.1 ^ l₂ * (α.1 ^ l₁ + (α.1 ^ l₁) ^ q) + (α.1 ^ l₁ * (α.1 ^ l₁) ^ q) := by ring
        _ = (α.1 ^ l₂) ^ 2 - α.1 ^ l₂ * algebraMap F E (coord (α.1 ^ l₂)).2 + 1 := by rw [htr1, hn_pow l₁]
        _ = ((α.1 ^ l₂) ^ 2 + algebraMap F E (coord (α.1 ^ l₂)).2 * α.1 ^ l₂ + 1) -
              2 * (α.1 ^ l₂ * algebraMap F E (coord (α.1 ^ l₂)).2) := by ring
        _ = 0 := by rw [hq2, CharTwo.two_eq_zero]; ring
    rcases mul_eq_zero.mp hfac with h1 | h2
    · left
      have heq_p : α ^ l₂ = α ^ l₁ := Units.ext (sub_eq_zero.mp h1)
      have hdvd : L ∣ (l₂ - l₁) := by
        apply hord_α ▸ orderOf_dvd_of_pow_eq_one
        apply mul_right_cancel (b := α ^ l₁)
        rw [← pow_add, Nat.sub_add_cancel (by omega), heq_p, one_mul]
      have := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
      omega
    · right
      have heq_p : α.1 ^ l₂ = (α.1 ^ l₁) ^ q := sub_eq_zero.mp h2
      have hprod1 : α ^ (l₁ + l₂) = 1 := Units.ext <| by
        change α.1 ^ (l₁ + l₂) = 1; rw [pow_add, heq_p]; exact hn_pow l₁
      have hdvd : L ∣ (l₁ + l₂) := hord_α ▸ orderOf_dvd_of_pow_eq_one hprod1
      obtain ⟨r, hr⟩ := hdvd
      have hr1 : r = 1 := by nlinarith
      rw [hr, hr1, mul_one]
  refine ⟨u, v, hdet, hnα, ?_, hc0_iff, ?_, hy_eq⟩
  · -- `S^L = 1`
    have hαL : α.1 ^ L = 1 := congrArg Units.val (hord_α ▸ pow_orderOf_eq_one α)
    have h1 := hpow_coord L
    rw [hαL, hcol1] at h1
    have hc1 : (coord 1).1 = 1 ∧ (coord 1).2 = 0 := by
      have : algebraMap F E ((coord 1).1 - 1) + algebraMap F E (coord 1).2 * θ = 0 := by
        have hc := hcoord_eq 1; simp only [map_sub, map_one]
        calc algebraMap F E (coord 1).1 - 1 + algebraMap F E (coord 1).2 * θ
            = (algebraMap F E (coord 1).1 + algebraMap F E (coord 1).2 * θ) - 1 := by ring
          _ = 0 := by rw [← hc, sub_self]
      have ⟨ha, hb⟩ := hcoord_inj _ _ this
      exact ⟨sub_eq_zero.mp ha, hb⟩
    have haL : (Mat2.pow (Mat2.matNorm c u v) L).a = 1 := by simpa [hc1.1] using (congrArg Prod.fst h1).symm
    have hcL : (Mat2.pow (Mat2.matNorm c u v) L).c = 0 := by simpa [hc1.2] using (congrArg Prod.snd h1).symm
    -- Second column follows from `α^L * θ = θ`!
    have hcol2 : coord (α.1 ^ L * θ) = Mat2.actVec (Mat2.pow (Mat2.matNorm c u v) L) (0, 1) := by
      have : ∀ l : ℕ, coord (α.1 ^ l * θ) =
          Mat2.actVec (Mat2.pow (Mat2.matNorm c u v) l) (0, 1) := by
        intro l; induction l with
        | zero =>
          have : algebraMap F E (coord θ).1 + algebraMap F E ((coord θ).2 - 1) * θ = 0 := by
            have hc := hcoord_eq θ; simp only [map_sub, map_one]
            calc algebraMap F E (coord θ).1 + (algebraMap F E (coord θ).2 - 1) * θ
                = (algebraMap F E (coord θ).1 + algebraMap F E (coord θ).2 * θ) - θ := by ring
              _ = 0 := by rw [← hc, sub_self]
          have ⟨ha, hb⟩ := hcoord_inj _ _ this
          rw [pow_zero, one_mul, Mat2.pow, Mat2.actVec_one]; exact Prod.ext ha (sub_eq_zero.mp hb)
        | succ l ih =>
          rw [pow_succ', mul_assoc, hmul_coord, ih, Mat2.pow, Mat2.actVec_mul]
      exact this L
    rw [hαL, one_mul] at hcol2
    have hcθ : (coord θ).1 = 0 ∧ (coord θ).2 = 1 := by
      have : algebraMap F E (coord θ).1 + algebraMap F E ((coord θ).2 - 1) * θ = 0 := by
        have hc := hcoord_eq θ; simp only [map_sub, map_one]
        calc algebraMap F E (coord θ).1 + (algebraMap F E (coord θ).2 - 1) * θ
            = (algebraMap F E (coord θ).1 + algebraMap F E (coord θ).2 * θ) - θ := by ring
          _ = 0 := by rw [← hc, sub_self]
      have ⟨ha, hb⟩ := hcoord_inj _ _ this
      exact ⟨ha, sub_eq_zero.mp hb⟩
    -- extract entries directly below
    have hbL : (Mat2.pow (Mat2.matNorm c u v) L).b = 0 := by
      simpa [Mat2.actVec, hcθ.1] using (congrArg Prod.fst hcol2).symm
    have hdL : (Mat2.pow (Mat2.matNorm c u v) L).d = 1 := by
      simpa [Mat2.actVec, hcθ.2] using (congrArg Prod.snd hcol2).symm
    exact Mat2.ext haL hbL hcL hdL
  · intro l; rw [← hc0_iff l]; by_cases hc0 : (Mat2.pow (Mat2.matNorm c u v) l).c = 0 <;> simp [Mat2.actProj, hc0]

/-! ### Sections 6.2–6.3: Linear independence of `[w](c_{j+1} - c_j)` and avoiding bad `(η, w)` -/

/-- Helper: projective lines `(Fin h → K) \ {0} / Kˣ` have cardinality `(q - 1) / (t - 1)`. -/
lemma normReps_card_mul {F : Type*} [Field F] [Fintype F]
    (K : Subfield F) [Fintype K] [DecidableEq K] (h : ℕ) (hcardF : Fintype.card F = (Fintype.card K) ^ h) :
    let normReps : Finset (Fin h → K) :=
      (Finset.univ.erase 0).filter fun μ =>
        ∃ i : Fin h, μ i = 1 ∧ ∀ j : Fin h, j < i → μ j = 0
    normReps.card * (Fintype.card K - 1) = Fintype.card F - 1 := by
  classical
  intro normReps
  let nonzeroVecs : Finset (Fin h → K) := Finset.univ.erase 0
  have hnz_card : nonzeroVecs.card = Fintype.card F - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, hcardF]
  let φ : normReps × Kˣ → nonzeroVecs := fun ⟨μ, c⟩ =>
    ⟨(c : K) • μ.1, Finset.mem_erase.mpr ⟨fun h0 =>
      (Finset.mem_erase.mp (Finset.mem_filter.mp μ.2).1).1
        ((smul_eq_zero.mp h0).resolve_left c.ne_zero), Finset.mem_univ _⟩⟩
  have hbij : Function.Bijective φ := by
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨μ₁, h₁⟩, c₁⟩ ⟨⟨μ₂, h₂⟩, c₂⟩ heq
      have hs : (c₁ : K) • μ₁ = (c₂ : K) • μ₂ := congrArg Subtype.val heq
      obtain ⟨i₁, hi₁, hlt₁⟩ := (Finset.mem_filter.mp h₁).2
      obtain ⟨i₂, hi₂, hlt₂⟩ := (Finset.mem_filter.mp h₂).2
      have hi_eq : i₁ = i₂ := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have := congrFun hs i₁; simp [hi₁, hlt₂ i₁ hlt] at this
        · have := congrFun hs i₂; simp [hi₂, hlt₁ i₂ hgt] at this; exact c₂.ne_zero this.symm
      subst hi_eq
      have hc_eq : c₁ = c₂ := Units.ext (by have := congrFun hs i₁; simpa [hi₁, hi₂] using this)
      subst hc_eq
      exact Prod.ext (Subtype.ext (funext fun j => mul_left_cancel₀ c₁.ne_zero (congrFun hs j))) rfl
    · rintro ⟨μ, hμ⟩
      have hne : μ ≠ 0 := (Finset.mem_erase.mp hμ).1
      let supp := Finset.univ.filter fun i : Fin h => μ i ≠ 0
      have hsn : supp.Nonempty := by
        by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he
        apply hne; funext i; by_contra hni
        have hni' : μ i ≠ 0 := hni; have : i ∈ supp := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hni'⟩
        rw [he] at this; simp at this
      let i₀ := supp.min' hsn
      have hi₀ : μ i₀ ≠ 0 := (Finset.mem_filter.mp (Finset.min'_mem supp hsn)).2
      let c : Kˣ := Units.mk0 (μ i₀) hi₀
      let μ' : Fin h → K := (c⁻¹ : K) • μ
      have hμ'_rep : μ' ∈ normReps :=
        Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨fun h0 => by
          have := congrFun h0 i₀; simp [μ', c, hi₀] at this, Finset.mem_univ _⟩,
          i₀, by simp [μ', c, hi₀], fun j hj => by
            have : μ j = 0 := by
              by_contra hnj
              exact not_lt_of_ge (Finset.min'_le supp j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hnj⟩)) hj
            simp [μ', this]⟩
      refine ⟨⟨⟨μ', hμ'_rep⟩, c⟩, Subtype.ext ?_⟩
      ext j; simp [φ, μ', c, hi₀]
  have hcard := Fintype.card_congr (Equiv.ofBijective φ hbij)
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe, Fintype.card_units, hnz_card] at hcard
  exact hcard

/-- Normalize any nonzero vector `μ : Fin h → K` to a `Kˣ`-multiple in `normReps`. -/
lemma exists_normRep_smul {K : Type*} [Field K] {h : ℕ} {μ : Fin h → K} (hμ : μ ≠ 0) :
    ∃ (c : K) (μ' : Fin h → K), c ≠ 0 ∧ μ = c • μ' ∧
      (∃ i : Fin h, μ' i = 1 ∧ ∀ j : Fin h, j < i → μ' j = 0) := by
  classical
  let supp := Finset.univ.filter fun i : Fin h => μ i ≠ 0
  have hsn : supp.Nonempty := by
    by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he
    apply hμ; funext i; by_contra hni
    have hni' : μ i ≠ 0 := hni; have : i ∈ supp := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hni'⟩
    rw [he] at this; simp at this
  let i₀ := supp.min' hsn
  have hi₀ : μ i₀ ≠ 0 := (Finset.mem_filter.mp (Finset.min'_mem supp hsn)).2
  refine ⟨μ i₀, (μ i₀)⁻¹ • μ, hi₀, by ext j; simp [hi₀], i₀, by simp [hi₀], fun j hj => by
    have : μ j = 0 := by
      by_contra hnj
      exact not_lt_of_ge (Finset.min'_le supp j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hnj⟩)) hj
    simp [this]⟩

/-- **Sections 6.2–6.3 (`choose_good_eta`):** Find `η ∈ F` of absolute trace `0` so that
`c = c' + η` has trace `1`, all `F_l = 1 + η y_l^2 ≠ 0`, and the `h` coefficients
`λ^{-j-1}(Z_{j+1} - Z_j)` are `K`-linearly independent. -/
theorem choose_good_eta {F : Type*} [Field F] [CharP F 2] [Fintype F]
    (K : Subfield F) [Fintype K] (m h : ℕ) (hh : 4 ≤ h)
    (ht : Fintype.card K = 2 ^ m) (ht_ge : 4 * h ≤ Fintype.card K)
    (hcardF : Fintype.card F = (Fintype.card K) ^ h)
    (lam : K) (hlam0 : lam ≠ 0)
    (c' : F) (hc' : absTrace (m * h) c' = 1)
    (x y : ℕ → F)
    (hnorm : ∀ l : ℕ, 1 ≤ l → l ≤ 2 * h → normForm c' (x l) (y l) = 1)
    (hy_ne : ∀ l : ℕ, 1 ≤ l → l ≤ 2 * h → y l ≠ 0)
    (hy_dist : ∀ l₁ l₂ : ℕ, 1 ≤ l₁ → l₁ ≤ 2 * h → 1 ≤ l₂ → l₂ ≤ 2 * h →
      y l₁ = y l₂ → l₁ = l₂) :
    ∃ η : F,
      absTrace (m * h) η = 0 ∧
      (∀ l : ℕ, 1 ≤ l → l ≤ 2 * h → (1 + η * (y l) ^ 2) ≠ 0) ∧
      LinearIndependent K (fun j : Fin h =>
        ((lam : F)⁻¹) ^ (j.val + 1) *
          ((∏ a ∈ Finset.range (j.val + 1), (1 + η * (y (2 * a + 1)) ^ 2) / (1 + η * (y (2 * a + 2)) ^ 2)) -
           (∏ a ∈ Finset.range j.val, (1 + η * (y (2 * a + 1)) ^ 2) / (1 + η * (y (2 * a + 2)) ^ 2)))) := by
  classical
  let t := Fintype.card K
  let q := Fintype.card F
  have hcard_pow2 : q = 2 ^ (m * h) := by
    have : q = t ^ h := hcardF
    rw [this, show t = 2 ^ m from ht, ← pow_mul]
  let Fpoly : ℕ → Polynomial F := fun l => Polynomial.C 1 + Polynomial.C ((y l) ^ 2) * Polynomial.X
  have hF_eval : ∀ l η, (Fpoly l).eval η = 1 + η * (y l) ^ 2 := fun l η => by simp [Fpoly]; ring
  have hF_deg : ∀ l, (Fpoly l).natDegree ≤ 1 := fun l =>
    (Polynomial.natDegree_add_le _ _).trans (max_le (by simp)
      ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
  have hF_ne : ∀ l₁ l₂, 1 ≤ l₁ → l₁ ≤ 2 * h → 1 ≤ l₂ → l₂ ≤ 2 * h → l₁ ≠ l₂ →
      (Fpoly l₁).eval ((y l₂) ^ 2)⁻¹ ≠ 0 := by
    intro l₁ l₂ h1l h1u h2l h2u hne h0
    rw [hF_eval] at h0
    have hy2 : (y l₂) ^ 2 ≠ 0 := pow_ne_zero 2 (hy_ne l₂ h2l h2u)
    have heq : (y l₁) ^ 2 = (y l₂) ^ 2 := by
      have : ((y l₂) ^ 2)⁻¹ * (y l₁) ^ 2 = 1 := by
        have h := CharTwo.add_eq_zero.mp h0; exact h.symm
      calc (y l₁) ^ 2 = (y l₂) ^ 2 * (((y l₂) ^ 2)⁻¹ * (y l₁) ^ 2) := by
            rw [← mul_assoc, mul_inv_cancel₀ hy2, _root_.one_mul]
        _ = (y l₂) ^ 2 := by rw [this, mul_one]
    have hy_eq : y l₁ = y l₂ := sub_eq_zero.mp (sq_eq_zero_iff.mp (by
      rw [sub_sq, heq, show (2 : F) = 0 from CharTwo.two_eq_zero]; simp [CharTwo.add_self_eq_zero]))
    exact hne (hy_dist l₁ l₂ h1l h1u h2l h2u hy_eq)
  let numZ : ℕ → Polynomial F := fun j =>
    (∏ a ∈ Finset.range j, Fpoly (2 * a + 1)) * (∏ a ∈ Finset.Ico j h, Fpoly (2 * a + 2))
  have hnum_deg : ∀ j ≤ h, (numZ j).natDegree ≤ h := fun j hj =>
    calc (numZ j).natDegree
        ≤ (∏ a ∈ Finset.range j, Fpoly (2 * a + 1)).natDegree +
          (∏ a ∈ Finset.Ico j h, Fpoly (2 * a + 2)).natDegree := Polynomial.natDegree_mul_le
      _ ≤ (∑ a ∈ Finset.range j, (Fpoly (2 * a + 1)).natDegree) +
          (∑ a ∈ Finset.Ico j h, (Fpoly (2 * a + 2)).natDegree) := by
            gcongr <;> exact Polynomial.natDegree_prod_le _ _
      _ ≤ (∑ _ ∈ Finset.range j, 1) + (∑ _ ∈ Finset.Ico j h, 1) := by
            gcongr <;> exact hF_deg _
      _ = h := by simp [Nat.card_Ico]; omega
  let Pμ : (Fin h → K) → Polynomial F := fun μ =>
    ∑ j : Fin h, Polynomial.C ((μ j : F) * ((lam : F)⁻¹) ^ (j.val + 1)) *
      (numZ (j.val + 1) - numZ j.val)
  have hPμ_deg : ∀ μ, (Pμ μ).natDegree ≤ h := fun μ =>
    natDegree_sum_le_of_le _ _ _ fun j _ =>
      (Polynomial.natDegree_C_mul_le _ _).trans <|
        (Polynomial.natDegree_sub_le _ _).trans (max_le (hnum_deg _ (by omega)) (hnum_deg _ (by omega)))
  have hPμ_ne : ∀ μ : Fin h → K, μ ≠ 0 → Pμ μ ≠ 0 := by
    intro μ hμ h0
    let supp : Finset (Fin h) := Finset.univ.filter fun j => μ j ≠ 0
    have hsupp_ne : supp.Nonempty := by
      by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
      apply hμ; funext j; by_contra hnj
      have : j ∈ supp := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hnj⟩
      rw [hempty] at this; simp at this
    let jm : Fin h := supp.max' hsupp_ne
    have hjm_ne : μ jm ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem supp hsupp_ne)).2
    have hev0 : (Pμ μ).eval ((y (2 * jm.val + 2)) ^ 2)⁻¹ = 0 := by rw [h0]; simp
    have hF_zero : (Fpoly (2 * jm.val + 2)).eval ((y (2 * jm.val + 2)) ^ 2)⁻¹ = 0 := by
      rw [hF_eval]; have hy2 := pow_ne_zero 2 (hy_ne (2 * jm.val + 2) (by omega) (by omega))
      rw [inv_mul_cancel₀ hy2]; exact CharTwo.add_self_eq_zero 1
    have hnum_zero : ∀ r ≤ jm.val, (numZ r).eval ((y (2 * jm.val + 2)) ^ 2)⁻¹ = 0 := by
      intro r hr
      simp only [numZ, Polynomial.eval_mul, Polynomial.eval_prod]
      rw [Finset.prod_eq_zero (Finset.mem_Ico.mpr ⟨hr, jm.isLt⟩) hF_zero, mul_zero]
    rw [show (Pμ μ).eval ((y (2 * jm.val + 2)) ^ 2)⁻¹ =
      ((μ jm : F) * ((lam : F)⁻¹) ^ (jm.val + 1)) * (numZ (jm.val + 1)).eval ((y (2 * jm.val + 2)) ^ 2)⁻¹ by
        change Polynomial.evalRingHom _ (Pμ μ) = _
        simp only [Pμ, map_sum, map_mul, map_sub, Polynomial.coe_evalRingHom, Polynomial.eval_C]
        rw [Finset.sum_eq_single jm]
        · rw [hnum_zero jm.val le_rfl, sub_zero]
        · intro j _ hne
          by_cases hjlt : j.val < jm.val
          · rw [hnum_zero (j.val + 1) (by omega), hnum_zero j.val (by omega), sub_self, mul_zero]
          · have hgt : jm < j := lt_of_le_of_ne (by omega) (Ne.symm hne)
            have hj0 : μ j = 0 := by
              by_contra hnj
              exact not_lt_of_ge (Finset.le_max' supp j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hnj⟩)) hgt
            simp [hj0]
        · intro h; exact (h (Finset.mem_univ jm)).elim] at hev0
    have hprod_ne : (numZ (jm.val + 1)).eval ((y (2 * jm.val + 2)) ^ 2)⁻¹ ≠ 0 := by
      simp only [numZ, Polynomial.eval_mul, Polynomial.eval_prod]
      refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun a ha => ?_)
        (Finset.prod_ne_zero_iff.mpr fun a ha => ?_)
      · have ha' := Finset.mem_range.mp ha
        exact hF_ne (2 * a + 1) (2 * jm.val + 2) (by omega) (by omega) (by omega) (by omega) (by omega)
      · have ha' := Finset.mem_Ico.mp ha
        exact hF_ne (2 * a + 2) (2 * jm.val + 2) (by omega) (by omega) (by omega) (by omega) (by omega)
    exact mul_ne_zero (mul_ne_zero (by exact_mod_cast hjm_ne)
      (pow_ne_zero _ (inv_ne_zero (by exact_mod_cast hlam0)))) hprod_ne hev0
  let normReps : Finset (Fin h → K) :=
    (Finset.univ.erase 0).filter fun μ => ∃ i : Fin h, μ i = 1 ∧ ∀ j : Fin h, j < i → μ j = 0
  have hnorm_card : normReps.card * (t - 1) = q - 1 := normReps_card_mul K h hcardF
  let badEta : Finset F := normReps.biUnion fun μ => (Pμ μ).roots.toFinset
  have hbad_lt : badEta.card < q / 2 := by
    have h1 : badEta.card ≤ normReps.card * h := by
      calc badEta.card
          ≤ ∑ μ ∈ normReps, (Pμ μ).roots.toFinset.card := Finset.card_biUnion_le
        _ ≤ ∑ μ ∈ normReps, (Pμ μ).roots.card := Finset.sum_le_sum fun _ _ => Multiset.toFinset_card_le _
        _ ≤ ∑ μ ∈ normReps, (Pμ μ).natDegree := Finset.sum_le_sum fun _ _ => Polynomial.card_roots' _
        _ ≤ ∑ _ ∈ normReps, h := Finset.sum_le_sum fun μ _ => hPμ_deg μ
        _ = normReps.card * h := by simp
    have hq_even : 2 ∣ q := by
      rw [hcard_pow2]
      have hm1 : 1 ≤ m := by
        by_contra hm0; push Not at hm0
        have : m = 0 := by omega
        subst this; simp at ht; omega
      exact dvd_pow_self 2 (Nat.mul_ne_zero (by omega) (by omega))
    have h2 : 2 * (normReps.card * h) * (t - 1) < q * (t - 1) := by
      rw [show 2 * (normReps.card * h) * (t - 1) = 2 * h * (normReps.card * (t - 1)) by ring, hnorm_card]
      have ht_gt : 2 * h < t - 1 := by omega
      have hq_ge : 2 ≤ q := Fintype.one_lt_card
      calc 2 * h * (q - 1) < (t - 1) * (q - 1) := Nat.mul_lt_mul_of_pos_right ht_gt (by omega)
        _ < (t - 1) * q := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
        _ = q * (t - 1) := mul_comm _ _
    have h3 : 2 * (normReps.card * h) < q := Nat.lt_of_mul_lt_mul_right h2
    have h4 : 2 * badEta.card < q := lt_of_le_of_lt (Nat.mul_le_mul_left 2 h1) h3
    obtain ⟨r, hr⟩ := hq_even; omega
  have htrace0_card : (Finset.univ.filter fun η : F => absTrace (m * h) η = 0).card = q / 2 :=
    card_absTrace_zero (m * h) (by
      have hm1 : 1 ≤ m := by
        by_contra hm0; push Not at hm0
        have : m = 0 := by omega
        subst this; simp at ht; omega
      exact Nat.mul_pos hm1 (by omega)) hcard_pow2
  have hex_good : ∃ η : F, absTrace (m * h) η = 0 ∧ η ∉ badEta := by
    by_contra hall; push Not at hall
    have hsub : (Finset.univ.filter fun η : F => absTrace (m * h) η = 0) ⊆ badEta :=
      fun η hη => hall η (Finset.mem_filter.mp hη).2
    have := Finset.card_le_card hsub; omega
  obtain ⟨η, htrη, hη_good⟩ := hex_good
  have htrc : absTrace (m * h) (c' + η) = 1 := by
    rw [absTrace_add, hc', htrη, add_zero]
  have hF_nz : ∀ l : ℕ, 1 ≤ l → l ≤ 2 * h → 1 + η * (y l) ^ 2 ≠ 0 := by
    intro l h1 h2
    have heq : 1 + η * (y l) ^ 2 = normForm (c' + η) (x l) (y l) := by
      have hn := hnorm l h1 h2
      simp only [normForm] at hn ⊢; linear_combination -hn
    rw [heq]
    exact normForm_ne_zero (m * h) hcard_pow2 htrc (Or.inr (hy_ne l h1 h2))
  refine ⟨η, htrη, hF_nz, ?_⟩
  rw [Fintype.linearIndependent_iff]
  intro μ hμ_sum
  by_contra hnz
  have hμ_ne : μ ≠ 0 := fun h0 => by apply hnz; intro j; exact congrFun h0 j
  obtain ⟨c0, μ', hc0, hμ_eq, hrep⟩ := exists_normRep_smul hμ_ne
  have hμ'_mem : μ' ∈ normReps :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨fun h0 => by
      obtain ⟨i, hi, _⟩ := hrep; have := congrFun h0 i; simp [hi] at this, Finset.mem_univ _⟩, hrep⟩
  have hnot_root : (Pμ μ').eval η ≠ 0 := fun hr =>
    hη_good (Finset.mem_biUnion.mpr ⟨μ', hμ'_mem,
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (hPμ_ne μ' (Finset.mem_erase.mp
        (Finset.mem_filter.mp hμ'_mem).1).1)).mpr hr)⟩)
  -- Express `(Pμ μ').eval η` as `Q(η) * c0⁻¹ * ∑ μ j * ... = 0`!
  let Qη : F := ∏ a ∈ Finset.range h, (1 + η * (y (2 * a + 2)) ^ 2)
  have hQ_ne : Qη ≠ 0 := Finset.prod_ne_zero_iff.mpr fun a ha =>
    hF_nz (2 * a + 2) (by omega) (by have := Finset.mem_range.mp ha; omega)
  have hnum_eq : ∀ j ≤ h,
      (numZ j).eval η = Qη * ∏ a ∈ Finset.range j,
        (1 + η * (y (2 * a + 1)) ^ 2) / (1 + η * (y (2 * a + 2)) ^ 2) := by
    intro j hj
    simp only [numZ, Polynomial.eval_mul, Polynomial.eval_prod, hF_eval, Qη]
    have hsplit : ∏ a ∈ Finset.range h, (1 + η * (y (2 * a + 2)) ^ 2) =
        (∏ a ∈ Finset.range j, (1 + η * (y (2 * a + 2)) ^ 2)) *
        (∏ a ∈ Finset.Ico j h, (1 + η * (y (2 * a + 2)) ^ 2)) := by
      rw [← Finset.prod_union (by simp [Finset.disjoint_left]; omega)]
      congr 1; ext a; simp; omega
    rw [hsplit, Finset.prod_div_distrib]
    have hd_ne : ∏ a ∈ Finset.range j, (1 + η * (y (2 * a + 2)) ^ 2) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun a ha =>
        hF_nz (2 * a + 2) (by omega) (by have := Finset.mem_range.mp ha; omega)
    field_simp
  have hev_eq : (Pμ μ).eval η = Qη * ∑ j : Fin h,
      (μ j : F) * (((lam : F)⁻¹) ^ (j.val + 1) *
        ((∏ a ∈ Finset.range (j.val + 1), (1 + η * (y (2 * a + 1)) ^ 2) / (1 + η * (y (2 * a + 2)) ^ 2)) -
         (∏ a ∈ Finset.range j.val, (1 + η * (y (2 * a + 1)) ^ 2) / (1 + η * (y (2 * a + 2)) ^ 2)))) := by
    change Polynomial.evalRingHom η (Pμ μ) = _
    simp only [Pμ, map_sum, map_mul, map_sub, Polynomial.coe_evalRingHom, Polynomial.eval_C,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hnum_eq (j.val + 1) (by omega), hnum_eq j.val (by omega)]
    ring
  have hPμ_zero : (Pμ μ).eval η = 0 := by
    rw [hev_eq]
    have hsm : ∑ j : Fin h, (μ j : F) * (((lam : F)⁻¹) ^ (j.val + 1) *
        ((∏ a ∈ Finset.range (j.val + 1), (1 + η * (y (2 * a + 1)) ^ 2) / (1 + η * (y (2 * a + 2)) ^ 2)) -
         (∏ a ∈ Finset.range j.val, (1 + η * (y (2 * a + 1)) ^ 2) / (1 + η * (y (2 * a + 2)) ^ 2)))) = 0 :=
      hμ_sum
    rw [hsm, mul_zero]
  have hPμ_scale : (Pμ μ).eval η = (c0 : F) * (Pμ μ').eval η := by
    rw [hμ_eq]
    change Polynomial.evalRingHom η (Pμ _) = (c0 : F) * Polynomial.evalRingHom η (Pμ _)
    simp only [Pμ, map_sum, map_mul, map_sub, Polynomial.coe_evalRingHom, Polynomial.eval_C,
      Finset.mul_sum, Pi.smul_apply, smul_eq_mul, Subfield.coe_mul]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hPμ_scale] at hPμ_zero
  exact mul_ne_zero (by exact_mod_cast hc0) hnot_root hPμ_zero

/-- **Section 6.3 (`choose_good_w`):** Given `K`-linearly independent slopes `d : Fin h → F`
and arbitrary offsets `e : Fin h → F`, there exists `w ∈ F` such that `j ↦ d j * w + e j`
is `K`-linearly independent (excluding at most `(q - 1) / (t - 1) < q` values of `w`). -/
theorem choose_good_w {F : Type*} [Field F] [Fintype F]
    (K : Subfield F) [Fintype K] (h : ℕ) (ht_ge : 2 ≤ Fintype.card K)
    (hcardF : Fintype.card F = (Fintype.card K) ^ h)
    (d e : Fin h → F) (hd : LinearIndependent K d) :
    ∃ w : F, LinearIndependent K (fun j : Fin h => d j * w + e j) := by
  classical
  let normReps : Finset (Fin h → K) :=
    (Finset.univ.erase 0).filter fun μ => ∃ i : Fin h, μ i = 1 ∧ ∀ j : Fin h, j < i → μ j = 0
  have hnorm_card : normReps.card * (Fintype.card K - 1) = Fintype.card F - 1 :=
    normReps_card_mul K h hcardF
  let badRoot : (Fin h → K) → F := fun μ =>
    -(∑ j : Fin h, (μ j : F) * e j) / (∑ j : Fin h, (μ j : F) * d j)
  let badW : Finset F := normReps.image badRoot
  have hlt : badW.card < Fintype.card F := by
    have h1 : badW.card ≤ normReps.card := Finset.card_image_le
    have h2 : normReps.card ≤ Fintype.card F - 1 := by
      calc normReps.card = normReps.card * 1 := (mul_one _).symm
        _ ≤ normReps.card * (Fintype.card K - 1) := Nat.mul_le_mul_left _ (by omega)
        _ = Fintype.card F - 1 := hnorm_card
    have hpos : 0 < Fintype.card F := Fintype.card_pos
    omega
  have hex : ∃ w : F, w ∉ badW := by
    by_contra hall; push Not at hall
    have := Finset.card_le_card (fun x _ => hall x : (Finset.univ : Finset F) ⊆ badW)
    rw [Finset.card_univ] at this; omega
  obtain ⟨w, hw⟩ := hex
  refine ⟨w, Fintype.linearIndependent_iff.mpr fun μ hμ_sum => ?_⟩
  by_contra hnz
  have hμ_ne : μ ≠ 0 := fun h0 => by apply hnz; intro j; exact congrFun h0 j
  obtain ⟨c0, μ', hc0, hμ_eq, hrep⟩ := exists_normRep_smul hμ_ne
  have hμ'_mem : μ' ∈ normReps :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨fun h0 => by
      obtain ⟨i, hi, _⟩ := hrep; have := congrFun h0 i; simp [hi] at this, Finset.mem_univ _⟩, hrep⟩
  have hμ'_ne : μ' ≠ 0 := (Finset.mem_erase.mp (Finset.mem_filter.mp hμ'_mem).1).1
  have hslope_ne : ∑ j : Fin h, (μ' j : F) * d j ≠ 0 := by
    intro h0; exact hμ'_ne (funext (Fintype.linearIndependent_iff.mp hd μ' h0))
  have hlin : (∑ j : Fin h, (μ' j : F) * d j) * w + (∑ j : Fin h, (μ' j : F) * e j) = 0 := by
    have h0 : ∑ j : Fin h, (μ j : F) * (d j * w + e j) = 0 := hμ_sum
    have h1 : ∑ j : Fin h, (μ j : F) * (d j * w + e j) =
        (c0 : F) * ((∑ j : Fin h, (μ' j : F) * d j) * w + (∑ j : Fin h, (μ' j : F) * e j)) := by
      rw [hμ_eq]
      simp only [Pi.smul_apply, smul_eq_mul, Subfield.coe_mul, Finset.sum_mul, Finset.mul_sum,
        mul_add, Finset.sum_add_distrib]
      congr 1 <;> refine Finset.sum_congr rfl fun j _ => by ring
    rw [h1] at h0
    exact (mul_eq_zero.mp h0).resolve_left (by exact_mod_cast hc0)
  have hw_eq : w = badRoot μ' := by
    simp only [badRoot]; field_simp [hslope_ne]; linear_combination hlin
  exact hw (Finset.mem_image.mpr ⟨μ', hμ'_mem, hw_eq.symm⟩)

end FiniteGroupRankConjecture
