module

public import GroupsOfCodesQuestion5.WordPeriodicity
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

/-!
# Theorem A (Question 5b): Sharp Local Degree Bound

Formalizes Section 3 of the report:
- Formal affine monoid `AffMonoid b` and its rational monoid algebra `MonoidAlgebra ℚ (AffMonoid b)`.
- Injectivity of right multiplication by `1 - [x]` for nonempty words `x`.
- Periodic row tilings of `U = u^3 v` and `V = u v`, telescoping identity, finite grid
  dimension counting yielding a nonzero solution `(A, B)`.
- Evaluation at an irrational `z` between the two least distinct rotation values of `U^∞`,
  producing an uncancellable maximal term `f g` and proving `|Fix(e)| ≤ max(0, |X| - 1)`.
-/

namespace GroupsOfCodesQuestion5

/-! ### Formal affine monoid `AffMonoid b` -/

/-- Formal basis map `z ↦ c + b^{-k} z` represented by `(k, c) : ℕ × ℚ`. -/
@[ext]
structure AffMonoid (b : ℕ) where
  deg : ℕ
  const : ℚ
deriving DecidableEq

namespace AffMonoid

def one (b : ℕ) : AffMonoid b := ⟨0, 0⟩

def mul {b : ℕ} (f g : AffMonoid b) : AffMonoid b :=
  ⟨f.deg + g.deg, f.const + ((b : ℚ)⁻¹) ^ f.deg * g.const⟩

instance (b : ℕ) : One (AffMonoid b) := ⟨one b⟩
instance (b : ℕ) : Mul (AffMonoid b) := ⟨mul⟩

@[simp] theorem one_deg (b : ℕ) : (1 : AffMonoid b).deg = 0 := rfl
@[simp] theorem one_const (b : ℕ) : (1 : AffMonoid b).const = 0 := rfl
@[simp] theorem mul_deg {b : ℕ} (f g : AffMonoid b) : (f * g).deg = f.deg + g.deg := rfl
@[simp] theorem mul_const {b : ℕ} (f g : AffMonoid b) :
    (f * g).const = f.const + ((b : ℚ)⁻¹) ^ f.deg * g.const := rfl

instance (b : ℕ) : Monoid (AffMonoid b) where
  mul_assoc f g h := by
    ext
    · simp [Nat.add_assoc]
    · simp [pow_add, mul_add, mul_assoc, add_assoc]
  one_mul f := by ext <;> simp
  mul_one f := by ext <;> simp

/-- Real evaluation `f(x) = f.const + b^{-f.deg} * x`. -/
noncomputable def evalReal {b : ℕ} (f : AffMonoid b) (x : ℝ) : ℝ :=
  (f.const : ℝ) + ((b : ℝ)⁻¹) ^ f.deg * x

theorem evalReal_one {b : ℕ} (x : ℝ) : evalReal (1 : AffMonoid b) x = x := by
  simp [evalReal]

theorem evalReal_mul {b : ℕ} (f g : AffMonoid b) (x : ℝ) :
    evalReal (f * g) x = evalReal f (evalReal g x) := by
  simp only [evalReal, mul_deg, mul_const, Rat.cast_add, Rat.cast_mul, Rat.cast_pow,
    Rat.cast_inv, Rat.cast_natCast, pow_add]
  ring

theorem evalReal_strictMono {b : ℕ} (hb : 0 < b) (f : AffMonoid b) {x y : ℝ} (hxy : x < y) :
    evalReal f x < evalReal f y := by
  simp only [evalReal]
  have hpos : (0 : ℝ) < ((b : ℝ)⁻¹) ^ f.deg :=
    pow_pos (inv_pos.mpr (by exact_mod_cast hb)) f.deg
  nlinarith

theorem evalReal_mono {b : ℕ} (hb : 0 < b) (f : AffMonoid b) {x y : ℝ} (hxy : x ≤ y) :
    evalReal f x ≤ evalReal f y := by
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · exact le_refl _
  · exact le_of_lt (evalReal_strictMono hb f hlt)

theorem eq_of_evalReal_eq_irrational {b : ℕ} (hb : 2 ≤ b) {x : ℝ} (hx : Irrational x)
    {f g : AffMonoid b} (heq : evalReal f x = evalReal g x) : f = g := by
  simp only [evalReal] at heq
  have hslope_eq : ((b : ℚ)⁻¹) ^ f.deg = ((b : ℚ)⁻¹) ^ g.deg := by
    by_contra hne
    let d : ℚ := ((b : ℚ)⁻¹) ^ f.deg - ((b : ℚ)⁻¹) ^ g.deg
    have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hne
    have hlin : (d : ℝ) * x = ((g.const - f.const : ℚ) : ℝ) := by
      simp only [d, Rat.cast_sub, Rat.cast_pow, Rat.cast_inv, Rat.cast_natCast]
      linarith
    have hx_rat : x = (((g.const - f.const) / d : ℚ) : ℝ) := by
      rw [Rat.cast_div]
      exact (eq_div_iff hd_ne).mpr (by linarith)
    exact hx ⟨(g.const - f.const) / d, hx_rat.symm⟩
  have hdeg : f.deg = g.deg := by
    have hlt1 : (b : ℚ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (show 1 < b by omega))
    have hpos : (0 : ℚ) < (b : ℚ)⁻¹ := inv_pos.mpr (by exact_mod_cast (show 0 < b by omega))
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : ((b : ℚ)⁻¹) ^ g.deg < ((b : ℚ)⁻¹) ^ f.deg :=
        pow_lt_pow_right_of_lt_one₀ hpos hlt1 hlt
      linarith
    · have : ((b : ℚ)⁻¹) ^ f.deg < ((b : ℚ)⁻¹) ^ g.deg :=
        pow_lt_pow_right_of_lt_one₀ hpos hlt1 hgt
      linarith
  have hconst : f.const = g.const := by
    rw [hdeg] at heq
    have hc : (f.const : ℝ) = (g.const : ℝ) := by linarith
    exact Rat.cast_injective hc
  exact AffMonoid.ext hdeg hconst

end AffMonoid

/-- Map a word `w` to its formal affine map `[w] = (|w|, 0.w) ∈ AffMonoid b`. -/
def wordAff {α : Type*} (b : ℕ) (digit : α → ℕ) (w : List α) : AffMonoid b :=
  ⟨w.length, baseVal b digit w⟩

theorem wordAff_nil {α : Type*} (b : ℕ) (digit : α → ℕ) :
    wordAff b digit ([] : List α) = 1 := rfl

theorem wordAff_append {α : Type*} (b : ℕ) (hb : b ≠ 0) (digit : α → ℕ) (w₁ w₂ : List α) :
    wordAff b digit (w₁ ++ w₂) = wordAff b digit w₁ * wordAff b digit w₂ := by
  ext
  · simp [wordAff]
  · simp [wordAff, baseVal_append b hb]

/-- Basis element `[w]` in the rational monoid algebra `MonoidAlgebra ℚ (AffMonoid b)`. -/
noncomputable def ofWord {α : Type*} (b : ℕ) (digit : α → ℕ) (w : List α) :
    MonoidAlgebra ℚ (AffMonoid b) :=
  MonoidAlgebra.single (wordAff b digit w) (1 : ℚ)

theorem ofWord_nil {α : Type*} (b : ℕ) (digit : α → ℕ) :
    ofWord b digit ([] : List α) = 1 := rfl

theorem ofWord_append {α : Type*} (b : ℕ) (hb : b ≠ 0) (digit : α → ℕ) (w₁ w₂ : List α) :
    ofWord b digit (w₁ ++ w₂) = ofWord b digit w₁ * ofWord b digit w₂ := by
  simp [ofWord, wordAff_append b hb, MonoidAlgebra.single_mul_single]

theorem coeff_mul_single_one_eq {b : ℕ} (F : MonoidAlgebra ℚ (AffMonoid b)) (m₁ m₂ : AffMonoid b) :
    (F * MonoidAlgebra.single m₁ (1 : ℚ)).coeff m₂ =
      ∑ f ∈ F.coeff.support, if f * m₁ = m₂ then F.coeff f else 0 := by
  classical
  rw [MonoidAlgebra.coeff_mul, Finsupp.sum]
  apply Finset.sum_congr rfl
  intro f _
  rw [MonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]
  simp

theorem coeff_finset_sum {ι : Type*} {b : ℕ} (s : Finset ι)
    (f : ι → MonoidAlgebra ℚ (AffMonoid b)) (m : AffMonoid b) :
    (∑ i ∈ s, f i).coeff m = ∑ i ∈ s, (f i).coeff m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp

theorem support_finset_sum_subset {ι : Type*} {b : ℕ} (s : Finset ι)
    (f : ι → MonoidAlgebra ℚ (AffMonoid b)) :
    (∑ i ∈ s, f i).coeff.support ⊆ s.biUnion (fun i => (f i).coeff.support) := by
  classical
  intro g hg
  by_contra hnot
  apply (Finsupp.mem_support_iff.mp hg)
  rw [coeff_finset_sum]
  apply Finset.sum_eq_zero
  intro i hi
  by_contra hne
  exact hnot (Finset.mem_biUnion.mpr ⟨i, hi, Finsupp.mem_support_iff.mpr hne⟩)

private theorem coeff_ne_zero_of_ne_zero {b : ℕ} {F : MonoidAlgebra ℚ (AffMonoid b)}
    (hF : F ≠ 0) : F.coeff ≠ 0 := by
  intro h0; apply hF; ext g; simp [h0]

/-- Right multiplication by `1 - [x]` for a nonempty word `x` is injective (lowest degree). -/
theorem mul_one_sub_ofWord_eq_zero {α : Type*} {b : ℕ} {digit : α → ℕ} {x : List α}
    (hx : x ≠ []) {F : MonoidAlgebra ℚ (AffMonoid b)}
    (hzero : F * (1 - ofWord b digit x) = 0) : F = 0 := by
  classical
  by_contra hF
  have hFcoeff : F.coeff ≠ 0 := coeff_ne_zero_of_ne_zero hF
  have hsupp_ne : F.coeff.support.Nonempty := Finsupp.support_nonempty_iff.mpr hFcoeff
  let degs := F.coeff.support.image AffMonoid.deg
  have hdegs_ne : degs.Nonempty := hsupp_ne.image _
  let kmin := degs.min' hdegs_ne
  rcases Finset.mem_image.mp (Finset.min'_mem degs hdegs_ne) with ⟨f₀, hf₀_supp, hf₀_deg⟩
  have hcoeff0 : (F * (1 - ofWord b digit x)).coeff f₀ = 0 := by rw [hzero]; simp
  rw [mul_sub, mul_one, MonoidAlgebra.coeff_sub, FunLike.coe_sub, Pi.sub_apply] at hcoeff0
  have hmul0 : (F * ofWord b digit x).coeff f₀ = 0 := by
    rw [ofWord, coeff_mul_single_one_eq]
    apply Finset.sum_eq_zero
    intro f hf
    split_ifs with h1
    · exfalso
      have hge : kmin ≤ f.deg := Finset.min'_le degs f.deg (Finset.mem_image.mpr ⟨f, hf, rfl⟩)
      have hdeg_eq := congrArg AffMonoid.deg h1
      simp only [AffMonoid.mul_deg, hf₀_deg, wordAff] at hdeg_eq
      have hxpos : 0 < x.length := List.length_pos_of_ne_nil hx
      omega
    · rfl
  have hf₀_val : F.coeff f₀ = 0 := by linarith
  exact (Finsupp.mem_support_iff.mp hf₀_supp) hf₀_val

/-! ### Finite grid and linear-algebra counting -/

/-- Exact integer numerator of `baseVal b digit w` scaled by `b^{|w|}`. -/
def baseNat {α : Type*} (b : ℕ) (digit : α → ℕ) : List α → ℕ
  | [] => 0
  | a :: w => digit a * b ^ w.length + baseNat b digit w

theorem baseVal_eq_baseNat_div {α : Type*} (b : ℕ) (hb : b ≠ 0) (digit : α → ℕ) (w : List α) :
    baseVal b digit w = (baseNat b digit w : ℚ) / ((b : ℚ) ^ w.length) := by
  have hbQ : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb
  induction w with
  | nil => simp [baseVal, baseNat]
  | cons a w ih =>
    simp only [baseVal, baseNat, List.length_cons, ih, Nat.cast_add, Nat.cast_mul, Nat.cast_pow]
    rw [pow_succ']
    field_simp [hbQ]

theorem baseNat_lt_pow {α : Type*} (b : ℕ) (hb : 1 ≤ b) (digit : α → ℕ) (w : List α)
    (hdig : ∀ a ∈ w, digit a < b) : baseNat b digit w < b ^ w.length := by
  induction w with
  | nil => simp [baseNat]
  | cons a w ih =>
    simp only [baseNat, List.length_cons]
    have ha : digit a + 1 ≤ b := hdig a (by simp)
    have hw := ih (fun x hx => hdig x (by simp [hx]))
    have hpow_pos : 0 < b ^ w.length := pow_pos (by omega) _
    have h1 : (digit a + 1) * b ^ w.length ≤ b * b ^ w.length := Nat.mul_le_mul_right _ ha
    rw [pow_succ']
    nlinarith

/-- Finite grid `{(k, m / b^E) : 0 ≤ k ≤ kMax, 0 ≤ m ≤ mMax}` in `AffMonoid b`. -/
def affGrid (b E kMax mMax : ℕ) : Finset (AffMonoid b) :=
  (Finset.range (kMax + 1) ×ˢ Finset.range (mMax + 1)).image fun p =>
    ⟨p.1, (p.2 : ℚ) / ((b : ℚ) ^ E)⟩

theorem card_affGrid (b E kMax mMax : ℕ) (hb : 0 < b) :
    (affGrid b E kMax mMax).card = (kMax + 1) * (mMax + 1) := by
  have hden : ((b : ℚ) ^ E) ≠ 0 := pow_ne_zero E (Nat.cast_ne_zero.mpr (by omega))
  rw [affGrid, Finset.card_image_of_injOn]
  · simp [Finset.card_product]
  · intro p₁ _ p₂ _ heq
    have h1 : p₁.1 = p₂.1 := congrArg AffMonoid.deg heq
    have h2 : (p₁.2 : ℚ) / ((b : ℚ) ^ E) = (p₂.2 : ℚ) / ((b : ℚ) ^ E) := congrArg AffMonoid.const heq
    have h3 : (p₁.2 : ℚ) = (p₂.2 : ℚ) := (div_left_inj₀ hden).mp h2
    exact Prod.ext h1 (Nat.cast_injective h3)

theorem affGrid_mul_wordAff_mem {α : Type*} {b K D : ℕ} (hb : 2 ≤ b)
    {digit : α → ℕ} {f : AffMonoid b} {w : List α}
    (hf : f ∈ affGrid b (K + D) K (K * b ^ (K + D)))
    (hw_len : w.length ≤ D) (hdig : ∀ a ∈ w, digit a < b) :
    f * wordAff b digit w ∈ affGrid b (K + D) (K + D) ((K + 1) * b ^ (K + D)) := by
  rcases Finset.mem_image.mp hf with ⟨⟨k, m⟩, hkm, rfl⟩
  simp only [Finset.mem_product, Finset.mem_range] at hkm
  have hk : k ≤ K := by omega
  have hm : m ≤ K * b ^ (K + D) := by omega
  have hb0 : b ≠ 0 := by omega
  have hbQ : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb0
  let shift := K + D - (k + w.length)
  let N := baseNat b digit w
  have hN_lt : N < b ^ w.length := baseNat_lt_pow b (by omega) digit w hdig
  let m' := m + N * b ^ shift
  have hm'_le : m' ≤ (K + 1) * b ^ (K + D) := by
    have hpow_le : N * b ^ shift ≤ b ^ (K + D) := by
      have h1 : N * b ^ shift ≤ b ^ w.length * b ^ shift := Nat.mul_le_mul_right _ (le_of_lt hN_lt)
      have h2 : b ^ w.length * b ^ shift = b ^ (w.length + shift) := (pow_add b _ _).symm
      have h3 : w.length + shift ≤ K + D := by omega
      have h4 : b ^ (w.length + shift) ≤ b ^ (K + D) := Nat.pow_le_pow_right (by omega) h3
      omega
    have : (K + 1) * b ^ (K + D) = K * b ^ (K + D) + b ^ (K + D) := by ring
    omega
  refine Finset.mem_image.mpr ⟨⟨k + w.length, m'⟩, ?_, ?_⟩
  · simp only [Finset.mem_product, Finset.mem_range]
    exact ⟨by omega, by omega⟩
  · ext
    · rfl
    · simp only [AffMonoid.mul_const, wordAff, baseVal_eq_baseNat_div b hb0 digit w, m', N]
      have hexp : k + w.length + shift = K + D := by omega
      have hpow_split : (b : ℚ) ^ (K + D) = (b : ℚ) ^ k * (b : ℚ) ^ w.length * (b : ℚ) ^ shift := by
        rw [← pow_add, ← pow_add, hexp]
      rw [hpow_split, inv_pow]
      push_cast
      have h1 : (b : ℚ) ^ k ≠ 0 := pow_ne_zero _ hbQ
      have h2 : (b : ℚ) ^ w.length ≠ 0 := pow_ne_zero _ hbQ
      have h3 : (b : ℚ) ^ shift ≠ 0 := pow_ne_zero _ hbQ
      field_simp [h1, h2, h3]

/-- Any `ℚ`-linear map from a higher-dimensional finite function space to a lower-dimensional one
has a nonzero kernel vector. -/
theorem exists_ne_zero_of_card_lt {ι κ : Type*} [Fintype ι] [Fintype κ]
    (T : (ι → ℚ) →ₗ[ℚ] (κ → ℚ)) (hlt : Fintype.card κ < Fintype.card ι) :
    ∃ v : ι → ℚ, v ≠ 0 ∧ T v = 0 := by
  have h1 : Module.finrank ℚ (LinearMap.range T) ≤ Module.finrank ℚ (κ → ℚ) :=
    Submodule.finrank_le _
  have h2 : Module.finrank ℚ (LinearMap.range T) + Module.finrank ℚ (LinearMap.ker T) =
      Module.finrank ℚ (ι → ℚ) := by
    rw [← T.quotKerEquivRange.finrank_eq]
    exact Submodule.finrank_quotient_add_finrank (LinearMap.ker T)
  rw [Module.finrank_pi (R := ℚ)] at h1
  rw [Module.finrank_pi (R := ℚ)] at h2
  have hker_pos : 0 < Module.finrank ℚ (LinearMap.ker T) := by omega
  have hker_ne : LinearMap.ker T ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hker_pos
    exact lt_irrefl 0 hker_pos
  rcases Submodule.exists_mem_ne_zero_of_ne_bot hker_ne with ⟨v, hv_mem, hv_ne⟩
  exact ⟨v, hv_ne, LinearMap.mem_ker.mp hv_mem⟩

/-! ### Periodic row tiling and telescoping identity -/

/-- Periodic state sequence along a closed loop `IsPath A s W s ps` (`W ≠ []`). -/
def periodicState {α Q : Type*} {A : LetterAutomaton α Q} {s : Q} {W : List α} {ps : List Q}
    (hW : W ≠ []) (hpath : IsPath A s W s ps) (t : ℕ) : Q :=
  if t % W.length = 0 then s
  else ps[(t % W.length) - 1]'(by
    rw [hpath.length]
    have hpos : 0 < W.length := List.length_pos_of_ne_nil hW
    have hlt : t % W.length < W.length := Nat.mod_lt t hpos
    omega)

theorem periodicState_zero {α Q : Type*} {A : LetterAutomaton α Q} {s : Q} {W : List α} {ps : List Q}
    (hW : W ≠ []) (hpath : IsPath A s W s ps) :
    periodicState hW hpath 0 = s := by
  simp [periodicState]

theorem periodicState_mod {α Q : Type*} {A : LetterAutomaton α Q} {s : Q} {W : List α} {ps : List Q}
    (hW : W ≠ []) (hpath : IsPath A s W s ps) (t : ℕ) :
    periodicState hW hpath (t % W.length) = periodicState hW hpath t := by
  simp [periodicState]

theorem periodicState_add_period {α Q : Type*} {A : LetterAutomaton α Q} {s : Q} {W : List α} {ps : List Q}
    (hW : W ≠ []) (hpath : IsPath A s W s ps) (t : ℕ) :
    periodicState hW hpath (t + W.length) = periodicState hW hpath t := by
  simp [periodicState]

theorem IsPath.edge_at {α Q : Type*} {A : LetterAutomaton α Q} :
    ∀ {p q : Q} {w : List α} {ps : List Q} (h : IsPath A p w q ps) (k : ℕ) (hk : k < w.length),
      A.edge (if _hk0 : k = 0 then p else ps[k - 1]'(by rw [h.length]; omega))
        (w[k]'hk)
        (ps[k]'(by rw [h.length]; exact hk)) := by
  intro p q w
  induction w generalizing p with
  | nil => intro ps _ k hk; simp at hk
  | cons a w ih =>
    intro ps h k hk
    rcases h with ⟨r, ps', rfl, hedge, h'⟩
    cases k with
    | zero => simpa using hedge
    | succ k' =>
      have hk' : k' < w.length := by simpa using hk
      have hstep := ih h' k' hk'
      cases k' with
      | zero => simpa using hstep
      | succ k'' => simpa using hstep

theorem periodicState_edge {α Q : Type*} {A : LetterAutomaton α Q} {s : Q} {W : List α} {ps : List Q}
    (hW : W ≠ []) (hpath : IsPath A s W s ps) (t : ℕ) :
    A.edge (periodicState hW hpath t)
      (W[t % W.length]'(Nat.mod_lt t (List.length_pos_of_ne_nil hW)))
      (periodicState hW hpath (t + 1)) := by
  have hWpos : 0 < W.length := List.length_pos_of_ne_nil hW
  let r := t % W.length
  have hr_lt : r < W.length := Nat.mod_lt t hWpos
  have hedge := hpath.edge_at r hr_lt
  have hsrc : periodicState hW hpath t =
      if hr0 : r = 0 then s else ps[r - 1]'(by rw [hpath.length]; omega) := by
    simp only [periodicState, r]
    split_ifs <;> rfl
  have hdst : periodicState hW hpath (t + 1) = ps[r]'(by rw [hpath.length]; exact hr_lt) := by
    by_cases hlast : r + 1 = W.length
    · have hmod : (t + 1) % W.length = 0 := by
        have h1 : (t + 1) % W.length = (r + 1) % W.length := by
          simp only [r, Nat.add_mod, Nat.mod_mod]
        rw [h1, hlast, Nat.mod_self]
      simp only [periodicState, hmod, ↓reduceIte]
      have hps_ne : ps ≠ [] := by
        intro h0; have := hpath.length; rw [h0] at this; exact hW (List.eq_nil_of_length_eq_zero this.symm)
      have hlast_idx : ps.length - 1 = r := by rw [hpath.length]; omega
      have hgl := hpath.getLast_eq hps_ne
      rw [List.getLast_eq_getElem] at hgl
      calc s = ps[ps.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hps_ne) (by omega)) := hgl.symm
        _ = ps[r]'(by rw [hpath.length]; exact hr_lt) := by congr 1
    · have hlt : r + 1 < W.length := by omega
      have hmod : (t + 1) % W.length = r + 1 := by
        have h1 : (t + 1) % W.length = (r + 1) % W.length := by
          simp only [r, Nat.add_mod, Nat.mod_mod]
        rw [h1, Nat.mod_eq_of_lt hlt]
      simp only [periodicState, hmod]
      simp
  rw [hsrc, hdst]
  exact hedge

theorem periodicState_isPath {α Q : Type*} {A : LetterAutomaton α Q} {s : Q} {W : List α} {ps : List Q}
    (hW : W ≠ []) (hpath : IsPath A s W s ps) (t m : ℕ) :
    IsPath A (periodicState hW hpath t) (cycSlice W hW t m) (periodicState hW hpath (t + m))
      ((List.range m).map fun k => periodicState hW hpath (t + k + 1)) := by
  induction m generalizing t with
  | zero => simp [cycSlice, IsPath]
  | succ m ih =>
    have hslice : cycSlice W hW t (m + 1) =
        W[t % W.length]'(Nat.mod_lt t (List.length_pos_of_ne_nil hW)) :: cycSlice W hW (t + 1) m := by
      apply List.ext_getElem
      · simp [cycSlice_length]
      · intro i hi₁ hi₂
        cases i with
        | zero => simp [cycSlice_getElem]
        | succ i' =>
          have hi' : i' < m := by simpa [cycSlice_length] using hi₂
          simp only [List.getElem_cons_succ, cycSlice_getElem W hW t (m + 1) (i' + 1) (Nat.succ_lt_succ hi'),
            cycSlice_getElem W hW (t + 1) m i' hi']
          congr 1
          have : t + (i' + 1) = t + 1 + i' := by omega
          rw [this]
    have hstates : (List.range (m + 1)).map (fun k => periodicState hW hpath (t + k + 1)) =
        periodicState hW hpath (t + 1) ::
          (List.range m).map (fun k => periodicState hW hpath (t + 1 + k + 1)) := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      congr 1
      apply List.map_congr_left
      intro k _
      simp only [Function.comp_apply]
      congr 1; omega
    rw [hslice, hstates]
    refine ⟨periodicState hW hpath (t + 1), _, rfl, periodicState_edge hW hpath t, ?_⟩
    have h := ih (t + 1)
    have hadd : t + 1 + m = t + (m + 1) := by omega
    rwa [hadd] at h

theorem periodicState_hasPath_from_zero {α Q : Type*} {A : LetterAutomaton α Q} {s : Q}
    {W : List α} {ps : List Q} (hW : W ≠ []) (hpath : IsPath A s W s ps) (t : ℕ) :
    HasPath A s (cycSlice W hW 0 t) (periodicState hW hpath t) := by
  have h := periodicState_isPath hW hpath 0 t
  rw [periodicState_zero, Nat.zero_add] at h
  exact ⟨_, h⟩

/-- Distinct fixed states `s₁ ≠ s₂` have disjoint periodic state sequences at every phase `t`. -/
theorem periodicState_disjoint {α Q : Type*} {A : LetterAutomaton α Q} {X : Set (List α)}
    (htrim : IsTrimUnambiguousFor A X) {e : Q → Q → Prop} (he : IsIdempotent A e)
    {W : List α} (hW : W ≠ []) (hWe : pathRel A W = e)
    {s₁ s₂ : Q} (hs₁ : s₁ ∈ fixSet e) (hs₂ : s₂ ∈ fixSet e) (hne : s₁ ≠ s₂)
    {ps₁ ps₂ : List Q} (hp₁ : IsPath A s₁ W s₁ ps₁) (hp₂ : IsPath A s₂ W s₂ ps₂) (t : ℕ) :
    periodicState hW hp₁ t ≠ periodicState hW hp₂ t := by
  intro heq
  let r := t % W.length
  have hr_le : r ≤ W.length := le_of_lt (Nat.mod_lt t (List.length_pos_of_ne_nil hW))
  have h1 : HasPath A s₁ (cycSlice W hW 0 r) (periodicState hW hp₁ r) :=
    periodicState_hasPath_from_zero hW hp₁ r
  have h2 : HasPath A (periodicState hW hp₂ r) (cycSlice W hW r (W.length - r)) s₂ := by
    have hp := periodicState_isPath hW hp₂ r (W.length - r)
    have hdest : periodicState hW hp₂ (r + (W.length - r)) = s₂ := by
      have hsum : r + (W.length - r) = 0 + W.length := by omega
      rw [hsum, periodicState_add_period, periodicState_zero]
    rw [hdest] at hp
    exact ⟨_, hp⟩
  have heq_r : periodicState hW hp₁ r = periodicState hW hp₂ r := by
    rw [periodicState_mod, periodicState_mod]; exact heq
  rw [heq_r] at h1
  have hcat := h1.append h2
  have hjoin : cycSlice W hW 0 r ++ cycSlice W hW r (W.length - r) = W := by
    calc cycSlice W hW 0 r ++ cycSlice W hW r (W.length - r)
        = cycSlice W hW 0 r ++ cycSlice W hW (0 + r) (W.length - r) := by simp
      _ = cycSlice W hW 0 (r + (W.length - r)) := (cycSlice_add W hW 0 r (W.length - r)).symm
      _ = cycSlice W hW 0 W.length := by rw [Nat.add_sub_of_le hr_le]
      _ = W := cycSlice_period W hW
  rw [hjoin] at hcat
  have hrel : e s₁ s₂ := (relEq_apply hWe).mp hcat
  exact hne (he.fix_eq_of_rel htrim hs₁ hs₂ hrel)

/-- Every periodic loop at a fixed state hits `A.root` within the first `W.length` steps. -/
theorem periodicState_exists_root {α Q : Type*} {A : LetterAutomaton α Q}
    (X : Finset (List α)) (hcode : IsCode (X : Set (List α)))
    (htrim : IsTrimUnambiguousFor A (X : Set (List α)))
    {s : Q} {W : List α} {ps : List Q} (hW : W ≠ []) (hpath : IsPath A s W s ps) :
    ∃ t < W.length, periodicState hW hpath t = A.root := by
  by_cases hs : s = A.root
  · exact ⟨0, List.length_pos_of_ne_nil hW, by rw [periodicState_zero, hs]⟩
  · have hmem : A.root ∈ ps := htrim.acyclic_off_root X hcode hs hW hpath
    rcases List.mem_iff_getElem.mp hmem with ⟨k, hk, hget⟩
    have hk_lt : k < W.length := hpath.length ▸ hk
    by_cases hlast : k + 1 = W.length
    · have hps_ne : ps ≠ [] := by
        intro h0; simp [h0] at hk
      have hgl := hpath.getLast_eq hps_ne
      rw [List.getLast_eq_getElem] at hgl
      have hk_eq : ps.length - 1 = k := by rw [hpath.length]; omega
      have hs_eq : s = A.root := by
        calc s = ps[ps.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hps_ne) (by omega)) := hgl.symm
          _ = ps[k]'hk := by congr 1
          _ = A.root := hget
      exact (hs hs_eq).elim
    · refine ⟨k + 1, by omega, ?_⟩
      simp only [periodicState, Nat.mod_eq_of_lt (show k + 1 < W.length by omega)]
      simp [hget]

/-- Every boundary `t` has a next boundary `t' > t` whose slice is a codeword `x ∈ X`. -/
theorem periodicState_next_root {α Q : Type*} {A : LetterAutomaton α Q}
    (X : Finset (List α)) (hcode : IsCode (X : Set (List α)))
    (htrim : IsTrimUnambiguousFor A (X : Set (List α)))
    {s : Q} {W : List α} {ps : List Q} (hW : W ≠ []) (hpath : IsPath A s W s ps)
    {t : ℕ} (ht : periodicState hW hpath t = A.root) :
    ∃ m : ℕ, 0 < m ∧ m ≤ W.length ∧
      periodicState hW hpath (t + m) = A.root ∧
      (∀ k, 0 < k → k < m → periodicState hW hpath (t + k) ≠ A.root) ∧
      cycSlice W hW t m ∈ X := by
  classical
  have hex : ∃ m : ℕ, 0 < m ∧ periodicState hW hpath (t + m) = A.root :=
    ⟨W.length, List.length_pos_of_ne_nil hW, by rw [periodicState_add_period, ht]⟩
  let m := Nat.find hex
  have hm := Nat.find_spec hex
  have hm_le : m ≤ W.length :=
    Nat.find_min' hex ⟨List.length_pos_of_ne_nil hW, by rw [periodicState_add_period, ht]⟩
  have hm_min : ∀ k, 0 < k → k < m → periodicState hW hpath (t + k) ≠ A.root := by
    intro k hk0 hkm hroot
    exact Nat.find_min hex hkm ⟨hk0, hroot⟩
  have hslice_path := periodicState_isPath hW hpath t m
  rw [ht, hm.2] at hslice_path
  have hne : cycSlice W hW t m ≠ [] := by
    intro h0; have := congrArg List.length h0; rw [cycSlice_length, List.length_nil] at this; omega
  have hno_drop : A.root ∉ ((List.range m).map fun k => periodicState hW hpath (t + k + 1)).dropLast := by
    intro hmem
    rcases List.mem_iff_getElem.mp hmem with ⟨j, hj, hget⟩
    have hj_lt : j < m - 1 := by simp at hj; exact hj
    rw [List.getElem_dropLast] at hget
    simp only [List.getElem_map, List.getElem_range] at hget
    exact hm_min (j + 1) (by omega) (by omega) (by simpa [Nat.add_assoc] using hget)
  have hmemX : cycSlice W hW t m ∈ (X : Set (List α)) :=
    htrim.firstReturn_mem hcode ⟨hne, hslice_path, hno_drop⟩
  exact ⟨m, hm.1, hm_le, hm.2, hm_min, Finset.mem_coe.mp hmemX⟩

/-- Telescoping sum over all boundary times in `[0, W.length)`:
`∑_{t ∈ boundaries} [cycSlice 0 t] * (1 - [nextWord t]) = (1 - [W]) * [cycSlice 0 b₀]`. -/
theorem telescoping_boundaries {α Q : Type*} [DecidableEq Q] {A : LetterAutomaton α Q}
    {b : ℕ} (hb : b ≠ 0) (digit : α → ℕ)
    {s : Q} {W : List α} {ps : List Q} (hW : W ≠ []) (hpath : IsPath A s W s ps)
    (b₀ : ℕ) (hb₀_lt : b₀ < W.length)
    (hb₀_root : periodicState hW hpath b₀ = A.root)
    (hb₀_min : ∀ t < b₀, periodicState hW hpath t ≠ A.root) :
    let B : Finset ℕ := (Finset.range W.length).filter (fun t => periodicState hW hpath t = A.root)
    ∀ (nextLen : ℕ → ℕ),
      (∀ t ∈ B, 0 < nextLen t ∧
        periodicState hW hpath (t + nextLen t) = A.root ∧
        ∀ k, 0 < k → k < nextLen t → periodicState hW hpath (t + k) ≠ A.root) →
      ∑ t ∈ B, ofWord b digit (cycSlice W hW 0 t) *
          (1 - ofWord b digit (cycSlice W hW t (nextLen t))) =
        (1 - ofWord b digit W) * ofWord b digit (cycSlice W hW 0 b₀) := by
  intro B nextLen hnext
  have hterm : ∀ t ∈ B,
      ofWord b digit (cycSlice W hW 0 t) * (1 - ofWord b digit (cycSlice W hW t (nextLen t))) =
        ofWord b digit (cycSlice W hW 0 t) -
          ofWord b digit (cycSlice W hW 0 (t + nextLen t)) := by
    intro t _
    have hjoin : cycSlice W hW 0 t ++ cycSlice W hW t (nextLen t) =
        cycSlice W hW 0 (t + nextLen t) := by
      simpa using (cycSlice_add W hW 0 t (nextLen t)).symm
    rw [mul_sub, mul_one, ← ofWord_append b hb, hjoin]
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
  let nxt : ℕ → ℕ := fun t => t + nextLen t
  have hb₀_mem : b₀ ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hb₀_lt, hb₀_root⟩
  have hW_b₀_notmem : W.length + b₀ ∉ B := by
    intro h
    have := Finset.mem_range.mp (Finset.mem_filter.mp h).1
    omega
  have htarget : B.image nxt = insert (W.length + b₀) (B.erase b₀) := by
    ext y
    simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro ⟨t, htB, rfl⟩
      have ht_lt : t < W.length := (Finset.mem_range.mp (Finset.mem_filter.mp htB).1)
      rcases hnext t htB with ⟨hpos, hroot, hmin⟩
      by_cases hltW : t + nextLen t < W.length
      · right
        refine ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hltW, hroot⟩⟩
        intro heq
        dsimp only [nxt] at heq
        have htb₀ : t < b₀ := by omega
        exact hb₀_min t htb₀ (Finset.mem_filter.mp htB).2
      · left
        have hgeW : W.length ≤ t + nextLen t := Nat.le_of_not_lt hltW
        have hle : t + nextLen t ≤ W.length + b₀ := by
          by_contra hgt
          have hk0 : 0 < W.length + b₀ - t := by omega
          have hkm : W.length + b₀ - t < nextLen t := by omega
          have hadd : t + (W.length + b₀ - t) = b₀ + W.length := by omega
          have hrt : periodicState hW hpath (t + (W.length + b₀ - t)) = A.root := by
            rw [hadd, periodicState_add_period, hb₀_root]
          exact hmin _ hk0 hkm hrt
        by_contra hne
        dsimp only [nxt] at hne
        have hlt_b₀ : t + nextLen t - W.length < b₀ := by omega
        have hrt : periodicState hW hpath (t + nextLen t - W.length) = A.root := by
          have : (t + nextLen t - W.length) + W.length = t + nextLen t := by omega
          rw [← periodicState_add_period hW hpath, this]
          exact hroot
        exact hb₀_min _ hlt_b₀ hrt
    · intro hy
      have hy_gt : b₀ < y := by
        rcases hy with rfl | ⟨hne, hyB⟩
        · omega
        · by_contra hle
          have hlt : y < b₀ := lt_of_le_of_ne (Nat.le_of_not_lt hle) hne
          exact hb₀_min y hlt (Finset.mem_filter.mp hyB).2
      have hy_le : y ≤ W.length + b₀ := by
        rcases hy with rfl | ⟨_, hyB⟩
        · exact le_refl _
        · have := Finset.mem_range.mp (Finset.mem_filter.mp hyB).1; omega
      have hy_root : periodicState hW hpath y = A.root := by
        rcases hy with rfl | ⟨_, hyB⟩
        · rw [Nat.add_comm, periodicState_add_period, hb₀_root]
        · exact (Finset.mem_filter.mp hyB).2
      let prevs := B.filter (fun t => t < y)
      have hprevs_ne : prevs.Nonempty := ⟨b₀, Finset.mem_filter.mpr ⟨hb₀_mem, hy_gt⟩⟩
      let t := prevs.max' hprevs_ne
      have ht_mem : t ∈ prevs := Finset.max'_mem prevs hprevs_ne
      have htB : t ∈ B := (Finset.mem_filter.mp ht_mem).1
      have ht_lt_y : t < y := (Finset.mem_filter.mp ht_mem).2
      refine ⟨t, htB, ?_⟩
      rcases hnext t htB with ⟨hpos, hroot, hmin⟩
      have hle_y : t + nextLen t ≤ y := by
        by_contra hgt
        exact hmin (y - t) (by omega) (by omega) (by rw [Nat.add_sub_of_le (le_of_lt ht_lt_y)]; exact hy_root)
      by_contra hne
      have hlt_y : t + nextLen t < y := lt_of_le_of_ne hle_y hne
      by_cases hltW : t + nextLen t < W.length
      · have hmem_prev : t + nextLen t ∈ prevs :=
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hltW, hroot⟩, hlt_y⟩
        have hle_t := Finset.le_max' prevs _ hmem_prev
        omega
      · have hlt_b₀ : t + nextLen t - W.length < b₀ := by omega
        have hrt : periodicState hW hpath (t + nextLen t - W.length) = A.root := by
          have : (t + nextLen t - W.length) + W.length = t + nextLen t := by omega
          rw [← periodicState_add_period hW hpath, this]; exact hroot
        exact hb₀_min _ hlt_b₀ hrt
  have hinj : Set.InjOn nxt (B : Set ℕ) := by
    intro t₁ ht₁ t₂ ht₂ heq
    by_contra hne
    wlog hlt : t₁ < t₂ generalizing t₁ t₂
    · exact this ht₂ ht₁ heq.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
    rcases hnext t₁ ht₁ with ⟨_, _, hmin₁⟩
    rcases hnext t₂ ht₂ with ⟨hpos₂, _, _⟩
    have ht₂_root : periodicState hW hpath t₂ = A.root := (Finset.mem_filter.mp ht₂).2
    have hlt_len : t₂ - t₁ < nextLen t₁ := by dsimp [nxt] at heq; omega
    exact hmin₁ (t₂ - t₁) (by omega) hlt_len (by rw [Nat.add_sub_of_le (le_of_lt hlt)]; exact ht₂_root)
  have hsum_nxt : ∑ t ∈ B, ofWord b digit (cycSlice W hW 0 (nxt t)) =
      ∑ y ∈ insert (W.length + b₀) (B.erase b₀), ofWord b digit (cycSlice W hW 0 y) := by
    rw [← htarget, Finset.sum_image (fun x hx y hy h => hinj hx hy h)]
  change (∑ t ∈ B, ofWord b digit (cycSlice W hW 0 t)) -
      (∑ t ∈ B, ofWord b digit (cycSlice W hW 0 (nxt t))) = _
  rw [hsum_nxt]
  have hnot_erase : W.length + b₀ ∉ B.erase b₀ := fun h => hW_b₀_notmem (Finset.mem_of_mem_erase h)
  rw [Finset.sum_insert hnot_erase]
  have hsum_B : ∑ t ∈ B, ofWord b digit (cycSlice W hW 0 t) =
      ofWord b digit (cycSlice W hW 0 b₀) +
        ∑ t ∈ B.erase b₀, ofWord b digit (cycSlice W hW 0 t) :=
    (Finset.add_sum_erase B (fun t => ofWord b digit (cycSlice W hW 0 t)) hb₀_mem).symm
  rw [hsum_B]
  have hWb₀ : ofWord b digit (cycSlice W hW 0 (W.length + b₀)) =
      ofWord b digit W * ofWord b digit (cycSlice W hW 0 b₀) := by
    have h1 : cycSlice W hW W.length b₀ = cycSlice W hW 0 b₀ := by
      rw [← cycSlice_mod W hW W.length b₀, Nat.mod_self]
    rw [cycSlice_add, Nat.zero_add, cycSlice_period, h1, ofWord_append b hb]
  rw [hWb₀, sub_mul, one_mul]
  abel

/-! ### Main Theorem A (Question 5b upper bound) -/

set_option maxHeartbeats 800000 in
/-- **Theorem A (Question 5b — upper bound)**: For any finite code `X` of size `n`, any trim
unambiguous one-root automaton `A` for `X*`, and any idempotent `e` with non-cyclic
`φ⁻¹(H_e)`, `Fix(e)` is finite and `|Fix(e)| ≤ max(0, n - 1)`. -/
theorem theorem_A_local_degree_bound_thm {α Q : Type*}
    (X : Finset (List α)) (hcode : IsCode (X : Set (List α)))
    (A : LetterAutomaton α Q) (htrim : IsTrimUnambiguousFor A (X : Set (List α)))
    (e : Q → Q → Prop) (he : IsIdempotent A e) (hnc : IsNonCyclicPreimage A e) :
    (fixSet e).Finite ∧ ((fixSet e).ncard : ℤ) ≤ max 0 ((X.card : ℤ) - 1) := by
  classical
  have : Finite Q := htrim.finite_states X hcode
  have hfin_fix : (fixSet e).Finite := Set.toFinite (fixSet e)
  refine ⟨hfin_fix, ?_⟩
  -- Handle n = 0 separately: X = ∅ forces Q = {root}, no edges, so e = ⊥ and |Fix(e)| = 0!
  by_cases hn0 : X.card = 0
  · have hXempty : (X : Set (List α)) = ∅ := by
      rw [Finset.card_eq_zero.mp hn0]; simp
    have hno_fix : fixSet e = ∅ := by
      ext q
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hq
      -- If q ∈ Fix(e), then e ≠ ⊥, so pick w with pathRel A w = e
      rcases he.1 with ⟨w, hw⟩
      have hpath : HasPath A q w q := (relEq_apply hw).mpr hq
      -- Since X = ∅, starSet X = {[]}, so trimness forces every path root -> q -> root to have label []!
      rcases htrim.1 q with ⟨w₁, w₂, h₁, h₂⟩
      have hstar : w₁ ++ w ++ w₂ ∈ starSet (X : Set (List α)) :=
        (htrim.2.1 _).mp ((h₁.append hpath).append h₂)
      rcases hstar with ⟨l, hl, hflat⟩
      have hl_nil : l = [] := by
        cases l with
        | nil => rfl
        | cons x _ =>
          have hx := hl x (by simp)
          rw [hXempty] at hx
          exact hx.elim
      rw [hl_nil] at hflat
      simp only [List.flatten_nil] at hflat
      have hflat' : w₁ = [] ∧ w = [] ∧ w₂ = [] := by
        simpa [List.append_eq_nil_iff] using hflat
      rcases hflat' with ⟨rfl, rfl, rfl⟩
      -- So w = [], hence e = pathRel A [] = Eq!
      rw [pathRel_nil] at hw
      -- Any w' ∈ φ⁻¹(H_e) must satisfy w' = [] (otherwise pathRel A w' = ⊥ since no nonempty word has any path!)
      apply hnc
      refine ⟨[], fun w' hw' => ⟨0, ?_⟩⟩
      by_contra hw'_ne
      rcases hw' with ⟨_, _, _, h', _, _, _, hhh', _⟩
      have heqq : relComp (pathRel A w') h' q q := (relEq_apply hhh').mpr hq
      rcases heqq with ⟨r, hqr, _⟩
      rcases htrim.1 r with ⟨_, w₃, _, h₃⟩
      have hstar' : [] ++ w' ++ w₃ ∈ starSet (X : Set (List α)) :=
        (htrim.2.1 _).mp ((h₁.append hqr).append h₃)
      rcases hstar' with ⟨l', hl', hflat'⟩
      have hl'_nil : l' = [] := by
        cases l' with
        | nil => rfl
        | cons x _ => rw [hXempty] at hl'; exact (hl' x (by simp)).elim
      rw [hl'_nil] at hflat'
      simp at hflat'
      exact hw'_ne hflat'.1
    simp [hno_fix, hn0]
  -- Now n = X.card ≥ 1; assume for contradiction (fixSet e).ncard ≥ n!
  let n := X.card
  have hn_pos : 1 ≤ n := Nat.pos_of_ne_zero hn0
  by_contra hgt
  have hcard_ge : n ≤ (fixSet e).ncard := by
    have : ¬ ((fixSet e).ncard : ℤ) ≤ (n : ℤ) - 1 := by
      intro h; apply hgt; exact le_trans h (le_max_right _ _)
    omega
  -- Choose n distinct states s : Fin n ↪ fixSet e
  let _ : Fintype (fixSet e) := hfin_fix.fintype
  have hft_card : n ≤ Fintype.card (fixSet e) := by
    rwa [Set.ncard_eq_toFinset_card _ hfin_fix, Set.Finite.card_toFinset] at hcard_ge
  let emb : Fin n ↪ fixSet e :=
    (Fin.castLEEmb hft_card).trans (Fintype.equivFin (fixSet e)).symm.toEmbedding
  -- Step 1: Equal-length noncommuting loops u, v of length L > M = max_{x ∈ X} |x|
  let M := X.sup List.length
  rcases exists_equal_len_loops he hnc M with ⟨u, v, hu_rel, hv_rel, huv_ne, huv_len, hL_gt⟩
  let L := u.length
  have hL_pos : 0 < L := by omega
  have hu_ne : u ≠ [] := by intro h0; dsimp only [L] at hL_pos; rw [h0] at hL_pos; simp at hL_pos
  -- Step 2: Digit ordering so u > v lexicographically
  rcases exists_digit_ordering huv_len huv_ne with
    ⟨b, digit, idx, hb4, hidx_lt, hpre_uv, hdig_uv, hdig_inj, hdig_lt⟩
  have hb0 : b ≠ 0 := by omega
  have hb2 : 2 ≤ b := by omega
  let U := wordPow u 3 ++ v
  let V := u ++ v
  have hU_len : U.length = 4 * L := by simp [U, wordPow_length, huv_len, L]; ring
  have hV_len : V.length = 2 * L := by simp [V, huv_len, L]; ring
  have hU_ne : U ≠ [] := by intro h0; have := congrArg List.length h0; rw [List.length_nil] at this; omega
  have hV_ne : V ≠ [] := by intro h0; have := congrArg List.length h0; rw [List.length_nil] at this; omega
  have hU_rel : pathRel A U = e := by
    rw [pathRel_append, pathRel_wordPow_idem hu_rel he.2 3 (by omega), hv_rel, he.2]
  have hV_rel : pathRel A V = e := by
    rw [pathRel_append, hu_rel, hv_rel, he.2]
  have hU_dig : ∀ a ∈ U, 1 ≤ digit a ∧ digit a ≤ b - 2 := by
    intro a ha; apply hdig_uv a
    simp only [U, wordPow, List.append_nil, List.mem_append] at ha ⊢; tauto
  have hV_dig : ∀ a ∈ V, 1 ≤ digit a ∧ digit a ≤ b - 2 := by
    intro a ha; exact hdig_uv a ha
  -- Step 3: Earliest least rotation p of U^∞
  rcases exists_earliest_least_rotation huv_len huv_ne hb4 hidx_lt hpre_uv hdig_uv hdig_lt with
    ⟨p, hp_ge_2L, hp_lt_U, hp_le_all, hp_strict_lt, hp_no_adj⟩
  -- Step 4: Paths for u, U, V at each selected state emb i
  have hex_u : ∀ i : Fin n, ∃ ps, IsPath A (emb i).1 u (emb i).1 ps := fun i =>
    (relEq_apply hu_rel).mpr (emb i).2
  have hex_U : ∀ i : Fin n, ∃ ps, IsPath A (emb i).1 U (emb i).1 ps := fun i =>
    (relEq_apply hU_rel).mpr (emb i).2
  have hex_V : ∀ i : Fin n, ∃ ps, IsPath A (emb i).1 V (emb i).1 ps := fun i =>
    (relEq_apply hV_rel).mpr (emb i).2
  choose ps_u hps_u using hex_u
  choose ps_U hps_U using hex_U
  choose ps_V hps_V using hex_V
  -- Crucial: the first L states of ps_U i and ps_V i both equal ps_u i!
  have hU_take_L : ∀ i : Fin n, ∀ t < L,
      periodicState hU_ne (hps_U i) t = periodicState hu_ne (hps_u i) t := by
    intro i t ht
    have hpath_U2 : HasPath A (emb i).1 (wordPow u 2 ++ v) (emb i).1 := by
      have hrel : pathRel A (wordPow u 2 ++ v) = e := by
        rw [pathRel_append, pathRel_wordPow_idem hu_rel he.2 2 (by omega), hv_rel, he.2]
      exact (relEq_apply hrel).mpr (emb i).2
    rcases hpath_U2 with ⟨ps_rest, hps_rest⟩
    have hU_eq : U = u ++ (wordPow u 2 ++ v) := by simp [U, wordPow, List.append_assoc]
    have hp_cat : IsPath A (emb i).1 U (emb i).1 (ps_u i ++ ps_rest) :=
      hU_eq ▸ (hps_u i).append hps_rest
    have hps_eq : ps_U i = ps_u i ++ ps_rest := htrim.unambig (hps_U i) hp_cat
    by_cases ht0 : t = 0
    · subst ht0; simp [periodicState_zero]
    · have htU : t % U.length = t := Nat.mod_eq_of_lt (by omega)
      have htu : t % u.length = t := Nat.mod_eq_of_lt ht
      simp only [periodicState, htU, htu, ht0, ↓reduceIte, hps_eq]
      exact List.getElem_append_left (by rw [(hps_u i).length]; omega)
  have hV_take_L : ∀ i : Fin n, ∀ t < L,
      periodicState hV_ne (hps_V i) t = periodicState hu_ne (hps_u i) t := by
    intro i t ht
    have hpath_v : HasPath A (emb i).1 v (emb i).1 := (relEq_apply hv_rel).mpr (emb i).2
    rcases hpath_v with ⟨ps_v, hps_v⟩
    have hp_cat : IsPath A (emb i).1 V (emb i).1 (ps_u i ++ ps_v) := (hps_u i).append hps_v
    have hps_eq : ps_V i = ps_u i ++ ps_v := htrim.unambig (hps_V i) hp_cat
    by_cases ht0 : t = 0
    · subst ht0; simp [periodicState_zero]
    · have htV : t % V.length = t := Nat.mod_eq_of_lt (by omega)
      have htu : t % u.length = t := Nat.mod_eq_of_lt ht
      simp only [periodicState, htV, htu, ht0, ↓reduceIte, hps_eq]
      exact List.getElem_append_left (by rw [(hps_u i).length]; omega)
  -- First root visit b₀ i < L in each row i (shared by U and V!)
  have hex_b₀ : ∀ i : Fin n, ∃ t < L, periodicState hu_ne (hps_u i) t = A.root := fun i =>
    periodicState_exists_root X hcode htrim hu_ne (hps_u i)
  let b₀ : Fin n → ℕ := fun i => Nat.find (hex_b₀ i)
  have hb₀_lt : ∀ i, b₀ i < L := fun i => (Nat.find_spec (hex_b₀ i)).1
  have hb₀_root_u : ∀ i, periodicState hu_ne (hps_u i) (b₀ i) = A.root :=
    fun i => (Nat.find_spec (hex_b₀ i)).2
  have hb₀_min_u : ∀ i, ∀ t < b₀ i, periodicState hu_ne (hps_u i) t ≠ A.root :=
    fun i t ht hrt => Nat.find_min (hex_b₀ i) ht ⟨lt_trans ht (hb₀_lt i), hrt⟩
  have hb₀_root_U : ∀ i, periodicState hU_ne (hps_U i) (b₀ i) = A.root := fun i => by
    rw [hU_take_L i (b₀ i) (hb₀_lt i), hb₀_root_u i]
  have hb₀_min_U : ∀ i, ∀ t < b₀ i, periodicState hU_ne (hps_U i) t ≠ A.root := fun i t ht => by
    rw [hU_take_L i t (lt_trans ht (hb₀_lt i))]; exact hb₀_min_u i t ht
  have hb₀_root_V : ∀ i, periodicState hV_ne (hps_V i) (b₀ i) = A.root := fun i => by
    rw [hV_take_L i (b₀ i) (hb₀_lt i), hb₀_root_u i]
  have hb₀_min_V : ∀ i, ∀ t < b₀ i, periodicState hV_ne (hps_V i) t ≠ A.root := fun i t ht => by
    rw [hV_take_L i t (lt_trans ht (hb₀_lt i))]; exact hb₀_min_u i t ht
  -- Prefix r_i = cycSlice U 0 (b₀ i) = cycSlice V 0 (b₀ i)
  have hr_eq : ∀ i, cycSlice U hU_ne 0 (b₀ i) = cycSlice V hV_ne 0 (b₀ i) := by
    intro i
    have hbi := hb₀_lt i
    rw [cycSlice_zero_eq_take U hU_ne (by omega), cycSlice_zero_eq_take V hV_ne (by omega)]
    have h1 : U.take (b₀ i) = u.take (b₀ i) := by
      have : U = u ++ (wordPow u 2 ++ v) := by simp [U, wordPow, List.append_assoc]
      rw [this, List.take_append_of_le_length (le_of_lt hbi)]
    have h2 : V.take (b₀ i) = u.take (b₀ i) := by
      simp [V, List.take_append_of_le_length (le_of_lt hbi)]
    rw [h1, h2]
  -- Step 5: Boundary sets and next-tile lengths for U and V in each row
  let BU : Fin n → Finset ℕ := fun i =>
    (Finset.range U.length).filter (fun t => periodicState hU_ne (hps_U i) t = A.root)
  let BV : Fin n → Finset ℕ := fun i =>
    (Finset.range V.length).filter (fun t => periodicState hV_ne (hps_V i) t = A.root)
  have hex_nextU : ∀ (i : Fin n) (t : ℕ), ∃ m : ℕ,
      (t ∈ BU i → 0 < m ∧ m ≤ U.length ∧
        periodicState hU_ne (hps_U i) (t + m) = A.root ∧
        (∀ k, 0 < k → k < m → periodicState hU_ne (hps_U i) (t + k) ≠ A.root) ∧
        cycSlice U hU_ne t m ∈ X) := by
    intro i t
    by_cases ht : t ∈ BU i
    · rcases periodicState_next_root X hcode htrim hU_ne (hps_U i) (Finset.mem_filter.mp ht).2 with
        ⟨m, hm⟩
      exact ⟨m, fun _ => hm⟩
    · exact ⟨0, fun h => (ht h).elim⟩
  have hex_nextV : ∀ (i : Fin n) (t : ℕ), ∃ m : ℕ,
      (t ∈ BV i → 0 < m ∧ m ≤ V.length ∧
        periodicState hV_ne (hps_V i) (t + m) = A.root ∧
        (∀ k, 0 < k → k < m → periodicState hV_ne (hps_V i) (t + k) ≠ A.root) ∧
        cycSlice V hV_ne t m ∈ X) := by
    intro i t
    by_cases ht : t ∈ BV i
    · rcases periodicState_next_root X hcode htrim hV_ne (hps_V i) (Finset.mem_filter.mp ht).2 with
        ⟨m, hm⟩
      exact ⟨m, fun _ => hm⟩
    · exact ⟨0, fun h => (ht h).elim⟩
  choose nextLenU hnextU using hex_nextU
  choose nextLenV hnextV using hex_nextV
  -- Step 6: Marked tiles covering position p in the n rows of U!
  have hex_cover : ∀ i : Fin n, ∃ t ∈ BU i, t ≤ p ∧ p < t + nextLenU i t := by
    intro i
    have hbi := hb₀_lt i
    let prevs := (BU i).filter (fun t => t ≤ p)
    have hb₀_in : b₀ i ∈ prevs :=
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hb₀_root_U i⟩,
        by change 2 * L ≤ p at hp_ge_2L; omega⟩
    let t := prevs.max' ⟨b₀ i, hb₀_in⟩
    have ht_mem := Finset.max'_mem prevs ⟨b₀ i, hb₀_in⟩
    have htB : t ∈ BU i := (Finset.mem_filter.mp ht_mem).1
    have ht_le : t ≤ p := (Finset.mem_filter.mp ht_mem).2
    refine ⟨t, htB, ht_le, ?_⟩
    rcases hnextU i t htB with ⟨_, _, hroot_end, _, _⟩
    by_contra hnot
    have hle_p : t + nextLenU i t ≤ p := Nat.le_of_not_lt hnot
    have hp_lt' : p < U.length := hp_lt_U
    have hmem' : t + nextLenU i t ∈ prevs :=
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hroot_end⟩, hle_p⟩
    have hle_t := Finset.le_max' prevs _ hmem'
    have hpos := (hnextU i t htB).1
    omega
  choose tMark htMarkB htMark_le htMark_lt using hex_cover
  let xMark : Fin n → List α := fun i => cycSlice U hU_ne (tMark i) (nextLenU i (tMark i))
  have hxMark_mem : ∀ i, xMark i ∈ X := fun i => (hnextU i (tMark i) (htMarkB i)).2.2.2.2
  have hxMark_len : ∀ i, (xMark i).length = nextLenU i (tMark i) := fun i => cycSlice_length _ _ _ _
  -- All n marked tiles covering p are pairwise distinct!
  have hxMark_inj : Function.Injective xMark := by
    intro i j heq
    by_contra hne
    have ht_ne : tMark i ≠ tMark j := by
      intro ht_eq
      have h1 : periodicState hU_ne (hps_U i) (tMark i) = A.root :=
        (Finset.mem_filter.mp (htMarkB i)).2
      have h2 : periodicState hU_ne (hps_U j) (tMark i) = A.root := by
        rw [ht_eq]; exact (Finset.mem_filter.mp (htMarkB j)).2
      have hs_ne : (emb i).1 ≠ (emb j).1 := fun h => hne (emb.injective (Subtype.ext h))
      exact periodicState_disjoint htrim he hU_ne hU_rel (emb i).2 (emb j).2 hs_ne
        (hps_U i) (hps_U j) (tMark i) (h1.trans h2.symm)
    wlog hlt : tMark i < tMark j generalizing i j
    · exact this heq.symm (Ne.symm hne) (Ne.symm ht_ne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm ht_ne))
    let h := tMark j - tMark i
    have hlen_le_M : nextLenU i (tMark i) ≤ M := by
      rw [← hxMark_len i]
      exact Finset.le_sup (f := List.length) (hxMark_mem i)
    have hh_pos : 0 < h := by omega
    have hh_le_L : h ≤ L := by
      have : h < nextLenU i (tMark i) := by have := htMark_le j; have := htMark_lt i; omega
      omega
    -- Show cycSlice U (p - h) h = cycSlice U p h, contradicting hp_no_adj!
    apply hp_no_adj h hh_pos hh_le_L
    apply List.ext_getElem
    · simp [cycSlice_length]
    · intro k hk₁ hk₂
      have hk_lt : k < h := by simpa [cycSlice_length] using hk₁
      rw [cycSlice_getElem U hU_ne (p - h) h k hk_lt, cycSlice_getElem U hU_ne p h k hk_lt]
      let off := p - tMark j + k
      have hoff_lt_i : off < nextLenU i (tMark i) := by
        have := htMark_lt i; have := htMark_le j; omega
      have hoff_lt_j : off < nextLenU j (tMark j) := by
        have hlen_eq : nextLenU i (tMark i) = nextLenU j (tMark j) := by
          rw [← hxMark_len i, ← hxMark_len j, heq]
        omega
      have hget_eq : (xMark i)[off]'(by rw [hxMark_len]; exact hoff_lt_i) =
          (xMark j)[off]'(by rw [hxMark_len]; exact hoff_lt_j) := by
        congr 1
      have hget_i := cycSlice_getElem U hU_ne (tMark i) (nextLenU i (tMark i)) off hoff_lt_i
      have hget_j := cycSlice_getElem U hU_ne (tMark j) (nextLenU j (tMark j)) off hoff_lt_j
      have hget_eq' : U[(tMark i + off) % U.length]'(Nat.mod_lt _ (List.length_pos_of_ne_nil hU_ne)) =
          U[(tMark j + off) % U.length]'(Nat.mod_lt _ (List.length_pos_of_ne_nil hU_ne)) := by
        rw [← hget_i, ← hget_j]; exact hget_eq
      have h1 : p - h + k = tMark i + off := by
        have := htMark_le j; omega
      have h2 : p + k = tMark j + off := by
        have := htMark_le j; omega
      simp only [h1, h2]
      exact hget_eq'
  -- Step 7: Define P_{i, x}(U) and P_{i, x}(V) in MonoidAlgebra ℚ (AffMonoid b)
  let PU : Fin n → List α → MonoidAlgebra ℚ (AffMonoid b) := fun i x =>
    ∑ t ∈ (BU i).filter (fun t => cycSlice U hU_ne t (nextLenU i t) = x),
      ofWord b digit (cycSlice U hU_ne 0 t)
  let PV : Fin n → List α → MonoidAlgebra ℚ (AffMonoid b) := fun i x =>
    ∑ t ∈ (BV i).filter (fun t => cycSlice V hV_ne t (nextLenV i t) = x),
      ofWord b digit (cycSlice V hV_ne 0 t)
  -- Telescoping sum over X for U and V
  have hteleU : ∀ i : Fin n,
      ∑ x ∈ X, PU i x * (1 - ofWord b digit x) =
        (1 - ofWord b digit U) * ofWord b digit (cycSlice U hU_ne 0 (b₀ i)) := by
    intro i
    have h1 : ∑ x ∈ X, PU i x * (1 - ofWord b digit x) =
        ∑ x ∈ X, ∑ t ∈ (BU i).filter (fun t => cycSlice U hU_ne t (nextLenU i t) = x),
          ofWord b digit (cycSlice U hU_ne 0 t) * (1 - ofWord b digit (cycSlice U hU_ne t (nextLenU i t))) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro t ht
      rw [(Finset.mem_filter.mp ht).2]
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := BU i) (t := X) (g := fun t => cycSlice U hU_ne t (nextLenU i t))
      (f := fun t => ofWord b digit (cycSlice U hU_ne 0 t) *
        (1 - ofWord b digit (cycSlice U hU_ne t (nextLenU i t))))
      (fun t ht => (hnextU i t ht).2.2.2.2)
    rw [h1, hfib]
    have hbi := hb₀_lt i
    exact telescoping_boundaries hb0 digit hU_ne (hps_U i) (b₀ i) (by omega)
      (hb₀_root_U i) (hb₀_min_U i) (nextLenU i) (fun t ht =>
        ⟨(hnextU i t ht).1, (hnextU i t ht).2.2.1, (hnextU i t ht).2.2.2.1⟩)
  have hteleV : ∀ i : Fin n,
      ∑ x ∈ X, PV i x * (1 - ofWord b digit x) =
        (1 - ofWord b digit V) * ofWord b digit (cycSlice V hV_ne 0 (b₀ i)) := by
    intro i
    have h1 : ∑ x ∈ X, PV i x * (1 - ofWord b digit x) =
        ∑ x ∈ X, ∑ t ∈ (BV i).filter (fun t => cycSlice V hV_ne t (nextLenV i t) = x),
          ofWord b digit (cycSlice V hV_ne 0 t) * (1 - ofWord b digit (cycSlice V hV_ne t (nextLenV i t))) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro t ht
      rw [(Finset.mem_filter.mp ht).2]
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := BV i) (t := X) (g := fun t => cycSlice V hV_ne t (nextLenV i t))
      (f := fun t => ofWord b digit (cycSlice V hV_ne 0 t) *
        (1 - ofWord b digit (cycSlice V hV_ne t (nextLenV i t))))
      (fun t ht => (hnextV i t ht).2.2.2.2)
    rw [h1, hfib]
    have hbi := hb₀_lt i
    exact telescoping_boundaries hb0 digit hV_ne (hps_V i) (b₀ i) (by omega)
      (hb₀_root_V i) (hb₀_min_V i) (nextLenV i) (fun t ht =>
        ⟨(hnextV i t ht).1, (hnextV i t ht).2.2.1, (hnextV i t ht).2.2.2.1⟩)
  -- Step 8: Dimension counting to obtain nonzero A, B satisfying eq. (1)
  let D := 4 * L
  let K := 2 * n * (D + 1) + 1
  let inG := affGrid b (K + D) K (K * b ^ (K + D))
  let outG := affGrid b (K + D) (K + D) ((K + 1) * b ^ (K + D))
  -- Pick one element x₀ ∈ X to omit from the column equations
  have hXne : X.Nonempty := Finset.card_pos.mp (by omega)
  let x₀ := hXne.choose
  have hx₀_mem : x₀ ∈ X := hXne.choose_spec
  let X' := X.erase x₀
  have hX'_card : X'.card = n - 1 := by
    rw [Finset.card_erase_of_mem hx₀_mem]
  -- Embed coefficient vector c : (Fin n × Bool × inG) → ℚ into A, B : Fin n → MonoidAlgebra ℚ (AffMonoid b)
  let mkA : ((Fin n × Bool × inG) → ℚ) → Fin n → MonoidAlgebra ℚ (AffMonoid b) := fun c i =>
    ∑ f : inG, MonoidAlgebra.single f.1 (c (i, false, f))
  let mkB : ((Fin n × Bool × inG) → ℚ) → Fin n → MonoidAlgebra ℚ (AffMonoid b) := fun c i =>
    ∑ f : inG, MonoidAlgebra.single f.1 (c (i, true, f))
  have hmkA_linear : ∀ (i : Fin n) (c₁ c₂ : (Fin n × Bool × inG) → ℚ),
      mkA (c₁ + c₂) i = mkA c₁ i + mkA c₂ i := by
    intro i c₁ c₂
    ext g
    simp only [mkA, Pi.add_apply, MonoidAlgebra.coeff_add, FunLike.coe_add, coeff_finset_sum,
      MonoidAlgebra.coeff_single, Finsupp.single_apply, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro f _; split_ifs <;> ring
  have hmkA_smul : ∀ (i : Fin n) (r : ℚ) (c : (Fin n × Bool × inG) → ℚ),
      mkA (r • c) i = r • mkA c i := by
    intro i r c
    ext g
    simp only [mkA, Pi.smul_apply, smul_eq_mul, MonoidAlgebra.coeff_smul, FunLike.coe_smul,
      coeff_finset_sum, MonoidAlgebra.coeff_single, Finsupp.single_apply]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro f _; split_ifs <;> ring
  have hmkB_linear : ∀ (i : Fin n) (c₁ c₂ : (Fin n × Bool × inG) → ℚ),
      mkB (c₁ + c₂) i = mkB c₁ i + mkB c₂ i := by
    intro i c₁ c₂
    ext g
    simp only [mkB, Pi.add_apply, MonoidAlgebra.coeff_add, FunLike.coe_add, coeff_finset_sum,
      MonoidAlgebra.coeff_single, Finsupp.single_apply, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro f _; split_ifs <;> ring
  have hmkB_smul : ∀ (i : Fin n) (r : ℚ) (c : (Fin n × Bool × inG) → ℚ),
      mkB (r • c) i = r • mkB c i := by
    intro i r c
    ext g
    simp only [mkB, Pi.smul_apply, smul_eq_mul, MonoidAlgebra.coeff_smul, FunLike.coe_smul,
      coeff_finset_sum, MonoidAlgebra.coeff_single, Finsupp.single_apply]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro f _; split_ifs <;> ring
  -- Support inclusion: multiplying any f ∈ inG by [w] with |w| ≤ D and digits < b stays in outG!
  have hsupp_inG_word : ∀ (F : MonoidAlgebra ℚ (AffMonoid b)) (w : List α),
      (∀ f ∈ F.coeff.support, f ∈ inG) → w.length ≤ D → (∀ a ∈ w, digit a < b) →
      ∀ g ∈ (F * ofWord b digit w).coeff.support, g ∈ outG := by
    intro F w hF hw_len hdig g hg
    by_contra hnot
    apply (Finsupp.mem_support_iff.mp hg)
    rw [ofWord, coeff_mul_single_one_eq]
    apply Finset.sum_eq_zero
    intro f hf
    split_ifs with h1
    · exfalso
      rw [← h1] at hnot
      exact hnot (affGrid_mul_wordAff_mem hb2 (hF f hf) hw_len hdig)
    · rfl
  have hsupp_mkA : ∀ c i, ∀ f ∈ (mkA c i).coeff.support, f ∈ inG := by
    intro c i f hf
    by_contra hnot
    apply (Finsupp.mem_support_iff.mp hf)
    simp only [mkA, coeff_finset_sum]
    apply Finset.sum_eq_zero
    intro g _
    have hne : g.1 ≠ f := fun h => hnot (h ▸ g.2)
    simp [hne]
  have hsupp_mkB : ∀ c i, ∀ f ∈ (mkB c i).coeff.support, f ∈ inG := by
    intro c i f hf
    by_contra hnot
    apply (Finsupp.mem_support_iff.mp hf)
    simp only [mkB, coeff_finset_sum]
    apply Finset.sum_eq_zero
    intro g _
    have hne : g.1 ≠ f := fun h => hnot (h ▸ g.2)
    simp [hne]
  have hsupp_row : ∀ c i, ∀ g ∈ (mkA c i * (1 - ofWord b digit U) - mkB c i * (1 - ofWord b digit V)).coeff.support,
      g ∈ outG := by
    intro c i g hg
    have h1 : mkA c i * (1 - ofWord b digit U) - mkB c i * (1 - ofWord b digit V) =
        (mkA c i * ofWord b digit [] - mkA c i * ofWord b digit U) -
        (mkB c i * ofWord b digit [] - mkB c i * ofWord b digit V) := by
      simp [ofWord_nil, mul_sub]
    rw [h1] at hg
    have hsub1 : ∀ {x y : MonoidAlgebra ℚ (AffMonoid b)}, g ∈ (x - y).coeff.support →
        g ∈ x.coeff.support ∨ g ∈ y.coeff.support := fun h => by
      rw [MonoidAlgebra.coeff_sub] at h
      exact Finset.mem_union.mp (Finsupp.support_sub h)
    rcases hsub1 hg with hL | hR
    · rcases hsub1 hL with h1 | h2
      · exact hsupp_inG_word _ [] (hsupp_mkA c i) (by simp) (by simp) g h1
      · exact hsupp_inG_word _ U (hsupp_mkA c i) (by omega)
          (fun a ha => by have := (hU_dig a ha).2; omega) g h2
    · rcases hsub1 hR with h1 | h2
      · exact hsupp_inG_word _ [] (hsupp_mkB c i) (by simp) (by simp) g h1
      · exact hsupp_inG_word _ V (hsupp_mkB c i) (by omega)
          (fun a ha => by have := (hV_dig a ha).2; omega) g h2
  have hsupp_col : ∀ c x, ∀ g ∈ (∑ i : Fin n, mkA c i * PU i x - ∑ i : Fin n, mkB c i * PV i x).coeff.support,
      g ∈ outG := by
    intro c x g hg
    rw [MonoidAlgebra.coeff_sub] at hg
    rcases Finset.mem_union.mp (Finsupp.support_sub hg) with hL | hR
    · rcases Finset.mem_biUnion.mp (support_finset_sum_subset _ _ hL) with ⟨i, _, hi⟩
      rw [Finset.mul_sum] at hi
      rcases Finset.mem_biUnion.mp (support_finset_sum_subset _ _ hi) with ⟨t, ht, htg⟩
      have ht_lt : t < U.length := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1
      exact hsupp_inG_word _ (cycSlice U hU_ne 0 t) (hsupp_mkA c i)
        (by rw [cycSlice_length]; omega)
        (fun a ha => by have := (hU_dig a (cycSlice_mem U hU_ne 0 t ha)).2; omega) g htg
    · rcases Finset.mem_biUnion.mp (support_finset_sum_subset _ _ hR) with ⟨i, _, hi⟩
      rw [Finset.mul_sum] at hi
      rcases Finset.mem_biUnion.mp (support_finset_sum_subset _ _ hi) with ⟨t, ht, htg⟩
      have ht_lt : t < V.length := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1
      exact hsupp_inG_word _ (cycSlice V hV_ne 0 t) (hsupp_mkB c i)
        (by rw [cycSlice_length]; omega)
        (fun a ha => by have := (hV_dig a (cycSlice_mem V hV_ne 0 t ha)).2; omega) g htg
  -- Build the linear map T : (Fin n × Bool × inG → ℚ) →ₗ[ℚ] ((Fin n ⊕ X') × outG → ℚ)
  let T : ((Fin n × Bool × inG) → ℚ) →ₗ[ℚ] ((Fin n ⊕ X') × outG → ℚ) :=
    { toFun := fun c p =>
        match p.1 with
        | Sum.inl i => (mkA c i * (1 - ofWord b digit U) - mkB c i * (1 - ofWord b digit V)).coeff p.2.1
        | Sum.inr x => (∑ i : Fin n, mkA c i * PU i x.1 - ∑ i : Fin n, mkB c i * PV i x.1).coeff p.2.1
      map_add' := fun c₁ c₂ => by
        funext p
        cases h : p.1 with
        | inl i =>
          simp only [h, Pi.add_apply, hmkA_linear, hmkB_linear, add_mul, MonoidAlgebra.coeff_sub,
            MonoidAlgebra.coeff_add, FunLike.coe_sub, FunLike.coe_add, Pi.sub_apply]
          ring
        | inr x =>
          simp only [h, Pi.add_apply, hmkA_linear, hmkB_linear, add_mul, Finset.sum_add_distrib,
            MonoidAlgebra.coeff_sub, MonoidAlgebra.coeff_add, FunLike.coe_sub, FunLike.coe_add,
            Pi.sub_apply]
          ring
      map_smul' := fun r c => by
        funext p
        cases h : p.1 with
        | inl i =>
          simp only [h, RingHom.id_apply, Pi.smul_apply, smul_eq_mul, hmkA_smul, hmkB_smul,
            smul_mul_assoc, MonoidAlgebra.coeff_sub, MonoidAlgebra.coeff_smul, FunLike.coe_sub,
            FunLike.coe_smul, Pi.sub_apply]
          ring
        | inr x =>
          simp only [h, RingHom.id_apply, Pi.smul_apply, smul_eq_mul, hmkA_smul, hmkB_smul,
            smul_mul_assoc, ← Finset.smul_sum, MonoidAlgebra.coeff_sub, MonoidAlgebra.coeff_smul,
            FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply]
          ring }
  have hcard_lt : Fintype.card ((Fin n ⊕ X') × outG) < Fintype.card (Fin n × Bool × inG) := by
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_bool,
      Fintype.card_coe, hX'_card, inG, outG, card_affGrid b _ _ _ (by omega)]
    -- Goal: (n + (n - 1)) * ((K + D + 1) * ((K + 1) * b^(K + D) + 1)) < n * (2 * ((K + 1) * (K * b^(K + D) + 1)))
    let Bpow := b ^ (K + D)
    have hBpow_pos : 1 ≤ Bpow := Nat.one_le_pow _ _ (by omega)
    have hnn : n + (n - 1) = 2 * n - 1 := by omega
    rw [hnn]
    have hK_gt : (2 * n - 1) * (D + 1) < K := by
      dsimp [K]
      have : (2 * n - 1) * (D + 1) ≤ 2 * n * (D + 1) := Nat.mul_le_mul_right _ (by omega)
      omega
    have hterm1 : (2 * n - 1) * (K + D + 1) * (K + 1) < 2 * n * (K + 1) * K := by
      have hcore : (2 * n - 1) * (K + D + 1) < 2 * n * K := by
        have h1 : (2 * n - 1) * (K + D + 1) = (2 * n - 1) * K + (2 * n - 1) * (D + 1) := by ring
        have h2 : 2 * n * K = (2 * n - 1) * K + K := by
          have : 2 * n = (2 * n - 1) + 1 := by omega
          conv_lhs => rw [this]
          ring
        omega
      have hmul := Nat.mul_lt_mul_of_pos_right hcore (show 0 < K + 1 by omega)
      linarith
    have hterm2 : (2 * n - 1) * (K + D + 1) ≤ 2 * n * (K + 1) := by
      have h1 : (2 * n - 1) * (K + D + 1) = (2 * n - 1) * (K + 1) + (2 * n - 1) * D := by ring
      have h2 : 2 * n * (K + 1) = (2 * n - 1) * (K + 1) + (K + 1) := by
        have : 2 * n = (2 * n - 1) + 1 := by omega
        conv_lhs => rw [this]
        ring
      have h3 : (2 * n - 1) * D ≤ (2 * n - 1) * (D + 1) := Nat.mul_le_mul_left _ (by omega)
      omega
    have hLHS : (2 * n - 1) * ((K + D + 1) * ((K + 1) * Bpow + 1)) =
        (2 * n - 1) * (K + D + 1) * (K + 1) * Bpow + (2 * n - 1) * (K + D + 1) := by ring
    have hRHS : n * (2 * ((K + 1) * (K * Bpow + 1))) =
        2 * n * (K + 1) * K * Bpow + 2 * n * (K + 1) := by ring
    rw [hLHS, hRHS]
    have hmul_lt : (2 * n - 1) * (K + D + 1) * (K + 1) * Bpow < 2 * n * (K + 1) * K * Bpow :=
      Nat.mul_lt_mul_of_pos_right hterm1 (by omega)
    omega
  rcases exists_ne_zero_of_card_lt T hcard_lt with ⟨c, hc_ne, hTc⟩
  let A_sol : Fin n → MonoidAlgebra ℚ (AffMonoid b) := mkA c
  let B_sol : Fin n → MonoidAlgebra ℚ (AffMonoid b) := mkB c
  have hAB_ne : ∃ i : Fin n, A_sol i ≠ 0 ∨ B_sol i ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hc_ne
    funext ⟨i, flag, f⟩
    cases flag with
    | false =>
      have h0 : (A_sol i).coeff f.1 = 0 := by rw [(hall i).1]; simp
      simp only [A_sol, mkA, coeff_finset_sum] at h0
      rw [Finset.sum_eq_single f] at h0
      · simpa [MonoidAlgebra.coeff_single, Finsupp.single_apply] using h0
      · intro g _ hne
        have hval : g.1 ≠ f.1 := fun h => hne (Subtype.ext h)
        simp [hval]
      · intro h; exact (h (Finset.mem_univ f)).elim
    | true =>
      have h0 : (B_sol i).coeff f.1 = 0 := by rw [(hall i).2]; simp
      simp only [B_sol, mkB, coeff_finset_sum] at h0
      rw [Finset.sum_eq_single f] at h0
      · simpa [MonoidAlgebra.coeff_single, Finsupp.single_apply] using h0
      · intro g _ hne
        have hval : g.1 ≠ f.1 := fun h => hne (Subtype.ext h)
        simp [hval]
      · intro h; exact (h (Finset.mem_univ f)).elim
  have hrow_eq : ∀ i : Fin n, A_sol i * (1 - ofWord b digit U) = B_sol i * (1 - ofWord b digit V) := by
    intro i
    apply sub_eq_zero.mp
    ext g
    by_cases hg : g ∈ outG
    · have h0 := congrFun hTc (Sum.inl i, ⟨g, hg⟩)
      simpa [T, A_sol, B_sol] using h0
    · by_contra hne
      exact hg (hsupp_row c i g (Finsupp.mem_support_iff.mpr hne))
  have hcol_X' : ∀ x ∈ X', ∑ i : Fin n, A_sol i * PU i x = ∑ i : Fin n, B_sol i * PV i x := by
    intro x hx
    apply sub_eq_zero.mp
    ext g
    by_cases hg : g ∈ outG
    · have h0 := congrFun hTc (Sum.inr ⟨x, hx⟩, ⟨g, hg⟩)
      simpa [T, A_sol, B_sol] using h0
    · by_contra hne
      exact hg (hsupp_col c x g (Finsupp.mem_support_iff.mpr hne))
  -- Restore the omitted column x₀ using telescoping and injectivity of (1 - [x₀])!
  have hcol_all : ∀ x ∈ X, ∑ i : Fin n, A_sol i * PU i x = ∑ i : Fin n, B_sol i * PV i x := by
    intro x hx
    by_cases hxx₀ : x = x₀
    · subst hxx₀
      let Δ : List α → MonoidAlgebra ℚ (AffMonoid b) := fun y =>
        ∑ i : Fin n, A_sol i * PU i y - ∑ i : Fin n, B_sol i * PV i y
      have hΔ_sum : ∑ y ∈ X, Δ y * (1 - ofWord b digit y) = 0 := by
        simp only [Δ, sub_mul, Finset.sum_sub_distrib]
        have hL : ∑ y ∈ X, (∑ i : Fin n, A_sol i * PU i y) * (1 - ofWord b digit y) =
            ∑ i : Fin n, A_sol i * (1 - ofWord b digit U) * ofWord b digit (cycSlice U hU_ne 0 (b₀ i)) := by
          calc ∑ y ∈ X, (∑ i : Fin n, A_sol i * PU i y) * (1 - ofWord b digit y)
              = ∑ y ∈ X, ∑ i : Fin n, A_sol i * (PU i y * (1 - ofWord b digit y)) := by
                  apply Finset.sum_congr rfl; intro y _
                  rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro i _; rw [mul_assoc]
            _ = ∑ i : Fin n, ∑ y ∈ X, A_sol i * (PU i y * (1 - ofWord b digit y)) := Finset.sum_comm
            _ = ∑ i : Fin n, A_sol i * ∑ y ∈ X, PU i y * (1 - ofWord b digit y) := by
                  apply Finset.sum_congr rfl; intro i _; rw [← Finset.mul_sum]
            _ = ∑ i : Fin n, A_sol i * (1 - ofWord b digit U) * ofWord b digit (cycSlice U hU_ne 0 (b₀ i)) := by
                  apply Finset.sum_congr rfl; intro i _; rw [hteleU i, mul_assoc]
        have hR : ∑ y ∈ X, (∑ i : Fin n, B_sol i * PV i y) * (1 - ofWord b digit y) =
            ∑ i : Fin n, B_sol i * (1 - ofWord b digit V) * ofWord b digit (cycSlice V hV_ne 0 (b₀ i)) := by
          calc ∑ y ∈ X, (∑ i : Fin n, B_sol i * PV i y) * (1 - ofWord b digit y)
              = ∑ y ∈ X, ∑ i : Fin n, B_sol i * (PV i y * (1 - ofWord b digit y)) := by
                  apply Finset.sum_congr rfl; intro y _
                  rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro i _; rw [mul_assoc]
            _ = ∑ i : Fin n, ∑ y ∈ X, B_sol i * (PV i y * (1 - ofWord b digit y)) := Finset.sum_comm
            _ = ∑ i : Fin n, B_sol i * ∑ y ∈ X, PV i y * (1 - ofWord b digit y) := by
                  apply Finset.sum_congr rfl; intro i _; rw [← Finset.mul_sum]
            _ = ∑ i : Fin n, B_sol i * (1 - ofWord b digit V) * ofWord b digit (cycSlice V hV_ne 0 (b₀ i)) := by
                  apply Finset.sum_congr rfl; intro i _; rw [hteleV i, mul_assoc]
        rw [hL, hR]
        apply sub_eq_zero.mpr
        apply Finset.sum_congr rfl
        intro i _
        rw [hrow_eq i, hr_eq i]
      have hΔ_erase : ∑ y ∈ X.erase x₀, Δ y * (1 - ofWord b digit y) = 0 := by
        apply Finset.sum_eq_zero
        intro y hy
        have h0 : Δ y = 0 := sub_eq_zero.mpr (hcol_X' y hy)
        rw [h0, zero_mul]
      have hΔx₀_mul : Δ x₀ * (1 - ofWord b digit x₀) = 0 := by
        rw [← Finset.add_sum_erase X _ hx₀_mem, hΔ_erase, add_zero] at hΔ_sum
        exact hΔ_sum
      have hx₀_ne : x₀ ≠ [] := hcode.1 x₀ (Finset.mem_coe.mpr hx₀_mem)
      exact sub_eq_zero.mp (mul_one_sub_ofWord_eq_zero hx₀_ne hΔx₀_mul)
    · exact hcol_X' x (Finset.mem_erase.mpr ⟨hxx₀, hx⟩)
  -- Step 9: Irrational z between the two least distinct rotation values of U^∞
  let Fmin : ℚ := rotVal b digit U hU_ne p
  let gtVals : Finset ℚ := ((Finset.range U.length).image (rotVal b digit U hU_ne)).filter (fun q => Fmin < q)
  have hgtVals_ne : gtVals.Nonempty := by
    refine ⟨rotVal b digit U hU_ne 0, Finset.mem_filter.mpr ⟨?_, hp_strict_lt 0 (by omega)⟩⟩
    exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩
  let Fsec : ℚ := gtVals.min' hgtVals_ne
  have hFmin_lt_Fsec : Fmin < Fsec := (Finset.mem_filter.mp (Finset.min'_mem gtVals hgtVals_ne)).2
  have hFsec_le : ∀ t : ℕ, Fmin < rotVal b digit U hU_ne t → Fsec ≤ rotVal b digit U hU_ne t := by
    intro t ht
    rw [← rotVal_mod] at ht ⊢
    apply Finset.min'_le
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
      ⟨t % U.length, Finset.mem_range.mpr (Nat.mod_lt _ (by omega)), rfl⟩, ht⟩
  have hFsec_lt_one : Fsec < 1 := by
    rcases Finset.mem_image.mp (Finset.mem_filter.mp (Finset.min'_mem gtVals hgtVals_ne)).1 with ⟨t, _, ht⟩
    change gtVals.min' hgtVals_ne < 1
    rw [← ht]
    exact (rotVal_bounds b hb4 digit U hU_ne hU_dig t).2
  have hFmin_pos : 0 < Fmin := (rotVal_bounds b hb4 digit U hU_ne hU_dig p).1
  let z : ℝ := (Fmin : ℝ) + ((Fsec : ℝ) - (Fmin : ℝ)) * (Real.sqrt 2 / 2)
  have hsqrt_pos : (0 : ℝ) < Real.sqrt 2 / 2 := by positivity
  have hsqrt_lt_one : Real.sqrt 2 / 2 < 1 := by
    have h2 : Real.sqrt 2 < 2 := by
      have hlt : Real.sqrt 2 < Real.sqrt 4 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      have h4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      linarith
    linarith
  have hz_gt_Fmin : (Fmin : ℝ) < z := by
    have hdiff : (0 : ℝ) < (Fsec : ℝ) - (Fmin : ℝ) := by
      have : (Fmin : ℝ) < (Fsec : ℝ) := by exact_mod_cast hFmin_lt_Fsec
      linarith
    dsimp [z]; nlinarith
  have hz_lt_Fsec : z < (Fsec : ℝ) := by
    have hdiff : (0 : ℝ) < (Fsec : ℝ) - (Fmin : ℝ) := by
      have : (Fmin : ℝ) < (Fsec : ℝ) := by exact_mod_cast hFmin_lt_Fsec
      linarith
    dsimp [z]; nlinarith
  have hz_pos : (0 : ℝ) < z := lt_trans (by exact_mod_cast hFmin_pos) hz_gt_Fmin
  have hz_lt_one : z < 1 := lt_trans hz_lt_Fsec (by exact_mod_cast hFsec_lt_one)
  have hz_irrat : Irrational z := by
    have hdiff_ne : (Fsec - Fmin) / 2 ≠ (0 : ℚ) := by
      have : Fsec - Fmin ≠ 0 := sub_ne_zero.mpr (ne_of_gt hFmin_lt_Fsec)
      exact div_ne_zero this (by norm_num)
    have hz_eq : z = (Fmin : ℝ) + (((Fsec - Fmin) / 2 : ℚ) : ℝ) * Real.sqrt 2 := by
      simp only [z, Rat.cast_div, Rat.cast_sub, Rat.cast_ofNat]; ring
    rw [hz_eq]
    exact (irrational_sqrt_two.ratCast_mul hdiff_ne).ratCast_add Fmin
  -- Evaluation of prefixes of U^∞ at z
  let gMark : AffMonoid b := wordAff b digit (cycSlice U hU_ne 0 p)
  let y : ℝ := gMark.evalReal z
  have hF0_eq : ∀ t : ℕ,
      (wordAff b digit (cycSlice U hU_ne 0 t)).evalReal z =
        (rotVal b digit U hU_ne 0 : ℝ) +
          ((b : ℝ)⁻¹) ^ t * (z - (rotVal b digit U hU_ne t : ℝ)) := by
    intro t
    have hsh := rotVal_shift b hb2 digit U hU_ne 0 t
    rw [Nat.zero_add] at hsh
    have hshR : (rotVal b digit U hU_ne 0 : ℝ) =
        (baseVal b digit (cycSlice U hU_ne 0 t) : ℝ) +
          ((b : ℝ)⁻¹) ^ t * (rotVal b digit U hU_ne t : ℝ) := by
      have h := congrArg ((↑) : ℚ → ℝ) hsh
      simpa using h
    simp only [AffMonoid.evalReal, wordAff, cycSlice_length]
    linarith
  have hy_gt_F0 : (rotVal b digit U hU_ne 0 : ℝ) < y := by
    dsimp [y, gMark]
    rw [hF0_eq p]
    have hpos : (0 : ℝ) < ((b : ℝ)⁻¹) ^ p := pow_pos (inv_pos.mpr (by exact_mod_cast (show 0 < b by omega))) p
    nlinarith
  have hy_irrat : Irrational y := by
    have hslope_ne : ((b : ℚ)⁻¹) ^ p ≠ 0 :=
      pow_ne_zero p (inv_ne_zero (Nat.cast_ne_zero.mpr hb0))
    have hy_eq : y = (gMark.const : ℝ) + ((((b : ℚ)⁻¹) ^ p : ℚ) : ℝ) * z := by
      simp [y, gMark, AffMonoid.evalReal, wordAff, cycSlice_length]
    rw [hy_eq]
    exact (hz_irrat.ratCast_mul hslope_ne).ratCast_add gMark.const
  have hU_prefix_le : ∀ t : ℕ,
      (wordAff b digit (cycSlice U hU_ne 0 t)).evalReal z ≤ y ∧
      ((wordAff b digit (cycSlice U hU_ne 0 t)).evalReal z = y ↔ t = p) := by
    intro t
    rw [hF0_eq t]
    have hpos_t : (0 : ℝ) < ((b : ℝ)⁻¹) ^ t := pow_pos (inv_pos.mpr (by exact_mod_cast (show 0 < b by omega))) t
    have hpos_p : (0 : ℝ) < ((b : ℝ)⁻¹) ^ p := pow_pos (inv_pos.mpr (by exact_mod_cast (show 0 < b by omega))) p
    have hinv_lt1 : (b : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (show 1 < b by omega))
    have hinv_pos : (0 : ℝ) < (b : ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast (show 0 < b by omega))
    by_cases ht_min : rotVal b digit U hU_ne t = Fmin
    · have hp_le_t : p ≤ t := by
        by_contra hlt
        exact ne_of_lt (hp_strict_lt t (Nat.lt_of_not_le hlt)) ht_min.symm
      rw [ht_min]
      dsimp [y, gMark]; rw [hF0_eq p]
      by_cases htp : t = p
      · subst htp; exact ⟨by rw [ht_min], by simp [ht_min]⟩
      · have hp_lt_t : p < t := lt_of_le_of_ne hp_le_t (Ne.symm htp)
        have hpow_lt : ((b : ℝ)⁻¹) ^ t < ((b : ℝ)⁻¹) ^ p :=
          pow_lt_pow_right_of_lt_one₀ hinv_pos hinv_lt1 hp_lt_t
        have hstrict : (rotVal b digit U hU_ne 0 : ℝ) + ((b : ℝ)⁻¹) ^ t * (z - (Fmin : ℝ)) <
            (rotVal b digit U hU_ne 0 : ℝ) + ((b : ℝ)⁻¹) ^ p * (z - (Fmin : ℝ)) := by
          nlinarith
        exact ⟨le_of_lt hstrict, ⟨fun h => (ne_of_lt hstrict h).elim, fun h => (htp h).elim⟩⟩
    · have ht_gt : Fmin < rotVal b digit U hU_ne t :=
        lt_of_le_of_ne (hp_le_all t) (Ne.symm ht_min)
      have ht_ge_Fsec : (Fsec : ℝ) ≤ (rotVal b digit U hU_ne t : ℝ) := by
        exact_mod_cast hFsec_le t ht_gt
      have hlt_F0 : (rotVal b digit U hU_ne 0 : ℝ) + ((b : ℝ)⁻¹) ^ t * (z - (rotVal b digit U hU_ne t : ℝ)) <
          (rotVal b digit U hU_ne 0 : ℝ) := by
        nlinarith
      have hstrict : (rotVal b digit U hU_ne 0 : ℝ) + ((b : ℝ)⁻¹) ^ t * (z - (rotVal b digit U hU_ne t : ℝ)) < y :=
        lt_trans hlt_F0 hy_gt_F0
      have htp : t ≠ p := by rintro rfl; exact ht_min rfl
      exact ⟨le_of_lt hstrict, ⟨fun h => (ne_of_lt hstrict h).elim, fun h => (htp h).elim⟩⟩
  -- Evaluation of EVERY prefix of V^∞ at z is strictly < y!
  have hV_prefix_lt : ∀ s : ℕ, (wordAff b digit (cycSlice V hV_ne 0 s)).evalReal z < y := by
    intro s
    let j := L + idx
    have hj_lt_V : j < V.length := by omega
    have hj_lt_U : j < U.length := by omega
    have hj_lt_p : j < p := by omega
    -- U and V agree on [0, j) and differ at j with digit V[j] < digit U[j]!
    have hUV_agree : ∀ k < j, U[k]? = V[k]? := by
      intro k hk
      by_cases hkL : k < L
      · have h1 : U[k]? = u[k]? := by
          have : U = u ++ (wordPow u 2 ++ v) := by simp [U, wordPow, List.append_assoc]
          rw [this, List.getElem?_append_left hkL]
        have h2 : V[k]? = u[k]? := List.getElem?_append_left hkL
        rw [h1, h2]
      · have hk2 : k - L < idx := by omega
        have h1 : U[k]? = u[k - L]? := by
          have : U = u ++ u ++ (u ++ v) := by simp [U, wordPow, List.append_assoc]
          rw [this, List.append_assoc, List.getElem?_append_right (by omega),
              List.getElem?_append_left (by omega)]
        have h2 : V[k]? = v[k - L]? := List.getElem?_append_right (by omega)
        rw [h1, h2, hpre_uv (k - L) hk2]
    by_cases hs_le : s ≤ j
    · -- cycSlice V 0 s = cycSlice U 0 s, with s ≤ j < p!
      have heq_sl : cycSlice V hV_ne 0 s = cycSlice U hU_ne 0 s := by
        apply List.ext_getElem?
        intro k
        by_cases hk : k < s
        · rw [cycSlice_getElem? V hV_ne 0 s k hk, cycSlice_getElem? U hU_ne 0 s k hk,
              ← List.getElem?_eq_getElem (Nat.mod_lt _ (List.length_pos_of_ne_nil hV_ne)),
              ← List.getElem?_eq_getElem (Nat.mod_lt _ (List.length_pos_of_ne_nil hU_ne)),
              Nat.zero_add, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
          exact (hUV_agree k (by omega)).symm
        · rw [List.getElem?_eq_none (by rw [cycSlice_length]; omega),
              List.getElem?_eq_none (by rw [cycSlice_length]; omega)]
      rw [heq_sl]
      exact lt_of_le_of_ne (hU_prefix_le s).1 (fun h => by
        have := (hU_prefix_le s).2.mp h; omega)
    · -- s > j: split at j and bound strictly below F_0 < y!
      have hj_lt_s : j < s := Nat.lt_of_not_le hs_le
      have hsplit_V : cycSlice V hV_ne 0 s = cycSlice U hU_ne 0 j ++ cycSlice V hV_ne j (s - j) := by
        have h1 : cycSlice V hV_ne 0 s = cycSlice V hV_ne 0 j ++ cycSlice V hV_ne j (s - j) := by
          simpa [Nat.add_sub_of_le (le_of_lt hj_lt_s)] using cycSlice_add V hV_ne 0 j (s - j)
        rw [h1]
        congr 1
        apply List.ext_getElem?
        intro k
        by_cases hk : k < j
        · rw [cycSlice_getElem? V hV_ne 0 j k hk, cycSlice_getElem? U hU_ne 0 j k hk,
              ← List.getElem?_eq_getElem (Nat.mod_lt _ (List.length_pos_of_ne_nil hV_ne)),
              ← List.getElem?_eq_getElem (Nat.mod_lt _ (List.length_pos_of_ne_nil hU_ne)),
              Nat.zero_add, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
          exact (hUV_agree k hk).symm
        · rw [List.getElem?_eq_none (by rw [cycSlice_length]; omega),
              List.getElem?_eq_none (by rw [cycSlice_length]; omega)]
      -- First letter of cycSlice V j (s - j) is V[j] = v[idx], while U[j] = u[idx]!
      have htail_eq : cycSlice V hV_ne j (s - j) =
          V[j]'hj_lt_V :: cycSlice V hV_ne (j + 1) (s - j - 1) := by
        have h1 : s - j = 1 + (s - j - 1) := by omega
        conv_lhs => rw [h1, cycSlice_add]
        have hsingle : cycSlice V hV_ne j 1 = [V[j]'hj_lt_V] := by
          simp [cycSlice, Nat.mod_eq_of_lt hj_lt_V, List.range_one]
        rw [hsingle, List.singleton_append]
      -- Evaluate tail at z: < (digit V[j] + 1) / b ≤ (digit U[j]) / b ≤ rotVal U j!
      have htail_lt : (wordAff b digit (cycSlice V hV_ne j (s - j))).evalReal z <
          (rotVal b digit U hU_ne j : ℝ) := by
        rw [htail_eq]
        -- evalReal (a :: w) z = (digit a + evalReal w z) / b
        have hcons_eval : ∀ (a : α) (w : List α),
            (wordAff b digit (a :: w)).evalReal z =
              ((digit a : ℝ) + (wordAff b digit w).evalReal z) / (b : ℝ) := by
          intro a w
          simp only [AffMonoid.evalReal, wordAff, baseVal, List.length_cons,
            Rat.cast_div, Rat.cast_add, Rat.cast_natCast, pow_succ']
          have hbR : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb0
          field_simp [hbR]
          ring
        rw [hcons_eval]
        have hw_lt_one : (wordAff b digit (cycSlice V hV_ne (j + 1) (s - j - 1))).evalReal z < 1 := by
          have hgen : ∀ w : List α, (∀ a ∈ w, digit a ≤ b - 1) →
              (wordAff b digit w).evalReal z < 1 := by
            intro w
            induction w with
            | nil => intro _; simpa [wordAff_nil, AffMonoid.evalReal_one] using hz_lt_one
            | cons a w ih =>
              intro hw
              rw [hcons_eval]
              have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
              rw [div_lt_one hbR]
              have ha : (digit a : ℝ) ≤ (b : ℝ) - 1 := by
                have h1 := hw a (by simp)
                have h2 : digit a + 1 ≤ b := by omega
                have h3 : (digit a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast h2
                linarith
              have hrest := ih (fun x hx => hw x (by simp [hx]))
              linarith
          exact hgen _ (fun a ha => by have := (hV_dig a (cycSlice_mem V hV_ne _ _ ha)).2; omega)
        have hVj_lt_Uj : digit (V[j]'hj_lt_V) < digit (U[j]'hj_lt_U) := by
          have hU_j : U[j]? = u[idx]? := by
            have : U = u ++ u ++ (u ++ v) := by simp [U, wordPow, List.append_assoc]
            rw [this, List.append_assoc, List.getElem?_append_right (by omega),
                List.getElem?_append_left (by omega)]
            simp [j, L]
          have hV_j : V[j]? = v[idx]? := by
            rw [List.getElem?_append_right (by omega)]
            simp [j, L]
          rw [List.getElem?_eq_getElem hj_lt_U] at hU_j
          rw [List.getElem?_eq_getElem hj_lt_V] at hV_j
          exact hdig_lt _ _ hU_j.symm hV_j.symm
        have hUj_le_rot : ((digit (U[j]'hj_lt_U) : ℝ) / (b : ℝ)) < (rotVal b digit U hU_ne j : ℝ) := by
          have hsh1 := rotVal_shift b hb2 digit U hU_ne j 1
          have hsingle : cycSlice U hU_ne j 1 = [U[j]'hj_lt_U] := by
            simp [cycSlice, Nat.mod_eq_of_lt hj_lt_U, List.range_one]
          rw [hsingle] at hsh1
          have hbv : baseVal b digit [U[j]'hj_lt_U] = (digit (U[j]'hj_lt_U) : ℚ) / (b : ℚ) := by
            simp [baseVal]
          rw [hbv] at hsh1
          have hpos_next : (0 : ℚ) < rotVal b digit U hU_ne (j + 1) :=
            (rotVal_bounds b hb4 digit U hU_ne hU_dig (j + 1)).1
          have hbposQ : (0 : ℚ) < (b : ℚ) := by exact_mod_cast (show 0 < b by omega)
          have hinv_pos : (0 : ℚ) < ((b : ℚ)⁻¹) ^ 1 := by
            simp [inv_pos.mpr hbposQ]
          have hQ : (digit (U[j]'hj_lt_U) : ℚ) / (b : ℚ) < rotVal b digit U hU_ne j := by
            nlinarith
          have hR := Rat.cast_lt (K := ℝ).mpr hQ
          simpa using hR
        have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
        have h1 : ((digit (V[j]'hj_lt_V) : ℝ) + (wordAff b digit (cycSlice V hV_ne (j + 1) (s - j - 1))).evalReal z) / (b : ℝ) <
            ((digit (U[j]'hj_lt_U) : ℝ)) / (b : ℝ) := by
          rw [div_lt_div_iff_of_pos_right hbR]
          have hnat : (digit (V[j]'hj_lt_V) : ℝ) + 1 ≤ (digit (U[j]'hj_lt_U) : ℝ) := by
            exact_mod_cast hVj_lt_Uj
          linarith
        exact lt_trans h1 hUj_le_rot
      rw [hsplit_V, wordAff_append b hb0, AffMonoid.evalReal_mul]
      have hstep := AffMonoid.evalReal_strictMono (by omega) (wordAff b digit (cycSlice U hU_ne 0 j)) htail_lt
      have hF0_j : (wordAff b digit (cycSlice U hU_ne 0 j)).evalReal (rotVal b digit U hU_ne j : ℝ) =
          (rotVal b digit U hU_ne 0 : ℝ) := by
        have hsh := rotVal_shift b hb2 digit U hU_ne 0 j
        rw [Nat.zero_add] at hsh
        simp only [AffMonoid.evalReal, wordAff, cycSlice_length]
        have hR := congrArg ((↑) : ℚ → ℝ) hsh.symm
        simpa using hR
      rw [hF0_j] at hstep
      exact lt_trans hstep hy_gt_F0
  -- Both [U] and [V] strictly decrease y!
  have hU_y_lt : (wordAff b digit U).evalReal y < y := by
    have hsh := rotVal_shift b hb2 digit U hU_ne 0 U.length
    rw [Nat.zero_add, cycSlice_period, ← rotVal_mod b digit U hU_ne U.length, Nat.mod_self] at hsh
    have hfixed : (wordAff b digit U).evalReal (rotVal b digit U hU_ne 0 : ℝ) =
        (rotVal b digit U hU_ne 0 : ℝ) := by
      simp only [AffMonoid.evalReal, wordAff]
      have hR := congrArg ((↑) : ℚ → ℝ) hsh.symm
      simpa using hR
    have hslope_lt1 : ((b : ℝ)⁻¹) ^ U.length < 1 :=
      pow_lt_one₀ (inv_nonneg.mpr (Nat.cast_nonneg b))
        (inv_lt_one_of_one_lt₀ (by exact_mod_cast (show 1 < b by omega))) (by omega)
    simp only [AffMonoid.evalReal, wordAff] at hfixed ⊢
    nlinarith
  have hV_y_lt : (wordAff b digit V).evalReal y < y := by
    have hFV_lt_F0 : (rotVal b digit V hV_ne 0 : ℝ) < (rotVal b digit U hU_ne 0 : ℝ) := by
      let j := L + idx
      have hj_lt_V : j < V.length := by omega
      have hj_lt_U : j < U.length := by omega
      have hshV := rotVal_shift b hb2 digit V hV_ne 0 j
      have hshU := rotVal_shift b hb2 digit U hU_ne 0 j
      rw [Nat.zero_add] at hshV hshU
      have hagree : cycSlice V hV_ne 0 j = cycSlice U hU_ne 0 j := by
        apply List.ext_getElem?
        intro k
        by_cases hk : k < j
        · rw [cycSlice_getElem? V hV_ne 0 j k hk, cycSlice_getElem? U hU_ne 0 j k hk,
              ← List.getElem?_eq_getElem (Nat.mod_lt _ (List.length_pos_of_ne_nil hV_ne)),
              ← List.getElem?_eq_getElem (Nat.mod_lt _ (List.length_pos_of_ne_nil hU_ne)),
              Nat.zero_add, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
          by_cases hkL : k < L
          · have h1 : U[k]? = u[k]? := by
              have : U = u ++ (wordPow u 2 ++ v) := by simp [U, wordPow, List.append_assoc]
              rw [this, List.getElem?_append_left hkL]
            have h2 : V[k]? = u[k]? := List.getElem?_append_left hkL
            rw [h1, h2]
          · have hk2 : k - L < idx := by omega
            have h1 : U[k]? = u[k - L]? := by
              have : U = u ++ u ++ (u ++ v) := by simp [U, wordPow, List.append_assoc]
              rw [this, List.append_assoc, List.getElem?_append_right (by omega),
                  List.getElem?_append_left (by omega)]
            have h2 : V[k]? = v[k - L]? := List.getElem?_append_right (by omega)
            rw [h1, h2, hpre_uv (k - L) hk2]
        · rw [List.getElem?_eq_none (by rw [cycSlice_length]; omega),
              List.getElem?_eq_none (by rw [cycSlice_length]; omega)]
      have hshV1 := rotVal_shift b hb2 digit V hV_ne j 1
      have hshU1 := rotVal_shift b hb2 digit U hU_ne j 1
      have hsV1 : cycSlice V hV_ne j 1 = [V[j]'hj_lt_V] := by simp [cycSlice, Nat.mod_eq_of_lt hj_lt_V, List.range_one]
      have hsU1 : cycSlice U hU_ne j 1 = [U[j]'hj_lt_U] := by simp [cycSlice, Nat.mod_eq_of_lt hj_lt_U, List.range_one]
      rw [hsV1] at hshV1
      rw [hsU1] at hshU1
      have hVj_lt_Uj : digit (V[j]'hj_lt_V) < digit (U[j]'hj_lt_U) := by
        have hU_j : U[j]? = u[idx]? := by
          have : U = u ++ u ++ (u ++ v) := by simp [U, wordPow, List.append_assoc]
          rw [this, List.append_assoc, List.getElem?_append_right (by omega),
              List.getElem?_append_left (by omega)]
          simp [j, L]
        have hV_j : V[j]? = v[idx]? := by
          rw [List.getElem?_append_right (by omega)]; simp [j, L]
        rw [List.getElem?_eq_getElem hj_lt_U] at hU_j
        rw [List.getElem?_eq_getElem hj_lt_V] at hV_j
        exact hdig_lt _ _ hU_j.symm hV_j.symm
      have hrot_j_lt : rotVal b digit V hV_ne j < rotVal b digit U hU_ne j := by
        have hbpos : (0 : ℚ) < (b : ℚ) := by exact_mod_cast (show 0 < b by omega)
        have hV1_lt : rotVal b digit V hV_ne (j + 1) < 1 :=
          (rotVal_bounds b hb4 digit V hV_ne hV_dig (j + 1)).2
        have hU1_pos : 0 < rotVal b digit U hU_ne (j + 1) :=
          (rotVal_bounds b hb4 digit U hU_ne hU_dig (j + 1)).1
        have hnat : (digit (V[j]'hj_lt_V) : ℚ) + 1 ≤ (digit (U[j]'hj_lt_U) : ℚ) := by
          exact_mod_cast hVj_lt_Uj
        simp only [baseVal, add_zero, pow_one] at hshV1 hshU1
        rw [hshV1, hshU1]
        have hinv : (b : ℚ)⁻¹ > 0 := inv_pos.mpr hbpos
        have : (digit (V[j]'hj_lt_V) : ℚ) / (b : ℚ) + (b : ℚ)⁻¹ * rotVal b digit V hV_ne (j + 1) =
            ((digit (V[j]'hj_lt_V) : ℚ) + rotVal b digit V hV_ne (j + 1)) / (b : ℚ) := by ring
        have h2 : (digit (U[j]'hj_lt_U) : ℚ) / (b : ℚ) + (b : ℚ)⁻¹ * rotVal b digit U hU_ne (j + 1) =
            ((digit (U[j]'hj_lt_U) : ℚ) + rotVal b digit U hU_ne (j + 1)) / (b : ℚ) := by ring
        rw [this, h2, div_lt_div_iff_of_pos_right hbpos]
        linarith
      have hQ : rotVal b digit V hV_ne 0 < rotVal b digit U hU_ne 0 := by
        rw [hshV, hshU, hagree]
        have hpos : (0 : ℚ) < ((b : ℚ)⁻¹) ^ j := pow_pos (inv_pos.mpr (by exact_mod_cast (show 0 < b by omega))) j
        nlinarith
      exact_mod_cast hQ
    have hsh := rotVal_shift b hb2 digit V hV_ne 0 V.length
    rw [Nat.zero_add, cycSlice_period, ← rotVal_mod b digit V hV_ne V.length, Nat.mod_self] at hsh
    have hfixed : (wordAff b digit V).evalReal (rotVal b digit V hV_ne 0 : ℝ) =
        (rotVal b digit V hV_ne 0 : ℝ) := by
      simp only [AffMonoid.evalReal, wordAff]
      have hR := congrArg ((↑) : ℚ → ℝ) hsh.symm
      simpa using hR
    have hslope_lt1 : ((b : ℝ)⁻¹) ^ V.length < 1 :=
      pow_lt_one₀ (inv_nonneg.mpr (Nat.cast_nonneg b))
        (inv_lt_one_of_one_lt₀ (by exact_mod_cast (show 1 < b by omega))) (by omega)
    have hFV_lt_y : (rotVal b digit V hV_ne 0 : ℝ) < y := lt_trans hFV_lt_F0 hy_gt_F0
    simp only [AffMonoid.evalReal, wordAff] at hfixed ⊢
    nlinarith
  -- Step 10: Choose f maximizing f(y) across all supports of A_i, B_i!
  let suppAll : Finset (AffMonoid b) :=
    Finset.univ.biUnion fun i : Fin n => (A_sol i).coeff.support ∪ (B_sol i).coeff.support
  have hsuppAll_ne : suppAll.Nonempty := by
    rcases hAB_ne with ⟨i, hi | hi⟩
    · rcases Finsupp.support_nonempty_iff.mpr (coeff_ne_zero_of_ne_zero hi) with ⟨f, hf⟩
      exact ⟨f, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_union_left _ hf⟩⟩
    · rcases Finsupp.support_nonempty_iff.mpr (coeff_ne_zero_of_ne_zero hi) with ⟨f, hf⟩
      exact ⟨f, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_union_right _ hf⟩⟩
  rcases Finset.exists_max_image suppAll (fun f => f.evalReal y) hsuppAll_ne with
    ⟨fMax, hfMax_mem, hfMax_ge⟩
  -- For every i, (A_sol i).coeff fMax = (B_sol i).coeff fMax!
  have hAB_fMax_eq : ∀ i : Fin n, (A_sol i).coeff fMax = (B_sol i).coeff fMax := by
    intro i
    have heq := congrArg (fun F : MonoidAlgebra ℚ (AffMonoid b) => F.coeff fMax) (hrow_eq i)
    simp only [mul_sub, mul_one, MonoidAlgebra.coeff_sub, FunLike.coe_sub, Pi.sub_apply] at heq
    have hAU_zero : (A_sol i * ofWord b digit U).coeff fMax = 0 := by
      rw [ofWord, coeff_mul_single_one_eq]
      apply Finset.sum_eq_zero; intro f hf
      split_ifs with h1
      · exfalso
        have hf_in : f ∈ suppAll := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_union_left _ hf⟩
        have hlt : (f * wordAff b digit U).evalReal y < fMax.evalReal y := by
          rw [AffMonoid.evalReal_mul]
          exact lt_of_lt_of_le (AffMonoid.evalReal_strictMono (by omega) f hU_y_lt) (hfMax_ge f hf_in)
        rw [h1] at hlt
        exact lt_irrefl _ hlt
      · rfl
    have hBV_zero : (B_sol i * ofWord b digit V).coeff fMax = 0 := by
      rw [ofWord, coeff_mul_single_one_eq]
      apply Finset.sum_eq_zero; intro f hf
      split_ifs with h1
      · exfalso
        have hf_in : f ∈ suppAll := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_union_right _ hf⟩
        have hlt : (f * wordAff b digit V).evalReal y < fMax.evalReal y := by
          rw [AffMonoid.evalReal_mul]
          exact lt_of_lt_of_le (AffMonoid.evalReal_strictMono (by omega) f hV_y_lt) (hfMax_ge f hf_in)
        rw [h1] at hlt
        exact lt_irrefl _ hlt
      · rfl
    linarith
  -- Pick row i₀ where (A_sol i₀).coeff fMax ≠ 0!
  rcases Finset.mem_biUnion.mp hfMax_mem with ⟨i₀, _, hi₀⟩
  have hAi₀_ne : (A_sol i₀).coeff fMax ≠ 0 := by
    rcases Finset.mem_union.mp hi₀ with hA | hB
    · exact Finsupp.mem_support_iff.mp hA
    · rw [hAB_fMax_eq i₀]; exact Finsupp.mem_support_iff.mp hB
  -- Multiply column xMark i₀ on the right by [ℓ] where ℓ is the proper prefix of xMark i₀ before p!
  let xStar := xMark i₀
  let ℓ := cycSlice U hU_ne (tMark i₀) (p - tMark i₀)
  have hℓ_len : ℓ.length = p - tMark i₀ := cycSlice_length _ _ _ _
  have hℓ_lt_x : ℓ.length < xStar.length := by
    rw [hℓ_len, hxMark_len]; have := htMark_le i₀; have := htMark_lt i₀; omega
  have hℓ_prefix : ∀ (W : List α) (hW : W ≠ []) (t m : ℕ),
      cycSlice W hW t m = xStar →
      cycSlice W hW 0 t ++ ℓ = cycSlice W hW 0 (t + ℓ.length) := by
    intro W hW t m hslice
    have hm_eq : m = xStar.length := by rw [← hslice, cycSlice_length]
    have hℓ_sub : ℓ = xStar.take ℓ.length := by
      apply List.ext_getElem
      · simp [le_of_lt hℓ_lt_x]
      · intro k hk₁ hk₂
        have hk_lt : k < p - tMark i₀ := by simpa [hℓ_len] using hk₁
        have hk_x : k < nextLenU i₀ (tMark i₀) := by rw [← hxMark_len]; exact lt_trans (by simpa [hℓ_len] using hk₁) hℓ_lt_x
        rw [List.getElem_take]
        rw [cycSlice_getElem U hU_ne (tMark i₀) (p - tMark i₀) k hk_lt,
            cycSlice_getElem U hU_ne (tMark i₀) (nextLenU i₀ (tMark i₀)) k hk_x]
    have htake : (cycSlice W hW t m).take ℓ.length = cycSlice W hW t ℓ.length := by
      apply List.ext_getElem
      · simp [cycSlice_length, hm_eq, le_of_lt hℓ_lt_x]
      · intro k hk₁ hk₂
        have hk_lt : k < ℓ.length := by simpa [cycSlice_length] using hk₂
        rw [List.getElem_take, cycSlice_getElem W hW t m k (by omega), cycSlice_getElem W hW t ℓ.length k hk_lt]
    calc cycSlice W hW 0 t ++ ℓ
        = cycSlice W hW 0 t ++ xStar.take ℓ.length := congrArg (cycSlice W hW 0 t ++ ·) hℓ_sub
      _ = cycSlice W hW 0 t ++ (cycSlice W hW t m).take ℓ.length := by rw [hslice]
      _ = cycSlice W hW 0 t ++ cycSlice W hW t ℓ.length := by rw [htake]
      _ = cycSlice W hW 0 t ++ cycSlice W hW (0 + t) ℓ.length := by simp
      _ = cycSlice W hW 0 (t + ℓ.length) := (cycSlice_add W hW 0 t ℓ.length).symm
  have hcol_mul :
      (∑ i : Fin n, A_sol i * PU i xStar) * ofWord b digit ℓ =
      (∑ i : Fin n, B_sol i * PV i xStar) * ofWord b digit ℓ := by
    rw [hcol_all xStar (hxMark_mem i₀)]
  -- Look at the coefficient of fMax * gMark on both sides!
  have hcoeff := congrArg (fun F : MonoidAlgebra ℚ (AffMonoid b) => F.coeff (fMax * gMark)) hcol_mul
  have hexpand_PV : ∀ i : Fin n,
      B_sol i * PV i xStar * ofWord b digit ℓ =
        ∑ t ∈ (BV i).filter (fun t => cycSlice V hV_ne t (nextLenV i t) = xStar),
          B_sol i * (ofWord b digit (cycSlice V hV_ne 0 t) * ofWord b digit ℓ) := by
    intro i
    rw [mul_assoc]
    conv_lhs =>
      arg 2
      dsimp only [PV]
      rw [Finset.sum_mul]
    rw [Finset.mul_sum]
  have hexpand_PU : ∀ i : Fin n,
      A_sol i * PU i xStar * ofWord b digit ℓ =
        ∑ t ∈ (BU i).filter (fun t => cycSlice U hU_ne t (nextLenU i t) = xStar),
          A_sol i * (ofWord b digit (cycSlice U hU_ne 0 t) * ofWord b digit ℓ) := by
    intro i
    rw [mul_assoc]
    conv_lhs =>
      arg 2
      dsimp only [PU]
      rw [Finset.sum_mul]
    rw [Finset.mul_sum]
  -- RHS coefficient is 0!
  have hRHS_zero : ((∑ i : Fin n, B_sol i * PV i xStar) * ofWord b digit ℓ).coeff (fMax * gMark) = 0 := by
    rw [Finset.sum_mul, coeff_finset_sum]
    apply Finset.sum_eq_zero; intro i _
    rw [hexpand_PV i, coeff_finset_sum]
    apply Finset.sum_eq_zero; intro t ht
    rw [← ofWord_append b hb0, hℓ_prefix V hV_ne t (nextLenV i t) (Finset.mem_filter.mp ht).2]
    rw [ofWord, coeff_mul_single_one_eq]
    apply Finset.sum_eq_zero; intro f hf
    split_ifs with h1
    · exfalso
      have hf_in : f ∈ suppAll := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_union_right _ hf⟩
      have hlt : (f * wordAff b digit (cycSlice V hV_ne 0 (t + ℓ.length))).evalReal z <
          (fMax * gMark).evalReal z := by
        rw [AffMonoid.evalReal_mul, AffMonoid.evalReal_mul]
        exact lt_of_lt_of_le (AffMonoid.evalReal_strictMono (by omega) f (hV_prefix_lt _)) (hfMax_ge f hf_in)
      rw [h1] at hlt
      exact lt_irrefl _ hlt
    · rfl
  -- LHS coefficient is (A_sol i₀).coeff fMax!
  have hLHS_eq : ((∑ i : Fin n, A_sol i * PU i xStar) * ofWord b digit ℓ).coeff (fMax * gMark) =
      (A_sol i₀).coeff fMax := by
    rw [Finset.sum_mul, coeff_finset_sum]
    rw [Finset.sum_eq_single i₀]
    · -- i = i₀: only t = tMark i₀ contributes!
      rw [hexpand_PU i₀, coeff_finset_sum]
      have htMark_in : tMark i₀ ∈ (BU i₀).filter (fun t => cycSlice U hU_ne t (nextLenU i₀ t) = xStar) :=
        Finset.mem_filter.mpr ⟨htMarkB i₀, rfl⟩
      rw [Finset.sum_eq_single (tMark i₀)]
      · rw [← ofWord_append b hb0, hℓ_prefix U hU_ne (tMark i₀) (nextLenU i₀ (tMark i₀)) rfl]
        have hlen_p : tMark i₀ + ℓ.length = p := by rw [hℓ_len]; have := htMark_le i₀; omega
        rw [hlen_p]
        change (A_sol i₀ * MonoidAlgebra.single gMark (1 : ℚ)).coeff (fMax * gMark) = (A_sol i₀).coeff fMax
        rw [coeff_mul_single_one_eq]
        rw [Finset.sum_eq_single fMax]
        · simp
        · intro f _ hne
          split_ifs with h1
          · exfalso
            have heval : f.evalReal y = fMax.evalReal y := by
              have := congrArg (fun m : AffMonoid b => m.evalReal z) h1
              simpa [AffMonoid.evalReal_mul, y] using this
            exact hne (AffMonoid.eq_of_evalReal_eq_irrational hb2 hy_irrat heval)
          · rfl
        · intro hmem; exact (hmem (Finsupp.mem_support_iff.mpr hAi₀_ne)).elim
      · intro t ht hne_t
        rw [← ofWord_append b hb0, hℓ_prefix U hU_ne t (nextLenU i₀ t) (Finset.mem_filter.mp ht).2]
        rw [ofWord, coeff_mul_single_one_eq]
        apply Finset.sum_eq_zero; intro f hf
        split_ifs with h1
        · exfalso
          have ht_ne_p : t + ℓ.length ≠ p := by rw [hℓ_len]; have := htMark_le i₀; omega
          have hlt_y : (wordAff b digit (cycSlice U hU_ne 0 (t + ℓ.length))).evalReal z < y :=
            lt_of_le_of_ne (hU_prefix_le _).1 (fun h => ht_ne_p ((hU_prefix_le _).2.mp h))
          have hf_in : f ∈ suppAll := Finset.mem_biUnion.mpr ⟨i₀, Finset.mem_univ _, Finset.mem_union_left _ hf⟩
          have hlt : (f * wordAff b digit (cycSlice U hU_ne 0 (t + ℓ.length))).evalReal z <
              (fMax * gMark).evalReal z := by
            rw [AffMonoid.evalReal_mul, AffMonoid.evalReal_mul]
            exact lt_of_lt_of_le (AffMonoid.evalReal_strictMono (by omega) f hlt_y) (hfMax_ge f hf_in)
          rw [h1] at hlt
          exact lt_irrefl _ hlt
        · rfl
      · intro h; exact (h htMark_in).elim
    · -- i ≠ i₀: no tile xStar in row i can have t + ℓ.length = p (otherwise row i would also have xMark i = xStar!)
      intro i _ hne_i
      rw [hexpand_PU i, coeff_finset_sum]
      apply Finset.sum_eq_zero; intro t ht
      rw [← ofWord_append b hb0, hℓ_prefix U hU_ne t (nextLenU i t) (Finset.mem_filter.mp ht).2]
      have ht_ne_p : t + ℓ.length ≠ p := by
        intro heq_p
        have htB : t ∈ BU i := (Finset.mem_filter.mp ht).1
        have hslice_eq : cycSlice U hU_ne t (nextLenU i t) = xStar := (Finset.mem_filter.mp ht).2
        have hlen_eq : nextLenU i t = xStar.length := by rw [← hslice_eq, cycSlice_length]
        have ht_le : t ≤ p := by omega
        have ht_lt : p < t + nextLenU i t := by omega
        have ht_eq_mark : t = tMark i := by
          by_contra hne_tm
          rcases lt_or_gt_of_ne hne_tm with hlt | hgt
          · have hmin := (hnextU i t htB).2.2.2.1
            have hroot := (Finset.mem_filter.mp (htMarkB i)).2
            exact hmin (tMark i - t) (by omega) (by have := htMark_le i; omega)
              (by rw [Nat.add_sub_of_le (le_of_lt hlt)]; exact hroot)
          · have hmin := (hnextU i (tMark i) (htMarkB i)).2.2.2.1
            have hroot := (Finset.mem_filter.mp htB).2
            exact hmin (t - tMark i) (by omega) (by have := htMark_lt i; omega)
              (by rw [Nat.add_sub_of_le (le_of_lt hgt)]; exact hroot)
        rw [ht_eq_mark] at hslice_eq
        exact hne_i (hxMark_inj hslice_eq)
      rw [ofWord, coeff_mul_single_one_eq]
      apply Finset.sum_eq_zero; intro f hf
      split_ifs with h1
      · exfalso
        have hlt_y : (wordAff b digit (cycSlice U hU_ne 0 (t + ℓ.length))).evalReal z < y :=
          lt_of_le_of_ne (hU_prefix_le _).1 (fun h => ht_ne_p ((hU_prefix_le _).2.mp h))
        have hf_in : f ∈ suppAll := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_union_left _ hf⟩
        have hlt : (f * wordAff b digit (cycSlice U hU_ne 0 (t + ℓ.length))).evalReal z <
            (fMax * gMark).evalReal z := by
          rw [AffMonoid.evalReal_mul, AffMonoid.evalReal_mul]
          exact lt_of_lt_of_le (AffMonoid.evalReal_strictMono (by omega) f hlt_y) (hfMax_ge f hf_in)
        rw [h1] at hlt
        exact lt_irrefl _ hlt
      · rfl
    · intro h; exact (h (Finset.mem_univ i₀)).elim
  rw [hLHS_eq, hRHS_zero] at hcoeff
  exact hAi₀_ne hcoeff

end GroupsOfCodesQuestion5
