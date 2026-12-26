module

public import DecidingAbstractFreenessFull.CodimensionOne
public import DecidingAbstractFreenessFull.CyclePresentation
public import Mathlib.Tactic

@[expose] public section

set_option autoImplicit false

/-!
# Binary Quadratic Classification, Presentations, Filtered Hilbert Series, and FP Decider

This file formalizes the complete classification of finitely generated subalgebras
`R = K⟨Y⟩ ⊆ K⟨x, y⟩` with generators of degree at most `2` over any field `K`:
1. `binary_quad_classification_with_free_basis`: every such `R` falls into one of three mutually exclusive
   classes:
   - Free (`IsFreeFinAlgSubalgebra R`, `IsFinitelyPresentedAlg K R`, and a filtered
     free basis with `p` degree-one and `q` degree-two generators, giving
     `H_R(t) * (1 - p t - q t²) = 1`),
   - 3-generator exceptional `K⟨x, (x + α)y, y(x + β)⟩` (nonfree, 1-relation finitely
     presented, `H_R(t) * (1 - t - 2 t² + t³) = 1`),
   - 4-generator exceptional `K⟨x, (x + α)y, y(x + β), y² + γy⟩` (nonfree, non-finitely-presented
     via overlap-free confluence, `H_R(t) = (1 - 2t)⁻¹ - t(1 - 2t²)⁻¹`).
2. `rational_filteredHilbert_deg_two_two_letter`: `filteredHilbertSeries R` is rational.
3. `computable_decider_fp_deg_two_two_letter` & `decidable_fp_deg_two_two_letter`: finite
   presentability is decidable over any effective field `K` (`BoundedDegInput K 2`).
4. `monomial_four_gen_nonfp_rational`: explicit corollary for `K⟨x, xy, yx, y²⟩`.
-/

namespace DecidingAbstractFreenessFull

open Encodable Denumerable

/-! ### 1. General Algebraic, Rationality, and Basis-Change Helpers -/

section GeneralHelpers

lemma isFinitelyPresentedAlg_of_isFreeFinAlgSubalgebra {K A : Type*} [Field K]
    (R : Subalgebra K (FreeAlgebra K A)) (hfree : IsFreeFinAlgSubalgebra R) :
    IsFinitelyPresentedAlg K R := by
  rcases hfree with ⟨n, ⟨e⟩⟩
  have hfp_free : IsFinitelyPresentedAlg K (FreeAlgebra K (Fin n)) := by
    refine ⟨n, AlgHom.id K (FreeAlgebra K (Fin n)), Function.surjective_id, ∅, ?_⟩
    apply le_antisymm
    · intro x hx
      rw [TwoSidedIdeal.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.id_apply] at hx
      subst hx
      exact TwoSidedIdeal.zero_mem _
    · rw [TwoSidedIdeal.span_le]
      simp
  exact IsFinitelyPresentedAlg.of_algEquiv e.symm hfp_free

lemma isRationalSeries_of_mul_poly {F : PowerSeries ℚ} (P Q : Polynomial ℚ)
    (hQ0 : Q.coeff 0 ≠ 0) (h : F * (Q : PowerSeries ℚ) = (P : PowerSeries ℚ)) :
    IsRationalSeries F :=
  ⟨P, Q, hQ0, by rw [mul_comm, h]⟩

lemma isRationalSeries_free_degOne_degTwo {F : PowerSeries ℚ} (p q : ℕ)
    (h : F * (1 - (p : PowerSeries ℚ) * PowerSeries.X - (q : PowerSeries ℚ) * PowerSeries.X ^ 2) = 1) :
    IsRationalSeries F := by
  let Q : Polynomial ℚ := 1 - (p : Polynomial ℚ) * Polynomial.X - (q : Polynomial ℚ) * Polynomial.X ^ 2
  have hQ0 : Q.coeff 0 ≠ 0 := by simp [Q]
  have hQ_coe : (Q : PowerSeries ℚ) =
      1 - (p : PowerSeries ℚ) * PowerSeries.X - (q : PowerSeries ℚ) * PowerSeries.X ^ 2 := by
    have hX : Polynomial.coeToPowerSeries.ringHom (Polynomial.X : Polynomial ℚ) = PowerSeries.X :=
      Polynomial.coe_X
    change Polynomial.coeToPowerSeries.ringHom Q = _
    simp only [Q, map_sub, map_mul, map_pow, map_natCast, map_one, hX]
  refine isRationalSeries_of_mul_poly 1 Q hQ0 ?_
  rw [hQ_coe, h, Polynomial.coe_one]

lemma isRationalSeries_three_gen {F : PowerSeries ℚ}
    (h : F * (1 - PowerSeries.X - 2 * PowerSeries.X ^ 2 + PowerSeries.X ^ 3) = 1) :
    IsRationalSeries F := by
  let Q : Polynomial ℚ := 1 - Polynomial.X - 2 * Polynomial.X ^ 2 + Polynomial.X ^ 3
  have hQ0 : Q.coeff 0 ≠ 0 := by simp [Q]
  have hQ_coe : (Q : PowerSeries ℚ) =
      1 - PowerSeries.X - 2 * PowerSeries.X ^ 2 + PowerSeries.X ^ 3 := by
    have hX : Polynomial.coeToPowerSeries.ringHom (Polynomial.X : Polynomial ℚ) = PowerSeries.X :=
      Polynomial.coe_X
    change Polynomial.coeToPowerSeries.ringHom Q = _
    simp only [Q, map_sub, map_add, map_mul, map_pow, map_one, map_ofNat, hX]
  refine isRationalSeries_of_mul_poly 1 Q hQ0 ?_
  rw [hQ_coe, h, Polynomial.coe_one]

lemma isRationalSeries_four_gen {F : PowerSeries ℚ}
    (h : F * ((1 - 2 * PowerSeries.X) * (1 - 2 * PowerSeries.X ^ 2)) =
      (1 - 2 * PowerSeries.X ^ 2) - PowerSeries.X * (1 - 2 * PowerSeries.X)) :
    IsRationalSeries F := by
  let P : Polynomial ℚ := (1 - 2 * Polynomial.X ^ 2) - Polynomial.X * (1 - 2 * Polynomial.X)
  let Q : Polynomial ℚ := (1 - 2 * Polynomial.X) * (1 - 2 * Polynomial.X ^ 2)
  have hQ0 : Q.coeff 0 ≠ 0 := by simp [Q]
  have hX : Polynomial.coeToPowerSeries.ringHom (Polynomial.X : Polynomial ℚ) = PowerSeries.X :=
    Polynomial.coe_X
  have hP_coe : (P : PowerSeries ℚ) =
      (1 - 2 * PowerSeries.X ^ 2) - PowerSeries.X * (1 - 2 * PowerSeries.X) := by
    change Polynomial.coeToPowerSeries.ringHom P = _
    simp only [P, map_sub, map_mul, map_pow, map_one, map_ofNat, hX]
  have hQ_coe : (Q : PowerSeries ℚ) =
      (1 - 2 * PowerSeries.X) * (1 - 2 * PowerSeries.X ^ 2) := by
    change Polynomial.coeToPowerSeries.ringHom Q = _
    simp only [Q, map_sub, map_mul, map_pow, map_one, map_ofNat, hX]
  refine isRationalSeries_of_mul_poly P Q hQ0 ?_
  rw [hP_coe, hQ_coe, h]

lemma polyDeg_basisChangeEquiv_symm {K : Type*} [Field K] (col_lin : ℕ) (c₀ : K) :
    ∀ f : FreeAlgebra K (Fin 2), polyDeg ((basisChangeEquiv col_lin c₀).symm f) = polyDeg f := by
  refine polyDeg_map_eq_of_degOne_equiv (basisChangeEquiv col_lin c₀).symm ?_ ?_
  · intro a
    dsimp only [basisChangeEquiv]
    split_ifs
    · simp only [AlgEquiv.ofAlgHom_symm_apply, FreeAlgebra.lift_ι_apply]
      fin_cases a
      · simp [polyDeg_ι_le]
      · refine (polyDeg_sub_le _ _).trans (max_le (polyDeg_ι_le _) ?_)
        exact (polyDeg_smul_le _ _).trans (polyDeg_ι_le _)
    · simp [polyDeg_ι_le]
  · intro b
    dsimp only [basisChangeEquiv]
    split_ifs
    · simp only [AlgEquiv.symm_symm, AlgEquiv.ofAlgHom_apply, FreeAlgebra.lift_ι_apply]
      fin_cases b
      · refine (polyDeg_add_le _ _).trans (max_le (polyDeg_ι_le _) ?_)
        exact (polyDeg_smul_le _ _).trans (polyDeg_ι_le _)
      · simp [polyDeg_ι_le]
    · simp [polyDeg_ι_le]

lemma one_relation_of_algEquiv {K R₁ R₂ : Type*} [Field K] [Ring R₁] [Ring R₂]
    [Algebra K R₁] [Algebra K R₂] (e : R₁ ≃ₐ[K] R₂)
    (h : ∃ (f : FreeAlgebra K (Fin 3) →ₐ[K] R₁) (rel : FreeAlgebra K (Fin 3)),
      Function.Surjective f ∧ TwoSidedIdeal.ker f.toRingHom = TwoSidedIdeal.span {rel}) :
    ∃ (f : FreeAlgebra K (Fin 3) →ₐ[K] R₂) (rel : FreeAlgebra K (Fin 3)),
      Function.Surjective f ∧ TwoSidedIdeal.ker f.toRingHom = TwoSidedIdeal.span {rel} := by
  rcases h with ⟨f, rel, hf, hker⟩
  refine ⟨e.toAlgHom.comp f, rel, e.surjective.comp hf, ?_⟩
  have hkeq : TwoSidedIdeal.ker (e.toAlgHom.comp f).toRingHom = TwoSidedIdeal.ker f.toRingHom := by
    ext x
    simp only [TwoSidedIdeal.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      AlgHom.coe_comp, Function.comp_apply]
    exact e.map_eq_zero_iff
  rw [hkeq, hker]

lemma isHomogeneous_evalWord {K A : Type*} [Field K] (w : List A) :
    IsHomogeneous (evalWord (K := K) w) := by
  refine ⟨w.length, fun q hq => ?_⟩
  rw [mem_support_toMA_iff] at hq
  change coeff (FreeMonoid.toList q) (evalWord (K := K) w) ≠ 0 at hq
  rw [coeff_evalWord] at hq
  split_ifs at hq with heq
  · exact heq.symm ▸ rfl
  · exact absurd rfl hq

lemma finrank_filteredSubmodule_of_red {K : Type*} [Field K] {m : ℕ}
    (R : Subalgebra K (FreeAlgebra K (Fin 2)))
    (Φ : FreeAlgebra K (Fin m) →ₐ[K] R)
    (hsurj : Function.Surjective Φ)
    (isRed : List (Fin m) → Bool) (weight : List (Fin m) → ℕ)
    (hdeg : ∀ w : List (Fin m), polyDeg (Φ (evalWord w)).1 = weight w)
    (hred_poly : ∀ f : FreeAlgebra K (Fin m),
      ∃ (S : Finset (List (Fin m))) (c_fn : List (Fin m) → K),
        (∀ u ∈ S, isRed u = true) ∧ (∀ u ∈ S, c_fn u ≠ 0) ∧
        Φ (f - ∑ u ∈ S, c_fn u • evalWord u) = 0)
    (hlin : ∀ (S : Finset (List (Fin m))) (c_fn : List (Fin m) → K),
      S.Nonempty → (∀ w ∈ S, isRed w = true) → (∀ w ∈ S, c_fn w ≠ 0) →
      let z := ∑ w ∈ S, c_fn w • (Φ (evalWord w)).1
      z ≠ 0 ∧ ∀ n : ℕ, polyDeg z ≤ n → ∀ w ∈ S, weight w ≤ n)
    (hfin : ∀ n : ℕ, Finite { w : List (Fin m) // isRed w = true ∧ weight w ≤ n })
    (n : ℕ) :
    Module.finrank K (filteredSubmodule R n) =
      Nat.card { w : List (Fin m) // isRed w = true ∧ weight w ≤ n } := by
  classical
  have _ := hfin n
  let v : { w : List (Fin m) // isRed w = true ∧ weight w ≤ n } → filteredSubmodule R n :=
    fun w => ⟨Φ (evalWord w.1), by
      change polyDeg (Φ (evalWord w.1)).1 ≤ n
      rw [hdeg w.1]
      exact w.2.2⟩
  have hcoe_v_sum : ∀ {α : Type _} (T : Finset α)
      (g : α → { w : List (Fin m) // isRed w = true ∧ weight w ≤ n }) (f : α → K),
      (∑ x ∈ T, f x • v (g x)).1.1 = ∑ x ∈ T, f x • (Φ (evalWord (g x).1)).1 := by
    intro α T g f
    induction T using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact congrArg₂ (· + ·) rfl ih
  have hv_indep : LinearIndependent K v := by
    rw [linearIndependent_iff'ₛ]
    intro S g_fn h_fn hsum i hi
    by_contra hci
    let d_fn : { w : List (Fin m) // isRed w = true ∧ weight w ≤ n } → K :=
      fun w => g_fn w - h_fn w
    have hdi : d_fn i ≠ 0 := sub_ne_zero.mpr hci
    let S' : Finset { w : List (Fin m) // isRed w = true ∧ weight w ≤ n } :=
      S.filter (fun w => d_fn w ≠ 0)
    have hS'_sub : S' ⊆ S := Finset.filter_subset _ S
    have hi' : i ∈ S' := Finset.mem_filter.mpr ⟨hi, hdi⟩
    have hsum_raw : ∑ w ∈ S', d_fn w • (Φ (evalWord w.1)).1 = 0 := by
      have hcoe_g := hcoe_v_sum S id g_fn
      have hcoe_h := hcoe_v_sum S id h_fn
      dsimp only [id] at hcoe_g hcoe_h
      have hcoe_eq : ∑ w ∈ S, g_fn w • (Φ (evalWord w.1)).1 =
          ∑ w ∈ S, h_fn w • (Φ (evalWord w.1)).1 := by
        rw [← hcoe_g, ← hcoe_h, hsum]
      have hd : ∀ w, d_fn w • (Φ (evalWord w.1)).1 =
          g_fn w • (Φ (evalWord w.1)).1 - h_fn w • (Φ (evalWord w.1)).1 := by
        intro w
        apply eq_sub_of_add_eq
        rw [← add_smul]
        simp [d_fn]
      have hfull : ∑ w ∈ S, d_fn w • (Φ (evalWord w.1)).1 = 0 := by
        simp only [hd, Finset.sum_sub_distrib, hcoe_eq, sub_self]
      rw [← hfull]
      refine Finset.sum_subset hS'_sub fun w hw hnot => ?_
      have hc0 : d_fn w = 0 := not_not.mp fun hne => hnot (Finset.mem_filter.mpr ⟨hw, hne⟩)
      rw [hc0, zero_smul]
    let S_list : Finset (List (Fin m)) := S'.image Subtype.val
    let c_list : List (Fin m) → K := fun u =>
      if h : isRed u = true ∧ weight u ≤ n then d_fn ⟨u, h⟩ else 0
    have hsum_list : ∑ u ∈ S_list, c_list u • (Φ (evalWord u)).1 = 0 := by
      rw [← hsum_raw]
      dsimp only [S_list]
      rw [Finset.sum_image (fun a _ b _ h => Subtype.ext h)]
      refine Finset.sum_congr rfl fun w _ => ?_
      dsimp only [c_list]
      rw [dite_eq_left w.2]
    refine (hlin S_list c_list ⟨i.1, Finset.mem_image_of_mem _ hi'⟩ ?_ ?_).1 hsum_list
    · rintro u hu
      obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hu
      exact w.2.1
    · intro u hu
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hu
      dsimp only [c_list]
      rw [dite_eq_left w.2]
      exact (Finset.mem_filter.mp hw).2
  have hv_span : Submodule.span K (Set.range v) = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨r, hr_deg⟩ _
    obtain ⟨f, rfl⟩ := hsurj r
    obtain ⟨S, c_fn, hSred, hSnz, hΦ_diff⟩ := hred_poly f
    have hΦ_eq : Φ f = ∑ u ∈ S, c_fn u • Φ (evalWord u) := by
      have hsum_map : Φ (∑ u ∈ S, c_fn u • evalWord u) = ∑ u ∈ S, c_fn u • Φ (evalWord u) := by
        simp only [map_sum, map_smul]
      have : f = (f - ∑ u ∈ S, c_fn u • evalWord u) + ∑ u ∈ S, c_fn u • evalWord u := by abel
      conv_lhs => rw [this, map_add, hΦ_diff, zero_add]
      exact hsum_map
    have hweight_le : ∀ u ∈ S, weight u ≤ n := by
      intro u hu
      have hSne : S.Nonempty := ⟨u, hu⟩
      have hval_eq : (Φ f).1 = ∑ u ∈ S, c_fn u • (Φ (evalWord u)).1 := by
        rw [hΦ_eq]
        simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul]
      have hr_deg' : polyDeg (∑ u ∈ S, c_fn u • (Φ (evalWord u)).1) ≤ n := by
        rwa [← hval_eq]
      exact (hlin S c_fn hSne hSred hSnz).2 n hr_deg' u hu
    have hsum_v : (⟨Φ f, hr_deg⟩ : filteredSubmodule R n) =
        ∑ u ∈ S.attach, c_fn u.1 • v ⟨u.1, hSred u.1 u.2, hweight_le u.1 u.2⟩ := by
      apply Subtype.ext
      apply Subtype.ext
      change (Φ f).1 = (∑ u ∈ S.attach, c_fn u.1 • v ⟨u.1, hSred u.1 u.2, hweight_le u.1 u.2⟩).1.1
      rw [hcoe_v_sum S.attach (fun u => ⟨u.1, hSred u.1 u.2, hweight_le u.1 u.2⟩) (fun u => c_fn u.1), hΦ_eq]
      simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul]
      exact (Finset.sum_attach S (fun u => c_fn u • (Φ (evalWord u)).1)).symm
    rw [hsum_v]
    exact Submodule.sum_mem _ fun u _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨u.1, hSred u.1 u.2, hweight_le u.1 u.2⟩, rfl⟩)
  let b : Module.Basis { w : List (Fin m) // isRed w = true ∧ weight w ≤ n } K (filteredSubmodule R n) :=
    Module.Basis.mk hv_indep hv_span.ge
  let _ : Fintype { w : List (Fin m) // isRed w = true ∧ weight w ≤ n } := Fintype.ofFinite _
  rw [Module.finrank_eq_card_basis b, Fintype.card_eq_nat_card]

end GeneralHelpers

/-! ### 2. Three-Generator Exceptional Case (`x, (x+α)y, y(x+β)`) -/

section ThreeGenExceptional

private def w3 : Fin 3 → ℕ
  | 0 => 1
  | 1 => 2
  | 2 => 2

private def weight3 (w : List (Fin 3)) : ℕ := (w.map w3).sum

private lemma weight3_nil : weight3 [] = 0 := rfl
private lemma weight3_cons (a : Fin 3) (w : List (Fin 3)) :
    weight3 (a :: w) = w3 a + weight3 w := rfl
private lemma weight3_append (u v : List (Fin 3)) :
    weight3 (u ++ v) = weight3 u + weight3 v := by
  simp [weight3, List.map_append, List.sum_append]

private lemma w3_pos (a : Fin 3) : 0 < w3 a := by
  fin_cases a <;> decide

private lemma length_le_weight3 (w : List (Fin 3)) : w.length ≤ weight3 w := by
  induction w with
  | nil => simp [weight3]
  | cons a w ih =>
    rw [List.length_cons, weight3_cons]
    have := w3_pos a
    omega

private def base3 (w : List (Fin 3)) : ℕ :=
  w.foldl (fun acc d => 3 * acc + d.1) 0

private lemma base3_append (u v : List (Fin 3)) :
    base3 (u ++ v) = base3 u * 3 ^ v.length + base3 v := by
  have hgen : ∀ (l : List (Fin 3)) (acc : ℕ),
      l.foldl (fun a d => 3 * a + d.1) acc = acc * 3 ^ l.length + base3 l := by
    intro l
    induction l with
    | nil => intro acc; simp [base3]
    | cons x xs ih =>
      intro acc
      simp only [List.foldl_cons, List.length_cons, base3] at ih ⊢
      rw [ih (3 * acc + x.1), ih (3 * 0 + x.1)]
      simp only [mul_zero, zero_add]
      ring
  dsimp only [base3]
  rw [List.foldl_append]
  exact hgen v (base3 u)

private lemma base3_rule_lt (u v : List (Fin 3)) :
    base3 (u ++ [0, 2] ++ v) < base3 (u ++ [1, 0] ++ v) := by
  rw [base3_append, base3_append, base3_append, base3_append]
  have h02 : base3 [0, 2] = 2 := by decide
  have h10 : base3 [1, 0] = 3 := by decide
  rw [h02, h10]
  have hpos : 0 < 3 ^ v.length := pow_pos (by decide) _
  simp only [List.length_cons, List.length_nil]
  nlinarith

private def tok3 : Fin 3 → List (Fin 2)
  | 0 => [0]
  | 1 => [0, 1]
  | 2 => [1, 0]

private def dict3 (w : List (Fin 3)) : List (Fin 2) := (w.map tok3).flatten

private lemma dict3_nil : dict3 [] = [] := rfl
private lemma dict3_cons (a : Fin 3) (w : List (Fin 3)) :
    dict3 (a :: w) = tok3 a ++ dict3 w := rfl

private lemma dict3_length (w : List (Fin 3)) : (dict3 w).length = weight3 w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [dict3_cons, List.length_append, weight3_cons, ih]
    fin_cases a <;> rfl

private def isRed3 : List (Fin 3) → Bool
  | [] => true
  | [_] => true
  | 1 :: 0 :: _ => false
  | _ :: b :: t => isRed3 (b :: t)

private lemma isRed3_tail {a : Fin 3} {t : List (Fin 3)} (h : isRed3 (a :: t) = true) :
    isRed3 t = true := by
  rcases t with _ | ⟨b, t'⟩
  · rfl
  · fin_cases a <;> fin_cases b <;> dsimp <;> simp [isRed3] at h <;> exact h

private lemma dict3_no_lag : ∀ (t₁ t₂ : List (Fin 3)),
    isRed3 t₁ = true → isRed3 (1 :: t₂) = true →
    dict3 t₁ = 1 :: dict3 t₂ → False
  | [], t₂, _, _, heq => by simp [dict3_nil] at heq
  | a :: t₁', t₂, ht₁, ht₂, heq => by
    fin_cases a
    · simp [dict3_cons, tok3] at heq
    · simp [dict3_cons, tok3] at heq
    · simp only [dict3_cons, tok3, List.cons_append, List.nil_append, List.cons.injEq,
        true_and] at heq
      rcases t₂ with _ | ⟨b, t₂'⟩
      · simp [dict3_nil] at heq
      · fin_cases b
        · simp [isRed3] at ht₂
        · simp only [dict3_cons, tok3, List.cons_append, List.nil_append, List.cons.injEq,
            true_and] at heq
          exact dict3_no_lag t₁' t₂' (isRed3_tail ht₁) (isRed3_tail ht₂) heq
        · simp [dict3_cons, tok3] at heq

private lemma dict3_injOn_isRed3 : ∀ {w₁ w₂ : List (Fin 3)},
    isRed3 w₁ = true → isRed3 w₂ = true → dict3 w₁ = dict3 w₂ → w₁ = w₂
  | [], [], _, _, _ => rfl
  | [], a :: t₂, _, _, heq => by
    exfalso
    fin_cases a <;> simp [dict3_nil, dict3_cons, tok3] at heq
  | a :: t₁, [], _, _, heq => by
    exfalso
    fin_cases a <;> simp [dict3_nil, dict3_cons, tok3] at heq
  | a₁ :: t₁, a₂ :: t₂, h₁, h₂, heq => by
    fin_cases a₁ <;> fin_cases a₂
    · simp only [dict3_cons, tok3, List.cons_append, List.nil_append, List.cons.injEq,
        true_and] at heq
      congr 1
      exact dict3_injOn_isRed3 (isRed3_tail h₁) (isRed3_tail h₂) heq
    · exfalso
      simp only [dict3_cons, tok3, List.cons_append, List.nil_append, List.cons.injEq,
        true_and] at heq
      exact dict3_no_lag t₁ t₂ (isRed3_tail h₁) h₂ heq
    · simp [dict3_cons, tok3] at heq
    · exfalso
      simp only [dict3_cons, tok3, List.cons_append, List.nil_append, List.cons.injEq,
        true_and] at heq
      exact dict3_no_lag t₂ t₁ (isRed3_tail h₂) h₁ heq.symm
    · simp only [dict3_cons, tok3, List.cons_append, List.nil_append, List.cons.injEq,
        true_and] at heq
      congr 1
      exact dict3_injOn_isRed3 (isRed3_tail h₁) (isRed3_tail h₂) heq
    · simp [dict3_cons, tok3] at heq
    · simp [dict3_cons, tok3] at heq
    · simp [dict3_cons, tok3] at heq
    · simp only [dict3_cons, tok3, List.cons_append, List.nil_append, List.cons.injEq,
        true_and] at heq
      congr 1
      exact dict3_injOn_isRed3 (isRed3_tail h₁) (isRed3_tail h₂) heq

private lemma split_nonred3 : ∀ (w : List (Fin 3)),
    isRed3 w = false → ∃ u v : List (Fin 3), w = u ++ [1, 0] ++ v
  | [], h => by simp [isRed3] at h
  | [_], h => by simp [isRed3] at h
  | a :: b :: t, h => by
    by_cases hab : a = 1 ∧ b = 0
    · rcases hab with ⟨rfl, rfl⟩
      exact ⟨[], t, rfl⟩
    · have hred : isRed3 (b :: t) = false := by
        fin_cases a <;> fin_cases b <;> first | exact absurd ⟨rfl, rfl⟩ hab | simpa [isRed3] using h
      obtain ⟨u, v, huv⟩ := split_nonred3 (b :: t) hred
      exact ⟨a :: u, v, by simp [huv]⟩

private lemma gen3_leadWord_props {K : Type*} [Field K] (α β : K) :
    let x : FreeAlgebra K (Fin 2) := FreeAlgebra.ι K 0
    let y : FreeAlgebra K (Fin 2) := FreeAlgebra.ι K 1
    let A₀ := x + α • 1
    let B₀ := A₀ * y
    let C₀ := y * (x + β • 1)
    (A₀ ≠ 0 ∧ leadWord A₀ = [0] ∧ polyDeg A₀ = 1) ∧
    (B₀ ≠ 0 ∧ leadWord B₀ = [0, 1] ∧ polyDeg B₀ = 2) ∧
    (C₀ ≠ 0 ∧ leadWord C₀ = [1, 0] ∧ polyDeg C₀ = 2) := by
  intro x y A₀ B₀ C₀
  have hx_ne : x ≠ 0 := by
    intro h0
    have := congrArg (coeff ([0] : List (Fin 2))) h0
    simp [x, coeff_ι, coeff_zero] at this
  have hy_ne : y ≠ 0 := by
    intro h0
    have := congrArg (coeff ([1] : List (Fin 2))) h0
    simp [y, coeff_ι, coeff_zero] at this
  have hA_coeff0 : coeff ([0] : List (Fin 2)) A₀ = 1 := by
    simp [A₀, x, coeff_add, coeff_smul, coeff_one, coeff_ι]
  have hA_ne : A₀ ≠ 0 := fun h0 => by rw [h0, coeff_zero] at hA_coeff0; exact one_ne_zero hA_coeff0.symm
  have hA_lead : leadWord A₀ = [0] := by
    refine leadWord_eq_of_max (by rw [hA_coeff0]; exact one_ne_zero) fun w hw => ?_
    rcases w with _ | ⟨a, _ | ⟨b, ws⟩⟩
    · left; left; simp
    · simp only [A₀, x, coeff_add, coeff_smul, coeff_one, coeff_ι, List.cons_ne_nil,
        ↓reduceIte, mul_zero, add_zero] at hw
      split_ifs at hw with ha
      · exact Or.inr ha
      · exact absurd rfl hw
    · simp only [A₀, x, coeff_add, coeff_smul, coeff_one, coeff_ι, List.cons_ne_nil,
        ↓reduceIte, mul_zero, add_zero] at hw
      rw [ite_eq_right (by simp)] at hw
      exact absurd rfl hw
  have hA_deg : polyDeg A₀ = 1 := by
    rw [← length_leadWord_eq_polyDeg hA_ne, hA_lead]; rfl
  have hxβ_coeff0 : coeff ([0] : List (Fin 2)) (x + β • 1) = 1 := by
    simp [x, coeff_add, coeff_smul, coeff_one, coeff_ι]
  have hxβ_ne : x + β • 1 ≠ 0 := fun h0 => by rw [h0, coeff_zero] at hxβ_coeff0; exact one_ne_zero hxβ_coeff0.symm
  have hxβ_lead : leadWord (x + β • 1) = [0] := by
    refine leadWord_eq_of_max (by rw [hxβ_coeff0]; exact one_ne_zero) fun w hw => ?_
    rcases w with _ | ⟨a, _ | ⟨b, ws⟩⟩
    · left; left; simp
    · simp only [x, coeff_add, coeff_smul, coeff_one, coeff_ι, List.cons_ne_nil,
        ↓reduceIte, mul_zero, add_zero] at hw
      split_ifs at hw with ha
      · exact Or.inr ha
      · exact absurd rfl hw
    · simp only [x, coeff_add, coeff_smul, coeff_one, coeff_ι, List.cons_ne_nil,
        ↓reduceIte, mul_zero, add_zero] at hw
      rw [ite_eq_right (by simp)] at hw
      exact absurd rfl hw
  have hxβ_deg : polyDeg (x + β • 1) = 1 := by
    rw [← length_leadWord_eq_polyDeg hxβ_ne, hxβ_lead]; rfl
  have hy_lead : leadWord y = [1] := by
    rw [show y = evalWord (K := K) [1] from by simp [y, evalWord], leadWord_evalWord]
  have hy_deg : polyDeg y = 1 := polyDeg_ι 1
  have hB_ne : B₀ ≠ 0 := mul_ne_zero_of_ne_zero hA_ne hy_ne
  have hB_lead : leadWord B₀ = [0, 1] := by
    rw [show B₀ = A₀ * y from rfl, leadWord_mul hA_ne hy_ne, hA_lead, hy_lead]; rfl
  have hB_deg : polyDeg B₀ = 2 := by
    rw [show B₀ = A₀ * y from rfl, polyDeg_mul hA_ne hy_ne, hA_deg, hy_deg]
  have hC_ne : C₀ ≠ 0 := mul_ne_zero_of_ne_zero hy_ne hxβ_ne
  have hC_lead : leadWord C₀ = [1, 0] := by
    rw [show C₀ = y * (x + β • 1) from rfl, leadWord_mul hy_ne hxβ_ne, hy_lead, hxβ_lead]; rfl
  have hC_deg : polyDeg C₀ = 2 := by
    rw [show C₀ = y * (x + β • 1) from rfl, polyDeg_mul hy_ne hxβ_ne, hy_deg, hxβ_deg]
  exact ⟨⟨hA_ne, hA_lead, hA_deg⟩, ⟨hB_ne, hB_lead, hB_deg⟩, ⟨hC_ne, hC_lead, hC_deg⟩⟩

private noncomputable def countRed3 (n : ℕ) : ℕ :=
  Nat.card { w : List (Fin 3) // isRed3 w = true ∧ weight3 w = n }

private lemma finite_weight3_le (n : ℕ) : Finite { w : List (Fin 3) // weight3 w ≤ n } := by
  let emb : { w : List (Fin 3) // weight3 w ≤ n } ↪ Fin (n + 1) × (Fin n → Option (Fin 3)) :=
    { toFun := fun w => ⟨⟨w.1.length, Nat.lt_succ_of_le (le_trans (length_le_weight3 w.1) w.2)⟩,
        fun i => w.1[i.1]?⟩
      inj' := fun w₁ w₂ h => by
        obtain ⟨h1, h2⟩ := Prod.mk.inj h
        have hlen : w₁.1.length = w₂.1.length := Fin.mk.inj h1
        apply Subtype.ext
        apply List.ext_getElem hlen
        intro i hi₁ hi₂
        have hi_n : i < n := lt_of_lt_of_le hi₁ (le_trans (length_le_weight3 w₁.1) w₁.2)
        have heq := congrFun h2 ⟨i, hi_n⟩
        simp only [List.getElem?_eq_getElem hi₁, List.getElem?_eq_getElem hi₂,
          Option.some.injEq] at heq
        exact heq }
  exact Finite.of_injective _ emb.injective

private lemma finite_isRed3_le (n : ℕ) :
    Finite { w : List (Fin 3) // isRed3 w = true ∧ weight3 w ≤ n } := by
  have _ := finite_weight3_le n
  exact Finite.of_injective (fun w : { w : List (Fin 3) // isRed3 w = true ∧ weight3 w ≤ n } =>
    (⟨w.1, w.2.2⟩ : { w : List (Fin 3) // weight3 w ≤ n })) (fun _ _ h =>
    Subtype.ext (Subtype.mk.inj h))

private lemma finite_isRed3_eq (n : ℕ) :
    Finite { w : List (Fin 3) // isRed3 w = true ∧ weight3 w = n } := by
  have _ := finite_isRed3_le n
  exact Finite.of_injective (fun w : { w : List (Fin 3) // isRed3 w = true ∧ weight3 w = n } =>
    (⟨w.1, w.2.1, le_of_eq w.2.2⟩ : { w : List (Fin 3) // isRed3 w = true ∧ weight3 w ≤ n }))
    (fun _ _ h => Subtype.ext (Subtype.mk.inj h))

private lemma countRed3_zero : countRed3 0 = 1 := by
  have _ := finite_isRed3_eq 0
  let e : { w : List (Fin 3) // isRed3 w = true ∧ weight3 w = 0 } ≃ Unit :=
    { toFun := fun _ => ()
      invFun := fun _ => ⟨[], rfl, rfl⟩
      left_inv := fun w => by
        apply Subtype.ext
        have hlen := length_le_weight3 w.1
        rw [w.2.2] at hlen
        exact (List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hlen)).symm
      right_inv := fun _ => rfl }
  unfold countRed3
  rw [Nat.card_congr e, Nat.card_unique]

private lemma countRed3_one : countRed3 1 = 1 := by
  have _ := finite_isRed3_eq 1
  let e : { w : List (Fin 3) // isRed3 w = true ∧ weight3 w = 1 } ≃ Unit :=
    { toFun := fun _ => ()
      invFun := fun _ => ⟨[0], rfl, rfl⟩
      left_inv := fun w => by
        apply Subtype.ext
        rcases hw : w.1 with _ | ⟨a, t⟩
        · have := w.2.2; simp [hw, weight3] at this
        · have hlen := length_le_weight3 t
          have hw1 := w.2.2
          rw [hw, weight3_cons] at hw1
          have ha_pos := w3_pos a
          have ht0 : t = [] := List.length_eq_zero_iff.mp (by omega)
          subst ht0
          fin_cases a
          · rfl
          · simp [w3, weight3] at hw1
          · simp [w3, weight3] at hw1
      right_inv := fun _ => rfl }
  unfold countRed3
  rw [Nat.card_congr e, Nat.card_unique]

private lemma countRed3_two : countRed3 2 = 3 := by
  have _ := finite_isRed3_eq 2
  let e : { w : List (Fin 3) // isRed3 w = true ∧ weight3 w = 2 } ≃ Fin 3 :=
    { toFun := fun w =>
        match w.1 with
        | [0, 0] => 0
        | [1] => 1
        | [2] => 2
        | _ => 0
      invFun := fun i => match i with
        | 0 => ⟨[0, 0], by decide, rfl⟩
        | 1 => ⟨[1], by decide, rfl⟩
        | 2 => ⟨[2], by decide, rfl⟩
      left_inv := fun w => by
        rcases w with ⟨w, hw1, hw2⟩
        apply Subtype.ext
        dsimp only at hw1 hw2 ⊢
        rcases w with _ | ⟨a, _ | ⟨b, t⟩⟩
        · simp [weight3] at hw2
        · fin_cases a <;> dsimp
          · simp [weight3, w3] at hw2
          · rfl
          · rfl
        · rw [weight3_cons, weight3_cons] at hw2
          have hlen := length_le_weight3 t
          have ha_pos := w3_pos a
          have hb_pos := w3_pos b
          have ht0 : t = [] := List.length_eq_zero_iff.mp (by omega)
          subst ht0
          fin_cases a <;> fin_cases b <;> dsimp
          · rfl
          all_goals (simp [w3, weight3] at hw2)
      right_inv := fun i => by fin_cases i <;> rfl }
  unfold countRed3
  rw [Nat.card_congr e, Nat.card_fin]

private lemma isRed3_cons_zero {w : List (Fin 3)} (h : isRed3 w = true) : isRed3 (0 :: w) = true := by
  cases w with
  | nil => rfl
  | cons b t => fin_cases b <;> exact h

private lemma isRed3_cons_two {w : List (Fin 3)} (h : isRed3 w = true) : isRed3 (2 :: w) = true := by
  cases w with
  | nil => rfl
  | cons b t => fin_cases b <;> exact h

private lemma countRed3_recurrence (n : ℕ) :
    countRed3 (n + 3) + countRed3 n = countRed3 (n + 2) + 2 * countRed3 (n + 1) := by
  have _ := finite_isRed3_eq (n + 3)
  have _ := finite_isRed3_eq (n + 2)
  have _ := finite_isRed3_eq (n + 1)
  have _ := finite_isRed3_eq n
  let S3 := { w : List (Fin 3) // isRed3 w = true ∧ weight3 w = n + 3 }
  let S2 := { w : List (Fin 3) // isRed3 w = true ∧ weight3 w = n + 2 }
  let S1 := { w : List (Fin 3) // isRed3 w = true ∧ weight3 w = n + 1 }
  let S0 := { w : List (Fin 3) // isRed3 w = true ∧ weight3 w = n }
  let e : S3 ⊕ S0 ≃ S2 ⊕ S1 ⊕ S1 :=
    { toFun := fun x => match x with
        | Sum.inl w =>
          match h : w.1 with
          | [] => by exfalso; have := w.2.2; rw [h, weight3_nil] at this; omega
          | 0 :: t => Sum.inl ⟨t, isRed3_tail (h ▸ w.2.1), by have hwt := w.2.2; rw [h, weight3_cons] at hwt; simp [w3] at hwt; omega⟩
          | 2 :: t => Sum.inr (Sum.inl ⟨t, isRed3_tail (h ▸ w.2.1), by have hwt := w.2.2; rw [h, weight3_cons] at hwt; simp [w3] at hwt; omega⟩)
          | 1 :: t => Sum.inr (Sum.inr ⟨t, isRed3_tail (h ▸ w.2.1), by have hwt := w.2.2; rw [h, weight3_cons] at hwt; simp [w3] at hwt; omega⟩)
        | Sum.inr w =>
          Sum.inr (Sum.inr ⟨0 :: w.1, isRed3_cons_zero w.2.1,
            by rw [weight3_cons, w.2.2]; simp [w3]; omega⟩)
      invFun := fun y => match y with
        | Sum.inl w =>
          Sum.inl ⟨0 :: w.1, isRed3_cons_zero w.2.1,
            by rw [weight3_cons, w.2.2]; simp [w3]; omega⟩
        | Sum.inr (Sum.inl w) =>
          Sum.inl ⟨2 :: w.1, isRed3_cons_two w.2.1,
            by rw [weight3_cons, w.2.2]; simp [w3]; omega⟩
        | Sum.inr (Sum.inr w) =>
          match h : w.1 with
          | [] => by exfalso; have hwt := w.2.2; rw [h, weight3_nil] at hwt; omega
          | 0 :: t => Sum.inr ⟨t, isRed3_tail (h ▸ w.2.1), by have hwt := w.2.2; rw [h, weight3_cons] at hwt; simp [w3] at hwt; omega⟩
          | 1 :: t => Sum.inl ⟨1 :: 1 :: t, by simpa [isRed3] using (h ▸ w.2.1),
              by rw [weight3_cons, ← h, w.2.2]; simp [w3]; omega⟩
          | 2 :: t => Sum.inl ⟨1 :: 2 :: t, by simpa [isRed3] using (h ▸ w.2.1),
              by rw [weight3_cons, ← h, w.2.2]; simp [w3]; omega⟩
      left_inv := fun x => by
        rcases x with w | w
        · rcases w with ⟨w, hw1, hw2⟩
          rcases w with _ | ⟨a, t⟩
          · simp [weight3_nil] at hw2
          · match a with
            | 0 => rfl
            | 2 => rfl
            | 1 =>
              rcases t with _ | ⟨b, t'⟩
              · simp [weight3_cons, weight3_nil, w3] at hw2
              · match b with
                | 0 => simp [isRed3] at hw1
                | 1 => rfl
                | 2 => rfl
        · rfl
      right_inv := fun y => by
        rcases y with w | w | w
        · rfl
        · rfl
        · rcases w with ⟨w, hw1, hw2⟩
          rcases w with _ | ⟨a, t⟩
          · simp [weight3_nil] at hw2
          · match a with
            | 0 => rfl
            | 1 => rfl
            | 2 => rfl }
  have hc := Nat.card_congr e
  simp only [Nat.card_sum] at hc
  change countRed3 (n + 3) + countRed3 n = countRed3 (n + 2) + (countRed3 (n + 1) + countRed3 (n + 1)) at hc
  omega

theorem exceptional_three_gen_props {K : Type*} [Field K] (α β : K) :
    let x : FreeAlgebra K (Fin 2) := FreeAlgebra.ι K 0
    let y : FreeAlgebra K (Fin 2) := FreeAlgebra.ι K 1
    let R := Algebra.adjoin K ({x, (x + α • 1) * y, y * (x + β • 1)} : Set (FreeAlgebra K (Fin 2)))
    ¬ IsFreeFinAlgSubalgebra R ∧
    (∃ (f : FreeAlgebra K (Fin 3) →ₐ[K] R) (rel : FreeAlgebra K (Fin 3)),
      Function.Surjective f ∧ TwoSidedIdeal.ker f.toRingHom = TwoSidedIdeal.span {rel}) ∧
    IsFinitelyPresentedAlg K R ∧
    filteredHilbertSeries R * (1 - PowerSeries.X - 2 * PowerSeries.X ^ 2 + PowerSeries.X ^ 3) = 1 := by
  classical
  intro x y R
  let c : K := β - α
  let A₀ : FreeAlgebra K (Fin 2) := x + α • 1
  let B₀ : FreeAlgebra K (Fin 2) := A₀ * y
  let C₀ : FreeAlgebra K (Fin 2) := y * (x + β • 1)
  have hnot_free : ¬ IsFreeFinAlgSubalgebra R := by
    rw [← isFreeAlgSubalgebra_iff_exists_fin_basis _ (by simp)]
    refine not_isFreeAlgSubalgebra_of_antiIdeal_generators R α β 0 ?_ ?_ ?_ ?_
    · exact Algebra.subset_adjoin (by simp [x, y])
    · exact Algebra.subset_adjoin (by simp [x, y])
    · exact Algebra.subset_adjoin (by simp [x, y])
    · exact Algebra.adjoin_mono (by intro z hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢; tauto)
  have hA₀_mem : A₀ ∈ R := R.add_mem (Algebra.subset_adjoin (by simp))
    (by rw [Algebra.smul_def, mul_one]; exact R.algebraMap_mem α)
  have hB₀_mem : B₀ ∈ R := Algebra.subset_adjoin (by simp [B₀, A₀])
  have hC₀_mem : C₀ ∈ R := Algebra.subset_adjoin (by simp [C₀])
  let g₃ : Fin 3 → R := fun i => match i with
    | 0 => ⟨A₀, hA₀_mem⟩
    | 1 => ⟨B₀, hB₀_mem⟩
    | 2 => ⟨C₀, hC₀_mem⟩
  let Φ₃ : FreeAlgebra K (Fin 3) →ₐ[K] R := FreeAlgebra.lift K g₃
  have hΦ₃_surj : Function.Surjective Φ₃ := by
    intro r
    have hr_sub : r.1 ∈ (Subalgebra.map R.val Φ₃.range : Subalgebra K (FreeAlgebra K (Fin 2))) := by
      have hle : R ≤ Subalgebra.map R.val Φ₃.range := by
        refine Algebra.adjoin_le ?_
        rintro z (rfl | rfl | rfl)
        · have hx_eq : x = (g₃ 0).1 - algebraMap K (FreeAlgebra K (Fin 2)) α := by
            change x = (x + α • 1) - algebraMap K _ α
            rw [Algebra.smul_def, mul_one]
            abel
          rw [hx_eq]
          refine Subalgebra.sub_mem _ ?_ (Subalgebra.algebraMap_mem _ α)
          refine ⟨g₃ 0, ⟨FreeAlgebra.ι K 0, by simp [Φ₃]⟩, rfl⟩
        · exact ⟨g₃ 1, ⟨FreeAlgebra.ι K 1, by simp [Φ₃]⟩, rfl⟩
        · exact ⟨g₃ 2, ⟨FreeAlgebra.ι K 2, by simp [Φ₃]⟩, rfl⟩
      exact hle r.2
    obtain ⟨s, ⟨f, hf⟩, hs_eq⟩ := hr_sub
    refine ⟨f, Subtype.ext ?_⟩
    change (Φ₃.toRingHom f).1 = r.1
    rw [hf]
    exact hs_eq
  let rel₃ : FreeAlgebra K (Fin 3) :=
    FreeAlgebra.ι K 1 * (FreeAlgebra.ι K 0 + c • 1) - FreeAlgebra.ι K 0 * FreeAlgebra.ι K 2
  have hΦ₃_rel : Φ₃ rel₃ = 0 := by
    apply Subtype.ext
    simp only [rel₃, Φ₃, map_sub, map_mul, map_add, map_smul, map_one, FreeAlgebra.lift_ι_apply, g₃]
    have hxc : A₀ + c • (1 : FreeAlgebra K (Fin 2)) = x + β • 1 := by
      dsimp only [A₀, c]
      rw [sub_smul, add_assoc, add_sub_cancel]
    change B₀ * (A₀ + c • 1) - A₀ * C₀ = 0
    rw [hxc]
    change (A₀ * y) * (x + β • 1) - A₀ * (y * (x + β • 1)) = 0
    rw [mul_assoc, sub_self]
  obtain ⟨⟨hA_ne, hA_lead, hA_deg⟩, ⟨hB_ne, hB_lead, hB_deg⟩, ⟨hC_ne, hC_lead, hC_deg⟩⟩ :=
    gen3_leadWord_props α β
  have hg_props : ∀ i : Fin 3, (g₃ i).1 ≠ 0 ∧ leadWord (g₃ i).1 = tok3 i ∧ polyDeg (g₃ i).1 = w3 i := by
    intro i
    fin_cases i
    · exact ⟨hA_ne, hA_lead, hA_deg⟩
    · exact ⟨hB_ne, hB_lead, hB_deg⟩
    · exact ⟨hC_ne, hC_lead, hC_deg⟩
  have hP_props : ∀ w : List (Fin 3),
      (Φ₃ (evalWord w)).1 ≠ 0 ∧
      leadWord (Φ₃ (evalWord w)).1 = dict3 w ∧
      polyDeg (Φ₃ (evalWord w)).1 = weight3 w := by
    intro w
    induction w with
    | nil =>
      simp only [evalWord_nil, map_one, OneMemClass.coe_one, ne_eq, one_ne_zero,
        not_false_eq_true, leadWord_one, dict3_nil, polyDeg_one, weight3_nil, and_self]
    | cons a w ih =>
      have hmul : (Φ₃ (evalWord (a :: w))).1 = (g₃ a).1 * (Φ₃ (evalWord w)).1 := by
        simp [Φ₃, evalWord_cons]
      have hnz : (Φ₃ (evalWord (a :: w))).1 ≠ 0 := by
        rw [hmul]
        exact mul_ne_zero_of_ne_zero (hg_props a).1 ih.1
      refine ⟨hnz, ?_, ?_⟩
      · rw [hmul, leadWord_mul (hg_props a).1 ih.1, (hg_props a).2.1, ih.2.1, dict3_cons]
      · rw [hmul, polyDeg_mul (hg_props a).1 ih.1, (hg_props a).2.2, ih.2.2, weight3_cons]
  have hlin_comb_deg : ∀ (S : Finset (List (Fin 3))) (c_fn : List (Fin 3) → K),
      S.Nonempty → (∀ w ∈ S, isRed3 w = true) → (∀ w ∈ S, c_fn w ≠ 0) →
      let z := ∑ w ∈ S, c_fn w • (Φ₃ (evalWord w)).1
      z ≠ 0 ∧ ∀ n : ℕ, polyDeg z ≤ n → ∀ w ∈ S, weight3 w ≤ n := by
    intro S c_fn hSne hSred hSc z
    let Φdl : List (Fin 3) → DegLex (Fin 2) := fun w => DegLex.mk (dict3 w)
    obtain ⟨w₀, hw₀, hmax⟩ := Finset.exists_max_image S Φdl hSne
    have hcoeff_w0 : coeff (dict3 w₀) z =
        c_fn w₀ * coeff (dict3 w₀) (Φ₃ (evalWord w₀)).1 := by
      dsimp only [z]
      rw [coeff_sum, Finset.sum_eq_single w₀]
      · rw [coeff_smul]
      · intro w hw hne
        rw [coeff_smul]
        have hΦ_ne : Φdl w ≠ Φdl w₀ := fun heq =>
          hne (dict3_injOn_isRed3 (hSred w hw) (hSred w₀ hw₀) (congrArg DegLex.toList heq))
        have hlt : degLexLt (dict3 w) (dict3 w₀) :=
          (degLex_lt_iff _ _).mp (lt_of_le_of_ne (hmax w hw) hΦ_ne)
        rw [← (hP_props w).2.1] at hlt
        rw [coeff_eq_zero_of_degLexLt hlt, mul_zero]
      · intro hnot; exact absurd hw₀ hnot
    have hc_ne : coeff (dict3 w₀) z ≠ 0 := by
      rw [hcoeff_w0]
      refine mul_ne_zero (hSc w₀ hw₀) ?_
      have := leadWord_mem_support (hP_props w₀).1
      rwa [(hP_props w₀).2.1] at this
    refine ⟨fun h0 => hc_ne (by rw [h0, coeff_zero]), fun n hn w hw => ?_⟩
    have hlen_w0 : (dict3 w₀).length ≤ polyDeg z := by
      by_contra hlt
      exact hc_ne (coeff_eq_zero_of_polyDeg_lt (Nat.lt_of_not_ge hlt))
    have hle := (degLex_le_iff _ _).mp (hmax w hw)
    have hlen_le : (dict3 w).length ≤ (dict3 w₀).length := by
      rcases hle with (hlt | ⟨heq, _⟩) | heq
      · exact le_of_lt hlt
      · exact le_of_eq heq
      · exact le_of_eq (congrArg List.length heq)
    rw [dict3_length, dict3_length] at hlen_le
    rw [dict3_length] at hlen_w0
    omega
  let I₃ : TwoSidedIdeal (FreeAlgebra K (Fin 3)) := TwoSidedIdeal.span {rel₃}
  have hred_word : ∀ w : List (Fin 3),
      ∃ (S : Finset (List (Fin 3))) (c_fn : List (Fin 3) → K),
        (∀ u ∈ S, isRed3 u = true) ∧ (∀ u ∈ S, c_fn u ≠ 0) ∧
        evalWord w - ∑ u ∈ S, c_fn u • evalWord u ∈ I₃ := by
    let meas : List (Fin 3) → ℕ × ℕ := fun w => (weight3 w, base3 w)
    have hwf : WellFounded (InvImage (Prod.Lex (· < ·) (· < ·)) meas) :=
      InvImage.wf meas (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf
    intro w
    induction w using hwf.induction with
    | h w ih =>
      by_cases hred : isRed3 w = true
      · refine ⟨{w}, fun _ => 1, fun u hu => by simpa using (Finset.mem_singleton.mp hu) ▸ hred,
          fun _ _ => one_ne_zero, ?_⟩
        simp only [Finset.sum_singleton, one_smul, sub_self]
        exact I₃.zero_mem
      · have hfalse : isRed3 w = false := Bool.eq_false_iff.mpr hred
        obtain ⟨u, v, rfl⟩ := split_nonred3 w hfalse
        have hlt1 : Prod.Lex (· < ·) (· < ·) (meas (u ++ [0, 2] ++ v)) (meas (u ++ [1, 0] ++ v)) := by
          dsimp only [meas]
          have hwt : weight3 (u ++ [0, 2] ++ v) = weight3 (u ++ [1, 0] ++ v) := by
            simp only [weight3_append, weight3_cons, weight3_nil, w3]
          rw [hwt]
          exact Prod.Lex.right _ (base3_rule_lt u v)
        have hlt2 : Prod.Lex (· < ·) (· < ·) (meas (u ++ [1] ++ v)) (meas (u ++ [1, 0] ++ v)) := by
          apply Prod.Lex.left
          simp only [weight3_append, weight3_cons, weight3_nil, w3]
          omega
        obtain ⟨S₁, c₁, hS₁_red, hS₁_nz, hS₁_mem⟩ := ih (u ++ [0, 2] ++ v) hlt1
        obtain ⟨S₂, c₂, hS₂_red, hS₂_nz, hS₂_mem⟩ := ih (u ++ [1] ++ v) hlt2
        let comb : List (Fin 3) → K := fun x =>
          (if x ∈ S₁ then c₁ x else 0) - c * (if x ∈ S₂ then c₂ x else 0)
        let S := (S₁ ∪ S₂).filter (fun x => decide (comb x ≠ 0))
        refine ⟨S, comb, fun x hx => ?_, fun x hx => ?_, ?_⟩
        · have hx' := (Finset.mem_filter.mp hx).1
          rcases Finset.mem_union.mp hx' with h1 | h2
          · exact hS₁_red x h1
          · exact hS₂_red x h2
        · exact decide_eq_true_eq.mp (Finset.mem_filter.mp hx).2
        · have hrel_id : (evalWord (K := K) (u ++ [1, 0] ++ v)) -
              (evalWord (u ++ [0, 2] ++ v) - c • evalWord (u ++ [1] ++ v)) =
              evalWord u * rel₃ * evalWord v := by
            simp only [evalWord_append, evalWord_cons, evalWord_nil,
              mul_one, rel₃, mul_add, add_mul, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc]
            abel
          have hmem_rel : evalWord (K := K) (u ++ [1, 0] ++ v) -
              (evalWord (u ++ [0, 2] ++ v) - c • evalWord (u ++ [1] ++ v)) ∈ I₃ := by
            rw [hrel_id]
            exact I₃.mul_mem_right _ _ (I₃.mul_mem_left _ _ (TwoSidedIdeal.subset_span (Set.mem_singleton rel₃)))
          have hsum_eq : ∑ x ∈ S, comb x • evalWord (K := K) x =
              (∑ x ∈ S₁, c₁ x • evalWord x) - c • (∑ x ∈ S₂, c₂ x • evalWord x) := by
            have hS_eq : ∑ x ∈ S, comb x • evalWord (K := K) x =
                ∑ x ∈ S₁ ∪ S₂, comb x • evalWord (K := K) x := by
              rw [Finset.sum_subset (Finset.filter_subset _ _)]
              intro x _ hnot
              have h0 : comb x = 0 := by
                by_contra hne
                exact hnot (Finset.mem_filter.mpr ⟨‹_›, decide_eq_true hne⟩)
              simp [h0]
            rw [hS_eq]
            simp only [comb, sub_smul, Finset.sum_sub_distrib]
            congr 1
            · rw [← Finset.sum_subset Finset.subset_union_left]
              · refine Finset.sum_congr rfl fun x hx => ?_; simp [hx]
              · intro x _ hx; simp [hx]
            · rw [Finset.smul_sum, ← Finset.sum_subset Finset.subset_union_right]
              · refine Finset.sum_congr rfl fun x hx => ?_; simp [hx, smul_smul]
              · intro x _ hx; simp [hx]
          rw [hsum_eq]
          have hdecomp : evalWord (K := K) (u ++ [1, 0] ++ v) -
              ((∑ x ∈ S₁, c₁ x • evalWord x) - c • (∑ x ∈ S₂, c₂ x • evalWord x)) =
              (evalWord (u ++ [1, 0] ++ v) - (evalWord (u ++ [0, 2] ++ v) - c • evalWord (u ++ [1] ++ v))) +
              (evalWord (u ++ [0, 2] ++ v) - ∑ x ∈ S₁, c₁ x • evalWord x) -
              c • (evalWord (u ++ [1] ++ v) - ∑ x ∈ S₂, c₂ x • evalWord x) := by
            rw [smul_sub]; abel
          rw [hdecomp]
          refine I₃.sub_mem (I₃.add_mem hmem_rel hS₁_mem) ?_
          rw [Algebra.smul_def]
          exact I₃.mul_mem_left _ _ hS₂_mem
  have hred_poly : ∀ f : FreeAlgebra K (Fin 3),
      ∃ (S : Finset (List (Fin 3))) (c_fn : List (Fin 3) → K),
        (∀ u ∈ S, isRed3 u = true) ∧ (∀ u ∈ S, c_fn u ≠ 0) ∧
        f - ∑ u ∈ S, c_fn u • evalWord u ∈ I₃ := by
    intro f
    choose Sw cw hSw_red hSw_nz hSw_mem using hred_word
    let supp := (toMA f).coeff.support
    let U := supp.biUnion (fun w => Sw (FreeMonoid.toList w))
    let comb : List (Fin 3) → K := fun u =>
      ∑ w ∈ supp, (toMA f).coeff w * (if u ∈ Sw (FreeMonoid.toList w) then cw (FreeMonoid.toList w) u else 0)
    let S := U.filter (fun u => decide (comb u ≠ 0))
    refine ⟨S, comb, fun u hu => ?_, fun u hu => decide_eq_true_eq.mp (Finset.mem_filter.mp hu).2, ?_⟩
    · obtain ⟨w, _, huw⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hu).1
      exact hSw_red (FreeMonoid.toList w) u huw
    · have hsum_eq : ∑ u ∈ S, comb u • evalWord (K := K) u =
          ∑ w ∈ supp, (toMA f).coeff w • ∑ u ∈ Sw (FreeMonoid.toList w), cw (FreeMonoid.toList w) u • evalWord u := by
        have hS_eq : ∑ u ∈ S, comb u • evalWord (K := K) u = ∑ u ∈ U, comb u • evalWord u := by
          rw [Finset.sum_subset (Finset.filter_subset _ _)]
          intro u _ hnot
          have h0 : comb u = 0 := by
            by_contra hne
            exact hnot (Finset.mem_filter.mpr ⟨‹_›, decide_eq_true hne⟩)
          simp [h0]
        rw [hS_eq]
        simp_rw [comb, Finset.sum_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w hw => ?_
        rw [Finset.smul_sum, ← Finset.sum_subset (Finset.subset_biUnion_of_mem (fun w => Sw (FreeMonoid.toList w)) hw)]
        · refine Finset.sum_congr rfl fun u hu => ?_
          simp [hu, mul_smul]
        · intro u _ hu
          simp [hu]
      have hdiff_eq : f - ∑ u ∈ S, comb u • evalWord (K := K) u =
          ∑ w ∈ supp, ((toMA f).coeff w • evalWord (FreeMonoid.toList w) -
            (toMA f).coeff w • ∑ u ∈ Sw (FreeMonoid.toList w), cw (FreeMonoid.toList w) u • evalWord u) := by
        rw [hsum_eq, Finset.sum_sub_distrib, sum_coeff_evalWord f]
      rw [hdiff_eq]
      have hI_sum : ∀ s : Finset (FreeMonoid (Fin 3)),
          (∀ w ∈ s, (toMA f).coeff w • evalWord (FreeMonoid.toList w) -
            (toMA f).coeff w • ∑ u ∈ Sw (FreeMonoid.toList w), cw (FreeMonoid.toList w) u • evalWord u ∈ I₃) →
          ∑ w ∈ s, ((toMA f).coeff w • evalWord (FreeMonoid.toList w) -
            (toMA f).coeff w • ∑ u ∈ Sw (FreeMonoid.toList w), cw (FreeMonoid.toList w) u • evalWord u) ∈ I₃ := by
        intro s hs
        induction s using Finset.induction_on with
        | empty => simp [I₃.zero_mem]
        | @insert w s hws ih =>
          rw [Finset.sum_insert hws]
          exact I₃.add_mem (hs w (Finset.mem_insert_self w s))
            (ih fun w' hw' => hs w' (Finset.mem_insert_of_mem hw'))
      apply hI_sum
      intro w _
      rw [← smul_sub, Algebra.smul_def]
      exact I₃.mul_mem_left _ _ (hSw_mem (FreeMonoid.toList w))
  have hker_eq : TwoSidedIdeal.ker Φ₃.toRingHom = TwoSidedIdeal.span {rel₃} := by
    apply le_antisymm
    · intro f hf
      have hf_ker : f ∈ TwoSidedIdeal.ker Φ₃.toRingHom := hf
      obtain ⟨S, c_fn, hSred, hSnz, hdiff⟩ := hred_poly f
      have hsub_ker : I₃ ≤ TwoSidedIdeal.ker Φ₃.toRingHom := by
        rw [TwoSidedIdeal.span_le]
        rintro _ rfl
        rwa [SetLike.mem_coe, TwoSidedIdeal.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      have hsum_ker : ∑ u ∈ S, c_fn u • evalWord u ∈ TwoSidedIdeal.ker Φ₃.toRingHom := by
        have h1 : ∑ u ∈ S, c_fn u • evalWord u = f - (f - ∑ u ∈ S, c_fn u • evalWord u) := by abel
        rw [h1]
        exact (TwoSidedIdeal.ker Φ₃.toRingHom).sub_mem hf_ker (hsub_ker hdiff)
      rw [TwoSidedIdeal.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hsum_ker
      have hzero : ∑ u ∈ S, c_fn u • (Φ₃ (evalWord u)).1 = 0 := by
        have hval : (Φ₃ (∑ u ∈ S, c_fn u • evalWord u)).1 = 0 := by rw [hsum_ker]; rfl
        simpa [map_sum, map_smul, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] using hval
      have hSempty : S = ∅ := by
        by_contra hne
        exact (hlin_comb_deg S c_fn (Finset.ne_empty_iff_nonempty.mp hne) hSred hSnz).1 hzero
      subst hSempty
      rw [Finset.sum_empty, sub_zero] at hdiff
      exact hdiff
    · rw [TwoSidedIdeal.span_le]
      rintro _ rfl
      rwa [SetLike.mem_coe, TwoSidedIdeal.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  have hfp : IsFinitelyPresentedAlg K R :=
    ⟨3, Φ₃, hΦ₃_surj, {rel₃}, by simpa using hker_eq⟩
  have hfinrank : ∀ n : ℕ, Module.finrank K (filteredSubmodule R n) =
      Nat.card { w : List (Fin 3) // isRed3 w = true ∧ weight3 w ≤ n } := by
    intro n
    refine finrank_filteredSubmodule_of_red R Φ₃ hΦ₃_surj isRed3 weight3
      (fun w => (hP_props w).2.2) (fun f => ?_) hlin_comb_deg finite_isRed3_le n
    obtain ⟨S, c_fn, hSred, hSnz, hdiff⟩ := hred_poly f
    have hsub_ker : I₃ ≤ TwoSidedIdeal.ker Φ₃.toRingHom := by
      rw [TwoSidedIdeal.span_le]
      rintro _ rfl
      rwa [SetLike.mem_coe, TwoSidedIdeal.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    have hk := hsub_ker hdiff
    rw [TwoSidedIdeal.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hk
    exact ⟨S, c_fn, hSred, hSnz, hk⟩
  have hcoeff_eq : ∀ n : ℕ, filteredHilbertCoeff R n = countRed3 n := by
    intro n
    cases n with
    | zero =>
      rw [filteredHilbertCoeff_zero, countRed3_zero]
    | succ n =>
      dsimp only [filteredHilbertCoeff]
      rw [hfinrank (n + 1), hfinrank n]
      have _ := finite_isRed3_le (n + 1)
      have _ := finite_isRed3_le n
      have _ := finite_isRed3_eq (n + 1)
      let e : { w : List (Fin 3) // isRed3 w = true ∧ weight3 w ≤ n + 1 } ≃
          { w : List (Fin 3) // isRed3 w = true ∧ weight3 w ≤ n } ⊕
          { w : List (Fin 3) // isRed3 w = true ∧ weight3 w = n + 1 } :=
        { toFun := fun w =>
            if h : weight3 w.1 ≤ n then Sum.inl ⟨w.1, w.2.1, h⟩
            else Sum.inr ⟨w.1, w.2.1, by have := w.2.2; omega⟩
          invFun := fun s => match s with
            | Sum.inl w => ⟨w.1, w.2.1, le_trans w.2.2 (Nat.le_succ n)⟩
            | Sum.inr w => ⟨w.1, w.2.1, le_of_eq w.2.2⟩
          left_inv := fun w => by dsimp only; split_ifs <;> rfl
          right_inv := fun s => by rcases s with w | w <;> simp [w.2.2] }
      have hcard := Nat.card_congr e
      rw [Nat.card_sum] at hcard
      rw [hcard, Nat.add_sub_cancel_left]
      rfl
  have hps : filteredHilbertSeries R * (1 - PowerSeries.X - 2 * PowerSeries.X ^ 2 + PowerSeries.X ^ 3) = 1 := by
    apply PowerSeries.ext
    intro n
    rw [mul_add, mul_sub, mul_sub, mul_one, map_add, map_sub, map_sub, PowerSeries.coeff_one]
    have hX1 : PowerSeries.coeff n (filteredHilbertSeries R * PowerSeries.X) =
        if 1 ≤ n then PowerSeries.coeff (n - 1) (filteredHilbertSeries R) else 0 := by
      rw [show filteredHilbertSeries R * PowerSeries.X =
          filteredHilbertSeries R * PowerSeries.X ^ 1 from by rw [pow_one],
        PowerSeries.coeff_mul_X_pow']
    have hX2 : PowerSeries.coeff n (filteredHilbertSeries R * (2 * PowerSeries.X ^ 2)) =
        if 2 ≤ n then 2 * PowerSeries.coeff (n - 2) (filteredHilbertSeries R) else 0 := by
      rw [show filteredHilbertSeries R * (2 * PowerSeries.X ^ 2) =
          PowerSeries.C (2 : ℚ) * (filteredHilbertSeries R * PowerSeries.X ^ 2) by rw [map_ofNat]; ring,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_X_pow']
      split_ifs <;> simp
    have hX3 : PowerSeries.coeff n (filteredHilbertSeries R * PowerSeries.X ^ 3) =
        if 3 ≤ n then PowerSeries.coeff (n - 3) (filteredHilbertSeries R) else 0 := by
      rw [PowerSeries.coeff_mul_X_pow']
    rw [hX1, hX2, hX3, coeff_filteredHilbertSeries, hcoeff_eq]
    rcases n with _ | _ | _ | m
    · simp [countRed3_zero]
    · simp only [show ¬ (2 ≤ 1) by omega, show ¬ (3 ≤ 1) by omega, show (1 : ℕ) ≤ 1 by omega,
        ↓reduceIte, Nat.sub_self, sub_zero, add_zero,
        coeff_filteredHilbertSeries, hcoeff_eq]
      rw [show (0 + 1 : ℕ) = 1 from rfl, countRed3_zero, countRed3_one]
      norm_num
    · simp only [show (1 : ℕ) ≤ 2 by omega, show (2 : ℕ) ≤ 2 by omega, show ¬ (3 ≤ 2) by omega,
        ↓reduceIte, add_zero, coeff_filteredHilbertSeries, hcoeff_eq]
      rw [show (0 + 1 + 1 : ℕ) = 2 from rfl, countRed3_zero, countRed3_one, countRed3_two]
      norm_num
    · simp only [show (1 : ℕ) ≤ m + 3 by omega, show (2 : ℕ) ≤ m + 3 by omega,
        show (3 : ℕ) ≤ m + 3 by omega, ↓reduceIte, coeff_filteredHilbertSeries, hcoeff_eq]
      have hrec := countRed3_recurrence m
      have hq : (countRed3 (m + 3) : ℚ) + (countRed3 m : ℚ) =
          (countRed3 (m + 2) : ℚ) + 2 * (countRed3 (m + 1) : ℚ) := by exact_mod_cast hrec
      have hm1 : m + 3 - 1 = m + 2 := by omega
      have hm2 : m + 3 - 2 = m + 1 := by omega
      have hm3 : m + 3 - 3 = m := by omega
      rw [hm1, hm2, hm3]
      have hn0 : m + 3 ≠ 0 := by omega
      simp only [hn0, ↓reduceIte]
      linarith
  exact ⟨hnot_free, ⟨Φ₃, rel₃, hΦ₃_surj, hker_eq⟩, hfp, hps⟩

end ThreeGenExceptional

/-! ### 3. Four-Generator Exceptional Case (`x, (x+α)y, y(x+β), y²+γy`) -/

section FourGenExceptional

private def w4 : Fin 4 → ℕ
  | 0 => 1
  | 1 => 2
  | 2 => 2
  | 3 => 2

private def weight4 (w : List (Fin 4)) : ℕ := (w.map w4).sum

private lemma weight4_nil : weight4 [] = 0 := rfl
private lemma weight4_cons (a : Fin 4) (w : List (Fin 4)) :
    weight4 (a :: w) = w4 a + weight4 w := rfl
private lemma weight4_append (u v : List (Fin 4)) :
    weight4 (u ++ v) = weight4 u + weight4 v := by
  simp [weight4, List.map_append, List.sum_append]

private lemma w4_pos (a : Fin 4) : 0 < w4 a := by
  fin_cases a <;> decide

private lemma length_le_weight4 (w : List (Fin 4)) : w.length ≤ weight4 w := by
  induction w with
  | nil => simp [weight4]
  | cons a w ih =>
    rw [List.length_cons, weight4_cons]
    have := w4_pos a
    omega

private lemma count_one_replicate_three (k : ℕ) : (List.replicate k (3 : Fin 4)).count 1 = 0 := by
  simp [List.count_replicate]


private def tok4 : Fin 4 → List (Fin 2)
  | 0 => [0]
  | 1 => [0, 1]
  | 2 => [1, 0]
  | 3 => [1, 1]

private def dict4 (w : List (Fin 4)) : List (Fin 2) := (w.map tok4).flatten

private lemma dict4_nil : dict4 [] = [] := rfl
private lemma dict4_cons (a : Fin 4) (w : List (Fin 4)) :
    dict4 (a :: w) = tok4 a ++ dict4 w := rfl

private lemma dict4_length (w : List (Fin 4)) : (dict4 w).length = weight4 w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [dict4_cons, List.length_append, weight4_cons, ih]
    fin_cases a <;> rfl

private def isRed4Aux : Bool → List (Fin 4) → Bool
  | _, [] => true
  | false, a :: t => if a = 1 then isRed4Aux true t else isRed4Aux false t
  | true, a :: t => if a = 0 ∨ a = 2 then false else isRed4Aux true t

private def isRed4 (w : List (Fin 4)) : Bool := isRed4Aux false w

private lemma isRed4_of_true {w : List (Fin 4)} (h : isRed4Aux true w = true) :
    isRed4Aux false w = true := by
  induction w with
  | nil => rfl
  | cons a t ih =>
    fin_cases a
    · simp [isRed4Aux] at h
    · exact h
    · simp [isRed4Aux] at h
    · simp only [isRed4Aux] at h ⊢
      exact ih (by simpa using h)

private lemma isRed4_tail {a : Fin 4} {t : List (Fin 4)} (h : isRed4 (a :: t) = true) :
    isRed4 t = true := by
  fin_cases a
  · exact h
  · exact isRed4_of_true h
  · exact h
  · exact h

private lemma isRed4Aux_true_tail {a : Fin 4} {t : List (Fin 4)} (h : isRed4Aux true (a :: t) = true) :
    isRed4Aux true t = true := by
  fin_cases a
  · simp [isRed4Aux] at h
  · exact h
  · simp [isRed4Aux] at h
  · exact h

private lemma dict4_no_lag : ∀ (t₁ t₂ : List (Fin 4)),
    isRed4 t₁ = true → isRed4Aux true t₂ = true →
    dict4 t₁ = 1 :: dict4 t₂ → False
  | [], t₂, _, _, heq => by simp [dict4_nil] at heq
  | a :: t₁', t₂, ht₁, ht₂, heq => by
    fin_cases a
    · simp [dict4_cons, tok4] at heq
    · simp [dict4_cons, tok4] at heq
    · simp only [dict4_cons, tok4, List.cons_append, List.nil_append, List.cons.injEq,
        true_and] at heq
      rcases t₂ with _ | ⟨b, t₂'⟩
      · simp [dict4_nil] at heq
      · fin_cases b
        · simp [isRed4Aux] at ht₂
        · simp only [dict4_cons, tok4, List.cons_append, List.nil_append, List.cons.injEq,
            true_and] at heq
          exact dict4_no_lag t₁' t₂' (isRed4_tail ht₁) (isRed4Aux_true_tail ht₂) heq
        · simp [dict4_cons, tok4] at heq
        · simp [dict4_cons, tok4] at heq
    · simp only [dict4_cons, tok4, List.cons_append, List.nil_append, List.cons.injEq,
        true_and] at heq
      rcases t₂ with _ | ⟨b, t₂'⟩
      · simp [dict4_nil] at heq
      · fin_cases b
        · simp [dict4_cons, tok4] at heq
        · simp [dict4_cons, tok4] at heq
        · simp [isRed4Aux] at ht₂
        · simp only [dict4_cons, tok4, List.cons_append, List.nil_append, List.cons.injEq,
            true_and] at heq
          exact dict4_no_lag t₁' t₂' (isRed4_tail ht₁) (isRed4Aux_true_tail ht₂) heq

private lemma dict4_injOn_isRed4 : ∀ {w₁ w₂ : List (Fin 4)},
    isRed4 w₁ = true → isRed4 w₂ = true → dict4 w₁ = dict4 w₂ → w₁ = w₂
  | [], [], _, _, _ => rfl
  | [], a :: t₂, _, _, heq => by
    exfalso; fin_cases a <;> simp [dict4_nil, dict4_cons, tok4] at heq
  | a :: t₁, [], _, _, heq => by
    exfalso; fin_cases a <;> simp [dict4_nil, dict4_cons, tok4] at heq
  | a₁ :: t₁, a₂ :: t₂, h₁, h₂, heq => by
    fin_cases a₁ <;> fin_cases a₂
    · simp only [dict4_cons, tok4, List.cons_append, List.nil_append, List.cons.injEq,
        true_and] at heq
      congr 1; exact dict4_injOn_isRed4 (isRed4_tail h₁) (isRed4_tail h₂) heq
    · exfalso
      simp only [dict4_cons, tok4, List.cons_append, List.nil_append, List.cons.injEq,
        true_and] at heq
      exact dict4_no_lag t₁ t₂ (isRed4_tail h₁) h₂ heq
    · simp [dict4_cons, tok4] at heq
    · simp [dict4_cons, tok4] at heq
    · exfalso
      simp only [dict4_cons, tok4, List.cons_append, List.nil_append, List.cons.injEq,
        true_and] at heq
      exact dict4_no_lag t₂ t₁ (isRed4_tail h₂) h₁ heq.symm
    · simp only [dict4_cons, tok4, List.cons_append, List.nil_append, List.cons.injEq,
        true_and] at heq
      congr 1; exact dict4_injOn_isRed4 (isRed4_tail h₁) (isRed4_tail h₂) heq
    · simp [dict4_cons, tok4] at heq
    · simp [dict4_cons, tok4] at heq
    · simp [dict4_cons, tok4] at heq
    · simp [dict4_cons, tok4] at heq
    · simp only [dict4_cons, tok4, List.cons_append, List.nil_append, List.cons.injEq,
        true_and] at heq
      congr 1; exact dict4_injOn_isRed4 (isRed4_tail h₁) (isRed4_tail h₂) heq
    · simp [dict4_cons, tok4] at heq
    · simp [dict4_cons, tok4] at heq
    · simp [dict4_cons, tok4] at heq
    · simp [dict4_cons, tok4] at heq
    · simp only [dict4_cons, tok4, List.cons_append, List.nil_append, List.cons.injEq,
        true_and] at heq
      congr 1; exact dict4_injOn_isRed4 (isRed4_tail h₁) (isRed4_tail h₂) heq

private def isBadBin : List (Fin 2) → Bool
  | [1] => true
  | 1 :: _ :: u => isBadBin u
  | _ => false

private lemma isBadBin_dict4_of_isRed4Aux (flag : Bool) (w : List (Fin 4))
    (hw : isRed4Aux flag w = true) : isBadBin (dict4 w) = false := by
  induction w generalizing flag with
  | nil => rfl
  | cons a t ih =>
    fin_cases a
    · simp [dict4_cons, tok4, isBadBin]
    · simp [dict4_cons, tok4, isBadBin]
    · have ht : isRed4Aux false t = true := by
        cases flag
        · exact hw
        · simp [isRed4Aux] at hw
      simpa [dict4_cons, tok4, isBadBin] using ih false ht
    · have ht : isRed4Aux flag t = true := by
        cases flag <;> simpa [isRed4Aux] using hw
      simpa [dict4_cons, tok4, isBadBin] using ih flag ht

private lemma exists_red4_of_isBadBin_true : ∀ (n : ℕ) (u : List (Fin 2)),
    u.length ≤ n → isBadBin u = true →
    ∃ w : List (Fin 4), isRed4Aux true w = true ∧ 1 :: dict4 w = u
  | 0, u, hlen, hbad => by
    have : u = [] := List.length_eq_zero_iff.mp (by omega)
    subst this; simp [isBadBin] at hbad
  | n + 1, u, hlen, hbad => by
    rcases u with _ | ⟨a, _ | ⟨b, u₁⟩⟩
    · simp [isBadBin] at hbad
    · fin_cases a
      · simp [isBadBin] at hbad
      · exact ⟨[], rfl, rfl⟩
    · fin_cases a
      · simp [isBadBin] at hbad
      · have hbad1 : isBadBin u₁ = true := by simpa [isBadBin] using hbad
        have hlen1 : u₁.length ≤ n := by simp only [List.length_cons] at hlen; omega
        obtain ⟨w₁, hw₁, hdict₁⟩ := exists_red4_of_isBadBin_true n u₁ hlen1 hbad1
        fin_cases b
        · refine ⟨1 :: w₁, hw₁, ?_⟩
          simp [dict4_cons, tok4, hdict₁]
        · refine ⟨3 :: w₁, hw₁, ?_⟩
          simp [dict4_cons, tok4, hdict₁]

private lemma exists_red4_of_isBadBin_false : ∀ (n : ℕ) (u : List (Fin 2)),
    u.length ≤ n → isBadBin u = false →
    ∃ w : List (Fin 4), isRed4 w = true ∧ dict4 w = u
  | _, [], _, _ => ⟨[], rfl, rfl⟩
  | 0, _ :: _, hlen, _ => by simp at hlen
  | n + 1, a :: u₀, hlen, hbad => by
    have hlen0 : u₀.length ≤ n := by simp only [List.length_cons] at hlen; omega
    fin_cases a
    · by_cases h0 : isBadBin u₀ = false
      · obtain ⟨w₀, hw₀, hdict₀⟩ := exists_red4_of_isBadBin_false n u₀ hlen0 h0
        refine ⟨0 :: w₀, hw₀, ?_⟩
        simp [dict4_cons, tok4, hdict₀]
      · have htrue : isBadBin u₀ = true := Bool.eq_true_of_not_eq_false h0
        obtain ⟨w', hw', hdict'⟩ := exists_red4_of_isBadBin_true n u₀ hlen0 htrue
        refine ⟨1 :: w', hw', ?_⟩
        simp [dict4_cons, tok4, hdict']
    · rcases u₀ with _ | ⟨b, u₁⟩
      · simp [isBadBin] at hbad
      · have hbad1 : isBadBin u₁ = false := by simpa [isBadBin] using hbad
        have hlen1 : u₁.length ≤ n := by simp only [List.length_cons] at hlen0; omega
        obtain ⟨w₁, hw₁, hdict₁⟩ := exists_red4_of_isBadBin_false n u₁ hlen1 hbad1
        fin_cases b
        · refine ⟨2 :: w₁, hw₁, ?_⟩
          simp [dict4_cons, tok4, hdict₁]
        · refine ⟨3 :: w₁, hw₁, ?_⟩
          simp [dict4_cons, tok4, hdict₁]

private noncomputable def countRed4 (n : ℕ) : ℕ :=
  Nat.card { w : List (Fin 4) // isRed4 w = true ∧ weight4 w = n }

private noncomputable def countBadBin (n : ℕ) : ℕ :=
  Nat.card { u : List (Fin 2) // u.length = n ∧ isBadBin u = true }

private lemma finite_weight4_le (n : ℕ) : Finite { w : List (Fin 4) // weight4 w ≤ n } := by
  let emb : { w : List (Fin 4) // weight4 w ≤ n } ↪ Fin (n + 1) × (Fin n → Option (Fin 4)) :=
    { toFun := fun w => ⟨⟨w.1.length, Nat.lt_succ_of_le (le_trans (length_le_weight4 w.1) w.2)⟩,
        fun i => w.1[i.1]?⟩
      inj' := fun w₁ w₂ h => by
        obtain ⟨h1, h2⟩ := Prod.mk.inj h
        have hlen : w₁.1.length = w₂.1.length := Fin.mk.inj h1
        apply Subtype.ext
        apply List.ext_getElem hlen
        intro i hi₁ hi₂
        have hi_n : i < n := lt_of_lt_of_le hi₁ (le_trans (length_le_weight4 w₁.1) w₁.2)
        have heq := congrFun h2 ⟨i, hi_n⟩
        simp only [List.getElem?_eq_getElem hi₁, List.getElem?_eq_getElem hi₂,
          Option.some.injEq] at heq
        exact heq }
  exact Finite.of_injective _ emb.injective

private lemma finite_isRed4_le (n : ℕ) :
    Finite { w : List (Fin 4) // isRed4 w = true ∧ weight4 w ≤ n } := by
  have _ := finite_weight4_le n
  exact Finite.of_injective (fun w : { w : List (Fin 4) // isRed4 w = true ∧ weight4 w ≤ n } =>
    (⟨w.1, w.2.2⟩ : { w : List (Fin 4) // weight4 w ≤ n })) (fun _ _ h =>
    Subtype.ext (Subtype.mk.inj h))

private lemma finite_isRed4_eq (n : ℕ) :
    Finite { w : List (Fin 4) // isRed4 w = true ∧ weight4 w = n } := by
  have _ := finite_isRed4_le n
  exact Finite.of_injective (fun w : { w : List (Fin 4) // isRed4 w = true ∧ weight4 w = n } =>
    (⟨w.1, w.2.1, le_of_eq w.2.2⟩ : { w : List (Fin 4) // isRed4 w = true ∧ weight4 w ≤ n }))
    (fun _ _ h => Subtype.ext (Subtype.mk.inj h))

private lemma finite_bin_len (n : ℕ) : Finite { u : List (Fin 2) // u.length = n } := by
  let e : { u : List (Fin 2) // u.length = n } ≃ (Fin n → Fin 2) :=
    { toFun := fun u i => u.1[i.1]'(by rw [u.2]; exact i.2)
      invFun := fun f => ⟨List.ofFn f, List.length_ofFn⟩
      left_inv := fun u => Subtype.ext (List.ext_getElem (by simp [u.2]) (fun _ _ _ => by simp))
      right_inv := fun f => by ext i; simp }
  exact Finite.of_equiv _ e.symm

private lemma countRed4_add_countBadBin (n : ℕ) : countRed4 n + countBadBin n = 2 ^ n := by
  have _ := finite_isRed4_eq n
  have hfin_bin := finite_bin_len n
  have _ : Finite { u : List (Fin 2) // u.length = n ∧ isBadBin u = true } :=
    Finite.of_injective (fun u => (⟨u.1, u.2.1⟩ : { u : List (Fin 2) // u.length = n }))
      (fun _ _ h => Subtype.ext (Subtype.mk.inj h))
  let e_good : { w : List (Fin 4) // isRed4 w = true ∧ weight4 w = n } ≃
      { u : List (Fin 2) // u.length = n ∧ isBadBin u = false } :=
    { toFun := fun w => ⟨dict4 w.1, by rw [dict4_length, w.2.2],
        isBadBin_dict4_of_isRed4Aux false w.1 w.2.1⟩
      invFun := fun u =>
        let ex := exists_red4_of_isBadBin_false n u.1 (le_of_eq u.2.1) u.2.2
        ⟨ex.choose, ex.choose_spec.1, by rw [← dict4_length, ex.choose_spec.2, u.2.1]⟩
      left_inv := fun w => by
        apply Subtype.ext
        have hspec := (exists_red4_of_isBadBin_false n (dict4 w.1)
          (le_of_eq (by rw [dict4_length, w.2.2]))
          (isBadBin_dict4_of_isRed4Aux false w.1 w.2.1)).choose_spec
        exact dict4_injOn_isRed4 hspec.1 w.2.1 hspec.2
      right_inv := fun u => by
        apply Subtype.ext
        exact (exists_red4_of_isBadBin_false n u.1 (le_of_eq u.2.1) u.2.2).choose_spec.2 }
  have _ : Finite { u : List (Fin 2) // u.length = n ∧ isBadBin u = false } :=
    Finite.of_equiv _ e_good
  let e_split : { u : List (Fin 2) // u.length = n } ≃
      { u : List (Fin 2) // u.length = n ∧ isBadBin u = false } ⊕
      { u : List (Fin 2) // u.length = n ∧ isBadBin u = true } :=
    { toFun := fun u =>
        if h : isBadBin u.1 = false then Sum.inl ⟨u.1, u.2, h⟩
        else Sum.inr ⟨u.1, u.2, Bool.eq_true_of_not_eq_false h⟩
      invFun := fun s => match s with
        | Sum.inl u => ⟨u.1, u.2.1⟩
        | Sum.inr u => ⟨u.1, u.2.1⟩
      left_inv := fun u => by dsimp only; split_ifs <;> rfl
      right_inv := fun s => by rcases s with u | u <;> simp [u.2.2] }
  let e_pow : { u : List (Fin 2) // u.length = n } ≃ (Fin n → Fin 2) :=
    { toFun := fun u i => u.1[i.1]'(by rw [u.2]; exact i.2)
      invFun := fun f => ⟨List.ofFn f, List.length_ofFn⟩
      left_inv := fun u => Subtype.ext (List.ext_getElem (by simp [u.2]) (fun _ _ _ => by simp))
      right_inv := fun f => by ext i; simp }
  unfold countRed4 countBadBin
  rw [Nat.card_congr e_good, ← Nat.card_sum, ← Nat.card_congr e_split, Nat.card_congr e_pow]
  simp

private lemma countBadBin_zero : countBadBin 0 = 0 := by
  have hemp : IsEmpty { u : List (Fin 2) // u.length = 0 ∧ isBadBin u = true } :=
    ⟨fun u => by
      have : u.1 = [] := List.length_eq_zero_iff.mp u.2.1
      have h := u.2.2
      rw [this] at h
      simp [isBadBin] at h⟩
  unfold countBadBin
  exact Nat.card_of_isEmpty

private lemma countBadBin_one : countBadBin 1 = 1 := by
  have hfin := finite_bin_len 1
  have _ : Finite { u : List (Fin 2) // u.length = 1 ∧ isBadBin u = true } :=
    Finite.of_injective (fun u => (⟨u.1, u.2.1⟩ : { u : List (Fin 2) // u.length = 1 }))
      (fun _ _ h => Subtype.ext (Subtype.mk.inj h))
  let e : { u : List (Fin 2) // u.length = 1 ∧ isBadBin u = true } ≃ Unit :=
    { toFun := fun _ => ()
      invFun := fun _ => ⟨[1], rfl, rfl⟩
      left_inv := fun u => by
        apply Subtype.ext
        rcases hw : u.1 with _ | ⟨a, t⟩
        · have := u.2.1; simp [hw] at this
        · have ht : t = [] := by have := u.2.1; simp [hw] at this; exact this
          subst ht
          fin_cases a
          · have := u.2.2; simp [hw, isBadBin] at this
          · rfl
      right_inv := fun _ => rfl }
  unfold countBadBin
  rw [Nat.card_congr e, Nat.card_unique]

private lemma countBadBin_add_two (n : ℕ) : countBadBin (n + 2) = 2 * countBadBin n := by
  have _ := finite_bin_len (n + 2)
  have _ := finite_bin_len n
  have _ : Finite { u : List (Fin 2) // u.length = n + 2 ∧ isBadBin u = true } :=
    Finite.of_injective (fun u => (⟨u.1, u.2.1⟩ : { u : List (Fin 2) // u.length = n + 2 }))
      (fun _ _ h => Subtype.ext (Subtype.mk.inj h))
  have _ : Finite { u : List (Fin 2) // u.length = n ∧ isBadBin u = true } :=
    Finite.of_injective (fun u => (⟨u.1, u.2.1⟩ : { u : List (Fin 2) // u.length = n }))
      (fun _ _ h => Subtype.ext (Subtype.mk.inj h))
  let e : { u : List (Fin 2) // u.length = n + 2 ∧ isBadBin u = true } ≃
      Fin 2 × { u : List (Fin 2) // u.length = n ∧ isBadBin u = true } :=
    { toFun := fun u =>
        match h : u.1 with
        | [] => by exfalso; have := u.2.1; simp [h] at this
        | [_] => by exfalso; have := u.2.1; simp [h] at this
        | 0 :: _ :: _ => by exfalso; have := u.2.2; simp [h, isBadBin] at this
        | 1 :: b :: t => ⟨b, ⟨t, by have := u.2.1; simp [h] at this; exact this,
            by have := u.2.2; simp [h, isBadBin] at this; exact this⟩⟩
      invFun := fun p => ⟨1 :: p.1 :: p.2.1, by simp [p.2.2.1], by simpa [isBadBin] using p.2.2.2⟩
      left_inv := fun u => by
        apply Subtype.ext
        dsimp only
        split
        · exfalso; have := u.2.1; simp_all
        · exfalso; have := u.2.1; simp_all
        · exfalso; have := u.2.2; simp_all [isBadBin]
        · rename_i b t heq; exact heq.symm
      right_inv := fun p => by rcases p with ⟨b, ⟨t, ht1, ht2⟩⟩; rfl }
  unfold countBadBin
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_fin]

private lemma gen4_leadWord_props {K : Type*} [Field K] (α β γ : K) :
    let x : FreeAlgebra K (Fin 2) := FreeAlgebra.ι K 0
    let y : FreeAlgebra K (Fin 2) := FreeAlgebra.ι K 1
    let A₀ := x + α • 1
    let B₀ := A₀ * y
    let C₀ := y * (x + β • 1)
    let D₀ := y * y + γ • y
    (A₀ ≠ 0 ∧ leadWord A₀ = [0] ∧ polyDeg A₀ = 1) ∧
    (B₀ ≠ 0 ∧ leadWord B₀ = [0, 1] ∧ polyDeg B₀ = 2) ∧
    (C₀ ≠ 0 ∧ leadWord C₀ = [1, 0] ∧ polyDeg C₀ = 2) ∧
    (D₀ ≠ 0 ∧ leadWord D₀ = [1, 1] ∧ polyDeg D₀ = 2) := by
  intro x y A₀ B₀ C₀ D₀
  obtain ⟨hA, hB, hC⟩ := gen3_leadWord_props α β
  have hD_coeff11 : coeff ([1, 1] : List (Fin 2)) D₀ = 1 := by
    have hyy : y * y = evalWord (K := K) [1, 1] := by simp [y, evalWord]
    have hy1 : y = evalWord (K := K) [1] := by simp [y, evalWord]
    rw [show D₀ = y * y + γ • y from rfl, hyy, hy1, coeff_add, coeff_smul, coeff_evalWord, coeff_evalWord]
    simp
  have hD_ne : D₀ ≠ 0 := fun h0 => by rw [h0, coeff_zero] at hD_coeff11; exact one_ne_zero hD_coeff11.symm
  have hD_lead : leadWord D₀ = [1, 1] := by
    refine leadWord_eq_of_max (by rw [hD_coeff11]; exact one_ne_zero) fun w hw => ?_
    have hyy : y * y = evalWord (K := K) [1, 1] := by simp [y, evalWord]
    have hy1 : y = evalWord (K := K) [1] := by simp [y, evalWord]
    rw [show D₀ = y * y + γ • y from rfl, hyy, hy1, coeff_add, coeff_smul, coeff_evalWord, coeff_evalWord] at hw
    by_cases h11 : [1, 1] = w
    · exact Or.inr h11.symm
    · by_cases h1 : [1] = w
      · rw [← h1]; left; left; decide
      · simp [h11, h1] at hw
  have hD_deg : polyDeg D₀ = 2 := by
    rw [← length_leadWord_eq_polyDeg hD_ne, hD_lead]; rfl
  exact ⟨hA, hB, hC, ⟨hD_ne, hD_lead, hD_deg⟩⟩

private lemma split_nonred4_aux : ∀ (flag : Bool) (w : List (Fin 4)),
    isRed4Aux flag w = false →
    (flag = true ∧ ∃ k v, w = List.replicate k 3 ++ [0] ++ v ∨ w = List.replicate k 3 ++ [2] ++ v) ∨
    (∃ u k v, w = u ++ (1 :: List.replicate k 3 ++ [0]) ++ v ∨ w = u ++ (1 :: List.replicate k 3 ++ [2]) ++ v)
  | _, [], h => by simp [isRed4Aux] at h
  | false, a :: t, h => by
    fin_cases a
    · rcases split_nonred4_aux false t h with ⟨hflag, _⟩ | ⟨u, k, v, h0 | h2⟩
      · simp at hflag
      · exact Or.inr ⟨0 :: u, k, v, Or.inl (by simp [h0])⟩
      · exact Or.inr ⟨0 :: u, k, v, Or.inr (by simp [h2])⟩
    · rcases split_nonred4_aux true t h with ⟨_, k, v, h0 | h2⟩ | ⟨u, k, v, h0 | h2⟩
      · exact Or.inr ⟨[], k, v, Or.inl (by simp [h0])⟩
      · exact Or.inr ⟨[], k, v, Or.inr (by simp [h2])⟩
      · exact Or.inr ⟨1 :: u, k, v, Or.inl (by simp [h0])⟩
      · exact Or.inr ⟨1 :: u, k, v, Or.inr (by simp [h2])⟩
    · rcases split_nonred4_aux false t h with ⟨hflag, _⟩ | ⟨u, k, v, h0 | h2⟩
      · simp at hflag
      · exact Or.inr ⟨2 :: u, k, v, Or.inl (by simp [h0])⟩
      · exact Or.inr ⟨2 :: u, k, v, Or.inr (by simp [h2])⟩
    · rcases split_nonred4_aux false t h with ⟨hflag, _⟩ | ⟨u, k, v, h0 | h2⟩
      · simp at hflag
      · exact Or.inr ⟨3 :: u, k, v, Or.inl (by simp [h0])⟩
      · exact Or.inr ⟨3 :: u, k, v, Or.inr (by simp [h2])⟩
  | true, a :: t, h => by
    fin_cases a
    · exact Or.inl ⟨rfl, 0, t, Or.inl (by simp)⟩
    · rcases split_nonred4_aux true t h with ⟨_, k, v, h0 | h2⟩ | ⟨u, k, v, h0 | h2⟩
      · exact Or.inr ⟨[], k, v, Or.inl (by simp [h0])⟩
      · exact Or.inr ⟨[], k, v, Or.inr (by simp [h2])⟩
      · exact Or.inr ⟨1 :: u, k, v, Or.inl (by simp [h0])⟩
      · exact Or.inr ⟨1 :: u, k, v, Or.inr (by simp [h2])⟩
    · exact Or.inl ⟨rfl, 0, t, Or.inr (by simp)⟩
    · rcases split_nonred4_aux true t h with ⟨_, k, v, h0 | h2⟩ | ⟨u, k, v, h0 | h2⟩
      · exact Or.inl ⟨rfl, k + 1, v, Or.inl (by simp [List.replicate_succ, h0])⟩
      · exact Or.inl ⟨rfl, k + 1, v, Or.inr (by simp [List.replicate_succ, h2])⟩
      · exact Or.inr ⟨3 :: u, k, v, Or.inl (by simp [h0])⟩
      · exact Or.inr ⟨3 :: u, k, v, Or.inr (by simp [h2])⟩

private lemma split_nonred4 (w : List (Fin 4)) (h : isRed4 w = false) :
    ∃ u k v, w = u ++ (1 :: List.replicate k 3 ++ [0]) ++ v ∨
      w = u ++ (1 :: List.replicate k 3 ++ [2]) ++ v := by
  rcases split_nonred4_aux false w h with ⟨hflag, _⟩ | hres
  · simp at hflag
  · exact hres

/-! #### Overlap-Free Confluence Machinery for `K₀`-Truncated Ideals in `FreeAlgebra K (Fin 4)` -/

private def splitThrees : List (Fin 4) → ℕ × List (Fin 4)
  | 3 :: t => let r := splitThrees t; (r.1 + 1, r.2)
  | w => (0, w)

private lemma splitThrees_cons_three (t : List (Fin 4)) :
    splitThrees (3 :: t) = ((splitThrees t).1 + 1, (splitThrees t).2) := rfl

private lemma splitThrees_spec : ∀ w : List (Fin 4),
    let r := splitThrees w
    w = List.replicate r.1 3 ++ r.2 ∧ r.2.head? ≠ some 3
  | [] => ⟨rfl, by simp [splitThrees]⟩
  | a :: t => by
    fin_cases a
    · exact ⟨rfl, by simp [splitThrees]⟩
    · exact ⟨rfl, by simp [splitThrees]⟩
    · exact ⟨rfl, by simp [splitThrees]⟩
    · have ih := splitThrees_spec t
      change 3 :: t = List.replicate (splitThrees (3 :: t)).1 3 ++ (splitThrees (3 :: t)).2 ∧
        (splitThrees (3 :: t)).2.head? ≠ some 3
      rw [splitThrees_cons_three, List.replicate_succ, List.cons_append]
      exact ⟨congrArg (3 :: ·) ih.1, ih.2⟩

private lemma splitThrees_replicate (k : ℕ) {rest : List (Fin 4)} (hrest : rest.head? ≠ some 3) :
    splitThrees (List.replicate k 3 ++ rest) = (k, rest) := by
  induction k with
  | zero =>
    rcases rest with _ | ⟨a, t⟩
    · rfl
    · have ha : a ≠ 3 := fun h => hrest (by simp [h])
      fin_cases a <;> first | rfl | exact absurd rfl ha
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, splitThrees_cons_three, ih]

private def matchRedexHead (K₀ : ℕ) : List (Fin 4) → Option (List (Fin 4) × List (Fin 4))
  | 1 :: t =>
    let r := splitThrees t
    if r.1 < K₀ then
      match r.2 with
      | 0 :: v => some (1 :: List.replicate r.1 3 ++ [0], v)
      | 2 :: v => some (1 :: List.replicate r.1 3 ++ [2], v)
      | _ => none
    else none
  | _ => none

private lemma matchRedexHead_cons_one (K₀ : ℕ) (t : List (Fin 4)) :
    matchRedexHead K₀ (1 :: t) =
      let r := splitThrees t
      if r.1 < K₀ then
        match r.2 with
        | 0 :: v => some ((1 : Fin 4) :: List.replicate r.1 (3 : Fin 4) ++ [(0 : Fin 4)], v)
        | 2 :: v => some ((1 : Fin 4) :: List.replicate r.1 (3 : Fin 4) ++ [(2 : Fin 4)], v)
        | _ => none
      else none := rfl

private def findLeftmostRedex (K₀ : ℕ) :
    List (Fin 4) → Option (List (Fin 4) × List (Fin 4) × List (Fin 4))
  | [] => none
  | a :: t =>
    match matchRedexHead K₀ (a :: t) with
    | some (p, v) => some ([], p, v)
    | none =>
      match findLeftmostRedex K₀ t with
      | some (u, p, v) => some (a :: u, p, v)
      | none => none

private def IsRedex (K₀ : ℕ) (p : List (Fin 4)) : Prop :=
  ∃ k < K₀, p = 1 :: List.replicate k 3 ++ [0] ∨ p = 1 :: List.replicate k 3 ++ [2]

private lemma isRedex_head_last {K₀ : ℕ} {p : List (Fin 4)} (hp : IsRedex K₀ p) :
    2 ≤ p.length ∧
    p.head? = some 1 ∧
    (∀ i, 0 < i → i + 1 < p.length → p[i]? = some 3) ∧
    (p[p.length - 1]? = some 0 ∨ p[p.length - 1]? = some 2) := by
  rcases hp with ⟨k, _, rfl | rfl⟩
  · refine ⟨by simp, rfl, fun i hi1 hi2 => ?_, Or.inl ?_⟩
    · have hk : i - 1 < k := by simp at hi2; omega
      rcases i with _ | i'
      · omega
      · rw [List.cons_append, List.getElem?_cons_succ, List.getElem?_append_left (by simp; exact hk),
          List.getElem?_replicate, ite_eq_left (by omega)]
    · have hlen : (1 :: List.replicate k (3 : Fin 4) ++ [0]).length - 1 = k + 1 := by simp
      rw [hlen, List.cons_append, List.getElem?_cons_succ, List.getElem?_append_right (by simp),
        List.length_replicate, Nat.sub_self]
      rfl
  · refine ⟨by simp, rfl, fun i hi1 hi2 => ?_, Or.inr ?_⟩
    · have hk : i - 1 < k := by simp at hi2; omega
      rcases i with _ | i'
      · omega
      · rw [List.cons_append, List.getElem?_cons_succ, List.getElem?_append_left (by simp; exact hk),
          List.getElem?_replicate, ite_eq_left (by omega)]
    · have hlen : (1 :: List.replicate k (3 : Fin 4) ++ [2]).length - 1 = k + 1 := by simp
      rw [hlen, List.cons_append, List.getElem?_cons_succ, List.getElem?_append_right (by simp),
        List.length_replicate, Nat.sub_self]
      rfl

private lemma redex_disjoint_ordered {K₀ : ℕ} {u₁ p₁ v₁ u₂ p₂ v₂ : List (Fin 4)}
    (hp₁ : IsRedex K₀ p₁) (hp₂ : IsRedex K₀ p₂)
    (heq : u₁ ++ p₁ ++ v₁ = u₂ ++ p₂ ++ v₂) (hle : u₁.length ≤ u₂.length) :
    (u₁ = u₂ ∧ p₁ = p₂ ∧ v₁ = v₂) ∨ u₁.length + p₁.length ≤ u₂.length := by
  obtain ⟨hp₁_len, hp₁_hd, hp₁_mid, hp₁_end⟩ := isRedex_head_last hp₁
  obtain ⟨hp₂_len, hp₂_hd, hp₂_mid, _⟩ := isRedex_head_last hp₂
  by_cases hlt : u₁.length < u₂.length
  · right
    by_contra hbad
    have hgt : u₂.length < u₁.length + p₁.length := Nat.lt_of_not_ge hbad
    let j := u₂.length - u₁.length
    have hj1 : 0 < j := by omega
    have hj_lt : j < p₁.length := by omega
    have hget1 : (u₁ ++ p₁ ++ v₁)[u₂.length]? = p₁[j]? := by
      rw [List.append_assoc, List.getElem?_append_right hle]
      rw [List.getElem?_append_left hj_lt]
    have hget2 : (u₂ ++ p₂ ++ v₂)[u₂.length]? = p₂[0]? := by
      rw [List.append_assoc, List.getElem?_append_right le_rfl, Nat.sub_self,
        List.getElem?_append_left (by omega)]
    have h0_p2 : p₂[0]? = some 1 := by
      rcases p₂ with _ | ⟨a, _⟩
      · simp at hp₂_hd
      · simpa using hp₂_hd
    rw [heq, hget2, h0_p2] at hget1
    by_cases hj_last : j + 1 < p₁.length
    · rw [hp₁_mid j hj1 hj_last] at hget1
      simp at hget1
    · have hj_eq : j = p₁.length - 1 := by omega
      rw [hj_eq] at hget1
      rcases hp₁_end with h0 | h2
      · rw [h0] at hget1; simp at hget1
      · rw [h2] at hget1; simp at hget1
  · left
    have hu_len : u₁.length = u₂.length := by omega
    have hu_eq : u₁ = u₂ := by
      have htake := congrArg (List.take u₁.length) heq
      rw [List.append_assoc, List.append_assoc, List.take_left, hu_len, List.take_left] at htake
      exact htake
    subst hu_eq
    have hrest : p₁ ++ v₁ = p₂ ++ v₂ :=
      List.append_cancel_left (as := u₁) (by simpa [List.append_assoc] using heq)
    have hp_len : p₁.length = p₂.length := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with h12 | h21
      · have h1 : (p₁ ++ v₁)[p₁.length - 1]? = p₁[p₁.length - 1]? :=
          List.getElem?_append_left (by omega)
        have h2 : (p₂ ++ v₂)[p₁.length - 1]? = p₂[p₁.length - 1]? :=
          List.getElem?_append_left (by omega)
        rw [hrest, h2, hp₂_mid (p₁.length - 1) (by omega) (by omega)] at h1
        rcases hp₁_end with h0 | h2'
        · rw [h0] at h1; simp at h1
        · rw [h2'] at h1; simp at h1
      · have h1 : (p₁ ++ v₁)[p₂.length - 1]? = p₁[p₂.length - 1]? :=
          List.getElem?_append_left (by omega)
        have h2 : (p₂ ++ v₂)[p₂.length - 1]? = p₂[p₂.length - 1]? :=
          List.getElem?_append_left (by omega)
        rw [← hrest, h1, hp₁_mid (p₂.length - 1) (by omega) (by omega)] at h2
        rcases (isRedex_head_last hp₂).2.2.2 with h0 | h2'
        · rw [h0] at h2; simp at h2
        · rw [h2'] at h2; simp at h2
    have hp_eq : p₁ = p₂ := by
      have htake := congrArg (List.take p₁.length) hrest
      rw [List.take_left] at htake
      rw [hp_len, List.take_left] at htake
      exact htake
    subst hp_eq
    exact ⟨rfl, rfl, List.append_cancel_left hrest⟩

private lemma matchRedexHead_some_iff {K₀ : ℕ} {w p v : List (Fin 4)} :
    matchRedexHead K₀ w = some (p, v) ↔ IsRedex K₀ p ∧ w = p ++ v := by
  constructor
  · intro h
    rcases w with _ | ⟨a, t⟩
    · simp [matchRedexHead] at h
    fin_cases a
    · simp [matchRedexHead] at h
    · change matchRedexHead K₀ (1 :: t) = some (p, v) at h
      rw [matchRedexHead_cons_one] at h
      dsimp only at h
      have hsp := splitThrees_spec t
      by_cases hk : (splitThrees t).1 < K₀
      · rw [ite_eq_left hk] at h
        rcases hrest : (splitThrees t).2 with _ | ⟨b, v'⟩
        · rw [hrest] at h; simp at h
        · fin_cases b
          · rw [hrest] at h; dsimp at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            refine ⟨⟨_, hk, Or.inl rfl⟩, ?_⟩
            have ht_eq := hsp.1
            rw [hrest] at ht_eq
            conv_lhs => rw [ht_eq]
            simp
          · rw [hrest] at h; dsimp at h; simp at h
          · rw [hrest] at h; dsimp at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            refine ⟨⟨_, hk, Or.inr rfl⟩, ?_⟩
            have ht_eq := hsp.1
            rw [hrest] at ht_eq
            conv_lhs => rw [ht_eq]
            simp
          · rw [hrest] at h; dsimp at h; simp at h
      · rw [ite_eq_right hk] at h; simp at h
    · simp [matchRedexHead] at h
    · simp [matchRedexHead] at h
  · rintro ⟨⟨k, hk, rfl | rfl⟩, rfl⟩
    · rw [List.append_assoc, List.cons_append, matchRedexHead_cons_one]
      dsimp only
      rw [splitThrees_replicate k (by simp), ite_eq_left hk]
      rfl
    · rw [List.append_assoc, List.cons_append, matchRedexHead_cons_one]
      dsimp only
      rw [splitThrees_replicate k (by simp), ite_eq_left hk]
      rfl

private lemma findLeftmostRedex_some {K₀ : ℕ} {w u p v : List (Fin 4)}
    (h : findLeftmostRedex K₀ w = some (u, p, v)) :
    IsRedex K₀ p ∧ u ++ p ++ v = w ∧
    ∀ u' p' v', IsRedex K₀ p' → u' ++ p' ++ v' = w → u.length ≤ u'.length := by
  induction w generalizing u p v with
  | nil => simp [findLeftmostRedex] at h
  | cons a t ih =>
    dsimp only [findLeftmostRedex] at h
    cases hm : matchRedexHead K₀ (a :: t) with
    | some pv =>
      rw [hm] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      obtain ⟨hp, heq⟩ := matchRedexHead_some_iff.mp hm
      exact ⟨hp, heq.symm, fun _ _ _ _ _ => Nat.zero_le _⟩
    | none =>
      rw [hm] at h
      cases hf : findLeftmostRedex K₀ t with
      | none => rw [hf] at h; simp at h
      | some upv =>
        rcases upv with ⟨u₀, p₀, v₀⟩
        rw [hf] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl⟩
        obtain ⟨hp, heq, hmin⟩ := ih hf
        refine ⟨hp, by simp [heq], fun u' p' v' hp' heq' => ?_⟩
        rcases u' with _ | ⟨a', u''⟩
        · exfalso
          have hsome := matchRedexHead_some_iff.mpr ⟨hp', by simpa using heq'.symm⟩
          rw [hm] at hsome; simp at hsome
        · simp only [List.cons_append, List.cons.injEq] at heq'
          have hle := hmin u'' p' v' hp' (by simpa [List.append_assoc] using heq'.2)
          simp only [List.length_cons]
          omega

private lemma findLeftmostRedex_none {K₀ : ℕ} {w : List (Fin 4)}
    (h : findLeftmostRedex K₀ w = none) :
    ∀ u p v, IsRedex K₀ p → u ++ p ++ v = w → False := by
  induction w with
  | nil =>
    intro u p v hp heq
    have := (isRedex_head_last hp).1
    have hlen := congrArg List.length heq
    simp only [List.length_append, List.length_nil] at hlen
    omega
  | cons a t ih =>
    dsimp only [findLeftmostRedex] at h
    cases hm : matchRedexHead K₀ (a :: t) with
    | some pv => rw [hm] at h; simp at h
    | none =>
      rw [hm] at h
      cases hf : findLeftmostRedex K₀ t with
      | some upv => rw [hf] at h; simp at h
      | none =>
        intro u p v hp heq
        rcases u with _ | ⟨a', u'⟩
        · have hsome := matchRedexHead_some_iff.mpr ⟨hp, by simpa using heq.symm⟩
          rw [hm] at hsome; simp at hsome
        · simp only [List.cons_append, List.cons.injEq] at heq
          exact ih hf u' p v hp (by simpa [List.append_assoc] using heq.2)

private noncomputable def redexRHS {K : Type*} [Field K] (c γ : K) :
    List (Fin 4) → FreeAlgebra K (Fin 4)
  | 1 :: t =>
    let r := splitThrees t
    match r.2 with
    | [0] => evalWord (0 :: List.replicate r.1 3 ++ [2]) - c • evalWord (1 :: List.replicate r.1 3)
    | [2] => evalWord (0 :: List.replicate (r.1 + 1) 3 ++ [0]) +
        c • evalWord (0 :: List.replicate (r.1 + 1) 3) - γ • evalWord (0 :: List.replicate r.1 3 ++ [2])
    | _ => 0
  | _ => 0

private lemma redexRHS_cons_one {K : Type*} [Field K] (c γ : K) (t : List (Fin 4)) :
    redexRHS c γ (1 :: t) =
      let r := splitThrees t
      match r.2 with
      | [0] => evalWord (0 :: List.replicate r.1 3 ++ [2]) - c • evalWord (1 :: List.replicate r.1 3)
      | [2] => evalWord (0 :: List.replicate (r.1 + 1) 3 ++ [0]) +
          c • evalWord (0 :: List.replicate (r.1 + 1) 3) - γ • evalWord (0 :: List.replicate r.1 3 ++ [2])
      | _ => 0 := rfl

private lemma redexRHS_A {K : Type*} [Field K] (c γ : K) (k : ℕ) :
    redexRHS c γ (1 :: List.replicate k 3 ++ [0]) =
      evalWord (0 :: List.replicate k 3 ++ [2]) - c • evalWord (1 :: List.replicate k 3) := by
  rw [List.cons_append, redexRHS_cons_one]
  dsimp only
  rw [splitThrees_replicate k (by simp)]
  rfl

private lemma redexRHS_C {K : Type*} [Field K] (c γ : K) (k : ℕ) :
    redexRHS c γ (1 :: List.replicate k 3 ++ [2]) =
      evalWord (0 :: List.replicate (k + 1) 3 ++ [0]) +
        c • evalWord (0 :: List.replicate (k + 1) 3) - γ • evalWord (0 :: List.replicate k 3 ++ [2]) := by
  rw [List.cons_append, redexRHS_cons_one]
  dsimp only
  rw [splitThrees_replicate k (by simp)]
  rfl

private lemma coeff_add_ne_zero {K A : Type*} [Field K] {q : List A} {x y : FreeAlgebra K A}
    (h : coeff q (x + y) ≠ 0) : coeff q x ≠ 0 ∨ coeff q y ≠ 0 := by
  by_contra hboth
  simp only [not_or, not_not] at hboth
  exact h (by rw [coeff_add, hboth.1, hboth.2, add_zero])

private lemma coeff_sub_ne_zero {K A : Type*} [Field K] {q : List A} {x y : FreeAlgebra K A}
    (h : coeff q (x - y) ≠ 0) : coeff q x ≠ 0 ∨ coeff q y ≠ 0 := by
  by_contra hboth
  simp only [not_or, not_not] at hboth
  apply h
  have h1 := coeff_add (K := K) q (x - y) y
  rw [sub_add_cancel, hboth.1, hboth.2, add_zero] at h1
  exact h1.symm

private lemma coeff_smul_ne_zero {K A : Type*} [Field K] {q : List A} {a : K} {x : FreeAlgebra K A}
    (h : coeff q (a • x) ≠ 0) : coeff q x ≠ 0 :=
  fun hx => h (by rw [coeff_smul, hx, mul_zero])

private lemma redexRHS_support_lt {K : Type*} [Field K] (c γ : K) {K₀ : ℕ}
    {u p v : List (Fin 4)} (hp : IsRedex K₀ p)
    {q : List (Fin 4)} (hq : coeff q (evalWord u * redexRHS c γ p * evalWord v) ≠ 0) :
    Prod.Lex (· < ·) (· < ·) (weight4 q, q.count (1 : Fin 4))
      (weight4 (u ++ p ++ v), (u ++ p ++ v).count (1 : Fin 4)) := by
  have hterm_lt : ∀ (q₀ : List (Fin 4)),
      Prod.Lex (· < ·) (· < ·) (weight4 (u ++ q₀ ++ v), (u ++ q₀ ++ v).count (1 : Fin 4))
        (weight4 (u ++ p ++ v), (u ++ p ++ v).count (1 : Fin 4)) →
      coeff (K := K) q (evalWord (K := K) u * evalWord q₀ * evalWord v) ≠ 0 →
      Prod.Lex (· < ·) (· < ·) (weight4 q, q.count (1 : Fin 4))
        (weight4 (u ++ p ++ v), (u ++ p ++ v).count (1 : Fin 4)) := by
    intro q₀ hq₀_lt hc
    rw [← evalWord_append, ← evalWord_append, coeff_evalWord] at hc
    split_ifs at hc with heq
    · subst heq; exact hq₀_lt
    · exact absurd rfl hc
  rcases hp with ⟨k, _, rfl | rfl⟩
  · rw [redexRHS_A, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc] at hq
    rcases coeff_sub_ne_zero hq with h1 | h2
    · refine hterm_lt (0 :: List.replicate k 3 ++ [2]) ?_ h1
      have hwt : weight4 (u ++ (0 :: List.replicate k 3 ++ [2]) ++ v) =
          weight4 (u ++ (1 :: List.replicate k 3 ++ [0]) ++ v) := by
        simp only [weight4_append, weight4_cons, w4]
        omega
      rw [hwt]
      apply Prod.Lex.right
      simp only [List.count_append, List.cons_append, List.count_cons, List.count_nil,
        count_one_replicate_three]
      simp
    · refine hterm_lt (1 :: List.replicate k 3) ?_ (coeff_smul_ne_zero h2)
      apply Prod.Lex.left
      simp only [weight4_append, weight4_cons, weight4_nil, w4]
      omega
  · rw [redexRHS_C, mul_sub, mul_add, sub_mul, add_mul, mul_smul_comm, smul_mul_assoc,
      mul_smul_comm, smul_mul_assoc] at hq
    rcases coeff_sub_ne_zero hq with h12 | h3
    · rcases coeff_add_ne_zero h12 with h1 | h2
      · refine hterm_lt (0 :: List.replicate (k + 1) 3 ++ [0]) ?_ h1
        have hwt : weight4 (u ++ (0 :: List.replicate (k + 1) 3 ++ [0]) ++ v) =
            weight4 (u ++ (1 :: List.replicate k 3 ++ [2]) ++ v) := by
          rw [List.replicate_succ]
          simp only [weight4_append, weight4_cons, weight4_nil, w4]
          omega
        rw [hwt]
        apply Prod.Lex.right
        simp only [List.count_append, List.cons_append, List.count_cons, List.count_nil,
          count_one_replicate_three]
        simp
      · refine hterm_lt (0 :: List.replicate (k + 1) 3) ?_ (coeff_smul_ne_zero h2)
        apply Prod.Lex.left
        rw [List.replicate_succ]
        simp only [weight4_append, weight4_cons, weight4_nil, w4]
        omega
    · refine hterm_lt (0 :: List.replicate k 3 ++ [2]) ?_ (coeff_smul_ne_zero h3)
      apply Prod.Lex.left
      simp only [weight4_append, weight4_cons, weight4_nil, w4]
      omega

private noncomputable def nfWord {K : Type*} [Field K] (c γ : K) (K₀ : ℕ) :
    List (Fin 4) → FreeAlgebra K (Fin 4) :=
  let meas : List (Fin 4) → ℕ × ℕ := fun w => (weight4 w, w.count (1 : Fin 4))
  have hwf : WellFounded (InvImage (Prod.Lex (· < ·) (· < ·)) meas) :=
    InvImage.wf meas (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf
  hwf.fix fun w rec =>
    match h : findLeftmostRedex K₀ w with
    | none => evalWord w
    | some (u, p, v) =>
      let rhs := evalWord u * redexRHS c γ p * evalWord v
      ∑ q ∈ (toMA rhs).coeff.support.attach,
        (toMA rhs).coeff q.1 • rec (FreeMonoid.toList q.1) (by
          have hred := findLeftmostRedex_some h
          have hsupp : coeff (FreeMonoid.toList q.1) rhs ≠ 0 := by
            simpa [coeff] using Finsupp.mem_support_iff.mp q.2
          have hlt := redexRHS_support_lt c γ hred.1 hsupp
          rwa [hred.2.1] at hlt)

private noncomputable def nf {K : Type*} [Field K] (c γ : K) (K₀ : ℕ) :
    FreeAlgebra K (Fin 4) →ₗ[K] FreeAlgebra K (Fin 4) where
  toFun f := ∑ q ∈ (toMA f).coeff.support, (toMA f).coeff q • nfWord c γ K₀ (FreeMonoid.toList q)
  map_add' f g := by
    classical
    have hcoeff : ∀ x : FreeAlgebra K (Fin 4),
        ∑ q ∈ (toMA x).coeff.support, (toMA x).coeff q • nfWord c γ K₀ (FreeMonoid.toList q) =
          (toMA x).coeff.sum (fun q r => r • nfWord c γ K₀ (FreeMonoid.toList q)) := fun _ => rfl
    rw [hcoeff, hcoeff, hcoeff, map_add]
    change ((toMA f).coeff + (toMA g).coeff).sum (fun q r => r • nfWord c γ K₀ (FreeMonoid.toList q)) = _
    exact Finsupp.sum_add_index' (fun _ => zero_smul K _) (fun _ _ _ => add_smul _ _ _)
  map_smul' a f := by
    classical
    by_cases ha : a = 0
    · subst ha
      simp only [zero_smul, RingHom.id_apply]
      simp
    · rw [map_smul, RingHom.id_apply]
      change ∑ q ∈ (a • (toMA f).coeff).support, (a • (toMA f).coeff) q • nfWord c γ K₀ (FreeMonoid.toList q) =
        a • ∑ q ∈ (toMA f).coeff.support, (toMA f).coeff q • nfWord c γ K₀ (FreeMonoid.toList q)
      rw [Finsupp.support_smul_eq ha, Finset.smul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, smul_smul]

private lemma nf_evalWord {K : Type*} [Field K] (c γ : K) (K₀ : ℕ) (w : List (Fin 4)) :
    nf c γ K₀ (evalWord w) = nfWord c γ K₀ w := by
  classical
  dsimp only [nf, LinearMap.coe_mk, AddHom.coe_mk]
  rw [toMA_evalWord]
  change ∑ q ∈ (Finsupp.single (FreeMonoid.ofList w) (1 : K)).support,
      (Finsupp.single (FreeMonoid.ofList w) (1 : K)) q • nfWord c γ K₀ (FreeMonoid.toList q) =
    nfWord c γ K₀ w
  simp [Finsupp.support_single]

private lemma nfWord_none {K : Type*} [Field K] (c γ : K) (K₀ : ℕ) {w : List (Fin 4)}
    (h : findLeftmostRedex K₀ w = none) :
    nfWord c γ K₀ w = evalWord w := by
  unfold nfWord
  rw [WellFounded.fix_eq]
  dsimp only
  rw [h]

private lemma nfWord_some {K : Type*} [Field K] (c γ : K) (K₀ : ℕ) {w u p v : List (Fin 4)}
    (h : findLeftmostRedex K₀ w = some (u, p, v)) :
    nfWord c γ K₀ w = nf c γ K₀ (evalWord u * redexRHS c γ p * evalWord v) := by
  unfold nfWord
  conv_lhs => rw [WellFounded.fix_eq]
  dsimp only
  rw [h]
  dsimp only [nf, LinearMap.coe_mk, AddHom.coe_mk]
  exact Finset.sum_attach (toMA (evalWord u * redexRHS c γ p * evalWord v)).coeff.support
    (fun q => (toMA (evalWord u * redexRHS c γ p * evalWord v)).coeff q •
      nfWord c γ K₀ (FreeMonoid.toList q))

private lemma nf_mul_redex_site {K : Type*} [Field K] (c γ : K) (K₀ : ℕ) :
    ∀ (w u p v : List (Fin 4)), IsRedex K₀ p → u ++ p ++ v = w →
      nfWord c γ K₀ w = nf c γ K₀ (evalWord u * redexRHS c γ p * evalWord v) := by
  let meas : List (Fin 4) → ℕ × ℕ := fun w => (weight4 w, w.count (1 : Fin 4))
  have hwf : WellFounded (InvImage (Prod.Lex (· < ·) (· < ·)) meas) :=
    InvImage.wf meas (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf
  intro w
  induction w using hwf.induction with
  | h w ih =>
    intro u p v hp heq
    cases hf : findLeftmostRedex K₀ w with
    | none =>
      exfalso
      exact findLeftmostRedex_none hf u p v hp heq
    | some upv₀ =>
      rcases upv₀ with ⟨u₀, p₀, v₀⟩
      obtain ⟨hp₀, heq₀, hmin₀⟩ := findLeftmostRedex_some hf
      have hle := hmin₀ u p v hp heq
      rcases redex_disjoint_ordered hp₀ hp (heq₀.trans heq.symm) hle with ⟨rfl, rfl, rfl⟩ | hdisj
      · exact nfWord_some c γ K₀ hf
      · let mid := u.drop (u₀.length + p₀.length)
        have hu_split : u = u₀ ++ p₀ ++ mid := by
          have htake := congrArg (List.take (u₀.length + p₀.length)) (heq₀.trans heq.symm)
          rw [show u₀.length + p₀.length = (u₀ ++ p₀).length from List.length_append.symm,
            List.take_left, List.append_assoc u p v, List.length_append,
            List.take_append_of_le_length hdisj] at htake
          conv_lhs => rw [← List.take_append_drop (u₀.length + p₀.length) u, ← htake]
        have hv₀_split : v₀ = mid ++ p ++ v := by
          have h1 := heq₀.trans heq.symm
          rw [hu_split] at h1
          simp only [List.append_assoc] at h1
          have h2 := List.append_cancel_left (List.append_cancel_left h1)
          simpa [List.append_assoc] using h2
        rw [nfWord_some c γ K₀ hf]
        have hLHS_exp : nf c γ K₀ (evalWord u₀ * redexRHS c γ p₀ * evalWord v₀) =
            ∑ q₀ ∈ (toMA (evalWord u₀ * redexRHS c γ p₀ * evalWord (mid ++ p ++ v))).coeff.support,
              (toMA (evalWord u₀ * redexRHS c γ p₀ * evalWord (mid ++ p ++ v))).coeff q₀ •
                nfWord c γ K₀ (FreeMonoid.toList q₀) := by
          rw [hv₀_split]
          rfl
        have hLHS_simp : nf c γ K₀ (evalWord u₀ * redexRHS c γ p₀ * evalWord v₀) =
            ∑ q₀ ∈ (toMA (redexRHS c γ p₀)).coeff.support,
              (toMA (redexRHS c γ p₀)).coeff q₀ •
                nfWord c γ K₀ (u₀ ++ FreeMonoid.toList q₀ ++ mid ++ p ++ v) := by
          have hrhs_sum : evalWord (K := K) u₀ * redexRHS c γ p₀ * evalWord v₀ =
              ∑ q₀ ∈ (toMA (redexRHS c γ p₀)).coeff.support,
                (toMA (redexRHS c γ p₀)).coeff q₀ •
                  evalWord (u₀ ++ FreeMonoid.toList q₀ ++ mid ++ p ++ v) := by
            conv_lhs => rw [← sum_coeff_evalWord (redexRHS c γ p₀)]
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun q₀ _ => ?_
            rw [mul_smul_comm, smul_mul_assoc, hv₀_split]
            simp only [evalWord_append, mul_assoc]
          rw [hrhs_sum, map_sum]
          refine Finset.sum_congr rfl fun q₀ _ => ?_
          rw [map_smul, nf_evalWord]
        have hRHS_simp : nf c γ K₀ (evalWord u * redexRHS c γ p * evalWord v) =
            ∑ q ∈ (toMA (redexRHS c γ p)).coeff.support,
              (toMA (redexRHS c γ p)).coeff q •
                nfWord c γ K₀ (u₀ ++ p₀ ++ mid ++ FreeMonoid.toList q ++ v) := by
          have hrhs_sum : evalWord (K := K) u * redexRHS c γ p * evalWord v =
              ∑ q ∈ (toMA (redexRHS c γ p)).coeff.support,
                (toMA (redexRHS c γ p)).coeff q •
                  evalWord (u₀ ++ p₀ ++ mid ++ FreeMonoid.toList q ++ v) := by
            conv_lhs => rw [← sum_coeff_evalWord (redexRHS c γ p)]
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun q _ => ?_
            rw [mul_smul_comm, smul_mul_assoc, hu_split]
            simp only [evalWord_append, mul_assoc]
          rw [hrhs_sum, map_sum]
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [map_smul, nf_evalWord]
        rw [hLHS_simp, hRHS_simp]
        have hLHS2 : (∑ q₀ ∈ (toMA (redexRHS c γ p₀)).coeff.support,
              (toMA (redexRHS c γ p₀)).coeff q₀ •
                nfWord c γ K₀ (u₀ ++ FreeMonoid.toList q₀ ++ mid ++ p ++ v)) =
            ∑ q₀ ∈ (toMA (redexRHS c γ p₀)).coeff.support,
              ∑ q ∈ (toMA (redexRHS c γ p)).coeff.support,
                ((toMA (redexRHS c γ p₀)).coeff q₀ * (toMA (redexRHS c γ p)).coeff q) •
                  nfWord c γ K₀ (u₀ ++ FreeMonoid.toList q₀ ++ mid ++ FreeMonoid.toList q ++ v) := by
          refine Finset.sum_congr rfl fun q₀ hq₀ => ?_
          have hsupp : coeff (FreeMonoid.toList q₀) (evalWord ([] : List (Fin 4)) * redexRHS c γ p₀ * evalWord ([] : List (Fin 4))) ≠ 0 := by
            simpa [evalWord_nil, coeff] using Finsupp.mem_support_iff.mp hq₀
          have hlt0 := redexRHS_support_lt c γ hp₀ hsupp
          have hlt_w : Prod.Lex (· < ·) (· < ·)
              (meas (u₀ ++ FreeMonoid.toList q₀ ++ mid ++ p ++ v)) (meas w) := by
            rw [← heq₀, hv₀_split]
            dsimp only [meas]
            rw [Prod.lex_iff] at hlt0
            simp only [List.nil_append, List.append_nil] at hlt0
            rcases hlt0 with hwt | ⟨hwt, hcnt⟩
            · apply Prod.Lex.left
              simp only [weight4_append] at hwt ⊢
              omega
            · have hwt_eq : weight4 (u₀ ++ FreeMonoid.toList q₀ ++ mid ++ p ++ v) =
                  weight4 (u₀ ++ p₀ ++ (mid ++ p ++ v)) := by
                simp only [weight4_append] at hwt ⊢
                omega
              rw [hwt_eq]
              apply Prod.Lex.right
              simp only [List.count_append] at hcnt ⊢
              omega
          have hih := ih (u₀ ++ FreeMonoid.toList q₀ ++ mid ++ p ++ v) hlt_w
            (u₀ ++ FreeMonoid.toList q₀ ++ mid) p v hp (by simp [List.append_assoc])
          rw [hih]
          have hrhs_p : evalWord (K := K) (u₀ ++ FreeMonoid.toList q₀ ++ mid) * redexRHS c γ p * evalWord v =
              ∑ q ∈ (toMA (redexRHS c γ p)).coeff.support,
                (toMA (redexRHS c γ p)).coeff q •
                  evalWord (u₀ ++ FreeMonoid.toList q₀ ++ mid ++ FreeMonoid.toList q ++ v) := by
            conv_lhs => rw [← sum_coeff_evalWord (redexRHS c γ p)]
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun q _ => ?_
            rw [mul_smul_comm, smul_mul_assoc]
            simp only [evalWord_append, mul_assoc]
          rw [hrhs_p, map_sum, Finset.smul_sum]
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [map_smul, nf_evalWord, smul_smul]
        have hRHS2 : (∑ q ∈ (toMA (redexRHS c γ p)).coeff.support,
              (toMA (redexRHS c γ p)).coeff q •
                nfWord c γ K₀ (u₀ ++ p₀ ++ mid ++ FreeMonoid.toList q ++ v)) =
            ∑ q ∈ (toMA (redexRHS c γ p)).coeff.support,
              ∑ q₀ ∈ (toMA (redexRHS c γ p₀)).coeff.support,
                ((toMA (redexRHS c γ p₀)).coeff q₀ * (toMA (redexRHS c γ p)).coeff q) •
                  nfWord c γ K₀ (u₀ ++ FreeMonoid.toList q₀ ++ mid ++ FreeMonoid.toList q ++ v) := by
          refine Finset.sum_congr rfl fun q hq => ?_
          have hsupp : coeff (FreeMonoid.toList q) (evalWord ([] : List (Fin 4)) * redexRHS c γ p * evalWord ([] : List (Fin 4))) ≠ 0 := by
            simpa [evalWord_nil, coeff] using Finsupp.mem_support_iff.mp hq
          have hlt0 := redexRHS_support_lt c γ hp hsupp
          have hlt_w : Prod.Lex (· < ·) (· < ·)
              (meas (u₀ ++ p₀ ++ mid ++ FreeMonoid.toList q ++ v)) (meas w) := by
            rw [← heq, hu_split]
            dsimp only [meas]
            rw [Prod.lex_iff] at hlt0
            simp only [List.nil_append, List.append_nil] at hlt0
            rcases hlt0 with hwt | ⟨hwt, hcnt⟩
            · apply Prod.Lex.left
              simp only [weight4_append] at hwt ⊢
              omega
            · have hwt_eq : weight4 (u₀ ++ p₀ ++ mid ++ FreeMonoid.toList q ++ v) =
                  weight4 (u₀ ++ p₀ ++ mid ++ p ++ v) := by
                simp only [weight4_append] at hwt ⊢
                omega
              rw [hwt_eq]
              apply Prod.Lex.right
              simp only [List.count_append] at hcnt ⊢
              omega
          have hih := ih (u₀ ++ p₀ ++ mid ++ FreeMonoid.toList q ++ v) hlt_w
            u₀ p₀ (mid ++ FreeMonoid.toList q ++ v) hp₀ (by simp [List.append_assoc])
          rw [hih]
          have hrhs_p0 : evalWord (K := K) u₀ * redexRHS c γ p₀ * evalWord (mid ++ FreeMonoid.toList q ++ v) =
              ∑ q₀ ∈ (toMA (redexRHS c γ p₀)).coeff.support,
                (toMA (redexRHS c γ p₀)).coeff q₀ •
                  evalWord (u₀ ++ FreeMonoid.toList q₀ ++ mid ++ FreeMonoid.toList q ++ v) := by
            conv_lhs => rw [← sum_coeff_evalWord (redexRHS c γ p₀)]
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun q₀ _ => ?_
            rw [mul_smul_comm, smul_mul_assoc]
            simp only [evalWord_append, mul_assoc]
          rw [hrhs_p0, map_sum, Finset.smul_sum]
          refine Finset.sum_congr rfl fun q₀ _ => ?_
          rw [map_smul, nf_evalWord, smul_smul, mul_comm]
        rw [hLHS2, hRHS2, Finset.sum_comm]

theorem exceptional_four_gen_props {K : Type*} [Field K] (α β γ : K) :
    let x : FreeAlgebra K (Fin 2) := FreeAlgebra.ι K 0
    let y : FreeAlgebra K (Fin 2) := FreeAlgebra.ι K 1
    let R := Algebra.adjoin K
      ({x, (x + α • 1) * y, y * (x + β • 1), y * y + γ • y} : Set (FreeAlgebra K (Fin 2)))
    ¬ IsFreeFinAlgSubalgebra R ∧
    ¬ IsFinitelyPresentedAlg K R ∧
    filteredHilbertSeries R * ((1 - 2 * PowerSeries.X) * (1 - 2 * PowerSeries.X ^ 2)) =
      (1 - 2 * PowerSeries.X ^ 2) - PowerSeries.X * (1 - 2 * PowerSeries.X) := by
  classical
  intro x y R
  let c : K := β - α
  let A₀ : FreeAlgebra K (Fin 2) := x + α • 1
  let B₀ : FreeAlgebra K (Fin 2) := A₀ * y
  let C₀ : FreeAlgebra K (Fin 2) := y * (x + β • 1)
  let D₀ : FreeAlgebra K (Fin 2) := y * y + γ • y
  have hnot_free : ¬ IsFreeFinAlgSubalgebra R := by
    rw [← isFreeAlgSubalgebra_iff_exists_fin_basis _ (by simp)]
    refine not_isFreeAlgSubalgebra_of_antiIdeal_generators R α β γ ?_ ?_ ?_ le_rfl
    · exact Algebra.subset_adjoin (by simp [x, y])
    · exact Algebra.subset_adjoin (by simp [x, y])
    · exact Algebra.subset_adjoin (by simp [x, y])
  have hA₀_mem : A₀ ∈ R := R.add_mem (Algebra.subset_adjoin (by simp))
    (by rw [Algebra.smul_def, mul_one]; exact R.algebraMap_mem α)
  have hB₀_mem : B₀ ∈ R := Algebra.subset_adjoin (by simp [B₀, A₀])
  have hC₀_mem : C₀ ∈ R := Algebra.subset_adjoin (by simp [C₀])
  have hD₀_mem : D₀ ∈ R := Algebra.subset_adjoin (by simp [D₀])
  let g₄ : Fin 4 → R := fun i => match i with
    | 0 => ⟨A₀, hA₀_mem⟩
    | 1 => ⟨B₀, hB₀_mem⟩
    | 2 => ⟨C₀, hC₀_mem⟩
    | 3 => ⟨D₀, hD₀_mem⟩
  let Φ₄ : FreeAlgebra K (Fin 4) →ₐ[K] R := FreeAlgebra.lift K g₄
  have hΦ₄_surj : Function.Surjective Φ₄ := by
    intro r
    have hr_sub : r.1 ∈ (Subalgebra.map R.val Φ₄.range : Subalgebra K (FreeAlgebra K (Fin 2))) := by
      have hle : R ≤ Subalgebra.map R.val Φ₄.range := by
        refine Algebra.adjoin_le ?_
        rintro z (rfl | rfl | rfl | rfl)
        · have hx_eq : x = (g₄ 0).1 - algebraMap K (FreeAlgebra K (Fin 2)) α := by
            change x = (x + α • 1) - algebraMap K _ α
            rw [Algebra.smul_def, mul_one]; abel
          rw [hx_eq]
          refine Subalgebra.sub_mem _ ?_ (Subalgebra.algebraMap_mem _ α)
          refine ⟨g₄ 0, ⟨FreeAlgebra.ι K 0, by simp [Φ₄]⟩, rfl⟩
        · exact ⟨g₄ 1, ⟨FreeAlgebra.ι K 1, by simp [Φ₄]⟩, rfl⟩
        · exact ⟨g₄ 2, ⟨FreeAlgebra.ι K 2, by simp [Φ₄]⟩, rfl⟩
        · exact ⟨g₄ 3, ⟨FreeAlgebra.ι K 3, by simp [Φ₄]⟩, rfl⟩
      exact hle r.2
    obtain ⟨s, ⟨f, hf⟩, hs_eq⟩ := hr_sub
    refine ⟨f, Subtype.ext ?_⟩
    change (Φ₄.toRingHom f).1 = r.1
    rw [hf]
    exact hs_eq
  let A4 : FreeAlgebra K (Fin 4) := FreeAlgebra.ι K 0
  let B4 : FreeAlgebra K (Fin 4) := FreeAlgebra.ι K 1
  let C4 : FreeAlgebra K (Fin 4) := FreeAlgebra.ι K 2
  let D4 : FreeAlgebra K (Fin 4) := FreeAlgebra.ι K 3
  let relA : ℕ → FreeAlgebra K (Fin 4) := fun k =>
    B4 * D4 ^ k * (A4 + c • 1) - A4 * D4 ^ k * C4
  let relC : ℕ → FreeAlgebra K (Fin 4) := fun k =>
    B4 * D4 ^ k * C4 + γ • (A4 * D4 ^ k * C4) - A4 * D4 ^ (k + 1) * (A4 + c • 1)
  have hDy_comm : ∀ k : ℕ, D₀ ^ k * y = y * D₀ ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 : D₀ * y = y * D₀ := by
        dsimp only [D₀]
        simp only [add_mul, mul_add, mul_smul_comm, smul_mul_assoc, mul_assoc]
      calc D₀ ^ (k + 1) * y = D₀ ^ k * (D₀ * y) := by rw [pow_succ, mul_assoc]
        _ = D₀ ^ k * (y * D₀) := by rw [h1]
        _ = (D₀ ^ k * y) * D₀ := by rw [mul_assoc]
        _ = (y * D₀ ^ k) * D₀ := by rw [ih]
        _ = y * D₀ ^ (k + 1) := by rw [mul_assoc, ← pow_succ]
  have hΦ₄_relA : ∀ k : ℕ, Φ₄ (relA k) = 0 := by
    intro k
    apply Subtype.ext
    simp only [relA, Φ₄, A4, B4, C4, D4, map_sub, map_mul, map_pow, map_add, map_smul, map_one,
      FreeAlgebra.lift_ι_apply, g₄]
    have hxc : A₀ + c • (1 : FreeAlgebra K (Fin 2)) = x + β • 1 := by
      dsimp only [A₀, c]; rw [sub_smul, add_assoc, add_sub_cancel]
    change B₀ * D₀ ^ k * (A₀ + c • 1) - A₀ * D₀ ^ k * C₀ = 0
    rw [hxc]
    change (A₀ * y) * D₀ ^ k * (x + β • 1) - A₀ * D₀ ^ k * (y * (x + β • 1)) = 0
    rw [mul_assoc A₀ y (D₀ ^ k), ← hDy_comm k]
    simp only [mul_assoc, sub_self]
  have hΦ₄_relC : ∀ k : ℕ, Φ₄ (relC k) = 0 := by
    intro k
    apply Subtype.ext
    simp only [relC, Φ₄, A4, B4, C4, D4, map_sub, map_add, map_mul, map_pow, map_smul, map_one,
      FreeAlgebra.lift_ι_apply, g₄]
    have hxc : A₀ + c • (1 : FreeAlgebra K (Fin 2)) = x + β • 1 := by
      dsimp only [A₀, c]; rw [sub_smul, add_assoc, add_sub_cancel]
    change B₀ * D₀ ^ k * C₀ + γ • (A₀ * D₀ ^ k * C₀) - A₀ * D₀ ^ (k + 1) * (A₀ + c • 1) = 0
    rw [hxc]
    change (A₀ * y) * D₀ ^ k * (y * (x + β • 1)) + γ • (A₀ * D₀ ^ k * (y * (x + β • 1))) -
      A₀ * D₀ ^ (k + 1) * (x + β • 1) = 0
    have h1 : A₀ * y * D₀ ^ k * (y * (x + β • 1)) + γ • (A₀ * D₀ ^ k * (y * (x + β • 1))) =
        A₀ * D₀ ^ k * D₀ * (x + β • 1) := by
      rw [mul_assoc A₀ y (D₀ ^ k), ← hDy_comm k]
      dsimp only [D₀]
      simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, smul_add, smul_smul, mul_assoc]
      rw [mul_comm γ β]
      abel
    rw [h1, mul_assoc A₀ (D₀ ^ k) D₀, ← pow_succ, sub_self]
  obtain ⟨hA, hB, hC, hD⟩ := gen4_leadWord_props α β γ
  have hg_props : ∀ i : Fin 4, (g₄ i).1 ≠ 0 ∧ leadWord (g₄ i).1 = tok4 i ∧ polyDeg (g₄ i).1 = w4 i := by
    intro i
    fin_cases i
    · exact hA
    · exact hB
    · exact hC
    · exact hD
  have hP_props : ∀ w : List (Fin 4),
      (Φ₄ (evalWord w)).1 ≠ 0 ∧
      leadWord (Φ₄ (evalWord w)).1 = dict4 w ∧
      polyDeg (Φ₄ (evalWord w)).1 = weight4 w := by
    intro w
    induction w with
    | nil =>
      simp only [evalWord_nil, map_one, OneMemClass.coe_one, ne_eq, one_ne_zero,
        not_false_eq_true, leadWord_one, dict4_nil, polyDeg_one, weight4_nil, and_self]
    | cons a w ih =>
      have hmul : (Φ₄ (evalWord (a :: w))).1 = (g₄ a).1 * (Φ₄ (evalWord w)).1 := by
        simp [Φ₄, evalWord_cons]
      have hnz : (Φ₄ (evalWord (a :: w))).1 ≠ 0 := by
        rw [hmul]; exact mul_ne_zero_of_ne_zero (hg_props a).1 ih.1
      refine ⟨hnz, ?_, ?_⟩
      · rw [hmul, leadWord_mul (hg_props a).1 ih.1, (hg_props a).2.1, ih.2.1, dict4_cons]
      · rw [hmul, polyDeg_mul (hg_props a).1 ih.1, (hg_props a).2.2, ih.2.2, weight4_cons]
  have hlin_comb_deg : ∀ (S : Finset (List (Fin 4))) (c_fn : List (Fin 4) → K),
      S.Nonempty → (∀ w ∈ S, isRed4 w = true) → (∀ w ∈ S, c_fn w ≠ 0) →
      let z := ∑ w ∈ S, c_fn w • (Φ₄ (evalWord w)).1
      z ≠ 0 ∧ ∀ n : ℕ, polyDeg z ≤ n → ∀ w ∈ S, weight4 w ≤ n := by
    intro S c_fn hSne hSred hSc z
    let Φdl : List (Fin 4) → DegLex (Fin 2) := fun w => DegLex.mk (dict4 w)
    obtain ⟨w₀, hw₀, hmax⟩ := Finset.exists_max_image S Φdl hSne
    have hcoeff_w0 : coeff (dict4 w₀) z =
        c_fn w₀ * coeff (dict4 w₀) (Φ₄ (evalWord w₀)).1 := by
      dsimp only [z]
      rw [coeff_sum, Finset.sum_eq_single w₀]
      · rw [coeff_smul]
      · intro w hw hne
        rw [coeff_smul]
        have hΦ_ne : Φdl w ≠ Φdl w₀ := fun heq =>
          hne (dict4_injOn_isRed4 (hSred w hw) (hSred w₀ hw₀) (congrArg DegLex.toList heq))
        have hlt : degLexLt (dict4 w) (dict4 w₀) :=
          (degLex_lt_iff _ _).mp (lt_of_le_of_ne (hmax w hw) hΦ_ne)
        rw [← (hP_props w).2.1] at hlt
        rw [coeff_eq_zero_of_degLexLt hlt, mul_zero]
      · intro hnot; exact absurd hw₀ hnot
    have hc_ne : coeff (dict4 w₀) z ≠ 0 := by
      rw [hcoeff_w0]
      refine mul_ne_zero (hSc w₀ hw₀) ?_
      have := leadWord_mem_support (hP_props w₀).1
      rwa [(hP_props w₀).2.1] at this
    refine ⟨fun h0 => hc_ne (by rw [h0, coeff_zero]), fun n hn w hw => ?_⟩
    have hlen_w0 : (dict4 w₀).length ≤ polyDeg z := by
      by_contra hlt
      exact hc_ne (coeff_eq_zero_of_polyDeg_lt (Nat.lt_of_not_ge hlt))
    have hle := (degLex_le_iff _ _).mp (hmax w hw)
    have hlen_le : (dict4 w).length ≤ (dict4 w₀).length := by
      rcases hle with (hlt | ⟨heq, _⟩) | heq
      · exact le_of_lt hlt
      · exact le_of_eq heq
      · exact le_of_eq (congrArg List.length heq)
    rw [dict4_length, dict4_length] at hlen_le
    rw [dict4_length] at hlen_w0
    omega
  let relSet : Set (FreeAlgebra K (Fin 4)) := Set.range relA ∪ Set.range relC
  let I₄ : TwoSidedIdeal (FreeAlgebra K (Fin 4)) := TwoSidedIdeal.span relSet
  have hrelA_eval : ∀ k : ℕ, relA k = evalWord (1 :: List.replicate k 3 ++ [0]) -
      redexRHS c γ (1 :: List.replicate k 3 ++ [0]) := by
    intro k
    rw [redexRHS_A]
    have hpow : D4 ^ k = evalWord (List.replicate k (3 : Fin 4)) := by
      induction k with
      | zero => simp [evalWord_nil]
      | succ k ih => rw [pow_succ', List.replicate_succ, evalWord_cons, ih]
    dsimp only [relA]
    rw [hpow]
    simp only [A4, B4, C4, evalWord_cons, evalWord_append, evalWord_nil,
      mul_one, mul_add, mul_smul_comm, mul_assoc]
    abel
  have hrelC_eval : ∀ k : ℕ, relC k = evalWord (1 :: List.replicate k 3 ++ [2]) -
      redexRHS c γ (1 :: List.replicate k 3 ++ [2]) := by
    intro k
    rw [redexRHS_C]
    have hpow : ∀ m : ℕ, D4 ^ m = evalWord (List.replicate m (3 : Fin 4)) := by
      intro m; induction m with
      | zero => simp [evalWord_nil]
      | succ m ih => rw [pow_succ', List.replicate_succ, evalWord_cons, ih]
    dsimp only [relC]
    rw [hpow k, hpow (k + 1)]
    simp only [A4, B4, C4, evalWord_cons, evalWord_append, evalWord_nil,
      mul_one, mul_add, mul_smul_comm, mul_assoc]
    abel
  have hred_word : ∀ w : List (Fin 4),
      ∃ (S : Finset (List (Fin 4))) (c_fn : List (Fin 4) → K),
        (∀ u ∈ S, isRed4 u = true) ∧ (∀ u ∈ S, c_fn u ≠ 0) ∧
        evalWord w - ∑ u ∈ S, c_fn u • evalWord u ∈ I₄ := by
    let meas : List (Fin 4) → ℕ × ℕ := fun w => (weight4 w, w.count (1 : Fin 4))
    have hwf : WellFounded (InvImage (Prod.Lex (· < ·) (· < ·)) meas) :=
      InvImage.wf meas (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf
    intro w
    induction w using hwf.induction with
    | h w ih =>
      by_cases hred : isRed4 w = true
      · refine ⟨{w}, fun _ => 1, fun u hu => by simpa using (Finset.mem_singleton.mp hu) ▸ hred,
          fun _ _ => one_ne_zero, ?_⟩
        simp only [Finset.sum_singleton, one_smul, sub_self]
        exact I₄.zero_mem
      · have hfalse : isRed4 w = false := Bool.eq_false_iff.mpr hred
        obtain ⟨u, k, v, rfl | rfl⟩ := split_nonred4 w hfalse
        · have hp : IsRedex (k + 1) (1 :: List.replicate k 3 ++ [0]) :=
            ⟨k, Nat.lt_succ_self k, Or.inl rfl⟩
          let rhs := evalWord u * redexRHS c γ (1 :: List.replicate k 3 ++ [0]) * evalWord v
          have hlt_supp : ∀ q ∈ (toMA rhs).coeff.support,
              Prod.Lex (· < ·) (· < ·) (meas (FreeMonoid.toList q))
                (meas (u ++ (1 :: List.replicate k 3 ++ [0]) ++ v)) := by
            intro q hq
            have hsupp : coeff (FreeMonoid.toList q) rhs ≠ 0 := by
              simpa [coeff] using Finsupp.mem_support_iff.mp hq
            exact redexRHS_support_lt c γ hp hsupp
          have hsub : ∀ q : (toMA rhs).coeff.support,
              ∃ (Sq : Finset (List (Fin 4))) (cq : List (Fin 4) → K),
                (∀ x ∈ Sq, isRed4 x = true) ∧ (∀ x ∈ Sq, cq x ≠ 0) ∧
                evalWord (FreeMonoid.toList q.1) - ∑ x ∈ Sq, cq x • evalWord x ∈ I₄ :=
            fun q => ih (FreeMonoid.toList q.1) (hlt_supp q.1 q.2)
          choose Sq cq hSq_red hSq_nz hSq_mem using hsub
          let U := (toMA rhs).coeff.support.attach.biUnion (fun q => Sq q)
          let comb : List (Fin 4) → K := fun x =>
            ∑ q ∈ (toMA rhs).coeff.support.attach,
              (toMA rhs).coeff q.1 * (if x ∈ Sq q then cq q x else 0)
          let S := U.filter (fun x => decide (comb x ≠ 0))
          refine ⟨S, comb, fun x hx => ?_, fun x hx => decide_eq_true_eq.mp (Finset.mem_filter.mp hx).2, ?_⟩
          · obtain ⟨q, _, hxq⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hx).1
            exact hSq_red q x hxq
          · have hsum_eq : ∑ x ∈ S, comb x • evalWord (K := K) x =
                ∑ q ∈ (toMA rhs).coeff.support.attach,
                  (toMA rhs).coeff q.1 • ∑ x ∈ Sq q, cq q x • evalWord x := by
              have hS_eq : ∑ x ∈ S, comb x • evalWord (K := K) x = ∑ x ∈ U, comb x • evalWord x := by
                rw [Finset.sum_subset (Finset.filter_subset _ _)]
                intro x _ hnot
                have h0 : comb x = 0 := by
                  by_contra hne
                  exact hnot (Finset.mem_filter.mpr ⟨‹_›, decide_eq_true hne⟩)
                simp [h0]
              rw [hS_eq]
              simp_rw [comb, Finset.sum_smul]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun q hq => ?_
              rw [Finset.smul_sum, ← Finset.sum_subset (Finset.subset_biUnion_of_mem Sq hq)]
              · refine Finset.sum_congr rfl fun x hx => ?_; simp [hx, mul_smul]
              · intro x _ hx; simp [hx]
            have hrhs_eq : rhs = ∑ q ∈ (toMA rhs).coeff.support.attach,
                (toMA rhs).coeff q.1 • evalWord (FreeMonoid.toList q.1) := by
              conv_lhs => rw [← sum_coeff_evalWord rhs]
              exact (Finset.sum_attach (toMA rhs).coeff.support
                (fun q => (toMA rhs).coeff q • evalWord (FreeMonoid.toList q))).symm
            have hmem1 : evalWord (K := K) (u ++ (1 :: List.replicate k 3 ++ [0]) ++ v) - rhs ∈ I₄ := by
              have hid : evalWord (K := K) (u ++ (1 :: List.replicate k 3 ++ [0]) ++ v) - rhs =
                  evalWord u * relA k * evalWord v := by
                dsimp only [rhs]
                rw [hrelA_eval k, evalWord_append, evalWord_append]
                simp only [mul_sub, sub_mul]
              rw [hid]
              exact I₄.mul_mem_right _ _ (I₄.mul_mem_left _ _
                (TwoSidedIdeal.subset_span (Or.inl ⟨k, rfl⟩)))
            have hmem2 : rhs - ∑ x ∈ S, comb x • evalWord (K := K) x ∈ I₄ := by
              have hdiff_eq : rhs - ∑ x ∈ S, comb x • evalWord (K := K) x =
                  ∑ q ∈ (toMA rhs).coeff.support.attach,
                    ((toMA rhs).coeff q.1 • evalWord (FreeMonoid.toList q.1) -
                      (toMA rhs).coeff q.1 • ∑ x ∈ Sq q, cq q x • evalWord x) := by
                rw [hsum_eq, Finset.sum_sub_distrib, ← hrhs_eq]
              rw [hdiff_eq]
              have hI_sum : ∀ (s : Finset { q // q ∈ (toMA rhs).coeff.support }),
                  (∀ q ∈ s, (toMA rhs).coeff q.1 • evalWord (FreeMonoid.toList q.1) -
                    (toMA rhs).coeff q.1 • ∑ x ∈ Sq q, cq q x • evalWord x ∈ I₄) →
                  ∑ q ∈ s, ((toMA rhs).coeff q.1 • evalWord (FreeMonoid.toList q.1) -
                    (toMA rhs).coeff q.1 • ∑ x ∈ Sq q, cq q x • evalWord x) ∈ I₄ := by
                intro s hs
                induction s using Finset.induction_on with
                | empty => simp [I₄.zero_mem]
                | @insert q s hqs ihs =>
                  rw [Finset.sum_insert hqs]
                  exact I₄.add_mem (hs q (Finset.mem_insert_self q s))
                    (ihs fun q' hq' => hs q' (Finset.mem_insert_of_mem hq'))
              apply hI_sum
              intro q _
              rw [← smul_sub, Algebra.smul_def]
              exact I₄.mul_mem_left _ _ (hSq_mem q)
            have hdecomp : evalWord (K := K) (u ++ (1 :: List.replicate k 3 ++ [0]) ++ v) -
                ∑ x ∈ S, comb x • evalWord x =
                (evalWord (u ++ (1 :: List.replicate k 3 ++ [0]) ++ v) - rhs) +
                (rhs - ∑ x ∈ S, comb x • evalWord x) := by abel
            rw [hdecomp]
            exact I₄.add_mem hmem1 hmem2
        · have hp : IsRedex (k + 1) (1 :: List.replicate k 3 ++ [2]) :=
            ⟨k, Nat.lt_succ_self k, Or.inr rfl⟩
          let rhs := evalWord u * redexRHS c γ (1 :: List.replicate k 3 ++ [2]) * evalWord v
          have hlt_supp : ∀ q ∈ (toMA rhs).coeff.support,
              Prod.Lex (· < ·) (· < ·) (meas (FreeMonoid.toList q))
                (meas (u ++ (1 :: List.replicate k 3 ++ [2]) ++ v)) := by
            intro q hq
            have hsupp : coeff (FreeMonoid.toList q) rhs ≠ 0 := by
              simpa [coeff] using Finsupp.mem_support_iff.mp hq
            exact redexRHS_support_lt c γ hp hsupp
          have hsub : ∀ q : (toMA rhs).coeff.support,
              ∃ (Sq : Finset (List (Fin 4))) (cq : List (Fin 4) → K),
                (∀ x ∈ Sq, isRed4 x = true) ∧ (∀ x ∈ Sq, cq x ≠ 0) ∧
                evalWord (FreeMonoid.toList q.1) - ∑ x ∈ Sq, cq x • evalWord x ∈ I₄ :=
            fun q => ih (FreeMonoid.toList q.1) (hlt_supp q.1 q.2)
          choose Sq cq hSq_red hSq_nz hSq_mem using hsub
          let U := (toMA rhs).coeff.support.attach.biUnion (fun q => Sq q)
          let comb : List (Fin 4) → K := fun x =>
            ∑ q ∈ (toMA rhs).coeff.support.attach,
              (toMA rhs).coeff q.1 * (if x ∈ Sq q then cq q x else 0)
          let S := U.filter (fun x => decide (comb x ≠ 0))
          refine ⟨S, comb, fun x hx => ?_, fun x hx => decide_eq_true_eq.mp (Finset.mem_filter.mp hx).2, ?_⟩
          · obtain ⟨q, _, hxq⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hx).1
            exact hSq_red q x hxq
          · have hsum_eq : ∑ x ∈ S, comb x • evalWord (K := K) x =
                ∑ q ∈ (toMA rhs).coeff.support.attach,
                  (toMA rhs).coeff q.1 • ∑ x ∈ Sq q, cq q x • evalWord x := by
              have hS_eq : ∑ x ∈ S, comb x • evalWord (K := K) x = ∑ x ∈ U, comb x • evalWord x := by
                rw [Finset.sum_subset (Finset.filter_subset _ _)]
                intro x _ hnot
                have h0 : comb x = 0 := by
                  by_contra hne
                  exact hnot (Finset.mem_filter.mpr ⟨‹_›, decide_eq_true hne⟩)
                simp [h0]
              rw [hS_eq]
              simp_rw [comb, Finset.sum_smul]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun q hq => ?_
              rw [Finset.smul_sum, ← Finset.sum_subset (Finset.subset_biUnion_of_mem Sq hq)]
              · refine Finset.sum_congr rfl fun x hx => ?_; simp [hx, mul_smul]
              · intro x _ hx; simp [hx]
            have hrhs_eq : rhs = ∑ q ∈ (toMA rhs).coeff.support.attach,
                (toMA rhs).coeff q.1 • evalWord (FreeMonoid.toList q.1) := by
              conv_lhs => rw [← sum_coeff_evalWord rhs]
              exact (Finset.sum_attach (toMA rhs).coeff.support
                (fun q => (toMA rhs).coeff q • evalWord (FreeMonoid.toList q))).symm
            have hmem1 : evalWord (K := K) (u ++ (1 :: List.replicate k 3 ++ [2]) ++ v) - rhs ∈ I₄ := by
              have hid : evalWord (K := K) (u ++ (1 :: List.replicate k 3 ++ [2]) ++ v) - rhs =
                  evalWord u * relC k * evalWord v := by
                dsimp only [rhs]
                rw [hrelC_eval k, evalWord_append, evalWord_append]
                simp only [mul_sub, sub_mul]
              rw [hid]
              exact I₄.mul_mem_right _ _ (I₄.mul_mem_left _ _
                (TwoSidedIdeal.subset_span (Or.inr ⟨k, rfl⟩)))
            have hmem2 : rhs - ∑ x ∈ S, comb x • evalWord (K := K) x ∈ I₄ := by
              have hdiff_eq : rhs - ∑ x ∈ S, comb x • evalWord (K := K) x =
                  ∑ q ∈ (toMA rhs).coeff.support.attach,
                    ((toMA rhs).coeff q.1 • evalWord (FreeMonoid.toList q.1) -
                      (toMA rhs).coeff q.1 • ∑ x ∈ Sq q, cq q x • evalWord x) := by
                rw [hsum_eq, Finset.sum_sub_distrib, ← hrhs_eq]
              rw [hdiff_eq]
              have hI_sum : ∀ (s : Finset { q // q ∈ (toMA rhs).coeff.support }),
                  (∀ q ∈ s, (toMA rhs).coeff q.1 • evalWord (FreeMonoid.toList q.1) -
                    (toMA rhs).coeff q.1 • ∑ x ∈ Sq q, cq q x • evalWord x ∈ I₄) →
                  ∑ q ∈ s, ((toMA rhs).coeff q.1 • evalWord (FreeMonoid.toList q.1) -
                    (toMA rhs).coeff q.1 • ∑ x ∈ Sq q, cq q x • evalWord x) ∈ I₄ := by
                intro s hs
                induction s using Finset.induction_on with
                | empty => simp [I₄.zero_mem]
                | @insert q s hqs ihs =>
                  rw [Finset.sum_insert hqs]
                  exact I₄.add_mem (hs q (Finset.mem_insert_self q s))
                    (ihs fun q' hq' => hs q' (Finset.mem_insert_of_mem hq'))
              apply hI_sum
              intro q _
              rw [← smul_sub, Algebra.smul_def]
              exact I₄.mul_mem_left _ _ (hSq_mem q)
            have hdecomp : evalWord (K := K) (u ++ (1 :: List.replicate k 3 ++ [2]) ++ v) -
                ∑ x ∈ S, comb x • evalWord x =
                (evalWord (u ++ (1 :: List.replicate k 3 ++ [2]) ++ v) - rhs) +
                (rhs - ∑ x ∈ S, comb x • evalWord x) := by abel
            rw [hdecomp]
            exact I₄.add_mem hmem1 hmem2
  have hred_poly : ∀ f : FreeAlgebra K (Fin 4),
      ∃ (S : Finset (List (Fin 4))) (c_fn : List (Fin 4) → K),
        (∀ u ∈ S, isRed4 u = true) ∧ (∀ u ∈ S, c_fn u ≠ 0) ∧
        f - ∑ u ∈ S, c_fn u • evalWord u ∈ I₄ := by
    intro f
    choose Sw cw hSw_red hSw_nz hSw_mem using hred_word
    let supp := (toMA f).coeff.support
    let U := supp.biUnion (fun w => Sw (FreeMonoid.toList w))
    let comb : List (Fin 4) → K := fun u =>
      ∑ w ∈ supp, (toMA f).coeff w * (if u ∈ Sw (FreeMonoid.toList w) then cw (FreeMonoid.toList w) u else 0)
    let S := U.filter (fun u => decide (comb u ≠ 0))
    refine ⟨S, comb, fun u hu => ?_, fun u hu => decide_eq_true_eq.mp (Finset.mem_filter.mp hu).2, ?_⟩
    · obtain ⟨w, _, huw⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hu).1
      exact hSw_red (FreeMonoid.toList w) u huw
    · have hsum_eq : ∑ u ∈ S, comb u • evalWord (K := K) u =
          ∑ w ∈ supp, (toMA f).coeff w • ∑ u ∈ Sw (FreeMonoid.toList w), cw (FreeMonoid.toList w) u • evalWord u := by
        have hS_eq : ∑ u ∈ S, comb u • evalWord (K := K) u = ∑ u ∈ U, comb u • evalWord u := by
          rw [Finset.sum_subset (Finset.filter_subset _ _)]
          intro u _ hnot
          have h0 : comb u = 0 := by
            by_contra hne
            exact hnot (Finset.mem_filter.mpr ⟨‹_›, decide_eq_true hne⟩)
          simp [h0]
        rw [hS_eq]
        simp_rw [comb, Finset.sum_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w hw => ?_
        rw [Finset.smul_sum, ← Finset.sum_subset (Finset.subset_biUnion_of_mem (fun w => Sw (FreeMonoid.toList w)) hw)]
        · refine Finset.sum_congr rfl fun u hu => ?_; simp [hu, mul_smul]
        · intro u _ hu; simp [hu]
      have hdiff_eq : f - ∑ u ∈ S, comb u • evalWord (K := K) u =
          ∑ w ∈ supp, ((toMA f).coeff w • evalWord (FreeMonoid.toList w) -
            (toMA f).coeff w • ∑ u ∈ Sw (FreeMonoid.toList w), cw (FreeMonoid.toList w) u • evalWord u) := by
        rw [hsum_eq, Finset.sum_sub_distrib, sum_coeff_evalWord f]
      rw [hdiff_eq]
      have hI_sum : ∀ s : Finset (FreeMonoid (Fin 4)),
          (∀ w ∈ s, (toMA f).coeff w • evalWord (FreeMonoid.toList w) -
            (toMA f).coeff w • ∑ u ∈ Sw (FreeMonoid.toList w), cw (FreeMonoid.toList w) u • evalWord u ∈ I₄) →
          ∑ w ∈ s, ((toMA f).coeff w • evalWord (FreeMonoid.toList w) -
            (toMA f).coeff w • ∑ u ∈ Sw (FreeMonoid.toList w), cw (FreeMonoid.toList w) u • evalWord u) ∈ I₄ := by
        intro s hs
        induction s using Finset.induction_on with
        | empty => simp [I₄.zero_mem]
        | @insert w s hws ih =>
          rw [Finset.sum_insert hws]
          exact I₄.add_mem (hs w (Finset.mem_insert_self w s))
            (ih fun w' hw' => hs w' (Finset.mem_insert_of_mem hw'))
      apply hI_sum
      intro w _
      rw [← smul_sub, Algebra.smul_def]
      exact I₄.mul_mem_left _ _ (hSw_mem (FreeMonoid.toList w))
  have hker_eq : TwoSidedIdeal.ker Φ₄.toRingHom = I₄ := by
    apply le_antisymm
    · intro f hf
      have hf_ker : f ∈ TwoSidedIdeal.ker Φ₄.toRingHom := hf
      obtain ⟨S, c_fn, hSred, hSnz, hdiff⟩ := hred_poly f
      have hsub_ker : I₄ ≤ TwoSidedIdeal.ker Φ₄.toRingHom := by
        rw [TwoSidedIdeal.span_le]
        rintro _ (⟨k, rfl⟩ | ⟨k, rfl⟩)
        · rw [SetLike.mem_coe, TwoSidedIdeal.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
          exact hΦ₄_relA k
        · rw [SetLike.mem_coe, TwoSidedIdeal.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
          exact hΦ₄_relC k
      have hsum_ker : ∑ u ∈ S, c_fn u • evalWord u ∈ TwoSidedIdeal.ker Φ₄.toRingHom := by
        have h1 : ∑ u ∈ S, c_fn u • evalWord u = f - (f - ∑ u ∈ S, c_fn u • evalWord u) := by abel
        rw [h1]
        exact (TwoSidedIdeal.ker Φ₄.toRingHom).sub_mem hf_ker (hsub_ker hdiff)
      rw [TwoSidedIdeal.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hsum_ker
      have hzero : ∑ u ∈ S, c_fn u • (Φ₄ (evalWord u)).1 = 0 := by
        have hval : (Φ₄ (∑ u ∈ S, c_fn u • evalWord u)).1 = 0 := by rw [hsum_ker]; rfl
        simpa [map_sum, map_smul, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] using hval
      have hSempty : S = ∅ := by
        by_contra hne
        exact (hlin_comb_deg S c_fn (Finset.ne_empty_iff_nonempty.mp hne) hSred hSnz).1 hzero
      subst hSempty
      rw [Finset.sum_empty, sub_zero] at hdiff
      exact hdiff
    · rw [TwoSidedIdeal.span_le]
      rintro _ (⟨k, rfl⟩ | ⟨k, rfl⟩)
      · rw [SetLike.mem_coe, TwoSidedIdeal.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        exact hΦ₄_relA k
      · rw [SetLike.mem_coe, TwoSidedIdeal.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        exact hΦ₄_relC k
  have hnot_fp : ¬ IsFinitelyPresentedAlg K R := by
    intro hfp
    obtain ⟨G, hG⟩ := (fp_iff_ker_fg_of_surjective Φ₄ hΦ₄_surj).mp hfp
    rw [hker_eq] at hG
    let IK : ℕ → TwoSidedIdeal (FreeAlgebra K (Fin 4)) := fun K₀ =>
      TwoSidedIdeal.span { z | ∃ k < K₀, z = relA k ∨ z = relC k }
    have hIK_mono : ∀ {K₁ K₂ : ℕ}, K₁ ≤ K₂ → IK K₁ ≤ IK K₂ := fun hle =>
      TwoSidedIdeal.span_mono (fun _ ⟨k, hk, h⟩ => ⟨k, lt_of_lt_of_le hk hle, h⟩)
    have hI_directed : ∀ z ∈ I₄, ∃ K₀ : ℕ, z ∈ IK K₀ := by
      intro z hz
      induction hz using TwoSidedIdeal.span_induction with
      | mem y hy =>
        rcases hy with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · exact ⟨k + 1, TwoSidedIdeal.subset_span ⟨k, Nat.lt_succ_self k, Or.inl rfl⟩⟩
        · exact ⟨k + 1, TwoSidedIdeal.subset_span ⟨k, Nat.lt_succ_self k, Or.inr rfl⟩⟩
      | zero => exact ⟨0, (IK 0).zero_mem⟩
      | add x y _ _ ihx ihy =>
        obtain ⟨K₁, hK₁⟩ := ihx
        obtain ⟨K₂, hK₂⟩ := ihy
        exact ⟨max K₁ K₂, (IK _).add_mem (hIK_mono (le_max_left _ _) hK₁)
          (hIK_mono (le_max_right _ _) hK₂)⟩
      | neg x _ ihx =>
        obtain ⟨K₀, hK₀⟩ := ihx
        exact ⟨K₀, (IK K₀).neg_mem hK₀⟩
      | left_absorb a x _ ihx =>
        obtain ⟨K₀, hK₀⟩ := ihx
        exact ⟨K₀, (IK K₀).mul_mem_left a x hK₀⟩
      | right_absorb b x _ ihx =>
        obtain ⟨K₀, hK₀⟩ := ihx
        exact ⟨K₀, (IK K₀).mul_mem_right x b hK₀⟩
    have hG_bound : ∀ g : G, ∃ K₀ : ℕ, g.1 ∈ IK K₀ := fun g =>
      hI_directed g.1 (hG ▸ TwoSidedIdeal.subset_span g.2)
    choose Kfn hKfn using hG_bound
    let K₀ : ℕ := G.attach.sup Kfn
    have hI_le_IK : I₄ ≤ IK K₀ := by
      rw [hG, TwoSidedIdeal.span_le]
      intro g hg
      exact hIK_mono (Finset.le_sup (f := Kfn) (Finset.mem_attach G ⟨g, hg⟩)) (hKfn ⟨g, hg⟩)
    have hrelA_in_IK : relA K₀ ∈ IK K₀ :=
      hI_le_IK (TwoSidedIdeal.subset_span (Or.inl ⟨K₀, rfl⟩))
    have hnf_kill_ctx : ∀ z ∈ IK K₀, ∀ a b : FreeAlgebra K (Fin 4), nf c γ K₀ (a * z * b) = 0 := by
      intro z hz
      induction hz using TwoSidedIdeal.span_induction with
      | mem y hy =>
        intro a b
        have hword_ctx : ∀ u v : List (Fin 4), nf c γ K₀ (evalWord u * y * evalWord v) = 0 := by
          intro u v
          rcases hy with ⟨k, hk, rfl | rfl⟩
          · rw [hrelA_eval k, mul_sub, sub_mul, map_sub, ← evalWord_append, ← evalWord_append,
              nf_evalWord, nf_mul_redex_site c γ K₀ (u ++ (1 :: List.replicate k 3 ++ [0]) ++ v)
                u (1 :: List.replicate k 3 ++ [0]) v ⟨k, hk, Or.inl rfl⟩ rfl, sub_self]
          · rw [hrelC_eval k, mul_sub, sub_mul, map_sub, ← evalWord_append, ← evalWord_append,
              nf_evalWord, nf_mul_redex_site c γ K₀ (u ++ (1 :: List.replicate k 3 ++ [2]) ++ v)
                u (1 :: List.replicate k 3 ++ [2]) v ⟨k, hk, Or.inr rfl⟩ rfl, sub_self]
        conv_lhs => rw [← sum_coeff_evalWord a, ← sum_coeff_evalWord b]
        rw [Finset.sum_mul, Finset.sum_mul, map_sum]
        refine Finset.sum_eq_zero fun u _ => ?_
        rw [Finset.mul_sum, map_sum]
        refine Finset.sum_eq_zero fun v _ => ?_
        rw [smul_mul_assoc, mul_smul_comm, smul_mul_assoc, map_smul, map_smul,
          hword_ctx (FreeMonoid.toList u) (FreeMonoid.toList v), smul_zero, smul_zero]
      | zero => intro a b; simp
      | add x y _ _ ihx ihy =>
        intro a b
        rw [mul_add, add_mul, map_add, ihx a b, ihy a b, add_zero]
      | neg x _ ihx =>
        intro a b
        rw [mul_neg, neg_mul, map_neg, ihx a b, neg_zero]
      | left_absorb r x _ ihx =>
        intro a b
        rw [← mul_assoc]
        exact ihx (a * r) b
      | right_absorb s x _ ihx =>
        intro a b
        rw [mul_assoc a (x * s) b, mul_assoc x s b, ← mul_assoc a x (s * b)]
        exact ihx a (s * b)
    have hnf_relA : nf c γ K₀ (relA K₀) = 0 := by
      simpa using hnf_kill_ctx (relA K₀) hrelA_in_IK 1 1
    have hnone1 : findLeftmostRedex K₀ (1 :: List.replicate K₀ 3 ++ [0]) = none := by
      cases hf : findLeftmostRedex K₀ (1 :: List.replicate K₀ 3 ++ [0]) with
      | none => rfl
      | some upv =>
        exfalso
        rcases upv with ⟨u, p, v⟩
        obtain ⟨⟨k, hk, hp_eq⟩, heq, _⟩ := findLeftmostRedex_some hf
        have hlen := congrArg List.length heq
        have h1_u : u = [] := by
          rcases u with _ | ⟨a, u'⟩
          · rfl
          · exfalso
            have hp_hd := (isRedex_head_last ⟨k, hk, hp_eq⟩).2.1
            rcases p with _ | ⟨b, p'⟩
            · simp at hp_hd
            · simp only [List.head?_cons, Option.some.injEq] at hp_hd
              subst hp_hd
              have hget : (a :: u' ++ (1 :: p') ++ v)[u'.length + 1]? = some (1 : Fin 4) := by
                simp only [List.cons_append, List.append_assoc, List.getElem?_cons_succ,
                  List.getElem?_append_right le_rfl, Nat.sub_self]
                rfl
              rw [heq] at hget
              have hlt_len : u'.length + 1 < (1 :: List.replicate K₀ (3 : Fin 4) ++ [0]).length := by
                simp at hlen ⊢; omega
              have hget2 : (1 :: List.replicate K₀ (3 : Fin 4) ++ [0])[u'.length + 1]? =
                  (List.replicate K₀ (3 : Fin 4) ++ [0])[u'.length]? := by
                rw [List.cons_append, List.getElem?_cons_succ]
              rw [hget2] at hget
              by_cases huK : u'.length < K₀
              · rw [List.getElem?_append_left (by simp; exact huK), List.getElem?_replicate, ite_eq_left huK] at hget
                simp at hget
              · have huK_eq : u'.length = K₀ := by
                  simp only [List.length_cons, List.length_append, List.length_replicate,
                    List.length_nil, Nat.reduceAdd] at hlen
                  omega
                rw [List.getElem?_append_right (by simp; omega), List.length_replicate, huK_eq, Nat.sub_self] at hget
                simp at hget
        subst h1_u
        have hlast_v : v = [] := by
          rcases v with _ | ⟨b, v'⟩
          · rfl
          · exfalso
            have hp_end := (isRedex_head_last ⟨k, hk, hp_eq⟩).2.2.2
            have hp_len := (isRedex_head_last ⟨k, hk, hp_eq⟩).1
            have hget : ([] ++ p ++ (b :: v'))[p.length - 1]? = p[p.length - 1]? := by
              rw [List.nil_append, List.getElem?_append_left (by omega)]
            rw [heq] at hget
            have hp_lt : p.length - 1 < K₀ + 1 := by
              simp only [List.length_nil, zero_add, List.length_append, List.length_cons,
                List.length_replicate] at hlen
              omega
            rcases Nat.eq_zero_or_pos (p.length - 1) with h0 | hpos
            · omega
            · have hp_lt' : p.length - 1 - 1 < K₀ := by omega
              have hget2 : (1 :: List.replicate K₀ (3 : Fin 4) ++ [0])[p.length - 1]? = some 3 := by
                rcases hm : p.length - 1 with _ | m
                · omega
                · have hmK : m < K₀ := by omega
                  rw [List.cons_append, List.getElem?_cons_succ,
                    List.getElem?_append_left (by simp; exact hmK),
                    List.getElem?_replicate, ite_eq_left hmK]
              rw [hget2] at hget
              rcases hp_end with h0 | h2 <;> [rw [h0] at hget; rw [h2] at hget] <;> simp at hget
        subst hlast_v
        simp only [List.nil_append, List.append_nil] at heq
        rcases hp_eq with rfl | rfl
        · simp only [List.cons_append, List.cons.injEq, true_and] at heq
          have hk_eq := congrArg List.length heq
          simp at hk_eq
          omega
        · simp only [List.cons_append, List.cons.injEq, true_and] at heq
          have hget := congrArg (fun l : List (Fin 4) => l[k]?) heq
          rw [List.getElem?_append_right (by simp), List.length_replicate, Nat.sub_self,
            List.getElem?_append_left (by simp; exact hk), List.getElem?_replicate, ite_eq_left hk] at hget
          simp at hget
    have hnone2 : findLeftmostRedex K₀ (1 :: List.replicate K₀ 3) = none := by
      cases hf : findLeftmostRedex K₀ (1 :: List.replicate K₀ 3) with
      | none => rfl
      | some upv =>
        exfalso
        rcases upv with ⟨u, p, v⟩
        obtain ⟨⟨k, hk, hp_eq⟩, heq, _⟩ := findLeftmostRedex_some hf
        have hp_end := (isRedex_head_last ⟨k, hk, hp_eq⟩).2.2.2
        have hp_len := (isRedex_head_last ⟨k, hk, hp_eq⟩).1
        have hget : (u ++ p ++ v)[u.length + (p.length - 1)]? = p[p.length - 1]? := by
          rw [List.append_assoc, List.getElem?_append_right (Nat.le_add_right _ _),
            Nat.add_sub_cancel_left, List.getElem?_append_left (by omega)]
        rw [heq] at hget
        have hlen := congrArg List.length heq
        have hpos : 0 < u.length + (p.length - 1) := by omega
        have hlt : u.length + (p.length - 1) < (1 :: List.replicate K₀ (3 : Fin 4)).length := by
          rw [← hlen]; simp; omega
        have hget2 : (1 :: List.replicate K₀ (3 : Fin 4))[u.length + (p.length - 1)]? = some 3 := by
          rcases hm : u.length + (p.length - 1) with _ | m
          · omega
          · have hmK : m < K₀ := by simp at hlt; omega
            rw [List.getElem?_cons_succ, List.getElem?_replicate, ite_eq_left hmK]
        rw [hget2] at hget
        rcases hp_end with h0 | h2 <;> [rw [h0] at hget; rw [h2] at hget] <;> simp at hget
    have hnone3 : findLeftmostRedex K₀ (0 :: List.replicate K₀ 3 ++ [2]) = none := by
      cases hf : findLeftmostRedex K₀ (0 :: List.replicate K₀ 3 ++ [2]) with
      | none => rfl
      | some upv =>
        exfalso
        rcases upv with ⟨u, p, v⟩
        obtain ⟨⟨k, hk, hp_eq⟩, heq, _⟩ := findLeftmostRedex_some hf
        have hp_hd := (isRedex_head_last ⟨k, hk, hp_eq⟩).2.1
        rcases p with _ | ⟨b, p'⟩
        · simp at hp_hd
        simp only [List.head?_cons, Option.some.injEq] at hp_hd
        subst hp_hd
        have hget : (u ++ (1 :: p') ++ v)[u.length]? = some (1 : Fin 4) := by
          rw [List.append_assoc, List.getElem?_append_right le_rfl, Nat.sub_self]
          simp
        rw [heq] at hget
        have hlen := congrArg List.length heq
        have hlt : u.length < (0 :: List.replicate K₀ (3 : Fin 4) ++ [2]).length := by
          rw [← hlen]; simp
        rcases u with _ | ⟨a, u'⟩
        · simp at hget
        · have hget2 : (0 :: List.replicate K₀ (3 : Fin 4) ++ [2])[(a :: u').length]? =
              (List.replicate K₀ (3 : Fin 4) ++ [2])[u'.length]? := by
            rw [List.length_cons, List.cons_append, List.getElem?_cons_succ]
          rw [hget2] at hget
          by_cases huK : u'.length < K₀
          · rw [List.getElem?_append_left (by simp; exact huK), List.getElem?_replicate, ite_eq_left huK] at hget
            simp at hget
          · have huK_eq : u'.length = K₀ := by
              simp only [List.length_cons, List.length_append, List.length_replicate,
                List.length_nil] at hlt
              omega
            rw [List.getElem?_append_right (by simp; omega), List.length_replicate, huK_eq, Nat.sub_self] at hget
            simp at hget
    rw [hrelA_eval K₀, redexRHS_A, map_sub, map_sub, map_smul, nf_evalWord, nf_evalWord, nf_evalWord,
      nfWord_none c γ K₀ hnone1, nfWord_none c γ K₀ hnone2, nfWord_none c γ K₀ hnone3] at hnf_relA
    have hcoeff_1 : coeff ((1 : Fin 4) :: List.replicate K₀ 3 ++ [0])
        (evalWord (K := K) (1 :: List.replicate K₀ 3 ++ [0]) -
          (evalWord (0 :: List.replicate K₀ 3 ++ [2]) -
            c • evalWord (1 :: List.replicate K₀ 3))) = 1 := by
      rw [coeff_sub, coeff_sub, coeff_smul, coeff_evalWord_self, coeff_evalWord, coeff_evalWord]
      simp
    have hcoeff_0 : coeff ((1 : Fin 4) :: List.replicate K₀ 3 ++ [0]) (0 : FreeAlgebra K (Fin 4)) = 1 :=
      (congrArg (coeff ((1 : Fin 4) :: List.replicate K₀ 3 ++ [0])) hnf_relA.symm).trans hcoeff_1
    rw [coeff_zero] at hcoeff_0
    exact zero_ne_one hcoeff_0
  have hfinrank : ∀ n : ℕ, Module.finrank K (filteredSubmodule R n) =
      Nat.card { w : List (Fin 4) // isRed4 w = true ∧ weight4 w ≤ n } := by
    intro n
    refine finrank_filteredSubmodule_of_red R Φ₄ hΦ₄_surj isRed4 weight4
      (fun w => (hP_props w).2.2) (fun f => ?_) hlin_comb_deg finite_isRed4_le n
    obtain ⟨S, c_fn, hSred, hSnz, hdiff⟩ := hred_poly f
    have hk := (hker_eq.symm ▸ le_rfl : I₄ ≤ TwoSidedIdeal.ker Φ₄.toRingHom) hdiff
    rw [TwoSidedIdeal.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hk
    exact ⟨S, c_fn, hSred, hSnz, hk⟩
  have hcoeff_eq : ∀ n : ℕ, filteredHilbertCoeff R n = countRed4 n := by
    intro n
    cases n with
    | zero =>
      rw [filteredHilbertCoeff_zero]
      have _ := finite_isRed4_eq 0
      let e : { w : List (Fin 4) // isRed4 w = true ∧ weight4 w = 0 } ≃ Unit :=
        { toFun := fun _ => ()
          invFun := fun _ => ⟨[], rfl, rfl⟩
          left_inv := fun w => by
            apply Subtype.ext
            have hlen := length_le_weight4 w.1
            rw [w.2.2] at hlen
            exact (List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hlen)).symm
          right_inv := fun _ => rfl }
      symm
      unfold countRed4
      rw [Nat.card_congr e, Nat.card_unique]
    | succ n =>
      dsimp only [filteredHilbertCoeff]
      rw [hfinrank (n + 1), hfinrank n]
      have _ := finite_isRed4_le (n + 1)
      have _ := finite_isRed4_le n
      have _ := finite_isRed4_eq (n + 1)
      let e : { w : List (Fin 4) // isRed4 w = true ∧ weight4 w ≤ n + 1 } ≃
          { w : List (Fin 4) // isRed4 w = true ∧ weight4 w ≤ n } ⊕
          { w : List (Fin 4) // isRed4 w = true ∧ weight4 w = n + 1 } :=
        { toFun := fun w =>
            if h : weight4 w.1 ≤ n then Sum.inl ⟨w.1, w.2.1, h⟩
            else Sum.inr ⟨w.1, w.2.1, by have := w.2.2; omega⟩
          invFun := fun s => match s with
            | Sum.inl w => ⟨w.1, w.2.1, le_trans w.2.2 (Nat.le_succ n)⟩
            | Sum.inr w => ⟨w.1, w.2.1, le_of_eq w.2.2⟩
          left_inv := fun w => by dsimp only; split_ifs <;> rfl
          right_inv := fun s => by rcases s with w | w <;> simp [w.2.2] }
      have hcard := Nat.card_congr e
      rw [Nat.card_sum] at hcard
      rw [hcard, Nat.add_sub_cancel_left]
      rfl
  have hps : filteredHilbertSeries R * ((1 - 2 * PowerSeries.X) * (1 - 2 * PowerSeries.X ^ 2)) =
      (1 - 2 * PowerSeries.X ^ 2) - PowerSeries.X * (1 - 2 * PowerSeries.X) := by
    let B : PowerSeries ℚ := PowerSeries.mk (fun n => (countBadBin n : ℚ))
    have hGB : (filteredHilbertSeries R + B) * (1 - 2 * PowerSeries.X) = 1 := by
      apply PowerSeries.ext
      intro n
      rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_one,
        show (filteredHilbertSeries R + B) * (2 * PowerSeries.X) =
          PowerSeries.C (2 : ℚ) * ((filteredHilbertSeries R + B) * PowerSeries.X ^ 1) from by
            rw [pow_one, map_ofNat]; ring,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_X_pow']
      simp only [map_add, coeff_filteredHilbertSeries, hcoeff_eq, B, PowerSeries.coeff_mk]
      have hadd_n : (countRed4 n : ℚ) + (countBadBin n : ℚ) = (2 : ℚ) ^ n := by
        exact_mod_cast countRed4_add_countBadBin n
      cases n with
      | zero =>
        simp only [↓reduceIte, show ¬ (1 ≤ 0) by omega, mul_zero, sub_zero, pow_zero] at hadd_n ⊢
        exact hadd_n
      | succ m =>
        have hadd_m : (countRed4 m : ℚ) + (countBadBin m : ℚ) = (2 : ℚ) ^ m := by
          exact_mod_cast countRed4_add_countBadBin m
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          show 1 ≤ m + 1 by omega, Nat.add_sub_cancel, pow_succ] at hadd_n hadd_m ⊢
        linarith
    have hB : B * (1 - 2 * PowerSeries.X ^ 2) = PowerSeries.X := by
      apply PowerSeries.ext
      intro n
      rw [mul_sub, mul_one, map_sub,
        show B * (2 * PowerSeries.X ^ 2) = PowerSeries.C (2 : ℚ) * (B * PowerSeries.X ^ 2) from by
          rw [map_ofNat]; ring,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_X_pow',
        PowerSeries.coeff_X]
      simp only [B, PowerSeries.coeff_mk]
      rcases n with _ | _ | m
      · simp [countBadBin_zero]
      · simp [countBadBin_one]
      · simp only [show (2 : ℕ) ≤ m + 2 by omega, ↓reduceIte]
        have hrec : (countBadBin (m + 2) : ℚ) = 2 * (countBadBin m : ℚ) := by
          exact_mod_cast countBadBin_add_two m
        simp [hrec]
    calc
      filteredHilbertSeries R * ((1 - 2 * PowerSeries.X) * (1 - 2 * PowerSeries.X ^ 2))
        = (filteredHilbertSeries R + B) * (1 - 2 * PowerSeries.X) * (1 - 2 * PowerSeries.X ^ 2) -
            (B * (1 - 2 * PowerSeries.X ^ 2)) * (1 - 2 * PowerSeries.X) := by ring
      _ = 1 * (1 - 2 * PowerSeries.X ^ 2) - PowerSeries.X * (1 - 2 * PowerSeries.X) := by
          rw [hGB, hB]
      _ = (1 - 2 * PowerSeries.X ^ 2) - PowerSeries.X * (1 - 2 * PowerSeries.X) := by ring
  exact ⟨hnot_free, hnot_fp, hps⟩

end FourGenExceptional

/-! ### 4. Binary Quadratic Classification, Rationality, FP Decider, and Monomial Corollary -/

section ClassificationAndDecider

private lemma nodup_length_le_one_bqc {l : List ℕ} (hpw : l.Pairwise (· < ·))
    {a : ℕ} (hmem : ∀ c ∈ l, c = a) : l.length ≤ 1 := by
  rcases l with _ | ⟨x, _ | ⟨y, xs⟩⟩
  · simp
  · simp
  · exfalso
    simp only [List.pairwise_cons, List.mem_cons] at hpw
    have hxy : x < y := hpw.1 y (Or.inl rfl)
    have hxa : x = a := hmem x (by simp)
    have hya : y = a := hmem y (by simp)
    omega

private lemma rref_unique_col_bqc {K : Type*} {pivs : List (ℕ × List K)}
    (hpw : (pivs.map Prod.fst).Pairwise (· < ·))
    {c : ℕ} {p₁ p₂ : List K} (h₁ : (c, p₁) ∈ pivs) (h₂ : (c, p₂) ∈ pivs) :
    p₁ = p₂ := by
  induction pivs with
  | nil => cases h₁
  | cons x xs ih =>
    simp only [List.map_cons, List.pairwise_cons] at hpw
    rcases List.mem_cons.mp h₁ with rfl | h₁' <;> rcases List.mem_cons.mp h₂ with h2eq | h₂'
    · cases h2eq; rfl
    · exfalso; exact Nat.lt_irrefl c (hpw.1 c (List.mem_map.mpr ⟨(c, p₂), h₂', rfl⟩))
    · exfalso; subst h2eq; exact Nat.lt_irrefl c (hpw.1 c (List.mem_map.mpr ⟨(c, p₁), h₁', rfl⟩))
    · exact ih hpw.2 h₁' h₂'

private def transformVec6LM_bqc {K : Type*} [Field K] (col_lin : ℕ) (c₀ : K) :
    (Fin 6 → K) →ₗ[K] (Fin 6 → K) where
  toFun v := listToVec 6 (transformRow col_lin c₀ ((List.finRange 6).map v))
  map_add' u v := by
    ext i
    dsimp only [listToVec, transformRow, Pi.add_apply]
    split_ifs
    · fin_cases i <;> simp [List.getD_eq_getElem?_getD] <;> ring
    · simp [normRow, List.getD_eq_getElem?_getD]
  map_smul' c v := by
    ext i
    dsimp only [listToVec, transformRow, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs
    · fin_cases i <;> simp [List.getD_eq_getElem?_getD] <;> ring
    · simp [normRow, List.getD_eq_getElem?_getD]

private lemma listToVec_transformRow_eq_bqc {K : Type*} [Field K] (col_lin : ℕ) (c₀ : K) (r : List K) :
    listToVec 6 (transformRow col_lin c₀ r) = transformVec6LM_bqc col_lin c₀ (listToVec 6 r) := by
  ext i
  dsimp only [transformVec6LM_bqc, LinearMap.coe_mk, AddHom.coe_mk, listToVec, transformRow]
  split_ifs
  · fin_cases i <;> simp [listToVec, List.getD_eq_getElem?_getD]
  · fin_cases i <;> simp [normRow, listToVec, List.getD_eq_getElem?_getD]

private lemma transformRow_mem_span_bqc {K : Type*} [Field K] (col_lin : ℕ) (c₀ : K)
    {rows : List (List K)} {v : List K}
    (hv : listToVec 6 v ∈ Submodule.span K (listToVec 6 '' { r | r ∈ rows })) :
    listToVec 6 (transformRow col_lin c₀ v) ∈
      Submodule.span K (listToVec 6 '' { r | r ∈ rows.map (transformRow col_lin c₀) }) := by
  rw [listToVec_transformRow_eq_bqc]
  have hmem := Submodule.mem_map_of_mem (f := transformVec6LM_bqc col_lin c₀) hv
  rw [Submodule.map_span] at hmem
  have himg : (transformVec6LM_bqc col_lin c₀) '' (listToVec 6 '' { r | r ∈ rows }) =
      listToVec 6 '' { r | r ∈ rows.map (transformRow col_lin c₀) } := by
    ext x
    simp only [Set.mem_image, Set.mem_ofPred_eq, List.mem_map]
    constructor
    · rintro ⟨w, ⟨r, hr, rfl⟩, rfl⟩
      exact ⟨transformRow col_lin c₀ r, ⟨r, hr, rfl⟩, (listToVec_transformRow_eq_bqc col_lin c₀ r).symm⟩
    · rintro ⟨tr, ⟨r, hr, rfl⟩, rfl⟩
      exact ⟨listToVec 6 r, ⟨r, hr, rfl⟩, (listToVec_transformRow_eq_bqc col_lin c₀ r).symm⟩
  rwa [himg] at hmem

private lemma subScaledRow_zero_of_len_bqc {K : Type*} [Field K] {w p : List K}
    (hw : w.length = 6) (hp : p.length = 6) :
    subScaledRow w 0 p = w := by
  apply List.ext_getElem
  · simp [subScaledRow, hw, hp]
  · intro i hi1 hi2
    simp [subScaledRow]

private lemma inSpan_e5_forces_pivot5_bqc {K : Type*} [Field K] [DecidableEq K]
    {rows : List (List K)} (hrref : IsRREF 6 (gaussReduceWithPivots 6 rows))
    (hmem : inSpan 6 rows [0, 0, 0, 0, 0, 1] = true) :
    ∃ p₅, (5, p₅) ∈ gaussReduceWithPivots 6 rows := by
  by_contra hno5
  set pivs := gaussReduceWithPivots 6 rows
  have hfold : ∀ (l : List (ℕ × List K)), (∀ cp ∈ l, cp ∈ pivs) →
      l.foldl (fun w cp => subScaledRow w (w.getD cp.1 0) cp.2)
        (normRow 6 ([0, 0, 0, 0, 0, 1] : List K)) = [0, 0, 0, 0, 0, 1] := by
    intro l hl
    induction l using List.reverseRecOn with
    | nil => simp [normRow, List.range_succ]
    | append_singleton l cp ih =>
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [ih (fun x hx => hl x (List.mem_append.mpr (Or.inl hx)))]
      have hcp := hl cp (by simp)
      obtain ⟨hlt, hplen, _, _, _⟩ := hrref.2 cp.1 cp.2 hcp
      have hne5 : cp.1 ≠ 5 := fun h => hno5 ⟨cp.2, h ▸ hcp⟩
      have hget0 : ([0, 0, 0, 0, 0, 1] : List K).getD cp.1 0 = 0 := by
        interval_cases hcol : cp.1 <;> first | rfl | contradiction
      rw [hget0]
      exact subScaledRow_zero_of_len_bqc rfl hplen
  have hall : ([0, 0, 0, 0, 0, 1] : List K).all (fun x => decide (x = 0)) = true := by
    have hin : inSpan 6 rows [0, 0, 0, 0, 0, 1] = true := hmem
    dsimp only [inSpan] at hin
    rw [hfold pivs (fun _ h => h)] at hin
    exact hin
  have h10 : (1 : K) = 0 := by
    have := List.all_eq_true.mp hall 1 (by simp)
    simp at this
  exact one_ne_zero h10

private lemma inSpan_e3_forces_p3_bqc {K : Type*} [Field K] [DecidableEq K]
    {rows : List (List K)} (hrref : IsRREF 6 (gaussReduceWithPivots 6 rows))
    (hno4 : 4 ∉ (gaussReduceWithPivots 6 rows).map Prod.fst)
    (h5 : ∃ p₅, (5, p₅) ∈ gaussReduceWithPivots 6 rows)
    (hmem : inSpan 6 rows [0, 0, 0, 1, 0, 0] = true) :
    ∃ p₃, (3, p₃) ∈ gaussReduceWithPivots 6 rows ∧ p₃.getD 4 0 = 0 := by
  set pivs := gaussReduceWithPivots 6 rows
  obtain ⟨p₅, hp₅⟩ := h5
  let isE3 : List K → Prop := fun w =>
    w = [0, 0, 0, 1, 0, 0] ∨ ∃ p₃, (3, p₃) ∈ pivs ∧ w = [0, 0, 0, 0, -(p₃.getD 4 0), 0]
  have hfold : ∀ (l : List (ℕ × List K)), (∀ cp ∈ l, cp ∈ pivs) →
      isE3 (l.foldl (fun w cp => subScaledRow w (w.getD cp.1 0) cp.2)
        (normRow 6 ([0, 0, 0, 1, 0, 0] : List K))) := by
    intro l hl
    induction l using List.reverseRecOn with
    | nil => left; simp [normRow, List.range_succ]
    | append_singleton l cp ih =>
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hprev := ih (fun x hx => hl x (List.mem_append.mpr (Or.inl hx)))
      set w := l.foldl (fun w cp => subScaledRow w (w.getD cp.1 0) cp.2)
        (normRow 6 ([0, 0, 0, 1, 0, 0] : List K))
      have hcp := hl cp (by simp)
      obtain ⟨hlt6, hplen, hp1, hplt, hpother⟩ := hrref.2 cp.1 cp.2 hcp
      have hne4 : cp.1 ≠ 4 := fun h => hno4 (List.mem_map.mpr ⟨cp, hcp, h⟩)
      rcases hprev with hw | ⟨p₃, hp₃, hw⟩
      · rw [hw]
        by_cases h3 : cp.1 = 3
        · right
          refine ⟨cp.2, h3 ▸ hcp, ?_⟩
          have hget3 : ([0, 0, 0, 1, 0, 0] : List K).getD cp.1 0 = 1 := by simp [h3]
          rw [hget3]
          apply List.ext_getElem
          · simp [subScaledRow, hplen]
          · intro i hi1 hi2
            have hp0 : cp.2.getD 0 0 = 0 := hplt 0 (by omega)
            have hp1' : cp.2.getD 1 0 = 0 := hplt 1 (by omega)
            have hp2 : cp.2.getD 2 0 = 0 := hplt 2 (by omega)
            have hp3' : cp.2.getD 3 0 = 1 := h3 ▸ hp1
            have hp5' : cp.2.getD 5 0 = 0 := hpother 5 p₅ hp₅ (by omega)
            have hi6 : i < 6 := by simpa using hi2
            interval_cases i
            · simp [subScaledRow, List.getD_eq_getElem?_getD, hplen] at hp0 ⊢; simp [hp0]
            · simp [subScaledRow, List.getD_eq_getElem?_getD, hplen] at hp1' ⊢; simp [hp1']
            · simp [subScaledRow, List.getD_eq_getElem?_getD, hplen] at hp2 ⊢; simp [hp2]
            · simp [subScaledRow, List.getD_eq_getElem?_getD, hplen] at hp3' ⊢; simp [hp3']
            · simp [subScaledRow, List.getD_eq_getElem?_getD, hplen]
            · simp [subScaledRow, List.getD_eq_getElem?_getD, hplen] at hp5' ⊢; simp [hp5']
        · left
          have hget0 : ([0, 0, 0, 1, 0, 0] : List K).getD cp.1 0 = 0 := by
            interval_cases hcol : cp.1 <;> first | rfl | contradiction
          rw [hget0]
          exact subScaledRow_zero_of_len_bqc rfl hplen
      · right
        refine ⟨p₃, hp₃, ?_⟩
        rw [hw]
        have hget0 : ([0, 0, 0, 0, -(p₃.getD 4 0), 0] : List K).getD cp.1 0 = 0 := by
          interval_cases hcol : cp.1 <;> first | rfl | contradiction
        rw [hget0]
        exact subScaledRow_zero_of_len_bqc rfl hplen
  have hall : (pivs.foldl (fun w cp => subScaledRow w (w.getD cp.1 0) cp.2)
      (normRow 6 ([0, 0, 0, 1, 0, 0] : List K))).all (fun x => decide (x = 0)) = true := hmem
  rcases hfold pivs (fun _ h => h) with hw | ⟨p₃, hp₃, hw⟩
  · rw [hw] at hall
    have h10 : (1 : K) = 0 := by
      have := List.all_eq_true.mp hall 1 (by simp)
      simp at this
    exact absurd h10 one_ne_zero
  · rw [hw] at hall
    have h40 : -(p₃.getD 4 0) = 0 := by
      have := List.all_eq_true.mp hall (-(p₃.getD 4 0)) (by simp)
      simpa using this
    exact ⟨p₃, hp₃, neg_eq_zero.mp h40⟩

private lemma quadPivs_not_both_one_two_bqc {K : Type*} [Field K] [DecidableEq K]
    {pivs : List (ℕ × List K)} (hrref : IsRREF 6 pivs)
    (hnot : ¬ (inSpan 3 ((pivs.filter (fun p => decide (p.1 < 3))).map (fun p => proj3 p.2)) [0, 1, 0] = true ∧
               inSpan 3 ((pivs.filter (fun p => decide (p.1 < 3))).map (fun p => proj3 p.2)) [0, 0, 1] = true)) :
    ¬ (1 ∈ pivs.map Prod.fst ∧ 2 ∈ pivs.map Prod.fst) := by
  rintro ⟨h1, h2⟩
  obtain ⟨⟨c1, p1⟩, hp1_mem, hc1⟩ := List.mem_map.mp h1
  obtain ⟨⟨c2, p2⟩, hp2_mem, hc2⟩ := List.mem_map.mp h2
  dsimp only at hc1 hc2
  subst hc1; subst hc2
  set quadPivs := pivs.filter (fun p => decide (p.1 < 3))
  have h1q : (1, p1) ∈ quadPivs := List.mem_filter.mpr ⟨hp1_mem, by simp⟩
  have h2q : (2, p2) ∈ quadPivs := List.mem_filter.mpr ⟨hp2_mem, by simp⟩
  obtain ⟨_, _, hp1_1, hp1_lt, hp1_other⟩ := hrref.2 1 p1 hp1_mem
  obtain ⟨_, _, hp2_1, hp2_lt, _⟩ := hrref.2 2 p2 hp2_mem
  have hproj1 : proj3 p1 = [0, 1, 0] := by
    dsimp only [proj3]
    rw [hp1_lt 0 (by decide), hp1_1, hp1_other 2 p2 hp2_mem (by decide)]
  have hproj2 : proj3 p2 = [0, 0, 1] := by
    dsimp only [proj3]
    rw [hp2_lt 0 (by decide), hp2_lt 1 (by decide), hp2_1]
  apply hnot
  refine ⟨?_, ?_⟩
  · rw [gaussReduce_mem_span_iff]
    exact Submodule.subset_span ⟨[0, 1, 0], by
      rw [← hproj1]; exact List.mem_map.mpr ⟨(1, p1), h1q, rfl⟩, rfl⟩
  · rw [gaussReduce_mem_span_iff]
    exact Submodule.subset_span ⟨[0, 0, 1], by
      rw [← hproj2]; exact List.mem_map.mpr ⟨(2, p2), h2q, rfl⟩, rfl⟩

open Classical in
private lemma quadPivs_both_one_two_of_inSpan_bqc {K : Type*} [Field K] [DecidableEq K]
    {pivs : List (ℕ × List K)} (hrref : IsRREF 6 pivs)
    (hyx : inSpan 3 ((pivs.filter (fun p => decide (p.1 < 3))).map (fun p => proj3 p.2)) [0, 1, 0] = true)
    (hxy : inSpan 3 ((pivs.filter (fun p => decide (p.1 < 3))).map (fun p => proj3 p.2)) [0, 0, 1] = true) :
    1 ∈ pivs.map Prod.fst ∧ 2 ∈ pivs.map Prod.fst := by
  by_contra hnot
  set quadPivs := pivs.filter (fun p => decide (p.1 < 3))
  set wRows := quadPivs.map (fun p => proj3 p.2)
  set quad1 := quadPivs.filter (fun cp => decide (1 ≤ cp.1))
  have hpw_q1 : (quad1.map Prod.fst).Pairwise (· < ·) :=
    hrref.1.sublist ((List.filter_sublist.trans List.filter_sublist).map Prod.fst)
  have hq1_le : quad1.length ≤ 1 := by
    by_contra hgt
    have hge2 : 2 ≤ quad1.length := by omega
    have hsub : ∀ c ∈ quad1.map Prod.fst, c = 1 ∨ c = 2 := by
      intro c hc
      obtain ⟨cp, hcp, rfl⟩ := List.mem_map.mp hc
      simp only [quad1, quadPivs, List.mem_filter, decide_eq_true_eq] at hcp
      omega
    have hmem1 : 1 ∈ quad1.map Prod.fst := by
      by_contra hn1
      have hsub2 : ∀ c ∈ quad1.map Prod.fst, c = 2 := fun c hc =>
        (hsub c hc).resolve_left (fun h => hn1 (h ▸ hc))
      have hle := nodup_length_le_one_bqc hpw_q1 hsub2
      simp only [List.length_map] at hle; omega
    have hmem2 : 2 ∈ quad1.map Prod.fst := by
      by_contra hn2
      have hsub1 : ∀ c ∈ quad1.map Prod.fst, c = 1 := fun c hc =>
        (hsub c hc).resolve_right (fun h => hn2 (h ▸ hc))
      have hle := nodup_length_le_one_bqc hpw_q1 hsub1
      simp only [List.length_map] at hle; omega
    apply hnot
    refine ⟨?_, ?_⟩
    · obtain ⟨cp, hcp, h1⟩ := List.mem_map.mp hmem1
      simp only [quad1, quadPivs, List.mem_filter] at hcp
      exact List.mem_map.mpr ⟨cp, hcp.1.1, h1⟩
    · obtain ⟨cp, hcp, h2⟩ := List.mem_map.mp hmem2
      simp only [quad1, quadPivs, List.mem_filter] at hcp
      exact List.mem_map.mpr ⟨cp, hcp.1.1, h2⟩
  let u₀ : Fin 3 → K :=
    if h0 : ∃ p₀, (0, p₀) ∈ pivs then listToVec 3 (proj3 h0.choose) else 0
  let u₁ : Fin 3 → K :=
    if hq : quad1.length = 1 then listToVec 3 (proj3 (quad1[0]'(by omega)).2) else 0
  have hu0_0 : ∀ (h0 : ∃ p₀, (0, p₀) ∈ pivs), u₀ 0 = 1 := by
    intro h0
    simp only [u₀, dite_eq_left h0, listToVec, proj3]
    exact (hrref.2 0 h0.choose h0.choose_spec).2.2.1
  have hu1_0 : u₁ 0 = 0 := by
    by_cases hq : quad1.length = 1
    · simp only [u₁, dite_eq_left hq, listToVec, proj3]
      have hmem : quad1[0]'(by omega) ∈ quad1 := List.getElem_mem _
      simp only [quad1, quadPivs, List.mem_filter, decide_eq_true_eq] at hmem
      exact (hrref.2 _ _ hmem.1.1).2.2.2.1 0 (Nat.lt_of_lt_of_le Nat.zero_lt_one hmem.2)
    · simp [u₁, hq]
  have hw_sub : Submodule.span K (listToVec 3 '' { r | r ∈ wRows }) ≤ Submodule.span K {u₀, u₁} := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨r, hr, rfl⟩
    obtain ⟨cp, hcp, rfl⟩ := List.mem_map.mp hr
    have hcp_piv : cp ∈ pivs := (List.mem_filter.mp hcp).1
    have hcp_lt3 : cp.1 < 3 := decide_eq_true_eq.mp (List.mem_filter.mp hcp).2
    by_cases h0 : cp.1 = 0
    · have hex0 : ∃ p₀, (0, p₀) ∈ pivs := ⟨cp.2, h0 ▸ hcp_piv⟩
      have heq0 : cp.2 = hex0.choose :=
        rref_unique_col_bqc hrref.1 (h0 ▸ hcp_piv) hex0.choose_spec
      have hvec : listToVec 3 (proj3 cp.2) = u₀ := by
        simp only [u₀, dite_eq_left hex0, heq0]
      rw [hvec]
      exact Submodule.subset_span (Set.mem_insert _ _)
    · have hcp_q1 : cp ∈ quad1 := List.mem_filter.mpr ⟨hcp, decide_eq_true (by omega)⟩
      have hq_pos : 0 < quad1.length := List.length_pos_of_mem hcp_q1
      have hq_eq1 : quad1.length = 1 := by omega
      have hcp_eq : cp = quad1[0]'(by omega) := by
        obtain ⟨i, hi, hei⟩ := List.mem_iff_getElem.mp hcp_q1
        have hi0 : i = 0 := by omega
        subst hi0; exact hei.symm
      have hvec : listToVec 3 (proj3 cp.2) = u₁ := by
        simp only [u₁, dite_eq_left hq_eq1, hcp_eq]
      rw [hvec]
      exact Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hyx_span := hw_sub ((gaussReduce_mem_span_iff 3 wRows [0, 1, 0]).mp hyx)
  have hxy_span := hw_sub ((gaussReduce_mem_span_iff 3 wRows [0, 0, 1]).mp hxy)
  obtain ⟨c₀, c₁, hc⟩ := Submodule.mem_span_pair.mp hyx_span
  obtain ⟨d₀, d₁, hd⟩ := Submodule.mem_span_pair.mp hxy_span
  have hkill0 : ∀ a b : K, ∀ e : Fin 3 → K, e 0 = 0 → a • u₀ + b • u₁ = e → a • u₀ = 0 := by
    intro a b e he0 hab
    by_cases h0 : ∃ p₀, (0, p₀) ∈ pivs
    · have h0' := congrFun hab 0
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hu0_0 h0, mul_one, hu1_0, mul_zero,
        add_zero, he0] at h0'
      rw [h0', zero_smul]
    · simp [u₀, dite_eq_right h0]
  have hc0 := hkill0 c₀ c₁ (listToVec 3 [0, 1, 0]) (by simp [listToVec]) hc
  have hd0 := hkill0 d₀ d₁ (listToVec 3 [0, 0, 1]) (by simp [listToVec]) hd
  rw [hc0, zero_add] at hc
  rw [hd0, zero_add] at hd
  have hc_1 : c₁ * u₁ 1 = 1 := by have := congrFun hc 1; simpa [listToVec] using this
  have hd_1 : d₁ * u₁ 1 = 0 := by have := congrFun hd 1; simpa [listToVec] using this
  have hd_2 : d₁ * u₁ 2 = 1 := by have := congrFun hd 2; simpa [listToVec] using this
  have hd1_ne0 : d₁ ≠ 0 := fun h => by simp [h] at hd_2
  have hu1_1_0 : u₁ 1 = 0 := (mul_eq_zero.mp hd_1).resolve_left hd1_ne0
  simp [hu1_1_0] at hc_1

private lemma rref_lin_two_adjoin_top_bqc {K : Type*} [Field K]
    {pivs : List (ℕ × List K)} (hrref : IsRREF 6 pivs)
    (h2 : (pivs.filter (fun p => decide (4 ≤ p.1))).length ≥ 2) :
    Algebra.adjoin K (evalVec6 (FreeAlgebra.ι K 0) (FreeAlgebra.ι K 1) ''
      (Prod.snd '' { p | p ∈ pivs })) = ⊤ := by
  obtain ⟨hpw, hprop⟩ := hrref
  set lp := pivs.filter (fun p => decide (4 ≤ p.1))
  have hsub_lp : ∀ x ∈ lp, x ∈ pivs ∧ 4 ≤ x.1 ∧ x.1 < 6 := by
    intro x hx
    simp only [lp, List.mem_filter, decide_eq_true_eq] at hx
    exact ⟨hx.1, hx.2, (hprop x.1 x.2 hx.1).1⟩
  have hpw_lp : (lp.map Prod.fst).Pairwise (· < ·) :=
    hpw.sublist (List.filter_sublist.map Prod.fst)
  have hex4 : ∃ p4, (4, p4) ∈ pivs := by
    have hmem_45 : ∀ c ∈ lp.map Prod.fst, c = 4 ∨ c = 5 := by
      intro c hc; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc; obtain ⟨_, h4, h6⟩ := hsub_lp x hx; omega
    by_contra hno
    have hsub : ∀ c ∈ lp.map Prod.fst, c = 5 := fun c hc =>
      (hmem_45 c hc).resolve_left fun h4 => by
        obtain ⟨x, hx, hx1⟩ := List.mem_map.mp hc
        exact hno ⟨x.2, (hx1.trans h4) ▸ (hsub_lp x hx).1⟩
    have hle := nodup_length_le_one_bqc hpw_lp hsub
    simp only [List.length_map] at hle; omega
  have hex5 : ∃ p5, (5, p5) ∈ pivs := by
    have hmem_45 : ∀ c ∈ lp.map Prod.fst, c = 4 ∨ c = 5 := by
      intro c hc; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc; obtain ⟨_, h4, h6⟩ := hsub_lp x hx; omega
    by_contra hno
    have hsub : ∀ c ∈ lp.map Prod.fst, c = 4 := fun c hc =>
      (hmem_45 c hc).resolve_right fun h5 => by
        obtain ⟨x, hx, hx1⟩ := List.mem_map.mp hc
        exact hno ⟨x.2, (hx1.trans h5) ▸ (hsub_lp x hx).1⟩
    have hle := nodup_length_le_one_bqc hpw_lp hsub
    simp only [List.length_map] at hle; omega
  obtain ⟨p4, hp4⟩ := hex4
  obtain ⟨p5, hp5⟩ := hex5
  obtain ⟨_, _, hp4_1, hp4_lt, hp4_other⟩ := hprop 4 p4 hp4
  obtain ⟨_, _, hp5_1, hp5_lt, _⟩ := hprop 5 p5 hp5
  have hev4 : evalVec6 (FreeAlgebra.ι K 0) (FreeAlgebra.ι K 1) p4 = FreeAlgebra.ι K 1 := by
    dsimp only [evalVec6]
    rw [hp4_lt 0 (by decide), hp4_lt 1 (by decide), hp4_lt 2 (by decide), hp4_lt 3 (by decide),
      hp4_1, hp4_other 5 p5 hp5 (by decide)]
    simp
  have hev5 : evalVec6 (FreeAlgebra.ι K 0) (FreeAlgebra.ι K 1) p5 = FreeAlgebra.ι K 0 := by
    dsimp only [evalVec6]
    rw [hp5_lt 0 (by decide), hp5_lt 1 (by decide), hp5_lt 2 (by decide), hp5_lt 3 (by decide),
      hp5_lt 4 (by decide), hp5_1]
    simp
  rw [eq_top_iff, ← FreeAlgebra.adjoin_range_ι K (Fin 2)]
  refine Algebra.adjoin_le ?_
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · have hmem : evalVec6 (FreeAlgebra.ι K 0) (FreeAlgebra.ι K 1) p5 ∈
        evalVec6 (FreeAlgebra.ι K 0) (FreeAlgebra.ι K 1) '' (Prod.snd '' { p | p ∈ pivs }) :=
      ⟨p5, ⟨(5, p5), hp5, rfl⟩, rfl⟩
    rw [hev5] at hmem; exact Algebra.subset_adjoin (by simpa using hmem)
  · have hmem : evalVec6 (FreeAlgebra.ι K 0) (FreeAlgebra.ι K 1) p4 ∈
        evalVec6 (FreeAlgebra.ι K 0) (FreeAlgebra.ι K 1) '' (Prod.snd '' { p | p ∈ pivs }) :=
      ⟨p4, ⟨(4, p4), hp4, rfl⟩, rfl⟩
    rw [hev4] at hmem; exact Algebra.subset_adjoin (by simpa using hmem)

private lemma basisWords6_mem_degTwo_iff_bqc {col : ℕ} (hcol : col < 4) :
    (basisWords6[col]'(by simpa [basisWords6] using Nat.lt_trans hcol (by decide))).length = 2 := by
  rcases col with _ | _ | _ | _ | n <;> first | rfl | (exfalso; omega)

private lemma basisWords6_getElem_inj_bqc {i j : ℕ} (hi : i < 6) (hj : j < 6)
    (h : basisWords6[i]'(by simpa [basisWords6] using hi) =
         basisWords6[j]'(by simpa [basisWords6] using hj)) : i = j := by
  interval_cases i <;> interval_cases j <;> first | rfl | (simp [basisWords6] at h)

private lemma basisWords6_ne_singleton0_bqc {i : ℕ} (hi : i < 3) :
    ([0] : List (Fin 2)) ≠ basisWords6[i]'(by simpa [basisWords6] using Nat.lt_trans hi (by decide)) := by
  interval_cases i <;> simp [basisWords6]

private lemma basisWords6_mem_01_bqc {i : ℕ} (hi : i < 3) (hne2 : i ≠ 2) :
    basisWords6[i]'(by simpa [basisWords6] using Nat.lt_trans hi (by decide)) = [1, 1] ∨
    basisWords6[i]'(by simpa [basisWords6] using Nat.lt_trans hi (by decide)) = [1, 0] := by
  interval_cases i
  · left; rfl
  · right; rfl
  · exact absurd rfl hne2

private lemma basisWords6_mem_02_bqc {i : ℕ} (hi : i < 3) (hne1 : i ≠ 1) :
    basisWords6[i]'(by simpa [basisWords6] using Nat.lt_trans hi (by decide)) = [1, 1] ∨
    basisWords6[i]'(by simpa [basisWords6] using Nat.lt_trans hi (by decide)) = [0, 1] := by
  interval_cases i
  · left; rfl
  · exact absurd rfl hne1
  · right; rfl

/-- An ordered free generating family for the ambient filtration, with precisely
    `p` degree-one and `q` degree-two generators. In formal coordinates, the
    words of weight at most `n` span exactly the ambient degree-`≤ n` piece. -/
structure BinaryQuadraticFreeBasis {K : Type*} [Field K]
    (R : Subalgebra K (FreeAlgebra K (Fin 2))) (p q : ℕ) where
  generators : Fin (p + q) → FreeAlgebra K (Fin 2)
  adjoin_eq : Algebra.adjoin K (Set.range generators) = R
  lift_injective : Function.Injective (FreeAlgebra.lift K generators)
  generator_degree : ∀ i, polyDeg (generators i) = if i.1 < p then 1 else 2
  filtration : ∀ (f : FreeAlgebra K (Fin (p + q))) (n : ℕ),
    polyDeg (FreeAlgebra.lift K generators f) ≤ n ↔
      ∀ w ∈ (toMA f).coeff.support, wordWeight generators (FreeMonoid.toList w) ≤ n
  hilbert_series : filteredHilbertSeries R *
    (1 - (p : PowerSeries ℚ) * PowerSeries.X - (q : PowerSeries ℚ) * PowerSeries.X ^ 2) = 1

/-- The two coefficients count the actual generators of the corresponding degrees. -/
theorem BinaryQuadraticFreeBasis.generator_counts {K : Type*} [Field K]
    {R : Subalgebra K (FreeAlgebra K (Fin 2))} {p q : ℕ}
    (b : BinaryQuadraticFreeBasis R p q) :
    Nat.card {i : Fin (p + q) // polyDeg (b.generators i) = 1} = p ∧
    Nat.card {i : Fin (p + q) // polyDeg (b.generators i) = 2} = q := by
  have h₁ (i : Fin (p + q)) : polyDeg (b.generators i) = 1 ↔ i.1 < p := by
    rw [b.generator_degree]
    split_ifs <;> simp [*]
  have h₂ (i : Fin (p + q)) : polyDeg (b.generators i) = 2 ↔ p ≤ i.1 := by
    rw [b.generator_degree]
    split_ifs with hi
    · simp [Nat.not_le_of_lt hi]
    · simp [Nat.le_of_not_gt hi]
  let e₁ : {i : Fin (p + q) // polyDeg (b.generators i) = 1} ≃ Fin p :=
    { toFun := fun i => ⟨i.1.1, (h₁ i.1).mp i.2⟩
      invFun := fun i => ⟨Fin.castAdd q i, (h₁ _).mpr i.isLt⟩
      left_inv := fun i => Subtype.ext (Fin.ext rfl)
      right_inv := fun i => Fin.ext rfl }
  let e₂ : {i : Fin (p + q) // polyDeg (b.generators i) = 2} ≃ Fin q :=
    { toFun := fun i => ⟨i.1.1 - p, by
        have := i.1.isLt
        have := (h₂ i.1).mp i.2
        omega⟩
      invFun := fun i => ⟨Fin.natAdd p i, (h₂ _).mpr (by simp)⟩
      left_inv := fun i => Subtype.ext (Fin.ext (Nat.add_sub_of_le ((h₂ i.1).mp i.2)))
      right_inv := fun i => Fin.ext (Nat.add_sub_cancel_left p i.1) }
  simpa only [Nat.card_fin] using And.intro (Nat.card_congr e₁) (Nat.card_congr e₂)

private noncomputable def BinaryQuadraticFreeBasis.ofCode {K : Type*} [Field K]
    {R : Subalgebra K (FreeAlgebra K (Fin 2))} {p q : ℕ}
    (g : Fin (p + q) → FreeAlgebra K (Fin 2)) (hg_nz : ∀ i, g i ≠ 0)
    (hg_deg : ∀ i, polyDeg (g i) = if i.1 < p then 1 else 2)
    (hcode : IsPrefixCode (fun i => leadWord (g i)) ∨ IsSuffixCode (fun i => leadWord (g i)))
    (hR : Algebra.adjoin K (Set.range g) = R) : BinaryQuadraticFreeBasis R p q := by
  have hflat : Function.Injective (fun ws : List (Fin (p + q)) =>
      (ws.map (fun i => leadWord (g i))).flatten) := by
    rcases hcode with h | h
    · exact prefixCode_flatten_injective h
    · exact suffixCode_flatten_injective h
  exact ⟨g, hR, lift_injective_of_leadWord_flatten_injective g hg_nz hflat, hg_deg,
    polyDeg_lift_le_iff_of_leadWord_flatten_injective g hg_nz hflat,
    filteredHilbertSeries_degOne_degTwo g hg_nz hg_deg hcode hR⟩

private noncomputable def BinaryQuadraticFreeBasis.map {K : Type*} [Field K]
    {R : Subalgebra K (FreeAlgebra K (Fin 2))} {p q : ℕ}
    (b : BinaryQuadraticFreeBasis R p q) (Φ : FreeAlgebra K (Fin 2) ≃ₐ[K] FreeAlgebra K (Fin 2))
    (hdeg : ∀ f, polyDeg (Φ f) = polyDeg f) :
    BinaryQuadraticFreeBasis (R.map Φ.toAlgHom) p q := by
  let g := fun i => Φ (b.generators i)
  have hcomp : FreeAlgebra.lift K g = Φ.toAlgHom.comp (FreeAlgebra.lift K b.generators) := by
    apply FreeAlgebra.hom_ext
    funext i
    simp [g]
  have hweight (ws : List (Fin (p + q))) : wordWeight g ws = wordWeight b.generators ws := by
    simp [wordWeight, g, hdeg]
  refine ⟨g, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← b.adjoin_eq, AlgHom.map_adjoin]
    congr 1
    exact Set.range_comp _ _
  · rw [hcomp]
    exact Φ.injective.comp b.lift_injective
  · intro i
    rw [show polyDeg (g i) = polyDeg (b.generators i) from hdeg _, b.generator_degree]
  · intro f n
    rw [hcomp]
    simp only [AlgHom.coe_comp, Function.comp_apply, AlgEquiv.coe_toAlgHom, hdeg, hweight]
    exact b.filtration f n
  · rw [filteredHilbertSeries_map_of_deg_preserving Φ hdeg R]
    exact b.hilbert_series

private lemma free_top_binaryQuadraticBasis {K : Type*} [Field K]
    (R : Subalgebra K (FreeAlgebra K (Fin 2))) (hR : R = ⊤) :
    IsFreeFinAlgSubalgebra R ∧ Nonempty (BinaryQuadraticFreeBasis R 2 0) := by
  let g : Fin (2 + 0) → FreeAlgebra K (Fin 2) := fun i => FreeAlgebra.ι K i
  have hg_adjoin : Algebra.adjoin K (Set.range g) = R := by
    rw [hR, FreeAlgebra.adjoin_range_ι]
  have hg_nz : ∀ i : Fin (2 + 0), g i ≠ 0 := by
    intro i h0
    have := congrArg (coeff [i]) h0
    simp [g, coeff_ι, coeff_zero] at this
  have hlead : ∀ i : Fin (2 + 0), leadWord (g i) = [i] := by
    intro i
    rw [show g i = evalWord (K := K) [i] from by simp [g, evalWord], leadWord_evalWord]
  have hg_deg : ∀ i : Fin (2 + 0), polyDeg (g i) = if i.1 < 2 then 1 else 2 := by
    intro i
    rw [ite_eq_left i.isLt]
    exact polyDeg_ι i
  have hcode : IsPrefixCode (fun i => leadWord (g i)) ∨ IsSuffixCode (fun i => leadWord (g i)) := by
    refine Or.inl ⟨fun i => by dsimp only; rw [hlead]; simp, fun i₁ i₂ hne hpfx => ?_⟩
    dsimp only at hpfx
    rw [hlead, hlead] at hpfx
    obtain ⟨t, ht⟩ := hpfx
    have hlen_t : t.length = 0 := by
      have h := congrArg List.length ht
      simp only [List.length_append, List.length_cons, List.length_nil] at h
      omega
    rw [List.length_eq_zero_iff.mp hlen_t, List.append_nil, List.cons.injEq] at ht
    exact hne ht.1
  exact ⟨⟨2, ⟨hR ▸ Subalgebra.topEquiv⟩⟩,
    ⟨BinaryQuadraticFreeBasis.ofCode g hg_nz hg_deg hcode hg_adjoin⟩⟩

def fpDegTwoDeciderSub {K : Type*} [Field K] [DecidableEq K]
    (rows : List (List K)) (linPivs : List (ℕ × List K)) : Bool :=
  let cp := linPivs.getD 0 (5, [])
  let col_lin := cp.1
  let c₀ := cp.2.getD 5 0
  let rows' := rows.map (transformRow col_lin c₀) ++ [[0, 0, 0, 1, 0, 0]]
  let pivs' := gaussReduceWithPivots 6 rows'
  let linPivs' := pivs'.filter (fun p => decide (4 ≤ p.1))
  if 2 ≤ linPivs'.length then true
  else
    let quadPivs := pivs'.filter (fun p => decide (p.1 < 3))
    let wRows := quadPivs.map (fun p => proj3 p.2)
    let hasZero := 1 ≤ (pivs'.filter (fun p => decide (p.1 = 0))).length
    !(inSpan 3 wRows [0, 1, 0] && inSpan 3 wRows [0, 0, 1] && hasZero)

def fpDegTwoDecider {K : Type*} [Field K] [DecidableEq K] (Y : RawPolyList (Fin 2) K) : Bool :=
  let rows := Y.map rawPolyToVec
  let pivs := gaussReduceWithPivots 6 rows
  let linPivs := pivs.filter (fun p => decide (4 ≤ p.1))
  if linPivs.length = 1 then fpDegTwoDeciderSub rows linPivs else true

open Classical in
private lemma binary_quad_core {K : Type*} [Field K] [DecidableEq K]
    (Y : RawPolyList (Fin 2) K) (hdeg : ∀ p ∈ Y, polyDeg (evalRawPoly p) ≤ 2) :
    let R := adjoinRawPolyList Y
    (fpDegTwoDecider Y = true ↔ IsFinitelyPresentedAlg K R) ∧
    ((IsFreeFinAlgSubalgebra R ∧ IsFinitelyPresentedAlg K R ∧
      ∃ p q : ℕ, Nonempty (BinaryQuadraticFreeBasis R p q)) ∨
     (¬ IsFreeFinAlgSubalgebra R ∧
      (∃ (f : FreeAlgebra K (Fin 3) →ₐ[K] R) (rel : FreeAlgebra K (Fin 3)),
        Function.Surjective f ∧ TwoSidedIdeal.ker f.toRingHom = TwoSidedIdeal.span {rel}) ∧
      IsFinitelyPresentedAlg K R ∧
      filteredHilbertSeries R * (1 - PowerSeries.X - 2 * PowerSeries.X ^ 2 + PowerSeries.X ^ 3) = 1) ∨
     (¬ IsFreeFinAlgSubalgebra R ∧ ¬ IsFinitelyPresentedAlg K R ∧
      filteredHilbertSeries R * (1 - 2 * PowerSeries.X) * (1 - 2 * PowerSeries.X ^ 2) =
        (1 - 2 * PowerSeries.X ^ 2) - PowerSeries.X * (1 - 2 * PowerSeries.X))) := by
  intro R
  let rows := Y.map rawPolyToVec
  obtain ⟨pivs, hpivs_def⟩ : ∃ pivs, gaussReduceWithPivots 6 rows = pivs := ⟨_, rfl⟩
  obtain ⟨linPivs, hlinPivs_def⟩ :
      ∃ linPivs, pivs.filter (fun p => decide (4 ≤ p.1)) = linPivs := ⟨_, rfl⟩
  have hrref : IsRREF 6 pivs := hpivs_def ▸ gaussReduceWithPivots_isRREF 6 rows
  obtain ⟨hpw, hprop⟩ := hrref
  have hR_eq : R =
      Algebra.adjoin K (evalVec6 (FreeAlgebra.ι K 0) (FreeAlgebra.ι K 1) ''
        (Prod.snd '' { p | p ∈ pivs })) := by
    dsimp only [R]
    rw [adjoinRawPolyList_eq_adjoin_evalVec6 Y hdeg]
    refine adjoin_evalVec6_eq_of_span_eq _ _ ?_
    have hsp := gaussReduce_span_eq (K := K) 6 rows
    rw [gaussReduce, hpivs_def] at hsp
    have himg : { r | r ∈ pivs.map Prod.snd } = Prod.snd '' { p | p ∈ pivs } := by ext r; simp
    rw [← himg]
    exact hsp.symm
  have hlin_bound : linPivs.length ≤ 2 := by
    have hsub : ∀ c ∈ linPivs.map Prod.fst, c = 4 ∨ c = 5 := by
      intro c hc
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc
      rw [← hlinPivs_def] at hx
      simp only [List.mem_filter, decide_eq_true_eq] at hx
      have h6 := (hprop x.1 x.2 hx.1).1
      omega
    have hpw_lp : (linPivs.map Prod.fst).Pairwise (· < ·) := by
      rw [← hlinPivs_def]
      exact hpw.sublist (List.filter_sublist.map Prod.fst)
    rcases hlp : linPivs.map Prod.fst with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
    · have : linPivs.length = 0 := by simpa using congrArg List.length hlp
      omega
    · have : linPivs.length = 1 := by simpa using congrArg List.length hlp
      omega
    · have : linPivs.length = 2 := by simpa using congrArg List.length hlp
      omega
    · exfalso
      have ha := hsub a (by rw [hlp]; simp)
      have hb := hsub b (by rw [hlp]; simp)
      have hc := hsub c (by rw [hlp]; simp)
      rw [hlp] at hpw_lp
      have hab : a < b := List.rel_of_pairwise_cons hpw_lp (by simp)
      have hbc : b < c := List.rel_of_pairwise_cons (List.pairwise_cons.mp hpw_lp).2 (by simp)
      omega
  dsimp only [fpDegTwoDecider]
  rw [hpivs_def, hlinPivs_def]
  by_cases h1 : linPivs.length = 1
  · rw [ite_eq_left h1]
    obtain ⟨⟨col_lin, r_lin⟩, hlin_eq⟩ := List.length_eq_one_iff.mp h1
    have hcp_mem : (col_lin, r_lin) ∈ pivs.filter (fun p => decide (4 ≤ p.1)) := by
      rw [hlinPivs_def, hlin_eq]; simp
    have hcp_piv : (col_lin, r_lin) ∈ pivs := (List.mem_filter.mp hcp_mem).1
    have hcol_ge4 : 4 ≤ col_lin := decide_eq_true_eq.mp (List.mem_filter.mp hcp_mem).2
    obtain ⟨hcol_lt6, _, hr_1, hr_lt, _⟩ := hprop col_lin r_lin hcp_piv
    have hcol_cases : col_lin = 4 ∨ col_lin = 5 := by omega
    set c₀ := r_lin.getD 5 0
    set Φ := basisChangeEquiv col_lin c₀
    let R' : Subalgebra K (FreeAlgebra K (Fin 2)) :=
      Subalgebra.map Φ.symm.toAlgHom R
    let eR : R ≃ₐ[K] R' := subalgebraMapEquivOfInj Φ.symm.toAlgHom Φ.symm.injective R
    have hfree_iff : IsFreeFinAlgSubalgebra R' ↔ IsFreeFinAlgSubalgebra R :=
      (isFreeFinAlgSubalgebra_of_inj_subalgebra_embed Φ.symm.toAlgHom Φ.symm.injective R).symm
    have hfp_iff : IsFinitelyPresentedAlg K R' ↔ IsFinitelyPresentedAlg K R :=
      (isFinitelyPresentedAlg_of_inj_subalgebra_embed Φ.symm.toAlgHom Φ.symm.injective R).symm
    have hhil_eq : filteredHilbertSeries R' = filteredHilbertSeries R :=
      filteredHilbertSeries_map_of_deg_preserving Φ.symm (polyDeg_basisChangeEquiv_symm col_lin c₀) R
    have hΦ_deg (f : FreeAlgebra K (Fin 2)) : polyDeg (Φ f) = polyDeg f := by
      have heq := polyDeg_basisChangeEquiv_symm col_lin c₀ (Φ f)
      change polyDeg (Φ.symm (Φ f)) = polyDeg (Φ f) at heq
      rw [Φ.symm_apply_apply] at heq
      exact heq.symm
    have hmap : R'.map Φ.toAlgHom = R := by
      dsimp only [R']
      rw [Subalgebra.map_map]
      have hcomp : Φ.toAlgHom.comp Φ.symm.toAlgHom = AlgHom.id K _ := by
        apply AlgHom.ext
        intro f
        exact Φ.apply_symm_apply f
      rw [hcomp, Subalgebra.map_id]
    have transport {p q : ℕ} (b : BinaryQuadraticFreeBasis R' p q) :
        BinaryQuadraticFreeBasis R p q := hmap ▸ b.map Φ hΦ_deg
    have htr_lin : transformRow col_lin c₀ r_lin = [0, 0, 0, 0, 0, 1] := by
      rcases hcol_cases with rfl | rfl
      · dsimp only [transformRow]
        rw [ite_eq_left rfl, hr_lt 0 (by decide), hr_lt 1 (by decide), hr_lt 2 (by decide),
          hr_lt 3 (by decide), hr_1]
        simp [c₀]
      · dsimp only [transformRow]
        rw [ite_eq_right (by decide)]
        apply List.ext_getElem (by simp [normRow])
        intro i hi1 hi2
        simp only [normRow, List.getElem_map, List.getElem_range]
        rcases i with _ | _ | _ | _ | _ | _ | n
        · exact hr_lt 0 (by decide)
        · exact hr_lt 1 (by decide)
        · exact hr_lt 2 (by decide)
        · exact hr_lt 3 (by decide)
        · exact hr_lt 4 (by decide)
        · exact hr_1
        · exfalso; simp [normRow] at hi1; omega
    let rows' := rows.map (transformRow col_lin c₀) ++ [[0, 0, 0, 1, 0, 0]]
    obtain ⟨pivs', hpivs'_def⟩ : ∃ pivs', gaussReduceWithPivots 6 rows' = pivs' := ⟨_, rfl⟩
    obtain ⟨linPivs', hlinPivs'_def⟩ :
        ∃ linPivs', pivs'.filter (fun p => decide (4 ≤ p.1)) = linPivs' := ⟨_, rfl⟩
    have hrref' : IsRREF 6 pivs' := hpivs'_def ▸ gaussReduceWithPivots_isRREF 6 rows'
    have hpw' := hrref'.1
    have hprop' := hrref'.2
    have hlin_getD : linPivs.getD 0 (5, []) = (col_lin, r_lin) := by simp [hlin_eq]
    have ha_in_R' : FreeAlgebra.ι K 0 ∈ R' := by
      have hr_in_R : evalVec6 (FreeAlgebra.ι K 0) (FreeAlgebra.ι K 1) r_lin ∈ R := by
        rw [hR_eq]
        exact Algebra.subset_adjoin ⟨r_lin, ⟨(col_lin, r_lin), hcp_piv, rfl⟩, rfl⟩
      have hmem : Φ.symm (evalVec6 (FreeAlgebra.ι K 0) (FreeAlgebra.ι K 1) r_lin) ∈ R' :=
        Subalgebra.mem_map.mpr ⟨_, hr_in_R, rfl⟩
      rw [basisChangeEquiv_symm_evalVec6, htr_lin] at hmem
      simpa [evalVec6] using hmem
    have haa_in_R' : FreeAlgebra.ι K 0 * FreeAlgebra.ι K 0 ∈ R' := Subalgebra.mul_mem R' ha_in_R' ha_in_R'
    have hR'_pre : R' = Algebra.adjoin K (evalVec6 (FreeAlgebra.ι K 0) (FreeAlgebra.ι K 1) ''
        { r | r ∈ rows' }) := by
      apply le_antisymm
      · dsimp only [R', R]
        rw [adjoinRawPolyList_eq_adjoin_evalVec6 Y hdeg, AlgHom.map_adjoin]
        refine Algebra.adjoin_le ?_
        rintro _ ⟨_, ⟨r, hr, rfl⟩, rfl⟩
        change Φ.symm (evalVec6 (FreeAlgebra.ι K 0) (FreeAlgebra.ι K 1) r) ∈ _
        rw [basisChangeEquiv_symm_evalVec6]
        exact Algebra.subset_adjoin ⟨transformRow col_lin c₀ r,
          List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨r, hr, rfl⟩)), rfl⟩
      · refine Algebra.adjoin_le ?_
        rintro _ ⟨r, hr, rfl⟩
        rcases List.mem_append.mp hr with hr_map | hr_one
        · obtain ⟨r₀, hr₀, rfl⟩ := List.mem_map.mp hr_map
          rw [← basisChangeEquiv_symm_evalVec6]
          refine Subalgebra.mem_map.mpr ⟨evalVec6 (FreeAlgebra.ι K 0) (FreeAlgebra.ι K 1) r₀, ?_, rfl⟩
          dsimp only [R]
          rw [adjoinRawPolyList_eq_adjoin_evalVec6 Y hdeg]
          exact Algebra.subset_adjoin ⟨r₀, hr₀, rfl⟩
        · rw [List.mem_singleton] at hr_one
          subst hr_one
          simpa [evalVec6] using haa_in_R'
    have hR'_eq : R' = Algebra.adjoin K (evalVec6 (FreeAlgebra.ι K 0) (FreeAlgebra.ι K 1) ''
        (Prod.snd '' { p | p ∈ pivs' })) := by
      rw [hR'_pre]
      refine adjoin_evalVec6_eq_of_span_eq _ _ ?_
      have hsp := gaussReduce_span_eq (K := K) 6 rows'
      rw [gaussReduce, hpivs'_def] at hsp
      have himg : { r | r ∈ pivs'.map Prod.snd } = Prod.snd '' { p | p ∈ pivs' } := by ext r; simp
      rw [← himg]
      exact hsp.symm
    have he5_span : listToVec 6 ([0, 0, 0, 0, 0, 1] : List K) ∈
        Submodule.span K (listToVec 6 '' { r | r ∈ rows' }) := by
      have hr_span : listToVec 6 r_lin ∈ Submodule.span K (listToVec 6 '' { r | r ∈ rows }) := by
        rw [← gaussReduce_span_eq 6 rows]
        exact Submodule.subset_span ⟨r_lin, by simpa [gaussReduce, hpivs_def] using ⟨col_lin, hcp_piv⟩, rfl⟩
      have htr := transformRow_mem_span_bqc col_lin c₀ hr_span
      rw [htr_lin] at htr
      refine Submodule.span_mono ?_ htr
      intro x hx
      obtain ⟨r, hr, rfl⟩ := hx
      exact ⟨r, List.mem_append.mpr (Or.inl hr), rfl⟩
    have he3_span : listToVec 6 ([0, 0, 0, 1, 0, 0] : List K) ∈
        Submodule.span K (listToVec 6 '' { r | r ∈ rows' }) :=
      Submodule.subset_span ⟨[0, 0, 0, 1, 0, 0], by simp [rows'], rfl⟩
    have hin_e5 : inSpan 6 rows' [0, 0, 0, 0, 0, 1] = true :=
      (gaussReduce_mem_span_iff 6 rows' [0, 0, 0, 0, 0, 1]).mpr he5_span
    have hin_e3 : inSpan 6 rows' [0, 0, 0, 1, 0, 0] = true :=
      (gaussReduce_mem_span_iff 6 rows' [0, 0, 0, 1, 0, 0]).mpr he3_span
    dsimp only [fpDegTwoDeciderSub]
    rw [hlin_getD, hpivs'_def, hlinPivs'_def]
    by_cases h2' : 2 ≤ linPivs'.length
    · rw [ite_eq_left h2']
      have hR'_top : R' = ⊤ := by
        rw [hR'_eq]
        exact rref_lin_two_adjoin_top_bqc hrref' (by rwa [hlinPivs'_def])
      obtain ⟨hfree', ⟨basis'⟩⟩ := free_top_binaryQuadraticBasis R' hR'_top
      rw [hfree_iff] at hfree'
      have hfp := isFinitelyPresentedAlg_of_isFreeFinAlgSubalgebra R hfree'
      exact ⟨⟨fun _ => hfp, fun _ => rfl⟩, Or.inl ⟨hfree', hfp, 2, 0, ⟨transport basis'⟩⟩⟩
    · rw [ite_eq_right h2']
      have hp₅_ex := inSpan_e5_forces_pivot5_bqc (by rw [hpivs'_def]; exact hrref') hin_e5
      rw [hpivs'_def] at hp₅_ex
      obtain ⟨p₅, hp₅⟩ := hp₅_ex
      have hno4 : 4 ∉ pivs'.map Prod.fst := by
        intro h4
        obtain ⟨⟨c4, p4⟩, hp4, hc4⟩ := List.mem_map.mp h4
        dsimp only at hc4; subst hc4
        have hmem4 : (4, p4) ∈ linPivs' := hlinPivs'_def ▸ List.mem_filter.mpr ⟨hp4, by simp⟩
        have hmem5 : (5, p₅) ∈ linPivs' := hlinPivs'_def ▸ List.mem_filter.mpr ⟨hp₅, by simp⟩
        have hne45 : (4, p4) ≠ (5, p₅) := by simp
        apply h2'
        by_contra hlt2
        have hle1 : linPivs'.length ≤ 1 := by omega
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0' | h1'
        · rw [List.length_eq_zero_iff.mp h0'] at hmem4; cases hmem4
        · obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp h1'
          rw [hx, List.mem_singleton] at hmem4 hmem5
          exact hne45 (hmem4.trans hmem5.symm)
      have hp₃_ex := inSpan_e3_forces_p3_bqc (by rw [hpivs'_def]; exact hrref')
        (by rw [hpivs'_def]; exact hno4) (by rw [hpivs'_def]; exact ⟨p₅, hp₅⟩) hin_e3
      rw [hpivs'_def] at hp₃_ex
      obtain ⟨p₃, hp₃, hp₃_4⟩ := hp₃_ex
      have hp5_eval : evalVec6 (FreeAlgebra.ι K 0) (FreeAlgebra.ι K 1) p₅ = FreeAlgebra.ι K 0 := by
        obtain ⟨_, _, h1', hlt', _⟩ := hprop' 5 p₅ hp₅
        dsimp only [evalVec6]
        rw [hlt' 0 (by decide), hlt' 1 (by decide), hlt' 2 (by decide),
          hlt' 3 (by decide), hlt' 4 (by decide), h1']
        simp
      have hp3_eval : evalVec6 (FreeAlgebra.ι K 0) (FreeAlgebra.ι K 1) p₃ =
          FreeAlgebra.ι K 0 * FreeAlgebra.ι K 0 := by
        obtain ⟨_, _, h1', hlt', hother'⟩ := hprop' 3 p₃ hp₃
        dsimp only [evalVec6]
        rw [hlt' 0 (by decide), hlt' 1 (by decide), hlt' 2 (by decide),
          h1', hp₃_4, hother' 5 p₅ hp₅ (by decide)]
        simp
      obtain ⟨quadPivs, hquad_def⟩ :
          ∃ q, pivs'.filter (fun p => decide (p.1 < 3)) = q := ⟨_, rfl⟩
      have hR'_quad : R' = Algebra.adjoin K (insert (FreeAlgebra.ι K 0)
          (evalVec6 (FreeAlgebra.ι K 0) (FreeAlgebra.ι K 1) '' (Prod.snd '' { p | p ∈ quadPivs }))) := by
        rw [hR'_eq]
        apply le_antisymm
        · refine Algebra.adjoin_le ?_
          rintro _ ⟨r, ⟨⟨col, p⟩, hcp, rfl⟩, rfl⟩
          obtain ⟨hlt6, _⟩ := hprop' col p hcp
          have hcol_cases : col < 3 ∨ col = 3 ∨ col = 5 := by
            by_contra hnot
            have h4 : col = 4 := by omega
            exact hno4 (List.mem_map.mpr ⟨(col, p), hcp, h4⟩)
          rcases hcol_cases with hlt3 | rfl | rfl
          · exact Algebra.subset_adjoin (Set.mem_insert_of_mem _
              ⟨p, ⟨(col, p), hquad_def ▸ List.mem_filter.mpr ⟨hcp, decide_eq_true hlt3⟩, rfl⟩, rfl⟩)
          · have hpeq : p = p₃ := rref_unique_col_bqc hpw' hcp hp₃
            rw [hpeq, hp3_eval]
            exact Subalgebra.mul_mem _ (Algebra.subset_adjoin (Set.mem_insert _ _))
              (Algebra.subset_adjoin (Set.mem_insert _ _))
          · have hpeq : p = p₅ := rref_unique_col_bqc hpw' hcp hp₅
            rw [hpeq, hp5_eval]
            exact Algebra.subset_adjoin (Set.mem_insert _ _)
        · refine Algebra.adjoin_le ?_
          rintro z (rfl | ⟨r, ⟨cp, hcp, rfl⟩, rfl⟩)
          · have hmem : evalVec6 (FreeAlgebra.ι K 0) (FreeAlgebra.ι K 1) p₅ ∈
                evalVec6 (FreeAlgebra.ι K 0) (FreeAlgebra.ι K 1) '' (Prod.snd '' { p | p ∈ pivs' }) :=
              ⟨p₅, ⟨(5, p₅), hp₅, rfl⟩, rfl⟩
            rw [hp5_eval] at hmem
            exact Algebra.subset_adjoin hmem
          · have hcp' : cp ∈ pivs'.filter (fun p => decide (p.1 < 3)) := by rwa [hquad_def]
            exact Algebra.subset_adjoin ⟨cp.2, ⟨cp, (List.mem_filter.mp hcp').1, rfl⟩, rfl⟩
      rw [hquad_def]
      by_cases hboth : inSpan 3 (quadPivs.map (fun p => proj3 p.2)) [0, 1, 0] = true ∧
          inSpan 3 (quadPivs.map (fun p => proj3 p.2)) [0, 0, 1] = true
      · obtain ⟨h1m, h2m⟩ := quadPivs_both_one_two_of_inSpan_bqc hrref'
          (by rw [hquad_def]; exact hboth.1) (by rw [hquad_def]; exact hboth.2)
        obtain ⟨⟨c1, p₁⟩, hp₁_mem, hc1⟩ := List.mem_map.mp h1m
        obtain ⟨⟨c2, p₂⟩, hp₂_mem, hc2⟩ := List.mem_map.mp h2m
        dsimp only at hc1 hc2; subst hc1; subst hc2
        set β := p₁.getD 4 0
        set α := p₂.getD 4 0
        have hp₁_eval : evalVec6 (FreeAlgebra.ι K 0) (FreeAlgebra.ι K 1) p₁ =
            FreeAlgebra.ι K 1 * (FreeAlgebra.ι K 0 + β • 1) := by
          obtain ⟨_, _, h1', hlt', hother'⟩ := hprop' 1 p₁ hp₁_mem
          dsimp only [evalVec6]
          rw [hlt' 0 (by decide), h1', hother' 2 p₂ hp₂_mem (by decide),
            hother' 3 p₃ hp₃ (by decide), hother' 5 p₅ hp₅ (by decide)]
          simp [mul_add]; rfl
        have hp₂_eval : evalVec6 (FreeAlgebra.ι K 0) (FreeAlgebra.ι K 1) p₂ =
            (FreeAlgebra.ι K 0 + α • 1) * FreeAlgebra.ι K 1 := by
          obtain ⟨_, _, h1', hlt', hother'⟩ := hprop' 2 p₂ hp₂_mem
          dsimp only [evalVec6]
          rw [hlt' 0 (by decide), hlt' 1 (by decide), h1',
            hother' 3 p₃ hp₃ (by decide), hother' 5 p₅ hp₅ (by decide)]
          simp [add_mul]; rfl
        by_cases hzero : ∃ p₀, (0, p₀) ∈ pivs'
        · obtain ⟨p₀, hp₀_mem⟩ := hzero
          let γ : K := p₀.getD 4 0
          have hp₀_eval : evalVec6 (FreeAlgebra.ι K 0) (FreeAlgebra.ι K 1) p₀ =
              FreeAlgebra.ι K 1 * FreeAlgebra.ι K 1 + γ • FreeAlgebra.ι K 1 := by
            obtain ⟨_, _, h1', _, hother'⟩ := hprop' 0 p₀ hp₀_mem
            dsimp only [evalVec6]
            rw [h1', hother' 1 p₁ hp₁_mem (by decide), hother' 2 p₂ hp₂_mem (by decide),
              hother' 3 p₃ hp₃ (by decide), hother' 5 p₅ hp₅ (by decide)]
            simp [γ]
          have hR'_four : R' = Algebra.adjoin K
              ({ FreeAlgebra.ι K 0,
                 (FreeAlgebra.ι K 0 + α • 1) * FreeAlgebra.ι K 1,
                 FreeAlgebra.ι K 1 * (FreeAlgebra.ι K 0 + β • 1),
                 FreeAlgebra.ι K 1 * FreeAlgebra.ι K 1 + γ • FreeAlgebra.ι K 1 } :
                Set (FreeAlgebra K (Fin 2))) := by
            rw [hR'_quad]
            apply le_antisymm
            · refine Algebra.adjoin_le ?_
              rintro z (rfl | ⟨r, ⟨⟨col, p⟩, hcp, rfl⟩, rfl⟩)
              · exact Algebra.subset_adjoin (by simp)
              · have hcp' : (col, p) ∈ pivs'.filter (fun p => decide (p.1 < 3)) := by rwa [hquad_def]
                have hcp_piv := (List.mem_filter.mp hcp').1
                have hcol_lt3 : col < 3 := decide_eq_true_eq.mp (List.mem_filter.mp hcp').2
                have hcol012 : col = 0 ∨ col = 1 ∨ col = 2 := by omega
                rcases hcol012 with rfl | rfl | rfl
                · rw [rref_unique_col_bqc hpw' hcp_piv hp₀_mem, hp₀_eval]
                  exact Algebra.subset_adjoin (by simp)
                · rw [rref_unique_col_bqc hpw' hcp_piv hp₁_mem, hp₁_eval]
                  exact Algebra.subset_adjoin (by simp)
                · rw [rref_unique_col_bqc hpw' hcp_piv hp₂_mem, hp₂_eval]
                  exact Algebra.subset_adjoin (by simp)
            · refine Algebra.adjoin_le ?_
              rintro z (rfl | rfl | rfl | rfl)
              · exact Algebra.subset_adjoin (Set.mem_insert _ _)
              · rw [← hp₂_eval]
                exact Algebra.subset_adjoin (Set.mem_insert_of_mem _
                  ⟨p₂, ⟨(2, p₂), hquad_def ▸ List.mem_filter.mpr ⟨hp₂_mem, by simp⟩, rfl⟩, rfl⟩)
              · rw [← hp₁_eval]
                exact Algebra.subset_adjoin (Set.mem_insert_of_mem _
                  ⟨p₁, ⟨(1, p₁), hquad_def ▸ List.mem_filter.mpr ⟨hp₁_mem, by simp⟩, rfl⟩, rfl⟩)
              · rw [← hp₀_eval]
                exact Algebra.subset_adjoin (Set.mem_insert_of_mem _
                  ⟨p₀, ⟨(0, p₀), hquad_def ▸ List.mem_filter.mpr ⟨hp₀_mem, by simp⟩, rfl⟩, rfl⟩)
          have hhasZero : 1 ≤ (pivs'.filter (fun p => decide (p.1 = 0))).length := by
            exact List.length_pos_of_mem (List.mem_filter.mpr ⟨hp₀_mem, by simp⟩)
          have hdec_false : (!(inSpan 3 (quadPivs.map (fun p => proj3 p.2)) [0, 1, 0] &&
                inSpan 3 (quadPivs.map (fun p => proj3 p.2)) [0, 0, 1] &&
                decide (1 ≤ (pivs'.filter (fun p => decide (p.1 = 0))).length))) = false := by
            simp [hboth.1, hboth.2, hhasZero]
          rw [hdec_false]
          obtain ⟨hnfree', hnfp', hhil'⟩ := exceptional_four_gen_props α β γ
          rw [← hR'_four] at hnfree' hnfp' hhil'
          rw [hfree_iff] at hnfree'
          rw [hfp_iff] at hnfp'
          rw [hhil_eq] at hhil'
          exact ⟨⟨fun h => by simp at h, fun h => absurd h hnfp'⟩,
            Or.inr (Or.inr ⟨hnfree', hnfp', by simpa [mul_assoc] using hhil'⟩)⟩
        · have hR'_three : R' = Algebra.adjoin K
              ({ FreeAlgebra.ι K 0,
                 (FreeAlgebra.ι K 0 + α • 1) * FreeAlgebra.ι K 1,
                 FreeAlgebra.ι K 1 * (FreeAlgebra.ι K 0 + β • 1) } :
                Set (FreeAlgebra K (Fin 2))) := by
            rw [hR'_quad]
            apply le_antisymm
            · refine Algebra.adjoin_le ?_
              rintro z (rfl | ⟨r, ⟨⟨col, p⟩, hcp, rfl⟩, rfl⟩)
              · exact Algebra.subset_adjoin (by simp)
              · have hcp' : (col, p) ∈ pivs'.filter (fun p => decide (p.1 < 3)) := by rwa [hquad_def]
                have hcp_piv := (List.mem_filter.mp hcp').1
                have hcol_lt3 : col < 3 := decide_eq_true_eq.mp (List.mem_filter.mp hcp').2
                have hcol12 : col = 1 ∨ col = 2 := by
                  rcases (by omega : col = 0 ∨ col = 1 ∨ col = 2) with rfl | h12
                  · exact absurd ⟨p, hcp_piv⟩ hzero
                  · exact h12
                rcases hcol12 with rfl | rfl
                · rw [rref_unique_col_bqc hpw' hcp_piv hp₁_mem, hp₁_eval]
                  exact Algebra.subset_adjoin (by simp)
                · rw [rref_unique_col_bqc hpw' hcp_piv hp₂_mem, hp₂_eval]
                  exact Algebra.subset_adjoin (by simp)
            · refine Algebra.adjoin_le ?_
              rintro z (rfl | rfl | rfl)
              · exact Algebra.subset_adjoin (Set.mem_insert _ _)
              · rw [← hp₂_eval]
                exact Algebra.subset_adjoin (Set.mem_insert_of_mem _
                  ⟨p₂, ⟨(2, p₂), hquad_def ▸ List.mem_filter.mpr ⟨hp₂_mem, by simp⟩, rfl⟩, rfl⟩)
              · rw [← hp₁_eval]
                exact Algebra.subset_adjoin (Set.mem_insert_of_mem _
                  ⟨p₁, ⟨(1, p₁), hquad_def ▸ List.mem_filter.mpr ⟨hp₁_mem, by simp⟩, rfl⟩, rfl⟩)
          have hfilter_empty : pivs'.filter (fun p => decide (p.1 = 0)) = [] := by
            rw [List.filter_eq_nil_iff]
            intro p hp h0
            exact hzero ⟨p.2, (decide_eq_true_eq.mp h0) ▸ hp⟩
          have hdec_true : (!(inSpan 3 (quadPivs.map (fun p => proj3 p.2)) [0, 1, 0] &&
                inSpan 3 (quadPivs.map (fun p => proj3 p.2)) [0, 0, 1] &&
                decide (1 ≤ (pivs'.filter (fun p => decide (p.1 = 0))).length))) = true := by
            simp [hfilter_empty]
          rw [hdec_true]
          obtain ⟨hnfree', hrel', hfp', hhil'⟩ := exceptional_three_gen_props α β
          rw [← hR'_three] at hnfree' hrel' hfp' hhil'
          rw [hfree_iff] at hnfree'
          rw [hfp_iff] at hfp'
          rw [hhil_eq] at hhil'
          have hrel := one_relation_of_algEquiv eR.symm hrel'
          exact ⟨⟨fun _ => hfp', fun _ => rfl⟩, Or.inr (Or.inl ⟨hnfree', hrel, hfp', hhil'⟩)⟩
      · have htrue : (!(inSpan 3 (quadPivs.map (fun p => proj3 p.2)) [0, 1, 0] &&
              inSpan 3 (quadPivs.map (fun p => proj3 p.2)) [0, 0, 1] &&
              decide (1 ≤ (pivs'.filter (fun p => decide (p.1 = 0))).length))) = true := by
          cases hyx : inSpan 3 (quadPivs.map (fun p => proj3 p.2)) [0, 1, 0] <;>
          cases hxy : inSpan 3 (quadPivs.map (fun p => proj3 p.2)) [0, 0, 1]
          · rfl
          · rfl
          · rfl
          · exact absurd ⟨hyx, hxy⟩ hboth
        rw [htrue]
        have hnot12 := quadPivs_not_both_one_two_bqc hrref' (by rw [hquad_def]; exact hboth)
        let g : Fin (1 + quadPivs.length) → FreeAlgebra K (Fin 2) := fun i =>
          if h : i.1 = 0 then FreeAlgebra.ι K 0
          else evalVec6 (FreeAlgebra.ι K 0) (FreeAlgebra.ι K 1) (quadPivs[i.1 - 1]'(by omega)).2
        have hg_adjoin : Algebra.adjoin K (Set.range g) = R' := by
          rw [hR'_quad]
          refine congrArg (Algebra.adjoin K) ?_
          ext z
          simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_image, Set.mem_ofPred_eq, g]
          constructor
          · rintro ⟨i, rfl⟩
            by_cases hi0 : i.1 = 0
            · left; simp [hi0]
            · right
              have hlt : i.1 - 1 < quadPivs.length := by omega
              simp only [hi0, ↓reduceDIte]
              exact ⟨quadPivs[i.1 - 1].2, ⟨quadPivs[i.1 - 1], List.getElem_mem hlt, rfl⟩, rfl⟩
          · rintro (rfl | ⟨r, ⟨cp, hmem, rfl⟩, rfl⟩)
            · exact ⟨⟨0, by omega⟩, by simp⟩
            · obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hmem
              refine ⟨⟨i + 1, by omega⟩, ?_⟩
              simp [heq]
        have hg_nz_lead : ∀ i : Fin (1 + quadPivs.length), g i ≠ 0 ∧
            leadWord (g i) =
              if h0 : i.1 = 0 then [0]
              else basisWords6[(quadPivs[i.1 - 1]'(by omega)).1]'(by
                have hmem0 : quadPivs[i.1 - 1]'(by omega) ∈ quadPivs := List.getElem_mem _
                have hmem : quadPivs[i.1 - 1]'(by omega) ∈ pivs'.filter (fun p => decide (p.1 < 3)) := by
                  rwa [hquad_def]
                have h3 : (quadPivs[i.1 - 1]'(by omega)).1 < 3 :=
                  decide_eq_true_eq.mp (List.mem_filter.mp hmem).2
                simpa [basisWords6] using Nat.lt_trans h3 (by decide)) := by
          intro i
          by_cases hi0 : i.1 = 0
          · simp only [g, hi0, ↓reduceDIte]
            refine ⟨?_, ?_⟩
            · intro h0
              have hc : coeff ([0] : List (Fin 2)) (FreeAlgebra.ι K 0) = 1 := by simp [coeff_ι]
              rw [h0, coeff_zero] at hc
              exact one_ne_zero hc.symm
            · rw [← evalWord_singleton]
              exact leadWord_evalWord [0]
          · simp only [g, hi0, ↓reduceDIte]
            have hmem0 : quadPivs[i.1 - 1]'(by omega) ∈ quadPivs := List.getElem_mem _
            have hmem : quadPivs[i.1 - 1]'(by omega) ∈ pivs'.filter (fun p => decide (p.1 < 3)) := by
              rwa [hquad_def]
            have hmem_piv := (List.mem_filter.mp hmem).1
            obtain ⟨hlt6, _, h1', hlt', _⟩ :=
              hprop' (quadPivs[i.1 - 1]'(by omega)).1 (quadPivs[i.1 - 1]'(by omega)).2 hmem_piv
            exact evalVec6_ne_zero_and_leadWord hlt6 (by rw [h1']; exact one_ne_zero) hlt'
        have hlead_inj : Function.Injective (fun i => leadWord (g i)) := by
          intro i j hij
          dsimp only at hij
          rw [(hg_nz_lead i).2, (hg_nz_lead j).2] at hij
          by_cases hi0 : i.1 = 0 <;> by_cases hj0 : j.1 = 0
          · exact Fin.ext (hi0.trans hj0.symm)
          · simp only [hi0, ↓reduceDIte, hj0] at hij
            have hmem0 : quadPivs[j.1 - 1]'(by omega) ∈ quadPivs := List.getElem_mem _
            have hmem : quadPivs[j.1 - 1]'(by omega) ∈ pivs'.filter (fun p => decide (p.1 < 3)) := by
              rwa [hquad_def]
            have hj3 : (quadPivs[j.1 - 1]'(by omega)).1 < 3 :=
              decide_eq_true_eq.mp (List.mem_filter.mp hmem).2
            exact absurd hij (basisWords6_ne_singleton0_bqc hj3)
          · simp only [hi0, ↓reduceDIte, hj0] at hij
            have hmem0 : quadPivs[i.1 - 1]'(by omega) ∈ quadPivs := List.getElem_mem _
            have hmem : quadPivs[i.1 - 1]'(by omega) ∈ pivs'.filter (fun p => decide (p.1 < 3)) := by
              rwa [hquad_def]
            have hi3 : (quadPivs[i.1 - 1]'(by omega)).1 < 3 :=
              decide_eq_true_eq.mp (List.mem_filter.mp hmem).2
            exact absurd hij.symm (basisWords6_ne_singleton0_bqc hi3)
          · simp only [hi0, ↓reduceDIte, hj0] at hij
            have hmemi0 : quadPivs[i.1 - 1]'(by omega) ∈ quadPivs := List.getElem_mem _
            have hmemi : quadPivs[i.1 - 1]'(by omega) ∈ pivs'.filter (fun p => decide (p.1 < 3)) := by
              rwa [hquad_def]
            have hmemj0 : quadPivs[j.1 - 1]'(by omega) ∈ quadPivs := List.getElem_mem _
            have hmemj : quadPivs[j.1 - 1]'(by omega) ∈ pivs'.filter (fun p => decide (p.1 < 3)) := by
              rwa [hquad_def]
            have hi3 : (quadPivs[i.1 - 1]'(by omega)).1 < 3 :=
              decide_eq_true_eq.mp (List.mem_filter.mp hmemi).2
            have hj3 : (quadPivs[j.1 - 1]'(by omega)).1 < 3 :=
              decide_eq_true_eq.mp (List.mem_filter.mp hmemj).2
            have hcol_eq : (quadPivs[i.1 - 1]'(by omega)).1 = (quadPivs[j.1 - 1]'(by omega)).1 :=
              basisWords6_getElem_inj_bqc (Nat.lt_trans hi3 (by decide)) (Nat.lt_trans hj3 (by decide)) hij
            have hpw_q : (quadPivs.map Prod.fst).Pairwise (· < ·) := by
              rw [← hquad_def]; exact hpw'.sublist (List.filter_sublist.map Prod.fst)
            have hfin := List.nodup_iff_injective_getElem.mp hpw_q.nodup
            have hidx := hfin (a₁ := ⟨i.1 - 1, by simp; omega⟩) (a₂ := ⟨j.1 - 1, by simp; omega⟩)
              (by simpa using hcol_eq)
            exact Fin.ext (by have := Fin.mk.inj hidx; omega)
        have hcode : IsPrefixCode (fun i => leadWord (g i)) ∨ IsSuffixCode (fun i => leadWord (g i)) := by
          have hno : 2 ∉ pivs'.map Prod.fst ∨ 1 ∉ pivs'.map Prod.fst := (not_and_or.mp hnot12).symm
          rcases hno with hno2 | hno1
          · left
            refine isPrefixCode_of_words_in_0_1 _ hlead_inj fun i => ?_
            rw [(hg_nz_lead i).2]
            by_cases hi0 : i.1 = 0
            · left; simp [hi0]
            · simp only [hi0, ↓reduceDIte]
              have hmem0 : quadPivs[i.1 - 1]'(by omega) ∈ quadPivs := List.getElem_mem _
              have hmem : quadPivs[i.1 - 1]'(by omega) ∈ pivs'.filter (fun p => decide (p.1 < 3)) := by
                rwa [hquad_def]
              have hmem_piv := (List.mem_filter.mp hmem).1
              have hi3 : (quadPivs[i.1 - 1]'(by omega)).1 < 3 :=
                decide_eq_true_eq.mp (List.mem_filter.mp hmem).2
              have hne2 : (quadPivs[i.1 - 1]'(by omega)).1 ≠ 2 := fun h =>
                hno2 (List.mem_map.mpr ⟨_, hmem_piv, h⟩)
              rcases basisWords6_mem_01_bqc hi3 hne2 with h | h
              · right; left; exact h
              · right; right; exact h
          · right
            refine isSuffixCode_of_words_in_0_2 _ hlead_inj fun i => ?_
            rw [(hg_nz_lead i).2]
            by_cases hi0 : i.1 = 0
            · left; simp [hi0]
            · simp only [hi0, ↓reduceDIte]
              have hmem0 : quadPivs[i.1 - 1]'(by omega) ∈ quadPivs := List.getElem_mem _
              have hmem : quadPivs[i.1 - 1]'(by omega) ∈ pivs'.filter (fun p => decide (p.1 < 3)) := by
                rwa [hquad_def]
              have hmem_piv := (List.mem_filter.mp hmem).1
              have hi3 : (quadPivs[i.1 - 1]'(by omega)).1 < 3 :=
                decide_eq_true_eq.mp (List.mem_filter.mp hmem).2
              have hne1 : (quadPivs[i.1 - 1]'(by omega)).1 ≠ 1 := fun h =>
                hno1 (List.mem_map.mpr ⟨_, hmem_piv, h⟩)
              rcases basisWords6_mem_02_bqc hi3 hne1 with h | h
              · right; left; exact h
              · right; right; exact h
        have hg_deg : ∀ i : Fin (1 + quadPivs.length), polyDeg (g i) = if i.1 < 1 then 1 else 2 := by
          intro i
          by_cases hi0 : i.1 = 0
          · rw [ite_eq_left (by omega)]
            dsimp only [g]
            rw [dite_eq_left hi0, polyDeg_ι]
          · rw [ite_eq_right (by omega), ← length_leadWord_eq_polyDeg (hg_nz_lead i).1, (hg_nz_lead i).2]
            simp only [hi0, ↓reduceDIte]
            have hmem0 : quadPivs[i.1 - 1]'(by omega) ∈ quadPivs := List.getElem_mem _
            have hmem : quadPivs[i.1 - 1]'(by omega) ∈ pivs'.filter (fun p => decide (p.1 < 3)) := by
              rwa [hquad_def]
            have hi3 : (quadPivs[i.1 - 1]'(by omega)).1 < 3 :=
              decide_eq_true_eq.mp (List.mem_filter.mp hmem).2
            exact basisWords6_mem_degTwo_iff_bqc (Nat.lt_trans hi3 (by decide))
        have hfree' : IsFreeFinAlgSubalgebra R' := by
          rw [← hg_adjoin, ← isFreeAlgSubalgebra_iff_exists_fin_basis _ (Set.finite_range g)]
          exact isFreeAlgSubalgebra_of_adjoin_leadWord_code (Algebra.adjoin K (Set.range g)) g rfl
            (fun i => (hg_nz_lead i).1) hcode
        let basis' := BinaryQuadraticFreeBasis.ofCode g (fun i => (hg_nz_lead i).1) hg_deg hcode hg_adjoin
        rw [hfree_iff] at hfree'
        have hfp := isFinitelyPresentedAlg_of_isFreeFinAlgSubalgebra R hfree'
        exact ⟨⟨fun _ => hfp, fun _ => rfl⟩, Or.inl ⟨hfree', hfp, 1, quadPivs.length, ⟨transport basis'⟩⟩⟩
  · rw [ite_eq_right h1]
    have h02 : linPivs.length = 0 ∨ linPivs.length ≥ 2 := by omega
    rcases h02 with h0 | h2
    · have hall_lt4 : ∀ col p, (col, p) ∈ pivs → col < 4 := by
        intro col p hp
        by_contra hge
        have hmem : (col, p) ∈ linPivs :=
          hlinPivs_def ▸ List.mem_filter.mpr ⟨hp, decide_eq_true (Nat.le_of_not_lt hge)⟩
        have hnil := List.length_eq_zero_iff.mp h0
        rw [hnil] at hmem
        cases hmem
      let g : Fin (0 + pivs.length) → FreeAlgebra K (Fin 2) :=
        fun i => evalVec6 (FreeAlgebra.ι K 0) (FreeAlgebra.ι K 1) pivs[i.1].2
      have hg_adjoin : Algebra.adjoin K (Set.range g) = R := by
        rw [hR_eq]
        refine congrArg (Algebra.adjoin K) ?_
        ext z
        simp only [Set.mem_range, Set.mem_image, Set.mem_ofPred_eq, g]
        constructor
        · rintro ⟨i, rfl⟩
          exact ⟨pivs[i.1].2, ⟨pivs[i.1], List.getElem_mem (by omega), rfl⟩, rfl⟩
        · rintro ⟨r, ⟨cp, hmem, rfl⟩, rfl⟩
          obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hmem
          exact ⟨⟨i, by omega⟩, congrArg (evalVec6 _ _ ∘ Prod.snd) heq⟩
      have hg_nz_lead : ∀ i : Fin (0 + pivs.length), g i ≠ 0 ∧
          leadWord (g i) = basisWords6[pivs[i.1].1]'(by
            have hlt := (hprop pivs[i.1].1 pivs[i.1].2 (List.getElem_mem (by omega))).1
            simpa [basisWords6] using hlt) := by
        intro i
        obtain ⟨hlt, _, h1', h0', _⟩ := hprop pivs[i.1].1 pivs[i.1].2 (List.getElem_mem (by omega))
        exact evalVec6_ne_zero_and_leadWord hlt (by rw [h1']; exact one_ne_zero) h0'
      have hlead_inj : Function.Injective (fun i : Fin (0 + pivs.length) => leadWord (g i)) := by
        intro i j hij
        dsimp only at hij
        rw [(hg_nz_lead i).2, (hg_nz_lead j).2] at hij
        have hcol_eq : pivs[i.1].1 = pivs[j.1].1 :=
          basisWords6_getElem_inj_bqc
            (hprop pivs[i.1].1 pivs[i.1].2 (List.getElem_mem (by omega))).1
            (hprop pivs[j.1].1 pivs[j.1].2 (List.getElem_mem (by omega))).1 hij
        have hnodup : (pivs.map Prod.fst).Nodup := hpw.nodup
        have hfin := List.nodup_iff_injective_getElem.mp hnodup
        have hidx := hfin (a₁ := ⟨i.1, by have := i.isLt; simp; omega⟩)
          (a₂ := ⟨j.1, by have := j.isLt; simp; omega⟩) (by simpa using hcol_eq)
        exact Fin.ext (Fin.mk.inj hidx)
      have hlen2 : ∀ i : Fin (0 + pivs.length), (leadWord (g i)).length = 2 := by
        intro i
        rw [(hg_nz_lead i).2]
        exact basisWords6_mem_degTwo_iff_bqc (hall_lt4 _ _ (List.getElem_mem (by omega)))
      have hcode : IsPrefixCode (fun i => leadWord (g i)) ∨ IsSuffixCode (fun i => leadWord (g i)) :=
        Or.inl (isPrefixCode_of_len_two _ hlead_inj hlen2)
      have hg_deg : ∀ i : Fin (0 + pivs.length), polyDeg (g i) = if i.1 < 0 then 1 else 2 := by
        intro i
        rw [ite_eq_right (Nat.not_lt_zero i.1), ← length_leadWord_eq_polyDeg (hg_nz_lead i).1, hlen2 i]
      have hfree : IsFreeFinAlgSubalgebra R := by
        rw [← hg_adjoin, ← isFreeAlgSubalgebra_iff_exists_fin_basis _ (Set.finite_range g)]
        exact isFreeAlgSubalgebra_of_adjoin_leadWord_code (Algebra.adjoin K (Set.range g)) g rfl
          (fun i => (hg_nz_lead i).1) hcode
      let basis := BinaryQuadraticFreeBasis.ofCode g (fun i => (hg_nz_lead i).1) hg_deg hcode hg_adjoin
      have hfp := isFinitelyPresentedAlg_of_isFreeFinAlgSubalgebra R hfree
      exact ⟨⟨fun _ => hfp, fun _ => rfl⟩, Or.inl ⟨hfree, hfp, 0, pivs.length, ⟨basis⟩⟩⟩
    · have hR_top : R = ⊤ := by
        rw [hR_eq]
        exact rref_lin_two_adjoin_top_bqc ⟨hpw, hprop⟩ (by rwa [hlinPivs_def])
      obtain ⟨hfree, hbasis⟩ := free_top_binaryQuadraticBasis R hR_top
      have hfp := isFinitelyPresentedAlg_of_isFreeFinAlgSubalgebra R hfree
      exact ⟨⟨fun _ => hfp, fun _ => rfl⟩, Or.inl ⟨hfree, hfp, 2, 0, hbasis⟩⟩

section DeciderComputability

variable {K : Type*} [Field K] [DecidableEq K] [Primcodable K] [EffectiveField K]

omit [DecidableEq K] [EffectiveField K] in
private lemma computable_coordIf_bqc (w : List (Fin 2)) :
    Computable (fun t : List (Fin 2) × K => if t.1 = w then t.2 else (0 : K)) := by
  have heq := Primrec.eq.decide.to_comp.comp
    (Computable.fst : Computable (fun t : List (Fin 2) × K => t.1)) (Computable.const w)
  exact (Computable.cond heq Computable.snd (Computable.const (0 : K))).of_eq fun t => by
    by_cases h : t.1 = w <;> simp [h]

omit [DecidableEq K] [EffectiveField K] in
private lemma computable_termToVec6_bqc :
    Computable (termToVec6 (K := K)) := by
  have h0 := computable_coordIf_bqc (K := K) [1, 1]
  have h1 := computable_coordIf_bqc (K := K) [1, 0]
  have h2 := computable_coordIf_bqc (K := K) [0, 1]
  have h3 := computable_coordIf_bqc (K := K) [0, 0]
  have h4 := computable_coordIf_bqc (K := K) [1]
  have h5 := computable_coordIf_bqc (K := K) [0]
  exact (Computable.list_cons.comp h0
    (Computable.list_cons.comp h1
      (Computable.list_cons.comp h2
        (Computable.list_cons.comp h3
          (Computable.list_cons.comp h4
            (Computable.list_cons.comp h5 (Computable.const ([] : List K)))))))).of_eq fun _ => rfl

private lemma computable_addVec_bqc : Computable₂ (addVec (K := K)) := by
  have hadd := (EffectiveField.computable_add (K := K)).comp
    (Computable.fst.comp (Computable.snd : Computable (fun q : (List K × List K) × K × K => q.2)))
    (Computable.snd.comp (Computable.snd : Computable (fun q : (List K × List K) × K × K => q.2)))
  exact (computable_list_zipWith _
    (Computable.fst : Computable (fun p : List K × List K => p.1))
    Computable.snd hadd).to₂.of_eq fun _ => rfl

private lemma computable_rawPolyToVec_bqc : Computable (rawPolyToVec (K := K)) := by
  have hstep := computable_addVec_bqc.comp
    (Computable.fst.comp (Computable.snd : Computable (fun q : RawPoly (Fin 2) K × List K × (List (Fin 2) × K) => q.2)))
    (computable_termToVec6_bqc.comp (Computable.snd.comp (Computable.snd : Computable (fun q : RawPoly (Fin 2) K × List K × (List (Fin 2) × K) => q.2))))
  exact (computable_list_foldl _ (Computable.id : Computable (fun p : RawPoly (Fin 2) K => p))
    (Computable.const ([0, 0, 0, 0, 0, 0] : List K)) hstep).of_eq fun _ => rfl

private lemma computable_transformRow4_bqc :
    Computable (fun u : K × List K =>
      let c₀ := u.1
      let r := u.2
      let r0 := r.getD 0 0
      let r1 := r.getD 1 0
      let r2 := r.getD 2 0
      let r3 := r.getD 3 0
      let r4 := r.getD 4 0
      let r5 := r.getD 5 0
      [ c₀ * c₀ * r0 - c₀ * r1 - c₀ * r2 + r3,
        r2 - c₀ * r0,
        r1 - c₀ * r0,
        r0,
        r5 - c₀ * r4,
        r4 ]) := by
  have hc0 : Computable (fun u : K × List K => u.1) := Computable.fst
  have hr : Computable (fun u : K × List K => u.2) := Computable.snd
  have hr0 := computable_list_getD hr (Computable.const 0) (Computable.const (0 : K))
  have hr1 := computable_list_getD hr (Computable.const 1) (Computable.const (0 : K))
  have hr2 := computable_list_getD hr (Computable.const 2) (Computable.const (0 : K))
  have hr3 := computable_list_getD hr (Computable.const 3) (Computable.const (0 : K))
  have hr4 := computable_list_getD hr (Computable.const 4) (Computable.const (0 : K))
  have hr5 := computable_list_getD hr (Computable.const 5) (Computable.const (0 : K))
  have hadd := EffectiveField.computable_add (K := K)
  have hsub := EffectiveField.computable_sub K
  have hmul := EffectiveField.computable_mul (K := K)
  have he0 := hadd.comp (hsub.comp (hsub.comp (hmul.comp (hmul.comp hc0 hc0) hr0) (hmul.comp hc0 hr1)) (hmul.comp hc0 hr2)) hr3
  have he1 := hsub.comp hr2 (hmul.comp hc0 hr0)
  have he2 := hsub.comp hr1 (hmul.comp hc0 hr0)
  have he4 := hsub.comp hr5 (hmul.comp hc0 hr4)
  exact (Computable.list_cons.comp he0
    (Computable.list_cons.comp he1
      (Computable.list_cons.comp he2
        (Computable.list_cons.comp hr0
          (Computable.list_cons.comp he4
            (Computable.list_cons.comp hr4 (Computable.const ([] : List K)))))))).of_eq
    fun _ => rfl

private lemma computable_transformRow_bqc :
    Computable (fun u : (ℕ × K) × List K => transformRow (K := K) u.1.1 u.1.2 u.2) := by
  have hcol : Computable (fun u : (ℕ × K) × List K => u.1.1) := Computable.fst.comp Computable.fst
  have hc0 : Computable (fun u : (ℕ × K) × List K => u.1.2) := Computable.snd.comp Computable.fst
  have hr : Computable (fun u : (ℕ × K) × List K => u.2) := Computable.snd
  have hcond := Primrec.eq.decide.to_comp.comp hcol (Computable.const 4)
  have h4 := computable_transformRow4_bqc.comp (Computable.pair hc0 hr)
  -- Use direct normRow computability via computable_list_range and computable_list_getD
  have hnorm' : Computable (fun u : (ℕ × K) × List K => normRow 6 u.2) :=
    (computable_list_map (fun p : ((ℕ × K) × List K) × ℕ => p.1.2.getD p.2 (0 : K))
      (computable_list_range.comp (Computable.const 6))
      (computable_list_getD (Computable.snd.comp Computable.fst) Computable.snd (Computable.const (0 : K)))).of_eq
      fun _ => rfl
  refine (Computable.cond hcond h4 hnorm').of_eq fun u => ?_
  dsimp only [transformRow]
  by_cases h : u.1.1 = 4 <;> simp [h]

omit [DecidableEq K] [EffectiveField K] in
private lemma computable_proj3_bqc : Computable (proj3 (K := K)) := by
  have h0 := computable_list_getD (Computable.id : Computable (fun r : List K => r))
    (Computable.const 0) (Computable.const (0 : K))
  have h1 := computable_list_getD (Computable.id : Computable (fun r : List K => r))
    (Computable.const 1) (Computable.const (0 : K))
  have h2 := computable_list_getD (Computable.id : Computable (fun r : List K => r))
    (Computable.const 2) (Computable.const (0 : K))
  exact (Computable.list_cons.comp h0
    (Computable.list_cons.comp h1
      (Computable.list_cons.comp h2 (Computable.const ([] : List K))))).of_eq
    fun _ => rfl

private lemma computable_fpDegTwoDeciderSub :
    Computable₂ (fpDegTwoDeciderSub (K := K)) := by
  have hrows : Computable (fun x : List (List K) × List (ℕ × List K) => x.1) := Computable.fst
  have hlin : Computable (fun x : List (List K) × List (ℕ × List K) => x.2) := Computable.snd
  have hcp := computable_list_getD hlin (Computable.const 0) (Computable.const ((5, []) : ℕ × List K))
  have hcol := Computable.fst.comp hcp
  have hc0 := computable_list_getD (Computable.snd.comp hcp) (Computable.const 5) (Computable.const (0 : K))
  have hcol_c0 := Computable.pair hcol hc0
  have hmap_rows := computable_list_map _ hrows
    (computable_transformRow_bqc.comp (Computable.pair (hcol_c0.comp Computable.fst) Computable.snd))
  have hrows' := Computable.list_concat.comp hmap_rows
    (Computable.const ([0, 0, 0, 1, 0, 0] : List K))
  have hpivs' := gaussReduceWithPivots_computable.comp (Computable.const 6) hrows'
  have hlin_pred := Primrec.nat_le.decide.to_comp.comp (Computable.const 4)
    (Computable.fst.comp (Computable.snd : Computable (fun q : (List (List K) × List (ℕ × List K)) × (ℕ × List K) => q.2)))
  have hlinPivs' := computable_list_filter _ hpivs' hlin_pred
  have hcond_2 := Primrec.nat_le.decide.to_comp.comp (Computable.const 2)
    (Computable.list_length.comp hlinPivs')
  have hquad_pred := Primrec.nat_lt.decide.to_comp.comp
    (Computable.fst.comp (Computable.snd : Computable (fun q : (List (List K) × List (ℕ × List K)) × (ℕ × List K) => q.2)))
    (Computable.const 3)
  have hquadPivs := computable_list_filter _ hpivs' hquad_pred
  have hwRows := computable_list_map _ hquadPivs
    (computable_proj3_bqc.comp (Computable.snd.comp (Computable.snd : Computable (fun q : (List (List K) × List (ℕ × List K)) × (ℕ × List K) => q.2))))
  have hyx := inSpan_computable.comp
    (Computable.pair (Computable.const 3) (Computable.pair hwRows (Computable.const ([0, 1, 0] : List K))))
  have hxy := inSpan_computable.comp
    (Computable.pair (Computable.const 3) (Computable.pair hwRows (Computable.const ([0, 0, 1] : List K))))
  have hzero_pred := Primrec.eq.decide.to_comp.comp
    (Computable.fst.comp (Computable.snd : Computable (fun q : (List (List K) × List (ℕ × List K)) × (ℕ × List K) => q.2)))
    (Computable.const 0)
  have hzeroPivs := computable_list_filter _ hpivs' hzero_pred
  have hhasZero := Primrec.nat_le.decide.to_comp.comp (Computable.const 1)
    (Computable.list_length.comp hzeroPivs)
  have hand1 := Computable.cond hyx hxy (Computable.const false)
  have hand2 := Computable.cond hand1 hhasZero (Computable.const false)
  have hnot := Computable.cond hand2 (Computable.const false) (Computable.const true)
  refine (Computable.cond hcond_2 (Computable.const true) hnot).of_eq fun x => ?_
  dsimp only [fpDegTwoDeciderSub]
  by_cases h2 : 2 ≤ (List.filter (fun p => decide (4 ≤ p.1))
      (gaussReduceWithPivots 6 (List.map (transformRow (x.2.getD 0 (5, [])).1
        ((x.2.getD 0 (5, [])).2.getD 5 0)) x.1 ++ [[0, 0, 0, 1, 0, 0]]))).length
  · rw [ite_eq_left h2]
    simp only [decide_eq_true h2, Bool.cond_true]
  · rw [ite_eq_right h2]
    simp only [decide_eq_false h2, Bool.cond_false]
    cases inSpan 3 ((List.filter (fun p => decide (p.1 < 3))
      (gaussReduceWithPivots 6 (List.map (transformRow (x.2.getD 0 (5, [])).1
        ((x.2.getD 0 (5, [])).2.getD 5 0)) x.1 ++ [[0, 0, 0, 1, 0, 0]]))).map (fun p => proj3 p.2)) [0, 1, 0] <;>
    cases inSpan 3 ((List.filter (fun p => decide (p.1 < 3))
      (gaussReduceWithPivots 6 (List.map (transformRow (x.2.getD 0 (5, [])).1
        ((x.2.getD 0 (5, [])).2.getD 5 0)) x.1 ++ [[0, 0, 0, 1, 0, 0]]))).map (fun p => proj3 p.2)) [0, 0, 1] <;>
    cases decide (1 ≤ (List.filter (fun p => decide (p.1 = 0))
      (gaussReduceWithPivots 6 (List.map (transformRow (x.2.getD 0 (5, [])).1
        ((x.2.getD 0 (5, [])).2.getD 5 0)) x.1 ++ [[0, 0, 0, 1, 0, 0]]))).length) <;>
    rfl

theorem computable_fpDegTwoDecider : Computable (fpDegTwoDecider (K := K)) := by
  have hrows := computable_list_map _ (Computable.id : Computable (fun Y : RawPolyList (Fin 2) K => Y))
    (computable_rawPolyToVec_bqc.comp Computable.snd)
  have hpivs := gaussReduceWithPivots_computable.comp (Computable.const 6) hrows
  have hpred := Primrec.nat_le.decide.to_comp.comp (Computable.const 4)
    (Computable.fst.comp (Computable.snd : Computable (fun q : RawPolyList (Fin 2) K × (ℕ × List K) => q.2)))
  have hlinPivs := computable_list_filter _ hpivs hpred
  have hcond := Primrec.eq.decide.to_comp.comp (Computable.list_length.comp hlinPivs) (Computable.const 1)
  have hsub := computable_fpDegTwoDeciderSub.comp hrows hlinPivs
  refine (Computable.cond hcond hsub (Computable.const true)).of_eq fun Y => ?_
  dsimp only [fpDegTwoDecider]
  by_cases h1 : (List.filter (fun p => decide (4 ≤ p.1))
      (gaussReduceWithPivots 6 (Y.map rawPolyToVec))).length = 1
  · simp [h1]
  · simp [h1]

end DeciderComputability

/-! ### Exported Theorems -/

/-- The binary quadratic trichotomy with the filtered free generating family
    and its degree counts in the free case. -/
theorem binary_quad_classification_with_free_basis
    {K : Type*} [Field K] (Y : RawPolyList (Fin 2) K)
    (hdeg : ∀ p ∈ Y, polyDeg (evalRawPoly p) ≤ 2) :
    let R := adjoinRawPolyList Y
    (IsFreeFinAlgSubalgebra R ∧ IsFinitelyPresentedAlg K R ∧
      ∃ p q : ℕ, Nonempty (BinaryQuadraticFreeBasis R p q)) ∨
    (¬ IsFreeFinAlgSubalgebra R ∧
      (∃ (f : FreeAlgebra K (Fin 3) →ₐ[K] R) (rel : FreeAlgebra K (Fin 3)),
        Function.Surjective f ∧ TwoSidedIdeal.ker f.toRingHom = TwoSidedIdeal.span {rel}) ∧
      IsFinitelyPresentedAlg K R ∧
      filteredHilbertSeries R * (1 - PowerSeries.X - 2 * PowerSeries.X ^ 2 + PowerSeries.X ^ 3) = 1) ∨
    (¬ IsFreeFinAlgSubalgebra R ∧ ¬ IsFinitelyPresentedAlg K R ∧
      filteredHilbertSeries R * (1 - 2 * PowerSeries.X) * (1 - 2 * PowerSeries.X ^ 2) =
        (1 - 2 * PowerSeries.X ^ 2) - PowerSeries.X * (1 - 2 * PowerSeries.X)) :=
  letI := Classical.decEq K
  (binary_quad_core Y hdeg).2

/-- The binary quadratic trichotomy and its filtered Hilbert-series formulas. -/
theorem binary_quad_classification
    {K : Type*} [Field K] (Y : RawPolyList (Fin 2) K)
    (hdeg : ∀ p ∈ Y, polyDeg (evalRawPoly p) ≤ 2) :
    let R := adjoinRawPolyList Y
    (IsFreeFinAlgSubalgebra R ∧ IsFinitelyPresentedAlg K R ∧
      ∃ p q : ℕ, filteredHilbertSeries R *
        (1 - (p : PowerSeries ℚ) * PowerSeries.X - (q : PowerSeries ℚ) * PowerSeries.X ^ 2) = 1) ∨
    (¬ IsFreeFinAlgSubalgebra R ∧
      (∃ (f : FreeAlgebra K (Fin 3) →ₐ[K] R) (rel : FreeAlgebra K (Fin 3)),
        Function.Surjective f ∧ TwoSidedIdeal.ker f.toRingHom = TwoSidedIdeal.span {rel}) ∧
      IsFinitelyPresentedAlg K R ∧
      filteredHilbertSeries R * (1 - PowerSeries.X - 2 * PowerSeries.X ^ 2 + PowerSeries.X ^ 3) = 1) ∨
    (¬ IsFreeFinAlgSubalgebra R ∧ ¬ IsFinitelyPresentedAlg K R ∧
      filteredHilbertSeries R * (1 - 2 * PowerSeries.X) * (1 - 2 * PowerSeries.X ^ 2) =
        (1 - 2 * PowerSeries.X ^ 2) - PowerSeries.X * (1 - 2 * PowerSeries.X)) := by
  rcases binary_quad_classification_with_free_basis Y hdeg with
    ⟨hfree, hfp, p, q, ⟨basis⟩⟩ | hexceptional
  · exact Or.inl ⟨hfree, hfp, p, q, basis.hilbert_series⟩
  · exact Or.inr hexceptional

theorem rational_filteredHilbert_deg_two_two_letter
    {K : Type*} [Field K] (Y : RawPolyList (Fin 2) K)
    (hdeg : ∀ p ∈ Y, polyDeg (evalRawPoly p) ≤ 2) :
    IsRationalSeries (filteredHilbertSeries (adjoinRawPolyList Y)) := by
  rcases binary_quad_classification Y hdeg with
    ⟨_, _, p, q, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, h⟩
  · exact isRationalSeries_free_degOne_degTwo p q h
  · exact isRationalSeries_three_gen h
  · exact isRationalSeries_four_gen (by simpa [mul_assoc] using h)

theorem computable_decider_fp_deg_two_two_letter
    (K : Type) [Field K] [DecidableEq K] [Primcodable K] [EffectiveField K] :
    ∃ dec : RawPolyList (Fin 2) K → Bool, Computable dec ∧
      ∀ Y, (∀ p ∈ Y, polyDeg (evalRawPoly p) ≤ 2) →
        (dec Y = true ↔ IsFinitelyPresentedAlg K (adjoinRawPolyList Y)) :=
  ⟨fpDegTwoDecider, computable_fpDegTwoDecider, fun Y hdeg => (binary_quad_core Y hdeg).1⟩

theorem decidable_fp_deg_two_two_letter
    (K : Type) [Field K] [DecidableEq K] [Primcodable K] [EffectiveField K] :
    ComputablePred (fun Y : BoundedDegInput K 2 =>
      IsFinitelyPresentedAlg K (adjoinRawPolyList Y.1)) := by
  have hval : Computable (fun Y : BoundedDegInput K 2 => Y.1) := by
    have h : Computable (fun Y : BoundedDegInput K 2 =>
        (Encodable.decode₂ (α := RawPolyList (Fin 2) K) (Encodable.encode Y)).getD []) :=
      Computable.option_getD (Primrec.decode₂.to_comp.comp Computable.encode) (Computable.const [])
    refine h.of_eq fun Y => ?_
    change (Encodable.decode₂ (α := RawPolyList (Fin 2) K) (Encodable.encode Y.1)).getD [] = Y.1
    simp [Encodable.decode₂_encode]
  have hcomp : Computable (fun Y : BoundedDegInput K 2 => fpDegTwoDecider Y.1) :=
    computable_fpDegTwoDecider.comp hval
  refine ComputablePred.of_eq (p := fun Y : BoundedDegInput K 2 => fpDegTwoDecider Y.1 = true)
    ?_ (fun Y => ?_)
  · exact ⟨fun Y => instDecidableEqBool (fpDegTwoDecider Y.1) true,
      hcomp.of_eq fun Y => by
        dsimp
        by_cases h : fpDegTwoDecider Y.1 = true
        · simp [h]
        · have h' := Bool.eq_false_iff.mpr h
          simp [h']⟩
  · have hdeg : ∀ p ∈ Y.1, polyDeg (evalRawPoly p) ≤ 2 := fun p hp =>
      polyDeg_evalRawPoly_le p 2 (Y.2 p hp)
    exact (binary_quad_core Y.1 hdeg).1

theorem monomial_four_gen_nonfp_rational (K : Type*) [Field K] :
    let x : FreeAlgebra K (Fin 2) := FreeAlgebra.ι K 0
    let y : FreeAlgebra K (Fin 2) := FreeAlgebra.ι K 1
    let R := Algebra.adjoin K ({x, x * y, y * x, y * y} : Set (FreeAlgebra K (Fin 2)))
    ¬ IsFreeFinAlgSubalgebra R ∧
    ¬ IsFinitelyPresentedAlg K R ∧
    IsRationalSeries (hilbertSeries R) ∧
    hilbertSeries R * ((1 - 2 * PowerSeries.X) * (1 - 2 * PowerSeries.X ^ 2)) =
      (1 - 2 * PowerSeries.X ^ 2) - PowerSeries.X * (1 - 2 * PowerSeries.X) := by
  intro x y R
  have hR_eq : R = Algebra.adjoin K
      ({x, (x + (0 : K) • 1) * y, y * (x + (0 : K) • 1), y * y + (0 : K) • y} :
        Set (FreeAlgebra K (Fin 2))) := by
    simp [R, x, y]
  obtain ⟨hnfree, hnfp, hfil⟩ := exceptional_four_gen_props (K := K) 0 0 0
  rw [← hR_eq] at hnfree hnfp hfil
  have hhom : ∀ g ∈ ({x, x * y, y * x, y * y} : Set (FreeAlgebra K (Fin 2))), IsHomogeneous g := by
    rintro g (rfl | rfl | rfl | rfl)
    · dsimp only [x]; rw [← evalWord_singleton]; exact isHomogeneous_evalWord [0]
    · dsimp only [x, y]; rw [← evalWord_singleton, ← evalWord_singleton, ← evalWord_append]; exact isHomogeneous_evalWord [0, 1]
    · dsimp only [x, y]; rw [← evalWord_singleton, ← evalWord_singleton, ← evalWord_append]; exact isHomogeneous_evalWord [1, 0]
    · dsimp only [y]; rw [← evalWord_singleton, ← evalWord_append]; exact isHomogeneous_evalWord [1, 1]
  have hser_eq : filteredHilbertSeries R = hilbertSeries R :=
    filteredHilbertSeries_eq_hilbertSeries_of_homog _ hhom
  rw [hser_eq] at hfil
  exact ⟨hnfree, hnfp, isRationalSeries_four_gen hfil, hfil⟩

end ClassificationAndDecider

end DecidingAbstractFreenessFull

