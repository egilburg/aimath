module

public import ReutenauerFactorization.FPS
public import ReutenauerFactorization.MinimalIdeal
public import ReutenauerFactorization.FlowerAutomaton
public import ReutenauerFactorization.PolyDivision
public import ReutenauerFactorization.GaussLemma
public import BoundedCodeFactors.Mass

@[expose] public section

/-!
# Reutenauer's Factorization Theorem for Finite Maximal Codes

This module proves Reutenauer's factorization theorem for any finite maximal code `C`
over a finite alphabet `A`:
there exist noncommutative polynomials `P, Q` over `ℤ` with constant term `1` such that
`char C - 1 = P * (alpha A - 1) * Q`.

We prove both the bundled `FPS A ℤ` version (`reutenauer_factorization_fps`) and the
unbundled `WordSeries A ℤ` version (`reutenauer_factorization`).
-/

set_option autoImplicit false

namespace ReutenauerFactorization

open BoundedCodeFactors BinaryNonfreeFactorization

theorem reutenauer_factorization_fps
    {A : Type*} [Fintype A] {C : Set (List A)} (hC : IsMaximalCode C) (hCfin : C.Finite) :
    ∃ P Q : FPS A ℤ, P.IsPoly ∧ Q.IsPoly ∧ P.coeff [] = 1 ∧ Q.coeff [] = 1 ∧
      FPS.char C - 1 = P * (FPS.alpha A - 1) * Q := by
  classical
  rcases isEmpty_or_nonempty A with hA_empty | hA_ne
  · have hC_empty : C = ∅ := by
      ext w
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hw
      have hne : w ≠ [] := hC.isCode.ne_nil hw
      cases w with
      | nil => exact hne rfl
      | cons a _ => exact hA_empty.false a
    have hchar0 : (FPS.char C : FPS A ℤ) = 0 := by
      ext w
      simp [hC_empty]
    have halpha0 : (FPS.alpha A : FPS A ℤ) = 0 := by
      ext w
      cases w with
      | nil => simp
      | cons a _ => exact False.elim (hA_empty.false a)
    refine ⟨1, 1, FPS.isPoly_one, FPS.isPoly_one, one_coeff_nil, one_coeff_nil, ?_⟩
    rw [hchar0, halpha0]
    simp
  · have : Nonempty A := hA_ne
    let Cfin := hCfin.toFinset
    let μ := flowerMat Cfin
    have hμ_nil : μ [] = 1 := flowerMat_nil Cfin
    have hμ_append : ∀ u v : List A, μ (u ++ v) = μ u * μ v := flowerMat_append Cfin
    have hμ_le_one : ∀ w p q, μ w p q ≤ 1 := fun w p q => flowerMat_le_one hC.isCode hCfin w p q
    have hμ_ne_zero : ∀ w : List A, μ w ≠ 0 := by
      intro w h0
      obtain ⟨z, hzM, p, s, rfl⟩ := IsMaximalCode.factor_complete hC w
      have h1 : μ (p ++ w ++ s) (Sum.inl ()) (Sum.inl ()) = 1 := by
        dsimp only [μ, Cfin]
        rw [flowerMat_base_base hC.isCode hCfin, ite_eq_left hzM]
      have h2 : μ (p ++ w ++ s) = 0 := by
        simp only [μ, flowerMat_append, h0, Matrix.mul_zero, Matrix.zero_mul]
      rw [h2, Matrix.zero_apply] at h1
      exact zero_ne_one h1
    obtain ⟨d, r, c, hd, hsum⟩ :=
      exists_row_col_const_sum μ hμ_nil hμ_append hμ_le_one hμ_ne_zero
    have hdecomp : ∀ p q : FlowerState Cfin, ∃ T : FPS A ℚ, T.IsPoly ∧
        ∀ w : List A, (μ w p q : ℚ) =
          (T + FPS.single (stateSuff p) 1 * FPS.char (WordMonoid C) * FPS.single (statePref q) 1).coeff w :=
      fun p q => flowerMat_series_decomp hC.isCode hCfin p q
    choose Tpq hTpq_poly hTpq_eq using hdecomp
    let S : FPS A ℚ := ∑ p : FlowerState Cfin, (r p : ℚ) • FPS.single (stateSuff p) 1
    let P : FPS A ℚ := ∑ q : FlowerState Cfin, (c q : ℚ) • FPS.single (statePref q) 1
    let T : FPS A ℚ := ∑ p : FlowerState Cfin, ∑ q : FlowerState Cfin,
      ((r p * c q : ℕ) : ℚ) • Tpq p q
    have hSp : S.IsPoly :=
      FPS.isPoly_sum Finset.univ fun p _ => (FPS.isPoly_single _ _).smul _
    have hPp : P.IsPoly :=
      FPS.isPoly_sum Finset.univ fun q _ => (FPS.isPoly_single _ _).smul _
    have hTp : T.IsPoly :=
      FPS.isPoly_sum Finset.univ fun p _ =>
        FPS.isPoly_sum Finset.univ fun q _ => (hTpq_poly p q).smul _
    have hSP : S * FPS.char (WordMonoid C) * P =
        ∑ p : FlowerState Cfin, ∑ q : FlowerState Cfin,
          ((r p * c q : ℕ) : ℚ) •
            (FPS.single (stateSuff p) 1 * FPS.char (WordMonoid C) * FPS.single (statePref q) 1) := by
      dsimp only [S, P]
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, Nat.cast_mul]
    have hid : S * FPS.star (FPS.char C) * P + T = (d : ℚ) • FPS.char (Set.univ : Set (List A)) := by
      rw [FPS.star_char_of_isCode hC.isCode, hSP]
      dsimp only [T]
      rw [← Finset.sum_add_distrib]
      have hcomb : (∑ p : FlowerState Cfin,
          ((∑ q : FlowerState Cfin, ((r p * c q : ℕ) : ℚ) •
              (FPS.single (stateSuff p) 1 * FPS.char (WordMonoid C) * FPS.single (statePref q) 1)) +
            ∑ q : FlowerState Cfin, ((r p * c q : ℕ) : ℚ) • Tpq p q)) =
          ∑ p : FlowerState Cfin, ∑ q : FlowerState Cfin,
            ((r p * c q : ℕ) : ℚ) •
              (Tpq p q + FPS.single (stateSuff p) 1 * FPS.char (WordMonoid C) * FPS.single (statePref q) 1) := by
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [← smul_add, add_comm]
      rw [hcomb]
      ext w
      rw [sum_coeff, smul_coeff, FPS.char_coeff_mem (Set.mem_univ w), mul_one]
      simp_rw [sum_coeff, smul_coeff, ← hTpq_eq]
      have hcast : (∑ p : FlowerState Cfin, ∑ q : FlowerState Cfin,
          ((r p * c q : ℕ) : ℚ) * (μ w p q : ℚ)) =
          ((∑ p : FlowerState Cfin, ∑ q : FlowerState Cfin, r p * μ w p q * c q : ℕ) : ℚ) := by
        push_cast
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
        ring
      rw [hcast, hsum w]
    have hC0 : ([] : List A) ∉ C := fun h => hC.isCode.ne_nil h rfl
    obtain ⟨P₁, Q₁, hP1p, hQ1p, hP10, hQ10, hrat⟩ :=
      FPS.factor_one_sub_char_over_field hCfin hC0 hSp hPp hTp hd hid
    exact FPS.lift_factorization_int_of_rat hCfin hC0 hP1p hQ1p hP10 hQ10 hrat

theorem reutenauer_factorization
    {A : Type*} [Fintype A] {C : Set (List A)} (hC : IsMaximalCode C) (hCfin : C.Finite) :
    ∃ P Q : WordSeries A ℤ,
      (wsSupport P).Finite ∧ (wsSupport Q).Finite ∧
      P [] = 1 ∧ Q [] = 1 ∧
      wsSub (wsChar C) wsOne = wsMul P (wsMul (wsSub (wsAlpha A) wsOne) Q) := by
  obtain ⟨P, Q, hPp, hQp, hP0, hQ0, heq⟩ := reutenauer_factorization_fps hC hCfin
  refine ⟨P.coeff, Q.coeff, hPp, hQp, hP0, hQ0, ?_⟩
  have hcoeff := congrArg FPS.coeff heq
  change wsSub (wsChar C) wsOne = wsMul (wsMul P.coeff (wsSub (wsAlpha A) wsOne)) Q.coeff at hcoeff
  rw [wsMul_assoc] at hcoeff
  exact hcoeff

end ReutenauerFactorization
