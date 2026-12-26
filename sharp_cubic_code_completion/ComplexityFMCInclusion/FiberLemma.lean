module

public import ReutenauerFactorization.Corollaries
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.RingDivision

/-!
# Cyclotomic Splitting, Fiber Lemma (Lemma 1), and Pins Lemma

This module formalizes Section 2 of *Complexity of finite maximal code inclusion*:
1. **Cyclotomic univariate splitting**: `geomPoly n = ∑ k ∈ range n, X ^ k` equals
   `∏ d ∈ n.divisors.erase 1, cyclotomic d ℤ` (`geomPoly_eq_prod_cyclotomic`), any normalized
   factorization `P * Q = geomPoly n` splits these irreducible factors between `P` and `Q`
   (`univariate_cyclotomic_split`), and for `n = 2` (`square_cyclotomic_split`,
   `square_code_split`) gives the binary choice `(1 + X, 1)` or `(1, 1 + X)`.
2. **Lemma 1 (`lem:fiber`)**: both the marker form (`lemma_1_fiber_marker_unique`,
   `lemma_1_fiber_marker_conv`, `lemma_1_fiber_marker_poly`, and projections/slices) and the
   marker-free form (`lemma_1_fiber_nomarker_not_zero_zero`, `lemma_1_fiber_nomarker_unique`,
   `lemma_1_fiber_nomarker_conv`, `lemma_1_fiber_nomarker_poly`), together with the algebraic
   equivalence `X^n - 1 ∣ Q_u * S - h * [n]_u ↔ P_u ∣ S ∧ S.eval 1 = h * P_u.eval 1`
   (`dvd_X_pow_sub_one_iff_dvd_and_eval`) and the `m = 2` row/column projection corollaries.
3. **Pins Lemma (`pins_orientation`)**: `[p, p], [q, q], [p, q], [p, p, q] ∈ C` with `p ≠ q`
   force `P_p = 1 + X, Q_p = 1, P_q = 1, Q_q = 1 + X`.
-/

set_option autoImplicit false


@[expose] public section

namespace ComplexityFMCInclusion

open BoundedCodeFactors BinaryNonfreeFactorization ReutenauerFactorization
open scoped Polynomial

section CyclotomicSplitting

/-- The geometric sum polynomial `[n]_X = 1 + X + ⋯ + X^(n - 1) ∈ ℤ[X]`. -/
noncomputable def geomPoly (n : ℕ) : Polynomial ℤ :=
  ∑ k ∈ Finset.range n, Polynomial.X ^ k

@[simp]
theorem geomPoly_zero : geomPoly 0 = 0 := by
  simp [geomPoly]

@[simp]
theorem geomPoly_one : geomPoly 1 = 1 := by
  simp [geomPoly]

theorem geomPoly_two : geomPoly 2 = 1 + Polynomial.X := by
  simp [geomPoly, Finset.sum_range_succ]

theorem geomPoly_eval_one (n : ℕ) : (geomPoly n).eval 1 = (n : ℤ) := by
  simp [geomPoly, Polynomial.eval_finsetSum]

theorem X_sub_one_mul_geomPoly (n : ℕ) :
    (Polynomial.X - 1 : Polynomial ℤ) * geomPoly n = Polynomial.X ^ n - 1 := by
  induction n with
  | zero => simp [geomPoly]
  | succ n ih =>
    rw [geomPoly, Finset.sum_range_succ, mul_add]
    change (Polynomial.X - 1) * geomPoly n + (Polynomial.X - 1) * Polynomial.X ^ n =
      Polynomial.X ^ (n + 1) - 1
    rw [ih, pow_succ]
    ring

theorem geomPoly_ne_zero {n : ℕ} (hn : 1 ≤ n) : geomPoly n ≠ 0 := by
  intro h0
  have hev := congrArg (Polynomial.eval (1 : ℤ)) h0
  rw [geomPoly_eval_one, Polynomial.eval_zero] at hev
  omega

theorem geomPoly_natDegree_lt {n : ℕ} (hn : 1 ≤ n) : (geomPoly n).natDegree < n := by
  have hle : (geomPoly n).natDegree ≤ n - 1 := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
    rw [Finset.mem_range] at hk
    rw [Polynomial.natDegree_X_pow]
    omega
  omega

theorem geomPoly_eq_prod_cyclotomic (n : ℕ) (hn : 1 ≤ n) :
    geomPoly n = ∏ d ∈ n.divisors.erase 1, Polynomial.cyclotomic d ℤ :=
  (Polynomial.prod_cyclotomic_eq_geom_sum hn ℤ).symm

private theorem cyclotomic_dvd_of_dvd_map_rat {d : ℕ} (P : Polynomial ℤ)
    (hdvd : Polynomial.cyclotomic d ℚ ∣ P.map (Int.castRingHom ℚ)) :
    Polynomial.cyclotomic d ℤ ∣ P := by
  have hmon : (Polynomial.cyclotomic d ℤ).Monic := Polynomial.cyclotomic.monic d ℤ
  have hdiv := Polynomial.modByMonic_add_div P (Polynomial.cyclotomic d ℤ)
  set R : Polynomial ℤ := P %ₘ Polynomial.cyclotomic d ℤ
  set Q : Polynomial ℤ := P /ₘ Polynomial.cyclotomic d ℤ
  have hR_deg : R.degree < (Polynomial.cyclotomic d ℤ).degree :=
    Polynomial.degree_modByMonic_lt P hmon
  have hmap_eq : P.map (Int.castRingHom ℚ) =
      R.map (Int.castRingHom ℚ) +
        Polynomial.cyclotomic d ℚ * Q.map (Int.castRingHom ℚ) := by
    have h := congrArg (Polynomial.map (Int.castRingHom ℚ)) hdiv
    simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_cyclotomic_int] using h.symm
  have hdvdR_rat : Polynomial.cyclotomic d ℚ ∣ R.map (Int.castRingHom ℚ) := by
    have : R.map (Int.castRingHom ℚ) =
        P.map (Int.castRingHom ℚ) - Polynomial.cyclotomic d ℚ * Q.map (Int.castRingHom ℚ) := by
      rw [hmap_eq]; ring
    rw [this]
    exact dvd_sub hdvd (dvd_mul_right _ _)
  have hR_rat_zero : R.map (Int.castRingHom ℚ) = 0 := by
    by_contra hne
    have hle := Polynomial.degree_le_of_dvd hdvdR_rat hne
    have hdeg_map : (R.map (Int.castRingHom ℚ)).degree ≤ R.degree :=
      Polynomial.degree_map_le
    have hdeg_cyc : (Polynomial.cyclotomic d ℚ).degree = (Polynomial.cyclotomic d ℤ).degree := by
      rw [← Polynomial.map_cyclotomic_int d ℚ]
      exact (Polynomial.cyclotomic.monic d ℤ).degree_map (Int.castRingHom ℚ)
    rw [hdeg_cyc] at hle
    exact absurd (hle.trans hdeg_map) (not_le_of_gt hR_deg)
  have hR_zero : R = 0 := by
    apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
    simpa using hR_rat_zero
  refine ⟨Q, ?_⟩
  rw [← hdiv, hR_zero, zero_add]

private theorem prod_cyclotomic_split_aux :
    ∀ (T : Finset ℕ), (∀ d ∈ T, 1 < d) →
      ∀ P Q : Polynomial ℤ,
        P.coeff 0 = 1 → Q.coeff 0 = 1 →
        P * Q = ∏ d ∈ T, Polynomial.cyclotomic d ℤ →
        ∃ S ⊆ T, P = ∏ d ∈ S, Polynomial.cyclotomic d ℤ ∧
          Q = ∏ d ∈ T \ S, Polynomial.cyclotomic d ℤ := by
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro _ P Q hP0 hQ0 hPQ
    simp only [Finset.prod_empty] at hPQ
    have hP_unit : IsUnit P := isUnit_iff_exists_inv.mpr ⟨Q, hPQ⟩
    have hP_eq : P = 1 := by
      rcases Polynomial.isUnit_iff.mp hP_unit with ⟨r, hr, rfl⟩
      have hr1 : r = 1 := by simpa using hP0
      simp [hr1]
    have hQ_eq : Q = 1 := by
      rw [hP_eq, one_mul] at hPQ
      exact hPQ
    exact ⟨∅, Finset.Subset.refl _, by simp [hP_eq], by simp [hQ_eq]⟩
  | @insert d T hdT ih =>
    intro hT P Q hP0 hQ0 hPQ
    have hd1 : 1 < d := hT d (Finset.mem_insert_self d T)
    have hd_pos : 0 < d := by omega
    have hT' : ∀ x ∈ T, 1 < x := fun x hx => hT x (Finset.mem_insert_of_mem hx)
    rw [Finset.prod_insert hdT] at hPQ
    have hmap : P.map (Int.castRingHom ℚ) * Q.map (Int.castRingHom ℚ) =
        Polynomial.cyclotomic d ℚ * (∏ x ∈ T, Polynomial.cyclotomic x ℤ).map (Int.castRingHom ℚ) := by
      have h := congrArg (Polynomial.map (Int.castRingHom ℚ)) hPQ
      simpa [Polynomial.map_mul, Polynomial.map_cyclotomic_int] using h
    have hirr : Irreducible (Polynomial.cyclotomic d ℚ) :=
      Polynomial.cyclotomic.irreducible_rat hd_pos
    have hdvd_rat : Polynomial.cyclotomic d ℚ ∣
        P.map (Int.castRingHom ℚ) * Q.map (Int.castRingHom ℚ) :=
      ⟨_, hmap⟩
    have hcyc0 : (Polynomial.cyclotomic d ℤ).coeff 0 = 1 :=
      Polynomial.cyclotomic_coeff_zero ℤ hd1
    have hcyc_ne : Polynomial.cyclotomic d ℤ ≠ 0 :=
      Polynomial.cyclotomic_ne_zero d ℤ
    rcases hirr.prime.dvd_or_dvd hdvd_rat with hP_rat | hQ_rat
    · obtain ⟨P', hP'⟩ := cyclotomic_dvd_of_dvd_map_rat P hP_rat
      have hP'0 : P'.coeff 0 = 1 := by
        have hc := congrArg (fun f : Polynomial ℤ => f.coeff 0) hP'
        rw [hP0, Polynomial.mul_coeff_zero, hcyc0, one_mul] at hc
        exact hc.symm
      have hPQ' : P' * Q = ∏ x ∈ T, Polynomial.cyclotomic x ℤ := by
        apply mul_left_cancel₀ hcyc_ne
        calc
          Polynomial.cyclotomic d ℤ * (P' * Q)
              = (Polynomial.cyclotomic d ℤ * P') * Q := by ring
          _ = P * Q := by rw [← hP']
          _ = Polynomial.cyclotomic d ℤ * ∏ x ∈ T, Polynomial.cyclotomic x ℤ := hPQ
      obtain ⟨S, hST, hP'_eq, hQ_eq⟩ := ih hT' P' Q hP'0 hQ0 hPQ'
      refine ⟨insert d S, Finset.insert_subset_insert d hST, ?_, ?_⟩
      · have hdS : d ∉ S := fun h => hdT (hST h)
        rw [Finset.prod_insert hdS, hP', hP'_eq]
      · have hdiff : insert d T \ insert d S = T \ S := by
          ext x
          simp only [Finset.mem_sdiff, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hxT, hnx⟩
            · exact False.elim (hnx (Or.inl rfl))
            · exact ⟨hxT, fun hxS => hnx (Or.inr hxS)⟩
          · rintro ⟨hxT, hxS⟩
            refine ⟨Or.inr hxT, ?_⟩
            rintro (rfl | hx)
            · exact hdT hxT
            · exact hxS hx
        rw [hdiff, hQ_eq]
    · obtain ⟨Q', hQ'⟩ := cyclotomic_dvd_of_dvd_map_rat Q hQ_rat
      have hQ'0 : Q'.coeff 0 = 1 := by
        have hc := congrArg (fun f : Polynomial ℤ => f.coeff 0) hQ'
        rw [hQ0, Polynomial.mul_coeff_zero, hcyc0, one_mul] at hc
        exact hc.symm
      have hPQ' : P * Q' = ∏ x ∈ T, Polynomial.cyclotomic x ℤ := by
        apply mul_left_cancel₀ hcyc_ne
        calc
          Polynomial.cyclotomic d ℤ * (P * Q')
              = P * (Polynomial.cyclotomic d ℤ * Q') := by ring
          _ = P * Q := by rw [← hQ']
          _ = Polynomial.cyclotomic d ℤ * ∏ x ∈ T, Polynomial.cyclotomic x ℤ := hPQ
      obtain ⟨S, hST, hP_eq, hQ'_eq⟩ := ih hT' P Q' hP0 hQ'0 hPQ'
      refine ⟨S, Finset.Subset.trans hST (Finset.subset_insert d T), hP_eq, ?_⟩
      have hdS : d ∉ S := fun h => hdT (hST h)
      have hdiff : insert d T \ S = insert d (T \ S) := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hxT, hxS⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hxT, hxS⟩
        · rintro (rfl | ⟨hxT, hxS⟩)
          · exact ⟨Or.inl rfl, hdS⟩
          · exact ⟨Or.inr hxT, hxS⟩
      rw [hdiff, Finset.prod_insert (by simp [hdT]), hQ', hQ'_eq]

/-- Any normalized factorization `P * Q = geomPoly n` in `ℤ[X]` splits the cyclotomic factors
`{Φ_d | d ∣ n, d > 1}` between `P` and `Q`. -/
theorem univariate_cyclotomic_split {n : ℕ} (hn : 1 ≤ n) {P Q : Polynomial ℤ}
    (hPQ : P * Q = geomPoly n) (hP0 : P.coeff 0 = 1) (hQ0 : Q.coeff 0 = 1) :
    ∃ S ⊆ n.divisors.erase 1,
      P = ∏ d ∈ S, Polynomial.cyclotomic d ℤ ∧
      Q = ∏ d ∈ (n.divisors.erase 1) \ S, Polynomial.cyclotomic d ℤ := by
  have hT : ∀ d ∈ n.divisors.erase 1, 1 < d := by
    intro d hd
    rw [Finset.mem_erase, Nat.mem_divisors] at hd
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd.2.1 hn
    omega
  rw [geomPoly_eq_prod_cyclotomic n hn] at hPQ
  exact prod_cyclotomic_split_aux (n.divisors.erase 1) hT P Q hP0 hQ0 hPQ

/-- Specialization of `univariate_cyclotomic_split` to `n = 2`: `P * Q = 1 + X` with constant
terms `1` forces `(P = 1 + X ∧ Q = 1) ∨ (P = 1 ∧ Q = 1 + X)`. -/
theorem square_cyclotomic_split (P Q : Polynomial ℤ)
    (hPQ : P * Q = 1 + Polynomial.X) (hP0 : P.coeff 0 = 1) (hQ0 : Q.coeff 0 = 1) :
    (P = 1 + Polynomial.X ∧ Q = 1) ∨ (P = 1 ∧ Q = 1 + Polynomial.X) := by
  have hPQ' : P * Q = geomPoly 2 := by
    rw [geomPoly_two]; exact hPQ
  obtain ⟨S, hS, hP_eq, hQ_eq⟩ := univariate_cyclotomic_split (by omega : 1 ≤ 2) hPQ' hP0 hQ0
  have hdiv2 : (2 : ℕ).divisors.erase 1 = {2} := by decide
  rw [hdiv2] at hS hQ_eq
  rcases Finset.subset_singleton_iff.mp hS with rfl | rfl
  · right
    have hdiff : ({2} : Finset ℕ) \ ∅ = {2} := by decide
    rw [hdiff, Finset.prod_singleton, Polynomial.cyclotomic_two, add_comm] at hQ_eq
    exact ⟨by simpa using hP_eq, hQ_eq⟩
  · left
    have hdiff : ({2} : Finset ℕ) \ {2} = ∅ := by decide
    rw [hdiff, Finset.prod_empty] at hQ_eq
    rw [Finset.prod_singleton, Polynomial.cyclotomic_two, add_comm] at hP_eq
    exact ⟨hP_eq, hQ_eq⟩

/-- For any finite maximal code `C` with Reutenauer factorization `C - 1 = P (A - 1) Q`,
if `List.replicate n x ∈ C` (`1 ≤ n`), then `P_x * Q_x = geomPoly n`. -/
theorem reutenauer_univariate_eq_geomPoly
    {A : Type*} [Fintype A] {C : Set (List A)} (hC : IsMaximalCode C) (hCfin : C.Finite)
    {P Q : WordSeries A ℤ} (hPfin : (wsSupport P).Finite) (hQfin : (wsSupport Q).Finite)
    (heq : wsSub (wsChar C) wsOne = wsMul P (wsMul (wsSub (wsAlpha A) wsOne) Q))
    {x : A} {n : ℕ} (hn : 1 ≤ n) (hx : List.replicate n x ∈ C) :
    wsEvalUnivariate x hPfin * wsEvalUnivariate x hQfin = geomPoly n := by
  obtain ⟨m, ⟨hm1, hmC⟩, huniq⟩ := exists_unique_pure_power hC hCfin x
  have hmn : m = n := (huniq n ⟨hn, hx⟩).symm
  subst hmn
  have hC_poly : (wsSupport (wsChar C : WordSeries A ℤ)).Finite :=
    FPS.isPoly_char_of_finite hCfin
  have hchar_eval : wsEvalUnivariate x hC_poly = Polynomial.X ^ m := by
    ext k
    rw [wsEvalUnivariate_coeff, Polynomial.coeff_X_pow]
    by_cases hk : k = m
    · subst hk
      simp [wsChar_mem hmC]
    · have hnot : List.replicate k x ∉ C := by
        intro hmem
        rcases Nat.eq_zero_or_pos k with rfl | hkpos
        · exact hC.isCode.ne_nil hmem rfl
        · exact hk (huniq k ⟨hkpos, hmem⟩)
      simp [wsChar_not_mem hnot, hk]
  have hA_sub_one_poly : (wsSupport (wsSub (wsAlpha A) wsOne : WordSeries A ℤ)).Finite :=
    FPS.IsPoly.sub (F := FPS.alpha A) (G := 1) FPS.isPoly_alpha FPS.isPoly_one
  have hAQ_poly : (wsSupport (wsMul (wsSub (wsAlpha A) wsOne) Q)).Finite :=
    FPS.IsPoly.mul (F := ⟨wsSub (wsAlpha A) wsOne⟩) (G := ⟨Q⟩) hA_sub_one_poly hQfin
  have hlhs_poly : (wsSupport (wsSub (wsChar C) wsOne : WordSeries A ℤ)).Finite :=
    FPS.IsPoly.sub (F := FPS.char C) (G := 1) hC_poly FPS.isPoly_one
  have hrhs_poly : (wsSupport (wsMul P (wsMul (wsSub (wsAlpha A) wsOne) Q))).Finite :=
    FPS.IsPoly.mul (F := ⟨P⟩) (G := ⟨wsMul (wsSub (wsAlpha A) wsOne) Q⟩) hPfin hAQ_poly
  have hcongr_alpha :
      wsEvalUnivariate x hA_sub_one_poly =
        wsEvalUnivariate x (FPS.IsPoly.sub (F := FPS.alpha A) (G := 1)
          FPS.isPoly_alpha FPS.isPoly_one) := rfl
  have heval : Polynomial.X ^ m - 1 =
      wsEvalUnivariate x hPfin * ((Polynomial.X - 1) * wsEvalUnivariate x hQfin) := by
    calc
      Polynomial.X ^ m - 1
          = wsEvalUnivariate x hC_poly - wsEvalUnivariate x (FPS.isPoly_one (A := A) (R := ℤ)) := by
        rw [hchar_eval, wsEvalUnivariate_one]
      _ = wsEvalUnivariate x hlhs_poly := (wsEvalUnivariate_sub x hC_poly FPS.isPoly_one).symm
      _ = wsEvalUnivariate x hrhs_poly := by
        ext k
        rw [wsEvalUnivariate_coeff, wsEvalUnivariate_coeff, heq]
      _ = wsEvalUnivariate x hPfin * wsEvalUnivariate x hAQ_poly :=
        wsEvalUnivariate_mul x hPfin hAQ_poly
      _ = wsEvalUnivariate x hPfin *
            (wsEvalUnivariate x hA_sub_one_poly * wsEvalUnivariate x hQfin) := by
        rw [wsEvalUnivariate_mul x hA_sub_one_poly hQfin]
      _ = wsEvalUnivariate x hPfin *
            ((wsEvalUnivariate x (FPS.isPoly_alpha (A := A) (R := ℤ)) -
              wsEvalUnivariate x (FPS.isPoly_one (A := A) (R := ℤ))) *
              wsEvalUnivariate x hQfin) := by
        rw [hcongr_alpha, wsEvalUnivariate_sub x (FPS.isPoly_alpha (A := A) (R := ℤ))
          (FPS.isPoly_one (A := A) (R := ℤ))]
      _ = wsEvalUnivariate x hPfin * ((Polynomial.X - 1) * wsEvalUnivariate x hQfin) := by
        rw [wsEvalUnivariate_alpha, wsEvalUnivariate_one]
  have hmul : (Polynomial.X - 1 : Polynomial ℤ) *
      (wsEvalUnivariate x hPfin * wsEvalUnivariate x hQfin) =
      (Polynomial.X - 1 : Polynomial ℤ) * geomPoly m := by
    rw [X_sub_one_mul_geomPoly]
    calc
      (Polynomial.X - 1 : Polynomial ℤ) * (wsEvalUnivariate x hPfin * wsEvalUnivariate x hQfin)
          = wsEvalUnivariate x hPfin * ((Polynomial.X - 1) * wsEvalUnivariate x hQfin) := by ring
      _ = Polynomial.X ^ m - 1 := heval.symm
  have hX1_ne : (Polynomial.X - 1 : Polynomial ℤ) ≠ 0 := by
    intro h0
    have hc := congrArg (fun p : Polynomial ℤ => p.coeff 1) h0
    simp [Polynomial.coeff_one] at hc
  exact mul_left_cancel₀ hX1_ne hmul

/-- Corollary for a required square `x^2 ∈ C`: `(P_x = 1 + X ∧ Q_x = 1) ∨ (P_x = 1 ∧ Q_x = 1 + X)`. -/
theorem square_code_split
    {A : Type*} [Fintype A] {C : Set (List A)} (hC : IsMaximalCode C) (hCfin : C.Finite)
    {P Q : WordSeries A ℤ} (hPfin : (wsSupport P).Finite) (hQfin : (wsSupport Q).Finite)
    (hP0 : P [] = 1) (hQ0 : Q [] = 1)
    (heq : wsSub (wsChar C) wsOne = wsMul P (wsMul (wsSub (wsAlpha A) wsOne) Q))
    {x : A} (hx : List.replicate 2 x ∈ C) :
    (wsEvalUnivariate x hPfin = 1 + Polynomial.X ∧ wsEvalUnivariate x hQfin = 1) ∨
    (wsEvalUnivariate x hPfin = 1 ∧ wsEvalUnivariate x hQfin = 1 + Polynomial.X) := by
  have hgeom := reutenauer_univariate_eq_geomPoly hC hCfin hPfin hQfin heq (by omega : 1 ≤ 2) hx
  rw [geomPoly_two] at hgeom
  have hPx0 : (wsEvalUnivariate x hPfin).coeff 0 = 1 := by
    rw [wsEvalUnivariate_coeff]; simpa using hP0
  have hQx0 : (wsEvalUnivariate x hQfin).coeff 0 = 1 := by
    rw [wsEvalUnivariate_coeff]; simpa using hQ0
  exact square_cyclotomic_split _ _ hgeom hPx0 hQx0

end CyclotomicSplitting

section ModularPolynomials

/-- Sum of coefficients of `p ∈ ℤ[X]` at degrees congruent to `r (mod n)`. -/
noncomputable def coeffMod (p : Polynomial ℤ) (n : ℕ) (r : Fin n) : ℤ :=
  ∑ i ∈ (Finset.range (p.natDegree + 1)).filter (fun i => i % n = r.val), p.coeff i

theorem coeffMod_eq_sum_of_natDegree_le (p : Polynomial ℤ) {n N : ℕ} (hN : p.natDegree ≤ N)
    (r : Fin n) :
    coeffMod p n r =
      ∑ i ∈ (Finset.range (N + 1)).filter (fun i => i % n = r.val), p.coeff i := by
  rw [coeffMod]
  refine Finset.sum_subset ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
    exact ⟨by omega, hi.2⟩
  · intro i hi hni
    simp only [Finset.mem_filter, Finset.mem_range] at hi hni
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    by_contra hle
    exact hni ⟨by omega, hi.2⟩

theorem coeffMod_wsEvalUnivariate {A : Type*} (a : A) {F : WordSeries A ℤ}
    (hF : (wsSupport F).Finite) {n N : ℕ} (hN : FPS.deg (⟨F⟩ : FPS A ℤ) ≤ N) (r : Fin n) :
    coeffMod (wsEvalUnivariate a hF) n r =
      ∑ i ∈ (Finset.range (N + 1)).filter (fun i => i % n = r.val), F (List.replicate i a) := by
  have hdeg : (wsEvalUnivariate a hF).natDegree ≤ N := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [wsEvalUnivariate_coeff]
    exact FPS.coeff_eq_zero_of_deg_lt (F := ⟨F⟩) hF (by simp; omega)
  rw [coeffMod_eq_sum_of_natDegree_le _ hdeg r]
  refine Finset.sum_congr rfl fun i _ => wsEvalUnivariate_coeff a hF i

theorem coeffMod_one {n : ℕ} (hn : 1 ≤ n) (r : Fin n) :
    coeffMod (1 : Polynomial ℤ) n r = if r.val = 0 then 1 else 0 := by
  let _ := hn
  rw [coeffMod_eq_sum_of_natDegree_le (1 : Polynomial ℤ) (N := 0) (by simp) r]
  by_cases hr : r.val = 0
  · have hfilt : (Finset.range 1).filter (fun i => i % n = r.val) = {0} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      constructor
      · rintro ⟨hi, _⟩; omega
      · rintro rfl; exact ⟨by omega, by simp [hr]⟩
    rw [hfilt, Finset.sum_singleton, AddMonoidAlgebra.coeff_one_zero, ite_eq_left hr]
  · have hfilt : (Finset.range 1).filter (fun i => i % n = r.val) = ∅ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false]
      rintro ⟨hi, hmod⟩
      have hi0 : i = 0 := by omega
      subst hi0
      simp only [Nat.zero_mod] at hmod
      exact hr hmod.symm
    rw [hfilt, Finset.sum_empty, ite_eq_right hr]

theorem coeffMod_one_add_X_two (r : Fin 2) :
    coeffMod (1 + Polynomial.X : Polynomial ℤ) 2 r = 1 := by
  rw [coeffMod_eq_sum_of_natDegree_le (1 + Polynomial.X : Polynomial ℤ) (N := 1)
    (by compute_degree!) r]
  fin_cases r
  · have hfilt : (Finset.range 2).filter (fun i => i % 2 = 0) = {0} := by decide
    rw [hfilt, Finset.sum_singleton]
    simp
  · have hfilt : (Finset.range 2).filter (fun i => i % 2 = 1) = {1} := by decide
    rw [hfilt, Finset.sum_singleton]
    simp [Polynomial.coeff_one]

theorem coeffMod_geomPoly {n : ℕ} (hn : 1 ≤ n) (r : Fin n) :
    coeffMod (geomPoly n) n r = 1 := by
  have hdeg : (geomPoly n).natDegree ≤ n - 1 := by
    have := geomPoly_natDegree_lt hn
    omega
  rw [coeffMod_eq_sum_of_natDegree_le (geomPoly n) hdeg r]
  have hsub : n - 1 + 1 = n := by omega
  rw [hsub]
  have hfilt : (Finset.range n).filter (fun i => i % n = r.val) = {r.val} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    constructor
    · rintro ⟨hi, hmod⟩
      rwa [Nat.mod_eq_of_lt hi] at hmod
    · rintro rfl
      exact ⟨r.isLt, Nat.mod_eq_of_lt r.isLt⟩
  rw [hfilt, Finset.sum_singleton, geomPoly, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_X_pow]
  rw [Finset.sum_eq_single r.val]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]
  · intro hr_nmem
    exact absurd (Finset.mem_range.mpr r.isLt) hr_nmem

theorem sum_coeffMod (p : Polynomial ℤ) {n : ℕ} (hn : 1 ≤ n) :
    (∑ r : Fin n, coeffMod p n r) = p.eval 1 := by
  have : NeZero n := ⟨by omega⟩
  have hpart : ∀ i ∈ Finset.range (p.natDegree + 1),
      (∑ r : Fin n, if i % n = r.val then p.coeff i else 0) = p.coeff i := by
    intro i _
    rw [Finset.sum_eq_single (⟨i % n, Nat.mod_lt i hn⟩ : Fin n)]
    · simp
    · intro r _ hr
      rw [ite_eq_right]
      intro h
      apply hr
      ext
      exact h.symm
    · intro h
      exact absurd (Finset.mem_univ _) h
  calc
    (∑ r : Fin n, coeffMod p n r)
        = ∑ r : Fin n, ∑ i ∈ Finset.range (p.natDegree + 1),
            if i % n = r.val then p.coeff i else 0 := by
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [coeffMod, Finset.sum_filter]
    _ = ∑ i ∈ Finset.range (p.natDegree + 1),
          ∑ r : Fin n, if i % n = r.val then p.coeff i else 0 := Finset.sum_comm
    _ = ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i := Finset.sum_congr rfl hpart
    _ = p.eval 1 := by
      rw [Polynomial.eval_eq_sum_range]
      simp

private theorem X_pow_sub_one_dvd_X_pow_sub_mod (i n : ℕ) :
    (Polynomial.X ^ n - 1 : Polynomial ℤ) ∣ Polynomial.X ^ i - Polynomial.X ^ (i % n) := by
  have hsub : ∀ k : ℕ, (Polynomial.X ^ n - 1 : Polynomial ℤ) ∣ (Polynomial.X ^ n) ^ k - 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hid : (Polynomial.X ^ n : Polynomial ℤ) ^ (k + 1) - 1 =
          Polynomial.X ^ n * ((Polynomial.X ^ n) ^ k - 1) + (Polynomial.X ^ n - 1) := by
        rw [pow_succ]; ring
      rw [hid]
      exact dvd_add (dvd_mul_of_dvd_right ih _) dvd_rfl
  have hid : (Polynomial.X ^ i - Polynomial.X ^ (i % n) : Polynomial ℤ) =
      Polynomial.X ^ (i % n) * ((Polynomial.X ^ n) ^ (i / n) - 1) := by
    have hdiv : n * (i / n) + i % n = i := Nat.div_add_mod i n
    rw [mul_sub, mul_one, ← pow_mul, ← pow_add, add_comm, hdiv]
  rw [hid]
  exact dvd_mul_of_dvd_right (hsub (i / n)) _

private theorem degree_X_pow_sub_one {n : ℕ} (hn : 1 ≤ n) :
    (Polynomial.X ^ n - 1 : Polynomial ℤ).degree = (n : WithBot ℕ) := by
  rw [← Polynomial.C_1, Polynomial.degree_X_pow_sub_C (by omega : 0 < n) (1 : ℤ)]

theorem modByMonic_X_pow_sub_one_eq_sum (p : Polynomial ℤ) {n : ℕ} (hn : 1 ≤ n) :
    p %ₘ (Polynomial.X ^ n - 1) =
      ∑ r : Fin n, Polynomial.C (coeffMod p n r) * Polynomial.X ^ r.val := by
  have hmon : (Polynomial.X ^ n - 1 : Polynomial ℤ).Monic :=
    Polynomial.monic_X_pow_sub_C 1 (by omega : n ≠ 0)
  let R : Polynomial ℤ := ∑ r : Fin n, Polynomial.C (coeffMod p n r) * Polynomial.X ^ r.val
  have hdegR : R.degree < (Polynomial.X ^ n - 1 : Polynomial ℤ).degree := by
    rw [degree_X_pow_sub_one hn]
    refine (Polynomial.degree_sum_le _ _).trans_lt ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr fun r _ => ?_
    refine (Polynomial.degree_C_mul_X_pow_le r.val (coeffMod p n r)).trans_lt ?_
    exact WithBot.coe_lt_coe.mpr r.isLt
  have hdvd : (Polynomial.X ^ n - 1 : Polynomial ℤ) ∣ p - R := by
    have hp_sum : p = ∑ i ∈ Finset.range (p.natDegree + 1), Polynomial.C (p.coeff i) * Polynomial.X ^ i := by
      conv_lhs => rw [p.as_sum_range' (p.natDegree + 1) (Nat.lt_succ_self _)]
      refine Finset.sum_congr rfl fun i _ => (Polynomial.C_mul_X_pow_eq_monomial).symm
    have hR_sum : R = ∑ i ∈ Finset.range (p.natDegree + 1),
        Polynomial.C (p.coeff i) * Polynomial.X ^ (i % n) := by
      have : NeZero n := ⟨by omega⟩
      have h1 : ∀ r ∈ (Finset.univ : Finset (Fin n)),
          Polynomial.C (coeffMod p n r) * Polynomial.X ^ r.val =
            ∑ i ∈ (Finset.range (p.natDegree + 1)).filter (fun i => i % n = r.val),
              Polynomial.C (p.coeff i) * Polynomial.X ^ (i % n) := by
        intro r _
        rw [coeffMod, map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [(Finset.mem_filter.mp hi).2]
      calc
        R = ∑ r : Fin n, ∑ i ∈ (Finset.range (p.natDegree + 1)).filter (fun i => i % n = r.val),
              Polynomial.C (p.coeff i) * Polynomial.X ^ (i % n) := Finset.sum_congr rfl h1
        _ = ∑ r : Fin n, ∑ i ∈ Finset.range (p.natDegree + 1),
              if i % n = r.val then Polynomial.C (p.coeff i) * Polynomial.X ^ (i % n) else 0 := by
          refine Finset.sum_congr rfl fun r _ => Finset.sum_filter _ _
        _ = ∑ i ∈ Finset.range (p.natDegree + 1), ∑ r : Fin n,
              if i % n = r.val then Polynomial.C (p.coeff i) * Polynomial.X ^ (i % n) else 0 :=
          Finset.sum_comm
        _ = ∑ i ∈ Finset.range (p.natDegree + 1),
              Polynomial.C (p.coeff i) * Polynomial.X ^ (i % n) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_eq_single (⟨i % n, Nat.mod_lt i hn⟩ : Fin n)]
          · simp
          · intro r _ hr
            rw [ite_eq_right]
            intro h; apply hr; ext; exact h.symm
          · intro h; exact absurd (Finset.mem_univ _) h
    rw [hp_sum, hR_sum, ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun i _ => ?_
    rw [← mul_sub]
    exact dvd_mul_of_dvd_right (X_pow_sub_one_dvd_X_pow_sub_mod i n) _
  rcases hdvd with ⟨K, hK⟩
  have hmod : R + (Polynomial.X ^ n - 1) * K = p := by
    rw [← hK]; ring
  exact (Polynomial.div_modByMonic_unique K R hmon ⟨hmod, hdegR⟩).2

theorem coeff_modByMonic_X_pow_sub_one (p : Polynomial ℤ) {n : ℕ} (hn : 1 ≤ n) (r : Fin n) :
    (p %ₘ (Polynomial.X ^ n - 1)).coeff r.val = coeffMod p n r := by
  rw [modByMonic_X_pow_sub_one_eq_sum p hn, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single r]
  · simp
  · intro s _ hs
    rw [ite_eq_right]
    intro h
    exact hs (Fin.ext h.symm)
  · intro h
    exact absurd (Finset.mem_univ r) h

theorem dvd_X_pow_sub_one_iff_coeffMod (p : Polynomial ℤ) {n : ℕ} (hn : 1 ≤ n) :
    (Polynomial.X ^ n - 1 : Polynomial ℤ) ∣ p ↔ ∀ r : Fin n, coeffMod p n r = 0 := by
  have hmon : (Polynomial.X ^ n - 1 : Polynomial ℤ).Monic :=
    Polynomial.monic_X_pow_sub_C 1 (by omega : n ≠ 0)
  rw [← Polynomial.modByMonic_eq_zero_iff_dvd hmon, modByMonic_X_pow_sub_one_eq_sum p hn]
  constructor
  · intro h0 r
    have hc := congrArg (fun f : Polynomial ℤ => f.coeff r.val) h0
    rw [Polynomial.finsetSum_coeff, Polynomial.coeff_zero] at hc
    simp only [Polynomial.coeff_C_mul_X_pow] at hc
    rw [Finset.sum_eq_single r] at hc
    · simpa using hc
    · intro s _ hs
      rw [ite_eq_right]
      intro h; exact hs (Fin.ext h.symm)
    · intro h; exact absurd (Finset.mem_univ r) h
  · intro h0
    exact Finset.sum_eq_zero fun r _ => by simp [h0 r]

theorem dvd_X_pow_sub_one_sub_iff_coeffMod (p q : Polynomial ℤ) {n : ℕ} (hn : 1 ≤ n) :
    (Polynomial.X ^ n - 1 : Polynomial ℤ) ∣ p - q ↔ ∀ r : Fin n, coeffMod p n r = coeffMod q n r := by
  have hmon : (Polynomial.X ^ n - 1 : Polynomial ℤ).Monic :=
    Polynomial.monic_X_pow_sub_C 1 (by omega : n ≠ 0)
  constructor
  · rintro ⟨K, hK⟩ r
    have hdeg : (q %ₘ (Polynomial.X ^ n - 1)).degree < (Polynomial.X ^ n - 1 : Polynomial ℤ).degree :=
      Polynomial.degree_modByMonic_lt q hmon
    have hq := Polynomial.modByMonic_add_div q (Polynomial.X ^ n - 1)
    have hp_eq : (q %ₘ (Polynomial.X ^ n - 1)) +
        (Polynomial.X ^ n - 1) * (q /ₘ (Polynomial.X ^ n - 1) + K) = p := by
      calc
        q %ₘ (Polynomial.X ^ n - 1) + (Polynomial.X ^ n - 1) * (q /ₘ (Polynomial.X ^ n - 1) + K)
            = (q %ₘ (Polynomial.X ^ n - 1) + (Polynomial.X ^ n - 1) * (q /ₘ (Polynomial.X ^ n - 1))) +
                (Polynomial.X ^ n - 1) * K := by ring
        _ = q + (p - q) := by rw [hq, hK]
        _ = p := by ring
    have hmod := (Polynomial.div_modByMonic_unique _ _ hmon ⟨hp_eq, hdeg⟩).2
    have hc := congrArg (fun f : Polynomial ℤ => f.coeff r.val) hmod
    rwa [coeff_modByMonic_X_pow_sub_one p hn r, coeff_modByMonic_X_pow_sub_one q hn r] at hc
  · intro hcoeff
    have hmod : p %ₘ (Polynomial.X ^ n - 1) = q %ₘ (Polynomial.X ^ n - 1) := by
      rw [modByMonic_X_pow_sub_one_eq_sum p hn, modByMonic_X_pow_sub_one_eq_sum q hn]
      exact Finset.sum_congr rfl fun r _ => by rw [hcoeff r]
    have hp := (Polynomial.modByMonic_add_div p (Polynomial.X ^ n - 1)).symm
    have hq := (Polynomial.modByMonic_add_div q (Polynomial.X ^ n - 1)).symm
    refine ⟨p /ₘ (Polynomial.X ^ n - 1) - q /ₘ (Polynomial.X ^ n - 1), ?_⟩
    calc
      p - q = (p %ₘ (Polynomial.X ^ n - 1) + (Polynomial.X ^ n - 1) * (p /ₘ (Polynomial.X ^ n - 1))) -
              (q %ₘ (Polynomial.X ^ n - 1) + (Polynomial.X ^ n - 1) * (q /ₘ (Polynomial.X ^ n - 1))) := by
        rw [← hp, ← hq]
      _ = (Polynomial.X ^ n - 1) * (p /ₘ (Polynomial.X ^ n - 1) - q /ₘ (Polynomial.X ^ n - 1)) := by
        rw [hmod]; ring

theorem coeffMod_mul (p q : Polynomial ℤ) {n : ℕ} (hn : 1 ≤ n) (r : Fin n) :
    coeffMod (p * q) n r = ∑ a : Fin n, coeffMod p n a * coeffMod q n (r - a) := by
  have : NeZero n := ⟨by omega⟩
  have hmon : (Polynomial.X ^ n - 1 : Polynomial ℤ).Monic :=
    Polynomial.monic_X_pow_sub_C 1 (by omega : n ≠ 0)
  let p' := p %ₘ (Polynomial.X ^ n - 1)
  let q' := q %ₘ (Polynomial.X ^ n - 1)
  have hdvd : (Polynomial.X ^ n - 1 : Polynomial ℤ) ∣ p * q - p' * q' := by
    have hp : p = p' + (Polynomial.X ^ n - 1) * (p /ₘ (Polynomial.X ^ n - 1)) :=
      (Polynomial.modByMonic_add_div p (Polynomial.X ^ n - 1)).symm
    have hq : q = q' + (Polynomial.X ^ n - 1) * (q /ₘ (Polynomial.X ^ n - 1)) :=
      (Polynomial.modByMonic_add_div q (Polynomial.X ^ n - 1)).symm
    refine ⟨(p /ₘ (Polynomial.X ^ n - 1)) * q' + p' * (q /ₘ (Polynomial.X ^ n - 1)) +
        (Polynomial.X ^ n - 1) * (p /ₘ (Polynomial.X ^ n - 1)) * (q /ₘ (Polynomial.X ^ n - 1)), ?_⟩
    conv_lhs => rw [hp, hq]
    ring
  rw [(dvd_X_pow_sub_one_sub_iff_coeffMod (p * q) (p' * q') hn).mp hdvd r]
  have hp'_sum : p' = ∑ a : Fin n, Polynomial.C (coeffMod p n a) * Polynomial.X ^ a.val :=
    modByMonic_X_pow_sub_one_eq_sum p hn
  have hq'_sum : q' = ∑ b : Fin n, Polynomial.C (coeffMod q n b) * Polynomial.X ^ b.val :=
    modByMonic_X_pow_sub_one_eq_sum q hn
  have hmul_sum : p' * q' = ∑ a : Fin n, ∑ b : Fin n,
      Polynomial.C (coeffMod p n a * coeffMod q n b) * Polynomial.X ^ (a.val + b.val) := by
    rw [hp'_sum, hq'_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_mul, pow_add]
    ring
  have hX_cong : ∀ a b : Fin n,
      (Polynomial.X ^ n - 1 : Polynomial ℤ) ∣
        Polynomial.X ^ (a.val + b.val) - Polynomial.X ^ (a + b).val := by
    intro a b
    rw [Fin.val_add]
    exact X_pow_sub_one_dvd_X_pow_sub_mod (a.val + b.val) n
  let R : Polynomial ℤ := ∑ a : Fin n, ∑ b : Fin n,
    Polynomial.C (coeffMod p n a * coeffMod q n b) * Polynomial.X ^ (a + b).val
  have hdvd2 : (Polynomial.X ^ n - 1 : Polynomial ℤ) ∣ p' * q' - R := by
    rw [hmul_sum]
    dsimp [R]
    simp_rw [← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun a _ => Finset.dvd_sum fun b _ => ?_
    rw [← mul_sub]
    exact dvd_mul_of_dvd_right (hX_cong a b) _
  rw [(dvd_X_pow_sub_one_sub_iff_coeffMod (p' * q') R hn).mp hdvd2 r]
  have hR_deg : R.degree < (Polynomial.X ^ n - 1 : Polynomial ℤ).degree := by
    rw [degree_X_pow_sub_one hn]
    refine (Polynomial.degree_sum_le _ _).trans_lt ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr fun a _ => ?_
    refine (Polynomial.degree_sum_le _ _).trans_lt ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr fun b _ => ?_
    refine (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt ?_
    exact WithBot.coe_lt_coe.mpr (a + b).isLt
  have hR_mod : R %ₘ (Polynomial.X ^ n - 1) = R :=
    (Polynomial.modByMonic_eq_self_iff hmon).mpr hR_deg
  rw [← coeff_modByMonic_X_pow_sub_one R hn r, hR_mod]
  dsimp [R]
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single (r - a)]
  · simp
  · intro b _ hb
    rw [ite_eq_right]
    intro h
    apply hb
    have hfin : a + b = r := Fin.ext h.symm
    exact eq_sub_of_add_eq' hfin
  · intro h
    exact absurd (Finset.mem_univ (r - a)) h

theorem coeffMod_sum_eq_of_lt {n : ℕ} (hn : 1 ≤ n) (f : Fin n → ℤ) (r : Fin n) :
    coeffMod (∑ a : Fin n, Polynomial.C (f a) * Polynomial.X ^ a.val) n r = f r := by
  have hmon : (Polynomial.X ^ n - 1 : Polynomial ℤ).Monic :=
    Polynomial.monic_X_pow_sub_C 1 (by omega : n ≠ 0)
  let p : Polynomial ℤ := ∑ a : Fin n, Polynomial.C (f a) * Polynomial.X ^ a.val
  have hp_deg : p.degree < (Polynomial.X ^ n - 1 : Polynomial ℤ).degree := by
    rw [degree_X_pow_sub_one hn]
    refine (Polynomial.degree_sum_le _ _).trans_lt ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr fun a _ => ?_
    refine (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt ?_
    exact WithBot.coe_lt_coe.mpr a.isLt
  rw [← coeff_modByMonic_X_pow_sub_one p hn r,
    (Polynomial.modByMonic_eq_self_iff hmon).mpr hp_deg]
  dsimp [p]
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single r]
  · simp
  · intro a _ ha
    rw [ite_eq_right]
    intro h
    exact ha (Fin.ext h.symm)
  · intro h
    exact absurd (Finset.mem_univ r) h

end ModularPolynomials

section FiberLemma

private theorem list_replicate_eq_of_mem_replicate {A : Type*} {w : List A} {a : A} {k : ℕ}
    (hpre : w <+: List.replicate k a) : w = List.replicate w.length a := by
  rcases hpre with ⟨s, hs⟩
  refine List.eq_replicate_iff.mpr ⟨rfl, fun x hx => ?_⟩
  have hx' : x ∈ List.replicate k a := hs ▸ List.mem_append_left s hx
  exact (List.mem_replicate.mp hx').2

private theorem list_replicate_eq_of_suffix_replicate {A : Type*} {w : List A} {a : A} {k : ℕ}
    (hsuf : w <:+ List.replicate k a) : w = List.replicate w.length a := by
  rcases hsuf with ⟨p, hp⟩
  refine List.eq_replicate_iff.mpr ⟨rfl, fun x hx => ?_⟩
  have hx' : x ∈ List.replicate k a := hp ▸ List.mem_append_right p hx
  exact (List.mem_replicate.mp hx').2

private theorem mem_takeWhile_imp {α : Type*} {p : α → Bool} {l : List α} {x : α}
    (hx : x ∈ l.takeWhile p) : p x = true := by
  induction l with
  | nil => simp at hx
  | cons a t ih =>
    rw [List.takeWhile_cons] at hx
    split_ifs at hx with ha
    · rcases List.mem_cons.mp hx with rfl | hxt
      · exact ha
      · exact ih hxt
    · simp at hx

private theorem flatten_replicate_replicate {A : Type*} (a b : ℕ) (x : A) :
    (List.replicate a (List.replicate b x)).flatten = List.replicate (a * b) x := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [List.replicate_succ, List.flatten_cons, ih, Nat.succ_mul, add_comm, List.replicate_add]

private theorem replicate_append_eq_replicate_append_iff {A : Type*} {u v : A} (huv : u ≠ v)
    {i₁ j₁ i₂ j₂ : ℕ} :
    List.replicate i₁ u ++ List.replicate j₁ v = List.replicate i₂ u ++ List.replicate j₂ v ↔
      i₁ = i₂ ∧ j₁ = j₂ := by
  classical
  constructor
  · intro h
    have hc_u := congrArg (List.count u) h
    have hc_v := congrArg (List.count v) h
    simp only [List.count_append, List.count_replicate] at hc_u hc_v
    have hvu : v ≠ u := huv.symm
    simp only [beq_self_eq_true, ↓reduceIte, beq_iff_eq, hvu, huv, add_zero, zero_add] at hc_u hc_v
    exact ⟨hc_u, hc_v⟩
  · rintro ⟨rfl, rfl⟩
    rfl

private theorem replicate_marker_eq_replicate_marker_iff {A : Type*} {u v h : A}
    (hhu : h ≠ u) {i₁ j₁ i₂ j₂ : ℕ} :
    List.replicate i₁ u ++ [h] ++ List.replicate j₁ v =
      List.replicate i₂ u ++ [h] ++ List.replicate j₂ v ↔ i₁ = i₂ ∧ j₁ = j₂ := by
  constructor
  · intro heq
    have hi : i₁ = i₂ := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hget := congrArg (fun l : List A => l[i₁]?) heq
        have hL : (List.replicate i₁ u ++ [h] ++ List.replicate j₁ v)[i₁]? = some h := by
          rw [List.append_assoc, List.getElem?_append_right (by simp)]
          simp
        have hR : (List.replicate i₂ u ++ [h] ++ List.replicate j₂ v)[i₁]? = some u := by
          rw [List.append_assoc, List.getElem?_append_left (by simp; omega),
            List.getElem?_replicate, ite_eq_left hlt]
        rw [hL, hR] at hget
        exact hhu (Option.some.inj hget)
      · have hget := congrArg (fun l : List A => l[i₂]?) heq
        have hL : (List.replicate i₁ u ++ [h] ++ List.replicate j₁ v)[i₂]? = some u := by
          rw [List.append_assoc, List.getElem?_append_left (by simp; omega),
            List.getElem?_replicate, ite_eq_left hgt]
        have hR : (List.replicate i₂ u ++ [h] ++ List.replicate j₂ v)[i₂]? = some h := by
          rw [List.append_assoc, List.getElem?_append_right (by simp)]
          simp
        rw [hL, hR] at hget
        exact hhu (Option.some.inj hget.symm)
    subst hi
    have heq' : [h] ++ List.replicate j₁ v = [h] ++ List.replicate j₂ v := by
      rw [List.append_assoc, List.append_assoc] at heq
      exact List.append_cancel_left heq
    have hj : j₁ = j₂ := by
      have := congrArg List.length heq'
      simpa using this
    exact ⟨rfl, hj⟩
  · rintro ⟨rfl, rfl⟩
    rfl

private theorem pure_power_of_wordMonoid_factors {A : Type*} {C : Set (List A)}
    (hC : IsCode C) {u : A} {n : ℕ} (hun : List.replicate n u ∈ C)
    (huniq : ∀ k, 1 ≤ k → List.replicate k u ∈ C → k = n)
    {ws : List (List A)} (hws : ∀ c ∈ ws, c ∈ C) {K : ℕ}
    (hflat : ws.flatten = List.replicate K u) :
    ∀ c ∈ ws, c = List.replicate n u := by
  let _ := hun
  intro c hc
  have hc_sub : ∀ x ∈ c, x = u := by
    intro x hx
    have hmem : x ∈ ws.flatten := List.mem_flatten.mpr ⟨c, hc, hx⟩
    rw [hflat] at hmem
    exact (List.mem_replicate.mp hmem).2
  have hc_rep : c = List.replicate c.length u :=
    List.eq_replicate_iff.mpr ⟨rfl, hc_sub⟩
  have hclen : 1 ≤ c.length := List.length_pos_iff.mpr (hC.ne_nil (hws c hc))
  have hcC : List.replicate c.length u ∈ C := hc_rep ▸ hws c hc
  rw [hc_rep, huniq c.length hclen hcC]

/-- Shared large-word star-identity collapse for `Q * C* * P = A*` at `u^I ++ mid ++ v^J`. -/
private theorem star_identity_word_collapse
    {A : Type*} [Fintype A] [DecidableEq A] {C : Set (List A)} (hC : IsMaximalCode C)
    {P Q : WordSeries A ℤ} (hPfin : (wsSupport P).Finite) (hQfin : (wsSupport Q).Finite)
    (hP0 : P [] = 1) (hQ0 : Q [] = 1)
    (heq : wsSub (wsChar C) wsOne = wsMul P (wsMul (wsSub (wsAlpha A) wsOne) Q))
    {u v : A} (mid : List A) {I J : ℕ}
    (hI : FPS.deg (⟨Q⟩ : FPS A ℤ) < I) (hJ : FPS.deg (⟨P⟩ : FPS A ℤ) < J) :
    (∑ i₁ ∈ Finset.range (FPS.deg (⟨Q⟩ : FPS A ℤ) + 1),
      ∑ j₃ ∈ Finset.range (FPS.deg (⟨P⟩ : FPS A ℤ) + 1),
        Q (List.replicate i₁ u) *
          (wsChar (WordMonoid C) : WordSeries A ℤ)
            (List.replicate (I - i₁) u ++ mid ++ List.replicate (J - j₃) v) *
          P (List.replicate j₃ v)) = 1 := by
  have hPQ0 : P [] * Q [] = 1 := by rw [hP0, hQ0, mul_one]
  have hstar := star_identity_of_factorization hC.isCode hPQ0 heq
  let dQ := FPS.deg (⟨Q⟩ : FPS A ℤ)
  let dP := FPS.deg (⟨P⟩ : FPS A ℤ)
  let W : List A := List.replicate I u ++ mid ++ List.replicate J v
  have huniv : wsMul Q (wsMul (wsChar (WordMonoid C) : WordSeries A ℤ) P) W = 1 := by
    rw [hstar, wsChar_mem (Set.mem_univ W)]
  have hlenW : W.length = I + mid.length + J := by
    simp only [W, List.length_append, List.length_replicate, add_assoc]
  rw [wsMul_apply, Fin.sum_univ_eq_sum_range
    (fun i => Q (W.take i) * wsMul (wsChar (WordMonoid C) : WordSeries A ℤ) P (W.drop i))] at huniv
  have hstep1 : (∑ i ∈ Finset.range (W.length + 1),
      Q (W.take i) * wsMul (wsChar (WordMonoid C) : WordSeries A ℤ) P (W.drop i)) =
      ∑ i₁ ∈ Finset.range (dQ + 1),
        Q (List.replicate i₁ u) *
          wsMul (wsChar (WordMonoid C) : WordSeries A ℤ) P (W.drop i₁) := by
    have hsplit : Finset.range (W.length + 1) =
        Finset.range (dQ + 1) ∪ (Finset.range (W.length + 1) \ Finset.range (dQ + 1)) :=
      (Finset.union_sdiff_of_subset (Finset.range_subset.mpr fun _ hx => by
        rw [Finset.mem_range, hlenW]; dsimp [dQ] at hx; omega)).symm
    rw [hsplit, Finset.sum_union Finset.sdiff_disjoint.symm]
    have hzero : (∑ i ∈ Finset.range (W.length + 1) \ Finset.range (dQ + 1),
        Q (W.take i) * wsMul (wsChar (WordMonoid C) : WordSeries A ℤ) P (W.drop i)) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      simp only [Finset.mem_sdiff, Finset.mem_range, not_lt] at hi
      have hlen_take : dQ < (W.take i).length := by
        rw [List.length_take_of_le (by omega)]
        omega
      have hQzero := FPS.coeff_eq_zero_of_deg_lt (F := ⟨Q⟩) hQfin hlen_take
      change Q (W.take i) = 0 at hQzero
      rw [hQzero, zero_mul]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun i₁ hi₁ => ?_
    have hi₁_lt : i₁ ≤ dQ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi₁)
    have htake_i₁ : W.take i₁ = List.replicate i₁ u := by
      dsimp [W]
      rw [List.append_assoc, List.take_append_of_le_length (by simp; omega),
        List.take_replicate, Nat.min_eq_left (by omega)]
    rw [htake_i₁]
  rw [hstep1] at huniv
  have hstep2 : ∀ i₁ ∈ Finset.range (dQ + 1),
      wsMul (wsChar (WordMonoid C) : WordSeries A ℤ) P (W.drop i₁) =
        ∑ j₃ ∈ Finset.range (dP + 1),
          (wsChar (WordMonoid C) : WordSeries A ℤ)
            (List.replicate (I - i₁) u ++ mid ++ List.replicate (J - j₃) v) *
            P (List.replicate j₃ v) := by
    intro i₁ hi₁
    have hi₁_le : i₁ ≤ dQ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi₁)
    have hdrop_i₁ : W.drop i₁ = List.replicate (I - i₁) u ++ mid ++ List.replicate J v := by
      dsimp [W]
      rw [List.append_assoc, List.drop_append_of_le_length (by simp; omega),
        List.drop_replicate, List.append_assoc]
    rw [hdrop_i₁, wsMul_apply]
    let Wi := List.replicate (I - i₁) u ++ mid ++ List.replicate J v
    change (∑ j : Fin (Wi.length + 1),
      (wsChar (WordMonoid C) : WordSeries A ℤ) (Wi.take j) * P (Wi.drop j)) = _
    rw [Fin.sum_univ_eq_sum_range (fun j =>
      (wsChar (WordMonoid C) : WordSeries A ℤ) (Wi.take j) * P (Wi.drop j))]
    have hL : Wi.length = (I - i₁) + mid.length + J := by
      dsimp [Wi]; simp only [List.length_append, List.length_replicate, add_assoc]
    have hle_L : dP ≤ Wi.length := by rw [hL]; omega
    rw [← Finset.sum_range_reflect (fun j =>
      (wsChar (WordMonoid C) : WordSeries A ℤ) (Wi.take j) * P (Wi.drop j)) (Wi.length + 1)]
    have hsplit : Finset.range (Wi.length + 1) =
        Finset.range (dP + 1) ∪ (Finset.range (Wi.length + 1) \ Finset.range (dP + 1)) :=
      (Finset.union_sdiff_of_subset (Finset.range_subset.mpr fun _ hx => by
        rw [Finset.mem_range, hL]; dsimp [dP] at hx; omega)).symm
    rw [hsplit, Finset.sum_union Finset.sdiff_disjoint.symm]
    have hzero : (∑ j ∈ Finset.range (Wi.length + 1) \ Finset.range (dP + 1),
        (wsChar (WordMonoid C) : WordSeries A ℤ) (Wi.take (Wi.length + 1 - 1 - j)) *
          P (Wi.drop (Wi.length + 1 - 1 - j))) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      simp only [Finset.mem_sdiff, Finset.mem_range, not_lt] at hj
      have hlen_drop : dP < (Wi.drop (Wi.length + 1 - 1 - j)).length := by
        rw [List.length_drop]
        omega
      have hPzero := FPS.coeff_eq_zero_of_deg_lt (F := ⟨P⟩) hPfin hlen_drop
      change P (Wi.drop (Wi.length + 1 - 1 - j)) = 0 at hPzero
      rw [hPzero, mul_zero]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun j₃ hj₃ => ?_
    have hj₃_le : j₃ ≤ dP := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj₃)
    have hidx : Wi.length + 1 - 1 - j₃ = Wi.length - j₃ := by omega
    rw [hidx]
    have hpref_len : (List.replicate (I - i₁) u ++ mid).length + (J - j₃) = Wi.length - j₃ := by
      simp only [List.length_append, List.length_replicate, hL]
      omega
    have htake_eq : Wi.take (Wi.length - j₃) =
        List.replicate (I - i₁) u ++ mid ++ List.replicate (J - j₃) v := by
      dsimp [Wi]
      rw [← hpref_len, List.take_append, List.take_of_length_le (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left, List.take_replicate, Nat.min_eq_left (by omega)]
    have hdrop_eq : Wi.drop (Wi.length - j₃) = List.replicate j₃ v := by
      dsimp [Wi]
      rw [← hpref_len, List.drop_append,
        List.drop_eq_nil_of_le (Nat.le_add_right _ _), List.nil_append,
        Nat.add_sub_cancel_left, List.drop_replicate]
      congr 1
      omega
    rw [htake_eq, hdrop_eq]
  rw [← huniv]
  refine Finset.sum_congr rfl fun i₁ hi₁ => ?_
  rw [hstep2 i₁ hi₁, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j₃ _ => ?_
  ring

private theorem collapse_to_modular_conv
    {A : Type*} {P Q : WordSeries A ℤ} (hPfin : (wsSupport P).Finite) (hQfin : (wsSupport Q).Finite)
    {u v : A} {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (F_set : Finset (Fin n × Fin m)) (r : Fin n) (s : Fin m) :
    (∑ i₁ ∈ Finset.range (FPS.deg (⟨Q⟩ : FPS A ℤ) + 1),
      ∑ j₃ ∈ Finset.range (FPS.deg (⟨P⟩ : FPS A ℤ) + 1),
        Q (List.replicate i₁ u) *
          (if (r - ⟨i₁ % n, Nat.mod_lt i₁ hn⟩, s - ⟨j₃ % m, Nat.mod_lt j₃ hm⟩) ∈ F_set
           then (1 : ℤ) else 0) *
          P (List.replicate j₃ v)) =
      ∑ a : Fin n, ∑ b : Fin m,
        coeffMod (wsEvalUnivariate u hQfin) n a *
          (if (r - a, s - b) ∈ F_set then (1 : ℤ) else 0) *
          coeffMod (wsEvalUnivariate v hPfin) m b := by
  have : NeZero n := ⟨by omega⟩
  have : NeZero m := ⟨by omega⟩
  let dQ := FPS.deg (⟨Q⟩ : FPS A ℤ)
  let dP := FPS.deg (⟨P⟩ : FPS A ℤ)
  have hQmod : ∀ a : Fin n,
      coeffMod (wsEvalUnivariate u hQfin) n a =
        ∑ i ∈ (Finset.range (dQ + 1)).filter (fun i => i % n = a.val), Q (List.replicate i u) :=
    fun a => coeffMod_wsEvalUnivariate u hQfin (le_refl dQ) a
  have hPmod : ∀ b : Fin m,
      coeffMod (wsEvalUnivariate v hPfin) m b =
        ∑ j ∈ (Finset.range (dP + 1)).filter (fun j => j % m = b.val), P (List.replicate j v) :=
    fun b => coeffMod_wsEvalUnivariate v hPfin (le_refl dP) b
  have hL : ∀ i₁ j₃ : ℕ,
      Q (List.replicate i₁ u) *
        (if (r - ⟨i₁ % n, Nat.mod_lt i₁ hn⟩, s - ⟨j₃ % m, Nat.mod_lt j₃ hm⟩) ∈ F_set
         then (1 : ℤ) else 0) * P (List.replicate j₃ v) =
      ∑ a : Fin n, ∑ b : Fin m,
        (if i₁ % n = a.val then Q (List.replicate i₁ u) else 0) *
          (if (r - a, s - b) ∈ F_set then (1 : ℤ) else 0) *
          (if j₃ % m = b.val then P (List.replicate j₃ v) else 0) := by
    intro i₁ j₃
    rw [Finset.sum_eq_single (⟨i₁ % n, Nat.mod_lt i₁ hn⟩ : Fin n)]
    · rw [Finset.sum_eq_single (⟨j₃ % m, Nat.mod_lt j₃ hm⟩ : Fin m)]
      · simp
      · intro b _ hb
        have hne : j₃ % m ≠ b.val := fun h => hb (Fin.ext h.symm)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro a _ ha
      refine Finset.sum_eq_zero fun b _ => ?_
      have hne : i₁ % n ≠ a.val := fun h => ha (Fin.ext h.symm)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  calc
    (∑ i₁ ∈ Finset.range (dQ + 1), ∑ j₃ ∈ Finset.range (dP + 1),
        Q (List.replicate i₁ u) *
          (if (r - ⟨i₁ % n, Nat.mod_lt i₁ hn⟩, s - ⟨j₃ % m, Nat.mod_lt j₃ hm⟩) ∈ F_set
           then (1 : ℤ) else 0) *
          P (List.replicate j₃ v))
        = ∑ i₁ ∈ Finset.range (dQ + 1), ∑ j₃ ∈ Finset.range (dP + 1),
            ∑ a : Fin n, ∑ b : Fin m,
              (if i₁ % n = a.val then Q (List.replicate i₁ u) else 0) *
                (if (r - a, s - b) ∈ F_set then (1 : ℤ) else 0) *
                (if j₃ % m = b.val then P (List.replicate j₃ v) else 0) := by
      refine Finset.sum_congr rfl fun i₁ _ => Finset.sum_congr rfl fun j₃ _ => hL i₁ j₃
    _ = ∑ a : Fin n, ∑ b : Fin m,
          ∑ i₁ ∈ Finset.range (dQ + 1), ∑ j₃ ∈ Finset.range (dP + 1),
            (if i₁ % n = a.val then Q (List.replicate i₁ u) else 0) *
              (if (r - a, s - b) ∈ F_set then (1 : ℤ) else 0) *
              (if j₃ % m = b.val then P (List.replicate j₃ v) else 0) := by
      calc
        (∑ i₁ ∈ Finset.range (dQ + 1), ∑ j₃ ∈ Finset.range (dP + 1), ∑ a : Fin n, ∑ b : Fin m,
            (if i₁ % n = a.val then Q (List.replicate i₁ u) else 0) *
              (if (r - a, s - b) ∈ F_set then (1 : ℤ) else 0) *
              (if j₃ % m = b.val then P (List.replicate j₃ v) else 0))
            = ∑ i₁ ∈ Finset.range (dQ + 1), ∑ a : Fin n, ∑ j₃ ∈ Finset.range (dP + 1), ∑ b : Fin m,
                (if i₁ % n = a.val then Q (List.replicate i₁ u) else 0) *
                  (if (r - a, s - b) ∈ F_set then (1 : ℤ) else 0) *
                  (if j₃ % m = b.val then P (List.replicate j₃ v) else 0) := by
          refine Finset.sum_congr rfl fun i₁ _ => Finset.sum_comm
        _ = ∑ a : Fin n, ∑ i₁ ∈ Finset.range (dQ + 1), ∑ j₃ ∈ Finset.range (dP + 1), ∑ b : Fin m,
              (if i₁ % n = a.val then Q (List.replicate i₁ u) else 0) *
                (if (r - a, s - b) ∈ F_set then (1 : ℤ) else 0) *
                (if j₃ % m = b.val then P (List.replicate j₃ v) else 0) := Finset.sum_comm
        _ = ∑ a : Fin n, ∑ b : Fin m, ∑ i₁ ∈ Finset.range (dQ + 1), ∑ j₃ ∈ Finset.range (dP + 1),
              (if i₁ % n = a.val then Q (List.replicate i₁ u) else 0) *
                (if (r - a, s - b) ∈ F_set then (1 : ℤ) else 0) *
                (if j₃ % m = b.val then P (List.replicate j₃ v) else 0) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          trans (∑ i₁ ∈ Finset.range (dQ + 1), ∑ b : Fin m, ∑ j₃ ∈ Finset.range (dP + 1),
              (if i₁ % n = a.val then Q (List.replicate i₁ u) else 0) *
                (if (r - a, s - b) ∈ F_set then (1 : ℤ) else 0) *
                (if j₃ % m = b.val then P (List.replicate j₃ v) else 0))
          · refine Finset.sum_congr rfl fun i₁ _ => Finset.sum_comm
          · exact Finset.sum_comm
    _ = ∑ a : Fin n, ∑ b : Fin m,
          coeffMod (wsEvalUnivariate u hQfin) n a *
            (if (r - a, s - b) ∈ F_set then (1 : ℤ) else 0) *
            coeffMod (wsEvalUnivariate v hPfin) m b := by
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [hQmod a, hPmod b, Finset.sum_filter, Finset.sum_filter]
      simp_rw [Finset.sum_mul, Finset.mul_sum]

private theorem fin_sub_mod_eq {n : ℕ} (hn : 1 ≤ n) (r : Fin n) {I i₁ : ℕ}
    (hi₁ : i₁ ≤ I) (hI : I % n = r.val) :
    (⟨(I - i₁) % n, Nat.mod_lt (I - i₁) hn⟩ : Fin n) = r - ⟨i₁ % n, Nat.mod_lt i₁ hn⟩ := by
  have : NeZero n := ⟨by omega⟩
  apply eq_sub_of_add_eq
  ext
  simp only [Fin.val_add, Nat.add_mod_mod, Nat.mod_add_mod, Nat.sub_add_cancel hi₁, hI]

/-- The set of residue pairs `(i % n, j % m)` of codewords `u^i ++ [h] ++ v^j ∈ C`. -/
noncomputable def markerFiberSet {A : Type*} (C : Set (List A)) (hCfin : C.Finite)
    (u v h : A) (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) : Finset (Fin n × Fin m) :=
  let _ := Classical.propDecidable
  let M := hCfin.toFinset.sup List.length
  (((Finset.range (M + 1)) ×ˢ (Finset.range (M + 1))).filter
    (fun ij : ℕ × ℕ => List.replicate ij.1 u ++ [h] ++ List.replicate ij.2 v ∈ C)).image
    (fun ij : ℕ × ℕ => (⟨ij.1 % n, Nat.mod_lt _ hn⟩, ⟨ij.2 % m, Nat.mod_lt _ hm⟩))

theorem mem_markerFiberSet {A : Type*} {C : Set (List A)} (hCfin : C.Finite)
    {u v h : A} {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (r : Fin n) (s : Fin m) :
    (r, s) ∈ markerFiberSet C hCfin u v h n m hn hm ↔
      ∃ i j : ℕ, List.replicate i u ++ [h] ++ List.replicate j v ∈ C ∧
        i % n = r.val ∧ j % m = s.val := by
  classical
  dsimp [markerFiberSet]
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
    Prod.mk.injEq, Fin.ext_iff]
  constructor
  · rintro ⟨⟨i, j⟩, ⟨_, hwC⟩, hir, hjs⟩
    exact ⟨i, j, hwC, hir, hjs⟩
  · rintro ⟨i, j, hwC, hir, hjs⟩
    have hmem : List.replicate i u ++ [h] ++ List.replicate j v ∈ hCfin.toFinset :=
      hCfin.mem_toFinset.mpr hwC
    have hlen := Finset.le_sup (f := List.length) hmem
    simp only [List.length_append, List.length_replicate, List.length_singleton] at hlen
    exact ⟨(i, j), ⟨⟨by omega, by omega⟩, hwC⟩, hir, hjs⟩

/-- **Lemma 1, Marker Form (a)**: Residue uniqueness for codewords `u^i h v^j ∈ C`. -/
theorem lemma_1_fiber_marker_unique
    {A : Type*} {C : Set (List A)} (hC : IsCode C)
    {u v h : A} (hhu : h ≠ u) (hhv : h ≠ v)
    {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hun : List.replicate n u ∈ C) (hvm : List.replicate m v ∈ C)
    {i₁ j₁ i₂ j₂ : ℕ}
    (hw₁ : List.replicate i₁ u ++ [h] ++ List.replicate j₁ v ∈ C)
    (hw₂ : List.replicate i₂ u ++ [h] ++ List.replicate j₂ v ∈ C)
    (hi : i₁ % n = i₂ % n) (hj : j₁ % m = j₂ % m) :
    i₁ = i₂ ∧ j₁ = j₂ := by
  let _ := hn
  let _ := hm
  let w₁ := List.replicate i₁ u ++ [h] ++ List.replicate j₁ v
  let w₂ := List.replicate i₂ u ++ [h] ++ List.replicate j₂ v
  let L₁ : List (List A) :=
    List.replicate (i₂ / n) (List.replicate n u) ++ [w₁] ++
      List.replicate (j₂ / m) (List.replicate m v)
  let L₂ : List (List A) :=
    List.replicate (i₁ / n) (List.replicate n u) ++ [w₂] ++
      List.replicate (j₁ / m) (List.replicate m v)
  have hL₁ : ∀ x ∈ L₁, x ∈ C := by
    intro x hx
    simp only [L₁, List.mem_append, List.mem_replicate, List.mem_singleton] at hx
    rcases hx with (⟨_, rfl⟩ | rfl) | ⟨_, rfl⟩
    · exact hun
    · exact hw₁
    · exact hvm
  have hL₂ : ∀ x ∈ L₂, x ∈ C := by
    intro x hx
    simp only [L₂, List.mem_append, List.mem_replicate, List.mem_singleton] at hx
    rcases hx with (⟨_, rfl⟩ | rfl) | ⟨_, rfl⟩
    · exact hun
    · exact hw₂
    · exact hvm
  have hflat : L₁.flatten = L₂.flatten := by
    have hi_eq : (i₂ / n) * n + i₁ = (i₁ / n) * n + i₂ := by
      have h1 := Nat.div_add_mod i₁ n
      have h2 := Nat.div_add_mod i₂ n
      rw [mul_comm n (i₁ / n)] at h1
      rw [mul_comm n (i₂ / n)] at h2
      omega
    have hj_eq : j₁ + (j₂ / m) * m = j₂ + (j₁ / m) * m := by
      have h1 := Nat.div_add_mod j₁ m
      have h2 := Nat.div_add_mod j₂ m
      rw [mul_comm m (j₁ / m)] at h1
      rw [mul_comm m (j₂ / m)] at h2
      omega
    dsimp [L₁, L₂, w₁, w₂]
    simp only [List.flatten_append, List.flatten_singleton, flatten_replicate_replicate]
    calc
      List.replicate (i₂ / n * n) u ++ (List.replicate i₁ u ++ [h] ++ List.replicate j₁ v) ++
          List.replicate (j₂ / m * m) v
          = (List.replicate (i₂ / n * n) u ++ List.replicate i₁ u) ++ [h] ++
              (List.replicate j₁ v ++ List.replicate (j₂ / m * m) v) := by
        simp only [List.append_assoc]
      _ = List.replicate (i₂ / n * n + i₁) u ++ [h] ++
            List.replicate (j₁ + j₂ / m * m) v := by
        rw [List.replicate_add, List.replicate_add]
      _ = List.replicate (i₁ / n * n + i₂) u ++ [h] ++
            List.replicate (j₂ + j₁ / m * m) v := by
        rw [hi_eq, hj_eq]
      _ = (List.replicate (i₁ / n * n) u ++ List.replicate i₂ u) ++ [h] ++
            (List.replicate j₂ v ++ List.replicate (j₁ / m * m) v) := by
        rw [List.replicate_add, List.replicate_add]
      _ = List.replicate (i₁ / n * n) u ++ (List.replicate i₂ u ++ [h] ++ List.replicate j₂ v) ++
            List.replicate (j₁ / m * m) v := by
        simp only [List.append_assoc]
  have hL_eq : L₁ = L₂ := hC.unique hL₁ hL₂ hflat
  have hw₁_mem : w₁ ∈ L₂ := by
    rw [← hL_eq]
    simp [L₁]
  simp only [L₂, List.mem_append, List.mem_replicate, List.mem_singleton] at hw₁_mem
  have hw₁_ne_u : w₁ ≠ List.replicate n u := by
    intro heq
    have hmem : h ∈ List.replicate n u := by
      rw [← heq]
      simp [w₁]
    exact hhu (List.mem_replicate.mp hmem).2
  have hw₁_ne_v : w₁ ≠ List.replicate m v := by
    intro heq
    have hmem : h ∈ List.replicate m v := by
      rw [← heq]
      simp [w₁]
    exact hhv (List.mem_replicate.mp hmem).2
  have hw₁_eq_w₂ : w₁ = w₂ := by
    rcases hw₁_mem with (⟨_, h1⟩ | h1) | ⟨_, h1⟩
    · exact absurd h1 hw₁_ne_u
    · exact h1
    · exact absurd h1 hw₁_ne_v
  exact (replicate_marker_eq_replicate_marker_iff hhu).mp hw₁_eq_w₂

/-- **Lemma 1, Marker Form (b)**: Cyclic convolution identity over `Fin n × Fin m`. -/
theorem lemma_1_fiber_marker_conv
    {A : Type*} [Fintype A] [DecidableEq A] {C : Set (List A)}
    (hC : IsMaximalCode C) (hCfin : C.Finite)
    {P Q : WordSeries A ℤ} (hPfin : (wsSupport P).Finite) (hQfin : (wsSupport Q).Finite)
    (hP0 : P [] = 1) (hQ0 : Q [] = 1)
    (heq : wsSub (wsChar C) wsOne = wsMul P (wsMul (wsSub (wsAlpha A) wsOne) Q))
    {u v h : A} (hhu : h ≠ u) (hhv : h ≠ v)
    {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hun : List.replicate n u ∈ C) (hvm : List.replicate m v ∈ C)
    (r : Fin n) (s : Fin m) :
    (∑ a : Fin n, ∑ b : Fin m,
      coeffMod (wsEvalUnivariate u hQfin) n a *
        (if (r - a, s - b) ∈ markerFiberSet C hCfin u v h n m hn hm then (1 : ℤ) else 0) *
        coeffMod (wsEvalUnivariate v hPfin) m b) = 1 := by
  let M_C := hCfin.toFinset.sup List.length
  let dQ := FPS.deg (⟨Q⟩ : FPS A ℤ)
  let dP := FPS.deg (⟨P⟩ : FPS A ℤ)
  let I := (dQ + M_C + 1) * n + r.val
  let J := (dP + M_C + 1) * m + s.val
  have hI_gt : dQ + M_C < I := by
    have hmul : dQ + M_C + 1 ≤ (dQ + M_C + 1) * n := Nat.le_mul_of_pos_right _ hn
    dsimp [I]; omega
  have hJ_gt : dP + M_C < J := by
    have hmul : dP + M_C + 1 ≤ (dP + M_C + 1) * m := Nat.le_mul_of_pos_right _ hm
    dsimp [J]; omega
  have hI_mod : I % n = r.val := by
    dsimp [I]
    rw [mul_comm (dQ + M_C + 1) n, Nat.mul_add_mod]
    exact Nat.mod_eq_of_lt r.isLt
  have hJ_mod : J % m = s.val := by
    dsimp [J]
    rw [mul_comm (dP + M_C + 1) m, Nat.mul_add_mod]
    exact Nat.mod_eq_of_lt s.isLt
  have hcol := star_identity_word_collapse hC hPfin hQfin hP0 hQ0 heq (u := u) (v := v) [h]
    (by omega : dQ < I) (by omega : dP < J)
  obtain ⟨_, _, huniq_u⟩ := exists_unique_pure_power hC hCfin u
  obtain ⟨_, _, huniq_v⟩ := exists_unique_pure_power hC hCfin v
  have huniq_u' : ∀ k, 1 ≤ k → List.replicate k u ∈ C → k = n := fun k hk1 hkC =>
    (huniq_u k ⟨hk1, hkC⟩).trans (huniq_u n ⟨hn, hun⟩).symm
  have huniq_v' : ∀ k, 1 ≤ k → List.replicate k v ∈ C → k = m := fun k hk1 hkC =>
    (huniq_v k ⟨hk1, hkC⟩).trans (huniq_v m ⟨hm, hvm⟩).symm
  have hchar_iff : ∀ i₁ ∈ Finset.range (dQ + 1), ∀ j₃ ∈ Finset.range (dP + 1),
      (wsChar (WordMonoid C) : WordSeries A ℤ)
        (List.replicate (I - i₁) u ++ [h] ++ List.replicate (J - j₃) v) =
      if (r - ⟨i₁ % n, Nat.mod_lt i₁ hn⟩, s - ⟨j₃ % m, Nat.mod_lt j₃ hm⟩) ∈
          markerFiberSet C hCfin u v h n m hn hm then (1 : ℤ) else 0 := by
    intro i₁ hi₁ j₃ hj₃
    have hi₁_le : i₁ ≤ dQ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi₁)
    have hj₃_le : j₃ ≤ dP := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj₃)
    set I' := I - i₁
    set J' := J - j₃
    have hI'_gt : M_C < I' := by omega
    have hJ'_gt : M_C < J' := by omega
    have hr_sub : (⟨I' % n, Nat.mod_lt I' hn⟩ : Fin n) = r - ⟨i₁ % n, Nat.mod_lt i₁ hn⟩ :=
      fin_sub_mod_eq hn r (by omega) hI_mod
    have hs_sub : (⟨J' % m, Nat.mod_lt J' hm⟩ : Fin m) = s - ⟨j₃ % m, Nat.mod_lt j₃ hm⟩ :=
      fin_sub_mod_eq hm s (by omega) hJ_mod
    have hmem_iff : List.replicate I' u ++ [h] ++ List.replicate J' v ∈ WordMonoid C ↔
        (r - ⟨i₁ % n, Nat.mod_lt i₁ hn⟩, s - ⟨j₃ % m, Nat.mod_lt j₃ hm⟩) ∈
          markerFiberSet C hCfin u v h n m hn hm := by
      rw [← hr_sub, ← hs_sub, mem_markerFiberSet]
      constructor
      · rintro ⟨ws, hws, hflat⟩
        have hh_mem : h ∈ ws.flatten := by
          rw [hflat]
          simp
        obtain ⟨c, hc_mem, hhc⟩ := List.mem_flatten.mp hh_mem
        obtain ⟨ws₁, ws₂, hws_eq⟩ := List.append_of_mem hc_mem
        have hflat_split : ws₁.flatten ++ c ++ ws₂.flatten =
            List.replicate I' u ++ [h] ++ List.replicate J' v := by
          rw [← hflat, hws_eq]
          simp [List.flatten_append, List.append_assoc]
        have hcount_rhs : List.count h (List.replicate I' u ++ [h] ++ List.replicate J' v) = 1 := by
          simp only [List.count_append, List.count_replicate, List.count_singleton]
          have h1 : (u == h) = false := beq_false_of_ne hhu.symm
          have h2 : (v == h) = false := beq_false_of_ne hhv.symm
          simp [h1, h2]
        have hcount_lhs := congrArg (List.count h) hflat_split
        rw [hcount_rhs] at hcount_lhs
        simp only [List.count_append] at hcount_lhs
        have hhc_pos : 1 ≤ List.count h c := List.count_pos_iff.mpr hhc
        have hcnt₁ : List.count h ws₁.flatten = 0 := by omega
        have hcnt₂ : List.count h ws₂.flatten = 0 := by omega
        have hhn₁ : h ∉ ws₁.flatten := List.count_eq_zero.mp hcnt₁
        have hhn₂ : h ∉ ws₂.flatten := List.count_eq_zero.mp hcnt₂
        have hlen₁ : ws₁.flatten.length ≤ I' := by
          by_contra hgt
          have hlt : I' < ws₁.flatten.length := Nat.lt_of_not_ge hgt
          have hget := congrArg (fun l : List A => l[I']?) hflat_split
          have hL : (ws₁.flatten ++ c ++ ws₂.flatten)[I']? = some ws₁.flatten[I'] := by
            rw [List.append_assoc, List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt]
          have hR : (List.replicate I' u ++ [h] ++ List.replicate J' v)[I']? = some h := by
            rw [List.append_assoc, List.getElem?_append_right (by simp)]
            simp
          rw [hL, hR] at hget
          have heq_h : ws₁.flatten[I'] = h := Option.some.inj hget
          exact hhn₁ (heq_h ▸ List.getElem_mem hlt)
        have hlen₂ : ws₂.flatten.length ≤ J' := by
          by_contra hgt
          have hlt : J' < ws₂.flatten.length := Nat.lt_of_not_ge hgt
          have htot := congrArg List.length hflat_split
          simp only [List.length_append, List.length_replicate, List.length_singleton] at htot
          let idx := ws₁.flatten.length + c.length + (ws₂.flatten.length - (J' + 1))
          have hidx_eq : idx = I' := by omega
          have hsub_lt : ws₂.flatten.length - (J' + 1) < ws₂.flatten.length := by omega
          have hget := congrArg (fun l : List A => l[idx]?) hflat_split
          have hL : (ws₁.flatten ++ c ++ ws₂.flatten)[idx]? =
              some ws₂.flatten[ws₂.flatten.length - (J' + 1)] := by
            rw [List.getElem?_append_right (by dsimp [idx]; simp only [List.length_append]; omega)]
            have hsub : idx - (ws₁.flatten ++ c).length = ws₂.flatten.length - (J' + 1) := by
              simp [idx, List.length_append]
            rw [hsub, List.getElem?_eq_getElem hsub_lt]
          have hR : (List.replicate I' u ++ [h] ++ List.replicate J' v)[idx]? = some h := by
            rw [hidx_eq, List.append_assoc, List.getElem?_append_right (by simp)]
            simp
          rw [hL, hR] at hget
          have heq_h : ws₂.flatten[ws₂.flatten.length - (J' + 1)] = h := Option.some.inj hget
          exact hhn₂ (heq_h ▸ List.getElem_mem hsub_lt)
        have hws₁_rep : ws₁.flatten = List.replicate ws₁.flatten.length u := by
          apply list_replicate_eq_of_mem_replicate (k := I')
          have htake := congrArg (List.take ws₁.flatten.length) hflat_split
          rw [List.append_assoc, List.take_left, List.append_assoc,
            List.take_append_of_le_length (by simp only [List.length_replicate]; exact hlen₁)] at htake
          rw [htake]
          exact List.take_prefix _ _
        have hws₂_rep : ws₂.flatten = List.replicate ws₂.flatten.length v := by
          apply list_replicate_eq_of_suffix_replicate (k := J')
          have htot := congrArg List.length hflat_split
          simp only [List.length_append, List.length_replicate, List.length_singleton] at htot
          have hdrop := congrArg (List.drop (ws₁.flatten.length + c.length)) hflat_split
          have hL : (ws₁.flatten ++ c ++ ws₂.flatten).drop (ws₁.flatten.length + c.length) =
              ws₂.flatten := by
            rw [← List.length_append, List.drop_left]
          rw [hL] at hdrop
          have hge : (List.replicate I' u ++ [h]).length ≤ ws₁.flatten.length + c.length := by
            simp only [List.length_append, List.length_replicate, List.length_singleton]
            omega
          rw [List.drop_append, List.drop_eq_nil_of_le hge, List.nil_append] at hdrop
          rw [hdrop]
          exact List.drop_suffix _ _
        have hws₁C : ∀ x ∈ ws₁, x ∈ C := fun x hx => hws x (hws_eq ▸ by simp [hx])
        have hws₂C : ∀ x ∈ ws₂, x ∈ C := fun x hx => hws x (hws_eq ▸ by simp [hx])
        have hws₁_eq := pure_power_of_wordMonoid_factors hC.isCode hun huniq_u' hws₁C hws₁_rep
        have hws₂_eq := pure_power_of_wordMonoid_factors hC.isCode hvm huniq_v' hws₂C hws₂_rep
        have hlen₁_mul : ws₁.flatten.length = ws₁.length * n := by
          have hrep : ws₁ = List.replicate ws₁.length (List.replicate n u) :=
            List.eq_replicate_iff.mpr ⟨rfl, hws₁_eq⟩
          conv_lhs => rw [hrep, flatten_replicate_replicate]
          simp
        have hlen₂_mul : ws₂.flatten.length = ws₂.length * m := by
          have hrep : ws₂ = List.replicate ws₂.length (List.replicate m v) :=
            List.eq_replicate_iff.mpr ⟨rfl, hws₂_eq⟩
          conv_lhs => rw [hrep, flatten_replicate_replicate]
          simp
        let i₀ := I' - ws₁.length * n
        let j₀ := J' - ws₂.length * m
        have hc_eq : c = List.replicate i₀ u ++ [h] ++ List.replicate j₀ v := by
          have h1 : ws₁.flatten.length + i₀ = I' := by omega
          have h2 : j₀ + ws₂.flatten.length = J' := by omega
          have hflat2 : ws₁.flatten ++ c ++ ws₂.flatten =
              ws₁.flatten ++ (List.replicate i₀ u ++ [h] ++ List.replicate j₀ v) ++ ws₂.flatten := by
            rw [hflat_split]
            conv_lhs =>
              rw [← h1, List.replicate_add, ← h2, List.replicate_add]
            rw [← hws₁_rep, ← hws₂_rep]
            simp only [List.append_assoc]
          have h3 := List.append_cancel_right hflat2
          exact List.append_cancel_left h3
        have hcC : c ∈ C := hws c (hws_eq ▸ by simp)
        refine ⟨i₀, j₀, hc_eq ▸ hcC, ?_, ?_⟩
        · have : ws₁.length * n + i₀ = I' := by omega
          rw [← this, add_comm]
          simp [Nat.add_mul_mod_self_right]
        · have : j₀ + ws₂.length * m = J' := by omega
          rw [← this]
          simp [Nat.add_mul_mod_self_right]
      · rintro ⟨i₀, j₀, hcC, hi₀, hj₀⟩
        have hmem : List.replicate i₀ u ++ [h] ++ List.replicate j₀ v ∈ hCfin.toFinset :=
          hCfin.mem_toFinset.mpr hcC
        have hlen := Finset.le_sup (f := List.length) hmem
        simp only [List.length_append, List.length_replicate, List.length_singleton] at hlen
        have hi₀_le : i₀ ≤ I' := by omega
        have hj₀_le : j₀ ≤ J' := by omega
        have hi₀_mod : i₀ % n = I' % n := by simpa using hi₀
        have hj₀_mod : j₀ % m = J' % m := by simpa using hj₀
        have hdvd_i : n ∣ I' - i₀ := by
          refine ⟨I' / n - i₀ / n, ?_⟩
          have h1 := Nat.div_add_mod I' n
          have h2 := Nat.div_add_mod i₀ n
          rw [Nat.mul_sub_left_distrib]
          omega
        have hdvd_j : m ∣ J' - j₀ := by
          refine ⟨J' / m - j₀ / m, ?_⟩
          have h1 := Nat.div_add_mod J' m
          have h2 := Nat.div_add_mod j₀ m
          rw [Nat.mul_sub_left_distrib]
          omega
        rcases hdvd_i with ⟨a, ha⟩
        rcases hdvd_j with ⟨b, hb⟩
        refine ⟨List.replicate a (List.replicate n u) ++
            [List.replicate i₀ u ++ [h] ++ List.replicate j₀ v] ++
            List.replicate b (List.replicate m v), ?_, ?_⟩
        · intro x hx
          simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at hx
          rcases hx with (⟨_, rfl⟩ | rfl) | ⟨_, rfl⟩
          · exact hun
          · exact hcC
          · exact hvm
        · simp only [List.flatten_append, List.flatten_singleton, flatten_replicate_replicate]
          have ha' : a * n + i₀ = I' := by rw [mul_comm]; omega
          have hb' : j₀ + b * m = J' := by rw [mul_comm]; omega
          calc
            List.replicate (a * n) u ++ (List.replicate i₀ u ++ [h] ++ List.replicate j₀ v) ++
                List.replicate (b * m) v
                = (List.replicate (a * n) u ++ List.replicate i₀ u) ++ [h] ++
                    (List.replicate j₀ v ++ List.replicate (b * m) v) := by
              simp only [List.append_assoc]
            _ = List.replicate I' u ++ [h] ++ List.replicate J' v := by
              rw [← List.replicate_add, ha', ← List.replicate_add, hb']
    by_cases hmem : List.replicate I' u ++ [h] ++ List.replicate J' v ∈ WordMonoid C
    · rw [wsChar_mem hmem, ite_eq_left (hmem_iff.mp hmem)]
    · rw [wsChar_not_mem hmem, ite_eq_right (fun h => hmem (hmem_iff.mpr h))]
  have hconv : (∑ i₁ ∈ Finset.range (dQ + 1), ∑ j₃ ∈ Finset.range (dP + 1),
      Q (List.replicate i₁ u) *
        (if (r - ⟨i₁ % n, Nat.mod_lt i₁ hn⟩, s - ⟨j₃ % m, Nat.mod_lt j₃ hm⟩) ∈
            markerFiberSet C hCfin u v h n m hn hm then (1 : ℤ) else 0) *
        P (List.replicate j₃ v)) = 1 := by
    conv_rhs => rw [← hcol]
    refine Finset.sum_congr rfl fun i₁ hi₁ => Finset.sum_congr rfl fun j₃ hj₃ => ?_
    rw [hchar_iff i₁ hi₁ j₃ hj₃]
  rw [← collapse_to_modular_conv hPfin hQfin hn hm _ r s]
  exact hconv

/-- The set of residue pairs `{(0, 0)} ∪ {(i % n, j % m) | i > 0, j > 0, u^i v^j ∈ C}`
for the marker-free form of Lemma 1. -/
noncomputable def nomarkerFiberSet {A : Type*} (C : Set (List A)) (hCfin : C.Finite)
    (u v : A) (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) : Finset (Fin n × Fin m) :=
  let _ := Classical.propDecidable
  let M := hCfin.toFinset.sup List.length
  insert (⟨0, hn⟩, ⟨0, hm⟩)
    ((((Finset.range (M + 1)) ×ˢ (Finset.range (M + 1))).filter
      (fun ij : ℕ × ℕ => 0 < ij.1 ∧ 0 < ij.2 ∧
        List.replicate ij.1 u ++ List.replicate ij.2 v ∈ C)).image
      (fun ij : ℕ × ℕ => (⟨ij.1 % n, Nat.mod_lt _ hn⟩, ⟨ij.2 % m, Nat.mod_lt _ hm⟩)))

theorem mem_nomarkerFiberSet {A : Type*} {C : Set (List A)} (hCfin : C.Finite)
    {u v : A} {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (r : Fin n) (s : Fin m) :
    (r, s) ∈ nomarkerFiberSet C hCfin u v n m hn hm ↔
      (r.val = 0 ∧ s.val = 0) ∨
        ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ List.replicate i u ++ List.replicate j v ∈ C ∧
          i % n = r.val ∧ j % m = s.val := by
  classical
  dsimp [nomarkerFiberSet]
  simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
    Finset.mem_range, Prod.mk.injEq, Fin.ext_iff]
  constructor
  · rintro (⟨hr, hs⟩ | ⟨⟨i, j⟩, ⟨_, hi, hj, hwC⟩, hir, hjs⟩)
    · exact Or.inl ⟨hr, hs⟩
    · exact Or.inr ⟨i, j, hi, hj, hwC, hir, hjs⟩
  · rintro (⟨hr, hs⟩ | ⟨i, j, hi, hj, hwC, hir, hjs⟩)
    · exact Or.inl ⟨hr, hs⟩
    · have hmem : List.replicate i u ++ List.replicate j v ∈ hCfin.toFinset :=
        hCfin.mem_toFinset.mpr hwC
      have hlen := Finset.le_sup (f := List.length) hmem
      simp only [List.length_append, List.length_replicate] at hlen
      exact Or.inr ⟨(i, j), ⟨⟨by omega, by omega⟩, hi, hj, hwC⟩, hir, hjs⟩

/-- **Lemma 1, Marker-Free Form (a1)**: No mixed word `u^i v^j ∈ C` (`i > 0, j > 0`) has
residue `(0, 0) mod (n, m)`. -/
theorem lemma_1_fiber_nomarker_not_zero_zero
    {A : Type*} {C : Set (List A)} (hC : IsCode C)
    {u v : A} {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hun : List.replicate n u ∈ C) (hvm : List.replicate m v ∈ C)
    {i j : ℕ} (hi : 0 < i) (hj : 0 < j)
    (hw : List.replicate i u ++ List.replicate j v ∈ C) :
    ¬ (i % n = 0 ∧ j % m = 0) := by
  let _ := hn
  let _ := hm
  rintro ⟨him, hjm⟩
  have hdiv_i : n ∣ i := Nat.dvd_of_mod_eq_zero him
  have hdiv_j : m ∣ j := Nat.dvd_of_mod_eq_zero hjm
  rcases hdiv_i with ⟨a, ha⟩
  rcases hdiv_j with ⟨b, hb⟩
  have ha_pos : 1 ≤ a := by
    by_contra h0
    have : a = 0 := by omega
    subst this; simp at ha; omega
  have hb_pos : 1 ≤ b := by
    by_contra h0
    have : b = 0 := by omega
    subst this; simp at hb; omega
  let L₁ : List (List A) := [List.replicate i u ++ List.replicate j v]
  let L₂ : List (List A) :=
    List.replicate a (List.replicate n u) ++ List.replicate b (List.replicate m v)
  have hL₁ : ∀ x ∈ L₁, x ∈ C := by
    intro x hx
    simp only [L₁, List.mem_singleton] at hx
    rwa [hx]
  have hL₂ : ∀ x ∈ L₂, x ∈ C := by
    intro x hx
    simp only [L₂, List.mem_append, List.mem_replicate] at hx
    rcases hx with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact hun
    · exact hvm
  have hflat : L₁.flatten = L₂.flatten := by
    dsimp [L₁, L₂]
    simp only [List.flatten_append, flatten_replicate_replicate, List.append_nil]
    rw [ha, hb, mul_comm n a, mul_comm m b]
  have hL_eq := hC.unique hL₁ hL₂ hflat
  have hlen := congrArg List.length hL_eq
  simp only [L₁, L₂, List.length_singleton, List.length_append, List.length_replicate] at hlen
  omega

/-- **Lemma 1, Marker-Free Form (a2)**: Residue uniqueness for mixed words `u^i v^j ∈ C`
(`i > 0, j > 0`). -/
theorem lemma_1_fiber_nomarker_unique
    {A : Type*} {C : Set (List A)} (hC : IsCode C)
    {u v : A} (huv : u ≠ v)
    {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hun : List.replicate n u ∈ C) (hvm : List.replicate m v ∈ C)
    {i₁ j₁ i₂ j₂ : ℕ} (hi₁ : 0 < i₁) (hj₁ : 0 < j₁) (hi₂ : 0 < i₂) (hj₂ : 0 < j₂)
    (hw₁ : List.replicate i₁ u ++ List.replicate j₁ v ∈ C)
    (hw₂ : List.replicate i₂ u ++ List.replicate j₂ v ∈ C)
    (hi : i₁ % n = i₂ % n) (hj : j₁ % m = j₂ % m) :
    i₁ = i₂ ∧ j₁ = j₂ := by
  let _ := hn
  let _ := hm
  let _ := hi₂
  let _ := hj₂
  let w₁ := List.replicate i₁ u ++ List.replicate j₁ v
  let w₂ := List.replicate i₂ u ++ List.replicate j₂ v
  let L₁ : List (List A) :=
    List.replicate (i₂ / n) (List.replicate n u) ++ [w₁] ++
      List.replicate (j₂ / m) (List.replicate m v)
  let L₂ : List (List A) :=
    List.replicate (i₁ / n) (List.replicate n u) ++ [w₂] ++
      List.replicate (j₁ / m) (List.replicate m v)
  have hL₁ : ∀ x ∈ L₁, x ∈ C := by
    intro x hx
    simp only [L₁, List.mem_append, List.mem_replicate, List.mem_singleton] at hx
    rcases hx with (⟨_, rfl⟩ | rfl) | ⟨_, rfl⟩
    · exact hun
    · exact hw₁
    · exact hvm
  have hL₂ : ∀ x ∈ L₂, x ∈ C := by
    intro x hx
    simp only [L₂, List.mem_append, List.mem_replicate, List.mem_singleton] at hx
    rcases hx with (⟨_, rfl⟩ | rfl) | ⟨_, rfl⟩
    · exact hun
    · exact hw₂
    · exact hvm
  have hflat : L₁.flatten = L₂.flatten := by
    have hi_eq : (i₂ / n) * n + i₁ = (i₁ / n) * n + i₂ := by
      have h1 := Nat.div_add_mod i₁ n
      have h2 := Nat.div_add_mod i₂ n
      rw [mul_comm n (i₁ / n)] at h1
      rw [mul_comm n (i₂ / n)] at h2
      omega
    have hj_eq : j₁ + (j₂ / m) * m = j₂ + (j₁ / m) * m := by
      have h1 := Nat.div_add_mod j₁ m
      have h2 := Nat.div_add_mod j₂ m
      rw [mul_comm m (j₁ / m)] at h1
      rw [mul_comm m (j₂ / m)] at h2
      omega
    dsimp [L₁, L₂, w₁, w₂]
    simp only [List.flatten_append, List.flatten_singleton, flatten_replicate_replicate]
    calc
      List.replicate (i₂ / n * n) u ++ (List.replicate i₁ u ++ List.replicate j₁ v) ++
          List.replicate (j₂ / m * m) v
          = (List.replicate (i₂ / n * n) u ++ List.replicate i₁ u) ++
              (List.replicate j₁ v ++ List.replicate (j₂ / m * m) v) := by
        simp only [List.append_assoc]
      _ = List.replicate (i₂ / n * n + i₁) u ++ List.replicate (j₁ + j₂ / m * m) v := by
        rw [List.replicate_add, List.replicate_add]
      _ = List.replicate (i₁ / n * n + i₂) u ++ List.replicate (j₂ + j₁ / m * m) v := by
        rw [hi_eq, hj_eq]
      _ = (List.replicate (i₁ / n * n) u ++ List.replicate i₂ u) ++
            (List.replicate j₂ v ++ List.replicate (j₁ / m * m) v) := by
        rw [List.replicate_add, List.replicate_add]
      _ = List.replicate (i₁ / n * n) u ++ (List.replicate i₂ u ++ List.replicate j₂ v) ++
            List.replicate (j₁ / m * m) v := by
        simp only [List.append_assoc]
  have hL_eq : L₁ = L₂ := hC.unique hL₁ hL₂ hflat
  have hw₁_mem : w₁ ∈ L₂ := by
    rw [← hL_eq]
    simp [L₁]
  simp only [L₂, List.mem_append, List.mem_replicate, List.mem_singleton] at hw₁_mem
  have hw₁_ne_u : w₁ ≠ List.replicate n u := by
    intro heq
    have hmem : v ∈ List.replicate n u := by
      rw [← heq]
      simp [w₁, hj₁.ne']
    exact huv (List.mem_replicate.mp hmem).2.symm
  have hw₁_ne_v : w₁ ≠ List.replicate m v := by
    intro heq
    have hmem : u ∈ List.replicate m v := by
      rw [← heq]
      simp [w₁, hi₁.ne']
    exact huv (List.mem_replicate.mp hmem).2
  have hw₁_eq_w₂ : w₁ = w₂ := by
    rcases hw₁_mem with (⟨_, h1⟩ | h1) | ⟨_, h1⟩
    · exact absurd h1 hw₁_ne_u
    · exact h1
    · exact absurd h1 hw₁_ne_v
  exact (replicate_append_eq_replicate_append_iff huv).mp hw₁_eq_w₂

/-- **Lemma 1, Marker-Free Form (b)**: Cyclic convolution identity over `Fin n × Fin m`. -/
theorem lemma_1_fiber_nomarker_conv
    {A : Type*} [Fintype A] [DecidableEq A] {C : Set (List A)}
    (hC : IsMaximalCode C) (hCfin : C.Finite)
    {P Q : WordSeries A ℤ} (hPfin : (wsSupport P).Finite) (hQfin : (wsSupport Q).Finite)
    (hP0 : P [] = 1) (hQ0 : Q [] = 1)
    (heq : wsSub (wsChar C) wsOne = wsMul P (wsMul (wsSub (wsAlpha A) wsOne) Q))
    {u v : A} (huv : u ≠ v)
    {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hun : List.replicate n u ∈ C) (hvm : List.replicate m v ∈ C)
    (r : Fin n) (s : Fin m) :
    (∑ a : Fin n, ∑ b : Fin m,
      coeffMod (wsEvalUnivariate u hQfin) n a *
        (if (r - a, s - b) ∈ nomarkerFiberSet C hCfin u v n m hn hm then (1 : ℤ) else 0) *
        coeffMod (wsEvalUnivariate v hPfin) m b) = 1 := by
  let M_C := hCfin.toFinset.sup List.length
  let dQ := FPS.deg (⟨Q⟩ : FPS A ℤ)
  let dP := FPS.deg (⟨P⟩ : FPS A ℤ)
  let I := (dQ + M_C + 1) * n + r.val
  let J := (dP + M_C + 1) * m + s.val
  have hI_gt : dQ + M_C < I := by
    have hmul : dQ + M_C + 1 ≤ (dQ + M_C + 1) * n := Nat.le_mul_of_pos_right _ hn
    dsimp [I]; omega
  have hJ_gt : dP + M_C < J := by
    have hmul : dP + M_C + 1 ≤ (dP + M_C + 1) * m := Nat.le_mul_of_pos_right _ hm
    dsimp [J]; omega
  have hI_mod : I % n = r.val := by
    dsimp [I]
    rw [mul_comm (dQ + M_C + 1) n, Nat.mul_add_mod]
    exact Nat.mod_eq_of_lt r.isLt
  have hJ_mod : J % m = s.val := by
    dsimp [J]
    rw [mul_comm (dP + M_C + 1) m, Nat.mul_add_mod]
    exact Nat.mod_eq_of_lt s.isLt
  have hcol := star_identity_word_collapse hC hPfin hQfin hP0 hQ0 heq (u := u) (v := v) []
    (by omega : dQ < I) (by omega : dP < J)
  obtain ⟨_, _, huniq_u⟩ := exists_unique_pure_power hC hCfin u
  obtain ⟨_, _, huniq_v⟩ := exists_unique_pure_power hC hCfin v
  have huniq_u' : ∀ k, 1 ≤ k → List.replicate k u ∈ C → k = n := fun k hk1 hkC =>
    (huniq_u k ⟨hk1, hkC⟩).trans (huniq_u n ⟨hn, hun⟩).symm
  have huniq_v' : ∀ k, 1 ≤ k → List.replicate k v ∈ C → k = m := fun k hk1 hkC =>
    (huniq_v k ⟨hk1, hkC⟩).trans (huniq_v m ⟨hm, hvm⟩).symm
  have hchar_iff : ∀ i₁ ∈ Finset.range (dQ + 1), ∀ j₃ ∈ Finset.range (dP + 1),
      (wsChar (WordMonoid C) : WordSeries A ℤ)
        (List.replicate (I - i₁) u ++ [] ++ List.replicate (J - j₃) v) =
      if (r - ⟨i₁ % n, Nat.mod_lt i₁ hn⟩, s - ⟨j₃ % m, Nat.mod_lt j₃ hm⟩) ∈
          nomarkerFiberSet C hCfin u v n m hn hm then (1 : ℤ) else 0 := by
    intro i₁ hi₁ j₃ hj₃
    have hi₁_le : i₁ ≤ dQ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi₁)
    have hj₃_le : j₃ ≤ dP := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj₃)
    set I' := I - i₁
    set J' := J - j₃
    have hI'_gt : M_C < I' := by omega
    have hJ'_gt : M_C < J' := by omega
    have hI'_pos : 0 < I' := by omega
    have hJ'_pos : 0 < J' := by omega
    have hr_sub : (⟨I' % n, Nat.mod_lt I' hn⟩ : Fin n) = r - ⟨i₁ % n, Nat.mod_lt i₁ hn⟩ :=
      fin_sub_mod_eq hn r (by omega) hI_mod
    have hs_sub : (⟨J' % m, Nat.mod_lt J' hm⟩ : Fin m) = s - ⟨j₃ % m, Nat.mod_lt j₃ hm⟩ :=
      fin_sub_mod_eq hm s (by omega) hJ_mod
    have hmem_iff : List.replicate I' u ++ List.replicate J' v ∈ WordMonoid C ↔
        (r - ⟨i₁ % n, Nat.mod_lt i₁ hn⟩, s - ⟨j₃ % m, Nat.mod_lt j₃ hm⟩) ∈
          nomarkerFiberSet C hCfin u v n m hn hm := by
      rw [← hr_sub, ← hs_sub, mem_nomarkerFiberSet]
      constructor
      · rintro ⟨ws, hws, hflat⟩
        let p : List A → Bool := fun x => decide (∀ z ∈ x, z = u)
        let ws₁ := ws.takeWhile p
        let rest := ws.dropWhile p
        have hws_split : ws₁ ++ rest = ws := List.takeWhile_append_dropWhile
        have hrest_ne : rest ≠ [] := by
          intro hnil
          have hws_eq : ws = ws₁ := by rw [← hws_split, hnil, List.append_nil]
          have hv_mem : v ∈ ws.flatten := by
            rw [hflat]
            simp [hJ'_pos.ne']
          obtain ⟨c, hc, hvc⟩ := List.mem_flatten.mp hv_mem
          rw [hws_eq] at hc
          have hp := mem_takeWhile_imp hc
          have hvu : v = u := of_decide_eq_true hp v hvc
          exact huv hvu.symm
        cases hrest : rest with
        | nil => exact absurd hrest hrest_ne
        | cons c ws₂ =>
          have hc_not : p c = false := by
            have hfc := List.head_dropWhile_not (p := p) (l := ws) (by
              intro hnil
              change rest = [] at hnil
              rw [hrest] at hnil
              simp at hnil)
            change p ((ws.dropWhile p).head _) = false at hfc
            have hhead_eq : (ws.dropWhile p).head
                (by intro hnil; change rest = [] at hnil; rw [hrest] at hnil; simp at hnil) = c := by
              change rest.head _ = c
              simp [hrest]
            rwa [hhead_eq] at hfc
          have hc_has_v : v ∈ c := by
            have hnot_u : ¬ ∀ z ∈ c, z = u := by
              intro h
              have : p c = true := decide_eq_true h
              rw [this] at hc_not
              simp at hc_not
            push Not at hnot_u
            rcases hnot_u with ⟨z, hzc, hzu⟩
            have hc_mem_ws : c ∈ ws := by
              rw [← hws_split, hrest]
              simp
            have hz_mem : z ∈ ws.flatten := List.mem_flatten.mpr ⟨c, hc_mem_ws, hzc⟩
            rw [hflat] at hz_mem
            simp only [List.mem_append, List.mem_replicate] at hz_mem
            rcases hz_mem with ⟨_, rfl⟩ | ⟨_, rfl⟩
            · exact absurd rfl hzu
            · exact hzc
          have hflat_split : ws₁.flatten ++ c ++ ws₂.flatten =
              List.replicate I' u ++ List.replicate J' v := by
            rw [← hflat, ← hws_split, hrest]
            simp [List.flatten_append, List.append_assoc]
          have hws₁_u : ∀ x ∈ ws₁, ∀ z ∈ x, z = u := fun x hx z hz => by
            change x ∈ ws.takeWhile p at hx
            have hp : p x = true := mem_takeWhile_imp (p := p) hx
            dsimp [p] at hp
            exact of_decide_eq_true hp z hz
          have hws₁_len : ws₁.flatten.length ≤ I' := by
            by_contra hgt
            have hlt : I' < ws₁.flatten.length := Nat.lt_of_not_ge hgt
            have hget := congrArg (fun l : List A => l[I']?) hflat_split
            have hL : (ws₁.flatten ++ c ++ ws₂.flatten)[I']? = some ws₁.flatten[I'] := by
              rw [List.append_assoc, List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt]
            have hR : (List.replicate I' u ++ List.replicate J' v)[I']? = some v := by
              rw [List.getElem?_append_right (by simp), List.getElem?_replicate,
                ite_eq_left (by simp; exact hJ'_pos)]
            rw [hL, hR] at hget
            have heq_v : ws₁.flatten[I'] = v := Option.some.inj hget
            have hmem_v : v ∈ ws₁.flatten := heq_v ▸ List.getElem_mem hlt
            obtain ⟨x, hx, hvx⟩ := List.mem_flatten.mp hmem_v
            exact huv (hws₁_u x hx v hvx).symm
          have hws₁_rep : ws₁.flatten = List.replicate ws₁.flatten.length u :=
            List.eq_replicate_iff.mpr ⟨rfl, fun z hz => by
              obtain ⟨x, hx, hzx⟩ := List.mem_flatten.mp hz
              exact hws₁_u x hx z hzx⟩
          have hvc_idx : I' < ws₁.flatten.length + c.length := by
            obtain ⟨k, hk, hck⟩ := List.getElem_of_mem hc_has_v
            have hget := congrArg (fun l : List A => l[ws₁.flatten.length + k]?) hflat_split
            have hL : (ws₁.flatten ++ c ++ ws₂.flatten)[ws₁.flatten.length + k]? = some v := by
              rw [List.getElem?_append_left (by simp only [List.length_append]; omega),
                List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
                List.getElem?_eq_getElem hk, hck]
            by_contra hle
            have hlt : ws₁.flatten.length + k < I' := by omega
            have hR : (List.replicate I' u ++ List.replicate J' v)[ws₁.flatten.length + k]? = some u := by
              rw [List.getElem?_append_left (by simp only [List.length_replicate]; omega),
                List.getElem?_replicate, ite_eq_left hlt]
            rw [hL, hR] at hget
            exact huv (Option.some.inj hget).symm
          have hws₂_rep : ws₂.flatten = List.replicate ws₂.flatten.length v := by
            apply list_replicate_eq_of_suffix_replicate (k := J')
            have htot := congrArg List.length hflat_split
            simp only [List.length_append, List.length_replicate] at htot
            have hdrop := congrArg (List.drop (ws₁.flatten.length + c.length)) hflat_split
            have hL : (ws₁.flatten ++ c ++ ws₂.flatten).drop (ws₁.flatten.length + c.length) =
                ws₂.flatten := by
              rw [← List.length_append, List.drop_left]
            rw [hL] at hdrop
            have hge : (List.replicate I' u).length ≤ ws₁.flatten.length + c.length := by
              simp only [List.length_replicate]; omega
            rw [List.drop_append, List.drop_eq_nil_of_le hge, List.nil_append] at hdrop
            rw [hdrop]
            exact List.drop_suffix _ _
          have hws₁C : ∀ x ∈ ws₁, x ∈ C := fun x hx =>
            hws x (hws_split ▸ List.mem_append_left _ hx)
          have hws₂C : ∀ x ∈ ws₂, x ∈ C := fun x hx =>
            hws x (hws_split ▸ List.mem_append_right _ (hrest ▸ List.mem_cons_of_mem c hx))
          have hws₁_eq := pure_power_of_wordMonoid_factors hC.isCode hun huniq_u' hws₁C hws₁_rep
          have hws₂_eq := pure_power_of_wordMonoid_factors hC.isCode hvm huniq_v' hws₂C hws₂_rep
          have hlen₁_mul : ws₁.flatten.length = ws₁.length * n := by
            have hrep : ws₁ = List.replicate ws₁.length (List.replicate n u) :=
              List.eq_replicate_iff.mpr ⟨rfl, hws₁_eq⟩
            conv_lhs => rw [hrep, flatten_replicate_replicate]
            simp
          have hlen₂_mul : ws₂.flatten.length = ws₂.length * m := by
            have hrep : ws₂ = List.replicate ws₂.length (List.replicate m v) :=
              List.eq_replicate_iff.mpr ⟨rfl, hws₂_eq⟩
            conv_lhs => rw [hrep, flatten_replicate_replicate]
            simp
          have htot := congrArg List.length hflat_split
          simp only [List.length_append, List.length_replicate] at htot
          let i₀ := I' - ws₁.length * n
          let j₀ := J' - ws₂.length * m
          have hc_eq : c = List.replicate i₀ u ++ List.replicate j₀ v := by
            have h1 : ws₁.flatten.length + i₀ = I' := by omega
            have h2 : j₀ + ws₂.flatten.length = J' := by omega
            have hflat2 : ws₁.flatten ++ c ++ ws₂.flatten =
                ws₁.flatten ++ (List.replicate i₀ u ++ List.replicate j₀ v) ++ ws₂.flatten := by
              rw [hflat_split]
              conv_lhs =>
                rw [← h1, List.replicate_add, ← h2, List.replicate_add]
              rw [← hws₁_rep, ← hws₂_rep]
              simp only [List.append_assoc]
            have h3 := List.append_cancel_right hflat2
            exact List.append_cancel_left h3
          have hj₀_pos : 0 < j₀ := by
            by_contra h0
            have : j₀ = 0 := by omega
            rw [this, List.replicate_zero, List.append_nil] at hc_eq
            rw [hc_eq] at hc_has_v
            exact huv (List.mem_replicate.mp hc_has_v).2.symm
          have hcC : c ∈ C := hws c (hws_split ▸ List.mem_append_right _ (hrest ▸ by simp))
          by_cases hi₀ : i₀ = 0
          · left
            have hc_v : c = List.replicate j₀ v := by simpa [hi₀] using hc_eq
            have hj₀_m : j₀ = m := huniq_v' j₀ hj₀_pos (hc_v ▸ hcC)
            have hI'_mod : I' % n = 0 := by
              have : I' = ws₁.length * n := by omega
              rw [this, Nat.mul_mod_left]
            have hJ'_mod : J' % m = 0 := by
              have : J' = (ws₂.length + 1) * m := by rw [add_mul, one_mul]; omega
              rw [this, Nat.mul_mod_left]
            exact ⟨hI'_mod, hJ'_mod⟩
          · right
            have hi₀_pos : 0 < i₀ := Nat.pos_of_ne_zero hi₀
            refine ⟨i₀, j₀, hi₀_pos, hj₀_pos, hc_eq ▸ hcC, ?_, ?_⟩
            · have : ws₁.length * n + i₀ = I' := by omega
              rw [← this, add_comm]
              simp [Nat.add_mul_mod_self_right]
            · have : j₀ + ws₂.length * m = J' := by omega
              rw [← this]
              simp [Nat.add_mul_mod_self_right]
      · rintro (⟨hI'_mod, hJ'_mod⟩ | ⟨i₀, j₀, hi₀, hj₀, hcC, hi₀_mod, hj₀_mod⟩)
        · have hdvd_I : n ∣ I' := Nat.dvd_of_mod_eq_zero hI'_mod
          have hdvd_J : m ∣ J' := Nat.dvd_of_mod_eq_zero hJ'_mod
          rcases hdvd_I with ⟨a, ha⟩
          rcases hdvd_J with ⟨b, hb⟩
          refine ⟨List.replicate a (List.replicate n u) ++
              List.replicate b (List.replicate m v), ?_, ?_⟩
          · intro x hx
            simp only [List.mem_append, List.mem_replicate] at hx
            rcases hx with ⟨_, rfl⟩ | ⟨_, rfl⟩
            · exact hun
            · exact hvm
          · simp only [List.flatten_append, flatten_replicate_replicate]
            rw [ha, hb, mul_comm n a, mul_comm m b]
        · have hmem : List.replicate i₀ u ++ List.replicate j₀ v ∈ hCfin.toFinset :=
            hCfin.mem_toFinset.mpr hcC
          have hlen := Finset.le_sup (f := List.length) hmem
          simp only [List.length_append, List.length_replicate] at hlen
          have hi₀_le : i₀ ≤ I' := by omega
          have hj₀_le : j₀ ≤ J' := by omega
          have hi₀_mod' : i₀ % n = I' % n := by simpa using hi₀_mod
          have hj₀_mod' : j₀ % m = J' % m := by simpa using hj₀_mod
          have hdvd_i : n ∣ I' - i₀ := by
            refine ⟨I' / n - i₀ / n, ?_⟩
            have h1 := Nat.div_add_mod I' n
            have h2 := Nat.div_add_mod i₀ n
            rw [Nat.mul_sub_left_distrib]
            omega
          have hdvd_j : m ∣ J' - j₀ := by
            refine ⟨J' / m - j₀ / m, ?_⟩
            have h1 := Nat.div_add_mod J' m
            have h2 := Nat.div_add_mod j₀ m
            rw [Nat.mul_sub_left_distrib]
            omega
          rcases hdvd_i with ⟨a, ha⟩
          rcases hdvd_j with ⟨b, hb⟩
          refine ⟨List.replicate a (List.replicate n u) ++
              [List.replicate i₀ u ++ List.replicate j₀ v] ++
              List.replicate b (List.replicate m v), ?_, ?_⟩
          · intro x hx
            simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at hx
            rcases hx with (⟨_, rfl⟩ | rfl) | ⟨_, rfl⟩
            · exact hun
            · exact hcC
            · exact hvm
          · simp only [List.flatten_append, List.flatten_singleton, flatten_replicate_replicate]
            have ha' : a * n + i₀ = I' := by rw [mul_comm]; omega
            have hb' : j₀ + b * m = J' := by rw [mul_comm]; omega
            calc
              List.replicate (a * n) u ++ (List.replicate i₀ u ++ List.replicate j₀ v) ++
                  List.replicate (b * m) v
                  = (List.replicate (a * n) u ++ List.replicate i₀ u) ++
                      (List.replicate j₀ v ++ List.replicate (b * m) v) := by
                simp only [List.append_assoc]
              _ = List.replicate I' u ++ List.replicate J' v := by
                rw [← List.replicate_add, ha', ← List.replicate_add, hb']
    have hword_eq : List.replicate I' u ++ [] ++ List.replicate J' v =
        List.replicate I' u ++ List.replicate J' v := by simp
    rw [hword_eq]
    by_cases hmem : List.replicate I' u ++ List.replicate J' v ∈ WordMonoid C
    · rw [wsChar_mem hmem, ite_eq_left (hmem_iff.mp hmem)]
    · rw [wsChar_not_mem hmem, ite_eq_right (fun h => hmem (hmem_iff.mpr h))]
  have hconv : (∑ i₁ ∈ Finset.range (dQ + 1), ∑ j₃ ∈ Finset.range (dP + 1),
      Q (List.replicate i₁ u) *
        (if (r - ⟨i₁ % n, Nat.mod_lt i₁ hn⟩, s - ⟨j₃ % m, Nat.mod_lt j₃ hm⟩) ∈
            nomarkerFiberSet C hCfin u v n m hn hm then (1 : ℤ) else 0) *
        P (List.replicate j₃ v)) = 1 := by
    conv_rhs => rw [← hcol]
    refine Finset.sum_congr rfl fun i₁ hi₁ => Finset.sum_congr rfl fun j₃ hj₃ => ?_
    rw [hchar_iff i₁ hi₁ j₃ hj₃]
  rw [← collapse_to_modular_conv hPfin hQfin hn hm _ r s]
  exact hconv

end FiberLemma

section PolynomialCongruenceAndSlices

/-- The characteristic polynomial `F(u, v) = ∑_{(r, s) ∈ F_set} u^r v^s` in `(ℤ[u])[v]`. -/
noncomputable def fiberBivariate {n m : ℕ} (F_set : Finset (Fin n × Fin m)) :
    Polynomial (Polynomial ℤ) :=
  ∑ p ∈ F_set, Polynomial.C (Polynomial.X ^ p.1.val) * Polynomial.X ^ p.2.val

/-- The left univariate projection `F(u, 1) = ∑_{(r, s) ∈ F_set} u^r` in `ℤ[u]`. -/
noncomputable def fiberProjLeft {n m : ℕ} (F_set : Finset (Fin n × Fin m)) : Polynomial ℤ :=
  ∑ p ∈ F_set, Polynomial.X ^ p.1.val

/-- The right univariate projection `F(1, v) = ∑_{(r, s) ∈ F_set} v^s` in `ℤ[v]`. -/
noncomputable def fiberProjRight {n m : ℕ} (F_set : Finset (Fin n × Fin m)) : Polynomial ℤ :=
  ∑ p ∈ F_set, Polynomial.X ^ p.2.val

/-- The `s`-th slice `(F * P_v) mod (v^m - 1)` at `v^s`, as a polynomial in `u` of degree `< n`. -/
noncomputable def fiberSliceLeft {n m : ℕ} (F_set : Finset (Fin n × Fin m))
    (P_v : Polynomial ℤ) (s : Fin m) : Polynomial ℤ :=
  ∑ r : Fin n,
    Polynomial.C (∑ b : Fin m, (if (r, s - b) ∈ F_set then (1 : ℤ) else 0) * coeffMod P_v m b) *
      Polynomial.X ^ r.val

/-- The `r`-th slice `(Q_u * F) mod (u^n - 1)` at `u^r`, as a polynomial in `v` of degree `< m`. -/
noncomputable def fiberSliceRight {n m : ℕ} (F_set : Finset (Fin n × Fin m))
    (Q_u : Polynomial ℤ) (r : Fin n) : Polynomial ℤ :=
  ∑ s : Fin m,
    Polynomial.C (∑ a : Fin n, coeffMod Q_u n a * (if (r - a, s) ∈ F_set then (1 : ℤ) else 0)) *
      Polynomial.X ^ s.val

theorem fiberSliceLeft_natDegree_lt {n m : ℕ} (hn : 1 ≤ n)
    (F_set : Finset (Fin n × Fin m)) (P_v : Polynomial ℤ) (s : Fin m) :
    (fiberSliceLeft F_set P_v s).natDegree < n := by
  by_cases h0 : fiberSliceLeft F_set P_v s = 0
  · rw [h0, Polynomial.natDegree_zero]; exact hn
  · refine Polynomial.natDegree_lt_iff_degree_lt h0 |>.mpr ?_
    refine (Polynomial.degree_sum_le _ _).trans_lt ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr fun r _ => ?_
    refine (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt ?_
    exact WithBot.coe_lt_coe.mpr r.isLt

theorem fiberSliceRight_natDegree_lt {n m : ℕ} (hm : 1 ≤ m)
    (F_set : Finset (Fin n × Fin m)) (Q_u : Polynomial ℤ) (r : Fin n) :
    (fiberSliceRight F_set Q_u r).natDegree < m := by
  by_cases h0 : fiberSliceRight F_set Q_u r = 0
  · rw [h0, Polynomial.natDegree_zero]; exact hm
  · refine Polynomial.natDegree_lt_iff_degree_lt h0 |>.mpr ?_
    refine (Polynomial.degree_sum_le _ _).trans_lt ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe m)).mpr fun s _ => ?_
    refine (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt ?_
    exact WithBot.coe_lt_coe.mpr s.isLt

theorem fiberSliceLeft_coeff {n m : ℕ} (F_set : Finset (Fin n × Fin m))
    (P_v : Polynomial ℤ) (s : Fin m) (r : Fin n) :
    (fiberSliceLeft F_set P_v s).coeff r.val =
      ∑ b : Fin m, (if (r, s - b) ∈ F_set then (1 : ℤ) else 0) * coeffMod P_v m b := by
  dsimp [fiberSliceLeft]
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single r]
  · simp
  · intro r' _ hr'
    rw [ite_eq_right]
    intro h
    exact hr' (Fin.ext h.symm)
  · intro h
    exact absurd (Finset.mem_univ r) h

theorem fiberSliceRight_coeff {n m : ℕ} (F_set : Finset (Fin n × Fin m))
    (Q_u : Polynomial ℤ) (r : Fin n) (s : Fin m) :
    (fiberSliceRight F_set Q_u r).coeff s.val =
      ∑ a : Fin n, coeffMod Q_u n a * (if (r - a, s) ∈ F_set then (1 : ℤ) else 0) := by
  dsimp [fiberSliceRight]
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single s]
  · simp
  · intro s' _ hs'
    rw [ite_eq_right]
    intro h
    exact hs' (Fin.ext h.symm)
  · intro h
    exact absurd (Finset.mem_univ s) h

theorem fiberProjLeft_coeff {n m : ℕ} (F_set : Finset (Fin n × Fin m)) (r : Fin n) :
    (fiberProjLeft F_set).coeff r.val =
      ((Finset.univ.filter (fun b : Fin m => (r, b) ∈ F_set)).card : ℤ) := by
  classical
  dsimp [fiberProjLeft]
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_X_pow]
  rw [Finset.card_filter, Nat.cast_sum]
  have h1 : (∑ p ∈ F_set, if r.val = p.1.val then (1 : ℤ) else 0) =
      ∑ p ∈ F_set, if p.1 = r then (1 : ℤ) else 0 := by
    refine Finset.sum_congr rfl fun p _ => ?_
    simp [Fin.ext_iff, eq_comm]
  rw [h1]
  have h2 : (∑ p ∈ F_set, if p.1 = r then (1 : ℤ) else 0) =
      ∑ a : Fin n, ∑ b : Fin m, if (a, b) ∈ F_set ∧ a = r then (1 : ℤ) else 0 := by
    rw [← Finset.sum_product']
    have huniv : (Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin m)) =
        (Finset.univ : Finset (Fin n × Fin m)) := Finset.univ_product_univ
    rw [huniv]
    symm
    calc
      (∑ x : Fin n × Fin m, if x ∈ F_set ∧ x.1 = r then (1 : ℤ) else 0)
          = ∑ x : Fin n × Fin m, if x ∈ F_set then (if x.1 = r then (1 : ℤ) else 0) else 0 := by
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hx : x ∈ F_set <;> by_cases hxr : x.1 = r <;> simp [hx, hxr]
      _ = ∑ p ∈ (Finset.univ : Finset (Fin n × Fin m)).filter (· ∈ F_set),
            if p.1 = r then (1 : ℤ) else 0 := (Finset.sum_filter _ _).symm
      _ = ∑ p ∈ F_set, if p.1 = r then (1 : ℤ) else 0 := by
        have hfilt : (Finset.univ : Finset (Fin n × Fin m)).filter (· ∈ F_set) = F_set := by
          ext x; simp
        rw [hfilt]
  rw [h2, Finset.sum_eq_single r]
  · refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hb : (r, b) ∈ F_set <;> simp [hb]
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ => ?_
    simp [ha]
  · intro h; exact absurd (Finset.mem_univ r) h

theorem fiberProjRight_coeff {n m : ℕ} (F_set : Finset (Fin n × Fin m)) (s : Fin m) :
    (fiberProjRight F_set).coeff s.val =
      ((Finset.univ.filter (fun a : Fin n => (a, s) ∈ F_set)).card : ℤ) := by
  classical
  dsimp [fiberProjRight]
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_X_pow]
  rw [Finset.card_filter, Nat.cast_sum]
  have h1 : (∑ p ∈ F_set, if s.val = p.2.val then (1 : ℤ) else 0) =
      ∑ p ∈ F_set, if p.2 = s then (1 : ℤ) else 0 := by
    refine Finset.sum_congr rfl fun p _ => ?_
    simp [Fin.ext_iff, eq_comm]
  rw [h1]
  have h2 : (∑ p ∈ F_set, if p.2 = s then (1 : ℤ) else 0) =
      ∑ b : Fin m, ∑ a : Fin n, if (a, b) ∈ F_set ∧ b = s then (1 : ℤ) else 0 := by
    rw [Finset.sum_comm, ← Finset.sum_product']
    have huniv : (Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin m)) =
        (Finset.univ : Finset (Fin n × Fin m)) := Finset.univ_product_univ
    rw [huniv]
    symm
    calc
      (∑ x : Fin n × Fin m, if x ∈ F_set ∧ x.2 = s then (1 : ℤ) else 0)
          = ∑ x : Fin n × Fin m, if x ∈ F_set then (if x.2 = s then (1 : ℤ) else 0) else 0 := by
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hx : x ∈ F_set <;> by_cases hxs : x.2 = s <;> simp [hx, hxs]
      _ = ∑ p ∈ (Finset.univ : Finset (Fin n × Fin m)).filter (· ∈ F_set),
            if p.2 = s then (1 : ℤ) else 0 := (Finset.sum_filter _ _).symm
      _ = ∑ p ∈ F_set, if p.2 = s then (1 : ℤ) else 0 := by
        have hfilt : (Finset.univ : Finset (Fin n × Fin m)).filter (· ∈ F_set) = F_set := by
          ext x; simp
        rw [hfilt]
  rw [h2, Finset.sum_eq_single s]
  · refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : (a, s) ∈ F_set <;> simp [ha]
  · intro b _ hb
    refine Finset.sum_eq_zero fun a _ => ?_
    simp [hb]
  · intro h; exact absurd (Finset.mem_univ s) h

theorem fiberProjLeft_natDegree_lt {n m : ℕ} (hn : 1 ≤ n)
    (F_set : Finset (Fin n × Fin m)) :
    (fiberProjLeft F_set).natDegree < n := by
  by_cases h0 : fiberProjLeft F_set = 0
  · rw [h0, Polynomial.natDegree_zero]; exact hn
  · refine Polynomial.natDegree_lt_iff_degree_lt h0 |>.mpr ?_
    refine (Polynomial.degree_sum_le _ _).trans_lt ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr fun p _ => ?_
    rw [Polynomial.degree_X_pow]
    exact WithBot.coe_lt_coe.mpr p.1.isLt

theorem fiberProjRight_natDegree_lt {n m : ℕ} (hm : 1 ≤ m)
    (F_set : Finset (Fin n × Fin m)) :
    (fiberProjRight F_set).natDegree < m := by
  by_cases h0 : fiberProjRight F_set = 0
  · rw [h0, Polynomial.natDegree_zero]; exact hm
  · refine Polynomial.natDegree_lt_iff_degree_lt h0 |>.mpr ?_
    refine (Polynomial.degree_sum_le _ _).trans_lt ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe m)).mpr fun p _ => ?_
    rw [Polynomial.degree_X_pow]
    exact WithBot.coe_lt_coe.mpr p.2.isLt

theorem fiberBivariate_eval_one {n m : ℕ} (F_set : Finset (Fin n × Fin m)) :
    (fiberBivariate F_set).eval 1 = fiberProjLeft F_set := by
  simp [fiberBivariate, fiberProjLeft, Polynomial.eval_finsetSum]

theorem fiberProjLeft_eval_one {n m : ℕ} (F_set : Finset (Fin n × Fin m)) :
    (fiberProjLeft F_set).eval 1 = (F_set.card : ℤ) := by
  simp [fiberProjLeft, Polynomial.eval_finsetSum]

theorem fiberProjRight_eval_one {n m : ℕ} (F_set : Finset (Fin n × Fin m)) :
    (fiberProjRight F_set).eval 1 = (F_set.card : ℤ) := by
  simp [fiberProjRight, Polynomial.eval_finsetSum]

theorem fiberSliceLeft_cong_of_conv
    {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {F_set : Finset (Fin n × Fin m)} {Q_u P_v : Polynomial ℤ}
    (hconv : ∀ r : Fin n, ∀ s : Fin m,
      (∑ a : Fin n, ∑ b : Fin m,
        coeffMod Q_u n a * (if (r - a, s - b) ∈ F_set then (1 : ℤ) else 0) *
          coeffMod P_v m b) = 1)
    (s : Fin m) :
    (Polynomial.X ^ n - 1 : Polynomial ℤ) ∣
      Q_u * fiberSliceLeft F_set P_v s - geomPoly n := by
  let _ := hm
  rw [dvd_X_pow_sub_one_sub_iff_coeffMod _ _ hn]
  intro r
  rw [coeffMod_mul _ _ hn r, coeffMod_geomPoly hn r]
  have hS : ∀ a : Fin n,
      coeffMod (fiberSliceLeft F_set P_v s) n a =
        ∑ b : Fin m, (if (a, s - b) ∈ F_set then (1 : ℤ) else 0) * coeffMod P_v m b :=
    fun a => coeffMod_sum_eq_of_lt hn _ a
  calc
    (∑ a : Fin n, coeffMod Q_u n a * coeffMod (fiberSliceLeft F_set P_v s) n (r - a))
        = ∑ a : Fin n, coeffMod Q_u n a *
            ∑ b : Fin m, (if (r - a, s - b) ∈ F_set then (1 : ℤ) else 0) * coeffMod P_v m b := by
      refine Finset.sum_congr rfl fun a _ => by rw [hS (r - a)]
    _ = ∑ a : Fin n, ∑ b : Fin m,
          coeffMod Q_u n a * (if (r - a, s - b) ∈ F_set then (1 : ℤ) else 0) *
            coeffMod P_v m b := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => by ring
    _ = 1 := hconv r s

theorem fiberSliceRight_cong_of_conv
    {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {F_set : Finset (Fin n × Fin m)} {Q_u P_v : Polynomial ℤ}
    (hconv : ∀ r : Fin n, ∀ s : Fin m,
      (∑ a : Fin n, ∑ b : Fin m,
        coeffMod Q_u n a * (if (r - a, s - b) ∈ F_set then (1 : ℤ) else 0) *
          coeffMod P_v m b) = 1)
    (r : Fin n) :
    (Polynomial.X ^ m - 1 : Polynomial ℤ) ∣
      fiberSliceRight F_set Q_u r * P_v - geomPoly m := by
  let _ := hn
  have : NeZero m := ⟨by omega⟩
  rw [dvd_X_pow_sub_one_sub_iff_coeffMod _ _ hm]
  intro s
  rw [coeffMod_mul _ _ hm s, coeffMod_geomPoly hm s]
  have hS : ∀ b : Fin m,
      coeffMod (fiberSliceRight F_set Q_u r) m b =
        ∑ a : Fin n, coeffMod Q_u n a * (if (r - a, b) ∈ F_set then (1 : ℤ) else 0) :=
    fun b => coeffMod_sum_eq_of_lt hm _ b
  calc
    (∑ b : Fin m, coeffMod (fiberSliceRight F_set Q_u r) m b * coeffMod P_v m (s - b))
        = ∑ b : Fin m,
            (∑ a : Fin n, coeffMod Q_u n a * (if (r - a, b) ∈ F_set then (1 : ℤ) else 0)) *
              coeffMod P_v m (s - b) := by
      refine Finset.sum_congr rfl fun b _ => by rw [hS b]
    _ = ∑ b : Fin m, ∑ a : Fin n,
          coeffMod Q_u n a * (if (r - a, b) ∈ F_set then (1 : ℤ) else 0) *
            coeffMod P_v m (s - b) := by
      refine Finset.sum_congr rfl fun b _ => Finset.sum_mul _ _ _
    _ = ∑ a : Fin n, ∑ b : Fin m,
          coeffMod Q_u n a * (if (r - a, b) ∈ F_set then (1 : ℤ) else 0) *
            coeffMod P_v m (s - b) := Finset.sum_comm
    _ = ∑ a : Fin n, ∑ b : Fin m,
          coeffMod Q_u n a * (if (r - a, s - b) ∈ F_set then (1 : ℤ) else 0) *
            coeffMod P_v m b := by
      refine Finset.sum_congr rfl fun a _ => ?_
      exact (Equiv.sum_comp (Equiv.subLeft s)
        (fun b : Fin m => coeffMod Q_u n a *
          (if (r - a, b) ∈ F_set then (1 : ℤ) else 0) * coeffMod P_v m (s - b))).symm.trans (by
        refine Finset.sum_congr rfl fun b _ => ?_
        simp [sub_sub_cancel])
    _ = 1 := hconv r s

private theorem X_pow_sub_one_dvd_bivariate_sub_mod {m : ℕ}
    (i : ℕ) :
    (Polynomial.X ^ m - 1 : Polynomial (Polynomial ℤ)) ∣
      Polynomial.X ^ i - Polynomial.X ^ (i % m) := by
  have hsub : ∀ k : ℕ, (Polynomial.X ^ m - 1 : Polynomial (Polynomial ℤ)) ∣
      (Polynomial.X ^ m) ^ k - 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hid : (Polynomial.X ^ m : Polynomial (Polynomial ℤ)) ^ (k + 1) - 1 =
          Polynomial.X ^ m * ((Polynomial.X ^ m) ^ k - 1) + (Polynomial.X ^ m - 1) := by
        rw [pow_succ]; ring
      rw [hid]
      exact dvd_add (dvd_mul_of_dvd_right ih _) dvd_rfl
  have hid : (Polynomial.X ^ i - Polynomial.X ^ (i % m) : Polynomial (Polynomial ℤ)) =
      Polynomial.X ^ (i % m) * ((Polynomial.X ^ m) ^ (i / m) - 1) := by
    have hdiv : m * (i / m) + i % m = i := Nat.div_add_mod i m
    rw [mul_sub, mul_one, ← pow_mul, ← pow_add, add_comm, hdiv]
  rw [hid]
  exact dvd_mul_of_dvd_right (hsub (i / m)) _

/-- Bivariate polynomial congruence modulo `(u^n - 1, v^m - 1)` in `(ℤ[u])[v]`
derived from the cyclic convolution identity. -/
theorem bivariate_cong_of_conv
    {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {F_set : Finset (Fin n × Fin m)} {Q_u P_v : Polynomial ℤ}
    (hconv : ∀ r : Fin n, ∀ s : Fin m,
      (∑ a : Fin n, ∑ b : Fin m,
        coeffMod Q_u n a * (if (r - a, s - b) ∈ F_set then (1 : ℤ) else 0) *
          coeffMod P_v m b) = 1) :
    ∃ A B : Polynomial (Polynomial ℤ),
      Polynomial.C Q_u * fiberBivariate F_set * Polynomial.map Polynomial.C P_v -
          Polynomial.C (geomPoly n) * Polynomial.map Polynomial.C (geomPoly m) =
        Polynomial.C (Polynomial.X ^ n - 1) * A +
          ((Polynomial.X : Polynomial (Polynomial ℤ)) ^ m - 1) * B := by
  classical
  have : NeZero m := ⟨by omega⟩
  let P_v' : Polynomial (Polynomial ℤ) :=
    ∑ b : Fin m, Polynomial.C (Polynomial.C (coeffMod P_v m b)) * Polynomial.X ^ b.val
  have hPv_dvd : (Polynomial.X ^ m - 1 : Polynomial ℤ) ∣
      P_v - ∑ b : Fin m, Polynomial.C (coeffMod P_v m b) * Polynomial.X ^ b.val := by
    have h := (Polynomial.modByMonic_add_div P_v (Polynomial.X ^ m - 1)).symm
    rw [modByMonic_X_pow_sub_one_eq_sum P_v hm] at h
    refine ⟨P_v /ₘ (Polynomial.X ^ m - 1), ?_⟩
    conv_lhs => arg 1; rw [h]
    ring
  have hPv_map_dvd : ((Polynomial.X : Polynomial (Polynomial ℤ)) ^ m - 1) ∣
      Polynomial.map Polynomial.C P_v - P_v' := by
    rcases hPv_dvd with ⟨K, hK⟩
    refine ⟨Polynomial.map Polynomial.C K, ?_⟩
    have hmap := congrArg (Polynomial.map Polynomial.C) hK
    have hP_v'_eq : Polynomial.map Polynomial.C
        (∑ b : Fin m, Polynomial.C (coeffMod P_v m b) * Polynomial.X ^ b.val) = P_v' := by
      simp [P_v', Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow]
    rw [Polynomial.map_sub, hP_v'_eq, Polynomial.map_mul, Polynomial.map_sub,
      Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one] at hmap
    exact hmap
  let G := Polynomial.C Q_u * fiberBivariate F_set * Polynomial.map Polynomial.C P_v
  let G' := Polynomial.C Q_u * fiberBivariate F_set * P_v'
  have hG_G' : ((Polynomial.X : Polynomial (Polynomial ℤ)) ^ m - 1) ∣ G - G' := by
    have hsub : G - G' =
        Polynomial.C Q_u * fiberBivariate F_set * (Polynomial.map Polynomial.C P_v - P_v') := by
      dsimp [G, G']; ring
    rw [hsub]
    exact dvd_mul_of_dvd_right hPv_map_dvd _
  let R : Polynomial (Polynomial ℤ) :=
    ∑ s : Fin m, Polynomial.C (Q_u * fiberSliceLeft F_set P_v s) * Polynomial.X ^ s.val
  have hG'_expand : G' = ∑ p ∈ F_set, ∑ b : Fin m,
      Polynomial.C (Q_u * Polynomial.X ^ p.1.val * Polynomial.C (coeffMod P_v m b)) *
        Polynomial.X ^ (p.2.val + b.val) := by
    have h1 : Polynomial.C Q_u * fiberBivariate F_set =
        ∑ p ∈ F_set, Polynomial.C (Q_u * Polynomial.X ^ p.1.val) * Polynomial.X ^ p.2.val := by
      dsimp [fiberBivariate]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [map_mul, mul_assoc]
    dsimp [G', P_v']
    rw [h1, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [map_mul, pow_add]
    ring
  let R' : Polynomial (Polynomial ℤ) :=
    ∑ p ∈ F_set, ∑ b : Fin m,
      Polynomial.C (Q_u * Polynomial.X ^ p.1.val * Polynomial.C (coeffMod P_v m b)) *
        Polynomial.X ^ (p.2 + b).val
  have hG'_R' : ((Polynomial.X : Polynomial (Polynomial ℤ)) ^ m - 1) ∣ G' - R' := by
    rw [hG'_expand]
    dsimp [R']
    simp_rw [← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun p _ => Finset.dvd_sum fun b _ => ?_
    rw [← mul_sub, Fin.val_add]
    exact dvd_mul_of_dvd_right (X_pow_sub_one_dvd_bivariate_sub_mod (p.2.val + b.val)) _
  have hR'_eq_R : R' = R := by
    ext1; ext1 k
    dsimp [R', R]
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    by_cases hk : k < m
    · let s : Fin m := ⟨k, hk⟩
      have hR_val : (∑ s' : Fin m,
          if k = s'.val then Q_u * fiberSliceLeft F_set P_v s' else 0) =
          Q_u * fiberSliceLeft F_set P_v s := by
        rw [Finset.sum_eq_single s]
        · simp [s]
        · intro s' _ hs'
          rw [ite_eq_right]
          intro h
          exact hs' (Fin.ext h.symm)
        · intro h; exact absurd (Finset.mem_univ s) h
      rw [hR_val]
      dsimp [fiberSliceLeft]
      rw [Finset.mul_sum]
      have hfib_sum : (∑ r : Fin n, Q_u *
          (Polynomial.C (∑ b : Fin m,
              (if (r, s - b) ∈ F_set then (1 : ℤ) else 0) * coeffMod P_v m b) *
            Polynomial.X ^ r.val)) =
          ∑ r : Fin n, ∑ b : Fin m,
            if (r, s - b) ∈ F_set then
              Q_u * Polynomial.X ^ r.val * Polynomial.C (coeffMod P_v m b)
            else 0 := by
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [map_sum, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        split_ifs <;> simp [mul_left_comm, mul_comm]
      rw [hfib_sum]
      have hLHS_sum : (∑ p ∈ F_set, ∑ b : Fin m,
          if k = (p.2 + b).val then
            Q_u * Polynomial.X ^ p.1.val * Polynomial.C (coeffMod P_v m b)
          else 0) =
          ∑ p ∈ F_set, ∑ b : Fin m,
            if p.2 = s - b then
              Q_u * Polynomial.X ^ p.1.val * Polynomial.C (coeffMod P_v m b)
            else 0 := by
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun b _ => ?_
        have hiff : k = (p.2 + b).val ↔ p.2 = s - b := by
          constructor
          · intro h; exact eq_sub_of_add_eq (Fin.ext h.symm)
          · intro h; exact congrArg Fin.val (eq_add_of_sub_eq h.symm)
        rw [if_congr hiff rfl rfl]
      rw [hLHS_sum, Finset.sum_comm]
      have hswap : (∑ b : Fin m, ∑ p ∈ F_set,
          if p.2 = s - b then
            Q_u * Polynomial.X ^ p.1.val * Polynomial.C (coeffMod P_v m b)
          else 0) =
          ∑ b : Fin m, ∑ r : Fin n,
            if (r, s - b) ∈ F_set then
              Q_u * Polynomial.X ^ r.val * Polynomial.C (coeffMod P_v m b)
            else 0 := by
        refine Finset.sum_congr rfl fun b _ => ?_
        have huniv : (Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin m)) =
            (Finset.univ : Finset (Fin n × Fin m)) := Finset.univ_product_univ
        calc
          (∑ p ∈ F_set, if p.2 = s - b then
              Q_u * Polynomial.X ^ p.1.val * Polynomial.C (coeffMod P_v m b) else 0)
              = ∑ p ∈ (Finset.univ : Finset (Fin n × Fin m)).filter (· ∈ F_set),
                  if p.2 = s - b then
                    Q_u * Polynomial.X ^ p.1.val * Polynomial.C (coeffMod P_v m b) else 0 := by
            have hfilt : (Finset.univ : Finset (Fin n × Fin m)).filter (· ∈ F_set) = F_set := by
              ext x; simp
            rw [hfilt]
          _ = ∑ p : Fin n × Fin m, if p ∈ F_set ∧ p.2 = s - b then
                Q_u * Polynomial.X ^ p.1.val * Polynomial.C (coeffMod P_v m b) else 0 := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun p _ => ?_
            by_cases hp : p ∈ F_set <;> by_cases hps : p.2 = s - b <;> simp [hp, hps]
          _ = ∑ r : Fin n, ∑ t : Fin m, if (r, t) ∈ F_set ∧ t = s - b then
                Q_u * Polynomial.X ^ r.val * Polynomial.C (coeffMod P_v m b) else 0 := by
            rw [← huniv, Finset.sum_product]
          _ = ∑ r : Fin n, if (r, s - b) ∈ F_set then
                Q_u * Polynomial.X ^ r.val * Polynomial.C (coeffMod P_v m b) else 0 := by
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [Finset.sum_eq_single (s - b)]
            · simp
            · intro t _ ht; simp [ht]
            · intro h; exact absurd (Finset.mem_univ _) h
      rw [hswap, Finset.sum_comm]
    · have hL0 : (∑ p ∈ F_set, ∑ b : Fin m,
          if k = (p.2 + b).val then
            Q_u * Polynomial.X ^ p.1.val * Polynomial.C (coeffMod P_v m b)
          else 0) = 0 := by
        refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun b _ => ?_
        have hp2b : (p.2 + b).val < m := (p.2 + b).isLt
        have hne : k ≠ (p.2 + b).val := by omega
        simp [hne]
      have hR0 : (∑ s : Fin m,
          if k = s.val then Q_u * fiberSliceLeft F_set P_v s else 0) = 0 := by
        refine Finset.sum_eq_zero fun s _ => ?_
        have hne : k ≠ s.val := by omega
        simp [hne]
      rw [hL0, hR0]
  have hRHS_eq : Polynomial.C (geomPoly n) * Polynomial.map Polynomial.C (geomPoly m) =
      ∑ s : Fin m, Polynomial.C (geomPoly n) * Polynomial.X ^ s.val := by
    conv_lhs => rhs; rw [geomPoly]
    rw [Polynomial.map_sum, Finset.mul_sum, Finset.sum_range]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp [Polynomial.map_pow, Polynomial.map_X]
  have hslice_dvd : ∀ s : Fin m, ∃ A_s : Polynomial ℤ,
      Q_u * fiberSliceLeft F_set P_v s - geomPoly n = (Polynomial.X ^ n - 1) * A_s :=
    fun s => fiberSliceLeft_cong_of_conv hn hm hconv s
  choose A_s hA_s using hslice_dvd
  have hR_RHS : R - Polynomial.C (geomPoly n) * Polynomial.map Polynomial.C (geomPoly m) =
      Polynomial.C (Polynomial.X ^ n - 1) * ∑ s : Fin m, Polynomial.C (A_s s) * Polynomial.X ^ s.val := by
    rw [hRHS_eq]
    dsimp [R]
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← sub_mul, ← map_sub, hA_s s, map_mul]
    ring
  rcases dvd_add hG_G' hG'_R' with ⟨B, hB⟩
  have hG_R : G - R = ((Polynomial.X : Polynomial (Polynomial ℤ)) ^ m - 1) * B := by
    rw [← hR'_eq_R]
    calc
      G - R' = (G - G') + (G' - R') := by ring
      _ = ((Polynomial.X : Polynomial (Polynomial ℤ)) ^ m - 1) * B := hB
  refine ⟨∑ s : Fin m, Polynomial.C (A_s s) * Polynomial.X ^ s.val, B, ?_⟩
  calc
    G - Polynomial.C (geomPoly n) * Polynomial.map Polynomial.C (geomPoly m)
        = (R - Polynomial.C (geomPoly n) * Polynomial.map Polynomial.C (geomPoly m)) + (G - R) := by
      ring
    _ = Polynomial.C (Polynomial.X ^ n - 1) * ∑ s : Fin m, Polynomial.C (A_s s) * Polynomial.X ^ s.val +
          ((Polynomial.X : Polynomial (Polynomial ℤ)) ^ m - 1) * B := by
      rw [hR_RHS, hG_R]

theorem fiberProjLeft_cong_of_conv
    {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {F_set : Finset (Fin n × Fin m)} {Q_u P_v : Polynomial ℤ}
    (hconv : ∀ r : Fin n, ∀ s : Fin m,
      (∑ a : Fin n, ∑ b : Fin m,
        coeffMod Q_u n a * (if (r - a, s - b) ∈ F_set then (1 : ℤ) else 0) *
          coeffMod P_v m b) = 1) :
    (Polynomial.X ^ n - 1 : Polynomial ℤ) ∣
      Q_u * fiberProjLeft F_set * Polynomial.C (P_v.eval 1) -
        Polynomial.C (m : ℤ) * geomPoly n := by
  obtain ⟨A, B, hAB⟩ := bivariate_cong_of_conv hn hm hconv
  refine ⟨A.eval 1, ?_⟩
  have hev := congrArg (Polynomial.eval (1 : Polynomial ℤ)) hAB
  simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
    one_pow, sub_self, zero_mul, add_zero, fiberBivariate_eval_one] at hev
  have hmap_eval : (Polynomial.map Polynomial.C P_v).eval (1 : Polynomial ℤ) =
      Polynomial.C (P_v.eval 1) := by
    rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
    simp [Polynomial.eval_eq_sum_range, map_sum]
  have hgeom_eval : (Polynomial.map Polynomial.C (geomPoly m)).eval (1 : Polynomial ℤ) =
      Polynomial.C (m : ℤ) := by
    rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
    have hm_ev := geomPoly_eval_one m
    rw [Polynomial.eval_eq_sum_range] at hm_ev
    simp [← hm_ev, map_sum]
  rw [hmap_eval, hgeom_eval] at hev
  calc
    Q_u * fiberProjLeft F_set * Polynomial.C (P_v.eval 1) - Polynomial.C (m : ℤ) * geomPoly n
        = Q_u * fiberProjLeft F_set * Polynomial.C (P_v.eval 1) -
            geomPoly n * Polynomial.C (m : ℤ) := by ring
    _ = (Polynomial.X ^ n - 1) * A.eval 1 := hev

theorem fiberProjRight_cong_of_conv
    {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {F_set : Finset (Fin n × Fin m)} {Q_u P_v : Polynomial ℤ}
    (hconv : ∀ r : Fin n, ∀ s : Fin m,
      (∑ a : Fin n, ∑ b : Fin m,
        coeffMod Q_u n a * (if (r - a, s - b) ∈ F_set then (1 : ℤ) else 0) *
          coeffMod P_v m b) = 1) :
    (Polynomial.X ^ m - 1 : Polynomial ℤ) ∣
      Polynomial.C (Q_u.eval 1) * fiberProjRight F_set * P_v -
        Polynomial.C (n : ℤ) * geomPoly m := by
  have : NeZero n := ⟨by omega⟩
  have : NeZero m := ⟨by omega⟩
  rw [dvd_X_pow_sub_one_sub_iff_coeffMod _ _ hm]
  intro s
  have hmul_sum : ∀ b : Fin m,
      coeffMod (Polynomial.C (Q_u.eval 1) * fiberProjRight F_set) m b =
        Q_u.eval 1 * (Finset.univ.filter (fun a : Fin n => (a, b) ∈ F_set)).card := by
    intro b
    have hC_deg : (Polynomial.C (Q_u.eval 1) * fiberProjRight F_set).natDegree < m := by
      refine (Polynomial.natDegree_C_mul_le _ _).trans_lt (fiberProjRight_natDegree_lt hm F_set)
    rw [coeffMod_eq_sum_of_natDegree_le _ (by omega : _ ≤ m - 1)]
    have hsub : m - 1 + 1 = m := by omega
    rw [hsub]
    have hfilt : (Finset.range m).filter (fun i => i % m = b.val) = {b.val} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      constructor
      · rintro ⟨hi, hmod⟩; rwa [Nat.mod_eq_of_lt hi] at hmod
      · rintro rfl; exact ⟨b.isLt, Nat.mod_eq_of_lt b.isLt⟩
    rw [hfilt, Finset.sum_singleton, Polynomial.coeff_C_mul, fiberProjRight_coeff]
  have hRHS_mod : coeffMod (Polynomial.C (n : ℤ) * geomPoly m) m s = (n : ℤ) := by
    have hdeg : (Polynomial.C (n : ℤ) * geomPoly m).natDegree < m := by
      refine (Polynomial.natDegree_C_mul_le _ _).trans_lt (geomPoly_natDegree_lt hm)
    rw [coeffMod_eq_sum_of_natDegree_le _ (by omega : _ ≤ m - 1)]
    have hsub : m - 1 + 1 = m := by omega
    rw [hsub]
    have hfilt : (Finset.range m).filter (fun i => i % m = s.val) = {s.val} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      constructor
      · rintro ⟨hi, hmod⟩; rwa [Nat.mod_eq_of_lt hi] at hmod
      · rintro rfl; exact ⟨s.isLt, Nat.mod_eq_of_lt s.isLt⟩
    rw [hfilt, Finset.sum_singleton, Polynomial.coeff_C_mul, geomPoly, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_X_pow]
    rw [Finset.sum_eq_single s.val]
    · simp
    · intro j _ hj; simp [Ne.symm hj]
    · intro h; exact absurd (Finset.mem_range.mpr s.isLt) h
  rw [coeffMod_mul _ _ hm s, hRHS_mod]
  simp_rw [hmul_sum, ← sum_coeffMod Q_u hn]
  calc
    (∑ b : Fin m,
        (∑ r : Fin n, coeffMod Q_u n r) *
          ↑(Finset.filter (fun a => (a, b) ∈ F_set) Finset.univ).card *
          coeffMod P_v m (s - b))
        = ∑ b : Fin m, ∑ r : Fin n,
            (∑ a : Fin n, coeffMod Q_u n a) *
              (if (r, b) ∈ F_set then (1 : ℤ) else 0) * coeffMod P_v m (s - b) := by
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.card_filter, Nat.cast_sum]
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      split_ifs <;> simp [mul_comm]
    _ = ∑ r : Fin n, ∑ b : Fin m,
          (∑ a : Fin n, coeffMod Q_u n a) *
            (if (r, b) ∈ F_set then (1 : ℤ) else 0) * coeffMod P_v m (s - b) := Finset.sum_comm
    _ = ∑ r : Fin n, ∑ b : Fin m, ∑ a : Fin n,
          coeffMod Q_u n a * (if (r, b) ∈ F_set then (1 : ℤ) else 0) * coeffMod P_v m (s - b) := by
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun b _ => ?_
      simp_rw [Finset.sum_mul]
    _ = ∑ r : Fin n, ∑ a : Fin n, ∑ b : Fin m,
          coeffMod Q_u n a * (if (r, b) ∈ F_set then (1 : ℤ) else 0) * coeffMod P_v m (s - b) := by
      refine Finset.sum_congr rfl fun r _ => Finset.sum_comm
    _ = ∑ a : Fin n, ∑ r : Fin n, ∑ b : Fin m,
          coeffMod Q_u n a * (if (r, b) ∈ F_set then (1 : ℤ) else 0) * coeffMod P_v m (s - b) :=
      Finset.sum_comm
    _ = ∑ a : Fin n, ∑ r : Fin n, ∑ b : Fin m,
          coeffMod Q_u n a * (if (r - a, s - b) ∈ F_set then (1 : ℤ) else 0) *
            coeffMod P_v m b := by
      refine Finset.sum_congr rfl fun a _ => ?_
      refine (Equiv.sum_comp (Equiv.subRight a) (fun r : Fin n => ∑ b : Fin m,
        coeffMod Q_u n a * (if (r, b) ∈ F_set then (1 : ℤ) else 0) *
          coeffMod P_v m (s - b))).symm.trans (Finset.sum_congr rfl fun r _ => ?_)
      refine (Equiv.sum_comp (Equiv.subLeft s) (fun b : Fin m =>
        coeffMod Q_u n a * (if (r - a, b) ∈ F_set then (1 : ℤ) else 0) *
          coeffMod P_v m (s - b))).symm.trans (Finset.sum_congr rfl fun b _ => ?_)
      simp [sub_sub_cancel]
    _ = ∑ r : Fin n, ∑ a : Fin n, ∑ b : Fin m,
          coeffMod Q_u n a * (if (r - a, s - b) ∈ F_set then (1 : ℤ) else 0) *
            coeffMod P_v m b := Finset.sum_comm
    _ = ∑ _r : Fin n, (1 : ℤ) := Finset.sum_congr rfl fun r _ => hconv r s
    _ = (n : ℤ) := by simp

theorem fiber_eval_one_of_conv
    {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {F_set : Finset (Fin n × Fin m)} {Q_u P_v : Polynomial ℤ}
    (hconv : ∀ r : Fin n, ∀ s : Fin m,
      (∑ a : Fin n, ∑ b : Fin m,
        coeffMod Q_u n a * (if (r - a, s - b) ∈ F_set then (1 : ℤ) else 0) *
          coeffMod P_v m b) = 1) :
    Q_u.eval 1 * (F_set.card : ℤ) * P_v.eval 1 = (n : ℤ) * (m : ℤ) := by
  have hdvd := fiberProjLeft_cong_of_conv hn hm hconv
  rcases hdvd with ⟨K, hK⟩
  have hev := congrArg (Polynomial.eval (1 : ℤ)) hK
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_one, one_pow, sub_self, zero_mul, sub_eq_zero,
    Polynomial.eval_C, fiberProjLeft_eval_one, geomPoly_eval_one] at hev
  rw [hev, mul_comm]

/-- Algebraic equivalence used in Section 3 (`Order30Core.lean`):
for `P_u * Q_u = geomPoly n` (`n ≥ 1`), `X^n - 1 ∣ Q_u * S - h * [n]_u` iff
`P_u ∣ S ∧ S.eval 1 = h * P_u.eval 1`. -/
theorem dvd_X_pow_sub_one_iff_dvd_and_eval
    {n : ℕ} (hn : 1 ≤ n) {P_u Q_u : Polynomial ℤ} (hPQ : P_u * Q_u = geomPoly n)
    (S : Polynomial ℤ) (h : ℤ) :
    (Polynomial.X ^ n - 1 : Polynomial ℤ) ∣ Q_u * S - Polynomial.C h * geomPoly n ↔
      P_u ∣ S ∧ S.eval 1 = h * P_u.eval 1 := by
  have hQ_ne : Q_u ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hPQ
    exact geomPoly_ne_zero hn hPQ.symm
  have hP_eval1 : P_u.eval 1 ≠ 0 := by
    intro h0
    have hev := congrArg (Polynomial.eval (1 : ℤ)) hPQ
    rw [Polynomial.eval_mul, h0, zero_mul, geomPoly_eval_one] at hev
    omega
  have hXn : (Polynomial.X ^ n - 1 : Polynomial ℤ) = Q_u * ((Polynomial.X - 1) * P_u) := by
    rw [← X_sub_one_mul_geomPoly, ← hPQ]
    ring
  have hnum : Q_u * S - Polynomial.C h * geomPoly n = Q_u * (S - Polynomial.C h * P_u) := by
    rw [← hPQ]; ring
  rw [hXn, hnum, mul_dvd_mul_iff_left hQ_ne]
  constructor
  · rintro ⟨K, hK⟩
    refine ⟨⟨Polynomial.C h + (Polynomial.X - 1) * K, ?_⟩, ?_⟩
    · calc
        S = Polynomial.C h * P_u + (S - Polynomial.C h * P_u) := by ring
        _ = Polynomial.C h * P_u + (Polynomial.X - 1) * P_u * K := by rw [hK]
        _ = P_u * (Polynomial.C h + (Polynomial.X - 1) * K) := by ring
    · have hev := congrArg (Polynomial.eval (1 : ℤ)) hK
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_one,
        sub_self, zero_mul, Polynomial.eval_C, sub_eq_zero] at hev
      exact hev
  · rintro ⟨⟨R, rfl⟩, hS1⟩
    have hR1 : R.eval 1 = h := by
      rw [Polynomial.eval_mul, mul_comm] at hS1
      exact mul_right_cancel₀ hP_eval1 (by simpa [mul_comm] using hS1)
    have hroot : (R - Polynomial.C h).IsRoot 1 := by
      simp [Polynomial.IsRoot, hR1]
    obtain ⟨K, hK⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
    refine ⟨K, ?_⟩
    calc
      P_u * R - Polynomial.C h * P_u = P_u * (R - Polynomial.C h) := by ring
      _ = P_u * ((Polynomial.X - Polynomial.C 1) * K) := by rw [hK]
      _ = (Polynomial.X - 1) * P_u * K := by simp; ring

/-- Equivalent `%ₘ (X^n - 1)` characterization of `dvd_X_pow_sub_one_iff_dvd_and_eval`. -/
theorem modByMonic_X_pow_sub_one_iff_dvd_and_eval
    {n : ℕ} (hn : 1 ≤ n) {P_u Q_u : Polynomial ℤ} (hPQ : P_u * Q_u = geomPoly n)
    (S : Polynomial ℤ) (h : ℤ) :
    (Q_u * S) %ₘ (Polynomial.X ^ n - 1) = Polynomial.C h * geomPoly n ↔
      P_u ∣ S ∧ S.eval 1 = h * P_u.eval 1 := by
  have hmon := Polynomial.monic_X_pow_sub_C (1 : ℤ) (by omega : n ≠ 0)
  have hdeg : (Polynomial.C h * geomPoly n).degree < (Polynomial.X ^ n - 1 : Polynomial ℤ).degree := by
    rw [degree_X_pow_sub_one hn]
    exact Polynomial.degree_le_natDegree.trans_lt
      (WithBot.coe_lt_coe.mpr ((Polynomial.natDegree_C_mul_le h (geomPoly n)).trans_lt (geomPoly_natDegree_lt hn)))
  rw [← dvd_X_pow_sub_one_iff_dvd_and_eval hn hPQ S h]
  constructor
  · intro heq
    refine ⟨(Q_u * S) /ₘ (Polynomial.X ^ n - 1), ?_⟩
    have hdiv := Polynomial.modByMonic_add_div (Q_u * S) (Polynomial.X ^ n - 1)
    rw [heq] at hdiv
    calc
      Q_u * S - Polynomial.C h * geomPoly n
          = (Polynomial.C h * geomPoly n + (Polynomial.X ^ n - 1) * ((Q_u * S) /ₘ (Polynomial.X ^ n - 1))) -
              Polynomial.C h * geomPoly n := by rw [hdiv]
      _ = (Polynomial.X ^ n - 1) * ((Q_u * S) /ₘ (Polynomial.X ^ n - 1)) := by ring
  · rintro ⟨K, hK⟩
    have hqs : Polynomial.C h * geomPoly n + (Polynomial.X ^ n - 1) * K = Q_u * S := by
      rw [← hK]; ring
    exact (Polynomial.div_modByMonic_unique K _ hmon ⟨hqs, hdeg⟩).2

/-- Symmetric right-side equivalence: `X^m - 1 ∣ S * P_v - h * [m]_v` iff
`Q_v ∣ S ∧ S.eval 1 = h * Q_v.eval 1`. -/
theorem dvd_X_pow_sub_one_right_iff_dvd_and_eval
    {m : ℕ} (hm : 1 ≤ m) {P_v Q_v : Polynomial ℤ} (hPQ : P_v * Q_v = geomPoly m)
    (S : Polynomial ℤ) (h : ℤ) :
    (Polynomial.X ^ m - 1 : Polynomial ℤ) ∣ S * P_v - Polynomial.C h * geomPoly m ↔
      Q_v ∣ S ∧ S.eval 1 = h * Q_v.eval 1 := by
  have hPQ' : Q_v * P_v = geomPoly m := by rw [mul_comm]; exact hPQ
  rw [mul_comm S P_v]
  exact dvd_X_pow_sub_one_iff_dvd_and_eval hm hPQ' S h

-- Marker and nomarker specializations of the polynomial & slice congruences

theorem lemma_1_fiber_marker_poly
    {A : Type*} [Fintype A] [DecidableEq A] {C : Set (List A)}
    (hC : IsMaximalCode C) (hCfin : C.Finite)
    {P Q : WordSeries A ℤ} (hPfin : (wsSupport P).Finite) (hQfin : (wsSupport Q).Finite)
    (hP0 : P [] = 1) (hQ0 : Q [] = 1)
    (heq : wsSub (wsChar C) wsOne = wsMul P (wsMul (wsSub (wsAlpha A) wsOne) Q))
    {u v h : A} (hhu : h ≠ u) (hhv : h ≠ v)
    {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hun : List.replicate n u ∈ C) (hvm : List.replicate m v ∈ C) :
    ∃ A_poly B_poly : Polynomial (Polynomial ℤ),
      Polynomial.C (wsEvalUnivariate u hQfin) *
          fiberBivariate (markerFiberSet C hCfin u v h n m hn hm) *
          Polynomial.map Polynomial.C (wsEvalUnivariate v hPfin) -
          Polynomial.C (geomPoly n) * Polynomial.map Polynomial.C (geomPoly m) =
        Polynomial.C (Polynomial.X ^ n - 1) * A_poly +
          ((Polynomial.X : Polynomial (Polynomial ℤ)) ^ m - 1) * B_poly :=
  bivariate_cong_of_conv hn hm
    (lemma_1_fiber_marker_conv hC hCfin hPfin hQfin hP0 hQ0 heq hhu hhv hn hm hun hvm)

theorem lemma_1_fiber_marker_eval_one
    {A : Type*} [Fintype A] [DecidableEq A] {C : Set (List A)}
    (hC : IsMaximalCode C) (hCfin : C.Finite)
    {P Q : WordSeries A ℤ} (hPfin : (wsSupport P).Finite) (hQfin : (wsSupport Q).Finite)
    (hP0 : P [] = 1) (hQ0 : Q [] = 1)
    (heq : wsSub (wsChar C) wsOne = wsMul P (wsMul (wsSub (wsAlpha A) wsOne) Q))
    {u v h : A} (hhu : h ≠ u) (hhv : h ≠ v)
    {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hun : List.replicate n u ∈ C) (hvm : List.replicate m v ∈ C) :
    (wsEvalUnivariate u hQfin).eval 1 *
        ((markerFiberSet C hCfin u v h n m hn hm).card : ℤ) *
        (wsEvalUnivariate v hPfin).eval 1 = (n : ℤ) * (m : ℤ) :=
  fiber_eval_one_of_conv hn hm
    (lemma_1_fiber_marker_conv hC hCfin hPfin hQfin hP0 hQ0 heq hhu hhv hn hm hun hvm)

theorem lemma_1_fiber_marker_proj_left
    {A : Type*} [Fintype A] [DecidableEq A] {C : Set (List A)}
    (hC : IsMaximalCode C) (hCfin : C.Finite)
    {P Q : WordSeries A ℤ} (hPfin : (wsSupport P).Finite) (hQfin : (wsSupport Q).Finite)
    (hP0 : P [] = 1) (hQ0 : Q [] = 1)
    (heq : wsSub (wsChar C) wsOne = wsMul P (wsMul (wsSub (wsAlpha A) wsOne) Q))
    {u v h : A} (hhu : h ≠ u) (hhv : h ≠ v)
    {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hun : List.replicate n u ∈ C) (hvm : List.replicate m v ∈ C) :
    (Polynomial.X ^ n - 1 : Polynomial ℤ) ∣
      wsEvalUnivariate u hQfin * fiberProjLeft (markerFiberSet C hCfin u v h n m hn hm) *
          Polynomial.C ((wsEvalUnivariate v hPfin).eval 1) -
        Polynomial.C (m : ℤ) * geomPoly n :=
  fiberProjLeft_cong_of_conv hn hm
    (lemma_1_fiber_marker_conv hC hCfin hPfin hQfin hP0 hQ0 heq hhu hhv hn hm hun hvm)

theorem lemma_1_fiber_nomarker_poly
    {A : Type*} [Fintype A] [DecidableEq A] {C : Set (List A)}
    (hC : IsMaximalCode C) (hCfin : C.Finite)
    {P Q : WordSeries A ℤ} (hPfin : (wsSupport P).Finite) (hQfin : (wsSupport Q).Finite)
    (hP0 : P [] = 1) (hQ0 : Q [] = 1)
    (heq : wsSub (wsChar C) wsOne = wsMul P (wsMul (wsSub (wsAlpha A) wsOne) Q))
    {u v : A} (huv : u ≠ v)
    {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hun : List.replicate n u ∈ C) (hvm : List.replicate m v ∈ C) :
    ∃ A_poly B_poly : Polynomial (Polynomial ℤ),
      Polynomial.C (wsEvalUnivariate u hQfin) *
          fiberBivariate (nomarkerFiberSet C hCfin u v n m hn hm) *
          Polynomial.map Polynomial.C (wsEvalUnivariate v hPfin) -
          Polynomial.C (geomPoly n) * Polynomial.map Polynomial.C (geomPoly m) =
        Polynomial.C (Polynomial.X ^ n - 1) * A_poly +
          ((Polynomial.X : Polynomial (Polynomial ℤ)) ^ m - 1) * B_poly :=
  bivariate_cong_of_conv hn hm
    (lemma_1_fiber_nomarker_conv hC hCfin hPfin hQfin hP0 hQ0 heq huv hn hm hun hvm)

theorem lemma_1_fiber_nomarker_eval_one
    {A : Type*} [Fintype A] [DecidableEq A] {C : Set (List A)}
    (hC : IsMaximalCode C) (hCfin : C.Finite)
    {P Q : WordSeries A ℤ} (hPfin : (wsSupport P).Finite) (hQfin : (wsSupport Q).Finite)
    (hP0 : P [] = 1) (hQ0 : Q [] = 1)
    (heq : wsSub (wsChar C) wsOne = wsMul P (wsMul (wsSub (wsAlpha A) wsOne) Q))
    {u v : A} (huv : u ≠ v)
    {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hun : List.replicate n u ∈ C) (hvm : List.replicate m v ∈ C) :
    (wsEvalUnivariate u hQfin).eval 1 *
        ((nomarkerFiberSet C hCfin u v n m hn hm).card : ℤ) *
        (wsEvalUnivariate v hPfin).eval 1 = (n : ℤ) * (m : ℤ) :=
  fiber_eval_one_of_conv hn hm
    (lemma_1_fiber_nomarker_conv hC hCfin hPfin hQfin hP0 hQ0 heq huv hn hm hun hvm)

theorem lemma_1_fiber_nomarker_proj_left
    {A : Type*} [Fintype A] [DecidableEq A] {C : Set (List A)}
    (hC : IsMaximalCode C) (hCfin : C.Finite)
    {P Q : WordSeries A ℤ} (hPfin : (wsSupport P).Finite) (hQfin : (wsSupport Q).Finite)
    (hP0 : P [] = 1) (hQ0 : Q [] = 1)
    (heq : wsSub (wsChar C) wsOne = wsMul P (wsMul (wsSub (wsAlpha A) wsOne) Q))
    {u v : A} (huv : u ≠ v)
    {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hun : List.replicate n u ∈ C) (hvm : List.replicate m v ∈ C) :
    (Polynomial.X ^ n - 1 : Polynomial ℤ) ∣
      wsEvalUnivariate u hQfin * fiberProjLeft (nomarkerFiberSet C hCfin u v n m hn hm) *
          Polynomial.C ((wsEvalUnivariate v hPfin).eval 1) -
        Polynomial.C (m : ℤ) * geomPoly n :=
  fiberProjLeft_cong_of_conv hn hm
    (lemma_1_fiber_nomarker_conv hC hCfin hPfin hQfin hP0 hQ0 heq huv hn hm hun hvm)

-- Row/column projection corollaries for `m = 2` (and `n = 2`) used in Section 3 (`Order30Core.lean`).

/-- When `m = 2` and `P_v = 1`, each slice `s : Fin 2` of `F_set` yields
`S = fiberSliceLeft F_set 1 s` with `S.natDegree < n`, `S.coeff r = 1_{(r, s) ∈ F_set}`,
`P_u ∣ S`, and `S.eval 1 = P_u.eval 1`. -/
theorem row_slice_of_P_eq_one
    {n : ℕ} (hn : 1 ≤ n) {F_set : Finset (Fin n × Fin 2)}
    {P_u Q_u : Polynomial ℤ} (hPQ : P_u * Q_u = geomPoly n)
    (hconv : ∀ r : Fin n, ∀ s : Fin 2,
      (∑ a : Fin n, ∑ b : Fin 2,
        coeffMod Q_u n a * (if (r - a, s - b) ∈ F_set then (1 : ℤ) else 0) *
          coeffMod (1 : Polynomial ℤ) 2 b) = 1)
    (s : Fin 2) :
    let S := fiberSliceLeft F_set 1 s
    S.natDegree < n ∧
      (∀ r : Fin n, S.coeff r.val = if (r, s) ∈ F_set then 1 else 0) ∧
      P_u ∣ S ∧ S.eval 1 = P_u.eval 1 := by
  intro S
  refine ⟨fiberSliceLeft_natDegree_lt hn F_set 1 s, fun r => ?_, ?_⟩
  · rw [fiberSliceLeft_coeff]
    rw [Finset.sum_eq_single (0 : Fin 2)]
    · simp [coeffMod_one (by omega : 1 ≤ 2)]
    · intro b _ hb
      have hb0 : b.val ≠ 0 := fun h => hb (Fin.ext h)
      simp [coeffMod_one (by omega : 1 ≤ 2), hb0]
    · intro h; exact absurd (Finset.mem_univ (0 : Fin 2)) h
  · have hdvd := fiberSliceLeft_cong_of_conv hn (by omega : 1 ≤ 2) hconv s
    have h1 := (dvd_X_pow_sub_one_iff_dvd_and_eval hn hPQ S 1).mp (by simpa using hdvd)
    simpa using h1

/-- When `m = 2` and `P_v = 1`, the total row projection `S = fiberProjLeft F_set` has
`S.natDegree < n`, `S.coeff r = #{b : Fin 2 | (r, b) ∈ F_set}`, `P_u ∣ S`, and
`S.eval 1 = 2 * P_u.eval 1`. -/
theorem row_proj_of_P_eq_one
    {n : ℕ} (hn : 1 ≤ n) {F_set : Finset (Fin n × Fin 2)}
    {P_u Q_u : Polynomial ℤ} (hPQ : P_u * Q_u = geomPoly n)
    (hconv : ∀ r : Fin n, ∀ s : Fin 2,
      (∑ a : Fin n, ∑ b : Fin 2,
        coeffMod Q_u n a * (if (r - a, s - b) ∈ F_set then (1 : ℤ) else 0) *
          coeffMod (1 : Polynomial ℤ) 2 b) = 1) :
    let S := fiberProjLeft F_set
    S.natDegree < n ∧
      (∀ r : Fin n, S.coeff r.val = ((Finset.univ.filter (fun b : Fin 2 => (r, b) ∈ F_set)).card : ℤ)) ∧
      P_u ∣ S ∧ S.eval 1 = 2 * P_u.eval 1 := by
  intro S
  refine ⟨fiberProjLeft_natDegree_lt hn F_set, fiberProjLeft_coeff F_set, ?_⟩
  have hdvd := fiberProjLeft_cong_of_conv hn (by omega : 1 ≤ 2) hconv
  simp only [Polynomial.eval_one, map_one, mul_one] at hdvd
  exact (dvd_X_pow_sub_one_iff_dvd_and_eval hn hPQ S 2).mp (by simpa using hdvd)

/-- When `m = 2` and `P_v = 1 + X`, the slice `S = fiberSliceLeft F_set (1 + X) 0` has
`S.natDegree < n`, `S.coeff r = #{b : Fin 2 | (r, b) ∈ F_set}`, `P_u ∣ S`, and
`S.eval 1 = P_u.eval 1`. -/
theorem row_proj_of_P_eq_one_add_X
    {n : ℕ} (hn : 1 ≤ n) {F_set : Finset (Fin n × Fin 2)}
    {P_u Q_u : Polynomial ℤ} (hPQ : P_u * Q_u = geomPoly n)
    (hconv : ∀ r : Fin n, ∀ s : Fin 2,
      (∑ a : Fin n, ∑ b : Fin 2,
        coeffMod Q_u n a * (if (r - a, s - b) ∈ F_set then (1 : ℤ) else 0) *
          coeffMod (1 + Polynomial.X : Polynomial ℤ) 2 b) = 1) :
    let S := fiberSliceLeft F_set (1 + Polynomial.X) 0
    S.natDegree < n ∧
      (∀ r : Fin n, S.coeff r.val = ((Finset.univ.filter (fun b : Fin 2 => (r, b) ∈ F_set)).card : ℤ)) ∧
      P_u ∣ S ∧ S.eval 1 = P_u.eval 1 := by
  intro S
  refine ⟨fiberSliceLeft_natDegree_lt hn F_set (1 + Polynomial.X) 0, fun r => ?_, ?_⟩
  · rw [fiberSliceLeft_coeff]
    simp_rw [coeffMod_one_add_X_two, mul_one, Finset.card_filter, Nat.cast_sum]
    have heqv := Equiv.sum_comp (Equiv.subLeft (0 : Fin 2))
      (fun b : Fin 2 => if (r, b) ∈ F_set then (1 : ℤ) else 0)
    simpa using heqv
  · have hdvd := fiberSliceLeft_cong_of_conv hn (by omega : 1 ≤ 2) hconv 0
    have h1 := (dvd_X_pow_sub_one_iff_dvd_and_eval hn hPQ S 1).mp (by simpa using hdvd)
    simpa using h1

/-- Symmetric column slice for `n = 2` and `Q_u = 1`: each slice `r : Fin 2` yields
`S = fiberSliceRight F_set 1 r` with `S.natDegree < m`, `S.coeff s = 1_{(r, s) ∈ F_set}`,
`Q_v ∣ S`, and `S.eval 1 = Q_v.eval 1`. -/
theorem col_slice_of_Q_eq_one
    {m : ℕ} (hm : 1 ≤ m) {F_set : Finset (Fin 2 × Fin m)}
    {P_v Q_v : Polynomial ℤ} (hPQ : P_v * Q_v = geomPoly m)
    (hconv : ∀ r : Fin 2, ∀ s : Fin m,
      (∑ a : Fin 2, ∑ b : Fin m,
        coeffMod (1 : Polynomial ℤ) 2 a * (if (r - a, s - b) ∈ F_set then (1 : ℤ) else 0) *
          coeffMod P_v m b) = 1)
    (r : Fin 2) :
    let S := fiberSliceRight F_set 1 r
    S.natDegree < m ∧
      (∀ s : Fin m, S.coeff s.val = if (r, s) ∈ F_set then 1 else 0) ∧
      Q_v ∣ S ∧ S.eval 1 = Q_v.eval 1 := by
  intro S
  refine ⟨fiberSliceRight_natDegree_lt hm F_set 1 r, fun s => ?_, ?_⟩
  · rw [fiberSliceRight_coeff]
    rw [Finset.sum_eq_single (0 : Fin 2)]
    · simp [coeffMod_one (by omega : 1 ≤ 2)]
    · intro a _ ha
      have ha0 : a.val ≠ 0 := fun h => ha (Fin.ext h)
      simp [coeffMod_one (by omega : 1 ≤ 2), ha0]
    · intro h; exact absurd (Finset.mem_univ (0 : Fin 2)) h
  · have hdvd := fiberSliceRight_cong_of_conv (by omega : 1 ≤ 2) hm hconv r
    have h1 := (dvd_X_pow_sub_one_right_iff_dvd_and_eval hm hPQ S 1).mp (by simpa using hdvd)
    simpa using h1

/-- Symmetric column projection for `n = 2` and `Q_u = 1 + X`:
`S = fiberSliceRight F_set (1 + X) 0` has `S.natDegree < m`,
`S.coeff s = #{a : Fin 2 | (a, s) ∈ F_set}`, `Q_v ∣ S`, and `S.eval 1 = Q_v.eval 1`. -/
theorem col_proj_of_Q_eq_one_add_X
    {m : ℕ} (hm : 1 ≤ m) {F_set : Finset (Fin 2 × Fin m)}
    {P_v Q_v : Polynomial ℤ} (hPQ : P_v * Q_v = geomPoly m)
    (hconv : ∀ r : Fin 2, ∀ s : Fin m,
      (∑ a : Fin 2, ∑ b : Fin m,
        coeffMod (1 + Polynomial.X : Polynomial ℤ) 2 a *
          (if (r - a, s - b) ∈ F_set then (1 : ℤ) else 0) * coeffMod P_v m b) = 1) :
    let S := fiberSliceRight F_set (1 + Polynomial.X) 0
    S.natDegree < m ∧
      (∀ s : Fin m, S.coeff s.val = ((Finset.univ.filter (fun a : Fin 2 => (a, s) ∈ F_set)).card : ℤ)) ∧
      Q_v ∣ S ∧ S.eval 1 = Q_v.eval 1 := by
  intro S
  refine ⟨fiberSliceRight_natDegree_lt hm F_set (1 + Polynomial.X) 0, fun s => ?_, ?_⟩
  · rw [fiberSliceRight_coeff]
    simp_rw [coeffMod_one_add_X_two, one_mul, Finset.card_filter, Nat.cast_sum]
    have heqv := Equiv.sum_comp (Equiv.subLeft (0 : Fin 2))
      (fun a : Fin 2 => if (a, s) ∈ F_set then (1 : ℤ) else 0)
    simpa using heqv
  · have hdvd := fiberSliceRight_cong_of_conv (by omega : 1 ≤ 2) hm hconv 0
    have h1 := (dvd_X_pow_sub_one_right_iff_dvd_and_eval hm hPQ S 1).mp (by simpa using hdvd)
    simpa using h1

end PolynomialCongruenceAndSlices

section PinsLemma

/-- **Pins Lemma**: If `p ≠ q` and `p^2, q^2, p q, p^2 q ∈ C`, then in any normalized
Reutenauer factorization `C - 1 = P (A - 1) Q`, we have `P_p = 1 + X`, `Q_p = 1`,
`P_q = 1`, `Q_q = 1 + X`. -/
theorem pins_orientation
    {A : Type*} [Fintype A] [DecidableEq A] {C : Set (List A)}
    (hC : IsMaximalCode C) (hCfin : C.Finite)
    {P Q : WordSeries A ℤ} (hPfin : (wsSupport P).Finite) (hQfin : (wsSupport Q).Finite)
    (hP0 : P [] = 1) (hQ0 : Q [] = 1)
    (heq : wsSub (wsChar C) wsOne = wsMul P (wsMul (wsSub (wsAlpha A) wsOne) Q))
    {p q : A} (hpq : p ≠ q)
    (hpp : [p, p] ∈ C) (hqq : [q, q] ∈ C) (hpq_mem : [p, q] ∈ C) (hppq : [p, p, q] ∈ C) :
    wsEvalUnivariate p hPfin = 1 + Polynomial.X ∧
    wsEvalUnivariate p hQfin = 1 ∧
    wsEvalUnivariate q hPfin = 1 ∧
    wsEvalUnivariate q hQfin = 1 + Polynomial.X := by
  have hpp' : List.replicate 2 p ∈ C := hpp
  have hqq' : List.replicate 2 q ∈ C := hqq
  have hp_split := square_code_split hC hCfin hPfin hQfin hP0 hQ0 heq hpp'
  have hq_split := square_code_split hC hCfin hPfin hQfin hP0 hQ0 heq hqq'
  let F_set := nomarkerFiberSet C hCfin p q 2 2 (by omega) (by omega)
  have heval1 : (wsEvalUnivariate p hQfin).eval 1 * (F_set.card : ℤ) *
      (wsEvalUnivariate q hPfin).eval 1 = 4 := by
    have h := lemma_1_fiber_nomarker_eval_one hC hCfin hPfin hQfin hP0 hQ0 heq hpq
      (by omega : 1 ≤ 2) (by omega : 1 ≤ 2) hpp' hqq'
    simpa [F_set] using h
  have h00 : ((0 : Fin 2), (0 : Fin 2)) ∈ F_set := by
    rw [mem_nomarkerFiberSet]
    exact Or.inl ⟨rfl, rfl⟩
  have h11 : ((1 : Fin 2), (1 : Fin 2)) ∈ F_set := by
    rw [mem_nomarkerFiberSet]
    exact Or.inr ⟨1, 1, by omega, by omega, hpq_mem, by decide, by decide⟩
  have h01 : ((0 : Fin 2), (1 : Fin 2)) ∈ F_set := by
    rw [mem_nomarkerFiberSet]
    exact Or.inr ⟨2, 1, by omega, by omega, hppq, by decide, by decide⟩
  have hsub : ({((0 : Fin 2), (0 : Fin 2)), ((1 : Fin 2), (1 : Fin 2)),
      ((0 : Fin 2), (1 : Fin 2))} : Finset (Fin 2 × Fin 2)) ⊆ F_set := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact h00
    · exact h11
    · exact h01
  have hcard : 3 ≤ F_set.card := by
    have h3 : ({((0 : Fin 2), (0 : Fin 2)), ((1 : Fin 2), (1 : Fin 2)),
        ((0 : Fin 2), (1 : Fin 2))} : Finset (Fin 2 × Fin 2)).card = 3 := by decide
    rw [← h3]
    exact Finset.card_le_card hsub
  rcases hp_split with ⟨hpP, hpQ⟩ | ⟨hpP, hpQ⟩ <;>
    rcases hq_split with ⟨hqP, hqQ⟩ | ⟨hqP, hqQ⟩
  · exfalso
    rw [hpQ, hqP] at heval1
    simp at heval1
    omega
  · exact ⟨hpP, hpQ, hqP, hqQ⟩
  · exfalso
    rw [hpQ, hqP] at heval1
    simp at heval1
    omega
  · exfalso
    rw [hpQ, hqP] at heval1
    simp at heval1
    omega

end PinsLemma

end ComplexityFMCInclusion
