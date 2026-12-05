import BoundedCodeFactors.Core

/-!
# Forced Codeword Boundary and Cut Bounds

This module formalizes §3.1 of the combined report (*A common codeword boundary*) for any
unnormalized bounded thin complex factorization `1 - C = P * (A - 1) * Q` of a code `C`:
- `BoundedThinComplexFactors`: unnormalized bounded thin complex factor record.
- `BoundedThinComplexFactors.of_exists`: existential witness packaging without rescaling.
- `BoundedThinComplexFactors.P_nil_mul_Q_nil`, `P_nil_ne_zero`, `Q_nil_ne_zero`,
  `one_le_P_bound_mul_Q_bound`.
- `wsMul_left_cancel_of_ne_zero` and `wsChar_univ_eq_Q_mul_Wstar_mul_P`:
  `A* = Q * C* * P`.
- `MidSplit` and `forced_boundary_identity`: for words `s = s_pre ++ s_suf` and
  `t = t_pre ++ t_suf` with omitted factors in `s_pre` and `t_suf` and a forced codeword
  boundary at `s_suf | t_pre`, `(Q * C*)[x ++ s] * (C* * P)[t ++ y] = 1`.
- `forced_boundary_const_and_cut_bounds`: constancy of `(Q * C*)[x ++ s]` and `(C* * P)[t ++ y]`,
  modulus bounds on `lamQ` and `lamP`, and interior cut-sum bounds.
- `sum_norm_le_four_mul_of_subsum_le` and `sum_norm_le_four_mul_of_nonempty_subsum_le`.
-/

set_option autoImplicit false

namespace BoundedCodeFactors

open BoundedCodeFactors.WordBasis

section Factors

/-- Unnormalized bounded thin complex factorization of a code `C`:
`C - 1 = P * (A - 1) * Q` with bounded thin complex factors `P, Q`. -/
structure BoundedThinComplexFactors (A : Type*) (C : Set (List A)) where
  P : WordSeries A ℂ
  Q : WordSeries A ℂ
  P_bound : ℝ
  Q_bound : ℝ
  P_bound_nonneg : 0 ≤ P_bound
  Q_bound_nonneg : 0 ≤ Q_bound
  P_le : ∀ w : List A, ‖P w‖ ≤ P_bound
  Q_le : ∀ w : List A, ‖Q w‖ ≤ Q_bound
  P_omitted : List A
  Q_omitted : List A
  P_omitted_ne_nil : P_omitted ≠ []
  Q_omitted_ne_nil : Q_omitted ≠ []
  P_thin : ∀ w ∈ wsSupport P, ¬ IsFactor P_omitted w
  Q_thin : ∀ w ∈ wsSupport Q, ¬ IsFactor Q_omitted w
  factor_eq : wsSub (wsChar C) wsOne = wsMul (wsMul P (wsSub (wsAlpha A) wsOne)) Q

theorem BoundedThinComplexFactors.of_exists {A : Type*} {C : Set (List A)}
    (hex : ∃ P Q : WordSeries A ℂ,
      IsBoundedComplex P ∧ IsBoundedComplex Q ∧
      IsThin (wsSupport P) ∧ IsThin (wsSupport Q) ∧
      wsSub (wsChar C) wsOne = wsMul (wsMul P (wsSub (wsAlpha A) wsOne)) Q) :
    Nonempty (BoundedThinComplexFactors A C) := by
  rcases hex with ⟨P, Q, ⟨M_P, hM_P⟩, ⟨M_Q, hM_Q⟩, ⟨u_P, hu_P_ne, hu_P⟩, ⟨u_Q, hu_Q_ne, hu_Q⟩, hfac⟩
  have hP_nonneg : 0 ≤ M_P := (norm_nonneg (P [])).trans (hM_P [])
  have hQ_nonneg : 0 ≤ M_Q := (norm_nonneg (Q [])).trans (hM_Q [])
  exact ⟨⟨P, Q, M_P, M_Q, hP_nonneg, hQ_nonneg, hM_P, hM_Q,
    u_P, u_Q, hu_P_ne, hu_Q_ne, hu_P, hu_Q, hfac⟩⟩

theorem BoundedThinComplexFactors.P_nil_mul_Q_nil {A : Type*} {C : Set (List A)}
    (F : BoundedThinComplexFactors A C) (hC : ∀ x ∈ C, x ≠ []) :
    F.P [] * F.Q [] = 1 := by
  have hnil : [] ∉ C := fun h => hC [] h rfl
  have h0 : (-1 : ℂ) = F.P [] * (-1 : ℂ) * F.Q [] := by
    have h := congrFun F.factor_eq []
    simpa [wsSub_apply, wsChar_not_mem hnil, wsOne_nil, wsMul_nil, wsAlpha_apply] using h
  calc
    F.P [] * F.Q [] = -(F.P [] * (-1 : ℂ) * F.Q []) := by ring
    _ = -(-1 : ℂ) := by rw [← h0]
    _ = 1 := by ring

theorem BoundedThinComplexFactors.P_nil_ne_zero {A : Type*} {C : Set (List A)}
    (F : BoundedThinComplexFactors A C) (hC : ∀ x ∈ C, x ≠ []) :
    F.P [] ≠ 0 := by
  intro hp0
  have hPQ := F.P_nil_mul_Q_nil hC
  rw [hp0, zero_mul] at hPQ
  exact zero_ne_one hPQ

theorem BoundedThinComplexFactors.Q_nil_ne_zero {A : Type*} {C : Set (List A)}
    (F : BoundedThinComplexFactors A C) (hC : ∀ x ∈ C, x ≠ []) :
    F.Q [] ≠ 0 := by
  intro hq0
  have hPQ := F.P_nil_mul_Q_nil hC
  rw [hq0, mul_zero] at hPQ
  exact zero_ne_one hPQ

theorem BoundedThinComplexFactors.one_le_P_bound_mul_Q_bound {A : Type*} {C : Set (List A)}
    (F : BoundedThinComplexFactors A C) (hC : ∀ x ∈ C, x ≠ []) :
    1 ≤ F.P_bound * F.Q_bound := by
  have hPQ := F.P_nil_mul_Q_nil hC
  have h1 : ‖(1 : ℂ)‖ = 1 := by
    rw [← Complex.ofReal_one, Complex.norm_real, Real.norm_eq_abs, abs_one]
  calc
    (1 : ℝ) = ‖(1 : ℂ)‖ := h1.symm
    _ = ‖F.P [] * F.Q []‖ := by rw [hPQ]
    _ = ‖F.P []‖ * ‖F.Q []‖ := Complex.norm_mul _ _
    _ ≤ F.P_bound * F.Q_bound :=
      mul_le_mul (F.P_le []) (F.Q_le []) (norm_nonneg _) F.P_bound_nonneg

end Factors

section InverseAndBoundary

theorem wsMul_left_cancel_of_ne_zero {A : Type*}
    {G H₁ H₂ : WordSeries A ℂ} (hG0 : G [] ≠ 0)
    (heq : wsMul G H₁ = wsMul G H₂) :
    H₁ = H₂ := by
  funext w
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | _ n ih =>
    subst hn
    have hw := congrFun heq w
    rw [wsMul_apply, wsMul_apply,
      Fin.sum_univ_eq_sum_range (fun i => G (w.take i) * H₁ (w.drop i)),
      Fin.sum_univ_eq_sum_range (fun i => G (w.take i) * H₂ (w.drop i)),
      Finset.sum_range_succ', Finset.sum_range_succ'] at hw
    simp only [List.take_zero, List.drop_zero] at hw
    have htail : (∑ i ∈ Finset.range w.length, G (w.take (i + 1)) * H₁ (w.drop (i + 1))) =
        ∑ i ∈ Finset.range w.length, G (w.take (i + 1)) * H₂ (w.drop (i + 1)) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi_lt : i < w.length := Finset.mem_range.mp hi
      have hlt : (w.drop (i + 1)).length < w.length := by
        rw [List.length_drop]
        omega
      rw [ih (w.drop (i + 1)).length hlt (w.drop (i + 1)) rfl]
    rw [htail] at hw
    have hmul : G [] * H₁ w = G [] * H₂ w := add_left_cancel hw
    exact mul_left_cancel₀ hG0 hmul

theorem wsChar_univ_eq_Q_mul_Wstar_mul_P {A : Type*} {C : Set (List A)}
    (hC : IsCode C) (F : BoundedThinComplexFactors A C) :
    (wsChar (Set.univ : Set (List A)) : WordSeries A ℂ) =
      wsMul (wsMul F.Q (wsChar (WordMonoid C))) F.P := by
  let U : WordSeries A ℂ := wsMul (wsMul F.Q (wsChar (WordMonoid C))) F.P
  have h1subC : wsSub wsOne (wsChar C) =
      wsMul (wsMul F.P (wsSub wsOne (wsAlpha A))) F.Q := by
    calc
      wsSub wsOne (wsChar C) = wsNeg (wsSub (wsChar C) wsOne) := by
        funext u
        simp [wsNeg_apply, wsSub_apply]
      _ = wsNeg (wsMul (wsMul F.P (wsSub (wsAlpha A) wsOne)) F.Q) :=
        congrArg wsNeg F.factor_eq
      _ = wsMul (wsMul F.P (wsSub wsOne (wsAlpha A))) F.Q := by
        rw [← neg_wsMul, ← wsMul_neg]
        congr 2
        funext u
        simp [wsNeg_apply, wsSub_apply]
  have hPU : wsMul F.P (wsMul (wsSub wsOne (wsAlpha A)) U) = wsMul F.P wsOne := by
    calc
      wsMul F.P (wsMul (wsSub wsOne (wsAlpha A)) U)
          = wsMul (wsMul F.P (wsSub wsOne (wsAlpha A)))
              (wsMul (wsMul F.Q (wsChar (WordMonoid C))) F.P) := (wsMul_assoc _ _ _).symm
      _ = wsMul (wsMul (wsMul F.P (wsSub wsOne (wsAlpha A))) F.Q)
            (wsMul (wsChar (WordMonoid C)) F.P) := by
          rw [wsMul_assoc (wsMul F.P (wsSub wsOne (wsAlpha A))) F.Q
            (wsMul (wsChar (WordMonoid C)) F.P), wsMul_assoc F.Q (wsChar (WordMonoid C)) F.P]
      _ = wsMul (wsSub wsOne (wsChar C)) (wsMul (wsChar (WordMonoid C)) F.P) := by rw [← h1subC]
      _ = wsMul (wsMul (wsSub wsOne (wsChar C)) (wsChar (WordMonoid C))) F.P :=
          (wsMul_assoc _ _ _).symm
      _ = wsMul wsOne F.P := by rw [wsOne_sub_wsChar_wsMul_wordMonoid hC]
      _ = F.P := one_wsMul F.P
      _ = wsMul F.P wsOne := (wsMul_one F.P).symm
  have hP0 : F.P [] ≠ 0 := F.P_nil_ne_zero (fun x hx => hC.ne_nil hx)
  have h1AU : wsMul (wsSub wsOne (wsAlpha A)) U = wsOne :=
    wsMul_left_cancel_of_ne_zero hP0 hPU
  have h1A_univ :
      wsMul (wsSub wsOne (wsAlpha A)) (wsChar (Set.univ : Set (List A)) : WordSeries A ℂ) =
        wsOne := by
    rw [sub_wsMul, one_wsMul]
    funext w
    rw [wsSub_apply, wsAlpha_wsMul_apply]
    cases w <;> simp
  have h1A0 : (wsSub wsOne (wsAlpha A) : WordSeries A ℂ) [] ≠ 0 := by
    simp [wsSub_apply, wsOne_nil, wsAlpha_apply]
  exact wsMul_left_cancel_of_ne_zero h1A0 (h1A_univ.trans h1AU.symm)

/-- Any element of `WordMonoid C` crossing `s_suf | t_pre` must split at that boundary. -/
def MidSplit {A : Type*} (s_suf t_pre : List A) (C : Set (List A)) : Prop :=
  ∀ u v : List A, u ++ s_suf ++ t_pre ++ v ∈ WordMonoid C →
    u ++ s_suf ∈ WordMonoid C ∧ t_pre ++ v ∈ WordMonoid C

theorem forced_boundary_identity {A : Type*} {C : Set (List A)} (hC : IsCode C)
    (F : BoundedThinComplexFactors A C)
    {s_pre s_suf t_pre t_suf : List A}
    (hQ_fac : IsFactor F.Q_omitted s_pre)
    (hP_fac : IsFactor F.P_omitted t_suf)
    (hsplit : MidSplit s_suf t_pre C)
    (x y : List A) :
    wsMul F.Q (wsChar (WordMonoid C)) (x ++ (s_pre ++ s_suf)) *
      wsMul (wsChar (WordMonoid C)) F.P ((t_pre ++ t_suf) ++ y) = 1 := by
  let L := x ++ (s_pre ++ s_suf)
  let R := (t_pre ++ t_suf) ++ y
  let w := L ++ R
  have hw_one : wsMul (wsMul F.Q (wsChar (WordMonoid C))) F.P w = 1 := by
    have hu := congrFun (wsChar_univ_eq_Q_mul_Wstar_mul_P hC F) w
    simpa [wsChar_mem (Set.mem_univ w)] using hu.symm
  have hLHS_eq : wsMul F.Q (wsChar (WordMonoid C)) L * wsMul (wsChar (WordMonoid C)) F.P R =
      ∑ p : Fin (L.length + 1) × Fin (R.length + 1),
        (F.Q (L.take p.1) * (wsChar (WordMonoid C) : WordSeries A ℂ) (L.drop p.1)) *
          ((wsChar (WordMonoid C) : WordSeries A ℂ) (R.take p.2) * F.P (R.drop p.2)) := by
    rw [wsMul_apply, wsMul_apply, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    symm
    exact Fintype.sum_prod_type (fun p : Fin (L.length + 1) × Fin (R.length + 1) =>
      (F.Q (L.take p.1) * (wsChar (WordMonoid C) : WordSeries A ℂ) (L.drop p.1)) *
        ((wsChar (WordMonoid C) : WordSeries A ℂ) (R.take p.2) * F.P (R.drop p.2)))
  have hRHS_eq : wsMul (wsMul F.Q (wsChar (WordMonoid C))) F.P w =
      ∑ q : Fin (w.length + 1) × Fin (w.length + 1),
        if q.1.1 ≤ q.2.1 then
          F.Q (w.take q.1) *
            (wsChar (WordMonoid C) : WordSeries A ℂ) ((w.take q.2).drop q.1) *
            F.P (w.drop q.2)
        else 0 := by
    rw [wsMul_apply]
    have hinner : (∑ j : Fin (w.length + 1),
        wsMul F.Q (wsChar (WordMonoid C)) (w.take j) * F.P (w.drop j)) =
        ∑ j : Fin (w.length + 1), ∑ i : Fin (w.length + 1),
          if i.1 ≤ j.1 then
            F.Q (w.take i) *
              (wsChar (WordMonoid C) : WordSeries A ℂ) ((w.take j).drop i) *
              F.P (w.drop j)
          else 0 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [wsMul_apply, Finset.sum_mul]
      have hj_le : j.1 ≤ w.length := Nat.lt_succ_iff.mp j.2
      have hj_len : (w.take j).length = j.1 := List.length_take_of_le hj_le
      let g : ℕ → ℂ := fun i =>
        if hi : i ≤ j.1 then
          F.Q (w.take i) * (wsChar (WordMonoid C) : WordSeries A ℂ) ((w.take j).drop i) *
            F.P (w.drop j)
        else 0
      have h1 : (∑ i : Fin ((w.take j).length + 1),
          F.Q ((w.take j).take i) *
            (wsChar (WordMonoid C) : WordSeries A ℂ) ((w.take j).drop i) *
            F.P (w.drop j)) = ∑ i ∈ Finset.range (j.1 + 1), g i := by
        rw [Fin.sum_univ_eq_sum_range (fun i =>
          F.Q ((w.take j).take i) *
            (wsChar (WordMonoid C) : WordSeries A ℂ) ((w.take j).drop i) *
            F.P (w.drop j)), hj_len]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi_le : i ≤ j.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        simp only [g, hi_le, ↓reduceDIte, List.take_take, Nat.min_eq_left hi_le]
      have h2 : (∑ i : Fin (w.length + 1),
          if i.1 ≤ j.1 then
            F.Q (w.take i) *
              (wsChar (WordMonoid C) : WordSeries A ℂ) ((w.take j).drop i) *
              F.P (w.drop j)
          else 0) = ∑ i ∈ Finset.range (w.length + 1), g i := by
        rw [Fin.sum_univ_eq_sum_range (fun i =>
          if i ≤ j.1 then
            F.Q (w.take i) *
              (wsChar (WordMonoid C) : WordSeries A ℂ) ((w.take j).drop i) *
              F.P (w.drop j)
          else 0)]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : i ≤ j.1 <;> simp [g, hi]
      rw [h1, h2]
      refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hj_le)) fun i _ hi => ?_
      have hgt : ¬ i ≤ j.1 := by
        simp only [Finset.mem_range] at hi
        omega
      simp [g, hgt]
    rw [hinner, Finset.sum_comm]
    symm
    exact Fintype.sum_prod_type (fun q : Fin (w.length + 1) × Fin (w.length + 1) =>
      if q.1.1 ≤ q.2.1 then
        F.Q (w.take q.1) *
          (wsChar (WordMonoid C) : WordSeries A ℂ) ((w.take q.2).drop q.1) *
          F.P (w.drop q.2)
      else 0)
  let p_pre := x ++ s_pre
  let p_post := t_suf ++ y
  have hL_split : L = p_pre ++ s_suf := by
    simp only [L, p_pre, List.append_assoc]
  have hR_split : R = t_pre ++ p_post := by
    simp only [R, p_post, List.append_assoc]
  have hw_split_pre : w = p_pre ++ (s_suf ++ R) := by
    simp only [w, hL_split, List.append_assoc]
  have hw_split_post : w = (L ++ t_pre) ++ p_post := by
    simp only [w, hR_split, List.append_assoc]
  have hp_pre_fac : IsFactor F.Q_omitted p_pre :=
    hQ_fac.trans (isFactor_append_right x s_pre)
  have hp_post_fac : IsFactor F.P_omitted p_post :=
    hP_fac.trans (isFactor_append_left t_suf y)
  have hLHS_filter :
      (∑ p : Fin (L.length + 1) × Fin (R.length + 1),
        (F.Q (L.take p.1) * (wsChar (WordMonoid C) : WordSeries A ℂ) (L.drop p.1)) *
          ((wsChar (WordMonoid C) : WordSeries A ℂ) (R.take p.2) * F.P (R.drop p.2))) =
      ∑ p ∈ (Finset.univ.filter (fun p : Fin (L.length + 1) × Fin (R.length + 1) =>
          p.1.1 < p_pre.length ∧ t_pre.length < p.2.1)),
        (F.Q (L.take p.1) * (wsChar (WordMonoid C) : WordSeries A ℂ) (L.drop p.1)) *
          ((wsChar (WordMonoid C) : WordSeries A ℂ) (R.take p.2) * F.P (R.drop p.2)) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun p _ hp => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_lt] at hp
    by_cases hp1 : p.1.1 < p_pre.length
    · have hp2 : p.2.1 ≤ t_pre.length := hp hp1
      have hP0 : F.P (R.drop p.2) = 0 := by
        by_contra hne
        apply F.P_thin (R.drop p.2) hne
        have hdrop : t_pre.drop p.2.1 ++ p_post = R.drop p.2.1 := by
          rw [congrArg (List.drop p.2.1) hR_split, List.drop_append_of_le_length hp2]
        have hsub : p_post <:+ R.drop p.2 := ⟨t_pre.drop p.2.1, hdrop⟩
        exact hp_post_fac.trans (isFactor_of_suffix hsub)
      simp [hP0]
    · have hp1' : p_pre.length ≤ p.1.1 := Nat.le_of_not_lt hp1
      have hQ0 : F.Q (L.take p.1) = 0 := by
        by_contra hne
        apply F.Q_thin (L.take p.1) hne
        have htake : L.take p.1.1 = p_pre ++ s_suf.take (p.1.1 - p_pre.length) := by
          rw [congrArg (List.take p.1.1) hL_split, List.take_append, List.take_of_length_le hp1']
        have hsub : p_pre <+: L.take p.1 :=
          ⟨s_suf.take (p.1.1 - p_pre.length), htake.symm⟩
        exact hp_pre_fac.trans (isFactor_of_prefix hsub)
      simp [hQ0]
  have hp_pre_le_L : p_pre.length ≤ L.length := by
    rw [hL_split]
    simp [List.length_append]
  have hRHS_filter :
      (∑ q : Fin (w.length + 1) × Fin (w.length + 1),
        if q.1.1 ≤ q.2.1 then
          F.Q (w.take q.1) *
            (wsChar (WordMonoid C) : WordSeries A ℂ) ((w.take q.2).drop q.1) *
            F.P (w.drop q.2)
        else 0) =
      ∑ q ∈ (Finset.univ.filter (fun q : Fin (w.length + 1) × Fin (w.length + 1) =>
          q.1.1 < p_pre.length ∧ L.length + t_pre.length < q.2.1)),
        F.Q (w.take q.1) *
          (wsChar (WordMonoid C) : WordSeries A ℂ) ((w.take q.2).drop q.1) *
          F.P (w.drop q.2) := by
    have hite : (∑ q : Fin (w.length + 1) × Fin (w.length + 1),
        if q.1.1 ≤ q.2.1 then
          F.Q (w.take q.1) *
            (wsChar (WordMonoid C) : WordSeries A ℂ) ((w.take q.2).drop q.1) *
            F.P (w.drop q.2)
        else 0) =
        ∑ q ∈ (Finset.univ.filter (fun q : Fin (w.length + 1) × Fin (w.length + 1) =>
          q.1.1 ≤ q.2.1)),
        F.Q (w.take q.1) *
          (wsChar (WordMonoid C) : WordSeries A ℂ) ((w.take q.2).drop q.1) *
          F.P (w.drop q.2) := by
      rw [Finset.sum_filter]
    rw [hite]
    symm
    refine Finset.sum_subset (fun q hq => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      omega) (fun q hq1 hq2 => ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_lt] at hq1 hq2
    by_cases hq_left : q.1.1 < p_pre.length
    · have hq_right : q.2.1 ≤ L.length + t_pre.length := hq2 hq_left
      have hP0 : F.P (w.drop q.2) = 0 := by
        by_contra hne
        apply F.P_thin (w.drop q.2) hne
        have hw_drop : w.drop q.2.1 = ((L ++ t_pre).drop q.2.1) ++ p_post := by
          rw [congrArg (List.drop q.2.1) hw_split_post,
            List.drop_append_of_le_length (by simpa [List.length_append] using hq_right)]
        exact hp_post_fac.trans
          (isFactor_of_suffix ⟨(L ++ t_pre).drop q.2.1, hw_drop.symm⟩)
      simp [hP0]
    · have hq_left' : p_pre.length ≤ q.1.1 := Nat.le_of_not_lt hq_left
      have hQ0 : F.Q (w.take q.1) = 0 := by
        by_contra hne
        apply F.Q_thin (w.take q.1) hne
        have hsub : p_pre <+: w.take q.1 := by
          have htake : w.take q.1.1 = p_pre ++ (s_suf ++ R).take (q.1.1 - p_pre.length) := by
            rw [congrArg (List.take q.1.1) hw_split_pre, List.take_append,
              List.take_of_length_le hq_left']
          exact ⟨(s_suf ++ R).take (q.1.1 - p_pre.length), htake.symm⟩
        exact hp_pre_fac.trans (isFactor_of_prefix hsub)
      simp [hQ0]
  rw [← hw_one, hRHS_eq, hRHS_filter, hLHS_eq, hLHS_filter]
  refine Finset.sum_bij
    (fun p hp => (⟨p.1.1, by simp [w]; omega⟩, ⟨L.length + p.2.1, by simp [w]; omega⟩))
    (fun p hp => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨hp.1, by omega⟩)
    (fun p₁ _ p₂ _ h => by
      have h1 : p₁.1.1 = p₂.1.1 := by simpa using congrArg (fun z => z.1.1) h
      have h2 : L.length + p₁.2.1 = L.length + p₂.2.1 := by simpa using congrArg (fun z => z.2.1) h
      ext
      · exact h1
      · omega)
    (fun q hq => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      have hL_le : q.1.1 ≤ L.length := by omega
      have hR_le : q.2.1 - L.length ≤ R.length := by
        have : q.2.1 ≤ L.length + R.length := by
          simpa [w, List.length_append] using Nat.lt_succ_iff.mp q.2.2
        omega
      refine ⟨(⟨q.1.1, Nat.lt_succ_of_le hL_le⟩, ⟨q.2.1 - L.length, Nat.lt_succ_of_le hR_le⟩), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      · ext <;> simp; omega)
    (fun p hp => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      have hp1_le_L : p.1.1 ≤ L.length := by omega
      have hQ_take : L.take p.1.1 = w.take p.1.1 := by
        conv_rhs => rw [show w = L ++ R from rfl, List.take_append_of_le_length hp1_le_L]
      have hP_drop : R.drop p.2.1 = w.drop (L.length + p.2.1) := by
        conv_rhs =>
          rw [show w = L ++ R from rfl, List.drop_append,
            List.drop_of_length_le (Nat.le_add_right L.length p.2.1),
            List.nil_append, Nat.add_sub_cancel_left]
      have hmid_eq : L.drop p.1.1 ++ R.take p.2.1 = (w.take (L.length + p.2.1)).drop p.1.1 := by
        conv_rhs =>
          rw [show w = L ++ R from rfl, List.take_append,
            List.take_of_length_le (Nat.le_add_right L.length p.2.1),
            Nat.add_sub_cancel_left, List.drop_append_of_le_length hp1_le_L]
      have hL_drop : L.drop p.1.1 = p_pre.drop p.1.1 ++ s_suf := by
        rw [congrArg (List.drop p.1.1) hL_split, List.drop_append_of_le_length hp.1.le]
      have hR_take : R.take p.2.1 = t_pre ++ p_post.take (p.2.1 - t_pre.length) := by
        rw [congrArg (List.take p.2.1) hR_split, List.take_append, List.take_of_length_le hp.2.le]
      have hchar_eq :
          (wsChar (WordMonoid C) : WordSeries A ℂ) (L.drop p.1) *
            (wsChar (WordMonoid C) : WordSeries A ℂ) (R.take p.2) =
          (wsChar (WordMonoid C) : WordSeries A ℂ) ((w.take (L.length + p.2.1)).drop p.1) := by
        by_cases h12 : (w.take (L.length + p.2.1)).drop p.1.1 ∈ WordMonoid C
        · have h12' : p_pre.drop p.1.1 ++ s_suf ++ t_pre ++ p_post.take (p.2.1 - t_pre.length) ∈
              WordMonoid C := by
            rw [← hmid_eq, hL_drop, hR_take] at h12
            simpa [List.append_assoc] using h12
          obtain ⟨h1, h2⟩ := hsplit (p_pre.drop p.1.1) (p_post.take (p.2.1 - t_pre.length)) h12'
          rw [← hL_drop] at h1
          rw [← hR_take] at h2
          rw [wsChar_mem h1, wsChar_mem h2, wsChar_mem h12, mul_one]
        · by_cases h1 : L.drop p.1.1 ∈ WordMonoid C
          · have h2 : R.take p.2.1 ∉ WordMonoid C := fun h2 =>
              h12 (hmid_eq ▸ append_mem_wordMonoid h1 h2)
            rw [wsChar_mem h1, wsChar_not_mem h2, wsChar_not_mem h12, mul_zero]
          · rw [wsChar_not_mem h1, zero_mul, wsChar_not_mem h12]
      rw [hQ_take, hP_drop]
      calc
        (F.Q (w.take p.1) * (wsChar (WordMonoid C) : WordSeries A ℂ) (L.drop p.1)) *
            ((wsChar (WordMonoid C) : WordSeries A ℂ) (R.take p.2) * F.P (w.drop (L.length + p.2.1)))
            = F.Q (w.take p.1) *
                ((wsChar (WordMonoid C) : WordSeries A ℂ) (L.drop p.1) *
                  (wsChar (WordMonoid C) : WordSeries A ℂ) (R.take p.2)) *
                F.P (w.drop (L.length + p.2.1)) := by ring
        _ = F.Q (w.take p.1) *
              (wsChar (WordMonoid C) : WordSeries A ℂ) ((w.take (L.length + p.2.1)).drop p.1) *
              F.P (w.drop (L.length + p.2.1)) := by rw [hchar_eq])

theorem forced_boundary_const_and_cut_bounds {A : Type*} {C : Set (List A)} (hC : IsCode C)
    (F : BoundedThinComplexFactors A C)
    {s_pre s_suf t_pre t_suf : List A}
    (hQ_fac : IsFactor F.Q_omitted s_pre)
    (hP_fac : IsFactor F.P_omitted t_suf)
    (hsplit : MidSplit s_suf t_pre C) :
    let s := s_pre ++ s_suf
    let t := t_pre ++ t_suf
    ∃ lamQ lamP : ℂ,
      lamQ * lamP = 1 ∧
      (∀ x : List A, wsMul F.Q (wsChar (WordMonoid C)) (x ++ s) = lamQ) ∧
      (∀ y : List A, wsMul (wsChar (WordMonoid C)) F.P (t ++ y) = lamP) ∧
      ‖lamQ‖ ≤ ((s.length + 1 : ℕ) : ℝ) * F.Q_bound ∧
      ‖lamP‖ ≤ ((t.length + 1 : ℕ) : ℝ) * F.P_bound ∧
      (∀ x : List A,
        ‖∑ i : Fin x.length,
          F.Q (x.take i) * (wsChar (WordMonoid C) : WordSeries A ℂ) (x.drop i ++ s)‖ ≤
          2 * ((s.length + 1 : ℕ) : ℝ) * F.Q_bound) ∧
      (∀ y : List A,
        ‖∑ i : Fin y.length,
          (wsChar (WordMonoid C) : WordSeries A ℂ) (t ++ y.take (i.val + 1)) *
            F.P (y.drop (i.val + 1))‖ ≤
          2 * ((t.length + 1 : ℕ) : ℝ) * F.P_bound) := by
  intro s t
  let lamQ : ℂ := wsMul F.Q (wsChar (WordMonoid C)) s
  let lamP : ℂ := wsMul (wsChar (WordMonoid C)) F.P t
  have hforced : ∀ x y : List A,
      wsMul F.Q (wsChar (WordMonoid C)) (x ++ s) *
        wsMul (wsChar (WordMonoid C)) F.P (t ++ y) = 1 :=
    fun x y => forced_boundary_identity hC F hQ_fac hP_fac hsplit x y
  have hlam : lamQ * lamP = 1 := by
    simpa [lamQ, lamP] using hforced [] []
  have hlamQ_ne : lamQ ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hlam
    exact zero_ne_one hlam
  have hlamP_ne : lamP ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hlam
    exact zero_ne_one hlam
  have hQ_const : ∀ x : List A, wsMul F.Q (wsChar (WordMonoid C)) (x ++ s) = lamQ := by
    intro x
    have hx := hforced x []
    rw [List.append_nil] at hx
    exact mul_right_cancel₀ hlamP_ne (hx.trans hlam.symm)
  have hP_const : ∀ y : List A, wsMul (wsChar (WordMonoid C)) F.P (t ++ y) = lamP := by
    intro y
    have hy := hforced [] y
    rw [List.nil_append] at hy
    exact mul_left_cancel₀ hlamQ_ne (hy.trans hlam.symm)
  have hchar_norm_le_one : ∀ (L : Set (List A)) (z : List A),
      ‖(wsChar L : WordSeries A ℂ) z‖ ≤ 1 := by
    intro L z
    by_cases hz : z ∈ L
    · rw [wsChar_mem hz, ← Complex.ofReal_one, Complex.norm_real, Real.norm_eq_abs, abs_one]
    · rw [wsChar_not_mem hz, norm_zero]
      exact zero_le_one
  have hlamQ_norm : ‖lamQ‖ ≤ ((s.length + 1 : ℕ) : ℝ) * F.Q_bound := by
    dsimp [lamQ]
    rw [wsMul_apply]
    calc
      ‖∑ i : Fin (s.length + 1),
          F.Q (s.take i) * (wsChar (WordMonoid C) : WordSeries A ℂ) (s.drop i)‖
          ≤ ∑ i : Fin (s.length + 1),
              ‖F.Q (s.take i) * (wsChar (WordMonoid C) : WordSeries A ℂ) (s.drop i)‖ :=
        norm_sum_le _ _
      _ ≤ ∑ _i : Fin (s.length + 1), F.Q_bound := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [Complex.norm_mul]
        calc
          ‖F.Q (s.take i)‖ * ‖(wsChar (WordMonoid C) : WordSeries A ℂ) (s.drop i)‖
              ≤ F.Q_bound * 1 :=
            mul_le_mul (F.Q_le _) (hchar_norm_le_one _ _) (norm_nonneg _) F.Q_bound_nonneg
          _ = F.Q_bound := mul_one _
      _ = ((s.length + 1 : ℕ) : ℝ) * F.Q_bound := by simp
  have hlamP_norm : ‖lamP‖ ≤ ((t.length + 1 : ℕ) : ℝ) * F.P_bound := by
    dsimp [lamP]
    rw [wsMul_apply]
    calc
      ‖∑ i : Fin (t.length + 1),
          (wsChar (WordMonoid C) : WordSeries A ℂ) (t.take i) * F.P (t.drop i)‖
          ≤ ∑ i : Fin (t.length + 1),
              ‖(wsChar (WordMonoid C) : WordSeries A ℂ) (t.take i) * F.P (t.drop i)‖ :=
        norm_sum_le _ _
      _ ≤ ∑ _i : Fin (t.length + 1), F.P_bound := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [Complex.norm_mul]
        calc
          ‖(wsChar (WordMonoid C) : WordSeries A ℂ) (t.take i)‖ * ‖F.P (t.drop i)‖
              ≤ 1 * F.P_bound :=
            mul_le_mul (hchar_norm_le_one _ _) (F.P_le _) (norm_nonneg _) zero_le_one
          _ = F.P_bound := one_mul _
      _ = ((t.length + 1 : ℕ) : ℝ) * F.P_bound := by simp
  refine ⟨lamQ, lamP, hlam, hQ_const, hP_const, hlamQ_norm, hlamP_norm, ?_, ?_⟩
  · intro x
    let tailQ : ℂ := ∑ k ∈ Finset.range (s.length + 1),
      F.Q ((x ++ s).take (x.length + k)) *
        (wsChar (WordMonoid C) : WordSeries A ℂ) ((x ++ s).drop (x.length + k))
    have hsplit_Q :
        lamQ = (∑ i : Fin x.length,
            F.Q (x.take i) * (wsChar (WordMonoid C) : WordSeries A ℂ) (x.drop i ++ s)) + tailQ := by
      rw [← hQ_const x, wsMul_apply,
        Fin.sum_univ_eq_sum_range (fun i =>
          F.Q ((x ++ s).take i) * (wsChar (WordMonoid C) : WordSeries A ℂ) ((x ++ s).drop i)),
        List.length_append, show x.length + s.length + 1 = x.length + (s.length + 1) by omega,
        Finset.sum_range_add]
      congr 1
      rw [Fin.sum_univ_eq_sum_range (fun i =>
        F.Q (x.take i) * (wsChar (WordMonoid C) : WordSeries A ℂ) (x.drop i ++ s))]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi_lt : i < x.length := Finset.mem_range.mp hi
      rw [List.take_append_of_le_length hi_lt.le, List.drop_append_of_le_length hi_lt.le]
    have hsum_eq :
        (∑ i : Fin x.length,
            F.Q (x.take i) * (wsChar (WordMonoid C) : WordSeries A ℂ) (x.drop i ++ s)) =
          lamQ - tailQ := eq_sub_of_add_eq hsplit_Q.symm
    have htail_norm : ‖tailQ‖ ≤ ((s.length + 1 : ℕ) : ℝ) * F.Q_bound := by
      calc
        ‖tailQ‖ ≤ ∑ k ∈ Finset.range (s.length + 1),
            ‖F.Q ((x ++ s).take (x.length + k)) *
              (wsChar (WordMonoid C) : WordSeries A ℂ) ((x ++ s).drop (x.length + k))‖ :=
          norm_sum_le _ _
        _ ≤ ∑ _k ∈ Finset.range (s.length + 1), F.Q_bound := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [Complex.norm_mul]
          calc
            ‖F.Q ((x ++ s).take (x.length + k))‖ *
                ‖(wsChar (WordMonoid C) : WordSeries A ℂ) ((x ++ s).drop (x.length + k))‖
                ≤ F.Q_bound * 1 :=
              mul_le_mul (F.Q_le _) (hchar_norm_le_one _ _) (norm_nonneg _) F.Q_bound_nonneg
            _ = F.Q_bound := mul_one _
        _ = ((s.length + 1 : ℕ) : ℝ) * F.Q_bound := by simp
    rw [hsum_eq]
    calc
      ‖lamQ - tailQ‖ ≤ ‖lamQ‖ + ‖tailQ‖ := norm_sub_le lamQ tailQ
      _ ≤ ((s.length + 1 : ℕ) : ℝ) * F.Q_bound + ((s.length + 1 : ℕ) : ℝ) * F.Q_bound :=
        add_le_add hlamQ_norm htail_norm
      _ = 2 * ((s.length + 1 : ℕ) : ℝ) * F.Q_bound := by ring
  · intro y
    let headP : ℂ := ∑ k ∈ Finset.range (t.length + 1),
      (wsChar (WordMonoid C) : WordSeries A ℂ) ((t ++ y).take k) * F.P ((t ++ y).drop k)
    have hsplit_P :
        lamP = headP + ∑ i : Fin y.length,
            (wsChar (WordMonoid C) : WordSeries A ℂ) (t ++ y.take (i.val + 1)) *
              F.P (y.drop (i.val + 1)) := by
      rw [← hP_const y, wsMul_apply,
        Fin.sum_univ_eq_sum_range (fun k =>
          (wsChar (WordMonoid C) : WordSeries A ℂ) ((t ++ y).take k) * F.P ((t ++ y).drop k)),
        List.length_append, show t.length + y.length + 1 = (t.length + 1) + y.length by omega,
        Finset.sum_range_add]
      congr 1
      rw [Fin.sum_univ_eq_sum_range (fun i =>
        (wsChar (WordMonoid C) : WordSeries A ℂ) (t ++ y.take (i + 1)) * F.P (y.drop (i + 1)))]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hidx : t.length + 1 + i = t.length + (i + 1) := by omega
      have hle : t.length ≤ t.length + (i + 1) := Nat.le_add_right t.length (i + 1)
      have htake : (t ++ y).take (t.length + 1 + i) = t ++ y.take (i + 1) := by
        rw [hidx, List.take_append, List.take_of_length_le hle, Nat.add_sub_cancel_left]
      have hdrop : (t ++ y).drop (t.length + 1 + i) = y.drop (i + 1) := by
        rw [hidx, List.drop_append, List.drop_of_length_le hle, List.nil_append,
          Nat.add_sub_cancel_left]
      rw [htake, hdrop]
    have hsum_eq :
        (∑ i : Fin y.length,
            (wsChar (WordMonoid C) : WordSeries A ℂ) (t ++ y.take (i.val + 1)) *
              F.P (y.drop (i.val + 1))) =
          lamP - headP := eq_sub_of_add_eq (by rw [add_comm]; exact hsplit_P.symm)
    have hhead_norm : ‖headP‖ ≤ ((t.length + 1 : ℕ) : ℝ) * F.P_bound := by
      calc
        ‖headP‖ ≤ ∑ k ∈ Finset.range (t.length + 1),
            ‖(wsChar (WordMonoid C) : WordSeries A ℂ) ((t ++ y).take k) * F.P ((t ++ y).drop k)‖ :=
          norm_sum_le _ _
        _ ≤ ∑ _k ∈ Finset.range (t.length + 1), F.P_bound := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [Complex.norm_mul]
          calc
            ‖(wsChar (WordMonoid C) : WordSeries A ℂ) ((t ++ y).take k)‖ *
                ‖F.P ((t ++ y).drop k)‖
                ≤ 1 * F.P_bound :=
              mul_le_mul (hchar_norm_le_one _ _) (F.P_le _) (norm_nonneg _) zero_le_one
            _ = F.P_bound := one_mul _
        _ = ((t.length + 1 : ℕ) : ℝ) * F.P_bound := by simp
    rw [hsum_eq]
    calc
      ‖lamP - headP‖ ≤ ‖lamP‖ + ‖headP‖ := norm_sub_le lamP headP
      _ ≤ ((t.length + 1 : ℕ) : ℝ) * F.P_bound + ((t.length + 1 : ℕ) : ℝ) * F.P_bound :=
        add_le_add hlamP_norm hhead_norm
      _ = 2 * ((t.length + 1 : ℕ) : ℝ) * F.P_bound := by ring

end InverseAndBoundary

section SubsumBounds

/-- Splitting by signs of `re` and `im`: if every subsum of `f` over `t ⊆ s` has norm `≤ D`,
then the sum of norms over `s` is at most `4 * D`. -/
theorem sum_norm_le_four_mul_of_subsum_le
    {ι : Type*} (s : Finset ι) (f : ι → ℂ) (D : ℝ)
    (hD : ∀ t ⊆ s, ‖∑ i ∈ t, f i‖ ≤ D) :
    ∑ i ∈ s, ‖f i‖ ≤ 4 * D := by
  classical
  let S_rp : Finset ι := s.filter (fun i => 0 ≤ (f i).re)
  let S_rn : Finset ι := s.filter (fun i => ¬ 0 ≤ (f i).re)
  let S_ip : Finset ι := s.filter (fun i => 0 ≤ (f i).im)
  let S_in : Finset ι := s.filter (fun i => ¬ 0 ≤ (f i).im)
  have hre_pos : ∑ i ∈ S_rp, |(f i).re| ≤ D := by
    have hcongr : ∑ i ∈ S_rp, |(f i).re| = ∑ i ∈ S_rp, (f i).re :=
      Finset.sum_congr rfl fun i hi => abs_of_nonneg (Finset.mem_filter.mp hi).2
    have hsum : (∑ i ∈ S_rp, f i).re = ∑ i ∈ S_rp, (f i).re :=
      map_sum Complex.reAddGroupHom f S_rp
    rw [hcongr, ← hsum]
    exact (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans (hD S_rp (Finset.filter_subset _ _)))
  have hre_neg : ∑ i ∈ S_rn, |(f i).re| ≤ D := by
    have hcongr : ∑ i ∈ S_rn, |(f i).re| = - ∑ i ∈ S_rn, (f i).re := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      exact abs_of_neg (lt_of_not_ge (Finset.mem_filter.mp hi).2)
    have hsum : (∑ i ∈ S_rn, f i).re = ∑ i ∈ S_rn, (f i).re :=
      map_sum Complex.reAddGroupHom f S_rn
    rw [hcongr, ← hsum]
    exact (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans (hD S_rn (Finset.filter_subset _ _)))
  have him_pos : ∑ i ∈ S_ip, |(f i).im| ≤ D := by
    have hcongr : ∑ i ∈ S_ip, |(f i).im| = ∑ i ∈ S_ip, (f i).im :=
      Finset.sum_congr rfl fun i hi => abs_of_nonneg (Finset.mem_filter.mp hi).2
    have hsum : (∑ i ∈ S_ip, f i).im = ∑ i ∈ S_ip, (f i).im :=
      map_sum Complex.imAddGroupHom f S_ip
    rw [hcongr, ← hsum]
    exact (le_abs_self _).trans ((Complex.abs_im_le_norm _).trans (hD S_ip (Finset.filter_subset _ _)))
  have him_neg : ∑ i ∈ S_in, |(f i).im| ≤ D := by
    have hcongr : ∑ i ∈ S_in, |(f i).im| = - ∑ i ∈ S_in, (f i).im := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      exact abs_of_neg (lt_of_not_ge (Finset.mem_filter.mp hi).2)
    have hsum : (∑ i ∈ S_in, f i).im = ∑ i ∈ S_in, (f i).im :=
      map_sum Complex.imAddGroupHom f S_in
    rw [hcongr, ← hsum]
    exact (neg_le_abs _).trans ((Complex.abs_im_le_norm _).trans (hD S_in (Finset.filter_subset _ _)))
  have hre_total : ∑ i ∈ s, |(f i).re| = (∑ i ∈ S_rp, |(f i).re|) + ∑ i ∈ S_rn, |(f i).re| :=
    (Finset.sum_filter_add_sum_filter_not s (fun i => 0 ≤ (f i).re) (fun i => |(f i).re|)).symm
  have him_total : ∑ i ∈ s, |(f i).im| = (∑ i ∈ S_ip, |(f i).im|) + ∑ i ∈ S_in, |(f i).im| :=
    (Finset.sum_filter_add_sum_filter_not s (fun i => 0 ≤ (f i).im) (fun i => |(f i).im|)).symm
  calc
    ∑ i ∈ s, ‖f i‖ ≤ ∑ i ∈ s, (|(f i).re| + |(f i).im|) :=
      Finset.sum_le_sum fun i _ => Complex.norm_le_abs_re_add_abs_im (f i)
    _ = (∑ i ∈ s, |(f i).re|) + ∑ i ∈ s, |(f i).im| := Finset.sum_add_distrib
    _ = (∑ i ∈ S_rp, |(f i).re|) + (∑ i ∈ S_rn, |(f i).re|) +
          ((∑ i ∈ S_ip, |(f i).im|) + ∑ i ∈ S_in, |(f i).im|) := by
      rw [hre_total, him_total]
    _ ≤ D + D + (D + D) := add_le_add (add_le_add hre_pos hre_neg) (add_le_add him_pos him_neg)
    _ = 4 * D := by ring

/-- Nonempty-subset variant of `sum_norm_le_four_mul_of_subsum_le`. -/
theorem sum_norm_le_four_mul_of_nonempty_subsum_le
    {ι : Type*} (s : Finset ι) (f : ι → ℂ) (D : ℝ)
    (hD0 : 0 ≤ D)
    (hD : ∀ t ⊆ s, t.Nonempty → ‖∑ i ∈ t, f i‖ ≤ D) :
    ∑ i ∈ s, ‖f i‖ ≤ 4 * D := by
  refine sum_norm_le_four_mul_of_subsum_le s f D fun t ht => ?_
  by_cases hne : t.Nonempty
  · exact hD t ht hne
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty, norm_zero]
    exact hD0

end SubsumBounds

end BoundedCodeFactors
