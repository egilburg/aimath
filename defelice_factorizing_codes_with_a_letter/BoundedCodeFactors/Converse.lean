module

public import BoundedCodeFactors.Mass
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Data.List.Shortlex

@[expose] public section

/-!
# Converse Characterization (Proposition 4, Section 3.2)

This module formalizes Section 3.2 (**Proposition 4**) of the manuscript:
Given a nonnegative integral formal series `F : WordSeries A ℤ` (`∀ w, 0 ≤ F w`) with zero
constant coefficient (`F [] = 0`), suppose `F - 1 = P * (A - 1) * Q` for bounded integral
series `P, Q : WordSeries A ℤ` whose supports are thin (nondense). Then:
1. `F` is the characteristic series of a thin maximal code `X = wsSupport F`:
   - `F = wsChar (wsSupport F)` (`F w ∈ {0, 1}` for all `w`),
   - `IsCode (wsSupport F)`,
   - `IsMaximalCode (wsSupport F)`,
   - `IsThin (wsSupport F)`.
2. If additionally `P` and `Q` are integral rational series (`IsRationalSeries P`,
   `IsRationalSeries Q`), then `wsSupport F` is regular (`Language.IsRegular (wsSupport F)`).

Together with Theorem 2, this characterizes regular maximal codes among nonnegative integral
series with zero constant coefficient.
-/

set_option autoImplicit false

namespace BoundedCodeFactors

open BinaryNonfreeFactorization
open Computability

section ConverseHelpers

variable {A : Type*} [Fintype A] [Nonempty A]

/-- Over `ℝ`, a bounded real/integral series `G` with thin support is absolutely summable
at the uniform Bernoulli measure `wordMass`, with real sum `realMassSeries G`. -/
noncomputable def realWordMass (w : List A) : ℝ :=
  ((Fintype.card A : ℝ)⁻¹) ^ w.length

theorem realWordMass_pos (w : List A) : 0 < realWordMass w := by
  have hcard : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos (α := A)
  exact pow_pos (inv_pos.mpr hcard) w.length

omit [Nonempty A] in
theorem realWordMass_append (u v : List A) :
    realWordMass (u ++ v) = realWordMass u * realWordMass v := by
  simp [realWordMass, pow_add]

/-- Every bounded integral series of thin support has summable weighted series `G w * μ(w)` in `ℝ`. -/
theorem summable_int_mul_realWordMass_of_isThin
    {G : WordSeries A ℤ} (hGb : IsBoundedInt G) (hGt : IsThin (wsSupport G)) :
    Summable (fun w : List A => (G w : ℝ) * realWordMass w) := by
  classical
  rcases hGb with ⟨B, hB⟩
  have hfin : (∑' w : List A, if w ∈ wsSupport G then wordMass w else 0) ≠ ⊤ :=
    (hasFiniteMass_of_isThin hGt).ne
  have hsumm_toReal : Summable (fun w : List A =>
      (if w ∈ wsSupport G then wordMass w else 0).toReal) :=
    ENNReal.summable_toReal hfin
  have hword_toReal : ∀ w : List A, (wordMass w).toReal = realWordMass w := by
    intro w
    simp [wordMass, realWordMass, ENNReal.toReal_pow, ENNReal.toReal_inv]
  have hsumm_ind : Summable (fun w : List A =>
      (B : ℝ) * (if w ∈ wsSupport G then realWordMass w else 0)) := by
    refine (hsumm_toReal.mul_left (B : ℝ)).congr fun w => ?_
    by_cases hw : w ∈ wsSupport G <;> simp [hw, hword_toReal w]
  refine Summable.of_norm_bounded hsumm_ind fun w => ?_
  by_cases hw : w ∈ wsSupport G
  · rw [ite_eq_left hw, Real.norm_eq_abs, abs_mul, abs_of_pos (realWordMass_pos w)]
    have hG_abs : |(G w : ℝ)| ≤ (B : ℝ) := by
      have h1 : ((G w).natAbs : ℝ) ≤ B := by exact_mod_cast hB w
      simpa [← Int.cast_abs] using h1
    exact mul_le_mul_of_nonneg_right hG_abs (realWordMass_pos w).le
  · have hG0 : G w = 0 := by
      by_contra hne
      exact hw hne
    simp [hG0, hw]

/-- Evaluation of `F = 1 + P * (A - 1) * Q` at `realWordMass` yields `μ(F) = 1`
(since `∑_{a ∈ A} μ(a) = 1`, so `μ(A - 1) = 0`), and `P [] * Q [] = 1`. -/
theorem realMass_eval_eq_one_and_const_mul
    {F P Q : WordSeries A ℤ}
    (hF0 : F [] = 0)
    (hPb : IsBoundedInt P) (hQb : IsBoundedInt Q)
    (hPt : IsThin (wsSupport P)) (hQt : IsThin (wsSupport Q))
    (heq : wsSub F wsOne = wsMul (wsMul P (wsSub (wsAlpha A) wsOne)) Q) :
    (∑' w : List A, (F w : ℝ) * realWordMass w) = 1 ∧
      Summable (fun w : List A => (F w : ℝ) * realWordMass w) ∧
      P [] * Q [] = 1 := by
  classical
  have hP_summ : Summable (fun w : List A => (P w : ℝ) * realWordMass w) :=
    summable_int_mul_realWordMass_of_isThin hPb hPt
  have hQ_summ : Summable (fun w : List A => (Q w : ℝ) * realWordMass w) :=
    summable_int_mul_realWordMass_of_isThin hQb hQt
  have hA1_thin : IsThin (wsSupport (wsSub (wsAlpha A) wsOne : WordSeries A ℤ)) := by
    obtain ⟨a⟩ := ‹Nonempty A›
    refine ⟨[a, a], by simp, fun w hw hfac => ?_⟩
    rcases hfac with ⟨p, s, rfl⟩
    have hlen : (p ++ [a, a] ++ s).length ≥ 2 := by
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega
    have hw_ne : p ++ [a, a] ++ s ≠ [] := by
      intro hnil
      rw [hnil] at hlen
      simp at hlen
    have hlen1 : (p ++ [a, a] ++ s).length ≠ 1 := by omega
    simp only [mem_wsSupport, wsSub_apply, wsAlpha_apply, wsOne_apply] at hw
    rw [ite_eq_right hlen1, ite_eq_right hw_ne, sub_self] at hw
    exact hw rfl
  have hA1_bdd : IsBoundedInt (wsSub (wsAlpha A) wsOne : WordSeries A ℤ) := by
    refine ⟨1, fun w => ?_⟩
    simp only [wsSub_apply, wsAlpha_apply, wsOne_apply]
    split_ifs <;> decide
  have hA1_summ : Summable (fun w : List A => ((wsSub (wsAlpha A) wsOne : WordSeries A ℤ) w : ℝ) * realWordMass w) :=
    summable_int_mul_realWordMass_of_isThin hA1_bdd hA1_thin
  have hA1_sum : (∑' w : List A, ((wsSub (wsAlpha A) wsOne : WordSeries A ℤ) w : ℝ) * realWordMass w) = 0 := by
    have hcard_ne0 : (Fintype.card A : ℝ) ≠ 0 := by
      exact_mod_cast (Fintype.card_pos (α := A)).ne'
    let S : Finset (List A) := insert [] ((Finset.univ : Finset A).image (fun a => [a]))
    have hzero : ∀ w : List A, w ∉ S →
        ((wsSub (wsAlpha A) wsOne : WordSeries A ℤ) w : ℝ) * realWordMass w = 0 := by
      intro w hwS
      have hw_nil : w ≠ [] := fun h => hwS (h ▸ Finset.mem_insert_self [] _)
      have hlen1 : w.length ≠ 1 := by
        intro hlen
        apply hwS
        rw [Finset.mem_insert]
        right
        rw [Finset.mem_image]
        rcases List.length_eq_one_iff.mp hlen with ⟨a, rfl⟩
        exact ⟨a, Finset.mem_univ a, rfl⟩
      simp [wsSub_apply, wsAlpha_apply, wsOne_apply, hw_nil, hlen1]
    rw [tsum_eq_sum hzero]
    have hnil_nmem : ([] : List A) ∉ (Finset.univ : Finset A).image (fun a => [a]) := by
      simp
    rw [Finset.sum_insert hnil_nmem,
      Finset.sum_image (fun a _ b _ h => (List.cons.inj h).1)]
    have hnil_val : ((wsSub (wsAlpha A) wsOne : WordSeries A ℤ) [] : ℝ) * realWordMass ([] : List A) = -1 := by
      simp [wsSub_apply, wsAlpha_apply, wsOne_apply, realWordMass]
    have hletter_val : ∀ a : A,
        ((wsSub (wsAlpha A) wsOne : WordSeries A ℤ) [a] : ℝ) * realWordMass ([a] : List A) =
          (Fintype.card A : ℝ)⁻¹ := by
      intro a
      simp [wsSub_apply, wsAlpha_apply, wsOne_apply, realWordMass]
    rw [hnil_val, Finset.sum_congr rfl (fun a _ => hletter_val a), Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hcard_ne0]
    ring
  have hwsMul_real : ∀ (G H : WordSeries A ℤ),
      Summable (fun w : List A => (G w : ℝ) * realWordMass w) →
      Summable (fun w : List A => (H w : ℝ) * realWordMass w) →
      Summable (fun w : List A => ((wsMul G H w : ℤ) : ℝ) * realWordMass w) ∧
        (∑' w : List A, ((wsMul G H w : ℤ) : ℝ) * realWordMass w) =
          (∑' w : List A, (G w : ℝ) * realWordMass w) * (∑' w : List A, (H w : ℝ) * realWordMass w) := by
    intro G H hGs hHs
    let fG : List A → ℝ := fun w => (G w : ℝ) * realWordMass w
    let fH : List A → ℝ := fun w => (H w : ℝ) * realWordMass w
    have hGn : Summable (fun w : List A => ‖fG w‖) := hGs.abs
    have hHn : Summable (fun w : List A => ‖fH w‖) := hHs.abs
    have hprod_summ : Summable (fun p : List A × List A => fG p.1 * fH p.2) :=
      summable_mul_of_summable_norm hGn hHn
    let eSig : (Σ w : List A, Fin (w.length + 1)) ≃ List A × List A :=
      { toFun := fun p => (p.1.take p.2.1, p.1.drop p.2.1)
        invFun := fun q => ⟨q.1 ++ q.2, ⟨q.1.length, by simp⟩⟩
        left_inv := fun ⟨w, i⟩ => by
          have hi : i.1 ≤ w.length := Nat.lt_succ_iff.mp i.2
          have htake : (w.take i.1 ++ w.drop i.1) = w := List.take_append_drop i.1 w
          refine Sigma.ext htake ?_
          have hlen : (w.take i.1).length = i.1 := List.length_take_of_le hi
          refine (Fin.heq_ext_iff (by simp [htake])).mpr hlen
        right_inv := fun ⟨u, v⟩ => by simp }
    have hsig_summ : Summable (fun p : Σ w : List A, Fin (w.length + 1) =>
        fG (p.1.take p.2.1) * fH (p.1.drop p.2.1)) :=
      (eSig.summable_iff).mpr hprod_summ
    have hfiber_summ : Summable (fun w : List A =>
        ∑' i : Fin (w.length + 1), fG (w.take i.1) * fH (w.drop i.1)) :=
      hsig_summ.sigma' (fun _ => Summable.of_finite)
    have hterm_eq : ∀ w : List A,
        ((wsMul G H w : ℤ) : ℝ) * realWordMass w =
          ∑' i : Fin (w.length + 1), fG (w.take i.1) * fH (w.drop i.1) := by
      intro w
      rw [tsum_fintype, wsMul_apply]
      push_cast
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hw_mass : realWordMass w = realWordMass (w.take i.1) * realWordMass (w.drop i.1) := by
        conv_lhs => rw [← List.take_append_drop i.1 w]
        exact realWordMass_append _ _
      dsimp only [fG, fH]
      rw [hw_mass]
      ring
    have hGH_summ : Summable (fun w : List A => ((wsMul G H w : ℤ) : ℝ) * realWordMass w) :=
      hfiber_summ.congr (fun w => (hterm_eq w).symm)
    refine ⟨hGH_summ, ?_⟩
    calc
      (∑' w : List A, ((wsMul G H w : ℤ) : ℝ) * realWordMass w)
          = ∑' w : List A, ∑' i : Fin (w.length + 1), fG (w.take i.1) * fH (w.drop i.1) :=
        tsum_congr hterm_eq
      _ = ∑' p : (Σ w : List A, Fin (w.length + 1)), fG (p.1.take p.2.1) * fH (p.1.drop p.2.1) :=
        (hsig_summ.tsum_sigma' (fun _ => Summable.of_finite)).symm
      _ = ∑' p : List A × List A, fG p.1 * fH p.2 :=
        eSig.tsum_eq (fun p : List A × List A => fG p.1 * fH p.2)
      _ = (∑' w : List A, fG w) * (∑' w : List A, fH w) :=
        (tsum_mul_tsum_of_summable_norm hGn hHn).symm
  have hPA1_res := hwsMul_real P (wsSub (wsAlpha A) wsOne) hP_summ hA1_summ
  have hPA1Q_res := hwsMul_real (wsMul P (wsSub (wsAlpha A) wsOne)) Q hPA1_res.1 hQ_summ
  have hFsub1_summ : Summable (fun w : List A => ((wsSub F wsOne : WordSeries A ℤ) w : ℝ) * realWordMass w) := by
    rw [heq]
    exact hPA1Q_res.1
  have hFsub1_sum : (∑' w : List A, ((wsSub F wsOne : WordSeries A ℤ) w : ℝ) * realWordMass w) = 0 := by
    rw [heq, hPA1Q_res.2, hPA1_res.2, hA1_sum, mul_zero, zero_mul]
  have hOne_summ : Summable (fun w : List A => ((wsOne : WordSeries A ℤ) w : ℝ) * realWordMass w) := by
    refine summable_of_ne_finset_zero (s := {[]}) fun w hw => ?_
    have hne : w ≠ [] := by simpa using hw
    simp [wsOne_apply, hne]
  have hOne_sum : (∑' w : List A, ((wsOne : WordSeries A ℤ) w : ℝ) * realWordMass w) = 1 := by
    rw [tsum_eq_single ([] : List A)]
    · simp [realWordMass]
    · intro w hw
      simp [wsOne_apply, hw]
  have hF_eq : (fun w : List A => (F w : ℝ) * realWordMass w) =
      fun w : List A =>
        ((wsSub F wsOne : WordSeries A ℤ) w : ℝ) * realWordMass w +
          ((wsOne : WordSeries A ℤ) w : ℝ) * realWordMass w := by
    funext w
    simp [wsSub_apply]
    ring
  have hF_summ : Summable (fun w : List A => (F w : ℝ) * realWordMass w) := by
    rw [hF_eq]
    exact hFsub1_summ.add hOne_summ
  have hF_sum : (∑' w : List A, (F w : ℝ) * realWordMass w) = 1 := by
    rw [hF_eq, hFsub1_summ.tsum_add hOne_summ, hFsub1_sum, hOne_sum, zero_add]
  have hPQ0 : P [] * Q [] = 1 := by
    have h0 := congrFun heq []
    simp only [wsSub_apply, wsOne_nil, wsMul_nil, wsAlpha_apply, List.length_nil,
      Nat.zero_ne_add_one, ↓reduceIte, zero_sub, hF0] at h0
    linarith
  exact ⟨hF_sum, hF_summ, hPQ0⟩

omit [Fintype A] [Nonempty A] in
private theorem wsMul_left_cancel_of_const_unit
    {G H₁ H₂ : WordSeries A ℤ} (hG0 : G [] = 1 ∨ G [] = -1)
    (heq : wsMul G H₁ = wsMul G H₂) :
    H₁ = H₂ := by
  funext w
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | _ n ih =>
    subst hn
    have hw := congrFun heq w
    simp only [wsMul_apply, Fin.sum_univ_succ, Fin.val_zero, List.take_zero, List.drop_zero,
      Fin.val_succ] at hw
    have htail : (∑ i : Fin w.length, G (w.take (i.1 + 1)) * H₁ (w.drop (i.1 + 1))) =
        ∑ i : Fin w.length, G (w.take (i.1 + 1)) * H₂ (w.drop (i.1 + 1)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hlt : (w.drop (i.1 + 1)).length < w.length := by
        rw [List.length_drop]
        omega
      rw [ih (w.drop (i.1 + 1)).length hlt (w.drop (i.1 + 1)) rfl]
    rw [htail] at hw
    have hmul : G [] * H₁ w = G [] * H₂ w := add_right_cancel hw
    rcases hG0 with h1 | h1 <;> rw [h1] at hmul <;> omega

omit [Fintype A] [Nonempty A] in
/-- Inversion from `F - 1 = P * (A - 1) * Q` over `ℤ`:
when `P [] * Q [] = 1` (so `P [] = Q [] ∈ {1, -1}`), setting `F* = wsStar F` gives
`A* = Q * F* * P`, i.e., `wsChar Set.univ = wsMul (wsMul Q (wsStar F)) P`. -/
theorem wsChar_univ_eq_Q_mul_wsStar_mul_P
    {F P Q : WordSeries A ℤ}
    (hF0 : F [] = 0)
    (hPQ0 : P [] * Q [] = 1)
    (heq : wsSub F wsOne = wsMul (wsMul P (wsSub (wsAlpha A) wsOne)) Q) :
    (wsChar (Set.univ : Set (List A)) : WordSeries A ℤ) =
      wsMul (wsMul Q (wsStar F)) P := by
  let U : WordSeries A ℤ := wsMul (wsMul Q (wsStar F)) P
  have hP0 : P [] = 1 ∨ P [] = -1 := by
    have h := Int.mul_eq_one_iff_eq_one_or_neg_one.mp hPQ0
    rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact Or.inl h1
    · exact Or.inr h1
  have h1subF : wsSub wsOne F = wsMul (wsMul P (wsSub wsOne (wsAlpha A))) Q := by
    funext w
    have hneg : wsNeg (wsSub F wsOne) = wsNeg (wsMul (wsMul P (wsSub (wsAlpha A) wsOne)) Q) :=
      congrArg wsNeg heq
    have hlhs : wsNeg (wsSub F wsOne) = wsSub wsOne F := by
      funext u
      simp [wsNeg_apply, wsSub_apply]
    have hrhs : wsNeg (wsMul (wsMul P (wsSub (wsAlpha A) wsOne)) Q) =
        wsMul (wsMul P (wsSub wsOne (wsAlpha A))) Q := by
      rw [← neg_wsMul, ← wsMul_neg]
      congr 2
      funext u
      simp [wsNeg_apply, wsSub_apply]
    rw [hlhs, hrhs] at hneg
    exact congrFun hneg w
  have hPU : wsMul P (wsMul (wsSub wsOne (wsAlpha A)) U) = wsMul P wsOne := by
    calc
      wsMul P (wsMul (wsSub wsOne (wsAlpha A)) U)
          = wsMul (wsMul P (wsSub wsOne (wsAlpha A))) (wsMul (wsMul Q (wsStar F)) P) :=
        (wsMul_assoc _ _ _).symm
      _ = wsMul (wsMul (wsMul P (wsSub wsOne (wsAlpha A))) Q) (wsMul (wsStar F) P) := by
        rw [wsMul_assoc (wsMul P (wsSub wsOne (wsAlpha A))) Q (wsMul (wsStar F) P),
          wsMul_assoc Q (wsStar F) P]
      _ = wsMul (wsSub wsOne F) (wsMul (wsStar F) P) := by rw [← h1subF]
      _ = wsMul (wsMul (wsSub wsOne F) (wsStar F)) P := (wsMul_assoc _ _ _).symm
      _ = wsMul wsOne P := by rw [wsOne_sub_wsMul_wsStar hF0]
      _ = P := one_wsMul P
      _ = wsMul P wsOne := (wsMul_one P).symm
  have h1AU : wsMul (wsSub wsOne (wsAlpha A)) U = wsOne :=
    wsMul_left_cancel_of_const_unit hP0 hPU
  have h1A_univ : wsMul (wsSub wsOne (wsAlpha A)) (wsChar (Set.univ : Set (List A)) : WordSeries A ℤ) =
      wsOne := by
    rw [sub_wsMul, one_wsMul]
    funext w
    rw [wsSub_apply, wsAlpha_wsMul_apply]
    cases w with
    | nil => simp
    | cons a u => simp
  have h1A0 : (wsSub wsOne (wsAlpha A) : WordSeries A ℤ) [] = 1 ∨
      (wsSub wsOne (wsAlpha A) : WordSeries A ℤ) [] = -1 := by
    left
    simp [wsSub_apply, wsOne_nil, wsAlpha_apply]
  exact wsMul_left_cancel_of_const_unit h1A0 (h1A_univ.trans h1AU.symm)

/-- Nonnegative integral `F` with `F [] = 0`, `F - 1 = P (A - 1) Q`, `P, Q` bounded & thin:
`F` is characteristic (`∀ w, F w = 0 ∨ F w = 1`) and `wsSupport F` is a thin maximal code. -/
theorem converse_code_and_thin
    {F P Q : WordSeries A ℤ}
    (hFnn : ∀ w : List A, 0 ≤ F w)
    (hF0 : F [] = 0)
    (hPb : IsBoundedInt P) (hQb : IsBoundedInt Q)
    (hPt : IsThin (wsSupport P)) (hQt : IsThin (wsSupport Q))
    (heq : wsSub F wsOne = wsMul (wsMul P (wsSub (wsAlpha A) wsOne)) Q) :
    F = wsChar (wsSupport F) ∧
      IsMaximalCode (wsSupport F) ∧
      IsThin (wsSupport F) := by
  classical
  open scoped ENNReal in
  let X : Set (List A) := wsSupport F
  obtain ⟨hF_sum, hF_summ, hPQ0⟩ := realMass_eval_eq_one_and_const_mul hF0 hPb hQb hPt hQt heq
  have huniv_eq := wsChar_univ_eq_Q_mul_wsStar_mul_P hF0 hPQ0 heq
  have huniv_sub : (Set.univ : Set (List A)) ⊆
      langMul (wsSupport Q) (langMul (WordMonoid X) (wsSupport P)) := by
    have h1 : (Set.univ : Set (List A)) = wsSupport (wsChar (Set.univ : Set (List A)) : WordSeries A ℤ) :=
      (wsSupport_wsChar (R := ℤ) Set.univ).symm
    rw [h1, huniv_eq]
    intro w hw
    have hw' := wsSupport_wsMul_subset (wsMul Q (wsStar F)) P hw
    rcases hw' with ⟨u, hu, p, hp, rfl⟩
    have hu' := wsSupport_wsMul_subset Q (wsStar F) hu
    rcases hu' with ⟨q, hq, m, hm, rfl⟩
    exact ⟨q, hq, m ++ p, ⟨m, wsSupport_wsStar_subset hF0 hm, p, hp, rfl⟩, by simp [List.append_assoc]⟩
  have hQ_fin : langMass (wsSupport Q) < ⊤ := hasFiniteMass_of_isThin hQt
  have hP_fin : langMass (wsSupport P) < ⊤ := hasFiniteMass_of_isThin hPt
  have hM_top : langMass (WordMonoid X) = ⊤ := by
    by_contra hM_ne
    have hM_lt : langMass (WordMonoid X) < ⊤ := lt_top_iff_ne_top.mpr hM_ne
    have hprod_lt : langMass (wsSupport Q) * (langMass (WordMonoid X) * langMass (wsSupport P)) < ⊤ :=
      ENNReal.mul_lt_top hQ_fin (ENNReal.mul_lt_top hM_lt hP_fin)
    have hle : langMass (Set.univ : Set (List A)) ≤
        langMass (wsSupport Q) * (langMass (WordMonoid X) * langMass (wsSupport P)) := by
      refine (langMass_mono huniv_sub).trans ?_
      refine (langMass_langMul_le _ _).trans ?_
      exact mul_le_mul_of_nonneg_left (langMass_langMul_le _ _) (by positivity)
    rw [langMass_univ] at hle
    exact not_lt_of_ge hle hprod_lt
  have hX_lb : 1 ≤ langMass X := by
    have hsub : ∀ L : Set (List A), langMass L = ∑' w : L, wordMass w.1 := by
      intro L
      rw [langMass]
      simp_rw [← Set.indicator_apply (s := L) (f := wordMass)]
      exact (tsum_subtype L wordMass).symm
    have hsurj_wordMonoid : langMass (WordMonoid X) ≤ ∑' k : ℕ, (langMass X) ^ k := by
      rw [hsub (WordMonoid X), hsub X]
      let f : (Σ k : ℕ, Fin k → X) → WordMonoid X := fun ⟨k, p⟩ =>
        ⟨(List.ofFn (fun i => (p i).1)).flatten,
          ⟨List.ofFn (fun i => (p i).1), fun z hz => by
            rcases List.mem_ofFn.mp hz with ⟨i, rfl⟩
            exact (p i).2, rfl⟩⟩
      have hfsurj : Function.Surjective f := by
        rintro ⟨w, ws, hws, rfl⟩
        refine ⟨⟨ws.length, fun i => ⟨ws[i.1], hws ws[i.1] (List.getElem_mem ..)⟩⟩, ?_⟩
        ext1
        simp [f, List.ofFn_getElem]
      have h1 : (∑' w : WordMonoid X, wordMass w.1) ≤
          ∑' p : (Σ k : ℕ, Fin k → X), wordMass (f p).1 :=
        tsum_le_tsum_comp_of_surjective hfsurj (fun w : WordMonoid X => wordMass w.1)
      refine h1.trans_eq ?_
      rw [tsum_sigma']
      refine tsum_congr fun k => ?_
      have he_val : ∀ (m : ℕ) (p : Fin m → X),
          wordMass (f ⟨m, p⟩).1 = wordMass (List.ofFn (fun i => (p i).1)).flatten := fun _ _ => rfl
      simp_rw [he_val]
      induction k with
      | zero => simp [wordMass_nil]
      | succ k ih =>
        let eFin : (X × (Fin k → X)) ≃ (Fin (k + 1) → X) :=
          { toFun := fun q => Fin.cons q.1 q.2
            invFun := fun p => (p 0, fun i => p i.succ)
            left_inv := fun q => by ext <;> simp
            right_inv := fun p => by
              funext i
              refine Fin.cases rfl (fun j => rfl) i }
        rw [← eFin.tsum_eq (fun p : Fin (k + 1) → X =>
          wordMass (List.ofFn (fun i => (p i).1)).flatten), tsum_prod']
        have hstep : ∀ (c : X) (p : Fin k → X),
            wordMass (List.ofFn (fun i => (eFin (c, p) i).1)).flatten =
              wordMass c.1 * wordMass (List.ofFn (fun i => (p i).1)).flatten := by
          intro c p
          have hcons : (fun i : Fin (k + 1) => (eFin (c, p) i).1) =
              Fin.cons c.1 (fun i : Fin k => (p i).1) := by
            funext i
            refine Fin.cases rfl (fun j => rfl) i
          rw [hcons, List.ofFn_succ, List.flatten_cons, wordMass_append]
          rfl
        simp_rw [hstep, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
        rw [ih, pow_succ']
    by_contra hlt
    have hlt1 : langMass X < 1 := not_le.mp hlt
    have hne : langMass (WordMonoid X) ≠ ⊤ := by
      have hgeom : (∑' k : ℕ, (langMass X) ^ k) ≠ ⊤ := by
        rw [ENNReal.tsum_geometric, ← lt_top_iff_ne_top, ENNReal.inv_lt_top, tsub_pos_iff_lt]
        exact hlt1
      exact ne_top_of_le_ne_top hgeom hsurj_wordMonoid
    exact hne hM_top
  have hword_toReal : ∀ w : List A, (wordMass w).toReal = realWordMass w := fun w => by
    simp [wordMass, realWordMass, ENNReal.toReal_pow, ENNReal.toReal_inv]
  have hX_le_F : ∀ w : List A, (if w ∈ X then realWordMass w else 0) ≤ (F w : ℝ) * realWordMass w := by
    intro w
    by_cases hw : w ∈ X
    · have hw_pos : 1 ≤ F w := by
        have hne : F w ≠ 0 := hw
        have hnn := hFnn w
        omega
      have h1 : (1 : ℝ) ≤ F w := by exact_mod_cast hw_pos
      rw [ite_eq_left hw]
      simpa using mul_le_mul_of_nonneg_right h1 (realWordMass_pos w).le
    · have h0 : F w = 0 := by
        by_contra hne
        exact hw hne
      simp [hw, h0]
  have hX_summ_real : Summable (fun w : List A => if w ∈ X then realWordMass w else 0) :=
    Summable.of_nonneg_of_le (fun w => by split_ifs <;> simp [(realWordMass_pos w).le])
      hX_le_F hF_summ
  have hX_tsum_le : (∑' w : List A, if w ∈ X then realWordMass w else 0) ≤
      ∑' w : List A, (F w : ℝ) * realWordMass w :=
    hX_summ_real.tsum_le_tsum hX_le_F hF_summ
  have hX_mass_le : langMass X ≤ 1 := by
    have hnn_mass : Summable (fun w : List A => (if w ∈ X then wordMass w else 0).toReal) := by
      refine hX_summ_real.congr fun w => ?_
      by_cases hw : w ∈ X <;> simp [hw, hword_toReal w]
    have hne_top : (∑' w : List A, if w ∈ X then wordMass w else 0) ≠ ⊤ := by
      by_contra htop
      have h1 : ∀ N : ℕ, ∃ S : Finset (List A),
          (N : ℝ) < ∑ w ∈ S, (if w ∈ X then realWordMass w else 0) := by
        intro N
        have hsup := tsum_eq_iSup_sum (f := fun w : List A => if w ∈ X then wordMass w else 0)
        rw [htop] at hsup
        have hlt_top : ((N + 1 : ℕ) : ℝ≥0∞) < ⨆ S : Finset (List A),
            ∑ w ∈ S, (if w ∈ X then wordMass w else 0) := by
          rw [← hsup]
          exact ENNReal.natCast_lt_top (N + 1)
        rcases lt_iSup_iff.mp hlt_top with ⟨S, hS⟩
        refine ⟨S, ?_⟩
        have hS_ne_top : (∑ w ∈ S, if w ∈ X then wordMass w else 0) ≠ ⊤ :=
          ENNReal.sum_ne_top.mpr fun w _ => by
            by_cases hw : w ∈ X
            · simp [hw, wordMass_ne_top w]
            · simp [hw]
        have htoReal := (ENNReal.toReal_lt_toReal (ENNReal.natCast_ne_top (N + 1)) hS_ne_top).mpr hS
        rw [ENNReal.toReal_natCast, ENNReal.toReal_sum (fun w _ => by
          by_cases hw : w ∈ X
          · simp [hw, wordMass_ne_top w]
          · simp [hw])] at htoReal
        have hsum_eq : (∑ w ∈ S, (if w ∈ X then wordMass w else 0).toReal) =
            ∑ w ∈ S, (if w ∈ X then realWordMass w else 0) :=
          Finset.sum_congr rfl fun w _ => by by_cases hw : w ∈ X <;> simp [hw, hword_toReal w]
        rw [hsum_eq] at htoReal
        have hN : (N : ℝ) < (N + 1 : ℕ) := by exact_mod_cast Nat.lt_succ_self N
        exact hN.trans htoReal
      obtain ⟨N, hN⟩ := exists_nat_gt (∑' w : List A, if w ∈ X then realWordMass w else 0)
      rcases h1 N with ⟨S, hS⟩
      have hle_tsum : (∑ w ∈ S, if w ∈ X then realWordMass w else 0) ≤
          ∑' w : List A, if w ∈ X then realWordMass w else 0 :=
        hX_summ_real.sum_le_tsum S (fun w _ => by split_ifs <;> simp [(realWordMass_pos w).le])
      linarith
    have htoReal_eq : (langMass X).toReal = ∑' w : List A, if w ∈ X then realWordMass w else 0 := by
      rw [langMass, ENNReal.tsum_toReal_eq (fun w => by
        by_cases hw : w ∈ X
        · simp [hw, wordMass_ne_top w]
        · simp [hw])]
      refine tsum_congr fun w => ?_
      by_cases hw : w ∈ X <;> simp [hw, hword_toReal w]
    have htoReal_le : (langMass X).toReal ≤ 1 := by
      rw [htoReal_eq]
      exact hX_tsum_le.trans_eq hF_sum
    exact (ENNReal.toReal_le_toReal hne_top ENNReal.one_ne_top).mp htoReal_le
  have hX_mass_eq : langMass X = 1 := le_antisymm hX_mass_le hX_lb
  have hF_eq_char : F = wsChar X := by
    have hdiff_zero : ∀ w : List A,
        (F w : ℝ) * realWordMass w - (if w ∈ X then realWordMass w else 0) = 0 := by
      have hdiff_summ : Summable (fun w : List A =>
          (F w : ℝ) * realWordMass w - (if w ∈ X then realWordMass w else 0)) :=
        hF_summ.sub hX_summ_real
      have hdiff_tsum : (∑' w : List A,
          ((F w : ℝ) * realWordMass w - (if w ∈ X then realWordMass w else 0))) = 0 := by
        rw [hF_summ.tsum_sub hX_summ_real, hF_sum]
        have hX_real_one : (∑' w : List A, if w ∈ X then realWordMass w else 0) = 1 := by
          have hne_top : langMass X ≠ ⊤ := by rw [hX_mass_eq]; exact ENNReal.one_ne_top
          have htoReal_eq : (langMass X).toReal = ∑' w : List A, if w ∈ X then realWordMass w else 0 := by
            rw [langMass, ENNReal.tsum_toReal_eq (fun w => by
              by_cases hw : w ∈ X
              · simp [hw, wordMass_ne_top w]
              · simp [hw])]
            refine tsum_congr fun w => ?_
            by_cases hw : w ∈ X <;> simp [hw, hword_toReal w]
          rw [← htoReal_eq, hX_mass_eq, ENNReal.toReal_one]
        rw [hX_real_one, sub_self]
      intro w
      by_contra hne
      have hpos : 0 < (F w : ℝ) * realWordMass w - (if w ∈ X then realWordMass w else 0) :=
        lt_of_le_of_ne (sub_nonneg.mpr (hX_le_F w)) (Ne.symm hne)
      have hle_sum : (F w : ℝ) * realWordMass w - (if w ∈ X then realWordMass w else 0) ≤
          ∑' x : List A, ((F x : ℝ) * realWordMass x - (if x ∈ X then realWordMass x else 0)) :=
        hdiff_summ.le_tsum w (fun x _ => sub_nonneg.mpr (hX_le_F x))
      linarith
    funext w
    have hw := hdiff_zero w
    by_cases hmem : w ∈ X
    · rw [ite_eq_left hmem] at hw
      have hmul : ((F w : ℝ) - 1) * realWordMass w = 0 := by linarith
      rcases mul_eq_zero.mp hmul with h0 | h0
      · have hF1 : (F w : ℝ) = 1 := sub_eq_zero.mp h0
        have hF1_int : F w = 1 := by exact_mod_cast hF1
        rw [hF1_int, wsChar_mem hmem]
      · exact absurd h0 (realWordMass_pos w).ne'
    · have h0 : F w = 0 := by
        by_contra hne
        exact hmem hne
      rw [h0, wsChar_not_mem hmem]
  have hX_code : IsCode X := by
    refine ⟨fun x hx => fun hnil => ?_, ?_⟩
    · rw [hnil] at hx
      exact hx hF0
    · intro ws₁_0 ws₂_0 h₁_0 h₂_0 hflat_0
      by_contra hne_0
      have hcnt : Countable A := inferInstance
      obtain ⟨idx, hidx⟩ := Countable.exists_injective_nat (List A)
      let ord : List (List A) → List (List A) → Prop := fun a b =>
        List.Shortlex (· < ·) (a.map idx) (b.map idx)
      have hwf : WellFounded ord :=
        InvImage.wf (fun a : List (List A) => a.map idx) (List.Shortlex.wf Nat.lt_wfRel.wf)
      have hord_asym : ∀ a b, ord a b → ¬ ord b a := by
        intro a b hab hba
        exact asymm hab hba
      have hord_total : ∀ a b, a ≠ b → ord a b ∨ ord b a := by
        intro a b hab
        have hmap_ne : a.map idx ≠ b.map idx := fun hm => hab (List.map_injective_iff.mpr hidx hm)
        by_cases h1 : ord a b
        · exact Or.inl h1
        · by_cases h2 : ord b a
          · exact Or.inr h2
          · exfalso
            have h1' : ¬ List.Shortlex (· < ·) (a.map idx) (b.map idx) := h1
            have h2' : ¬ List.Shortlex (· < ·) (b.map idx) (a.map idx) := h2
            exact hmap_ne (Std.Trichotomous.trichotomous (a.map idx) (b.map idx) h1' h2')
      obtain ⟨u_bad, v_bad, hu_mem, hv_mem, huv_flat, huv_ord⟩ :
          ∃ u_bad v_bad : List (List A),
            (∀ x ∈ u_bad, x ∈ X) ∧ (∀ x ∈ v_bad, x ∈ X) ∧
            u_bad.flatten = v_bad.flatten ∧ ord u_bad v_bad := by
        rcases hord_total ws₁_0 ws₂_0 hne_0 with h12 | h21
        · exact ⟨ws₁_0, ws₂_0, h₁_0, h₂_0, hflat_0, h12⟩
        · exact ⟨ws₂_0, ws₁_0, h₂_0, h₁_0, hflat_0.symm, h21⟩
      have hv_ne : v_bad ≠ [] := by
        intro hnil
        rw [hnil] at huv_ord
        simp [ord] at huv_ord
      have hreplace : ∀ p s : List (List A), ord (p ++ u_bad ++ s) (p ++ v_bad ++ s) := by
        intro p s
        dsimp [ord]
        simp only [List.map_append]
        have h2' : List.Shortlex (· < ·) (u_bad.map idx ++ s.map idx) (v_bad.map idx ++ s.map idx) := by
          rcases List.shortlex_def.mp huv_ord with hlen | ⟨hlen, hlex⟩
          · apply List.Shortlex.of_length_lt
            simp only [List.length_append]
            omega
          · apply List.Shortlex.of_lex
            · simp only [List.length_append, hlen]
            · have hlex_app : ∀ {l₁ l₂ : List ℕ} (t : List ℕ),
                  l₁.length = l₂.length → List.Lex (· < ·) l₁ l₂ →
                    List.Lex (· < ·) (l₁ ++ t) (l₂ ++ t) := by
                intro l₁ l₂ t hlen_eq hlex_rel
                induction hlex_rel with
                | nil => simp at hlen_eq
                | cons h ih =>
                  simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen_eq
                  exact List.Lex.cons (ih hlen_eq)
                | rel h => exact List.Lex.rel h
              exact hlex_app (s.map idx) hlen hlex
        rw [List.append_assoc, List.append_assoc]
        exact List.Shortlex.append_left h2' (p.map idx)
      have hmin_parse : ∀ w ∈ WordMonoid X, ∃ ws : List (List A),
          (∀ x ∈ ws, x ∈ X) ∧ ws.flatten = w ∧ ¬ v_bad <:+: ws := by
        intro w ⟨ws0, hws0, hflat0⟩
        have hstep : ∀ ws : List (List A), (∀ x ∈ ws, x ∈ X) → ws.flatten = w →
            ∃ ws' : List (List A), (∀ x ∈ ws', x ∈ X) ∧ ws'.flatten = w ∧ ¬ v_bad <:+: ws' := by
          intro ws
          induction ws using hwf.induction with
          | h ws ih =>
            intro hwsX hws_flat
            by_cases hfac : v_bad <:+: ws
            · rcases hfac with ⟨p, s, rfl⟩
              have hlt : ord (p ++ u_bad ++ s) (p ++ v_bad ++ s) := hreplace p s
              refine ih (p ++ u_bad ++ s) hlt (fun x hx => ?_) ?_
              · simp only [List.mem_append] at hx
                rcases hx with (hx | hx) | hx
                · exact hwsX x (by simp [hx])
                · exact hu_mem x hx
                · exact hwsX x (by simp [hx])
              · simpa [List.flatten_append, huv_flat] using hws_flat
            · exact ⟨ws, hwsX, hws_flat, hfac⟩
        exact hstep ws0 hws0 hflat0
      let ℓ : ℕ := v_bad.length
      have hℓ_pos : 0 < ℓ := List.length_pos_iff.mpr hv_ne
      let BadBlock : Fin ℓ → X := fun i =>
        ⟨v_bad[i.1], hv_mem v_bad[i.1] (List.getElem_mem ..)⟩
      let GoodTuple (k : ℕ) : Type _ :=
        {f : Fin k → X // ∀ i : ℕ, (hi : i + ℓ ≤ k) → ∃ j : Fin ℓ, f ⟨i + j.1, by
          have hj : j.1 < ℓ := j.2
          exact lt_of_lt_of_le (Nat.add_lt_add_left hj i) hi⟩ ≠ BadBlock j}
      have hprod_fin : ∀ m : ℕ, (∑' f : Fin m → X, ∏ i : Fin m, wordMass (f i).1) = (langMass X) ^ m := by
        intro m
        have hsub : langMass X = ∑' x : X, wordMass x.1 := by
          rw [langMass]
          simp_rw [← Set.indicator_apply (s := X) (f := wordMass)]
          exact (tsum_subtype X wordMass).symm
        rw [hsub]
        induction m with
        | zero => simp
        | succ m ih =>
          let eFin : (X × (Fin m → X)) ≃ (Fin (m + 1) → X) :=
            { toFun := fun q => Fin.cons q.1 q.2
              invFun := fun p => (p 0, fun i => p i.succ)
              left_inv := fun q => by ext <;> simp
              right_inv := fun p => by
                funext i
                refine Fin.cases rfl (fun j => rfl) i }
          rw [← eFin.tsum_eq (fun p : Fin (m + 1) → X => ∏ i : Fin (m + 1), wordMass (p i).1),
            tsum_prod']
          have hstep : ∀ (c : X) (p : Fin m → X),
              (∏ i : Fin (m + 1), wordMass (eFin (c, p) i).1) =
                wordMass c.1 * ∏ i : Fin m, wordMass (p i).1 := by
            intro c p
            rw [Fin.prod_univ_succ]
            simp [eFin]
          simp_rw [hstep, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
          rw [ih, pow_succ']
      let c_bad : ℝ≥0∞ := ∏ j : Fin ℓ, wordMass (BadBlock j).1
      have hc_pos : 0 < c_bad := by
        have hmem : ∀ j ∈ (Finset.univ : Finset (Fin ℓ)), wordMass (BadBlock j).1 ≠ 0 :=
          fun j _ => (wordMass_pos _).ne'
        exact pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr hmem)
      have hc_le_one : c_bad ≤ 1 := by
        refine Finset.prod_le_one fun j _ => wordMass_le_one _
      have hc_ne_top : c_bad ≠ ⊤ := (lt_of_le_of_lt hc_le_one ENNReal.one_lt_top).ne
      let GoodBlock := {b : Fin ℓ → X // b ≠ BadBlock}
      have hgood_block_sum : (∑' b : GoodBlock, ∏ j : Fin ℓ, wordMass (b.1 j).1) = 1 - c_bad := by
        have hsplit : (∑' b : Fin ℓ → X, ∏ j : Fin ℓ, wordMass (b j).1) =
            (∑' b : GoodBlock, ∏ j : Fin ℓ, wordMass (b.1 j).1) + c_bad := by
          let eSplit : GoodBlock ⊕ Unit ≃ (Fin ℓ → X) :=
            { toFun := Sum.elim Subtype.val (fun _ => BadBlock)
              invFun := fun b => by
                by_cases h : b = BadBlock
                · exact Sum.inr ()
                · exact Sum.inl ⟨b, h⟩
              left_inv := fun s => by
                rcases s with ⟨b, hb⟩ | u
                · simp [hb]
                · simp
              right_inv := fun b => by
                by_cases h : b = BadBlock <;> simp [h] }
          rw [← eSplit.tsum_eq, CompleteLattice.summable.tsum_sum CompleteLattice.summable]
          simp only [tsum_fintype, Fintype.univ_punit, Finset.sum_singleton]
          rfl
        rw [hprod_fin ℓ, hX_mass_eq, one_pow] at hsplit
        exact (ENNReal.eq_sub_of_add_eq hc_ne_top hsplit.symm)
      have hblock_bound : ∀ q rem : ℕ,
          (∑' f : GoodTuple (q * ℓ + rem), ∏ i : Fin (q * ℓ + rem), wordMass (f.1 i).1) ≤
            (1 - c_bad) ^ q := by
        intro q rem
        let toBlk : GoodTuple (q * ℓ + rem) → (Fin q → GoodBlock) × (Fin rem → X) :=
          fun f =>
            (fun i =>
              ⟨fun j => f.1 ⟨i.1 * ℓ + j.1, by
                have hi : i.1 + 1 ≤ q := i.2
                have hmul : (i.1 + 1) * ℓ ≤ q * ℓ := Nat.mul_le_mul_right ℓ hi
                have hj : j.1 < ℓ := j.2
                nlinarith⟩,
               fun heq => by
                 have hbound : i.1 * ℓ + ℓ ≤ q * ℓ + rem := by
                   have hi : i.1 + 1 ≤ q := i.2
                   have hmul : (i.1 + 1) * ℓ ≤ q * ℓ := Nat.mul_le_mul_right ℓ hi
                   linarith
                 obtain ⟨j, hj⟩ := f.2 (i.1 * ℓ) hbound
                 exact hj (congrFun heq j)⟩,
             fun r => f.1 ⟨q * ℓ + r.1, by omega⟩)
        have htoBlk_inj : Function.Injective toBlk := by
          intro f₁ f₂ h
          apply Subtype.ext
          funext i
          by_cases hi : i.1 < q * ℓ
          · have hi' : i.1 < ℓ * q := by nlinarith
            let qi : Fin q := ⟨i.1 / ℓ, Nat.div_lt_of_lt_mul hi'⟩
            let rj : Fin ℓ := ⟨i.1 % ℓ, Nat.mod_lt i.1 hℓ_pos⟩
            have hqeq : qi.1 * ℓ + rj.1 = i.1 := by
              have hdiv := Nat.div_add_mod i.1 ℓ
              dsimp [qi, rj]
              rw [mul_comm (i.1 / ℓ) ℓ]
              exact hdiv
            have hblk := congrArg Subtype.val (congrFun (congrArg Prod.fst h) qi)
            have hj := congrFun hblk rj
            dsimp only [toBlk] at hj
            have hi1 : (⟨qi.1 * ℓ + rj.1, by
              have hi'' : qi.1 + 1 ≤ q := qi.2
              have hmul : (qi.1 + 1) * ℓ ≤ q * ℓ := Nat.mul_le_mul_right ℓ hi''
              have hj' : rj.1 < ℓ := rj.2
              nlinarith⟩ : Fin (q * ℓ + rem)) = i := Fin.ext hqeq
            simpa [hi1] using hj
          · let rr : Fin rem := ⟨i.1 - q * ℓ, by omega⟩
            have hr := congrFun (congrArg Prod.snd h) rr
            dsimp only [toBlk] at hr
            have hi1 : (⟨q * ℓ + rr.1, by omega⟩ : Fin (q * ℓ + rem)) = i := by
              ext; dsimp [rr]; omega
            simpa [hi1] using hr
        have hmass_eq : ∀ f : GoodTuple (q * ℓ + rem),
            (∏ i : Fin (q * ℓ + rem), wordMass (f.1 i).1) =
              (∏ a : Fin q, ∏ j : Fin ℓ, wordMass (((toBlk f).1 a).1 j).1) *
                (∏ r : Fin rem, wordMass ((toBlk f).2 r).1) := by
          intro f
          let eIdx : Fin q × Fin ℓ ⊕ Fin rem ≃ Fin (q * ℓ + rem) :=
            { toFun := Sum.elim
                (fun p => ⟨p.1.1 * ℓ + p.2.1, by
                  have h1 : p.1.1 + 1 ≤ q := p.1.2
                  have h2 : (p.1.1 + 1) * ℓ ≤ q * ℓ := Nat.mul_le_mul_right ℓ h1
                  have h3 : p.2.1 < ℓ := p.2.2
                  nlinarith⟩)
                (fun r => ⟨q * ℓ + r.1, by omega⟩)
              invFun := fun i =>
                if hi : i.1 < q * ℓ then
                  Sum.inl (⟨i.1 / ℓ, Nat.div_lt_of_lt_mul (by nlinarith)⟩,
                    ⟨i.1 % ℓ, Nat.mod_lt i.1 hℓ_pos⟩)
                else
                  Sum.inr ⟨i.1 - q * ℓ, by omega⟩
              left_inv := fun s => by
                rcases s with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ | ⟨r, hr⟩
                · have hlt : a * ℓ + b < q * ℓ := by nlinarith
                  dsimp only [Sum.elim_inl]
                  rw [dite_eq_left hlt]
                  congr 1
                  ext
                  · dsimp; rw [mul_comm a ℓ, Nat.mul_add_div hℓ_pos, Nat.div_eq_of_lt hb, add_zero]
                  · dsimp; rw [mul_comm a ℓ, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
                · have hnot : ¬ (q * ℓ + r < q * ℓ) := by omega
                  dsimp only [Sum.elim_inr]
                  rw [dite_eq_right hnot]
                  congr 1
                  ext; simp
              right_inv := fun i => by
                by_cases hi : i.1 < q * ℓ
                · simp only [dite_eq_left hi, Sum.elim_inl]
                  ext
                  have hdiv := Nat.div_add_mod i.1 ℓ
                  dsimp
                  rw [mul_comm (i.1 / ℓ) ℓ]
                  exact hdiv
                · simp only [dite_eq_right hi, Sum.elim_inr]
                  ext
                  dsimp
                  omega }
          rw [← eIdx.prod_comp, Fintype.prod_sum_type, Fintype.prod_prod_type]
          rfl
        let g : (Fin q → GoodBlock) × (Fin rem → X) → ℝ≥0∞ := fun p =>
          (∏ a : Fin q, ∏ j : Fin ℓ, wordMass ((p.1 a).1 j).1) *
            (∏ r : Fin rem, wordMass (p.2 r).1)
        have hle1 : (∑' f : GoodTuple (q * ℓ + rem), ∏ i : Fin (q * ℓ + rem), wordMass (f.1 i).1) ≤
            ∑' p : (Fin q → GoodBlock) × (Fin rem → X), g p := by
          calc
            ∑' f : GoodTuple (q * ℓ + rem), ∏ i : Fin (q * ℓ + rem), wordMass (f.1 i).1
                = ∑' f : GoodTuple (q * ℓ + rem), g (toBlk f) := by
              refine tsum_congr fun f => hmass_eq f
            _ ≤ ∑' p : (Fin q → GoodBlock) × (Fin rem → X), g p :=
              tsum_comp_le_tsum_of_injective htoBlk_inj g
        have hprod_eval : (∑' p : (Fin q → GoodBlock) × (Fin rem → X), g p) = (1 - c_bad) ^ q := by
          rw [tsum_prod']
          have hrem_sum : (∑' r : Fin rem → X, ∏ i : Fin rem, wordMass (r i).1) = 1 := by
            rw [hprod_fin rem, hX_mass_eq, one_pow]
          simp_rw [g, ENNReal.tsum_mul_left, hrem_sum, mul_one]
          have hgood_pow : ∀ m : ℕ,
              (∑' f : Fin m → GoodBlock, ∏ a : Fin m, ∏ j : Fin ℓ, wordMass ((f a).1 j).1) =
                (1 - c_bad) ^ m := by
            intro m
            induction m with
            | zero => simp
            | succ m ihm =>
              let eFinQ : (GoodBlock × (Fin m → GoodBlock)) ≃ (Fin (m + 1) → GoodBlock) :=
                { toFun := fun p => Fin.cons p.1 p.2
                  invFun := fun f => (f 0, fun i => f i.succ)
                  left_inv := fun p => by ext <;> simp
                  right_inv := fun f => by
                    funext i
                    refine Fin.cases rfl (fun j => rfl) i }
              rw [← eFinQ.tsum_eq, tsum_prod']
              have hstepQ : ∀ (b : GoodBlock) (f : Fin m → GoodBlock),
                  (∏ a : Fin (m + 1), ∏ j : Fin ℓ, wordMass ((eFinQ (b, f) a).1 j).1) =
                    (∏ j : Fin ℓ, wordMass (b.1 j).1) *
                      ∏ a : Fin m, ∏ j : Fin ℓ, wordMass ((f a).1 j).1 := by
                intro b f
                rw [Fin.prod_univ_succ]
                simp [eFinQ]
              simp_rw [hstepQ, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, hgood_block_sum]
              rw [ihm, pow_succ']
          exact hgood_pow q
        exact hle1.trans_eq hprod_eval
      have hM_fin : langMass (WordMonoid X) < ⊤ := by
        have hsub : langMass (WordMonoid X) = ∑' w : WordMonoid X, wordMass w.1 := by
          rw [langMass]
          simp_rw [← Set.indicator_apply (s := WordMonoid X) (f := wordMass)]
          exact (tsum_subtype (WordMonoid X) wordMass).symm
        rw [hsub]
        let toWord : (Σ k : ℕ, GoodTuple k) → WordMonoid X := fun ⟨k, f⟩ =>
          ⟨(List.ofFn (fun i => (f.1 i).1)).flatten,
            ⟨List.ofFn (fun i => (f.1 i).1), fun z hz => by
              rcases List.mem_ofFn.mp hz with ⟨i, rfl⟩
              exact (f.1 i).2, rfl⟩⟩
        have hsurj : Function.Surjective toWord := by
          rintro ⟨w, hwM⟩
          obtain ⟨ws, hwsX, hws_flat, hno_bad⟩ := hmin_parse w hwM
          let f : Fin ws.length → X := fun i => ⟨ws[i.1], hwsX ws[i.1] (List.getElem_mem ..)⟩
          have hf_good : ∀ i : ℕ, (hi : i + ℓ ≤ ws.length) →
              ∃ j : Fin ℓ, f ⟨i + j.1, by
                have hj : j.1 < ℓ := j.2
                exact lt_of_lt_of_le (Nat.add_lt_add_left hj i) hi⟩ ≠ BadBlock j := by
            intro i hi
            by_contra h
            push Not at h
            apply hno_bad
            refine ⟨ws.take i, ws.drop (i + ℓ), ?_⟩
            have hmid : (ws.drop i).take ℓ = v_bad := by
              apply List.ext_getElem
              · simp [List.length_take, List.length_drop, ℓ]
                omega
              · intro j hj1 hj2
                have hj' : j < ℓ := by simpa [ℓ] using hj2
                have hfj := congrArg Subtype.val (h ⟨j, hj'⟩)
                simpa [f, BadBlock, List.getElem_take, List.getElem_drop] using hfj
            rw [← hmid, List.append_assoc, ← List.drop_drop (i := ℓ) (j := i),
              List.take_append_drop, List.take_append_drop]
          refine ⟨⟨ws.length, ⟨f, hf_good⟩⟩, ?_⟩
          ext1
          simp [toWord, f, List.ofFn_getElem, hws_flat]
        have hle_sum : (∑' w : WordMonoid X, wordMass w.1) ≤
            ∑' p : (Σ k : ℕ, GoodTuple k), wordMass (toWord p).1 :=
          tsum_le_tsum_comp_of_surjective hsurj (fun w : WordMonoid X => wordMass w.1)
        have hflat_mass : ∀ (k : ℕ) (f : GoodTuple k),
            wordMass (toWord ⟨k, f⟩).1 = ∏ i : Fin k, wordMass (f.1 i).1 := by
          intro k f
          dsimp [toWord]
          clear hsurj hle_sum
          induction k with
          | zero => simp [wordMass_nil]
          | succ k ih =>
            let f' : GoodTuple k := ⟨fun i => f.1 i.succ, fun i hi => by
              obtain ⟨j, hj⟩ := f.2 (i + 1) (by omega)
              refine ⟨j, ?_⟩
              have hidx_eq : (⟨i + j.1, by
                have hj' : j.1 < ℓ := j.2
                exact lt_of_lt_of_le (Nat.add_lt_add_left hj' i) hi⟩ : Fin k).succ =
                  ⟨i + 1 + j.1, by
                    have hj' : j.1 < ℓ := j.2
                    exact lt_of_lt_of_le (Nat.add_lt_add_left hj' (i + 1)) (by omega)⟩ :=
                Fin.ext (by simp [Fin.succ]; omega)
              dsimp only
              rw [hidx_eq]
              exact hj⟩
            have hcons : List.ofFn (fun i : Fin (k + 1) => (f.1 i).1) =
                (f.1 0).1 :: List.ofFn (fun i : Fin k => (f'.1 i).1) := by
              rw [List.ofFn_succ]
            rw [hcons, List.flatten_cons, wordMass_append, Fin.prod_univ_succ]
            congr 1
            exact ih f'
        have hsigma : (∑' p : (Σ k : ℕ, GoodTuple k), wordMass (toWord p).1) =
            ∑' k : ℕ, ∑' f : GoodTuple k, ∏ i : Fin k, wordMass (f.1 i).1 := by
          rw [tsum_sigma']
          refine tsum_congr fun k => tsum_congr fun f => hflat_mass k f
        let eNat : (ℕ × Fin ℓ) ≃ ℕ :=
          { toFun := fun p => p.1 * ℓ + p.2.1
            invFun := fun m => (m / ℓ, ⟨m % ℓ, Nat.mod_lt m hℓ_pos⟩)
            left_inv := fun ⟨q, r⟩ => by
              ext
              · dsimp; rw [mul_comm q ℓ, Nat.mul_add_div hℓ_pos, Nat.div_eq_of_lt r.2, add_zero]
              · dsimp; rw [mul_comm q ℓ, Nat.mul_add_mod, Nat.mod_eq_of_lt r.2]
            right_inv := fun m => by
              dsimp
              rw [mul_comm (m / ℓ) ℓ, Nat.div_add_mod] }
        have hreidx : (∑' k : ℕ, ∑' f : GoodTuple k, ∏ i : Fin k, wordMass (f.1 i).1) ≤
            ∑' q : ℕ, (ℓ : ℝ≥0∞) * (1 - c_bad) ^ q := by
          rw [← eNat.tsum_eq, tsum_prod']
          refine tsum_le_tsum fun q => ?_
          rw [tsum_fintype]
          calc
            ∑ r : Fin ℓ, ∑' f : GoodTuple (q * ℓ + r.1), ∏ i : Fin (q * ℓ + r.1), wordMass (f.1 i).1
                ≤ ∑ _r : Fin ℓ, (1 - c_bad) ^ q :=
              Finset.sum_le_sum fun r _ => hblock_bound q r.1
            _ = (ℓ : ℝ≥0∞) * (1 - c_bad) ^ q := by simp
        refine lt_of_le_of_lt (hle_sum.trans (hsigma.le.trans hreidx)) ?_
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
        apply ENNReal.mul_lt_top (ENNReal.natCast_lt_top ℓ)
        rw [ENNReal.inv_lt_top, tsub_pos_iff_lt]
        exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hc_pos.ne'
      exact hM_fin.ne hM_top
  have hX_max : IsMaximalCode X := isMaximalCode_of_isCode_langMass_eq_one hX_code hX_mass_eq
  have hX_thin : IsThin X := by
    have hA1_thin : IsThin (wsSupport (wsSub (wsAlpha A) wsOne : WordSeries A ℤ)) := by
      obtain ⟨a⟩ := ‹Nonempty A›
      refine ⟨[a, a], by simp, fun w hw hfac => ?_⟩
      rcases hfac with ⟨p, s, rfl⟩
      have hlen : (p ++ [a, a] ++ s).length ≥ 2 := by
        simp only [List.length_append, List.length_cons, List.length_nil]
        omega
      have hw_ne : p ++ [a, a] ++ s ≠ [] := by
        intro hnil
        rw [hnil] at hlen
        simp at hlen
      have hlen1 : (p ++ [a, a] ++ s).length ≠ 1 := by omega
      simp only [mem_wsSupport, wsSub_apply, wsAlpha_apply, wsOne_apply] at hw
      rw [ite_eq_right hlen1, ite_eq_right hw_ne, sub_self] at hw
      exact hw rfl
    have hsub : X ⊆ langMul (wsSupport P)
        (langMul (wsSupport (wsSub (wsAlpha A) wsOne : WordSeries A ℤ)) (wsSupport Q)) := by
      intro w hw
      have hw_ne : w ≠ [] := fun hnil => hw (hnil ▸ hF0)
      have hmem : w ∈ wsSupport (wsSub F wsOne) := by
        rw [mem_wsSupport, wsSub_apply, wsOne_apply, ite_eq_right hw_ne, sub_zero]
        exact hw
      rw [heq] at hmem
      have hw1 := wsSupport_wsMul_subset (wsMul P (wsSub (wsAlpha A) wsOne)) Q hmem
      rcases hw1 with ⟨u, hu, q, hq, rfl⟩
      have hu1 := wsSupport_wsMul_subset P (wsSub (wsAlpha A) wsOne) hu
      rcases hu1 with ⟨p, hp, v, hv, rfl⟩
      exact ⟨p, hp, v ++ q, ⟨v, hv, q, hq, rfl⟩, by simp [List.append_assoc]⟩
    exact isThin_mono hsub (isThin_langMul hPt (isThin_langMul hA1_thin hQt))
  exact ⟨hF_eq_char, hX_max, hX_thin⟩

omit [Fintype A] [Nonempty A] in
/-- If `F = wsChar X` is an integral rational series (`IsRationalSeries F`), then `X` is regular. -/
theorem isRegular_of_isRationalSeries_wsChar
    {X : Set (List A)} (hrat : IsRationalSeries (wsChar X : WordSeries A ℤ)) :
    Language.IsRegular X := by
  classical
  open Matrix in
  rcases hrat with ⟨n, init, step, final, hrep⟩
  let v : List A → (Fin n → ℤ) := fun u => evalMatrices step u *ᵥ final
  have hv_mem_rep : ∀ w u : List A,
      (wsChar X : WordSeries A ℤ) (w ++ u) = init ⬝ᵥ (evalMatrices step w *ᵥ v u) := by
    intro w u
    rw [hrep (w ++ u), evalRep, evalMatrices_append, Matrix.mulVec_mulVec]
  let S : Submodule ℤ (Fin n → ℤ) := Submodule.span ℤ (Set.range v)
  have hS_fg : S.FG := Submodule.FG.of_le (T := ⊤) Module.Finite.fg_top le_top
  obtain ⟨m, gen, hgen_span⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hS_fg
  have hgen_mem : ∀ j : Fin m, gen j ∈ S := by
    intro j
    rw [← hgen_span]
    exact Submodule.subset_span ⟨j, rfl⟩
  have hgen_lincomb : ∀ j : Fin m, ∃ u : Finset (List A), ∃ c : List A → ℤ,
      ∑ y ∈ u, c y • v y = gen j := by
    intro j
    have hj : gen j ∈ Submodule.span ℤ (Set.range v) := hgen_mem j
    have hm := (Submodule.mem_span_image_iff_exists_fun (R := ℤ) (s := (Set.univ : Set (List A)))
      (v := v) (x := gen j)).mp (by simpa using hj)
    rcases hm with ⟨t, _, c, hc⟩
    refine ⟨t, fun y => if hy : y ∈ t then c ⟨y, hy⟩ else 0, ?_⟩
    rw [← hc, ← Finset.sum_coe_sort (s := t)]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp [y.2]
  let pickU : Fin m → Finset (List A) := fun j => Classical.choose (hgen_lincomb j)
  let pickC : Fin m → (List A → ℤ) := fun j => Classical.choose (Classical.choose_spec (hgen_lincomb j))
  have hpick_spec : ∀ j : Fin m, ∑ y ∈ pickU j, pickC j y • v y = gen j :=
    fun j => Classical.choose_spec (Classical.choose_spec (hgen_lincomb j))
  let U : Finset (List A) := Finset.univ.biUnion pickU
  let φ : List A → (U → Bool) := fun w y => decide (w ++ y.1 ∈ X)
  let L : Language A := X
  have hquot_eq : ∀ w₁ w₂ : List A, φ w₁ = φ w₂ →
      L.leftQuotient w₁ = L.leftQuotient w₂ := by
    intro w₁ w₂ hφ
    have hval_U : ∀ y ∈ U, (wsChar X : WordSeries A ℤ) (w₁ ++ y) =
        (wsChar X : WordSeries A ℤ) (w₂ ++ y) := by
      intro y hy
      have hdec := congrArg (fun f : U → Bool => f ⟨y, hy⟩) hφ
      simp only [φ, decide_eq_decide] at hdec
      by_cases h1 : w₁ ++ y ∈ X
      · have h2 : w₂ ++ y ∈ X := hdec.mp h1
        rw [wsChar_mem h1, wsChar_mem h2]
      · have h2 : w₂ ++ y ∉ X := fun h2 => h1 (hdec.mpr h2)
        rw [wsChar_not_mem h1, wsChar_not_mem h2]
    have hgen_eq : ∀ j : Fin m,
        init ⬝ᵥ (evalMatrices step w₁ *ᵥ gen j) = init ⬝ᵥ (evalMatrices step w₂ *ᵥ gen j) := by
      intro j
      have hsum_step : ∀ w : List A,
          init ⬝ᵥ (evalMatrices step w *ᵥ gen j) =
            ∑ y ∈ pickU j, pickC j y * (wsChar X : WordSeries A ℤ) (w ++ y) := by
        intro w
        rw [← hpick_spec j]
        have hmul_sum : evalMatrices step w *ᵥ (∑ y ∈ pickU j, pickC j y • v y) =
            ∑ y ∈ pickU j, pickC j y • (evalMatrices step w *ᵥ v y) := by
          simp only [Matrix.mulVec_sum, Matrix.mulVec_smul]
        rw [hmul_sum, dotProduct_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [dotProduct_smul, smul_eq_mul, ← hv_mem_rep w y]
      rw [hsum_step w₁, hsum_step w₂]
      refine Finset.sum_congr rfl fun y hy => ?_
      rw [hval_U y (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hy⟩)]
    have hall_eq : ∀ u : List A,
        (wsChar X : WordSeries A ℤ) (w₁ ++ u) = (wsChar X : WordSeries A ℤ) (w₂ ++ u) := by
      intro u
      have hu_span : v u ∈ Submodule.span ℤ (Set.range gen) := by
        rw [hgen_span]
        exact Submodule.subset_span ⟨u, rfl⟩
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (R := ℤ)).mp hu_span
      have hdot : ∀ w : List A,
          (wsChar X : WordSeries A ℤ) (w ++ u) =
            ∑ j : Fin m, c j * (init ⬝ᵥ (evalMatrices step w *ᵥ gen j)) := by
        intro w
        rw [hv_mem_rep w u, ← hc]
        have hmul_sum : evalMatrices step w *ᵥ (∑ j : Fin m, c j • gen j) =
            ∑ j : Fin m, c j • (evalMatrices step w *ᵥ gen j) := by
          simp only [Matrix.mulVec_sum, Matrix.mulVec_smul]
        rw [hmul_sum, dotProduct_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [dotProduct_smul, smul_eq_mul]
      rw [hdot w₁, hdot w₂]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hgen_eq j]
    ext u
    simp only [Language.mem_leftQuotient]
    have hu := hall_eq u
    by_cases h1 : w₁ ++ u ∈ X
    · rw [wsChar_mem h1] at hu
      have h2 : w₂ ++ u ∈ X := by
        by_contra h2
        rw [wsChar_not_mem h2] at hu
        omega
      exact ⟨fun _ => h2, fun _ => h1⟩
    · rw [wsChar_not_mem h1] at hu
      have h2 : w₂ ++ u ∉ X := by
        by_contra h2
        rw [wsChar_mem h2] at hu
        omega
      exact ⟨fun h => absurd h h1, fun h => absurd h h2⟩
  refine Language.isRegular_iff_finite_range_leftQuotient.mpr ?_
  have hinj : Function.Injective (fun s : Set.range L.leftQuotient =>
      φ (Classical.choose s.2)) := by
    rintro ⟨L₁, w₁, hw₁⟩ ⟨L₂, w₂, hw₂⟩ hφ
    have h1 := Classical.choose_spec (⟨w₁, hw₁⟩ : ∃ w, L.leftQuotient w = L₁)
    have h2 := Classical.choose_spec (⟨w₂, hw₂⟩ : ∃ w, L.leftQuotient w = L₂)
    exact Subtype.ext (h1.symm.trans ((hquot_eq _ _ hφ).trans h2))
  have : Finite (Set.range L.leftQuotient) := Finite.of_injective _ hinj
  exact Set.toFinite _

end ConverseHelpers

section Proposition4

/-- **Proposition 4 (Section 3.2)**:
Let `F : WordSeries A ℤ` be a nonnegative integral series with `F [] = 0`.
1. If `F - 1 = P * (A - 1) * Q` for bounded integral series `P, Q` of thin support, then
   `F` is the characteristic series of a thin maximal code (`wsSupport F`).
2. If additionally both `P` and `Q` are integral rational series, then `wsSupport F` is regular. -/
theorem proposition_4_converse
    {A : Type*} [Fintype A] [Nonempty A]
    {F P Q : WordSeries A ℤ}
    (hFnn : ∀ w : List A, 0 ≤ F w)
    (hF0 : F [] = 0)
    (hPb : IsBoundedInt P) (hQb : IsBoundedInt Q)
    (hPt : IsThin (wsSupport P)) (hQt : IsThin (wsSupport Q))
    (heq : wsSub F wsOne = wsMul (wsMul P (wsSub (wsAlpha A) wsOne)) Q) :
    (F = wsChar (wsSupport F) ∧ IsMaximalCode (wsSupport F) ∧ IsThin (wsSupport F)) ∧
      ((IsRationalSeries P ∧ IsRationalSeries Q) → Language.IsRegular (wsSupport F)) := by
  have hmain := converse_code_and_thin hFnn hF0 hPb hQb hPt hQt heq
  refine ⟨hmain, ?_⟩
  rintro ⟨hPrat, hQrat⟩
  have hFrat : IsRationalSeries F := by
    have hF_eq : F = wsAdd wsOne (wsMul (wsMul P (wsSub (wsAlpha A) wsOne)) Q) := by
      funext w
      have hw := congrFun heq w
      simp only [wsSub_apply] at hw
      simp only [wsAdd_apply]
      omega
    rw [hF_eq]
    exact isRationalSeries_add isRationalSeries_wsOne
      (isRationalSeries_wsMul (isRationalSeries_wsMul hPrat
        (isRationalSeries_sub (isRationalSeries_wsAlpha (A := A)) isRationalSeries_wsOne)) hQrat)
  rw [hmain.1] at hFrat
  exact isRegular_of_isRationalSeries_wsChar hFrat

end Proposition4

end BoundedCodeFactors
