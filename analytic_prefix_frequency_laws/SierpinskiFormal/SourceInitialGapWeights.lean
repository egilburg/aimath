module

public import SierpinskiFormal.SourceFullAtomicLaw

@[expose] public section

set_option autoImplicit false

/-! # Positive analytic atomic weights for the common source boundary -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Filter MeasureTheory Set Topology
open scoped BigOperators
namespace IndependentZeroBlocks

theorem analyticAt_wordWeight_comp {E A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : E → A → ℝ) (x : E) (hp : ∀ a, AnalyticAt ℝ (fun y ↦ p y a) x) (w : List A) :
    AnalyticAt ℝ (fun y ↦ wordWeight (p y) w) x := by
  induction w with
  | nil => simpa only [wordWeight, List.map_nil, List.prod_nil] using
      (analyticAt_const : AnalyticAt ℝ (fun _ : E ↦ (1 : ℝ)) x)
  | cons a w ih =>
    simpa only [wordWeight, List.map_cons, List.prod_cons] using (hp a).fun_mul ih

namespace FiniteStateSource
attribute [local instance] selectorMeasurableSpace selectorTopologicalSpace
variable {Q A : Type*} [Fintype Q] [DecidableEq Q]

def sourceInitialGapWeight (S : FiniteStateSource Q A) (h : List S.Selector)
    (p : (r : Q) → S.Edge r → ℝ) (u : GapWords (endoMarkerBlock h)) : ℝ :=
  blockWeight (sourceSelectorWeights (normalizedSourceWeights p)) h.length (endoMarkerBlock h) *
    wordWeight (blockWeight (sourceSelectorWeights (normalizedSourceWeights p)) h.length) u.1

omit [DecidableEq Q] in
theorem analyticAt_sourceInitialGapWeight (S : FiniteStateSource Q A) (h : List S.Selector)
    (p : (r : Q) → S.Edge r → ℝ) (hp : ∀ r e, 0 < p r e)
    (u : GapWords (endoMarkerBlock h)) :
    AnalyticAt ℝ (fun z ↦ S.sourceInitialGapWeight h z u) p := by
  have hsel := analyticAt_normalizedSourceSelectorWeights p hp
  have ha (a : S.Selector) : AnalyticAt ℝ
      (fun z ↦ sourceSelectorWeights (normalizedSourceWeights z) a) p := by
    exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S.Selector ↦ ℝ) a).analyticAt _).comp
      (f := fun z ↦ sourceSelectorWeights (normalizedSourceWeights z)) (x := p) hsel
  have hb (b : Fin h.length → S.Selector) : AnalyticAt ℝ
      (fun z ↦ blockWeight (sourceSelectorWeights (normalizedSourceWeights z)) h.length b) p :=
    analyticAt_wordWeight_comp _ p ha (List.ofFn b)
  exact (hb (endoMarkerBlock h)).fun_mul (analyticAt_wordWeight_comp _ p hb u.1)

omit [DecidableEq Q] in
theorem hasSum_sourceInitialGapWeight (S : FiniteStateSource Q A) (h : List S.Selector)
    (p : (r : Q) → S.Edge r → ℝ) (hp : ∀ r e, 0 < p r e) :
    HasSum (S.sourceInitialGapWeight h p) 1 :=
  hasSum_markerGapWeight_one ((S.normalizedSelectorLaw p hp).blockLaw h.length).weight
    (endoMarkerBlock h) ((S.normalizedSelectorLaw p hp).blockLaw h.length).nonneg
    ((S.normalizedSelectorLaw p hp).blockLaw h.length).sum_eq_one
    (blockLaw_weight_pos _ (S.normalizedSelectorLaw_pos p hp) h.length _)

omit [DecidableEq Q] in
theorem sourceInitialGapWeight_pos (S : FiniteStateSource Q A) (h : List S.Selector)
    (p : (r : Q) → S.Edge r → ℝ) (hp : ∀ r e, 0 < p r e)
    (u : GapWords (endoMarkerBlock h)) : 0 < S.sourceInitialGapWeight h p u := by
  have hpos := blockLaw_weight_pos (S.normalizedSelectorLaw p hp)
    (S.normalizedSelectorLaw_pos p hp) h.length
  have hw (w : List (Fin h.length → S.Selector)) :
      0 < wordWeight ((S.normalizedSelectorLaw p hp).blockLaw h.length).weight w := by
    induction w with
    | nil => simp [wordWeight]
    | cons a w ih => simpa only [wordWeight, List.map_cons, List.prod_cons] using mul_pos (hpos a) ih
  exact mul_pos (hpos _) (hw u.1)

omit [DecidableEq Q] in
theorem sourceInitialGapWeight_probability (S : FiniteStateSource Q A)
    (h : List S.Selector) (hh : h ≠ [])
    (p : (r : Q) → S.Edge r → ℝ) (hp : ∀ r e, 0 < p r e)
    (u : GapWords (endoMarkerBlock h)) :
    (S.normalizedSelectorLaw p hp).iidMeasure
      {ω | initialMarkerGap (endoMarkerBlock h) (iidBlockPath h.length ω) = u} =
      ENNReal.ofReal (S.sourceInitialGapWeight h p u) := by
  have hmap := measurePreserving_iidBlockPath (S.normalizedSelectorLaw p hp) h.length
    (List.length_pos_iff.mpr hh)
  have hfiber := (measurable_initialMarkerGap (endoMarkerBlock h)) (measurableSet_singleton u)
  change (S.normalizedSelectorLaw p hp).iidMeasure
    (iidBlockPath h.length ⁻¹' (initialMarkerGap (endoMarkerBlock h) ⁻¹' {u})) = _
  rw [← Measure.map_apply hmap.measurable hfiber, hmap.map_eq,
    iidMeasure_initialMarkerGap _ _ (blockLaw_weight_pos _ (S.normalizedSelectorLaw_pos p hp) h.length _)]
  rfl

end FiniteStateSource
end IndependentZeroBlocks
