module

public import SierpinskiFormal
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.List
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Data.Matrix.Mul
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-!
# Solution for *Analytic laws for recognizable prefix frequencies*

Defines the exact mathematical vocabulary of `Challenge.lean` and proves all 11
headline theorems listed in `comparator.json` from the ported `SierpinskiFormal`
library, with zero `sorry` and only the standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).
-/

noncomputable section

open Filter MeasureTheory Set Topology
open scoped BigOperators Classical

namespace AnalyticPrefixFrequencyLawsPalomar

/-! ### 1. Recognizable scalar word functions and Boolean observations -/

/-- Chronological matrix product `M_{a₁} ⋯ M_{aₙ}` over a commutative ring. -/
def commRingMatrixWord {R A ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (M : A → Matrix ι ι R) (w : List A) : Matrix ι ι R :=
  (w.map M).prod

/-- Scalar matrix-word coefficient `λ M_{a₁} ⋯ M_{aₙ} γ` over a commutative ring. -/
def commRingMatrixCoefficient {R A ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (M : A → Matrix ι ι R) (left seed : ι → R) (w : List A) : R :=
  ∑ i, left i * (commRingMatrixWord M w).mulVec seed i

/-- A finite linear representation of a scalar word function `f : A* → R`. -/
structure ScalarWordRepresentation
    (R : Type*) [CommRing R] (A : Type*) (f : List A → R) where
  carrier : Type
  [fintype : Fintype carrier]
  [decidableEq : DecidableEq carrier]
  transition : A → Matrix carrier carrier R
  left : carrier → R
  seed : carrier → R
  coefficient : ∀ w, commRingMatrixCoefficient transition left seed w = f w

/-- Nonzero indicator bit `1_{z ≠ 0} ∈ Bool`. -/
def nonzeroBool {R : Type*} [Zero R] (z : R) : Bool :=
  if z = 0 then false else true

/-- Boolean combination `β(1_{f_j(w) ≠ 0} : j ∈ J)` of nonzero tests. -/
def scalarWordBooleanPredicate {R A J : Type*} [Zero R]
    (op : (J → Bool) → Bool) (f : J → List A → R) (w : List A) : Bool :=
  op (fun j ↦ nonzeroBool (f j w))

/-- Real `{0, 1}` indicator of a Boolean value. -/
def boolIndicator (b : Bool) : ℝ :=
  if b then 1 else 0

/-- Cesàro mean `(1 / N) ∑_{n = 0}^{N - 1} f(n)`. -/
def realCesaroMean (f : ℕ → ℝ) (N : ℕ) : ℝ :=
  (∑ n ∈ Finset.range N, f n) / (N : ℝ)

/-! ### 2. Finite-state labelled sources and IID selector realization -/

/-- A finite-state labelled source with finite nonempty outgoing edges at every state. -/
structure FiniteStateSource (Q A : Type*) [Fintype Q] where
  Edge : Q → Type*
  edgeFintype : ∀ q, Fintype (Edge q)
  edgeNonempty : ∀ q, Nonempty (Edge q)
  target : (q : Q) → Edge q → Q
  label : (q : Q) → Edge q → A

namespace FiniteStateSource

variable {Q A : Type*} [Fintype Q]

instance (S : FiniteStateSource Q A) (q : Q) : Fintype (S.Edge q) :=
  S.edgeFintype q

instance (S : FiniteStateSource Q A) (q : Q) : Nonempty (S.Edge q) :=
  S.edgeNonempty q

/-- Selector alphabet `Σ = ∏_{q ∈ Q} E(q)`. -/
abbrev Selector (S : FiniteStateSource Q A) := (q : Q) → S.Edge q

/-- Canonical `Fintype` instance on `S.Selector`. -/
instance selectorFintype (S : FiniteStateSource Q A) : Fintype S.Selector :=
  @Pi.instFintype Q S.Edge (Classical.decEq Q) _ S.edgeFintype

/-- Discrete measurable structure on the finite selector alphabet `S.Selector`. -/
@[instance_reducible] def selectorMeasurableSpace (S : FiniteStateSource Q A) :
    MeasurableSpace S.Selector := ⊤

attribute [local instance] selectorMeasurableSpace

/-- Output word emitted by following a finite list of selectors from initial state `q`. -/
def outputWord (S : FiniteStateSource Q A) : Q → List S.Selector → List A
  | _, [] => []
  | q, σ :: w => S.label q (σ q) :: S.outputWord (S.target q (σ q)) w

/-- Emitted chronological prefix of length `n` along a selector path `ω : ℕ → S.Selector`. -/
def pathPrefix (S : FiniteStateSource Q A) (q : Q) (n : ℕ) (ω : ℕ → S.Selector) : List A :=
  S.outputWord q (List.ofFn fun i : Fin n ↦ ω i.val)

/-- Chronological prefix frequency `C_N = (1 / N) ∑_{n = 0}^{N - 1} F(X_1 ⋯ X_n)` in Eq. (1). -/
def pathFrequency (S : FiniteStateSource Q A) (q : Q) (event : List A → Bool)
    (N : ℕ) (ω : ℕ → S.Selector) : ℝ :=
  realCesaroMean (fun n ↦ boolIndicator (event (S.pathPrefix q n ω))) N

/-- Row-normalized outgoing transition probabilities `π_p(e | q) = p(q, e) / ∑_{e'} p(q, e')`. -/
def normalizedSourceWeights (S : FiniteStateSource Q A)
    (p : (q : Q) → S.Edge q → ℝ) (q : Q) (e : S.Edge q) : ℝ :=
  p q e / ∑ e' : S.Edge q, p q e'

/-- Selector product probability `a_p(σ) = ∏_{q ∈ Q} π_p(σ(q) | q)`. -/
def sourceSelectorWeight (S : FiniteStateSource Q A)
    (p : (q : Q) → S.Edge q → ℝ) (σ : S.Selector) : ℝ :=
  ∏ q : Q, S.normalizedSourceWeights p q (σ q)

/-- Canonical IID product probability measure on one-sided selector paths `ℕ → S.Selector`. -/
def selectorMeasure (S : FiniteStateSource Q A)
    (p : (q : Q) → S.Edge q → ℝ) : Measure (ℕ → S.Selector) :=
  Measure.infinitePi (fun _ : ℕ ↦
    ∑ σ : S.Selector, ENNReal.ofReal (S.sourceSelectorWeight p σ) • Measure.dirac σ)

/-- Edge-recursive expectation of a finite-word test function `F : A* → ℝ` from state `q`. -/
def sourceExpectation (S : FiniteStateSource Q A)
    (p : (q : Q) → S.Edge q → ℝ) (F : List A → ℝ) : Q → ℕ → ℝ
  | _, 0 => F []
  | q, n + 1 =>
      ∑ e : S.Edge q,
        p q e * S.sourceExpectation p (fun w ↦ F (S.label q e :: w)) (S.target q e) n

end FiniteStateSource

/-! ### 3. Aligned block markers, initial gaps, branches, moments and transforms -/

/-- Product weight `p(w) = ∏_{a ∈ w} p(a)` of a finite word `w`. -/
def wordWeight {C R : Type*} [Monoid R] (p : C → R) (w : List C) : R :=
  (w.map p).prod

/-- Product weight `P_p(b) = ∏_{r = 1}^{ℓ} p(b_r)` of an aligned length-`ℓ` block. -/
def blockWeight {C R : Type*} [Monoid R] (p : C → R) (ell : ℕ) (b : Fin ell → C) : R :=
  wordWeight p (List.ofFn b)

/-- Marker-free gap words `𝒢 = (ℬ \ {e})*`. -/
def GapWords {C : Type*} (e : C) : Type _ :=
  { w : List C // e ∉ w }

/-- Aligned block `e = h ∈ Σ^ℓ` determined by a word `h`. -/
def endoMarkerBlock {C : Type*} (h : List C) : Fin h.length → C :=
  h.get

/-- Aligned length-`ℓ` block sequence `B_n(i) = ω(n ℓ + i)`. -/
def iidBlockPath {C : Type*} (ell : ℕ) (ω : ℕ → C) : ℕ → (Fin ell → C) :=
  fun n i ↦ ω (n * ell + i.val)

/-- First hitting time of marker `e` (defaulting to `0` on the null event of no hit). -/
def firstMarkerTime {C : Type*} (e : C) (ω : ℕ → C) : ℕ :=
  if h : ∃ n, ω n = e then Nat.find h else 0

theorem firstMarkerTime_min {C : Type*} (e : C) (ω : ℕ → C) {k : ℕ}
    (hk : k < firstMarkerTime e ω) : ω k ≠ e := by
  by_cases h : ∃ n, ω n = e
  · exact Nat.find_min h (by simpa only [firstMarkerTime, h, ↓reduceDIte] using hk)
  · simp [firstMarkerTime, h] at hk

/-- Initial marker-free block word `U ∈ 𝒢` preceding the first occurrence of `e`. -/
def initialMarkerGap {C : Type*} (e : C) (ω : ℕ → C) : GapWords e :=
  ⟨List.ofFn (fun i : Fin (firstMarkerTime e ω) ↦ ω i.val),
    List.mem_ofFn.not.mpr (not_exists.mpr fun i hi ↦ firstMarkerTime_min e ω i.isLt hi)⟩

/-- Parameter-independent rational branch coefficients `m_{s, ξ, u, v}`. -/
abbrev BlockBranchCoefficients {C : Type*} (h : List C) :=
  (s : Fin h.length) → (Fin (s : ℕ) → C) →
    List (Fin h.length → C) → List (Fin h.length → C) → ℚ

namespace FiniteStateSource

variable {Q A : Type*} [Fintype Q]
attribute [local instance] selectorMeasurableSpace

/-- Positive atomic weight `w_u(p) = q_p P_p(u)` of initial gap `u ∈ 𝒢` in Eq. (4). -/
def sourceInitialGapWeight (S : FiniteStateSource Q A) (h : List S.Selector)
    (p : (q : Q) → S.Edge q → ℝ) (u : GapWords (endoMarkerBlock h)) : ℝ :=
  blockWeight (S.sourceSelectorWeight p) h.length (endoMarkerBlock h) *
    wordWeight (blockWeight (S.sourceSelectorWeight p) h.length) u.1

/-- Explicit real branch value `D_u(p)` in Theorem 3.1, Eq. (6). -/
def sourceBlockBranch (S : FiniteStateSource Q A) (h : List S.Selector)
    (m : BlockBranchCoefficients h)
    (p : (q : Q) → S.Edge q → ℝ) (u : GapWords (endoMarkerBlock h)) : ℝ :=
  (∑ s : Fin h.length, ∑ ξ : Fin (s : ℕ) → S.Selector,
    wordWeight (S.sourceSelectorWeight p) (List.ofFn ξ) *
      (blockWeight (S.sourceSelectorWeight p) h.length (endoMarkerBlock h) *
        ∑' v : GapWords (endoMarkerBlock h),
          wordWeight (blockWeight (S.sourceSelectorWeight p) h.length) v.1 *
            (m s ξ u.1 v.1 : ℝ))) / (h.length : ℝ)

/-- Real mixed moment `M_k(p) = ∑_{u ∈ 𝒢} q_p P_p(u) ∏_j D_{u, j}(p)^{k_j}` in Eq. (12). -/
def sourceBlockMixedMoment {J : Type*} [Fintype J]
    (S : FiniteStateSource Q A) (h : List S.Selector)
    (m : J → BlockBranchCoefficients h) (k : J → ℕ)
    (p : (q : Q) → S.Edge q → ℝ) : ℝ :=
  ∑' u : GapWords (endoMarkerBlock h),
    S.sourceInitialGapWeight h p u *
      ∏ j : J, (S.sourceBlockBranch h (m j) p u) ^ k j

/-- Real-to-complex embedding of raw positive source edge weights. -/
def complexifySourceWeights (S : FiniteStateSource Q A)
    (p : (q : Q) → S.Edge q → ℝ) : (q : Q) → S.Edge q → ℂ :=
  fun q e ↦ (p q e : ℂ)

/-- Complexified row-normalized selector weights `a_z(σ) = ∏_q z(q, σ(q)) / ∑_{e'} z(q, e')`. -/
def complexSourceSelectorWeight (S : FiniteStateSource Q A)
    (z : (q : Q) → S.Edge q → ℂ) (σ : S.Selector) : ℂ :=
  ∏ q : Q, z q (σ q) / ∑ e' : S.Edge q, z q e'

/-- Complexified branch value `D_u^ℂ(z)` extending Eq. (6) to complex weights. -/
def complexSourceBlockBranch (S : FiniteStateSource Q A) (h : List S.Selector)
    (m : BlockBranchCoefficients h)
    (z : (q : Q) → S.Edge q → ℂ) (u : GapWords (endoMarkerBlock h)) : ℂ :=
  (∑ s : Fin h.length, ∑ ξ : Fin (s : ℕ) → S.Selector,
    wordWeight (S.complexSourceSelectorWeight z) (List.ofFn ξ) *
      (blockWeight (S.complexSourceSelectorWeight z) h.length (endoMarkerBlock h) *
        ∑' v : GapWords (endoMarkerBlock h),
          wordWeight (blockWeight (S.complexSourceSelectorWeight z) h.length) v.1 *
            (m s ξ u.1 v.1 : ℂ))) / (h.length : ℂ)

/-- Joint complex exponential transform `H(z, t) = ∑_{u ∈ 𝒢} q_z P_z(u) exp(∑_j t_j D_{u, j}^ℂ(z))`
in Theorem 3.1, Eq. (5). -/
def sourceComplexExpTransform {J : Type*} [Fintype J]
    (S : FiniteStateSource Q A) (h : List S.Selector)
    (m : J → BlockBranchCoefficients h)
    (z : (q : Q) → S.Edge q → ℂ) (t : J → ℂ) : ℂ :=
  ∑' u : GapWords (endoMarkerBlock h),
    (blockWeight (S.complexSourceSelectorWeight z) h.length (endoMarkerBlock h) *
      wordWeight (blockWeight (S.complexSourceSelectorWeight z) h.length) u.1) *
      Complex.exp (∑ j : J, t j * S.complexSourceBlockBranch h (m j) z u)

/-- Full pathwise and distributional atomic block-boundary law for a source observation. -/
structure SourceBlockAtomicLaw (S : FiniteStateSource Q A)
    (p : (q : Q) → S.Edge q → ℝ) (ell : ℕ) (e : Fin ell → S.Selector)
    (q : Q) (event : List A → Bool) (D : GapWords e → ℝ) : Prop where
  branch_mem_Icc : ∀ u, D u ∈ Icc (0 : ℝ) 1
  pathwise : ∀ᵐ ω ∂S.selectorMeasure p, Tendsto
    (fun N ↦ S.pathFrequency q event N ω)
    atTop (𝓝 (D (initialMarkerGap e (iidBlockPath ell ω))))
  in_L1 : Tendsto (fun N ↦ ∫ ω, ‖S.pathFrequency q event N ω -
    D (initialMarkerGap e (iidBlockPath ell ω))‖ ∂S.selectorMeasure p) atTop (𝓝 0)
  law : (S.selectorMeasure p).map (fun ω ↦ D (initialMarkerGap e (iidBlockPath ell ω))) =
    Measure.sum (fun u : GapWords e ↦
      ENNReal.ofReal (blockWeight (S.sourceSelectorWeight p) ell e *
        wordWeight (blockWeight (S.sourceSelectorWeight p) ell) u.1) • Measure.dirac (D u))

end FiniteStateSource

/-! ### 4. Bridge to `SierpinskiFormal` -/

section Bridge

open IndependentZeroBlocks

attribute [local instance] FiniteStateSource.selectorMeasurableSpace

private local instance bridgeSelectorTop {Q A : Type*} [Fintype Q] (S : FiniteStateSource Q A) :
    TopologicalSpace S.Selector := ⊥

private local instance bridgeSelectorDisc {Q A : Type*} [Fintype Q] (S : FiniteStateSource Q A) :
    DiscreteTopology S.Selector := ⟨rfl⟩

private local instance bridgeSelectorBorel {Q A : Type*} [Fintype Q] (S : FiniteStateSource Q A) :
    BorelSpace S.Selector :=
  ⟨by unfold FiniteStateSource.selectorMeasurableSpace; exact borel_eq_top_of_discrete.symm⟩

private abbrev toLibSource {Q A : Type*} [Fintype Q] (S : FiniteStateSource Q A) :
    IndependentZeroBlocks.FiniteStateSource Q A where
  Edge := S.Edge
  edgeFintype := S.edgeFintype
  edgeNonempty := S.edgeNonempty
  target := S.target
  label := S.label

private theorem sourceInitialGapWeight_eq {Q A : Type*} [Fintype Q]
    (S : FiniteStateSource Q A) (h : List S.Selector) (p : (q : Q) → S.Edge q → ℝ) :
    S.sourceInitialGapWeight h p = (toLibSource S).sourceInitialGapWeight h p := rfl

private def toLibRep {R A : Type*} [CommRing R] {f : List A → R}
    (D : ScalarWordRepresentation R A f) :
    IndependentZeroBlocks.ScalarWordRepresentation R A f where
  carrier := D.carrier
  fintype := D.fintype
  decidableEq := D.decidableEq
  transition := D.transition
  left := D.left
  seed := D.seed
  coefficient := D.coefficient

private theorem nonzeroBool_eq {R : Type*} [Zero R] (z : R) :
    nonzeroBool z = IndependentZeroBlocks.nonzeroBool z := by
  unfold nonzeroBool IndependentZeroBlocks.nonzeroBool
  by_cases h : z = 0 <;> simp [h]

private theorem scalarWordBooleanPredicate_eq {R A J : Type*} [Zero R]
    (op : (J → Bool) → Bool) (f : J → List A → R) (w : List A) :
    scalarWordBooleanPredicate op f w =
      IndependentZeroBlocks.scalarWordBooleanPredicate op f w := by
  simp only [scalarWordBooleanPredicate, IndependentZeroBlocks.scalarWordBooleanPredicate,
    nonzeroBool_eq]

private theorem outputWord_eq {Q A : Type*} [Fintype Q]
    (S : FiniteStateSource Q A) (q : Q) (w : List S.Selector) :
    S.outputWord q w = (toLibSource S).transducer.outputWord q w := by
  induction w generalizing q with
  | nil => rfl
  | cons σ w ih =>
    simp only [FiniteStateSource.outputWord, FiniteStateTransducer.outputWord_cons,
      IndependentZeroBlocks.FiniteStateSource.transducer_emit,
      IndependentZeroBlocks.FiniteStateSource.transducer_next]
    exact congrArg (S.label q (σ q) :: ·) (ih (S.target q (σ q)))

private theorem pathPrefix_eq {Q A : Type*} [Fintype Q]
    (S : FiniteStateSource Q A) (q : Q) (n : ℕ) (ω : ℕ → S.Selector) :
    S.pathPrefix q n ω = (toLibSource S).pathPrefix q n ω := by
  rw [FiniteStateSource.pathPrefix, IndependentZeroBlocks.FiniteStateSource.pathPrefix,
    outputWord_eq, FiniteProbabilityWeights.stationaryPrefix_digit_eq_ofFn]

private theorem pathFrequency_eq {Q A : Type*} [Fintype Q]
    (S : FiniteStateSource Q A) (q : Q) (event : List A → Bool)
    (N : ℕ) (ω : ℕ → S.Selector) :
    S.pathFrequency q event N ω = (toLibSource S).pathFrequency q event N ω := by
  simp only [FiniteStateSource.pathFrequency, IndependentZeroBlocks.FiniteStateSource.pathFrequency,
    realCesaroMean, IndependentZeroBlocks.realCesaroMean, boolIndicator,
    IndependentZeroBlocks.boolIndicator, pathPrefix_eq]

private theorem sourceExpectation_eq {Q A : Type*} [Fintype Q]
    (S : FiniteStateSource Q A) (p : (q : Q) → S.Edge q → ℝ)
    (F : List A → ℝ) (q : Q) (n : ℕ) :
    S.sourceExpectation (S.normalizedSourceWeights p) F q n =
      (toLibSource S).sourceExpectation (IndependentZeroBlocks.normalizedSourceWeights p) F q n := by
  induction n generalizing q F with
  | zero => rfl
  | succ n ih =>
    simp only [FiniteStateSource.sourceExpectation,
      IndependentZeroBlocks.FiniteStateSource.sourceExpectation_succ]
    apply Finset.sum_congr rfl
    intro e _
    exact congrArg (_ * ·) (ih _ _)

private theorem selectorMeasure_eq {Q A : Type*} [Fintype Q]
    (S : FiniteStateSource Q A) (p : (q : Q) → S.Edge q → ℝ)
    (hp : ∀ q e, 0 < p q e) :
    S.selectorMeasure p =
      @FiniteProbabilityWeights.iidMeasure S.Selector (toLibSource S).selectorFintype
        ((toLibSource S).normalizedSelectorLaw p hp) (toLibSource S).selectorMeasurableSpace :=
  rfl

private theorem firstMarkerTime_eq {C : Type*} (inst : DecidableEq C) (e : C) (ω : ℕ → C) :
    firstMarkerTime e ω = @IndependentZeroBlocks.firstMarkerTime C inst e ω := by
  unfold firstMarkerTime IndependentZeroBlocks.firstMarkerTime
  by_cases h : ∃ n, ω n = e
  · simp only [h, ↓reduceDIte]
    exact le_antisymm
      (@Nat.find_min' (fun n ↦ ω n = e) (fun _ ↦ Classical.propDecidable _) h _
        (@Nat.find_spec (fun n ↦ ω n = e) (fun n ↦ inst (ω n) e) h))
      (@Nat.find_min' (fun n ↦ ω n = e) (fun n ↦ inst (ω n) e) h _
        (@Nat.find_spec (fun n ↦ ω n = e) (fun _ ↦ Classical.propDecidable _) h))
  · simp [h]

private theorem initialMarkerGap_eq {C : Type*} (inst : DecidableEq C) (e : C) (ω : ℕ → C) :
    initialMarkerGap e ω = @IndependentZeroBlocks.initialMarkerGap C inst e ω := by
  apply Subtype.ext
  change List.ofFn (fun i : Fin (firstMarkerTime e ω) ↦ ω i.val) =
    List.ofFn (fun i : Fin (@IndependentZeroBlocks.firstMarkerTime C inst e ω) ↦ ω i.val)
  rw [firstMarkerTime_eq inst]

private theorem initialMarkerGap_block_eq {Q A : Type*} [Fintype Q]
    (S : FiniteStateSource Q A) (h : List S.Selector) (ω : ℕ → S.Selector) :
    initialMarkerGap (endoMarkerBlock h) (iidBlockPath h.length ω) =
      @IndependentZeroBlocks.initialMarkerGap (Fin h.length → S.Selector)
        (fun a b ↦ @Fintype.decidablePiFintype (Fin h.length) (fun _ ↦ S.Selector)
          (fun _ ↦ (toLibSource S).selectorDecidableEq) (Fin.fintype h.length) a b)
        (IndependentZeroBlocks.endoMarkerBlock h)
        (IndependentZeroBlocks.iidBlockPath h.length ω) :=
  initialMarkerGap_eq _ (endoMarkerBlock h) (iidBlockPath h.length ω)

private theorem sourceBlockBranch_eq_lib {Q A : Type*} [Fintype Q] [DecidableEq Q]
    (S : FiniteStateSource Q A) (h : List S.Selector)
    (m : BlockBranchCoefficients h)
    (hm : ∀ s ξ u v, (m s ξ u v : ℝ) ∈ Icc (0 : ℝ) 1)
    (p : (r : Q) → S.Edge r → ℝ) (hp : ∀ r e, 0 < p r e)
    (u : GapWords (endoMarkerBlock h)) :
    S.sourceBlockBranch h m p u =
      (toLibSource S).sourceBlockBranch h m hm p u := by
  rw [(toLibSource S).sourceBlockBranch_eq h m hm p hp u]
  rfl

private theorem eventually_pos_weights {Q A : Type*} [Fintype Q]
    (S : FiniteStateSource Q A) (p : (r : Q) → S.Edge r → ℝ) (hp : ∀ r e, 0 < p r e) :
    ∀ᶠ z in 𝓝 p, ∀ r e, 0 < z r e := by
  have hopen : IsOpen {z : (r : Q) → S.Edge r → ℝ | ∀ r e, 0 < z r e} := by
    rw [show {z : (r : Q) → S.Edge r → ℝ | ∀ r e, 0 < z r e} =
        ⋂ r : Q, ⋂ e : S.Edge r, {z | 0 < z r e} by ext z; simp]
    apply isOpen_iInter_of_finite
    intro r
    apply isOpen_iInter_of_finite
    intro e
    exact isOpen_lt continuous_const ((continuous_apply e).comp (continuous_apply r))
  exact hopen.mem_nhds hp

private theorem complexSourceBlockBranch_eq_uniform {Q A : Type*} [Fintype Q] [DecidableEq Q]
    (S : FiniteStateSource Q A) (h : List S.Selector)
    (m : BlockBranchCoefficients h)
    (hm : ∀ s ξ u v, (m s ξ u v : ℝ) ∈ Icc (0 : ℝ) 1)
    (z : (r : Q) → S.Edge r → ℂ)
    (hz : Sierpinski.finiteL1Norm
      (fun b : NonMarkerBlock h ↦
        complexBlockWeight ((toLibSource S).complexSourceSelectorWeights z) h b.1) < 1)
    (u : List (NonMarkerBlock h)) :
    S.complexSourceBlockBranch h m z (gapOfSubtypeList h u) =
      uniformBlockBranch h m hm ((toLibSource S).complexSourceSelectorWeights z) u := by
  let w : S.Selector → ℂ := (toLibSource S).complexSourceSelectorWeights z
  have hfin (s : Fin h.length) (ξ : Fin (s : ℕ) → S.Selector) :
      wordWeight (S.complexSourceSelectorWeight z) (List.ofFn ξ) =
        Sierpinski.finWordMonomial w ξ := by
    simp only [wordWeight, List.map_ofFn, List.prod_ofFn, Sierpinski.finWordMonomial, w]
    rfl
  have hblk (b : Fin h.length → S.Selector) :
      blockWeight (S.complexSourceSelectorWeight z) h.length b =
        complexBlockWeight w h b := by
    simp only [blockWeight, wordWeight, List.map_ofFn, List.prod_ofFn, complexBlockWeight,
      Sierpinski.finWordMonomial, w]
    rfl
  have hinner (s : Fin h.length) (ξ : Fin (s : ℕ) → S.Selector) :
      blockWeight (S.complexSourceSelectorWeight z) h.length (endoMarkerBlock h) *
        (∑' v : GapWords (endoMarkerBlock h),
          wordWeight (blockWeight (S.complexSourceSelectorWeight z) h.length) v.1 *
            (m s ξ (gapOfSubtypeList h u).1 v.1 : ℂ)) =
      Sierpinski.uniformWordBranch (blockBranchComplexCoefficient h m s ξ)
        (norm_blockBranchComplexCoefficient h m hm s ξ)
        (complexBlockWeight w h (endoMarkerBlock h))
        (fun b : NonMarkerBlock h ↦ complexBlockWeight w h b.1) u := by
    rw [Sierpinski.uniformWordBranch_apply _ _ _ _ hz, hblk]
    congr 1
    change (∑' v : IndependentZeroBlocks.GapWords (IndependentZeroBlocks.endoMarkerBlock h),
        wordWeight (blockWeight (S.complexSourceSelectorWeight z) h.length) v.1 *
          (m s ξ (gapOfSubtypeList h u).1 v.1 : ℂ)) = _
    rw [← (nonMarkerListEquivGap h).tsum_eq]
    apply tsum_congr
    intro v
    change wordWeight (blockWeight (S.complexSourceSelectorWeight z) h.length)
        (gapOfSubtypeList h v).1 * _ = _
    have hbw : blockWeight (S.complexSourceSelectorWeight z) h.length = complexBlockWeight w h :=
      funext hblk
    rw [hbw, ← complexWordWeight_gapOfSubtypeList]
    rfl
  simp only [uniformBlockBranch, smul_apply, sum_apply, smul_eq_mul,
    FiniteStateSource.complexSourceBlockBranch, div_eq_mul_inv, mul_comm (h.length : ℂ)⁻¹]
  congr 1
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro ξ _
  rw [hfin s ξ, hinner s ξ]
  rfl

private theorem sourceComplexExpTransform_eq_lib {Q A J : Type*}
    [Fintype Q] [DecidableEq Q] [Fintype J]
    (S : FiniteStateSource Q A) (h : List S.Selector)
    (m : J → BlockBranchCoefficients h)
    (hm : ∀ j s ξ u v, (m j s ξ u v : ℝ) ∈ Icc (0 : ℝ) 1)
    (z : (r : Q) → S.Edge r → ℂ) (t : J → ℂ)
    (hz : Sierpinski.finiteL1Norm
      (fun b : NonMarkerBlock h ↦
        complexBlockWeight ((toLibSource S).complexSourceSelectorWeights z) h b.1) < 1) :
    S.sourceComplexExpTransform h m z t =
      (toLibSource S).sourceComplexExpTransform h m hm z t := by
  let w : S.Selector → ℂ := (toLibSource S).complexSourceSelectorWeights z
  have hblk (b : Fin h.length → S.Selector) :
      blockWeight (S.complexSourceSelectorWeight z) h.length b =
        complexBlockWeight w h b := by
    simp only [blockWeight, wordWeight, List.map_ofFn, List.prod_ofFn, complexBlockWeight,
      Sierpinski.finWordMonomial, w]
    rfl
  have hbw : blockWeight (S.complexSourceSelectorWeight z) h.length = complexBlockWeight w h :=
    funext hblk
  rw [FiniteStateSource.sourceComplexExpTransform]
  dsimp only [IndependentZeroBlocks.FiniteStateSource.sourceComplexExpTransform,
    blockComplexExpTransform, blockMixtureFunctional]
  rw [Sierpinski.wordMixtureFunctional_apply, ← tsum_mul_left]
  · change (∑' u : IndependentZeroBlocks.GapWords (IndependentZeroBlocks.endoMarkerBlock h),
        (blockWeight (S.complexSourceSelectorWeight z) h.length (endoMarkerBlock h) *
          wordWeight (blockWeight (S.complexSourceSelectorWeight z) h.length) u.1) *
          Complex.exp (∑ j : J, t j * S.complexSourceBlockBranch h (m j) z u)) = _
    rw [← (nonMarkerListEquivGap h).tsum_eq]
    apply tsum_congr
    intro u
    rw [bounded_eval_exp, sum_apply]
    simp only [smul_apply, smul_eq_mul]
    change (blockWeight (S.complexSourceSelectorWeight z) h.length (endoMarkerBlock h) *
        wordWeight (blockWeight (S.complexSourceSelectorWeight z) h.length)
          (gapOfSubtypeList h u).1) *
      Complex.exp (∑ j, t j * S.complexSourceBlockBranch h (m j) z (gapOfSubtypeList h u)) = _
    rw [hblk, hbw, ← complexWordWeight_gapOfSubtypeList, mul_assoc]
    congr 2
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [complexSourceBlockBranch_eq_uniform S h (m j) (hm j) z hz u]
    convert rfl
  · convert hz

private theorem complexify_small_l1 {Q A : Type*} [Fintype Q] [DecidableEq Q]
    (S : FiniteStateSource Q A) (h : List S.Selector)
    (p : (r : Q) → S.Edge r → ℝ) (hp : ∀ r e, 0 < p r e) :
    Sierpinski.finiteL1Norm
      (fun b : NonMarkerBlock h ↦
        complexBlockWeight
          ((toLibSource S).complexSourceSelectorWeights (S.complexifySourceWeights p)) h b.1) < 1 := by
  change Sierpinski.finiteL1Norm
      (fun b : NonMarkerBlock h ↦
        complexBlockWeight
          ((toLibSource S).complexSourceSelectorWeights ((toLibSource S).complexifySourceWeights p)) h b.1) < 1
  rw [(toLibSource S).complexSourceSelectorWeights_ofReal p]
  convert finiteL1Norm_nonMarkerBlock_ofReal_lt_one
    ((toLibSource S).normalizedSelectorLaw p hp).weight
    ((toLibSource S).normalizedSelectorLaw_pos p hp)
    ((toLibSource S).normalizedSelectorLaw p hp).sum_eq_one h
  rfl

private theorem eventually_small_complex_l1 {Q A : Type*} [Fintype Q] [DecidableEq Q]
    (S : FiniteStateSource Q A) (h : List S.Selector)
    (p : (r : Q) → S.Edge r → ℝ) (hp : ∀ r e, 0 < p r e) :
    ∀ᶠ z in 𝓝 (S.complexifySourceWeights p),
      Sierpinski.finiteL1Norm
        (fun b : NonMarkerBlock h ↦
          complexBlockWeight ((toLibSource S).complexSourceSelectorWeights z) h b.1) < 1 := by
  have hsel_an : AnalyticAt ℂ (toLibSource S).complexSourceSelectorWeights
      (S.complexifySourceWeights p) :=
    (toLibSource S).analyticAt_complexSourceSelectorWeights _
      (fun r ↦ complex_totalWeight_ne_zero (p r) (hp r))
  have hterm (b : NonMarkerBlock h) : ContinuousAt
      (fun z ↦ ‖complexBlockWeight ((toLibSource S).complexSourceSelectorWeights z) h b.1‖)
      (S.complexifySourceWeights p) :=
    ((analyticAt_complexBlockWeight h b.1 _).comp hsel_an).continuousAt.norm
  have hsum_cont (s : Finset (NonMarkerBlock h)) : ContinuousAt
      (fun z ↦ ∑ b ∈ s, ‖complexBlockWeight ((toLibSource S).complexSourceSelectorWeights z) h b.1‖)
      (S.complexifySourceWeights p) := by
    induction s using Finset.induction_on with
    | empty => simpa using continuousAt_const
    | insert b s hb ih =>
      exact ((hterm b).add ih).congr
        (Filter.Eventually.of_forall fun z ↦ by simp [Finset.sum_insert hb])
  exact (hsum_cont Finset.univ).eventually (Iio_mem_nhds (complexify_small_l1 S h p hp))

private theorem sourceBlockMixedMoment_eq_lib {Q A J : Type*}
    [Fintype Q] [DecidableEq Q] [Fintype J]
    (S : FiniteStateSource Q A) (h : List S.Selector)
    (m : J → BlockBranchCoefficients h)
    (hm : ∀ j s ξ u v, (m j s ξ u v : ℝ) ∈ Icc (0 : ℝ) 1)
    (k : J → ℕ) (p : (r : Q) → S.Edge r → ℝ) (hp : ∀ r e, 0 < p r e) :
    S.sourceBlockMixedMoment h m k p =
      (toLibSource S).sourceBlockMixedMoment h m hm k p := by
  let P := (toLibSource S).normalizedSelectorLaw p hp
  have hPpos : ∀ a, 0 < P.weight a := (toLibSource S).normalizedSelectorLaw_pos p hp
  have hsmall : Sierpinski.finiteL1Norm
      (fun b : NonMarkerBlock h ↦ complexBlockWeight (fun a ↦ (P.weight a : ℂ)) h b.1) < 1 := by
    convert finiteL1Norm_nonMarkerBlock_ofReal_lt_one P.weight hPpos P.sum_eq_one h
  have hnorm_eq : normalizedComplexWeights (complexifyWeightVector P.weight) =
      fun a ↦ (P.weight a : ℂ) := by
    rw [normalizedComplexWeights_complexify, normalizedRealWeights_eq_self P.weight P.sum_eq_one]
    rfl
  dsimp only [IndependentZeroBlocks.FiniteStateSource.sourceBlockMixedMoment,
    normalizedBlockMixedMoment, blockComplexMixedMoment, blockMixtureFunctional]
  have hnorm2 : normalizedComplexWeights
      (complexifyWeightVector (sourceSelectorWeights (IndependentZeroBlocks.normalizedSourceWeights p))) =
      fun a ↦ (P.weight a : ℂ) := hnorm_eq
  rw [hnorm2, Sierpinski.wordMixtureFunctional_apply, ← tsum_mul_left]
  · rw [← Complex.ofReal_re (S.sourceBlockMixedMoment h m k p)]
    congr 1
    rw [FiniteStateSource.sourceBlockMixedMoment, Complex.ofReal_tsum]
    change (∑' u : IndependentZeroBlocks.GapWords (IndependentZeroBlocks.endoMarkerBlock h),
      ((S.sourceInitialGapWeight h p u *
        ∏ j, S.sourceBlockBranch h (m j) p u ^ k j : ℝ) : ℂ)) = _
    rw [← (nonMarkerListEquivGap h).tsum_eq]
    apply tsum_congr
    intro u
    rw [prod_apply]
    simp only [pow_apply]
    rw [← complexWordWeight_gapOfSubtypeList]
    have hweight : complexBlockWeight (fun a ↦ (P.weight a : ℂ)) h =
        (fun c ↦ (IndependentZeroBlocks.blockWeight P.weight h.length c : ℂ)) :=
      funext (complexBlockWeight_ofReal P.weight h)
    rw [hweight, complexWordWeight_ofReal]
    simp only [FiniteStateSource.sourceInitialGapWeight, Complex.ofReal_mul, Complex.ofReal_prod,
      Complex.ofReal_pow, mul_assoc]
    congr 2
    apply Finset.prod_congr rfl
    intro j _
    congr 1
    refine (congrArg Complex.ofReal
      (sourceBlockBranch_eq_lib S h (m j) (hm j) p hp (gapOfSubtypeList h u))).trans ?_
    convert (uniformBlockBranch_ofReal h (m j) (hm j) P.weight hPpos P.sum_eq_one u).symm
    exact (toLibSource S).sourceBlockBranch_eq h (m j) (hm j) p hp (gapOfSubtypeList h u)
  · convert hsmall

end Bridge

/-! ### 5. Proofs of all 11 compared theorems -/

attribute [local instance] FiniteStateSource.selectorMeasurableSpace

/-- **Theorem 3.1 (clauses 1–3 and Eq. (6))**: Recognizable polynomial Boolean observations
over an arbitrary commutative ring `R`, driven by an arbitrary-start finite-state source `S`,
admit a common nonempty selector marker `h` (chosen before the Boolean operation `op`, initial
state `q`, and positive edge weights `p`) and parameter-independent rational coefficients
`m_{q, s, ξ, u, v} ∈ [0, 1]` whose explicit series `D_u(p)` are real analytic on `𝒫` and
govern the almost sure, `L¹`, and distributional atomic prefix-frequency limit. -/
theorem exists_commonReset_source_polynomialWord_analytic_atomic_law
    {R A Q I J : Type*} [CommRing R] [Fintype Q] [DecidableEq Q] [Fintype J]
    (S : FiniteStateSource Q A) {f : I → List A → R}
    (D : ∀ i, ScalarWordRepresentation R A (f i)) (P : J → MvPolynomial I R) :
    ∃ h : List S.Selector, h ≠ [] ∧
      ∀ op : (J → Bool) → Bool,
      ∃ (m : Q → BlockBranchCoefficients h),
        (∀ q s ξ u v, (m q s ξ u v : ℝ) ∈ Icc (0 : ℝ) 1) ∧
        ∀ q (p : (r : Q) → S.Edge r → ℝ) (_hp : ∀ r e, 0 < p r e),
          (∀ u : GapWords (endoMarkerBlock h),
            AnalyticAt ℝ (fun z ↦ S.sourceBlockBranch h (m q) z u) p) ∧
          S.SourceBlockAtomicLaw p h.length (endoMarkerBlock h) q
            (fun w ↦ scalarWordBooleanPredicate op
              (fun j w ↦ MvPolynomial.eval (fun i ↦ f i w) (P j)) w)
            (S.sourceBlockBranch h (m q) p) := by
  obtain ⟨h, hh, hall⟩ :=
    (toLibSource S).exists_commonReset_source_polynomialWord_analytic_atomic_law
      (fun i ↦ toLibRep (D i)) P
  refine ⟨h, hh, ?_⟩
  intro op
  obtain ⟨m, hm, hres⟩ := hall op
  refine ⟨m, hm, ?_⟩
  intro q p hp
  obtain ⟨han, hLaw⟩ := hres q p hp
  refine ⟨?_, ?_⟩
  · intro u
    refine (han u).congr ?_
    filter_upwards [eventually_pos_weights S p hp] with z hz
    exact (sourceBlockBranch_eq_lib S h (m q) (hm q) z hz u).symm
  · have hbr : S.sourceBlockBranch h (m q) p =
        (toLibSource S).sourceBlockBranch h (m q) (hm q) p :=
      funext (sourceBlockBranch_eq_lib S h (m q) (hm q) p hp)
    have hpath := (toLibSource S).source_atomicLaw_pathwise p hp h.length
      (IndependentZeroBlocks.endoMarkerBlock h) q
      (fun w ↦ IndependentZeroBlocks.scalarWordBooleanPredicate op
        (fun j w ↦ MvPolynomial.eval (fun i ↦ f i w) (P j)) w)
      ((toLibSource S).sourceBlockBranch h (m q) (hm q) p) hLaw
    refine
      { branch_mem_Icc := fun u ↦ hbr ▸ hLaw.branch_mem_Icc u
        pathwise := by
          rw [selectorMeasure_eq S p hp]
          filter_upwards [hpath.1] with ω hω
          rw [initialMarkerGap_block_eq S h]
          simpa only [pathFrequency_eq, scalarWordBooleanPredicate_eq, hbr] using hω
        in_L1 := by
          rw [selectorMeasure_eq S p hp]
          simp_rw [initialMarkerGap_block_eq S h]
          simpa only [pathFrequency_eq, scalarWordBooleanPredicate_eq, hbr] using hpath.2
        law := by
          rw [selectorMeasure_eq S p hp]
          have hlaw := hLaw.law
          simp_rw [initialMarkerGap_block_eq S h, hbr]
          exact hlaw }

/-- **Theorem 3.1 (clause 1, physical pathwise & `L¹` limit)**: Extracting the actual
emitted-path almost-sure and `L¹` convergence directly from `SourceBlockAtomicLaw`. -/
theorem source_atomicLaw_pathwise
    {A Q : Type*} [Fintype Q] [DecidableEq Q]
    (S : FiniteStateSource Q A) (p : (r : Q) → S.Edge r → ℝ)
    (_hp : ∀ r e, 0 < p r e) (ell : ℕ) (e : Fin ell → S.Selector)
    (q : Q) (event : List A → Bool) (D : GapWords e → ℝ)
    (h : S.SourceBlockAtomicLaw p ell e q event D) :
    (∀ᵐ ω ∂S.selectorMeasure p,
      Tendsto (fun N ↦ S.pathFrequency q event N ω)
        atTop (𝓝 (D (initialMarkerGap e (iidBlockPath ell ω))))) ∧
    Tendsto (fun N ↦ ∫ ω, ‖S.pathFrequency q event N ω -
      D (initialMarkerGap e (iidBlockPath ell ω))‖ ∂S.selectorMeasure p) atTop (𝓝 0) :=
  ⟨h.pathwise, h.in_L1⟩

/-- **Theorem 3.1 (simultaneous full-measure event)**: For each fixed positive source law `p`,
any finite family of observations and starting states sharing the boundary `e` converges
simultaneously on one full-measure selector-path event. -/
theorem source_atomic_family_simultaneous
    {A Q K : Type*} [Fintype Q] [DecidableEq Q] [Fintype K]
    (S : FiniteStateSource Q A) (p : (r : Q) → S.Edge r → ℝ)
    (_hp : ∀ r e, 0 < p r e) (ell : ℕ) (e : Fin ell → S.Selector)
    (q : K → Q) (event : K → List A → Bool) (B : K → GapWords e → ℝ)
    (h : ∀ k, S.SourceBlockAtomicLaw p ell e (q k) (event k) (B k)) :
    ∀ᵐ ω ∂S.selectorMeasure p, ∀ k,
      Tendsto (fun N ↦ S.pathFrequency (q k) (event k) N ω)
        atTop (𝓝 (B k (initialMarkerGap e (iidBlockPath ell ω)))) :=
  ae_all_iff.mpr fun k ↦ (h k).pathwise

/-- **Theorem 3.1 (Eq. (4) weights)**: The initial block-gap weights `w_u(p) = q_p P_p(u)`
give the exact probability of `{U = u}`, are strictly positive, sum to `1`, and are real
analytic on `𝒫`. -/
theorem sourceInitialGapWeight_properties
    {Q A : Type*} [Fintype Q] [DecidableEq Q]
    (S : FiniteStateSource Q A) (h : List S.Selector) (hh : h ≠ [])
    (p : (r : Q) → S.Edge r → ℝ) (hp : ∀ r e, 0 < p r e) :
    (∀ u : GapWords (endoMarkerBlock h),
      S.selectorMeasure p
        {ω | initialMarkerGap (endoMarkerBlock h) (iidBlockPath h.length ω) = u} =
        ENNReal.ofReal (S.sourceInitialGapWeight h p u)) ∧
    (∀ u : GapWords (endoMarkerBlock h), 0 < S.sourceInitialGapWeight h p u) ∧
    HasSum (S.sourceInitialGapWeight h p) 1 ∧
    (∀ u : GapWords (endoMarkerBlock h),
      AnalyticAt ℝ (fun z ↦ S.sourceInitialGapWeight h z u) p) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u
    rw [selectorMeasure_eq S p hp]
    simpa only [initialMarkerGap_block_eq S h, sourceInitialGapWeight_eq] using
      (toLibSource S).sourceInitialGapWeight_probability h hh p hp u
  · intro u
    exact (toLibSource S).sourceInitialGapWeight_pos h p hp u
  · exact (toLibSource S).hasSum_sourceInitialGapWeight h p hp
  · intro u
    exact (toLibSource S).analyticAt_sourceInitialGapWeight h p hp u

/-- **Theorem 3.1 (clause 4, joint vector law)**: For any finite family of branch functions
`D : J → GapWords e → ℝ` on a common nonempty block marker, the joint pushforward law is
the countable atomic vector mixture `∑_{u ∈ 𝒢} q_p P_p(u) δ_{D(·, u)}`. -/
theorem source_joint_initialBlockGap_law
    {Q A J : Type*} [Fintype Q] [DecidableEq Q] [Fintype J]
    (S : FiniteStateSource Q A) (h : List S.Selector) (hh : h ≠ [])
    (p : (r : Q) → S.Edge r → ℝ) (hp : ∀ r e, 0 < p r e)
    (D : J → GapWords (endoMarkerBlock h) → ℝ) :
    (S.selectorMeasure p).map
      (fun ω j ↦ D j (initialMarkerGap (endoMarkerBlock h) (iidBlockPath h.length ω))) =
      Measure.sum (fun u : GapWords (endoMarkerBlock h) ↦
        ENNReal.ofReal (S.sourceInitialGapWeight h p u) • Measure.dirac (fun j ↦ D j u)) := by
  let _ : TopologicalSpace S.Selector := ⊥
  let _ : DiscreteTopology S.Selector := ⟨rfl⟩
  let _ : BorelSpace S.Selector :=
    ⟨by unfold FiniteStateSource.selectorMeasurableSpace; exact borel_eq_top_of_discrete.symm⟩
  rw [selectorMeasure_eq S p hp]
  have hlaw := IndependentZeroBlocks.joint_initialBlockGap_law
    ((toLibSource S).normalizedSelectorLaw p hp) h.length (List.length_pos_iff.mpr hh)
    (IndependentZeroBlocks.endoMarkerBlock h)
    (IndependentZeroBlocks.blockLaw_weight_pos _ ((toLibSource S).normalizedSelectorLaw_pos p hp)
      h.length (IndependentZeroBlocks.endoMarkerBlock h)) D
  simp_rw [initialMarkerGap_block_eq S h]
  exact hlaw

/-- **Theorem 3.1 (clause 4, Eq. (12) analyticity)**: Every finite mixed moment `M_k(p)`
of common-boundary branches is real analytic on `𝒫`. -/
theorem analyticAt_sourceBlockMixedMoment
    {Q A J : Type*} [Fintype Q] [DecidableEq Q] [Fintype J]
    (S : FiniteStateSource Q A) (h : List S.Selector)
    (m : J → BlockBranchCoefficients h)
    (hm : ∀ j s ξ u v, (m j s ξ u v : ℝ) ∈ Icc (0 : ℝ) 1)
    (k : J → ℕ) (p : (r : Q) → S.Edge r → ℝ) (hp : ∀ r e, 0 < p r e) :
    AnalyticAt ℝ (S.sourceBlockMixedMoment h m k) p := by
  refine ((toLibSource S).analyticAt_sourceBlockMixedMoment h m hm k p hp).congr ?_
  filter_upwards [eventually_pos_weights S p hp] with z hz
  exact (sourceBlockMixedMoment_eq_lib S h m hm k z hz).symm

/-- **Theorem 3.1 (clause 4, Eq. (12) integral identity)**: On every positive source weight `p`,
`M_k(p)` equals the actual path-measure mixed moment `𝔼_p[∏_j D_{U, j}(p)^{k_j}]`. -/
theorem sourceBlockMixedMoment_eq_integral
    {Q A J : Type*} [Fintype Q] [DecidableEq Q] [Fintype J]
    (S : FiniteStateSource Q A) (h : List S.Selector) (hh : h ≠ [])
    (m : J → BlockBranchCoefficients h)
    (hm : ∀ j s ξ u v, (m j s ξ u v : ℝ) ∈ Icc (0 : ℝ) 1)
    (k : J → ℕ) (p : (r : Q) → S.Edge r → ℝ) (hp : ∀ r e, 0 < p r e) :
    S.sourceBlockMixedMoment h m k p =
      ∫ ω, ∏ j, S.sourceBlockBranch h (m j) p
        (initialMarkerGap (endoMarkerBlock h) (iidBlockPath h.length ω)) ^ k j
        ∂S.selectorMeasure p := by
  rw [sourceBlockMixedMoment_eq_lib S h m hm k p hp, selectorMeasure_eq S p hp,
    (toLibSource S).sourceBlockMixedMoment_eq_integral h hh m hm k p hp]
  congr 1
  funext ω
  apply Finset.prod_congr rfl
  intro j _
  rw [initialMarkerGap_block_eq S h, sourceBlockBranch_eq_lib S h (m j) (hm j) p hp]

/-- **Theorem 3.1 (clause 5, Eq. (5) joint local holomorphy)**: The joint exponential transform
`H(z, t)` is jointly holomorphic near `(complexify p, t)` for every positive real `p` and
every complex `t ∈ ℂ^J`. -/
theorem analyticAt_sourceComplexExpTransform
    {Q A J : Type*} [Fintype Q] [DecidableEq Q] [Fintype J]
    (S : FiniteStateSource Q A) (h : List S.Selector)
    (m : J → BlockBranchCoefficients h)
    (hm : ∀ j s ξ u v, (m j s ξ u v : ℝ) ∈ Icc (0 : ℝ) 1)
    (p : (r : Q) → S.Edge r → ℝ) (hp : ∀ r e, 0 < p r e) (t : J → ℂ) :
    AnalyticAt ℂ (fun zt : ((r : Q) → S.Edge r → ℂ) × (J → ℂ) ↦
      S.sourceComplexExpTransform h m zt.1 zt.2) (S.complexifySourceWeights p, t) := by
  refine ((toLibSource S).analyticAt_sourceComplexExpTransform h m hm p hp t).congr ?_
  have hsmall : ∀ᶠ zt : ((r : Q) → S.Edge r → ℂ) × (J → ℂ) in 𝓝 (S.complexifySourceWeights p, t),
      Sierpinski.finiteL1Norm
        (fun b : IndependentZeroBlocks.NonMarkerBlock h ↦
          IndependentZeroBlocks.complexBlockWeight
            ((toLibSource S).complexSourceSelectorWeights zt.1) h b.1) < 1 :=
    (continuous_fst.continuousAt (x := (S.complexifySourceWeights p, t))).eventually
      (eventually_small_complex_l1 S h p hp)
  filter_upwards [hsmall] with zt hzt
  exact (sourceComplexExpTransform_eq_lib S h m hm zt.1 zt.2 hzt).symm

/-- **Theorem 3.1 (clause 5, Eq. (5) entireness)**: At every fixed positive real `p`,
the exponential transform `t ↦ H(p, t)` is entire on `ℂ^J`. -/
theorem sourceComplexExpTransform_entire
    {Q A J : Type*} [Fintype Q] [DecidableEq Q] [Fintype J]
    (S : FiniteStateSource Q A) (h : List S.Selector)
    (m : J → BlockBranchCoefficients h)
    (hm : ∀ j s ξ u v, (m j s ξ u v : ℝ) ∈ Icc (0 : ℝ) 1)
    (p : (r : Q) → S.Edge r → ℝ) (hp : ∀ r e, 0 < p r e) :
    ∀ t : J → ℂ, AnalyticAt ℂ (S.sourceComplexExpTransform h m (S.complexifySourceWeights p)) t := by
  intro t
  have hsmall := complexify_small_l1 S h p hp
  refine ((toLibSource S).sourceComplexExpTransform_entire h m hm p hp t).congr ?_
  exact Filter.Eventually.of_forall fun t' ↦
    (sourceComplexExpTransform_eq_lib S h m hm (S.complexifySourceWeights p) t' hsmall).symm

/-- **Theorem 3.1 (clause 5, Eq. (5) integral identity)**: At every positive real `p` and
complex `t ∈ ℂ^J`, `H(p, t)` equals the actual path-measure exponential expectation
`𝔼_p[exp(∑_j t_j D_{U, j}(p))]`. -/
theorem sourceComplexExpTransform_eq_integral
    {Q A J : Type*} [Fintype Q] [DecidableEq Q] [Fintype J]
    (S : FiniteStateSource Q A) (h : List S.Selector) (hh : h ≠ [])
    (m : J → BlockBranchCoefficients h)
    (hm : ∀ j s ξ u v, (m j s ξ u v : ℝ) ∈ Icc (0 : ℝ) 1)
    (p : (r : Q) → S.Edge r → ℝ) (hp : ∀ r e, 0 < p r e) (t : J → ℂ) :
    S.sourceComplexExpTransform h m (S.complexifySourceWeights p) t =
      ∫ ω, Complex.exp (∑ j, t j *
        (S.sourceBlockBranch h (m j) p
          (initialMarkerGap (endoMarkerBlock h) (iidBlockPath h.length ω)) : ℂ))
        ∂S.selectorMeasure p := by
  have hsmall := complexify_small_l1 S h p hp
  rw [sourceComplexExpTransform_eq_lib S h m hm (S.complexifySourceWeights p) t hsmall,
    selectorMeasure_eq S p hp]
  change (toLibSource S).sourceComplexExpTransform h m hm ((toLibSource S).complexifySourceWeights p) t = _
  rw [(toLibSource S).sourceComplexExpTransform_eq_integral h hh m hm p hp t]
  congr 1
  funext ω
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [initialMarkerGap_block_eq S h, sourceBlockBranch_eq_lib S h (m j) (hm j) p hp]

/-- **Section 6.2 (exact selector-to-source coupling)**: For every finite prefix length `n`
and every test function `F : A* → ℝ`, integrating `F` along the selector-driven emitted
prefix agrees with the exact edge-recursive finite-state source expectation under `π_p`. -/
theorem source_selector_coupling_exact
    {Q A : Type*} [Fintype Q]
    (S : FiniteStateSource Q A) (p : (r : Q) → S.Edge r → ℝ)
    (hp : ∀ r e, 0 < p r e) (F : List A → ℝ) (q : Q) (n : ℕ) :
    (∫ ω, F (S.pathPrefix q n ω) ∂S.selectorMeasure p) =
      S.sourceExpectation (S.normalizedSourceWeights p) F q n := by
  rw [selectorMeasure_eq S p hp, sourceExpectation_eq]
  change (∫ ω, F (S.pathPrefix q n ω)
      ∂((toLibSource S).selectorProbabilityWeights
        (IndependentZeroBlocks.normalizedSourceWeights p)
        (fun r e ↦ (IndependentZeroBlocks.normalizedSourceWeights_pos p hp r e).le)
        (IndependentZeroBlocks.sum_normalizedSourceWeights p hp)).iidMeasure) = _
  have hint := (toLibSource S).integral_pathPrefix
    (IndependentZeroBlocks.normalizedSourceWeights p)
    (fun r e ↦ (IndependentZeroBlocks.normalizedSourceWeights_pos p hp r e).le)
    (IndependentZeroBlocks.sum_normalizedSourceWeights p hp) F q n
  simpa only [pathPrefix_eq] using hint

end AnalyticPrefixFrequencyLawsPalomar
