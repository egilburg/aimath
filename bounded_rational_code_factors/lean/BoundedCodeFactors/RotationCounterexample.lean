import BoundedCodeFactors.WordMorphism
import BoundedCodeFactors.TaggedCode
import BoundedCodeFactors.ForcedBoundary
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Appendix A: A Second Binary Counterexample Tested on Powers of Zero

This module formalizes Appendix A of the combined report (*A second binary code, tested on
powers of zero*):
- **§A.1 (`RotationTests`):** Over `Σ = Unit` (`A3 = TaggedLetter Unit`), define the golden-ratio
  rotation coloring `redUnit (b^k) := decide (Int.fract (k * phi) < 1/2)` where
  `phi = (√5 - 1)/2`, and the 3-word complete binary prefix encoding `hDict3`
  (`.test () ↦ [false]`, `.sep ↦ [true, false]`, `.tag ↦ [true, true]`).
  `rotationBinaryCode` is proved to be an infinite, nonregular, thin maximal binary code
  (via `WeightedMass` and `WordMorphism`), and `rotationTruncBinaryCode N` is a regular
  maximal binary code for every `N`. `ForcedBoundary` yields the unary clique bounds and
  convolution identity `∑_{i+j=n} v_i u_j = 1` on powers of `false`.
- **§A.2 (`CoveringShortArcs`):** Fibonacci Diophantine approximation bounds
  (`phi^2 = 1 - phi`, `F_j * phi - F_{j-1} = (-1)^(j-1) * phi^j`, `F_j * phi^j < 1/2` for
  `j ≥ 3`) and the arc cover lemma: any interval of length `≤ w` (`2^{-m} ≤ w ≤ 1/4`)
  within dyadic band `[2^m, 2^{m+1})` (`m ≥ 5`) is covered by `≤ 12 * √(w * 2^m)` red
  (or blue, via reflected angles) cliques.
- **§A.3 (`DyadicBandBound`):** Uniform discrete-grid average (zero `MeasureTheory`) showing
  that for any finite list of bands `m ∈ [5, M]`, `∑ α_m^2 ≤ 3072 * (4 D_Q)^2` and
  `∑ β_m^2 ≤ 3072 * (4 D_P)^2`.
- **§A.4 (`ContradictionAndTruncation`):** Convolution lower bound `V(N) * U(N) ≥ N`,
  dyadic `ℓ²` Cauchy–Schwarz contradiction (`rotationBinaryCode_no_bounded_thin_factors`,
  `rotationBinaryCode_no_rat_factors`, `rotation_counterexample_math`), and the
  `Ω(log N)` truncation tradeoff (`rotation_truncation_log_tradeoff`).
-/

set_option autoImplicit false

namespace BoundedCodeFactors

open BoundedCodeFactors.WordBasis
open BoundedCodeFactors.WordMorphism
open Computability
open scoped ENNReal

section RotationTests

/-- Three-letter tagged source alphabet `A3 = TaggedLetter Unit`. -/
abbrev A3 : Type := TaggedLetter Unit

/-- Golden ratio conjugate `φ = (√5 - 1) / 2`. -/
noncomputable def phi : ℝ := (Real.sqrt 5 - 1) / 2

/-- Rotation angle `{k * φ} ∈ [0, 1)`. -/
noncomputable def rotAngle (k : ℕ) : ℝ := Int.fract ((k : ℝ) * phi)

/-- Reflected rotation angle `{-k * φ} ∈ [0, 1)`. -/
noncomputable def reflAngle (k : ℕ) : ℝ := Int.fract (-(k : ℝ) * phi)

/-- Red coloring of unary words `b^k`: red iff `{k * φ} < 1/2`. -/
noncomputable def redUnit (w : List Unit) : Bool :=
  by classical exact decide (rotAngle w.length < 1 / 2)

/-- Difference color predicate on `ℕ`: `isRedDiff d = redUnit (b^d)`. -/
noncomputable def isRedDiff (d : ℕ) : Bool :=
  redUnit (List.replicate d ())

/-- 0-based index of nonempty unary words `b^{k+1} ↦ k`. -/
def indexUnit (w : List Unit) : ℕ := w.length - 1

theorem list_unit_eq_replicate (w : List Unit) : w = List.replicate w.length () :=
  List.eq_replicate_iff.mpr ⟨rfl, fun x _ => Subsingleton.elim x ()⟩

theorem indexUnit_injOn : Set.InjOn indexUnit {w : List Unit | w ≠ []} := by
  intro w₁ hw₁ w₂ hw₂ h
  have h1 : 0 < w₁.length := List.length_pos_iff.mpr hw₁
  have h2 : 0 < w₂.length := List.length_pos_iff.mpr hw₂
  have hlen : w₁.length = w₂.length := by
    simp only [indexUnit] at h
    omega
  rw [list_unit_eq_replicate w₁, list_unit_eq_replicate w₂, hlen]

/-- Tagged source code over `A3 = TaggedLetter Unit`. -/
noncomputable def rotationSourceCode : Set (List A3) :=
  taggedCode redUnit indexUnit

/-- Truncated tagged source code over `A3` up to test-word length `N + 1`. -/
noncomputable def rotationTruncSourceCode (N : ℕ) : Set (List A3) :=
  truncTaggedCode redUnit indexUnit N

/-- Complete 3-word binary prefix code `h(b) = 0`, `h(a) = 10`, `h(c) = 11`. -/
def hDict3 : A3 → List Bool
  | .test () => [false]
  | .sep     => [true, false]
  | .tag     => [true, true]

/-- Binary homomorphic extension `hMap3 : List A3 → List Bool`. -/
def hMap3 : List A3 → List Bool := extendHom hDict3

/-- The second binary counterexample `hMap3(rotationSourceCode)`. -/
noncomputable def rotationBinaryCode : Set (List Bool) :=
  hMap3 '' rotationSourceCode

/-- Regular truncated binary code `hMap3(rotationTruncSourceCode N)`. -/
noncomputable def rotationTruncBinaryCode (N : ℕ) : Set (List Bool) :=
  hMap3 '' rotationTruncSourceCode N

theorem hDict3_ne_nil (a : A3) : hDict3 a ≠ [] := by
  rcases a with ⟨⟩ | _ | _ <;> simp [hDict3]

theorem hDict3_injective : Function.Injective hDict3 := by
  intro a b h
  rcases a with ⟨⟩ | _ | _ <;> rcases b with ⟨⟩ | _ | _ <;> simp [hDict3] at h ⊢

theorem hDict3_isPrefixCode : IsPrefixCode (Set.range hDict3) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨a, rfl⟩
    exact hDict3_ne_nil a
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hpref
    rcases a with ⟨⟩ | _ | _ <;> rcases b with ⟨⟩ | _ | _ <;> simp [hDict3] at hpref ⊢

theorem hMap3_nil : hMap3 [] = [] := rfl

theorem hMap3_cons (a : A3) (u : List A3) :
    hMap3 (a :: u) = hDict3 a ++ hMap3 u :=
  extendHom_cons hDict3 a u

theorem hMap3_append (u v : List A3) :
    hMap3 (u ++ v) = hMap3 u ++ hMap3 v :=
  extendHom_append hDict3 u v

theorem hMap3_flatten (us : List (List A3)) :
    (us.map hMap3).flatten = hMap3 us.flatten := by
  induction us with
  | nil => simp [hMap3_nil]
  | cons u us ih =>
    simp only [List.map_cons, List.flatten_cons, ih, hMap3_append]

theorem hMap3_injective : Function.Injective hMap3 := by
  intro u
  induction u with
  | nil =>
    intro v hv
    cases v with
    | nil => rfl
    | cons b v' =>
      rw [hMap3_nil, hMap3_cons] at hv
      have hnil : hDict3 b = [] := (List.append_eq_nil_iff.mp hv.symm).1
      exact absurd hnil (hDict3_ne_nil b)
  | cons a u' ih =>
    intro v hv
    cases v with
    | nil =>
      rw [hMap3_cons, hMap3_nil] at hv
      have hnil : hDict3 a = [] := (List.append_eq_nil_iff.mp hv).1
      exact absurd hnil (hDict3_ne_nil a)
    | cons b v' =>
      rw [hMap3_cons, hMap3_cons] at hv
      have hab : hDict3 a = hDict3 b := by
        rcases List.append_eq_append_iff.mp hv with ⟨c, hc1, _⟩ | ⟨c, hc1, _⟩
        · exact hDict3_isPrefixCode.2 (hDict3 a) ⟨a, rfl⟩ (hDict3 b) ⟨b, rfl⟩ ⟨c, hc1.symm⟩
        · exact (hDict3_isPrefixCode.2 (hDict3 b) ⟨b, rfl⟩ (hDict3 a) ⟨a, rfl⟩ ⟨c, hc1.symm⟩).symm
      have heq_ab : a = b := hDict3_injective hab
      subst heq_ab
      congr 1
      exact ih (List.append_cancel_left hv)

theorem hMap3_isCode {C : Set (List A3)} (hC : IsCode C) : IsCode (hMap3 '' C) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨u, hu, rfl⟩ hnil
    exact hC.ne_nil hu (hMap3_injective hnil)
  · intro ws₁ ws₂ h₁ h₂ hflat
    have hex : ∀ ws : List (List Bool), (∀ z ∈ ws, z ∈ hMap3 '' C) →
        ∃ us : List (List A3), (∀ u ∈ us, u ∈ C) ∧ us.map hMap3 = ws := by
      intro ws hws
      induction ws with
      | nil => exact ⟨[], by simp, rfl⟩
      | cons z zs ih =>
        obtain ⟨u, hu, rfl⟩ := hws z (by simp)
        obtain ⟨us, hus, hmap⟩ := ih (fun w hw => hws w (by simp [hw]))
        refine ⟨u :: us, fun w hw => ?_, by simp [hmap]⟩
        rcases List.mem_cons.mp hw with rfl | hw
        · exact hu
        · exact hus w hw
    obtain ⟨us₁, hus₁, rfl⟩ := hex ws₁ h₁
    obtain ⟨us₂, hus₂, rfl⟩ := hex ws₂ h₂
    rw [hMap3_flatten, hMap3_flatten] at hflat
    rw [hC.unique hus₁ hus₂ (hMap3_injective hflat)]

/-- Reset-bit property: every `false` in `hMap3 u` terminates a codeword of `hDict3`. -/
theorem hMap3_split_after_false {u : List A3} {p q : List Bool}
    (heq : hMap3 u = p ++ [false] ++ q) :
    ∃ u₁ u₂ : List A3, u = u₁ ++ u₂ ∧ hMap3 u₁ = p ++ [false] ∧ hMap3 u₂ = q := by
  induction u generalizing p with
  | nil =>
    simp [hMap3_nil] at heq
  | cons a u' ih =>
    rw [hMap3_cons] at heq
    rcases a with ⟨⟩ | _ | _
    · -- a = .test ()
      simp only [hDict3, List.singleton_append] at heq
      cases p with
      | nil =>
        simp only [List.nil_append, List.singleton_append, List.cons.injEq] at heq
        exact ⟨[.test ()], u', rfl, rfl, heq.2⟩
      | cons x p' =>
        simp only [List.cons_append, List.cons.injEq] at heq
        obtain ⟨u₁, u₂, rfl, hu₁, hu₂⟩ := ih heq.2
        refine ⟨.test () :: u₁, u₂, rfl, ?_, hu₂⟩
        rw [hMap3_cons, hDict3, List.singleton_append, hu₁, ← heq.1]
        rfl
    · -- a = .sep
      simp only [hDict3, List.cons_append] at heq
      cases p with
      | nil =>
        simp at heq
      | cons x p' =>
        cases p' with
        | nil =>
          simp only [List.cons_append, List.nil_append, List.cons.injEq] at heq
          refine ⟨[.sep], u', rfl, ?_, heq.2.2⟩
          rw [hMap3_cons, hMap3_nil, hDict3, ← heq.1]
          rfl
        | cons y p'' =>
          simp only [List.cons_append, List.cons.injEq] at heq
          obtain ⟨u₁, u₂, rfl, hu₁, hu₂⟩ := ih heq.2.2
          refine ⟨.sep :: u₁, u₂, rfl, ?_, hu₂⟩
          rw [hMap3_cons, hDict3, List.cons_append, List.cons_append, hu₁, ← heq.1, ← heq.2.1]
          rfl
    · -- a = .tag
      simp only [hDict3, List.cons_append] at heq
      cases p with
      | nil =>
        simp at heq
      | cons x p' =>
        cases p' with
        | nil =>
          simp at heq
        | cons y p'' =>
          simp only [List.cons_append, List.cons.injEq] at heq
          obtain ⟨u₁, u₂, rfl, hu₁, hu₂⟩ := ih heq.2.2
          refine ⟨.tag :: u₁, u₂, rfl, ?_, hu₂⟩
          rw [hMap3_cons, hDict3, List.cons_append, List.cons_append, hu₁, ← heq.1, ← heq.2.1]
          rfl

theorem hMap3_exists_append_false (w : List Bool) :
    ∃ u : List A3, hMap3 u = w ++ [false] := by
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | _ n ih =>
    subst hn
    cases w with
    | nil =>
      exact ⟨[.test ()], rfl⟩
    | cons b w' =>
      cases b with
      | false =>
        obtain ⟨u', hu'⟩ := ih w'.length (by simp) w' rfl
        refine ⟨.test () :: u', ?_⟩
        rw [hMap3_cons, hDict3, List.singleton_append, List.cons_append, hu']
      | true =>
        cases w' with
        | nil =>
          exact ⟨[.sep], rfl⟩
        | cons b₂ w'' =>
          cases b₂ with
          | false =>
            obtain ⟨u', hu'⟩ := ih w''.length (by simp) w'' rfl
            refine ⟨.sep :: u', ?_⟩
            rw [hMap3_cons, hDict3, List.cons_append, List.cons_append, List.cons_append,
              List.cons_append, hu']
            rfl
          | true =>
            obtain ⟨u', hu'⟩ := ih w''.length (by simp) w'' rfl
            refine ⟨.tag :: u', ?_⟩
            rw [hMap3_cons, hDict3, List.cons_append, List.cons_append, List.cons_append,
              List.cons_append, hu']
            rfl

@[simp]
theorem hMap3_liftSigma_replicate (k : ℕ) :
    hMap3 (liftSigma (List.replicate k ())) = List.replicate k false := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [List.replicate_succ, liftSigma, List.map_cons, hMap3_cons, hDict3,
      List.singleton_append]
    exact congrArg (false :: ·) ih

@[simp]
theorem hMap3_replicate_tag (m : ℕ) :
    hMap3 (List.replicate m .tag) = List.replicate (2 * m) true := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ, hMap3_cons, hDict3, ih]
    rw [show 2 * (m + 1) = 2 + 2 * m by omega, List.replicate_add]
    rfl

theorem wordMonoid_hMap3_iff (S : Set (List A3)) (w : List Bool) :
    w ∈ WordMonoid (hMap3 '' S) ↔ ∃ u ∈ WordMonoid S, hMap3 u = w := by
  constructor
  · rintro ⟨ws, hws, rfl⟩
    have hex : ∀ zs : List (List Bool), (∀ z ∈ zs, z ∈ hMap3 '' S) →
        ∃ us : List (List A3), (∀ u ∈ us, u ∈ S) ∧ us.map hMap3 = zs := by
      intro zs hzs
      induction zs with
      | nil => exact ⟨[], by simp, rfl⟩
      | cons z zs ih =>
        obtain ⟨u, hu, rfl⟩ := hzs z (by simp)
        obtain ⟨us, hus, hmap⟩ := ih (fun x hx => hzs x (by simp [hx]))
        refine ⟨u :: us, fun x hx => ?_, by simp [hmap]⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hu
        · exact hus x hx
    obtain ⟨us, hus, rfl⟩ := hex ws hws
    exact ⟨us.flatten, ⟨us, hus, rfl⟩, (hMap3_flatten us).symm⟩
  · rintro ⟨u, ⟨us, hus, rfl⟩, rfl⟩
    refine ⟨us.map hMap3, ?_, hMap3_flatten us⟩
    intro z hz
    rcases List.mem_map.mp hz with ⟨x, hx, rfl⟩
    exact ⟨x, hus x hx, rfl⟩

theorem rotationBinaryCode_isCode : IsCode rotationBinaryCode :=
  hMap3_isCode (taggedCode_isCode indexUnit_injOn)

theorem rotationTruncBinaryCode_isCode (N : ℕ) : IsCode (rotationTruncBinaryCode N) :=
  hMap3_isCode (truncTaggedCode_isCode indexUnit_injOn N)

theorem rotationBinaryCode_isThin : IsThin rotationBinaryCode := by
  refine ⟨[false] ++ hDict3 .sep ++ hDict3 .sep, by simp [hDict3], ?_⟩
  rintro _ ⟨u, hu, rfl⟩ ⟨p, s, hps⟩
  have heq₁ : hMap3 u = p ++ [false] ++ (hDict3 .sep ++ hDict3 .sep ++ s) := by
    simpa [List.append_assoc] using hps.symm
  obtain ⟨u₁, u₂, hu_eq, _, hu₂⟩ := hMap3_split_after_false heq₁
  have heq₂ : hMap3 u₂ = [true] ++ [false] ++ (hDict3 .sep ++ s) := by
    simpa [hDict3, List.append_assoc] using hu₂
  obtain ⟨v₁, v₂, hv_eq, hv₁, hv₂⟩ := hMap3_split_after_false heq₂
  have hv₁_sep : v₁ = [.sep] :=
    hMap3_injective (by simpa [hMap3_cons, hMap3_nil, hDict3] using hv₁)
  subst hv₁_sep
  have heq₃ : hMap3 v₂ = [true] ++ [false] ++ s := by
    simpa [hDict3, List.append_assoc] using hv₂
  obtain ⟨w₁, w₂, hw_eq, hw₁, _⟩ := hMap3_split_after_false heq₃
  have hw₁_sep : w₁ = [.sep] :=
    hMap3_injective (by simpa [hMap3_cons, hMap3_nil, hDict3] using hw₁)
  subst hw₁_sep
  have hfac : IsFactor [TaggedLetter.sep, TaggedLetter.sep] u := by
    refine ⟨u₁, w₂, ?_⟩
    rw [hu_eq, hv_eq, hw_eq]
    simp [List.append_assoc]
  exact taggedSourceCode_no_aa (taggedI_subset_unmarked redUnit indexUnit)
    (taggedJ_subset_unmarked redUnit indexUnit) (Or.inl rfl) (Or.inl rfl) u hu hfac

private noncomputable def mu3 : A3 → ℝ≥0∞ :=
  fun a => wordMass (hDict3 a)

private lemma mu3_isPosLetterDist : IsPosLetterDist mu3 where
  pos a := wordMass_pos (hDict3 a)
  sum_eq_one := by
    have huniv : (Finset.univ : Finset A3) = insert (.test ()) (insert .sep {.tag}) := by
      ext x
      rcases x with ⟨⟩ | _ | _ <;> simp
    have h1 : mu3 (.test ()) = (2 : ℝ≥0∞)⁻¹ := by
      simp [mu3, wordMass, hDict3]
    have h2 : mu3 .sep = ((2 : ℝ≥0∞)⁻¹) ^ 2 := by
      simp [mu3, wordMass, hDict3]
    have h3 : mu3 .tag = ((2 : ℝ≥0∞)⁻¹) ^ 2 := by
      simp [mu3, wordMass, hDict3]
    rw [huniv, Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
    rw [h1, h2, h3]
    have hsq : ((2 : ℝ≥0∞)⁻¹) ^ 2 + ((2 : ℝ≥0∞)⁻¹) ^ 2 = (2 : ℝ≥0∞)⁻¹ := by
      rw [← two_mul, sq, ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
    rw [hsq, ENNReal.inv_two_add_inv_two]

theorem rotationBinaryCode_isMaximalCode : IsMaximalCode rotationBinaryCode := by
  refine isMaximalCode_of_isCode_langMass_eq_one rotationBinaryCode_isCode ?_
  change langMass (List.flatMap hDict3 '' rotationSourceCode) = 1
  rw [← weightedLangMass_eq_langMass_image hDict3 hMap3_injective rotationSourceCode]
  exact taggedCode_weightedLangMass_eq_one indexUnit_injOn mu3_isPosLetterDist

theorem rotationTruncBinaryCode_isMaximalCode (N : ℕ) :
    IsMaximalCode (rotationTruncBinaryCode N) := by
  refine isMaximalCode_of_isCode_langMass_eq_one (rotationTruncBinaryCode_isCode N) ?_
  change langMass (List.flatMap hDict3 '' rotationTruncSourceCode N) = 1
  rw [← weightedLangMass_eq_langMass_image hDict3 hMap3_injective (rotationTruncSourceCode N)]
  exact truncTaggedCode_weightedLangMass_eq_one indexUnit_injOn N mu3_isPosLetterDist

theorem rotationBinaryCode_infinite : rotationBinaryCode.Infinite :=
  (taggedCode_infinite redUnit indexUnit).image hMap3_injective.injOn

theorem rotationBinaryCode_not_isRegular : ¬ Language.IsRegular rotationBinaryCode := by
  intro hreg
  have hpre : hMap3 ⁻¹' rotationBinaryCode = rotationSourceCode :=
    hMap3_injective.preimage_image rotationSourceCode
  have hreg_src : Language.IsRegular rotationSourceCode := by
    rw [← hpre]
    exact isRegular_preimage_hom hDict3 hreg
  exact taggedCode_not_isRegular indexUnit_injOn hreg_src

private theorem isRegular_hMap3_image {L : Set (List A3)} (hL : Language.IsRegular L) :
    Language.IsRegular (hMap3 '' L) := by
  classical
  rcases hL with ⟨σ, hfin, M, rfl⟩
  let D : DFA Bool (σ × Bool) :=
    { step := fun s b => match s.2, b with
        | false, false => (M.step s.1 (.test ()), false)
        | false, true  => (s.1, true)
        | true,  false => (M.step s.1 .sep, false)
        | true,  true  => (M.step s.1 .tag, false)
      start := (M.start, false)
      accept := {p | p.2 = false ∧ p.1 ∈ M.accept} }
  have heval_hMap3 : ∀ (u : List A3) (q : σ),
      D.evalFrom (q, false) (hMap3 u) = (M.evalFrom q u, false) := by
    intro u
    induction u with
    | nil => intro q; rfl
    | cons a u ih =>
      intro q
      rw [hMap3_cons, DFA.evalFrom_of_append, DFA.evalFrom_cons]
      rcases a with ⟨⟩ | _ | _
      · have hstep : D.evalFrom (q, false) (hDict3 (.test ())) = (M.step q (.test ()), false) := rfl
        rw [hstep, ih]
      · have hstep : D.evalFrom (q, false) (hDict3 .sep) = (M.step q .sep, false) := rfl
        rw [hstep, ih]
      · have hstep : D.evalFrom (q, false) (hDict3 .tag) = (M.step q .tag, false) := rfl
        rw [hstep, ih]
  have hback : ∀ (n : ℕ) (w : List Bool), w.length ≤ n → ∀ (q q' : σ),
      D.evalFrom (q, false) w = (q', false) →
      ∃ u : List A3, hMap3 u = w ∧ M.evalFrom q u = q' := by
    intro n
    induction n with
    | zero =>
      intro w hw q q' hev
      have hw0 : w = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hw0
      simp only [DFA.evalFrom_nil, Prod.mk.injEq] at hev
      exact ⟨[], rfl, hev.1⟩
    | succ n ih =>
      intro w hw q q' hev
      cases w with
      | nil =>
        simp only [DFA.evalFrom_nil, Prod.mk.injEq] at hev
        exact ⟨[], rfl, hev.1⟩
      | cons b w' =>
        cases b with
        | false =>
          rw [DFA.evalFrom_cons] at hev
          have hstep : D.step (q, false) false = (M.step q (.test ()), false) := rfl
          rw [hstep] at hev
          obtain ⟨u', hu', hmu'⟩ := ih w' (by simp at hw; omega) (M.step q (.test ())) q' hev
          exact ⟨.test () :: u', by rw [hMap3_cons, hDict3, List.singleton_append, hu'],
            by rw [DFA.evalFrom_cons, hmu']⟩
        | true =>
          cases w' with
          | nil =>
            simp [D, DFA.evalFrom_cons] at hev
          | cons b₂ w'' =>
            cases b₂ with
            | false =>
              rw [DFA.evalFrom_cons, DFA.evalFrom_cons] at hev
              have hstep : D.step (D.step (q, false) true) false = (M.step q .sep, false) := rfl
              rw [hstep] at hev
              obtain ⟨u', hu', hmu'⟩ := ih w'' (by simp at hw; omega) (M.step q .sep) q' hev
              exact ⟨.sep :: u', by rw [hMap3_cons, hDict3, List.cons_append, List.cons_append,
                List.nil_append, hu'], by rw [DFA.evalFrom_cons, hmu']⟩
            | true =>
              rw [DFA.evalFrom_cons, DFA.evalFrom_cons] at hev
              have hstep : D.step (D.step (q, false) true) true = (M.step q .tag, false) := rfl
              rw [hstep] at hev
              obtain ⟨u', hu', hmu'⟩ := ih w'' (by simp at hw; omega) (M.step q .tag) q' hev
              exact ⟨.tag :: u', by rw [hMap3_cons, hDict3, List.cons_append, List.cons_append,
                List.nil_append, hu'], by rw [DFA.evalFrom_cons, hmu']⟩
  refine ⟨σ × Bool, inferInstance, D, ?_⟩
  ext w
  rw [DFA.mem_accepts, DFA.eval]
  constructor
  · intro hw
    rcases hw with ⟨h2, h1⟩
    change (D.evalFrom (M.start, false) w).2 = false at h2
    change (D.evalFrom (M.start, false) w).1 ∈ M.accept at h1
    have heq : D.evalFrom (M.start, false) w = ((D.evalFrom (M.start, false) w).1, false) := by
      ext <;> simp [h2]
    obtain ⟨u, rfl, hmu⟩ := hback w.length w (le_refl _) M.start _ heq
    refine ⟨u, ?_, rfl⟩
    change u ∈ M.accepts
    rw [DFA.mem_accepts, DFA.eval, hmu]
    exact h1
  · rintro ⟨u, hu, rfl⟩
    change (D.evalFrom (M.start, false) (hMap3 u)).2 = false ∧
      (D.evalFrom (M.start, false) (hMap3 u)).1 ∈ M.accept
    rw [heval_hMap3]
    exact ⟨rfl, hu⟩

theorem rotationTruncBinaryCode_isRegular (N : ℕ) :
    Language.IsRegular (rotationTruncBinaryCode N) :=
  isRegular_hMap3_image (truncTaggedCode_isRegular redUnit indexUnit N)

section ForcedBoundaryApplication

private lemma replicate_succ_eq_append {α : Type*} (n : ℕ) (a : α) :
    List.replicate (n + 1) a = List.replicate n a ++ [a] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    calc List.replicate (n + 2) a = a :: List.replicate (n + 1) a := rfl
      _ = a :: (List.replicate n a ++ [a]) := by rw [ih]
      _ = (a :: List.replicate n a) ++ [a] := rfl
      _ = List.replicate (n + 1) a ++ [a] := rfl

private lemma drop_eq_cons_of_getElem? {α : Type*} {l : List α} {k : ℕ} {x : α}
    (hk : k < l.length) (hget : l[k]? = some x) :
    l.drop k = x :: l.drop (k + 1) := by
  induction k generalizing l with
  | zero =>
    cases l with
    | nil => simp at hk
    | cons y ys =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
      subst hget
      rfl
  | succ k ih =>
    cases l with
    | nil => simp at hk
    | cons y ys =>
      simp only [List.length_cons, Nat.add_lt_add_iff_right] at hk
      simp only [List.getElem?_cons_succ] at hget
      exact ih hk hget

private lemma wordMonoid_taggedSourceCode_split_at_aa {I J : Set (List A3)}
    (hI : I ⊆ UnmarkedWords Unit) (hJ : J ⊆ UnmarkedWords Unit)
    (hI0 : [] ∈ I) (hJ0 : [] ∈ J)
    {u v : List A3}
    (hmem : u ++ [.sep, .sep] ++ v ∈ WordMonoid (taggedSourceCode I J)) :
    u ++ [.sep] ∈ WordMonoid (taggedSourceCode I J) ∧
      [.sep] ++ v ∈ WordMonoid (taggedSourceCode I J) := by
  have hhas : TaggedLetter.sep ∈ u ++ [.sep, .sep] ++ v := by simp
  obtain ⟨⟨p, hpI, w_rem, hpv⟩, ⟨w_pre, q, hqJ, hwq⟩⟩ :=
    (mem_wordMonoid_taggedSourceCode_iff_has_sep hI hJ hI0 hJ0 hhas).mp hmem
  constructor
  · refine (mem_wordMonoid_taggedSourceCode_iff_has_sep hI hJ hI0 hJ0 (by simp)).mpr ⟨?_, ?_⟩
    · have hp_le : p.length ≤ u.length := by
        by_contra hlt
        have hp_lt : u.length < p.length := Nat.lt_of_not_ge hlt
        have hidx := congrArg (fun l : List A3 => l[u.length]?) hpv
        have hlhs : (u ++ [.sep, .sep] ++ v)[u.length]? = some .sep := by
          rw [List.append_assoc, List.getElem?_append_right (le_refl _), Nat.sub_self]
          rfl
        have hrhs : (p ++ [.sep] ++ w_rem)[u.length]? = p[u.length]? := by
          rw [List.append_assoc, List.getElem?_append_left hp_lt]
        rw [hlhs, hrhs] at hidx
        exact (mem_unmarkedWords_iff_sep_not_mem.mp (hI hpI)) (List.mem_of_getElem? hidx.symm)
      have htake : p = u.take p.length := by
        have := (congrArg (List.take p.length) hpv).symm
        simpa [List.append_assoc, List.take_left, List.take_append_of_le_length hp_le] using this
      by_cases hpeq : p.length = u.length
      · have hpu : p = u := by simpa [hpeq] using htake
        subst hpu
        exact ⟨p, hpI, [], by simp⟩
      · have hp_lt : p.length < u.length := lt_of_le_of_ne hp_le hpeq
        have hidx := congrArg (fun l : List A3 => l[p.length]?) hpv
        have hrhs : (p ++ [.sep] ++ w_rem)[p.length]? = some .sep := by
          rw [List.append_assoc, List.getElem?_append_right (le_refl _), Nat.sub_self]
          rfl
        have hlhs : (u ++ [.sep, .sep] ++ v)[p.length]? = u[p.length]? := by
          rw [List.append_assoc, List.getElem?_append_left hp_lt]
        rw [hlhs, hrhs] at hidx
        have hdrop : u.drop p.length = (TaggedLetter.sep : A3) :: u.drop (p.length + 1) :=
          drop_eq_cons_of_getElem? hp_lt hidx
        refine ⟨p, hpI, u.drop (p.length + 1) ++ [(TaggedLetter.sep : A3)], ?_⟩
        calc u ++ [(TaggedLetter.sep : A3)] = u.take p.length ++ u.drop p.length ++ [.sep] := by
              rw [List.take_append_drop]
          _ = p ++ [(TaggedLetter.sep : A3)] ++ (u.drop (p.length + 1) ++ [.sep]) := by
              rw [← htake, hdrop]
              simp [List.append_assoc]
    · exact ⟨u, [], hJ0, by simp⟩
  · refine (mem_wordMonoid_taggedSourceCode_iff_has_sep hI hJ hI0 hJ0 (by simp)).mpr ⟨?_, ?_⟩
    · exact ⟨[], hI0, v, by simp⟩
    · have hq_le : q.length ≤ v.length := by
        by_contra hlt
        have hq_lt : v.length < q.length := Nat.lt_of_not_ge hlt
        have hrev := congrArg List.reverse hwq
        have hidx := congrArg (fun l : List A3 => l[v.length]?) hrev
        have hlhs : (u ++ [(TaggedLetter.sep : A3), .sep] ++ v).reverse[v.length]? =
            some (TaggedLetter.sep : A3) := by
          simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
            List.append_assoc]
          rw [List.getElem?_append_right (by simp), List.length_reverse, Nat.sub_self]
          rfl
        have hrhs : (w_pre ++ [(TaggedLetter.sep : A3)] ++ q).reverse[v.length]? =
            q.reverse[v.length]? := by
          simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
            List.append_assoc]
          rw [List.getElem?_append_left (by simp [hq_lt])]
        rw [hlhs, hrhs] at hidx
        exact (mem_unmarkedWords_iff_sep_not_mem.mp (hJ hqJ))
          (List.mem_reverse.mp (List.mem_of_getElem? hidx.symm))
      have hrev := congrArg List.reverse hwq
      have htake_rev : q.reverse = v.reverse.take q.length := by
        have := (congrArg (List.take q.length) hrev).symm
        simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
          List.append_assoc] at this
        have hle' : q.length ≤ v.reverse.length := by simpa using hq_le
        simpa [List.take_append_of_le_length hle', List.take_left] using this
      by_cases hqeq : q.length = v.length
      · have hqv_rev : q.reverse = v.reverse := by
          rw [hqeq, ← List.length_reverse (as := v), List.take_length] at htake_rev
          exact htake_rev
        have hqv : q = v := List.reverse_injective hqv_rev
        subst hqv
        exact ⟨[], q, hqJ, by simp⟩
      · have hq_lt : q.length < v.length := lt_of_le_of_ne hq_le hqeq
        have hidx := congrArg (fun l : List A3 => l[q.length]?) hrev
        have hrhs : (w_pre ++ [(TaggedLetter.sep : A3)] ++ q).reverse[q.length]? =
            some (TaggedLetter.sep : A3) := by
          simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
            List.append_assoc]
          rw [List.getElem?_append_right (by simp), List.length_reverse, Nat.sub_self]
          rfl
        have hlhs : (u ++ [(TaggedLetter.sep : A3), .sep] ++ v).reverse[q.length]? =
            v.reverse[q.length]? := by
          simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
            List.append_assoc]
          rw [List.getElem?_append_left (by simp [hq_lt])]
        rw [hlhs, hrhs] at hidx
        have hdrop_rev : v.reverse.drop q.length = (TaggedLetter.sep : A3) :: v.reverse.drop (q.length + 1) :=
          drop_eq_cons_of_getElem? (by simpa using hq_lt) hidx
        have hv_split : v = (v.reverse.drop (q.length + 1)).reverse ++ [(TaggedLetter.sep : A3)] ++ q := by
          have := congrArg List.reverse (List.take_append_drop q.length v.reverse)
          rw [← htake_rev, hdrop_rev] at this
          simpa [List.append_assoc] using this.symm
        refine ⟨[(TaggedLetter.sep : A3)] ++ (v.reverse.drop (q.length + 1)).reverse, q, hqJ, ?_⟩
        conv_lhs => rw [hv_split]
        simp [List.append_assoc]

private lemma hMap3_prefix_liftSigma_sep {z : List A3} {k : ℕ} {r : List Bool}
    (heq : hMap3 z = List.replicate k false ++ hDict3 .sep ++ r) :
    ∃ z' : List A3, z = liftSigma (List.replicate k ()) ++ [.sep] ++ z' ∧ hMap3 z' = r := by
  induction k generalizing z with
  | zero =>
    simp only [List.replicate_zero, List.nil_append] at heq
    cases z with
    | nil => simp [hMap3_nil, hDict3] at heq
    | cons a z' =>
      rw [hMap3_cons] at heq
      rcases a with ⟨⟩ | _ | _
      · simp [hDict3] at heq
      · simp only [hDict3, List.cons_append, List.cons.injEq] at heq
        exact ⟨z', rfl, heq.2.2⟩
      · simp [hDict3] at heq
  | succ k ih =>
    rw [List.replicate_succ] at heq
    cases z with
    | nil => simp [hMap3_nil] at heq
    | cons a z' =>
      rw [hMap3_cons] at heq
      rcases a with ⟨⟩ | _ | _
      · simp only [hDict3, List.cons_append, List.cons.injEq] at heq
        obtain ⟨z'', hz'', hr⟩ := ih heq.2
        refine ⟨z'', ?_, hr⟩
        simp only [List.replicate_succ, liftSigma, List.map_cons, List.cons_append, hz'']
      · simp [hDict3] at heq
      · simp [hDict3] at heq

private lemma hMap3_not_ends_with_false_true (z : List A3) (p : List Bool) :
    hMap3 z ≠ p ++ [false, true] := by
  intro heq
  cases hz : z using List.reverseRecOn with
  | nil =>
    rw [hz, hMap3_nil] at heq
    have hlen := congrArg List.length heq
    simp at hlen
  | append_singleton z₀ a =>
    rw [hz, hMap3_append] at heq
    have ha : hMap3 [a] = hDict3 a := by simp [hMap3_cons, hMap3_nil]
    rw [ha] at heq
    rcases a with ⟨⟩ | _ | _
    · have hrev := congrArg List.reverse heq
      simp [hDict3] at hrev
    · have hrev := congrArg List.reverse heq
      simp [hDict3] at hrev
    · have hrev := congrArg List.reverse heq
      simp [hDict3] at hrev

private lemma hMap3_suffix_false_sep_liftSigma :
    ∀ (k : ℕ) (p : List Bool) (z : List A3),
      hMap3 z = p ++ [false] ++ hDict3 .sep ++ List.replicate k false →
      ∃ z' : List A3, z = z' ++ [.sep] ++ liftSigma (List.replicate k ()) ∧
        hMap3 z' = p ++ [false] := by
  intro k
  induction k with
  | zero =>
    intro p z heq
    simp only [List.replicate_zero, List.append_nil] at heq
    cases hz : z using List.reverseRecOn with
    | nil =>
      rw [hz, hMap3_nil] at heq
      have hlen := congrArg List.length heq
      simp [hDict3] at hlen
    | append_singleton z₀ a =>
      rw [hz, hMap3_append] at heq
      have ha : hMap3 [a] = hDict3 a := by simp [hMap3_cons, hMap3_nil]
      rw [ha] at heq
      rcases a with ⟨⟩ | _ | _
      · exfalso
        have heq' : hMap3 z₀ ++ [false] = (p ++ [false, true]) ++ [false] := by
          simpa [hDict3, List.append_assoc] using heq
        exact hMap3_not_ends_with_false_true z₀ p (List.append_cancel_right heq')
      · have heq' : hMap3 z₀ ++ [true, false] = (p ++ [false]) ++ [true, false] := by
          simpa [hDict3, List.append_assoc] using heq
        exact ⟨z₀, by simp, List.append_cancel_right heq'⟩
      · exfalso
        have hrev := congrArg List.reverse heq
        simp [hDict3, List.append_assoc] at hrev
  | succ k ih =>
    intro p z heq
    rw [replicate_succ_eq_append k false] at heq
    cases hz : z using List.reverseRecOn with
    | nil =>
      rw [hz, hMap3_nil] at heq
      have hlen := congrArg List.length heq
      simp [hDict3] at hlen
    | append_singleton z₀ a =>
      rw [hz, hMap3_append] at heq
      have ha : hMap3 [a] = hDict3 a := by simp [hMap3_cons, hMap3_nil]
      rw [ha] at heq
      rcases a with ⟨u⟩ | _ | _
      · cases u
        have heq' : hMap3 z₀ ++ [false] =
            (p ++ [false] ++ hDict3 .sep ++ List.replicate k false) ++ [false] := by
          simpa [hDict3, List.append_assoc] using heq
        obtain ⟨z', hz', hp⟩ := ih p z₀ (List.append_cancel_right heq')
        refine ⟨z', ?_, hp⟩
        rw [hz', replicate_succ_eq_append k (), liftSigma_append]
        simp [liftSigma, List.append_assoc]
      · exfalso
        have hrev := congrArg List.reverse heq
        cases k with
        | zero =>
          simp [hDict3, List.append_assoc] at hrev
        | succ m =>
          rw [replicate_succ_eq_append m false] at hrev
          simp [hDict3, List.append_assoc] at hrev
      · exfalso
        have hrev := congrArg List.reverse heq
        simp [hDict3, List.append_assoc] at hrev

private lemma hMap3_suffix_false_sep_replicate_tag :
    ∀ (r : ℕ) (p : List Bool) (z : List A3),
      1 ≤ r →
      hMap3 z = p ++ [false] ++ hDict3 .sep ++ List.replicate r true →
      ∃ (k : ℕ) (z' : List A3), 1 ≤ k ∧ z = z' ++ [.sep] ++ List.replicate k .tag := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro p z hr heq
    cases hz : z using List.reverseRecOn with
    | nil =>
      rw [hz, hMap3_nil] at heq
      have hlen := congrArg List.length heq
      simp [hDict3] at hlen
    | append_singleton z₀ a =>
      rw [hz, hMap3_append] at heq
      have ha : hMap3 [a] = hDict3 a := by simp [hMap3_cons, hMap3_nil]
      rw [ha] at heq
      rcases a with ⟨⟩ | _ | _
      · exfalso
        have hrev := congrArg List.reverse heq
        obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
        rw [replicate_succ_eq_append r' true] at hrev
        simp [hDict3, List.append_assoc] at hrev
      · exfalso
        have hrev := congrArg List.reverse heq
        obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
        rw [replicate_succ_eq_append r' true] at hrev
        simp [hDict3, List.append_assoc] at hrev
      · rcases lt_trichotomy r 2 with hr1 | rfl | hr2
        · have hr_eq : r = 1 := by omega
          subst hr_eq
          exfalso
          have hrev := congrArg List.reverse heq
          simp [hDict3, List.append_assoc] at hrev
        · have heq0 : hMap3 z₀ = p ++ [false] ++ hDict3 .sep ++ List.replicate 0 true := by
            have heq' : hMap3 z₀ ++ [true, true] =
                (p ++ [false] ++ hDict3 .sep) ++ [true, true] := by
              simpa [hDict3, List.append_assoc] using heq
            simpa using List.append_cancel_right heq'
          obtain ⟨z', hz', _⟩ := hMap3_suffix_false_sep_liftSigma 0 p z₀ (by simpa using heq0)
          refine ⟨1, z', le_rfl, ?_⟩
          simp [hz']
        · have hrep2 : List.replicate r true = List.replicate (r - 2) true ++ [true, true] := by
            have hadd : r = (r - 2) + 2 := by omega
            conv_lhs => rw [hadd, List.replicate_add]
            rfl
          rw [hrep2] at heq
          have heq' : hMap3 z₀ = p ++ [false] ++ hDict3 .sep ++ List.replicate (r - 2) true := by
            exact List.append_cancel_right (by simpa [hDict3, List.append_assoc] using heq)
          obtain ⟨k, z', hk, hz'⟩ := ih (r - 2) (by omega) p z₀ (by omega) heq'
          refine ⟨k + 1, z', by omega, ?_⟩
          rw [hz', replicate_succ_eq_append k (TaggedLetter.tag : A3), List.append_assoc]

private lemma taggedI_head_ne_tag {I J : Set (List A3)}
    (hI_sub : I ⊆ taggedI redUnit indexUnit)
    {z : List A3} (hz : z ∈ WordMonoid (taggedSourceCode I J)) :
    z.head? ≠ some .tag := by
  rcases hz with ⟨ws, hws, rfl⟩
  cases ws with
  | nil => simp
  | cons x xs =>
    rcases hws x (by simp) with ⟨i, hi, _, ⟨_, rfl, _, ⟨m, _, j, _, rfl⟩, rfl⟩, rfl⟩
    rcases hI_sub hi with rfl | ⟨S, i₀, hS, hi₀, rfl⟩
    · simp
    · have hi₀_ne : i₀ ≠ [] := hS.2.1 i₀ hi₀
      cases i₀ with
      | nil => exact absurd rfl hi₀_ne
      | cons a i₀' => simp [liftSigma]

private lemma taggedJ_last_ne_tag {J : Set (List A3)}
    (hJ_sub : J ⊆ taggedJ redUnit indexUnit)
    {j : List A3} (hj : j ∈ J) (hne : j ≠ []) :
    j.getLast? ≠ some .tag := by
  rcases hJ_sub hj with rfl | ⟨T, j₀, hT, hj₀, rfl⟩
  · exact absurd rfl hne
  · have hj₀_ne : j₀ ≠ [] := hT.2.1 j₀ hj₀
    obtain ⟨u, a, rfl⟩ := List.eq_nil_or_concat j₀ |>.resolve_left hj₀_ne
    simp [liftSigma]

private lemma wordMonoid_taggedSourceCode_suffix_mem_J {I J : Set (List A3)}
    (hI : I ⊆ UnmarkedWords Unit) (hJ : J ⊆ UnmarkedWords Unit)
    (hI0 : [] ∈ I) (hJ0 : [] ∈ J)
    {z₁ j : List A3} (hj_unm : j ∈ UnmarkedWords Unit)
    (hmem : z₁ ++ [.sep] ++ j ∈ WordMonoid (taggedSourceCode I J)) :
    j ∈ J := by
  obtain ⟨_, ⟨w, q, hqJ, hwq⟩⟩ :=
    (mem_wordMonoid_taggedSourceCode_iff_has_sep hI hJ hI0 hJ0 (by simp)).mp hmem
  have hrev : j.reverse ++ [.sep] ++ z₁.reverse = q.reverse ++ [.sep] ++ w.reverse := by
    have := congrArg List.reverse hwq
    simpa [List.append_assoc] using this
  have hlen : j.reverse.length = q.reverse.length := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hidx := congrArg (fun l : List A3 => l[j.reverse.length]?) hrev
      rw [List.append_assoc, List.append_assoc, List.getElem?_append_right (le_refl _),
        Nat.sub_self, List.getElem?_append_left hlt] at hidx
      exact (mem_unmarkedWords_iff_sep_not_mem.mp (hJ hqJ))
        (List.mem_reverse.mp (List.mem_of_getElem? hidx.symm))
    · have hidx := congrArg (fun l : List A3 => l[q.reverse.length]?) hrev
      rw [List.append_assoc, List.append_assoc, List.getElem?_append_left hgt,
        List.getElem?_append_right (le_refl _), Nat.sub_self] at hidx
      exact (mem_unmarkedWords_iff_sep_not_mem.mp hj_unm)
        (List.mem_reverse.mp (List.mem_of_getElem? hidx))
  have hj_eq : j = q :=
    List.reverse_injective (List.append_inj (by simpa [List.append_assoc] using hrev) hlen).1
  exact hj_eq ▸ hqJ

private lemma wordMonoid_taggedSourceCode_prefix_mem_I {I J : Set (List A3)}
    (hI : I ⊆ UnmarkedWords Unit) (hJ : J ⊆ UnmarkedWords Unit)
    (hI0 : [] ∈ I) (hJ0 : [] ∈ J)
    {i z₂ : List A3} (hi_unm : i ∈ UnmarkedWords Unit)
    (hmem : i ++ [.sep] ++ z₂ ∈ WordMonoid (taggedSourceCode I J)) :
    i ∈ I := by
  obtain ⟨⟨p, hpI, v, hpv⟩, _⟩ :=
    (mem_wordMonoid_taggedSourceCode_iff_has_sep hI hJ hI0 hJ0 (by simp)).mp hmem
  have hlen : i.length = p.length := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hidx := congrArg (fun l : List A3 => l[i.length]?) hpv
      rw [List.append_assoc, List.append_assoc, List.getElem?_append_right (le_refl _),
        Nat.sub_self, List.getElem?_append_left hlt] at hidx
      exact (mem_unmarkedWords_iff_sep_not_mem.mp (hI hpI)) (List.mem_of_getElem? hidx.symm)
    · have hidx := congrArg (fun l : List A3 => l[p.length]?) hpv
      rw [List.append_assoc, List.append_assoc, List.getElem?_append_left hgt,
        List.getElem?_append_right (le_refl _), Nat.sub_self] at hidx
      exact (mem_unmarkedWords_iff_sep_not_mem.mp hi_unm) (List.mem_of_getElem? hidx)
  have hi_eq : i = p := (List.append_inj (by simpa [List.append_assoc] using hpv) hlen).1
  exact hi_eq ▸ hpI

private lemma replicate_tag_unmarked (m : ℕ) :
    List.replicate m (TaggedLetter.tag : A3) ∈ UnmarkedWords Unit := by
  intro x hx
  rcases List.mem_replicate.mp hx with ⟨_, rfl⟩
  rfl

private lemma taggedI_unique_set {S₁ S₂ : Finset (List Unit)}
    (hS₁ : IsLeftTest redUnit S₁) (hS₂ : IsLeftTest redUnit S₂)
    {u₁ u₂ : List Unit}
    (heq : liftSigma u₁ ++ List.replicate (cliqueIndexPos indexUnit S₁) .tag =
      liftSigma u₂ ++ List.replicate (cliqueIndexPos indexUnit S₂) .tag) :
    S₁ = S₂ ∧ u₁ = u₂ := by
  have hrev : List.replicate (cliqueIndexPos indexUnit S₁) .tag ++ (liftSigma u₁).reverse =
      List.replicate (cliqueIndexPos indexUnit S₂) .tag ++ (liftSigma u₂).reverse := by
    have := congrArg List.reverse heq
    simpa using this
  have hhead : ∀ u : List Unit, ((liftSigma u).reverse : List A3).head? ≠ some .tag := by
    intro u
    cases u using List.reverseRecOn with
    | nil => simp
    | append_singleton u' a => simp [liftSigma]
  have hm : cliqueIndexPos indexUnit S₁ = cliqueIndexPos indexUnit S₂ ∧
      (liftSigma u₁).reverse = (liftSigma u₂).reverse := by
    by_cases hm_eq : cliqueIndexPos indexUnit S₁ = cliqueIndexPos indexUnit S₂
    · exact ⟨hm_eq, List.append_cancel_left (hm_eq ▸ hrev)⟩
    · exfalso
      rcases lt_or_gt_of_ne hm_eq with hlt | hgt
      · have hidx := congrArg (fun l : List A3 => l[cliqueIndexPos indexUnit S₁]?) hrev
        rw [List.getElem?_append_right (by simp), List.length_replicate, Nat.sub_self,
          List.getElem?_append_left (by simp [hlt]), List.getElem?_replicate] at hidx
        simp only [hlt, ↓reduceIte] at hidx
        cases hr : (liftSigma u₁).reverse with
        | nil => simp [hr] at hidx
        | cons a l =>
          rw [hr] at hidx
          have ha : a = .tag := Option.some.inj hidx
          exact hhead u₁ (by simp [hr, ha])
      · have hidx := congrArg (fun l : List A3 => l[cliqueIndexPos indexUnit S₂]?) hrev
        rw [List.getElem?_append_left (by simp [hgt]), List.getElem?_replicate,
          List.getElem?_append_right (by simp), List.length_replicate, Nat.sub_self] at hidx
        simp only [hgt, ↓reduceIte] at hidx
        cases hr : (liftSigma u₂).reverse with
        | nil => simp [hr] at hidx
        | cons a l =>
          rw [hr] at hidx
          have ha : a = .tag := Option.some.inj hidx.symm
          exact hhead u₂ (by simp [hr, ha])
  exact ⟨cliqueIndexPos_injOn indexUnit_injOn S₁ S₂ hS₁.2.1 hS₂.2.1 hm.1,
    liftSigma_injective (List.reverse_injective hm.2)⟩

private lemma taggedJ_unique_set {T₁ T₂ : Finset (List Unit)}
    (hT₁ : IsRightTest redUnit T₁) (hT₂ : IsRightTest redUnit T₂)
    {v₁ v₂ : List Unit}
    (heq : List.replicate (cliqueIndexPos indexUnit T₁) .tag ++ liftSigma v₁ =
      List.replicate (cliqueIndexPos indexUnit T₂) .tag ++ liftSigma v₂) :
    T₁ = T₂ ∧ v₁ = v₂ := by
  have hhead : ∀ v : List Unit, (liftSigma v : List A3).head? ≠ some .tag := by
    intro v
    cases v with
    | nil => simp
    | cons a v' => simp [liftSigma]
  have hm : cliqueIndexPos indexUnit T₁ = cliqueIndexPos indexUnit T₂ ∧
      liftSigma v₁ = liftSigma v₂ := by
    by_cases hm_eq : cliqueIndexPos indexUnit T₁ = cliqueIndexPos indexUnit T₂
    · exact ⟨hm_eq, List.append_cancel_left (hm_eq ▸ heq)⟩
    · exfalso
      rcases lt_or_gt_of_ne hm_eq with hlt | hgt
      · have hidx := congrArg (fun l : List A3 => l[cliqueIndexPos indexUnit T₁]?) heq
        rw [List.getElem?_append_right (by simp), List.length_replicate, Nat.sub_self,
          List.getElem?_append_left (by simp [hlt]), List.getElem?_replicate] at hidx
        simp only [hlt, ↓reduceIte] at hidx
        cases hv : liftSigma v₁ with
        | nil => simp [hv] at hidx
        | cons a l =>
          rw [hv] at hidx
          have ha : a = .tag := Option.some.inj hidx
          exact hhead v₁ (by simp [hv, ha])
      · have hidx := congrArg (fun l : List A3 => l[cliqueIndexPos indexUnit T₂]?) heq
        rw [List.getElem?_append_left (by simp [hgt]), List.getElem?_replicate,
          List.getElem?_append_right (by simp), List.length_replicate, Nat.sub_self] at hidx
        simp only [hgt, ↓reduceIte] at hidx
        cases hv : liftSigma v₂ with
        | nil => simp [hv] at hidx
        | cons a l =>
          rw [hv] at hidx
          have ha : a = .tag := Option.some.inj hidx.symm
          exact hhead v₂ (by simp [hv, ha])
  exact ⟨cliqueIndexPos_injOn indexUnit_injOn T₁ T₂ hT₁.2.1 hT₂.2.1 hm.1,
    liftSigma_injective hm.2⟩

/-- A finite set of natural numbers is a red clique if all positive differences are red. -/
def IsRedClique (R : Finset ℕ) : Prop :=
  ∀ i ∈ R, ∀ j ∈ R, i < j → isRedDiff (j - i) = true

/-- A finite set of natural numbers is a blue clique if all positive differences are blue. -/
def IsBlueClique (B : Finset ℕ) : Prop :=
  ∀ i ∈ B, ∀ j ∈ B, i < j → isRedDiff (j - i) = false

theorem IsRedClique.subset {R' R : Finset ℕ} (hsub : R' ⊆ R) (hR : IsRedClique R) :
    IsRedClique R' :=
  fun i hi j hj hij => hR i (hsub hi) j (hsub hj) hij

theorem IsBlueClique.subset {B' B : Finset ℕ} (hsub : B' ⊆ B) (hB : IsBlueClique B) :
    IsBlueClique B' :=
  fun i hi j hj hij => hB i (hsub hi) j (hsub hj) hij

/-- Generic unary clique bounds and convolution identity for any `taggedSourceCode I J`
satisfying the truncation bound `n` (so both `rotationBinaryCode` and `rotationTruncBinaryCode M`
are handled by the exact same lemma). -/
theorem unary_clique_bounds_and_convolution_of_source
    {I J : Set (List A3)}
    (hI : I ⊆ taggedI redUnit indexUnit) (hJ : J ⊆ taggedJ redUnit indexUnit)
    (hI0 : [] ∈ I) (hJ0 : [] ∈ J)
    (hC : IsCode (hMap3 '' taggedSourceCode I J))
    (F : BoundedThinComplexFactors Bool (hMap3 '' taggedSourceCode I J))
    (n_lim : ℕ)
    (hI_mem : ∀ S : Finset (List Unit), IsLeftTest redUnit S → (∀ u ∈ S, u.length ≤ n_lim) →
      ∀ u ∈ S, liftSigma u ++ List.replicate (cliqueIndexPos indexUnit S) .tag ∈ I)
    (hJ_mem : ∀ T : Finset (List Unit), IsRightTest redUnit T → (∀ v ∈ T, v.length ≤ n_lim) →
      ∀ v ∈ T, List.replicate (cliqueIndexPos indexUnit T) .tag ++ liftSigma v ∈ J) :
    let D_Q : ℝ := 2 * (((hDict3 .sep ++ F.Q_omitted ++ [false] ++ hDict3 .sep).length + 1 : ℕ) : ℝ) * F.Q_bound
    let D_P : ℝ := 2 * (((hDict3 .sep ++ F.P_omitted ++ [false] ++ hDict3 .sep).length + 1 : ℕ) : ℝ) * F.P_bound
    let v : ℕ → ℂ := fun i => F.Q (List.replicate i false)
    let u : ℕ → ℂ := fun i => F.P (List.replicate i false)
    (∀ R : Finset ℕ, (∀ i ∈ R, i < n_lim) → IsRedClique R → ∑ i ∈ R, ‖v i‖ ≤ 4 * D_Q) ∧
    (∀ B : Finset ℕ, (∀ i ∈ B, i < n_lim) → IsBlueClique B → ∑ i ∈ B, ‖u i‖ ≤ 4 * D_P) ∧
    (∀ n : ℕ, ∑ i ∈ Finset.range (n + 1), v i * u (n - i) = 1) := by
  intro D_Q D_P v u
  let C := hMap3 '' taggedSourceCode I J
  have hI_unm : I ⊆ UnmarkedWords Unit := hI.trans (taggedI_subset_unmarked redUnit indexUnit)
  have hJ_unm : J ⊆ UnmarkedWords Unit := hJ.trans (taggedJ_subset_unmarked redUnit indexUnit)
  let s_pre : List Bool := hDict3 .sep ++ F.Q_omitted
  let s_suf : List Bool := [false] ++ hDict3 .sep
  let t_pre : List Bool := hDict3 .sep
  let t_suf : List Bool := F.P_omitted ++ [false] ++ hDict3 .sep
  have hQ_fac : IsFactor F.Q_omitted s_pre := isFactor_append_right _ _
  have hP_fac : IsFactor F.P_omitted t_suf := by
    simpa [t_suf, List.append_assoc] using
      isFactor_append_left F.P_omitted ([false] ++ hDict3 .sep)
  have hsplit : MidSplit s_suf t_pre C := by
    intro a b hab
    rw [wordMonoid_hMap3_iff] at hab
    rcases hab with ⟨z, hz, heq⟩
    have heq1 : hMap3 z = a ++ [false] ++ (hDict3 .sep ++ hDict3 .sep ++ b) := by
      simpa [s_suf, t_pre, List.append_assoc] using heq
    obtain ⟨z₁, z₂, rfl, hz₁, hz₂⟩ := hMap3_split_after_false heq1
    have heq2 : hMap3 z₂ = [true] ++ [false] ++ (hDict3 .sep ++ b) := by
      simpa [hDict3, List.append_assoc] using hz₂
    obtain ⟨w₁, w₂, rfl, hw₁, hw₂⟩ := hMap3_split_after_false heq2
    have hw₁_eq : w₁ = [.sep] :=
      hMap3_injective (by simpa [hMap3_cons, hMap3_nil, hDict3] using hw₁)
    subst hw₁_eq
    have heq3 : hMap3 w₂ = [true] ++ [false] ++ b := by
      simpa [hDict3, List.append_assoc] using hw₂
    obtain ⟨y₁, y₂, rfl, hy₁, hy₂⟩ := hMap3_split_after_false heq3
    have hy₁_eq : y₁ = [.sep] :=
      hMap3_injective (by simpa [hMap3_cons, hMap3_nil, hDict3] using hy₁)
    subst hy₁_eq
    have hz' : z₁ ++ [.sep, .sep] ++ y₂ ∈ WordMonoid (taggedSourceCode I J) := by
      simpa [List.append_assoc] using hz
    obtain ⟨hleft, hright⟩ := wordMonoid_taggedSourceCode_split_at_aa hI_unm hJ_unm hI0 hJ0 hz'
    constructor
    · rw [wordMonoid_hMap3_iff]
      exact ⟨z₁ ++ [.sep], hleft, by simp [hMap3_append, hMap3_cons, hMap3_nil, hz₁, s_suf,
        List.append_assoc]⟩
    · rw [wordMonoid_hMap3_iff]
      exact ⟨[.sep] ++ y₂, hright, by simp [hMap3_cons, hy₂, t_pre]⟩
  obtain ⟨_, _, _, _, _, _, _, hcutQ, hcutP⟩ :=
    forced_boundary_const_and_cut_bounds hC F hQ_fac hP_fac hsplit
  have hs_eq : s_pre ++ s_suf = hDict3 .sep ++ F.Q_omitted ++ [false] ++ hDict3 .sep := by
    simp [s_pre, s_suf, List.append_assoc]
  have ht_eq : t_pre ++ t_suf = hDict3 .sep ++ F.P_omitted ++ [false] ++ hDict3 .sep := by
    simp [t_pre, t_suf, List.append_assoc]
  obtain ⟨u_mid_Q, hu_mid_Q⟩ := hMap3_exists_append_false F.Q_omitted
  obtain ⟨u_mid_P, hu_mid_P⟩ := hMap3_exists_append_false F.P_omitted
  refine ⟨?_, ?_, ?_⟩
  · -- Red clique bound
    intro R hR_lt hR_clique
    have hQb : 0 ≤ F.Q_bound := F.Q_bound_nonneg
    refine sum_norm_le_four_mul_of_nonempty_subsum_le R v D_Q (by positivity) ?_
    intro R' hR'_sub hR'_ne
    have hR'_lt : ∀ i ∈ R', i < n_lim := fun i hi => hR_lt i (hR'_sub hi)
    have hR'_clique : IsRedClique R' := hR_clique.subset hR'_sub
    let S : Finset (List Unit) := R'.image (fun i => List.replicate (n_lim - i) ())
    have hS_test : IsLeftTest redUnit S := by
      refine ⟨hR'_ne.image _, ?_, ?_⟩
      · intro w hw
        rcases Finset.mem_image.mp hw with ⟨i, hi, rfl⟩
        have hil : i < n_lim := hR'_lt i hi
        intro hnil
        have hlen := congrArg List.length hnil
        simp at hlen
        omega
      · intro w hw z hz hzw
        rcases Finset.mem_image.mp hw with ⟨i, hi, rfl⟩
        rcases Finset.mem_image.mp hzw with ⟨j, hj, hjeq⟩
        have hil : i < n_lim := hR'_lt i hi
        have hjl : j < n_lim := hR'_lt j hj
        have hlen := congrArg List.length hjeq
        simp only [List.length_append, List.length_replicate] at hlen
        have hz_pos : 0 < z.length := List.length_pos_iff.mpr hz
        have hji : j < i := by omega
        have hz_len : z.length = i - j := by omega
        rw [list_unit_eq_replicate z, hz_len]
        exact hR'_clique j hj i hi hji
    have hS_len : ∀ w ∈ S, w.length ≤ n_lim := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨i, _, rfl⟩
      simp only [List.length_replicate]
      omega
    let mS : ℕ := cliqueIndexPos indexUnit S
    let x : List Bool := List.replicate n_lim false ++ List.replicate (2 * mS) true
    have hx_len : x.length = n_lim + 2 * mS := by simp [x]
    have hx_bound := hcutQ x
    rw [hs_eq] at hx_bound
    have hx_sum : (∑ k : Fin x.length, F.Q (x.take k) *
        (wsChar (WordMonoid C) : WordSeries Bool ℂ) (x.drop k ++ (s_pre ++ s_suf))) =
        ∑ i ∈ R', v i := by
      have hterm : ∀ k : Fin x.length,
          F.Q (x.take k) *
            (wsChar (WordMonoid C) : WordSeries Bool ℂ) (x.drop k ++ (s_pre ++ s_suf)) =
          if k.1 < n_lim then
            if k.1 ∈ R' then v k.1 else 0
          else 0 := by
        intro k
        by_cases hk : k.1 < n_lim
        · rw [if_pos hk]
          have htake : x.take k.1 = List.replicate k.1 false := by
            change (List.replicate n_lim false ++ List.replicate (2 * mS) true).take k.1 =
              List.replicate k.1 false
            rw [List.take_append_of_le_length (by simp; omega), List.take_replicate, min_eq_left hk.le]
          have hdrop : x.drop k.1 = List.replicate (n_lim - k.1) false ++ List.replicate (2 * mS) true := by
            change (List.replicate n_lim false ++ List.replicate (2 * mS) true).drop k.1 =
              List.replicate (n_lim - k.1) false ++ List.replicate (2 * mS) true
            rw [List.drop_append_of_le_length (by simp; omega), List.drop_replicate]
          have hmem_iff : x.drop k.1 ++ (s_pre ++ s_suf) ∈ WordMonoid C ↔ k.1 ∈ R' := by
            have hexp : x.drop k.1 ++ (s_pre ++ s_suf) =
                hMap3 (liftSigma (List.replicate (n_lim - k.1) ()) ++
                  List.replicate mS .tag ++ [.sep] ++ u_mid_Q ++ [.sep]) := by
              rw [hdrop, hs_eq]
              simp only [hMap3_append, hMap3_liftSigma_replicate, hMap3_replicate_tag,
                hMap3_cons, hMap3_nil, List.append_nil]
              rw [hu_mid_Q]
              simp [List.append_assoc]
            rw [hexp, wordMonoid_hMap3_iff]
            constructor
            · rintro ⟨z, hz, hmap_z⟩
              have hz_eq : z = liftSigma (List.replicate (n_lim - k.1) ()) ++
                  List.replicate mS .tag ++ [.sep] ++ u_mid_Q ++ [.sep] :=
                hMap3_injective hmap_z
              rw [hz_eq] at hz
              have hi_mem : liftSigma (List.replicate (n_lim - k.1) ()) ++
                  List.replicate mS .tag ∈ I :=
                wordMonoid_taggedSourceCode_prefix_mem_I hI_unm hJ_unm hI0 hJ0
                  (unmarkedWords_append (liftSigma_mem_unmarkedWords _)
                    (replicate_tag_unmarked mS))
                  (by simpa [List.append_assoc] using hz)
              rcases hI hi_mem with hnil | ⟨S₀, u₀, hS₀, hu₀, heq_u₀⟩
              · exfalso
                have hlen := congrArg List.length hnil
                simp [mS, cliqueIndexPos] at hlen
              · obtain ⟨rfl, rfl⟩ := taggedI_unique_set hS_test hS₀ heq_u₀
                rcases Finset.mem_image.mp hu₀ with ⟨i, hiR', hrep⟩
                have hlen := congrArg List.length hrep
                simp only [List.length_replicate] at hlen
                have hi_lt : i < n_lim := hR'_lt i hiR'
                have hik : i = k.1 := by omega
                exact hik ▸ hiR'
            · intro hkR'
              refine ⟨liftSigma (List.replicate (n_lim - k.1) ()) ++
                List.replicate mS .tag ++ [.sep] ++ u_mid_Q ++ [.sep], ?_, rfl⟩
              have hi_mem : liftSigma (List.replicate (n_lim - k.1) ()) ++
                  List.replicate mS .tag ∈ I :=
                hI_mem S hS_test hS_len (List.replicate (n_lim - k.1) ())
                  (Finset.mem_image_of_mem _ hkR')
              simpa [List.append_assoc] using
                taggedSourceCode_sandwiched_mem_wordMonoid hI0 hJ0 _ hi_mem []
                  (nil_mem_wordMonoid _) [] hJ0 u_mid_Q
          rw [htake]
          by_cases hkR' : k.1 ∈ R'
          · rw [if_pos hkR', wsChar_mem (hmem_iff.mpr hkR'), mul_one]
          · rw [if_neg hkR', wsChar_not_mem (fun h => hkR' (hmem_iff.mp h)), mul_zero]
        · rw [if_neg hk]
          have hnot : x.drop k.1 ++ (s_pre ++ s_suf) ∉ WordMonoid C := by
            intro hmem
            rw [wordMonoid_hMap3_iff] at hmem
            rcases hmem with ⟨z, hz, hmap_z⟩
            have hk_ge : n_lim ≤ k.1 := Nat.le_of_not_lt hk
            have hrem_pos : 1 ≤ 2 * mS - (k.1 - n_lim) := by omega
            have hdrop : x.drop k.1 = List.replicate (2 * mS - (k.1 - n_lim)) true := by
              change (List.replicate n_lim false ++ List.replicate (2 * mS) true).drop k.1 =
                List.replicate (2 * mS - (k.1 - n_lim)) true
              rw [List.drop_append, List.drop_eq_nil_iff.mpr (by simp; exact hk_ge),
                List.nil_append, List.length_replicate, List.drop_replicate]
            rw [hdrop, hs_eq] at hmap_z
            have hpref : [true, true] <+: hMap3 z := by
              obtain ⟨r, hr⟩ : ∃ r, 2 * mS - (k.1 - n_lim) = r + 1 :=
                ⟨2 * mS - (k.1 - n_lim) - 1, by omega⟩
              rw [hr] at hmap_z
              cases r with
              | zero =>
                refine ⟨[false] ++ F.Q_omitted ++ [false] ++ hDict3 .sep, ?_⟩
                simpa [hDict3, List.append_assoc] using hmap_z.symm
              | succ r' =>
                refine ⟨List.replicate r' true ++ [true, false] ++ F.Q_omitted ++ [false] ++ hDict3 .sep, ?_⟩
                simpa [hDict3, List.replicate_succ, List.append_assoc] using hmap_z.symm
            have hz_tag : z.head? = some .tag := by
              cases z with
              | nil =>
                rcases hpref with ⟨s', hs'⟩
                simp [hMap3_nil] at hs'
              | cons a z' =>
                rw [hMap3_cons] at hpref
                rcases hpref with ⟨s', hs'⟩
                rcases a with ⟨⟩ | _ | _
                · simp [hDict3] at hs'
                · simp [hDict3] at hs'
                · rfl
            exact taggedI_head_ne_tag hI hz hz_tag
          rw [wsChar_not_mem hnot, mul_zero]
      rw [Finset.sum_congr rfl fun k _ => hterm k]
      rw [Fin.sum_univ_eq_sum_range (fun k => if k < n_lim then if k ∈ R' then v k else 0 else 0),
        hx_len, Finset.sum_range_add]
      have htail0 : ∑ k ∈ Finset.range (2 * mS),
          (if n_lim + k < n_lim then if n_lim + k ∈ R' then v (n_lim + k) else 0 else 0) = 0 := by
        refine Finset.sum_eq_zero fun k _ => ?_
        rw [if_neg (by omega)]
      rw [htail0, add_zero]
      have hhead : ∑ k ∈ Finset.range n_lim,
          (if k < n_lim then if k ∈ R' then v k else 0 else 0) =
          ∑ k ∈ Finset.range n_lim, if k ∈ R' then v k else 0 := by
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [if_pos (Finset.mem_range.mp hk)]
      rw [hhead, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext k
      simp only [Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
      exact hR'_lt k
    rw [← hx_sum]
    simpa only [C, s_pre, s_suf, List.append_assoc, D_Q] using hx_bound
  · -- Blue clique bound
    intro B hB_lt hB_clique
    have hPb : 0 ≤ F.P_bound := F.P_bound_nonneg
    refine sum_norm_le_four_mul_of_nonempty_subsum_le B u D_P (by positivity) ?_
    intro B' hB'_sub hB'_ne
    have hB'_lt : ∀ i ∈ B', i < n_lim := fun i hi => hB_lt i (hB'_sub hi)
    have hB'_clique : IsBlueClique B' := hB_clique.subset hB'_sub
    let T : Finset (List Unit) := B'.image (fun i => List.replicate (n_lim - i) ())
    have hT_test : IsRightTest redUnit T := by
      refine ⟨hB'_ne.image _, ?_, ?_⟩
      · intro w hw
        rcases Finset.mem_image.mp hw with ⟨i, hi, rfl⟩
        have hil : i < n_lim := hB'_lt i hi
        intro hnil
        have hlen := congrArg List.length hnil
        simp at hlen
        omega
      · intro w hw z hz hwz
        rcases Finset.mem_image.mp hw with ⟨i, hi, rfl⟩
        rcases Finset.mem_image.mp hwz with ⟨j, hj, hjeq⟩
        have hil : i < n_lim := hB'_lt i hi
        have hjl : j < n_lim := hB'_lt j hj
        have hlen := congrArg List.length hjeq
        simp only [List.length_append, List.length_replicate] at hlen
        have hz_pos : 0 < z.length := List.length_pos_iff.mpr hz
        have hji : j < i := by omega
        have hz_len : z.length = i - j := by omega
        rw [list_unit_eq_replicate z, hz_len]
        exact hB'_clique j hj i hi hji
    have hT_len : ∀ w ∈ T, w.length ≤ n_lim := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨i, _, rfl⟩
      simp only [List.length_replicate]
      omega
    let mT : ℕ := cliqueIndexPos indexUnit T
    let y : List Bool := List.replicate (2 * mT) true ++ List.replicate n_lim false
    have hy_len : y.length = 2 * mT + n_lim := by simp [y]
    have hy_bound := hcutP y
    rw [ht_eq] at hy_bound
    have hy_sum : (∑ k : Fin y.length,
        (wsChar (WordMonoid C) : WordSeries Bool ℂ) ((t_pre ++ t_suf) ++ y.take (k.val + 1)) *
          F.P (y.drop (k.val + 1))) =
        ∑ i ∈ B', u i := by
      have hterm : ∀ k : Fin y.length,
          (wsChar (WordMonoid C) : WordSeries Bool ℂ) ((t_pre ++ t_suf) ++ y.take (k.val + 1)) *
            F.P (y.drop (k.val + 1)) =
          if 2 * mT ≤ k.val then
            if n_lim - ((k.val + 1) - 2 * mT) ∈ B' then u (n_lim - ((k.val + 1) - 2 * mT)) else 0
          else 0 := by
        intro k
        by_cases hk : 2 * mT ≤ k.val
        · rw [if_pos hk]
          let l : ℕ := (k.val + 1) - 2 * mT
          change (wsChar (WordMonoid C) : WordSeries Bool ℂ) ((t_pre ++ t_suf) ++ y.take (k.val + 1)) *
              F.P (y.drop (k.val + 1)) =
            if n_lim - l ∈ B' then u (n_lim - l) else 0
          have hl_pos : 1 ≤ l := by omega
          have hl_le : l ≤ n_lim := by
            have : k.val < 2 * mT + n_lim := hy_len ▸ k.isLt
            omega
          have htake : y.take (k.val + 1) = List.replicate (2 * mT) true ++ List.replicate l false := by
            have hle : (List.replicate (2 * mT) true).length ≤ k.val + 1 := by simp; omega
            simp only [y, List.take_append, List.take_of_length_le hle, List.length_replicate]
            congr 1
            rw [List.take_replicate, min_eq_left hl_le]
          have hdrop : y.drop (k.val + 1) = List.replicate (n_lim - l) false := by
            have hle : (List.replicate (2 * mT) true).length ≤ k.val + 1 := by simp; omega
            simp only [y, List.drop_append, List.drop_of_length_le hle, List.nil_append,
              List.length_replicate, List.drop_replicate]
            rfl
          have hmem_iff : (t_pre ++ t_suf) ++ y.take (k.val + 1) ∈ WordMonoid C ↔
              n_lim - l ∈ B' := by
            have hexp : (t_pre ++ t_suf) ++ y.take (k.val + 1) =
                hMap3 ([.sep] ++ u_mid_P ++ [.sep] ++ List.replicate mT .tag ++
                  liftSigma (List.replicate l ())) := by
              rw [htake, ht_eq]
              simp only [hMap3_append, hMap3_cons, hMap3_nil, List.append_nil,
                hMap3_replicate_tag, hMap3_liftSigma_replicate]
              rw [hu_mid_P]
              simp [List.append_assoc]
            rw [hexp, wordMonoid_hMap3_iff]
            constructor
            · rintro ⟨z, hz, hmap_z⟩
              have hz_eq : z = [.sep] ++ u_mid_P ++ [.sep] ++ List.replicate mT .tag ++
                  liftSigma (List.replicate l ()) :=
                hMap3_injective hmap_z
              rw [hz_eq] at hz
              have hj_mem : List.replicate mT .tag ++ liftSigma (List.replicate l ()) ∈ J :=
                wordMonoid_taggedSourceCode_suffix_mem_J hI_unm hJ_unm hI0 hJ0
                  (z₁ := [.sep] ++ u_mid_P)
                  (unmarkedWords_append (replicate_tag_unmarked mT)
                    (liftSigma_mem_unmarkedWords _))
                  (by simpa [List.append_assoc] using hz)
              rcases hJ hj_mem with hnil | ⟨T₀, v₀, hT₀, hv₀, heq_v₀⟩
              · exfalso
                have hlen := congrArg List.length hnil
                simp [mT, cliqueIndexPos] at hlen
              · obtain ⟨rfl, rfl⟩ := taggedJ_unique_set hT_test hT₀ heq_v₀
                rcases Finset.mem_image.mp hv₀ with ⟨i, hiB', hrep⟩
                have hlen := congrArg List.length hrep
                simp only [List.length_replicate] at hlen
                have hi_lt : i < n_lim := hB'_lt i hiB'
                have hil : i = n_lim - l := by omega
                exact hil ▸ hiB'
            · intro hmemB'
              refine ⟨[.sep] ++ u_mid_P ++ [.sep] ++ List.replicate mT .tag ++
                liftSigma (List.replicate l ()), ?_, rfl⟩
              have hl_eq : l = n_lim - (n_lim - l) := by omega
              have hj_mem : List.replicate mT .tag ++ liftSigma (List.replicate l ()) ∈ J := by
                rw [hl_eq]
                exact hJ_mem T hT_test hT_len (List.replicate (n_lim - (n_lim - l)) ())
                  (Finset.mem_image_of_mem _ hmemB')
              simpa [List.append_assoc] using
                taggedSourceCode_sandwiched_mem_wordMonoid hI0 hJ0 [] hI0 []
                  (nil_mem_wordMonoid _) _ hj_mem u_mid_P
          rw [hdrop]
          by_cases hmemB' : n_lim - l ∈ B'
          · rw [if_pos hmemB', wsChar_mem (hmem_iff.mpr hmemB'), one_mul]
          · rw [if_neg hmemB', wsChar_not_mem (fun h => hmemB' (hmem_iff.mp h)), zero_mul]
        · rw [if_neg hk]
          have hnot : (t_pre ++ t_suf) ++ y.take (k.val + 1) ∉ WordMonoid C := by
            intro hmem
            rw [wordMonoid_hMap3_iff] at hmem
            rcases hmem with ⟨z, hz, hmap_z⟩
            have hk_lt : k.val + 1 ≤ 2 * mT := by omega
            have htake : y.take (k.val + 1) = List.replicate (k.val + 1) true := by
              change (List.replicate (2 * mT) true ++ List.replicate n_lim false).take (k.val + 1) =
                List.replicate (k.val + 1) true
              rw [List.take_append_of_le_length (by simp; exact hk_lt), List.take_replicate,
                min_eq_left hk_lt]
            rw [htake, ht_eq] at hmap_z
            have hmap_z' : hMap3 z =
                (hDict3 .sep ++ F.P_omitted) ++ [false] ++ hDict3 .sep ++
                  List.replicate (k.val + 1) true := by
              simpa [List.append_assoc] using hmap_z
            obtain ⟨k₀, z', hk₀, hz'⟩ :=
              hMap3_suffix_false_sep_replicate_tag (k.val + 1) (hDict3 .sep ++ F.P_omitted) z
                (by omega) hmap_z'
            rw [hz'] at hz
            have hj_mem : List.replicate k₀ .tag ∈ J :=
              wordMonoid_taggedSourceCode_suffix_mem_J hI_unm hJ_unm hI0 hJ0
                (replicate_tag_unmarked k₀) (by simpa [List.append_assoc] using hz)
            have hj_ne : List.replicate k₀ (TaggedLetter.tag : A3) ≠ [] := by
              intro h0
              have := congrArg List.length h0
              simp at this
              omega
            have hlast : (List.replicate k₀ (TaggedLetter.tag : A3)).getLast? = some .tag := by
              obtain ⟨m₀, hm₀⟩ : ∃ m₀, k₀ = m₀ + 1 := ⟨k₀ - 1, by omega⟩
              subst hm₀
              simp [List.getLast?_replicate]
            exact taggedJ_last_ne_tag hJ hj_mem hj_ne hlast
          rw [wsChar_not_mem hnot, zero_mul]
      rw [Finset.sum_congr rfl fun k _ => hterm k]
      rw [Fin.sum_univ_eq_sum_range (fun k =>
        if 2 * mT ≤ k then if n_lim - ((k + 1) - 2 * mT) ∈ B' then u (n_lim - ((k + 1) - 2 * mT)) else 0
        else 0), hy_len, Finset.sum_range_add]
      have hhead0 : ∑ k ∈ Finset.range (2 * mT),
          (if 2 * mT ≤ k then if n_lim - ((k + 1) - 2 * mT) ∈ B' then u (n_lim - ((k + 1) - 2 * mT)) else 0 else 0) = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        have hk' := Finset.mem_range.mp hk
        rw [if_neg (by omega)]
      rw [hhead0, zero_add]
      have htail : ∑ k ∈ Finset.range n_lim,
          (if 2 * mT ≤ 2 * mT + k then
            if n_lim - ((2 * mT + k + 1) - 2 * mT) ∈ B' then
              u (n_lim - ((2 * mT + k + 1) - 2 * mT))
            else 0
          else 0) = ∑ k ∈ Finset.range n_lim, if n_lim - 1 - k ∈ B' then u (n_lim - 1 - k) else 0 := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [if_pos (Nat.le_add_right _ _)]
        have hsub_eq : n_lim - (2 * mT + k + 1 - 2 * mT) = n_lim - 1 - k := by omega
        rw [hsub_eq]
      rw [htail]
      have hbij : (∑ k ∈ Finset.range n_lim, if n_lim - 1 - k ∈ B' then u (n_lim - 1 - k) else 0) =
          ∑ i ∈ Finset.range n_lim, if i ∈ B' then u i else 0 := by
        refine Finset.sum_bij (fun k _ => n_lim - 1 - k) ?_ ?_ ?_ ?_
        · intro k hk
          have hk' := Finset.mem_range.mp hk
          exact Finset.mem_range.mpr (by omega)
        · intro k₁ hk₁ k₂ hk₂ h
          have hk₁' := Finset.mem_range.mp hk₁
          have hk₂' := Finset.mem_range.mp hk₂
          omega
        · intro i hi
          have hi' := Finset.mem_range.mp hi
          refine ⟨n_lim - 1 - i, Finset.mem_range.mpr (by omega), by omega⟩
        · intro _ _
          rfl
      rw [hbij, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext i
      simp only [Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
      exact hB'_lt i
    rw [← hy_sum]
    simpa only [C, t_pre, t_suf, List.append_assoc, D_P] using hy_bound
  · -- Convolution identity
    intro n
    let w : List Bool := List.replicate n false
    have hinv := congrFun (wsChar_univ_eq_Q_mul_Wstar_mul_P hC F) w
    have hlhs : (wsChar (Set.univ : Set (List Bool)) : WordSeries Bool ℂ) w = 1 :=
      wsChar_mem (Set.mem_univ w)
    rw [hlhs] at hinv
    have hmid_zero : ∀ i j : ℕ, i ≤ j → j ≤ n →
        ((w.take j).drop i ∈ WordMonoid C ↔ i = j) := by
      intro i j hij hjn
      have hslice : (w.take j).drop i = List.replicate (j - i) false := by
        simp [w, List.take_replicate, min_eq_left hjn, List.drop_replicate]
      rw [hslice]
      constructor
      · intro hmem
        by_contra hne
        have hpos : 0 < j - i := by omega
        rw [wordMonoid_hMap3_iff] at hmem
        rcases hmem with ⟨z, ⟨ws, hws, rfl⟩, hmap_z⟩
        cases ws with
        | nil =>
          simp only [List.flatten_nil, hMap3_nil] at hmap_z
          have hlen := congrArg List.length hmap_z
          simp at hlen
          omega
        | cons c cs =>
          have hc := hws c (by simp)
          have hsep : TaggedLetter.sep ∈ c := taggedSourceCode_mem_has_sep c hc
          have htrue_in : true ∈ hMap3 (c :: cs).flatten := by
            rw [← hMap3_flatten, List.map_cons, List.flatten_cons]
            apply List.mem_append_left
            clear hmap_z hc hws
            induction c with
            | nil => simp at hsep
            | cons a c' ihc =>
              rw [hMap3_cons]
              rcases List.mem_cons.mp hsep with rfl | ha
              · exact List.mem_append_left _ (by simp [hDict3])
              · exact List.mem_append_right _ (ihc ha)
          rw [hmap_z] at htrue_in
          simp at htrue_in
      · rintro rfl
        simp [nil_mem_wordMonoid]
    rw [wsMul_apply] at hinv
    have hinner : ∀ j : Fin (n + 1),
        wsMul F.Q (wsChar (WordMonoid C)) (w.take j.1) * F.P (w.drop j.1) =
          v j.1 * u (n - j.1) := by
      intro j
      have hj_le : j.1 ≤ n := Nat.lt_succ_iff.mp j.2
      have htake_len : (w.take j.1).length = j.1 := by simp [w, hj_le]
      rw [wsMul_apply, Fin.sum_univ_eq_sum_range (fun i =>
        F.Q ((w.take j.1).take i) *
          (wsChar (WordMonoid C) : WordSeries Bool ℂ) ((w.take j.1).drop i)),
        htake_len, Finset.sum_range_succ]
      have hrest : ∑ i ∈ Finset.range j.1,
          F.Q ((w.take j.1).take i) *
            (wsChar (WordMonoid C) : WordSeries Bool ℂ) ((w.take j.1).drop i) = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        have hi_lt : i < j.1 := Finset.mem_range.mp hi
        have hnot : (w.take j.1).drop i ∉ WordMonoid C := by
          rw [hmid_zero i j.1 hi_lt.le hj_le]
          omega
        rw [wsChar_not_mem hnot, mul_zero]
      have hlast : F.Q ((w.take j.1).take j.1) *
          (wsChar (WordMonoid C) : WordSeries Bool ℂ) ((w.take j.1).drop j.1) =
          v j.1 := by
        have h1 : (w.take j.1).take j.1 = List.replicate j.1 false := by
          simp [w, List.take_replicate, hj_le]
        have h2 : (w.take j.1).drop j.1 = [] := by
          rw [List.drop_eq_nil_iff]
          omega
        rw [h1, h2, wsChar_mem (nil_mem_wordMonoid C), mul_one]
      rw [hrest, zero_add, hlast]
      have hdrop : w.drop j.1 = List.replicate (n - j.1) false := by
        simp [w, List.drop_replicate]
      rw [hdrop]
    have hsum_eq : (∑ j : Fin (w.length + 1),
        wsMul F.Q (wsChar (WordMonoid C)) (w.take j.1) * F.P (w.drop j.1)) =
        ∑ j ∈ Finset.range (n + 1), v j * u (n - j) := by
      have hwlen : w.length = n := by simp [w]
      rw [Fin.sum_univ_eq_sum_range (fun j =>
        wsMul F.Q (wsChar (WordMonoid C)) (w.take j) * F.P (w.drop j)), hwlen]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : j < n + 1 := Finset.mem_range.mp hj
      exact hinner ⟨j, hj'⟩
    rw [← hsum_eq]
    exact hinv.symm

/-- Unary clique bounds and convolution for `rotationBinaryCode` (all `n_lim`). -/
theorem unary_clique_bounds_and_convolution
    (F : BoundedThinComplexFactors Bool rotationBinaryCode) (n_lim : ℕ) :
    let D_Q : ℝ := 2 * (((hDict3 .sep ++ F.Q_omitted ++ [false] ++ hDict3 .sep).length + 1 : ℕ) : ℝ) * F.Q_bound
    let D_P : ℝ := 2 * (((hDict3 .sep ++ F.P_omitted ++ [false] ++ hDict3 .sep).length + 1 : ℕ) : ℝ) * F.P_bound
    let v : ℕ → ℂ := fun i => F.Q (List.replicate i false)
    let u : ℕ → ℂ := fun i => F.P (List.replicate i false)
    (∀ R : Finset ℕ, (∀ i ∈ R, i < n_lim) → IsRedClique R → ∑ i ∈ R, ‖v i‖ ≤ 4 * D_Q) ∧
    (∀ B : Finset ℕ, (∀ i ∈ B, i < n_lim) → IsBlueClique B → ∑ i ∈ B, ‖u i‖ ≤ 4 * D_P) ∧
    (∀ n : ℕ, ∑ i ∈ Finset.range (n + 1), v i * u (n - i) = 1) :=
  unary_clique_bounds_and_convolution_of_source
    Set.Subset.rfl Set.Subset.rfl (Or.inl rfl) (Or.inl rfl)
    rotationBinaryCode_isCode F n_lim
    (fun S hS _ w hw => Or.inr ⟨S, w, hS, hw, rfl⟩)
    (fun T hT _ w hw => Or.inr ⟨T, w, hT, hw, rfl⟩)

/-- Unary clique bounds and convolution for `rotationTruncBinaryCode N` on indices `< N`. -/
theorem unary_clique_bounds_and_convolution_trunc (N : ℕ)
    (F : BoundedThinComplexFactors Bool (rotationTruncBinaryCode N)) :
    let D_Q : ℝ := 2 * (((hDict3 .sep ++ F.Q_omitted ++ [false] ++ hDict3 .sep).length + 1 : ℕ) : ℝ) * F.Q_bound
    let D_P : ℝ := 2 * (((hDict3 .sep ++ F.P_omitted ++ [false] ++ hDict3 .sep).length + 1 : ℕ) : ℝ) * F.P_bound
    let v : ℕ → ℂ := fun i => F.Q (List.replicate i false)
    let u : ℕ → ℂ := fun i => F.P (List.replicate i false)
    (∀ R : Finset ℕ, (∀ i ∈ R, i < N) → IsRedClique R → ∑ i ∈ R, ‖v i‖ ≤ 4 * D_Q) ∧
    (∀ B : Finset ℕ, (∀ i ∈ B, i < N) → IsBlueClique B → ∑ i ∈ B, ‖u i‖ ≤ 4 * D_P) ∧
    (∀ n : ℕ, ∑ i ∈ Finset.range (n + 1), v i * u (n - i) = 1) :=
  unary_clique_bounds_and_convolution_of_source
    (taggedITrunc_subset_taggedI redUnit indexUnit N)
    (taggedJTrunc_subset_taggedJ redUnit indexUnit N)
    (Or.inl rfl) (Or.inl rfl)
    (rotationTruncBinaryCode_isCode N) F N
    (fun S hS hlen w hw => Or.inr ⟨S, w, hS, fun x hx => (hlen x hx).trans (Nat.le_succ N), hw, rfl⟩)
    (fun T hT hlen w hw => Or.inr ⟨T, w, hT, fun x hx => (hlen x hx).trans (Nat.le_succ N), hw, rfl⟩)

end ForcedBoundaryApplication

section CoveringShortArcs

theorem phi_sq : phi ^ 2 = 1 - phi := by
  unfold phi
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith

theorem phi_pos : 0 < phi := by
  unfold phi
  have h1 : (1 : ℝ) < Real.sqrt 5 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

theorem phi_lt_one : phi < 1 := by
  unfold phi
  have h3 : Real.sqrt 5 < 3 := by
    have hsq : (3 : ℝ) = Real.sqrt 9 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsq]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

theorem fib_error (j : ℕ) (hj : 1 ≤ j) :
    (Nat.fib j : ℝ) * phi - (Nat.fib (j - 1) : ℝ) = (-1 : ℝ) ^ (j - 1) * phi ^ j := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases k with _ | _ | k
    · simp
    · rw [Nat.fib_two, Nat.fib_one]
      norm_num
      linarith [phi_sq]
    · have ih1 := ih (k + 1) (by omega) (by omega)
      simp only [Nat.add_sub_cancel] at ih1 ⊢
      have hfib : (Nat.fib (k + 3) : ℝ) = (Nat.fib (k + 2) : ℝ) + (Nat.fib (k + 1) : ℝ) := by
        exact_mod_cast (by rw [Nat.fib_add_two, add_comm] :
          Nat.fib (k + 3) = Nat.fib (k + 2) + Nat.fib (k + 1))
      change (Nat.fib (k + 3) : ℝ) * phi - (Nat.fib (k + 2) : ℝ) =
        (-1 : ℝ) ^ (k + 2) * phi ^ (k + 3)
      rw [hfib]
      have hphi1 : phi - 1 = -phi ^ 2 := by
        have := phi_sq
        linarith
      calc ((Nat.fib (k + 2) : ℝ) + (Nat.fib (k + 1) : ℝ)) * phi - (Nat.fib (k + 2) : ℝ)
          = (Nat.fib (k + 2) : ℝ) * (phi - 1) + (Nat.fib (k + 1) : ℝ) * phi := by ring
        _ = -phi * ((Nat.fib (k + 2) : ℝ) * phi - (Nat.fib (k + 1) : ℝ)) := by
            rw [hphi1]
            ring
        _ = -phi * ((-1 : ℝ) ^ (k + 1) * phi ^ (k + 2)) := by rw [ih1]
        _ = (-1 : ℝ) ^ (k + 2) * phi ^ (k + 3) := by
            rw [pow_succ (-1 : ℝ) (k + 1), pow_succ phi (k + 2)]
            ring

theorem fib_le_three_mul (j : ℕ) (hj : 3 ≤ j) :
    Nat.fib j ≤ 3 * Nat.fib (j - 2) := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 3 := ⟨j - 3, by omega⟩
  rw [show k + 3 - 2 = k + 1 by omega]
  have h1 : Nat.fib (k + 3) = Nat.fib (k + 1) + Nat.fib (k + 2) := Nat.fib_add_two
  have h2 : Nat.fib (k + 2) = Nat.fib k + Nat.fib (k + 1) := Nat.fib_add_two
  have h3 : Nat.fib k ≤ Nat.fib (k + 1) := Nat.fib_mono (Nat.le_succ k)
  omega

private theorem fib_binet_mul_sqrt5 (j : ℕ) :
    Real.sqrt 5 * (Nat.fib j : ℝ) = (phi + 1) ^ j - (-phi) ^ j := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rcases j with _ | _ | j
    · simp
    · rw [Nat.fib_one, Nat.cast_one, mul_one, pow_one, pow_one]
      unfold phi
      ring
    · have ih0 := ih j (by omega)
      have ih1 := ih (j + 1) (by omega)
      have hfib : (Nat.fib (j + 2) : ℝ) = (Nat.fib j : ℝ) + (Nat.fib (j + 1) : ℝ) := by
        exact_mod_cast Nat.fib_add_two
      have hα : (phi + 1) ^ 2 = (phi + 1) + 1 := by
        have := phi_sq
        linarith
      have hβ : (-phi) ^ 2 = (-phi) + 1 := by
        have := phi_sq
        linarith
      change Real.sqrt 5 * (Nat.fib (j + 2) : ℝ) = (phi + 1) ^ (j + 2) - (-phi) ^ (j + 2)
      rw [hfib, mul_add, ih0, ih1]
      have hp1 : (phi + 1) ^ (j + 2) = (phi + 1) ^ j * (phi + 1) ^ 2 := by ring
      have hp2 : (-phi) ^ (j + 2) = (-phi) ^ j * (-phi) ^ 2 := by ring
      have hq1 : (phi + 1) ^ (j + 1) = (phi + 1) ^ j * (phi + 1) := by ring
      have hq2 : (-phi) ^ (j + 1) = (-phi) ^ j * (-phi) := by ring
      rw [hp1, hp2, hq1, hq2, hα, hβ]
      ring

theorem fib_mul_phi_pow_lt_half (j : ℕ) (hj : 3 ≤ j) :
    (Nat.fib j : ℝ) * phi ^ j < 1 / 2 := by
  have h5_pos : (0 : ℝ) < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hbinet := fib_binet_mul_sqrt5 j
  have hprod : (phi + 1) * phi = 1 := by
    have := phi_sq
    linarith
  have hmul : Real.sqrt 5 * ((Nat.fib j : ℝ) * phi ^ j) = 1 - (-phi ^ 2) ^ j := by
    calc Real.sqrt 5 * ((Nat.fib j : ℝ) * phi ^ j)
        = (Real.sqrt 5 * (Nat.fib j : ℝ)) * phi ^ j := by ring
      _ = ((phi + 1) ^ j - (-phi) ^ j) * phi ^ j := by rw [hbinet]
      _ = ((phi + 1) * phi) ^ j - (-phi * phi) ^ j := by
          rw [sub_mul, ← mul_pow, ← mul_pow]
      _ = 1 - (-phi ^ 2) ^ j := by
          rw [hprod, one_pow]
          congr 2
          ring
  have hphi2_pos : 0 ≤ phi ^ 2 := by positivity
  have hphi2_lt : phi ^ 2 < 1 := pow_lt_one₀ phi_pos.le phi_lt_one (by norm_num)
  have hpow_le : phi ^ (2 * j) ≤ phi ^ 6 := by
    calc phi ^ (2 * j) = (phi ^ 2) ^ j := pow_mul phi 2 j
      _ ≤ (phi ^ 2) ^ 3 := pow_le_pow_of_le_one hphi2_pos hphi2_lt.le hj
      _ = phi ^ 6 := by ring
  have hneg_pow : -phi ^ 6 ≤ (-phi ^ 2) ^ j := by
    rw [neg_pow]
    rcases neg_one_pow_eq_or ℝ j with h1 | h1
    · rw [h1, one_mul, ← pow_mul]
      have hpos : 0 ≤ phi ^ (2 * j) := pow_nonneg phi_pos.le _
      have h6 : 0 ≤ phi ^ 6 := pow_nonneg phi_pos.le _
      linarith
    · rw [h1, ← pow_mul]
      linarith
  have hbound : 1 - (-phi ^ 2) ^ j ≤ 1 + phi ^ 6 := by linarith
  have hphi6 : phi ^ 6 = 9 - 4 * Real.sqrt 5 := by
    have h2 : phi ^ 2 = (3 - Real.sqrt 5) / 2 := by
      have := phi_sq
      unfold phi at this ⊢
      linarith
    have h4 : phi ^ 4 = (7 - 3 * Real.sqrt 5) / 2 := by
      have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
      calc phi ^ 4 = (phi ^ 2) ^ 2 := by ring
        _ = ((3 - Real.sqrt 5) / 2) ^ 2 := by rw [h2]
        _ = (9 - 6 * Real.sqrt 5 + Real.sqrt 5 ^ 2) / 4 := by ring
        _ = (7 - 3 * Real.sqrt 5) / 2 := by rw [h5]; ring
    have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    calc phi ^ 6 = phi ^ 4 * phi ^ 2 := by ring
      _ = ((7 - 3 * Real.sqrt 5) / 2) * ((3 - Real.sqrt 5) / 2) := by rw [h4, h2]
      _ = (21 - 16 * Real.sqrt 5 + 3 * Real.sqrt 5 ^ 2) / 4 := by ring
      _ = 9 - 4 * Real.sqrt 5 := by rw [h5]; ring
  have hnum : 2 * (1 + phi ^ 6) < Real.sqrt 5 := by
    rw [hphi6]
    have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have h400 : (20 : ℝ) < 9 * Real.sqrt 5 := by nlinarith
    linarith
  nlinarith

private lemma fib_ge_self_sub_one (j : ℕ) : j ≤ Nat.fib (j + 1) := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rcases j with _ | _ | j
    · simp
    · simp
    · change j + 2 ≤ Nat.fib (j + 3)
      rcases j with _ | j
      · decide
      · have h1 : j + 1 ≤ Nat.fib ((j + 1) + 1) := ih (j + 1) (by omega)
        have h2 : 2 ≤ Nat.fib ((j + 1) + 2) := by
          have : Nat.fib 3 ≤ Nat.fib ((j + 1) + 2) := Nat.fib_mono (by omega)
          exact le_trans (by decide : 2 ≤ Nat.fib 3) this
        have hadd : Nat.fib ((j + 1) + 3) = Nat.fib ((j + 1) + 1) + Nat.fib ((j + 1) + 2) :=
          Nat.fib_add_two
        change (j + 1) + 2 ≤ Nat.fib ((j + 1) + 3)
        omega

private lemma choose_fib_denom (X : ℝ) (hX : 3 < X) (p₀ : ℕ) (hp₀ : p₀ = 1 ∨ p₀ = 2) :
    ∃ j : ℕ, 5 ≤ j ∧ j % 2 = p₀ % 2 ∧
      X ≤ (Nat.fib j : ℝ) ∧ (Nat.fib j : ℝ) < 3 * X := by
  have hex : ∃ t : ℕ, X ≤ (Nat.fib (2 * t + p₀) : ℝ) := by
    obtain ⟨N, hN⟩ := exists_nat_ge X
    refine ⟨N + 1, ?_⟩
    have h1 : N + 1 ≤ 2 * (N + 1) + p₀ - 1 := by omega
    have h2 : 2 * (N + 1) + p₀ - 1 ≤ Nat.fib (2 * (N + 1) + p₀) := by
      have := fib_ge_self_sub_one (2 * (N + 1) + p₀ - 1)
      rwa [show 2 * (N + 1) + p₀ - 1 + 1 = 2 * (N + 1) + p₀ by omega] at this
    have hle : (N : ℝ) ≤ (Nat.fib (2 * (N + 1) + p₀) : ℝ) := by exact_mod_cast (by omega : N ≤ _)
    exact hN.trans hle
  classical
  let t : ℕ := Nat.find hex
  have ht_spec : X ≤ (Nat.fib (2 * t + p₀) : ℝ) := Nat.find_spec hex
  have ht_ge_two : 2 ≤ t := by
    by_contra hlt
    have ht_le : t ≤ 1 := by omega
    have hfib_le : Nat.fib (2 * t + p₀) ≤ Nat.fib 4 := Nat.fib_mono (by omega)
    have hfib4 : Nat.fib 4 = 3 := by decide
    have hle3 : (Nat.fib (2 * t + p₀) : ℝ) ≤ 3 := by exact_mod_cast (hfib_le.trans_eq hfib4)
    linarith
  let j : ℕ := 2 * t + p₀
  have hj5 : 5 ≤ j := by omega
  have hmod : j % 2 = p₀ % 2 := by omega
  have hj_prev : (Nat.fib (j - 2) : ℝ) < X := by
    have hprev_lt : t - 1 < t := by omega
    have hnot := Nat.find_min hex hprev_lt
    have heq : 2 * (t - 1) + p₀ = j - 2 := by omega
    rw [heq] at hnot
    exact lt_of_not_ge hnot
  have hfib_le : (Nat.fib j : ℝ) ≤ 3 * (Nat.fib (j - 2) : ℝ) := by
    exact_mod_cast fib_le_three_mul j (by omega)
  refine ⟨j, hj5, hmod, ht_spec, lt_of_le_of_lt hfib_le (by linarith)⟩

/-- Unified angle function: `sign = 1` gives `{k * φ}`, `sign = -1` gives `{-k * φ}`. -/
noncomputable def angleOf (sign : ℝ) (k : ℕ) : ℝ :=
  Int.fract (sign * (k : ℝ) * phi)

theorem angleOf_one (k : ℕ) : angleOf 1 k = rotAngle k := by
  simp [angleOf, rotAngle]

theorem angleOf_neg_one (k : ℕ) : angleOf (-1) k = reflAngle k := by
  simp [angleOf, reflAngle]

private lemma isRedDiff_of_angleOf_diff {sign : ℝ} (hsign : sign = 1 ∨ sign = -1)
    {k₁ k₂ : ℕ} (hk : k₁ < k₂)
    (hdiff : 0 < angleOf sign k₂ - angleOf sign k₁ ∧ angleOf sign k₂ - angleOf sign k₁ < 1 / 2) :
    isRedDiff (k₂ - k₁) = decide (sign = 1) := by
  classical
  have hk_cast : ((k₂ - k₁ : ℕ) : ℝ) = (k₂ : ℝ) - (k₁ : ℝ) := by
    exact_mod_cast Nat.cast_sub hk.le
  rcases hsign with rfl | rfl
  · simp only [decide_true]
    have h1 : (k₁ : ℝ) * phi = ↑⌊(k₁ : ℝ) * phi⌋ + angleOf 1 k₁ := by
      rw [angleOf_one, rotAngle, Int.fract]
      ring
    have h2 : (k₂ : ℝ) * phi = ↑⌊(k₂ : ℝ) * phi⌋ + angleOf 1 k₂ := by
      rw [angleOf_one, rotAngle, Int.fract]
      ring
    have hsub : ((k₂ - k₁ : ℕ) : ℝ) * phi =
        ↑(⌊(k₂ : ℝ) * phi⌋ - ⌊(k₁ : ℝ) * phi⌋) + (angleOf 1 k₂ - angleOf 1 k₁) := by
      rw [hk_cast]
      push_cast
      linarith
    have hfract : rotAngle (k₂ - k₁) = angleOf 1 k₂ - angleOf 1 k₁ := by
      unfold rotAngle
      rw [hsub, Int.fract_intCast_add]
      exact Int.fract_eq_self.mpr ⟨hdiff.1.le, by linarith [hdiff.2]⟩
    simp only [isRedDiff, redUnit, List.length_replicate, decide_eq_true_eq]
    rw [hfract]
    exact hdiff.2
  · simp only [show (-1 : ℝ) = 1 ↔ False by norm_num, decide_false]
    have h1 : -(k₁ : ℝ) * phi = ↑⌊-(k₁ : ℝ) * phi⌋ + angleOf (-1) k₁ := by
      rw [angleOf_neg_one, reflAngle, Int.fract]
      ring
    have h2 : -(k₂ : ℝ) * phi = ↑⌊-(k₂ : ℝ) * phi⌋ + angleOf (-1) k₂ := by
      rw [angleOf_neg_one, reflAngle, Int.fract]
      ring
    have hsub : ((k₂ - k₁ : ℕ) : ℝ) * phi =
        ↑(⌊-(k₁ : ℝ) * phi⌋ - ⌊-(k₂ : ℝ) * phi⌋ - 1) +
          (1 - (angleOf (-1) k₂ - angleOf (-1) k₁)) := by
      rw [hk_cast]
      push_cast
      linarith
    have hfract : rotAngle (k₂ - k₁) = 1 - (angleOf (-1) k₂ - angleOf (-1) k₁) := by
      unfold rotAngle
      rw [hsub, Int.fract_intCast_add]
      exact Int.fract_eq_self.mpr ⟨by linarith [hdiff.2], by linarith [hdiff.1]⟩
    simp only [isRedDiff, redUnit, List.length_replicate, decide_eq_false_iff_not, not_lt]
    rw [hfract]
    linarith [hdiff.2]

/-- Number of `1/q`-separated points in `[a, b)` is at most `q * (b - a) + 1`. -/
private lemma card_separated_le {S : Finset ℝ} {q : ℕ} (hq : 0 < q) {a b : ℝ} (hab : a ≤ b)
    (hmem : ∀ x ∈ S, a ≤ x ∧ x < b)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → (1 : ℝ) / q ≤ |x - y|) :
    (S.card : ℝ) ≤ (q : ℝ) * (b - a) + 1 := by
  let f : ℝ → ℕ := fun x => Nat.floor ((q : ℝ) * (x - a))
  have hfinj : Set.InjOn f S := by
    intro x hx y hy hxy
    by_contra hne
    have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq
    have hx_nonneg : 0 ≤ (q : ℝ) * (x - a) := mul_nonneg hq_pos.le (sub_nonneg.mpr (hmem x hx).1)
    have hy_nonneg : 0 ≤ (q : ℝ) * (y - a) := mul_nonneg hq_pos.le (sub_nonneg.mpr (hmem y hy).1)
    have hdiff_ge : (1 : ℝ) ≤ |(q : ℝ) * (x - a) - (q : ℝ) * (y - a)| := by
      calc (1 : ℝ) = (q : ℝ) * ((1 : ℝ) / q) := by field_simp
        _ ≤ (q : ℝ) * |x - y| := mul_le_mul_of_nonneg_left (hsep x hx y hy hne) hq_pos.le
        _ = |(q : ℝ) * (x - a) - (q : ℝ) * (y - a)| := by
            rw [show (q : ℝ) * (x - a) - (q : ℝ) * (y - a) = (q : ℝ) * (x - y) by ring,
              abs_mul, abs_of_pos hq_pos]
    have hlt_one : |(q : ℝ) * (x - a) - (q : ℝ) * (y - a)| < 1 := by
      have hx1 : (Nat.floor ((q : ℝ) * (x - a)) : ℝ) ≤ (q : ℝ) * (x - a) := Nat.floor_le hx_nonneg
      have hx2 := Nat.lt_floor_add_one ((q : ℝ) * (x - a))
      have hy1 : (Nat.floor ((q : ℝ) * (y - a)) : ℝ) ≤ (q : ℝ) * (y - a) := Nat.floor_le hy_nonneg
      have hy2 := Nat.lt_floor_add_one ((q : ℝ) * (y - a))
      change Nat.floor ((q : ℝ) * (x - a)) = Nat.floor ((q : ℝ) * (y - a)) at hxy
      rw [hxy] at hx1 hx2
      rw [abs_sub_lt_iff]
      constructor <;> linarith
    linarith
  have hsub : S.image f ⊆ Finset.range (Nat.floor ((q : ℝ) * (b - a)) + 1) := by
    intro n hn
    rcases Finset.mem_image.mp hn with ⟨x, hx, rfl⟩
    rw [Finset.mem_range, Nat.lt_succ_iff]
    apply Nat.floor_mono
    have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right (hmem x hx).2.le a) hq_pos.le
  have hcard : S.card ≤ Nat.floor ((q : ℝ) * (b - a)) + 1 := by
    calc S.card = (S.image f).card := (Finset.card_image_of_injOn hfinj).symm
      _ ≤ (Finset.range (Nat.floor ((q : ℝ) * (b - a)) + 1)).card := Finset.card_le_card hsub
      _ = Nat.floor ((q : ℝ) * (b - a)) + 1 := Finset.card_range _
  have hfloor : (Nat.floor ((q : ℝ) * (b - a)) : ℝ) ≤ (q : ℝ) * (b - a) :=
    Nat.floor_le (mul_nonneg (Nat.cast_nonneg q) (sub_nonneg.mpr hab))
  have hcard_real : (S.card : ℝ) ≤ (Nat.floor ((q : ℝ) * (b - a)) : ℝ) + 1 := by
    exact_mod_cast hcard
  linarith

/-- Arc cover lemma (§A.2): for `m ≥ 5`, `D = 2^m`, `D⁻¹ ≤ w ≤ 1/4`, and any arc `[α, β)` of
length `β - α ≤ w`, the indices in `[D, 2D)` whose `angleOf sign k` lies in `[α, β)` can be
covered by at most `12 * √(w * D)` cliques of the specified color (`sign = 1` red, `sign = -1` blue). -/
theorem arc_cover_cliques {m : ℕ} (hm : 5 ≤ m) {w α β sign : ℝ}
    (hsign : sign = 1 ∨ sign = -1)
    (hw_lo : ((2 ^ m : ℕ) : ℝ)⁻¹ ≤ w) (hw_hi : w ≤ 1 / 4)
    (hαβ : α ≤ β) (hlen : β - α ≤ w) :
    let D := 2 ^ m
    let S_arc := (Finset.Ico D (2 * D)).filter (fun k => α ≤ angleOf sign k ∧ angleOf sign k < β)
    ∃ 𝒞 : Finset (Finset ℕ),
      (∀ R ∈ 𝒞, R ⊆ S_arc ∧
        (∀ i ∈ R, ∀ j ∈ R, i < j → isRedDiff (j - i) = decide (sign = 1))) ∧
      S_arc ⊆ 𝒞.biUnion id ∧
      (𝒞.card : ℝ) ≤ 12 * Real.sqrt (w * (D : ℝ)) := by
  intro D S_arc
  have hD_ge32 : 32 ≤ D := by
    calc 32 = 2 ^ 5 := by decide
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm
  have hD_pos : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
  have hw_pos : 0 < w := lt_of_lt_of_le (inv_pos.mpr hD_pos) hw_lo
  have hDw_ge : 128 ≤ (D : ℝ) / w := by
    have h1 : 4 * (D : ℝ) ≤ (D : ℝ) / w := by
      rw [le_div_iff₀ hw_pos]
      nlinarith
    have h2 : (128 : ℝ) ≤ 4 * (D : ℝ) := by
      have : (32 : ℝ) ≤ D := by exact_mod_cast hD_ge32
      linarith
    linarith
  let X : ℝ := Real.sqrt ((D : ℝ) / w)
  have hX_gt : 3 < X := by
    have hsq : (3 : ℝ) = Real.sqrt 9 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsq]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  let p₀ : ℕ := if sign = 1 then 1 else 2
  have hp₀ : p₀ = 1 ∨ p₀ = 2 := by by_cases h : sign = 1 <;> simp [p₀, h]
  obtain ⟨j, hj5, hj_mod, hj_ge, hj_lt⟩ := choose_fib_denom X hX_gt p₀ hp₀
  let q : ℕ := Nat.fib j
  let p : ℕ := Nat.fib (j - 1)
  have hq_pos : 0 < q := Nat.fib_pos.mpr (by omega)
  have hq_real_pos : (0 : ℝ) < q := by exact_mod_cast hq_pos
  have hq_ge : X ≤ q := hj_ge
  have hq_lt : (q : ℝ) < 3 * X := hj_lt
  let δ : ℝ := phi ^ j
  have hδ_pos : 0 < δ := pow_pos phi_pos j
  have hsign_pow : (-1 : ℝ) ^ (j - 1) = sign := by
    rcases hsign with rfl | rfl
    · have hj_odd : j % 2 = 1 := by simpa [p₀] using hj_mod
      obtain ⟨t, ht⟩ : ∃ t, j - 1 = 2 * t := ⟨(j - 1) / 2, by omega⟩
      rw [ht, pow_mul]
      norm_num
    · have hne1 : (-1 : ℝ) ≠ 1 := by norm_num
      have hp0 : p₀ = 2 := if_neg hne1
      have hj_even : j % 2 = 0 := by simpa [hp0] using hj_mod
      obtain ⟨t, ht⟩ : ∃ t, j - 1 = 2 * t + 1 := ⟨(j - 2) / 2, by omega⟩
      rw [ht, pow_add, pow_mul]
      norm_num
  have herr : sign * ((q : ℝ) * phi - (p : ℝ)) = δ := by
    have hfe := fib_error j (by omega)
    change (q : ℝ) * phi - (p : ℝ) = (-1 : ℝ) ^ (j - 1) * δ at hfe
    rw [hfe, hsign_pow, ← mul_assoc]
    rcases hsign with rfl | rfl <;> ring
  have hqδ_lt : (q : ℝ) * δ < 1 / 2 := fib_mul_phi_pow_lt_half j (by omega)
  have hδ_lt : δ < 1 / (2 * (q : ℝ)) := by
    rw [lt_div_iff₀ (by positivity)]
    linarith
  have hD_div_q2 : (D : ℝ) / (2 * (q : ℝ) ^ 2) ≤ w / 2 := by
    have hX_sq : X ^ 2 = (D : ℝ) / w := Real.sq_sqrt (div_nonneg hD_pos.le hw_pos.le)
    have hq_sq : (D : ℝ) / w ≤ (q : ℝ) ^ 2 := by
      rw [← hX_sq]
      exact pow_le_pow_left₀ (by positivity) hq_ge 2
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (D : ℝ) ≤ (q : ℝ) ^ 2 * w := (div_le_iff₀ hw_pos).mp hq_sq
    linarith
  let sgnInt : ℤ := if sign = 1 then 1 else -1
  have hsgnInt : (sgnInt : ℝ) = sign := by
    have hne1 : (-1 : ℝ) ≠ 1 := by norm_num
    rcases hsign with rfl | rfl
    · simp [sgnInt]
    · simp [sgnInt, hne1]
  let C_r : ℕ → Finset ℕ := fun r => S_arc.filter (fun k => (k - D) % q = r)
  let R_hit : Finset ℕ := (Finset.range q).filter (fun r => (C_r r).Nonempty)
  let 𝒞 : Finset (Finset ℕ) := R_hit.image C_r
  refine ⟨𝒞, ?_, ?_, ?_⟩
  · -- Every R ∈ 𝒞 is a clique inside S_arc
    intro R hR
    rcases Finset.mem_image.mp hR with ⟨r, _, rfl⟩
    refine ⟨Finset.filter_subset _ _, ?_⟩
    intro k₁ hk₁ k₂ hk₂ hk₁₂
    have hk₁_arc := (Finset.mem_filter.mp hk₁).1
    have hk₂_arc := (Finset.mem_filter.mp hk₂).1
    have hk₁_mod := (Finset.mem_filter.mp hk₁).2
    have hk₂_mod := (Finset.mem_filter.mp hk₂).2
    have hk₁_Ico := Finset.mem_Ico.mp (Finset.mem_filter.mp hk₁_arc).1
    have hk₂_Ico := Finset.mem_Ico.mp (Finset.mem_filter.mp hk₂_arc).1
    have hmod_eq : (k₂ - D) % q = (k₁ - D) % q := hk₂_mod.trans hk₁_mod.symm
    have hdvd : q ∣ (k₂ - k₁) := by
      have hsub : k₂ - k₁ = (k₂ - D) - (k₁ - D) := by omega
      rw [hsub]
      exact (Nat.modEq_iff_dvd' (by omega)).mp hmod_eq.symm
    rcases hdvd with ⟨t, ht⟩
    have ht_pos : 1 ≤ t := by
      by_contra h0
      have ht0 : t = 0 := by omega
      rw [ht0, mul_zero] at ht
      omega
    have ht_lt : (t : ℝ) < (D : ℝ) / (q : ℝ) := by
      rw [lt_div_iff₀ hq_real_pos]
      have h1 : t * q < D := by rw [mul_comm, ← ht]; omega
      exact_mod_cast h1
    have htδ_pos : 0 < (t : ℝ) * δ := mul_pos (by exact_mod_cast ht_pos) hδ_pos
    have htδ_lt : (t : ℝ) * δ < 1 / 2 := by
      have h1 : (t : ℝ) * δ < ((D : ℝ) / (q : ℝ)) * (1 / (2 * (q : ℝ))) :=
        mul_lt_mul ht_lt hδ_lt.le hδ_pos (div_nonneg hD_pos.le hq_real_pos.le)
      have h2 : ((D : ℝ) / (q : ℝ)) * (1 / (2 * (q : ℝ))) = (D : ℝ) / (2 * (q : ℝ) ^ 2) := by
        ring
      have h3 : w / 2 ≤ 1 / 8 := by linarith
      linarith
    have hk_cast : ((k₂ - k₁ : ℕ) : ℝ) = (q : ℝ) * (t : ℝ) := by exact_mod_cast ht
    classical
    rcases hsign with rfl | rfl
    · simp only [decide_true, isRedDiff, redUnit, List.length_replicate, decide_eq_true_eq]
      have herr1 : (q : ℝ) * phi = (p : ℝ) + δ := by linarith [herr]
      have hprod1 : ((k₂ - k₁ : ℕ) : ℝ) * phi = ↑((t : ℤ) * (p : ℤ)) + (t : ℝ) * δ := by
        rw [hk_cast]
        push_cast
        calc (q : ℝ) * (t : ℝ) * phi = (t : ℝ) * ((q : ℝ) * phi) := by ring
          _ = (t : ℝ) * ((p : ℝ) + δ) := by rw [herr1]
          _ = (t : ℝ) * (p : ℝ) + (t : ℝ) * δ := by ring
      have hrot : rotAngle (k₂ - k₁) = (t : ℝ) * δ := by
        unfold rotAngle
        rw [hprod1, Int.fract_intCast_add]
        exact Int.fract_eq_self.mpr ⟨htδ_pos.le, by linarith⟩
      rw [hrot]
      exact htδ_lt
    · simp only [show (-1 : ℝ) = 1 ↔ False by norm_num, decide_false, isRedDiff, redUnit,
        List.length_replicate, decide_eq_false_iff_not, not_lt]
      have herr2 : (q : ℝ) * phi = (p : ℝ) - δ := by linarith [herr]
      have hprod2 : ((k₂ - k₁ : ℕ) : ℝ) * phi =
          ↑((t : ℤ) * (p : ℤ) - 1) + (1 - (t : ℝ) * δ) := by
        rw [hk_cast]
        push_cast
        calc (q : ℝ) * (t : ℝ) * phi = (t : ℝ) * ((q : ℝ) * phi) := by ring
          _ = (t : ℝ) * ((p : ℝ) - δ) := by rw [herr2]
          _ = ((t : ℝ) * (p : ℝ) - 1) + (1 - (t : ℝ) * δ) := by ring
      have hrot : rotAngle (k₂ - k₁) = 1 - (t : ℝ) * δ := by
        unfold rotAngle
        rw [hprod2, Int.fract_intCast_add]
        exact Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
      rw [hrot]
      linarith
  · -- Coverage of S_arc
    intro k hk
    have hk_Ico := Finset.mem_Ico.mp (Finset.mem_filter.mp hk).1
    refine Finset.mem_biUnion.mpr ⟨C_r ((k - D) % q), ?_, ?_⟩
    · refine Finset.mem_image_of_mem _ ?_
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hq_pos), ⟨k, ?_⟩⟩
      exact Finset.mem_filter.mpr ⟨hk, rfl⟩
    · exact Finset.mem_filter.mpr ⟨hk, rfl⟩
  · -- Cardinality bound `𝒞.card ≤ 12 * √(w * D)`
    let g : ℕ → ℝ := fun r =>
      Int.fract (angleOf sign D + (r : ℝ) * (sign * (p : ℝ)) / (q : ℝ))
    have hg_mem : ∀ r, 0 ≤ g r ∧ g r < 1 := fun r => ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    have hg_sep : ∀ r₁ ∈ Finset.range q, ∀ r₂ ∈ Finset.range q, r₁ ≠ r₂ →
        (1 : ℝ) / q ≤ |g r₁ - g r₂| := by
      intro r₁ hr₁ r₂ hr₂ hne
      have hr₁' := Finset.mem_range.mp hr₁
      have hr₂' := Finset.mem_range.mp hr₂
      let N : ℤ := ((r₁ : ℤ) - (r₂ : ℤ)) * (sgnInt * (p : ℤ)) -
        (q : ℤ) * (⌊angleOf sign D + (r₁ : ℝ) * (sign * (p : ℝ)) / (q : ℝ)⌋ -
          ⌊angleOf sign D + (r₂ : ℝ) * (sign * (p : ℝ)) / (q : ℝ)⌋)
      have hN_eq : g r₁ - g r₂ = (N : ℝ) / (q : ℝ) := by
        simp only [g, Int.fract, N]
        push_cast
        rw [hsgnInt]
        field_simp
        ring
      have hN_ne : N ≠ 0 := by
        intro hN0
        have hdvd_prod : (q : ℤ) ∣ ((r₁ : ℤ) - (r₂ : ℤ)) * (sgnInt * (p : ℤ)) := by
          refine ⟨⌊angleOf sign D + (r₁ : ℝ) * (sign * (p : ℝ)) / (q : ℝ)⌋ -
            ⌊angleOf sign D + (r₂ : ℝ) * (sign * (p : ℝ)) / (q : ℝ)⌋, ?_⟩
          linarith [hN0]
        have hcop_pq : Nat.Coprime p q := by
          have h := Nat.fib_coprime_fib_succ (j - 1)
          rwa [show (j - 1) + 1 = j by omega] at h
        have hcop_int : IsCoprime (q : ℤ) (sgnInt * (p : ℤ)) := by
          have hc : IsCoprime (q : ℤ) (p : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop_pq.symm
          rcases hsign with rfl | rfl
          · simp only [sgnInt, ↓reduceIte, one_mul]
            exact hc
          · have hne1 : (-1 : ℝ) ≠ 1 := by norm_num
            simp only [sgnInt, if_neg hne1]
            rw [neg_one_mul]
            exact hc.neg_right
        have hdvd_diff : (q : ℤ) ∣ (r₁ : ℤ) - (r₂ : ℤ) :=
          hcop_int.dvd_of_dvd_mul_right hdvd_prod
        have hnat_dvd : q ∣ ((r₁ : ℤ) - (r₂ : ℤ)).natAbs :=
          Int.natCast_dvd.mp hdvd_diff
        have hpos_diff : 0 < ((r₁ : ℤ) - (r₂ : ℤ)).natAbs := by omega
        have hle_diff : q ≤ ((r₁ : ℤ) - (r₂ : ℤ)).natAbs := Nat.le_of_dvd hpos_diff hnat_dvd
        omega
      have hN_abs : (1 : ℝ) ≤ |(N : ℝ)| := by
        have h1 : (1 : ℤ) ≤ |N| := Int.one_le_abs hN_ne
        exact_mod_cast h1
      rw [hN_eq, abs_div, abs_of_pos hq_real_pos]
      exact div_le_div_of_nonneg_right hN_abs hq_real_pos.le
    have hg_inj : Set.InjOn g R_hit := by
      intro r₁ hr₁ r₂ hr₂ h
      by_contra hne
      have hsep1 := hg_sep r₁ (Finset.mem_filter.mp hr₁).1 r₂ (Finset.mem_filter.mp hr₂).1 hne
      rw [h, sub_self, abs_zero] at hsep1
      have hpos : (0 : ℝ) < 1 / (q : ℝ) := div_pos one_pos hq_real_pos
      linarith
    have hg_loc : ∀ r ∈ R_hit,
        (α - w / 2 - 1 / (2 * (q : ℝ)) < g r ∧ g r < β) ∨
        (1 + α - w / 2 - 1 / (2 * (q : ℝ)) < g r ∧ g r < 1 + β) := by
      intro r hr
      have hr_lt : r < q := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
      obtain ⟨k, hk⟩ := (Finset.mem_filter.mp hr).2
      have hk_arc := (Finset.mem_filter.mp hk).1
      have hk_mod := (Finset.mem_filter.mp hk).2
      have hk_Ico := Finset.mem_Ico.mp (Finset.mem_filter.mp hk_arc).1
      have hk_ang := (Finset.mem_filter.mp hk_arc).2
      have hk_split : k - D = q * ((k - D) / q) + r := by
        rw [← hk_mod]
        exact (Nat.div_add_mod (k - D) q).symm
      let t : ℕ := (k - D) / q
      have hcomm : q * t = t * q := mul_comm q t
      have hk_split' : k - D = t * q + r := by
        rw [← hcomm]
        exact hk_split
      have hk_eq : k = D + r + t * q := by omega
      let η : ℝ := (r : ℝ) * δ / (q : ℝ) + (t : ℝ) * δ
      have hη_nonneg : 0 ≤ η := by positivity
      have hη_lt : η < 1 / (2 * (q : ℝ)) + w / 2 := by
        have hr_bound : (r : ℝ) * δ / (q : ℝ) < 1 / (2 * (q : ℝ)) := by
          have hr_real : (r : ℝ) < q := by exact_mod_cast hr_lt
          calc (r : ℝ) * δ / (q : ℝ) < (q : ℝ) * δ / (q : ℝ) := by
                apply div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hr_real hδ_pos) hq_real_pos
            _ = δ := by field_simp
            _ < 1 / (2 * (q : ℝ)) := hδ_lt
        have ht_bound : (t : ℝ) * δ ≤ w / 2 := by
          have ht_le : (t : ℝ) ≤ (D : ℝ) / (q : ℝ) := by
            rw [le_div_iff₀ hq_real_pos]
            have : t * q ≤ D := by omega
            exact_mod_cast this
          calc (t : ℝ) * δ ≤ ((D : ℝ) / (q : ℝ)) * (1 / (2 * (q : ℝ))) :=
                mul_le_mul ht_le hδ_lt.le hδ_pos.le (div_nonneg hD_pos.le hq_real_pos.le)
            _ = (D : ℝ) / (2 * (q : ℝ) ^ 2) := by ring
            _ ≤ w / 2 := hD_div_q2
        linarith
      have hη_lt_one : η < 1 := by
        have hq5 : (5 : ℝ) ≤ q := by
          have h1 : 5 ≤ Nat.fib 5 := by decide
          have h2 : 5 ≤ q := h1.trans (Nat.fib_mono hj5)
          exact_mod_cast h2
        have hq_inv : 1 / (2 * (q : ℝ)) ≤ 1 / 10 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith
        linarith
      have hangle_k : angleOf sign k = Int.fract (g r + η) := by
        have hphi_split : sign * phi = sign * (p : ℝ) / (q : ℝ) + δ / (q : ℝ) := by
          have : sign * (q : ℝ) * phi = sign * (p : ℝ) + δ := by linarith [herr]
          field_simp
          linarith
        have hk_real : (k : ℝ) = (D : ℝ) + (r : ℝ) + (t : ℝ) * (q : ℝ) := by exact_mod_cast hk_eq
        have hD_split : sign * (D : ℝ) * phi = ↑⌊sign * (D : ℝ) * phi⌋ + angleOf sign D := by
          rw [angleOf, Int.fract]
          ring
        have hg_split : angleOf sign D + (r : ℝ) * (sign * (p : ℝ)) / (q : ℝ) =
            ↑⌊angleOf sign D + (r : ℝ) * (sign * (p : ℝ)) / (q : ℝ)⌋ + g r := by
          dsimp only [g]
          rw [Int.fract]
          ring
        have hq_phi : sign * ((q : ℝ) * phi) = sign * (p : ℝ) + δ := by linarith [herr]
        have h1 : sign * (k : ℝ) * phi =
            ↑(⌊sign * (D : ℝ) * phi⌋ + (t : ℤ) * (sgnInt * (p : ℤ)) +
              ⌊angleOf sign D + (r : ℝ) * (sign * (p : ℝ)) / (q : ℝ)⌋) +
              (g r + η) := by
          calc sign * (k : ℝ) * phi
              = sign * (D : ℝ) * phi + (r : ℝ) * (sign * phi) +
                  (t : ℝ) * (sign * ((q : ℝ) * phi)) := by
                  rw [hk_real]; ring
            _ = (↑⌊sign * (D : ℝ) * phi⌋ + angleOf sign D) +
                  (r : ℝ) * (sign * (p : ℝ) / (q : ℝ) + δ / (q : ℝ)) +
                  (t : ℝ) * (sign * (p : ℝ) + δ) := by
                  conv_lhs => rw [hD_split, hphi_split, hq_phi]
            _ = ↑⌊sign * (D : ℝ) * phi⌋ + (t : ℝ) * (sign * (p : ℝ)) +
                  (angleOf sign D + (r : ℝ) * (sign * (p : ℝ)) / (q : ℝ)) +
                  ((r : ℝ) * δ / (q : ℝ) + (t : ℝ) * δ) := by ring
            _ = ↑⌊sign * (D : ℝ) * phi⌋ + (t : ℝ) * ((sgnInt : ℝ) * (p : ℝ)) +
                  (↑⌊angleOf sign D + (r : ℝ) * (sign * (p : ℝ)) / (q : ℝ)⌋ + g r) + η := by
                  have hterm : (t : ℝ) * (sign * (p : ℝ)) = (t : ℝ) * ((sgnInt : ℝ) * (p : ℝ)) := by
                    rw [hsgnInt]
                  conv_lhs => rw [hterm, hg_split]
            _ = _ := by push_cast; ring
        unfold angleOf
        rw [h1, Int.fract_intCast_add]
      by_cases hlt1 : g r + η < 1
      · have hfr : Int.fract (g r + η) = g r + η :=
          Int.fract_eq_self.mpr ⟨by linarith [(hg_mem r).1], hlt1⟩
        rw [hangle_k, hfr] at hk_ang
        left
        constructor <;> linarith
      · have hge1 : 1 ≤ g r + η := le_of_not_gt hlt1
        have hlt2 : g r + η < 2 := by linarith [(hg_mem r).2]
        have h_lo : 0 ≤ g r + η - 1 := sub_nonneg.mpr hge1
        have h_hi : g r + η - 1 < 1 := sub_lt_iff_lt_add.mpr (by linarith)
        have hfr : Int.fract (g r + η) = g r + η - 1 := by
          have hadd : g r + η = ((1 : ℤ) : ℝ) + (g r + η - 1) := by norm_num
          conv_lhs => rw [hadd, Int.fract_intCast_add]
          exact Int.fract_eq_self.mpr ⟨h_lo, h_hi⟩
        rw [hangle_k, hfr] at hk_ang
        right
        constructor <;> linarith
    let G₁ : Finset ℝ := (R_hit.image g).filter (fun y =>
      α - w / 2 - 1 / (2 * (q : ℝ)) < y ∧ y < β)
    let G₂ : Finset ℝ := (R_hit.image g).filter (fun y =>
      1 + α - w / 2 - 1 / (2 * (q : ℝ)) < y ∧ y < 1 + β)
    have hG_sub : R_hit.image g ⊆ G₁ ∪ G₂ := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨r, hr, rfl⟩
      rcases hg_loc r hr with h1 | h2
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hy, h1⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hy, h2⟩)
    let a₁ : ℝ := α - w / 2 - 1 / (2 * (q : ℝ))
    have hq_inv_nonneg : 0 ≤ 1 / (2 * (q : ℝ)) := by positivity
    have ha₁_le : a₁ ≤ β := by simp only [a₁]; linarith
    have hG₁_card : (G₁.card : ℝ) ≤ (q : ℝ) * (β - a₁) + 1 := by
      refine card_separated_le hq_pos ha₁_le
        (fun y hy => by
          have hy' := (Finset.mem_filter.mp hy).2
          exact ⟨hy'.1.le, hy'.2⟩)
        (fun x hx y hy hne => by
          rcases Finset.mem_image.mp (Finset.mem_filter.mp hx).1 with ⟨r₁, hr₁, rfl⟩
          rcases Finset.mem_image.mp (Finset.mem_filter.mp hy).1 with ⟨r₂, hr₂, rfl⟩
          exact hg_sep r₁ (Finset.mem_filter.mp hr₁).1 r₂ (Finset.mem_filter.mp hr₂).1
            (fun h => hne (by rw [h])))
    have hG₂_card : (G₂.card : ℝ) ≤ (q : ℝ) * ((1 + β) - (1 + a₁)) + 1 := by
      refine card_separated_le hq_pos (by linarith)
        (fun y hy => by
          have hy' := (Finset.mem_filter.mp hy).2
          exact ⟨by simp only [a₁]; linarith [hy'.1], hy'.2⟩)
        (fun x hx y hy hne => by
          rcases Finset.mem_image.mp (Finset.mem_filter.mp hx).1 with ⟨r₁, hr₁, rfl⟩
          rcases Finset.mem_image.mp (Finset.mem_filter.mp hy).1 with ⟨r₂, hr₂, rfl⟩
          exact hg_sep r₁ (Finset.mem_filter.mp hr₁).1 r₂ (Finset.mem_filter.mp hr₂).1
            (fun h => hne (by rw [h])))
    have hcard_le_sum : 𝒞.card ≤ G₁.card + G₂.card := by
      calc 𝒞.card ≤ R_hit.card := Finset.card_image_le
        _ = (R_hit.image g).card := (Finset.card_image_of_injOn hg_inj).symm
        _ ≤ (G₁ ∪ G₂).card := Finset.card_le_card hG_sub
        _ ≤ G₁.card + G₂.card := Finset.card_union_le _ _
    have hlen_bound : (q : ℝ) * (β - a₁) ≤ (q : ℝ) * ((3 / 2) * w) + 1 / 2 := by
      have h1 : β - a₁ ≤ (3 / 2) * w + 1 / (2 * (q : ℝ)) := by
        simp only [a₁]
        linarith
      calc (q : ℝ) * (β - a₁) ≤ (q : ℝ) * ((3 / 2) * w + 1 / (2 * (q : ℝ))) :=
            mul_le_mul_of_nonneg_left h1 hq_real_pos.le
        _ = (q : ℝ) * ((3 / 2) * w) + 1 / 2 := by field_simp
    have hqw : (q : ℝ) * w < 3 * Real.sqrt (w * (D : ℝ)) := by
      have hXw : X * w = Real.sqrt (w * (D : ℝ)) := by
        calc X * w = Real.sqrt ((D : ℝ) / w) * Real.sqrt (w ^ 2) := by
              rw [Real.sqrt_sq hw_pos.le]
          _ = Real.sqrt (((D : ℝ) / w) * w ^ 2) := (Real.sqrt_mul (by positivity) _).symm
          _ = Real.sqrt (w * (D : ℝ)) := by
              congr 1
              field_simp
      calc (q : ℝ) * w < (3 * X) * w := mul_lt_mul_of_pos_right hq_lt hw_pos
        _ = 3 * Real.sqrt (w * (D : ℝ)) := by rw [mul_assoc, hXw]
    have h1_le_sqrt : 1 ≤ Real.sqrt (w * (D : ℝ)) := by
      rw [← Real.sqrt_one]
      apply Real.sqrt_le_sqrt
      have := mul_le_mul_of_nonneg_right hw_lo hD_pos.le
      rwa [inv_mul_cancel₀ hD_pos.ne'] at this
    calc (𝒞.card : ℝ) ≤ (G₁.card : ℝ) + (G₂.card : ℝ) := by exact_mod_cast hcard_le_sum
      _ ≤ ((q : ℝ) * (β - a₁) + 1) + ((q : ℝ) * ((1 + β) - (1 + a₁)) + 1) :=
          add_le_add hG₁_card hG₂_card
      _ = 2 * ((q : ℝ) * (β - a₁)) + 2 := by ring
      _ ≤ 2 * ((q : ℝ) * ((3 / 2) * w) + 1 / 2) + 2 := by linarith
      _ = 3 * ((q : ℝ) * w) + 3 := by ring
      _ ≤ 3 * (3 * Real.sqrt (w * (D : ℝ))) + 3 * Real.sqrt (w * (D : ℝ)) := by linarith
      _ = 12 * Real.sqrt (w * (D : ℝ)) := by ring

end CoveringShortArcs

section DyadicBandBound

/-- Band `m` weight for a nonnegative sequence `wt : ℕ → ℝ` at scale `2^{-m/2}`. -/
noncomputable def bandWeight (wt : ℕ → ℝ) (m : ℕ) : ℝ :=
  (Real.sqrt ((2 ^ m : ℕ) : ℝ))⁻¹ * ∑ k ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)), wt k

/-- Half-circle band weight over `{k ∈ [2^m, 2^{m+1}) | h ≤ angleOf sign k < h + 1/2}`. -/
noncomputable def halfBandWeight (wt : ℕ → ℝ) (sign h : ℝ) (m : ℕ) : ℝ :=
  (Real.sqrt ((2 ^ m : ℕ) : ℝ))⁻¹ *
    ∑ k ∈ (Finset.Ico (2 ^ m) (2 ^ (m + 1))).filter
      (fun k => h ≤ angleOf sign k ∧ angleOf sign k < h + 1 / 2), wt k

private lemma halfBandWeight_nonneg {wt : ℕ → ℝ} (hwt : ∀ k, 0 ≤ wt k) (sign h : ℝ) (m : ℕ) :
    0 ≤ halfBandWeight wt sign h m := by
  unfold halfBandWeight
  have hsum : 0 ≤ ∑ k ∈ (Finset.Ico (2 ^ m) (2 ^ (m + 1))).filter
      (fun k => h ≤ angleOf sign k ∧ angleOf sign k < h + 1 / 2), wt k :=
    Finset.sum_nonneg fun k _ => hwt k
  positivity

private lemma bandWeight_eq_add_half {wt : ℕ → ℝ} (sign : ℝ) (m : ℕ) :
    bandWeight wt m = halfBandWeight wt sign 0 m + halfBandWeight wt sign (1 / 2) m := by
  unfold bandWeight halfBandWeight
  rw [← mul_add]
  congr 1
  have hdisj : Disjoint
      ((Finset.Ico (2 ^ m) (2 ^ (m + 1))).filter
        (fun k => (0 : ℝ) ≤ angleOf sign k ∧ angleOf sign k < 0 + 1 / 2))
      ((Finset.Ico (2 ^ m) (2 ^ (m + 1))).filter
        (fun k => (1 / 2 : ℝ) ≤ angleOf sign k ∧ angleOf sign k < 1 / 2 + 1 / 2)) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    have h1 := (Finset.mem_filter.mp hk1).2.2
    have h2 := (Finset.mem_filter.mp hk2).2.1
    linarith
  have hunion :
      (Finset.Ico (2 ^ m) (2 ^ (m + 1))).filter
          (fun k => (0 : ℝ) ≤ angleOf sign k ∧ angleOf sign k < 0 + 1 / 2) ∪
        (Finset.Ico (2 ^ m) (2 ^ (m + 1))).filter
          (fun k => (1 / 2 : ℝ) ≤ angleOf sign k ∧ angleOf sign k < 1 / 2 + 1 / 2) =
      Finset.Ico (2 ^ m) (2 ^ (m + 1)) := by
    ext k
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hk, _⟩ | ⟨hk, _⟩) <;> exact hk
    · intro hk
      have h0 : 0 ≤ angleOf sign k := Int.fract_nonneg _
      have h1 : angleOf sign k < 1 := Int.fract_lt_one _
      by_cases hlt : angleOf sign k < 1 / 2
      · left; exact ⟨hk, h0, by linarith⟩
      · right; exact ⟨hk, not_lt.mp hlt, by linarith⟩
  rw [← Finset.sum_union hdisj, hunion]

private lemma grid_hit_count_ge {K : ℕ} (hK : 0 < K) {h θ s w : ℝ}
    (hθ_lo : h ≤ θ) (hθ_hi : θ < h + 1 / 2)
    (hs_nonneg : 0 ≤ s) (hsw_le : s + w ≤ 1 / 4)
    (hw_lo : ((K : ℝ))⁻¹ ≤ w) :
    3 * (K : ℝ) * w ≤
      (((Finset.univ : Finset (Fin (3 * K))).filter
        (fun t => (h - 1 / 4) + (t.1 : ℝ) / (4 * (K : ℝ)) + s ≤ θ ∧
          θ < (h - 1 / 4) + (t.1 : ℝ) / (4 * (K : ℝ)) + s + w)).card : ℝ) := by
  let G : ℝ := 4 * (K : ℝ)
  have hK_pos : (0 : ℝ) < K := by exact_mod_cast hK
  have hG_pos : 0 < G := by positivity
  let α : ℝ := θ - s - w
  let β : ℝ := θ - s
  let A : ℝ := G * (α - (h - 1 / 4))
  let B : ℝ := G * (β - (h - 1 / 4))
  have hA_nonneg : 0 ≤ A := by
    have hα : h - 1 / 4 ≤ α := by simp only [α]; linarith
    exact mul_nonneg hG_pos.le (sub_nonneg.mpr hα)
  have hB_lt : B < 3 * (K : ℝ) := by
    have hβ : β - (h - 1 / 4) < 3 / 4 := by simp only [β]; linarith
    calc B = G * (β - (h - 1 / 4)) := rfl
      _ < G * (3 / 4) := mul_lt_mul_of_pos_left hβ hG_pos
      _ = 3 * (K : ℝ) := by simp only [G]; ring
  have hw_pos : 0 < w := lt_of_lt_of_le (inv_pos.mpr hK_pos) hw_lo
  have hAB : A ≤ B := by
    have hαβ : α ≤ β := by simp only [α, β]; linarith
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right hαβ _) hG_pos.le
  have hB_nonneg : 0 ≤ B := hA_nonneg.trans hAB
  let a₀ : ℕ := Nat.floor A
  let b₀ : ℕ := Nat.floor B
  have ha₀_le_b₀ : a₀ ≤ b₀ := Nat.floor_mono hAB
  have hb₀_lt : b₀ < 3 * K := by
    have : (b₀ : ℝ) < ((3 * K : ℕ) : ℝ) := by
      calc (b₀ : ℝ) ≤ B := Nat.floor_le hB_nonneg
        _ < 3 * (K : ℝ) := hB_lt
        _ = ((3 * K : ℕ) : ℝ) := by push_cast; ring
    exact_mod_cast this
  let Fset := (Finset.univ : Finset (Fin (3 * K))).filter
    (fun t => (h - 1 / 4) + (t.1 : ℝ) / G + s ≤ θ ∧
      θ < (h - 1 / 4) + (t.1 : ℝ) / G + s + w)
  let emb : Finset.Ioc a₀ b₀ → Fin (3 * K) := fun n =>
    ⟨n.1, (Finset.mem_Ioc.mp n.2).2.trans_lt hb₀_lt⟩
  have hemb_inj : Function.Injective emb := by
    intro x y hxy
    exact Subtype.ext (congrArg Fin.val hxy)
  have hemb_mem : ∀ n : Finset.Ioc a₀ b₀, emb n ∈ Fset := by
    intro ⟨n, hn⟩
    obtain ⟨han, hnb⟩ := Finset.mem_Ioc.mp hn
    have hA_lt : A < (n : ℝ) := (Nat.floor_lt hA_nonneg).mp han
    have hn_le_B : (n : ℝ) ≤ B := Nat.le_floor_iff hB_nonneg |>.mp hnb
    have h_lo : α < (h - 1 / 4) + (n : ℝ) / G := by
      have h1 : G * (α - (h - 1 / 4)) < G * ((n : ℝ) / G) := by
        calc G * (α - (h - 1 / 4)) = A := rfl
          _ < (n : ℝ) := hA_lt
          _ = G * ((n : ℝ) / G) := by field_simp
      have h2 := lt_of_mul_lt_mul_left h1 hG_pos.le
      linarith
    have h_hi : (h - 1 / 4) + (n : ℝ) / G ≤ β := by
      have h1 : G * ((n : ℝ) / G) ≤ G * (β - (h - 1 / 4)) := by
        calc G * ((n : ℝ) / G) = (n : ℝ) := by field_simp
          _ ≤ B := hn_le_B
          _ = G * (β - (h - 1 / 4)) := rfl
      have h2 := le_of_mul_le_mul_left h1 hG_pos
      linarith
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    change (h - 1 / 4) + (n : ℝ) / G + s ≤ θ ∧ θ < (h - 1 / 4) + (n : ℝ) / G + s + w
    simp only [α, β] at h_lo h_hi
    constructor <;> linarith
  have hcard_le : (Finset.Ioc a₀ b₀).card ≤ Fset.card := by
    let S_img := (Finset.Ioc a₀ b₀).attach.image emb
    have hS_sub : S_img ⊆ Fset := by
      intro t ht
      rcases Finset.mem_image.mp ht with ⟨n, _, rfl⟩
      exact hemb_mem n
    calc (Finset.Ioc a₀ b₀).card = (Finset.Ioc a₀ b₀).attach.card := (Finset.card_attach).symm
      _ = S_img.card := (Finset.card_image_of_injective _ hemb_inj).symm
      _ ≤ Fset.card := Finset.card_le_card hS_sub
  have hIoc_card : (Finset.Ioc a₀ b₀).card = b₀ - a₀ := Nat.card_Ioc a₀ b₀
  have hdiff_ge : 3 * (K : ℝ) * w ≤ ((b₀ - a₀ : ℕ) : ℝ) := by
    have h1 : B - 1 < (b₀ : ℝ) := by linarith [Nat.lt_floor_add_one B]
    have h2 : (a₀ : ℝ) ≤ A := Nat.floor_le hA_nonneg
    have hsub : ((b₀ - a₀ : ℕ) : ℝ) = (b₀ : ℝ) - (a₀ : ℝ) := Nat.cast_sub ha₀_le_b₀
    have hBA : B - A = 4 * (K : ℝ) * w := by
      simp only [A, B, α, β, G]
      ring
    have hKw : 1 ≤ (K : ℝ) * w := by
      have := mul_le_mul_of_nonneg_left hw_lo hK_pos.le
      rwa [mul_inv_cancel₀ hK_pos.ne'] at this
    linarith
  have hcard_real : ((b₀ - a₀ : ℕ) : ℝ) ≤ (Fset.card : ℝ) := by
    rw [← hIoc_card]
    exact_mod_cast hcard_le
  exact hdiff_ge.trans hcard_real

private lemma sum_inv_pow_two_ge5_le (M : ℕ) :
    ∑ m ∈ Finset.Icc 5 M, ((2 ^ m : ℕ) : ℝ)⁻¹ ≤ 1 / 16 := by
  have hbound : ∀ n : ℕ, ∑ k ∈ Finset.range n, (2⁻¹ : ℝ) ^ k ≤ 2 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ']
      simp only [pow_zero]
      have hmul : (∑ k ∈ Finset.range n, (2⁻¹ : ℝ) ^ (k + 1)) =
          (2⁻¹ : ℝ) * ∑ k ∈ Finset.range n, (2⁻¹ : ℝ) ^ k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring
      rw [hmul]
      linarith
  by_cases hM : M < 5
  · have hemp : Finset.Icc 5 M = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]
    norm_num
  · have hM5 : 5 ≤ M := by omega
    have hsum_eq : ∑ m ∈ Finset.Icc 5 M, ((2 ^ m : ℕ) : ℝ)⁻¹ =
        (2⁻¹ : ℝ) ^ 5 * ∑ k ∈ Finset.range (M + 1 - 5), (2⁻¹ : ℝ) ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun m _ => m - 5) ?_ ?_ ?_ ?_
      · intro m hm
        have hm' := Finset.mem_Icc.mp hm
        exact Finset.mem_range.mpr (by omega)
      · intro m₁ hm₁ m₂ hm₂ h
        have hm₁' := Finset.mem_Icc.mp hm₁
        have hm₂' := Finset.mem_Icc.mp hm₂
        omega
      · intro k hk
        have hk' := Finset.mem_range.mp hk
        refine ⟨k + 5, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro m hm
        have hm' := Finset.mem_Icc.mp hm
        have hadd : m = 5 + (m - 5) := by omega
        push_cast
        conv_lhs => rw [hadd, pow_add, mul_inv]
        rw [inv_pow, inv_pow]
    rw [hsum_eq]
    have h2 := hbound (M + 1 - 5)
    linarith

private lemma sum_biUnion_id_le (𝒞 : Finset (Finset ℕ)) (wt : ℕ → ℝ) (hwt : ∀ k, 0 ≤ wt k) :
    ∑ k ∈ 𝒞.biUnion id, wt k ≤ ∑ R ∈ 𝒞, ∑ k ∈ R, wt k := by
  induction 𝒞 using Finset.induction_on with
  | empty => simp
  | @insert R 𝒞' hR ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hR]
    have hunion := Finset.sum_union_inter (s₁ := R) (s₂ := 𝒞'.biUnion id) (f := wt)
    have hinter : 0 ≤ ∑ k ∈ R ∩ 𝒞'.biUnion id, wt k :=
      Finset.sum_nonneg fun k _ => hwt k
    change (∑ k ∈ R ∪ 𝒞'.biUnion id, wt k) ≤ (∑ k ∈ R, wt k) + ∑ R' ∈ 𝒞', ∑ k ∈ R', wt k
    linarith

private lemma dyadic_band_grid_core
    {wt : ℕ → ℝ} (hwt : ∀ k, 0 ≤ wt k)
    {sign : ℝ} (hsign : sign = 1 ∨ sign = -1)
    {K_bound : ℝ} (_hK_nonneg : 0 ≤ K_bound)
    (M : ℕ) (_hM : 5 ≤ M)
    (hclique : ∀ S : Finset ℕ, (∀ k ∈ S, k < 2 ^ (M + 1)) →
      (∀ i ∈ S, ∀ j ∈ S, i < j → isRedDiff (j - i) = decide (sign = 1)) →
      ∑ k ∈ S, wt k ≤ K_bound)
    (h : ℝ) (a : ℕ → ℝ) (ha_nonneg : ∀ m, 0 ≤ a m)
    (ha_eq : ∀ m, Real.sqrt ((2 ^ m : ℕ) : ℝ) * a m =
      ∑ k ∈ (Finset.Ico (2 ^ m) (2 ^ (m + 1))).filter
        (fun k => h ≤ angleOf sign k ∧ angleOf sign k < h + 1 / 2), wt k)
    (R_ret : Finset ℕ) (hR_sub : R_ret ⊆ Finset.Icc 5 M)
    (E₀ E₁ : ℝ) (hE₀_pos : 0 < E₀) (hE₁_pos : 0 < E₁)
    (hE₁_eq : E₁ = ∑ m ∈ R_ret, (a m) ^ 2)
    (hE₁_le : E₁ ≤ E₀)
    (hR_lo : ∀ m ∈ R_ret, 4 * ((2 ^ m : ℕ) : ℝ)⁻¹ * E₀ ≤ (a m) ^ 2) :
    E₁ ≤ 576 * K_bound ^ 2 := by
  have hE₀_ne : E₀ ≠ 0 := hE₀_pos.ne'
  have hE₁_ne : E₁ ≠ 0 := hE₁_pos.ne'
  let w : ℕ → ℝ := fun m => (a m) ^ 2 / (4 * E₁)
  have hw_sum : ∑ m ∈ R_ret, w m = 1 / 4 := by
    simp only [w, div_eq_mul_inv, ← Finset.sum_mul, ← hE₁_eq]
    calc E₁ * (4 * E₁)⁻¹ = (E₁ * E₁⁻¹) / 4 := by ring
      _ = 1 / 4 := by rw [mul_inv_cancel₀ hE₁_ne]
  have hw_bounds : ∀ m ∈ R_ret, ((2 ^ m : ℕ) : ℝ)⁻¹ ≤ w m ∧ w m ≤ 1 / 4 := by
    intro m hm
    have hlo : 4 * ((2 ^ m : ℕ) : ℝ)⁻¹ * E₀ ≤ (a m) ^ 2 := hR_lo m hm
    constructor
    · have h1 : ((2 ^ m : ℕ) : ℝ)⁻¹ = (4 * ((2 ^ m : ℕ) : ℝ)⁻¹ * E₀) / (4 * E₀) := by
        calc ((2 ^ m : ℕ) : ℝ)⁻¹ = ((2 ^ m : ℕ) : ℝ)⁻¹ * (4 / 4) * (E₀ / E₀) := by
              rw [div_self (by norm_num), div_self hE₀_ne, mul_one, mul_one]
          _ = (4 * ((2 ^ m : ℕ) : ℝ)⁻¹ * E₀) / (4 * E₀) := by ring
      calc ((2 ^ m : ℕ) : ℝ)⁻¹ = (4 * ((2 ^ m : ℕ) : ℝ)⁻¹ * E₀) / (4 * E₀) := h1
        _ ≤ (a m) ^ 2 / (4 * E₀) := div_le_div_of_nonneg_right hlo (by positivity)
        _ ≤ (a m) ^ 2 / (4 * E₁) :=
            div_le_div_of_nonneg_left (sq_nonneg (a m)) (by positivity) (by linarith)
    · have hle_E₁ : (a m) ^ 2 ≤ E₁ := by
        rw [hE₁_eq]
        exact Finset.single_le_sum (fun j _ => sq_nonneg (a j)) hm
      calc w m = (a m) ^ 2 / (4 * E₁) := rfl
        _ ≤ E₁ / (4 * E₁) := div_le_div_of_nonneg_right hle_E₁ (by positivity)
        _ = (E₁ / E₁) / 4 := by ring
        _ = 1 / 4 := by rw [div_self hE₁_ne]
  let s : ℕ → ℝ := fun m => ∑ j ∈ R_ret.filter (· < m), w j
  have hs_nonneg : ∀ m, 0 ≤ s m := fun m =>
    Finset.sum_nonneg fun j _ => div_nonneg (sq_nonneg (a j)) (by positivity)
  have hsw_le : ∀ m ∈ R_ret, s m + w m ≤ 1 / 4 := by
    intro m hm
    have hnot : m ∉ R_ret.filter (· < m) := by simp
    have hsub : insert m (R_ret.filter (· < m)) ⊆ R_ret := by
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hm
      · exact (Finset.mem_filter.mp hj).1
    calc s m + w m = ∑ j ∈ insert m (R_ret.filter (· < m)), w j := by
          rw [Finset.sum_insert hnot, add_comm]
      _ ≤ ∑ j ∈ R_ret, w j := Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun j _ _ => div_nonneg (sq_nonneg (a j)) (by positivity))
      _ = 1 / 4 := hw_sum
  have hs_mono : ∀ m₁ ∈ R_ret, ∀ m₂ ∈ R_ret, m₁ < m₂ → s m₁ + w m₁ ≤ s m₂ := by
    intro m₁ hm₁ m₂ _ hm₁₂
    have hnot : m₁ ∉ R_ret.filter (· < m₁) := by simp
    have hsub : insert m₁ (R_ret.filter (· < m₁)) ⊆ R_ret.filter (· < m₂) := by
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact Finset.mem_filter.mpr ⟨hm₁, hm₁₂⟩
      · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).1,
          (Finset.mem_filter.mp hj).2.trans hm₁₂⟩
    calc s m₁ + w m₁ = ∑ j ∈ insert m₁ (R_ret.filter (· < m₁)), w j := by
          rw [Finset.sum_insert hnot, add_comm]
      _ ≤ s m₂ := Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun j _ _ => div_nonneg (sq_nonneg (a j)) (by positivity))
  let K : ℕ := 2 ^ M
  let G : ℝ := 4 * (K : ℝ)
  have hK_pos : 0 < K := Nat.pow_pos (by decide)
  have hK_real_pos : (0 : ℝ) < K := by exact_mod_cast hK_pos
  let x : Fin (3 * K) → ℝ := fun t => (h - 1 / 4) + (t.1 : ℝ) / G
  let S_arc : Fin (3 * K) → ℕ → Finset ℕ := fun t m =>
    (Finset.Ico (2 ^ m) (2 ^ (m + 1))).filter
      (fun k => x t + s m ≤ angleOf sign k ∧ angleOf sign k < x t + s m + w m)
  have hcov : ∀ t : Fin (3 * K), ∀ m ∈ R_ret,
      ∃ S : Finset ℕ,
        S ⊆ S_arc t m ∧
        (∀ i ∈ S, ∀ j ∈ S, i < j → isRedDiff (j - i) = decide (sign = 1)) ∧
        ∑ k ∈ S_arc t m, wt k ≤
          12 * Real.sqrt (w m * ((2 ^ m : ℕ) : ℝ)) * ∑ k ∈ S, wt k := by
    intro t m hm
    have hm_Icc := Finset.mem_Icc.mp (hR_sub hm)
    have hw_b := hw_bounds m hm
    have hwm_nonneg : 0 ≤ w m := div_nonneg (sq_nonneg (a m)) (by positivity)
    obtain ⟨𝒞, h𝒞_prop, h𝒞_cov, h𝒞_card⟩ :=
      arc_cover_cliques (α := x t + s m) (β := x t + s m + w m)
        hm_Icc.1 hsign hw_b.1 hw_b.2 (by linarith) (by linarith)
    have hpow_eq : 2 * 2 ^ m = 2 ^ (m + 1) := by ring
    rw [hpow_eq] at h𝒞_prop h𝒞_cov
    by_cases hne : 𝒞.Nonempty
    · obtain ⟨S, hS_mem, hS_max⟩ := Finset.exists_max_image 𝒞 (fun R => ∑ k ∈ R, wt k) hne
      have hS_prop := h𝒞_prop S hS_mem
      refine ⟨S, hS_prop.1, hS_prop.2, ?_⟩
      have hbi_le := sum_biUnion_id_le 𝒞 wt hwt
      have hsum_le1 : ∑ k ∈ S_arc t m, wt k ≤ ∑ R ∈ 𝒞, ∑ k ∈ R, wt k :=
        (Finset.sum_le_sum_of_subset_of_nonneg h𝒞_cov (fun k _ _ => hwt k)).trans hbi_le
      have hsum_le2 : ∑ R ∈ 𝒞, ∑ k ∈ R, wt k ≤ (𝒞.card : ℝ) * ∑ k ∈ S, wt k := by
        calc ∑ R ∈ 𝒞, ∑ k ∈ R, wt k
            ≤ ∑ _R ∈ 𝒞, ∑ k ∈ S, wt k := Finset.sum_le_sum fun R hR => hS_max R hR
          _ = (𝒞.card : ℝ) * ∑ k ∈ S, wt k := by simp [nsmul_eq_mul]
      have hS_nonneg : 0 ≤ ∑ k ∈ S, wt k := Finset.sum_nonneg fun k _ => hwt k
      exact hsum_le1.trans (hsum_le2.trans (mul_le_mul_of_nonneg_right h𝒞_card hS_nonneg))
    · have h𝒞_empty : 𝒞 = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      have hS_arc_empty : S_arc t m = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro k hk
        have := h𝒞_cov hk
        simp [h𝒞_empty] at this
      refine ⟨∅, by simp, by simp, ?_⟩
      simp [hS_arc_empty]
  let S_tm : Fin (3 * K) → ℕ → Finset ℕ := fun t m =>
    if hm : m ∈ R_ret then Classical.choose (hcov t m hm) else ∅
  have hS_tm_sub : ∀ t m (hm : m ∈ R_ret), S_tm t m ⊆ S_arc t m := fun t m hm => by
    simp only [S_tm, dif_pos hm]
    exact (Classical.choose_spec (hcov t m hm)).1
  have hS_tm_clique : ∀ t m (hm : m ∈ R_ret),
      ∀ i ∈ S_tm t m, ∀ j ∈ S_tm t m, i < j → isRedDiff (j - i) = decide (sign = 1) :=
    fun t m hm => by
      simp only [S_tm, dif_pos hm]
      exact (Classical.choose_spec (hcov t m hm)).2.1
  have hS_tm_wt : ∀ t m (hm : m ∈ R_ret),
      ∑ k ∈ S_arc t m, wt k ≤
        12 * Real.sqrt (w m * ((2 ^ m : ℕ) : ℝ)) * ∑ k ∈ S_tm t m, wt k := fun t m hm => by
    simp only [S_tm, dif_pos hm]
    exact (Classical.choose_spec (hcov t m hm)).2.2
  let S_t : Fin (3 * K) → Finset ℕ := fun t => R_ret.biUnion (S_tm t)
  have hS_t_bound : ∀ t : Fin (3 * K), ∑ k ∈ S_t t, wt k ≤ K_bound := by
    intro t
    refine hclique (S_t t) ?_ ?_
    · intro k hk
      rcases Finset.mem_biUnion.mp hk with ⟨m, hm, hk_mem⟩
      have hm_Icc := Finset.mem_Icc.mp (hR_sub hm)
      have hk_Ico := Finset.mem_Ico.mp (Finset.mem_filter.mp (hS_tm_sub t m hm hk_mem)).1
      have hpow : 2 ^ (m + 1) ≤ 2 ^ (M + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    · intro i hi j hj hij
      rcases Finset.mem_biUnion.mp hi with ⟨m₁, hm₁, hi₁⟩
      rcases Finset.mem_biUnion.mp hj with ⟨m₂, hm₂, hj₂⟩
      by_cases heqm : m₁ = m₂
      · subst heqm
        exact hS_tm_clique t m₁ hm₁ i hi₁ j hj₂ hij
      · have hi_Ico := Finset.mem_Ico.mp (Finset.mem_filter.mp (hS_tm_sub t m₁ hm₁ hi₁)).1
        have hj_Ico := Finset.mem_Ico.mp (Finset.mem_filter.mp (hS_tm_sub t m₂ hm₂ hj₂)).1
        have hm₁₂ : m₁ < m₂ := by
          by_contra hnot
          have hm₂₁ : m₂ < m₁ := lt_of_le_of_ne (not_lt.mp hnot) (Ne.symm heqm)
          have hpow : 2 ^ (m₂ + 1) ≤ 2 ^ m₁ := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        have hi_ang := (Finset.mem_filter.mp (hS_tm_sub t m₁ hm₁ hi₁)).2
        have hj_ang := (Finset.mem_filter.mp (hS_tm_sub t m₂ hm₂ hj₂)).2
        have hs12 := hs_mono m₁ hm₁ m₂ hm₂ hm₁₂
        have hsw2 := hsw_le m₂ hm₂
        have hsm1 := hs_nonneg m₁
        have hdiff_pos : 0 < angleOf sign j - angleOf sign i := by linarith
        have hdiff_lt : angleOf sign j - angleOf sign i < 1 / 2 := by linarith
        exact isRedDiff_of_angleOf_diff hsign hij ⟨hdiff_pos, hdiff_lt⟩
  have hS_t_split : ∀ t : Fin (3 * K),
      ∑ k ∈ S_t t, wt k = ∑ m ∈ R_ret, ∑ k ∈ S_tm t m, wt k := by
    intro t
    refine Finset.sum_biUnion ?_
    intro m₁ hm₁ m₂ hm₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro k hk₁ hk₂
    have hk₁_Ico := Finset.mem_Ico.mp (Finset.mem_filter.mp (hS_tm_sub t m₁ hm₁ hk₁)).1
    have hk₂_Ico := Finset.mem_Ico.mp (Finset.mem_filter.mp (hS_tm_sub t m₂ hm₂ hk₂)).1
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : 2 ^ (m₁ + 1) ≤ 2 ^ m₂ := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    · have : 2 ^ (m₂ + 1) ≤ 2 ^ m₁ := Nat.pow_le_pow_right (by decide) (by omega)
      omega
  have htotal_upper : ∑ t : Fin (3 * K), ∑ k ∈ S_t t, wt k ≤ (3 * (K : ℝ)) * K_bound := by
    calc ∑ t : Fin (3 * K), ∑ k ∈ S_t t, wt k
        ≤ ∑ _t : Fin (3 * K), K_bound := Finset.sum_le_sum fun t _ => hS_t_bound t
      _ = (3 * (K : ℝ)) * K_bound := by simp [nsmul_eq_mul, mul_comm]
  have hband_lower : ∀ m ∈ R_ret,
      ((K : ℝ) / 4) * (a m * Real.sqrt (w m)) ≤ ∑ t : Fin (3 * K), ∑ k ∈ S_tm t m, wt k := by
    intro m hm
    have hm_Icc := Finset.mem_Icc.mp (hR_sub hm)
    have hw_b := hw_bounds m hm
    have hwm_pos : 0 < w m := lt_of_lt_of_le (by positivity) hw_b.1
    have hDm_pos : (0 : ℝ) < ((2 ^ m : ℕ) : ℝ) := by positivity
    have hdenom_pos : 0 < 12 * Real.sqrt (w m * ((2 ^ m : ℕ) : ℝ)) := by positivity
    have hK_le : ((K : ℝ))⁻¹ ≤ w m := by
      have hpow_le : (2 ^ m : ℝ) ≤ (K : ℝ) := by exact_mod_cast Nat.pow_le_pow_right (by decide) hm_Icc.2
      have hinv : ((K : ℝ))⁻¹ ≤ ((2 ^ m : ℕ) : ℝ)⁻¹ := by
        rw [inv_le_inv₀ hK_real_pos hDm_pos]
        exact_mod_cast hpow_le
      exact hinv.trans hw_b.1
    let Hband := (Finset.Ico (2 ^ m) (2 ^ (m + 1))).filter
      (fun k => h ≤ angleOf sign k ∧ angleOf sign k < h + 1 / 2)
    have hsum_arc_t :
        3 * (K : ℝ) * w m * (Real.sqrt ((2 ^ m : ℕ) : ℝ) * a m) ≤
          ∑ t : Fin (3 * K), ∑ k ∈ S_arc t m, wt k := by
      have hsplit_t : ∀ t : Fin (3 * K),
          ∑ k ∈ Hband, (if k ∈ S_arc t m then wt k else 0) ≤ ∑ k ∈ S_arc t m, wt k := by
        intro t
        rw [← Finset.sum_filter]
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => (Finset.mem_filter.mp hk).2)
          (fun k _ _ => hwt k)
      have hswap : (∑ t : Fin (3 * K), ∑ k ∈ Hband, (if k ∈ S_arc t m then wt k else 0)) =
          ∑ k ∈ Hband, ∑ t : Fin (3 * K), (if k ∈ S_arc t m then wt k else 0) :=
        Finset.sum_comm
      have hper_k : ∀ k ∈ Hband,
          3 * (K : ℝ) * w m * wt k ≤
            ∑ t : Fin (3 * K), (if k ∈ S_arc t m then wt k else 0) := by
        intro k hk
        have hk_Ico := (Finset.mem_filter.mp hk).1
        have hk_ang := (Finset.mem_filter.mp hk).2
        have hh_eq : ∑ t : Fin (3 * K), (if k ∈ S_arc t m then wt k else 0) =
            (((Finset.univ : Finset (Fin (3 * K))).filter
              (fun t => (h - 1 / 4) + (t.1 : ℝ) / (4 * (K : ℝ)) + s m ≤ angleOf sign k ∧
                angleOf sign k < (h - 1 / 4) + (t.1 : ℝ) / (4 * (K : ℝ)) + s m + w m)).card : ℝ) *
              wt k := by
          rw [← Finset.sum_filter]
          have hf_eq : (Finset.univ : Finset (Fin (3 * K))).filter (fun t => k ∈ S_arc t m) =
              (Finset.univ : Finset (Fin (3 * K))).filter
                (fun t => (h - 1 / 4) + (t.1 : ℝ) / (4 * (K : ℝ)) + s m ≤ angleOf sign k ∧
                  angleOf sign k < (h - 1 / 4) + (t.1 : ℝ) / (4 * (K : ℝ)) + s m + w m) := by
            ext t
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, S_arc, hk_Ico]
            rfl
          rw [hf_eq, Finset.sum_const, nsmul_eq_mul]
        rw [hh_eq]
        exact mul_le_mul_of_nonneg_right
          (grid_hit_count_ge hK_pos hk_ang.1 hk_ang.2 (hs_nonneg m) (hsw_le m hm) hK_le)
          (hwt k)
      calc 3 * (K : ℝ) * w m * (Real.sqrt ((2 ^ m : ℕ) : ℝ) * a m)
          = 3 * (K : ℝ) * w m * ∑ k ∈ Hband, wt k := by rw [ha_eq m]
        _ = ∑ k ∈ Hband, 3 * (K : ℝ) * w m * wt k := by rw [Finset.mul_sum]
        _ ≤ ∑ k ∈ Hband, ∑ t : Fin (3 * K), (if k ∈ S_arc t m then wt k else 0) :=
            Finset.sum_le_sum hper_k
        _ = ∑ t : Fin (3 * K), ∑ k ∈ Hband, (if k ∈ S_arc t m then wt k else 0) := hswap.symm
        _ ≤ ∑ t : Fin (3 * K), ∑ k ∈ S_arc t m, wt k := Finset.sum_le_sum fun t _ => hsplit_t t
    have htm_sum : ∑ t : Fin (3 * K), ∑ k ∈ S_arc t m, wt k ≤
        12 * Real.sqrt (w m * ((2 ^ m : ℕ) : ℝ)) * ∑ t : Fin (3 * K), ∑ k ∈ S_tm t m, wt k := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun t _ => hS_tm_wt t m hm
    have hcomb := hsum_arc_t.trans htm_sum
    have hident : 12 * Real.sqrt (w m * ((2 ^ m : ℕ) : ℝ)) * (((K : ℝ) / 4) * (a m * Real.sqrt (w m))) =
        3 * (K : ℝ) * w m * (Real.sqrt ((2 ^ m : ℕ) : ℝ) * a m) := by
      rw [Real.sqrt_mul hwm_pos.le]
      have hsq_w : Real.sqrt (w m) * Real.sqrt (w m) = w m := Real.mul_self_sqrt hwm_pos.le
      calc 12 * (Real.sqrt (w m) * Real.sqrt ((2 ^ m : ℕ) : ℝ)) *
            (((K : ℝ) / 4) * (a m * Real.sqrt (w m)))
          = 3 * (K : ℝ) * (Real.sqrt (w m) * Real.sqrt (w m)) *
              (Real.sqrt ((2 ^ m : ℕ) : ℝ) * a m) := by ring
        _ = 3 * (K : ℝ) * w m * (Real.sqrt ((2 ^ m : ℕ) : ℝ) * a m) := by rw [hsq_w]
    nlinarith
  have hsum_aw : ∑ m ∈ R_ret, a m * Real.sqrt (w m) = Real.sqrt E₁ / 2 := by
    have hpt : ∀ m ∈ R_ret, a m * Real.sqrt (w m) = (a m) ^ 2 / (2 * Real.sqrt E₁) := by
      intro m _
      have hw_sqrt : Real.sqrt (w m) = a m / (2 * Real.sqrt E₁) := by
        simp only [w]
        rw [Real.sqrt_div (sq_nonneg (a m)), Real.sqrt_sq (ha_nonneg m),
          Real.sqrt_mul (by norm_num) E₁, show Real.sqrt 4 = 2 by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      rw [hw_sqrt]
      ring
    rw [Finset.sum_congr rfl hpt]
    simp only [div_eq_mul_inv]
    rw [← Finset.sum_mul, ← hE₁_eq, ← div_eq_mul_inv]
    have hsq_E₁ : Real.sqrt E₁ * Real.sqrt E₁ = E₁ := Real.mul_self_sqrt hE₁_pos.le
    have hsq_ne : Real.sqrt E₁ ≠ 0 := (Real.sqrt_pos.mpr hE₁_pos).ne'
    calc E₁ / (2 * Real.sqrt E₁)
        = (Real.sqrt E₁ * Real.sqrt E₁) / (2 * Real.sqrt E₁) := by rw [hsq_E₁]
      _ = (Real.sqrt E₁ / 2) * (Real.sqrt E₁ / Real.sqrt E₁) := by ring
      _ = Real.sqrt E₁ / 2 := by rw [div_self hsq_ne, mul_one]
  have htotal_lower : ((K : ℝ) / 8) * Real.sqrt E₁ ≤ ∑ t : Fin (3 * K), ∑ k ∈ S_t t, wt k := by
    calc ((K : ℝ) / 8) * Real.sqrt E₁
        = ((K : ℝ) / 4) * (Real.sqrt E₁ / 2) := by ring
      _ = ((K : ℝ) / 4) * ∑ m ∈ R_ret, a m * Real.sqrt (w m) := by rw [hsum_aw]
      _ = ∑ m ∈ R_ret, ((K : ℝ) / 4) * (a m * Real.sqrt (w m)) := Finset.mul_sum _ _ _
      _ ≤ ∑ m ∈ R_ret, ∑ t : Fin (3 * K), ∑ k ∈ S_tm t m, wt k := Finset.sum_le_sum hband_lower
      _ = ∑ t : Fin (3 * K), ∑ m ∈ R_ret, ∑ k ∈ S_tm t m, wt k := Finset.sum_comm
      _ = ∑ t : Fin (3 * K), ∑ k ∈ S_t t, wt k :=
          Finset.sum_congr rfl fun t _ => (hS_t_split t).symm
  have hsqrt_E₁_le : Real.sqrt E₁ ≤ 24 * K_bound := by
    have h1 : ((K : ℝ) / 8) * Real.sqrt E₁ ≤ (3 * (K : ℝ)) * K_bound :=
      htotal_lower.trans htotal_upper
    have h2 : (K : ℝ) * Real.sqrt E₁ ≤ (K : ℝ) * (24 * K_bound) := by linarith
    exact le_of_mul_le_mul_left h2 hK_real_pos
  have hsq : (Real.sqrt E₁) ^ 2 ≤ (24 * K_bound) ^ 2 :=
    pow_le_pow_left₀ (Real.sqrt_nonneg E₁) hsqrt_E₁_le 2
  rw [Real.sq_sqrt hE₁_pos.le] at hsq
  linarith

/-- Discrete-grid average dyadic `ℓ²` bound (§A.3): if every clique of color `decide (sign = 1)`
in `[0, 2^{M+1})` has total `wt`-weight at most `K_bound`, then the sum of squared dyadic
band weights over `m ∈ [5, M]` is at most `3072 * K_bound^2`. -/
theorem dyadic_band_l2_bound
    {wt : ℕ → ℝ} (hwt : ∀ k, 0 ≤ wt k)
    {sign : ℝ} (hsign : sign = 1 ∨ sign = -1)
    {K_bound : ℝ} (hK_nonneg : 0 ≤ K_bound)
    (M : ℕ)
    (hclique : ∀ S : Finset ℕ, (∀ k ∈ S, k < 2 ^ (M + 1)) →
      (∀ i ∈ S, ∀ j ∈ S, i < j → isRedDiff (j - i) = decide (sign = 1)) →
      ∑ k ∈ S, wt k ≤ K_bound) :
    ∑ m ∈ Finset.Icc 5 M, (bandWeight wt m) ^ 2 ≤ 3072 * K_bound ^ 2 := by
  by_cases hM5 : M < 5
  · have hemp : Finset.Icc 5 M = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]
    positivity
  have hM : 5 ≤ M := by omega
  let E_left : ℝ := ∑ m ∈ Finset.Icc 5 M, (halfBandWeight wt sign 0 m) ^ 2
  let E_right : ℝ := ∑ m ∈ Finset.Icc 5 M, (halfBandWeight wt sign (1 / 2) m) ^ 2
  have hsum_split : ∑ m ∈ Finset.Icc 5 M, (bandWeight wt m) ^ 2 ≤ 2 * (E_left + E_right) := by
    have hpt : ∀ m ∈ Finset.Icc 5 M,
        (bandWeight wt m) ^ 2 ≤
          2 * ((halfBandWeight wt sign 0 m) ^ 2 + (halfBandWeight wt sign (1 / 2) m) ^ 2) := by
      intro m _
      rw [bandWeight_eq_add_half sign m]
      nlinarith [sq_nonneg (halfBandWeight wt sign 0 m - halfBandWeight wt sign (1 / 2) m)]
    calc ∑ m ∈ Finset.Icc 5 M, (bandWeight wt m) ^ 2
        ≤ ∑ m ∈ Finset.Icc 5 M,
            2 * ((halfBandWeight wt sign 0 m) ^ 2 + (halfBandWeight wt sign (1 / 2) m) ^ 2) :=
          Finset.sum_le_sum hpt
      _ = 2 * (E_left + E_right) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
  let h : ℝ := if E_right ≤ E_left then 0 else 1 / 2
  let a : ℕ → ℝ := fun m => halfBandWeight wt sign h m
  have ha_nonneg : ∀ m, 0 ≤ a m := fun m => halfBandWeight_nonneg hwt sign h m
  let E₀ : ℝ := ∑ m ∈ Finset.Icc 5 M, (a m) ^ 2
  have hE₀_ge : ∑ m ∈ Finset.Icc 5 M, (bandWeight wt m) ^ 2 ≤ 4 * E₀ := by
    by_cases hle : E_right ≤ E_left
    · have hh : h = 0 := if_pos hle
      have hE₀_eq : E₀ = E_left := by simp only [E₀, a, hh, E_left]
      linarith
    · have hh : h = 1 / 2 := if_neg hle
      have hE₀_eq : E₀ = E_right := by simp only [E₀, a, hh, E_right]
      linarith
  have hE₀_nonneg : 0 ≤ E₀ := Finset.sum_nonneg fun m _ => sq_nonneg (a m)
  rcases eq_or_lt_of_le hE₀_nonneg with hE₀_zero | hE₀_pos
  · rw [← hE₀_zero, mul_zero] at hE₀_ge
    exact hE₀_ge.trans (by positivity)
  let R_ret : Finset ℕ := (Finset.Icc 5 M).filter
    (fun m => 4 * ((2 ^ m : ℕ) : ℝ)⁻¹ * E₀ ≤ (a m) ^ 2)
  let R_disc : Finset ℕ := (Finset.Icc 5 M).filter
    (fun m => ¬ (4 * ((2 ^ m : ℕ) : ℝ)⁻¹ * E₀ ≤ (a m) ^ 2))
  let E₁ : ℝ := ∑ m ∈ R_ret, (a m) ^ 2
  have hE₀_split : E₀ = E₁ + ∑ m ∈ R_disc, (a m) ^ 2 :=
    (Finset.sum_filter_add_sum_filter_not (Finset.Icc 5 M)
      (fun m => 4 * ((2 ^ m : ℕ) : ℝ)⁻¹ * E₀ ≤ (a m) ^ 2) (fun m => (a m) ^ 2)).symm
  have hdisc_le : ∑ m ∈ R_disc, (a m) ^ 2 ≤ (1 / 4) * E₀ := by
    have hpt : ∀ m ∈ R_disc, (a m) ^ 2 ≤ 4 * ((2 ^ m : ℕ) : ℝ)⁻¹ * E₀ := by
      intro m hm
      exact (not_le.mp (Finset.mem_filter.mp hm).2).le
    calc ∑ m ∈ R_disc, (a m) ^ 2
        ≤ ∑ m ∈ R_disc, (4 * ((2 ^ m : ℕ) : ℝ)⁻¹ * E₀) := Finset.sum_le_sum hpt
      _ ≤ ∑ m ∈ Finset.Icc 5 M, (4 * ((2 ^ m : ℕ) : ℝ)⁻¹ * E₀) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun m _ _ => by positivity)
      _ = 4 * E₀ * ∑ m ∈ Finset.Icc 5 M, ((2 ^ m : ℕ) : ℝ)⁻¹ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => by ring
      _ ≤ 4 * E₀ * (1 / 16) := mul_le_mul_of_nonneg_left (sum_inv_pow_two_ge5_le M) (by positivity)
      _ = (1 / 4) * E₀ := by ring
  have hE₁_ge : (3 / 4) * E₀ ≤ E₁ := by linarith
  have hE₁_le : E₁ ≤ E₀ := by
    have hnonneg : 0 ≤ ∑ m ∈ R_disc, (a m) ^ 2 := Finset.sum_nonneg fun m _ => sq_nonneg (a m)
    linarith
  have hE₁_pos : 0 < E₁ := by linarith
  have ha_eq : ∀ m, Real.sqrt ((2 ^ m : ℕ) : ℝ) * a m =
      ∑ k ∈ (Finset.Ico (2 ^ m) (2 ^ (m + 1))).filter
        (fun k => h ≤ angleOf sign k ∧ angleOf sign k < h + 1 / 2), wt k := by
    intro m
    simp only [a, halfBandWeight]
    have hsq_ne : Real.sqrt ((2 ^ m : ℕ) : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    exact mul_inv_cancel_left₀ hsq_ne _
  have hE₁_bound : E₁ ≤ 576 * K_bound ^ 2 :=
    dyadic_band_grid_core hwt hsign hK_nonneg M hM hclique h a ha_nonneg ha_eq R_ret
      (Finset.filter_subset _ _) E₀ E₁ hE₀_pos hE₁_pos rfl hE₁_le
      (fun m hm => (Finset.mem_filter.mp hm).2)
  calc ∑ m ∈ Finset.Icc 5 M, (bandWeight wt m) ^ 2
      ≤ 4 * E₀ := hE₀_ge
    _ ≤ (16 / 3) * E₁ := by linarith
    _ ≤ (16 / 3) * (576 * K_bound ^ 2) := by linarith
    _ = 3072 * K_bound ^ 2 := by ring

end DyadicBandBound

section ContradictionAndTruncation

private lemma V_mul_U_ge (v u : ℕ → ℂ)
    (hconv : ∀ n : ℕ, ∑ i ∈ Finset.range (n + 1), v i * u (n - i) = 1) (L : ℕ) :
    (L : ℝ) ≤ (∑ k ∈ Finset.range L, ‖v k‖) * (∑ k ∈ Finset.range L, ‖u k‖) := by
  have hrow : ∀ n : ℕ, (1 : ℝ) ≤ ∑ i ∈ Finset.range (n + 1), ‖v i‖ * ‖u (n - i)‖ := by
    intro n
    calc (1 : ℝ) = ‖(1 : ℂ)‖ := by simp
      _ = ‖∑ i ∈ Finset.range (n + 1), v i * u (n - i)‖ := by rw [hconv n]
      _ ≤ ∑ i ∈ Finset.range (n + 1), ‖v i * u (n - i)‖ := norm_sum_le _ _
      _ = ∑ i ∈ Finset.range (n + 1), ‖v i‖ * ‖u (n - i)‖ := by
          refine Finset.sum_congr rfl fun i _ => Complex.norm_mul _ _
  have hsum_L : (L : ℝ) ≤ ∑ n ∈ Finset.range L, ∑ i ∈ Finset.range (n + 1), ‖v i‖ * ‖u (n - i)‖ := by
    calc (L : ℝ) = ∑ _n ∈ Finset.range L, (1 : ℝ) := by simp
      _ ≤ ∑ n ∈ Finset.range L, ∑ i ∈ Finset.range (n + 1), ‖v i‖ * ‖u (n - i)‖ :=
          Finset.sum_le_sum fun n _ => hrow n
  have hsigma_le : (∑ n ∈ Finset.range L, ∑ i ∈ Finset.range (n + 1), ‖v i‖ * ‖u (n - i)‖) ≤
      ∑ p ∈ Finset.range L ×ˢ Finset.range L, ‖v p.1‖ * ‖u p.2‖ := by
    let T := (Finset.range L).sigma (fun n => Finset.range (n + 1))
    have hsigma_eq : (∑ n ∈ Finset.range L, ∑ i ∈ Finset.range (n + 1), ‖v i‖ * ‖u (n - i)‖) =
        ∑ p ∈ T, ‖v p.2‖ * ‖u (p.1 - p.2)‖ :=
      Finset.sum_sigma' (Finset.range L) (fun n => Finset.range (n + 1))
        (fun n i => ‖v i‖ * ‖u (n - i)‖)
    let f : (Σ _ : ℕ, ℕ) → ℕ × ℕ := fun p => (p.2, p.1 - p.2)
    have hfinj : Set.InjOn f T := by
      intro p₁ hp₁ p₂ hp₂ h
      have hp₁' := Finset.mem_sigma.mp hp₁
      have hp₂' := Finset.mem_sigma.mp hp₂
      have h1 : p₁.2 = p₂.2 := congrArg Prod.fst h
      have h2 : p₁.1 - p₁.2 = p₂.1 - p₂.2 := congrArg Prod.snd h
      have hle₁ : p₁.2 ≤ p₁.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp₁'.2)
      have hle₂ : p₂.2 ≤ p₂.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp₂'.2)
      have hn : p₁.1 = p₂.1 := by omega
      cases p₁; cases p₂
      simp only at h1 hn
      subst h1; subst hn; rfl
    have hfsub : T.image f ⊆ Finset.range L ×ˢ Finset.range L := by
      intro q hq
      rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
      have hp' := Finset.mem_sigma.mp hp
      have hp1 : p.1 < L := Finset.mem_range.mp hp'.1
      have hp2 : p.2 ≤ p.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp'.2)
      dsimp only [f]
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
    have himg : (∑ p ∈ T, ‖v p.2‖ * ‖u (p.1 - p.2)‖) =
        ∑ q ∈ T.image f, ‖v q.1‖ * ‖u q.2‖ := by
      symm
      exact Finset.sum_image (fun p₁ hp₁ p₂ hp₂ h => hfinj hp₁ hp₂ h)
    rw [hsigma_eq, himg]
    exact Finset.sum_le_sum_of_subset_of_nonneg hfsub (fun q _ _ => by positivity)
  have hprod : (∑ p ∈ Finset.range L ×ˢ Finset.range L, ‖v p.1‖ * ‖u p.2‖) =
      (∑ k ∈ Finset.range L, ‖v k‖) * (∑ k ∈ Finset.range L, ‖u k‖) := by
    rw [Finset.sum_product, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
  exact hsum_L.trans (hsigma_le.trans_eq hprod)

private lemma sum_range_pow_two_succ_partition (wt : ℕ → ℝ) {m : ℕ} (hm : 5 ≤ m) :
    ∑ k ∈ Finset.range (2 ^ (m + 1)), wt k =
      (∑ k ∈ Finset.range 32, wt k) +
        ∑ j ∈ Finset.Icc 5 m, ∑ k ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), wt k := by
  induction m, hm using Nat.le_induction with
  | base =>
    have hsplit : Finset.range (2 ^ 6) = Finset.range 32 ∪ Finset.Ico (2 ^ 5) (2 ^ 6) := by
      ext k
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
      omega
    have hdisj : Disjoint (Finset.range 32) (Finset.Ico (2 ^ 5) (2 ^ 6)) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      simp only [Finset.mem_range] at hk1
      simp only [Finset.mem_Ico] at hk2
      omega
    rw [show 5 + 1 = 6 by rfl, hsplit, Finset.sum_union hdisj, Finset.Icc_self, Finset.sum_singleton]
  | succ m hm ih =>
    have hsplit : Finset.range (2 ^ (m + 1 + 1)) =
        Finset.range (2 ^ (m + 1)) ∪ Finset.Ico (2 ^ (m + 1)) (2 ^ (m + 1 + 1)) := by
      ext k
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
      have hpow : 2 ^ (m + 1) ≤ 2 ^ (m + 1 + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hdisj : Disjoint (Finset.range (2 ^ (m + 1))) (Finset.Ico (2 ^ (m + 1)) (2 ^ (m + 1 + 1))) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      simp only [Finset.mem_range] at hk1
      simp only [Finset.mem_Ico] at hk2
      omega
    have hIcc : Finset.Icc 5 (m + 1) = insert (m + 1) (Finset.Icc 5 m) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : m + 1 ∉ Finset.Icc 5 m := by simp
    rw [hsplit, Finset.sum_union hdisj, ih, hIcc, Finset.sum_insert hnot]
    ring

private lemma geom_sum_le_four (r : ℝ) (hr0 : 0 ≤ r) (hr : r ≤ 3 / 4) (n : ℕ) :
    ∑ d ∈ Finset.range n, r ^ d ≤ 4 := by
  have h1r : 1 / 4 ≤ 1 - r := by linarith
  have hpart : (∑ d ∈ Finset.range n, r ^ d) * (1 - r) = 1 - r ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, add_mul, ih]
      ring
  have hrpow : 0 ≤ r ^ n := pow_nonneg hr0 n
  have hle1 : (∑ d ∈ Finset.range n, r ^ d) * (1 / 4) ≤ (∑ d ∈ Finset.range n, r ^ d) * (1 - r) :=
    mul_le_mul_of_nonneg_left h1r (Finset.sum_nonneg fun d _ => pow_nonneg hr0 d)
  linarith

private lemma dyadic_l2_scale_bound
    (wt : ℕ → ℝ) (hwt : ∀ k, 0 ≤ wt k)
    (M : ℕ) (hM : 5 ≤ M)
    (K_bound : ℝ) (_hK_nonneg : 0 ≤ K_bound)
    (h32 : ∑ k ∈ Finset.range 32, wt k ≤ 32 * K_bound)
    (hbands : ∑ m ∈ Finset.Icc 5 M, (bandWeight wt m) ^ 2 ≤ 3072 * K_bound ^ 2) :
    ∑ m ∈ Finset.Icc 5 M,
      ((∑ k ∈ Finset.range (2 ^ (m + 1)), wt k) / Real.sqrt ((2 ^ (m + 1) : ℕ) : ℝ)) ^ 2 ≤
      802816 * K_bound ^ 2 := by
  let r : ℝ := (Real.sqrt 2)⁻¹
  have hr_pos : 0 < r := by positivity
  have hr_le : r ≤ 3 / 4 := by
    have hsqrt2_gt : (4 / 3 : ℝ) < Real.sqrt 2 := by
      have hsq : (4 / 3 : ℝ) = Real.sqrt (16 / 9) := by
        rw [show (16 / 9 : ℝ) = (4 / 3) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [hsq]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    rw [show r = (Real.sqrt 2)⁻¹ from rfl, inv_le_iff_one_le_mul₀ (by positivity)]
    linarith
  let s : ℝ := Real.sqrt r
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hr_pos
  have hs_sq : s ^ 2 = r := Real.sq_sqrt hr_pos.le
  let α' : ℕ → ℝ := fun j =>
    if j = 4 then (∑ k ∈ Finset.range 32, wt k) / 4
    else if 5 ≤ j then bandWeight wt j
    else 0
  have hα'_4 : α' 4 = (∑ k ∈ Finset.range 32, wt k) / 4 := by simp [α']
  have hα'_ge5 : ∀ j, 5 ≤ j → α' j = bandWeight wt j := fun j hj => by
    have hne : j ≠ 4 := by omega
    simp [α', hne, hj]
  have hscale_eq : ∀ m ∈ Finset.Icc 5 M,
      (∑ k ∈ Finset.range (2 ^ (m + 1)), wt k) / Real.sqrt ((2 ^ (m + 1) : ℕ) : ℝ) =
        ∑ j ∈ Finset.Icc 4 m, r ^ (m + 1 - j) * α' j := by
    intro m hm
    have hm5 := (Finset.mem_Icc.mp hm).1
    have hpart := sum_range_pow_two_succ_partition wt hm5
    have hr_pow_eq : ∀ d : ℕ, r ^ d = (Real.sqrt ((2 ^ d : ℕ) : ℝ))⁻¹ := by
      intro d
      induction d with
      | zero => simp
      | succ d ih =>
        rw [pow_succ, ih]
        have h2d_nonneg : (0 : ℝ) ≤ ((2 ^ d : ℕ) : ℝ) := by positivity
        have hpow : ((2 ^ (d + 1) : ℕ) : ℝ) = ((2 ^ d : ℕ) : ℝ) * 2 := by
          push_cast; ring
        rw [hpow, Real.sqrt_mul h2d_nonneg, mul_inv]
    have hsqrt_div : ∀ j : ℕ, j ≤ m + 1 →
        Real.sqrt ((2 ^ j : ℕ) : ℝ) / Real.sqrt ((2 ^ (m + 1) : ℕ) : ℝ) = r ^ (m + 1 - j) := by
      intro j hjm
      rw [hr_pow_eq]
      have h2j_pos : (0 : ℝ) < ((2 ^ j : ℕ) : ℝ) := by positivity
      have h2d_pos : (0 : ℝ) < ((2 ^ (m + 1 - j) : ℕ) : ℝ) := by positivity
      have hmul : ((2 ^ (m + 1) : ℕ) : ℝ) = ((2 ^ j : ℕ) : ℝ) * ((2 ^ (m + 1 - j) : ℕ) : ℝ) := by
        exact_mod_cast (by rw [← pow_add, show j + (m + 1 - j) = m + 1 by omega])
      rw [hmul, Real.sqrt_mul h2j_pos.le]
      field_simp
    have h32_term : (∑ k ∈ Finset.range 32, wt k) / Real.sqrt ((2 ^ (m + 1) : ℕ) : ℝ) =
        r ^ (m + 1 - 4) * α' 4 := by
      rw [hα'_4, ← hsqrt_div 4 (by omega)]
      have hsqrt16 : Real.sqrt ((2 ^ 4 : ℕ) : ℝ) = 4 := by
        rw [show ((2 ^ 4 : ℕ) : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [hsqrt16]
      ring
    have hj_term : ∀ j ∈ Finset.Icc 5 m,
        (∑ k ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), wt k) / Real.sqrt ((2 ^ (m + 1) : ℕ) : ℝ) =
          r ^ (m + 1 - j) * α' j := by
      intro j hj
      have hj_Icc := Finset.mem_Icc.mp hj
      rw [hα'_ge5 j hj_Icc.1, bandWeight, ← hsqrt_div j (by omega)]
      have h2j_pos : 0 < Real.sqrt ((2 ^ j : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
      field_simp
    have hIcc4 : Finset.Icc 4 m = insert 4 (Finset.Icc 5 m) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have h4not : (4 : ℕ) ∉ Finset.Icc 5 m := by simp
    have hsum_div : (∑ j ∈ Finset.Icc 5 m, ∑ k ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), wt k) /
          Real.sqrt ((2 ^ (m + 1) : ℕ) : ℝ) =
        ∑ j ∈ Finset.Icc 5 m, r ^ (m + 1 - j) * α' j := by
      rw [div_eq_mul_inv, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj => ?_
      have h := hj_term j hj
      rw [div_eq_mul_inv] at h
      exact h
    rw [hpart, add_div, h32_term, hsum_div, hIcc4, Finset.sum_insert h4not]
  have hcs_m : ∀ m ∈ Finset.Icc 5 M,
      (∑ j ∈ Finset.Icc 4 m, r ^ (m + 1 - j) * α' j) ^ 2 ≤
        4 * ∑ j ∈ Finset.Icc 4 m, r ^ (m + 1 - j) * (α' j) ^ 2 := by
    intro m hm
    have hm5 := (Finset.mem_Icc.mp hm).1
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 4 m)
      (fun j => s ^ (m + 1 - j)) (fun j => s ^ (m + 1 - j) * α' j)
    have hlhs_eq : ∑ j ∈ Finset.Icc 4 m, s ^ (m + 1 - j) * (s ^ (m + 1 - j) * α' j) =
        ∑ j ∈ Finset.Icc 4 m, r ^ (m + 1 - j) * α' j := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← mul_assoc, ← pow_add, show (m + 1 - j) + (m + 1 - j) = 2 * (m + 1 - j) by omega,
        pow_mul, hs_sq]
    have hrhs1_eq : ∑ j ∈ Finset.Icc 4 m, (s ^ (m + 1 - j)) ^ 2 =
        ∑ j ∈ Finset.Icc 4 m, r ^ (m + 1 - j) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← pow_mul, mul_comm, pow_mul, hs_sq]
    have hrhs2_eq : ∑ j ∈ Finset.Icc 4 m, (s ^ (m + 1 - j) * α' j) ^ 2 =
        ∑ j ∈ Finset.Icc 4 m, r ^ (m + 1 - j) * (α' j) ^ 2 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_pow, ← pow_mul, mul_comm (m + 1 - j) 2, pow_mul, hs_sq]
    rw [hlhs_eq, hrhs1_eq, hrhs2_eq] at hcs
    have hgeom1 : ∑ j ∈ Finset.Icc 4 m, r ^ (m + 1 - j) ≤ 4 := by
      have hbij : ∑ j ∈ Finset.Icc 4 m, r ^ (m + 1 - j) ≤ ∑ d ∈ Finset.range (m + 2), r ^ d := by
        let g : ℕ → ℕ := fun j => m + 1 - j
        have hginj : Set.InjOn g (Finset.Icc 4 m) := by
          intro j₁ hj₁ j₂ hj₂ h
          have hj₁' := Finset.mem_Icc.mp hj₁
          have hj₂' := Finset.mem_Icc.mp hj₂
          simp only [g] at h
          omega
        have hgsub : (Finset.Icc 4 m).image g ⊆ Finset.range (m + 2) := by
          intro d hd
          rcases Finset.mem_image.mp hd with ⟨j, hj, hjd⟩
          have hj' := Finset.mem_Icc.mp hj
          simp only [g] at hjd
          exact Finset.mem_range.mpr (by omega)
        have himg : ∑ j ∈ Finset.Icc 4 m, r ^ (m + 1 - j) =
            ∑ d ∈ (Finset.Icc 4 m).image g, r ^ d := by
          symm
          exact Finset.sum_image (fun j₁ hj₁ j₂ hj₂ h => hginj hj₁ hj₂ h)
        rw [himg]
        exact Finset.sum_le_sum_of_subset_of_nonneg hgsub (fun d _ _ => pow_nonneg hr_pos.le d)
      exact hbij.trans (geom_sum_le_four r hr_pos.le hr_le (m + 2))
    have hnonneg2 : 0 ≤ ∑ j ∈ Finset.Icc 4 m, r ^ (m + 1 - j) * (α' j) ^ 2 :=
      Finset.sum_nonneg fun j _ => mul_nonneg (pow_nonneg hr_pos.le _) (sq_nonneg _)
    exact hcs.trans (mul_le_mul_of_nonneg_right hgeom1 hnonneg2)
  have hsum_swap :
      ∑ m ∈ Finset.Icc 5 M, ∑ j ∈ Finset.Icc 4 m, r ^ (m + 1 - j) * (α' j) ^ 2 ≤
        4 * ∑ j ∈ Finset.Icc 4 M, (α' j) ^ 2 := by
    have hsplit_inner : ∀ m ∈ Finset.Icc 5 M,
        ∑ j ∈ Finset.Icc 4 m, r ^ (m + 1 - j) * (α' j) ^ 2 =
          ∑ j ∈ Finset.Icc 4 M, if j ≤ m then r ^ (m + 1 - j) * (α' j) ^ 2 else 0 := by
      intro m hm
      have hmM := (Finset.mem_Icc.mp hm).2
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext j
      simp only [Finset.mem_Icc, Finset.mem_filter]
      omega
    rw [Finset.sum_congr rfl hsplit_inner, Finset.sum_comm]
    calc ∑ j ∈ Finset.Icc 4 M, ∑ m ∈ Finset.Icc 5 M,
            (if j ≤ m then r ^ (m + 1 - j) * (α' j) ^ 2 else 0)
        ≤ ∑ j ∈ Finset.Icc 4 M, 4 * (α' j) ^ 2 := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hj_Icc := Finset.mem_Icc.mp hj
          rw [← Finset.sum_filter]
          have hpull : (∑ m ∈ (Finset.Icc 5 M).filter (j ≤ ·), r ^ (m + 1 - j) * (α' j) ^ 2) =
              (∑ m ∈ (Finset.Icc 5 M).filter (j ≤ ·), r ^ (m + 1 - j)) * (α' j) ^ 2 := by
            rw [Finset.sum_mul]
          rw [hpull]
          have hgeom2 : ∑ m ∈ (Finset.Icc 5 M).filter (j ≤ ·), r ^ (m + 1 - j) ≤ 4 := by
            let g : ℕ → ℕ := fun m => m + 1 - j
            have hginj : Set.InjOn g ((Finset.Icc 5 M).filter (j ≤ ·)) := by
              intro m₁ hm₁ m₂ hm₂ h
              have hm₁' := (Finset.mem_filter.mp hm₁).2
              have hm₂' := (Finset.mem_filter.mp hm₂).2
              simp only [g] at h
              omega
            have hgsub : ((Finset.Icc 5 M).filter (j ≤ ·)).image g ⊆ Finset.range (M + 2) := by
              intro d hd
              rcases Finset.mem_image.mp hd with ⟨m, hm, hmd⟩
              have hmM := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2
              simp only [g] at hmd
              exact Finset.mem_range.mpr (by omega)
            have himg : (∑ m ∈ (Finset.Icc 5 M).filter (j ≤ ·), r ^ (m + 1 - j)) =
                ∑ d ∈ ((Finset.Icc 5 M).filter (j ≤ ·)).image g, r ^ d := by
              symm
              exact Finset.sum_image (fun m₁ hm₁ m₂ hm₂ h => hginj hm₁ hm₂ h)
            rw [himg]
            exact (Finset.sum_le_sum_of_subset_of_nonneg hgsub
              (fun d _ _ => pow_nonneg hr_pos.le d)).trans
              (geom_sum_le_four r hr_pos.le hr_le (M + 2))
          exact mul_le_mul_of_nonneg_right hgeom2 (sq_nonneg _)
      _ = 4 * ∑ j ∈ Finset.Icc 4 M, (α' j) ^ 2 := by rw [← Finset.mul_sum]
  have halpha_sum : ∑ j ∈ Finset.Icc 4 M, (α' j) ^ 2 ≤ 50176 * K_bound ^ 2 := by
    have hIcc4 : Finset.Icc 4 M = insert 4 (Finset.Icc 5 M) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have h4not : (4 : ℕ) ∉ Finset.Icc 5 M := by simp
    rw [hIcc4, Finset.sum_insert h4not, hα'_4]
    have hα4_nonneg : 0 ≤ (∑ k ∈ Finset.range 32, wt k) / 4 :=
      div_nonneg (Finset.sum_nonneg fun k _ => hwt k) (by norm_num)
    have hα4_sq : ((∑ k ∈ Finset.range 32, wt k) / 4) ^ 2 ≤ (8 * K_bound) ^ 2 := by
      apply pow_le_pow_left₀ hα4_nonneg
      linarith
    have htail_eq : ∑ j ∈ Finset.Icc 5 M, (α' j) ^ 2 = ∑ j ∈ Finset.Icc 5 M, (bandWeight wt j) ^ 2 :=
      Finset.sum_congr rfl fun j hj => by rw [hα'_ge5 j (Finset.mem_Icc.mp hj).1]
    rw [htail_eq]
    have hnum : (8 * K_bound) ^ 2 + 3072 * K_bound ^ 2 ≤ 50176 * K_bound ^ 2 := by
      have hk2 : 0 ≤ K_bound ^ 2 := sq_nonneg _
      nlinarith
    linarith
  calc ∑ m ∈ Finset.Icc 5 M,
        ((∑ k ∈ Finset.range (2 ^ (m + 1)), wt k) / Real.sqrt ((2 ^ (m + 1) : ℕ) : ℝ)) ^ 2
      = ∑ m ∈ Finset.Icc 5 M, (∑ j ∈ Finset.Icc 4 m, r ^ (m + 1 - j) * α' j) ^ 2 :=
          Finset.sum_congr rfl fun m hm => by rw [hscale_eq m hm]
    _ ≤ ∑ m ∈ Finset.Icc 5 M, 4 * ∑ j ∈ Finset.Icc 4 m, r ^ (m + 1 - j) * (α' j) ^ 2 :=
          Finset.sum_le_sum hcs_m
    _ = 4 * ∑ m ∈ Finset.Icc 5 M, ∑ j ∈ Finset.Icc 4 m, r ^ (m + 1 - j) * (α' j) ^ 2 := by
          rw [← Finset.mul_sum]
    _ ≤ 4 * (4 * ∑ j ∈ Finset.Icc 4 M, (α' j) ^ 2) := mul_le_mul_of_nonneg_left hsum_swap (by norm_num)
    _ ≤ 4 * (4 * (50176 * K_bound ^ 2)) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left halpha_sum (by norm_num)) (by norm_num)
    _ = 802816 * K_bound ^ 2 := by ring

private lemma core_dyadic_scale_inequality
    (v u : ℕ → ℂ) (D_Q D_P : ℝ) (hDQ : 0 ≤ D_Q) (hDP : 0 ≤ D_P) (M : ℕ) (hM : 5 ≤ M)
    (hred : ∀ R : Finset ℕ, (∀ i ∈ R, i < 2 ^ (M + 1)) → IsRedClique R →
      ∑ i ∈ R, ‖v i‖ ≤ 4 * D_Q)
    (hblue : ∀ B : Finset ℕ, (∀ i ∈ B, i < 2 ^ (M + 1)) → IsBlueClique B →
      ∑ i ∈ B, ‖u i‖ ≤ 4 * D_P)
    (hconv : ∀ n : ℕ, ∑ i ∈ Finset.range (n + 1), v i * u (n - i) = 1) :
    ((M - 4 : ℕ) : ℝ) ≤ 802816 * (4 * D_Q) * (4 * D_P) := by
  let wv : ℕ → ℝ := fun k => ‖v k‖
  let wu : ℕ → ℝ := fun k => ‖u k‖
  have hwv_nonneg : ∀ k, 0 ≤ wv k := fun k => norm_nonneg _
  have hwu_nonneg : ∀ k, 0 ≤ wu k := fun k => norm_nonneg _
  have h32_v : ∑ k ∈ Finset.range 32, wv k ≤ 32 * (4 * D_Q) := by
    have hpt : ∀ k ∈ Finset.range 32, wv k ≤ 4 * D_Q := by
      intro k hk
      have hk32 := Finset.mem_range.mp hk
      have hpow : 32 ≤ 2 ^ (M + 1) := by
        calc 32 = 2 ^ 5 := by decide
          _ ≤ 2 ^ (M + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      have hsing := hred {k} (fun i hi => by
        rw [Finset.mem_singleton.mp hi]; omega)
        (fun i hi j hj hij => by
          rw [Finset.mem_singleton.mp hi, Finset.mem_singleton.mp hj] at hij
          omega)
      simpa [wv] using hsing
    calc ∑ k ∈ Finset.range 32, wv k ≤ ∑ _k ∈ Finset.range 32, (4 * D_Q) := Finset.sum_le_sum hpt
      _ = 32 * (4 * D_Q) := by simp
  have h32_u : ∑ k ∈ Finset.range 32, wu k ≤ 32 * (4 * D_P) := by
    have hpt : ∀ k ∈ Finset.range 32, wu k ≤ 4 * D_P := by
      intro k hk
      have hk32 := Finset.mem_range.mp hk
      have hpow : 32 ≤ 2 ^ (M + 1) := by
        calc 32 = 2 ^ 5 := by decide
          _ ≤ 2 ^ (M + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      have hsing := hblue {k} (fun i hi => by
        rw [Finset.mem_singleton.mp hi]; omega)
        (fun i hi j hj hij => by
          rw [Finset.mem_singleton.mp hi, Finset.mem_singleton.mp hj] at hij
          omega)
      simpa [wu] using hsing
    calc ∑ k ∈ Finset.range 32, wu k ≤ ∑ _k ∈ Finset.range 32, (4 * D_P) := Finset.sum_le_sum hpt
      _ = 32 * (4 * D_P) := by simp
  have hbands_v : ∑ m ∈ Finset.Icc 5 M, (bandWeight wv m) ^ 2 ≤ 3072 * (4 * D_Q) ^ 2 :=
    dyadic_band_l2_bound hwv_nonneg (Or.inl rfl) (by positivity) M
      (fun S hSlt hS => hred S hSlt (fun i hi j hj hij => by
        simpa [IsRedClique] using hS i hi j hj hij))
  have hbands_u : ∑ m ∈ Finset.Icc 5 M, (bandWeight wu m) ^ 2 ≤ 3072 * (4 * D_P) ^ 2 :=
    dyadic_band_l2_bound hwu_nonneg (Or.inr rfl) (by positivity) M
      (fun S hSlt hS => hblue S hSlt (fun i hi j hj hij => by
        have h := hS i hi j hj hij
        have hne : ((-1 : ℝ) = 1) ↔ False := by norm_num
        simp only [hne, decide_false] at h
        exact h))
  have hscale_v := dyadic_l2_scale_bound wv hwv_nonneg M hM (4 * D_Q) (by positivity) h32_v hbands_v
  have hscale_u := dyadic_l2_scale_bound wu hwu_nonneg M hM (4 * D_P) (by positivity) h32_u hbands_u
  let f : ℕ → ℝ := fun m =>
    (∑ k ∈ Finset.range (2 ^ (m + 1)), wv k) / Real.sqrt ((2 ^ (m + 1) : ℕ) : ℝ)
  let g : ℕ → ℝ := fun m =>
    (∑ k ∈ Finset.range (2 ^ (m + 1)), wu k) / Real.sqrt ((2 ^ (m + 1) : ℕ) : ℝ)
  have hprod_ge_one : ∀ m ∈ Finset.Icc 5 M, 1 ≤ f m * g m := by
    intro m _
    have hL : (0 : ℝ) < ((2 ^ (m + 1) : ℕ) : ℝ) := by positivity
    have hVU := V_mul_U_ge v u hconv (2 ^ (m + 1))
    have hsq : Real.sqrt ((2 ^ (m + 1) : ℕ) : ℝ) * Real.sqrt ((2 ^ (m + 1) : ℕ) : ℝ) =
        ((2 ^ (m + 1) : ℕ) : ℝ) := Real.mul_self_sqrt hL.le
    calc (1 : ℝ) = ((2 ^ (m + 1) : ℕ) : ℝ) / ((2 ^ (m + 1) : ℕ) : ℝ) := (div_self hL.ne').symm
      _ ≤ ((∑ k ∈ Finset.range (2 ^ (m + 1)), wv k) *
            (∑ k ∈ Finset.range (2 ^ (m + 1)), wu k)) / ((2 ^ (m + 1) : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right hVU hL.le
      _ = f m * g m := by
          simp only [f, g]
          rw [div_mul_div_comm, hsq]
  have hcard_Icc : (Finset.Icc 5 M).card = M - 4 := by
    rw [Nat.card_Icc]
    omega
  have hsum_ge : ((M - 4 : ℕ) : ℝ) ≤ ∑ m ∈ Finset.Icc 5 M, f m * g m := by
    calc ((M - 4 : ℕ) : ℝ) = ∑ _m ∈ Finset.Icc 5 M, (1 : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one, hcard_Icc]
      _ ≤ ∑ m ∈ Finset.Icc 5 M, f m * g m := Finset.sum_le_sum hprod_ge_one
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 5 M) f g
  have hsq_le : ((M - 4 : ℕ) : ℝ) ^ 2 ≤ (802816 * (4 * D_Q) * (4 * D_P)) ^ 2 := by
    calc ((M - 4 : ℕ) : ℝ) ^ 2
        ≤ (∑ m ∈ Finset.Icc 5 M, f m * g m) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hsum_ge 2
      _ ≤ (∑ m ∈ Finset.Icc 5 M, (f m) ^ 2) * (∑ m ∈ Finset.Icc 5 M, (g m) ^ 2) := hcs
      _ ≤ (802816 * (4 * D_Q) ^ 2) * (802816 * (4 * D_P) ^ 2) :=
          mul_le_mul hscale_v hscale_u (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
      _ = (802816 * (4 * D_Q) * (4 * D_P)) ^ 2 := by ring
  exact le_of_sq_le_sq hsq_le (by positivity)

/-- `rotationBinaryCode` admits no bounded thin complex factorization. -/
theorem rotationBinaryCode_no_bounded_thin_factors :
    ¬ ∃ P Q : WordSeries Bool ℂ,
      IsBoundedComplex P ∧ IsBoundedComplex Q ∧
      IsThin (wsSupport P) ∧ IsThin (wsSupport Q) ∧
      wsSub (wsChar rotationBinaryCode) wsOne = wsMul (wsMul P (wsSub (wsAlpha Bool) wsOne)) Q := by
  intro hex
  obtain ⟨F⟩ := BoundedThinComplexFactors.of_exists hex
  let D_Q : ℝ :=
    2 * (((hDict3 .sep ++ F.Q_omitted ++ [false] ++ hDict3 .sep).length + 1 : ℕ) : ℝ) * F.Q_bound
  let D_P : ℝ :=
    2 * (((hDict3 .sep ++ F.P_omitted ++ [false] ++ hDict3 .sep).length + 1 : ℕ) : ℝ) * F.P_bound
  have hDQ : 0 ≤ D_Q := by have := F.Q_bound_nonneg; positivity
  have hDP : 0 ≤ D_P := by have := F.P_bound_nonneg; positivity
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (802816 * (4 * D_Q) * (4 * D_P))
  let M : ℕ := M₀ + 5
  obtain ⟨hred, hblue, hconv⟩ := unary_clique_bounds_and_convolution F (2 ^ (M + 1))
  have hbound := core_dyadic_scale_inequality
    (fun i => F.Q (List.replicate i false)) (fun i => F.P (List.replicate i false))
    D_Q D_P hDQ hDP M (by omega) hred hblue hconv
  have hM_gt : (M₀ : ℝ) < ((M - 4 : ℕ) : ℝ) := by
    have : M₀ < M - 4 := by omega
    exact_mod_cast this
  linarith

/-- `rotationBinaryCode` admits no bounded thin rational factorization. -/
theorem rotationBinaryCode_no_rat_factors :
    ¬ ∃ P Q : WordSeries Bool ℚ,
      IsBoundedRat P ∧ IsBoundedRat Q ∧
      IsThin (wsSupport P) ∧ IsThin (wsSupport Q) ∧
      wsSub (wsChar rotationBinaryCode) wsOne = wsMul (wsMul P (wsSub (wsAlpha Bool) wsOne)) Q :=
  no_rat_factors_of_no_complex_factors rotationBinaryCode_no_bounded_thin_factors

/-- Full mathematical bundle for the second binary counterexample (Appendix A). -/
theorem rotation_counterexample_math :
    rotationBinaryCode.Infinite ∧
    ¬ Language.IsRegular rotationBinaryCode ∧
    IsThin rotationBinaryCode ∧
    IsMaximalCode rotationBinaryCode ∧
    ¬ ∃ P Q : WordSeries Bool ℂ,
      IsBoundedComplex P ∧ IsBoundedComplex Q ∧
      IsThin (wsSupport P) ∧ IsThin (wsSupport Q) ∧
      wsSub (wsChar rotationBinaryCode) wsOne = wsMul (wsMul P (wsSub (wsAlpha Bool) wsOne)) Q :=
  ⟨rotationBinaryCode_infinite, rotationBinaryCode_not_isRegular, rotationBinaryCode_isThin,
    rotationBinaryCode_isMaximalCode, rotationBinaryCode_no_bounded_thin_factors⟩

/-- `Nat.log 2 N` tradeoff for finite truncations `rotationTruncBinaryCode N`. -/
theorem rotation_truncation_nat_log_tradeoff :
    (∀ N : ℕ, IsMaximalCode (rotationTruncBinaryCode N) ∧
      Language.IsRegular (rotationTruncBinaryCode N)) ∧
    ∃ c : ℝ, 0 < c ∧ ∀ N ≥ 64, ∀ F : BoundedThinComplexFactors Bool (rotationTruncBinaryCode N),
      c * ((Nat.log 2 N - 5 : ℕ) : ℝ) ≤
        ((F.P_omitted.length + 1 : ℕ) : ℝ) * ((F.Q_omitted.length + 1 : ℕ) : ℝ) *
          F.P_bound * F.Q_bound := by
  refine ⟨fun N => ⟨rotationTruncBinaryCode_isMaximalCode N, rotationTruncBinaryCode_isRegular N⟩, ?_⟩
  let Cconst : ℝ := 802816 * 4 * 12 * 4 * 12
  refine ⟨Cconst⁻¹, by norm_num [Cconst], fun N hN F => ?_⟩
  have hlog_ge : 6 ≤ Nat.log 2 N := by
    rw [Nat.le_log_iff_pow_le (by decide) (by omega)]
    norm_num
    omega
  let M : ℕ := Nat.log 2 N - 1
  have hM5 : 5 ≤ M := by omega
  have hpow_le_N : 2 ^ (M + 1) ≤ N := by
    rw [show M + 1 = Nat.log 2 N by omega]
    exact Nat.pow_log_le_self 2 (by omega)
  let D_Q : ℝ :=
    2 * (((hDict3 .sep ++ F.Q_omitted ++ [false] ++ hDict3 .sep).length + 1 : ℕ) : ℝ) * F.Q_bound
  let D_P : ℝ :=
    2 * (((hDict3 .sep ++ F.P_omitted ++ [false] ++ hDict3 .sep).length + 1 : ℕ) : ℝ) * F.P_bound
  have hQb : 0 ≤ F.Q_bound := F.Q_bound_nonneg
  have hPb : 0 ≤ F.P_bound := F.P_bound_nonneg
  have hDQ : 0 ≤ D_Q := by positivity
  have hDP : 0 ≤ D_P := by positivity
  obtain ⟨hred, hblue, hconv⟩ := unary_clique_bounds_and_convolution_trunc N F
  have hbound := core_dyadic_scale_inequality
    (fun i => F.Q (List.replicate i false)) (fun i => F.P (List.replicate i false))
    D_Q D_P hDQ hDP M hM5
    (fun R hRlt hR => hred R (fun i hi => lt_of_lt_of_le (hRlt i hi) hpow_le_N) hR)
    (fun B hBlt hB => hblue B (fun i hi => lt_of_lt_of_le (hBlt i hi) hpow_le_N) hB)
    hconv
  have hDQ_le : D_Q ≤ 12 * ((F.Q_omitted.length + 1 : ℕ) : ℝ) * F.Q_bound := by
    have hlen : (hDict3 .sep ++ F.Q_omitted ++ [false] ++ hDict3 .sep).length + 1 ≤
        6 * (F.Q_omitted.length + 1) := by
      simp [hDict3]
      omega
    have hlen_r : (((hDict3 .sep ++ F.Q_omitted ++ [false] ++ hDict3 .sep).length + 1 : ℕ) : ℝ) ≤
        6 * ((F.Q_omitted.length + 1 : ℕ) : ℝ) := by
      exact_mod_cast hlen
    calc D_Q = 2 * (((hDict3 .sep ++ F.Q_omitted ++ [false] ++ hDict3 .sep).length + 1 : ℕ) : ℝ) * F.Q_bound := rfl
      _ ≤ 2 * (6 * ((F.Q_omitted.length + 1 : ℕ) : ℝ)) * F.Q_bound := by
          gcongr
      _ = 12 * ((F.Q_omitted.length + 1 : ℕ) : ℝ) * F.Q_bound := by ring
  have hDP_le : D_P ≤ 12 * ((F.P_omitted.length + 1 : ℕ) : ℝ) * F.P_bound := by
    have hlen : (hDict3 .sep ++ F.P_omitted ++ [false] ++ hDict3 .sep).length + 1 ≤
        6 * (F.P_omitted.length + 1) := by
      simp [hDict3]
      omega
    have hlen_r : (((hDict3 .sep ++ F.P_omitted ++ [false] ++ hDict3 .sep).length + 1 : ℕ) : ℝ) ≤
        6 * ((F.P_omitted.length + 1 : ℕ) : ℝ) := by
      exact_mod_cast hlen
    calc D_P = 2 * (((hDict3 .sep ++ F.P_omitted ++ [false] ++ hDict3 .sep).length + 1 : ℕ) : ℝ) * F.P_bound := rfl
      _ ≤ 2 * (6 * ((F.P_omitted.length + 1 : ℕ) : ℝ)) * F.P_bound := by
          gcongr
      _ = 12 * ((F.P_omitted.length + 1 : ℕ) : ℝ) * F.P_bound := by ring
  have hM_eq : M - 4 = Nat.log 2 N - 5 := by omega
  have hcomb : ((Nat.log 2 N - 5 : ℕ) : ℝ) ≤
      Cconst * (((F.P_omitted.length + 1 : ℕ) : ℝ) * ((F.Q_omitted.length + 1 : ℕ) : ℝ) *
        F.P_bound * F.Q_bound) := by
    calc ((Nat.log 2 N - 5 : ℕ) : ℝ) = ((M - 4 : ℕ) : ℝ) := by rw [hM_eq]
      _ ≤ 802816 * (4 * D_Q) * (4 * D_P) := hbound
      _ ≤ 802816 * (4 * (12 * ((F.Q_omitted.length + 1 : ℕ) : ℝ) * F.Q_bound)) *
            (4 * (12 * ((F.P_omitted.length + 1 : ℕ) : ℝ) * F.P_bound)) := by
          gcongr
      _ = Cconst * (((F.P_omitted.length + 1 : ℕ) : ℝ) * ((F.Q_omitted.length + 1 : ℕ) : ℝ) *
            F.P_bound * F.Q_bound) := by
          simp only [Cconst]
          ring
  rw [inv_mul_le_iff₀ (by norm_num [Cconst])]
  exact hcomb

/-- `Ω(log N)` lower bound on factor complexity for finite truncations `rotationTruncBinaryCode N`. -/
theorem rotation_truncation_log_tradeoff :
    (∀ N : ℕ, IsMaximalCode (rotationTruncBinaryCode N) ∧
      Language.IsRegular (rotationTruncBinaryCode N)) ∧
    ∃ c : ℝ, 0 < c ∧ ∀ N ≥ 64, ∀ F : BoundedThinComplexFactors Bool (rotationTruncBinaryCode N),
      c * Real.log (N : ℝ) ≤
        ((F.P_omitted.length + 1 : ℕ) : ℝ) * ((F.Q_omitted.length + 1 : ℕ) : ℝ) *
          F.P_bound * F.Q_bound := by
  obtain ⟨hreg, c₀, hc₀, hnat⟩ := rotation_truncation_nat_log_tradeoff
  refine ⟨hreg, c₀ / (7 * Real.log 2), ?_, fun N hN F => ?_⟩
  · have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  · have hlog_ge : 6 ≤ Nat.log 2 N := by
      rw [Nat.le_log_iff_pow_le (by decide) (by omega)]
      norm_num
      omega
    have hN_lt : (N : ℝ) < ((2 ^ (Nat.log 2 N + 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) N
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hlogN_lt : Real.log (N : ℝ) ≤ ((Nat.log 2 N + 1 : ℕ) : ℝ) * Real.log 2 := by
      have h1 : Real.log (N : ℝ) ≤ Real.log ((2 : ℝ) ^ (Nat.log 2 N + 1)) :=
        Real.log_le_log hN_pos (by exact_mod_cast hN_lt.le)
      rwa [Real.log_pow] at h1
    have hlin : Nat.log 2 N + 1 ≤ 7 * (Nat.log 2 N - 5) := by omega
    have hlin_r : ((Nat.log 2 N + 1 : ℕ) : ℝ) ≤ 7 * ((Nat.log 2 N - 5 : ℕ) : ℝ) := by
      exact_mod_cast hlin
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlogN_le : Real.log (N : ℝ) / (7 * Real.log 2) ≤ ((Nat.log 2 N - 5 : ℕ) : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      calc Real.log (N : ℝ) ≤ ((Nat.log 2 N + 1 : ℕ) : ℝ) * Real.log 2 := hlogN_lt
        _ ≤ (7 * ((Nat.log 2 N - 5 : ℕ) : ℝ)) * Real.log 2 :=
            mul_le_mul_of_nonneg_right hlin_r hlog2.le
        _ = ((Nat.log 2 N - 5 : ℕ) : ℝ) * (7 * Real.log 2) := by ring
    calc (c₀ / (7 * Real.log 2)) * Real.log (N : ℝ)
        = c₀ * (Real.log (N : ℝ) / (7 * Real.log 2)) := by ring
      _ ≤ c₀ * ((Nat.log 2 N - 5 : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hlogN_le hc₀.le
      _ ≤ ((F.P_omitted.length + 1 : ℕ) : ℝ) * ((F.Q_omitted.length + 1 : ℕ) : ℝ) *
            F.P_bound * F.Q_bound := hnat N hN F

end ContradictionAndTruncation

end RotationTests

end BoundedCodeFactors
