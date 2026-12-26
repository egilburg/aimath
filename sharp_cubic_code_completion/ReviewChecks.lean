module

public import SharpCubicCodeCompletion

@[expose] public section

namespace SharpCubicCodeCompletion.Review

open BinaryNonfreeFactorization ComplexityFMCInclusion

def SymmetricObstruction {A : Type*} (a : A) (w : List A) : Prop :=
  ∃ (s : ℕ) (β γ : A), 1 ≤ s ∧ β ≠ a ∧ γ ≠ a ∧
    w = List.replicate s a ++ [β] ++ List.replicate s a ++
      [γ] ++ List.replicate s a ++ [β] ++ List.replicate s a

theorem paper_singleton_classification {A : Type*} [Fintype A] [DecidableEq A]
    (a : A) (w : List A) (hne : w ≠ []) (hcap : nonACount a w ≤ 3) :
    (¬ HasCapCompletion a 3 {w} ↔ SymmetricObstruction a w) ∧
    (SymmetricObstruction a w → HasCapCompletion a 4 {w}) := by
  have forgetOrder {n : ℕ} (h : HasCapCompletionOrder a 3 n {w}) :
      HasCapCompletion a 3 {w} := by
    obtain ⟨C, hfin, hmax, hsub, hbound, _⟩ := h
    exact ⟨C, hfin, hmax, hsub, hbound⟩
  have obstruct (hs : SymmetricObstruction a w) :
      ¬ HasCapCompletion a 3 {w} ∧ HasCapCompletion a 4 {w} := by
    obtain ⟨s, β, γ, hs, hβ, hγ, hw⟩ := hs
    have h : isExceptionalSingleton a w = some (s, s) :=
      (isExceptionalSingleton_eq_some_iff a w s s).mpr ⟨β, γ, hβ, hγ, hs, hs, hw⟩
    exact ⟨thm_single_exceptional_eq_impossible a hs h, thm_single_exceptional_eq_cap4 a hs h⟩
  refine ⟨⟨?_, fun hs => (obstruct hs).1⟩, fun hs => (obstruct hs).2⟩
  intro hno
  cases hclass : isExceptionalSingleton a w with
  | none =>
    obtain ⟨_, _, _, hpos⟩ := thm_single_nonexceptional a hne hcap hclass
    exact False.elim (hno (forgetOrder hpos))
  | some ij =>
    rcases ij with ⟨i, j⟩
    by_cases hij : i = j
    · subst j
      obtain ⟨β, γ, hβ, hγ, hi, _, hw⟩ :=
        (isExceptionalSingleton_eq_some_iff a w i i).mp hclass
      exact ⟨i, β, γ, hi, hβ, hγ, hw⟩
    · obtain ⟨⟨_, _, _, hpos⟩, _⟩ := thm_single_exceptional_ne_bounds a hij hclass
      exact False.elim (hno (forgetOrder hpos))

theorem sharp_at_height_one :
    HasCapCompletionOrder AB.a 3 2 {[AB.a, AB.b, AB.b, AB.a, AB.b]} ∧
    (∀ n < 2, ¬ HasCapCompletionOrder AB.a 3 n {[AB.a, AB.b, AB.b, AB.a, AB.b]}) := by
  simpa using thm_single_sharp_2H AB.a AB.b AB.b (by decide) (by decide) 1 (by decide)

/-! The source languages also handle the empty alphabet. The report assumes
a distinguished letter, so its complexity classes use nonempty alphabets. -/

private def totalCapLanguage (cap : ℕ) : Set (List Bool) :=
  {x | ∃ (q : ℕ) (D : List (List ℕ)),
    (∀ w ∈ D, ∀ c ∈ w, c < q) ∧ x = encodeVarCodeInst q D ∧
    if hq : q = 0 then D = []
    else HasCapCompletion (⟨0, Nat.pos_of_ne_zero hq⟩ : Fin q) cap
      (natWordListToFinSet q D)}

def paperCapLanguage (cap : ℕ) : Set (List Bool) :=
  {x | ∃ (q : ℕ) (hq : 1 ≤ q) (D : List (List ℕ)),
    x = encodeVarCodeInst q D ∧ (∀ w ∈ D, ∀ c ∈ w, c < q) ∧
    HasCapCompletion (⟨0, hq⟩ : Fin q) cap (natWordListToFinSet q D)}

private theorem paperCapLanguage_iff (cap : ℕ) (x : List Bool) :
    x ∈ paperCapLanguage cap ↔ x ∈ totalCapLanguage cap ∧ (pairFst x).isEmpty = false := by
  constructor
  · rintro ⟨q, hq, D, rfl, hD, hC⟩
    cases q with
    | zero => omega
    | succ q =>
      refine ⟨⟨q + 1, D, hD, rfl, ?_⟩, ?_⟩
      · simpa using hC
      · simp [encodeVarCodeInst, pairFst_encodePair]
  · rintro ⟨⟨q, D, hD, rfl, hC⟩, he⟩
    cases q with
    | zero => simp [encodeVarCodeInst, pairFst_encodePair] at he
    | succ q =>
      exact ⟨q + 1, Nat.succ_pos q, D, rfl, hD, by simpa using hC⟩

theorem paper_cap2_inP : InP (paperCapLanguage 2) := by
  obtain ⟨decider, hdecider, hcorrect⟩ := (show InP (totalCapLanguage 2) from cap2_inP)
  refine ⟨fun x => decider x && !(pairFst x).isEmpty,
    IsPolyTimeFn.boolAnd hdecider (IsPolyTimeFn.boolNot IsPolyTimeFn.fst.isEmpty), ?_⟩
  intro x
  rw [paperCapLanguage_iff]
  simp [hcorrect x]

private theorem paper_inNP {cap : ℕ} (h : InNP (totalCapLanguage cap)) :
    InNP (paperCapLanguage cap) := by
  obtain ⟨verifier, bound, hverifier, hcorrect⟩ := h
  refine ⟨fun z => verifier z && !(pairFst (pairFst z)).isEmpty, bound,
    IsPolyTimeFn.boolAnd hverifier
      (IsPolyTimeFn.boolNot (IsPolyTimeFn.fst.comp IsPolyTimeFn.fst).isEmpty), ?_⟩
  intro x
  rw [paperCapLanguage_iff]
  constructor
  · rintro ⟨hx, he⟩
    obtain ⟨w, hw, hv⟩ := (hcorrect x).mp hx
    exact ⟨w, hw, by simp [pairFst_encodePair, hv, he]⟩
  · rintro ⟨w, hw, hv⟩
    have hparts : verifier (encodePair x w) = true ∧ (pairFst x).isEmpty = false := by
      simpa [pairFst_encodePair] using hv
    exact ⟨(hcorrect x).mpr ⟨w, hw, hparts.1⟩, hparts.2⟩

private theorem yes_nonempty (cap : ℕ) :
    encodeVarCodeInst 1 [] ∈ paperCapLanguage cap := by
  refine ⟨1, le_rfl, [], rfl, by simp, ?_⟩
  apply (subsingleton_alpha_cap_iff (0 : Fin 1) cap _).mpr
  left
  ext w
  simp [natWordListToFinSet]

private theorem no_empty_word (cap : ℕ) :
    encodeVarCodeInst 1 [[]] ∉ paperCapLanguage cap := by
  rintro ⟨q, _, D, hx, _, hC⟩
  obtain ⟨rfl, rfl⟩ := encodeVarCodeInst_injective hx
  obtain ⟨_, _, hmax, hsub, _⟩ := hC
  have hnil : ([] : List (Fin 1)) ∈ natWordListToFinSet 1 [[]] := by
    simp [natWordListToFinSet]
  exact hmax.isCode.ne_nil (hsub hnil) rfl

private theorem total_empty_case (cap : ℕ) (x : List Bool)
    (he : (pairFst x).isEmpty = true) :
    x ∈ totalCapLanguage cap ↔ x = encodeVarCodeInst 0 [] := by
  constructor
  · rintro ⟨q, D, _, rfl, hC⟩
    cases q with
    | zero =>
      have hD : D = [] := hC
      subst D
      rfl
    | succ q => simp [encodeVarCodeInst, pairFst_encodePair] at he
  · rintro rfl
    exact ⟨0, [], by simp, rfl, rfl⟩

private def useNonemptyAlphabet (x : List Bool) : List Bool :=
  if (pairFst x).isEmpty then
    if x == encodeVarCodeInst 0 [] then encodeVarCodeInst 1 []
    else encodeVarCodeInst 1 [[]]
  else x

private theorem total_to_paper (cap : ℕ) :
    PolyManyOneReducible (totalCapLanguage cap) (paperCapLanguage cap) := by
  have heq := IsPolyTimeFn.id.eq (IsPolyTimeFn.const (encodeVarCodeInst 0 []))
  have hfixed := IsPolyTimeFn.ite heq (IsPolyTimeFn.const (encodeVarCodeInst 1 []))
    (IsPolyTimeFn.const (encodeVarCodeInst 1 [[]]))
  refine ⟨useNonemptyAlphabet, IsPolyTimeFn.ite IsPolyTimeFn.fst.isEmpty hfixed IsPolyTimeFn.id, ?_⟩
  intro x
  by_cases he : (pairFst x).isEmpty = true
  · rw [total_empty_case cap x he]
    unfold useNonemptyAlphabet
    rw [ite_eq_left he]
    by_cases hx : x = encodeVarCodeInst 0 [] <;>
      simp [hx, yes_nonempty, no_empty_word]
  · have he' := Bool.eq_false_iff.mpr he
    simp [useNonemptyAlphabet, he', paperCapLanguage_iff]

private theorem paper_npComplete {cap : ℕ} (h : NPComplete (totalCapLanguage cap)) :
    NPComplete (paperCapLanguage cap) :=
  ⟨paper_inNP h.1, h.2.of_polyManyOneReducible (total_to_paper cap)⟩

theorem paper_cap3_npComplete : NPComplete (paperCapLanguage 3) :=
  paper_npComplete varAlphaCap3_npComplete

#check paper_singleton_classification
#print axioms paper_singleton_classification
#check sharp_at_height_one
#print axioms sharp_at_height_one
#check paper_cap2_inP
#print axioms paper_cap2_inP
#check paper_cap3_npComplete
#print axioms paper_cap3_npComplete

end SharpCubicCodeCompletion.Review
