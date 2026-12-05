import ComplexityFMCInclusion.TM2Algorithms
import ComplexityFMCInclusion.UnboundedCore
import ComplexityFMCInclusion.TM2PolyCore
import ComplexityFMCInclusion.SourceHardness

/-!
# Theorem 1 (`thm:unbounded`): Complexity of Variable-Alphabet Finite Maximal Code Inclusion

This module combines the polynomial-time Section 3 `Turing.FinTM2` reduction and `InNP`
verifiers from `ComplexityFMCInclusion.TM2Algorithms` with the mathematical core from
`ComplexityFMCInclusion.UnboundedCore` to prove **Theorem 1 (`thm:unbounded`)** of the paper:

1. **Correctness & Witness/Exclusion Guarantees (`unboundedReduction_correct`)**:
   For every NAE-3SAT instance `Φ`, the generated dictionary `D(Φ)` over
   `Fin (20 * Φ.numVars + 9 * Φ.clauses.length + 2)` is always a valid code of max word length
   `≤ 30`; `Φ` is NAE-satisfiable iff `D(Φ)` has an ordinary/positive finite maximal completion
   (unbounded or with any length cap `L ≥ 61`); satisfiable inputs admit a positive completion of
   word length `≤ 61` and size `≤ 20000000 * (Φ.numVars + Φ.clauses.length + 1)^4`; and
   unsatisfiable inputs exclude all finite maximal completions over any finite superalphabet.
2. **Unbounded NP-Hardness**:
   - `theorem_1_unbounded_ordinary_hard : PolyManyOneReducible NAE3SATLanguage VarAlphaFMCInclusion`
   - `theorem_1_unbounded_positive_hard : PolyManyOneReducible NAE3SATLanguage VarAlphaPosFMCInclusion`
3. **Fixed-Cap NP-Completeness (`L ≥ 61`)**:
   - `theorem_1_fixed_cap_ordinary_np_complete`
   - `theorem_1_fixed_cap_positive_np_complete`
4. **Bundled Theorem 1 (`theorem_1_unbounded`)**.
-/

set_option autoImplicit false

namespace ComplexityFMCInclusion

open ReutenauerFactorization BoundedCodeFactors BinaryNonfreeFactorization

section Bridge

/-- Convert a `TM2Algorithms.NAE3SATInst` into an `Unbounded.NAE3Formula`. -/
def NAE3SATInst.toFormula (Φ : NAE3SATInst) : Unbounded.NAE3Formula :=
  ⟨Φ.numVars, Φ.clauses⟩

theorem nae3satInst_satisfiable_iff_toFormula (Φ : NAE3SATInst) :
    Φ.Satisfiable ↔ Φ.toFormula.Satisfiable := by
  rfl

private theorem finRange_map_val (n : ℕ) :
    (List.finRange n).map Fin.val = List.range n := by
  refine List.ext_getElem (by simp) fun i hi _ => by
    simp

private theorem clauses_zipIdx_eq {α : Type*} (l : List α) :
    l.zipIdx = (List.finRange l.length).map (fun j => (l[j], j.val)) := by
  refine List.ext_getElem (by simp) fun i hi _ => by
    simp

private theorem finRange_three_eq_list : List.finRange 3 = [0, 1, 2] := rfl

private theorem clauseWordList_map_val {N : ℕ} (g : GateSpec (Fin N))
    (hl : ∀ l : LocalGateLetter, (g.letter l).val = (g.letter .c).val + l.toNat) :
    g.clauseWordList.map (List.map Fin.val) =
      clauseWordsNat g.x₁.val g.x₂.val g.x₃.val (g.letter .c).val := by
  dsimp [GateSpec.clauseWordList, clauseWordsNat]
  rw [finRange_three_eq_list]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_cons, List.map_nil,
    List.map_append, List.map_replicate, slotDist, GateSpec.slotL, GateSpec.slotR,
    GateSpec.slotVar]
  rw [hl .s, hl .t, hl .l1, hl .l2, hl .l3, hl .r1, hl .r2, hl .r3]
  simp only [LocalGateLetter.toNat]
  rfl

private theorem varGate1_letter_val (Φ : NAE3SATInst) (v : Fin Φ.numVars) (l : LocalGateLetter) :
    ((Unbounded.varGate1Spec Φ.toFormula (fun _ => false) v).letter l).val =
      ((Unbounded.varGate1Spec Φ.toFormula (fun _ => false) v).letter .c).val + l.toNat := by
  simp [Unbounded.varGate1Spec, Unbounded.varGate1Letter, LocalGateLetter.toNat]

private theorem varGate2_letter_val (Φ : NAE3SATInst) (v : Fin Φ.numVars) (l : LocalGateLetter) :
    ((Unbounded.varGate2Spec Φ.toFormula (fun _ => false) v).letter l).val =
      ((Unbounded.varGate2Spec Φ.toFormula (fun _ => false) v).letter .c).val + l.toNat := by
  simp [Unbounded.varGate2Spec, Unbounded.varGate2Letter, LocalGateLetter.toNat]

private theorem clauseGate_letter_val (Φ : NAE3SATInst) (j : Fin Φ.clauses.length)
    (l : LocalGateLetter) :
    ((Unbounded.clauseGateSpec Φ.toFormula (fun _ => false) j).letter l).val =
      ((Unbounded.clauseGateSpec Φ.toFormula (fun _ => false) j).letter .c).val + l.toNat := by
  simp [Unbounded.clauseGateSpec, Unbounded.clauseGateLetter, LocalGateLetter.toNat]

private theorem flatMap_congr_eq {α β : Type*} (l : List α) {f g : α → List β}
    (h : ∀ x, f x = g x) : l.flatMap f = l.flatMap g := by
  congr 1
  exact funext h

/-- Exact list-level agreement between `Unbounded.unboundedDictList` and `TM2Algorithms.unboundedDict`. -/
theorem unboundedDictList_map_val (Φ : NAE3SATInst) :
    (Unbounded.unboundedDictList Φ.toFormula).map (List.map Fin.val) = unboundedDict Φ := by
  unfold Unbounded.unboundedDictList unboundedDict
  rw [List.map_append, List.map_append]
  congr 1
  · congr 1
    rw [List.map_flatMap, ← finRange_map_val Φ.numVars, List.flatMap_map]
    refine flatMap_congr_eq _ fun v => ?_
    simp only [List.map_append, List.map_cons, List.map_nil]
    have hxPos : (Unbounded.xPosLetter Φ.toFormula v).val = 2 + 2 * v.val := rfl
    have hxNeg : (Unbounded.xNegLetter Φ.toFormula v).val = 2 + 2 * v.val + 1 := rfl
    have h1 := clauseWordList_map_val
      (Unbounded.varGate1Spec Φ.toFormula (fun _ => false) v) (varGate1_letter_val Φ v)
    have h2 := clauseWordList_map_val
      (Unbounded.varGate2Spec Φ.toFormula (fun _ => false) v) (varGate2_letter_val Φ v)
    have h1' : (Unbounded.varGate1Spec Φ.toFormula (fun _ => false) v).x₁.val = 0 := rfl
    have h1'' : (Unbounded.varGate1Spec Φ.toFormula (fun _ => false) v).x₂.val = 2 + 2 * v.val := rfl
    have h1''' : (Unbounded.varGate1Spec Φ.toFormula (fun _ => false) v).x₃.val = 2 + 2 * v.val + 1 := rfl
    have h1c : ((Unbounded.varGate1Spec Φ.toFormula (fun _ => false) v).letter .c).val =
        2 + 2 * Φ.numVars + 18 * v.val := by
      simp [Unbounded.varGate1Spec, Unbounded.varGate1Letter, LocalGateLetter.toNat,
        NAE3SATInst.toFormula]
    have h2' : (Unbounded.varGate2Spec Φ.toFormula (fun _ => false) v).x₁.val = 1 := rfl
    have h2'' : (Unbounded.varGate2Spec Φ.toFormula (fun _ => false) v).x₂.val = 2 + 2 * v.val := rfl
    have h2''' : (Unbounded.varGate2Spec Φ.toFormula (fun _ => false) v).x₃.val = 2 + 2 * v.val + 1 := rfl
    have h2c : ((Unbounded.varGate2Spec Φ.toFormula (fun _ => false) v).letter .c).val =
        2 + 2 * Φ.numVars + 18 * v.val + 9 := by
      simp [Unbounded.varGate2Spec, Unbounded.varGate2Letter, LocalGateLetter.toNat,
        NAE3SATInst.toFormula]
    rw [hxPos, hxNeg, h1, h2, h1', h1'', h1''', h1c, h2', h2'', h2''', h2c]
  · rw [List.map_flatMap, clauses_zipIdx_eq Φ.clauses, List.flatMap_map]
    refine flatMap_congr_eq _ fun j => ?_
    dsimp only [Function.comp_def]
    rw [clauseWordList_map_val _ (clauseGate_letter_val Φ j)]
    have hlit : ∀ (l : Fin Φ.numVars × Bool) (fl : Bool),
        (Unbounded.litLetter Φ.toFormula l fl).val =
          if xor l.2 fl then 2 + 2 * l.1.val else 2 + 2 * l.1.val + 1 := by
      intro l fl
      dsimp [Unbounded.litLetter]
      cases xor l.2 fl <;> rfl
    have hc : ((Unbounded.clauseGateSpec Φ.toFormula (fun _ => false) j).letter .c).val =
        2 + 20 * Φ.numVars + 9 * j.val := by
      simp [Unbounded.clauseGateSpec, Unbounded.clauseGateLetter, LocalGateLetter.toNat,
        NAE3SATInst.toFormula]
    dsimp [Unbounded.clauseGateSpec]
    change clauseWordsNat
        (Unbounded.litLetter Φ.toFormula (Φ.clauses[j.val]).1 true).val
        (Unbounded.litLetter Φ.toFormula (Φ.clauses[j.val]).2.1 false).val
        (Unbounded.litLetter Φ.toFormula (Φ.clauses[j.val]).2.2 false).val
        ((Unbounded.clauseGateSpec Φ.toFormula (fun _ => false) j).letter .c).val = _
    rw [hc, hlit, hlit, hlit]
    rfl

/-- Exact set-level equality between `natWordListToFinSet` on `TM2Algorithms.unboundedDict Φ`
and `Unbounded.unboundedDict Φ.toFormula`. -/
theorem natWordListToFinSet_unboundedDict_eq (Φ : NAE3SATInst) :
    natWordListToFinSet (20 * Φ.numVars + 9 * Φ.clauses.length + 2) (unboundedDict Φ) =
      (Unbounded.unboundedDict Φ.toFormula : Set (List (Unbounded.UnboundedAlpha Φ.toFormula))) := by
  ext w
  let w' : List (Unbounded.UnboundedAlpha Φ.toFormula) := w
  have h1 : w ∈ natWordListToFinSet (20 * Φ.numVars + 9 * Φ.clauses.length + 2) (unboundedDict Φ) ↔
      w'.map Fin.val ∈ unboundedDict Φ := Iff.rfl
  have h2 : w' ∈ (Unbounded.unboundedDict Φ.toFormula : Set (List (Unbounded.UnboundedAlpha Φ.toFormula))) ↔
      w' ∈ Unbounded.unboundedDictList Φ.toFormula := by
    rw [Finset.mem_coe, Unbounded.unboundedDict, List.mem_toFinset]
  refine h1.trans (Iff.trans ?_ h2.symm)
  rw [← unboundedDictList_map_val Φ, List.mem_map]
  constructor
  · rintro ⟨u, hu, heq⟩
    have hinj : Function.Injective
        (List.map (Fin.val : Unbounded.UnboundedAlpha Φ.toFormula → ℕ)) :=
      List.map_injective_iff.mpr Fin.val_injective
    rwa [← hinj heq]
  · intro hw
    exact ⟨w', hw, rfl⟩

end Bridge

section EncodingProps

private theorem encodeVarCodeInst_ne_nil (A_size : ℕ) (D : List (List ℕ)) :
    encodeVarCodeInst A_size D ≠ [] := by
  intro h
  have hlen := congrArg List.length h
  simp [encodeVarCodeInst, encodePair_length] at hlen

private theorem encodeVarCodeInst_inj {A₁ A₂ : ℕ} {D₁ D₂ : List (List ℕ)}
    (h : encodeVarCodeInst A₁ D₁ = encodeVarCodeInst A₂ D₂) : A₁ = A₂ ∧ D₁ = D₂ := by
  have hp := encodePair_injective h
  have hA : A₁ = A₂ := by
    have := congrArg List.length hp.1
    simpa using this
  have hD : D₁ = D₂ :=
    List.map_injective_iff.mpr encodeNatWord_inj (encodeList_injective hp.2)
  exact ⟨hA, hD⟩

private theorem mem_varAlphaFMCInclusion_iff (A_size : ℕ) (D : List (List ℕ))
    (hD : ∀ w ∈ D, ∀ a ∈ w, a < A_size) :
    encodeVarCodeInst A_size D ∈ VarAlphaFMCInclusion ↔
      HasFMCCompletion A_size (natWordListToFinSet A_size D) := by
  constructor
  · rintro ⟨A', D', _, heq, hcomp⟩
    obtain ⟨rfl, rfl⟩ := encodeVarCodeInst_inj heq
    exact hcomp
  · intro hcomp
    exact ⟨A_size, D, hD, rfl, hcomp⟩

private theorem mem_varAlphaPosFMCInclusion_iff (A_size : ℕ) (D : List (List ℕ))
    (hD : ∀ w ∈ D, ∀ a ∈ w, a < A_size) :
    encodeVarCodeInst A_size D ∈ VarAlphaPosFMCInclusion ↔
      HasPosFMCCompletion A_size (natWordListToFinSet A_size D) := by
  constructor
  · rintro ⟨A', D', _, heq, hcomp⟩
    obtain ⟨rfl, rfl⟩ := encodeVarCodeInst_inj heq
    exact hcomp
  · intro hcomp
    exact ⟨A_size, D, hD, rfl, hcomp⟩

private theorem mem_varAlphaFMCInclusionCap_iff (L A_size : ℕ) (D : List (List ℕ))
    (hD : ∀ w ∈ D, ∀ a ∈ w, a < A_size) :
    encodeVarCodeInst A_size D ∈ VarAlphaFMCInclusionCap L ↔
      HasFMCCompletionCap L A_size (natWordListToFinSet A_size D) := by
  constructor
  · rintro ⟨A', D', _, heq, hcomp⟩
    obtain ⟨rfl, rfl⟩ := encodeVarCodeInst_inj heq
    exact hcomp
  · intro hcomp
    exact ⟨A_size, D, hD, rfl, hcomp⟩

private theorem mem_varAlphaPosFMCInclusionCap_iff (L A_size : ℕ) (D : List (List ℕ))
    (hD : ∀ w ∈ D, ∀ a ∈ w, a < A_size) :
    encodeVarCodeInst A_size D ∈ VarAlphaPosFMCInclusionCap L ↔
      HasPosFMCCompletionCap L A_size (natWordListToFinSet A_size D) := by
  constructor
  · rintro ⟨A', D', _, heq, hcomp⟩
    obtain ⟨rfl, rfl⟩ := encodeVarCodeInst_inj heq
    exact hcomp
  · intro hcomp
    exact ⟨A_size, D, hD, rfl, hcomp⟩

private theorem nil_notMem_varAlphaFMCInclusion : ([] : List Bool) ∉ VarAlphaFMCInclusion := by
  rintro ⟨A_size, D, _, hnil, _⟩
  exact encodeVarCodeInst_ne_nil A_size D hnil.symm

private theorem nil_notMem_varAlphaPosFMCInclusion : ([] : List Bool) ∉ VarAlphaPosFMCInclusion := by
  rintro ⟨A_size, D, _, hnil, _⟩
  exact encodeVarCodeInst_ne_nil A_size D hnil.symm

private theorem nil_notMem_varAlphaFMCInclusionCap (L : ℕ) :
    ([] : List Bool) ∉ VarAlphaFMCInclusionCap L := by
  rintro ⟨A_size, D, _, hnil, _⟩
  exact encodeVarCodeInst_ne_nil A_size D hnil.symm

private theorem nil_notMem_varAlphaPosFMCInclusionCap (L : ℕ) :
    ([] : List Bool) ∉ VarAlphaPosFMCInclusionCap L := by
  rintro ⟨A_size, D, _, hnil, _⟩
  exact encodeVarCodeInst_ne_nil A_size D hnil.symm

end EncodingProps

section ReductionAndTheorem1

/-- Complete correctness, witness-size, word-length, and superalphabet-exclusion properties of
the Section 3 reduction for every NAE-3SAT instance `Φ`. -/
theorem unboundedReduction_correct (Φ : NAE3SATInst) :
    let A_size := 20 * Φ.numVars + 9 * Φ.clauses.length + 2
    let D := natWordListToFinSet A_size (unboundedDict Φ)
    IsCode D ∧
    (∀ w ∈ D, w.length ≤ 30) ∧
    (∀ w ∈ unboundedDict Φ, ∀ a ∈ w, a < A_size) ∧
    (Φ.Satisfiable ↔ HasFMCCompletion A_size D) ∧
    (Φ.Satisfiable ↔ HasPosFMCCompletion A_size D) ∧
    (∀ L : ℕ, 61 ≤ L → (Φ.Satisfiable ↔ HasFMCCompletionCap L A_size D)) ∧
    (∀ L : ℕ, 61 ≤ L → (Φ.Satisfiable ↔ HasPosFMCCompletionCap L A_size D)) ∧
    (Φ.Satisfiable →
      ∃ (C P Q : Finset (List (Fin A_size))),
        IsMaximalCode (C : Set (List (Fin A_size))) ∧
        [] ∈ P ∧
        [] ∈ Q ∧
        (FPS.char (C : Set (List (Fin A_size))) : FPS (Fin A_size) ℤ) - 1 =
          (FPS.char (P : Set (List (Fin A_size))) : FPS (Fin A_size) ℤ) *
            (FPS.alpha (Fin A_size) - 1) * FPS.char (Q : Set (List (Fin A_size))) ∧
        D ⊆ (C : Set _) ∧
        (∀ w ∈ C, w.length ≤ 61) ∧
        C.card ≤ 20000000 * (Φ.numVars + Φ.clauses.length + 1) ^ 4) ∧
    (¬ Φ.Satisfiable →
      ∀ {A' : Type} [Fintype A'] (ι : Fin A_size → A'),
        Function.Injective ι →
        ¬ ∃ C' : Set (List A'), C'.Finite ∧ IsMaximalCode C' ∧ List.map ι '' D ⊆ C') := by
  intro A_size D
  have hD_eq : D = (Unbounded.unboundedDict Φ.toFormula : Set (List (Unbounded.UnboundedAlpha Φ.toFormula))) :=
    natWordListToFinSet_unboundedDict_eq Φ
  have hCode : IsCode D := by
    rw [hD_eq]
    exact Unbounded.unboundedDict_isCode Φ.toFormula
  have hLen30 : ∀ w ∈ D, w.length ≤ 30 := by
    intro w hw
    rw [hD_eq] at hw
    exact Unbounded.unboundedDict_length_le_30 Φ.toFormula w hw
  have hLt : ∀ w ∈ unboundedDict Φ, ∀ a ∈ w, a < A_size :=
    unboundedDict_lt Φ
  have hYes : Φ.Satisfiable →
      ∃ (C P Q : Finset (List (Fin A_size))),
        IsMaximalCode (C : Set (List (Fin A_size))) ∧
        [] ∈ P ∧
        [] ∈ Q ∧
        (FPS.char (C : Set (List (Fin A_size))) : FPS (Fin A_size) ℤ) - 1 =
          FPS.char (P : Set _) * (FPS.alpha (Fin A_size) - 1) * FPS.char (Q : Set _) ∧
        D ⊆ (C : Set _) ∧
        (∀ w ∈ C, w.length ≤ 61) ∧
        C.card ≤ 20000000 * (Φ.numVars + Φ.clauses.length + 1) ^ 4 := by
    intro hsat
    rw [nae3satInst_satisfiable_iff_toFormula] at hsat
    obtain ⟨C, P, Q, hmax, hP0, hQ0, heq, hsub, hlen, hcard⟩ :=
      Unbounded.unbounded_yes_positive_completion Φ.toFormula hsat
    rw [← hD_eq] at hsub
    exact ⟨C, P, Q, hmax, hP0, hQ0, heq, hsub, hlen, hcard⟩
  have hNo : ¬ Φ.Satisfiable →
      ∀ {A' : Type} [Fintype A'] (ι : Fin A_size → A'),
        Function.Injective ι →
        ¬ ∃ C' : Set (List A'), C'.Finite ∧ IsMaximalCode C' ∧ List.map ι '' D ⊆ C' := by
    intro hunsat A' _ ι hι
    rw [nae3satInst_satisfiable_iff_toFormula] at hunsat
    rw [hD_eq]
    exact Unbounded.unbounded_no_superalphabet Φ.toFormula hunsat ι hι
  have hNoBase : HasFMCCompletion A_size D → Φ.Satisfiable := by
    rintro ⟨C, hCfin, hCmax, hCD⟩
    rw [nae3satInst_satisfiable_iff_toFormula]
    rw [hD_eq] at hCD
    exact Unbounded.unbounded_no_base Φ.toFormula hCmax hCfin hCD
  have hPosCap : ∀ L : ℕ, 61 ≤ L → (Φ.Satisfiable ↔ HasPosFMCCompletionCap L A_size D) := by
    intro L hL
    constructor
    · intro hsat
      obtain ⟨C, P, Q, hmax, hP0, hQ0, heq, hsub, hlen, _⟩ := hYes hsat
      exact ⟨(C : Set _), C.finite_toSet, hmax, hsub, fun w hw => le_trans (hlen w hw) hL,
        P, Q, hP0, hQ0, heq⟩
    · rintro ⟨C, hCfin, hCmax, hCD, _, _⟩
      exact hNoBase ⟨C, hCfin, hCmax, hCD⟩
  have hOrdCap : ∀ L : ℕ, 61 ≤ L → (Φ.Satisfiable ↔ HasFMCCompletionCap L A_size D) := by
    intro L hL
    constructor
    · intro hsat
      obtain ⟨C, hCfin, hCmax, hCD, hlen, _⟩ := (hPosCap L hL).mp hsat
      exact ⟨C, hCfin, hCmax, hCD, hlen⟩
    · rintro ⟨C, hCfin, hCmax, hCD, _⟩
      exact hNoBase ⟨C, hCfin, hCmax, hCD⟩
  have hPos : Φ.Satisfiable ↔ HasPosFMCCompletion A_size D := by
    constructor
    · intro hsat
      obtain ⟨C, hCfin, hCmax, hCD, _, P, Q, hP0, hQ0, heq⟩ := (hPosCap 61 le_rfl).mp hsat
      exact ⟨C, hCfin, hCmax, hCD, P, Q, hP0, hQ0, heq⟩
    · rintro ⟨C, hCfin, hCmax, hCD, _⟩
      exact hNoBase ⟨C, hCfin, hCmax, hCD⟩
  have hOrd : Φ.Satisfiable ↔ HasFMCCompletion A_size D := by
    constructor
    · intro hsat
      obtain ⟨C, hCfin, hCmax, hCD, _⟩ := hPos.mp hsat
      exact ⟨C, hCfin, hCmax, hCD⟩
    · exact hNoBase
  exact ⟨hCode, hLen30, hLt, hOrd, hPos, hOrdCap, hPosCap, hYes, hNo⟩

private theorem mem_nae3satLanguage_encodeNAE3SAT_iff (Φ : NAE3SATInst) :
    encodeNAE3SAT Φ ∈ NAE3SATLanguage ↔ Φ.Satisfiable := by
  constructor
  · rintro ⟨Ψ, heq, hsat⟩
    rw [encodeNAE3SAT_injective heq]
    exact hsat
  · intro hsat
    exact ⟨Φ, rfl, hsat⟩

private theorem notMem_nae3satLanguage_of_invalid {x : List Bool} (hx : isValidNAE3SAT x = false) :
    x ∉ NAE3SATLanguage := by
  rintro ⟨Φ, rfl, _⟩
  have htrue := (isValidNAE3SAT_iff (encodeNAE3SAT Φ)).mpr ⟨Φ, rfl⟩
  rw [htrue] at hx
  cases hx

private theorem unboundedReductionMap_of_invalid {x : List Bool} (hx : isValidNAE3SAT x = false) :
    unboundedReductionMap x = [] := by
  simp [unboundedReductionMap, hx]

theorem unboundedReductionMap_mem_varAlphaFMCInclusion_iff (x : List Bool) :
    x ∈ NAE3SATLanguage ↔ unboundedReductionMap x ∈ VarAlphaFMCInclusion := by
  cases hv : isValidNAE3SAT x with
  | false =>
    have h1 := notMem_nae3satLanguage_of_invalid hv
    have h2 : unboundedReductionMap x ∉ VarAlphaFMCInclusion := by
      rw [unboundedReductionMap_of_invalid hv]
      exact nil_notMem_varAlphaFMCInclusion
    exact ⟨fun h => absurd h h1, fun h => absurd h h2⟩
  | true =>
    rcases (isValidNAE3SAT_iff x).mp hv with ⟨Φ, rfl⟩
    rw [mem_nae3satLanguage_encodeNAE3SAT_iff, unboundedReductionMap_encodeNAE3SAT,
      mem_varAlphaFMCInclusion_iff _ _ (unboundedDict_lt Φ)]
    exact (unboundedReduction_correct Φ).2.2.2.1

theorem unboundedReductionMap_mem_varAlphaPosFMCInclusion_iff (x : List Bool) :
    x ∈ NAE3SATLanguage ↔ unboundedReductionMap x ∈ VarAlphaPosFMCInclusion := by
  cases hv : isValidNAE3SAT x with
  | false =>
    have h1 := notMem_nae3satLanguage_of_invalid hv
    have h2 : unboundedReductionMap x ∉ VarAlphaPosFMCInclusion := by
      rw [unboundedReductionMap_of_invalid hv]
      exact nil_notMem_varAlphaPosFMCInclusion
    exact ⟨fun h => absurd h h1, fun h => absurd h h2⟩
  | true =>
    rcases (isValidNAE3SAT_iff x).mp hv with ⟨Φ, rfl⟩
    rw [mem_nae3satLanguage_encodeNAE3SAT_iff, unboundedReductionMap_encodeNAE3SAT,
      mem_varAlphaPosFMCInclusion_iff _ _ (unboundedDict_lt Φ)]
    exact (unboundedReduction_correct Φ).2.2.2.2.1

theorem unboundedReductionMap_mem_varAlphaFMCInclusionCap_iff (L : ℕ) (hL : 61 ≤ L)
    (x : List Bool) :
    x ∈ NAE3SATLanguage ↔ unboundedReductionMap x ∈ VarAlphaFMCInclusionCap L := by
  cases hv : isValidNAE3SAT x with
  | false =>
    have h1 := notMem_nae3satLanguage_of_invalid hv
    have h2 : unboundedReductionMap x ∉ VarAlphaFMCInclusionCap L := by
      rw [unboundedReductionMap_of_invalid hv]
      exact nil_notMem_varAlphaFMCInclusionCap L
    exact ⟨fun h => absurd h h1, fun h => absurd h h2⟩
  | true =>
    rcases (isValidNAE3SAT_iff x).mp hv with ⟨Φ, rfl⟩
    rw [mem_nae3satLanguage_encodeNAE3SAT_iff, unboundedReductionMap_encodeNAE3SAT,
      mem_varAlphaFMCInclusionCap_iff _ _ _ (unboundedDict_lt Φ)]
    exact (unboundedReduction_correct Φ).2.2.2.2.2.1 L hL

theorem unboundedReductionMap_mem_varAlphaPosFMCInclusionCap_iff (L : ℕ) (hL : 61 ≤ L)
    (x : List Bool) :
    x ∈ NAE3SATLanguage ↔ unboundedReductionMap x ∈ VarAlphaPosFMCInclusionCap L := by
  cases hv : isValidNAE3SAT x with
  | false =>
    have h1 := notMem_nae3satLanguage_of_invalid hv
    have h2 : unboundedReductionMap x ∉ VarAlphaPosFMCInclusionCap L := by
      rw [unboundedReductionMap_of_invalid hv]
      exact nil_notMem_varAlphaPosFMCInclusionCap L
    exact ⟨fun h => absurd h h1, fun h => absurd h h2⟩
  | true =>
    rcases (isValidNAE3SAT_iff x).mp hv with ⟨Φ, rfl⟩
    rw [mem_nae3satLanguage_encodeNAE3SAT_iff, unboundedReductionMap_encodeNAE3SAT,
      mem_varAlphaPosFMCInclusionCap_iff _ _ _ (unboundedDict_lt Φ)]
    exact (unboundedReduction_correct Φ).2.2.2.2.2.2.1 L hL

/-- Direct reduction `NAE3SATLanguage ≤ₚ VarAlphaFMCInclusion`. -/
theorem polyManyOneReducible_nae3sat_varAlphaFMCInclusion :
    PolyManyOneReducible NAE3SATLanguage VarAlphaFMCInclusion :=
  ⟨unboundedReductionMap, isPolyTimeFn_unboundedReductionMap,
    unboundedReductionMap_mem_varAlphaFMCInclusion_iff⟩

/-- Direct reduction `NAE3SATLanguage ≤ₚ VarAlphaPosFMCInclusion`. -/
theorem polyManyOneReducible_nae3sat_varAlphaPosFMCInclusion :
    PolyManyOneReducible NAE3SATLanguage VarAlphaPosFMCInclusion :=
  ⟨unboundedReductionMap, isPolyTimeFn_unboundedReductionMap,
    unboundedReductionMap_mem_varAlphaPosFMCInclusion_iff⟩

/-- Direct reduction `NAE3SATLanguage ≤ₚ VarAlphaFMCInclusionCap L` (`L ≥ 61`). -/
theorem polyManyOneReducible_nae3sat_varAlphaFMCInclusionCap (L : ℕ) (hL : 61 ≤ L) :
    PolyManyOneReducible NAE3SATLanguage (VarAlphaFMCInclusionCap L) :=
  ⟨unboundedReductionMap, isPolyTimeFn_unboundedReductionMap,
    unboundedReductionMap_mem_varAlphaFMCInclusionCap_iff L hL⟩

/-- Direct reduction `NAE3SATLanguage ≤ₚ VarAlphaPosFMCInclusionCap L` (`L ≥ 61`). -/
theorem polyManyOneReducible_nae3sat_varAlphaPosFMCInclusionCap (L : ℕ) (hL : 61 ≤ L) :
    PolyManyOneReducible NAE3SATLanguage (VarAlphaPosFMCInclusionCap L) :=
  ⟨unboundedReductionMap, isPolyTimeFn_unboundedReductionMap,
    unboundedReductionMap_mem_varAlphaPosFMCInclusionCap_iff L hL⟩

/-- Theorem 1 (ordinary unbounded inclusion): `VarAlphaFMCInclusion` is unconditionally
`NPHard` (`∀ L', InNP L' → PolyManyOneReducible L' VarAlphaFMCInclusion`). -/
theorem theorem_1_unbounded_ordinary_hard :
    NPHard VarAlphaFMCInclusion :=
  nae3sat_npHard.of_polyManyOneReducible polyManyOneReducible_nae3sat_varAlphaFMCInclusion

/-- Theorem 1 (positive unbounded inclusion): `VarAlphaPosFMCInclusion` is unconditionally
`NPHard` (`∀ L', InNP L' → PolyManyOneReducible L' VarAlphaPosFMCInclusion`). -/
theorem theorem_1_unbounded_positive_hard :
    NPHard VarAlphaPosFMCInclusion :=
  nae3sat_npHard.of_polyManyOneReducible polyManyOneReducible_nae3sat_varAlphaPosFMCInclusion

/-- Theorem 1 (fixed output-length bound `L ≥ 61`, ordinary): `VarAlphaFMCInclusionCap L`
is unconditionally `NPComplete` (`InNP` and `NPHard`). -/
theorem theorem_1_fixed_cap_ordinary_np_complete (L : ℕ) (hL : 61 ≤ L) :
    NPComplete (VarAlphaFMCInclusionCap L) :=
  ⟨varAlphaFMCInclusionCap_inNP L,
    nae3sat_npHard.of_polyManyOneReducible
      (polyManyOneReducible_nae3sat_varAlphaFMCInclusionCap L hL)⟩

/-- Theorem 1 (fixed output-length bound `L ≥ 61`, positive): `VarAlphaPosFMCInclusionCap L`
is unconditionally `NPComplete` (`InNP` and `NPHard`). -/
theorem theorem_1_fixed_cap_positive_np_complete (L : ℕ) (hL : 61 ≤ L) :
    NPComplete (VarAlphaPosFMCInclusionCap L) :=
  ⟨varAlphaPosFMCInclusionCap_inNP L,
    nae3sat_npHard.of_polyManyOneReducible
      (polyManyOneReducible_nae3sat_varAlphaPosFMCInclusionCap L hL)⟩

/-- **Theorem 1 (`thm:unbounded`)**:
For variable finite alphabets:
1. Ordinary and positive finite maximal code inclusion are unconditionally `NPHard`
   (via `unboundedReductionMap` from `NAE3SATLanguage`, which maps every `Φ : NAE3SATInst` to a
   valid code of max word length `≤ 30`).
2. For every fixed output-length bound `L ≥ 61`, both `VarAlphaFMCInclusionCap L` and
   `VarAlphaPosFMCInclusionCap L` are unconditionally `NPComplete` (`InNP` and `NPHard`).
3. On every satisfiable input `Φ`, the reduced dictionary has a polynomial-size positive finite
   maximal completion of word length `≤ 61` (`C.card ≤ 20000000 * (Φ.numVars + Φ.clauses.length + 1)^4`).
4. On every unsatisfiable input `Φ`, the reduced dictionary admits no finite maximal completion
   over any finite superalphabet. -/
theorem theorem_1_unbounded :
    NPHard VarAlphaFMCInclusion ∧
    NPHard VarAlphaPosFMCInclusion ∧
    (∀ L : ℕ, 61 ≤ L → NPComplete (VarAlphaFMCInclusionCap L)) ∧
    (∀ L : ℕ, 61 ≤ L → NPComplete (VarAlphaPosFMCInclusionCap L)) ∧
    IsPolyTimeFn unboundedReductionMap ∧
    (∀ x : List Bool,
      (x ∈ NAE3SATLanguage ↔ unboundedReductionMap x ∈ VarAlphaFMCInclusion) ∧
      (x ∈ NAE3SATLanguage ↔ unboundedReductionMap x ∈ VarAlphaPosFMCInclusion) ∧
      (∀ L : ℕ, 61 ≤ L →
        (x ∈ NAE3SATLanguage ↔ unboundedReductionMap x ∈ VarAlphaFMCInclusionCap L) ∧
        (x ∈ NAE3SATLanguage ↔ unboundedReductionMap x ∈ VarAlphaPosFMCInclusionCap L))) ∧
    (∀ Φ : NAE3SATInst,
      let A_size := 20 * Φ.numVars + 9 * Φ.clauses.length + 2
      let D := natWordListToFinSet A_size (unboundedDict Φ)
      unboundedReductionMap (encodeNAE3SAT Φ) = encodeVarCodeInst A_size (unboundedDict Φ) ∧
      IsCode D ∧
      (∀ w ∈ D, w.length ≤ 30) ∧
      (∀ w ∈ unboundedDict Φ, ∀ a ∈ w, a < A_size) ∧
      (Φ.Satisfiable →
        ∃ (C P Q : Finset (List (Fin A_size))),
          IsMaximalCode (C : Set (List (Fin A_size))) ∧
          [] ∈ P ∧
          [] ∈ Q ∧
          (FPS.char (C : Set (List (Fin A_size))) : FPS (Fin A_size) ℤ) - 1 =
            (FPS.char (P : Set (List (Fin A_size))) : FPS (Fin A_size) ℤ) *
              (FPS.alpha (Fin A_size) - 1) * FPS.char (Q : Set (List (Fin A_size))) ∧
          D ⊆ (C : Set _) ∧
          (∀ w ∈ C, w.length ≤ 61) ∧
          C.card ≤ 20000000 * (Φ.numVars + Φ.clauses.length + 1) ^ 4) ∧
      (¬ Φ.Satisfiable →
        ∀ {A' : Type} [Fintype A'] (ι : Fin A_size → A'),
          Function.Injective ι →
          ¬ ∃ C' : Set (List A'), C'.Finite ∧ IsMaximalCode C' ∧ List.map ι '' D ⊆ C')) := by
  refine ⟨theorem_1_unbounded_ordinary_hard, theorem_1_unbounded_positive_hard,
    theorem_1_fixed_cap_ordinary_np_complete, theorem_1_fixed_cap_positive_np_complete,
    isPolyTimeFn_unboundedReductionMap, ?_, ?_⟩
  · intro x
    exact ⟨unboundedReductionMap_mem_varAlphaFMCInclusion_iff x,
      unboundedReductionMap_mem_varAlphaPosFMCInclusion_iff x,
      fun L hL => ⟨unboundedReductionMap_mem_varAlphaFMCInclusionCap_iff L hL x,
        unboundedReductionMap_mem_varAlphaPosFMCInclusionCap_iff L hL x⟩⟩
  · intro Φ
    have hcorr := unboundedReduction_correct Φ
    exact ⟨unboundedReductionMap_encodeNAE3SAT Φ,
      hcorr.1, hcorr.2.1, hcorr.2.2.1, hcorr.2.2.2.2.2.2.2.1, hcorr.2.2.2.2.2.2.2.2⟩

end ReductionAndTheorem1

end ComplexityFMCInclusion
