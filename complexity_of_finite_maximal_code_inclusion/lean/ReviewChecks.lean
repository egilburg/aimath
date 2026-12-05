import ComplexityFMCInclusion

/-! Statement checks for the input length bound and the duplicate-word regression. -/

namespace ComplexityFMCInclusion.Review

open BinaryNonfreeFactorization

/-- Explicit instances whose dictionary is a code with all words of length at most 30. -/
def AdmissibleInput30 : Set (List Bool) :=
  {x | ∃ (q : ℕ) (D : List (List ℕ)),
    x = encodeVarCodeInst q D ∧
    (∀ w ∈ D, ∀ a ∈ w, a < q) ∧
    IsCode (natWordListToFinSet q D) ∧
    ∀ w ∈ natWordListToFinSet q D, w.length ≤ 30}

theorem reduction_has_admissible_input (Φ : NAE3SATInst) :
    unboundedReductionMap (encodeNAE3SAT Φ) ∈ AdmissibleInput30 := by
  have hc := unboundedReduction_correct Φ
  exact ⟨_, _, unboundedReductionMap_encodeNAE3SAT Φ, hc.2.2.1, hc.1, hc.2.1⟩

theorem theorem_1_hardness_with_input_bound :
    NPHard (VarAlphaFMCInclusion ∩ AdmissibleInput30) ∧
    NPHard (VarAlphaPosFMCInclusion ∩ AdmissibleInput30) := by
  have admissible {x : List Bool} (hx : x ∈ NAE3SATLanguage) :
      unboundedReductionMap x ∈ AdmissibleInput30 := by
    rcases hx with ⟨Φ, rfl, _⟩
    exact reduction_has_admissible_input Φ
  refine ⟨nae3sat_npHard.of_polyManyOneReducible ?_,
    nae3sat_npHard.of_polyManyOneReducible ?_⟩
  · refine ⟨unboundedReductionMap, isPolyTimeFn_unboundedReductionMap, fun x => ?_⟩
    exact ⟨fun hx => ⟨(unboundedReductionMap_mem_varAlphaFMCInclusion_iff x).mp hx,
      admissible hx⟩, fun hx => (unboundedReductionMap_mem_varAlphaFMCInclusion_iff x).mpr hx.1⟩
  · refine ⟨unboundedReductionMap, isPolyTimeFn_unboundedReductionMap, fun x => ?_⟩
    exact ⟨fun hx => ⟨(unboundedReductionMap_mem_varAlphaPosFMCInclusion_iff x).mp hx,
      admissible hx⟩, fun hx => (unboundedReductionMap_mem_varAlphaPosFMCInclusion_iff x).mpr hx.1⟩

theorem duplicate_singleton_rejected_at_cap_one :
    encodePair (encodeBinDict [[AB.a], [AB.a]]) (natToBits 1) ∉ BinaryFMCInclusionCap ∧
    encodePair (encodeBinDict [[AB.a], [AB.a]]) (natToBits 1) ∉ BinaryPosFMCInclusionCap := by
  have impossible (D : List (List AB)) (L : ℕ) (h : 2 ^ L ≤ D.toFinset.card ^ 15)
      (henc : encodePair (encodeBinDict [[AB.a], [AB.a]]) (natToBits 1) =
        encodePair (encodeBinDict D) (natToBits L)) : False := by
    obtain ⟨hd, hl⟩ := encodePair_injective henc
    have hD := encodeBinDict_inj hd
    have hL : 1 = L := by
      simpa only [bitsToNat_natToBits] using congrArg bitsToNat hl
    subst D
    subst L
    have hcard : (([[AB.a], [AB.a]] : List (List AB)).toFinset).card = 1 := by simp
    rw [hcard] at h
    omega
  exact ⟨fun ⟨D, L, _, _, _, h, he, _⟩ => impossible D L h he,
    fun ⟨D, L, _, _, _, h, he, _⟩ => impossible D L h he⟩

#check theorem_1_hardness_with_input_bound
#print axioms theorem_1_hardness_with_input_bound
#check duplicate_singleton_rejected_at_cap_one
#print axioms duplicate_singleton_rejected_at_cap_one
#check duplicate_singleton_not_mem_binaryFMCInclusionSameLen
#print axioms duplicate_singleton_not_mem_binaryFMCInclusionSameLen

end ComplexityFMCInclusion.Review
