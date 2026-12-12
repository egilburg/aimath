import DecidingAbstractFreeness

set_option pp.funBinderTypes true
set_option pp.universes true

/-!
# Independent Statement Check — `DecidingAbstractFreeness` (accompanying paper,)

Checks concrete instantiations and exact statement endpoints matching every
clause of the accompanying paper (§1–§4 and Appendix), including concrete
specializations over `ℚ` and `ZMod 2` (`𝔽₂`) and alphabets of size `1`, `2`, `3`,
and arbitrary finite `A`.
-/

namespace FocusedStatementCheck

open DecidingAbstractFreeness

/-- §1 Main Theorem (general finite nonempty alphabet `A`, arbitrary basis universe `w`):
    decidable if `|A| = 1`, undecidable if `|A| ≥ 2` even for homogeneous inputs,
    both for `K`-algebra isomorphism and unital ring isomorphism. -/
theorem main_theorem_endpoint.{w}
    (K : Type) [Field K] [DecidableEq K] [Primcodable K] [EffectiveField K]
    (A : Type) [Fintype A] [DecidableEq A] [Primcodable A] :
    (Fintype.card A = 1 →
      ComputablePred (fun Y : RawPolyList A K =>
        IsFreeAlgSubalgebra.{0, 0, w} (adjoinRawPolyList Y)) ∧
      ComputablePred (fun Y : RawPolyList A K =>
        IsFreeRingSubalgebra.{0, 0, w} (adjoinRawPolyList Y))) ∧
    (2 ≤ Fintype.card A →
      ¬ ComputablePred (fun Y : HomogInput A K =>
        IsFreeAlgSubalgebra.{0, 0, w} (adjoinRawPolyList Y.1)) ∧
      ¬ ComputablePred (fun Y : HomogInput A K =>
        IsFreeRingSubalgebra.{0, 0, w} (adjoinRawPolyList Y.1)) ∧
      ¬ ComputablePred (fun Y : RawPolyList A K =>
        IsFreeAlgSubalgebra.{0, 0, w} (adjoinRawPolyList Y)) ∧
      ¬ ComputablePred (fun Y : RawPolyList A K =>
        IsFreeRingSubalgebra.{0, 0, w} (adjoinRawPolyList Y))) :=
  focused_main_theorem.{w} K A

/-- Concrete specialization over `𝔽₂` (`ZMod 2`): decidable on `Fin 1`, undecidable on
    `Fin 2` and `Fin 3` even for homogeneous inputs (both `𝔽₂`-algebra and ring iso). -/
theorem main_f2_concrete :
    ComputablePred (fun Y : RawPolyList (Fin 1) (ZMod 2) =>
      IsFreeAlgSubalgebra.{0, 0, 0} (adjoinRawPolyList Y)) ∧
    ComputablePred (fun Y : RawPolyList (Fin 1) (ZMod 2) =>
      IsFreeRingSubalgebra.{0, 0, 0} (adjoinRawPolyList Y)) ∧
    ¬ ComputablePred (fun Y : HomogInput (Fin 2) (ZMod 2) =>
      IsFreeAlgSubalgebra.{0, 0, 0} (adjoinRawPolyList Y.1)) ∧
    ¬ ComputablePred (fun Y : HomogInput (Fin 2) (ZMod 2) =>
      IsFreeRingSubalgebra.{0, 0, 0} (adjoinRawPolyList Y.1)) ∧
    ¬ ComputablePred (fun Y : HomogInput (Fin 3) (ZMod 2) =>
      IsFreeAlgSubalgebra.{0, 0, 0} (adjoinRawPolyList Y.1)) ∧
    ¬ ComputablePred (fun Y : HomogInput (Fin 3) (ZMod 2) =>
      IsFreeRingSubalgebra.{0, 0, 0} (adjoinRawPolyList Y.1)) := by
  have h1 := (focused_main_theorem.{0} (ZMod 2) (Fin 1)).1 (by simp)
  have h2 := (focused_main_theorem.{0} (ZMod 2) (Fin 2)).2 (by simp)
  have h3 := (focused_main_theorem.{0} (ZMod 2) (Fin 3)).2 (by simp)
  exact ⟨h1.1, h1.2, h2.1, h2.2.1, h3.1, h3.2.1⟩

/-- Concrete specialization over `ℚ`: decidable on `Fin 1`, undecidable on `Fin 2` and `Fin 3`
    even for homogeneous inputs (both `ℚ`-algebra and ring iso). -/
theorem main_rat_concrete :
    ComputablePred (fun Y : RawPolyList (Fin 1) ℚ =>
      IsFreeAlgSubalgebra.{0, 0, 0} (adjoinRawPolyList Y)) ∧
    ComputablePred (fun Y : RawPolyList (Fin 1) ℚ =>
      IsFreeRingSubalgebra.{0, 0, 0} (adjoinRawPolyList Y)) ∧
    ¬ ComputablePred (fun Y : HomogInput (Fin 2) ℚ =>
      IsFreeAlgSubalgebra.{0, 0, 0} (adjoinRawPolyList Y.1)) ∧
    ¬ ComputablePred (fun Y : HomogInput (Fin 3) ℚ =>
      IsFreeRingSubalgebra.{0, 0, 0} (adjoinRawPolyList Y.1)) := by
  have h1 := (focused_main_theorem.{0} ℚ (Fin 1)).1 (by simp)
  have h2 := (focused_main_theorem.{0} ℚ (Fin 2)).2 (by simp)
  have h3 := (focused_main_theorem.{0} ℚ (Fin 3)).2 (by simp)
  exact ⟨h1.1, h1.2, h2.1, h3.2.1⟩

/-- §1 Example `{x, x²}` generates `K[x]` on one generator. -/
theorem x_xSq_example (K : Type*) [Field K] :
    let x : FreeAlgebra K (Fin 1) := FreeAlgebra.ι K 0
    Algebra.adjoin K ({x, x * x} : Set (FreeAlgebra K (Fin 1))) = ⊤ ∧
    IsFreeFinAlgSubalgebra (Algebra.adjoin K ({x, x * x} : Set (FreeAlgebra K (Fin 1)))) :=
  example_x_xSq_free K

/-- §2 Cycle Lemma & displayed free basis. -/
theorem cycle_lemma_endpoint
    {K Alph Z RuleIdx : Type*} [Field K] [Fintype Alph] [Fintype Z] [Fintype RuleIdx]
    [DecidableEq Alph] [DecidableEq Z] [DecidableEq RuleIdx]
    (W : WeightedRewriteSystem K Alph Z RuleIdx 1)
    (hw : ∀ ρ, W.weight ρ = 1) (hout : W.outdegLeOne) (h1cell : W.OneCellAcyclic) :
    (IsFreeAlgSubalgebra.{_, _, 0} W.subalgebra ↔ Function.Injective W.evalHom) ∧
    (Function.Injective W.evalHom ↔ ¬ W.HasCycle) :=
  quadratic_rewrite_displayed_freeBasis W hw hout h1cell

/-- §3 & Appendix: 12-marker verifier determinism, 1-cell acyclicity, `≥ 3` tape cells per cycle,
    exact cycle/freeness equivalence, and degree `k` / `2k` homogeneous binary encoding. -/
theorem pcp12_reduction_endpoint (K : Type*) [Field K] (P : BinaryPCPInstance) :
    (pcp12WRS K P).outdegLeOne ∧
    (pcp12WRS K P).OneCellAcyclic ∧
    (∀ edges, (pcp12WRS K P).IsCycle edges →
      ∀ e ∈ edges, 3 ≤ e.1.length + 1 + e.2.2.length) ∧
    ((pcp12WRS K P).HasCycle ↔ HasBinaryPCPSolution P) ∧
    (IsFreeFinAlgSubalgebra
      (adjoinRawPolyList ((pcp12ToSignedTwoLetter P).1.map (RawPoly.mapCoeff (Int.cast : ℤ → K)))) ↔
      ¬ HasBinaryPCPSolution P) ∧
    (∀ p ∈ (pcp12ToSignedTwoLetter P).1,
      IsHomogeneous (evalRawPoly (K := K) (p.mapCoeff (Int.cast : ℤ → K)))) :=
  ⟨pcp12WRS_outdegLeOne K P,
   pcp12WRS_oneCellAcyclic K P,
   fun _ hc => pcp12WRS_cycle_ge_three_cells K P hc,
   pcp12WRS_hasCycle_iff K P,
   pcp12ToSignedTwoLetter_free_iff K P,
   fun p hp => ((pcp12ToSignedTwoLetter_deg_homog P p hp).2.2 K).2⟩

#check @main_theorem_endpoint
#print axioms main_theorem_endpoint
#check @main_f2_concrete
#print axioms main_f2_concrete
#check @main_rat_concrete
#print axioms main_rat_concrete
#check @x_xSq_example
#print axioms x_xSq_example
#check @cycle_lemma_endpoint
#print axioms cycle_lemma_endpoint
#check @pcp12_reduction_endpoint
#print axioms pcp12_reduction_endpoint

end FocusedStatementCheck
