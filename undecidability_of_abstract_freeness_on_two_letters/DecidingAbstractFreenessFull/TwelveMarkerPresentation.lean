module

public import DecidingAbstractFreenessFull.TwelveMarkerPCP
public import DecidingAbstractFreenessFull.BinaryQuadraticClassification

@[expose] public section

set_option autoImplicit false

/-!
# Finite presentation of the twelve-marker PCP reduction

Repeating a solution gives cores of unbounded tape length in the exact
twelve-marker compiler. The quadratic generators and their binary encodings
therefore yield finitely presented algebras precisely on unsolvable instances.
-/

namespace DecidingAbstractFreenessFull

/-- The direct twelve-marker encoding carries a core machine cycle to a
    core rewrite cycle without changing the scanned cells. -/
theorem pcp12WRS_coreCycle_of_machine (K : Type*) [Field K] (P : BinaryPCPInstance)
    {cs : List (FTMCfg (PCPTape P) PCPState)} (hcore : (pcpMachine K P).IsCoreCycle cs) :
    ∃ edges : List (List (PCPTape P) × RuleIdx12 P × List (PCPTape P)),
      (pcp12WRS K P).IsCoreCycle edges ∧ edges.map pcpEdge12ToCfg = cs := by
  obtain ⟨⟨⟨hne, hsteps⟩, hnodup⟩, hleft, hright⟩ := hcore
  let toEdge (c : FTMCfg (PCPTape P) PCPState) :
      Option (List (PCPTape P) × RuleIdx12 P × List (PCPTape P)) :=
    match c.right with
    | [] => none
    | a :: v => if h : (pcpStep P c.state a).isSome then
        some (c.left, ⟨(c.state, a), h⟩, v) else none
  have hvalid : ∀ c ∈ cs, ∃ e, toEdge c = some e ∧ pcpEdge12ToCfg e = c := by
    intro c hc
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
    have hzip : i < (cs.zip (cs.tail ++ [cs.head hne])).length := by
      simp [List.length_tail]
      omega
    have hstep := (List.forall_iff_forall_mem.mp hsteps) _ (List.getElem_mem hzip)
    rw [List.getElem_zip] at hstep
    rcases hcfg : cs[i]'hi with ⟨u, q, _ | ⟨a, v⟩⟩
    · simp [hcfg, FiniteTapeMachine.stepCfg] at hstep
    · have hsome : (pcpStep P q a).isSome = true := by
        rw [hcfg] at hstep
        dsimp only [FiniteTapeMachine.stepCfg, pcpMachine] at hstep
        cases h : pcpStep P q a with
        | none => rw [h] at hstep; cases hstep
        | some _ => rfl
      refine ⟨(u, ⟨(q, a), hsome⟩, v), ?_, rfl⟩
      simp [toEdge, hsome]
  let edges := cs.filterMap toEdge
  have hmap_aux : ∀ l : List (FTMCfg (PCPTape P) PCPState),
      (∀ c ∈ l, ∃ e, toEdge c = some e ∧ pcpEdge12ToCfg e = c) →
      (l.filterMap toEdge).map pcpEdge12ToCfg = l := by
    intro l h
    induction l with
    | nil => rfl
    | cons a l ih =>
      obtain ⟨e, he, hback⟩ := h a List.mem_cons_self
      simp only [List.filterMap_cons, he, List.map_cons, hback]
      rw [ih (fun c hc => h c (List.mem_cons_of_mem _ hc))]
  have hmap : edges.map pcpEdge12ToCfg = cs := hmap_aux cs hvalid
  have hedges : edges ≠ [] := by
    intro h
    apply hne
    simpa [h] using hmap.symm
  have hhead : pcpEdge12ToCfg (edges.head hedges) = cs.head hne := by
    have h := congrArg List.head? hmap
    simpa only [List.head?_map, List.head?_eq_some_head hedges,
      List.head?_eq_some_head hne, Option.map_some, Option.some.injEq] using h
  have hzipMap :
      (edges.zip (edges.tail ++ [edges.head hedges])).map
        (Prod.map pcpEdge12ToCfg pcpEdge12ToCfg) = cs.zip (cs.tail ++ [cs.head hne]) := by
    rw [← List.zip_map, List.map_append, List.map_tail, List.map_cons, List.map_nil,
      hhead, hmap]
  have hcycle : (pcp12WRS K P).IsCycle edges := by
    refine ⟨hedges, List.forall_iff_forall_mem.mpr ?_⟩
    rintro ⟨⟨u₁, ⟨⟨q₁, a₁⟩, h₁⟩, v₁⟩, ⟨u₂, ⟨⟨q₂, a₂⟩, h₂⟩, v₂⟩⟩ hp
    have hp' := List.mem_map_of_mem (f := Prod.map pcpEdge12ToCfg pcpEdge12ToCfg) hp
    rw [hzipMap] at hp'
    have h := List.forall_iff_forall_mem.mp hsteps _ hp'
    exact pcp12WRS_link_of_pcpMachine_stepCfg K P h h₁ h₂
  have hnd : edges.Nodup := List.Nodup.of_map pcpEdge12ToCfg (hmap.symm ▸ hnodup)
  refine ⟨edges, ⟨⟨hcycle, hnd.map (pcp12WRS_outdegLeOne K P)⟩, ?_, ?_⟩, hmap⟩
  · obtain ⟨c, hc, hc_left⟩ := hleft
    rcases List.mem_map.mp (hmap.symm ▸ hc) with ⟨e, he, rfl⟩
    exact ⟨e, he, hc_left⟩
  · obtain ⟨c, hc, hc_right⟩ := hright
    rcases List.mem_map.mp (hmap.symm ▸ hc) with ⟨e, he, rfl⟩
    exact ⟨e, he, by simpa [pcpEdge12ToCfg] using hc_right⟩

/-- A nonempty solution gives infinitely many nonzero core relations for
    the direct twelve-marker compiler, by taking all positive repetitions. -/
theorem pcp12WRS_infinite_core_cycles (K : Type*) [Field K] {P : BinaryPCPInstance}
    (hpcp : HasBinaryPCPSolution P) :
    Set.Infinite {c : List (List (PCPTape P) × RuleIdx12 P × List (PCPTape P)) |
      (pcp12WRS K P).IsCoreCycle c ∧
      (1 - (pcp12WRS K P).cycleProduct (c.map fun e => e.2.1)).det = 0} := by
  obtain ⟨idxs, hne, hmatch, hval⟩ := hpcp
  have hrepeat : ∀ k : ℕ,
      ((List.replicate k idxs).flatten.flatMap fun i => (P[i]).1) =
        ((List.replicate k idxs).flatten.flatMap fun i => (P[i]).2) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => simp only [List.replicate_succ, List.flatten_cons, List.flatMap_append, hmatch, ih]
  have hrep : ∀ k : ℕ, ∃ cs : List (FTMCfg (PCPTape P) PCPState),
      (pcpMachine K P).IsCoreCycle cs ∧
      (∀ h : cs ≠ [], (cs.head h).right.length = (k + 1) * idxs.length + 2) := by
    intro k
    let idxs_k := (List.replicate (k + 1) idxs).flatten
    obtain ⟨cs, hcore, hlen⟩ := pcpMachine_complete_core_of_idxs (K := K) idxs_k
      (by simp [idxs_k, List.replicate_succ, hne]) (hrepeat (k + 1)) hval
    refine ⟨cs, hcore, fun h => ?_⟩
    simpa [idxs_k, List.length_flatten, List.map_replicate, List.sum_replicate] using hlen h
  choose cs hcore hlen using hrep
  choose edges hcore' hmap using fun k => pcp12WRS_coreCycle_of_machine K P (hcore k)
  refine Set.infinite_of_injective_forall_mem (f := edges) ?_ ?_
  · intro k l heq
    have hcs : cs k = cs l := by rw [← hmap k, ← hmap l, heq]
    have hk := hlen k (hcore k).1.1.1
    have hl := hlen l (hcore l).1.1.1
    have hhead : (cs k).head (hcore k).1.1.1 = (cs l).head (hcore l).1.1.1 := by
      congr 1
    rw [hhead, hl] at hk
    have hpos := List.length_pos_of_ne_nil hne
    nlinarith
  · intro k
    refine ⟨hcore' k, ?_⟩
    rw [cycleProduct_eq_one_of_weight_eq_one (pcp12WRS K P) (pcp12WRS_weight_eq_one K P),
      sub_self, Matrix.det_zero]

/-- Finite presentability for the exact variable-alphabet generator list in
    the twelve-marker reduction. -/
theorem pcp12ToQuadBinom_fp_iff (K : Type*) [Field K] (P : BinaryPCPInstance) :
    IsFinitelyPresentedAlg K (adjoinQuadBinom K (pcp12ToQuadBinom P)) ↔
      ¬ HasBinaryPCPSolution P := by
  constructor
  · intro hfp hsol
    have hwrs := IsFinitelyPresentedAlg.of_algEquiv (pcp12QuadBinom_algEquiv K P).symm hfp
    rw [weighted_fp_iff_finite_nonzero_cycles one_pos (pcp12WRS K P)
      (pcp12WRS_outdegLeOne K P)] at hwrs
    exact pcp12WRS_infinite_core_cycles K hsol hwrs
  · intro hsol
    exact isFinitelyPresentedAlg_of_isFreeFinAlgSubalgebra _
      ((pcp12ToQuadBinom_free_iff K P).mpr hsol)

/-- The same exact finite-presentation obstruction after the manuscript's
    equal-length binary encoding. -/
theorem pcp12ToSignedTwoLetter_fp_iff (K : Type*) [Field K] (P : BinaryPCPInstance) :
    IsFinitelyPresentedAlg K
      (adjoinRawPolyList ((pcp12ToSignedTwoLetter P).1.map (RawPoly.mapCoeff (Int.cast : ℤ → K)))) ↔
      ¬ HasBinaryPCPSolution P := by
  change IsFinitelyPresentedAlg K (adjoinRawPolyList
    ((encodeQuadBinomToSignedTwoLetter (pcp12ToQuadBinom P)).1.map
      (RawPoly.mapCoeff (Int.cast : ℤ → K)))) ↔ _
  rw [adjoinRawPolyList_encodeQuadBinomToSignedTwoLetter_eq, ← pcp12ToQuadBinom_fp_iff K P]
  let x := pcp12ToQuadBinom P
  let e := subalgebraMapEquivOfInj (binaryHomogEmbed K x.1.1)
    (binaryHomogEmbed_injective K x.1.1) (adjoinQuadBinom K x)
  exact ⟨IsFinitelyPresentedAlg.of_algEquiv e.symm, IsFinitelyPresentedAlg.of_algEquiv e⟩

end DecidingAbstractFreenessFull
