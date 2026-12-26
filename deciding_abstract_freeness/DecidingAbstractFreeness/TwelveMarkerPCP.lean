module

public import DecidingAbstractFreeness.PCPVerifierMachine
public import DecidingAbstractFreeness.UnaryAlgorithm
public import Mathlib.Tactic

@[expose] public section

set_option autoImplicit false

/-!
# Direct 12-Marker PCP Compilation and Arbitrary-Alphabet Homogeneity Reduction

Formalizes the direct 12-marker weighted rewrite compilation (`pcp12WRS`) matching
the Appendix transition table of *Recognizing abstractly free subalgebras*,
its 3-cell cycle lower bound, common-length binary block encoding of degrees `k` and `2k`,
and the alphabet-size dichotomy (`|A| = 1` vs `|A| ≥ 2`) for arbitrary fixed finite nonempty `A`.
-/

namespace DecidingAbstractFreeness

open Encodable

private lemma idxOf_getElem_of_nodup {α : Type*} [BEq α] [LawfulBEq α] {l : List α}
    (hl : l.Nodup) (i : ℕ) (hi : i < l.length) :
    l.idxOf (l[i]'hi) = i := by
  induction l generalizing i with
  | nil => cases hi
  | cons x xs ih =>
    rw [List.nodup_cons] at hl
    cases i with
    | zero => simp
    | succ i =>
      simp only [List.getElem_cons_succ, List.idxOf_cons]
      have hne : x ≠ xs[i]'(by simpa using hi) := fun h => hl.1 (h ▸ List.getElem_mem _)
      simp [beq_false_of_ne hne, ih hl.2 i (by simpa using hi)]

/-! ### 1. Direct 12-Marker Compilation (`pcp12WRS`) -/

section TwelveMarkerWRS

/-- Left-reading states in the 12-marker compilation: targets of `.left` moves place
    the marker immediately to the right of the scanned cell (`α z_q`). -/
def pcpIsLeftReading : PCPState → Bool
  | .rewindTop => true
  | .rewindBottom _ => true
  | .rewindEnd => true
  | .reset => true
  | _ => false

lemma pcpIsLeftReading_of_pcpStep {P : BinaryPCPInstance} {q : PCPState} {α : PCPTape P}
    {q' : PCPState} {α' : PCPTape P} {dir : TMDir}
    (h : pcpStep P q α = some (q', α', dir)) :
    (dir = .left → pcpIsLeftReading q' = true) ∧
    (dir = .right → pcpIsLeftReading q' = false) ∧
    (dir = .stay → q = .reset ∧ α = .L ∧ q' = .start ∧ α' = .L ∧ pcpIsLeftReading q' = false) := by
  dsimp only [pcpStep] at h
  split_ifs at h with hval
  cases q <;> cases α <;> simp only at h <;>
    (repeat' split_ifs at h) <;>
    (try (exfalso; cases h; done)) <;>
    (simp only [Option.some.injEq, Prod.mk.injEq] at h;
     rcases h with ⟨rfl, rfl, rfl⟩;
     simp [pcpIsLeftReading])

/-- Rule indices of the direct 12-marker rewrite system: one rule per defined transition
    `(q, α)` of `pcpStep P`. -/
abbrev RuleIdx12 (P : BinaryPCPInstance) : Type :=
  { p : PCPState × PCPTape P // (pcpStep P p.1 p.2).isSome }

/-- Direct 12-marker `WeightedRewriteSystem` for `pcpStep P`, using the 12 states
    `PCPState` directly as markers (no pending markers) and scalar weights `1`. -/
def pcp12WRS (K : Type*) [Field K] (P : BinaryPCPInstance) :
    WeightedRewriteSystem K (PCPTape P) PCPState (RuleIdx12 P) 1 where
  lhs := fun ⟨(q, α), _⟩ => ⟨pcpIsLeftReading q, α, q⟩
  rhs := fun ⟨(q, α), h⟩ =>
    let res := (pcpStep P q α).get h
    match res.2.2 with
    | .right => ⟨true, res.2.1, res.1⟩
    | .left => ⟨false, res.2.1, res.1⟩
    | .stay => ⟨false, res.2.1, res.1⟩
  weight _ := 1
  weight_invertible _ := by simp

private lemma pcp12WRS_source_eq {K : Type*} [Field K] {P : BinaryPCPInstance}
    (u : List (PCPTape P)) (q : PCPState) (α : PCPTape P) (h : (pcpStep P q α).isSome = true)
    (v : List (PCPTape P)) :
    (pcp12WRS K P).source (u, ⟨(q, α), h⟩, v) =
      if pcpIsLeftReading q then ⟨u ++ [α], q, v⟩ else ⟨u, q, α :: v⟩ := rfl

private lemma pcp12WRS_target_eq {K : Type*} [Field K] {P : BinaryPCPInstance}
    (u : List (PCPTape P)) (q : PCPState) (α : PCPTape P) (h : (pcpStep P q α).isSome = true)
    (v : List (PCPTape P)) {q' : PCPState} {α' : PCPTape P} {dir : TMDir}
    (hs : pcpStep P q α = some (q', α', dir)) :
    (pcp12WRS K P).target (u, ⟨(q, α), h⟩, v) =
      match dir with
      | .right => ⟨u ++ [α'], q', v⟩
      | .left => ⟨u, q', α' :: v⟩
      | .stay => ⟨u, q', α' :: v⟩ := by
  have hget : (pcpStep P q α).get h = (q', α', dir) := by
    revert h; rw [hs]; intro; rfl
  simp only [pcp12WRS, WeightedRewriteSystem.target, hget]
  cases dir <;> rfl

lemma pcp12WRS_weight_eq_one (K : Type*) [Field K] (P : BinaryPCPInstance)
    (ρ : RuleIdx12 P) : (pcp12WRS K P).weight ρ = 1 := rfl

lemma pcp12WRS_outdegLeOne (K : Type*) [Field K] (P : BinaryPCPInstance) :
    (pcp12WRS K P).outdegLeOne := by
  rintro ⟨u₁, ⟨⟨q₁, α₁⟩, h₁⟩, v₁⟩ ⟨u₂, ⟨⟨q₂, α₂⟩, h₂⟩, v₂⟩ h
  rw [pcp12WRS_source_eq, pcp12WRS_source_eq] at h
  have hmarker : q₁ = q₂ := by
    have hm := congrArg OneMarkerCfg.marker h
    split_ifs at hm <;> exact hm
  subst hmarker
  split_ifs at h with hlr
  · simp only [OneMarkerCfg.mk.injEq] at h
    rcases h with ⟨hu, _, rfl⟩
    have hrev := congrArg List.reverse hu
    simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.singleton_append, List.cons.injEq] at hrev
    have hu_eq : u₁ = u₂ := List.reverse_injective hrev.2
    have hα_eq : α₁ = α₂ := hrev.1
    subst hu_eq hα_eq
    rfl
  · simp only [OneMarkerCfg.mk.injEq, List.cons.injEq] at h
    rcases h with ⟨rfl, _, rfl, rfl⟩
    rfl

lemma pcp12WRS_oneCellAcyclic (K : Type*) [Field K] (P : BinaryPCPInstance) :
    (pcp12WRS K P).OneCellAcyclic := by
  rintro ⟨edges, hne, hchain⟩
  have hmem := List.forall_iff_forall_mem.mp hchain
  have hpos : 0 < edges.length := List.length_pos_of_ne_nil hne
  have hlink : ∀ i (hi : i < edges.length),
      (pcp12WRS K P).target ([], edges[i]'hi, []) =
        (pcp12WRS K P).source ([], edges[(i + 1) % edges.length]'(Nat.mod_lt _ hpos), []) := by
    intro i hi
    have hi_zip : i < (edges.zip (edges.tail ++ [edges.head hne])).length := by
      simp [List.length_tail]; omega
    have hz := hmem _ (List.getElem_mem hi_zip)
    rw [List.getElem_zip] at hz
    by_cases hlt1 : i + 1 < edges.length
    · have ht_tail : i < edges.tail.length := by rw [List.length_tail]; omega
      rw [List.getElem_append_left ht_tail, List.getElem_tail] at hz
      simpa [Nat.mod_eq_of_lt hlt1] using hz
    · have heq : i = edges.length - 1 := by omega
      have hge : edges.tail.length ≤ i := by rw [List.length_tail]; omega
      rw [List.getElem_append_right hge] at hz
      have hidx : i - edges.tail.length = 0 := by rw [List.length_tail]; omega
      simp only [hidx, List.getElem_singleton, List.head_eq_getElem] at hz
      have hm : (i + 1) % edges.length = 0 := by
        rw [heq, Nat.sub_add_cancel hpos, Nat.mod_self]
      simpa [hm] using hz
  have hnot_lr : ∀ i (hi : i < edges.length),
      ∀ q' α', pcpStep P (edges[i]'hi).1.1 (edges[i]'hi).1.2 = some (q', α', .left) ∨
               pcpStep P (edges[i]'hi).1.1 (edges[i]'hi).1.2 = some (q', α', .right) →
      False := by
    intro i hi q' α' hdir
    have hlnk := hlink i hi
    rcases he₀ : edges[i]'hi with ⟨⟨q₁, α₁⟩, h₁⟩
    rcases he₁ : edges[(i + 1) % edges.length]'(Nat.mod_lt _ hpos) with ⟨⟨q₂, α₂⟩, h₂⟩
    rw [he₀, he₁] at hlnk
    rw [he₀] at hdir
    rcases hdir with hs | hs
    · have hlr := (pcpIsLeftReading_of_pcpStep hs).1 rfl
      rw [pcp12WRS_target_eq _ _ _ _ _ hs, pcp12WRS_source_eq] at hlnk
      have hm : q' = q₂ := by
        have := congrArg OneMarkerCfg.marker hlnk
        split_ifs at this <;> exact this
      subst hm
      simp [hlr] at hlnk
    · have hlr := (pcpIsLeftReading_of_pcpStep hs).2.1 rfl
      rw [pcp12WRS_target_eq _ _ _ _ _ hs, pcp12WRS_source_eq] at hlnk
      have hm : q' = q₂ := by
        have := congrArg OneMarkerCfg.marker hlnk
        split_ifs at this <;> exact this
      subst hm
      simp [hlr] at hlnk
  rcases he0 : edges[0]'hpos with ⟨⟨q₀, α₀⟩, h₀⟩
  obtain ⟨⟨q', α', dir⟩, hs0⟩ := Option.isSome_iff_exists.mp h₀
  cases dir with
  | left => exact hnot_lr 0 hpos q' α' (Or.inl (by rw [he0]; exact hs0))
  | right => exact hnot_lr 0 hpos q' α' (Or.inr (by rw [he0]; exact hs0))
  | stay =>
    have hstay0 := (pcpIsLeftReading_of_pcpStep hs0).2.2 rfl
    have hlnk := hlink 0 hpos
    rcases he1 : edges[1 % edges.length]'(Nat.mod_lt _ hpos) with ⟨⟨q₁, α₁⟩, h₁⟩
    rw [he0, he1] at hlnk
    rw [pcp12WRS_target_eq _ _ _ _ _ hs0, pcp12WRS_source_eq] at hlnk
    have hm : q' = q₁ := by
      have := congrArg OneMarkerCfg.marker hlnk
      split_ifs at this <;> exact this
    have hq₁_start : q₁ = .start := hm.symm.trans hstay0.2.2.1
    subst hq₁_start
    obtain ⟨⟨q'', α'', dir''⟩, hs1⟩ := Option.isSome_iff_exists.mp h₁
    have hdir_r : dir'' = .right := by
      dsimp only [pcpStep] at hs1
      split_ifs at hs1
      cases α₁ <;> simp at hs1
      rcases hs1 with ⟨_, _, rfl⟩
      rfl
    subst hdir_r
    exact hnot_lr (1 % edges.length) (Nat.mod_lt _ hpos) q'' α''
      (Or.inr (by rw [he1]; exact hs1))

/-- Map an `FTMCfg` with nonempty `right` tape to the corresponding 12-marker configuration. -/
def pcpCfgTo12 {P : BinaryPCPInstance} (c : FTMCfg (PCPTape P) PCPState) :
    Option (OneMarkerCfg (PCPTape P) PCPState) :=
  match c.right with
  | [] => none
  | α :: v' =>
    if pcpIsLeftReading c.state then some ⟨c.left ++ [α], c.state, v'⟩
    else some ⟨c.left, c.state, α :: v'⟩

/-- Recover the `FTMCfg` corresponding to an edge of `pcp12WRS`. -/
def pcpEdge12ToCfg {P : BinaryPCPInstance}
    (e : List (PCPTape P) × RuleIdx12 P × List (PCPTape P)) :
    FTMCfg (PCPTape P) PCPState :=
  ⟨e.1, e.2.1.1.1, e.2.1.1.2 :: e.2.2⟩

lemma pcpCfgTo12_pcpEdge12ToCfg (K : Type*) [Field K] (P : BinaryPCPInstance)
    (e : List (PCPTape P) × RuleIdx12 P × List (PCPTape P)) :
    pcpCfgTo12 (pcpEdge12ToCfg e) = some ((pcp12WRS K P).source e) := by
  rcases e with ⟨u, ⟨⟨q, α⟩, h⟩, v⟩
  simp only [pcpCfgTo12, pcpEdge12ToCfg, pcp12WRS_source_eq]
  by_cases hlr : pcpIsLeftReading q = true <;> simp [hlr]

lemma pcpMachine_stepCfg_of_pcp12WRS_link (K : Type*) [Field K] (P : BinaryPCPInstance)
    {e₁ e₂ : List (PCPTape P) × RuleIdx12 P × List (PCPTape P)}
    (hlink : (pcp12WRS K P).target e₁ = (pcp12WRS K P).source e₂) :
    (pcpMachine K P).stepCfg (pcpEdge12ToCfg e₁) = some (pcpEdge12ToCfg e₂) := by
  rcases e₁ with ⟨u₁, ⟨⟨q₁, α₁⟩, h₁⟩, v₁⟩
  rcases e₂ with ⟨u₂, ⟨⟨q₂, α₂⟩, h₂⟩, v₂⟩
  obtain ⟨⟨q₁', α₁', dir⟩, hs⟩ := Option.isSome_iff_exists.mp h₁
  rw [pcp12WRS_target_eq _ _ _ _ _ hs, pcp12WRS_source_eq] at hlink
  have hmarker : q₁' = q₂ := by
    have hm := congrArg OneMarkerCfg.marker hlink
    cases dir <;> split_ifs at hm <;> exact hm
  subst hmarker
  simp only [FiniteTapeMachine.stepCfg, pcpMachine, pcpEdge12ToCfg, hs]
  cases dir with
  | right =>
    have hlr := (pcpIsLeftReading_of_pcpStep hs).2.1 rfl
    simp only [hlr, Bool.false_eq_true, ↓reduceIte] at hlink
    cases hlink
    rfl
  | stay =>
    have hlr := (pcpIsLeftReading_of_pcpStep hs).2.2 rfl |>.2.2.2.2
    simp only [hlr, Bool.false_eq_true, ↓reduceIte] at hlink
    cases hlink
    rfl
  | left =>
    have hlr := (pcpIsLeftReading_of_pcpStep hs).1 rfl
    simp only [hlr, ↓reduceIte] at hlink
    have hu : u₁ = u₂ ++ [α₂] := congrArg OneMarkerCfg.left hlink
    have hv : α₁' :: v₁ = v₂ := congrArg OneMarkerCfg.right hlink
    subst hu
    simp [hv]

lemma pcp12WRS_link_of_pcpMachine_stepCfg (K : Type*) [Field K] (P : BinaryPCPInstance)
    {u₁ u₂ : List (PCPTape P)} {q₁ q₂ : PCPState} {α₁ α₂ : PCPTape P} {v₁ v₂ : List (PCPTape P)}
    (hstep : (pcpMachine K P).stepCfg ⟨u₁, q₁, α₁ :: v₁⟩ = some ⟨u₂, q₂, α₂ :: v₂⟩)
    (h₁ : (pcpStep P q₁ α₁).isSome = true) (h₂ : (pcpStep P q₂ α₂).isSome = true) :
    (pcp12WRS K P).target (u₁, ⟨(q₁, α₁), h₁⟩, v₁) =
      (pcp12WRS K P).source (u₂, ⟨(q₂, α₂), h₂⟩, v₂) := by
  dsimp only [FiniteTapeMachine.stepCfg, pcpMachine] at hstep
  cases hs : pcpStep P q₁ α₁ with
  | none => rw [hs] at hstep; cases hstep
  | some val =>
    rcases val with ⟨q₁', α₁', dir⟩
    rw [hs] at hstep
    rw [pcp12WRS_target_eq _ _ _ _ _ hs, pcp12WRS_source_eq]
    cases dir with
    | right =>
      simp only [Option.some.injEq, FTMCfg.mk.injEq] at hstep
      rcases hstep with ⟨rfl, rfl, hcons⟩
      have hlr := (pcpIsLeftReading_of_pcpStep hs).2.1 rfl
      simp [hlr, hcons]
    | stay =>
      simp only [Option.some.injEq, FTMCfg.mk.injEq] at hstep
      rcases hstep with ⟨rfl, rfl, hcons⟩
      have hlr := (pcpIsLeftReading_of_pcpStep hs).2.2 rfl |>.2.2.2.2
      simp [hlr, hcons]
    | left =>
      by_cases hu₁ : u₁ = []
      · simp [hu₁] at hstep
      · simp only [hu₁, ↓reduceDIte, Option.some.injEq, FTMCfg.mk.injEq] at hstep
        rcases hstep with ⟨rfl, rfl, hcons⟩
        simp only [List.cons.injEq] at hcons
        rcases hcons with ⟨hlast, htail⟩
        have hlr := (pcpIsLeftReading_of_pcpStep hs).1 rfl
        simp only [hlr, ↓reduceIte]
        rw [← hlast, ← htail, List.dropLast_append_getLast hu₁]

theorem pcp12WRS_hasCycle_iff_machine (K : Type*) [Field K] (P : BinaryPCPInstance) :
    (pcp12WRS K P).HasCycle ↔ ∃ cs, (pcpMachine K P).IsCycle cs := by
  constructor
  · rintro ⟨edges, hne, hchain⟩
    let cs := edges.map pcpEdge12ToCfg
    have hcs_ne : cs ≠ [] := by simp [cs, hne]
    refine ⟨cs, hcs_ne, List.forall_iff_forall_mem.mpr ?_⟩
    intro p hp
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
    have hpos : 0 < edges.length := List.length_pos_of_ne_nil hne
    have hlen_cs : cs.length = edges.length := by simp [cs]
    have hi_e : i < edges.length := by
      rw [List.length_zip, List.length_append, List.length_tail, List.length_singleton] at hi
      omega
    have hmem := List.forall_iff_forall_mem.mp hchain
    have hi_zip : i < (edges.zip (edges.tail ++ [edges.head hne])).length := by
      simp [List.length_tail]; omega
    have hlnk := hmem _ (List.getElem_mem hi_zip)
    rw [List.getElem_zip] at hlnk
    rw [List.getElem_zip]
    by_cases hlt1 : i + 1 < edges.length
    · have ht_e : i < edges.tail.length := by rw [List.length_tail]; omega
      have ht_c : i < cs.tail.length := by rw [List.length_tail, hlen_cs]; omega
      rw [List.getElem_append_left ht_e, List.getElem_tail] at hlnk
      rw [List.getElem_append_left ht_c, List.getElem_tail]
      simpa [cs] using pcpMachine_stepCfg_of_pcp12WRS_link K P hlnk
    · have heq : i = edges.length - 1 := by omega
      have hge_e : edges.tail.length ≤ i := by rw [List.length_tail]; omega
      have hge_c : cs.tail.length ≤ i := by rw [List.length_tail, hlen_cs]; omega
      rw [List.getElem_append_right hge_e] at hlnk
      rw [List.getElem_append_right hge_c]
      have hidx_e : i - edges.tail.length = 0 := by rw [List.length_tail]; omega
      have hidx_c : i - cs.tail.length = 0 := by rw [List.length_tail, hlen_cs]; omega
      simp only [hidx_e, List.getElem_singleton, List.head_eq_getElem] at hlnk
      simp only [hidx_c, List.getElem_singleton, List.head_eq_getElem]
      simpa [cs] using pcpMachine_stepCfg_of_pcp12WRS_link K P hlnk
  · rintro ⟨cs, hne, hchain⟩
    have hmem := List.forall_iff_forall_mem.mp hchain
    have hpos : 0 < cs.length := List.length_pos_of_ne_nil hne
    have hstep_at : ∀ i (hi : i < cs.length),
        (pcpMachine K P).stepCfg (cs[i]'hi) =
          some (cs[(i + 1) % cs.length]'(Nat.mod_lt _ hpos)) := by
      intro i hi
      have hi_zip : i < (cs.zip (cs.tail ++ [cs.head hne])).length := by
        simp [List.length_tail]; omega
      have hz := hmem _ (List.getElem_mem hi_zip)
      rw [List.getElem_zip] at hz
      by_cases hlt1 : i + 1 < cs.length
      · have ht_c : i < cs.tail.length := by rw [List.length_tail]; omega
        rw [List.getElem_append_left ht_c, List.getElem_tail] at hz
        simpa [Nat.mod_eq_of_lt hlt1] using hz
      · have heq : i = cs.length - 1 := by omega
        have hge_c : cs.tail.length ≤ i := by rw [List.length_tail]; omega
        rw [List.getElem_append_right hge_c] at hz
        have hidx : i - cs.tail.length = 0 := by rw [List.length_tail]; omega
        simp only [hidx, List.getElem_singleton, List.head_eq_getElem] at hz
        have hm : (i + 1) % cs.length = 0 := by
          rw [heq, Nat.sub_add_cancel hpos, Nat.mod_self]
        simpa [hm] using hz
    let toEdge (c : FTMCfg (PCPTape P) PCPState) :
        Option (List (PCPTape P) × RuleIdx12 P × List (PCPTape P)) :=
      match c.right with
      | [] => none
      | α :: v =>
        if h : (pcpStep P c.state α).isSome then
          some (c.left, ⟨(c.state, α), h⟩, v)
        else none
    have hall_some : ∀ i (hi : i < cs.length),
        ∃ e, toEdge (cs[i]'hi) = some e ∧ pcpEdge12ToCfg e = cs[i]'hi := by
      intro i hi
      have hs := hstep_at i hi
      rcases hci : cs[i]'hi with ⟨u, q, _ | ⟨α, v⟩⟩
      · rw [hci] at hs; simp [FiniteTapeMachine.stepCfg] at hs
      · rw [hci] at hs
        have hsome : (pcpStep P q α).isSome = true := by
          dsimp only [FiniteTapeMachine.stepCfg, pcpMachine] at hs
          cases hst : pcpStep P q α with
          | none => rw [hst] at hs; cases hs
          | some val => rfl
        refine ⟨(u, ⟨(q, α), hsome⟩, v), ?_, rfl⟩
        simp [toEdge, hsome]
    let edges : List (List (PCPTape P) × RuleIdx12 P × List (PCPTape P)) := cs.filterMap toEdge
    have hedges_aux : ∀ l : List (FTMCfg (PCPTape P) PCPState),
        (∀ c ∈ l, ∃ e, toEdge c = some e) →
        (l.filterMap toEdge).length = l.length ∧
        ∀ i (hi : i < l.length) (hi' : i < (l.filterMap toEdge).length),
          toEdge (l[i]'hi) = some ((l.filterMap toEdge)[i]'hi') := by
      intro l hl
      induction l with
      | nil => exact ⟨rfl, fun i hi _ => (Nat.not_lt_zero _ hi).elim⟩
      | cons c l ih =>
        obtain ⟨e, he⟩ := hl c List.mem_cons_self
        obtain ⟨hlen, hget⟩ := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
        simp only [List.filterMap_cons, he, List.length_cons, hlen, true_and]
        intro i hi hi'
        rcases i with _ | i
        · simp [he]
        · exact hget i (Nat.lt_of_succ_lt_succ hi)
            (hlen ▸ Nat.lt_of_succ_lt_succ hi')
    have hall_c : ∀ c ∈ cs, ∃ e, toEdge c = some e := by
      intro c hc
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
      obtain ⟨e, he, _⟩ := hall_some i hi
      exact ⟨e, he⟩
    obtain ⟨hedges_len, hedges_get⟩ := hedges_aux cs hall_c
    have hedges_ne : edges ≠ [] := by
      intro h0
      have := congrArg List.length h0
      rw [hedges_len, List.length_nil] at this
      exact hne (List.length_eq_zero_iff.mp this)
    refine ⟨edges, hedges_ne, List.forall_iff_forall_mem.mpr ?_⟩
    intro p hp
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
    have hi_e : i < edges.length := by
      rw [List.length_zip, List.length_append, List.length_tail, List.length_singleton] at hi
      omega
    have hi_c : i < cs.length := by rw [← hedges_len]; exact hi_e
    let j := (i + 1) % cs.length
    have hj_c : j < cs.length := Nat.mod_lt _ hpos
    have hj_e : j < edges.length := by rw [hedges_len]; exact hj_c
    have hto_i := hedges_get i hi_c hi_e
    have hto_j := hedges_get j hj_c hj_e
    obtain ⟨e₁, he₁, hcfg₁⟩ := hall_some i hi_c
    obtain ⟨e₂, he₂, hcfg₂⟩ := hall_some j hj_c
    have hee₁ : edges[i]'hi_e = e₁ := Option.some.inj (hto_i.symm.trans he₁)
    have hee₂ : edges[j]'hj_e = e₂ := Option.some.inj (hto_j.symm.trans he₂)
    have hs := hstep_at i hi_c
    rw [← hcfg₁, ← hcfg₂] at hs
    rcases e₁ with ⟨u₁, ⟨⟨q₁, α₁⟩, h₁⟩, v₁⟩
    rcases e₂ with ⟨u₂, ⟨⟨q₂, α₂⟩, h₂⟩, v₂⟩
    have hlnk := pcp12WRS_link_of_pcpMachine_stepCfg K P hs h₁ h₂
    rw [List.getElem_zip]
    by_cases hlt1 : i + 1 < edges.length
    · have ht_e : i < edges.tail.length := by rw [List.length_tail]; omega
      rw [List.getElem_append_left ht_e, List.getElem_tail]
      have hj_eq : j = i + 1 := Nat.mod_eq_of_lt (by rw [← hedges_len]; exact hlt1)
      have hee₂' : edges[i + 1]'hlt1 = (u₂, ⟨(q₂, α₂), h₂⟩, v₂) := by
        simp only [← hj_eq]; exact hee₂
      rw [hee₁, hee₂']
      exact hlnk
    · have heq : i = edges.length - 1 := by omega
      have hge_e : edges.tail.length ≤ i := by rw [List.length_tail]; omega
      rw [List.getElem_append_right hge_e]
      have hidx : i - edges.tail.length = 0 := by rw [List.length_tail]; omega
      simp only [hidx, List.getElem_singleton, List.head_eq_getElem]
      have hj_eq : j = 0 := by
        dsimp only [j]
        rw [← hedges_len, heq, Nat.sub_add_cancel (by rw [hedges_len]; exact hpos), Nat.mod_self]
      have hpos_e : 0 < edges.length := by rw [hedges_len]; exact hpos
      have hee₂' : edges[0]'hpos_e = (u₂, ⟨(q₂, α₂), h₂⟩, v₂) := by
        simp only [← hj_eq]; exact hee₂
      rw [hee₁, hee₂']
      exact hlnk

theorem pcp12WRS_hasCycle_iff (K : Type*) [Field K] (P : BinaryPCPInstance) :
    (pcp12WRS K P).HasCycle ↔ HasBinaryPCPSolution P := by
  rw [pcp12WRS_hasCycle_iff_machine]
  constructor
  · rintro ⟨cs, hcs⟩
    exact pcpMachine_sound hcs
  · rintro ⟨idxs, hne, hmatch, hval⟩
    obtain ⟨cs, hcore, _⟩ := pcpMachine_complete_core_of_idxs (K := K) idxs hne hmatch hval
    exact ⟨cs, hcore.1.1⟩

theorem pcp12WRS_isFreeAlg_iff (K : Type*) [Field K] (P : BinaryPCPInstance) :
    IsFreeAlgSubalgebra.{_, _, 0} (pcp12WRS K P).subalgebra ↔ ¬ HasBinaryPCPSolution P := by
  rw [quadratic_rewrite_criterion (pcp12WRS K P) (pcp12WRS_weight_eq_one K P)
      (pcp12WRS_outdegLeOne K P) (pcp12WRS_oneCellAcyclic K P),
    pcp12WRS_hasCycle_iff K P]

end TwelveMarkerWRS


/-! ### 3. Computable Codimension-12 Reduction `pcp12ToQuadBinom` -/

section TwelveMarkerQuadBinom

def pcpIsLeftReadingNat (q : ℕ) : Bool :=
  q == 3 || q == 5 || q == 6 || q == 9 || q == 11

lemma pcpIsLeftReadingNat_eq (q : PCPState) :
    pcpIsLeftReadingNat (pcpStateToFin q).1 = pcpIsLeftReading q := by
  cases q <;> first | rfl | (cases ‹Bool› <;> rfl)

def pcp12TapeToDesc (P : BinaryPCPInstance) : PCPTape P → ℕ × ℕ × ℕ × ℕ
  | .L => (0, 0, 0, 0)
  | .R => (1, 0, 0, 0)
  | .tile i u v => (2, i.1, u.1, v.1)

lemma pcp12TapeToDesc_injective (P : BinaryPCPInstance) :
    Function.Injective (pcp12TapeToDesc P) := by
  intro a b h
  cases a with
  | L => cases b <;> simp [pcp12TapeToDesc] at h ⊢
  | R => cases b <;> simp [pcp12TapeToDesc] at h ⊢
  | tile i₁ u₁ v₁ =>
    cases b with
    | L | R => simp [pcp12TapeToDesc] at h
    | tile i₂ u₂ v₂ =>
      simp only [pcp12TapeToDesc, Prod.mk.injEq, true_and] at h
      have hi : i₁ = i₂ := Fin.ext h.1
      subst hi
      exact congrArg₂ (PCPTape.tile i₁) (Fin.ext h.2.1) (Fin.ext h.2.2)

def pcp12DescsOfIU (P : BinaryPCPInstance) (i u : ℕ) : List (ℕ × ℕ × ℕ × ℕ) :=
  (List.range ((P.getD i ([], [])).2.length + 1)).map (fun v => (2, i, u, v))

def pcp12DescsOfI (P : BinaryPCPInstance) (i : ℕ) : List (ℕ × ℕ × ℕ × ℕ) :=
  (List.range ((P.getD i ([], [])).1.length + 1)).flatMap (pcp12DescsOfIU P i)

def pcp12TapeDescs (P : BinaryPCPInstance) : List (ℕ × ℕ × ℕ × ℕ) :=
  (0, 0, 0, 0) :: (1, 0, 0, 0) :: (List.range P.length).flatMap (pcp12DescsOfI P)

lemma mem_pcp12TapeDescs_iff (P : BinaryPCPInstance) (d : ℕ × ℕ × ℕ × ℕ) :
    d ∈ pcp12TapeDescs P ↔ ∃ a : PCPTape P, pcp12TapeToDesc P a = d := by
  simp only [pcp12TapeDescs, pcp12DescsOfI, pcp12DescsOfIU, List.mem_cons, List.mem_flatMap,
    List.mem_range, List.mem_map]
  constructor
  · rintro (rfl | rfl | ⟨i, hi, u, hu, v, hv, rfl⟩)
    · exact ⟨.L, rfl⟩
    · exact ⟨.R, rfl⟩
    · have hp : P.getD i ([], []) = P[i]'hi := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
      rw [hp] at hu hv
      exact ⟨.tile ⟨i, hi⟩ ⟨u, hu⟩ ⟨v, hv⟩, rfl⟩
  · rintro ⟨a, rfl⟩
    cases a with
    | L => left; rfl
    | R => right; left; rfl
    | tile i u v =>
      right; right
      have hp : P.getD i.1 ([], []) = P[i] := by
        simp [List.getD_eq_getElem?_getD]
      refine ⟨i.1, i.isLt, u.1, ?_, v.1, ?_, rfl⟩
      · rw [hp]; exact u.isLt
      · rw [hp]; exact v.isLt

lemma pcp12TapeDescs_nodup (P : BinaryPCPInstance) :
    (pcp12TapeDescs P).Nodup := by
  rw [pcp12TapeDescs, List.nodup_cons, List.nodup_cons]
  refine ⟨?_, ?_, ?_⟩
  · simp [pcp12DescsOfI, pcp12DescsOfIU, List.mem_flatMap]
  · simp [pcp12DescsOfI, pcp12DescsOfIU, List.mem_flatMap]
  · refine List.nodup_flatMap.mpr ⟨?_, ?_⟩
    · intro i _
      dsimp only [pcp12DescsOfI]
      refine List.nodup_flatMap.mpr ⟨?_, ?_⟩
      · intro u _
        dsimp only [pcp12DescsOfIU]
        exact List.Nodup.map (fun v₁ v₂ h => by simp at h; exact h) List.nodup_range
      · refine (List.nodup_range).imp_of_mem fun {u₁ u₂} _ _ hne a ha hb => ?_
        simp only [pcp12DescsOfIU, List.mem_map] at ha hb
        rcases ha with ⟨v₁, _, rfl⟩
        rcases hb with ⟨v₂, _, h⟩
        simp only [Prod.mk.injEq, true_and] at h
        exact hne h.1.symm
    · refine (List.nodup_range).imp_of_mem fun {i₁ i₂} _ _ hne a ha hb => ?_
      simp only [pcp12DescsOfI, pcp12DescsOfIU, List.mem_flatMap, List.mem_map] at ha hb
      rcases ha with ⟨u₁, _, v₁, _, rfl⟩
      rcases hb with ⟨u₂, _, v₂, _, h⟩
      simp only [Prod.mk.injEq, true_and] at h
      exact hne h.1.symm

lemma pcp12TapeDescs_length_eq_card (P : BinaryPCPInstance) :
    (pcp12TapeDescs P).length = Fintype.card (PCPTape P) := by
  let eFin : Fin (pcp12TapeDescs P).length ≃ { d : ℕ × ℕ × ℕ × ℕ // d ∈ pcp12TapeDescs P } :=
    { toFun := fun i => ⟨(pcp12TapeDescs P)[i.1], List.getElem_mem i.isLt⟩
      invFun := fun d => ⟨(pcp12TapeDescs P).idxOf d.1, List.idxOf_lt_length_iff.mpr d.2⟩
      left_inv := fun i => Fin.ext (idxOf_getElem_of_nodup (pcp12TapeDescs_nodup P) i.1 i.isLt)
      right_inv := fun d => Subtype.ext (List.getElem_idxOf (List.idxOf_lt_length_iff.mpr d.2)) }
  let e : PCPTape P ≃ { d : ℕ × ℕ × ℕ × ℕ // d ∈ pcp12TapeDescs P } :=
    Equiv.ofBijective
      (fun a => ⟨pcp12TapeToDesc P a, (mem_pcp12TapeDescs_iff P _).mpr ⟨a, rfl⟩⟩)
      ⟨fun a₁ a₂ h => pcp12TapeToDesc_injective P (congrArg Subtype.val h),
       fun ⟨d, hd⟩ => by
         obtain ⟨a, rfl⟩ := (mem_pcp12TapeDescs_iff P d).mp hd
         exact ⟨a, rfl⟩⟩
  rw [← Fintype.card_fin (pcp12TapeDescs P).length, Fintype.card_congr (e.trans eFin.symm)]

def pcp12ValidBool (P : BinaryPCPInstance) : Bool :=
  P.all (fun p => !p.1.isEmpty && !p.2.isEmpty)

lemma pcp12ValidBool_eq_true_iff (P : BinaryPCPInstance) :
    pcp12ValidBool P = true ↔ pcpValid P := by
  simp [pcp12ValidBool, pcpValid, List.all_eq_true]

def pcp12StepRawArm (P : BinaryPCPInstance) (q : ℕ) (d : ℕ × ℕ × ℕ × ℕ) :
    Option (ℕ × (ℕ × ℕ × ℕ × ℕ) × ℕ) :=
  let p := P.getD d.2.1 ([], [])
  let i := d.2.1
  let u := d.2.2.1
  let v := d.2.2.2
  match q with
  | 0 => if d.1 = 0 then some (1, (0, 0, 0, 0), 2) else none
  | 1 => if d.1 = 2 then if u = 0 ∧ v = 0 then some (2, d, 2) else none else none
  | 2 => if d.1 = 2 then if u = 0 ∧ v = 0 then some (2, d, 2) else none
         else if d.1 = 1 then some (3, (1, 0, 0, 0), 0) else none
  | 3 => if d.1 = 2 then some (3, d, 0)
         else if d.1 = 0 then some (4, (0, 0, 0, 0), 2) else none
  | 4 => if d.1 = 2 then
           if u < p.1.length then some (cond (p.1.getD u false) 6 5, (2, i, u + 1, v), 0)
           else some (4, d, 2)
         else if d.1 = 1 then some (9, (1, 0, 0, 0), 0) else none
  | 5 => if d.1 = 2 then some (5, d, 0)
         else if d.1 = 0 then some (7, (0, 0, 0, 0), 2) else none
  | 6 => if d.1 = 2 then some (6, d, 0)
         else if d.1 = 0 then some (8, (0, 0, 0, 0), 2) else none
  | 7 => if d.1 = 2 then
           if v < p.2.length then
             if p.2.getD v false = false then some (3, (2, i, u, v + 1), 0) else none
           else some (7, d, 2)
         else none
  | 8 => if d.1 = 2 then
           if v < p.2.length then
             if p.2.getD v false = true then some (3, (2, i, u, v + 1), 0) else none
           else some (8, d, 2)
         else none
  | 9 => if d.1 = 2 then some (9, d, 0)
         else if d.1 = 0 then some (10, (0, 0, 0, 0), 2) else none
  | 10 => if d.1 = 2 then if v = p.2.length then some (10, d, 2) else none
          else if d.1 = 1 then some (11, (1, 0, 0, 0), 0) else none
  | 11 => if d.1 = 2 then some (11, (2, i, 0, 0), 0)
          else if d.1 = 0 then some (0, (0, 0, 0, 0), 1) else none
  | _ => none

def pcp12StepRaw (P : BinaryPCPInstance) (q : ℕ) (d : ℕ × ℕ × ℕ × ℕ) :
    Option (ℕ × (ℕ × ℕ × ℕ × ℕ) × ℕ) :=
  if pcp12ValidBool P then pcp12StepRawArm P q d else none

def tmDir12ToNat : TMDir → ℕ
  | .left => 0
  | .stay => 1
  | .right => 2

lemma pcp12StepRaw_eq (P : BinaryPCPInstance) (q : PCPState) (s : PCPTape P) :
    pcp12StepRaw P (pcpStateToFin q).1 (pcp12TapeToDesc P s) =
      (pcpStep P q s).map (fun r => ((pcpStateToFin r.1).1, pcp12TapeToDesc P r.2.1, tmDir12ToNat r.2.2)) := by
  by_cases hval : pcpValid P
  · have hvb : pcp12ValidBool P = true := (pcp12ValidBool_eq_true_iff P).mpr hval
    cases q with
    | start =>
      cases s <;>
        simp [pcp12StepRaw, pcp12StepRawArm, pcpStep, hval, hvb, pcpStateToFin, pcp12TapeToDesc, tmDir12ToNat]
    | first =>
      cases s with
      | L | R => simp [pcp12StepRaw, pcp12StepRawArm, pcpStep, hval, hvb, pcpStateToFin, pcp12TapeToDesc]
      | tile i u v =>
        simp [pcp12StepRaw, pcp12StepRawArm, pcpStep, hval, hvb, pcpStateToFin, pcp12TapeToDesc]
        split_ifs <;> simp [tmDir12ToNat]
    | validate =>
      cases s with
      | L | R =>
        simp [pcp12StepRaw, pcp12StepRawArm, pcpStep, hval, hvb, pcpStateToFin, pcp12TapeToDesc, tmDir12ToNat]
      | tile i u v =>
        simp [pcp12StepRaw, pcp12StepRawArm, pcpStep, hval, hvb, pcpStateToFin, pcp12TapeToDesc]
        split_ifs <;> simp [tmDir12ToNat]
    | rewindTop =>
      cases s <;>
        simp [pcp12StepRaw, pcp12StepRawArm, pcpStep, hval, hvb, pcpStateToFin, pcp12TapeToDesc, tmDir12ToNat]
    | top =>
      cases s with
      | L | R =>
        simp [pcp12StepRaw, pcp12StepRawArm, pcpStep, hval, hvb, pcpStateToFin, pcp12TapeToDesc, tmDir12ToNat]
      | tile i u v =>
        have hp : P.getD i.1 ([], []) = P[i] := List.getD_eq_getElem P ([], []) i.isLt
        simp only [pcp12StepRaw, pcp12StepRawArm, pcpStep, hval, hvb, not_true_eq_false, ↓reduceIte,
          pcpStateToFin, pcp12TapeToDesc, Fin.coe_ofNat_eq_mod, Nat.reduceMod, hp]
        by_cases hlt : u.1 < (P[i]).1.length
        · have hc : (P[i]).1.getD u.1 false = (P[i]).1[u.1]'hlt :=
            List.getD_eq_getElem (P[i]).1 false hlt
          rw [ite_eq_left hlt, dite_eq_left hlt]
          simp only [hc, Option.map_some, Option.some.injEq, Prod.mk.injEq]
          cases (P[i]).1[u.1]'hlt <;> simp [tmDir12ToNat]
        · rw [ite_eq_right hlt, dite_eq_right hlt]
          simp [tmDir12ToNat]
    | rewindBottom cb =>
      cases cb <;> cases s <;>
        simp [pcp12StepRaw, pcp12StepRawArm, pcpStep, hval, hvb, pcpStateToFin, pcp12TapeToDesc, tmDir12ToNat]
    | bottom cb =>
      cases cb with
      | false =>
        cases s with
        | L | R => simp [pcp12StepRaw, pcp12StepRawArm, pcpStep, hval, hvb, pcpStateToFin, pcp12TapeToDesc]
        | tile i u v =>
          have hp : P.getD i.1 ([], []) = P[i] := List.getD_eq_getElem P ([], []) i.isLt
          simp only [pcp12StepRaw, pcp12StepRawArm, pcpStep, hval, hvb, not_true_eq_false, ↓reduceIte,
            pcpStateToFin, pcp12TapeToDesc, Fin.coe_ofNat_eq_mod, Nat.reduceMod, hp]
          by_cases hlt : v.1 < (P[i]).2.length
          · have hc : (P[i]).2.getD v.1 false = (P[i]).2[v.1]'hlt :=
              List.getD_eq_getElem (P[i]).2 false hlt
            rw [ite_eq_left hlt, dite_eq_left hlt]
            simp only [hc]
            cases (P[i]).2[v.1]'hlt <;> simp [tmDir12ToNat]
          · rw [ite_eq_right hlt, dite_eq_right hlt]
            simp [tmDir12ToNat]
      | true =>
        cases s with
        | L | R => simp [pcp12StepRaw, pcp12StepRawArm, pcpStep, hval, hvb, pcpStateToFin, pcp12TapeToDesc]
        | tile i u v =>
          have hp : P.getD i.1 ([], []) = P[i] := List.getD_eq_getElem P ([], []) i.isLt
          simp only [pcp12StepRaw, pcp12StepRawArm, pcpStep, hval, hvb, not_true_eq_false, ↓reduceIte,
            pcpStateToFin, pcp12TapeToDesc, Fin.coe_ofNat_eq_mod, Nat.reduceMod, hp]
          by_cases hlt : v.1 < (P[i]).2.length
          · have hc : (P[i]).2.getD v.1 false = (P[i]).2[v.1]'hlt :=
              List.getD_eq_getElem (P[i]).2 false hlt
            rw [ite_eq_left hlt, dite_eq_left hlt]
            simp only [hc]
            cases (P[i]).2[v.1]'hlt <;> simp [tmDir12ToNat]
          · rw [ite_eq_right hlt, dite_eq_right hlt]
            simp [tmDir12ToNat]
    | rewindEnd =>
      cases s <;>
        simp [pcp12StepRaw, pcp12StepRawArm, pcpStep, hval, hvb, pcpStateToFin, pcp12TapeToDesc, tmDir12ToNat]
    | endState =>
      cases s with
      | L | R =>
        simp [pcp12StepRaw, pcp12StepRawArm, pcpStep, hval, hvb, pcpStateToFin, pcp12TapeToDesc, tmDir12ToNat]
      | tile i u v =>
        have hp : P.getD i.1 ([], []) = P[i] := by simp [List.getD_eq_getElem?_getD]
        simp only [pcp12StepRaw, pcp12StepRawArm, pcpStep, hval, hvb, not_true_eq_false, ↓reduceIte,
          pcpStateToFin, pcp12TapeToDesc, Fin.coe_ofNat_eq_mod, Nat.reduceMod, hp]
        split_ifs <;> simp [tmDir12ToNat]
    | reset =>
      cases s <;>
        simp [pcp12StepRaw, pcp12StepRawArm, pcpStep, hval, hvb, pcpStateToFin, pcp12TapeToDesc, tmDir12ToNat]
  · have hvb : pcp12ValidBool P = false := by
      cases h : pcp12ValidBool P
      · rfl
      · exact absurd ((pcp12ValidBool_eq_true_iff P).mp h) hval
    simp [pcp12StepRaw, pcpStep, hval, hvb]

lemma pcp12StepRaw_mem_descs {P : BinaryPCPInstance} {q : ℕ} {d : ℕ × ℕ × ℕ × ℕ}
    {r : ℕ × (ℕ × ℕ × ℕ × ℕ) × ℕ} (hq : q < 12) (hd : d ∈ pcp12TapeDescs P)
    (hr : pcp12StepRaw P q d = some r) :
    r.1 < 12 ∧ r.2.1 ∈ pcp12TapeDescs P := by
  let q₀ := finToPcpState ⟨q, hq⟩
  have hq₀ : (pcpStateToFin q₀).1 = q := congrArg Fin.val (pcpStateEquiv.right_inv ⟨q, hq⟩)
  obtain ⟨a, rfl⟩ := (mem_pcp12TapeDescs_iff P d).mp hd
  rw [← hq₀, pcp12StepRaw_eq, Option.map_eq_some_iff] at hr
  rcases hr with ⟨⟨q', a', dir⟩, _, rfl⟩
  exact ⟨(pcpStateToFin q').isLt, (mem_pcp12TapeDescs_iff P _).mpr ⟨a', rfl⟩⟩

def pcp12MkRule (descs : List (ℕ × ℕ × ℕ × ℕ)) (q : ℕ) (d : ℕ × ℕ × ℕ × ℕ)
    (r : ℕ × (ℕ × ℕ × ℕ × ℕ) × ℕ) : RawPoly ℕ ℤ :=
  let M := descs.length
  let lhs := if pcpIsLeftReadingNat q then [descs.idxOf d, M + q] else [M + q, descs.idxOf d]
  let rhs := if r.2.2 = 2 then [descs.idxOf r.2.1, M + r.1] else [M + r.1, descs.idxOf r.2.1]
  [(lhs, (1 : ℤ)), (rhs, (-1 : ℤ))]

def pcp12NumVars (P : BinaryPCPInstance) : ℕ :=
  (pcp12TapeDescs P).length + 12

lemma pcp12NumVars_eq (P : BinaryPCPInstance) :
    pcp12NumVars P = Fintype.card (PCPTape P) + 12 := by
  rw [pcp12NumVars, pcp12TapeDescs_length_eq_card]

def pcp12QuadBinomGens (P : BinaryPCPInstance) : RawPolyList ℕ ℤ :=
  let descs := pcp12TapeDescs P
  let M := descs.length
  let letterGens := (List.range M).map (fun i => [([i], (1 : ℤ))])
  let ruleGens := (List.range 12).flatMap (fun q =>
    descs.filterMap (fun d =>
      (pcp12StepRaw P q d).map (pcp12MkRule descs q d)))
  letterGens ++ ruleGens

lemma pcp12QuadBinomGens_valid (P : BinaryPCPInstance) :
    ∀ g ∈ pcp12QuadBinomGens P, IsLetterOrQuadBinom (pcp12NumVars P) g := by
  intro g hg
  simp only [pcp12QuadBinomGens, List.mem_append, List.mem_map, List.mem_flatMap,
    List.mem_filterMap, List.mem_range, Option.map_eq_some_iff] at hg
  rcases hg with ⟨i, hi, rfl⟩ | ⟨q, hq, d, hd, r, hr, rfl⟩
  · left
    exact ⟨i, by dsimp [pcp12NumVars]; omega, rfl⟩
  · right
    obtain ⟨hq', hd'⟩ := pcp12StepRaw_mem_descs hq hd hr
    have hidx : (pcp12TapeDescs P).idxOf d < (pcp12TapeDescs P).length :=
      List.idxOf_lt_length_iff.mpr hd
    have hidx' : (pcp12TapeDescs P).idxOf r.2.1 < (pcp12TapeDescs P).length :=
      List.idxOf_lt_length_iff.mpr hd'
    dsimp only [pcp12MkRule, pcp12NumVars]
    split_ifs <;> refine ⟨_, _, _, _, ?_, ?_, ?_, ?_, rfl⟩ <;> omega

def pcp12ToQuadBinom (P : BinaryPCPInstance) : QuadBinomInput :=
  ⟨(pcp12NumVars P, pcp12QuadBinomGens P), pcp12QuadBinomGens_valid P⟩

lemma pcp12QuadBinomGens_singleLetters (P : BinaryPCPInstance) :
    ((pcp12QuadBinomGens P).filterMap (fun p => match p with | [([a], 1)] => some a | _ => none)).dedup.length =
      (pcp12TapeDescs P).length := by
  let f : RawPoly ℕ ℤ → Option ℕ := fun p => match p with | [([a], 1)] => some a | _ => none
  have hrule : ∀ g ∈ (List.range 12).flatMap (fun q =>
      (pcp12TapeDescs P).filterMap (fun d =>
        (pcp12StepRaw P q d).map (pcp12MkRule (pcp12TapeDescs P) q d))),
      f g = none := by
    intro g hg
    simp only [List.mem_flatMap, List.mem_filterMap, List.mem_range, Option.map_eq_some_iff] at hg
    rcases hg with ⟨q, _, d, _, r, _, rfl⟩
    dsimp only [pcp12MkRule, f]
    split_ifs <;> rfl
  have hmap_gen : ∀ l : List ℕ, (l.map (fun i => [([i], (1 : ℤ))])).filterMap f = l := by
    intro l
    induction l with
    | nil => rfl
    | cons _ _ _ => simp [f]
  have hfmap : (pcp12QuadBinomGens P).filterMap f = List.range (pcp12TapeDescs P).length := by
    dsimp only [pcp12QuadBinomGens]
    rw [List.filterMap_append]
    have h1 := hmap_gen (List.range (pcp12TapeDescs P).length)
    have h2 : (((List.range 12).flatMap (fun q =>
        (pcp12TapeDescs P).filterMap (fun d =>
          (pcp12StepRaw P q d).map (pcp12MkRule (pcp12TapeDescs P) q d)))).filterMap f) = [] := by
      rw [List.filterMap_eq_nil_iff]
      exact hrule
    rw [h1, h2, List.append_nil]
  change ((pcp12QuadBinomGens P).filterMap f).dedup.length = (pcp12TapeDescs P).length
  rw [hfmap, List.Nodup.dedup List.nodup_range, List.length_range]

section ComputabilityHelpers

private lemma computable_list_append12 {α β : Type*} [Primcodable α] [Primcodable β]
    {f g : α → List β} (hf : Computable f) (hg : Computable g) :
    Computable (fun a => f a ++ g a) := by
  have hstep : Computable (fun p : α × β × List β => p.2.1 :: p.2.2) :=
    Computable.list_cons.comp (Computable.fst.comp Computable.snd) (Computable.snd.comp Computable.snd)
  have hfold := computable_list_foldr (fun p : α × β × List β => p.2.1 :: p.2.2) hf hg hstep
  refine hfold.of_eq fun a => ?_
  induction f a with
  | nil => rfl
  | cons b l ih => simp [ih]

private lemma computable_list_flatMap12 {α β σ : Type*} [Primcodable α] [Primcodable β] [Primcodable σ]
    {f : α → List β} (h : α × β → List σ)
    (hf : Computable f) (hh : Computable h) :
    Computable (fun a => (f a).flatMap (fun b => h (a, b))) := by
  have hstep : Computable (fun p : α × β × List σ => h (p.1, p.2.1) ++ p.2.2) :=
    computable_list_append12
      (hh.comp (Computable.pair Computable.fst (Computable.fst.comp Computable.snd)))
      (Computable.snd.comp Computable.snd)
  have hfold := computable_list_foldr (fun p : α × β × List σ => h (p.1, p.2.1) ++ p.2.2)
    hf (Computable.const ([] : List σ)) hstep
  refine hfold.of_eq fun a => ?_
  induction f a with
  | nil => rfl
  | cons b l ih => simp [List.flatMap_cons, ih]

private lemma computable_list_filterMap12 {α β σ : Type*} [Primcodable α] [Primcodable β] [Primcodable σ]
    {f : α → List β} (h : α × β → Option σ)
    (hf : Computable f) (hh : Computable h) :
    Computable (fun a => (f a).filterMap (fun b => h (a, b))) := by
  let step : α × β × List σ → List σ := fun p =>
    match h (p.1, p.2.1) with
    | none => p.2.2
    | some y => y :: p.2.2
  have hstep : Computable step :=
    (Computable.option_casesOn
      (hh.comp (Computable.pair Computable.fst (Computable.fst.comp Computable.snd)))
      (Computable.snd.comp Computable.snd)
      (Computable.list_cons.comp Computable.snd
        (Computable.snd.comp (Computable.snd.comp Computable.fst))).to₂).of_eq fun p => by
      dsimp only [step]
      cases h (p.1, p.2.1) <;> rfl
  have hfold := computable_list_foldr step hf (Computable.const ([] : List σ)) hstep
  refine hfold.of_eq fun a => ?_
  induction f a with
  | nil => rfl
  | cons b l ih =>
    simp only [List.foldr_cons, List.filterMap_cons] at ih ⊢
    dsimp only [step] at ih ⊢
    cases h (a, b) <;> simp [ih]

private lemma computable_ite12 {α β : Type*} [Primcodable α] [Primcodable β]
    {p : α → Prop} [DecidablePred p] {f g : α → β}
    (hp : Computable (fun a => decide (p a))) (hf : Computable f) (hg : Computable g) :
    Computable (fun a => if p a then f a else g a) := by
  refine (Computable.cond hp hf hg).of_eq fun a => ?_
  by_cases ha : p a <;> simp [ha]

private lemma computable_eq12 {α β : Type*} [Primcodable α] [Primcodable β] [DecidableEq β]
    {f g : α → β} (hf : Computable f) (hg : Computable g) :
    Computable (fun a => decide (f a = g a)) :=
  Primrec.eq.decide.to_comp.comp hf hg

private lemma computable_nat_lt12 {α : Type*} [Primcodable α]
    {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable (fun a => decide (f a < g a)) :=
  Primrec.nat_lt.decide.to_comp.comp hf hg

private lemma computable_list_idxOf12 {α : Type*} [Primcodable α] [DecidableEq α]
    [BEq α] [LawfulBEq α] :
    Computable₂ (fun (a : α) (l : List α) => l.idxOf a) := by
  have hstep : Computable (fun q : (α × List α) × α × ℕ =>
      if q.2.1 = q.1.1 then 0 else q.2.2 + 1) :=
    computable_ite12
      (computable_eq12 (Computable.fst.comp Computable.snd) (Computable.fst.comp Computable.fst))
      (Computable.const 0)
      (Primrec.succ.to_comp.comp (Computable.snd.comp Computable.snd))
  have hfold := computable_list_foldr
    (fun q : (α × List α) × α × ℕ => if q.2.1 = q.1.1 then 0 else q.2.2 + 1)
    (Computable.snd : Computable (fun p : α × List α => p.2))
    (Computable.const 0) hstep
  refine hfold.to₂.of_eq fun p => ?_
  rcases p with ⟨a, l⟩
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldr_cons, List.idxOf_cons]
    dsimp only at ih
    by_cases hx : x = a
    · subst hx; simp
    · rw [ite_eq_right hx, beq_false_of_ne hx, ih]; rfl

private lemma computable_pcp12TapeDescs : Computable pcp12TapeDescs := by
  have hiu : Computable (fun x : BinaryPCPInstance × ℕ × ℕ => pcp12DescsOfIU x.1 x.2.1 x.2.2) := by
    have hr : Computable (fun x : BinaryPCPInstance × ℕ × ℕ =>
        List.range ((x.1.getD x.2.1 ([], [])).2.length + 1)) :=
      computable_list_range.comp
        (Primrec.succ.to_comp.comp
          (Computable.list_length.comp
            (Computable.snd.comp
              (computable_list_getD Computable.fst (Computable.fst.comp Computable.snd)
                (Computable.const (([] : List Bool), ([] : List Bool)))))))
    have hm : Computable (fun r : (BinaryPCPInstance × ℕ × ℕ) × ℕ =>
        (2, r.1.2.1, r.1.2.2, r.2)) :=
      Computable.pair (Computable.const 2)
        (Computable.pair (Computable.fst.comp (Computable.snd.comp Computable.fst))
          (Computable.pair (Computable.snd.comp (Computable.snd.comp Computable.fst)) Computable.snd))
    exact (computable_list_map _ hr hm).of_eq fun _ => rfl
  have hi : Computable₂ pcp12DescsOfI := by
    refine Computable₂.mk ?_
    have hr : Computable (fun x : BinaryPCPInstance × ℕ =>
        List.range ((x.1.getD x.2 ([], [])).1.length + 1)) :=
      computable_list_range.comp
        (Primrec.succ.to_comp.comp
          (Computable.list_length.comp
            (Computable.fst.comp
              (computable_list_getD Computable.fst Computable.snd
                (Computable.const (([] : List Bool), ([] : List Bool)))))))
    have g : Computable (fun r : (BinaryPCPInstance × ℕ) × ℕ =>
        ((r.1.1, r.1.2, r.2) : BinaryPCPInstance × ℕ × ℕ)) :=
      Computable.pair (Computable.fst.comp Computable.fst)
        (Computable.pair (Computable.snd.comp Computable.fst) Computable.snd)
    have hf : Computable (fun r : (BinaryPCPInstance × ℕ) × ℕ =>
        pcp12DescsOfIU r.1.1 r.1.2 r.2) :=
      (hiu.comp g).of_eq fun _ => rfl
    exact (computable_list_flatMap12 _ hr hf).of_eq fun _ => rfl
  have hflat := computable_list_flatMap12 (fun r : BinaryPCPInstance × ℕ => pcp12DescsOfI r.1 r.2)
    (computable_list_range.comp Computable.list_length) hi
  exact (Computable.list_cons.comp (Computable.const (0, 0, 0, 0))
    (Computable.list_cons.comp (Computable.const (1, 0, 0, 0)) hflat)).of_eq fun _ => rfl

private lemma computable_pcp12ValidBool : Computable pcp12ValidBool := by
  have h1 : Computable (fun q : BinaryPCPInstance × (List Bool × List Bool) =>
      decide (q.2.1.length = 0)) :=
    computable_eq12 (Computable.list_length.comp (Computable.fst.comp Computable.snd))
      (Computable.const 0)
  have h2 : Computable (fun q : BinaryPCPInstance × (List Bool × List Bool) =>
      decide (q.2.2.length = 0)) :=
    computable_eq12 (Computable.list_length.comp (Computable.snd.comp Computable.snd))
      (Computable.const 0)
  have hp : Computable (fun q : BinaryPCPInstance × (List Bool × List Bool) =>
      !q.2.1.isEmpty && !q.2.2.isEmpty) := by
    refine (Computable.cond h1 (Computable.const false)
      (Computable.cond h2 (Computable.const false) (Computable.const true))).of_eq fun q => ?_
    rcases q with ⟨P, l1, l2⟩
    cases l1 <;> cases l2 <;> simp
  exact computable_list_all _ Computable.id hp

private lemma computable_pcp12StepRaw :
    Computable (fun x : BinaryPCPInstance × ℕ × (ℕ × ℕ × ℕ × ℕ) =>
      pcp12StepRaw x.1 x.2.1 x.2.2) := by
  let Y := BinaryPCPInstance × (ℕ × ℕ × ℕ × ℕ)
  have hd1 : Computable (fun y : Y => y.2.1) := Computable.fst.comp Computable.snd
  have hi : Computable (fun y : Y => y.2.2.1) := Computable.fst.comp (Computable.snd.comp Computable.snd)
  have hu : Computable (fun y : Y => y.2.2.2.1) :=
    Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
  have hv : Computable (fun y : Y => y.2.2.2.2) :=
    Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
  have hp : Computable (fun y : Y => y.1.getD y.2.2.1 ([], [])) :=
    computable_list_getD Computable.fst hi (Computable.const (([] : List Bool), ([] : List Bool)))
  have hp1 : Computable (fun y : Y => (y.1.getD y.2.2.1 ([], [])).1) := Computable.fst.comp hp
  have hp2 : Computable (fun y : Y => (y.1.getD y.2.2.1 ([], [])).2) := Computable.snd.comp hp
  have hlen1 := Computable.list_length.comp hp1
  have hlen2 := Computable.list_length.comp hp2
  have hc1 := computable_list_getD hp1 hu (Computable.const false)
  have hc2 := computable_list_getD hp2 hv (Computable.const false)
  let mkSome : (Y → ℕ) → (Y → ℕ × ℕ × ℕ × ℕ) → (Y → ℕ) →
      Y → Option (ℕ × (ℕ × ℕ × ℕ × ℕ) × ℕ) :=
    fun fq fd fdir y => some (fq y, fd y, fdir y)
  have hsome : ∀ {fq fd fdir}, Computable fq → Computable fd → Computable fdir →
      Computable (mkSome fq fd fdir) := fun hfq hfd hfdir =>
    Computable.option_some.comp (Computable.pair hfq (Computable.pair hfd hfdir))
  have hnone : Computable (fun _ : Y => (none : Option (ℕ × (ℕ × ℕ × ℕ × ℕ) × ℕ))) :=
    Computable.const none
  have huv0 : Computable (fun y : Y => decide (y.2.2.2.1 = 0 ∧ y.2.2.2.2 = 0)) :=
    (Computable.cond (computable_eq12 hu (Computable.const 0))
      (computable_eq12 hv (Computable.const 0)) (Computable.const false)).of_eq fun y => by
      by_cases h1 : y.2.2.2.1 = 0 <;> by_cases h2 : y.2.2.2.2 = 0 <;> simp [h1, h2]
  have ha0 : Computable (fun y : Y => pcp12StepRawArm y.1 0 y.2) :=
    (computable_ite12 (computable_eq12 hd1 (Computable.const 0))
      (Computable.const (some (1, (0, 0, 0, 0), 2))) hnone).of_eq fun _ => rfl
  have ha1 : Computable (fun y : Y => pcp12StepRawArm y.1 1 y.2) :=
    (computable_ite12 (computable_eq12 hd1 (Computable.const 2))
      (computable_ite12 huv0 (hsome (Computable.const 2) Computable.snd (Computable.const 2)) hnone)
      hnone).of_eq fun _ => rfl
  have ha2 : Computable (fun y : Y => pcp12StepRawArm y.1 2 y.2) :=
    (computable_ite12 (computable_eq12 hd1 (Computable.const 2))
      (computable_ite12 huv0 (hsome (Computable.const 2) Computable.snd (Computable.const 2)) hnone)
      (computable_ite12 (computable_eq12 hd1 (Computable.const 1))
        (Computable.const (some (3, (1, 0, 0, 0), 0))) hnone)).of_eq fun _ => rfl
  have ha3 : Computable (fun y : Y => pcp12StepRawArm y.1 3 y.2) :=
    (computable_ite12 (computable_eq12 hd1 (Computable.const 2))
      (hsome (Computable.const 3) Computable.snd (Computable.const 0))
      (computable_ite12 (computable_eq12 hd1 (Computable.const 0))
        (Computable.const (some (4, (0, 0, 0, 0), 2))) hnone)).of_eq fun _ => rfl
  have ha4 : Computable (fun y : Y => pcp12StepRawArm y.1 4 y.2) :=
    (computable_ite12 (computable_eq12 hd1 (Computable.const 2))
      (computable_ite12 (computable_nat_lt12 hu hlen1)
        (hsome (Computable.cond hc1 (Computable.const 6) (Computable.const 5))
          (Computable.pair (Computable.const 2)
            (Computable.pair hi (Computable.pair (Primrec.succ.to_comp.comp hu) hv)))
          (Computable.const 0))
        (hsome (Computable.const 4) Computable.snd (Computable.const 2)))
      (computable_ite12 (computable_eq12 hd1 (Computable.const 1))
        (Computable.const (some (9, (1, 0, 0, 0), 0))) hnone)).of_eq fun _ => rfl
  have ha5 : Computable (fun y : Y => pcp12StepRawArm y.1 5 y.2) :=
    (computable_ite12 (computable_eq12 hd1 (Computable.const 2))
      (hsome (Computable.const 5) Computable.snd (Computable.const 0))
      (computable_ite12 (computable_eq12 hd1 (Computable.const 0))
        (Computable.const (some (7, (0, 0, 0, 0), 2))) hnone)).of_eq fun _ => rfl
  have ha6 : Computable (fun y : Y => pcp12StepRawArm y.1 6 y.2) :=
    (computable_ite12 (computable_eq12 hd1 (Computable.const 2))
      (hsome (Computable.const 6) Computable.snd (Computable.const 0))
      (computable_ite12 (computable_eq12 hd1 (Computable.const 0))
        (Computable.const (some (8, (0, 0, 0, 0), 2))) hnone)).of_eq fun _ => rfl
  have hbot_d' : Computable (fun y : Y => (2, y.2.2.1, y.2.2.2.1, y.2.2.2.2 + 1)) :=
    Computable.pair (Computable.const 2)
      (Computable.pair hi (Computable.pair hu (Primrec.succ.to_comp.comp hv)))
  have ha7 : Computable (fun y : Y => pcp12StepRawArm y.1 7 y.2) :=
    (computable_ite12 (computable_eq12 hd1 (Computable.const 2))
      (computable_ite12 (computable_nat_lt12 hv hlen2)
        (computable_ite12 (computable_eq12 hc2 (Computable.const false))
          (hsome (Computable.const 3) hbot_d' (Computable.const 0)) hnone)
        (hsome (Computable.const 7) Computable.snd (Computable.const 2)))
      hnone).of_eq fun _ => rfl
  have ha8 : Computable (fun y : Y => pcp12StepRawArm y.1 8 y.2) :=
    (computable_ite12 (computable_eq12 hd1 (Computable.const 2))
      (computable_ite12 (computable_nat_lt12 hv hlen2)
        (computable_ite12 (computable_eq12 hc2 (Computable.const true))
          (hsome (Computable.const 3) hbot_d' (Computable.const 0)) hnone)
        (hsome (Computable.const 8) Computable.snd (Computable.const 2)))
      hnone).of_eq fun _ => rfl
  have ha9 : Computable (fun y : Y => pcp12StepRawArm y.1 9 y.2) :=
    (computable_ite12 (computable_eq12 hd1 (Computable.const 2))
      (hsome (Computable.const 9) Computable.snd (Computable.const 0))
      (computable_ite12 (computable_eq12 hd1 (Computable.const 0))
        (Computable.const (some (10, (0, 0, 0, 0), 2))) hnone)).of_eq fun _ => rfl
  have ha10 : Computable (fun y : Y => pcp12StepRawArm y.1 10 y.2) :=
    (computable_ite12 (computable_eq12 hd1 (Computable.const 2))
      (computable_ite12 (computable_eq12 hv hlen2)
        (hsome (Computable.const 10) Computable.snd (Computable.const 2)) hnone)
      (computable_ite12 (computable_eq12 hd1 (Computable.const 1))
        (Computable.const (some (11, (1, 0, 0, 0), 0))) hnone)).of_eq fun _ => rfl
  have ha11 : Computable (fun y : Y => pcp12StepRawArm y.1 11 y.2) :=
    (computable_ite12 (computable_eq12 hd1 (Computable.const 2))
      (hsome (Computable.const 11)
        (Computable.pair (Computable.const 2)
          (Computable.pair hi (Computable.pair (Computable.const 0) (Computable.const 0))))
        (Computable.const 0))
      (computable_ite12 (computable_eq12 hd1 (Computable.const 0))
        (Computable.const (some (0, (0, 0, 0, 0), 1))) hnone)).of_eq fun _ => rfl
  let arms : Y → List (Option (ℕ × (ℕ × ℕ × ℕ × ℕ) × ℕ)) := fun y =>
    [pcp12StepRawArm y.1 0 y.2, pcp12StepRawArm y.1 1 y.2, pcp12StepRawArm y.1 2 y.2,
     pcp12StepRawArm y.1 3 y.2, pcp12StepRawArm y.1 4 y.2, pcp12StepRawArm y.1 5 y.2,
     pcp12StepRawArm y.1 6 y.2, pcp12StepRawArm y.1 7 y.2, pcp12StepRawArm y.1 8 y.2,
     pcp12StepRawArm y.1 9 y.2, pcp12StepRawArm y.1 10 y.2, pcp12StepRawArm y.1 11 y.2]
  have harms : Computable arms :=
    Computable.list_cons.comp ha0 <| Computable.list_cons.comp ha1 <|
    Computable.list_cons.comp ha2 <| Computable.list_cons.comp ha3 <|
    Computable.list_cons.comp ha4 <| Computable.list_cons.comp ha5 <|
    Computable.list_cons.comp ha6 <| Computable.list_cons.comp ha7 <|
    Computable.list_cons.comp ha8 <| Computable.list_cons.comp ha9 <|
    Computable.list_cons.comp ha10 <| Computable.list_cons.comp ha11 (Computable.const [])
  have hlookup : Computable (fun x : BinaryPCPInstance × ℕ × (ℕ × ℕ × ℕ × ℕ) =>
      pcp12StepRawArm x.1 x.2.1 x.2.2) := by
    refine (computable_list_getD
      (harms.comp (Computable.pair Computable.fst (Computable.snd.comp Computable.snd)))
      (Computable.fst.comp Computable.snd) (Computable.const none)).of_eq fun ⟨P, q, d⟩ => ?_
    rcases q with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | q'
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · simp [arms, pcp12StepRawArm]
  exact (Computable.cond (computable_pcp12ValidBool.comp Computable.fst)
    hlookup (Computable.const none)).of_eq fun ⟨P, q, d⟩ => by
    simp only [pcp12StepRaw]
    cases pcp12ValidBool P <;> simp

private lemma computable_pcpIsLeftReadingNat : Computable pcpIsLeftReadingNat := by
  have h3 := computable_eq12 Computable.id (Computable.const 3)
  have h5 := computable_eq12 Computable.id (Computable.const 5)
  have h6 := computable_eq12 Computable.id (Computable.const 6)
  have h9 := computable_eq12 Computable.id (Computable.const 9)
  have h11 := computable_eq12 Computable.id (Computable.const 11)
  exact (Computable.cond h3 (Computable.const true)
    (Computable.cond h5 (Computable.const true)
      (Computable.cond h6 (Computable.const true)
        (Computable.cond h9 (Computable.const true) h11)))).of_eq fun q => by
    dsimp only [pcpIsLeftReadingNat]
    rcases eq_or_ne q 3 with rfl | h3'
    · rfl
    · rcases eq_or_ne q 5 with rfl | h5'
      · rfl
      · rcases eq_or_ne q 6 with rfl | h6'
        · rfl
        · rcases eq_or_ne q 9 with rfl | h9'
          · rfl
          · rcases eq_or_ne q 11 with rfl | h11'
            · rfl
            · simp [h3', h5', h6', h9', h11']

private lemma computable_pcp12MkRule :
    Computable (fun x : (List (ℕ × ℕ × ℕ × ℕ) × ℕ × (ℕ × ℕ × ℕ × ℕ)) ×
        (ℕ × (ℕ × ℕ × ℕ × ℕ) × ℕ) =>
      pcp12MkRule x.1.1 x.1.2.1 x.1.2.2 x.2) := by
  let Q := (List (ℕ × ℕ × ℕ × ℕ) × ℕ × (ℕ × ℕ × ℕ × ℕ)) × (ℕ × (ℕ × ℕ × ℕ × ℕ) × ℕ)
  have hdescs : Computable (fun q : Q => q.1.1) := Computable.fst.comp Computable.fst
  have hM : Computable (fun q : Q => q.1.1.length) := Computable.list_length.comp hdescs
  have hq0 : Computable (fun q : Q => q.1.2.1) := Computable.fst.comp (Computable.snd.comp Computable.fst)
  have hd0 : Computable (fun q : Q => q.1.2.2) := Computable.snd.comp (Computable.snd.comp Computable.fst)
  have hq1 : Computable (fun q : Q => q.2.1) := Computable.fst.comp Computable.snd
  have hd1 : Computable (fun q : Q => q.2.2.1) := Computable.fst.comp (Computable.snd.comp Computable.snd)
  have hdir : Computable (fun q : Q => q.2.2.2) := Computable.snd.comp (Computable.snd.comp Computable.snd)
  have hidx0 : Computable (fun q : Q => q.1.1.idxOf q.1.2.2) :=
    computable_list_idxOf12.comp hd0 hdescs
  have hidx1 : Computable (fun q : Q => q.1.1.idxOf q.2.2.1) :=
    computable_list_idxOf12.comp hd1 hdescs
  have hm0 : Computable (fun q : Q => q.1.1.length + q.1.2.1) :=
    Primrec.nat_add.to_comp.comp hM hq0
  have hm1 : Computable (fun q : Q => q.1.1.length + q.2.1) :=
    Primrec.nat_add.to_comp.comp hM hq1
  have hlr : Computable (fun q : Q => pcpIsLeftReadingNat q.1.2.1) :=
    computable_pcpIsLeftReadingNat.comp hq0
  have hlhs : Computable (fun q : Q =>
      if pcpIsLeftReadingNat q.1.2.1 then [q.1.1.idxOf q.1.2.2, q.1.1.length + q.1.2.1]
      else [q.1.1.length + q.1.2.1, q.1.1.idxOf q.1.2.2]) :=
    (Computable.cond hlr
      (Computable.list_cons.comp hidx0 (Computable.list_cons.comp hm0 (Computable.const [])))
      (Computable.list_cons.comp hm0 (Computable.list_cons.comp hidx0 (Computable.const [])))).of_eq fun q => by
      cases pcpIsLeftReadingNat q.1.2.1 <;> rfl
  have hrhs : Computable (fun q : Q =>
      if q.2.2.2 = 2 then [q.1.1.idxOf q.2.2.1, q.1.1.length + q.2.1]
      else [q.1.1.length + q.2.1, q.1.1.idxOf q.2.2.1]) :=
    computable_ite12 (computable_eq12 hdir (Computable.const 2))
      (Computable.list_cons.comp hidx1 (Computable.list_cons.comp hm1 (Computable.const [])))
      (Computable.list_cons.comp hm1 (Computable.list_cons.comp hidx1 (Computable.const [])))
  exact (Computable.list_cons.comp (Computable.pair hlhs (Computable.const (1 : ℤ)))
    (Computable.list_cons.comp (Computable.pair hrhs (Computable.const (-1 : ℤ)))
      (Computable.const []))).of_eq fun _ => rfl

private lemma computable_pcp12NumVars : Computable pcp12NumVars :=
  Primrec.nat_add.to_comp.comp (Computable.list_length.comp computable_pcp12TapeDescs)
    (Computable.const 12)

private lemma computable_pcp12QuadBinomGens : Computable pcp12QuadBinomGens := by
  have hM : Computable (fun P : BinaryPCPInstance => (pcp12TapeDescs P).length) :=
    Computable.list_length.comp computable_pcp12TapeDescs
  have hlet : Computable (fun P : BinaryPCPInstance =>
      (List.range (pcp12TapeDescs P).length).map (fun i => [([i], (1 : ℤ))])) :=
    computable_list_map
      (fun q : BinaryPCPInstance × ℕ => [([q.2], (1 : ℤ))])
      (computable_list_range.comp hM)
      (Computable.list_cons.comp
        (Computable.pair (Computable.list_cons.comp Computable.snd (Computable.const []))
          (Computable.const (1 : ℤ)))
        (Computable.const []))
  have hrule_d : Computable (fun x : (BinaryPCPInstance × ℕ) × (ℕ × ℕ × ℕ × ℕ) =>
      (pcp12StepRaw x.1.1 x.1.2 x.2).map (pcp12MkRule (pcp12TapeDescs x.1.1) x.1.2 x.2)) := by
    have gopt : Computable (fun x : (BinaryPCPInstance × ℕ) × (ℕ × ℕ × ℕ × ℕ) =>
        ((x.1.1, x.1.2, x.2) : BinaryPCPInstance × ℕ × (ℕ × ℕ × ℕ × ℕ))) :=
      Computable.pair (Computable.fst.comp Computable.fst)
        (Computable.pair (Computable.snd.comp Computable.fst) Computable.snd)
    have hopt : Computable (fun x : (BinaryPCPInstance × ℕ) × (ℕ × ℕ × ℕ × ℕ) =>
        pcp12StepRaw x.1.1 x.1.2 x.2) :=
      (computable_pcp12StepRaw.comp gopt).of_eq fun _ => rfl
    have gmk : Computable (fun p : ((BinaryPCPInstance × ℕ) × (ℕ × ℕ × ℕ × ℕ)) ×
          (ℕ × (ℕ × ℕ × ℕ × ℕ) × ℕ) =>
        (((pcp12TapeDescs p.1.1.1, p.1.1.2, p.1.2), p.2) :
          (List (ℕ × ℕ × ℕ × ℕ) × ℕ × (ℕ × ℕ × ℕ × ℕ)) × (ℕ × (ℕ × ℕ × ℕ × ℕ) × ℕ))) :=
      Computable.pair
        (Computable.pair (computable_pcp12TapeDescs.comp (Computable.fst.comp (Computable.fst.comp Computable.fst)))
          (Computable.pair (Computable.snd.comp (Computable.fst.comp Computable.fst))
            (Computable.snd.comp Computable.fst)))
        Computable.snd
    have hmk : Computable (fun p : ((BinaryPCPInstance × ℕ) × (ℕ × ℕ × ℕ × ℕ)) ×
          (ℕ × (ℕ × ℕ × ℕ × ℕ) × ℕ) =>
        pcp12MkRule (pcp12TapeDescs p.1.1.1) p.1.1.2 p.1.2 p.2) :=
      (computable_pcp12MkRule.comp gmk).of_eq fun _ => rfl
    have hstepOpt : Computable₂ (fun (z₁ : (BinaryPCPInstance × ℕ) × (ℕ × ℕ × ℕ × ℕ))
        (z₂ : ℕ × (ℕ × ℕ × ℕ × ℕ) × ℕ) =>
        some (pcp12MkRule (pcp12TapeDescs z₁.1.1) z₁.1.2 z₁.2 z₂)) :=
      (Computable.option_some.comp hmk).to₂
    exact (Computable.option_casesOn hopt (Computable.const none) hstepOpt).of_eq fun x => by
      cases pcp12StepRaw x.1.1 x.1.2 x.2 <;> rfl
  have hrule_q : Computable (fun x : BinaryPCPInstance × ℕ =>
      (pcp12TapeDescs x.1).filterMap (fun d =>
        (pcp12StepRaw x.1 x.2 d).map (pcp12MkRule (pcp12TapeDescs x.1) x.2 d))) :=
    (computable_list_filterMap12
      (fun x : (BinaryPCPInstance × ℕ) × (ℕ × ℕ × ℕ × ℕ) =>
        (pcp12StepRaw x.1.1 x.1.2 x.2).map (pcp12MkRule (pcp12TapeDescs x.1.1) x.1.2 x.2))
      (computable_pcp12TapeDescs.comp Computable.fst) hrule_d).of_eq fun _ => rfl
  have hrule : Computable (fun P : BinaryPCPInstance =>
      (List.range 12).flatMap (fun q =>
        (pcp12TapeDescs P).filterMap (fun d =>
          (pcp12StepRaw P q d).map (pcp12MkRule (pcp12TapeDescs P) q d)))) :=
    (computable_list_flatMap12
      (fun x : BinaryPCPInstance × ℕ =>
        (pcp12TapeDescs x.1).filterMap (fun d =>
          (pcp12StepRaw x.1 x.2 d).map (pcp12MkRule (pcp12TapeDescs x.1) x.2 d)))
      (Computable.const (List.range 12)) hrule_q).of_eq fun _ => rfl
  exact (computable_list_append12 hlet hrule).of_eq fun _ => rfl

theorem computable_pcp12ToQuadBinom : Computable pcp12ToQuadBinom := by
  rw [← @Computable.encode_iff _ QuadBinomInput]
  have hp : Computable (fun P : BinaryPCPInstance => (pcp12NumVars P, pcp12QuadBinomGens P)) :=
    Computable.pair computable_pcp12NumVars computable_pcp12QuadBinomGens
  exact (Computable.encode.comp hp).of_eq fun _ => rfl

end ComputabilityHelpers

section AlgebraicEquiv

open scoped Classical

def pcp12VarEmbed (P : BinaryPCPInstance) :
    PCPTape P ⊕ (PCPState × Fin 1) → Fin (pcp12NumVars P)
  | Sum.inl a =>
    ⟨(pcp12TapeDescs P).idxOf (pcp12TapeToDesc P a), by
      have hmem : pcp12TapeToDesc P a ∈ pcp12TapeDescs P :=
        (mem_pcp12TapeDescs_iff P _).mpr ⟨a, rfl⟩
      have hlt := List.idxOf_lt_length_iff.mpr hmem
      dsimp only [pcp12NumVars]; omega⟩
  | Sum.inr (q, _) =>
    ⟨(pcp12TapeDescs P).length + (pcpStateToFin q).1, by
      have hlt := (pcpStateToFin q).isLt
      dsimp only [pcp12NumVars]; omega⟩

private lemma pcp12VarEmbed_injective (P : BinaryPCPInstance) :
    Function.Injective (pcp12VarEmbed P) := by
  intro x₁ x₂ h
  rcases x₁ with a₁ | ⟨q₁, j₁⟩ <;> rcases x₂ with a₂ | ⟨q₂, j₂⟩
  · have hm₁ : pcp12TapeToDesc P a₁ ∈ pcp12TapeDescs P :=
      (mem_pcp12TapeDescs_iff P _).mpr ⟨a₁, rfl⟩
    have hm₂ : pcp12TapeToDesc P a₂ ∈ pcp12TapeDescs P :=
      (mem_pcp12TapeDescs_iff P _).mpr ⟨a₂, rfl⟩
    have hv := congrArg Fin.val h
    dsimp only [pcp12VarEmbed] at hv
    have hidx : pcp12TapeToDesc P a₁ = pcp12TapeToDesc P a₂ := by
      have h1 := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hm₁)
      have h2 := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hm₂)
      rw [← h1, ← h2]
      congr 1
    exact congrArg Sum.inl (pcp12TapeToDesc_injective P hidx)
  · exfalso
    have hm₁ : pcp12TapeToDesc P a₁ ∈ pcp12TapeDescs P :=
      (mem_pcp12TapeDescs_iff P _).mpr ⟨a₁, rfl⟩
    have hlt := List.idxOf_lt_length_iff.mpr hm₁
    have hv := congrArg Fin.val h
    dsimp only [pcp12VarEmbed] at hv
    omega
  · exfalso
    have hm₂ : pcp12TapeToDesc P a₂ ∈ pcp12TapeDescs P :=
      (mem_pcp12TapeDescs_iff P _).mpr ⟨a₂, rfl⟩
    have hlt := List.idxOf_lt_length_iff.mpr hm₂
    have hv := congrArg Fin.val h
    dsimp only [pcp12VarEmbed] at hv
    omega
  · have hv := congrArg Fin.val h
    dsimp only [pcp12VarEmbed] at hv
    have hq : q₁ = q₂ := pcpStateEquiv.injective (Fin.ext (by
      change (pcpStateToFin q₁).1 = (pcpStateToFin q₂).1; omega))
    subst hq
    rw [Fin.eq_zero j₁, Fin.eq_zero j₂]

noncomputable def pcp12VarLift (K : Type*) [Field K] (P : BinaryPCPInstance) :
    FreeAlgebra K (PCPTape P ⊕ (PCPState × Fin 1)) →ₐ[K]
      FreeAlgebra K (Fin (pcp12NumVars P)) :=
  FreeAlgebra.lift K (fun x => FreeAlgebra.ι K (pcp12VarEmbed P x))

lemma pcp12VarLift_injective (K : Type*) [Field K] (P : BinaryPCPInstance) :
    Function.Injective (pcp12VarLift K P) := by
  let invFun : Fin (pcp12NumVars P) → FreeAlgebra K (PCPTape P ⊕ (PCPState × Fin 1)) :=
    fun k => if h : ∃ x, pcp12VarEmbed P x = k then FreeAlgebra.ι K (Classical.choose h) else 0
  let ψ : FreeAlgebra K (Fin (pcp12NumVars P)) →ₐ[K]
      FreeAlgebra K (PCPTape P ⊕ (PCPState × Fin 1)) :=
    FreeAlgebra.lift K invFun
  have hcomp : ψ.comp (pcp12VarLift K P) = AlgHom.id K _ := by
    ext x
    simp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.id_apply, pcp12VarLift,
      FreeAlgebra.lift_ι_apply, ψ, invFun]
    have hex : ∃ y, pcp12VarEmbed P y = pcp12VarEmbed P x := ⟨x, rfl⟩
    rw [dite_eq_left hex]
    exact congrArg (FreeAlgebra.ι K) (pcp12VarEmbed_injective P (Classical.choose_spec hex))
  intro a b hab
  have := congrArg ψ hab
  change (ψ.comp (pcp12VarLift K P)) a = (ψ.comp (pcp12VarLift K P)) b at this
  rwa [hcomp] at this

private def pcp12IdxToRawPoly (P : BinaryPCPInstance) :
    PCPTape P ⊕ (RuleIdx12 P × Fin 1) → RawPoly ℕ ℤ
  | Sum.inl a => [([(pcp12TapeDescs P).idxOf (pcp12TapeToDesc P a)], (1 : ℤ))]
  | Sum.inr (⟨(q, α), h⟩, _) =>
    let descs := pcp12TapeDescs P
    let M := descs.length
    let res := (pcpStep P q α).get h
    let lhs := if pcpIsLeftReading q then [descs.idxOf (pcp12TapeToDesc P α), M + (pcpStateToFin q).1]
               else [M + (pcpStateToFin q).1, descs.idxOf (pcp12TapeToDesc P α)]
    let rhs := match res.2.2 with
      | .right => [descs.idxOf (pcp12TapeToDesc P res.2.1), M + (pcpStateToFin res.1).1]
      | .left => [M + (pcpStateToFin res.1).1, descs.idxOf (pcp12TapeToDesc P res.2.1)]
      | .stay => [M + (pcpStateToFin res.1).1, descs.idxOf (pcp12TapeToDesc P res.2.1)]
    [(lhs, (1 : ℤ)), (rhs, (-1 : ℤ))]

private lemma evalRawPolyFin_pcp12IdxToRawPoly (K : Type*) [Field K] (P : BinaryPCPInstance)
    (g : PCPTape P ⊕ (RuleIdx12 P × Fin 1)) :
    evalRawPolyFin (pcp12NumVars P) ((pcp12IdxToRawPoly P g).mapCoeff (Int.cast : ℤ → K)) =
      pcp12VarLift K P ((pcp12WRS K P).evalHom (FreeAlgebra.ι K g)) := by
  have hlt_tape : ∀ a : PCPTape P,
      (pcp12TapeDescs P).idxOf (pcp12TapeToDesc P a) < pcp12NumVars P := by
    intro a
    have h1 := List.idxOf_lt_length_iff.mpr ((mem_pcp12TapeDescs_iff P _).mpr ⟨a, rfl⟩)
    dsimp [pcp12NumVars]; omega
  have hlt_state : ∀ q : PCPState,
      (pcp12TapeDescs P).length + (pcpStateToFin q).1 < pcp12NumVars P := by
    intro q
    have h1 := (pcpStateToFin q).isLt
    dsimp [pcp12NumVars]; omega
  have hl_tape : ∀ a : PCPTape P,
      liftWordFin (K := K) (pcp12NumVars P) [(pcp12TapeDescs P).idxOf (pcp12TapeToDesc P a)] =
        pcp12VarLift K P (FreeAlgebra.ι K (Sum.inl a)) := by
    intro a
    simp [liftWordFin, dite_eq_left (hlt_tape a), pcp12VarLift, pcp12VarEmbed]
  have hl_state_tape : ∀ (q : PCPState) (a : PCPTape P),
      liftWordFin (K := K) (pcp12NumVars P)
          [(pcp12TapeDescs P).length + (pcpStateToFin q).1,
           (pcp12TapeDescs P).idxOf (pcp12TapeToDesc P a)] =
        pcp12VarLift K P (FreeAlgebra.ι K (Sum.inr (q, 0)) * FreeAlgebra.ι K (Sum.inl a)) := by
    intro q a
    simp [liftWordFin, dite_eq_left (hlt_state q), dite_eq_left (hlt_tape a), pcp12VarLift, pcp12VarEmbed]
  have hl_tape_state : ∀ (a : PCPTape P) (q : PCPState),
      liftWordFin (K := K) (pcp12NumVars P)
          [(pcp12TapeDescs P).idxOf (pcp12TapeToDesc P a),
           (pcp12TapeDescs P).length + (pcpStateToFin q).1] =
        pcp12VarLift K P (FreeAlgebra.ι K (Sum.inl a) * FreeAlgebra.ι K (Sum.inr (q, 0))) := by
    intro a q
    simp [liftWordFin, dite_eq_left (hlt_state q), dite_eq_left (hlt_tape a), pcp12VarLift, pcp12VarEmbed]
  rcases g with a | ⟨⟨⟨q, α⟩, h⟩, j⟩
  · simp only [pcp12IdxToRawPoly, RawPoly.mapCoeff, List.map_cons, List.map_nil, Int.cast_one,
      evalRawPolyFin, List.sum_cons, List.sum_nil, add_zero, one_smul,
      WeightedRewriteSystem.evalHom, FreeAlgebra.lift_ι_apply]
    exact hl_tape a
  · rw [Fin.eq_zero j]
    dsimp only [pcp12IdxToRawPoly, WeightedRewriteSystem.evalHom]
    rw [FreeAlgebra.lift_ι_apply]
    dsimp only [WeightedRewriteSystem.diffPoly, pcp12WRS]
    simp only [RawPoly.mapCoeff, evalRawPolyFin, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, Int.cast_one, Int.cast_neg, one_smul, neg_one_smul,
      ← sub_eq_add_neg, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
      Matrix.one_apply_eq, map_sub]
    obtain ⟨⟨q', α', dir⟩, hsome⟩ := Option.isSome_iff_exists.mp h
    have hget : (pcpStep P q α).get h = (q', α', dir) := by
      revert h; rw [hsome]; intro; rfl
    rw [hget]
    congr 1
    · cases hlr : pcpIsLeftReading q
      · simp [hl_state_tape]
      · simp [hl_tape_state]
    · cases dir <;> simp [hl_tape_state, hl_state_tape]

private lemma mem_pcp12QuadBinomGens_iff (P : BinaryPCPInstance) (u : RawPoly ℕ ℤ) :
    u ∈ pcp12QuadBinomGens P ↔
      ∃ g : PCPTape P ⊕ (RuleIdx12 P × Fin 1), pcp12IdxToRawPoly P g = u := by
  simp only [pcp12QuadBinomGens, pcp12MkRule, List.mem_append, List.mem_map, List.mem_flatMap,
    List.mem_filterMap, List.mem_range, Option.map_eq_some_iff]
  constructor
  · rintro (⟨i, hi, rfl⟩ | ⟨q, hq, d, hd, r, hr, rfl⟩)
    · obtain ⟨a, ha⟩ := (mem_pcp12TapeDescs_iff P _).mp (List.getElem_mem hi)
      refine ⟨Sum.inl a, ?_⟩
      dsimp only [pcp12IdxToRawPoly]
      rw [ha, idxOf_getElem_of_nodup (pcp12TapeDescs_nodup P) i hi]
    · obtain ⟨a, rfl⟩ := (mem_pcp12TapeDescs_iff P d).mp hd
      let q₀ := finToPcpState ⟨q, hq⟩
      have hq₀ : (pcpStateToFin q₀).1 = q := congrArg Fin.val (pcpStateEquiv.right_inv ⟨q, hq⟩)
      rw [← hq₀, pcp12StepRaw_eq, Option.map_eq_some_iff] at hr
      rcases hr with ⟨res, hres, rfl⟩
      have his : (pcpStep P q₀ a).isSome = true := Option.isSome_iff_exists.mpr ⟨res, hres⟩
      refine ⟨Sum.inr (⟨(q₀, a), his⟩, 0), ?_⟩
      have hget : (pcpStep P q₀ a).get his = res := by
        revert his; rw [hres]; intro; rfl
      dsimp only [pcp12IdxToRawPoly]
      rw [hget]
      conv_rhs => rw [← hq₀, pcpIsLeftReadingNat_eq]
      cases res.2.2 <;> simp [tmDir12ToNat, hq₀]
  · rintro ⟨g, rfl⟩
    rcases g with a | ⟨⟨⟨q, α⟩, h⟩, j⟩
    · left
      have hm : pcp12TapeToDesc P a ∈ pcp12TapeDescs P :=
        (mem_pcp12TapeDescs_iff P _).mpr ⟨a, rfl⟩
      exact ⟨(pcp12TapeDescs P).idxOf (pcp12TapeToDesc P a),
        List.idxOf_lt_length_iff.mpr hm, rfl⟩
    · right
      rw [Fin.eq_zero j]
      refine ⟨(pcpStateToFin q).1, (pcpStateToFin q).isLt,
        pcp12TapeToDesc P α, (mem_pcp12TapeDescs_iff P _).mpr ⟨α, rfl⟩,
        ((pcpStateToFin ((pcpStep P q α).get h).1).1,
         pcp12TapeToDesc P ((pcpStep P q α).get h).2.1,
         tmDir12ToNat ((pcpStep P q α).get h).2.2), ?_, ?_⟩
      · rw [pcp12StepRaw_eq, Option.map_eq_some_iff]
        exact ⟨(pcpStep P q α).get h, (Option.some_get h).symm, rfl⟩
      · dsimp only [pcp12IdxToRawPoly]
        rw [pcpIsLeftReadingNat_eq]
        cases ((pcpStep P q α).get h).2.2 <;> simp [tmDir12ToNat]

theorem adjoinQuadBinom_pcp12ToQuadBinom_eq (K : Type*) [Field K] (P : BinaryPCPInstance) :
    adjoinQuadBinom K (pcp12ToQuadBinom P) =
      ((pcp12WRS K P).subalgebra).map (pcp12VarLift K P) := by
  change Algebra.adjoin K
      ((fun g => evalRawPolyFin (pcp12NumVars P) (g.mapCoeff (Int.cast : ℤ → K))) ''
        {g | g ∈ pcp12QuadBinomGens P}) =
    ((pcp12WRS K P).subalgebra).map (pcp12VarLift K P)
  rw [← evalHom_range_eq_subalgebra (pcp12WRS K P)]
  change Algebra.adjoin K _ =
    Subalgebra.map (pcp12VarLift K P) (FreeAlgebra.lift K _).range
  rw [← Algebra.adjoin_range_eq_range_freeAlgebra_lift, AlgHom.map_adjoin]
  congr 1
  ext y
  simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_range]
  constructor
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨g, rfl⟩ := (mem_pcp12QuadBinomGens_iff P u).mp hu
    exact ⟨(pcp12WRS K P).evalHom (FreeAlgebra.ι K g),
      ⟨g, by simp [WeightedRewriteSystem.evalHom]⟩,
      (evalRawPolyFin_pcp12IdxToRawPoly K P g).symm⟩
  · rintro ⟨_, ⟨g, rfl⟩, rfl⟩
    exact ⟨pcp12IdxToRawPoly P g, (mem_pcp12QuadBinomGens_iff P _).mpr ⟨g, rfl⟩,
      by simp [WeightedRewriteSystem.evalHom, evalRawPolyFin_pcp12IdxToRawPoly]⟩

noncomputable def pcp12QuadBinom_algEquiv (K : Type*) [Field K] (P : BinaryPCPInstance) :
    (pcp12WRS K P).subalgebra ≃ₐ[K] adjoinQuadBinom K (pcp12ToQuadBinom P) :=
  (subalgebraMapEquivOfInj (pcp12VarLift K P) (pcp12VarLift_injective K P) _).trans
    (Subalgebra.equivOfEq _ _ (adjoinQuadBinom_pcp12ToQuadBinom_eq K P).symm)

theorem pcp12ToQuadBinom_free_iff (K : Type*) [Field K] (P : BinaryPCPInstance) :
    IsFreeFinAlgSubalgebra (adjoinQuadBinom K (pcp12ToQuadBinom P)) ↔
      ¬ HasBinaryPCPSolution P := by
  have hfin : ((fun g : RawPoly ℕ ℤ =>
      evalRawPolyFin (pcp12NumVars P) (g.mapCoeff (Int.cast : ℤ → K))) ''
      { g | g ∈ pcp12QuadBinomGens P }).Finite :=
    ((pcp12QuadBinomGens P).finite_toSet).image _
  change IsFreeFinAlgSubalgebra (Algebra.adjoin K
      ((fun g : RawPoly ℕ ℤ =>
        evalRawPolyFin (pcp12NumVars P) (g.mapCoeff (Int.cast : ℤ → K))) ''
        { g | g ∈ pcp12QuadBinomGens P })) ↔ ¬ HasBinaryPCPSolution P
  rw [← isFreeAlgSubalgebra_iff_exists_fin_basis.{_, 0, 0} _ hfin,
    ← pcp12WRS_isFreeAlg_iff K P]
  exact ⟨IsFreeAlgSubalgebra.of_algEquiv (pcp12QuadBinom_algEquiv K P).symm,
    IsFreeAlgSubalgebra.of_algEquiv (pcp12QuadBinom_algEquiv K P)⟩

end AlgebraicEquiv

/-- The focused manuscript's binary reduction, obtained by encoding the twelve-marker output. -/
def pcp12ToSignedTwoLetter (P : BinaryPCPInstance) : SignedTwoLetterInput :=
  encodeQuadBinomToSignedTwoLetter (pcp12ToQuadBinom P)

theorem computable_pcp12ToSignedTwoLetter : Computable pcp12ToSignedTwoLetter :=
  computable_encodeQuadBinomToSignedTwoLetter.comp computable_pcp12ToQuadBinom

theorem pcp12ToSignedTwoLetter_free_iff (K : Type*) [Field K] (P : BinaryPCPInstance) :
    IsFreeFinAlgSubalgebra
      (adjoinRawPolyList ((pcp12ToSignedTwoLetter P).1.map (RawPoly.mapCoeff (Int.cast : ℤ → K)))) ↔
      ¬ HasBinaryPCPSolution P := by
  change IsFreeFinAlgSubalgebra (adjoinRawPolyList
    ((encodeQuadBinomToSignedTwoLetter (pcp12ToQuadBinom P)).1.map
      (RawPoly.mapCoeff (Int.cast : ℤ → K)))) ↔ _
  rw [adjoinRawPolyList_encodeQuadBinomToSignedTwoLetter_eq,
    ← pcp12ToQuadBinom_free_iff K P]
  let x := pcp12ToQuadBinom P
  let e := subalgebraMapEquivOfInj (binaryHomogEmbed K x.1.1)
    (binaryHomogEmbed_injective K x.1.1) (adjoinQuadBinom K x)
  exact ⟨IsFreeFinAlgSubalgebra.of_algEquiv e.symm, IsFreeFinAlgSubalgebra.of_algEquiv e⟩


end TwelveMarkerQuadBinom

/-! ### 4. Three-Cell Cycle Bound, Homogeneous Degree `k`/`2k`, and Arbitrary Finite Alphabets -/

section FocusedManuscriptExtensions

lemma isHomogeneous_evalRawPoly_of_isSyntacticHomog {K A : Type*} [CommSemiring K]
    {p : RawPoly A K} (hp : IsSyntacticHomog p) :
    IsHomogeneous (evalRawPoly (K := K) p) := by
  rcases hp with ⟨d, hd⟩
  refine isHomogeneous_iff_coeff.mpr ⟨d, ?_⟩
  intro w hw
  have hsum : ∀ q : RawPoly A K, coeff w (evalRawPoly (K := K) q) =
      (q.map fun t => t.2 * coeff w (evalWord (K := K) t.1)).sum := by
    intro q
    induction q with
    | nil => simp [evalRawPoly, coeff_zero]
    | cons t ts ih =>
      simp only [evalRawPoly, List.map_cons, List.sum_cons, coeff_add, coeff_smul]
      exact congrArg (t.2 * coeff w (evalWord (K := K) t.1) + ·) ih
  rw [hsum p] at hw
  have hex : ∃ x ∈ p.map (fun t => t.2 * coeff w (evalWord (K := K) t.1)), x ≠ 0 := by
    by_contra h
    push Not at h
    exact hw (List.sum_eq_zero h)
  rcases hex with ⟨_, hx, hx0⟩
  rcases List.mem_map.mp hx with ⟨t, ht, rfl⟩
  have hc0 : coeff w (evalWord (K := K) t.1) ≠ 0 := fun hc => hx0 (by simp [hc])
  rw [coeff_evalWord] at hc0
  by_cases htw : t.1 = w
  · subst htw; exact hd t ht
  · exact absurd (ite_eq_right htw) hc0

/-- Tape-cell offset sum of a cell of `PCPTape P`. -/
private def pcpCellOffset {P : BinaryPCPInstance} : PCPTape P → ℕ
  | .L => 0
  | .R => 0
  | .tile _ u v => u.1 + v.1

private lemma pcpStep_right_preserves_sym {P : BinaryPCPInstance} {q q' : PCPState}
    {a a' : PCPTape P} (h : pcpStep P q a = some (q', a', .right)) : a' = a := by
  dsimp only [pcpStep] at h
  split_ifs at h
  cases q <;> cases a <;> simp at h
  all_goals
    first
    | exact h.2.2.symm
    | (rcases h with ⟨_, rfl, _⟩; rfl)
    | (split_ifs at h <;> simp at h; rcases h with ⟨_, rfl, _⟩; rfl)

private lemma pcpMachine_no_two_cell_cycle {K : Type*} [Field K] {P : BinaryPCPInstance}
    {cs : List (FTMCfg (PCPTape P) PCPState)} (hcs : (pcpMachine K P).IsCycle cs)
    (hlen : ∀ c ∈ cs, c.left.length + c.right.length = 2) : False := by
  have hpos : 0 < cs.length := List.length_pos_of_ne_nil hcs.1
  let M := pcpMachine K P
  let c : ℕ → FTMCfg (PCPTape P) PCPState := fun t => cs[t % cs.length]'(Nat.mod_lt _ hpos)
  have hmem : ∀ t, c t ∈ cs := fun t => List.getElem_mem _
  have hstep : ∀ t, M.stepCfg (c t) = some (c (t + 1)) := by
    intro t
    have hrun := M.runCfg_isCycle hcs
    have h1 := hrun (t + 1)
    rw [FiniteTapeMachine.runCfg, hrun t, Option.bind_some] at h1
    exact h1
  have hper : ∀ t, c (t + cs.length) = c t := fun t => by simp [c, Nat.add_mod_right]
  have hval : pcpValid P := by
    by_contra hnv
    have h0 := hstep 0
    rcases hc : c 0 with ⟨u, q, _ | ⟨β, v⟩⟩
    · rw [hc] at h0; simp [FiniteTapeMachine.stepCfg] at h0
    · rw [hc] at h0; simp [M, FiniteTapeMachine.stepCfg, pcpMachine, pcpStep, hnv] at h0
  have hno_start : ∀ t, (c t).state ≠ .start := by
    intro t hst
    have ht0 := hstep t
    have hlen_t := hlen (c t) (hmem t)
    rcases hct : c t with ⟨u, q, r⟩
    rw [hct] at hst hlen_t ht0; dsimp only at hst hlen_t; subst hst
    rcases r with _ | ⟨α, r'⟩
    · simp [FiniteTapeMachine.stepCfg] at ht0
    · cases α with
      | R | tile _ _ _ => simp [M, FiniteTapeMachine.stepCfg, pcpMachine, pcpStep, hval] at ht0
      | L =>
        simp only [M, FiniteTapeMachine.stepCfg, pcpMachine, pcpStep, hval, not_true_eq_false,
          ↓reduceIte, Option.some.injEq] at ht0
        have ht1 := hstep (t + 1)
        rw [← ht0] at ht1
        rcases r' with _ | ⟨β, r''⟩
        · simp [FiniteTapeMachine.stepCfg] at ht1
        · have hr'' : r'' = [] := by
            simp only [List.length_cons] at hlen_t
            exact List.length_eq_zero_iff.mp (by omega)
          subst hr''
          cases β with
          | L | R => simp [M, FiniteTapeMachine.stepCfg, pcpMachine, pcpStep, hval] at ht1
          | tile i u_i v_i =>
            by_cases huv : u_i = 0 ∧ v_i = 0
            · rcases huv with ⟨rfl, rfl⟩
              simp [M, FiniteTapeMachine.stepCfg, pcpMachine, pcpStep, hval] at ht1
              have ht2 := hstep (t + 2)
              rw [show t + 2 = (t + 1) + 1 from rfl, ← ht1] at ht2
              simp [FiniteTapeMachine.stepCfg] at ht2
            · simp [M, FiniteTapeMachine.stepCfg, pcpMachine, pcpStep, hval, huv] at ht1
  have hno_reset : ∀ t, (c t).state ≠ .reset := by
    intro t hst
    have ht0 := hstep t
    have hlen_t := hlen (c t) (hmem t)
    rcases hct : c t with ⟨u, q, r⟩
    rw [hct] at hst hlen_t ht0; dsimp only at hst hlen_t; subst hst
    rcases r with _ | ⟨α, r'⟩
    · simp [FiniteTapeMachine.stepCfg] at ht0
    · cases α with
      | L =>
        simp only [M, FiniteTapeMachine.stepCfg, pcpMachine, pcpStep, hval, not_true_eq_false,
          ↓reduceIte, Option.some.injEq] at ht0
        exact hno_start (t + 1) (by rw [← ht0])
      | R => simp [M, FiniteTapeMachine.stepCfg, pcpMachine, pcpStep, hval] at ht0
      | tile i u_i v_i =>
        rcases u with _ | ⟨a, u'⟩
        · simp [M, FiniteTapeMachine.stepCfg, pcpMachine, pcpStep, hval] at ht0
        · have hu' : u' = [] ∧ r' = [] := by
            simp only [List.length_cons] at hlen_t
            exact ⟨List.length_eq_zero_iff.mp (by omega), List.length_eq_zero_iff.mp (by omega)⟩
          rcases hu' with ⟨rfl, rfl⟩
          simp only [M, FiniteTapeMachine.stepCfg, pcpMachine, pcpStep, hval, not_true_eq_false,
            ↓reduceIte, List.cons_ne_nil, ↓reduceDIte, List.dropLast_singleton,
            List.getLast_singleton, Option.some.injEq] at ht0
          have ht1 := hstep (t + 1)
          rw [← ht0] at ht1
          cases a with
          | L =>
            simp only [M, FiniteTapeMachine.stepCfg, pcpMachine, pcpStep, hval, not_true_eq_false,
              ↓reduceIte, Option.some.injEq] at ht1
            exact hno_start (t + 2) (by rw [show t + 2 = (t + 1) + 1 from rfl, ← ht1])
          | R | tile _ _ _ => simp [M, FiniteTapeMachine.stepCfg, pcpMachine, pcpStep, hval] at ht1
  have hcell1_inc : ∀ t, (c t).left.length = 1 →
      ∃ a b₁ b₂ : PCPTape P,
        c t = ⟨[a], (c t).state, [b₁]⟩ ∧
        c (t + 2) = ⟨[a], (c (t + 2)).state, [b₂]⟩ ∧
        pcpCellOffset b₁ < pcpCellOffset b₂ := by
    intro t hlu
    have hlen_t := hlen (c t) (hmem t)
    rcases hct : c t with ⟨u, q, r⟩
    rw [hct] at hlu hlen_t; dsimp only at hlu hlen_t
    rcases u with _ | ⟨a, u'⟩
    · simp at hlu
    · have hu' : u' = [] := by simpa using hlu
      subst hu'
      rcases r with _ | ⟨b₁, r'⟩
      · have := hstep t; rw [hct] at this; simp [FiniteTapeMachine.stepCfg] at this
      · have hr' : r' = [] := List.length_eq_zero_iff.mp (by simp at hlen_t; omega)
        subst hr'
        have ht0 := hstep t
        rw [hct] at ht0
        have hstep_t : ∃ q' b₂, pcpStep P q b₁ = some (q', b₂, .left) ∧
            c (t + 1) = ⟨[], q', [a, b₂]⟩ := by
          cases hps : pcpStep P q b₁ with
          | none => simp [M, FiniteTapeMachine.stepCfg, pcpMachine, hps] at ht0
          | some res =>
            rcases res with ⟨q', b₂, dir⟩
            cases dir with
            | left =>
              simp only [M, FiniteTapeMachine.stepCfg, pcpMachine, hps,
                List.cons_ne_nil, ↓reduceDIte, List.dropLast_singleton,
                List.getLast_singleton, Option.some.injEq] at ht0
              exact ⟨q', b₂, rfl, ht0.symm⟩
            | right =>
              simp only [M, FiniteTapeMachine.stepCfg, pcpMachine, hps, Option.some.injEq] at ht0
              have ht1 := hstep (t + 1)
              rw [← ht0] at ht1
              simp [FiniteTapeMachine.stepCfg] at ht1
            | stay =>
              have hres : q = .reset := ((pcpIsLeftReading_of_pcpStep hps).2.2 rfl).1
              exact absurd (by rw [hct]; exact hres) (hno_reset t)
        rcases hstep_t with ⟨q', b₂, hps0, hc1⟩
        have ht1 := hstep (t + 1)
        rw [hc1] at ht1
        have hq'_no_reset : q' ≠ .reset := fun h => hno_reset (t + 1) (by rw [hc1]; exact h)
        have hstep_t1 : ∃ q'', pcpStep P q' a = some (q'', a, .right) ∧
            c (t + 2) = ⟨[a], q'', [b₂]⟩ := by
          cases hps1 : pcpStep P q' a with
          | none => simp [M, FiniteTapeMachine.stepCfg, pcpMachine, hps1] at ht1
          | some res =>
            rcases res with ⟨q'', a', dir1⟩
            cases dir1 with
            | left => simp [M, FiniteTapeMachine.stepCfg, pcpMachine, hps1] at ht1
            | stay =>
              have hres : q' = .reset := ((pcpIsLeftReading_of_pcpStep hps1).2.2 rfl).1
              exact absurd hres hq'_no_reset
            | right =>
              have ha' : a' = a := pcpStep_right_preserves_sym hps1
              subst ha'
              simp only [M, FiniteTapeMachine.stepCfg, pcpMachine, hps1,
                List.nil_append, Option.some.injEq] at ht1
              exact ⟨q'', rfl, ht1.symm⟩
        rcases hstep_t1 with ⟨q'', hps1, hc2⟩
        have hnot_top_R : ∀ s, c s = ⟨[.L], .top, [.R]⟩ → False := by
          intro s hcs_eq
          have hs0 := hstep s; rw [hcs_eq] at hs0
          simp only [M, FiniteTapeMachine.stepCfg, pcpMachine, pcpStep, hval, not_true_eq_false,
            ↓reduceIte, List.cons_ne_nil, ↓reduceDIte, List.dropLast_singleton,
            List.getLast_singleton, Option.some.injEq] at hs0
          have hs1 := hstep (s + 1); rw [← hs0] at hs1
          simp only [M, FiniteTapeMachine.stepCfg, pcpMachine, pcpStep, hval, not_true_eq_false,
            ↓reduceIte, List.nil_append, Option.some.injEq] at hs1
          have hs2 := hstep (s + 2); rw [show s + 2 = (s + 1) + 1 from rfl, ← hs1] at hs2
          simp only [M, FiniteTapeMachine.stepCfg, pcpMachine, pcpStep, hval, not_true_eq_false,
            ↓reduceIte, List.cons_ne_nil, ↓reduceDIte, List.dropLast_singleton,
            List.getLast_singleton, Option.some.injEq] at hs2
          exact hno_reset (s + 3) (by rw [show s + 3 = (s + 2) + 1 from rfl, ← hs2])
        have hinc : pcpCellOffset b₁ < pcpCellOffset b₂ := by
          dsimp only [pcpStep] at hps0
          rw [ite_eq_right (not_not.mpr hval)] at hps0
          cases q with
          | start | first => cases b₁ <;> simp at hps0
          | validate =>
            cases b₁ with
            | L => simp at hps0
            | tile _ _ _ => simp at hps0
            | R =>
              simp only [Option.some.injEq, Prod.mk.injEq] at hps0
              rcases hps0 with ⟨rfl, rfl, _⟩
              dsimp only [pcpStep] at hps1
              rw [ite_eq_right (not_not.mpr hval)] at hps1
              cases a with
              | R | tile _ _ _ => simp at hps1
              | L =>
                simp only [Option.some.injEq, Prod.mk.injEq] at hps1
                rcases hps1 with ⟨rfl, _, _⟩
                exact absurd hc2 (hnot_top_R (t + 2))
          | rewindTop | rewindBottom _ | rewindEnd =>
            cases b₁ <;> simp at hps0
            · exfalso
              have hprev := hstep (t + cs.length - 1)
              have hnext_eq : (t + cs.length - 1) + 1 = t + cs.length := by omega
              rw [hnext_eq, hper, hct] at hprev
              rcases hcp : c (t + cs.length - 1) with ⟨up, qp, rp⟩
              rw [hcp] at hprev
              rcases rp with _ | ⟨αp, rp'⟩
              · simp [FiniteTapeMachine.stepCfg] at hprev
              · cases hpsp : pcpStep P qp αp with
                | none => simp [M, FiniteTapeMachine.stepCfg, pcpMachine, hpsp] at hprev
                | some resp =>
                  rcases resp with ⟨qp', αp', dirp⟩
                  cases dirp with
                  | left =>
                    rcases up with _ | ⟨ap, up'⟩
                    · simp [M, FiniteTapeMachine.stepCfg, pcpMachine, hpsp] at hprev
                    · simp only [M, FiniteTapeMachine.stepCfg, pcpMachine, hpsp,
                        List.cons_ne_nil, ↓reduceDIte, Option.some.injEq, FTMCfg.mk.injEq] at hprev
                      have hlenp := hlen (c (t + cs.length - 1)) (hmem _)
                      rw [hcp] at hlenp
                      have hdrop : ([a] : List (PCPTape P)).length = (ap :: up').dropLast.length :=
                        congrArg List.length hprev.1.symm
                      simp at hdrop hlenp; omega
                  | stay =>
                    have hres := ((pcpIsLeftReading_of_pcpStep hpsp).2.2 rfl).2.2.1
                    simp only [M, FiniteTapeMachine.stepCfg, pcpMachine, hpsp,
                      Option.some.injEq, FTMCfg.mk.injEq] at hprev
                    have : PCPState.start = _ := hres.symm.trans hprev.2.1
                    cases this
                  | right =>
                    have hnotlr := (pcpIsLeftReading_of_pcpStep hpsp).2.1 rfl
                    simp only [M, FiniteTapeMachine.stepCfg, pcpMachine, hpsp,
                      Option.some.injEq, FTMCfg.mk.injEq] at hprev
                    rw [hprev.2.1] at hnotlr
                    simp [pcpIsLeftReading] at hnotlr
          | top =>
            cases b₁ with
            | L => simp at hps0
            | R =>
              simp only [Option.some.injEq, Prod.mk.injEq] at hps0
              rcases hps0 with ⟨rfl, rfl, _⟩
              dsimp only [pcpStep] at hps1
              rw [ite_eq_right (not_not.mpr hval)] at hps1
              cases a with
              | R | tile _ _ _ => simp at hps1
              | L =>
                simp only [Option.some.injEq, Prod.mk.injEq] at hps1
                rcases hps1 with ⟨rfl, _, _⟩
                have hs2 := hstep (t + 2); rw [hc2] at hs2
                simp only [M, FiniteTapeMachine.stepCfg, pcpMachine, pcpStep, hval,
                  not_true_eq_false, ↓reduceIte, List.cons_ne_nil, ↓reduceDIte,
                  List.dropLast_singleton, List.getLast_singleton, Option.some.injEq] at hs2
                exact absurd (by rw [show t + 3 = (t + 2) + 1 from rfl, ← hs2]) (hno_reset (t + 3))
            | tile i u_i v_i =>
              simp only at hps0
              split_ifs at hps0 with hu_lt
              · simp only [Option.some.injEq, Prod.mk.injEq] at hps0
                rcases hps0 with ⟨_, rfl, _⟩
                simp only [pcpCellOffset]; omega
              · simp at hps0
          | bottom bit =>
            cases b₁ with
            | L | R => simp at hps0
            | tile i u_i v_i =>
              simp only at hps0
              split_ifs at hps0 with hv_lt hbit
              · simp only [Option.some.injEq, Prod.mk.injEq] at hps0
                rcases hps0 with ⟨_, rfl, _⟩
                simp only [pcpCellOffset]; omega
              · simp at hps0
          | endState =>
            cases b₁ with
            | L => simp at hps0
            | tile _ _ _ => simp at hps0
            | R =>
              simp only [Option.some.injEq, Prod.mk.injEq] at hps0
              exact absurd hps0.1.symm hq'_no_reset
          | reset => exact absurd (by rw [hct]) (hno_reset t)
        exact ⟨a, b₁, b₂, rfl, by simp only [hc2], hinc⟩
  have hex1 : ∃ t₀, (c t₀).left.length = 1 := by
    have h0len := hlen (c 0) (hmem 0)
    rcases h0 : c 0 with ⟨u, q, r⟩
    rw [h0] at h0len; dsimp only at h0len
    rcases u with _ | ⟨a, u'⟩
    · have ht0 := hstep 0; rw [h0] at ht0
      rcases r with _ | ⟨α, r'⟩
      · simp [FiniteTapeMachine.stepCfg] at ht0
      · cases hps : pcpStep P q α with
        | none => simp [M, FiniteTapeMachine.stepCfg, pcpMachine, hps] at ht0
        | some res =>
          rcases res with ⟨q', α', dir⟩
          cases dir with
          | left => simp [M, FiniteTapeMachine.stepCfg, pcpMachine, hps] at ht0
          | stay =>
            exact absurd (by rw [h0]; exact ((pcpIsLeftReading_of_pcpStep hps).2.2 rfl).1) (hno_reset 0)
          | right =>
            simp only [M, FiniteTapeMachine.stepCfg, pcpMachine, hps,
              List.nil_append, Option.some.injEq] at ht0
            exact ⟨1, by rw [← ht0]; rfl⟩
    · rcases r with _ | ⟨β, r'⟩
      · have ht0 := hstep 0; rw [h0] at ht0; simp [FiniteTapeMachine.stepCfg] at ht0
      · refine ⟨0, ?_⟩
        rw [h0]
        simp only [List.length_cons] at h0len ⊢
        omega
  obtain ⟨t₀, ht₀⟩ := hex1
  have hiter : ∀ k, ∃ a b₀ b_k,
      c t₀ = ⟨[a], (c t₀).state, [b₀]⟩ ∧
      c (t₀ + 2 * k) = ⟨[a], (c (t₀ + 2 * k)).state, [b_k]⟩ ∧
      pcpCellOffset b₀ + k ≤ pcpCellOffset b_k := by
    intro k
    induction k with
    | zero =>
      obtain ⟨a, b₁, _, hct0, _, _⟩ := hcell1_inc t₀ ht₀
      exact ⟨a, b₁, b₁, hct0, by simpa using hct0, le_rfl⟩
    | succ k ih =>
      obtain ⟨a, b₀, b_k, hct0, hck, hle⟩ := ih
      have hlenk : (c (t₀ + 2 * k)).left.length = 1 := by rw [hck]; rfl
      obtain ⟨a', b_k', b_next, hck', hck2, hlt⟩ := hcell1_inc (t₀ + 2 * k) hlenk
      rw [hck] at hck'
      rcases FTMCfg.mk.inj hck' with ⟨ha_eq, _, hb_eq⟩
      have ha' : a = a' := List.cons.inj ha_eq |>.1
      have hb' : b_k = b_k' := List.cons.inj hb_eq |>.1
      subst ha'; subst hb'
      refine ⟨a, b₀, b_next, hct0, ?_, by omega⟩
      simpa [Nat.mul_succ, Nat.add_assoc] using hck2
  obtain ⟨a, b₀, b_per, hct0, hcper, hle⟩ := hiter cs.length
  have heq_per : c (t₀ + 2 * cs.length) = c t₀ := by
    rw [show t₀ + 2 * cs.length = (t₀ + cs.length) + cs.length by omega, hper, hper]
  rw [heq_per, hct0] at hcper
  have hb_eq : b₀ = b_per := List.cons.inj (FTMCfg.mk.inj hcper).2.2 |>.1
  subst hb_eq
  omega

/-- Every directed cycle in the 12-marker PCP rewrite graph uses at least three tape cells
    (accompanying report, Section 4: "Every cycle thus gives a Post correspondence solution and
    uses at least three tape cells"). -/
theorem pcp12WRS_cycle_ge_three_cells (K : Type*) [Field K] (P : BinaryPCPInstance)
    {edges : List (List (PCPTape P) × RuleIdx12 P × List (PCPTape P))}
    (hc : (pcp12WRS K P).IsCycle edges) :
    ∀ e ∈ edges, 3 ≤ e.1.length + 1 + e.2.2.length := by
  have hpos : 0 < edges.length := List.length_pos_of_ne_nil hc.1
  have hmem_zip := List.forall_iff_forall_mem.mp hc.2
  have hlink : ∀ i (hi : i < edges.length),
      (pcp12WRS K P).target (edges[i]'hi) =
        (pcp12WRS K P).source (edges[(i + 1) % edges.length]'(Nat.mod_lt _ hpos)) := by
    intro i hi
    have hi_zip : i < (edges.zip (edges.tail ++ [edges.head hc.1])).length := by
      simp [List.length_tail]; omega
    have hz := hmem_zip _ (List.getElem_mem hi_zip)
    rw [List.getElem_zip] at hz
    by_cases hlt1 : i + 1 < edges.length
    · have ht : i < edges.tail.length := by rw [List.length_tail]; omega
      rw [List.getElem_append_left ht, List.getElem_tail] at hz
      simpa [Nat.mod_eq_of_lt hlt1] using hz
    · have heq : i = edges.length - 1 := by omega
      have hge : edges.tail.length ≤ i := by rw [List.length_tail]; omega
      rw [List.getElem_append_right hge] at hz
      have hidx : i - edges.tail.length = 0 := by rw [List.length_tail]; omega
      simp only [hidx, List.getElem_singleton, List.head_eq_getElem] at hz
      have hm : (i + 1) % edges.length = 0 := by rw [heq, Nat.sub_add_cancel hpos, Nat.mod_self]
      simpa [hm] using hz
  have hlen_src : ∀ e : List (PCPTape P) × RuleIdx12 P × List (PCPTape P),
      ((pcp12WRS K P).source e).left.length + ((pcp12WRS K P).source e).right.length =
        e.1.length + 1 + e.2.2.length := fun e => by
    rcases e with ⟨u, ρ, v⟩
    simp only [WeightedRewriteSystem.source]
    cases ((pcp12WRS K P).lhs ρ).markerRight with
    | false => simp; omega
    | true => simp
  have hlen_tgt : ∀ e : List (PCPTape P) × RuleIdx12 P × List (PCPTape P),
      ((pcp12WRS K P).target e).left.length + ((pcp12WRS K P).target e).right.length =
        e.1.length + 1 + e.2.2.length := fun e => by
    rcases e with ⟨u, ρ, v⟩
    simp only [WeightedRewriteSystem.target]
    cases ((pcp12WRS K P).rhs ρ).markerRight with
    | false => simp; omega
    | true => simp
  have hconst_idx : ∀ i (hi : i < edges.length),
      (edges[i]'hi).1.length + 1 + (edges[i]'hi).2.2.length =
        (edges[0]'hpos).1.length + 1 + (edges[0]'hpos).2.2.length := by
    intro i
    induction i with
    | zero => intro _; rfl
    | succ i ih =>
      intro hi
      have hi' : i < edges.length := by omega
      have hlnk := hlink i hi'
      simp only [Nat.mod_eq_of_lt hi] at hlnk
      have hlen_eq :
          (edges[i]'hi').1.length + 1 + (edges[i]'hi').2.2.length =
            (edges[i + 1]'hi).1.length + 1 + (edges[i + 1]'hi).2.2.length := by
        rw [← hlen_tgt, ← hlen_src, hlnk]
      exact hlen_eq.symm.trans (ih hi')
  have hconst : ∀ e' ∈ edges,
      e'.1.length + 1 + e'.2.2.length =
        (edges[0]'hpos).1.length + 1 + (edges[0]'hpos).2.2.length := by
    intro e' he'
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he'
    exact hconst_idx i hi
  have hcs : (pcpMachine K P).IsCycle (edges.map pcpEdge12ToCfg) := by
    refine ⟨by simp [hc.1], ?_⟩
    have hmap_len : (edges.map pcpEdge12ToCfg).length = edges.length := List.length_map _
    refine List.forall_iff_forall_mem.mpr fun p hp => ?_
    obtain ⟨i, hi_zip, rfl⟩ := List.mem_iff_getElem.mp hp
    have hi : i < edges.length := by
      simp only [List.length_zip, List.length_append, List.length_tail, List.length_singleton,
        hmap_len] at hi_zip
      omega
    rw [List.getElem_zip]
    have h1 : (edges.map pcpEdge12ToCfg)[i]'(by rw [hmap_len]; exact hi) =
        pcpEdge12ToCfg (edges[i]'hi) := List.getElem_map _
    have h2 : ((edges.map pcpEdge12ToCfg).tail ++
        [(edges.map pcpEdge12ToCfg).head (by simp [hc.1])])[i]'(by
          simp only [List.length_append, List.length_tail, List.length_singleton, hmap_len]; omega) =
        pcpEdge12ToCfg (edges[(i + 1) % edges.length]'(Nat.mod_lt _ hpos)) := by
      by_cases hlt1 : i + 1 < edges.length
      · have ht : i < (edges.map pcpEdge12ToCfg).tail.length := by
          rw [List.length_tail, hmap_len]; omega
        rw [List.getElem_append_left ht, List.getElem_tail, List.getElem_map]
        simp [Nat.mod_eq_of_lt hlt1]
      · have heq : i = edges.length - 1 := by omega
        have hge : (edges.map pcpEdge12ToCfg).tail.length ≤ i := by
          rw [List.length_tail, hmap_len]; omega
        rw [List.getElem_append_right hge]
        have hidx : i - (edges.map pcpEdge12ToCfg).tail.length = 0 := by
          rw [List.length_tail, hmap_len]; omega
        simp only [hidx, List.getElem_singleton, List.head_eq_getElem, List.getElem_map]
        have hm : (i + 1) % edges.length = 0 := by rw [heq, Nat.sub_add_cancel hpos, Nat.mod_self]
        simp [hm]
    rw [h1, h2]
    exact pcpMachine_stepCfg_of_pcp12WRS_link K P (hlink i hi)
  intro e he
  by_contra hlt3
  rcases (by omega : e.1.length + 1 + e.2.2.length = 1 ∨ e.1.length + 1 + e.2.2.length = 2) with h1 | h2
  · apply pcp12WRS_oneCellAcyclic K P
    have hall1 : ∀ e' ∈ edges, e'.1 = [] ∧ e'.2.2 = [] := by
      intro e' he'
      have hlen' : e'.1.length + 1 + e'.2.2.length = 1 :=
        (hconst e' he').trans ((hconst e he).symm.trans h1)
      exact ⟨List.length_eq_zero_iff.mp (by omega), List.length_eq_zero_iff.mp (by omega)⟩
    refine ⟨edges.map (fun e' => e'.2.1), by simp [hc.1], ?_⟩
    refine List.forall_iff_forall_mem.mpr fun p hp => ?_
    obtain ⟨i, hi_zip, rfl⟩ := List.mem_iff_getElem.mp hp
    have hi : i < edges.length := by
      simp only [List.length_zip, List.length_append, List.length_tail, List.length_singleton,
        List.length_map] at hi_zip
      omega
    rw [List.getElem_zip]
    have h_i := hall1 (edges[i]'hi) (List.getElem_mem hi)
    have h_j := hall1 (edges[(i + 1) % edges.length]'(Nat.mod_lt _ hpos)) (List.getElem_mem _)
    have hlnk := hlink i hi
    have he_i : edges[i]'hi = ([], (edges[i]'hi).2.1, []) :=
      Prod.ext h_i.1 (Prod.ext rfl h_i.2)
    have he_j : edges[(i + 1) % edges.length]'(Nat.mod_lt _ hpos) =
        ([], (edges[(i + 1) % edges.length]'(Nat.mod_lt _ hpos)).2.1, []) :=
      Prod.ext h_j.1 (Prod.ext rfl h_j.2)
    have h2' : ((edges.map fun e' => e'.2.1).tail ++
        [(edges.map fun e' => e'.2.1).head (by simp [hc.1])])[i]'(by
          simp only [List.length_append, List.length_tail, List.length_singleton, List.length_map]
          omega) = (edges[(i + 1) % edges.length]'(Nat.mod_lt _ hpos)).2.1 := by
      by_cases hlt1 : i + 1 < edges.length
      · have ht : i < (edges.map fun e' => e'.2.1).tail.length := by
          rw [List.length_tail, List.length_map]; omega
        rw [List.getElem_append_left ht, List.getElem_tail, List.getElem_map]
        simp [Nat.mod_eq_of_lt hlt1]
      · have heq : i = edges.length - 1 := by omega
        have hge : (edges.map fun e' => e'.2.1).tail.length ≤ i := by
          rw [List.length_tail, List.length_map]; omega
        rw [List.getElem_append_right hge]
        have hidx : i - (edges.map fun e' => e'.2.1).tail.length = 0 := by
          rw [List.length_tail, List.length_map]; omega
        simp only [hidx, List.getElem_singleton, List.head_eq_getElem, List.getElem_map]
        have hm : (i + 1) % edges.length = 0 := by rw [heq, Nat.sub_add_cancel hpos, Nat.mod_self]
        simp [hm]
    rw [List.getElem_map, h2']
    simpa only [← he_i, ← he_j] using hlnk
  · apply pcpMachine_no_two_cell_cycle hcs
    intro cfg hcfg
    rcases List.mem_map.mp hcfg with ⟨e', he', rfl⟩
    have hlen' : e'.1.length + 1 + e'.2.2.length = 2 :=
      (hconst e' he').trans ((hconst e he).symm.trans h2)
    simpa [pcpEdge12ToCfg, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hlen'

/-- Degree and homogeneity structure of `pcp12ToSignedTwoLetter` (accompanying report, Section 4):
    with `k = pcp12NumVars P`, every tape/marker generator has degree `k` (`[(w, 1)]`), every
    rule binomial has degree `2k` (`[(w₁, 1), (w₂, -1)]`), and every polynomial is both
    syntactically and semantically homogeneous over every field `K`. -/
theorem pcp12ToSignedTwoLetter_deg_homog (P : BinaryPCPInstance) :
    let k := pcp12NumVars P
    ∀ p ∈ (pcp12ToSignedTwoLetter P).1,
      ((∃ w : List (Fin 2), w.length = k ∧ p = [(w, 1)]) ∨
       (∃ w₁ w₂ : List (Fin 2), w₁.length = 2 * k ∧ w₂.length = 2 * k ∧
         p = [(w₁, 1), (w₂, -1)])) ∧
      IsSyntacticHomog p ∧
      ∀ (K : Type*) [Field K],
        IsSyntacticHomog (p.mapCoeff (Int.cast : ℤ → K)) ∧
        IsHomogeneous (evalRawPoly (K := K) (p.mapCoeff (Int.cast : ℤ → K))) := by
  intro k p hp
  dsimp only [pcp12ToSignedTwoLetter, encodeQuadBinomToSignedTwoLetter] at hp
  rcases List.mem_map.mp hp with ⟨g₀, hg₀, rfl⟩
  have hv := (pcp12ToQuadBinom P).2 g₀ hg₀
  have h1_eq : (pcp12ToQuadBinom P).1.1 = k := rfl
  rcases hv with ⟨x, hx, rfl⟩ | ⟨x₁, y₁, x₂, y₂, hx₁, hy₁, hx₂, hy₂, rfl⟩
  · have hxk : x < k := hx
    have hw : encodeWordToBinary k [x] = some (binaryFixedLenCode k ⟨x, hxk⟩) := by
      simp [encodeWordToBinary, hxk]
    have hpoly : encodeRawPolyToBinary (pcp12ToQuadBinom P).1.1 [([x], (1 : ℤ))] =
        [(binaryFixedLenCode k ⟨x, hxk⟩, (1 : ℤ))] := by
      rw [h1_eq]
      simp [encodeRawPolyToBinary, hw]
    rw [hpoly]
    have hlen : (binaryFixedLenCode k ⟨x, hxk⟩).length = k := binaryFixedLenCode_length k ⟨x, hxk⟩
    have hsh : IsSyntacticHomog [(binaryFixedLenCode k ⟨x, hxk⟩, (1 : ℤ))] :=
      ⟨k, fun t ht => by rw [List.mem_singleton.mp ht]; exact hlen⟩
    refine ⟨Or.inl ⟨binaryFixedLenCode k ⟨x, hxk⟩, hlen, rfl⟩, hsh, fun K _ => ?_⟩
    have hshK : IsSyntacticHomog
        (RawPoly.mapCoeff (Int.cast : ℤ → K) [(binaryFixedLenCode k ⟨x, hxk⟩, (1 : ℤ))]) :=
      ⟨k, fun t ht => by
        simp only [RawPoly.mapCoeff, List.map_cons, List.map_nil, List.mem_singleton] at ht
        rw [ht]; exact hlen⟩
    exact ⟨hshK, isHomogeneous_evalRawPoly_of_isSyntacticHomog hshK⟩
  · have hx₁' : x₁ < k := hx₁
    have hy₁' : y₁ < k := hy₁
    have hx₂' : x₂ < k := hx₂
    have hy₂' : y₂ < k := hy₂
    have hw₁ : encodeWordToBinary k [x₁, y₁] =
        some (binaryFixedLenCode k ⟨x₁, hx₁'⟩ ++ binaryFixedLenCode k ⟨y₁, hy₁'⟩) := by
      simp [encodeWordToBinary, hx₁', hy₁']
    have hw₂ : encodeWordToBinary k [x₂, y₂] =
        some (binaryFixedLenCode k ⟨x₂, hx₂'⟩ ++ binaryFixedLenCode k ⟨y₂, hy₂'⟩) := by
      simp [encodeWordToBinary, hx₂', hy₂']
    have hpoly : encodeRawPolyToBinary (pcp12ToQuadBinom P).1.1
          [([x₁, y₁], (1 : ℤ)), ([x₂, y₂], (-1 : ℤ))] =
        [(binaryFixedLenCode k ⟨x₁, hx₁'⟩ ++ binaryFixedLenCode k ⟨y₁, hy₁'⟩, (1 : ℤ)),
         (binaryFixedLenCode k ⟨x₂, hx₂'⟩ ++ binaryFixedLenCode k ⟨y₂, hy₂'⟩, (-1 : ℤ))] := by
      rw [h1_eq]
      simp [encodeRawPolyToBinary, hw₁, hw₂]
    rw [hpoly]
    have hlen₁ : (binaryFixedLenCode k ⟨x₁, hx₁'⟩ ++ binaryFixedLenCode k ⟨y₁, hy₁'⟩).length = 2 * k := by
      simp [binaryFixedLenCode_length]; omega
    have hlen₂ : (binaryFixedLenCode k ⟨x₂, hx₂'⟩ ++ binaryFixedLenCode k ⟨y₂, hy₂'⟩).length = 2 * k := by
      simp [binaryFixedLenCode_length]; omega
    have hsh : IsSyntacticHomog
        [(binaryFixedLenCode k ⟨x₁, hx₁'⟩ ++ binaryFixedLenCode k ⟨y₁, hy₁'⟩, (1 : ℤ)),
         (binaryFixedLenCode k ⟨x₂, hx₂'⟩ ++ binaryFixedLenCode k ⟨y₂, hy₂'⟩, (-1 : ℤ))] := by
      refine ⟨2 * k, fun t ht => ?_⟩
      rcases List.mem_cons.mp ht with rfl | ht
      · exact hlen₁
      · rw [List.mem_singleton.mp ht]; exact hlen₂
    refine ⟨Or.inr ⟨_, _, hlen₁, hlen₂, rfl⟩, hsh, fun K _ => ?_⟩
    have hshK : IsSyntacticHomog
        (RawPoly.mapCoeff (Int.cast : ℤ → K)
          [(binaryFixedLenCode k ⟨x₁, hx₁'⟩ ++ binaryFixedLenCode k ⟨y₁, hy₁'⟩, (1 : ℤ)),
           (binaryFixedLenCode k ⟨x₂, hx₂'⟩ ++ binaryFixedLenCode k ⟨y₂, hy₂'⟩, (-1 : ℤ))]) := by
      refine ⟨2 * k, fun t ht => ?_⟩
      simp only [RawPoly.mapCoeff, List.map_cons, List.map_nil] at ht
      rcases List.mem_cons.mp ht with rfl | ht
      · exact hlen₁
      · rw [List.mem_singleton.mp ht]; exact hlen₂
    exact ⟨hshK, isHomogeneous_evalRawPoly_of_isSyntacticHomog hshK⟩

/-- Map the letters of a raw polynomial along `f : A → B`. -/
def RawPoly.mapAlph {A B K : Type*} (f : A → B) (p : RawPoly A K) : RawPoly B K :=
  p.map fun (w, c) => (w.map f, c)

private lemma evalWord_map {K A B : Type*} [CommSemiring K] (f : A → B) (w : List A) :
    evalWord (K := K) (w.map f) = FreeAlgebra.lift K (fun a => FreeAlgebra.ι K (f a)) (evalWord w) := by
  induction w with
  | nil => simp [evalWord]
  | cons a w ih =>
    rw [List.map_cons, evalWord_cons, evalWord_cons, map_mul, FreeAlgebra.lift_ι_apply, ih]

private lemma evalRawPoly_mapAlph {K A B : Type*} [CommSemiring K] (f : A → B) (p : RawPoly A K) :
    evalRawPoly (K := K) (p.mapAlph f) =
      FreeAlgebra.lift K (fun a => FreeAlgebra.ι K (f a)) (evalRawPoly p) := by
  induction p with
  | nil => simp [RawPoly.mapAlph, evalRawPoly]
  | cons t ts ih =>
    simp only [RawPoly.mapAlph, evalRawPoly, List.map_cons, List.sum_cons, map_add, map_smul,
      evalWord_map]
    rw [← RawPoly.mapAlph, ← evalRawPoly, ← evalRawPoly, ih]

private lemma isSyntacticHomog_mapAlph {A B K : Type*} (f : A → B) {p : RawPoly A K}
    (hp : IsSyntacticHomog p) : IsSyntacticHomog (p.mapAlph f) := by
  rcases hp with ⟨d, hd⟩
  refine ⟨d, fun t ht => ?_⟩
  rcases List.mem_map.mp ht with ⟨s, hs, rfl⟩
  simpa using hd s hs

private lemma adjoinRawPolyList_mapAlph {K A B : Type*} [CommSemiring K] (f : A → B)
    (Y : RawPolyList A K) :
    adjoinRawPolyList (K := K) (Y.map (RawPoly.mapAlph f)) =
      (adjoinRawPolyList (K := K) Y).map (FreeAlgebra.lift K (fun a => FreeAlgebra.ι K (f a))) := by
  rw [adjoinRawPolyList, adjoinRawPolyList, AlgHom.map_adjoin]
  congr 1
  ext z
  simp only [Set.mem_image, Set.mem_ofPred_eq, List.mem_map]
  constructor
  · rintro ⟨q, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨evalRawPoly p, ⟨p, hp, rfl⟩, (evalRawPoly_mapAlph f p).symm⟩
  · rintro ⟨y, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨p.mapAlph f, ⟨p, hp, rfl⟩, evalRawPoly_mapAlph f p⟩

private lemma freeAlgebra_lift_ι_injective {K A B : Type*} [CommSemiring K] [DecidableEq B]
    {f : A → B} (hf : Function.Injective f) (hne : Nonempty A) :
    Function.Injective (FreeAlgebra.lift K (fun a => FreeAlgebra.ι K (f a))) := by
  classical
  let a₀ : A := Classical.arbitrary A
  let g : B → A := fun b => if h : ∃ a, f a = b then Classical.choose h else a₀
  have hgf : ∀ a, g (f a) = a := fun a => by
    have hex : ∃ a', f a' = f a := ⟨a, rfl⟩
    simpa only [g, dite_eq_left hex] using hf (Classical.choose_spec hex)
  let L : FreeAlgebra K B →ₐ[K] FreeAlgebra K A :=
    FreeAlgebra.lift K (fun b => FreeAlgebra.ι K (g b))
  have hcomp : L.comp (FreeAlgebra.lift K (fun a => FreeAlgebra.ι K (f a))) = AlgHom.id K _ := by
    apply FreeAlgebra.hom_ext
    funext a
    simp [L, hgf a]
  intro x y hxy
  have h1 : L (FreeAlgebra.lift K (fun a => FreeAlgebra.ι K (f a)) x) = x := by
    have := AlgHom.congr_fun hcomp x
    simpa [AlgHom.comp_apply] using this
  have h2 : L (FreeAlgebra.lift K (fun a => FreeAlgebra.ι K (f a)) y) = y := by
    have := AlgHom.congr_fun hcomp y
    simpa [AlgHom.comp_apply] using this
  rw [← h1, ← h2, hxy]

private lemma computable_mapAlph {A B K : Type*} [Primcodable A] [Primcodable B] [Primcodable K]
    {f : A → B} (hf : Computable f) :
    Computable (RawPoly.mapAlph (K := K) f) := by
  have hword : Computable (fun w : List A => w.map f) :=
    (computable_list_map (fun q : List A × A => f q.2) Computable.id
      (hf.comp Computable.snd)).of_eq fun _ => rfl
  exact (computable_list_map (fun q : RawPoly A K × (List A × K) => (q.2.1.map f, q.2.2))
    Computable.id
    (Computable.pair (hword.comp (Computable.fst.comp Computable.snd))
      (Computable.snd.comp Computable.snd))).of_eq fun _ => rfl

/-- Computable homogeneous reduction from nonempty binary PCP into `K⟨A⟩` for any fixed finite
    alphabet `A` of cardinality at least `2` (accompanying report, Section 4, final paragraph). -/
theorem pcp12_homog_reduction_of_two_le_card.{w}
    (K : Type) [Field K] [DecidableEq K] [Primcodable K] [EffectiveField K]
    (A : Type) [Fintype A] [DecidableEq A] [Primcodable A] (hcard : 2 ≤ Fintype.card A) :
    ∃ red : BinaryPCPInstance → HomogInput A K,
      Computable red ∧
      (∀ P, ∀ p ∈ (red P).1, IsHomogeneous (evalRawPoly (K := K) p)) ∧
      (∀ P, IsFreeAlgSubalgebra.{0, 0, w} (adjoinRawPolyList (red P).1) ↔
        ¬ HasBinaryPCPSolution P) ∧
      (∀ P, IsFreeRingSubalgebra.{0, 0, w} (adjoinRawPolyList (red P).1) ↔
        ¬ HasBinaryPCPSolution P) := by
  obtain ⟨a₀, a₁, hne⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card A)
  let ι : Fin 2 → A := fun i => if i = 0 then a₀ else a₁
  have hι_inj : Function.Injective ι := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [ι] at hij ⊢
    · exact absurd hij hne
    · exact absurd hij.symm hne
  have hι_comp : Computable ι := computable_of_fintype ι
  let mapPoly : RawPoly (Fin 2) ℤ → RawPoly A K :=
    fun p => (p.mapCoeff (Int.cast : ℤ → K)).mapAlph ι
  have hmapPoly_comp : Computable mapPoly :=
    (computable_mapAlph hι_comp).comp <|
      (computable_list_map (fun q : RawPoly (Fin 2) ℤ × (List (Fin 2) × ℤ) => (q.2.1, (q.2.2 : K)))
        Computable.id
        (Computable.pair (Computable.fst.comp Computable.snd)
          ((EffectiveField.computable_intCast K).comp (Computable.snd.comp Computable.snd)))).of_eq
        fun _ => rfl
  let redRaw : BinaryPCPInstance → RawPolyList A K :=
    fun P => (pcp12ToSignedTwoLetter P).1.map mapPoly
  have hredRaw_homog : ∀ P, ∀ p ∈ redRaw P, IsSyntacticHomog p := by
    intro P p hp
    rcases List.mem_map.mp hp with ⟨g, hg, rfl⟩
    exact isSyntacticHomog_mapAlph ι ((pcp12ToSignedTwoLetter_deg_homog P g hg).2.2 K).1
  let red : BinaryPCPInstance → HomogInput A K := fun P => ⟨redRaw P, hredRaw_homog P⟩
  have hred_comp : Computable red := by
    refine Computable.subtype_mk (PrimrecPred.forall_mem_list primrecPred_isSyntacticHomog) ?_
    have hval : Primrec (fun x : SignedTwoLetterInput => x.1) := Primrec.subtypeVal
    exact (computable_list_map (fun q : BinaryPCPInstance × RawPoly (Fin 2) ℤ => mapPoly q.2)
      (hval.to_comp.comp computable_pcp12ToSignedTwoLetter)
      (hmapPoly_comp.comp Computable.snd)).of_eq fun _ => rfl
  have hfree_iff : ∀ P,
      IsFreeAlgSubalgebra.{0, 0, w} (adjoinRawPolyList (red P).1) ↔ ¬ HasBinaryPCPSolution P := by
    intro P
    have hfin : (evalRawPoly (K := K) '' { p | p ∈ (red P).1 }).Finite :=
      ((red P).1.finite_toSet).image _
    change IsFreeAlgSubalgebra.{0, 0, w} (Algebra.adjoin K (evalRawPoly '' { p | p ∈ (red P).1 })) ↔ _
    rw [isFreeAlgSubalgebra_iff_exists_fin_basis.{0, 0, w} _ hfin]
    change IsFreeFinAlgSubalgebra (adjoinRawPolyList (red P).1) ↔ _
    have hred_eq : (red P).1 =
        ((pcp12ToSignedTwoLetter P).1.map (RawPoly.mapCoeff (Int.cast : ℤ → K))).map
          (RawPoly.mapAlph ι) := by
      simp [red, redRaw, mapPoly, List.map_map, Function.comp_def]
    rw [hred_eq, adjoinRawPolyList_mapAlph]
    have hinj := freeAlgebra_lift_ι_injective (K := K) hι_inj ⟨0⟩
    let e := subalgebraMapEquivOfInj (FreeAlgebra.lift K (fun i => FreeAlgebra.ι K (ι i))) hinj
      (adjoinRawPolyList ((pcp12ToSignedTwoLetter P).1.map (RawPoly.mapCoeff (Int.cast : ℤ → K))))
    exact (⟨IsFreeFinAlgSubalgebra.of_algEquiv e.symm, IsFreeFinAlgSubalgebra.of_algEquiv e⟩ :
      IsFreeFinAlgSubalgebra _ ↔ _).trans (pcp12ToSignedTwoLetter_free_iff K P)
  refine ⟨red, hred_comp, fun P p hp => isHomogeneous_evalRawPoly_of_isSyntacticHomog ((red P).2 p hp),
    hfree_iff, fun P => ?_⟩
  rw [isFreeRingSubalgebra_iff_isFreeAlgSubalgebra.{0, 0, w}]
  exact hfree_iff P

/-- Undecidability of abstract freeness for homogeneous polynomial lists in `K⟨A⟩` for any
    effective field `K` and any fixed finite alphabet `A` with `|A| ≥ 2` (`K`-algebra iso). -/
theorem undecidable_free_homog_of_two_le_card.{w}
    (K : Type) [Field K] [DecidableEq K] [Primcodable K] [EffectiveField K]
    (A : Type) [Fintype A] [DecidableEq A] [Primcodable A] (hcard : 2 ≤ Fintype.card A) :
    ¬ ComputablePred (fun Y : HomogInput A K =>
      IsFreeAlgSubalgebra.{0, 0, w} (adjoinRawPolyList Y.1)) := by
  intro hcomp
  obtain ⟨red, hred, _, hfree, _⟩ := pcp12_homog_reduction_of_two_le_card.{w} K A hcard
  have hmany : HasBinaryPCPSolution ≤₀
      (fun Y : HomogInput A K => ¬ IsFreeAlgSubalgebra.{0, 0, w} (adjoinRawPolyList Y.1)) :=
    ⟨red, hred, fun P => by dsimp only; rw [hfree P, not_not]⟩
  exact not_computablePred_hasBinaryPCPSolution
    (ComputablePred.computable_of_manyOneReducible hmany hcomp.not)

/-- Undecidability of abstract freeness for homogeneous polynomial lists in `K⟨A⟩` for any
    effective field `K` and any fixed finite alphabet `A` with `|A| ≥ 2` (unital ring iso). -/
theorem undecidable_free_ring_homog_of_two_le_card.{w}
    (K : Type) [Field K] [DecidableEq K] [Primcodable K] [EffectiveField K]
    (A : Type) [Fintype A] [DecidableEq A] [Primcodable A] (hcard : 2 ≤ Fintype.card A) :
    ¬ ComputablePred (fun Y : HomogInput A K =>
      IsFreeRingSubalgebra.{0, 0, w} (adjoinRawPolyList Y.1)) := by
  intro hcomp
  obtain ⟨red, hred, _, _, hring⟩ := pcp12_homog_reduction_of_two_le_card.{w} K A hcard
  have hmany : HasBinaryPCPSolution ≤₀
      (fun Y : HomogInput A K => ¬ IsFreeRingSubalgebra.{0, 0, w} (adjoinRawPolyList Y.1)) :=
    ⟨red, hred, fun P => by dsimp only; rw [hring P, not_not]⟩
  exact not_computablePred_hasBinaryPCPSolution
    (ComputablePred.computable_of_manyOneReducible hmany hcomp.not)

/-- Undecidability of abstract freeness for arbitrary finite polynomial lists in `K⟨A⟩`
    whenever `|A| ≥ 2` (`K`-algebra isomorphism), directly via the 12-marker PCP reduction. -/
theorem undecidable_free_of_two_le_card.{w}
    (K : Type) [Field K] [DecidableEq K] [Primcodable K] [EffectiveField K]
    (A : Type) [Fintype A] [DecidableEq A] [Primcodable A] (hcard : 2 ≤ Fintype.card A) :
    ¬ ComputablePred (fun Y : RawPolyList A K =>
      IsFreeAlgSubalgebra.{0, 0, w} (adjoinRawPolyList Y)) := by
  intro hcomp
  have hval : Primrec (fun Y : HomogInput A K => Y.1) := Primrec.subtypeVal
  have hhom : ComputablePred (fun Y : HomogInput A K =>
      IsFreeAlgSubalgebra.{0, 0, w} (adjoinRawPolyList Y.1)) :=
    ComputablePred.computable_of_manyOneReducible ⟨Subtype.val, hval.to_comp, fun _ => Iff.rfl⟩ hcomp
  exact undecidable_free_homog_of_two_le_card.{w} K A hcard hhom

/-- Undecidability of abstract freeness for arbitrary finite polynomial lists in `K⟨A⟩`
    whenever `|A| ≥ 2` (literal unital ring isomorphism), directly via the 12-marker PCP reduction. -/
theorem undecidable_free_ring_of_two_le_card.{w}
    (K : Type) [Field K] [DecidableEq K] [Primcodable K] [EffectiveField K]
    (A : Type) [Fintype A] [DecidableEq A] [Primcodable A] (hcard : 2 ≤ Fintype.card A) :
    ¬ ComputablePred (fun Y : RawPolyList A K =>
      IsFreeRingSubalgebra.{0, 0, w} (adjoinRawPolyList Y)) := by
  intro hcomp
  have hval : Primrec (fun Y : HomogInput A K => Y.1) := Primrec.subtypeVal
  have hhom : ComputablePred (fun Y : HomogInput A K =>
      IsFreeRingSubalgebra.{0, 0, w} (adjoinRawPolyList Y.1)) :=
    ComputablePred.computable_of_manyOneReducible ⟨Subtype.val, hval.to_comp, fun _ => Iff.rfl⟩ hcomp
  exact undecidable_free_ring_homog_of_two_le_card.{w} K A hcard hhom

/-- Decidability of abstract freeness in `K⟨A⟩` for any effective field `K` and any fixed
    finite alphabet `A` with `|A| = 1` (`K`-algebra isomorphism, arbitrary basis universe `w`). -/
theorem decidable_free_of_card_eq_one.{w}
    (K : Type) [Field K] [DecidableEq K] [Primcodable K] [EffectiveField K]
    (A : Type) [Fintype A] [DecidableEq A] [Primcodable A] (hcard : Fintype.card A = 1) :
    ComputablePred (fun Y : RawPolyList A K =>
      IsFreeAlgSubalgebra.{0, 0, w} (adjoinRawPolyList Y)) := by
  let e : A ≃ Fin 1 := Fintype.equivFinOfCardEq hcard
  have he_comp : Computable e := computable_of_fintype e
  let transport : RawPolyList A K → RawPolyList (Fin 1) K := fun Y => Y.map (RawPoly.mapAlph e)
  have htrans_comp : Computable transport :=
    (computable_list_map (fun q : RawPolyList A K × RawPoly A K => q.2.mapAlph e)
      Computable.id ((computable_mapAlph he_comp).comp Computable.snd)).of_eq fun _ => rfl
  have hmany : (fun Y : RawPolyList A K =>
      IsFreeAlgSubalgebra.{0, 0, w} (adjoinRawPolyList Y)) ≤₀
      (fun Y : RawPolyList (Fin 1) K => IsFreeFinAlgSubalgebra (adjoinRawPolyList Y)) := by
    refine ⟨transport, htrans_comp, fun Y => ?_⟩
    have hfin : (evalRawPoly (K := K) '' { p | p ∈ Y }).Finite := (Y.finite_toSet).image _
    change IsFreeAlgSubalgebra.{0, 0, w} (Algebra.adjoin K (evalRawPoly '' { p | p ∈ Y })) ↔
      IsFreeFinAlgSubalgebra (adjoinRawPolyList (transport Y))
    rw [isFreeAlgSubalgebra_iff_exists_fin_basis.{0, 0, w} _ hfin]
    change IsFreeFinAlgSubalgebra (adjoinRawPolyList Y) ↔
      IsFreeFinAlgSubalgebra (adjoinRawPolyList (Y.map (RawPoly.mapAlph e)))
    rw [adjoinRawPolyList_mapAlph]
    have hneA : Nonempty A := Fintype.card_pos_iff.mp (by omega)
    have hinj := freeAlgebra_lift_ι_injective (K := K) e.injective hneA
    let iso := subalgebraMapEquivOfInj (FreeAlgebra.lift K (fun a => FreeAlgebra.ι K (e a)))
      hinj (adjoinRawPolyList Y)
    exact ⟨IsFreeFinAlgSubalgebra.of_algEquiv iso, IsFreeFinAlgSubalgebra.of_algEquiv iso.symm⟩
  exact ComputablePred.computable_of_manyOneReducible hmany (decidable_free_one_letter K)

/-- Decidability of abstract freeness in `K⟨A⟩` for any effective field `K` and any fixed
    finite alphabet `A` with `|A| = 1` (literal unital ring isomorphism, arbitrary universe `w`). -/
theorem decidable_free_ring_of_card_eq_one.{w}
    (K : Type) [Field K] [DecidableEq K] [Primcodable K] [EffectiveField K]
    (A : Type) [Fintype A] [DecidableEq A] [Primcodable A] (hcard : Fintype.card A = 1) :
    ComputablePred (fun Y : RawPolyList A K =>
      IsFreeRingSubalgebra.{0, 0, w} (adjoinRawPolyList Y)) := by
  refine (decidable_free_of_card_eq_one.{w} K A hcard).of_eq fun Y => ?_
  exact (isFreeRingSubalgebra_iff_isFreeAlgSubalgebra.{0, 0, w} (adjoinRawPolyList Y)).symm

/-- Illustrative example (accompanying report, Section 2): `{x, x²}` generates the full free algebra
    `K[x]` on one generator. -/
theorem example_x_xSq_free (K : Type*) [Field K] :
    let x : FreeAlgebra K (Fin 1) := FreeAlgebra.ι K 0
    Algebra.adjoin K ({x, x * x} : Set (FreeAlgebra K (Fin 1))) = ⊤ ∧
    IsFreeFinAlgSubalgebra (Algebra.adjoin K ({x, x * x} : Set (FreeAlgebra K (Fin 1)))) := by
  intro x
  have htop : Algebra.adjoin K ({x, x * x} : Set (FreeAlgebra K (Fin 1))) = ⊤ := by
    rw [eq_top_iff]
    intro f _
    have hmem_ι : ∀ i : Fin 1, FreeAlgebra.ι K i ∈
        Algebra.adjoin K ({x, x * x} : Set (FreeAlgebra K (Fin 1))) := fun i => by
      have hi : i = 0 := Fin.eq_zero i
      subst hi
      exact Algebra.subset_adjoin (Set.mem_insert x _)
    have hle : (AlgHom.id K (FreeAlgebra K (Fin 1))).range ≤
        Algebra.adjoin K ({x, x * x} : Set (FreeAlgebra K (Fin 1))) := by
      have hid : AlgHom.id K (FreeAlgebra K (Fin 1)) = FreeAlgebra.lift K (FreeAlgebra.ι K) := by
        apply FreeAlgebra.hom_ext; funext i; simp
      rw [hid, ← Algebra.adjoin_range_eq_range_freeAlgebra_lift, Algebra.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      exact hmem_ι i
    exact hle ⟨f, rfl⟩
  refine ⟨htop, 1, ⟨(Subalgebra.equivOfEq _ ⊤ htop).trans Subalgebra.topEquiv⟩⟩

end FocusedManuscriptExtensions

end DecidingAbstractFreeness
