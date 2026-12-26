module

public import DecidingAbstractFreenessFull.CyclePresentation
public import DecidingAbstractFreenessFull.PostCorrespondence
public import Mathlib.Tactic

@[expose] public section

set_option autoImplicit false

/-!
# Appendix A PCP Verifier, Finite-Tape Machine Compiler, and Undecidability Theorems

This file provides:
1. A reusable compiler `FiniteTapeMachine.toWRS` from deterministic local finite-tape machines
   to quadratic `WeightedRewriteSystem`s, with proofs of `outdegLeOne`, 1-cell acyclicity from
   absence of pure-`.stay` 1-cell cycles, and exact simple/core cycle correspondence.
2. The 12-state Appendix A PCP verifier (`pcpMachine`, `pcpWRS`) and `pcpVerifier_cycle_iff_pcp`,
   plus arbitrarily long core cycles on positive PCP instances.
3. Computable encodings `pcpToQuadBinom` and `pcpToSignedTwoLetter` whose generated subalgebras
   are isomorphic to `(pcpWRS K P).subalgebra` over every field `K`.
4. All PCP-based undecidability and non-finite-presentability theorems from the manuscript:
   `undecidable_free_two_letter_signedWordPairs`, `undecidable_free_varAlph_quadBinom`,
   `undecidable_free_two_letter`, `undecidable_free_ring_two_letter`,
   `no_computable_relation_degree_bound_binary`, `no_computable_relation_degree_bound_quad`,
   and `pcp_nonfree_not_fp`.
-/

namespace DecidingAbstractFreenessFull

open scoped Classical Matrix

/-! ### 1. Reusable Finite-Tape Machine → Quadratic `WeightedRewriteSystem` Compiler -/

section FiniteTapeMachineCompiler

/-- A deterministic local finite-tape machine with `r × r` invertible rule weights over `K`. -/
structure FiniteTapeMachine (Alph Q : Type) [Fintype Alph] [Fintype Q] [DecidableEq Alph] [DecidableEq Q]
    (K : Type*) [Field K] (r : ℕ) where
  step : Q → Alph → Option (Q × Alph × TMDir)
  weight : Q → Alph → Matrix (Fin r) (Fin r) K
  weight_inv : ∀ q a, IsUnit (weight q a).det

/-- Rule indices of `M.toWRS`: ordinary transitions `inl ⟨(q, β), _⟩` and pending left-move
    completions `inr (q', α)`. -/
abbrev FTMRuleIdx {Alph Q : Type} [Fintype Alph] [Fintype Q] [DecidableEq Alph] [DecidableEq Q]
    {K : Type*} [Field K] {r : ℕ} (M : FiniteTapeMachine Alph Q K r) : Type :=
  { p : Q × Alph // (M.step p.1 p.2).isSome } ⊕ (Q × Alph)

/-- Compile a `FiniteTapeMachine` into a quadratic `WeightedRewriteSystem` with control states
    `Q ⊕ Q` (`inl q` reading right, `inr q'` pending reading left). -/
def FiniteTapeMachine.toWRS {Alph Q : Type} [Fintype Alph] [Fintype Q] [DecidableEq Alph] [DecidableEq Q]
    {K : Type*} [Field K] {r : ℕ} (M : FiniteTapeMachine Alph Q K r) :
    WeightedRewriteSystem K Alph (Q ⊕ Q) (FTMRuleIdx M) r where
  lhs
    | Sum.inl ⟨(q, β), _⟩ => ⟨false, β, Sum.inl q⟩
    | Sum.inr (q', α) => ⟨true, α, Sum.inr q'⟩
  rhs
    | Sum.inl ⟨(q, β), h⟩ =>
      let res := (M.step q β).get h
      match res.2.2 with
      | .right => ⟨true, res.2.1, Sum.inl res.1⟩
      | .stay => ⟨false, res.2.1, Sum.inl res.1⟩
      | .left => ⟨false, res.2.1, Sum.inr res.1⟩
    | Sum.inr (q', α) => ⟨false, α, Sum.inl q'⟩
  weight
    | Sum.inl ⟨(q, β), _⟩ => M.weight q β
    | Sum.inr _ => 1
  weight_invertible
    | Sum.inl ⟨(q, β), _⟩ => M.weight_inv q β
    | Sum.inr _ => by simp

/-- A configuration of a `FiniteTapeMachine`, with marker immediately before `right.head?`. -/
structure FTMCfg (Alph Q : Type) where
  left : List Alph
  state : Q
  right : List Alph
  deriving DecidableEq

def FTMCfg.tape {Alph Q : Type} (c : FTMCfg Alph Q) : List Alph :=
  c.left ++ c.right

/-- Single deterministic step of a `FiniteTapeMachine` on finite-tape configurations. -/
def FiniteTapeMachine.stepCfg {Alph Q : Type} [Fintype Alph] [Fintype Q] [DecidableEq Alph] [DecidableEq Q]
    {K : Type*} [Field K] {r : ℕ} (M : FiniteTapeMachine Alph Q K r) (c : FTMCfg Alph Q) :
    Option (FTMCfg Alph Q) :=
  match c.right with
  | [] => none
  | β :: v =>
    match M.step c.state β with
    | none => none
    | some (q', β', .right) => some ⟨c.left ++ [β'], q', v⟩
    | some (q', β', .stay) => some ⟨c.left, q', β' :: v⟩
    | some (q', β', .left) =>
      if h : c.left = [] then none
      else some ⟨c.left.dropLast, q', c.left.getLast h :: β' :: v⟩

def FiniteTapeMachine.cfgWeight {Alph Q : Type} [Fintype Alph] [Fintype Q] [DecidableEq Alph] [DecidableEq Q]
    {K : Type*} [Field K] {r : ℕ} (M : FiniteTapeMachine Alph Q K r) (c : FTMCfg Alph Q) :
    Matrix (Fin r) (Fin r) K :=
  match c.right with
  | [] => 1
  | β :: _ => M.weight c.state β

def FiniteTapeMachine.IsCycle {Alph Q : Type} [Fintype Alph] [Fintype Q] [DecidableEq Alph] [DecidableEq Q]
    {K : Type*} [Field K] {r : ℕ} (M : FiniteTapeMachine Alph Q K r) (cs : List (FTMCfg Alph Q)) : Prop :=
  ∃ h : cs ≠ [],
    (cs.zip (cs.tail ++ [cs.head h])).Forall (fun p => M.stepCfg p.1 = some p.2)

def FiniteTapeMachine.IsSimpleCycle {Alph Q : Type} [Fintype Alph] [Fintype Q] [DecidableEq Alph] [DecidableEq Q]
    {K : Type*} [Field K] {r : ℕ} (M : FiniteTapeMachine Alph Q K r) (cs : List (FTMCfg Alph Q)) : Prop :=
  M.IsCycle cs ∧ cs.Nodup

def FiniteTapeMachine.IsCoreCycle {Alph Q : Type} [Fintype Alph] [Fintype Q] [DecidableEq Alph] [DecidableEq Q]
    {K : Type*} [Field K] {r : ℕ} (M : FiniteTapeMachine Alph Q K r) (cs : List (FTMCfg Alph Q)) : Prop :=
  M.IsSimpleCycle cs ∧ (∃ c ∈ cs, c.left = []) ∧ (∃ c ∈ cs, c.right.length = 1)

def FiniteTapeMachine.cycleProduct {Alph Q : Type} [Fintype Alph] [Fintype Q] [DecidableEq Alph] [DecidableEq Q]
    {K : Type*} [Field K] {r : ℕ} (M : FiniteTapeMachine Alph Q K r) (cs : List (FTMCfg Alph Q)) :
    Matrix (Fin r) (Fin r) K :=
  cs.foldl (fun acc c => M.cfgWeight c * acc) 1

lemma FiniteTapeMachine.toWRS_outdegLeOne {Alph Q : Type} [Fintype Alph] [Fintype Q]
    [DecidableEq Alph] [DecidableEq Q] {K : Type*} [Field K] {r : ℕ}
    (M : FiniteTapeMachine Alph Q K r) : M.toWRS.outdegLeOne := by
  rintro ⟨u₁, ρ₁, v₁⟩ ⟨u₂, ρ₂, v₂⟩ h
  rcases ρ₁ with ⟨⟨q₁, β₁⟩, h₁⟩ | ⟨q₁, α₁⟩ <;> rcases ρ₂ with ⟨⟨q₂, β₂⟩, h₂⟩ | ⟨q₂, α₂⟩
  · simp only [FiniteTapeMachine.toWRS, WeightedRewriteSystem.source, Bool.false_eq_true,
      ↓reduceIte, OneMarkerCfg.mk.injEq, Sum.inl.injEq, List.cons.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    rfl
  · simp [FiniteTapeMachine.toWRS, WeightedRewriteSystem.source] at h
  · simp [FiniteTapeMachine.toWRS, WeightedRewriteSystem.source] at h
  · simp only [FiniteTapeMachine.toWRS, WeightedRewriteSystem.source, ↓reduceIte,
      OneMarkerCfg.mk.injEq, Sum.inr.injEq] at h
    rcases h with ⟨hu, rfl, rfl⟩
    have hu' : u₁ = u₂ ∧ α₁ = α₂ := by
      have hrev := congrArg List.reverse hu
      simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.singleton_append, List.cons.injEq] at hrev
      exact ⟨List.reverse_injective hrev.2, hrev.1⟩
    rcases hu' with ⟨rfl, rfl⟩
    rfl

lemma FiniteTapeMachine.toWRS_oneCellAcyclic_of_no_stay_cycle {Alph Q : Type} [Fintype Alph] [Fintype Q]
    [DecidableEq Alph] [DecidableEq Q] {K : Type*} [Field K] {r : ℕ}
    (M : FiniteTapeMachine Alph Q K r)
    (hno : ¬ ∃ (cs : List (Q × Alph)) (h : cs ≠ []),
      (cs.zip (cs.tail ++ [cs.head h])).Forall (fun p =>
        ∃ q' β', M.step p.1.1 p.1.2 = some (q', β', .stay) ∧ p.2 = (q', β'))) :
    M.toWRS.OneCellAcyclic := by
  rintro ⟨edges, hne, hchain⟩
  have hnext_inl : ∀ ρ₁ ρ₂ : FTMRuleIdx M,
      M.toWRS.target ([], ρ₁, []) = M.toWRS.source ([], ρ₂, []) →
      ∃ q₂ β₂ h₂, ρ₂ = Sum.inl ⟨(q₂, β₂), h₂⟩ := by
    intro ρ₁ ρ₂ h
    rcases ρ₂ with ⟨⟨q₂, β₂⟩, h₂⟩ | ⟨q₂, α₂⟩
    · exact ⟨q₂, β₂, h₂, rfl⟩
    · exfalso
      rcases ρ₁ with ⟨⟨q₁, β₁⟩, h₁⟩ | ⟨q₁, α₁⟩
      · cases hs : M.step q₁ β₁ with
        | none => exact absurd (Option.isSome_iff_exists.mp h₁) (by simp [hs])
        | some val =>
          rcases val with ⟨q', β', dir⟩
          cases dir <;> simp [FiniteTapeMachine.toWRS, WeightedRewriteSystem.target,
            WeightedRewriteSystem.source, hs] at h
      · simp [FiniteTapeMachine.toWRS, WeightedRewriteSystem.target,
          WeightedRewriteSystem.source] at h
  have hstay_of_inl : ∀ q₁ β₁ h₁ q₂ β₂ h₂,
      M.toWRS.target ([], Sum.inl ⟨(q₁, β₁), h₁⟩, []) =
        M.toWRS.source ([], Sum.inl ⟨(q₂, β₂), h₂⟩, []) →
      M.step q₁ β₁ = some (q₂, β₂, .stay) := by
    intro q₁ β₁ h₁ q₂ β₂ h₂ h
    cases hs : M.step q₁ β₁ with
    | none => exact absurd (Option.isSome_iff_exists.mp h₁) (by simp [hs])
    | some val =>
      rcases val with ⟨q', β', dir⟩
      cases dir with
      | left =>
        simp [FiniteTapeMachine.toWRS, WeightedRewriteSystem.target,
          WeightedRewriteSystem.source, hs] at h
      | right =>
        simp [FiniteTapeMachine.toWRS, WeightedRewriteSystem.target,
          WeightedRewriteSystem.source, hs] at h
      | stay =>
        simp only [FiniteTapeMachine.toWRS, WeightedRewriteSystem.target,
          WeightedRewriteSystem.source, hs, Option.get_some, Bool.false_eq_true, ↓reduceIte,
          OneMarkerCfg.mk.injEq, Sum.inl.injEq, List.cons.injEq, and_true, true_and] at h
        rcases h with ⟨rfl, rfl⟩
        rfl
  have hmem := List.forall_iff_forall_mem.mp hchain
  have hpos := List.length_pos_of_ne_nil hne
  have hstep_idx : ∀ i (hi : i < edges.length),
      M.toWRS.target ([], edges[i]'hi, []) =
        M.toWRS.source ([], edges[(i + 1) % edges.length]'(Nat.mod_lt _ hpos), []) := by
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
      have hge_e : edges.tail.length ≤ i := by rw [List.length_tail]; omega
      rw [List.getElem_append_right hge_e] at hz
      have hidx : i - edges.tail.length = 0 := by rw [List.length_tail]; omega
      simp only [hidx, List.getElem_singleton, List.head_eq_getElem] at hz
      have hm : (i + 1) % edges.length = 0 := by
        rw [heq, Nat.sub_add_cancel hpos, Nat.mod_self]
      simpa [hm] using hz
  have hall_inl : ∀ ρ ∈ edges, ∃ p h, ρ = Sum.inl ⟨p, h⟩ := by
    intro ρ hρ
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hρ
    let i := (j + edges.length - 1) % edges.length
    have hi : i < edges.length := Nat.mod_lt _ hpos
    have hsucc : (i + 1) % edges.length = j := by
      dsimp only [i]
      have : ((j + edges.length - 1) % edges.length + 1) % edges.length =
          (j + edges.length) % edges.length := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        congr 1
        omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
    have hlnk := hstep_idx i hi
    simp only [hsucc] at hlnk
    obtain ⟨q₂, β₂, h₂, heq₂⟩ := hnext_inl _ _ hlnk
    exact ⟨(q₂, β₂), h₂, heq₂⟩
  let f : FTMRuleIdx M → Option (Q × Alph) := fun ρ =>
    match ρ with
    | Sum.inl ⟨p, _⟩ => some p
    | Sum.inr _ => none
  let cs : List (Q × Alph) := edges.filterMap f
  have hcs_aux : ∀ l : List (FTMRuleIdx M),
      (∀ ρ ∈ l, ∃ p h, ρ = Sum.inl ⟨p, h⟩) →
      (l.filterMap f).length = l.length ∧
      ∀ i (hi : i < l.length) (hi' : i < (l.filterMap f).length),
        ∃ h, l[i]'hi = Sum.inl ⟨(l.filterMap f)[i]'hi', h⟩ := by
    intro l hl
    induction l with
    | nil => exact ⟨rfl, fun i hi _ => (Nat.not_lt_zero _ hi).elim⟩
    | cons ρ rs ih =>
      obtain ⟨p, hp, rfl⟩ := hl ρ List.mem_cons_self
      obtain ⟨hlen, hget⟩ := ih (fun r hr => hl r (List.mem_cons_of_mem _ hr))
      constructor
      · simp [f, hlen]
      · intro i hi hi'
        rcases i with _ | i
        · exact ⟨hp, by simp [f]⟩
        · have hi1 : i < rs.length := by simpa using hi
          have hi2 : i < (rs.filterMap f).length := by simpa [f] using hi'
          obtain ⟨h', hg'⟩ := hget i hi1 hi2
          exact ⟨h', by simpa [f] using hg'⟩
  obtain ⟨hcs_len_raw, hcs_get_raw⟩ := hcs_aux edges hall_inl
  have hcs_len : cs.length = edges.length := hcs_len_raw
  have hcs_get : ∀ i (hi : i < edges.length),
      ∃ (h : (M.step (cs[i]'(by omega)).1 (cs[i]'(by omega)).2).isSome = true),
        edges[i]'hi = Sum.inl ⟨cs[i]'(by omega), h⟩ :=
    fun i hi => hcs_get_raw i hi (by change i < cs.length; omega)
  have hcs_ne : cs ≠ [] := by
    intro h0
    have := congrArg List.length h0
    rw [hcs_len, List.length_nil] at this
    exact hne (List.length_eq_zero_iff.mp this)
  apply hno
  refine ⟨cs, hcs_ne, List.forall_iff_forall_mem.mpr ?_⟩
  intro p hp
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
  have hi' : i < cs.length := by
    simp [List.length_tail] at hi; omega
  have hi_e : i < edges.length := by omega
  obtain ⟨h₁, he₁⟩ := hcs_get i hi_e
  have hlnk := hstep_idx i hi_e
  obtain ⟨h₂, he₂⟩ := hcs_get ((i + 1) % edges.length) (Nat.mod_lt _ hpos)
  rw [he₁, he₂] at hlnk
  have hst := hstay_of_inl cs[i].1 cs[i].2 h₁ _ _ h₂ hlnk
  rw [List.getElem_zip]
  by_cases hlt1 : i + 1 < cs.length
  · have ht_cs : i < cs.tail.length := by rw [List.length_tail]; omega
    rw [List.getElem_append_left ht_cs, List.getElem_tail]
    have hm : (i + 1) % edges.length = i + 1 := Nat.mod_eq_of_lt (hcs_len ▸ hlt1)
    simp only [hm] at hst
    exact ⟨cs[i + 1].1, cs[i + 1].2, hst, rfl⟩
  · have heq : i = cs.length - 1 := by omega
    have hge_c : cs.tail.length ≤ i := by rw [List.length_tail]; omega
    rw [List.getElem_append_right hge_c]
    have hidx : i - cs.tail.length = 0 := by rw [List.length_tail]; omega
    simp only [hidx, List.getElem_singleton, List.head_eq_getElem]
    have hm : (i + 1) % edges.length = 0 := by
      rw [heq, ← hcs_len, Nat.sub_add_cancel (by omega), Nat.mod_self]
    simp only [hm] at hst
    exact ⟨cs[0].1, cs[0].2, hst, rfl⟩

/-- Expand a machine configuration `c` into 1 or 2 rewrite edges of `M.toWRS`. -/
def FiniteTapeMachine.expandCfg {Alph Q : Type} [Fintype Alph] [Fintype Q] [DecidableEq Alph] [DecidableEq Q]
    {K : Type*} [Field K] {r : ℕ} (M : FiniteTapeMachine Alph Q K r) (c : FTMCfg Alph Q) :
    List (List Alph × FTMRuleIdx M × List Alph) :=
  match c.right with
  | [] => []
  | β :: v =>
    match h : M.step c.state β with
    | none => []
    | some (q', _, dir) =>
      let hsome : (M.step c.state β).isSome = true := by simp [h]
      let e₁ : List Alph × FTMRuleIdx M × List Alph := (c.left, Sum.inl ⟨(c.state, β), hsome⟩, v)
      match dir with
      | .right => [e₁]
      | .stay => [e₁]
      | .left =>
        if hne : c.left = [] then []
        else
          let α := c.left.getLast hne
          let u := c.left.dropLast
          [e₁, (u, Sum.inr (q', α), (M.step c.state β).get hsome |>.2.1 :: v)]

def FiniteTapeMachine.expandCycle {Alph Q : Type} [Fintype Alph] [Fintype Q]
    [DecidableEq Alph] [DecidableEq Q] {K : Type*} [Field K] {r : ℕ}
    (M : FiniteTapeMachine Alph Q K r) (cs : List (FTMCfg Alph Q)) :
    List (List Alph × FTMRuleIdx M × List Alph) :=
  cs.flatMap M.expandCfg

def FiniteTapeMachine.contractCycle {Alph Q : Type} [Fintype Alph] [Fintype Q]
    [DecidableEq Alph] [DecidableEq Q] {K : Type*} [Field K] {r : ℕ}
    (M : FiniteTapeMachine Alph Q K r) (edges : List (List Alph × FTMRuleIdx M × List Alph)) :
    List (FTMCfg Alph Q) :=
  edges.filterMap fun e =>
    match e.2.1 with
    | Sum.inl ⟨(q, β), _⟩ => some ⟨e.1, q, β :: e.2.2⟩
    | Sum.inr _ => none

private lemma expandCfg_right {Alph Q : Type} [Fintype Alph] [Fintype Q] [DecidableEq Alph] [DecidableEq Q]
    {K : Type*} [Field K] {r : ℕ} (M : FiniteTapeMachine Alph Q K r)
    (u : List Alph) (q : Q) (β : Alph) (v : List Alph) {q' : Q} {β' : Alph}
    (hs : M.step q β = some (q', β', .right)) (hsome : (M.step q β).isSome = true) :
    M.expandCfg ⟨u, q, β :: v⟩ = [(u, Sum.inl ⟨(q, β), hsome⟩, v)] := by
  dsimp only [FiniteTapeMachine.expandCfg]
  split
  · simp_all
  · rename_i q₁ β₁ dir h1
    rw [hs] at h1
    cases h1
    rfl

private lemma expandCfg_stay {Alph Q : Type} [Fintype Alph] [Fintype Q] [DecidableEq Alph] [DecidableEq Q]
    {K : Type*} [Field K] {r : ℕ} (M : FiniteTapeMachine Alph Q K r)
    (u : List Alph) (q : Q) (β : Alph) (v : List Alph) {q' : Q} {β' : Alph}
    (hs : M.step q β = some (q', β', .stay)) (hsome : (M.step q β).isSome = true) :
    M.expandCfg ⟨u, q, β :: v⟩ = [(u, Sum.inl ⟨(q, β), hsome⟩, v)] := by
  dsimp only [FiniteTapeMachine.expandCfg]
  split
  · simp_all
  · rename_i q₁ β₁ dir h1
    rw [hs] at h1
    cases h1
    rfl

private lemma expandCfg_left_ne {Alph Q : Type} [Fintype Alph] [Fintype Q] [DecidableEq Alph] [DecidableEq Q]
    {K : Type*} [Field K] {r : ℕ} (M : FiniteTapeMachine Alph Q K r)
    (u : List Alph) (q : Q) (β : Alph) (v : List Alph) {q' : Q} {β' : Alph}
    (hs : M.step q β = some (q', β', .left)) (hsome : (M.step q β).isSome = true) (hu : u ≠ []) :
    M.expandCfg ⟨u, q, β :: v⟩ =
      [(u, Sum.inl ⟨(q, β), hsome⟩, v), (u.dropLast, Sum.inr (q', u.getLast hu), β' :: v)] := by
  dsimp only [FiniteTapeMachine.expandCfg]
  split
  · simp_all
  · rename_i q₁ β₁ dir h1
    rw [hs] at h1
    cases h1
    simp [hu, hs]

private lemma expandCfg_spec {Alph Q : Type} [Fintype Alph] [Fintype Q] [DecidableEq Alph] [DecidableEq Q]
    {K : Type*} [Field K] {r : ℕ} (M : FiniteTapeMachine Alph Q K r)
    {c c' : FTMCfg Alph Q} (h : M.stepCfg c = some c') :
    (∃ e, M.expandCfg c = [e] ∧
      M.toWRS.source e = ⟨c.left, Sum.inl c.state, c.right⟩ ∧
      M.toWRS.target e = ⟨c'.left, Sum.inl c'.state, c'.right⟩ ∧
      (e.1 = [] ↔ c.left = []) ∧
      (e.2.2 = [] ↔ c.right.length = 1) ∧
      M.toWRS.weight e.2.1 = M.cfgWeight c) ∨
    (∃ e₁ e₂, M.expandCfg c = [e₁, e₂] ∧
      M.toWRS.source e₁ = ⟨c.left, Sum.inl c.state, c.right⟩ ∧
      M.toWRS.target e₁ = M.toWRS.source e₂ ∧
      M.toWRS.target e₂ = ⟨c'.left, Sum.inl c'.state, c'.right⟩ ∧
      (e₁.1 = [] ↔ c.left = []) ∧
      e₂.1.length < e₁.1.length ∧
      (e₁.2.2 = [] ↔ c.right.length = 1) ∧
      e₂.2.2 ≠ [] ∧
      M.toWRS.weight e₂.2.1 * M.toWRS.weight e₁.2.1 = M.cfgWeight c) := by
  rcases c with ⟨u, q, r_list⟩
  rcases r_list with _ | ⟨β, v⟩
  · simp [FiniteTapeMachine.stepCfg] at h
  · dsimp only [FiniteTapeMachine.stepCfg] at h
    cases hs : M.step q β with
    | none => rw [hs] at h; cases h
    | some val =>
      rcases val with ⟨q', β', dir⟩
      rw [hs] at h
      cases dir with
      | right =>
        simp only [Option.some.injEq] at h
        subst c'
        left
        have hsome : (M.step q β).isSome = true := by simp [hs]
        refine ⟨(u, Sum.inl ⟨(q, β), hsome⟩, v), ?_, ?_, ?_, ?_, ?_, ?_⟩
        · exact expandCfg_right M u q β v hs hsome
        · simp [FiniteTapeMachine.toWRS, WeightedRewriteSystem.source]
        · simp [FiniteTapeMachine.toWRS, WeightedRewriteSystem.target, hs]
        · simp
        · simp
        · simp [FiniteTapeMachine.toWRS, FiniteTapeMachine.cfgWeight]
      | stay =>
        simp only [Option.some.injEq] at h
        subst c'
        left
        have hsome : (M.step q β).isSome = true := by simp [hs]
        refine ⟨(u, Sum.inl ⟨(q, β), hsome⟩, v), ?_, ?_, ?_, ?_, ?_, ?_⟩
        · exact expandCfg_stay M u q β v hs hsome
        · simp [FiniteTapeMachine.toWRS, WeightedRewriteSystem.source]
        · simp [FiniteTapeMachine.toWRS, WeightedRewriteSystem.target, hs]
        · simp
        · simp
        · simp [FiniteTapeMachine.toWRS, FiniteTapeMachine.cfgWeight]
      | left =>
        by_cases hu : u = []
        · simp [hu] at h
        · simp only [hu, ↓reduceDIte, Option.some.injEq] at h
          subst c'
          right
          have hsome : (M.step q β).isSome = true := by simp [hs]
          let e₁ : List Alph × FTMRuleIdx M × List Alph := (u, Sum.inl ⟨(q, β), hsome⟩, v)
          let e₂ : List Alph × FTMRuleIdx M × List Alph :=
            (u.dropLast, Sum.inr (q', u.getLast hu), β' :: v)
          refine ⟨e₁, e₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · exact expandCfg_left_ne M u q β v hs hsome hu
          · simp [FiniteTapeMachine.toWRS, WeightedRewriteSystem.source, e₁]
          · simp only [FiniteTapeMachine.toWRS, WeightedRewriteSystem.target,
              WeightedRewriteSystem.source, e₁, e₂, hs, Option.get_some, Bool.false_eq_true,
              ↓reduceIte, OneMarkerCfg.mk.injEq, and_true]
            exact (List.dropLast_append_getLast hu).symm
          · simp [FiniteTapeMachine.toWRS, WeightedRewriteSystem.target, e₂]
          · simp [e₁]
          · simp [e₁, e₂, List.length_dropLast]
            exact List.length_pos_of_ne_nil hu
          · simp [e₁]
          · simp [e₂]
          · simp [FiniteTapeMachine.toWRS, FiniteTapeMachine.cfgWeight, e₁, e₂]

private lemma contractCycle_expandCfg {Alph Q : Type} [Fintype Alph] [Fintype Q]
    [DecidableEq Alph] [DecidableEq Q] {K : Type*} [Field K] {r : ℕ}
    (M : FiniteTapeMachine Alph Q K r) {c c' : FTMCfg Alph Q} (h : M.stepCfg c = some c') :
    M.contractCycle (M.expandCfg c) = [c] := by
  rcases c with ⟨u, q, _ | ⟨β, v⟩⟩
  · simp [FiniteTapeMachine.stepCfg] at h
  · dsimp only [FiniteTapeMachine.stepCfg] at h
    cases hs : M.step q β with
    | none => rw [hs] at h; cases h
    | some val =>
      rcases val with ⟨q', β', dir⟩
      rw [hs] at h
      have hsome : (M.step q β).isSome = true := by simp [hs]
      cases dir with
      | right =>
        rw [expandCfg_right M u q β v hs hsome]
        simp [FiniteTapeMachine.contractCycle]
      | stay =>
        rw [expandCfg_stay M u q β v hs hsome]
        simp [FiniteTapeMachine.contractCycle]
      | left =>
        by_cases hu : u = []
        · simp [hu] at h
        · rw [expandCfg_left_ne M u q β v hs hsome hu]
          simp [FiniteTapeMachine.contractCycle]

lemma FiniteTapeMachine.contractCycle_expandCycle {Alph Q : Type} [Fintype Alph] [Fintype Q]
    [DecidableEq Alph] [DecidableEq Q] {K : Type*} [Field K] {r : ℕ}
    (M : FiniteTapeMachine Alph Q K r) {cs : List (FTMCfg Alph Q)} (hcs : M.IsCycle cs) :
    M.contractCycle (M.expandCycle cs) = cs := by
  have hall : ∀ c ∈ cs, ∃ c', M.stepCfg c = some c' := by
    intro c hc
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
    rcases hcs with ⟨hne, hfor⟩
    have hmem := List.forall_iff_forall_mem.mp hfor
    have hi_zip : i < (cs.zip (cs.tail ++ [cs.head hne])).length := by
      simp [List.length_tail]; omega
    have hp := hmem _ (List.getElem_mem hi_zip)
    rw [List.getElem_zip] at hp
    exact ⟨_, hp⟩
  have haux : ∀ l : List (FTMCfg Alph Q), (∀ c ∈ l, ∃ c', M.stepCfg c = some c') →
      M.contractCycle (M.expandCycle l) = l := by
    intro l hl
    induction l with
    | nil => simp [FiniteTapeMachine.expandCycle, FiniteTapeMachine.contractCycle]
    | cons c cs' ih =>
      obtain ⟨c', hc'⟩ := hl c List.mem_cons_self
      simp only [FiniteTapeMachine.expandCycle, List.flatMap_cons, FiniteTapeMachine.contractCycle,
        List.filterMap_append]
      change M.contractCycle (M.expandCfg c) ++ M.contractCycle (M.expandCycle cs') = c :: cs'
      rw [contractCycle_expandCfg M hc',
        ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))]
      rfl
  exact haux cs hall

lemma FiniteTapeMachine.expandCycle_isCycle {Alph Q : Type} [Fintype Alph] [Fintype Q]
    [DecidableEq Alph] [DecidableEq Q] {K : Type*} [Field K] {r : ℕ}
    (M : FiniteTapeMachine Alph Q K r) {cs : List (FTMCfg Alph Q)} (hcs : M.IsCycle cs) :
    M.toWRS.IsCycle (M.expandCycle cs) := by
  rcases hcs with ⟨hne, hfor⟩
  have hmem := List.forall_iff_forall_mem.mp hfor
  have hpos : 0 < cs.length := List.length_pos_of_ne_nil hne
  have hstep_at : ∀ i (hi : i < cs.length),
      M.stepCfg (cs[i]'hi) =
        some (cs[(i + 1) % cs.length]'(Nat.mod_lt _ hpos)) := by
    intro i hi
    have hi_zip : i < (cs.zip (cs.tail ++ [cs.head hne])).length := by
      simp [List.length_tail]; omega
    have hz := hmem _ (List.getElem_mem hi_zip)
    rw [List.getElem_zip] at hz
    by_cases hlt1 : i + 1 < cs.length
    · have ht_tail : i < cs.tail.length := by simp [List.length_tail]; omega
      have hmod : (i + 1) % cs.length = i + 1 := Nat.mod_eq_of_lt hlt1
      rw [List.getElem_append_left ht_tail, List.getElem_tail] at hz
      simpa [hmod] using hz
    · have heq : i = cs.length - 1 := by omega
      have hge : cs.tail.length ≤ i := by simp [List.length_tail, heq]
      have hidx : i - cs.tail.length = 0 := by simp [List.length_tail, heq]
      have hmod : (i + 1) % cs.length = 0 := by
        rw [heq, Nat.sub_add_cancel hpos, Nat.mod_self]
      rw [List.getElem_append_right hge] at hz
      simpa [hidx, List.head_eq_getElem, hmod] using hz
  -- Every block `M.expandCfg cs[i]` is nonempty and links internally and to the next block.
  have hblock : ∀ i (hi : i < cs.length),
      ∃ (b : List (List Alph × FTMRuleIdx M × List Alph)) (hb : b ≠ []),
        M.expandCfg (cs[i]'hi) = b ∧
        M.toWRS.source (b.head hb) = ⟨(cs[i]'hi).left, Sum.inl (cs[i]'hi).state, (cs[i]'hi).right⟩ ∧
        M.toWRS.target (b.getLast hb) =
          ⟨(cs[(i + 1) % cs.length]'(Nat.mod_lt _ hpos)).left,
           Sum.inl (cs[(i + 1) % cs.length]'(Nat.mod_lt _ hpos)).state,
           (cs[(i + 1) % cs.length]'(Nat.mod_lt _ hpos)).right⟩ ∧
        (∀ t (ht : t + 1 < b.length), M.toWRS.target b[t] = M.toWRS.source b[t + 1]) := by
    intro i hi
    rcases expandCfg_spec M (hstep_at i hi) with
      ⟨e, he, hsrc, htgt, _⟩ | ⟨e₁, e₂, he, hsrc, hmid, htgt, _⟩
    · refine ⟨[e], List.cons_ne_nil _ _, he, by simpa using hsrc, by simpa using htgt, ?_⟩
      intro t ht; simp at ht
    · refine ⟨[e₁, e₂], List.cons_ne_nil _ _, he, by simpa using hsrc, by simpa using htgt, ?_⟩
      intro t ht
      rcases t with _ | t
      · simpa using hmid
      · simp at ht
  -- Build a general chain lemma for flatMap of blocks
  let edges := M.expandCycle cs
  have hedges_ne : edges ≠ [] := by
    intro h0
    rcases cs with _ | ⟨c₀, cs'⟩
    · exact hne rfl
    · obtain ⟨b, hb, heq, _⟩ := hblock 0 (by simp)
      simp only [List.getElem_cons_zero] at heq
      dsimp only [edges, FiniteTapeMachine.expandCycle] at h0
      rw [List.flatMap_cons, heq] at h0
      exact hb (List.eq_nil_of_append_eq_nil h0).1
  -- Prove `IsCycle` using `List.chain'`-style link via `zip`:
  -- Decompose `cs.zip ...` by proving for any list of blocks with matching head/last
  have hchain_gen : ∀ (bs : List (List (List Alph × FTMRuleIdx M × List Alph)))
      (hnon : ∀ b ∈ bs, b ≠ [])
      (hint : ∀ b ∈ bs, ∀ t (ht : t + 1 < b.length),
        M.toWRS.target b[t] = M.toWRS.source b[t + 1])
      (hadj : ∀ i (hi : i + 1 < bs.length),
        let bi := bs[i]'(by omega)
        let bj := bs[i + 1]'hi
        M.toWRS.target (bi.getLast (hnon bi (List.getElem_mem _))) =
          M.toWRS.source (bj.head (hnon bj (List.getElem_mem _))))
      (hwrap : ∀ hne_bs : bs ≠ [],
        let b0 := bs.head hne_bs
        let blast := bs.getLast hne_bs
        M.toWRS.target (blast.getLast (hnon blast (List.getLast_mem hne_bs))) =
          M.toWRS.source (b0.head (hnon b0 (List.head_mem hne_bs))))
      (hne_bs : bs ≠ []),
      M.toWRS.IsCycle bs.flatten := by
    intro bs hnon hint hadj hwrap hne_bs
    have hflat_ne : bs.flatten ≠ [] := by
      rcases bs with _ | ⟨b, bs'⟩
      · exact (hne_bs rfl).elim
      · simp only [List.flatten_cons]
        intro h0
        apply hnon b List.mem_cons_self
        exact List.eq_nil_of_append_eq_nil h0 |>.1
    -- Prove consecutive elements of `bs.flatten ++ [bs.flatten.head hflat_ne]` link:
    have hlink_adj : ∀ (xs : List (List (List Alph × FTMRuleIdx M × List Alph)))
        (hxnon : ∀ b ∈ xs, b ≠ [])
        (hxint : ∀ b ∈ xs, ∀ t (ht : t + 1 < b.length),
          M.toWRS.target b[t] = M.toWRS.source b[t + 1])
        (hxadj : ∀ i (hi : i + 1 < xs.length),
          M.toWRS.target ((xs[i]'(by omega)).getLast (hxnon _ (List.getElem_mem _))) =
            M.toWRS.source ((xs[i + 1]'hi).head (hxnon _ (List.getElem_mem _))))
        (t : ℕ) (ht : t + 1 < xs.flatten.length),
        M.toWRS.target (xs.flatten[t]'(by omega)) = M.toWRS.source (xs.flatten[t + 1]'ht) := by
      intro xs
      induction xs with
      | nil => intro _ _ _ t ht; simp at ht
      | cons b xs ih =>
        intro hxnon hxint hxadj t ht
        have hbne : b ≠ [] := hxnon b List.mem_cons_self
        have hbpos : 0 < b.length := List.length_pos_of_ne_nil hbne
        simp only [List.flatten_cons] at ht ⊢
        by_cases ht1 : t + 1 < b.length
        · rw [List.getElem_append_left (by omega), List.getElem_append_left ht1]
          exact hxint b List.mem_cons_self t ht1
        · by_cases htb : t < b.length
          · have hteq : t = b.length - 1 := by omega
            have hxs_ne : xs ≠ [] := by
              intro h0
              subst h0
              simp at ht
              omega
            have hxs_pos : 0 < xs.flatten.length := by
              rcases xs with _ | ⟨b', xs'⟩
              · exact (hxs_ne rfl).elim
              · have hb'ne : b' ≠ [] := hxnon b' (by simp)
                simp [List.length_pos_of_ne_nil hb'ne]
            rw [List.getElem_append_left htb, List.getElem_append_right (by omega)]
            simp only [hteq]
            have hzero : b.length - 1 + 1 - b.length = 0 := by omega
            simp only [hzero]
            have hhead_xs : xs.flatten[0]'hxs_pos =
                (xs[0]'(List.length_pos_of_ne_nil hxs_ne)).head
                  (hxnon (xs[0]'(List.length_pos_of_ne_nil hxs_ne))
                    (List.mem_cons_of_mem _ (List.getElem_mem _))) := by
              rcases xs with _ | ⟨b', xs'⟩
              · exact (hxs_ne rfl).elim
              · simp only [List.flatten_cons, List.getElem_cons_zero]
                rw [List.getElem_append_left (List.length_pos_of_ne_nil (hxnon b' (by simp))),
                  List.head_eq_getElem]
            rw [hhead_xs, ← List.getLast_eq_getElem]
            have hadj0 := hxadj 0 (by simp [List.length_pos_of_ne_nil hxs_ne])
            simpa using hadj0
          · have hge : b.length ≤ t := Nat.le_of_not_lt htb
            rw [List.getElem_append_right hge, List.getElem_append_right (by omega)]
            have hsub : t - b.length + 1 = t + 1 - b.length := by omega
            have hlt_xs : t - b.length + 1 < xs.flatten.length := by
              rw [List.length_append] at ht; omega
            simpa only [hsub] using ih
              (fun b' hb' => hxnon b' (List.mem_cons_of_mem _ hb'))
              (fun b' hb' => hxint b' (List.mem_cons_of_mem _ hb'))
              (fun i hi => hxadj (i + 1) (by simpa using hi))
              (t - b.length) hlt_xs
    have hhead_flat : ∀ (xs : List (List (List Alph × FTMRuleIdx M × List Alph)))
        (hxne : xs ≠ []) (hxnon : ∀ b ∈ xs, b ≠ []) (hxflat : xs.flatten ≠ []),
        xs.flatten.head hxflat = (xs.head hxne).head (hxnon _ (List.head_mem hxne)) := by
      intro xs hxne hxnon hxflat
      rcases xs with _ | ⟨b, xs'⟩
      · exact (hxne rfl).elim
      · simp only [List.flatten_cons, List.head_cons]
        exact List.head_append_of_ne_nil _
    have hlast_flat : ∀ (xs : List (List (List Alph × FTMRuleIdx M × List Alph)))
        (hxne : xs ≠ []) (hxnon : ∀ b ∈ xs, b ≠ []) (hxflat : xs.flatten ≠ []),
        xs.flatten.getLast hxflat = (xs.getLast hxne).getLast (hxnon _ (List.getLast_mem hxne)) := by
      intro xs hxne hxnon hxflat
      induction xs using List.reverseRecOn with
      | nil => exact (hxne rfl).elim
      | append_singleton xs' b ih =>
        simp only [List.flatten_append, List.flatten_singleton, List.getLast_append_singleton]
        exact List.getLast_append_of_ne_nil _ (hxnon b (by simp))
    refine ⟨hflat_ne, List.forall_iff_forall_mem.mpr ?_⟩
    intro p hp
    obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hp
    have hzip_len : (bs.flatten.zip (bs.flatten.tail ++ [bs.flatten.head hflat_ne])).length =
        bs.flatten.length := by
      simp [List.length_tail]; omega
    have ht_len : t < bs.flatten.length := hzip_len ▸ ht
    rw [List.getElem_zip]
    by_cases hlt1 : t + 1 < bs.flatten.length
    · have ht_tail : t < bs.flatten.tail.length := by rw [List.length_tail]; omega
      rw [List.getElem_append_left ht_tail, List.getElem_tail]
      exact hlink_adj bs hnon hint hadj t hlt1
    · have hteq : t = bs.flatten.length - 1 := by omega
      have hge : bs.flatten.tail.length ≤ t := by simp [List.length_tail, hteq]
      rw [List.getElem_append_right hge]
      simp only [List.getElem_singleton, hteq]
      rw [← List.getLast_eq_getElem (l := bs.flatten) (h := hflat_ne),
        hlast_flat bs hne_bs hnon hflat_ne, hhead_flat bs hne_bs hnon hflat_ne]
      exact hwrap hne_bs
  let bs := (List.range cs.length).map fun i =>
    if hi : i < cs.length then M.expandCfg (cs[i]'hi) else []
  have hbs_eq : bs.flatten = edges := by
    dsimp only [bs, edges, FiniteTapeMachine.expandCycle]
    have hflat_eq : ∀ (l : List (FTMCfg Alph Q))
        (g : FTMCfg Alph Q → List (List Alph × FTMRuleIdx M × List Alph)),
        (l.map g).flatten = l.flatMap g := by
      intro l g; induction l <;> simp [*]
    have hcs_range : cs = (List.range cs.length).map (fun i =>
        if hi : i < cs.length then cs[i]'hi else cs[0]'hpos) := by
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        simp only [List.length_map, List.length_range] at hi2
        simp [hi2]
    conv_rhs => rw [hcs_range, ← hflat_eq, List.map_map]
    congr 1
    apply List.map_congr_left
    intro i hi
    rw [List.mem_range] at hi
    simp [hi]
  change M.toWRS.IsCycle edges
  rw [← hbs_eq]
  have hnon : ∀ b ∈ bs, b ≠ [] := by
    intro b hb
    rcases List.mem_map.mp hb with ⟨i, hi, rfl⟩
    rw [List.mem_range] at hi
    obtain ⟨b', hb', hbeq, _⟩ := hblock i hi
    simpa [hi, hbeq] using hb'
  have hint : ∀ b ∈ bs, ∀ t (ht : t + 1 < b.length),
      M.toWRS.target b[t] = M.toWRS.source b[t + 1] := by
    intro b hb t ht
    rcases List.mem_map.mp hb with ⟨i, hi, rfl⟩
    rw [List.mem_range] at hi
    obtain ⟨b', hb', hbeq, _, _, hbt⟩ := hblock i hi
    simp only [dite_eq_left hi] at ht ⊢
    simp_rw [hbeq] at ht ⊢
    exact hbt t ht
  have hadj : ∀ i (hi : i + 1 < bs.length),
      M.toWRS.target ((bs[i]'(by omega)).getLast (hnon _ (List.getElem_mem _))) =
        M.toWRS.source ((bs[i + 1]'hi).head (hnon _ (List.getElem_mem _))) := by
    intro i hi
    have hi1 : i < cs.length := by simp [bs] at hi; omega
    have hi2 : i + 1 < cs.length := by simpa [bs] using hi
    obtain ⟨b₁, hb₁, hbeq₁, _, htgt₁, _⟩ := hblock i hi1
    obtain ⟨b₂, hb₂, hbeq₂, hsrc₂, _⟩ := hblock (i + 1) hi2
    have hmod : (i + 1) % cs.length = i + 1 := Nat.mod_eq_of_lt hi2
    have h1 : bs[i]'(by omega) = b₁ := by simp [bs, hi1, hbeq₁]
    have h2 : bs[i + 1]'hi = b₂ := by simp [bs, hi2, hbeq₂]
    simp_rw [h1, h2]
    rw [htgt₁, hsrc₂]
    simp [hmod]
  have hwrap : ∀ hne_bs : bs ≠ [],
      M.toWRS.target ((bs.getLast hne_bs).getLast (hnon _ (List.getLast_mem hne_bs))) =
        M.toWRS.source ((bs.head hne_bs).head (hnon _ (List.head_mem hne_bs))) := by
    intro hne_bs
    obtain ⟨b0, hb0, hbeq0, hsrc0, _⟩ := hblock 0 hpos
    have hlast_idx : cs.length - 1 < cs.length := Nat.sub_lt hpos Nat.one_pos
    obtain ⟨bl, hbl, hbeql, _, htgtl, _⟩ := hblock (cs.length - 1) hlast_idx
    have hmod : (cs.length - 1 + 1) % cs.length = 0 := by
      rw [Nat.sub_add_cancel hpos, Nat.mod_self]
    have hhd : bs.head hne_bs = b0 := by
      rw [List.head_eq_getElem]
      simp [bs, hpos, hbeq0]
    have hlst : bs.getLast hne_bs = bl := by
      rw [List.getLast_eq_getElem]
      simp [bs, hlast_idx, hbeql]
    simp_rw [hhd, hlst]
    rw [htgtl, hsrc0]
    simp [hmod]
  have hbs_ne : bs ≠ [] := by
    intro h0
    have := congrArg List.length h0
    simp [bs] at this
    exact hne this
  exact hchain_gen bs hnon hint hadj hwrap hbs_ne

lemma FiniteTapeMachine.expandCycle_cycleProduct {Alph Q : Type} [Fintype Alph] [Fintype Q]
    [DecidableEq Alph] [DecidableEq Q] {K : Type*} [Field K] {r : ℕ}
    (M : FiniteTapeMachine Alph Q K r) {cs : List (FTMCfg Alph Q)} (hcs : M.IsCycle cs) :
    M.toWRS.cycleProduct ((M.expandCycle cs).map fun e => e.2.1) = M.cycleProduct cs := by
  have hall : ∀ c ∈ cs, ∃ c', M.stepCfg c = some c' := by
    intro c hc
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
    rcases hcs with ⟨hne, hfor⟩
    have hmem := List.forall_iff_forall_mem.mp hfor
    have hi_zip : i < (cs.zip (cs.tail ++ [cs.head hne])).length := by
      simp [List.length_tail]; omega
    have hp := hmem _ (List.getElem_mem hi_zip)
    rw [List.getElem_zip] at hp
    exact ⟨_, hp⟩
  have haux : ∀ (l : List (FTMCfg Alph Q)) (acc : Matrix (Fin r) (Fin r) K),
      (∀ c ∈ l, ∃ c', M.stepCfg c = some c') →
      ((M.expandCycle l).map fun e => e.2.1).foldl (fun a ρ => M.toWRS.weight ρ * a) acc =
        l.foldl (fun a c => M.cfgWeight c * a) acc := by
    intro l
    induction l with
    | nil => intro acc _; simp [FiniteTapeMachine.expandCycle]
    | cons c cs' ih =>
      intro acc hl
      obtain ⟨c', hc'⟩ := hl c List.mem_cons_self
      simp only [FiniteTapeMachine.expandCycle, List.flatMap_cons, List.map_append,
        List.foldl_append, List.foldl_cons]
      have h1 : ((M.expandCfg c).map fun e => e.2.1).foldl (fun a ρ => M.toWRS.weight ρ * a) acc =
          M.cfgWeight c * acc := by
        rcases expandCfg_spec M hc' with ⟨e, he, _, _, _, _, hw⟩ | ⟨e₁, e₂, he, _, _, _, _, _, _, _, hw⟩
        · simp [he, hw]
        · simp only [he, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]
          rw [← Matrix.mul_assoc, hw]
      rw [h1]
      exact ih (M.cfgWeight c * acc) (fun x hx => hl x (List.mem_cons_of_mem _ hx))
  exact haux cs 1 hall

lemma FiniteTapeMachine.expandCycle_isSimpleCycle {Alph Q : Type} [Fintype Alph] [Fintype Q]
    [DecidableEq Alph] [DecidableEq Q] {K : Type*} [Field K] {r : ℕ}
    (M : FiniteTapeMachine Alph Q K r) {cs : List (FTMCfg Alph Q)} (hcs : M.IsSimpleCycle cs) :
    M.toWRS.IsSimpleCycle (M.expandCycle cs) := by
  refine ⟨M.expandCycle_isCycle hcs.1, ?_⟩
  have hnodup_cs := hcs.2
  have hcyc := hcs.1
  rcases hcyc with ⟨hne, hfor⟩
  have hmem := List.forall_iff_forall_mem.mp hfor
  have hpos : 0 < cs.length := List.length_pos_of_ne_nil hne
  let edges := M.expandCycle cs
  have hcyc_edges := M.expandCycle_isCycle hcs.1
  have hedges_ne : edges ≠ [] := hcyc_edges.1
  have hlink_edges : ∀ i (hi : i + 1 < edges.length),
      M.toWRS.target edges[i] = M.toWRS.source edges[i + 1] := by
    have hm := List.forall_iff_forall_mem.mp hcyc_edges.2
    intro i hi
    have hzip : i < (edges.zip (edges.tail ++ [edges.head hedges_ne])).length := by
      simp [List.length_tail]; omega
    have hz := hm _ (List.getElem_mem hzip)
    rw [List.getElem_zip] at hz
    have ht : i < edges.tail.length := by simp [List.length_tail]; omega
    rwa [List.getElem_append_left ht, List.getElem_tail] at hz
  have hwrap_edges :
      M.toWRS.target (edges[edges.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hedges_ne) Nat.one_pos)) =
        M.toWRS.source (edges[0]'(List.length_pos_of_ne_nil hedges_ne)) := by
    have hm := List.forall_iff_forall_mem.mp hcyc_edges.2
    have hpos_e := List.length_pos_of_ne_nil hedges_ne
    have hzip : edges.length - 1 < (edges.zip (edges.tail ++ [edges.head hedges_ne])).length := by
      simp [List.length_tail]; omega
    have hz := hm _ (List.getElem_mem hzip)
    rw [List.getElem_zip] at hz
    have hge : edges.tail.length ≤ edges.length - 1 := by simp [List.length_tail]
    have hidx : edges.length - 1 - edges.tail.length = 0 := by simp [List.length_tail]
    rw [List.getElem_append_right hge] at hz
    simpa [hidx, List.head_eq_getElem] using hz
  -- Helper: target of a pending `inr` edge is uniquely determined by its source!
  have hp_target_of_source : ∀ {e₁ e₂ : List Alph × FTMRuleIdx M × List Alph}
      (h₁ : ∃ q α, e₁.2.1 = Sum.inr (q, α)) (h₂ : ∃ q α, e₂.2.1 = Sum.inr (q, α)),
      M.toWRS.source e₁ = M.toWRS.source e₂ → M.toWRS.target e₁ = M.toWRS.target e₂ := by
    intro e₁ e₂ ⟨q₁, α₁, h₁⟩ ⟨q₂, α₂, h₂⟩ hsrc
    have heq := M.toWRS_outdegLeOne hsrc
    rw [heq]
  -- Helper: every `inl` edge in `expandCycle cs` comes from a unique `c ∈ cs`, and `cs.Nodup`
  -- implies all `inl` edges have distinct sources; moreover all `inr` edges are immediately
  -- followed by an `inl` edge whose source determines the `inr` edge's position!
  -- Wait: let's prove `(edges.map M.toWRS.source).Nodup` directly by contradiction on `(i, j)`!
  rw [List.nodup_iff_injective_getElem]
  intro ⟨i, hi⟩ ⟨j, hj⟩ hEq
  simp only [List.length_map] at hi hj
  simp only [List.getElem_map] at hEq
  by_contra hne_ij
  have hij_ne : i ≠ j := fun h => hne_ij (Fin.ext h)
  -- Check cases on `edges[i].2.1` and `edges[j].2.1`!
  -- First, note that `M.toWRS.source e` has `marker = inl _` iff `e.2.1 = inl _`.
  have hmarker_inl : ∀ e : List Alph × FTMRuleIdx M × List Alph,
      (∃ q, (M.toWRS.source e).marker = Sum.inl q) ↔ (∃ p, e.2.1 = Sum.inl p) := by
    intro e
    rcases e with ⟨u, ρ, v⟩
    rcases ρ with p | p <;> simp [FiniteTapeMachine.toWRS, WeightedRewriteSystem.source]
  have hno_two_inr : ∀ e : List Alph × FTMRuleIdx M × List Alph,
      e ∈ edges → ∀ q α, e.2.1 = Sum.inr (q, α) →
        ∀ e', M.toWRS.target e = M.toWRS.source e' → ∃ p, e'.2.1 = Sum.inl p := by
    intro e _ q α he e' hlnk
    have hm : (M.toWRS.source e').marker = Sum.inl q := by
      rw [← hlnk]
      simp [FiniteTapeMachine.toWRS, WeightedRewriteSystem.target, he]
    exact (hmarker_inl e').mp ⟨q, hm⟩
  -- Also count of `inl` edges up to `k` maps `edges[k]` (when `inl`) injectively into `cs`!
  have hfilter_nodup : (edges.filterMap fun e => match e.2.1 with
      | Sum.inl ⟨(q, β), _⟩ => some (⟨e.1, q, β :: e.2.2⟩ : FTMCfg Alph Q)
      | Sum.inr _ => none).Nodup := by
    change (M.contractCycle (M.expandCycle cs)).Nodup
    rw [M.contractCycle_expandCycle hcs.1]
    exact hnodup_cs
  have hinl_inj : ∀ i' j' (hi' : i' < edges.length) (hj' : j' < edges.length),
      (∃ p, edges[i'].2.1 = Sum.inl p) → (∃ p, edges[j'].2.1 = Sum.inl p) →
      M.toWRS.source (edges[i']'hi') = M.toWRS.source (edges[j']'hj') → i' = j' := by
    intro i' j' hi' hj' ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩ hsrc
    have heq : edges[i']'hi' = edges[j']'hj' := M.toWRS_outdegLeOne hsrc
    have hidx : ∀ l : List (List Alph × FTMRuleIdx M × List Alph),
        ∀ (P : (List Alph × FTMRuleIdx M × List Alph) → Option (FTMCfg Alph Q)),
        (l.filterMap P).Nodup →
        ∀ (a b : ℕ) (ha : a < l.length) (hb : b < l.length) (x : FTMCfg Alph Q),
        P (l[a]'ha) = some x → P (l[b]'hb) = some x → a = b := by
      intro l P hnod a b ha hb x hPa hPb
      induction l generalizing a b with
      | nil => simp at ha
      | cons hd tl ih =>
        cases hPh : P hd with
        | none =>
          have hnod' : (tl.filterMap P).Nodup := by simpa [hPh] using hnod
          cases a with
          | zero => simp at hPa; rw [hPh] at hPa; cases hPa
          | succ a =>
            cases b with
            | zero => simp at hPb; rw [hPh] at hPb; cases hPb
            | succ b => congr 1; exact ih hnod' a b (by simpa using ha) (by simpa using hb) hPa hPb
        | some y =>
          have hnod' : y ∉ tl.filterMap P ∧ (tl.filterMap P).Nodup := by
            simpa [hPh, List.nodup_cons] using hnod
          cases a with
          | zero =>
            cases b with
            | zero => rfl
            | succ b =>
              exfalso
              apply hnod'.1
              rw [List.mem_filterMap]
              have hyx : y = x := by
                have : P hd = some x := hPa
                rw [hPh] at this
                exact Option.some.inj this
              exact ⟨tl[b]'(by simpa using hb), List.getElem_mem _, hyx ▸ hPb⟩
          | succ a =>
            cases b with
            | zero =>
              exfalso
              apply hnod'.1
              rw [List.mem_filterMap]
              have hyx : y = x := by
                have : P hd = some x := hPb
                rw [hPh] at this
                exact Option.some.inj this
              exact ⟨tl[a]'(by simpa using ha), List.getElem_mem _, hyx ▸ hPa⟩
            | succ b =>
              congr 1; exact ih hnod'.2 a b (by simpa using ha) (by simpa using hb) hPa hPb
    rcases p₁ with ⟨⟨q₁, β₁⟩, h₁⟩
    rcases p₂ with ⟨⟨q₂, β₂⟩, h₂⟩
    have hP_eq : (match (edges[i']'hi').2.1 with
        | Sum.inl ⟨(q, β), _⟩ => some (⟨(edges[i']'hi').1, q, β :: (edges[i']'hi').2.2⟩ : FTMCfg Alph Q)
        | Sum.inr _ => none) =
        some ⟨(edges[i']'hi').1, q₁, β₁ :: (edges[i']'hi').2.2⟩ := by
      simp [hp₁]
    have hP_eq' : (match (edges[j']'hj').2.1 with
        | Sum.inl ⟨(q, β), _⟩ => some (⟨(edges[j']'hj').1, q, β :: (edges[j']'hj').2.2⟩ : FTMCfg Alph Q)
        | Sum.inr _ => none) =
        some ⟨(edges[i']'hi').1, q₁, β₁ :: (edges[i']'hi').2.2⟩ := by
      rw [← heq]
      exact hP_eq
    exact hidx edges _ hfilter_nodup i' j' hi' hj' _ hP_eq hP_eq'
  rcases h1 : (edges[i]'hi).2.1 with p₁ | ⟨q₁, α₁⟩ <;> rcases h2 : (edges[j]'hj).2.1 with p₂ | ⟨q₂, α₂⟩
  · exact hij_ne (hinl_inj i j hi hj ⟨p₁, h1⟩ ⟨p₂, h2⟩ hEq)
  · have h1m := (hmarker_inl (edges[i]'hi)).mpr ⟨p₁, h1⟩
    rw [hEq] at h1m
    obtain ⟨p, hp⟩ := (hmarker_inl (edges[j]'hj)).mp h1m
    simp [h2] at hp
  · have h2m := (hmarker_inl (edges[j]'hj)).mpr ⟨p₂, h2⟩
    rw [← hEq] at h2m
    obtain ⟨p, hp⟩ := (hmarker_inl (edges[i]'hi)).mp h2m
    simp [h1] at hp
  · have hpos_e : 0 < edges.length := List.length_pos_of_ne_nil hedges_ne
    let i' := (i + 1) % edges.length
    let j' := (j + 1) % edges.length
    have hi' : i' < edges.length := Nat.mod_lt _ hpos_e
    have hj' : j' < edges.length := Nat.mod_lt _ hpos_e
    have hstep_i : M.toWRS.target (edges[i]'hi) = M.toWRS.source (edges[i']'hi') := by
      by_cases hlt : i + 1 < edges.length
      · have hm : i' = i + 1 := Nat.mod_eq_of_lt hlt
        simpa [hm] using hlink_edges i hlt
      · have hi_e : i < edges.length := hi
        have heq : i = edges.length - 1 := by omega
        have hm : i' = 0 := by dsimp only [i']; rw [heq, Nat.sub_add_cancel hpos_e, Nat.mod_self]
        simpa [heq, hm] using hwrap_edges
    have hstep_j : M.toWRS.target (edges[j]'hj) = M.toWRS.source (edges[j']'hj') := by
      by_cases hlt : j + 1 < edges.length
      · have hm : j' = j + 1 := Nat.mod_eq_of_lt hlt
        simpa [hm] using hlink_edges j hlt
      · have hj_e : j < edges.length := hj
        have heq : j = edges.length - 1 := by omega
        have hm : j' = 0 := by dsimp only [j']; rw [heq, Nat.sub_add_cancel hpos_e, Nat.mod_self]
        simpa [heq, hm] using hwrap_edges
    obtain ⟨p₁, hp₁⟩ := hno_two_inr _ (List.getElem_mem hi) q₁ α₁ h1 _ hstep_i
    obtain ⟨p₂, hp₂⟩ := hno_two_inr _ (List.getElem_mem hj) q₂ α₂ h2 _ hstep_j
    have hsrc_next : M.toWRS.source (edges[i']'hi') = M.toWRS.source (edges[j']'hj') := by
      rw [← hstep_i, ← hstep_j]
      exact hp_target_of_source ⟨q₁, α₁, h1⟩ ⟨q₂, α₂, h2⟩ hEq
    have hij' : i' = j' := hinl_inj i' j' hi' hj' ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩ hsrc_next
    apply hij_ne
    have hlt1 : i + 1 ≤ edges.length := hi
    have hlt2 : j + 1 ≤ edges.length := hj
    rcases Nat.lt_or_eq_of_le hlt1 with hi_lt | hi_eq <;>
      rcases Nat.lt_or_eq_of_le hlt2 with hj_lt | hj_eq
    · have hm1 : i' = i + 1 := Nat.mod_eq_of_lt hi_lt
      have hm2 : j' = j + 1 := Nat.mod_eq_of_lt hj_lt
      omega
    · have hm1 : i' = i + 1 := Nat.mod_eq_of_lt hi_lt
      have hm2 : j' = 0 := by dsimp only [j']; rw [hj_eq, Nat.mod_self]
      omega
    · have hm1 : i' = 0 := by dsimp only [i']; rw [hi_eq, Nat.mod_self]
      have hm2 : j' = j + 1 := Nat.mod_eq_of_lt hj_lt
      omega
    · omega

lemma FiniteTapeMachine.expandCycle_isCoreCycle {Alph Q : Type} [Fintype Alph] [Fintype Q]
    [DecidableEq Alph] [DecidableEq Q] {K : Type*} [Field K] {r : ℕ}
    (M : FiniteTapeMachine Alph Q K r) {cs : List (FTMCfg Alph Q)} (hcs : M.IsCoreCycle cs) :
    M.toWRS.IsCoreCycle (M.expandCycle cs) := by
  refine ⟨M.expandCycle_isSimpleCycle hcs.1, ?_, ?_⟩
  · rcases hcs.2.1 with ⟨c, hc, hc_left⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
    rcases hcs.1.1 with ⟨hne, hfor⟩
    have hmem := List.forall_iff_forall_mem.mp hfor
    have hi_zip : i < (cs.zip (cs.tail ++ [cs.head hne])).length := by
      simp [List.length_tail]; omega
    have hstep := hmem _ (List.getElem_mem hi_zip)
    rw [List.getElem_zip] at hstep
    rcases expandCfg_spec M hstep with ⟨e, he, _, _, hleft, _⟩ | ⟨e₁, e₂, he, _, _, _, hleft, _⟩
    · refine ⟨e, List.mem_flatMap.mpr ⟨cs[i], List.getElem_mem hi, by simp [he]⟩,
        hleft.mpr hc_left⟩
    · refine ⟨e₁, List.mem_flatMap.mpr ⟨cs[i], List.getElem_mem hi, by simp [he]⟩,
        hleft.mpr hc_left⟩
  · rcases hcs.2.2 with ⟨c, hc, hc_right⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
    rcases hcs.1.1 with ⟨hne, hfor⟩
    have hmem := List.forall_iff_forall_mem.mp hfor
    have hi_zip : i < (cs.zip (cs.tail ++ [cs.head hne])).length := by
      simp [List.length_tail]; omega
    have hstep := hmem _ (List.getElem_mem hi_zip)
    rw [List.getElem_zip] at hstep
    rcases expandCfg_spec M hstep with
      ⟨e, he, _, _, _, hright, _⟩ | ⟨e₁, e₂, he, _, _, _, _, _, hright, _⟩
    · refine ⟨e, List.mem_flatMap.mpr ⟨cs[i], List.getElem_mem hi, by simp [he]⟩,
        hright.mpr hc_right⟩
    · refine ⟨e₁, List.mem_flatMap.mpr ⟨cs[i], List.getElem_mem hi, by simp [he]⟩,
        hright.mpr hc_right⟩

private lemma det_one_sub_mul_comm {K : Type*} [Field K] {r : ℕ}
    (B A : Matrix (Fin r) (Fin r) K) (hB : IsUnit B.det) :
    (1 - B * A).det = 0 ↔ (1 - A * B).det = 0 := by
  have hmul : B * (1 - A * B) = (1 - B * A) * B := by
    simp only [mul_sub, sub_mul, mul_one, one_mul, Matrix.mul_assoc]
  have hdet := congrArg Matrix.det hmul
  rw [Matrix.det_mul, Matrix.det_mul] at hdet
  constructor
  · intro h
    rw [h, zero_mul] at hdet
    exact (hB.mul_right_eq_zero).mp hdet
  · intro h
    rw [h, mul_zero] at hdet
    exact (hB.mul_left_eq_zero).mp hdet.symm

private def IsFTMChain {Alph Q : Type} [Fintype Alph] [Fintype Q]
    [DecidableEq Alph] [DecidableEq Q] {K : Type*} [Field K] {r : ℕ}
    (M : FiniteTapeMachine Alph Q K r) : List (FTMCfg Alph Q) → FTMCfg Alph Q → Prop
  | [], _ => True
  | [c], target => M.stepCfg c = some target
  | c₁ :: c₂ :: rest, target => M.stepCfg c₁ = some c₂ ∧ IsFTMChain M (c₂ :: rest) target

lemma FiniteTapeMachine.toWRS_contract_isCycle {Alph Q : Type} [Fintype Alph] [Fintype Q]
    [DecidableEq Alph] [DecidableEq Q] {K : Type*} [Field K] {r : ℕ}
    (M : FiniteTapeMachine Alph Q K r) {edges : List (List Alph × FTMRuleIdx M × List Alph)}
    (hedges : M.toWRS.IsCycle edges) :
    M.IsCycle (M.contractCycle edges) := by
  have hmem_zip := List.forall_iff_forall_mem.mp hedges.2
  have hne_e := hedges.1
  have hpos_e := List.length_pos_of_ne_nil hne_e
  have hlink_e := (isCycle_getElem_pub hedges).1
  have hwrap_e := (isCycle_getElem_pub hedges).2 hne_e
  have step_of_inl : ∀ {e₁ e₂ : List Alph × FTMRuleIdx M × List Alph}
      {q₁ β₁ h₁}, e₁.2.1 = Sum.inl ⟨(q₁, β₁), h₁⟩ →
      M.toWRS.target e₁ = M.toWRS.source e₂ →
      (∃ q₂ β₂ h₂, e₂.2.1 = Sum.inl ⟨(q₂, β₂), h₂⟩ ∧
        M.stepCfg ⟨e₁.1, q₁, β₁ :: e₁.2.2⟩ = some ⟨e₂.1, q₂, β₂ :: e₂.2.2⟩) ∨
      (∃ q' α, e₂.2.1 = Sum.inr (q', α) ∧ e₁.1 = e₂.1 ++ [α] ∧
        ∀ e₃, M.toWRS.target e₂ = M.toWRS.source e₃ →
          ∃ q₃ β₃ h₃, e₃.2.1 = Sum.inl ⟨(q₃, β₃), h₃⟩ ∧
            M.stepCfg ⟨e₁.1, q₁, β₁ :: e₁.2.2⟩ = some ⟨e₃.1, q₃, β₃ :: e₃.2.2⟩) := by
    intro e₁ e₂ q₁ β₁ h₁ he₁ hlnk
    cases hs : M.step q₁ β₁ with
    | none => exact absurd (Option.isSome_iff_exists.mp h₁) (by simp [hs])
    | some val =>
      rcases val with ⟨q', β', dir⟩
      cases dir with
      | right =>
        rcases e₂ with ⟨u₂, ρ₂, v₂⟩
        rcases ρ₂ with ⟨⟨q₂, β₂⟩, h₂⟩ | ⟨q₂, α₂⟩
        · simp only [FiniteTapeMachine.toWRS, WeightedRewriteSystem.target,
            WeightedRewriteSystem.source, he₁, hs, Option.get_some, ↓reduceIte,
            Bool.false_eq_true, OneMarkerCfg.mk.injEq, Sum.inl.injEq] at hlnk
          rcases hlnk with ⟨hu, rfl, hv⟩
          left
          refine ⟨q', β₂, h₂, rfl, ?_⟩
          simp [FiniteTapeMachine.stepCfg, hs, hu, hv]
        · simp [FiniteTapeMachine.toWRS, WeightedRewriteSystem.target,
            WeightedRewriteSystem.source, he₁, hs] at hlnk
      | stay =>
        rcases e₂ with ⟨u₂, ρ₂, v₂⟩
        rcases ρ₂ with ⟨⟨q₂, β₂⟩, h₂⟩ | ⟨q₂, α₂⟩
        · simp only [FiniteTapeMachine.toWRS, WeightedRewriteSystem.target,
            WeightedRewriteSystem.source, he₁, hs, Option.get_some, Bool.false_eq_true,
            ↓reduceIte, OneMarkerCfg.mk.injEq, Sum.inl.injEq, List.cons.injEq] at hlnk
          rcases hlnk with ⟨rfl, rfl, rfl, rfl⟩
          left
          refine ⟨q', β', h₂, rfl, ?_⟩
          simp [FiniteTapeMachine.stepCfg, hs]
        · simp [FiniteTapeMachine.toWRS, WeightedRewriteSystem.target,
            WeightedRewriteSystem.source, he₁, hs] at hlnk
      | left =>
        rcases e₂ with ⟨u₂, ρ₂, v₂⟩
        rcases ρ₂ with ⟨⟨q₂, β₂⟩, h₂⟩ | ⟨q₂, α₂⟩
        · simp [FiniteTapeMachine.toWRS, WeightedRewriteSystem.target,
            WeightedRewriteSystem.source, he₁, hs] at hlnk
        · simp only [FiniteTapeMachine.toWRS, WeightedRewriteSystem.target,
            WeightedRewriteSystem.source, he₁, hs, Option.get_some, Bool.false_eq_true,
            ↓reduceIte, OneMarkerCfg.mk.injEq, Sum.inr.injEq] at hlnk
          rcases hlnk with ⟨hu, rfl, rfl⟩
          right
          refine ⟨q', α₂, rfl, hu, fun e₃ hlnk₃ => ?_⟩
          rcases e₃ with ⟨u₃, ρ₃, v₃⟩
          rcases ρ₃ with ⟨⟨q₃, β₃⟩, h₃⟩ | ⟨q₃, α₃⟩
          · simp only [FiniteTapeMachine.toWRS, WeightedRewriteSystem.target,
              WeightedRewriteSystem.source, Bool.false_eq_true, ↓reduceIte,
              OneMarkerCfg.mk.injEq, Sum.inl.injEq, List.cons.injEq] at hlnk₃
            rcases hlnk₃ with ⟨rfl, rfl, hβ, rfl⟩
            refine ⟨q', β₃, h₃, rfl, ?_⟩
            simp [FiniteTapeMachine.stepCfg, hs, hu, hβ]
          · simp [FiniteTapeMachine.toWRS, WeightedRewriteSystem.target,
              WeightedRewriteSystem.source] at hlnk₃
  have hnext_of_inr : ∀ i (hi : i < edges.length) q α,
      (edges[i]'hi).2.1 = Sum.inr (q, α) →
      ∃ q' β' h', (edges[(i + 1) % edges.length]'(Nat.mod_lt _ hpos_e)).2.1 =
        Sum.inl ⟨(q', β'), h'⟩ := by
    intro i hi q α hri
    have hstep : M.toWRS.target (edges[i]'hi) =
        M.toWRS.source (edges[(i + 1) % edges.length]'(Nat.mod_lt _ hpos_e)) := by
      by_cases hlt : i + 1 < edges.length
      · have hm : (i + 1) % edges.length = i + 1 := Nat.mod_eq_of_lt hlt
        simpa [hm] using hlink_e i hlt
      · have heq : i = edges.length - 1 := by omega
        have hm : (i + 1) % edges.length = 0 := by
          rw [heq, Nat.sub_add_cancel hpos_e, Nat.mod_self]
        have hw := hwrap_e
        simp only [← heq] at hw
        simpa [hm] using hw
    rcases hnext : (edges[(i + 1) % edges.length]'(Nat.mod_lt _ hpos_e)).2.1 with
      ⟨⟨q', β'⟩, h'⟩ | ⟨q', α'⟩
    · exact ⟨q', β', h', rfl⟩
    · simp [FiniteTapeMachine.toWRS, WeightedRewriteSystem.target,
        WeightedRewriteSystem.source, hri, hnext] at hstep
  have hchain_to_isCycle : ∀ (cs : List (FTMCfg Alph Q)) (hne : cs ≠ []),
      IsFTMChain M cs (cs.head hne) → M.IsCycle cs := by
    intro cs hne hch
    refine ⟨hne, ?_⟩
    have haux : ∀ (l : List (FTMCfg Alph Q)) (t : FTMCfg Alph Q),
        l ≠ [] → IsFTMChain M l t →
        (l.zip (l.tail ++ [t])).Forall (fun p => M.stepCfg p.1 = some p.2) := by
      intro l t hl hlt
      induction l with
      | nil => exact (hl rfl).elim
      | cons c₁ l' ih =>
        rcases l' with _ | ⟨c₂, rest⟩
        · simpa [IsFTMChain] using hlt
        · simp only [List.tail_cons, List.cons_append, List.zip_cons_cons, List.forall_cons]
          exact ⟨hlt.1, ih (List.cons_ne_nil _ _) hlt.2⟩
    exact haux cs (cs.head hne) hne hch
  have hseg : ∀ (n : ℕ) (l : List (List Alph × FTMRuleIdx M × List Alph))
      (e_next : List Alph × FTMRuleIdx M × List Alph),
      l.length ≤ n → (hl_ne : l ≠ []) →
      (∃ p, (l.head hl_ne).2.1 = Sum.inl p) →
      (∃ p, e_next.2.1 = Sum.inl p) →
      (∀ t (ht : t + 1 < l.length), M.toWRS.target l[t] = M.toWRS.source l[t + 1]) →
      M.toWRS.target (l.getLast hl_ne) = M.toWRS.source e_next →
      ∃ c₀ rest, M.contractCycle l = c₀ :: rest ∧
        (∀ q β h, (l.head hl_ne).2.1 = Sum.inl ⟨(q, β), h⟩ →
          c₀ = ⟨(l.head hl_ne).1, q, β :: (l.head hl_ne).2.2⟩) ∧
        (∀ qn βn hn, e_next.2.1 = Sum.inl ⟨(qn, βn), hn⟩ →
          IsFTMChain M (c₀ :: rest) ⟨e_next.1, qn, βn :: e_next.2.2⟩) := by
    intro n
    induction n with
    | zero =>
      intro l _ hle hl_ne
      have := List.length_pos_of_ne_nil hl_ne
      omega
    | succ n ih =>
      intro l e_next hle hl_ne ⟨⟨⟨q₁, β₁⟩, h₁⟩, hl_hd⟩ ⟨⟨⟨qn, βn⟩, hn⟩, hnext⟩ hlinks hlast
      rcases l with _ | ⟨e₁, l'⟩
      · exact (hl_ne rfl).elim
      · simp only [List.head_cons] at hl_hd
        have hc₁_eq : ∀ q β h, e₁.2.1 = Sum.inl ⟨(q, β), h⟩ →
            (⟨e₁.1, q₁, β₁ :: e₁.2.2⟩ : FTMCfg Alph Q) = ⟨e₁.1, q, β :: e₁.2.2⟩ := by
          intro q β h heq
          rw [hl_hd] at heq
          simp only [Sum.inl.injEq, Subtype.mk.injEq, Prod.mk.injEq] at heq
          rcases heq with ⟨rfl, rfl⟩; rfl
        rcases l' with _ | ⟨e₂, l''⟩
        · simp only [List.getLast_singleton] at hlast
          rcases step_of_inl hl_hd hlast with ⟨q₂, β₂, h₂, he₂, hcfg⟩ | ⟨q', α, he₂, _⟩
          · refine ⟨⟨e₁.1, q₁, β₁ :: e₁.2.2⟩, [], by simp [FiniteTapeMachine.contractCycle, hl_hd],
              fun q β h heq => by simpa using hc₁_eq q β h heq, fun qn' βn' hn' heqn => ?_⟩
            rw [he₂] at heqn
            simp only [Sum.inl.injEq, Subtype.mk.injEq, Prod.mk.injEq] at heqn
            rcases heqn with ⟨rfl, rfl⟩
            exact hcfg
          · rw [hnext] at he₂; cases he₂
        · have h01 : M.toWRS.target e₁ = M.toWRS.source e₂ := by
            have := hlinks 0 (by simp)
            simpa only [List.getElem_cons_zero, List.getElem_cons_succ] using this
          rcases step_of_inl hl_hd h01 with ⟨q₂, β₂, h₂, he₂, hcfg⟩ | ⟨q', α, he₂, _, hcont⟩
          · obtain ⟨c₀', rest', hcon', hhd', hch'⟩ := ih (e₂ :: l'') e_next
              (by simp only [List.length_cons] at hle ⊢; omega) (List.cons_ne_nil _ _)
              ⟨_, he₂⟩ ⟨_, hnext⟩
              (fun t ht => by
                have ht' : (t + 1) + 1 < (e₁ :: e₂ :: l'').length := by
                  simp only [List.length_cons] at ht ⊢; omega
                have := hlinks (t + 1) ht'
                simpa only [List.getElem_cons_succ] using this)
              (by simpa using hlast)
            have hc₀'_eq : c₀' = ⟨e₂.1, q₂, β₂ :: e₂.2.2⟩ := hhd' q₂ β₂ h₂ he₂
            subst hc₀'_eq
            refine ⟨⟨e₁.1, q₁, β₁ :: e₁.2.2⟩, ⟨e₂.1, q₂, β₂ :: e₂.2.2⟩ :: rest', ?_,
              fun q β h heq => by simpa using hc₁_eq q β h heq, fun qn' βn' hn' heqn => ?_⟩
            · simp [FiniteTapeMachine.contractCycle, hl_hd]
              exact hcon'
            · exact ⟨hcfg, hch' qn' βn' hn' heqn⟩
          · rcases l'' with _ | ⟨e₃, l'''⟩
            · have h12 : M.toWRS.target e₂ = M.toWRS.source e_next := by
                simpa using hlast
              obtain ⟨q₃, β₃, h₃, he₃, hcfg⟩ := hcont e_next h12
              refine ⟨⟨e₁.1, q₁, β₁ :: e₁.2.2⟩, [], ?_,
                fun q β h heq => by simpa using hc₁_eq q β h heq, fun qn' βn' hn' heqn => ?_⟩
              · simp [FiniteTapeMachine.contractCycle, hl_hd, he₂]
              · rw [he₃] at heqn
                simp only [Sum.inl.injEq, Subtype.mk.injEq, Prod.mk.injEq] at heqn
                rcases heqn with ⟨rfl, rfl⟩
                exact hcfg
            · have h12 : M.toWRS.target e₂ = M.toWRS.source e₃ := by
                have := hlinks 1 (by simp)
                simpa only [List.getElem_cons_succ, List.getElem_cons_zero] using this
              obtain ⟨q₃, β₃, h₃, he₃, hcfg⟩ := hcont e₃ h12
              obtain ⟨c₀', rest', hcon', hhd', hch'⟩ := ih (e₃ :: l''') e_next
                (by simp only [List.length_cons] at hle ⊢; omega) (List.cons_ne_nil _ _)
                ⟨_, he₃⟩ ⟨_, hnext⟩
                (fun t ht => by
                  have ht' : (t + 2) + 1 < (e₁ :: e₂ :: e₃ :: l''').length := by
                    simp only [List.length_cons] at ht ⊢; omega
                  have := hlinks (t + 2) ht'
                  simpa only [List.getElem_cons_succ] using this)
                (by simpa using hlast)
              have hc₀'_eq : c₀' = ⟨e₃.1, q₃, β₃ :: e₃.2.2⟩ := hhd' q₃ β₃ h₃ he₃
              subst hc₀'_eq
              refine ⟨⟨e₁.1, q₁, β₁ :: e₁.2.2⟩, ⟨e₃.1, q₃, β₃ :: e₃.2.2⟩ :: rest', ?_,
                fun q β h heq => by simpa using hc₁_eq q β h heq, fun qn' βn' hn' heqn => ?_⟩
              · simp [FiniteTapeMachine.contractCycle, hl_hd, he₂]
                exact hcon'
              · exact ⟨hcfg, hch' qn' βn' hn' heqn⟩
  have hcyc_of_head_inl : ∀ (es : List (List Alph × FTMRuleIdx M × List Alph)),
      M.toWRS.IsCycle es →
      (hne : es ≠ []) → (∃ p, (es.head hne).2.1 = Sum.inl p) →
      M.IsCycle (M.contractCycle es) := by
    intro es hes hne ⟨⟨⟨q₀, β₀⟩, h₀⟩, hhead⟩
    have hlink := (isCycle_getElem_pub hes).1
    have hwrap := (isCycle_getElem_pub hes).2 hne
    have hpos := List.length_pos_of_ne_nil hne
    obtain ⟨c₀, rest, hcon, hhd, hch⟩ := hseg es.length es (es.head hne) le_rfl hne
      ⟨_, hhead⟩ ⟨_, hhead⟩ hlink (by simpa [List.getLast_eq_getElem, List.head_eq_getElem] using hwrap)
    have hc₀ : c₀ = ⟨(es.head hne).1, q₀, β₀ :: (es.head hne).2.2⟩ := hhd q₀ β₀ h₀ hhead
    refine hchain_to_isCycle (M.contractCycle es) (by rw [hcon]; exact List.cons_ne_nil _ _) ?_
    have hch' := hch q₀ β₀ h₀ hhead
    simpa [hcon, hc₀] using hch'
  rcases h0 : (edges[0]'hpos_e).2.1 with p₀ | ⟨q₀, α₀⟩
  · exact hcyc_of_head_inl edges hedges hne_e ⟨p₀, by rw [List.head_eq_getElem, h0]⟩
  · have hedges_rot : M.toWRS.IsCycle (edges.rotate 1) := isCycle_rotate hedges 1
    have hne_rot : edges.rotate 1 ≠ [] := hedges_rot.1
    obtain ⟨q₁, β₁, h₁, hnext₁⟩ := hnext_of_inr 0 hpos_e q₀ α₀ h0
    have hhd_rot : ((edges.rotate 1).head hne_rot).2.1 = Sum.inl ⟨(q₁, β₁), h₁⟩ := by
      rw [List.head_eq_getElem, List.getElem_rotate]
      simpa using hnext₁
    have hcyc_rot := hcyc_of_head_inl (edges.rotate 1) hedges_rot hne_rot ⟨_, hhd_rot⟩
    rcases edges with _ | ⟨e₀, rest⟩
    · exact (hne_e rfl).elim
    · simp only [List.getElem_cons_zero] at h0
      have hce : M.contractCycle ((e₀ :: rest).rotate 1) = M.contractCycle (e₀ :: rest) := by
        simp [List.rotate_cons_succ, FiniteTapeMachine.contractCycle, h0]
      rw [← hce]
      exact hcyc_rot

lemma FiniteTapeMachine.toWRS_hasCycle_iff {Alph Q : Type} [Fintype Alph] [Fintype Q]
    [DecidableEq Alph] [DecidableEq Q] {K : Type*} [Field K] {r : ℕ}
    (M : FiniteTapeMachine Alph Q K r) :
    M.toWRS.HasCycle ↔ ∃ cs, M.IsCycle cs := by
  constructor
  · rintro ⟨edges, h⟩
    exact ⟨M.contractCycle edges, M.toWRS_contract_isCycle h⟩
  · rintro ⟨cs, h⟩
    exact ⟨M.expandCycle cs, M.expandCycle_isCycle h⟩

end FiniteTapeMachineCompiler

/-! ## 2. Appendix A 12-State PCP Verifier -/

section PCPVerifierMachine

def pcpValid (P : BinaryPCPInstance) : Prop :=
  ∀ p ∈ P, p.1 ≠ [] ∧ p.2 ≠ []

instance instDecidablePcpValid (P : BinaryPCPInstance) : Decidable (pcpValid P) :=
  inferInstanceAs (Decidable (∀ p ∈ P, p.1 ≠ [] ∧ p.2 ≠ []))

inductive PCPTape (P : BinaryPCPInstance) : Type where
  | L : PCPTape P
  | R : PCPTape P
  | tile : (i : Fin P.length) → Fin ((P[i]).1.length + 1) → Fin ((P[i]).2.length + 1) → PCPTape P
  deriving DecidableEq

def pcpTapeToSum (P : BinaryPCPInstance) :
    PCPTape P →
      Option (Option (Σ i : Fin P.length, Fin ((P[i]).1.length + 1) × Fin ((P[i]).2.length + 1)))
  | .L => none
  | .R => some none
  | .tile i u v => some (some ⟨i, u, v⟩)

def sumToPcpTape (P : BinaryPCPInstance) :
    Option (Option (Σ i : Fin P.length, Fin ((P[i]).1.length + 1) × Fin ((P[i]).2.length + 1))) →
      PCPTape P
  | none => .L
  | some none => .R
  | some (some ⟨i, u, v⟩) => .tile i u v

def pcpTapeEquiv (P : BinaryPCPInstance) :
    PCPTape P ≃
      Option (Option (Σ i : Fin P.length, Fin ((P[i]).1.length + 1) × Fin ((P[i]).2.length + 1))) where
  toFun := pcpTapeToSum P
  invFun := sumToPcpTape P
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with _ | _ | ⟨i, u, v⟩ <;> rfl

noncomputable instance instFintypePCPTape (P : BinaryPCPInstance) : Fintype (PCPTape P) :=
  Fintype.ofEquiv _ (pcpTapeEquiv P).symm

inductive PCPState : Type where
  | start
  | first
  | validate
  | rewindTop
  | top
  | rewindBottom (c : Bool)
  | bottom (c : Bool)
  | rewindEnd
  | endState
  | reset
  deriving DecidableEq

def pcpStateToFin : PCPState → Fin 12
  | .start => 0
  | .first => 1
  | .validate => 2
  | .rewindTop => 3
  | .top => 4
  | .rewindBottom false => 5
  | .rewindBottom true => 6
  | .bottom false => 7
  | .bottom true => 8
  | .rewindEnd => 9
  | .endState => 10
  | .reset => 11

def finToPcpState : Fin 12 → PCPState
  | 0 => .start
  | 1 => .first
  | 2 => .validate
  | 3 => .rewindTop
  | 4 => .top
  | 5 => .rewindBottom false
  | 6 => .rewindBottom true
  | 7 => .bottom false
  | 8 => .bottom true
  | 9 => .rewindEnd
  | 10 => .endState
  | 11 => .reset

def pcpStateEquiv : PCPState ≃ Fin 12 where
  toFun := pcpStateToFin
  invFun := finToPcpState
  left_inv x := by rcases x with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> first | rfl | (cases ‹Bool› <;> rfl)
  right_inv i := by fin_cases i <;> rfl

instance instFintypePCPState : Fintype PCPState :=
  Fintype.ofEquiv (Fin 12) pcpStateEquiv.symm

def pcpStep (P : BinaryPCPInstance) (q : PCPState) (s : PCPTape P) :
    Option (PCPState × PCPTape P × TMDir) :=
  if ¬ pcpValid P then none
  else match q, s with
  | .start, .L => some (.first, .L, .right)
  | .first, .tile i u v =>
    if u.1 = 0 ∧ v.1 = 0 then some (.validate, .tile i u v, .right) else none
  | .validate, .tile i u v =>
    if u.1 = 0 ∧ v.1 = 0 then some (.validate, .tile i u v, .right) else none
  | .validate, .R => some (.rewindTop, .R, .left)
  | .rewindTop, .tile i u v => some (.rewindTop, .tile i u v, .left)
  | .rewindTop, .L => some (.top, .L, .right)
  | .top, .tile i u v =>
    if h : u.1 < (P[i]).1.length then
      some (.rewindBottom ((P[i]).1[u.1]'h), .tile i ⟨u.1 + 1, by omega⟩ v, .left)
    else
      some (.top, .tile i u v, .right)
  | .top, .R => some (.rewindEnd, .R, .left)
  | .rewindBottom c, .tile i u v => some (.rewindBottom c, .tile i u v, .left)
  | .rewindBottom c, .L => some (.bottom c, .L, .right)
  | .bottom c, .tile i u v =>
    if h : v.1 < (P[i]).2.length then
      if (P[i]).2[v.1]'h = c then
        some (.rewindTop, .tile i u ⟨v.1 + 1, by omega⟩, .left)
      else none
    else
      some (.bottom c, .tile i u v, .right)
  | .rewindEnd, .tile i u v => some (.rewindEnd, .tile i u v, .left)
  | .rewindEnd, .L => some (.endState, .L, .right)
  | .endState, .tile i u v =>
    if v.1 = (P[i]).2.length then some (.endState, .tile i u v, .right) else none
  | .endState, .R => some (.reset, .R, .left)
  | .reset, .tile i _ _ => some (.reset, .tile i 0 0, .left)
  | .reset, .L => some (.start, .L, .stay)
  | _, _ => none

def pcpMachine (K : Type*) [Field K] (P : BinaryPCPInstance) :
    FiniteTapeMachine (PCPTape P) PCPState K 1 where
  step := pcpStep P
  weight _ _ := 1
  weight_inv _ _ := by simp

noncomputable def pcpWRS (K : Type*) [Field K] (P : BinaryPCPInstance) :
    WeightedRewriteSystem K (PCPTape P) (PCPState ⊕ PCPState) (FTMRuleIdx (pcpMachine K P)) 1 :=
  (pcpMachine K P).toWRS

lemma pcpWRS_weight_eq_one (K : Type*) [Field K] (P : BinaryPCPInstance)
    (ρ : FTMRuleIdx (pcpMachine K P)) :
    (pcpWRS K P).weight ρ = 1 := by
  rcases ρ with ⟨⟨q, β⟩, h⟩ | ⟨q, α⟩ <;> rfl

lemma pcpWRS_outdegLeOne (K : Type*) [Field K] (P : BinaryPCPInstance) :
    (pcpWRS K P).outdegLeOne :=
  (pcpMachine K P).toWRS_outdegLeOne

lemma pcpWRS_oneCellAcyclic (K : Type*) [Field K] (P : BinaryPCPInstance) :
    (pcpWRS K P).OneCellAcyclic := by
  apply (pcpMachine K P).toWRS_oneCellAcyclic_of_no_stay_cycle
  rintro ⟨cs, hne, hchain⟩
  have hmem := List.forall_iff_forall_mem.mp hchain
  have hpos : 0 < cs.length := List.length_pos_of_ne_nil hne
  have h0_mem : (cs[0], (cs.tail ++ [cs.head hne])[0]'(by
      rw [List.length_append, List.length_tail, List.length_singleton]; omega)) ∈
      cs.zip (cs.tail ++ [cs.head hne]) := by
    have hi : 0 < (cs.zip (cs.tail ++ [cs.head hne])).length := by
      rw [List.length_zip, List.length_append, List.length_tail, List.length_singleton]; omega
    simpa [List.getElem_zip] using List.getElem_mem hi
  obtain ⟨q₁, β₁, hstay₁, heq₁⟩ := hmem _ h0_mem
  have hstay_spec : ∀ q s q' s', pcpStep P q s = some (q', s', .stay) →
      q = .reset ∧ s = .L ∧ q' = .start ∧ s' = .L := by
    intro q s q' s' h
    dsimp only [pcpStep] at h
    split_ifs at h with hval
    cases q <;> cases s <;> simp only at h
    all_goals try (split_ifs at h <;> simp at h)
    all_goals try (simp at h; done)
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨rfl, rfl, h.1.symm, h.2.1.symm⟩
  have hstay₁' : pcpStep P (cs[0]).1 (cs[0]).2 =
      some (((cs.tail ++ [cs.head hne])[0]'(by
        rw [List.length_append, List.length_tail, List.length_singleton]; omega)).1,
        ((cs.tail ++ [cs.head hne])[0]'(by
          rw [List.length_append, List.length_tail, List.length_singleton]; omega)).2, .stay) := by
    have hq_eq : q₁ = ((cs.tail ++ [cs.head hne])[0]'(by
        rw [List.length_append, List.length_tail, List.length_singleton]; omega)).1 :=
      (congrArg Prod.fst heq₁).symm
    have hβ_eq : β₁ = ((cs.tail ++ [cs.head hne])[0]'(by
        rw [List.length_append, List.length_tail, List.length_singleton]; omega)).2 :=
      (congrArg Prod.snd heq₁).symm
    rw [← hq_eq, ← hβ_eq]
    exact hstay₁
  obtain ⟨hq0, hs0, hq1, hs1⟩ := hstay_spec _ _ _ _ hstay₁'
  have h1_mem : (cs[1 % cs.length]'(Nat.mod_lt _ hpos),
      (cs.tail ++ [cs.head hne])[1 % cs.length]'(by
        rw [List.length_append, List.length_tail, List.length_singleton]
        have := Nat.mod_lt 1 hpos; omega)) ∈
      cs.zip (cs.tail ++ [cs.head hne]) := by
    have hi : 1 % cs.length < (cs.zip (cs.tail ++ [cs.head hne])).length := by
      rw [List.length_zip, List.length_append, List.length_tail, List.length_singleton]
      have := Nat.mod_lt 1 hpos; omega
    simpa [List.getElem_zip] using List.getElem_mem hi
  obtain ⟨q₂, β₂, hstay₂, _⟩ := hmem _ h1_mem
  have hcs1 : cs[1 % cs.length]'(Nat.mod_lt _ hpos) = (.start, .L) := by
    rcases Nat.lt_or_ge 1 cs.length with hlt | hge
    · have hm : 1 % cs.length = 1 := Nat.mod_eq_of_lt hlt
      have ht : 0 < cs.tail.length := by rw [List.length_tail]; omega
      have h0_eq : (cs.tail ++ [cs.head hne])[0]'(by
          rw [List.length_append, List.length_tail, List.length_singleton]; omega) =
          cs[1]'(by omega) := by
        rw [List.getElem_append_left ht, List.getElem_tail]
      simp only [hm]
      rw [← h0_eq]
      exact Prod.ext hq1 hs1
    · have hlen1 : cs.length = 1 := by omega
      have hm : 1 % cs.length = 0 := by rw [hlen1, Nat.mod_self]
      have hge0 : cs.tail.length ≤ 0 := by rw [List.length_tail, hlen1]
      have h0_eq : (cs.tail ++ [cs.head hne])[0]'(by
          rw [List.length_append, List.length_tail, List.length_singleton]; omega) =
          cs[0]'hpos := by
        rw [List.getElem_append_right hge0]
        simp [List.length_tail, hlen1, List.head_eq_getElem]
      simp only [hm]
      rw [← h0_eq]
      exact Prod.ext hq1 hs1
  dsimp only [pcpMachine] at hstay₂
  rw [hcs1] at hstay₂
  obtain ⟨habs, _⟩ := hstay_spec _ _ _ _ hstay₂
  cases habs

/-! #### Deterministic Runs, Sweeps, Soundness, and Completeness for `pcpMachine` -/

def FiniteTapeMachine.runCfg {Alph Q : Type} [Fintype Alph] [Fintype Q]
    [DecidableEq Alph] [DecidableEq Q] {K : Type*} [Field K] {r : ℕ}
    (M : FiniteTapeMachine Alph Q K r) : ℕ → FTMCfg Alph Q → Option (FTMCfg Alph Q)
  | 0, c => some c
  | n + 1, c => (M.runCfg n c).bind M.stepCfg

lemma FiniteTapeMachine.runCfg_add {Alph Q : Type} [Fintype Alph] [Fintype Q]
    [DecidableEq Alph] [DecidableEq Q] {K : Type*} [Field K] {r : ℕ}
    (M : FiniteTapeMachine Alph Q K r) (a b : ℕ) (c : FTMCfg Alph Q) :
    M.runCfg (a + b) c = (M.runCfg a c).bind (M.runCfg b) := by
  induction b with
  | zero => simp [FiniteTapeMachine.runCfg]
  | succ b ih =>
    rw [← Nat.add_assoc, FiniteTapeMachine.runCfg, ih]
    cases M.runCfg a c with
    | none => rfl
    | some c' => rfl

lemma FiniteTapeMachine.runCfg_one {Alph Q : Type} [Fintype Alph] [Fintype Q]
    [DecidableEq Alph] [DecidableEq Q] {K : Type*} [Field K] {r : ℕ}
    (M : FiniteTapeMachine Alph Q K r) (c : FTMCfg Alph Q) :
    M.runCfg 1 c = M.stepCfg c := rfl

lemma FiniteTapeMachine.runCfg_isCycle {Alph Q : Type} [Fintype Alph] [Fintype Q]
    [DecidableEq Alph] [DecidableEq Q] {K : Type*} [Field K] {r : ℕ}
    (M : FiniteTapeMachine Alph Q K r) {cs : List (FTMCfg Alph Q)} (hcs : M.IsCycle cs)
    (t : ℕ) :
    M.runCfg t (cs[0]'(List.length_pos_of_ne_nil hcs.1)) =
      some (cs[t % cs.length]'(Nat.mod_lt _ (List.length_pos_of_ne_nil hcs.1))) := by
  have hpos := List.length_pos_of_ne_nil hcs.1
  have hstep_at : ∀ i (hi : i < cs.length),
      M.stepCfg (cs[i]'hi) = some (cs[(i + 1) % cs.length]'(Nat.mod_lt _ hpos)) := by
    intro i hi
    have hmem := List.forall_iff_forall_mem.mp hcs.2
    have hi_zip : i < (cs.zip (cs.tail ++ [cs.head hcs.1])).length := by
      rw [List.length_zip, List.length_append, List.length_tail, List.length_singleton]; omega
    have hz := hmem _ (List.getElem_mem hi_zip)
    rw [List.getElem_zip] at hz
    by_cases hlt1 : i + 1 < cs.length
    · have ht : i < cs.tail.length := by rw [List.length_tail]; omega
      rw [List.getElem_append_left ht, List.getElem_tail] at hz
      simpa [Nat.mod_eq_of_lt hlt1] using hz
    · have heq : i = cs.length - 1 := by omega
      have hge : cs.tail.length ≤ i := by rw [List.length_tail]; omega
      rw [List.getElem_append_right hge] at hz
      have hidx : i - cs.tail.length = 0 := by rw [List.length_tail]; omega
      simp only [hidx, List.getElem_singleton, List.head_eq_getElem] at hz
      have hm : (i + 1) % cs.length = 0 := by rw [heq, Nat.sub_add_cancel hpos, Nat.mod_self]
      simpa [hm] using hz
  induction t with
  | zero => simp [FiniteTapeMachine.runCfg]
  | succ t ih =>
    rw [FiniteTapeMachine.runCfg, ih, Option.bind_some]
    have h1 := hstep_at (t % cs.length) (Nat.mod_lt _ hpos)
    have hm : (t % cs.length + 1) % cs.length = (t + 1) % cs.length := by
      simp [Nat.add_mod]
    simpa [hm] using h1

private abbrev PCPBlockEntry (P : BinaryPCPInstance) : Type :=
  Σ i : Fin P.length, Fin ((P[i]).1.length + 1) × Fin ((P[i]).2.length + 1)

private def entrySym {P : BinaryPCPInstance} (e : PCPBlockEntry P) : PCPTape P :=
  .tile e.1 e.2.1 e.2.2

private def entryZero {P : BinaryPCPInstance} (i : Fin P.length) : PCPBlockEntry P :=
  ⟨i, 0, 0⟩

private def entryRemTop {P : BinaryPCPInstance} (e : PCPBlockEntry P) : List Bool :=
  (P[e.1]).1.drop e.2.1.1

private def entryRemBot {P : BinaryPCPInstance} (e : PCPBlockEntry P) : List Bool :=
  (P[e.1]).2.drop e.2.2.1

private def blockTape {P : BinaryPCPInstance} (ts : List (PCPBlockEntry P)) : List (PCPTape P) :=
  ts.map entrySym

private def remTop {P : BinaryPCPInstance} (ts : List (PCPBlockEntry P)) : List Bool :=
  ts.flatMap entryRemTop

private def remBot {P : BinaryPCPInstance} (ts : List (PCPBlockEntry P)) : List Bool :=
  ts.flatMap entryRemBot

private def idxsOf {P : BinaryPCPInstance} (ts : List (PCPBlockEntry P)) : List (Fin P.length) :=
  ts.map Sigma.fst

private lemma list_dropLast_map {α β : Type*} (f : α → β) (l : List α) :
    (l.map f).dropLast = l.dropLast.map f := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => simp
    | cons y ys => simp

private lemma list_getLast_map {α β : Type*} (f : α → β) (l : List α) (h : l ≠ []) :
    (l.map f).getLast (by simp [h]) = f (l.getLast h) := by
  induction l with
  | nil => exact (h rfl).elim
  | cons x xs ih =>
    cases xs with
    | nil => simp
    | cons y ys =>
      simp only [List.map_cons, List.getLast_cons (List.cons_ne_nil y ys)]
      exact ih (List.cons_ne_nil y ys)

private lemma pcpStepCfg_eq {K : Type*} [Field K] {P : BinaryPCPInstance}
    (u : List (PCPTape P)) (q : PCPState) (β : PCPTape P) (v : List (PCPTape P)) :
    (pcpMachine K P).stepCfg ⟨u, q, β :: v⟩ =
      match pcpStep P q β with
      | none => none
      | some (q', β', .right) => some ⟨u ++ [β'], q', v⟩
      | some (q', β', .stay) => some ⟨u, q', β' :: v⟩
      | some (q', β', .left) =>
        if h : u = [] then none else some ⟨u.dropLast, q', u.getLast h :: β' :: v⟩ := by
  dsimp only [FiniteTapeMachine.stepCfg, pcpMachine]
  cases pcpStep P q β with
  | none => rfl
  | some val =>
    rcases val with ⟨q', β', dir⟩
    cases dir <;> rfl

private lemma pcpStep_rewind_tile (P : BinaryPCPInstance) (hval : pcpValid P)
    (q : PCPState) (hq : q = .rewindTop ∨ (∃ c, q = .rewindBottom c) ∨ q = .rewindEnd)
    (e : PCPBlockEntry P) :
    pcpStep P q (entrySym e) = some (q, entrySym e, .left) := by
  rcases hq with rfl | ⟨c, rfl⟩ | rfl <;>
    simp [pcpStep, hval, entrySym]

private lemma pcpStep_rewind_L (P : BinaryPCPInstance) (hval : pcpValid P)
    (q qNext : PCPState)
    (hq : (q = .rewindTop ∧ qNext = .top) ∨
      (∃ c, q = .rewindBottom c ∧ qNext = .bottom c) ∨
      (q = .rewindEnd ∧ qNext = .endState)) :
    pcpStep P q .L = some (qNext, .L, .right) := by
  rcases hq with ⟨rfl, rfl⟩ | ⟨c, rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp [pcpStep, hval]

private def FiniteTapeMachine.NoStartRun {P : BinaryPCPInstance} {K : Type*} [Field K]
    (M : FiniteTapeMachine (PCPTape P) PCPState K 1)
    (T : ℕ) (c₁ c₂ : FTMCfg (PCPTape P) PCPState) : Prop :=
  M.runCfg T c₁ = some c₂ ∧ ∀ t < T, ∃ ct, M.runCfg t c₁ = some ct ∧ ct.state ≠ .start

private lemma noStartRun_zero {P : BinaryPCPInstance} {K : Type*} [Field K]
    (M : FiniteTapeMachine (PCPTape P) PCPState K 1) (c : FTMCfg (PCPTape P) PCPState) :
    M.NoStartRun 0 c c :=
  ⟨rfl, fun _ ht => (Nat.not_lt_zero _ ht).elim⟩

private lemma noStartRun_step {P : BinaryPCPInstance} {K : Type*} [Field K]
    (M : FiniteTapeMachine (PCPTape P) PCPState K 1) {c₁ c₂ : FTMCfg (PCPTape P) PCPState}
    (hs : M.stepCfg c₁ = some c₂) (hne : c₁.state ≠ .start) :
    M.NoStartRun 1 c₁ c₂ := by
  refine ⟨hs, ?_⟩
  intro t ht
  have ht0 : t = 0 := Nat.lt_one_iff.mp ht
  subst ht0
  exact ⟨c₁, rfl, hne⟩

private lemma noStartRun_trans {P : BinaryPCPInstance} {K : Type*} [Field K]
    (M : FiniteTapeMachine (PCPTape P) PCPState K 1)
    {t₁ t₂ : ℕ} {c₁ c₂ c₃ : FTMCfg (PCPTape P) PCPState}
    (h₁ : M.NoStartRun t₁ c₁ c₂) (h₂ : M.NoStartRun t₂ c₂ c₃) :
    M.NoStartRun (t₁ + t₂) c₁ c₃ := by
  refine ⟨?_, ?_⟩
  · rw [FiniteTapeMachine.runCfg_add, h₁.1, Option.bind_some, h₂.1]
  · intro t ht
    by_cases hlt : t < t₁
    · exact h₁.2 t hlt
    · have hle : t₁ ≤ t := Nat.le_of_not_lt hlt
      have hsub : t = t₁ + (t - t₁) := (Nat.add_sub_cancel' hle).symm
      rw [hsub, FiniteTapeMachine.runCfg_add, h₁.1, Option.bind_some]
      exact h₂.2 (t - t₁) (by omega)

private lemma list_dropLast_append_singleton {α : Type*} (l : List α) (a : α) :
    (l ++ [a]).dropLast = l := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    cases xs with
    | nil => simp
    | cons y ys => simpa using ih

private lemma runCfg_rewind_to_L_aux {K : Type*} [Field K] {P : BinaryPCPInstance}
    (hval : pcpValid P) (q : PCPState)
    (hq : q = .rewindTop ∨ (∃ c, q = .rewindBottom c) ∨ q = .rewindEnd)
    (hq_ne : q ≠ .start)
    (pref : List (PCPTape P)) (ts : List (PCPBlockEntry P))
    (e₀ : PCPBlockEntry P) (suff' : List (PCPTape P)) :
    (pcpMachine K P).NoStartRun (ts.length + 1)
      ⟨pref ++ [.L] ++ blockTape ts, q, entrySym e₀ :: suff'⟩
      ⟨pref, q, .L :: blockTape ts ++ entrySym e₀ :: suff'⟩ := by
  induction ts using List.reverseRecOn generalizing e₀ suff' with
  | nil =>
    have hstep1 : (pcpMachine K P).stepCfg ⟨pref ++ [.L], q, entrySym e₀ :: suff'⟩ =
        some ⟨pref, q, .L :: entrySym e₀ :: suff'⟩ := by
      rw [pcpStepCfg_eq, pcpStep_rewind_tile P hval q hq e₀]
      have hne : pref ++ [.L] ≠ [] := by simp
      simp [hne, List.getLast_append_of_ne_nil]
    simpa [blockTape] using noStartRun_step (pcpMachine K P) hstep1 hq_ne
  | append_singleton ts e ih =>
    have hstep1 : (pcpMachine K P).stepCfg
        ⟨pref ++ [.L] ++ blockTape (ts ++ [e]), q, entrySym e₀ :: suff'⟩ =
        some ⟨pref ++ [.L] ++ blockTape ts, q, entrySym e :: entrySym e₀ :: suff'⟩ := by
      rw [pcpStepCfg_eq, pcpStep_rewind_tile P hval q hq e₀]
      have hne : pref ++ [.L] ++ List.map entrySym ts ++ [entrySym e] ≠ [] := by simp
      simp only [blockTape, List.map_append, List.map_singleton, ← List.append_assoc]
      rw [dite_eq_right hne, list_dropLast_append_singleton]
      simp [List.getLast_append_of_ne_nil]
    have hns1 := noStartRun_step (pcpMachine K P) hstep1 hq_ne
    have hns2 := ih e (entrySym e₀ :: suff')
    have htr := noStartRun_trans (pcpMachine K P) hns1 hns2
    have hlen : 1 + (ts.length + 1) = (ts ++ [e]).length + 1 := by simp; omega
    rw [hlen] at htr
    simpa [blockTape, List.append_assoc] using htr

private lemma noStartRun_rewind_to_L {K : Type*} [Field K] {P : BinaryPCPInstance}
    (hval : pcpValid P) (q qNext : PCPState)
    (hq_tile : q = .rewindTop ∨ (∃ c, q = .rewindBottom c) ∨ q = .rewindEnd)
    (hq_L : (q = .rewindTop ∧ qNext = .top) ∨
      (∃ c, q = .rewindBottom c ∧ qNext = .bottom c) ∨
      (q = .rewindEnd ∧ qNext = .endState))
    (hq_ne : q ≠ .start)
    (pref : List (PCPTape P)) (ts : List (PCPBlockEntry P))
    (e₀ : PCPBlockEntry P) (suff' : List (PCPTape P)) :
    (pcpMachine K P).NoStartRun (ts.length + 2)
      ⟨pref ++ [.L] ++ blockTape ts, q, entrySym e₀ :: suff'⟩
      ⟨pref ++ [.L], qNext, blockTape ts ++ entrySym e₀ :: suff'⟩ := by
  have h1 := runCfg_rewind_to_L_aux (K := K) hval q hq_tile hq_ne pref ts e₀ suff'
  have hstep2 : (pcpMachine K P).stepCfg
      ⟨pref, q, .L :: blockTape ts ++ entrySym e₀ :: suff'⟩ =
      some ⟨pref ++ [.L], qNext, blockTape ts ++ entrySym e₀ :: suff'⟩ := by
    rw [List.cons_append, pcpStepCfg_eq, pcpStep_rewind_L P hval q qNext hq_L]
  have htr := noStartRun_trans (pcpMachine K P) h1 (noStartRun_step (pcpMachine K P) hstep2 hq_ne)
  simpa [Nat.add_assoc] using htr

private lemma noStartRun_validate {K : Type*} [Field K] {P : BinaryPCPInstance}
    (hval : pcpValid P) (pref suff : List (PCPTape P)) (ts : List (PCPBlockEntry P))
    (hzero : ∀ e ∈ ts, e.2.1.1 = 0 ∧ e.2.2.1 = 0) :
    (pcpMachine K P).NoStartRun ts.length
      ⟨pref, .validate, blockTape ts ++ suff⟩
      ⟨pref ++ blockTape ts, .validate, suff⟩ := by
  induction ts generalizing pref with
  | nil => simpa [blockTape] using noStartRun_zero (pcpMachine K P) _
  | cons e ts ih =>
    have he := hzero e List.mem_cons_self
    have hstep1 : (pcpMachine K P).stepCfg
        ⟨pref, .validate, entrySym e :: blockTape ts ++ suff⟩ =
        some ⟨pref ++ [entrySym e], .validate, blockTape ts ++ suff⟩ := by
      simp [FiniteTapeMachine.stepCfg, pcpMachine, pcpStep, hval, entrySym, he.1, he.2]
    have h1 := noStartRun_step (pcpMachine K P) hstep1 (by simp)
    have h2 := ih (pref ++ [entrySym e]) (fun e' he' => hzero e' (List.mem_cons_of_mem _ he'))
    have htr := noStartRun_trans (pcpMachine K P) h1 h2
    have hlen : 1 + ts.length = (e :: ts).length := by simp; omega
    rw [hlen] at htr
    simpa [blockTape, List.append_assoc] using htr

private lemma noStartRun_top_skip {K : Type*} [Field K] {P : BinaryPCPInstance}
    (hval : pcpValid P) (pref suff : List (PCPTape P)) (ts : List (PCPBlockEntry P))
    (hempty : remTop ts = []) :
    (pcpMachine K P).NoStartRun ts.length
      ⟨pref, .top, blockTape ts ++ suff⟩
      ⟨pref ++ blockTape ts, .top, suff⟩ := by
  induction ts generalizing pref with
  | nil => simpa [blockTape] using noStartRun_zero (pcpMachine K P) _
  | cons e ts ih =>
    simp only [remTop, List.flatMap_cons, List.append_eq_nil_iff, entryRemTop,
      List.drop_eq_nil_iff] at hempty
    have hu_eq : ¬ e.2.1.1 < (P[e.1]).1.length := by
      simpa [Fin.getElem_fin] using Nat.not_lt.mpr hempty.1
    have hstep1 : (pcpMachine K P).stepCfg
        ⟨pref, .top, entrySym e :: blockTape ts ++ suff⟩ =
        some ⟨pref ++ [entrySym e], .top, blockTape ts ++ suff⟩ := by
      rw [List.cons_append, pcpStepCfg_eq]
      have hs : pcpStep P .top (entrySym e) = some (.top, entrySym e, .right) := by
        dsimp only [pcpStep]
        rw [ite_eq_right (not_not.mpr hval)]
        simp only [entrySym]
        rw [dite_eq_right hu_eq]
      rw [hs]
    have h1 := noStartRun_step (pcpMachine K P) hstep1 (by simp)
    have h2 := ih (pref ++ [entrySym e]) hempty.2
    have htr := noStartRun_trans (pcpMachine K P) h1 h2
    have hlen : 1 + ts.length = (e :: ts).length := by simp; omega
    rw [hlen] at htr
    simpa [blockTape, List.append_assoc] using htr

private lemma noStartRun_bottom_skip {K : Type*} [Field K] {P : BinaryPCPInstance}
    (hval : pcpValid P) (c : Bool) (pref suff : List (PCPTape P)) (ts : List (PCPBlockEntry P))
    (hempty : remBot ts = []) :
    (pcpMachine K P).NoStartRun ts.length
      ⟨pref, .bottom c, blockTape ts ++ suff⟩
      ⟨pref ++ blockTape ts, .bottom c, suff⟩ := by
  induction ts generalizing pref with
  | nil => simpa [blockTape] using noStartRun_zero (pcpMachine K P) _
  | cons e ts ih =>
    simp only [remBot, List.flatMap_cons, List.append_eq_nil_iff, entryRemBot,
      List.drop_eq_nil_iff] at hempty
    have hv_eq : ¬ e.2.2.1 < (P[e.1]).2.length := by
      simpa [Fin.getElem_fin] using Nat.not_lt.mpr hempty.1
    have hstep1 : (pcpMachine K P).stepCfg
        ⟨pref, .bottom c, entrySym e :: blockTape ts ++ suff⟩ =
        some ⟨pref ++ [entrySym e], .bottom c, blockTape ts ++ suff⟩ := by
      rw [List.cons_append, pcpStepCfg_eq]
      have hs : pcpStep P (.bottom c) (entrySym e) = some (.bottom c, entrySym e, .right) := by
        dsimp only [pcpStep]
        rw [ite_eq_right (not_not.mpr hval)]
        simp only [entrySym]
        rw [dite_eq_right hv_eq]
      rw [hs]
    have h1 := noStartRun_step (pcpMachine K P) hstep1 (by simp)
    have h2 := ih (pref ++ [entrySym e]) hempty.2
    have htr := noStartRun_trans (pcpMachine K P) h1 h2
    have hlen : 1 + ts.length = (e :: ts).length := by simp; omega
    rw [hlen] at htr
    simpa [blockTape, List.append_assoc] using htr

private lemma noStartRun_endState_skip {K : Type*} [Field K] {P : BinaryPCPInstance}
    (hval : pcpValid P) (pref suff : List (PCPTape P)) (ts : List (PCPBlockEntry P))
    (hempty : remBot ts = []) :
    (pcpMachine K P).NoStartRun ts.length
      ⟨pref, .endState, blockTape ts ++ suff⟩
      ⟨pref ++ blockTape ts, .endState, suff⟩ := by
  induction ts generalizing pref with
  | nil => simpa [blockTape] using noStartRun_zero (pcpMachine K P) _
  | cons e ts ih =>
    simp only [remBot, List.flatMap_cons, List.append_eq_nil_iff, entryRemBot,
      List.drop_eq_nil_iff] at hempty
    have hv_le : (P[e.1]).2.length ≤ e.2.2.1 := by simpa [Fin.getElem_fin] using hempty.1
    have hv_eq : e.2.2.1 = (P[e.1]).2.length := Nat.le_antisymm (Nat.lt_succ_iff.mp e.2.2.2) hv_le
    have hstep1 : (pcpMachine K P).stepCfg
        ⟨pref, .endState, entrySym e :: blockTape ts ++ suff⟩ =
        some ⟨pref ++ [entrySym e], .endState, blockTape ts ++ suff⟩ := by
      simp [FiniteTapeMachine.stepCfg, pcpMachine, pcpStep, hval, entrySym, hv_eq]
    have h1 := noStartRun_step (pcpMachine K P) hstep1 (by simp)
    have h2 := ih (pref ++ [entrySym e]) hempty.2
    have htr := noStartRun_trans (pcpMachine K P) h1 h2
    have hlen : 1 + ts.length = (e :: ts).length := by simp; omega
    rw [hlen] at htr
    simpa [blockTape, List.append_assoc] using htr

private lemma noStartRun_reset_to_L {K : Type*} [Field K] {P : BinaryPCPInstance}
    (hval : pcpValid P) (pref : List (PCPTape P))
    (ts : List (PCPBlockEntry P)) (e₀ : PCPBlockEntry P) (suff' : List (PCPTape P)) :
    (pcpMachine K P).NoStartRun (ts.length + 1)
      ⟨pref ++ [.L] ++ blockTape ts, .reset, entrySym e₀ :: suff'⟩
      ⟨pref, .reset, .L :: blockTape ((ts ++ [e₀]).map (fun e => entryZero e.1)) ++ suff'⟩ := by
  induction ts using List.reverseRecOn generalizing e₀ suff' with
  | nil =>
    have hstep1 : (pcpMachine K P).stepCfg ⟨pref ++ [.L], .reset, entrySym e₀ :: suff'⟩ =
        some ⟨pref, .reset, .L :: entrySym (entryZero e₀.1) :: suff'⟩ := by
      rw [pcpStepCfg_eq]
      have hne : pref ++ [.L] ≠ [] := by simp
      simp [pcpStep, hval, entrySym, entryZero, hne, List.getLast_append_of_ne_nil]
    simpa [blockTape] using noStartRun_step (pcpMachine K P) hstep1 (by simp)
  | append_singleton ts e ih =>
    have hstep1 : (pcpMachine K P).stepCfg
        ⟨pref ++ [.L] ++ blockTape (ts ++ [e]), .reset, entrySym e₀ :: suff'⟩ =
        some ⟨pref ++ [.L] ++ blockTape ts, .reset,
          entrySym e :: entrySym (entryZero e₀.1) :: suff'⟩ := by
      rw [pcpStepCfg_eq]
      have hne : pref ++ [.L] ++ List.map entrySym ts ++ [entrySym e] ≠ [] := by simp
      have hs : pcpStep P .reset (entrySym e₀) = some (.reset, entrySym (entryZero e₀.1), .left) := by
        simp [pcpStep, hval, entrySym, entryZero]
      rw [hs]
      simp only [blockTape, List.map_append, List.map_singleton, ← List.append_assoc]
      rw [dite_eq_right hne, list_dropLast_append_singleton]
      simp [List.getLast_append_of_ne_nil]
    have h1 := noStartRun_step (pcpMachine K P) hstep1 (by simp)
    have h2 := ih e (entrySym (entryZero e₀.1) :: suff')
    have htr := noStartRun_trans (pcpMachine K P) h1 h2
    have hlen : 1 + (ts.length + 1) = (ts ++ [e]).length + 1 := by simp; omega
    rw [hlen] at htr
    simpa [blockTape, List.append_assoc] using htr

private lemma split_first_remTop {P : BinaryPCPInstance} (ts : List (PCPBlockEntry P))
    (hne : remTop ts ≠ []) :
    ∃ ts₁ e ts₂, ts = ts₁ ++ e :: ts₂ ∧ remTop ts₁ = [] ∧
      ∃ h : e.2.1.1 < (P[e.1]).1.length,
        remTop ts = (P[e.1]).1[e.2.1.1]'h ::
          remTop ((ts₁ : List (PCPBlockEntry P)) ++
            (⟨e.1, (⟨e.2.1.1 + 1, Nat.succ_lt_succ h⟩, e.2.2)⟩ : PCPBlockEntry P) :: ts₂) := by
  induction ts with
  | nil => simp [remTop] at hne
  | cons e₀ ts ih =>
    by_cases hlt : e₀.2.1.1 < (P[e₀.1]).1.length
    · refine ⟨[], e₀, ts, rfl, by simp [remTop], hlt, ?_⟩
      simp only [remTop, List.flatMap_cons, entryRemTop, List.nil_append]
      rw [List.drop_eq_getElem_cons hlt, List.cons_append]
    · have hemp₀ : entryRemTop e₀ = [] := by
        rw [entryRemTop, List.drop_eq_nil_iff]
        simpa [Fin.getElem_fin] using Nat.le_of_not_lt hlt
      have hne' : remTop ts ≠ [] := by
        simpa [remTop, List.flatMap_cons, hemp₀] using hne
      obtain ⟨ts₁, e, ts₂, rfl, h1, hlt_e, heq⟩ := ih hne'
      refine ⟨e₀ :: ts₁, e, ts₂, rfl, ?_, hlt_e, ?_⟩
      · simpa [remTop, List.flatMap_cons, hemp₀] using h1
      · simp only [remTop, List.flatMap_cons, hemp₀, List.nil_append, List.cons_append]
        simpa [remTop, Fin.getElem_fin] using heq

private lemma split_first_remBot {P : BinaryPCPInstance} (ts : List (PCPBlockEntry P))
    (hne : remBot ts ≠ []) :
    ∃ ts₁ e ts₂, ts = ts₁ ++ e :: ts₂ ∧ remBot ts₁ = [] ∧
      ∃ h : e.2.2.1 < (P[e.1]).2.length,
        remBot ts = (P[e.1]).2[e.2.2.1]'h ::
          remBot ((ts₁ : List (PCPBlockEntry P)) ++
            (⟨e.1, (e.2.1, ⟨e.2.2.1 + 1, Nat.succ_lt_succ h⟩)⟩ : PCPBlockEntry P) :: ts₂) := by
  induction ts with
  | nil => simp [remBot] at hne
  | cons e₀ ts ih =>
    by_cases hlt : e₀.2.2.1 < (P[e₀.1]).2.length
    · refine ⟨[], e₀, ts, rfl, by simp [remBot], hlt, ?_⟩
      simp only [remBot, List.flatMap_cons, entryRemBot, List.nil_append]
      rw [List.drop_eq_getElem_cons hlt, List.cons_append]
    · have hemp₀ : entryRemBot e₀ = [] := by
        rw [entryRemBot, List.drop_eq_nil_iff]
        simpa [Fin.getElem_fin] using Nat.le_of_not_lt hlt
      have hne' : remBot ts ≠ [] := by
        simpa [remBot, List.flatMap_cons, hemp₀] using hne
      obtain ⟨ts₁, e, ts₂, rfl, h1, hlt_e, heq⟩ := ih hne'
      refine ⟨e₀ :: ts₁, e, ts₂, rfl, ?_, hlt_e, ?_⟩
      · simpa [remBot, List.flatMap_cons, hemp₀] using h1
      · simp only [remBot, List.flatMap_cons, hemp₀, List.nil_append, List.cons_append]
        simpa [remBot, Fin.getElem_fin] using heq

/-! #### Soundness: Any cycle in `pcpMachine` implies `HasBinaryPCPSolution P` -/

private def tapeCellPot {P : BinaryPCPInstance} : PCPTape P → ℕ
  | .L => 0
  | .R => 0
  | .tile _ u v => u.1 + v.1

private def cfgPot {P : BinaryPCPInstance} (c : FTMCfg (PCPTape P) PCPState) : ℕ :=
  ((c.left ++ c.right).map tapeCellPot).sum

private def statePhase : PCPState → ℕ
  | .start => 0
  | .first => 1
  | .validate => 2
  | .rewindTop => 3
  | .top => 4
  | .rewindEnd => 5
  | .endState => 6
  | .rewindBottom _ => 7
  | .bottom _ => 8
  | .reset => 9

private lemma validate_extract {K : Type*} [Field K] {P : BinaryPCPInstance}
    (hval : pcpValid P) (u₀ v : List (PCPTape P))
    (hall : ∀ k : ℕ, ((pcpMachine K P).runCfg k ⟨u₀, .validate, v⟩).isSome) :
    ∃ (ts : List (PCPBlockEntry P)) (tail : List (PCPTape P)),
      v = blockTape ts ++ .R :: tail ∧
      (∀ e ∈ ts, e.2.1.1 = 0 ∧ e.2.2.1 = 0) := by
  induction v generalizing u₀ with
  | nil =>
    have h1 := hall 1
    simp [FiniteTapeMachine.runCfg, FiniteTapeMachine.stepCfg] at h1
  | cons s v ih =>
    have h1 := hall 1
    rw [FiniteTapeMachine.runCfg_one, pcpStepCfg_eq] at h1
    cases s with
    | L => simp [pcpStep, hval] at h1
    | R =>
      exact ⟨[], v, rfl, by simp⟩
    | tile i u_i v_i =>
      dsimp only [pcpStep] at h1
      simp only [hval, not_true_eq_false, ↓reduceIte] at h1
      by_cases huv : u_i.1 = 0 ∧ v_i.1 = 0
      · have hall' : ∀ k, ((pcpMachine K P).runCfg k ⟨u₀ ++ [.tile i u_i v_i], .validate, v⟩).isSome := by
          intro k
          have hk := hall (k + 1)
          rw [Nat.add_comm k 1, FiniteTapeMachine.runCfg_add, FiniteTapeMachine.runCfg_one,
            pcpStepCfg_eq] at hk
          simpa [pcpStep, hval, huv] using hk
        obtain ⟨ts, tail, hv, hzeros⟩ := ih (u₀ ++ [.tile i u_i v_i]) hall'
        refine ⟨⟨i, u_i, v_i⟩ :: ts, tail, ?_, ?_⟩
        · simp [blockTape, entrySym, hv]
        · intro e he
          rcases List.mem_cons.mp he with rfl | he'
          · exact huv
          · exact hzeros e he'
      · have huv' : ¬ (u_i = 0 ∧ v_i = 0) :=
          fun h => huv ⟨congrArg Fin.val h.1, congrArg Fin.val h.2⟩
        simp [huv'] at h1

private lemma top_sound {K : Type*} [Field K] {P : BinaryPCPInstance}
    (hval : pcpValid P) (u₀ : List (PCPTape P)) (tail : List (PCPTape P)) :
    ∀ (n : ℕ) (ts : List (PCPBlockEntry P)), (remTop ts).length = n →
      (∀ k : ℕ, ((pcpMachine K P).runCfg k
        ⟨u₀ ++ [.L], .top, blockTape ts ++ .R :: tail⟩).isSome) →
      remTop ts = remBot ts := by
  intro n
  induction n with
  | zero =>
    intro ts hlen hall
    have hemp_top : remTop ts = [] := List.length_eq_zero_iff.mp hlen
    have hskip := noStartRun_top_skip (K := K) hval (u₀ ++ [.L]) (.R :: tail) ts hemp_top
    have hall_R : ∀ k, ((pcpMachine K P).runCfg k
        ⟨u₀ ++ [.L] ++ blockTape ts, .top, .R :: tail⟩).isSome := by
      intro k
      have hk := hall (ts.length + k)
      rw [FiniteTapeMachine.runCfg_add, hskip.1, Option.bind_some] at hk
      exact hk
    rcases ts with _ | ⟨e₀, ts'⟩
    · simp [remTop, remBot]
    · have hts_ne : (e₀ :: ts') ≠ [] := List.cons_ne_nil _ _
      have hbt_ne : blockTape (e₀ :: ts') ≠ [] := by simp [blockTape]
      have hstepR : (pcpMachine K P).stepCfg
          ⟨u₀ ++ [.L] ++ blockTape (e₀ :: ts'), .top, .R :: tail⟩ =
          some ⟨u₀ ++ [.L] ++ blockTape (e₀ :: ts').dropLast, .rewindEnd,
            entrySym ((e₀ :: ts').getLast hts_ne) :: .R :: tail⟩ := by
        rw [pcpStepCfg_eq]
        have hne : u₀ ++ [.L] ++ blockTape (e₀ :: ts') ≠ [] := by simp
        simp only [pcpStep, hval, not_true_eq_false, ↓reduceIte, hne, ↓reduceDIte,
          Option.some.injEq, FTMCfg.mk.injEq, true_and, List.cons.injEq, and_true]
        refine ⟨?_, ?_⟩
        · rw [List.dropLast_append_of_ne_nil hbt_ne]
          dsimp only [blockTape]
          rw [list_dropLast_map, List.append_assoc]
        · rw [List.getLast_append_of_ne_nil hne hbt_ne]
          exact list_getLast_map entrySym (e₀ :: ts') hts_ne
      have hall_rew : ∀ k, ((pcpMachine K P).runCfg k
          ⟨u₀ ++ [.L] ++ blockTape (e₀ :: ts').dropLast, .rewindEnd,
            entrySym ((e₀ :: ts').getLast hts_ne) :: .R :: tail⟩).isSome := by
        intro k
        have hk := hall_R (1 + k)
        rw [FiniteTapeMachine.runCfg_add, FiniteTapeMachine.runCfg_one, hstepR, Option.bind_some] at hk
        exact hk
      have hrew := noStartRun_rewind_to_L (K := K) hval .rewindEnd .endState
        (Or.inr (Or.inr rfl)) (Or.inr (Or.inr ⟨rfl, rfl⟩)) (by simp)
        u₀ (e₀ :: ts').dropLast ((e₀ :: ts').getLast hts_ne) (.R :: tail)
      have hall_end : ∀ k, ((pcpMachine K P).runCfg k
          ⟨u₀ ++ [.L], .endState, blockTape (e₀ :: ts') ++ .R :: tail⟩).isSome := by
        intro k
        have hk := hall_rew ((e₀ :: ts').dropLast.length + 2 + k)
        rw [FiniteTapeMachine.runCfg_add, hrew.1, Option.bind_some] at hk
        have hrec : (e₀ :: ts').dropLast ++ [(e₀ :: ts').getLast hts_ne] = e₀ :: ts' :=
          List.dropLast_append_getLast hts_ne
        have hbt_rec : blockTape (e₀ :: ts').dropLast ++
            entrySym ((e₀ :: ts').getLast hts_ne) :: .R :: tail =
            blockTape (e₀ :: ts') ++ .R :: tail := by
          conv_rhs => rw [← hrec]
          simp [blockTape, List.append_assoc]
        simpa [hbt_rec, List.append_assoc] using hk
      have hend_empty : ∀ l₁ l₂ : List (PCPBlockEntry P),
          (∀ k, ((pcpMachine K P).runCfg k ⟨u₀ ++ [.L] ++ blockTape l₁, .endState,
            blockTape l₂ ++ .R :: tail⟩).isSome) →
          remBot l₂ = [] := by
        intro l₁ l₂ hl
        induction l₂ generalizing l₁ with
        | nil => simp [remBot]
        | cons e l₂' ih2 =>
          have h1 := hl 1
          rw [FiniteTapeMachine.runCfg_one] at h1
          simp only [blockTape, List.map_cons, List.cons_append] at h1
          rw [pcpStepCfg_eq] at h1
          dsimp only [pcpStep] at h1
          simp only [hval, not_true_eq_false, ↓reduceIte, entrySym] at h1
          by_cases hv : e.2.2.1 = (P[e.1]).2.length
          · have hnext : ∀ k, ((pcpMachine K P).runCfg k
                ⟨u₀ ++ [.L] ++ blockTape (l₁ ++ [e]), .endState, blockTape l₂' ++ .R :: tail⟩).isSome := by
              intro k
              have hk := hl (k + 1)
              rw [Nat.add_comm k 1, FiniteTapeMachine.runCfg_add, FiniteTapeMachine.runCfg_one] at hk
              simp only [blockTape, List.map_cons, List.cons_append] at hk
              rw [pcpStepCfg_eq] at hk
              simpa [pcpStep, hval, entrySym, hv, blockTape, List.append_assoc] using hk
            have hb2 := ih2 (l₁ ++ [e]) hnext
            simp only [remBot, List.flatMap_cons, entryRemBot]
            rw [List.drop_eq_nil_iff.mpr (by simpa [Fin.getElem_fin] using hv.ge)]
            simpa [remBot] using hb2
          · have hv' : e.2.2.1 ≠ (P[(e.1 : ℕ)]).2.length := by
              simpa [Fin.getElem_fin] using hv
            simp [Fin.getElem_fin, hv'] at h1
      have hemp_bot := hend_empty [] (e₀ :: ts') (by simpa [blockTape] using hall_end)
      rw [hemp_top, hemp_bot]
  | succ n ih =>
    intro ts hlen hall
    have hne_top : remTop ts ≠ [] := by
      intro h0
      rw [h0, List.length_nil] at hlen
      omega
    obtain ⟨ts₁, e, ts₂, rfl, hemp₁, hlt_u, hrem_top⟩ := split_first_remTop ts hne_top
    let c := (P[e.1]).1[e.2.1.1]'hlt_u
    let e' : PCPBlockEntry P := ⟨e.1, (⟨e.2.1.1 + 1, Nat.succ_lt_succ hlt_u⟩, e.2.2)⟩
    let ts' := ts₁ ++ e' :: ts₂
    have hlen' : (remTop ts').length = n := by
      dsimp only [ts', e']
      rw [hrem_top, List.length_cons] at hlen
      omega
    have hskip₁ := noStartRun_top_skip (K := K) hval (u₀ ++ [.L])
      (entrySym e :: blockTape ts₂ ++ .R :: tail) ts₁ hemp₁
    have hall_e : ∀ k, ((pcpMachine K P).runCfg k
        ⟨u₀ ++ [.L] ++ blockTape ts₁, .top, entrySym e :: blockTape ts₂ ++ .R :: tail⟩).isSome := by
      intro k
      have hk := hall (ts₁.length + k)
      rw [FiniteTapeMachine.runCfg_add] at hk
      have hsrc : (⟨u₀ ++ [.L], .top, blockTape (ts₁ ++ e :: ts₂) ++ .R :: tail⟩ :
            FTMCfg (PCPTape P) PCPState) =
          ⟨u₀ ++ [.L], .top, blockTape ts₁ ++ (entrySym e :: blockTape ts₂ ++ .R :: tail)⟩ := by
        simp [blockTape, List.append_assoc]
      rw [hsrc, hskip₁.1, Option.bind_some] at hk
      exact hk
    have hall_bot : ∀ k, ((pcpMachine K P).runCfg k
        ⟨u₀ ++ [.L], .bottom c, blockTape ts' ++ .R :: tail⟩).isSome := by
      by_cases hts₁ : ts₁ = []
      · subst hts₁
        have hlt_u' : e.2.1.1 < (P[e.1.1]).1.length := by simpa [Fin.getElem_fin] using hlt_u
        have hstep_top₀ : (pcpMachine K P).stepCfg
            ⟨u₀ ++ [.L], .top, entrySym e :: blockTape ts₂ ++ .R :: tail⟩ =
            some ⟨u₀, .rewindBottom c, .L :: entrySym e' :: (blockTape ts₂ ++ .R :: tail)⟩ := by
          rw [show entrySym e :: blockTape ts₂ ++ .R :: tail =
              entrySym e :: (blockTape ts₂ ++ .R :: tail) from rfl, pcpStepCfg_eq]
          have hne_l : u₀ ++ [.L] ≠ [] := by simp
          simp [pcpStep, hval, entrySym, hlt_u', hne_l,
            List.getLast_append_of_ne_nil hne_l (List.cons_ne_nil _ _), c, e', Fin.getElem_fin]
        have hstep_L : (pcpMachine K P).stepCfg
            ⟨u₀, .rewindBottom c, .L :: entrySym e' :: (blockTape ts₂ ++ .R :: tail)⟩ =
            some ⟨u₀ ++ [.L], .bottom c, entrySym e' :: (blockTape ts₂ ++ .R :: tail)⟩ := by
          simp [FiniteTapeMachine.stepCfg, pcpMachine, pcpStep, hval]
        intro k
        have hk := hall_e (1 + 1 + k)
        simp only [FiniteTapeMachine.runCfg_add, FiniteTapeMachine.runCfg_one] at hk
        rw [show blockTape [] = [] from rfl, List.append_nil] at hk
        rw [hstep_top₀, Option.bind_some, FiniteTapeMachine.runCfg_one, hstep_L, Option.bind_some] at hk
        simpa [ts', blockTape, List.cons_append] using hk
      · have hne_l : u₀ ++ [.L] ++ blockTape ts₁ ≠ [] := by simp
        have hbt : blockTape ts₁ ≠ [] := by simp [blockTape, hts₁]
        have hlt_u' : e.2.1.1 < (P[e.1.1]).1.length := by simpa [Fin.getElem_fin] using hlt_u
        have hstep_top : (pcpMachine K P).stepCfg
            ⟨u₀ ++ [.L] ++ blockTape ts₁, .top, entrySym e :: blockTape ts₂ ++ .R :: tail⟩ =
            some ⟨u₀ ++ [.L] ++ blockTape ts₁.dropLast, .rewindBottom c,
              entrySym (ts₁.getLast hts₁) :: (entrySym e' :: blockTape ts₂ ++ .R :: tail)⟩ := by
          rw [show entrySym e :: blockTape ts₂ ++ .R :: tail =
              entrySym e :: (blockTape ts₂ ++ .R :: tail) from rfl, pcpStepCfg_eq]
          dsimp only [c, e']
          simp only [pcpStep, hval, not_true_eq_false, ↓reduceIte, entrySym, hlt_u', ↓reduceDIte,
            hne_l, Fin.getElem_fin, List.cons_append, Option.some.injEq, FTMCfg.mk.injEq,
            true_and, List.cons.injEq, and_true]
          refine ⟨?_, ?_⟩
          · rw [List.dropLast_append_of_ne_nil hbt]
            dsimp only [blockTape]
            rw [list_dropLast_map]
          · rw [List.getLast_append_of_ne_nil hne_l hbt]
            exact list_getLast_map entrySym ts₁ hts₁
        have hrew := noStartRun_rewind_to_L (K := K) hval (.rewindBottom c) (.bottom c)
          (Or.inr (Or.inl ⟨c, rfl⟩)) (Or.inr (Or.inl ⟨c, rfl, rfl⟩)) (by simp)
          u₀ ts₁.dropLast (ts₁.getLast hts₁) (entrySym e' :: blockTape ts₂ ++ .R :: tail)
        have hrec : ts₁.dropLast ++ [ts₁.getLast hts₁] = ts₁ :=
          List.dropLast_append_getLast hts₁
        intro k
        have hk := hall_e (1 + (ts₁.dropLast.length + 2) + k)
        rw [FiniteTapeMachine.runCfg_add, FiniteTapeMachine.runCfg_add, FiniteTapeMachine.runCfg_one,
          hstep_top, Option.bind_some, hrew.1, Option.bind_some] at hk
        have hbt_eq : blockTape ts₁.dropLast ++ entrySym (ts₁.getLast hts₁) ::
            (entrySym e' :: blockTape ts₂ ++ .R :: tail) =
            blockTape ts' ++ .R :: tail := by
          conv_rhs => rw [show ts' = (ts₁.dropLast ++ [ts₁.getLast hts₁]) ++ e' :: ts₂ by
            rw [hrec]]
          simp [blockTape, List.append_assoc]
        rw [hbt_eq] at hk
        exact hk
    have hbot_scan : ∀ (l₁ l₂ : List (PCPBlockEntry P)),
        (∀ k, ((pcpMachine K P).runCfg k ⟨u₀ ++ [.L] ++ blockTape l₁, .bottom c,
          blockTape l₂ ++ .R :: tail⟩).isSome) →
        ∃ l₁' e₂ l₂', l₂ = l₁' ++ e₂ :: l₂' ∧ remBot l₁' = [] ∧
          ∃ h : e₂.2.2.1 < (P[e₂.1]).2.length, (P[e₂.1]).2[e₂.2.2.1]'h = c ∧
            ∀ k, ((pcpMachine K P).runCfg k ⟨u₀ ++ [.L], .top,
              blockTape (l₁ ++ l₁' ++
                (⟨e₂.1, (e₂.2.1, ⟨e₂.2.2.1 + 1, Nat.succ_lt_succ h⟩)⟩ : PCPBlockEntry P) :: l₂') ++
                .R :: tail⟩).isSome := by
      intro l₁ l₂ hl
      induction l₂ generalizing l₁ with
      | nil =>
        have h1 := hl 1
        rw [FiniteTapeMachine.runCfg_one] at h1
        simp only [blockTape, List.map_nil, List.nil_append] at h1
        rw [pcpStepCfg_eq] at h1
        simp [pcpStep, hval] at h1
      | cons e₂ l₂' ih2 =>
        by_cases hv_lt : e₂.2.2.1 < (P[e₂.1]).2.length
        · have h1 := hl 1
          rw [FiniteTapeMachine.runCfg_one] at h1
          simp only [blockTape, List.map_cons, List.cons_append] at h1
          rw [pcpStepCfg_eq] at h1
          dsimp only [pcpStep] at h1
          simp only [hval, not_true_eq_false, ↓reduceIte, entrySym, hv_lt, ↓reduceDIte] at h1
          by_cases hc : (P[e₂.1]).2[e₂.2.2.1]'hv_lt = c
          · refine ⟨[], e₂, l₂', rfl, by simp [remBot], hv_lt, hc, ?_⟩
            let e₂' : PCPBlockEntry P := ⟨e₂.1, (e₂.2.1, ⟨e₂.2.2.1 + 1, Nat.succ_lt_succ hv_lt⟩)⟩
            have hv_lt' : e₂.2.2.1 < (P[e₂.1.1]).2.length := by simpa [Fin.getElem_fin] using hv_lt
            have hc' : (P[e₂.1.1]).2[e₂.2.2.1]'hv_lt' = c := by simpa [Fin.getElem_fin] using hc
            by_cases hl₁ : l₁ = []
            · subst hl₁
              have hstep_b₀ : (pcpMachine K P).stepCfg
                  ⟨u₀ ++ [.L], .bottom c, entrySym e₂ :: blockTape l₂' ++ .R :: tail⟩ =
                  some ⟨u₀, .rewindTop, .L :: entrySym e₂' :: (blockTape l₂' ++ .R :: tail)⟩ := by
                rw [show entrySym e₂ :: blockTape l₂' ++ .R :: tail =
                    entrySym e₂ :: (blockTape l₂' ++ .R :: tail) from rfl, pcpStepCfg_eq]
                have hne_l : u₀ ++ [.L] ≠ [] := by simp
                simp [pcpStep, hval, entrySym, hv_lt', hc', hne_l,
                  List.getLast_append_of_ne_nil hne_l (List.cons_ne_nil _ _), e₂']
              have hstep_L : (pcpMachine K P).stepCfg
                  ⟨u₀, .rewindTop, .L :: entrySym e₂' :: (blockTape l₂' ++ .R :: tail)⟩ =
                  some ⟨u₀ ++ [.L], .top, entrySym e₂' :: (blockTape l₂' ++ .R :: tail)⟩ := by
                simp [FiniteTapeMachine.stepCfg, pcpMachine, pcpStep, hval]
              intro k
              have hk := hl (1 + 1 + k)
              simp only [FiniteTapeMachine.runCfg_add, FiniteTapeMachine.runCfg_one] at hk
              rw [show blockTape (e₂ :: l₂') = entrySym e₂ :: blockTape l₂' from rfl,
                show blockTape [] = [] from rfl, List.append_nil] at hk
              rw [hstep_b₀, Option.bind_some, FiniteTapeMachine.runCfg_one,
                hstep_L, Option.bind_some] at hk
              simpa [blockTape, e₂', List.cons_append] using hk
            · have hne_l : u₀ ++ [.L] ++ blockTape l₁ ≠ [] := by simp
              have hbt : blockTape l₁ ≠ [] := by simp [blockTape, hl₁]
              have hstep_b : (pcpMachine K P).stepCfg
                  ⟨u₀ ++ [.L] ++ blockTape l₁, .bottom c, entrySym e₂ :: blockTape l₂' ++ .R :: tail⟩ =
                  some ⟨u₀ ++ [.L] ++ blockTape l₁.dropLast, .rewindTop,
                    entrySym (l₁.getLast hl₁) :: (entrySym e₂' :: blockTape l₂' ++ .R :: tail)⟩ := by
                rw [show entrySym e₂ :: blockTape l₂' ++ .R :: tail =
                    entrySym e₂ :: (blockTape l₂' ++ .R :: tail) from rfl, pcpStepCfg_eq]
                dsimp only [e₂']
                simp only [pcpStep, hval, not_true_eq_false, ↓reduceIte, entrySym, hv_lt', ↓reduceDIte,
                  hc', hne_l, Fin.getElem_fin, Option.some.injEq, FTMCfg.mk.injEq, true_and]
                simp only [List.cons_append, List.cons.injEq, and_true]
                refine ⟨?_, ?_⟩
                · rw [List.dropLast_append_of_ne_nil hbt]
                  dsimp only [blockTape]
                  rw [list_dropLast_map]
                · rw [List.getLast_append_of_ne_nil hne_l hbt]
                  exact list_getLast_map entrySym l₁ hl₁
              have hrew := noStartRun_rewind_to_L (K := K) hval .rewindTop .top
                (Or.inl rfl) (Or.inl ⟨rfl, rfl⟩) (by simp)
                u₀ l₁.dropLast (l₁.getLast hl₁) (entrySym e₂' :: blockTape l₂' ++ .R :: tail)
              have hrec : l₁.dropLast ++ [l₁.getLast hl₁] = l₁ :=
                List.dropLast_append_getLast hl₁
              intro k
              have hk := hl (1 + (l₁.dropLast.length + 2) + k)
              rw [FiniteTapeMachine.runCfg_add, FiniteTapeMachine.runCfg_add, FiniteTapeMachine.runCfg_one] at hk
              rw [show blockTape (e₂ :: l₂') = entrySym e₂ :: blockTape l₂' from rfl] at hk
              rw [hstep_b, Option.bind_some, hrew.1, Option.bind_some] at hk
              have hbt_eq : blockTape l₁.dropLast ++ entrySym (l₁.getLast hl₁) ::
                  (entrySym e₂' :: blockTape l₂' ++ .R :: tail) =
                  blockTape (l₁ ++ [] ++ e₂' :: l₂') ++ .R :: tail := by
                rw [List.append_nil]
                conv_rhs => rw [← hrec]
                simp [blockTape, List.append_assoc]
              rw [hbt_eq] at hk
              simpa [e₂'] using hk
          · have hc' : ¬ (P[e₂.1.1]).2[e₂.2.2.1]'hv_lt = c := by simpa [Fin.getElem_fin] using hc
            simp [hc'] at h1
        · have hemp₂ : entryRemBot e₂ = [] := by
            rw [entryRemBot, List.drop_eq_nil_iff]
            exact Nat.le_of_not_lt hv_lt
          have hl_next : ∀ k, ((pcpMachine K P).runCfg k ⟨u₀ ++ [.L] ++ blockTape (l₁ ++ [e₂]),
              .bottom c, blockTape l₂' ++ .R :: tail⟩).isSome := by
            intro k
            have hk := hl (1 + k)
            rw [FiniteTapeMachine.runCfg_add, FiniteTapeMachine.runCfg_one] at hk
            rw [show blockTape (e₂ :: l₂') = entrySym e₂ :: blockTape l₂' from rfl] at hk
            have hstep_skip : (pcpMachine K P).stepCfg
                ⟨u₀ ++ [.L] ++ blockTape l₁, .bottom c, entrySym e₂ :: blockTape l₂' ++ .R :: tail⟩ =
                some ⟨u₀ ++ [.L] ++ blockTape (l₁ ++ [e₂]), .bottom c, blockTape l₂' ++ .R :: tail⟩ := by
              rw [List.cons_append, pcpStepCfg_eq]
              have hs : pcpStep P (.bottom c) (entrySym e₂) = some (.bottom c, entrySym e₂, .right) := by
                dsimp only [pcpStep]
                rw [ite_eq_right (not_not.mpr hval)]
                simp only [entrySym]
                rw [dite_eq_right hv_lt]
              rw [hs]
              simp [blockTape, List.append_assoc]
            rw [hstep_skip, Option.bind_some] at hk
            exact hk
          obtain ⟨l₁', e₃, l₂'', rfl, hemp_l1', hv_lt3, hc3, hall_next⟩ :=
            ih2 (l₁ ++ [e₂]) hl_next
          refine ⟨e₂ :: l₁', e₃, l₂'', rfl, ?_, hv_lt3, hc3, ?_⟩
          · simpa [remBot, List.flatMap_cons, hemp₂] using hemp_l1'
          · simpa [List.append_assoc] using hall_next
    obtain ⟨l₁', e₂, l₂', hts'_eq, hemp_l1', hv_lt, hc_eq, hall''⟩ :=
      hbot_scan [] ts' (by simpa [blockTape] using hall_bot)
    let e₂' : PCPBlockEntry P := ⟨e₂.1, (e₂.2.1, ⟨e₂.2.2.1 + 1, Nat.succ_lt_succ hv_lt⟩)⟩
    let ts'' := l₁' ++ e₂' :: l₂'
    have htop_eq : remTop ts'' = remTop ts' := by
      rw [hts'_eq]
      simp [ts'', remTop, entryRemTop, e₂']
    have hbot_eq : remBot ts' = c :: remBot ts'' := by
      rw [hts'_eq]
      have hflat1 : l₁'.flatMap entryRemBot = [] := hemp_l1'
      simp only [remBot, ts'', List.flatMap_append, List.flatMap_cons, hflat1, List.nil_append,
        entryRemBot, e₂']
      rw [List.drop_eq_getElem_cons hv_lt, hc_eq, List.cons_append]
    have hlen'' : (remTop ts'').length = n := by rw [htop_eq, hlen']
    have hih := ih ts'' hlen'' (by simpa [ts''] using hall'')
    have hbot_ts : remBot (ts₁ ++ e :: ts₂) = remBot ts' := by
      simp [ts', remBot, entryRemBot, e']
    rw [hrem_top, hbot_ts, hbot_eq, ← htop_eq, hih]

theorem pcpMachine_sound {K : Type*} [Field K] {P : BinaryPCPInstance}
    {cs : List (FTMCfg (PCPTape P) PCPState)} (hcs : (pcpMachine K P).IsCycle cs) :
    HasBinaryPCPSolution P := by
  have hpos : 0 < cs.length := List.length_pos_of_ne_nil hcs.1
  let M := pcpMachine K P
  let c : ℕ → FTMCfg (PCPTape P) PCPState := fun t => cs[t % cs.length]'(Nat.mod_lt _ hpos)
  have hrun : ∀ t, M.runCfg t (c 0) = some (c t) := by
    intro t
    simpa [c] using M.runCfg_isCycle hcs t
  have hstep : ∀ t, M.stepCfg (c t) = some (c (t + 1)) := by
    intro t
    have ht1 := hrun (t + 1)
    rw [FiniteTapeMachine.runCfg, hrun t, Option.bind_some] at ht1
    exact ht1
  have hper : ∀ t, c (t + cs.length) = c t := by
    intro t
    simp [c, Nat.add_mod_right]
  have hval : pcpValid P := by
    by_contra hnv
    have h0 := hstep 0
    rcases hc : c 0 with ⟨u, q, _ | ⟨β, v⟩⟩
    · rw [hc] at h0; simp [FiniteTapeMachine.stepCfg] at h0
    · rw [hc] at h0; simp [M, FiniteTapeMachine.stepCfg, pcpMachine, pcpStep, hnv] at h0
  -- Show there exists `t₀` with `state = .start` and `right = .L :: rest`
  have hreach_start : ∃ t₀ rest, (c t₀).state = .start ∧ (c t₀).right = .L :: rest := by
    by_cases hres : ∃ t, (c t).state = .reset
    · obtain ⟨t₁, ht₁⟩ := hres
      have hreset_walk : ∀ (n t : ℕ), (c t).left.length = n → (c t).state = .reset →
          ∃ k rest, (c (t + k)).state = .reset ∧ (c (t + k)).right = .L :: rest := by
        intro n
        induction n with
        | zero =>
          intro t hlen hst
          have hst_t := hstep t
          rcases hc : c t with ⟨u, q, _ | ⟨β, v⟩⟩
          · rw [hc] at hst_t; simp [FiniteTapeMachine.stepCfg] at hst_t
          · rw [hc] at hst hlen hst_t
            dsimp only at hst hlen
            subst q
            cases β with
            | L => exact ⟨0, v, by rw [Nat.add_zero, hc], by rw [Nat.add_zero, hc]⟩
            | R => simp [M, FiniteTapeMachine.stepCfg, pcpMachine, pcpStep, hval] at hst_t
            | tile i u_i v_i =>
              have hu0 : u = [] := List.length_eq_zero_iff.mp hlen
              simp [M, FiniteTapeMachine.stepCfg, pcpMachine, pcpStep, hval, hu0] at hst_t
        | succ n ih =>
          intro t hlen hst
          have hst_t := hstep t
          rcases hc : c t with ⟨u, q, _ | ⟨β, v⟩⟩
          · rw [hc] at hst_t; simp [FiniteTapeMachine.stepCfg] at hst_t
          · rw [hc] at hst hlen hst_t
            dsimp only at hst hlen
            subst q
            cases β with
            | L => exact ⟨0, v, by rw [Nat.add_zero, hc], by rw [Nat.add_zero, hc]⟩
            | R => simp [M, FiniteTapeMachine.stepCfg, pcpMachine, pcpStep, hval] at hst_t
            | tile i u_i v_i =>
              have hu_ne : u ≠ [] := by intro h0; simp [h0] at hlen
              simp only [M, FiniteTapeMachine.stepCfg, pcpMachine, pcpStep, hval,
                not_true_eq_false, ↓reduceIte, hu_ne, ↓reduceDIte, Option.some.injEq] at hst_t
              have hnext_len : (c (t + 1)).left.length = n := by
                rw [← hst_t]; simp [List.length_dropLast, hlen]
              have hnext_st : (c (t + 1)).state = .reset := by
                rw [← hst_t]
              obtain ⟨k, rest, hk1, hk2⟩ := ih (t + 1) hnext_len hnext_st
              exact ⟨1 + k, rest, by simpa [Nat.add_assoc] using hk1,
                by simpa [Nat.add_assoc] using hk2⟩
      obtain ⟨k, rest, hres_k, hright_k⟩ := hreset_walk (c t₁).left.length t₁ rfl ht₁
      have hst_k := hstep (t₁ + k)
      rcases hc : c (t₁ + k) with ⟨u, q, _⟩
      rw [hc] at hres_k hright_k
      dsimp only at hres_k hright_k
      subst q
      rw [hright_k] at hc
      rw [hc] at hst_k
      simp only [M, FiniteTapeMachine.stepCfg, pcpMachine, pcpStep, hval, not_true_eq_false,
        ↓reduceIte, Option.some.injEq] at hst_k
      exact ⟨t₁ + k + 1, rest, by rw [← hst_k], by rw [← hst_k]⟩
    · exfalso
      have hno_reset : ∀ t, (c t).state ≠ .reset := fun t h => hres ⟨t, h⟩
      have hpot_le : ∀ t, cfgPot (c t) ≤ cfgPot (c (t + 1)) := by
        intro t
        have hnr := hno_reset t
        have hst_t := hstep t
        rcases hc : c t with ⟨u, q, _ | ⟨β, v⟩⟩
        · rw [hc] at hst_t; simp [FiniteTapeMachine.stepCfg] at hst_t
        · rw [hc] at hnr hst_t
          dsimp only at hnr
          cases q with
          | reset => exact (hnr rfl).elim
          | start =>
            cases β <;> simp [M, FiniteTapeMachine.stepCfg, pcpMachine, pcpStep, hval] at hst_t
            rw [← hst_t]; simp [cfgPot, tapeCellPot, List.map_append, List.sum_append]
          | first =>
            cases β <;> simp [M, FiniteTapeMachine.stepCfg, pcpMachine, pcpStep, hval] at hst_t
            split_ifs at hst_t <;> dsimp only at hst_t <;> simp only [Option.some.injEq] at hst_t
            all_goals (rw [← hst_t]; simp [cfgPot, tapeCellPot, List.map_append, List.sum_append])
          | validate =>
            cases β with
            | L => simp [M, FiniteTapeMachine.stepCfg, pcpMachine, pcpStep, hval] at hst_t
            | R =>
              simp only [M, FiniteTapeMachine.stepCfg, pcpMachine, pcpStep, hval, not_true_eq_false,
                ↓reduceIte] at hst_t
              split_ifs at hst_t with hu; simp only [Option.some.injEq] at hst_t
              rw [← hst_t]
              have hdrop := List.dropLast_append_getLast hu
              simp only [cfgPot, tapeCellPot, List.map_append, List.sum_append, List.map_cons,
                List.sum_cons]
              conv_lhs => rw [← hdrop]
              simp only [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
              dsimp only [tapeCellPot]; omega
            | tile i u_i v_i =>
              simp only [M, FiniteTapeMachine.stepCfg, pcpMachine, pcpStep, hval, not_true_eq_false,
                ↓reduceIte] at hst_t
              split_ifs at hst_t <;> dsimp only at hst_t <;> simp only [Option.some.injEq] at hst_t
              all_goals (rw [← hst_t]; simp [cfgPot, tapeCellPot, List.map_append, List.sum_append])
          | rewindTop | rewindEnd =>
            cases β with
            | L =>
              simp only [M, FiniteTapeMachine.stepCfg, pcpMachine, pcpStep, hval, not_true_eq_false,
                ↓reduceIte, Option.some.injEq] at hst_t
              rw [← hst_t]; simp [cfgPot, tapeCellPot, List.map_append, List.sum_append]
            | R => simp [M, FiniteTapeMachine.stepCfg, pcpMachine, pcpStep, hval] at hst_t
            | tile i u_i v_i =>
              simp only [M, FiniteTapeMachine.stepCfg, pcpMachine, pcpStep, hval, not_true_eq_false,
                ↓reduceIte] at hst_t
              split_ifs at hst_t with hu; simp only [Option.some.injEq] at hst_t
              rw [← hst_t]
              have hdrop := List.dropLast_append_getLast hu
              simp only [cfgPot, tapeCellPot, List.map_append, List.sum_append, List.map_cons,
                List.sum_cons]
              conv_lhs => rw [← hdrop]
              simp only [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
              dsimp only [tapeCellPot]; omega
          | rewindBottom cb =>
            cases β with
            | L =>
              simp only [M, FiniteTapeMachine.stepCfg, pcpMachine, pcpStep, hval, not_true_eq_false,
                ↓reduceIte, Option.some.injEq] at hst_t
              rw [← hst_t]; simp [cfgPot, tapeCellPot, List.map_append, List.sum_append]
            | R => simp [M, FiniteTapeMachine.stepCfg, pcpMachine, pcpStep, hval] at hst_t
            | tile i u_i v_i =>
              simp only [M, FiniteTapeMachine.stepCfg, pcpMachine, pcpStep, hval, not_true_eq_false,
                ↓reduceIte] at hst_t
              split_ifs at hst_t with hu; simp only [Option.some.injEq] at hst_t
              rw [← hst_t]
              have hdrop := List.dropLast_append_getLast hu
              simp only [cfgPot, tapeCellPot, List.map_append, List.sum_append, List.map_cons,
                List.sum_cons]
              conv_lhs => rw [← hdrop]
              simp only [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
              dsimp only [tapeCellPot]; omega
          | top =>
            cases β with
            | L => simp [M, FiniteTapeMachine.stepCfg, pcpMachine, pcpStep, hval] at hst_t
            | R =>
              simp only [M, FiniteTapeMachine.stepCfg, pcpMachine, pcpStep, hval, not_true_eq_false,
                ↓reduceIte] at hst_t
              split_ifs at hst_t with hu; simp only [Option.some.injEq] at hst_t
              rw [← hst_t]
              have hdrop := List.dropLast_append_getLast hu
              simp only [cfgPot, tapeCellPot, List.map_append, List.sum_append, List.map_cons,
                List.sum_cons]
              conv_lhs => rw [← hdrop]
              simp only [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
              dsimp only [tapeCellPot]; omega
            | tile i u_i v_i =>
              simp only [M, FiniteTapeMachine.stepCfg, pcpMachine, pcpStep, hval, not_true_eq_false,
                ↓reduceIte] at hst_t
              by_cases hlt : u_i.1 < (P[i]).1.length
              · simp only [hlt, ↓reduceDIte] at hst_t
                split_ifs at hst_t with hu; simp only [Option.some.injEq] at hst_t
                rw [← hst_t]
                have hdrop := List.dropLast_append_getLast hu
                simp only [cfgPot, tapeCellPot, List.map_append, List.sum_append, List.map_cons,
                  List.sum_cons]
                conv_lhs => rw [← hdrop]
                simp only [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
                dsimp only [tapeCellPot]; omega
              · simp only [hlt, ↓reduceDIte, Option.some.injEq] at hst_t
                rw [← hst_t]; simp [cfgPot, tapeCellPot, List.map_append, List.sum_append]
          | bottom cb =>
            cases β with
            | L | R => simp [M, FiniteTapeMachine.stepCfg, pcpMachine, pcpStep, hval] at hst_t
            | tile i u_i v_i =>
              simp only [M, FiniteTapeMachine.stepCfg, pcpMachine, pcpStep, hval, not_true_eq_false,
                ↓reduceIte] at hst_t
              by_cases hlt : v_i.1 < (P[i]).2.length
              · simp only [hlt, ↓reduceDIte] at hst_t
                by_cases hcb : (P[i]).2[v_i.1]'hlt = cb
                · simp only [hcb, ↓reduceIte] at hst_t
                  split_ifs at hst_t with hu; simp only [Option.some.injEq] at hst_t
                  rw [← hst_t]
                  have hdrop := List.dropLast_append_getLast hu
                  simp only [cfgPot, tapeCellPot, List.map_append, List.sum_append, List.map_cons,
                    List.sum_cons]
                  conv_lhs => rw [← hdrop]
                  simp only [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
                  dsimp only [tapeCellPot]; omega
                · split_ifs at hst_t with hif
                  exact absurd (by simpa [Fin.getElem_fin] using hif) hcb
              · simp only [hlt, ↓reduceDIte, Option.some.injEq] at hst_t
                rw [← hst_t]; simp [cfgPot, tapeCellPot, List.map_append, List.sum_append]
          | endState =>
            cases β with
            | L => simp [M, FiniteTapeMachine.stepCfg, pcpMachine, pcpStep, hval] at hst_t
            | R =>
              simp only [M, FiniteTapeMachine.stepCfg, pcpMachine, pcpStep, hval, not_true_eq_false,
                ↓reduceIte] at hst_t
              split_ifs at hst_t with hu; simp only [Option.some.injEq] at hst_t
              rw [← hst_t]
              have hdrop := List.dropLast_append_getLast hu
              simp only [cfgPot, tapeCellPot, List.map_append, List.sum_append, List.map_cons,
                List.sum_cons]
              conv_lhs => rw [← hdrop]
              simp only [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
              dsimp only [tapeCellPot]; omega
            | tile i u_i v_i =>
              simp only [M, FiniteTapeMachine.stepCfg, pcpMachine, pcpStep, hval, not_true_eq_false,
                ↓reduceIte] at hst_t
              split_ifs at hst_t <;> dsimp only at hst_t <;> simp only [Option.some.injEq] at hst_t
              all_goals (rw [← hst_t]; simp [cfgPot, tapeCellPot, List.map_append, List.sum_append])
      have hpot_const : ∀ t, cfgPot (c t) = cfgPot (c (t + 1)) := by
        intro t
        have hchain_le : ∀ a b, a ≤ b → cfgPot (c a) ≤ cfgPot (c b) := by
          intro a b hab
          obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
          induction d with
          | zero => simp
          | succ d ih => exact le_trans (ih (by omega)) (hpot_le (a + d))
        have hge : cfgPot (c (t + 1)) ≤ cfgPot (c (t + cs.length)) :=
          hchain_le (t + 1) (t + cs.length) (by omega)
        rw [hper t] at hge
        exact le_antisymm (hpot_le t) hge
      have hphase : ∀ t, statePhase (c t).state ≤ statePhase (c (t + 1)).state ∧
          ((c (t + 1)).state = (c t).state →
            ((c (t + 1)).right.length < (c t).right.length ∧
              (c (t + 1)).left.length > (c t).left.length) ∨
            ((c (t + 1)).left.length < (c t).left.length ∧
              (c (t + 1)).right.length > (c t).right.length)) := by
        intro t
        have hnr := hno_reset t
        have hpc := hpot_const t
        have hst_t := hstep t
        rcases hc : c t with ⟨u, q, _ | ⟨β, v⟩⟩
        · rw [hc] at hst_t; simp [FiniteTapeMachine.stepCfg] at hst_t
        · rw [hc] at hnr hpc hst_t
          dsimp only at hnr
          cases q with
          | reset => exact (hnr rfl).elim
          | start =>
            cases β <;> simp [M, FiniteTapeMachine.stepCfg, pcpMachine, pcpStep, hval] at hst_t
            rw [← hst_t]; simp [statePhase]
          | first =>
            cases β <;> simp [M, FiniteTapeMachine.stepCfg, pcpMachine, pcpStep, hval] at hst_t
            split_ifs at hst_t <;> dsimp only at hst_t <;> simp only [Option.some.injEq] at hst_t
            all_goals (rw [← hst_t]; simp [statePhase])
          | validate =>
            cases β with
            | L => simp [M, FiniteTapeMachine.stepCfg, pcpMachine, pcpStep, hval] at hst_t
            | R =>
              simp only [M, FiniteTapeMachine.stepCfg, pcpMachine, pcpStep, hval, not_true_eq_false,
                ↓reduceIte] at hst_t
              split_ifs at hst_t; simp only [Option.some.injEq] at hst_t
              rw [← hst_t]; simp [statePhase]
            | tile i u_i v_i =>
              simp only [M, FiniteTapeMachine.stepCfg, pcpMachine, pcpStep, hval, not_true_eq_false,
                ↓reduceIte] at hst_t
              split_ifs at hst_t <;> dsimp only at hst_t <;> simp only [Option.some.injEq] at hst_t
              all_goals (rw [← hst_t]; simp [statePhase])
          | rewindTop =>
            cases β with
            | L =>
              simp only [M, FiniteTapeMachine.stepCfg, pcpMachine, pcpStep, hval, not_true_eq_false,
                ↓reduceIte, Option.some.injEq] at hst_t
              rw [← hst_t]; simp [statePhase]
            | R => simp [M, FiniteTapeMachine.stepCfg, pcpMachine, pcpStep, hval] at hst_t
            | tile i u_i v_i =>
              simp only [M, FiniteTapeMachine.stepCfg, pcpMachine, pcpStep, hval, not_true_eq_false,
                ↓reduceIte] at hst_t
              split_ifs at hst_t with hu; simp only [Option.some.injEq] at hst_t
              rw [← hst_t]
              have hlp := List.length_pos_of_ne_nil hu
              simp [statePhase, List.length_dropLast]; omega
          | rewindEnd =>
            cases β with
            | L =>
              simp only [M, FiniteTapeMachine.stepCfg, pcpMachine, pcpStep, hval, not_true_eq_false,
                ↓reduceIte, Option.some.injEq] at hst_t
              rw [← hst_t]; simp [statePhase]
            | R => simp [M, FiniteTapeMachine.stepCfg, pcpMachine, pcpStep, hval] at hst_t
            | tile i u_i v_i =>
              simp only [M, FiniteTapeMachine.stepCfg, pcpMachine, pcpStep, hval, not_true_eq_false,
                ↓reduceIte] at hst_t
              split_ifs at hst_t with hu; simp only [Option.some.injEq] at hst_t
              rw [← hst_t]
              have hlp := List.length_pos_of_ne_nil hu
              simp [statePhase, List.length_dropLast]; omega
          | rewindBottom cb =>
            cases β with
            | L =>
              simp only [M, FiniteTapeMachine.stepCfg, pcpMachine, pcpStep, hval, not_true_eq_false,
                ↓reduceIte, Option.some.injEq] at hst_t
              rw [← hst_t]; simp [statePhase]
            | R => simp [M, FiniteTapeMachine.stepCfg, pcpMachine, pcpStep, hval] at hst_t
            | tile i u_i v_i =>
              simp only [M, FiniteTapeMachine.stepCfg, pcpMachine, pcpStep, hval, not_true_eq_false,
                ↓reduceIte] at hst_t
              split_ifs at hst_t with hu; simp only [Option.some.injEq] at hst_t
              rw [← hst_t]
              have hlp := List.length_pos_of_ne_nil hu
              simp [statePhase, List.length_dropLast]; omega
          | top =>
            cases β with
            | L => simp [M, FiniteTapeMachine.stepCfg, pcpMachine, pcpStep, hval] at hst_t
            | R =>
              simp only [M, FiniteTapeMachine.stepCfg, pcpMachine, pcpStep, hval, not_true_eq_false,
                ↓reduceIte] at hst_t
              split_ifs at hst_t; simp only [Option.some.injEq] at hst_t
              rw [← hst_t]; simp [statePhase]
            | tile i u_i v_i =>
              simp only [M, FiniteTapeMachine.stepCfg, pcpMachine, pcpStep, hval, not_true_eq_false,
                ↓reduceIte] at hst_t
              by_cases hlt : u_i.1 < (P[i]).1.length
              · simp only [hlt, ↓reduceDIte] at hst_t
                split_ifs at hst_t with hu; simp only [Option.some.injEq] at hst_t
                exfalso
                rw [← hst_t] at hpc
                have hdrop := List.dropLast_append_getLast hu
                simp only [cfgPot, tapeCellPot, List.map_append, List.sum_append, List.map_cons,
                  List.sum_cons] at hpc
                conv_lhs at hpc => rw [← hdrop]
                simp only [List.map_append, List.sum_append, List.map_singleton,
                  List.sum_singleton] at hpc
                dsimp only [tapeCellPot] at hpc
                omega
              · simp only [hlt, ↓reduceDIte, Option.some.injEq] at hst_t
                rw [← hst_t]; simp [statePhase]
          | bottom cb =>
            cases β with
            | L | R => simp [M, FiniteTapeMachine.stepCfg, pcpMachine, pcpStep, hval] at hst_t
            | tile i u_i v_i =>
              simp only [M, FiniteTapeMachine.stepCfg, pcpMachine, pcpStep, hval, not_true_eq_false,
                ↓reduceIte] at hst_t
              by_cases hlt : v_i.1 < (P[i]).2.length
              · simp only [hlt, ↓reduceDIte] at hst_t
                by_cases hcb : (P[i]).2[v_i.1]'hlt = cb
                · simp only [hcb, ↓reduceIte] at hst_t
                  split_ifs at hst_t with hu; simp only [Option.some.injEq] at hst_t
                  exfalso
                  rw [← hst_t] at hpc
                  have hdrop := List.dropLast_append_getLast hu
                  simp only [cfgPot, tapeCellPot, List.map_append, List.sum_append, List.map_cons,
                    List.sum_cons] at hpc
                  conv_lhs at hpc => rw [← hdrop]
                  simp only [List.map_append, List.sum_append, List.map_singleton,
                    List.sum_singleton] at hpc
                  dsimp only [tapeCellPot] at hpc
                  omega
                · split_ifs at hst_t with hif
                  exact absurd (by simpa [Fin.getElem_fin] using hif) hcb
              · simp only [hlt, ↓reduceDIte, Option.some.injEq] at hst_t
                rw [← hst_t]; simp [statePhase]
          | endState =>
            cases β with
            | L => simp [M, FiniteTapeMachine.stepCfg, pcpMachine, pcpStep, hval] at hst_t
            | R =>
              have hnr1 := hno_reset (t + 1)
              simp only [M, FiniteTapeMachine.stepCfg, pcpMachine, pcpStep, hval, not_true_eq_false,
                ↓reduceIte] at hst_t
              split_ifs at hst_t; simp only [Option.some.injEq] at hst_t
              rw [← hst_t] at hnr1
              exact (hnr1 rfl).elim
            | tile i u_i v_i =>
              simp only [M, FiniteTapeMachine.stepCfg, pcpMachine, pcpStep, hval, not_true_eq_false,
                ↓reduceIte] at hst_t
              split_ifs at hst_t <;> dsimp only at hst_t <;> simp only [Option.some.injEq] at hst_t
              all_goals (rw [← hst_t]; simp [statePhase])
      have hphase_const : ∀ t, statePhase (c t).state = statePhase (c (t + 1)).state := by
        intro t
        have hchain_le : ∀ a b, a ≤ b → statePhase (c a).state ≤ statePhase (c b).state := by
          intro a b hab
          obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
          induction d with
          | zero => simp
          | succ d ih => exact le_trans (ih (by omega)) (hphase (a + d)).1
        have hge : statePhase (c (t + 1)).state ≤ statePhase (c (t + cs.length)).state :=
          hchain_le (t + 1) (t + cs.length) (by omega)
        rw [hper t] at hge
        exact le_antisymm (hphase t).1 hge
      have hsame_st : ∀ t, (c (t + 1)).state = (c t).state := by
        intro t
        have hpc := (hphase_const t).symm
        have hst_t := hstep t
        rcases hc : c t with ⟨u, q, _ | ⟨β, v⟩⟩
        · rw [hc] at hst_t; simp [FiniteTapeMachine.stepCfg] at hst_t
        · rw [hc] at hst_t hpc
          dsimp only at hst_t hpc
          cases q with
          | start | first | validate | rewindTop | top | rewindEnd | endState | reset =>
            rcases h2 : (c (t + 1)).state <;> simp [statePhase, h2] at hpc ⊢
          | rewindBottom cb =>
            cases β with
            | R => simp [M, FiniteTapeMachine.stepCfg, pcpMachine, pcpStep, hval] at hst_t
            | L =>
              simp only [M, FiniteTapeMachine.stepCfg, pcpMachine, pcpStep, hval,
                not_true_eq_false, ↓reduceIte, Option.some.injEq] at hst_t
              rw [← hst_t] at hpc; simp [statePhase] at hpc
            | tile i u_i v_i =>
              simp only [M, FiniteTapeMachine.stepCfg, pcpMachine, pcpStep, hval,
                not_true_eq_false, ↓reduceIte] at hst_t
              split_ifs at hst_t; simp only [Option.some.injEq] at hst_t
              rw [← hst_t]
          | bottom cb =>
            cases β with
            | L | R => simp [M, FiniteTapeMachine.stepCfg, pcpMachine, pcpStep, hval] at hst_t
            | tile i u_i v_i =>
              simp only [M, FiniteTapeMachine.stepCfg, pcpMachine, pcpStep, hval,
                not_true_eq_false, ↓reduceIte] at hst_t
              by_cases hlt : v_i.1 < (P[i]).2.length
              · simp only [hlt, ↓reduceDIte] at hst_t
                by_cases hcb : (P[i]).2[v_i.1]'hlt = cb
                · simp only [hcb, ↓reduceIte] at hst_t
                  split_ifs at hst_t; simp only [Option.some.injEq] at hst_t
                  rw [← hst_t] at hpc; simp [statePhase] at hpc
                · split_ifs at hst_t with hif
                  exact absurd (by simpa [Fin.getElem_fin] using hif) hcb
              · simp only [hlt, ↓reduceDIte, Option.some.injEq] at hst_t
                rw [← hst_t]
      have hst_all : ∀ k, (c k).state = (c 0).state := by
        intro k
        induction k with
        | zero => rfl
        | succ k ih => rw [hsame_st k, ih]
      have hdir_of_same : ∀ t,
          (statePhase (c 0).state = 2 ∨ statePhase (c 0).state = 4 ∨
            statePhase (c 0).state = 6 ∨ statePhase (c 0).state = 8) →
          (c (t + 1)).right.length < (c t).right.length := by
        intro t hph
        have h1 := (hphase t).2 (hsame_st t)
        rcases h1 with ⟨hr, _⟩ | ⟨hl, _⟩
        · exact hr
        · exfalso
          have hst_t := hstep t
          have hst_eq := hst_all t
          have hst_next := hsame_st t
          rcases hc : c t with ⟨ut, qt, _ | ⟨βt, vt⟩⟩
          · rw [hc] at hst_t; simp [FiniteTapeMachine.stepCfg] at hst_t
          · rw [hc] at hl hst_t hst_eq hst_next
            dsimp only at hl hst_eq hst_next
            have hnr := hno_reset t
            rw [hc] at hnr
            dsimp only at hnr
            cases qt with
            | reset => exact (hnr rfl).elim
            | rewindTop | rewindEnd | rewindBottom _ =>
              rw [← hst_eq] at hph
              simp [statePhase] at hph
            | start | first | validate | top | bottom _ | endState =>
              cases βt <;> simp only [M, FiniteTapeMachine.stepCfg, pcpMachine, pcpStep, hval,
                not_true_eq_false, ↓reduceIte] at hst_t
              all_goals try split_ifs at hst_t
              all_goals try dsimp only at hst_t
              all_goals try (simp at hst_t; done)
              all_goals simp only [Option.some.injEq] at hst_t
              all_goals try (rw [← hst_t] at hl; simp at hl; done)
              all_goals (rw [← hst_t] at hst_next; simp at hst_next)
      have hdir_left_of_same : ∀ t,
          (statePhase (c 0).state = 3 ∨ statePhase (c 0).state = 5 ∨
            statePhase (c 0).state = 7) →
          (c (t + 1)).left.length < (c t).left.length := by
        intro t hph
        have h1 := (hphase t).2 (hsame_st t)
        rcases h1 with ⟨hr, _⟩ | ⟨hl, _⟩
        · exfalso
          have hst_t := hstep t
          have hst_eq := hst_all t
          have hst_next := hsame_st t
          rcases hc : c t with ⟨ut, qt, _ | ⟨βt, vt⟩⟩
          · rw [hc] at hst_t; simp [FiniteTapeMachine.stepCfg] at hst_t
          · rw [hc] at hr hst_t hst_eq hst_next
            dsimp only at hr hst_eq hst_next
            rw [← hst_eq] at hph
            cases qt with
            | start | first | validate | top | bottom _ | endState | reset =>
              simp [statePhase] at hph
            | rewindTop | rewindEnd | rewindBottom _ =>
              cases βt <;> simp only [M, FiniteTapeMachine.stepCfg, pcpMachine, pcpStep, hval,
                not_true_eq_false, ↓reduceIte] at hst_t
              all_goals try split_ifs at hst_t
              all_goals try (simp at hst_t; done)
              all_goals simp only [Option.some.injEq] at hst_t
              all_goals try (rw [← hst_t] at hr; simp at hr; done)
              (rw [← hst_t] at hst_next; simp at hst_next)
        · exact hl
      have hnr0 := hno_reset 0
      rcases (hphase 0).2 (hsame_st 0) with ⟨hr0, _⟩ | ⟨hl0, _⟩
      · have hright_or : statePhase (c 0).state = 2 ∨ statePhase (c 0).state = 4 ∨
            statePhase (c 0).state = 6 ∨ statePhase (c 0).state = 8 := by
          have hst0 := hstep 0
          have hst_next0 := hsame_st 0
          rcases hc0 : c 0 with ⟨u0, q0, _ | ⟨β0, v0⟩⟩
          · rw [hc0] at hst0; simp [FiniteTapeMachine.stepCfg] at hst0
          · rw [hc0] at hr0 hst0 hst_next0 hnr0
            dsimp only at hr0 hst_next0 hnr0
            cases q0 with
            | reset => exact (hnr0 rfl).elim
            | validate | top | endState | bottom _ => simp [statePhase]
            | start | first =>
              cases β0 <;> simp only [M, FiniteTapeMachine.stepCfg, pcpMachine, pcpStep, hval,
                not_true_eq_false, ↓reduceIte] at hst0
              all_goals try split_ifs at hst0
              all_goals try dsimp only at hst0
              all_goals try (simp at hst0; done)
              all_goals simp only [Option.some.injEq] at hst0
              all_goals (rw [← hst0] at hst_next0; simp at hst_next0)
            | rewindTop | rewindEnd | rewindBottom _ =>
              cases β0 <;> simp only [M, FiniteTapeMachine.stepCfg, pcpMachine, pcpStep, hval,
                not_true_eq_false, ↓reduceIte] at hst0
              all_goals try split_ifs at hst0
              all_goals try (simp at hst0; done)
              all_goals simp only [Option.some.injEq] at hst0
              all_goals try (rw [← hst0] at hr0; simp at hr0; done)
              (rw [← hst0] at hst_next0; simp at hst_next0)
        have hlt_per : (c cs.length).right.length < (c 0).right.length := by
          have : ∀ m, 0 < m → (c m).right.length < (c 0).right.length := by
            intro m hm
            induction m with
            | zero => omega
            | succ m ih =>
              rcases Nat.eq_zero_or_pos m with rfl | hm'
              · exact hdir_of_same 0 hright_or
              · exact lt_trans (hdir_of_same m hright_or) (ih hm')
          exact this cs.length hpos
        rw [← Nat.zero_add cs.length, hper 0] at hlt_per
        exact Nat.lt_irrefl _ hlt_per
      · have hleft_or : statePhase (c 0).state = 3 ∨ statePhase (c 0).state = 5 ∨
            statePhase (c 0).state = 7 := by
          have hst0 := hstep 0
          have hst_next0 := hsame_st 0
          rcases hc0 : c 0 with ⟨u0, q0, _ | ⟨β0, v0⟩⟩
          · rw [hc0] at hst0; simp [FiniteTapeMachine.stepCfg] at hst0
          · rw [hc0] at hl0 hst0 hst_next0 hnr0
            dsimp only at hl0 hst_next0 hnr0
            cases q0 with
            | reset => exact (hnr0 rfl).elim
            | rewindTop | rewindEnd | rewindBottom _ => simp [statePhase]
            | start | first | validate | top | bottom _ | endState =>
              cases β0 <;> simp only [M, FiniteTapeMachine.stepCfg, pcpMachine, pcpStep, hval,
                not_true_eq_false, ↓reduceIte] at hst0
              all_goals try split_ifs at hst0
              all_goals try dsimp only at hst0
              all_goals try (simp at hst0; done)
              all_goals simp only [Option.some.injEq] at hst0
              all_goals try (rw [← hst0] at hl0; simp at hl0; done)
              all_goals (rw [← hst0] at hst_next0; simp at hst_next0)
        have hlt_per : (c cs.length).left.length < (c 0).left.length := by
          have : ∀ m, 0 < m → (c m).left.length < (c 0).left.length := by
            intro m hm
            induction m with
            | zero => omega
            | succ m ih =>
              rcases Nat.eq_zero_or_pos m with rfl | hm'
              · exact hdir_left_of_same 0 hleft_or
              · exact lt_trans (hdir_left_of_same m hleft_or) (ih hm')
          exact this cs.length hpos
        rw [← Nat.zero_add cs.length, hper 0] at hlt_per
        exact Nat.lt_irrefl _ hlt_per
  obtain ⟨t₀, rest, hst0, hr0⟩ := hreach_start
  let u₀ := (c t₀).left
  have hall_from : ∀ k, (M.runCfg k ⟨u₀, .start, .L :: rest⟩).isSome := by
    intro k
    have hct : c t₀ = ⟨u₀, .start, .L :: rest⟩ := by
      rcases hc : c t₀ with ⟨uc, qc, rc⟩
      simp only [u₀, hc] at hst0 hr0 ⊢
      cases hst0; cases hr0; rfl
    have hk : M.runCfg (t₀ + k) (c 0) = some (c (t₀ + k)) := hrun (t₀ + k)
    rw [FiniteTapeMachine.runCfg_add, hrun t₀, Option.bind_some, hct] at hk
    simp [hk]
  have hstep1 : M.stepCfg ⟨u₀, .start, .L :: rest⟩ = some ⟨u₀ ++ [.L], .first, rest⟩ := by
    simp [M, FiniteTapeMachine.stepCfg, pcpMachine, pcpStep, hval]
  have h2 := hall_from 2
  rw [FiniteTapeMachine.runCfg, FiniteTapeMachine.runCfg_one, hstep1, Option.bind_some] at h2
  rcases rest with _ | ⟨s₀, rest'⟩
  · simp [FiniteTapeMachine.stepCfg] at h2
  · cases s₀ with
    | L | R => simp [M, FiniteTapeMachine.stepCfg, pcpMachine, pcpStep, hval] at h2
    | tile i₀ u_i0 v_i0 =>
      simp only [M, FiniteTapeMachine.stepCfg, pcpMachine, pcpStep, hval, not_true_eq_false,
        ↓reduceIte] at h2
      by_cases huv0 : u_i0.1 = 0 ∧ v_i0.1 = 0
      · simp only [huv0, and_self, ↓reduceIte, Option.isSome_some] at h2
        have hstep2 : M.stepCfg ⟨u₀ ++ [.L], .first, .tile i₀ u_i0 v_i0 :: rest'⟩ =
            some ⟨u₀ ++ [.L, .tile i₀ u_i0 v_i0], .validate, rest'⟩ := by
          simp [M, FiniteTapeMachine.stepCfg, pcpMachine, pcpStep, hval, huv0]
        have hall_val : ∀ k, (M.runCfg k ⟨u₀ ++ [.L, .tile i₀ u_i0 v_i0], .validate, rest'⟩).isSome := by
          intro k
          have hk := hall_from (2 + k)
          rw [FiniteTapeMachine.runCfg_add,
            show M.runCfg 2 ⟨u₀, .start, .L :: .tile i₀ u_i0 v_i0 :: rest'⟩ =
              some ⟨u₀ ++ [.L, .tile i₀ u_i0 v_i0], .validate, rest'⟩ by
              rw [FiniteTapeMachine.runCfg, FiniteTapeMachine.runCfg_one, hstep1,
                Option.bind_some, hstep2],
            Option.bind_some] at hk
          exact hk
        obtain ⟨ts₂, tail, hrest', hzeros₂⟩ :=
          validate_extract (K := K) hval (u₀ ++ [.L, .tile i₀ u_i0 v_i0]) rest' hall_val
        let e₀ : PCPBlockEntry P := ⟨i₀, u_i0, v_i0⟩
        let ts₀ : List (PCPBlockEntry P) := e₀ :: ts₂
        have hrew_top : (pcpMachine K P).runCfg (ts₀.length + 2)
            ⟨u₀ ++ [.L] ++ blockTape ts₀, .validate, .R :: tail⟩ =
            some ⟨u₀ ++ [.L], .top, blockTape ts₀ ++ .R :: tail⟩ := by
          have hstep_R : M.stepCfg ⟨u₀ ++ [.L] ++ blockTape ts₀, .validate, .R :: tail⟩ =
              some ⟨u₀ ++ [.L] ++ blockTape ts₀.dropLast, .rewindTop,
                entrySym (ts₀.getLast (List.cons_ne_nil _ _)) :: .R :: tail⟩ := by
            have hne : u₀ ++ [.L] ++ blockTape ts₀ ≠ [] := by simp
            have hbt_ne : blockTape ts₀ ≠ [] := by simp [blockTape, ts₀]
            simp only [M, FiniteTapeMachine.stepCfg, pcpMachine, pcpStep, hval, not_true_eq_false,
              ↓reduceIte, hne, ↓reduceDIte, Option.some.injEq, FTMCfg.mk.injEq, true_and,
              List.cons.injEq, and_true]
            refine ⟨?_, ?_⟩
            · rw [List.dropLast_append_of_ne_nil hbt_ne]
              dsimp only [blockTape]
              rw [list_dropLast_map, List.append_assoc]
            · rw [List.getLast_append_of_ne_nil hne hbt_ne]
              exact list_getLast_map entrySym ts₀ (List.cons_ne_nil _ _)
          have hrew := noStartRun_rewind_to_L (K := K) hval .rewindTop .top
            (Or.inl rfl) (Or.inl ⟨rfl, rfl⟩) (by simp)
            u₀ ts₀.dropLast (ts₀.getLast (List.cons_ne_nil _ _)) (.R :: tail)
          have hrec : ts₀.dropLast ++ [ts₀.getLast (List.cons_ne_nil _ _)] = ts₀ :=
            List.dropLast_append_getLast (List.cons_ne_nil _ _)
          have hlen_drop : ts₀.dropLast.length + 2 = ts₀.length + 1 := by simp [ts₀]
          have hsum : 1 + (ts₀.dropLast.length + 2) = ts₀.length + 2 := by omega
          rw [← hsum, FiniteTapeMachine.runCfg_add, FiniteTapeMachine.runCfg_one, hstep_R,
            Option.bind_some, hrew.1]
          congr 2
          conv_rhs => rw [← hrec]
          simp [blockTape, List.append_assoc]
        have hval_ts2 := noStartRun_validate (K := K) hval (u₀ ++ [.L, .tile i₀ u_i0 v_i0])
          (.R :: tail) ts₂ hzeros₂
        have hall_top : ∀ k, (M.runCfg k ⟨u₀ ++ [.L], .top, blockTape ts₀ ++ .R :: tail⟩).isSome := by
          intro k
          have hk := hall_val (ts₂.length + (ts₀.length + 2) + k)
          rw [FiniteTapeMachine.runCfg_add, FiniteTapeMachine.runCfg_add, hrest'] at hk
          have h1' : M.runCfg ts₂.length ⟨u₀ ++ [.L, .tile i₀ u_i0 v_i0], .validate,
              blockTape ts₂ ++ .R :: tail⟩ =
              some ⟨u₀ ++ [.L] ++ blockTape ts₀, .validate, .R :: tail⟩ := by
            simpa [ts₀, blockTape, entrySym, List.append_assoc] using hval_ts2.1
          rw [h1', Option.bind_some, hrew_top, Option.bind_some] at hk
          exact hk
        have hmatch := top_sound (K := K) hval u₀ tail (remTop ts₀).length ts₀ rfl hall_top
        have hzeros_ts0 : ∀ e ∈ ts₀, e.2.1.1 = 0 ∧ e.2.2.1 = 0 := by
          intro e he
          rcases List.mem_cons.mp he with rfl | he'
          · exact huv0
          · exact hzeros₂ e he'
        have hrem1 : remTop ts₀ = (idxsOf ts₀).flatMap (fun i => (P[i]).1) := by
          have hgen : ∀ (ts : List (PCPBlockEntry P)),
              (∀ e ∈ ts, e.2.1.1 = 0 ∧ e.2.2.1 = 0) →
              remTop ts = (idxsOf ts).flatMap (fun i => (P[i]).1) := by
            intro ts hts
            induction ts with
            | nil => simp [remTop, idxsOf]
            | cons e ts ih =>
              have he := hts e List.mem_cons_self
              simp only [remTop, idxsOf, List.map_cons, List.flatMap_cons, entryRemTop, he.1]
              congr 1
              exact ih (fun e' he' => hts e' (List.mem_cons_of_mem _ he'))
          exact hgen ts₀ hzeros_ts0
        have hrem2 : remBot ts₀ = (idxsOf ts₀).flatMap (fun i => (P[i]).2) := by
          have hgen : ∀ (ts : List (PCPBlockEntry P)),
              (∀ e ∈ ts, e.2.1.1 = 0 ∧ e.2.2.1 = 0) →
              remBot ts = (idxsOf ts).flatMap (fun i => (P[i]).2) := by
            intro ts hts
            induction ts with
            | nil => simp [remBot, idxsOf]
            | cons e ts ih =>
              have he := hts e List.mem_cons_self
              simp only [remBot, idxsOf, List.map_cons, List.flatMap_cons, entryRemBot, he.2]
              congr 1
              exact ih (fun e' he' => hts e' (List.mem_cons_of_mem _ he'))
          exact hgen ts₀ hzeros_ts0
        rw [hrem1, hrem2] at hmatch
        exact ⟨idxsOf ts₀, by simp [ts₀, idxsOf], hmatch, hval⟩
      · have huv0' : ¬ (u_i0 = 0 ∧ v_i0 = 0) :=
          fun h => huv0 ⟨congrArg Fin.val h.1, congrArg Fin.val h.2⟩
        simp [huv0'] at h2

/-! #### Completeness & Infinite Core Cycles -/

private lemma replicate_flatten_flatMap {α β : Type*} (k : ℕ) (l : List α) (f : α → List β) :
    (List.replicate k l).flatten.flatMap f = (List.replicate k (l.flatMap f)).flatten := by
  induction k with
  | zero => simp
  | succ k ih => simp [List.replicate_succ, List.flatMap_append, ih]

private lemma noStartRun_top_bottom_loop {K : Type*} [Field K] {P : BinaryPCPInstance}
    (hval : pcpValid P) :
    ∀ (n : ℕ) (ts : List (PCPBlockEntry P)), (remTop ts).length = n →
      remTop ts = remBot ts →
      ∃ (T : ℕ) (ts_done : List (PCPBlockEntry P)),
        idxsOf ts_done = idxsOf ts ∧
        remTop ts_done = [] ∧
        remBot ts_done = [] ∧
        (pcpMachine K P).NoStartRun T
          ⟨[.L], .top, blockTape ts ++ [.R]⟩
          ⟨[.L], .top, blockTape ts_done ++ [.R]⟩ := by
  intro n
  induction n with
  | zero =>
    intro ts hlen hmatch
    have ht0 : remTop ts = [] := List.length_eq_zero_iff.mp hlen
    have hb0 : remBot ts = [] := by rw [← hmatch, ht0]
    exact ⟨0, ts, rfl, ht0, hb0, noStartRun_zero (pcpMachine K P) _⟩
  | succ n ih =>
    intro ts hlen hmatch
    have hne_top : remTop ts ≠ [] := by
      intro h0; rw [h0, List.length_nil] at hlen; omega
    obtain ⟨ts₁, e, ts₂, rfl, hemp₁, hlt_u, hrem_top⟩ := split_first_remTop ts hne_top
    let c := (P[e.1]).1[e.2.1.1]'hlt_u
    let e' : PCPBlockEntry P := ⟨e.1, ⟨e.2.1.1 + 1, by omega⟩, e.2.2⟩
    let ts' := ts₁ ++ e' :: ts₂
    have hlen' : (remTop ts').length = n := by
      dsimp only [ts', e']
      rw [hrem_top, List.length_cons] at hlen
      omega
    have hbot_ts : remBot (ts₁ ++ e :: ts₂) = remBot ts' := by
      simp [ts', remBot, entryRemBot, e']
    have hne_bot : remBot ts' ≠ [] := by
      intro h0
      rw [← hbot_ts, ← hmatch, hrem_top] at h0
      cases h0
    obtain ⟨l₁', e₂, l₂', hts'_eq, hemp_l1', hv_lt, hrem_bot⟩ := split_first_remBot ts' hne_bot
    let e₂' : PCPBlockEntry P := ⟨e₂.1, e₂.2.1, ⟨e₂.2.2.1 + 1, by omega⟩⟩
    let ts'' := l₁' ++ e₂' :: l₂'
    have hc_eq : (P[e₂.1]).2[e₂.2.2.1]'hv_lt = c := by
      have h1 := hmatch
      rw [hrem_top, hbot_ts, hrem_bot] at h1
      exact (List.cons.inj h1).1.symm
    have hmatch'' : remTop ts'' = remBot ts'' := by
      have h1 := hmatch
      rw [hrem_top, hbot_ts, hrem_bot] at h1
      have htail : remTop ts' = remBot ts'' := (List.cons.inj h1).2
      have htop_eq : remTop ts'' = remTop ts' := by
        rw [hts'_eq]
        simp [ts'', remTop, entryRemTop, e₂']
      rw [htop_eq, htail]
    have hlen'' : (remTop ts'').length = n := by
      have htop_eq : remTop ts'' = remTop ts' := by
        rw [hts'_eq]; simp [ts'', remTop, entryRemTop, e₂']
      rw [htop_eq, hlen']
    have hskip₁ := noStartRun_top_skip (K := K) hval [.L]
      (entrySym e :: blockTape ts₂ ++ [.R]) ts₁ hemp₁
    have hto_bot : ∃ T₁, (pcpMachine K P).NoStartRun T₁
        ⟨[.L], .top, blockTape (ts₁ ++ e :: ts₂) ++ [.R]⟩
        ⟨[.L], .bottom c, blockTape ts' ++ [.R]⟩ := by
      have hlt_u' : e.2.1.1 < (P[e.1.1]).1.length := by simpa [Fin.getElem_fin] using hlt_u
      by_cases hts₁ : ts₁ = []
      · subst hts₁
        have hstep_top₀ : (pcpMachine K P).stepCfg
            ⟨[.L], .top, entrySym e :: blockTape ts₂ ++ [.R]⟩ =
            some ⟨[], .rewindBottom c, .L :: entrySym e' :: (blockTape ts₂ ++ [.R])⟩ := by
          rw [show entrySym e :: blockTape ts₂ ++ [.R] =
              entrySym e :: (blockTape ts₂ ++ [.R]) from rfl, pcpStepCfg_eq]
          simp [pcpStep, hval, entrySym, hlt_u', c, e', Fin.getElem_fin]
        have hstep_L : (pcpMachine K P).stepCfg
            ⟨[], .rewindBottom c, .L :: entrySym e' :: (blockTape ts₂ ++ [.R])⟩ =
            some ⟨[.L], .bottom c, entrySym e' :: (blockTape ts₂ ++ [.R])⟩ := by
          simp [FiniteTapeMachine.stepCfg, pcpMachine, pcpStep, hval]
        refine ⟨_, noStartRun_trans (pcpMachine K P)
          (noStartRun_step (pcpMachine K P) hstep_top₀ (by simp))
          (by simpa [ts', blockTape, List.cons_append] using
            noStartRun_step (pcpMachine K P) hstep_L (by simp))⟩
      · have hne_l : [.L] ++ blockTape ts₁ ≠ [] := by simp
        have hbt : blockTape ts₁ ≠ [] := by simp [blockTape, hts₁]
        have hstep_top : (pcpMachine K P).stepCfg
            ⟨[.L] ++ blockTape ts₁, .top, entrySym e :: blockTape ts₂ ++ [.R]⟩ =
            some ⟨[.L] ++ blockTape ts₁.dropLast, .rewindBottom c,
              entrySym (ts₁.getLast hts₁) :: (entrySym e' :: blockTape ts₂ ++ [.R])⟩ := by
          rw [show entrySym e :: blockTape ts₂ ++ [.R] =
              entrySym e :: (blockTape ts₂ ++ [.R]) from rfl, pcpStepCfg_eq]
          dsimp only [c, e']
          simp only [pcpStep, hval, not_true_eq_false, ↓reduceIte, entrySym, hlt_u', ↓reduceDIte,
            hne_l, Fin.getElem_fin, Option.some.injEq, FTMCfg.mk.injEq, true_and]
          simp only [List.cons_append, List.cons.injEq, and_true]
          refine ⟨?_, ?_⟩
          · rw [show (.L :: ([] ++ blockTape ts₁)) = [.L] ++ blockTape ts₁ from rfl,
              show (.L :: ([] ++ blockTape ts₁.dropLast)) = [.L] ++ blockTape ts₁.dropLast from rfl,
              List.dropLast_append_of_ne_nil hbt]
            dsimp only [blockTape]
            rw [list_dropLast_map]
          · simp only [List.nil_append, List.getLast_cons hbt]
            exact list_getLast_map entrySym ts₁ hts₁
        have hrew := noStartRun_rewind_to_L (K := K) hval (.rewindBottom c) (.bottom c)
          (Or.inr (Or.inl ⟨c, rfl⟩)) (Or.inr (Or.inl ⟨c, rfl, rfl⟩)) (by simp)
          [] ts₁.dropLast (ts₁.getLast hts₁) (entrySym e' :: blockTape ts₂ ++ [.R])
        have hrec : ts₁.dropLast ++ [ts₁.getLast hts₁] = ts₁ :=
          List.dropLast_append_getLast hts₁
        have hbt_eq : blockTape ts₁.dropLast ++ entrySym (ts₁.getLast hts₁) ::
            (entrySym e' :: blockTape ts₂ ++ [.R]) = blockTape ts' ++ [.R] := by
          conv_rhs => rw [show ts' = ts₁.dropLast ++ [ts₁.getLast hts₁] ++ e' :: ts₂ by
            rw [hrec]]
          simp [blockTape, List.append_assoc]
        refine ⟨(ts₁.length + 1) + (ts₁.dropLast.length + 2), noStartRun_trans (pcpMachine K P)
          (noStartRun_trans (pcpMachine K P)
            (by simpa [blockTape, List.append_assoc] using hskip₁)
            (noStartRun_step (pcpMachine K P) hstep_top (by simp)))
          (by rw [← hbt_eq]; exact hrew)⟩
    obtain ⟨T₁, hT₁⟩ := hto_bot
    have hskip₂ := noStartRun_bottom_skip (K := K) hval c [.L]
      (entrySym e₂ :: blockTape l₂' ++ [.R]) l₁' hemp_l1'
    have hto_top : ∃ T₂, (pcpMachine K P).NoStartRun T₂
        ⟨[.L], .bottom c, blockTape ts' ++ [.R]⟩
        ⟨[.L], .top, blockTape ts'' ++ [.R]⟩ := by
      have hv_lt' : e₂.2.2.1 < (P[e₂.1.1]).2.length := by simpa [Fin.getElem_fin] using hv_lt
      have hc_eq' : (P[e₂.1.1]).2[e₂.2.2.1]'hv_lt' = c := by simpa [Fin.getElem_fin] using hc_eq
      by_cases hl₁ : l₁' = []
      · subst hl₁
        have hstep_bot₀ : (pcpMachine K P).stepCfg
            ⟨[.L], .bottom c, entrySym e₂ :: blockTape l₂' ++ [.R]⟩ =
            some ⟨[], .rewindTop, .L :: entrySym e₂' :: (blockTape l₂' ++ [.R])⟩ := by
          rw [show entrySym e₂ :: blockTape l₂' ++ [.R] =
              entrySym e₂ :: (blockTape l₂' ++ [.R]) from rfl, pcpStepCfg_eq]
          simp [pcpStep, hval, entrySym, hv_lt', hc_eq', e₂']
        have hstep_L : (pcpMachine K P).stepCfg
            ⟨[], .rewindTop, .L :: entrySym e₂' :: (blockTape l₂' ++ [.R])⟩ =
            some ⟨[.L], .top, entrySym e₂' :: (blockTape l₂' ++ [.R])⟩ := by
          simp [FiniteTapeMachine.stepCfg, pcpMachine, pcpStep, hval]
        refine ⟨_, noStartRun_trans (pcpMachine K P)
          (noStartRun_step (pcpMachine K P) ?_ (by simp))
          (by simpa [ts'', blockTape, List.cons_append] using
            noStartRun_step (pcpMachine K P) hstep_L (by simp))⟩
        simpa [hts'_eq, blockTape] using hstep_bot₀
      · have hne_l : [.L] ++ blockTape l₁' ≠ [] := by simp
        have hbt : blockTape l₁' ≠ [] := by simp [blockTape, hl₁]
        have hstep_bot : (pcpMachine K P).stepCfg
            ⟨[.L] ++ blockTape l₁', .bottom c, entrySym e₂ :: blockTape l₂' ++ [.R]⟩ =
            some ⟨[.L] ++ blockTape l₁'.dropLast, .rewindTop,
              entrySym (l₁'.getLast hl₁) :: (entrySym e₂' :: blockTape l₂' ++ [.R])⟩ := by
          rw [show entrySym e₂ :: blockTape l₂' ++ [.R] =
              entrySym e₂ :: (blockTape l₂' ++ [.R]) from rfl, pcpStepCfg_eq]
          dsimp only [e₂']
          simp only [pcpStep, hval, not_true_eq_false, ↓reduceIte, entrySym, hv_lt', ↓reduceDIte,
            hc_eq', hne_l, Fin.getElem_fin, Option.some.injEq, FTMCfg.mk.injEq, true_and]
          simp only [List.cons_append, List.cons.injEq, and_true]
          refine ⟨?_, ?_⟩
          · rw [show (.L :: ([] ++ blockTape l₁')) = [.L] ++ blockTape l₁' from rfl,
              show (.L :: ([] ++ blockTape l₁'.dropLast)) = [.L] ++ blockTape l₁'.dropLast from rfl,
              List.dropLast_append_of_ne_nil hbt]
            dsimp only [blockTape]
            rw [list_dropLast_map]
          · simp only [List.nil_append, List.getLast_cons hbt]
            exact list_getLast_map entrySym l₁' hl₁
        have hrew := noStartRun_rewind_to_L (K := K) hval .rewindTop .top
          (Or.inl rfl) (Or.inl ⟨rfl, rfl⟩) (by simp)
          [] l₁'.dropLast (l₁'.getLast hl₁) (entrySym e₂' :: blockTape l₂' ++ [.R])
        have hrec : l₁'.dropLast ++ [l₁'.getLast hl₁] = l₁' :=
          List.dropLast_append_getLast hl₁
        have hbt_eq : blockTape l₁'.dropLast ++ entrySym (l₁'.getLast hl₁) ::
            (entrySym e₂' :: blockTape l₂' ++ [.R]) = blockTape ts'' ++ [.R] := by
          conv_rhs => rw [show ts'' = l₁'.dropLast ++ [l₁'.getLast hl₁] ++ e₂' :: l₂' by
            rw [hrec]]
          simp [blockTape, List.append_assoc]
        refine ⟨(l₁'.length + 1) + (l₁'.dropLast.length + 2), noStartRun_trans (pcpMachine K P)
          (noStartRun_trans (pcpMachine K P)
            (by simpa [hts'_eq, blockTape, List.append_assoc] using hskip₂)
            (noStartRun_step (pcpMachine K P) hstep_bot (by simp)))
          (by rw [← hbt_eq]; exact hrew)⟩
    obtain ⟨T₂, hT₂⟩ := hto_top
    obtain ⟨T₃, ts_done, hidx_done, ht_done, hb_done, hT₃⟩ := ih ts'' hlen'' hmatch''
    have hidx_ts : idxsOf ts'' = idxsOf (ts₁ ++ e :: ts₂) := by
      have h1 : idxsOf ts'' = idxsOf ts' := by rw [hts'_eq]; simp [ts'', idxsOf, e₂']
      have h2 : idxsOf ts' = idxsOf (ts₁ ++ e :: ts₂) := by simp [ts', idxsOf, e']
      exact h1.trans h2
    exact ⟨T₁ + T₂ + T₃, ts_done, hidx_done.trans hidx_ts, ht_done, hb_done,
      noStartRun_trans (pcpMachine K P) (noStartRun_trans (pcpMachine K P) hT₁ hT₂) hT₃⟩

lemma pcpMachine_complete_core_of_idxs {K : Type*} [Field K] {P : BinaryPCPInstance}
    (idxs : List (Fin P.length)) (hne : idxs ≠ [])
    (hmatch : (idxs.flatMap fun i => (P[i]).1) = (idxs.flatMap fun i => (P[i]).2))
    (hval : pcpValid P) :
    ∃ cs : List (FTMCfg (PCPTape P) PCPState),
      (pcpMachine K P).IsCoreCycle cs ∧
      (∀ h : cs ≠ [], (cs.head h).right.length = idxs.length + 2) := by
  let M := pcpMachine K P
  let ts₀ : List (PCPBlockEntry P) := idxs.map entryZero
  let c₀ : FTMCfg (PCPTape P) PCPState := ⟨[], .start, .L :: blockTape ts₀ ++ [.R]⟩
  rcases hts₀ : ts₀ with _ | ⟨e₀, ts₀'⟩
  · simp [ts₀] at hts₀
    exact (hne hts₀).elim
  · have hts₀_eq : e₀ :: ts₀' = idxs.map entryZero := hts₀.symm
    have hc₀_step : M.stepCfg c₀ =
        some ⟨[.L], .first, entrySym e₀ :: blockTape ts₀' ++ [.R]⟩ := by
      simp [M, FiniteTapeMachine.stepCfg, pcpMachine, pcpStep, hval, c₀, hts₀, blockTape]
    have hzeros_ts₀ : ∀ e ∈ e₀ :: ts₀', e.2.1.1 = 0 ∧ e.2.2.1 = 0 := by
      intro e he
      rw [hts₀_eq, List.mem_map] at he
      obtain ⟨i, _, rfl⟩ := he
      simp [entryZero]
    have he₀_z := hzeros_ts₀ e₀ List.mem_cons_self
    have hc₁_step : M.stepCfg ⟨[.L], .first, entrySym e₀ :: blockTape ts₀' ++ [.R]⟩ =
        some ⟨[.L, entrySym e₀], .validate, blockTape ts₀' ++ [.R]⟩ := by
      simp [M, FiniteTapeMachine.stepCfg, pcpMachine, pcpStep, hval, entrySym, he₀_z.1, he₀_z.2]
    have hval_scan := noStartRun_validate (K := K) hval [.L, entrySym e₀] [.R] ts₀'
      (fun e he => hzeros_ts₀ e (List.mem_cons_of_mem _ he))
    have hts₀_ne : e₀ :: ts₀' ≠ [] := List.cons_ne_nil _ _
    have hstep_valR : M.stepCfg ⟨[.L] ++ blockTape (e₀ :: ts₀'), .validate, [.R]⟩ =
        some ⟨[.L] ++ blockTape (e₀ :: ts₀').dropLast, .rewindTop,
          [entrySym ((e₀ :: ts₀').getLast hts₀_ne), .R]⟩ := by
      have hne_l : [.L] ++ blockTape (e₀ :: ts₀') ≠ [] := by simp
      have hbt_ne : blockTape (e₀ :: ts₀') ≠ [] := by simp [blockTape]
      simp only [M, FiniteTapeMachine.stepCfg, pcpMachine, pcpStep, hval, not_true_eq_false,
        ↓reduceIte, hne_l, ↓reduceDIte, Option.some.injEq, FTMCfg.mk.injEq, true_and,
        List.cons.injEq, and_true]
      refine ⟨?_, ?_⟩
      · rw [List.dropLast_append_of_ne_nil hbt_ne]
        dsimp only [blockTape]
        rw [list_dropLast_map]
      · rw [List.getLast_append_of_ne_nil hne_l hbt_ne]
        exact list_getLast_map entrySym (e₀ :: ts₀') hts₀_ne
    have hrew1 := noStartRun_rewind_to_L (K := K) hval .rewindTop .top
      (Or.inl rfl) (Or.inl ⟨rfl, rfl⟩) (by simp)
      [] (e₀ :: ts₀').dropLast ((e₀ :: ts₀').getLast hts₀_ne) [.R]
    have hrec₀ : (e₀ :: ts₀').dropLast ++ [(e₀ :: ts₀').getLast hts₀_ne] = e₀ :: ts₀' :=
      List.dropLast_append_getLast hts₀_ne
    have hrew1' : M.NoStartRun ((e₀ :: ts₀').dropLast.length + 2)
        ⟨[.L] ++ blockTape (e₀ :: ts₀').dropLast, .rewindTop,
          [entrySym ((e₀ :: ts₀').getLast hts₀_ne), .R]⟩
        ⟨[.L], .top, blockTape (e₀ :: ts₀') ++ [.R]⟩ := by
      have hbt_eq : blockTape (e₀ :: ts₀').dropLast ++
          [entrySym ((e₀ :: ts₀').getLast hts₀_ne), .R] =
          blockTape (e₀ :: ts₀') ++ [.R] := by
        conv_rhs => rw [← hrec₀]
        simp [blockTape, List.append_assoc]
      simpa [hbt_eq] using hrew1
    have hns_to_top : ∃ T₁, M.NoStartRun T₁
        ⟨[.L], .first, entrySym e₀ :: blockTape ts₀' ++ [.R]⟩
        ⟨[.L], .top, blockTape (e₀ :: ts₀') ++ [.R]⟩ :=
      ⟨_, noStartRun_trans M
        (noStartRun_trans M (noStartRun_step M hc₁_step (by simp))
          (by simpa [blockTape, List.append_assoc] using hval_scan))
        (noStartRun_trans M (noStartRun_step M hstep_valR (by simp)) hrew1')⟩
    obtain ⟨T₁, hT₁⟩ := hns_to_top
    have hrem_match : remTop (e₀ :: ts₀') = remBot (e₀ :: ts₀') := by
      rw [hts₀_eq]
      have h1 : remTop (idxs.map entryZero) = idxs.flatMap (fun i => (P[i]).1) := by
        simp [remTop, entryRemTop, entryZero, List.flatMap_map]
      have h2 : remBot (idxs.map entryZero) = idxs.flatMap (fun i => (P[i]).2) := by
        simp [remBot, entryRemBot, entryZero, List.flatMap_map]
      rw [h1, h2, hmatch]
    obtain ⟨T₂, ts_done, hidx_done, ht_done, hb_done, hT₂⟩ :=
      noStartRun_top_bottom_loop (K := K) hval (remTop (e₀ :: ts₀')).length (e₀ :: ts₀') rfl hrem_match
    have hts_done_len : ts_done.length = idxs.length := by
      have : (idxsOf ts_done).length = (idxsOf (e₀ :: ts₀')).length := congrArg List.length hidx_done
      simpa [idxsOf, hts₀_eq] using this
    have hts_done_ne : ts_done ≠ [] := by
      intro h0; rw [h0, List.length_nil] at hts_done_len
      exact hne (List.length_eq_zero_iff.mp hts_done_len.symm)
    -- At `T₁ + T₂`, `.top` scans across `ts_done` to `⟨[.L] ++ blockTape ts_done, .top, [.R]⟩` (right.length = 1!)
    have htop_skip := noStartRun_top_skip (K := K) hval [.L] [.R] ts_done ht_done
    let cR : FTMCfg (PCPTape P) PCPState := ⟨[.L] ++ blockTape ts_done, .top, [.R]⟩
    have hstep_topR : M.stepCfg cR =
        some ⟨[.L] ++ blockTape ts_done.dropLast, .rewindEnd,
          [entrySym (ts_done.getLast hts_done_ne), .R]⟩ := by
      have hne_l : [.L] ++ blockTape ts_done ≠ [] := by simp
      have hbt_ne : blockTape ts_done ≠ [] := by simp [blockTape, hts_done_ne]
      simp only [cR, M, FiniteTapeMachine.stepCfg, pcpMachine, pcpStep, hval, not_true_eq_false,
        ↓reduceIte, hne_l, ↓reduceDIte, Option.some.injEq, FTMCfg.mk.injEq, true_and,
        List.cons.injEq, and_true]
      refine ⟨?_, ?_⟩
      · rw [List.dropLast_append_of_ne_nil hbt_ne]
        dsimp only [blockTape]
        rw [list_dropLast_map]
      · rw [List.getLast_append_of_ne_nil hne_l hbt_ne]
        exact list_getLast_map entrySym ts_done hts_done_ne
    have hrew2 := noStartRun_rewind_to_L (K := K) hval .rewindEnd .endState
      (Or.inr (Or.inr rfl)) (Or.inr (Or.inr ⟨rfl, rfl⟩)) (by simp)
      [] ts_done.dropLast (ts_done.getLast hts_done_ne) [.R]
    have hrec_done : ts_done.dropLast ++ [ts_done.getLast hts_done_ne] = ts_done :=
      List.dropLast_append_getLast hts_done_ne
    have hrew2' : M.NoStartRun (ts_done.dropLast.length + 2)
        ⟨[.L] ++ blockTape ts_done.dropLast, .rewindEnd,
          [entrySym (ts_done.getLast hts_done_ne), .R]⟩
        ⟨[.L], .endState, blockTape ts_done ++ [.R]⟩ := by
      have hbt_eq : blockTape ts_done.dropLast ++
          [entrySym (ts_done.getLast hts_done_ne), .R] =
          blockTape ts_done ++ [.R] := by
        conv_rhs => rw [← hrec_done]
        simp [blockTape, List.append_assoc]
      simpa [hbt_eq] using hrew2
    have hend_skip := noStartRun_endState_skip (K := K) hval [.L] [.R] ts_done hb_done
    have hstep_endR : M.stepCfg ⟨[.L] ++ blockTape ts_done, .endState, [.R]⟩ =
        some ⟨[.L] ++ blockTape ts_done.dropLast, .reset,
          [entrySym (ts_done.getLast hts_done_ne), .R]⟩ := by
      have hne_l : [.L] ++ blockTape ts_done ≠ [] := by simp
      have hbt_ne : blockTape ts_done ≠ [] := by simp [blockTape, hts_done_ne]
      simp only [M, FiniteTapeMachine.stepCfg, pcpMachine, pcpStep, hval, not_true_eq_false,
        ↓reduceIte, hne_l, ↓reduceDIte, Option.some.injEq, FTMCfg.mk.injEq, true_and,
        List.cons.injEq, and_true]
      refine ⟨?_, ?_⟩
      · rw [List.dropLast_append_of_ne_nil hbt_ne]
        dsimp only [blockTape]
        rw [list_dropLast_map]
      · rw [List.getLast_append_of_ne_nil hne_l hbt_ne]
        exact list_getLast_map entrySym ts_done hts_done_ne
    have hreset_walk := noStartRun_reset_to_L (K := K) hval [] ts_done.dropLast
      (ts_done.getLast hts_done_ne) [.R]
    have hreset_eq : (ts_done.dropLast ++ [ts_done.getLast hts_done_ne]).map (fun e => entryZero e.1) =
        e₀ :: ts₀' := by
      rw [hrec_done]
      have h1 : ts_done.map (fun e => entryZero e.1) = (idxsOf ts_done).map entryZero := by
        simp [idxsOf]
      have h2 : idxsOf (idxs.map entryZero) = idxs := by
        simp [idxsOf, Function.comp_def, entryZero]
      rw [h1, hidx_done, hts₀_eq, h2]
    have hstep_resetL : M.stepCfg ⟨[], .reset, .L :: blockTape (e₀ :: ts₀') ++ [.R]⟩ =
        some c₀ := by
      simp [M, FiniteTapeMachine.stepCfg, pcpMachine, pcpStep, hval, c₀, hts₀, blockTape]
    have hT_to_cR : M.NoStartRun (T₁ + T₂ + ts_done.length)
        ⟨[.L], .first, entrySym e₀ :: blockTape ts₀' ++ [.R]⟩ cR :=
      noStartRun_trans M (noStartRun_trans M hT₁ hT₂) htop_skip
    have hT_from_cR : ∃ T₃, M.NoStartRun T₃ cR c₀ :=
      ⟨_, noStartRun_trans M (noStartRun_step M hstep_topR (by simp [cR]))
        (noStartRun_trans M hrew2'
          (noStartRun_trans M hend_skip
            (noStartRun_trans M (noStartRun_step M hstep_endR (by simp))
              (noStartRun_trans M (by simpa [hreset_eq] using hreset_walk)
                (noStartRun_step M hstep_resetL (by simp))))))⟩
    obtain ⟨T₃, hT₃⟩ := hT_from_cR
    have hT_rest := noStartRun_trans M hT_to_cR hT₃
    let T_tail := T₁ + T₂ + ts_done.length + T₃
    let T := 1 + T_tail
    let cs : List (FTMCfg (PCPTape P) PCPState) := (List.range T).map fun t => (M.runCfg t c₀).getD c₀
    have hT_pos : 0 < T := by dsimp only [T]; omega
    have hrun_def : ∀ t ≤ T, ∃ ct, M.runCfg t c₀ = some ct ∧
        (0 < t → t < T → ct.state ≠ .start) ∧
        (t = T → ct = c₀) := by
      intro t ht
      rcases t with _ | t
      · exact ⟨c₀, rfl, fun h0 _ => (Nat.lt_irrefl 0 h0).elim, fun h0 => by dsimp only [T] at h0; omega⟩
      · have ht' : t ≤ T_tail := by omega
        rcases eq_or_lt_of_le ht' with rfl | hlt
        · refine ⟨c₀, ?_, fun _ h1 => by dsimp only [T] at h1; omega, fun _ => rfl⟩
          rw [show T_tail + 1 = 1 + T_tail by omega, FiniteTapeMachine.runCfg_add,
            FiniteTapeMachine.runCfg_one, hc₀_step, Option.bind_some, hT_rest.1]
        · obtain ⟨ct, hct, hne_st⟩ := hT_rest.2 t hlt
          refine ⟨ct, ?_, fun _ _ => hne_st, fun h0 => by omega⟩
          rw [show t + 1 = 1 + t by omega, FiniteTapeMachine.runCfg_add, FiniteTapeMachine.runCfg_one,
            hc₀_step, Option.bind_some, hct]
    have hcs_len : cs.length = T := by simp [cs]
    have hcs_ne : cs ≠ [] := by intro h0; rw [h0, List.length_nil] at hcs_len; omega
    have hcs_get : ∀ i (hi : i < T), M.runCfg i c₀ = some (cs[i]'(by simpa [hcs_len] using hi)) := by
      intro i hi
      obtain ⟨ct, hct, _⟩ := hrun_def i (le_of_lt hi)
      simp only [cs, List.getElem_map, List.getElem_range, hct, Option.getD_some]
    have hcyc : M.IsCycle cs := by
      refine ⟨hcs_ne, List.forall_iff_forall_mem.mpr ?_⟩
      intro p hp
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
      have hiT : i < T := by rw [List.length_zip, List.length_append, List.length_tail, hcs_len] at hi; omega
      rw [List.getElem_zip]
      by_cases hlt1 : i + 1 < T
      · have ht_cs : i < cs.tail.length := by rw [List.length_tail, hcs_len]; omega
        rw [List.getElem_append_left ht_cs, List.getElem_tail]
        have h1 := hcs_get (i + 1) hlt1
        rw [FiniteTapeMachine.runCfg, hcs_get i hiT, Option.bind_some] at h1
        exact h1
      · have heq : i = T - 1 := by omega
        have hge : cs.tail.length ≤ i := by rw [List.length_tail, hcs_len, heq]
        rw [List.getElem_append_right hge]
        have hidx : i - cs.tail.length = 0 := by rw [List.length_tail, hcs_len, heq]; omega
        simp only [hidx, List.getElem_singleton, List.head_eq_getElem]
        obtain ⟨ct, hct, _, hcT⟩ := hrun_def T le_rfl
        have hct0 : ct = c₀ := hcT rfl
        rw [hct0] at hct
        have hT_eq : T = i + 1 := by omega
        rw [hT_eq, FiniteTapeMachine.runCfg, hcs_get i hiT, Option.bind_some] at hct
        have hcs0 : cs[0]'(by rw [hcs_len]; exact hT_pos) = c₀ :=
          (Option.some.inj (hcs_get 0 hT_pos)).symm
        rwa [hcs0]
    have hnodup : cs.Nodup := by
      rw [List.nodup_iff_injective_getElem]
      intro ⟨i, hi⟩ ⟨j, hj⟩ hij
      have hiT : i < T := by simpa [hcs_len] using hi
      have hjT : j < T := by simpa [hcs_len] using hj
      rcases lt_trichotomy i j with hlt | heq | hgt
      · exfalso
        rcases Nat.eq_zero_or_pos i with rfl | hi_pos
        · obtain ⟨ct, hct, hne_st, _⟩ := hrun_def j (le_of_lt hjT)
          have hcj : cs[j] = ct := by
            have hg := hcs_get j hjT; rw [hct] at hg; exact (Option.some.inj hg).symm
          have hcs0 : cs[0]'(by rw [hcs_len]; exact hT_pos) = c₀ :=
            (Option.some.inj (hcs_get 0 hT_pos)).symm
          dsimp only at hij
          have hst_j : ct.state = .start := by rw [← hcj, ← hij, hcs0]
          exact hne_st (by omega) hjT hst_j
        · have hk_lt : i + (T - j) < T := by omega
          have hk_pos : 0 < i + (T - j) := by omega
          have hci_cj : M.runCfg (i + (T - j)) c₀ = M.runCfg (T - j) (cs[i]) := by
            rw [FiniteTapeMachine.runCfg_add, hcs_get i hiT, Option.bind_some]
          have hcj_T : M.runCfg (T - j) (cs[j]) = some c₀ := by
            rw [← Option.bind_some (f := M.runCfg (T - j)) (a := cs[j]), ← hcs_get j hjT,
              ← FiniteTapeMachine.runCfg_add, show j + (T - j) = T by omega]
            obtain ⟨ct, hct, _, hcT⟩ := hrun_def T le_rfl
            rwa [hcT rfl] at hct
          dsimp only at hij
          rw [hij, hcj_T] at hci_cj
          obtain ⟨ct, hct, hne_st, _⟩ := hrun_def (i + (T - j)) (le_of_lt hk_lt)
          rw [hci_cj] at hct
          have heq_c0 : ct = c₀ := (Option.some.inj hct).symm
          exact hne_st hk_pos hk_lt (by rw [heq_c0])
      · exact Fin.ext heq
      · exfalso
        rcases Nat.eq_zero_or_pos j with rfl | hj_pos
        · obtain ⟨ct, hct, hne_st, _⟩ := hrun_def i (le_of_lt hiT)
          have hci : cs[i] = ct := by
            have hg := hcs_get i hiT; rw [hct] at hg; exact (Option.some.inj hg).symm
          have hcs0 : cs[0]'(by rw [hcs_len]; exact hT_pos) = c₀ :=
            (Option.some.inj (hcs_get 0 hT_pos)).symm
          dsimp only at hij
          have hst_i : ct.state = .start := by rw [← hci, hij, hcs0]
          exact hne_st (by omega) hiT hst_i
        · have hk_lt : j + (T - i) < T := by omega
          have hk_pos : 0 < j + (T - i) := by omega
          have hcj_ci : M.runCfg (j + (T - i)) c₀ = M.runCfg (T - i) (cs[j]) := by
            rw [FiniteTapeMachine.runCfg_add, hcs_get j hjT, Option.bind_some]
          have hci_T : M.runCfg (T - i) (cs[i]) = some c₀ := by
            rw [← Option.bind_some (f := M.runCfg (T - i)) (a := cs[i]), ← hcs_get i hiT,
              ← FiniteTapeMachine.runCfg_add, show i + (T - i) = T by omega]
            obtain ⟨ct, hct, _, hcT⟩ := hrun_def T le_rfl
            rwa [hcT rfl] at hct
          dsimp only at hij
          rw [← hij, hci_T] at hcj_ci
          obtain ⟨ct, hct, hne_st, _⟩ := hrun_def (j + (T - i)) (le_of_lt hk_lt)
          rw [hcj_ci] at hct
          have heq_c0 : ct = c₀ := (Option.some.inj hct).symm
          exact hne_st hk_pos hk_lt (by rw [heq_c0])
    have hc₀_mem : c₀ ∈ cs := by
      have this : cs[0]'(by rw [hcs_len]; exact hT_pos) = c₀ :=
        (Option.some.inj (hcs_get 0 hT_pos)).symm
      rw [← this]
      exact List.getElem_mem _
    have hcR_mem : cR ∈ cs := by
      let idxR := 1 + (T₁ + T₂ + ts_done.length)
      have hT₃_pos : 0 < T₃ := by
        rcases Nat.eq_zero_or_pos T₃ with rfl | hpos
        · have h := hT₃.1; simp [FiniteTapeMachine.runCfg, cR, c₀] at h
        · exact hpos
      have hidxR_lt : idxR < T := by dsimp only [idxR, T, T_tail]; omega
      have hrun_cR : M.runCfg idxR c₀ = some cR := by
        dsimp only [idxR]
        rw [FiniteTapeMachine.runCfg_add, FiniteTapeMachine.runCfg_one, hc₀_step, Option.bind_some,
          hT_to_cR.1]
      have hcsR := hcs_get idxR hidxR_lt
      rw [hrun_cR] at hcsR
      have : cs[idxR]'(by rw [hcs_len]; exact hidxR_lt) = cR := (Option.some.inj hcsR).symm
      rw [← this]
      exact List.getElem_mem _
    refine ⟨cs, ⟨⟨hcyc, hnodup⟩, ⟨c₀, hc₀_mem, rfl⟩, ⟨cR, hcR_mem, by simp [cR]⟩⟩, ?_⟩
    intro hne_cs
    have hcs0 : cs.head hne_cs = c₀ := by
      rw [List.head_eq_getElem]
      exact (Option.some.inj (hcs_get 0 hT_pos)).symm
    rw [hcs0]
    simp [c₀, blockTape, ts₀]

theorem pcpVerifier_cycle_iff_pcp (P : BinaryPCPInstance) :
    ∃ (Alph Z RuleIdx : Type) (_ : Fintype Alph) (_ : Fintype Z) (_ : Fintype RuleIdx)
      (_ : DecidableEq Alph) (_ : DecidableEq Z) (_ : DecidableEq RuleIdx)
      (W : WeightedRewriteSystem ℚ Alph Z RuleIdx 1),
      (∀ ρ, W.weight ρ = 1) ∧ W.outdegLeOne ∧ W.OneCellAcyclic ∧
      (W.HasCycle ↔ HasBinaryPCPSolution P) := by
  refine ⟨PCPTape P, PCPState ⊕ PCPState, FTMRuleIdx (pcpMachine ℚ P),
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    pcpWRS ℚ P, pcpWRS_weight_eq_one ℚ P, pcpWRS_outdegLeOne ℚ P, pcpWRS_oneCellAcyclic ℚ P, ?_⟩
  rw [pcpWRS, (pcpMachine ℚ P).toWRS_hasCycle_iff]
  constructor
  · rintro ⟨cs, hcs⟩
    exact pcpMachine_sound hcs
  · rintro ⟨idxs, hne, hmatch, hval⟩
    obtain ⟨cs, hcore, _⟩ := pcpMachine_complete_core_of_idxs (K := ℚ) idxs hne hmatch hval
    exact ⟨cs, hcore.1.1⟩

lemma pcpWRS_infinite_core_cycles (K : Type*) [Field K] {P : BinaryPCPInstance}
    (hpcp : HasBinaryPCPSolution P) :
    Set.Infinite { c : List (List (PCPTape P) × FTMRuleIdx (pcpMachine K P) × List (PCPTape P)) |
      (pcpWRS K P).IsCoreCycle c ∧
      (1 - (pcpWRS K P).cycleProduct (c.map fun e => e.2.1)).det = 0 } := by
  obtain ⟨idxs, hne, hmatch, hval⟩ := hpcp
  have hrep : ∀ k : ℕ, ∃ cs : List (FTMCfg (PCPTape P) PCPState),
      (pcpMachine K P).IsCoreCycle cs ∧
      (∀ h : cs ≠ [], (cs.head h).right.length = (k + 1) * idxs.length + 2) := by
    intro k
    let idxs_k := (List.replicate (k + 1) idxs).flatten
    have hne_k : idxs_k ≠ [] := by
      simp [idxs_k, List.replicate_succ, hne]
    have hmatch_k : (idxs_k.flatMap fun i => (P[i]).1) =
        (idxs_k.flatMap fun i => (P[i]).2) := by
      dsimp only [idxs_k]
      rw [replicate_flatten_flatMap, replicate_flatten_flatMap, hmatch]
    obtain ⟨cs, hcore, hlen⟩ := pcpMachine_complete_core_of_idxs (K := K) idxs_k hne_k hmatch_k hval
    refine ⟨cs, hcore, ?_⟩
    intro h
    simpa [idxs_k, List.length_flatten, List.map_replicate, List.sum_replicate] using hlen h
  choose cs_fn hcore_fn hlen_fn using hrep
  let edges_fn : ℕ → List (List (PCPTape P) × FTMRuleIdx (pcpMachine K P) × List (PCPTape P)) :=
    fun k => (pcpMachine K P).expandCycle (cs_fn k)
  refine Set.infinite_of_injective_forall_mem (f := edges_fn) ?_ ?_
  · intro k₁ k₂ heq
    have hcon : cs_fn k₁ = cs_fn k₂ := by
      have h1 := (pcpMachine K P).contractCycle_expandCycle (hcore_fn k₁).1.1
      have h2 := (pcpMachine K P).contractCycle_expandCycle (hcore_fn k₂).1.1
      dsimp only [edges_fn] at heq
      rw [← h1, ← h2, heq]
    have hl1 := hlen_fn k₁ (hcore_fn k₁).1.1.1
    have hl2 := hlen_fn k₂ (hcore_fn k₂).1.1.1
    have hhead_eq : (cs_fn k₁).head (hcore_fn k₁).1.1.1 =
        (cs_fn k₂).head (hcore_fn k₂).1.1.1 := by
      congr 1
    rw [hhead_eq, hl2] at hl1
    have hpos_idx : 0 < idxs.length := List.length_pos_of_ne_nil hne
    nlinarith
  · intro k
    refine ⟨(pcpMachine K P).expandCycle_isCoreCycle (hcore_fn k), ?_⟩
    have hcp : (pcpWRS K P).cycleProduct ((edges_fn k).map fun e => e.2.1) = 1 :=
      cycleProduct_eq_one_of_weight_eq_one (pcpWRS K P) (pcpWRS_weight_eq_one K P) _
    rw [hcp, sub_self, Matrix.det_zero]

end PCPVerifierMachine

/-! ### 3. Computable Encodings (`pcpToQuadBinom`, `pcpToSignedTwoLetter`) & Isomorphisms -/

section ComputableEncodings

open Encodable Denumerable

private lemma computable_list_range_pcp : Computable List.range := by
  have hrec : Computable (fun n : ℕ =>
      Nat.rec (motive := fun _ => List ℕ) [] (fun i acc => acc ++ [i]) n) :=
    Computable.nat_rec Computable.id (Computable.const [])
      (Computable.list_concat.comp (Computable.snd.comp Computable.snd)
        (Computable.fst.comp Computable.snd)).to₂
  refine hrec.of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih =>
    change Nat.rec [] (fun i acc => acc ++ [i]) n ++ [n] = List.range (n + 1)
    rw [ih, List.range_succ]

private lemma computable_list_foldl_pcp {α β σ : Type*} [Primcodable α] [Primcodable β] [Primcodable σ]
    {f : α → List β} {g : α → σ} (h : α × σ × β → σ)
    (hf : Computable f) (hg : Computable g) (hh : Computable h) :
    Computable (fun a => (f a).foldl (fun s b => h (a, s, b)) (g a)) := by
  let step : α → ℕ × σ → σ := fun a p =>
    match (f a)[p.1]? with
    | some b => h (a, p.2, b)
    | none => p.2
  have hstep : Computable₂ step := by
    have hopt : Computable (fun p : α × ℕ × σ => (f p.1)[p.2.1]?) :=
      Computable.list_getElem?.comp (hf.comp Computable.fst) (Computable.fst.comp Computable.snd)
    have hnone : Computable (fun p : α × ℕ × σ => p.2.2) :=
      Computable.snd.comp Computable.snd
    have hsome : Computable₂ (fun (p : α × ℕ × σ) (b : β) => h (p.1, p.2.2, b)) :=
      Computable.to₂ <| hh.comp
        (Computable.pair (Computable.fst.comp Computable.fst)
          (Computable.pair (Computable.snd.comp (Computable.snd.comp Computable.fst))
            Computable.snd))
    exact (Computable.option_casesOn hopt hnone hsome).to₂.of_eq fun p => by
      dsimp only [step]
      cases (f p.1)[p.2.1]? <;> rfl
  have hrec : Computable (fun a =>
      Nat.rec (motive := fun _ => σ) (g a) (fun i acc => step a (i, acc)) (f a).length) :=
    Computable.nat_rec (Computable.list_length.comp hf) hg hstep
  refine hrec.of_eq fun a => ?_
  have htake : ∀ n ≤ (f a).length,
      Nat.rec (motive := fun _ => σ) (g a) (fun i acc => step a (i, acc)) n =
        ((f a).take n).foldl (fun s b => h (a, s, b)) (g a) := by
    intro n hn
    induction n with
    | zero => simp
    | succ n ih =>
      have hlt : n < (f a).length := Nat.lt_of_succ_le hn
      have ih' := ih (Nat.le_of_lt hlt)
      change step a (n, Nat.rec (g a) (fun i acc => step a (i, acc)) n) = _
      dsimp only [step]
      rw [List.getElem?_eq_getElem hlt, ih', List.take_add_one, List.getElem?_eq_getElem hlt,
        Option.toList_some, List.foldl_append, List.foldl_cons, List.foldl_nil]
  simpa using htake (f a).length le_rfl

private lemma computable_list_foldr_pcp {α β σ : Type*} [Primcodable α] [Primcodable β] [Primcodable σ]
    {f : α → List β} {g : α → σ} (h : α × β × σ → σ)
    (hf : Computable f) (hg : Computable g) (hh : Computable h) :
    Computable (fun a => (f a).foldr (fun b s => h (a, b, s)) (g a)) := by
  have hfold := computable_list_foldl_pcp (fun p : α × σ × β => h (p.1, p.2.2, p.2.1))
    (Computable.list_reverse.comp hf) hg
    (hh.comp (Computable.pair Computable.fst
      (Computable.pair (Computable.snd.comp Computable.snd) (Computable.fst.comp Computable.snd))))
  refine hfold.of_eq fun a => ?_
  rw [List.foldl_reverse]

private lemma computable_list_append_pcp {α β : Type*} [Primcodable α] [Primcodable β]
    {f g : α → List β} (hf : Computable f) (hg : Computable g) :
    Computable (fun a => f a ++ g a) := by
  have hstep : Computable (fun p : α × β × List β => p.2.1 :: p.2.2) :=
    Computable.list_cons.comp (Computable.fst.comp Computable.snd) (Computable.snd.comp Computable.snd)
  have hfold := computable_list_foldr_pcp (fun p : α × β × List β => p.2.1 :: p.2.2) hf hg hstep
  refine hfold.of_eq fun a => ?_
  induction f a with
  | nil => rfl
  | cons b l ih => simp [ih]

private lemma computable_list_map_pcp {α β σ : Type*} [Primcodable α] [Primcodable β] [Primcodable σ]
    {f : α → List β} (h : α × β → σ)
    (hf : Computable f) (hh : Computable h) :
    Computable (fun a => (f a).map (fun b => h (a, b))) := by
  have hstep : Computable (fun p : α × β × List σ => h (p.1, p.2.1) :: p.2.2) :=
    Computable.list_cons.comp
      (hh.comp (Computable.pair Computable.fst (Computable.fst.comp Computable.snd)))
      (Computable.snd.comp Computable.snd)
  have hfold := computable_list_foldr_pcp (fun p : α × β × List σ => h (p.1, p.2.1) :: p.2.2)
    hf (Computable.const ([] : List σ)) hstep
  refine hfold.of_eq fun a => ?_
  induction f a with
  | nil => rfl
  | cons b l ih => simp [ih]

private lemma computable_list_flatMap_pcp {α β σ : Type*} [Primcodable α] [Primcodable β] [Primcodable σ]
    {f : α → List β} (h : α × β → List σ)
    (hf : Computable f) (hh : Computable h) :
    Computable (fun a => (f a).flatMap (fun b => h (a, b))) := by
  have hstep : Computable (fun p : α × β × List σ => h (p.1, p.2.1) ++ p.2.2) :=
    computable_list_append_pcp
      (hh.comp (Computable.pair Computable.fst (Computable.fst.comp Computable.snd)))
      (Computable.snd.comp Computable.snd)
  have hfold := computable_list_foldr_pcp (fun p : α × β × List σ => h (p.1, p.2.1) ++ p.2.2)
    hf (Computable.const ([] : List σ)) hstep
  refine hfold.of_eq fun a => ?_
  induction f a with
  | nil => rfl
  | cons b l ih => simp [List.flatMap_cons, ih]

private lemma computable_list_filterMap_pcp {α β σ : Type*} [Primcodable α] [Primcodable β] [Primcodable σ]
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
  have hfold := computable_list_foldr_pcp step hf (Computable.const ([] : List σ)) hstep
  refine hfold.of_eq fun a => ?_
  induction f a with
  | nil => rfl
  | cons b l ih =>
    simp only [List.foldr_cons, List.filterMap_cons] at ih ⊢
    dsimp only [step] at ih ⊢
    cases h (a, b) <;> simp [ih]

private lemma computable_list_filter_pcp {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} (p : α × β → Bool)
    (hf : Computable f) (hp : Computable p) :
    Computable (fun a => (f a).filter (fun b => p (a, b))) := by
  have hstep : Computable (fun q : α × β × List β =>
      cond (p (q.1, q.2.1)) (q.2.1 :: q.2.2) q.2.2) :=
    Computable.cond
      (hp.comp (Computable.pair Computable.fst (Computable.fst.comp Computable.snd)))
      (Computable.list_cons.comp (Computable.fst.comp Computable.snd)
        (Computable.snd.comp Computable.snd))
      (Computable.snd.comp Computable.snd)
  have hfold := computable_list_foldr_pcp
    (fun q : α × β × List β => cond (p (q.1, q.2.1)) (q.2.1 :: q.2.2) q.2.2)
    hf (Computable.const ([] : List β)) hstep
  refine hfold.of_eq fun a => ?_
  induction f a with
  | nil => rfl
  | cons b l ih =>
    rw [List.foldr_cons, ih]
    cases hb : p (a, b) <;> simp [hb]

private lemma computable_list_all_pcp {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} (p : α × β → Bool)
    (hf : Computable f) (hp : Computable p) :
    Computable (fun a => (f a).all (fun b => p (a, b))) := by
  have hstep : Computable (fun q : α × Bool × β => cond q.2.1 (p (q.1, q.2.2)) false) :=
    Computable.cond (Computable.fst.comp Computable.snd)
      (hp.comp (Computable.pair Computable.fst (Computable.snd.comp Computable.snd)))
      (Computable.const false)
  have hfold := computable_list_foldl_pcp
    (fun q : α × Bool × β => cond q.2.1 (p (q.1, q.2.2)) false)
    hf (Computable.const true) hstep
  refine hfold.of_eq fun a => ?_
  have hgen : ∀ (l : List β) (b : Bool),
      l.foldl (fun acc x => cond acc (p (a, x)) false) b = (b && l.all (fun x => p (a, x))) := by
    intro l
    induction l with
    | nil => intro b; cases b <;> rfl
    | cons x l ih =>
      intro b
      cases b
      · simpa using ih false
      · simpa using ih (p (a, x))
  simpa using hgen (f a) true

private lemma computable_list_replicate_pcp {α β : Type*} [Primcodable α] [Primcodable β]
    {n : α → ℕ} {x : α → β} (hn : Computable n) (hx : Computable x) :
    Computable (fun a => List.replicate (n a) (x a)) := by
  have hrec : Computable (fun a =>
      Nat.rec (motive := fun _ => List β) [] (fun _ acc => x a :: acc) (n a)) :=
    Computable.nat_rec hn (Computable.const ([] : List β))
      (Computable.list_cons.comp (hx.comp Computable.fst)
        (Computable.snd.comp Computable.snd)).to₂
  refine hrec.of_eq fun a => ?_
  induction n a with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, ih]

private lemma computable_list_getD_pcp {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} {i : α → ℕ} {d : α → β}
    (hf : Computable f) (hi : Computable i) (hd : Computable d) :
    Computable (fun a => (f a).getD (i a) (d a)) := by
  exact (Computable.option_getD (Computable.list_getElem?.comp hf hi) hd).of_eq fun a => by
    simp [List.getD_eq_getElem?_getD]

def pcpMaxDim (P : BinaryPCPInstance) : ℕ :=
  P.foldl (fun acc p => max acc (max p.1.length p.2.length)) 0 + 1

private lemma pcpMaxDim_ge (P : BinaryPCPInstance) :
    ∀ p ∈ P, p.1.length < pcpMaxDim P ∧ p.2.length < pcpMaxDim P := by
  have hgen : ∀ (l : BinaryPCPInstance) (init : ℕ),
      init ≤ l.foldl (fun acc p => max acc (max p.1.length p.2.length)) init ∧
      ∀ p ∈ l, p.1.length ≤ l.foldl (fun acc p => max acc (max p.1.length p.2.length)) init ∧
        p.2.length ≤ l.foldl (fun acc p => max acc (max p.1.length p.2.length)) init := by
    intro l
    induction l with
    | nil => intro init; exact ⟨le_rfl, fun _ h => by cases h⟩
    | cons a l ih =>
      intro init
      obtain ⟨hle, hmem⟩ := ih (max init (max a.1.length a.2.length))
      refine ⟨le_trans (le_max_left _ _) hle, fun p hp => ?_⟩
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact ⟨le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hle,
          le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hle⟩
      · exact hmem p hp'
  intro p hp
  have := (hgen P 0).2 p hp
  dsimp only [pcpMaxDim]
  omega

private lemma computable_pcpMaxDim : Computable pcpMaxDim := by
  have hstep : Computable (fun q : BinaryPCPInstance × ℕ × (List Bool × List Bool) =>
      max q.2.1 (max q.2.2.1.length q.2.2.2.length)) :=
    Primrec.nat_max.to_comp.comp (Computable.fst.comp Computable.snd)
      (Primrec.nat_max.to_comp.comp
        (Computable.list_length.comp (Computable.fst.comp (Computable.snd.comp Computable.snd)))
        (Computable.list_length.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))))
  exact Primrec.succ.to_comp.comp
    (computable_list_foldl_pcp _ Computable.id (Computable.const 0) hstep)

def pcpTapeLimit (P : BinaryPCPInstance) : ℕ :=
  2 + P.length * (pcpMaxDim P * pcpMaxDim P)

def pcpNumVars (P : BinaryPCPInstance) : ℕ :=
  pcpTapeLimit P + 24

private lemma computable_pcpTapeLimit : Computable pcpTapeLimit :=
  Primrec.nat_add.to_comp.comp (Computable.const 2)
    (Primrec.nat_mul.to_comp.comp (Computable.list_length.comp Computable.id)
      (Primrec.nat_mul.to_comp.comp computable_pcpMaxDim computable_pcpMaxDim))

private lemma computable_pcpNumVars : Computable pcpNumVars :=
  Primrec.nat_add.to_comp.comp computable_pcpTapeLimit (Computable.const 24)

def pcpDescToCode (P : BinaryPCPInstance) (d : ℕ × ℕ × ℕ × ℕ) : ℕ :=
  if d.1 = 0 then 0
  else if d.1 = 1 then 1
  else 2 + (d.2.1 * pcpMaxDim P + d.2.2.1) * pcpMaxDim P + d.2.2.2

def pcpInlCode (P : BinaryPCPInstance) (q : ℕ) : ℕ := pcpTapeLimit P + q
def pcpInrCode (P : BinaryPCPInstance) (q : ℕ) : ℕ := pcpTapeLimit P + 12 + q

private lemma computable_ite_pcp {α β : Type*} [Primcodable α] [Primcodable β]
    {p : α → Prop} [DecidablePred p] {f g : α → β}
    (hp : Computable (fun a => decide (p a))) (hf : Computable f) (hg : Computable g) :
    Computable (fun a => if p a then f a else g a) := by
  refine (Computable.cond hp hf hg).of_eq fun a => ?_
  by_cases ha : p a <;> simp [ha]

private lemma computable_eq_pcp {α β : Type*} [Primcodable α] [Primcodable β] [DecidableEq β]
    {f g : α → β} (hf : Computable f) (hg : Computable g) :
    Computable (fun a => decide (f a = g a)) :=
  Primrec.eq.decide.to_comp.comp hf hg

private lemma computable_nat_lt_pcp {α : Type*} [Primcodable α]
    {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable (fun a => decide (f a < g a)) :=
  Primrec.nat_lt.decide.to_comp.comp hf hg

private lemma computable_pcpDescToCode : Computable₂ pcpDescToCode := by
  refine Computable₂.mk ?_
  have hd1 : Computable (fun q : BinaryPCPInstance × ℕ × ℕ × ℕ × ℕ => q.2.1) :=
    Computable.fst.comp Computable.snd
  have hd21 : Computable (fun q : BinaryPCPInstance × ℕ × ℕ × ℕ × ℕ => q.2.2.1) :=
    Computable.fst.comp (Computable.snd.comp Computable.snd)
  have hd221 : Computable (fun q : BinaryPCPInstance × ℕ × ℕ × ℕ × ℕ => q.2.2.2.1) :=
    Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
  have hd222 : Computable (fun q : BinaryPCPInstance × ℕ × ℕ × ℕ × ℕ => q.2.2.2.2) :=
    Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
  have hm : Computable (fun q : BinaryPCPInstance × ℕ × ℕ × ℕ × ℕ => pcpMaxDim q.1) :=
    computable_pcpMaxDim.comp Computable.fst
  have helse : Computable (fun q : BinaryPCPInstance × ℕ × ℕ × ℕ × ℕ =>
      2 + (q.2.2.1 * pcpMaxDim q.1 + q.2.2.2.1) * pcpMaxDim q.1 + q.2.2.2.2) :=
    Primrec.nat_add.to_comp.comp
      (Primrec.nat_add.to_comp.comp (Computable.const 2)
        (Primrec.nat_mul.to_comp.comp
          (Primrec.nat_add.to_comp.comp (Primrec.nat_mul.to_comp.comp hd21 hm) hd221) hm))
      hd222
  exact computable_ite_pcp (computable_eq_pcp hd1 (Computable.const 0)) (Computable.const 0)
    (computable_ite_pcp (computable_eq_pcp hd1 (Computable.const 1)) (Computable.const 1) helse)

private lemma computable_pcpInlCode : Computable₂ pcpInlCode :=
  (Primrec.nat_add.to_comp.comp (computable_pcpTapeLimit.comp Computable.fst) Computable.snd).to₂

private lemma computable_pcpInrCode : Computable₂ pcpInrCode :=
  (Primrec.nat_add.to_comp.comp
    (Primrec.nat_add.to_comp.comp (computable_pcpTapeLimit.comp Computable.fst) (Computable.const 12))
    Computable.snd).to₂

def pcpDescsOfIU (P : BinaryPCPInstance) (i u : ℕ) : List (ℕ × ℕ × ℕ × ℕ) :=
  (List.range ((P.getD i ([], [])).2.length + 1)).map (fun v => (2, i, u, v))

private lemma computable_pcpDescsOfIU :
    Computable (fun x : BinaryPCPInstance × ℕ × ℕ => pcpDescsOfIU x.1 x.2.1 x.2.2) := by
  have hr : Computable (fun x : BinaryPCPInstance × ℕ × ℕ =>
      List.range ((x.1.getD x.2.1 ([], [])).2.length + 1)) :=
    computable_list_range_pcp.comp
      (Primrec.succ.to_comp.comp
        (Computable.list_length.comp
          (Computable.snd.comp
            (computable_list_getD_pcp Computable.fst (Computable.fst.comp Computable.snd)
              (Computable.const (([] : List Bool), ([] : List Bool)))))))
  have hm : Computable (fun r : (BinaryPCPInstance × ℕ × ℕ) × ℕ =>
      (2, r.1.2.1, r.1.2.2, r.2)) :=
    Computable.pair (Computable.const 2)
      (Computable.pair (Computable.fst.comp (Computable.snd.comp Computable.fst))
        (Computable.pair (Computable.snd.comp (Computable.snd.comp Computable.fst)) Computable.snd))
  exact (computable_list_map_pcp _ hr hm).of_eq fun _ => rfl

def pcpDescsOfI (P : BinaryPCPInstance) (i : ℕ) : List (ℕ × ℕ × ℕ × ℕ) :=
  (List.range ((P.getD i ([], [])).1.length + 1)).flatMap (pcpDescsOfIU P i)

private lemma computable_pcpDescsOfI : Computable₂ pcpDescsOfI := by
  refine Computable₂.mk ?_
  have hr : Computable (fun x : BinaryPCPInstance × ℕ =>
      List.range ((x.1.getD x.2 ([], [])).1.length + 1)) :=
    computable_list_range_pcp.comp
      (Primrec.succ.to_comp.comp
        (Computable.list_length.comp
          (Computable.fst.comp
            (computable_list_getD_pcp Computable.fst Computable.snd
              (Computable.const (([] : List Bool), ([] : List Bool)))))))
  have g : Computable (fun r : (BinaryPCPInstance × ℕ) × ℕ =>
      ((r.1.1, r.1.2, r.2) : BinaryPCPInstance × ℕ × ℕ)) :=
    Computable.pair (Computable.fst.comp Computable.fst)
      (Computable.pair (Computable.snd.comp Computable.fst) Computable.snd)
  have hf : Computable (fun r : (BinaryPCPInstance × ℕ) × ℕ =>
      pcpDescsOfIU r.1.1 r.1.2 r.2) :=
    (computable_pcpDescsOfIU.comp g).of_eq fun _ => rfl
  have hmain : Computable (fun x : BinaryPCPInstance × ℕ =>
      (List.range ((x.1.getD x.2 ([], [])).1.length + 1)).flatMap (pcpDescsOfIU x.1 x.2)) :=
    computable_list_flatMap_pcp
      (fun r : (BinaryPCPInstance × ℕ) × ℕ => pcpDescsOfIU r.1.1 r.1.2 r.2) hr hf
  exact hmain.of_eq fun _ => rfl

def pcpAllTapeDescs (P : BinaryPCPInstance) : List (ℕ × ℕ × ℕ × ℕ) :=
  (0, 0, 0, 0) :: (1, 0, 0, 0) :: (List.range P.length).flatMap (pcpDescsOfI P)

private lemma computable_pcpAllTapeDescs : Computable pcpAllTapeDescs := by
  have hflat := computable_list_flatMap_pcp (fun r : BinaryPCPInstance × ℕ => pcpDescsOfI r.1 r.2)
    (computable_list_range_pcp.comp Computable.list_length) computable_pcpDescsOfI
  exact (Computable.list_cons.comp (Computable.const (0, 0, 0, 0))
    (Computable.list_cons.comp (Computable.const (1, 0, 0, 0)) hflat)).of_eq fun _ => rfl

def pcpValidBool (P : BinaryPCPInstance) : Bool :=
  P.all (fun p => !p.1.isEmpty && !p.2.isEmpty)

private lemma pcpValidBool_eq_true_iff (P : BinaryPCPInstance) :
    pcpValidBool P = true ↔ pcpValid P := by
  simp [pcpValidBool, pcpValid, List.all_eq_true]

private lemma computable_pcpValidBool : Computable pcpValidBool := by
  have h1 : Computable (fun q : BinaryPCPInstance × (List Bool × List Bool) =>
      decide (q.2.1.length = 0)) :=
    computable_eq_pcp (Computable.list_length.comp (Computable.fst.comp Computable.snd))
      (Computable.const 0)
  have h2 : Computable (fun q : BinaryPCPInstance × (List Bool × List Bool) =>
      decide (q.2.2.length = 0)) :=
    computable_eq_pcp (Computable.list_length.comp (Computable.snd.comp Computable.snd))
      (Computable.const 0)
  have hp : Computable (fun q : BinaryPCPInstance × (List Bool × List Bool) =>
      !q.2.1.isEmpty && !q.2.2.isEmpty) := by
    refine (Computable.cond h1 (Computable.const false)
      (Computable.cond h2 (Computable.const false) (Computable.const true))).of_eq fun q => ?_
    rcases q with ⟨P, l1, l2⟩
    cases l1 <;> cases l2 <;> simp
  exact computable_list_all_pcp _ Computable.id hp

def pcpStepRawArm (P : BinaryPCPInstance) (q : ℕ) (d : ℕ × ℕ × ℕ × ℕ) :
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

def pcpStepRaw (P : BinaryPCPInstance) (q : ℕ) (d : ℕ × ℕ × ℕ × ℕ) :
    Option (ℕ × (ℕ × ℕ × ℕ × ℕ) × ℕ) :=
  if pcpValidBool P then pcpStepRawArm P q d else none

private lemma computable_pcpStepRaw :
    Computable (fun x : BinaryPCPInstance × ℕ × (ℕ × ℕ × ℕ × ℕ) =>
      pcpStepRaw x.1 x.2.1 x.2.2) := by
  let Y := BinaryPCPInstance × (ℕ × ℕ × ℕ × ℕ)
  have hd1 : Computable (fun y : Y => y.2.1) := Computable.fst.comp Computable.snd
  have hi : Computable (fun y : Y => y.2.2.1) := Computable.fst.comp (Computable.snd.comp Computable.snd)
  have hu : Computable (fun y : Y => y.2.2.2.1) :=
    Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
  have hv : Computable (fun y : Y => y.2.2.2.2) :=
    Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
  have hp : Computable (fun y : Y => y.1.getD y.2.2.1 ([], [])) :=
    computable_list_getD_pcp Computable.fst hi (Computable.const (([] : List Bool), ([] : List Bool)))
  have hp1 : Computable (fun y : Y => (y.1.getD y.2.2.1 ([], [])).1) := Computable.fst.comp hp
  have hp2 : Computable (fun y : Y => (y.1.getD y.2.2.1 ([], [])).2) := Computable.snd.comp hp
  have hlen1 := Computable.list_length.comp hp1
  have hlen2 := Computable.list_length.comp hp2
  have hc1 := computable_list_getD_pcp hp1 hu (Computable.const false)
  have hc2 := computable_list_getD_pcp hp2 hv (Computable.const false)
  let mkSome : (Y → ℕ) → (Y → ℕ × ℕ × ℕ × ℕ) → (Y → ℕ) →
      Y → Option (ℕ × (ℕ × ℕ × ℕ × ℕ) × ℕ) :=
    fun fq fd fdir y => some (fq y, fd y, fdir y)
  have hsome : ∀ {fq fd fdir}, Computable fq → Computable fd → Computable fdir →
      Computable (mkSome fq fd fdir) := fun hfq hfd hfdir =>
    Computable.option_some.comp (Computable.pair hfq (Computable.pair hfd hfdir))
  have hnone : Computable (fun _ : Y => (none : Option (ℕ × (ℕ × ℕ × ℕ × ℕ) × ℕ))) :=
    Computable.const none
  have huv0 : Computable (fun y : Y => decide (y.2.2.2.1 = 0 ∧ y.2.2.2.2 = 0)) :=
    (Computable.cond (computable_eq_pcp hu (Computable.const 0))
      (computable_eq_pcp hv (Computable.const 0)) (Computable.const false)).of_eq fun y => by
      by_cases h1 : y.2.2.2.1 = 0 <;> by_cases h2 : y.2.2.2.2 = 0 <;> simp [h1, h2]
  have ha0 : Computable (fun y : Y => pcpStepRawArm y.1 0 y.2) :=
    (computable_ite_pcp (computable_eq_pcp hd1 (Computable.const 0))
      (Computable.const (some (1, (0, 0, 0, 0), 2))) hnone).of_eq fun y => rfl
  have ha1 : Computable (fun y : Y => pcpStepRawArm y.1 1 y.2) :=
    (computable_ite_pcp (computable_eq_pcp hd1 (Computable.const 2))
      (computable_ite_pcp huv0 (hsome (Computable.const 2) Computable.snd (Computable.const 2)) hnone)
      hnone).of_eq fun y => rfl
  have ha2 : Computable (fun y : Y => pcpStepRawArm y.1 2 y.2) :=
    (computable_ite_pcp (computable_eq_pcp hd1 (Computable.const 2))
      (computable_ite_pcp huv0 (hsome (Computable.const 2) Computable.snd (Computable.const 2)) hnone)
      (computable_ite_pcp (computable_eq_pcp hd1 (Computable.const 1))
        (Computable.const (some (3, (1, 0, 0, 0), 0))) hnone)).of_eq fun y => rfl
  have ha3 : Computable (fun y : Y => pcpStepRawArm y.1 3 y.2) :=
    (computable_ite_pcp (computable_eq_pcp hd1 (Computable.const 2))
      (hsome (Computable.const 3) Computable.snd (Computable.const 0))
      (computable_ite_pcp (computable_eq_pcp hd1 (Computable.const 0))
        (Computable.const (some (4, (0, 0, 0, 0), 2))) hnone)).of_eq fun y => rfl
  have ha4 : Computable (fun y : Y => pcpStepRawArm y.1 4 y.2) :=
    (computable_ite_pcp (computable_eq_pcp hd1 (Computable.const 2))
      (computable_ite_pcp (computable_nat_lt_pcp hu hlen1)
        (hsome (Computable.cond hc1 (Computable.const 6) (Computable.const 5))
          (Computable.pair (Computable.const 2)
            (Computable.pair hi (Computable.pair (Primrec.succ.to_comp.comp hu) hv)))
          (Computable.const 0))
        (hsome (Computable.const 4) Computable.snd (Computable.const 2)))
      (computable_ite_pcp (computable_eq_pcp hd1 (Computable.const 1))
        (Computable.const (some (9, (1, 0, 0, 0), 0))) hnone)).of_eq fun y => rfl
  have ha5 : Computable (fun y : Y => pcpStepRawArm y.1 5 y.2) :=
    (computable_ite_pcp (computable_eq_pcp hd1 (Computable.const 2))
      (hsome (Computable.const 5) Computable.snd (Computable.const 0))
      (computable_ite_pcp (computable_eq_pcp hd1 (Computable.const 0))
        (Computable.const (some (7, (0, 0, 0, 0), 2))) hnone)).of_eq fun y => rfl
  have ha6 : Computable (fun y : Y => pcpStepRawArm y.1 6 y.2) :=
    (computable_ite_pcp (computable_eq_pcp hd1 (Computable.const 2))
      (hsome (Computable.const 6) Computable.snd (Computable.const 0))
      (computable_ite_pcp (computable_eq_pcp hd1 (Computable.const 0))
        (Computable.const (some (8, (0, 0, 0, 0), 2))) hnone)).of_eq fun y => rfl
  have hbot_d' : Computable (fun y : Y => (2, y.2.2.1, y.2.2.2.1, y.2.2.2.2 + 1)) :=
    Computable.pair (Computable.const 2)
      (Computable.pair hi (Computable.pair hu (Primrec.succ.to_comp.comp hv)))
  have ha7 : Computable (fun y : Y => pcpStepRawArm y.1 7 y.2) :=
    (computable_ite_pcp (computable_eq_pcp hd1 (Computable.const 2))
      (computable_ite_pcp (computable_nat_lt_pcp hv hlen2)
        (computable_ite_pcp (computable_eq_pcp hc2 (Computable.const false))
          (hsome (Computable.const 3) hbot_d' (Computable.const 0)) hnone)
        (hsome (Computable.const 7) Computable.snd (Computable.const 2)))
      hnone).of_eq fun y => rfl
  have ha8 : Computable (fun y : Y => pcpStepRawArm y.1 8 y.2) :=
    (computable_ite_pcp (computable_eq_pcp hd1 (Computable.const 2))
      (computable_ite_pcp (computable_nat_lt_pcp hv hlen2)
        (computable_ite_pcp (computable_eq_pcp hc2 (Computable.const true))
          (hsome (Computable.const 3) hbot_d' (Computable.const 0)) hnone)
        (hsome (Computable.const 8) Computable.snd (Computable.const 2)))
      hnone).of_eq fun y => rfl
  have ha9 : Computable (fun y : Y => pcpStepRawArm y.1 9 y.2) :=
    (computable_ite_pcp (computable_eq_pcp hd1 (Computable.const 2))
      (hsome (Computable.const 9) Computable.snd (Computable.const 0))
      (computable_ite_pcp (computable_eq_pcp hd1 (Computable.const 0))
        (Computable.const (some (10, (0, 0, 0, 0), 2))) hnone)).of_eq fun y => rfl
  have ha10 : Computable (fun y : Y => pcpStepRawArm y.1 10 y.2) :=
    (computable_ite_pcp (computable_eq_pcp hd1 (Computable.const 2))
      (computable_ite_pcp (computable_eq_pcp hv hlen2)
        (hsome (Computable.const 10) Computable.snd (Computable.const 2)) hnone)
      (computable_ite_pcp (computable_eq_pcp hd1 (Computable.const 1))
        (Computable.const (some (11, (1, 0, 0, 0), 0))) hnone)).of_eq fun y => rfl
  have ha11 : Computable (fun y : Y => pcpStepRawArm y.1 11 y.2) :=
    (computable_ite_pcp (computable_eq_pcp hd1 (Computable.const 2))
      (hsome (Computable.const 11)
        (Computable.pair (Computable.const 2)
          (Computable.pair hi (Computable.pair (Computable.const 0) (Computable.const 0))))
        (Computable.const 0))
      (computable_ite_pcp (computable_eq_pcp hd1 (Computable.const 0))
        (Computable.const (some (0, (0, 0, 0, 0), 1))) hnone)).of_eq fun y => rfl
  let arms : Y → List (Option (ℕ × (ℕ × ℕ × ℕ × ℕ) × ℕ)) := fun y =>
    [pcpStepRawArm y.1 0 y.2, pcpStepRawArm y.1 1 y.2, pcpStepRawArm y.1 2 y.2,
     pcpStepRawArm y.1 3 y.2, pcpStepRawArm y.1 4 y.2, pcpStepRawArm y.1 5 y.2,
     pcpStepRawArm y.1 6 y.2, pcpStepRawArm y.1 7 y.2, pcpStepRawArm y.1 8 y.2,
     pcpStepRawArm y.1 9 y.2, pcpStepRawArm y.1 10 y.2, pcpStepRawArm y.1 11 y.2]
  have harms : Computable arms :=
    Computable.list_cons.comp ha0 <| Computable.list_cons.comp ha1 <|
    Computable.list_cons.comp ha2 <| Computable.list_cons.comp ha3 <|
    Computable.list_cons.comp ha4 <| Computable.list_cons.comp ha5 <|
    Computable.list_cons.comp ha6 <| Computable.list_cons.comp ha7 <|
    Computable.list_cons.comp ha8 <| Computable.list_cons.comp ha9 <|
    Computable.list_cons.comp ha10 <| Computable.list_cons.comp ha11 (Computable.const [])
  have hlookup : Computable (fun x : BinaryPCPInstance × ℕ × (ℕ × ℕ × ℕ × ℕ) =>
      pcpStepRawArm x.1 x.2.1 x.2.2) := by
    refine (computable_list_getD_pcp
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
    · simp [arms, pcpStepRawArm]
  exact (Computable.cond (computable_pcpValidBool.comp Computable.fst)
    hlookup (Computable.const none)).of_eq fun ⟨P, q, d⟩ => by
    simp only [pcpStepRaw]
    cases pcpValidBool P <;> simp

def pcpMkInlRule (P : BinaryPCPInstance) (q : ℕ) (d : ℕ × ℕ × ℕ × ℕ)
    (r : ℕ × (ℕ × ℕ × ℕ × ℕ) × ℕ) : RawPoly ℕ ℤ :=
  let lhs := [pcpInlCode P q, pcpDescToCode P d]
  let rhs :=
    if r.2.2 = 2 then [pcpDescToCode P r.2.1, pcpInlCode P r.1]
    else if r.2.2 = 1 then [pcpInlCode P r.1, pcpDescToCode P r.2.1]
    else [pcpInrCode P r.1, pcpDescToCode P r.2.1]
  [(lhs, (1 : ℤ)), (rhs, (-1 : ℤ))]

private lemma computable_pcpMkInlRule :
    Computable (fun x : (BinaryPCPInstance × ℕ × (ℕ × ℕ × ℕ × ℕ)) ×
        (ℕ × (ℕ × ℕ × ℕ × ℕ) × ℕ) =>
      pcpMkInlRule x.1.1 x.1.2.1 x.1.2.2 x.2) := by
  let Q := (BinaryPCPInstance × ℕ × (ℕ × ℕ × ℕ × ℕ)) × (ℕ × (ℕ × ℕ × ℕ × ℕ) × ℕ)
  have hP : Computable (fun q : Q => q.1.1) := Computable.fst.comp Computable.fst
  have hq0 : Computable (fun q : Q => q.1.2.1) := Computable.fst.comp (Computable.snd.comp Computable.fst)
  have hd0 : Computable (fun q : Q => q.1.2.2) := Computable.snd.comp (Computable.snd.comp Computable.fst)
  have hq1 : Computable (fun q : Q => q.2.1) := Computable.fst.comp Computable.snd
  have hd1 : Computable (fun q : Q => q.2.2.1) := Computable.fst.comp (Computable.snd.comp Computable.snd)
  have hdir : Computable (fun q : Q => q.2.2.2) := Computable.snd.comp (Computable.snd.comp Computable.snd)
  have hlhs : Computable (fun q : Q => [pcpInlCode q.1.1 q.1.2.1, pcpDescToCode q.1.1 q.1.2.2]) :=
    Computable.list_cons.comp (computable_pcpInlCode.comp hP hq0)
      (Computable.list_cons.comp (computable_pcpDescToCode.comp hP hd0) (Computable.const []))
  have hr2 : Computable (fun q : Q => [pcpDescToCode q.1.1 q.2.2.1, pcpInlCode q.1.1 q.2.1]) :=
    Computable.list_cons.comp (computable_pcpDescToCode.comp hP hd1)
      (Computable.list_cons.comp (computable_pcpInlCode.comp hP hq1) (Computable.const []))
  have hr1 : Computable (fun q : Q => [pcpInlCode q.1.1 q.2.1, pcpDescToCode q.1.1 q.2.2.1]) :=
    Computable.list_cons.comp (computable_pcpInlCode.comp hP hq1)
      (Computable.list_cons.comp (computable_pcpDescToCode.comp hP hd1) (Computable.const []))
  have hr0 : Computable (fun q : Q => [pcpInrCode q.1.1 q.2.1, pcpDescToCode q.1.1 q.2.2.1]) :=
    Computable.list_cons.comp (computable_pcpInrCode.comp hP hq1)
      (Computable.list_cons.comp (computable_pcpDescToCode.comp hP hd1) (Computable.const []))
  have hrhs := computable_ite_pcp (computable_eq_pcp hdir (Computable.const 2)) hr2
    (computable_ite_pcp (computable_eq_pcp hdir (Computable.const 1)) hr1 hr0)
  exact (Computable.list_cons.comp (Computable.pair hlhs (Computable.const (1 : ℤ)))
    (Computable.list_cons.comp (Computable.pair hrhs (Computable.const (-1 : ℤ)))
      (Computable.const []))).of_eq fun _ => rfl

def pcpQuadBinomGens (P : BinaryPCPInstance) : RawPolyList ℕ ℤ :=
  let letterGens := (pcpAllTapeDescs P).map (fun d => [([pcpDescToCode P d], (1 : ℤ))])
  let inlRuleGens := (List.range 12).flatMap (fun q =>
    (pcpAllTapeDescs P).filterMap (fun d =>
      (pcpStepRaw P q d).map (pcpMkInlRule P q d)))
  let inrRuleGens := (List.range 12).flatMap (fun q =>
    (pcpAllTapeDescs P).map (fun d =>
      [([pcpDescToCode P d, pcpInrCode P q], (1 : ℤ)),
       ([pcpInlCode P q, pcpDescToCode P d], (-1 : ℤ))]))
  letterGens ++ inlRuleGens ++ inrRuleGens

private lemma computable_pcpQuadBinomGens : Computable pcpQuadBinomGens := by
  have hlet : Computable (fun P : BinaryPCPInstance =>
      (pcpAllTapeDescs P).map (fun d => [([pcpDescToCode P d], (1 : ℤ))])) :=
    computable_list_map_pcp
      (fun q : BinaryPCPInstance × (ℕ × ℕ × ℕ × ℕ) => [([pcpDescToCode q.1 q.2], (1 : ℤ))])
      computable_pcpAllTapeDescs
      (Computable.list_cons.comp
        (Computable.pair (Computable.list_cons.comp computable_pcpDescToCode (Computable.const []))
          (Computable.const (1 : ℤ)))
        (Computable.const []))
  have hinl_d : Computable (fun x : (BinaryPCPInstance × ℕ) × (ℕ × ℕ × ℕ × ℕ) =>
      (pcpStepRaw x.1.1 x.1.2 x.2).map (pcpMkInlRule x.1.1 x.1.2 x.2)) := by
    have gopt : Computable (fun x : (BinaryPCPInstance × ℕ) × (ℕ × ℕ × ℕ × ℕ) =>
        ((x.1.1, x.1.2, x.2) : BinaryPCPInstance × ℕ × (ℕ × ℕ × ℕ × ℕ))) :=
      Computable.pair (Computable.fst.comp Computable.fst)
        (Computable.pair (Computable.snd.comp Computable.fst) Computable.snd)
    have hopt : Computable (fun x : (BinaryPCPInstance × ℕ) × (ℕ × ℕ × ℕ × ℕ) =>
        pcpStepRaw x.1.1 x.1.2 x.2) :=
      (computable_pcpStepRaw.comp gopt).of_eq fun _ => rfl
    have gmk : Computable (fun p : ((BinaryPCPInstance × ℕ) × (ℕ × ℕ × ℕ × ℕ)) ×
          (ℕ × (ℕ × ℕ × ℕ × ℕ) × ℕ) =>
        (((p.1.1.1, p.1.1.2, p.1.2), p.2) :
          (BinaryPCPInstance × ℕ × (ℕ × ℕ × ℕ × ℕ)) × (ℕ × (ℕ × ℕ × ℕ × ℕ) × ℕ))) :=
      Computable.pair
        (Computable.pair (Computable.fst.comp (Computable.fst.comp Computable.fst))
          (Computable.pair (Computable.snd.comp (Computable.fst.comp Computable.fst))
            (Computable.snd.comp Computable.fst)))
        Computable.snd
    have hmk : Computable (fun p : ((BinaryPCPInstance × ℕ) × (ℕ × ℕ × ℕ × ℕ)) ×
          (ℕ × (ℕ × ℕ × ℕ × ℕ) × ℕ) =>
        pcpMkInlRule p.1.1.1 p.1.1.2 p.1.2 p.2) :=
      (computable_pcpMkInlRule.comp gmk).of_eq fun _ => rfl
    have hstepOpt : Computable₂ (fun (z₁ : (BinaryPCPInstance × ℕ) × (ℕ × ℕ × ℕ × ℕ))
        (z₂ : ℕ × (ℕ × ℕ × ℕ × ℕ) × ℕ) =>
        some (pcpMkInlRule z₁.1.1 z₁.1.2 z₁.2 z₂)) :=
      (Computable.option_some.comp hmk).to₂
    exact (Computable.option_casesOn hopt (Computable.const none) hstepOpt).of_eq fun x => by
      cases pcpStepRaw x.1.1 x.1.2 x.2 <;> rfl
  have hinl_q : Computable (fun x : BinaryPCPInstance × ℕ =>
      (pcpAllTapeDescs x.1).filterMap (fun d =>
        (pcpStepRaw x.1 x.2 d).map (pcpMkInlRule x.1 x.2 d))) :=
    (computable_list_filterMap_pcp
      (fun x : (BinaryPCPInstance × ℕ) × (ℕ × ℕ × ℕ × ℕ) =>
        (pcpStepRaw x.1.1 x.1.2 x.2).map (pcpMkInlRule x.1.1 x.1.2 x.2))
      (computable_pcpAllTapeDescs.comp Computable.fst) hinl_d).of_eq fun _ => rfl
  have hinl : Computable (fun P : BinaryPCPInstance =>
      (List.range 12).flatMap (fun q =>
        (pcpAllTapeDescs P).filterMap (fun d =>
          (pcpStepRaw P q d).map (pcpMkInlRule P q d)))) :=
    (computable_list_flatMap_pcp
      (fun x : BinaryPCPInstance × ℕ =>
        (pcpAllTapeDescs x.1).filterMap (fun d =>
          (pcpStepRaw x.1 x.2 d).map (pcpMkInlRule x.1 x.2 d)))
      (Computable.const (List.range 12)) hinl_q).of_eq fun _ => rfl
  have hinr_d : Computable (fun x : (BinaryPCPInstance × ℕ) × (ℕ × ℕ × ℕ × ℕ) =>
      [([pcpDescToCode x.1.1 x.2, pcpInrCode x.1.1 x.1.2], (1 : ℤ)),
       ([pcpInlCode x.1.1 x.1.2, pcpDescToCode x.1.1 x.2], (-1 : ℤ))]) := by
    let X := (BinaryPCPInstance × ℕ) × (ℕ × ℕ × ℕ × ℕ)
    have hP : Computable (fun x : X => x.1.1) := Computable.fst.comp Computable.fst
    have hq : Computable (fun x : X => x.1.2) := Computable.snd.comp Computable.fst
    have hd : Computable (fun x : X => x.2) := Computable.snd
    have hlhs := Computable.list_cons.comp (computable_pcpDescToCode.comp hP hd)
      (Computable.list_cons.comp (computable_pcpInrCode.comp hP hq) (Computable.const []))
    have hrhs := Computable.list_cons.comp (computable_pcpInlCode.comp hP hq)
      (Computable.list_cons.comp (computable_pcpDescToCode.comp hP hd) (Computable.const []))
    exact Computable.list_cons.comp (Computable.pair hlhs (Computable.const (1 : ℤ)))
      (Computable.list_cons.comp (Computable.pair hrhs (Computable.const (-1 : ℤ)))
        (Computable.const []))
  have hinr_q : Computable (fun x : BinaryPCPInstance × ℕ =>
      (pcpAllTapeDescs x.1).map (fun d =>
        [([pcpDescToCode x.1 d, pcpInrCode x.1 x.2], (1 : ℤ)),
         ([pcpInlCode x.1 x.2, pcpDescToCode x.1 d], (-1 : ℤ))])) :=
    (computable_list_map_pcp
      (fun x : (BinaryPCPInstance × ℕ) × (ℕ × ℕ × ℕ × ℕ) =>
        [([pcpDescToCode x.1.1 x.2, pcpInrCode x.1.1 x.1.2], (1 : ℤ)),
         ([pcpInlCode x.1.1 x.1.2, pcpDescToCode x.1.1 x.2], (-1 : ℤ))])
      (computable_pcpAllTapeDescs.comp Computable.fst) hinr_d).of_eq fun _ => rfl
  have hinr : Computable (fun P : BinaryPCPInstance =>
      (List.range 12).flatMap (fun q =>
        (pcpAllTapeDescs P).map (fun d =>
          [([pcpDescToCode P d, pcpInrCode P q], (1 : ℤ)),
           ([pcpInlCode P q, pcpDescToCode P d], (-1 : ℤ))]))) :=
    (computable_list_flatMap_pcp
      (fun x : BinaryPCPInstance × ℕ =>
        (pcpAllTapeDescs x.1).map (fun d =>
          [([pcpDescToCode x.1 d, pcpInrCode x.1 x.2], (1 : ℤ)),
           ([pcpInlCode x.1 x.2, pcpDescToCode x.1 d], (-1 : ℤ))]))
      (Computable.const (List.range 12)) hinr_q).of_eq fun _ => rfl
  have hmain : Computable (fun P : BinaryPCPInstance =>
      ((pcpAllTapeDescs P).map (fun d => [([pcpDescToCode P d], (1 : ℤ))]) ++
       (List.range 12).flatMap (fun q =>
         (pcpAllTapeDescs P).filterMap (fun d =>
           (pcpStepRaw P q d).map (pcpMkInlRule P q d)))) ++
      (List.range 12).flatMap (fun q =>
        (pcpAllTapeDescs P).map (fun d =>
          [([pcpDescToCode P d, pcpInrCode P q], (1 : ℤ)),
           ([pcpInlCode P q, pcpDescToCode P d], (-1 : ℤ))]))) :=
    computable_list_append_pcp (computable_list_append_pcp hlet hinl) hinr
  exact hmain.of_eq fun _ => rfl

def pcpTapeToDesc (P : BinaryPCPInstance) : PCPTape P → ℕ × ℕ × ℕ × ℕ
  | .L => (0, 0, 0, 0)
  | .R => (1, 0, 0, 0)
  | .tile i u v => (2, i.1, u.1, v.1)

private lemma pcpTapeToDesc_injective (P : BinaryPCPInstance) :
    Function.Injective (pcpTapeToDesc P) := by
  intro a b h
  cases a with
  | L => cases b <;> simp [pcpTapeToDesc] at h ⊢
  | R => cases b <;> simp [pcpTapeToDesc] at h ⊢
  | tile i₁ u₁ v₁ =>
    cases b with
    | L | R => simp [pcpTapeToDesc] at h
    | tile i₂ u₂ v₂ =>
      simp only [pcpTapeToDesc, Prod.mk.injEq, true_and] at h
      have hi : i₁ = i₂ := Fin.ext h.1
      subst hi
      exact congrArg₂ (PCPTape.tile i₁) (Fin.ext h.2.1) (Fin.ext h.2.2)

private lemma mem_pcpAllTapeDescs_iff (P : BinaryPCPInstance) (d : ℕ × ℕ × ℕ × ℕ) :
    d ∈ pcpAllTapeDescs P ↔ ∃ a : PCPTape P, pcpTapeToDesc P a = d := by
  simp only [pcpAllTapeDescs, pcpDescsOfI, pcpDescsOfIU, List.mem_cons, List.mem_flatMap,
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

private lemma pcpAllTapeDescs_nodup (P : BinaryPCPInstance) :
    (pcpAllTapeDescs P).Nodup := by
  rw [pcpAllTapeDescs, List.nodup_cons, List.nodup_cons]
  refine ⟨?_, ?_, ?_⟩
  · simp [pcpDescsOfI, pcpDescsOfIU, List.mem_flatMap]
  · simp [pcpDescsOfI, pcpDescsOfIU, List.mem_flatMap]
  · refine List.nodup_flatMap.mpr ⟨?_, ?_⟩
    · intro i _
      dsimp only [pcpDescsOfI]
      refine List.nodup_flatMap.mpr ⟨?_, ?_⟩
      · intro u _
        dsimp only [pcpDescsOfIU]
        exact List.Nodup.map (fun v₁ v₂ h => by simp at h; exact h) List.nodup_range
      · refine (List.nodup_range).imp_of_mem fun {u₁ u₂} _ _ hne a ha hb => ?_
        simp only [pcpDescsOfIU, List.mem_map] at ha hb
        rcases ha with ⟨v₁, _, rfl⟩
        rcases hb with ⟨v₂, _, h⟩
        simp only [Prod.mk.injEq, true_and] at h
        exact hne h.1.symm
    · refine (List.nodup_range).imp_of_mem fun {i₁ i₂} _ _ hne a ha hb => ?_
      simp only [pcpDescsOfI, pcpDescsOfIU, List.mem_flatMap, List.mem_map] at ha hb
      rcases ha with ⟨u₁, _, v₁, _, rfl⟩
      rcases hb with ⟨u₂, _, v₂, _, h⟩
      simp only [Prod.mk.injEq, true_and] at h
      exact hne h.1.symm

private lemma pcpDescToCode_lt_tapeLimit (P : BinaryPCPInstance) (a : PCPTape P) :
    pcpDescToCode P (pcpTapeToDesc P a) < pcpTapeLimit P := by
  cases a with
  | L => dsimp [pcpDescToCode, pcpTapeToDesc, pcpTapeLimit]; omega
  | R => dsimp [pcpDescToCode, pcpTapeToDesc, pcpTapeLimit]; omega
  | tile i u v =>
    have hm := pcpMaxDim_ge P (P[i]) (List.getElem_mem i.isLt)
    have hu : u.1 < pcpMaxDim P := by omega
    have hv : v.1 < pcpMaxDim P := by omega
    have hmul1 : i.1 * pcpMaxDim P + u.1 < P.length * pcpMaxDim P := by
      have h1 : i.1 + 1 ≤ P.length := i.isLt
      nlinarith
    have hmul2 : (i.1 * pcpMaxDim P + u.1) * pcpMaxDim P + v.1 <
        P.length * (pcpMaxDim P * pcpMaxDim P) := by
      have h1 : i.1 * pcpMaxDim P + u.1 + 1 ≤ P.length * pcpMaxDim P := hmul1
      have hpos : 0 < pcpMaxDim P := by dsimp only [pcpMaxDim]; omega
      nlinarith
    dsimp only [pcpDescToCode, pcpTapeToDesc, pcpTapeLimit]
    rw [ite_eq_right (by decide), ite_eq_right (by decide)]
    omega

private lemma pcpDescToCode_inj_on_tape (P : BinaryPCPInstance) :
    Function.Injective (fun a : PCPTape P => pcpDescToCode P (pcpTapeToDesc P a)) := by
  have hbase : ∀ {a₁ b₁ a₂ b₂ M : ℕ}, b₁ < M → b₂ < M →
      a₁ * M + b₁ = a₂ * M + b₂ → a₁ = a₂ ∧ b₁ = b₂ := by
    intro a₁ b₁ a₂ b₂ M hb₁ hb₂ heq
    have ha : a₁ = a₂ := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · have : a₁ + 1 ≤ a₂ := h; nlinarith
      · have : a₂ + 1 ≤ a₁ := h; nlinarith
    subst ha
    exact ⟨rfl, by omega⟩
  intro a b h
  cases a with
  | L =>
    cases b with
    | L => rfl
    | R => dsimp [pcpDescToCode, pcpTapeToDesc] at h; omega
    | tile =>
      dsimp only [pcpDescToCode, pcpTapeToDesc] at h
      rw [ite_eq_left rfl, ite_eq_right (by decide), ite_eq_right (by decide)] at h; omega
  | R =>
    cases b with
    | L => dsimp [pcpDescToCode, pcpTapeToDesc] at h; omega
    | R => rfl
    | tile =>
      dsimp only [pcpDescToCode, pcpTapeToDesc] at h
      rw [ite_eq_right (by decide), ite_eq_left rfl, ite_eq_right (by decide), ite_eq_right (by decide)] at h; omega
  | tile i₁ u₁ v₁ =>
    cases b with
    | L =>
      dsimp only [pcpDescToCode, pcpTapeToDesc] at h
      rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl] at h; omega
    | R =>
      dsimp only [pcpDescToCode, pcpTapeToDesc] at h
      rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl] at h; omega
    | tile i₂ u₂ v₂ =>
      dsimp only [pcpDescToCode, pcpTapeToDesc] at h
      rw [ite_eq_right (by decide), ite_eq_right (by decide)] at h
      rw [Nat.add_assoc 2, Nat.add_assoc 2] at h
      have h1 : (i₁.1 * pcpMaxDim P + u₁.1) * pcpMaxDim P + v₁.1 =
          (i₂.1 * pcpMaxDim P + u₂.1) * pcpMaxDim P + v₂.1 := Nat.add_left_cancel h
      have hm₁ := pcpMaxDim_ge P (P[i₁]) (List.getElem_mem i₁.isLt)
      have hm₂ := pcpMaxDim_ge P (P[i₂]) (List.getElem_mem i₂.isLt)
      obtain ⟨h1a, hv⟩ := hbase (by omega) (by omega) h1
      obtain ⟨hi, hu⟩ := hbase (by omega) (by omega) h1a
      have hi' : i₁ = i₂ := Fin.ext hi
      subst hi'
      exact congrArg₂ (PCPTape.tile i₁) (Fin.ext hu) (Fin.ext hv)

private def tmDirToNat : TMDir → ℕ
  | .left => 0
  | .stay => 1
  | .right => 2

private lemma pcpStepRaw_eq (P : BinaryPCPInstance) (q : PCPState) (s : PCPTape P) :
    pcpStepRaw P (pcpStateToFin q).1 (pcpTapeToDesc P s) =
      (pcpStep P q s).map (fun r => ((pcpStateToFin r.1).1, pcpTapeToDesc P r.2.1, tmDirToNat r.2.2)) := by
  by_cases hval : pcpValid P
  · have hvb : pcpValidBool P = true := (pcpValidBool_eq_true_iff P).mpr hval
    cases q with
    | start =>
      cases s <;>
        simp [pcpStepRaw, pcpStepRawArm, pcpStep, hval, hvb, pcpStateToFin, pcpTapeToDesc, tmDirToNat]
    | first =>
      cases s with
      | L | R => simp [pcpStepRaw, pcpStepRawArm, pcpStep, hval, hvb, pcpStateToFin, pcpTapeToDesc]
      | tile i u v =>
        simp [pcpStepRaw, pcpStepRawArm, pcpStep, hval, hvb, pcpStateToFin, pcpTapeToDesc]
        split_ifs <;> simp [tmDirToNat]
    | validate =>
      cases s with
      | L | R =>
        simp [pcpStepRaw, pcpStepRawArm, pcpStep, hval, hvb, pcpStateToFin, pcpTapeToDesc, tmDirToNat]
      | tile i u v =>
        simp [pcpStepRaw, pcpStepRawArm, pcpStep, hval, hvb, pcpStateToFin, pcpTapeToDesc]
        split_ifs <;> simp [tmDirToNat]
    | rewindTop =>
      cases s <;>
        simp [pcpStepRaw, pcpStepRawArm, pcpStep, hval, hvb, pcpStateToFin, pcpTapeToDesc, tmDirToNat]
    | top =>
      cases s with
      | L | R =>
        simp [pcpStepRaw, pcpStepRawArm, pcpStep, hval, hvb, pcpStateToFin, pcpTapeToDesc, tmDirToNat]
      | tile i u v =>
        have hp : P.getD i.1 ([], []) = P[i] := List.getD_eq_getElem P ([], []) i.isLt
        simp only [pcpStepRaw, pcpStepRawArm, pcpStep, hval, hvb, not_true_eq_false, ↓reduceIte,
          pcpStateToFin, pcpTapeToDesc, Fin.coe_ofNat_eq_mod, Nat.reduceMod, hp]
        by_cases hlt : u.1 < (P[i]).1.length
        · have hc : (P[i]).1.getD u.1 false = (P[i]).1[u.1]'hlt :=
            List.getD_eq_getElem (P[i]).1 false hlt
          rw [ite_eq_left hlt, dite_eq_left hlt]
          simp only [hc, Option.map_some, Option.some.injEq, Prod.mk.injEq]
          cases (P[i]).1[u.1]'hlt <;> simp [tmDirToNat]
        · rw [ite_eq_right hlt, dite_eq_right hlt]
          simp [tmDirToNat]
    | rewindBottom cb =>
      cases cb <;> cases s <;>
        simp [pcpStepRaw, pcpStepRawArm, pcpStep, hval, hvb, pcpStateToFin, pcpTapeToDesc, tmDirToNat]
    | bottom cb =>
      cases cb with
      | false =>
        cases s with
        | L | R => simp [pcpStepRaw, pcpStepRawArm, pcpStep, hval, hvb, pcpStateToFin, pcpTapeToDesc]
        | tile i u v =>
          have hp : P.getD i.1 ([], []) = P[i] := List.getD_eq_getElem P ([], []) i.isLt
          simp only [pcpStepRaw, pcpStepRawArm, pcpStep, hval, hvb, not_true_eq_false, ↓reduceIte,
            pcpStateToFin, pcpTapeToDesc, Fin.coe_ofNat_eq_mod, Nat.reduceMod, hp]
          by_cases hlt : v.1 < (P[i]).2.length
          · have hc : (P[i]).2.getD v.1 false = (P[i]).2[v.1]'hlt :=
              List.getD_eq_getElem (P[i]).2 false hlt
            rw [ite_eq_left hlt, dite_eq_left hlt]
            simp only [hc]
            cases (P[i]).2[v.1]'hlt <;> simp [tmDirToNat]
          · rw [ite_eq_right hlt, dite_eq_right hlt]
            simp [tmDirToNat]
      | true =>
        cases s with
        | L | R => simp [pcpStepRaw, pcpStepRawArm, pcpStep, hval, hvb, pcpStateToFin, pcpTapeToDesc]
        | tile i u v =>
          have hp : P.getD i.1 ([], []) = P[i] := List.getD_eq_getElem P ([], []) i.isLt
          simp only [pcpStepRaw, pcpStepRawArm, pcpStep, hval, hvb, not_true_eq_false, ↓reduceIte,
            pcpStateToFin, pcpTapeToDesc, Fin.coe_ofNat_eq_mod, Nat.reduceMod, hp]
          by_cases hlt : v.1 < (P[i]).2.length
          · have hc : (P[i]).2.getD v.1 false = (P[i]).2[v.1]'hlt :=
              List.getD_eq_getElem (P[i]).2 false hlt
            rw [ite_eq_left hlt, dite_eq_left hlt]
            simp only [hc]
            cases (P[i]).2[v.1]'hlt <;> simp [tmDirToNat]
          · rw [ite_eq_right hlt, dite_eq_right hlt]
            simp [tmDirToNat]
    | rewindEnd =>
      cases s <;>
        simp [pcpStepRaw, pcpStepRawArm, pcpStep, hval, hvb, pcpStateToFin, pcpTapeToDesc, tmDirToNat]
    | endState =>
      cases s with
      | L | R =>
        simp [pcpStepRaw, pcpStepRawArm, pcpStep, hval, hvb, pcpStateToFin, pcpTapeToDesc, tmDirToNat]
      | tile i u v =>
        have hp : P.getD i.1 ([], []) = P[i] := by
          simp [List.getD_eq_getElem?_getD]
        simp only [pcpStepRaw, pcpStepRawArm, pcpStep, hval, hvb, not_true_eq_false, ↓reduceIte,
          pcpStateToFin, pcpTapeToDesc, Fin.coe_ofNat_eq_mod, Nat.reduceMod, hp]
        split_ifs <;> simp [tmDirToNat]
    | reset =>
      cases s <;>
        simp [pcpStepRaw, pcpStepRawArm, pcpStep, hval, hvb, pcpStateToFin, pcpTapeToDesc, tmDirToNat]
  · have hvb : pcpValidBool P = false := by
      cases h : pcpValidBool P
      · rfl
      · exact absurd ((pcpValidBool_eq_true_iff P).mp h) hval
    simp [pcpStepRaw, pcpStep, hval, hvb]

private lemma pcpStepRaw_mem_descs {P : BinaryPCPInstance} {q : ℕ} {d : ℕ × ℕ × ℕ × ℕ}
    {r : ℕ × (ℕ × ℕ × ℕ × ℕ) × ℕ} (hq : q < 12) (hd : d ∈ pcpAllTapeDescs P)
    (hr : pcpStepRaw P q d = some r) :
    r.1 < 12 ∧ r.2.1 ∈ pcpAllTapeDescs P := by
  let q₀ := finToPcpState ⟨q, hq⟩
  have hq₀ : (pcpStateToFin q₀).1 = q := congrArg Fin.val (pcpStateEquiv.right_inv ⟨q, hq⟩)
  obtain ⟨a, rfl⟩ := (mem_pcpAllTapeDescs_iff P d).mp hd
  rw [← hq₀, pcpStepRaw_eq, Option.map_eq_some_iff] at hr
  rcases hr with ⟨⟨q', a', dir⟩, _, rfl⟩
  exact ⟨(pcpStateToFin q').isLt, (mem_pcpAllTapeDescs_iff P _).mpr ⟨a', rfl⟩⟩

lemma pcpQuadBinomGens_valid (P : BinaryPCPInstance) :
    ∀ g ∈ pcpQuadBinomGens P, IsLetterOrQuadBinom (pcpNumVars P) g := by
  have hdesc_lt : ∀ d ∈ pcpAllTapeDescs P, pcpDescToCode P d < pcpNumVars P := by
    intro d hd
    obtain ⟨a, rfl⟩ := (mem_pcpAllTapeDescs_iff P d).mp hd
    have := pcpDescToCode_lt_tapeLimit P a
    dsimp only [pcpNumVars]; omega
  have hinl_lt : ∀ q < 12, pcpInlCode P q < pcpNumVars P := fun q hq => by
    dsimp only [pcpInlCode, pcpNumVars]; omega
  have hinr_lt : ∀ q < 12, pcpInrCode P q < pcpNumVars P := fun q hq => by
    dsimp only [pcpInrCode, pcpNumVars]; omega
  intro g hg
  simp only [pcpQuadBinomGens, pcpMkInlRule, List.mem_append, List.mem_map, List.mem_flatMap,
    List.mem_filterMap, List.mem_range, Option.map_eq_some_iff] at hg
  rcases hg with (⟨d, hd, rfl⟩ | ⟨q, hq, d, hd, r, hr, rfl⟩) | ⟨q, hq, d, hd, rfl⟩
  · left
    exact ⟨pcpDescToCode P d, hdesc_lt d hd, rfl⟩
  · right
    obtain ⟨hq', hd'⟩ := pcpStepRaw_mem_descs hq hd hr
    split_ifs <;> refine ⟨_, _, _, _, ?_, ?_, ?_, ?_, rfl⟩
    all_goals first | exact hinl_lt _ hq | exact hinl_lt _ hq' | exact hinr_lt _ hq' |
      exact hdesc_lt _ hd | exact hdesc_lt _ hd'
  · right
    exact ⟨_, _, _, _, hdesc_lt d hd, hinr_lt q hq, hinl_lt q hq, hdesc_lt d hd, rfl⟩

def pcpToQuadBinom (P : BinaryPCPInstance) : QuadBinomInput :=
  ⟨(pcpNumVars P, pcpQuadBinomGens P), pcpQuadBinomGens_valid P⟩

private lemma computable_pcpToQuadBinom : Computable pcpToQuadBinom := by
  rw [← @Computable.encode_iff _ QuadBinomInput]
  have hpair : Computable (fun P : BinaryPCPInstance => (pcpNumVars P, pcpQuadBinomGens P)) :=
    Computable.pair computable_pcpNumVars computable_pcpQuadBinomGens
  exact (Computable.encode.comp hpair).of_eq fun _ => rfl

/-- Apply a common-length binary code to a list of letters and quadratic binomials. -/
def encodeQuadBinomToSignedTwoLetter (input : QuadBinomInput) : SignedTwoLetterInput :=
  ⟨input.1.2.map (encodeRawPolyToBinary input.1.1), by
    intro g hg
    rw [List.mem_map] at hg
    rcases hg with ⟨g₀, hg₀, rfl⟩
    have hv := input.2 g₀ hg₀
    rcases hv with ⟨x, hx, rfl⟩ | ⟨x₁, y₁, x₂, y₂, hx₁, hy₁, hx₂, hy₂, rfl⟩
    · have hw : encodeWordToBinary input.1.1 [x] = some (binaryFixedLenCode input.1.1 ⟨x, hx⟩) := by
        simp [encodeWordToBinary, hx]
      left
      refine ⟨binaryFixedLenCode input.1.1 ⟨x, hx⟩, ?_⟩
      simp [encodeRawPolyToBinary, hw]
    · have hw₁ : encodeWordToBinary input.1.1 [x₁, y₁] =
          some (binaryFixedLenCode input.1.1 ⟨x₁, hx₁⟩ ++
            binaryFixedLenCode input.1.1 ⟨y₁, hy₁⟩) := by
        simp [encodeWordToBinary, hx₁, hy₁]
      have hw₂ : encodeWordToBinary input.1.1 [x₂, y₂] =
          some (binaryFixedLenCode input.1.1 ⟨x₂, hx₂⟩ ++
            binaryFixedLenCode input.1.1 ⟨y₂, hy₂⟩) := by
        simp [encodeWordToBinary, hx₂, hy₂]
      right
      refine ⟨binaryFixedLenCode input.1.1 ⟨x₁, hx₁⟩ ++
          binaryFixedLenCode input.1.1 ⟨y₁, hy₁⟩,
        binaryFixedLenCode input.1.1 ⟨x₂, hx₂⟩ ++
          binaryFixedLenCode input.1.1 ⟨y₂, hy₂⟩, ?_, ?_⟩
      · simp [List.length_append, binaryFixedLenCode_length]
      · simp [encodeRawPolyToBinary, hw₁, hw₂]⟩

def pcpToSignedTwoLetter (P : BinaryPCPInstance) : SignedTwoLetterInput :=
  encodeQuadBinomToSignedTwoLetter (pcpToQuadBinom P)

private lemma computable_encodeWordToBinary : Computable₂ encodeWordToBinary := by
  refine Computable₂.mk ?_
  have hw : Computable (fun q : ℕ × List ℕ => q.2) := Computable.snd
  have hall : Computable (fun q : ℕ × List ℕ => q.2.all (fun a => decide (a < q.1))) :=
    computable_list_all_pcp (fun r : (ℕ × List ℕ) × ℕ => decide (r.2 < r.1.1))
      hw (computable_nat_lt_pcp Computable.snd (Computable.fst.comp Computable.fst))
  have hcode : Computable (fun r : (ℕ × List ℕ) × ℕ =>
      List.replicate r.2 (0 : Fin 2) ++ [1] ++ List.replicate (r.1.1 - 1 - r.2) 0) :=
    computable_list_append_pcp
      (computable_list_append_pcp
        (computable_list_replicate_pcp Computable.snd (Computable.const (0 : Fin 2)))
        (Computable.const [(1 : Fin 2)]))
      (computable_list_replicate_pcp
        (Primrec.nat_sub.to_comp.comp
          (Primrec.nat_sub.to_comp.comp (Computable.fst.comp Computable.fst) (Computable.const 1))
          Computable.snd)
        (Computable.const (0 : Fin 2)))
  have hflat : Computable (fun q : ℕ × List ℕ =>
      q.2.flatMap (fun a => List.replicate a (0 : Fin 2) ++ [1] ++ List.replicate (q.1 - 1 - a) 0)) :=
    computable_list_flatMap_pcp _ hw hcode
  refine (Computable.cond hall (Computable.option_some.comp hflat) (Computable.const none)).of_eq
    fun ⟨n, w⟩ => ?_
  dsimp only [encodeWordToBinary]
  by_cases h : ∀ a ∈ w, a < n
  · have hall' : w.all (fun a => decide (a < n)) = true :=
      List.all_eq_true.mpr fun a ha => decide_eq_true (h a ha)
    rw [hall', Bool.cond_true, ite_eq_left h]
    congr 1
    clear hall'
    induction w with
    | nil => rfl
    | cons a ws ih =>
      have ha : a < n := h a List.mem_cons_self
      rw [List.flatMap_cons, List.flatMap_cons, ih (fun b hb => h b (List.mem_cons_of_mem a hb))]
      simp [dite_eq_left ha, binaryFixedLenCode]
  · have hall' : w.all (fun a => decide (a < n)) = false := by
      cases hc : w.all (fun a => decide (a < n))
      · rfl
      · exact absurd (fun a ha => of_decide_eq_true (List.all_eq_true.mp hc a ha)) h
    rw [hall', Bool.cond_false, ite_eq_right h]

private lemma computable_encodeRawPolyToBinaryInt :
    Computable₂ (encodeRawPolyToBinary (K := ℤ)) := by
  refine Computable₂.mk ?_
  let step : (ℕ × RawPoly ℕ ℤ) × (List ℕ × ℤ) → Option (List (Fin 2) × ℤ) := fun r =>
    match encodeWordToBinary r.1.1 r.2.1 with
    | none => none
    | some w' => some (w', r.2.2)
  have hstep : Computable step := by
    have hopt : Computable (fun r : (ℕ × RawPoly ℕ ℤ) × (List ℕ × ℤ) =>
        encodeWordToBinary r.1.1 r.2.1) :=
      computable_encodeWordToBinary.comp
        (Computable.fst.comp Computable.fst) (Computable.fst.comp Computable.snd)
    exact (Computable.option_casesOn hopt (Computable.const none)
      (Computable.option_some.comp
        (Computable.pair Computable.snd
          (Computable.snd.comp (Computable.snd.comp Computable.fst)))).to₂).of_eq fun r => by
      dsimp only [step]
      cases encodeWordToBinary r.1.1 r.2.1 <;> rfl
  refine (computable_list_filterMap_pcp step Computable.snd hstep).of_eq fun ⟨n, p⟩ => ?_
  dsimp only [encodeRawPolyToBinary]
  induction p with
  | nil => rfl
  | cons t ts ih =>
    rw [List.filterMap_cons, List.filterMap_cons, ih]
    dsimp only [step]
    cases encodeWordToBinary n t.1 <;> rfl


theorem computable_encodeQuadBinomToSignedTwoLetter :
    Computable encodeQuadBinomToSignedTwoLetter := by
  have hval : Computable (fun x : QuadBinomInput => x.1) := by
    have h : Computable (fun x : QuadBinomInput =>
        (Encodable.decode₂ (α := ℕ × RawPolyList ℕ ℤ) (Encodable.encode x)).getD (0, [])) :=
      Computable.option_getD (Primrec.decode₂.to_comp.comp Computable.encode) (Computable.const _)
    refine h.of_eq fun x => ?_
    change (Encodable.decode₂ (α := ℕ × RawPolyList ℕ ℤ) (Encodable.encode x.1)).getD
      (0, []) = x.1
    simp [Encodable.decode₂_encode]
  rw [← @Computable.encode_iff _ SignedTwoLetterInput]
  have henc : Computable (fun x : QuadBinomInput =>
      x.1.2.map (encodeRawPolyToBinary x.1.1)) :=
    computable_list_map_pcp
      (fun q : QuadBinomInput × RawPoly ℕ ℤ => encodeRawPolyToBinary q.1.1.1 q.2)
      (Computable.snd.comp hval)
      (computable_encodeRawPolyToBinaryInt.comp
        (Computable.fst.comp (hval.comp Computable.fst)) Computable.snd)
  exact (Computable.encode.comp henc).of_eq fun _ => rfl

private lemma computable_pcpToSignedTwoLetter : Computable pcpToSignedTwoLetter :=
  computable_encodeQuadBinomToSignedTwoLetter.comp computable_pcpToQuadBinom


def pcpVarEmbed (P : BinaryPCPInstance) :
    PCPTape P ⊕ ((PCPState ⊕ PCPState) × Fin 1) → Fin (pcpNumVars P)
  | Sum.inl a => ⟨pcpDescToCode P (pcpTapeToDesc P a), by
      have := pcpDescToCode_lt_tapeLimit P a; dsimp only [pcpNumVars]; omega⟩
  | Sum.inr (Sum.inl q, _) => ⟨pcpInlCode P (pcpStateToFin q).1, by
      have := (pcpStateToFin q).isLt; dsimp only [pcpInlCode, pcpNumVars]; omega⟩
  | Sum.inr (Sum.inr q, _) => ⟨pcpInrCode P (pcpStateToFin q).1, by
      have := (pcpStateToFin q).isLt; dsimp only [pcpInrCode, pcpNumVars]; omega⟩

private lemma pcpVarEmbed_injective (P : BinaryPCPInstance) :
    Function.Injective (pcpVarEmbed P) := by
  intro x₁ x₂ h
  rcases x₁ with a₁ | ⟨q₁ | q₁, j₁⟩ <;> rcases x₂ with a₂ | ⟨q₂ | q₂, j₂⟩
  · exact congrArg Sum.inl (pcpDescToCode_inj_on_tape P (congrArg Fin.val h))
  · exfalso; have h1 := pcpDescToCode_lt_tapeLimit P a₁
    have hv := congrArg Fin.val h; dsimp [pcpVarEmbed, pcpInlCode] at hv; omega
  · exfalso; have h1 := pcpDescToCode_lt_tapeLimit P a₁
    have hv := congrArg Fin.val h; dsimp [pcpVarEmbed, pcpInrCode] at hv; omega
  · exfalso; have h1 := pcpDescToCode_lt_tapeLimit P a₂
    have hv := congrArg Fin.val h; dsimp [pcpVarEmbed, pcpInlCode] at hv; omega
  · have hv := congrArg Fin.val h
    simp only [pcpVarEmbed, pcpInlCode] at hv
    have hq : q₁ = q₂ := pcpStateEquiv.injective (Fin.ext (by
      change (pcpStateToFin q₁).1 = (pcpStateToFin q₂).1; omega))
    subst hq; rw [Fin.eq_zero j₁, Fin.eq_zero j₂]
  · exfalso
    have hq1 := (pcpStateToFin q₁).isLt
    have hv := congrArg Fin.val h
    simp only [pcpVarEmbed, pcpInlCode, pcpInrCode] at hv
    omega
  · exfalso; have h1 := pcpDescToCode_lt_tapeLimit P a₂
    have hv := congrArg Fin.val h; dsimp [pcpVarEmbed, pcpInrCode] at hv; omega
  · exfalso
    have hq2 := (pcpStateToFin q₂).isLt
    have hv := congrArg Fin.val h
    simp only [pcpVarEmbed, pcpInlCode, pcpInrCode] at hv
    omega
  · have hv := congrArg Fin.val h
    simp only [pcpVarEmbed, pcpInrCode] at hv
    have hq : q₁ = q₂ := pcpStateEquiv.injective (Fin.ext (by
      change (pcpStateToFin q₁).1 = (pcpStateToFin q₂).1; omega))
    subst hq; rw [Fin.eq_zero j₁, Fin.eq_zero j₂]

noncomputable def pcpVarLift (K : Type*) [Field K] (P : BinaryPCPInstance) :
    FreeAlgebra K (PCPTape P ⊕ ((PCPState ⊕ PCPState) × Fin 1)) →ₐ[K]
      FreeAlgebra K (Fin (pcpNumVars P)) :=
  FreeAlgebra.lift K (fun x => FreeAlgebra.ι K (pcpVarEmbed P x))

lemma pcpVarLift_injective (K : Type*) [Field K] (P : BinaryPCPInstance) :
    Function.Injective (pcpVarLift K P) := by
  let invFun : Fin (pcpNumVars P) → FreeAlgebra K (PCPTape P ⊕ ((PCPState ⊕ PCPState) × Fin 1)) :=
    fun k => if h : ∃ x, pcpVarEmbed P x = k then FreeAlgebra.ι K (Classical.choose h) else 0
  let ψ : FreeAlgebra K (Fin (pcpNumVars P)) →ₐ[K]
      FreeAlgebra K (PCPTape P ⊕ ((PCPState ⊕ PCPState) × Fin 1)) :=
    FreeAlgebra.lift K invFun
  have hcomp : ψ.comp (pcpVarLift K P) = AlgHom.id K _ := by
    ext x
    simp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.id_apply, pcpVarLift,
      FreeAlgebra.lift_ι_apply, ψ, invFun]
    have hex : ∃ y, pcpVarEmbed P y = pcpVarEmbed P x := ⟨x, rfl⟩
    rw [dite_eq_left hex]
    exact congrArg (FreeAlgebra.ι K) (pcpVarEmbed_injective P (Classical.choose_spec hex))
  intro a b hab
  have := congrArg ψ hab
  change (ψ.comp (pcpVarLift K P)) a = (ψ.comp (pcpVarLift K P)) b at this
  rwa [hcomp] at this

def pcpIdxToRawPoly (K : Type*) [Field K] (P : BinaryPCPInstance) :
    PCPTape P ⊕ (FTMRuleIdx (pcpMachine K P) × Fin 1) → RawPoly ℕ ℤ
  | Sum.inl a => [([pcpDescToCode P (pcpTapeToDesc P a)], 1)]
  | Sum.inr (Sum.inl ⟨(q, β), h⟩, _) =>
    let res := (pcpStep P q β).get h
    let lhs := [pcpInlCode P (pcpStateToFin q).1, pcpDescToCode P (pcpTapeToDesc P β)]
    let rhs := match res.2.2 with
      | .right => [pcpDescToCode P (pcpTapeToDesc P res.2.1), pcpInlCode P (pcpStateToFin res.1).1]
      | .stay => [pcpInlCode P (pcpStateToFin res.1).1, pcpDescToCode P (pcpTapeToDesc P res.2.1)]
      | .left => [pcpInrCode P (pcpStateToFin res.1).1, pcpDescToCode P (pcpTapeToDesc P res.2.1)]
    [(lhs, 1), (rhs, -1)]
  | Sum.inr (Sum.inr (q', α), _) =>
    [([pcpDescToCode P (pcpTapeToDesc P α), pcpInrCode P (pcpStateToFin q').1], 1),
     ([pcpInlCode P (pcpStateToFin q').1, pcpDescToCode P (pcpTapeToDesc P α)], -1)]

private lemma evalRawPolyFin_pcpIdxToRawPoly (K : Type*) [Field K] (P : BinaryPCPInstance)
    (g : PCPTape P ⊕ (FTMRuleIdx (pcpMachine K P) × Fin 1)) :
    evalRawPolyFin (pcpNumVars P) ((pcpIdxToRawPoly K P g).mapCoeff (Int.cast : ℤ → K)) =
      pcpVarLift K P ((pcpWRS K P).evalHom (FreeAlgebra.ι K g)) := by
  have hl_tape : ∀ a : PCPTape P,
      liftWordFin (K := K) (pcpNumVars P) [pcpDescToCode P (pcpTapeToDesc P a)] =
        pcpVarLift K P (FreeAlgebra.ι K (Sum.inl a)) := by
    intro a
    have ha := pcpDescToCode_lt_tapeLimit P a
    have hlt : pcpDescToCode P (pcpTapeToDesc P a) < pcpNumVars P := by dsimp [pcpNumVars]; omega
    simp [liftWordFin, dite_eq_left hlt, pcpVarLift, pcpVarEmbed]
  have hl_inl : ∀ (q : PCPState) (a : PCPTape P),
      liftWordFin (K := K) (pcpNumVars P)
          [pcpInlCode P (pcpStateToFin q).1, pcpDescToCode P (pcpTapeToDesc P a)] =
        pcpVarLift K P (FreeAlgebra.ι K (Sum.inr (Sum.inl q, 0)) * FreeAlgebra.ι K (Sum.inl a)) := by
    intro q a
    have ha : pcpDescToCode P (pcpTapeToDesc P a) < pcpNumVars P := by
      have := pcpDescToCode_lt_tapeLimit P a; dsimp [pcpNumVars]; omega
    have hq : pcpInlCode P (pcpStateToFin q).1 < pcpNumVars P := by
      have := (pcpStateToFin q).isLt; dsimp [pcpInlCode, pcpNumVars]; omega
    simp [liftWordFin, dite_eq_left ha, dite_eq_left hq, pcpVarLift, pcpVarEmbed]
  have hl_tape_inl : ∀ (a : PCPTape P) (q : PCPState),
      liftWordFin (K := K) (pcpNumVars P)
          [pcpDescToCode P (pcpTapeToDesc P a), pcpInlCode P (pcpStateToFin q).1] =
        pcpVarLift K P (FreeAlgebra.ι K (Sum.inl a) * FreeAlgebra.ι K (Sum.inr (Sum.inl q, 0))) := by
    intro a q
    have ha : pcpDescToCode P (pcpTapeToDesc P a) < pcpNumVars P := by
      have := pcpDescToCode_lt_tapeLimit P a; dsimp [pcpNumVars]; omega
    have hq : pcpInlCode P (pcpStateToFin q).1 < pcpNumVars P := by
      have := (pcpStateToFin q).isLt; dsimp [pcpInlCode, pcpNumVars]; omega
    simp [liftWordFin, dite_eq_left ha, dite_eq_left hq, pcpVarLift, pcpVarEmbed]
  have hl_inr_tape : ∀ (q : PCPState) (a : PCPTape P),
      liftWordFin (K := K) (pcpNumVars P)
          [pcpInrCode P (pcpStateToFin q).1, pcpDescToCode P (pcpTapeToDesc P a)] =
        pcpVarLift K P (FreeAlgebra.ι K (Sum.inr (Sum.inr q, 0)) * FreeAlgebra.ι K (Sum.inl a)) := by
    intro q a
    have ha : pcpDescToCode P (pcpTapeToDesc P a) < pcpNumVars P := by
      have := pcpDescToCode_lt_tapeLimit P a; dsimp [pcpNumVars]; omega
    have hq : pcpInrCode P (pcpStateToFin q).1 < pcpNumVars P := by
      have := (pcpStateToFin q).isLt; dsimp [pcpInrCode, pcpNumVars]; omega
    simp [liftWordFin, dite_eq_left ha, dite_eq_left hq, pcpVarLift, pcpVarEmbed]
  have hl_tape_inr : ∀ (a : PCPTape P) (q : PCPState),
      liftWordFin (K := K) (pcpNumVars P)
          [pcpDescToCode P (pcpTapeToDesc P a), pcpInrCode P (pcpStateToFin q).1] =
        pcpVarLift K P (FreeAlgebra.ι K (Sum.inl a) * FreeAlgebra.ι K (Sum.inr (Sum.inr q, 0))) := by
    intro a q
    have ha : pcpDescToCode P (pcpTapeToDesc P a) < pcpNumVars P := by
      have := pcpDescToCode_lt_tapeLimit P a; dsimp [pcpNumVars]; omega
    have hq : pcpInrCode P (pcpStateToFin q).1 < pcpNumVars P := by
      have := (pcpStateToFin q).isLt; dsimp [pcpInrCode, pcpNumVars]; omega
    simp [liftWordFin, dite_eq_left ha, dite_eq_left hq, pcpVarLift, pcpVarEmbed]
  rcases g with a | ⟨ρ, j⟩
  · simp only [pcpIdxToRawPoly, RawPoly.mapCoeff, List.map_cons, List.map_nil, Int.cast_one,
      evalRawPolyFin, List.sum_cons, List.sum_nil, add_zero, one_smul, WeightedRewriteSystem.evalHom,
      FreeAlgebra.lift_ι_apply]
    exact hl_tape a
  · rw [Fin.eq_zero j]
    rcases ρ with ⟨⟨q, β⟩, h⟩ | ⟨q', α⟩
    · dsimp only [pcpIdxToRawPoly, WeightedRewriteSystem.evalHom]
      rw [FreeAlgebra.lift_ι_apply]
      dsimp only [WeightedRewriteSystem.diffPoly, pcpWRS, FiniteTapeMachine.toWRS, pcpMachine]
      simp only [RawPoly.mapCoeff, evalRawPolyFin, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero, Int.cast_one, Int.cast_neg, one_smul, neg_one_smul,
        ← sub_eq_add_neg, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
        Matrix.one_apply_eq, ↓reduceIte, Bool.false_eq_true, map_sub]
      rw [hl_inl q β]
      congr 1
      obtain ⟨⟨q', β', dir⟩, hsome⟩ := Option.isSome_iff_exists.mp h
      have hsome' : pcpStep P q β = some (q', β', dir) := hsome
      simp only [hsome', Option.get_some]
      cases dir with
      | right => simp [hl_tape_inl]
      | stay => simp [hl_inl]
      | left => simp [hl_inr_tape]
    · dsimp only [pcpIdxToRawPoly, WeightedRewriteSystem.evalHom]
      rw [FreeAlgebra.lift_ι_apply]
      dsimp only [WeightedRewriteSystem.diffPoly, pcpWRS, FiniteTapeMachine.toWRS, pcpMachine]
      simp only [RawPoly.mapCoeff, evalRawPolyFin, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero, Int.cast_one, Int.cast_neg, one_smul, neg_one_smul,
        ← sub_eq_add_neg, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
        Matrix.one_apply_eq, ↓reduceIte, Bool.false_eq_true, map_sub]
      rw [hl_tape_inr α q', hl_inl q' α]

private lemma pcpIdxToRawPoly_injective (K : Type*) [Field K] (P : BinaryPCPInstance) :
    Function.Injective (pcpIdxToRawPoly K P) := by
  intro g₁ g₂ heq
  rcases g₁ with a₁ | ⟨ρ₁, j₁⟩ <;> rcases g₂ with a₂ | ⟨ρ₂, j₂⟩
  · simp only [pcpIdxToRawPoly, List.cons.injEq, Prod.mk.injEq, and_true] at heq
    exact congrArg Sum.inl (pcpDescToCode_inj_on_tape P heq)
  · rcases ρ₂ with ⟨⟨q₂, β₂⟩, h₂⟩ | ⟨q₂', α₂⟩ <;> simp [pcpIdxToRawPoly] at heq
  · rcases ρ₁ with ⟨⟨q₁, β₁⟩, h₁⟩ | ⟨q₁', α₁⟩ <;> simp [pcpIdxToRawPoly] at heq
  · rw [Fin.eq_zero j₁, Fin.eq_zero j₂]
    rcases ρ₁ with ⟨⟨q₁, β₁⟩, h₁⟩ | ⟨q₁', α₁⟩ <;> rcases ρ₂ with ⟨⟨q₂, β₂⟩, h₂⟩ | ⟨q₂', α₂⟩
    · simp only [pcpIdxToRawPoly, List.cons.injEq, Prod.mk.injEq, and_true] at heq
      have hq_eq : pcpInlCode P (pcpStateToFin q₁).1 = pcpInlCode P (pcpStateToFin q₂).1 :=
        heq.1.1
      have hβ_eq : pcpDescToCode P (pcpTapeToDesc P β₁) = pcpDescToCode P (pcpTapeToDesc P β₂) :=
        heq.1.2
      simp only [pcpInlCode] at hq_eq
      have hq : q₁ = q₂ := pcpStateEquiv.injective (Fin.ext (by
        change (pcpStateToFin q₁).1 = (pcpStateToFin q₂).1; omega))
      have hβ : β₁ = β₂ := pcpDescToCode_inj_on_tape P hβ_eq
      subst hq hβ
      rfl
    · simp only [pcpIdxToRawPoly, List.cons.injEq, Prod.mk.injEq, and_true] at heq
      have hlt := pcpDescToCode_lt_tapeLimit P α₂
      have hinl : pcpTapeLimit P ≤ pcpInlCode P (pcpStateToFin q₁).1 := by simp [pcpInlCode]
      have hc := heq.1.1
      omega
    · simp only [pcpIdxToRawPoly, List.cons.injEq, Prod.mk.injEq, and_true] at heq
      have hlt := pcpDescToCode_lt_tapeLimit P α₁
      have hinl : pcpTapeLimit P ≤ pcpInlCode P (pcpStateToFin q₂).1 := by simp [pcpInlCode]
      have hc := heq.1.1
      omega
    · simp only [pcpIdxToRawPoly, List.cons.injEq, Prod.mk.injEq, and_true] at heq
      have hα_eq : pcpDescToCode P (pcpTapeToDesc P α₁) = pcpDescToCode P (pcpTapeToDesc P α₂) :=
        heq.1.1
      have hq_eq : pcpInrCode P (pcpStateToFin q₁').1 = pcpInrCode P (pcpStateToFin q₂').1 :=
        heq.1.2
      have hα : α₁ = α₂ := pcpDescToCode_inj_on_tape P hα_eq
      simp only [pcpInrCode] at hq_eq
      have hq : q₁' = q₂' := pcpStateEquiv.injective (Fin.ext (by
        change (pcpStateToFin q₁').1 = (pcpStateToFin q₂').1; omega))
      subst hα hq
      rfl

lemma mem_pcpQuadBinomGens_iff (K : Type*) [Field K] (P : BinaryPCPInstance)
    (u : RawPoly ℕ ℤ) :
    u ∈ pcpQuadBinomGens P ↔
      ∃ g : PCPTape P ⊕ (FTMRuleIdx (pcpMachine K P) × Fin 1), pcpIdxToRawPoly K P g = u := by
  simp only [pcpQuadBinomGens, pcpMkInlRule, List.mem_append, List.mem_map, List.mem_flatMap,
    List.mem_filterMap, List.mem_range, Option.map_eq_some_iff]
  constructor
  · rintro ((⟨d, hd, rfl⟩ | ⟨q, hq, d, hd, r, hr, rfl⟩) | ⟨q, hq, d, hd, rfl⟩)
    · obtain ⟨a, rfl⟩ := (mem_pcpAllTapeDescs_iff P d).mp hd
      exact ⟨Sum.inl a, rfl⟩
    · obtain ⟨a, rfl⟩ := (mem_pcpAllTapeDescs_iff P d).mp hd
      let q₀ := finToPcpState ⟨q, hq⟩
      have hq₀ : (pcpStateToFin q₀).1 = q := congrArg Fin.val (pcpStateEquiv.right_inv ⟨q, hq⟩)
      rw [← hq₀, pcpStepRaw_eq, Option.map_eq_some_iff] at hr
      rcases hr with ⟨res, hres, rfl⟩
      have his : (pcpStep P q₀ a).isSome = true := Option.isSome_iff_exists.mpr ⟨res, hres⟩
      refine ⟨Sum.inr (Sum.inl ⟨(q₀, a), his⟩, 0), ?_⟩
      dsimp only [pcpIdxToRawPoly]
      have hget : (pcpStep P q₀ a).get his = res := by
        revert his; rw [hres]; intro; rfl
      rw [hget, hq₀]
      cases res.2.2 <;> rfl
    · obtain ⟨a, rfl⟩ := (mem_pcpAllTapeDescs_iff P d).mp hd
      let q₀ := finToPcpState ⟨q, hq⟩
      have hq₀ : (pcpStateToFin q₀).1 = q := congrArg Fin.val (pcpStateEquiv.right_inv ⟨q, hq⟩)
      refine ⟨Sum.inr (Sum.inr (q₀, a), 0), ?_⟩
      simp [pcpIdxToRawPoly, hq₀]
  · rintro ⟨g, rfl⟩
    rcases g with a | ⟨ρ, j⟩
    · left; left
      exact ⟨pcpTapeToDesc P a, (mem_pcpAllTapeDescs_iff P _).mpr ⟨a, rfl⟩, rfl⟩
    · rw [Fin.eq_zero j]
      rcases ρ with ⟨⟨q, β⟩, h⟩ | ⟨q', α⟩
      · left; right
        refine ⟨(pcpStateToFin q).1, (pcpStateToFin q).isLt,
          pcpTapeToDesc P β, (mem_pcpAllTapeDescs_iff P _).mpr ⟨β, rfl⟩,
          ((pcpStateToFin ((pcpStep P q β).get h).1).1,
           pcpTapeToDesc P ((pcpStep P q β).get h).2.1,
           tmDirToNat ((pcpStep P q β).get h).2.2), ?_, ?_⟩
        · rw [pcpStepRaw_eq, Option.map_eq_some_iff]
          exact ⟨(pcpStep P q β).get h, (Option.some_get h).symm, rfl⟩
        · dsimp only [pcpIdxToRawPoly]
          cases ((pcpStep P q β).get h).2.2 <;> simp [tmDirToNat]
      · right
        exact ⟨(pcpStateToFin q').1, (pcpStateToFin q').isLt,
          pcpTapeToDesc P α, (mem_pcpAllTapeDescs_iff P _).mpr ⟨α, rfl⟩, rfl⟩

private lemma nodup_filterMap_of_nodup {α β : Type*} {f : α → Option β} {l : List α}
    (hl : l.Nodup) (hinj : ∀ a₁ ∈ l, ∀ a₂ ∈ l, ∀ b, f a₁ = some b → f a₂ = some b → a₁ = a₂) :
    (l.filterMap f).Nodup := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at hl
    simp only [List.filterMap_cons]
    cases hx : f x with
    | none =>
      exact ih hl.2 (fun a₁ h₁ a₂ h₂ => hinj a₁ (List.mem_cons_of_mem _ h₁) a₂ (List.mem_cons_of_mem _ h₂))
    | some b =>
      rw [List.nodup_cons]
      refine ⟨?_, ih hl.2 (fun a₁ h₁ a₂ h₂ =>
        hinj a₁ (List.mem_cons_of_mem _ h₁) a₂ (List.mem_cons_of_mem _ h₂))⟩
      intro hb
      rw [List.mem_filterMap] at hb
      rcases hb with ⟨y, hy, hfy⟩
      have hxy := hinj x List.mem_cons_self y (List.mem_cons_of_mem _ hy) b hx hfy
      exact hl.1 (hxy ▸ hy)

lemma pcpQuadBinomGens_nodup (P : BinaryPCPInstance) :
    (pcpQuadBinomGens P).Nodup := by
  have hcode_inj : ∀ d₁ ∈ pcpAllTapeDescs P, ∀ d₂ ∈ pcpAllTapeDescs P,
      pcpDescToCode P d₁ = pcpDescToCode P d₂ → d₁ = d₂ := by
    intro d₁ hd₁ d₂ hd₂ h
    obtain ⟨a₁, rfl⟩ := (mem_pcpAllTapeDescs_iff P d₁).mp hd₁
    obtain ⟨a₂, rfl⟩ := (mem_pcpAllTapeDescs_iff P d₂).mp hd₂
    rw [pcpDescToCode_inj_on_tape P h]
  have hlt : ∀ d ∈ pcpAllTapeDescs P, pcpDescToCode P d < pcpTapeLimit P := by
    intro d hd
    obtain ⟨a, rfl⟩ := (mem_pcpAllTapeDescs_iff P d).mp hd
    exact pcpDescToCode_lt_tapeLimit P a
  rw [pcpQuadBinomGens, List.nodup_append, List.nodup_append]
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · exact List.Nodup.map_on (fun d₁ hd₁ d₂ hd₂ h => by
      simp only [List.cons.injEq, Prod.mk.injEq, and_true] at h
      exact hcode_inj d₁ hd₁ d₂ hd₂ h) (pcpAllTapeDescs_nodup P)
  · refine List.nodup_flatMap.mpr ⟨?_, ?_⟩
    · intro q _
      refine nodup_filterMap_of_nodup (pcpAllTapeDescs_nodup P) ?_
      intro d₁ hd₁ d₂ hd₂ g hg₁ hg₂
      simp only [Option.map_eq_some_iff] at hg₁ hg₂
      rcases hg₁ with ⟨r₁, _, rfl⟩
      rcases hg₂ with ⟨r₂, _, h⟩
      simp only [pcpMkInlRule, List.cons.injEq, Prod.mk.injEq, and_true] at h
      exact hcode_inj d₁ hd₁ d₂ hd₂ h.1.2.symm
    · refine (List.nodup_range).imp_of_mem fun {q₁ q₂} _ _ hne g hg₁ hg₂ => ?_
      simp only [List.mem_filterMap, Option.map_eq_some_iff] at hg₁ hg₂
      rcases hg₁ with ⟨d₁, _, r₁, _, rfl⟩
      rcases hg₂ with ⟨d₂, _, r₂, _, h⟩
      simp only [pcpMkInlRule, List.cons.injEq, Prod.mk.injEq, and_true] at h
      have hq : pcpInlCode P q₁ = pcpInlCode P q₂ := h.1.1.symm
      simp only [pcpInlCode] at hq
      exact hne (by omega)
  · intro g₁ hg₁ g₂ hg₂ heq
    simp only [List.mem_map] at hg₁
    simp only [List.mem_flatMap, List.mem_filterMap, Option.map_eq_some_iff] at hg₂
    rcases hg₁ with ⟨d₁, _, rfl⟩
    rcases hg₂ with ⟨q, _, d₂, _, r, _, rfl⟩
    simp [pcpMkInlRule] at heq
  · refine List.nodup_flatMap.mpr ⟨?_, ?_⟩
    · intro q _
      refine List.Nodup.map_on (fun d₁ hd₁ d₂ hd₂ h => ?_) (pcpAllTapeDescs_nodup P)
      simp only [List.cons.injEq, Prod.mk.injEq, and_true] at h
      exact hcode_inj d₁ hd₁ d₂ hd₂ h.1
    · refine (List.nodup_range).imp_of_mem fun {q₁ q₂} _ _ hne g hg₁ hg₂ => ?_
      simp only [List.mem_map] at hg₁ hg₂
      rcases hg₁ with ⟨d₁, _, rfl⟩
      rcases hg₂ with ⟨d₂, _, h⟩
      simp only [List.cons.injEq, Prod.mk.injEq, and_true] at h
      have hq : pcpInrCode P q₂ = pcpInrCode P q₁ := h.1.2
      simp only [pcpInrCode] at hq
      exact hne (by omega)
  · intro g₁ hg₁ g₂ hg₂ heq
    simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_filterMap,
      Option.map_eq_some_iff] at hg₁
    simp only [List.mem_flatMap, List.mem_map] at hg₂
    rcases hg₂ with ⟨q₂, _, d₂, hd₂, rfl⟩
    rcases hg₁ with ⟨d₁, _, rfl⟩ | ⟨q₁, _, d₁, _, r, _, rfl⟩
    · simp at heq
    · simp only [pcpMkInlRule, List.cons.injEq, Prod.mk.injEq, and_true] at heq
      have := hlt d₂ hd₂
      have : pcpTapeLimit P ≤ pcpInlCode P q₁ := by simp [pcpInlCode]
      have hfst := heq.1.1
      omega

noncomputable def pcpQuadBinomGenBij (K : Type*) [Field K] (P : BinaryPCPInstance) :
    (PCPTape P ⊕ (FTMRuleIdx (pcpMachine K P) × Fin 1)) ≃
      { g : RawPoly ℕ ℤ // g ∈ pcpQuadBinomGens P } :=
  let f : (PCPTape P ⊕ (FTMRuleIdx (pcpMachine K P) × Fin 1)) →
      { g : RawPoly ℕ ℤ // g ∈ pcpQuadBinomGens P } :=
    fun g => ⟨pcpIdxToRawPoly K P g, (mem_pcpQuadBinomGens_iff K P _).mpr ⟨g, rfl⟩⟩
  have hf_bij : Function.Bijective f := by
    refine ⟨fun g₁ g₂ h => pcpIdxToRawPoly_injective K P (congrArg Subtype.val h), fun s => ?_⟩
    obtain ⟨g, hg⟩ := (mem_pcpQuadBinomGens_iff K P s.1).mp s.2
    exact ⟨g, Subtype.ext hg⟩
  Equiv.ofBijective f hf_bij

noncomputable def pcpQuadBinomGenEquiv (K : Type*) [Field K] (P : BinaryPCPInstance) :
    Fin (pcpQuadBinomGens P).length ≃
      (PCPTape P ⊕ (FTMRuleIdx (pcpMachine K P) × Fin 1)) :=
  let e₁ : Fin (pcpQuadBinomGens P).length ≃ { g : RawPoly ℕ ℤ // g ∈ pcpQuadBinomGens P } :=
    { toFun := fun i => ⟨(pcpQuadBinomGens P)[i], List.getElem_mem i.isLt⟩
      invFun := fun g => ⟨(pcpQuadBinomGens P).idxOf g.1, List.idxOf_lt_length_iff.mpr g.2⟩
      left_inv := fun i => Fin.ext ((pcpQuadBinomGens_nodup P).getElem_inj_iff.mp
        (List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (List.getElem_mem i.isLt))))
      right_inv := fun g => Subtype.ext (List.getElem_idxOf (List.idxOf_lt_length_iff.mpr g.2)) }
  e₁.trans (pcpQuadBinomGenBij K P).symm

private lemma pcpQuadBinomGenEquiv_apply (K : Type*) [Field K] (P : BinaryPCPInstance)
    (i : Fin (pcpQuadBinomGens P).length) :
    pcpIdxToRawPoly K P (pcpQuadBinomGenEquiv K P i) = (pcpQuadBinomGens P)[i] := by
  unfold pcpQuadBinomGenEquiv
  dsimp only [Equiv.trans_apply, Equiv.coe_fn_mk]
  have h : (pcpQuadBinomGenBij K P ((pcpQuadBinomGenBij K P).symm
      ⟨(pcpQuadBinomGens P)[i], List.getElem_mem i.isLt⟩)).1 = (pcpQuadBinomGens P)[i] :=
    congrArg Subtype.val ((pcpQuadBinomGenBij K P).apply_symm_apply
      ⟨(pcpQuadBinomGens P)[i], List.getElem_mem i.isLt⟩)
  exact h

theorem adjoinQuadBinom_pcpToQuadBinom_eq (K : Type*) [Field K] (P : BinaryPCPInstance) :
    adjoinQuadBinom K (pcpToQuadBinom P) = ((pcpWRS K P).subalgebra).map (pcpVarLift K P) := by
  change Algebra.adjoin K
      ((fun g => evalRawPolyFin (pcpNumVars P) (g.mapCoeff (Int.cast : ℤ → K))) ''
        {g | g ∈ pcpQuadBinomGens P}) =
    ((pcpWRS K P).subalgebra).map (pcpVarLift K P)
  rw [← evalHom_range_eq_subalgebra (pcpWRS K P)]
  change Algebra.adjoin K _ =
    Subalgebra.map (pcpVarLift K P) (FreeAlgebra.lift K _).range
  rw [← Algebra.adjoin_range_eq_range_freeAlgebra_lift, AlgHom.map_adjoin]
  congr 1
  ext y
  simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_range]
  constructor
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨g, rfl⟩ := (mem_pcpQuadBinomGens_iff K P u).mp hu
    exact ⟨(pcpWRS K P).evalHom (FreeAlgebra.ι K g),
      ⟨g, by simp [WeightedRewriteSystem.evalHom]⟩,
      (evalRawPolyFin_pcpIdxToRawPoly K P g).symm⟩
  · rintro ⟨_, ⟨g, rfl⟩, rfl⟩
    exact ⟨pcpIdxToRawPoly K P g, (mem_pcpQuadBinomGens_iff K P _).mpr ⟨g, rfl⟩,
      by simp [WeightedRewriteSystem.evalHom, evalRawPolyFin_pcpIdxToRawPoly]⟩

noncomputable def pcpQuadBinom_algEquiv (K : Type*) [Field K] (P : BinaryPCPInstance) :
    (pcpWRS K P).subalgebra ≃ₐ[K] adjoinQuadBinom K (pcpToQuadBinom P) :=
  (subalgebraMapEquivOfInj (pcpVarLift K P) (pcpVarLift_injective K P) _).trans
    (Subalgebra.equivOfEq _ _ (adjoinQuadBinom_pcpToQuadBinom_eq K P).symm)

theorem pcpQuadBinom_evalHom_comp (K : Type*) [Field K] (P : BinaryPCPInstance) :
    FreeAlgebra.lift K
        (fun i : Fin (pcpToQuadBinom P).1.2.length =>
          evalRawPolyFin (pcpToQuadBinom P).1.1
            ((pcpToQuadBinom P).1.2[i].mapCoeff (Int.cast : ℤ → K))) =
      ((pcpVarLift K P).comp (pcpWRS K P).evalHom).comp
        (freeAlgebraCongr (pcpQuadBinomGenEquiv K P)).toAlgHom := by
  let X : RawPolyList ℕ ℤ := pcpQuadBinomGens P
  let L₁ := FreeAlgebra.lift K
    (fun i : Fin X.length => evalRawPolyFin (pcpNumVars P) ((X[i.1]'i.isLt).mapCoeff (Int.cast : ℤ → K)))
  change L₁ = ((pcpVarLift K P).comp (pcpWRS K P).evalHom).comp
    (freeAlgebraCongr (pcpQuadBinomGenEquiv K P)).toAlgHom
  apply FreeAlgebra.hom_ext
  funext i
  dsimp only [L₁, AlgHom.coe_comp, Function.comp_apply]
  rw [FreeAlgebra.lift_ι_apply]
  change evalRawPolyFin (pcpNumVars P) ((pcpQuadBinomGens P)[i].mapCoeff (Int.cast : ℤ → K)) =
    pcpVarLift K P ((pcpWRS K P).evalHom
      ((freeAlgebraCongr (pcpQuadBinomGenEquiv K P)) (FreeAlgebra.ι K i)))
  simp only [freeAlgebraCongr, AlgEquiv.ofAlgHom_apply, FreeAlgebra.lift_ι_apply]
  rw [← pcpQuadBinomGenEquiv_apply K P i]
  exact evalRawPolyFin_pcpIdxToRawPoly K P (pcpQuadBinomGenEquiv K P i)

theorem pcpQuadBinom_lift_inj_iff (K : Type*) [Field K] (P : BinaryPCPInstance) :
    Function.Injective
        (FreeAlgebra.lift K
          (fun i : Fin (pcpToQuadBinom P).1.2.length =>
            evalRawPolyFin (pcpToQuadBinom P).1.1
              ((pcpToQuadBinom P).1.2[i].mapCoeff (Int.cast : ℤ → K)))) ↔
      Function.Injective (pcpWRS K P).evalHom := by
  let L := FreeAlgebra.lift K
    (fun i : Fin (pcpToQuadBinom P).1.2.length =>
      evalRawPolyFin (pcpToQuadBinom P).1.1
        ((pcpToQuadBinom P).1.2[i].mapCoeff (Int.cast : ℤ → K)))
  change Function.Injective L ↔ Function.Injective (pcpWRS K P).evalHom
  have hcomp : L = ((pcpVarLift K P).comp (pcpWRS K P).evalHom).comp
      (freeAlgebraCongr (pcpQuadBinomGenEquiv K P)).toAlgHom :=
    pcpQuadBinom_evalHom_comp K P
  rw [hcomp]
  have h1 : Function.Injective
      ((freeAlgebraCongr (pcpQuadBinomGenEquiv K P) :
        FreeAlgebra K (Fin (pcpQuadBinomGens P).length) ≃ₐ[K] _).toAlgHom) :=
    (freeAlgebraCongr (pcpQuadBinomGenEquiv K P)).injective
  have h2 : Function.Injective (pcpVarLift K P) := pcpVarLift_injective K P
  constructor
  · intro hinj a b hab
    have hcomp_eq : (((pcpVarLift K P).comp (pcpWRS K P).evalHom).comp
        (freeAlgebraCongr (pcpQuadBinomGenEquiv K P)).toAlgHom)
        ((freeAlgebraCongr (pcpQuadBinomGenEquiv K P)).symm a) =
      (((pcpVarLift K P).comp (pcpWRS K P).evalHom).comp
        (freeAlgebraCongr (pcpQuadBinomGenEquiv K P)).toAlgHom)
        ((freeAlgebraCongr (pcpQuadBinomGenEquiv K P)).symm b) := by
      simp only [AlgHom.coe_comp, Function.comp_apply]
      change pcpVarLift K P ((pcpWRS K P).evalHom
          ((freeAlgebraCongr (pcpQuadBinomGenEquiv K P))
            ((freeAlgebraCongr (pcpQuadBinomGenEquiv K P)).symm a))) =
        pcpVarLift K P ((pcpWRS K P).evalHom
          ((freeAlgebraCongr (pcpQuadBinomGenEquiv K P))
            ((freeAlgebraCongr (pcpQuadBinomGenEquiv K P)).symm b)))
      rw [AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply, hab]
    exact (freeAlgebraCongr (pcpQuadBinomGenEquiv K P)).symm.injective (hinj hcomp_eq)
  · intro hinj
    exact h2.comp (hinj.comp h1)

private lemma encodeRawPolyToBinary_mapCoeff {K₁ K₂ : Type*} (n : ℕ) (φ : K₁ → K₂)
    (p : RawPoly ℕ K₁) :
    (encodeRawPolyToBinary n p).mapCoeff φ = encodeRawPolyToBinary n (p.mapCoeff φ) := by
  induction p with
  | nil => rfl
  | cons t ts ih =>
    rcases t with ⟨w, c⟩
    dsimp only [encodeRawPolyToBinary, RawPoly.mapCoeff] at ih ⊢
    rw [List.map_cons, List.filterMap_cons, List.filterMap_cons]
    cases h : encodeWordToBinary n w with
    | none =>
      simp only [Option.map_none]
      exact ih
    | some w' =>
      simp only [Option.map_some, List.map_cons]
      exact congrArg ((w', φ c) :: ·) ih

theorem adjoinRawPolyList_encodeQuadBinomToSignedTwoLetter_eq (K : Type*) [Field K]
    (x : QuadBinomInput) :
    adjoinRawPolyList
        ((encodeQuadBinomToSignedTwoLetter x).1.map (RawPoly.mapCoeff (Int.cast : ℤ → K))) =
      (adjoinQuadBinom K x).map (binaryHomogEmbed K x.1.1) := by
  change Algebra.adjoin K
      (evalRawPoly '' {p | p ∈ ((x.1.2).map (encodeRawPolyToBinary x.1.1)).map
        (RawPoly.mapCoeff (Int.cast : ℤ → K))}) =
    (Algebra.adjoin K
      ((fun g => evalRawPolyFin x.1.1 (g.mapCoeff (Int.cast : ℤ → K))) ''
        {g | g ∈ x.1.2})).map (binaryHomogEmbed K x.1.1)
  rw [AlgHom.map_adjoin]
  congr 1
  ext y
  simp only [Set.mem_image, Set.mem_ofPred_eq, List.mem_map]
  constructor
  · rintro ⟨q, ⟨p, ⟨g, hg, rfl⟩, rfl⟩, rfl⟩
    refine ⟨evalRawPolyFin x.1.1 (g.mapCoeff (Int.cast : ℤ → K)), ⟨g, hg, rfl⟩, ?_⟩
    rw [encodeRawPolyToBinary_mapCoeff, evalRawPoly_encodeRawPolyToBinary]
  · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩
    refine ⟨(encodeRawPolyToBinary x.1.1 g).mapCoeff (Int.cast : ℤ → K),
      ⟨encodeRawPolyToBinary x.1.1 g, ⟨g, hg, rfl⟩, rfl⟩, ?_⟩
    rw [encodeRawPolyToBinary_mapCoeff, evalRawPoly_encodeRawPolyToBinary]

theorem adjoinRawPolyList_pcpToSignedTwoLetter_eq (K : Type*) [Field K] (P : BinaryPCPInstance) :
    adjoinRawPolyList ((pcpToSignedTwoLetter P).1.map (RawPoly.mapCoeff (Int.cast : ℤ → K))) =
      (adjoinQuadBinom K (pcpToQuadBinom P)).map (binaryHomogEmbed K (pcpNumVars P)) :=
  adjoinRawPolyList_encodeQuadBinomToSignedTwoLetter_eq K (pcpToQuadBinom P)

noncomputable def pcpSignedTwoLetter_algEquiv (K : Type*) [Field K] (P : BinaryPCPInstance) :
    adjoinQuadBinom K (pcpToQuadBinom P) ≃ₐ[K]
      adjoinRawPolyList ((pcpToSignedTwoLetter P).1.map (RawPoly.mapCoeff (Int.cast : ℤ → K))) :=
  (subalgebraMapEquivOfInj (binaryHomogEmbed K (pcpNumVars P))
    (binaryHomogEmbed_injective K (pcpNumVars P)) _).trans
    (Subalgebra.equivOfEq _ _ (adjoinRawPolyList_pcpToSignedTwoLetter_eq K P).symm)

theorem pcpSignedTwoLetter_lift_inj_iff (K : Type*) [Field K] (P : BinaryPCPInstance) :
    Function.Injective
        (FreeAlgebra.lift K
          (fun i : Fin ((pcpToSignedTwoLetter P).1.map (RawPoly.mapCoeff (Int.cast : ℤ → K))).length =>
            evalRawPoly (((pcpToSignedTwoLetter P).1.map (RawPoly.mapCoeff (Int.cast : ℤ → K)))[i]))) ↔
      Function.Injective (pcpWRS K P).evalHom := by
  rw [← pcpQuadBinom_lift_inj_iff K P]
  let Y : RawPolyList (Fin 2) K :=
    ((pcpQuadBinomGens P).map (encodeRawPolyToBinary (pcpNumVars P))).map
      (RawPoly.mapCoeff (Int.cast : ℤ → K))
  let X : RawPolyList ℕ ℤ := pcpQuadBinomGens P
  let L₁ := FreeAlgebra.lift K (fun i : Fin Y.length => evalRawPoly (Y[i.1]'i.isLt))
  let L₂ := FreeAlgebra.lift K
    (fun i : Fin X.length => evalRawPolyFin (pcpNumVars P) ((X[i.1]'i.isLt).mapCoeff (Int.cast : ℤ → K)))
  change Function.Injective L₁ ↔ Function.Injective L₂
  have hlen : Y.length = X.length := by simp [Y, X]
  let eLen : Fin Y.length ≃ Fin X.length := finCongr hlen
  have hcomp : L₁ = (binaryHomogEmbed K (pcpNumVars P)).comp (L₂.comp (freeAlgebraCongr eLen).toAlgHom) := by
    ext i
    dsimp only [L₁, L₂]
    simp only [AlgHom.coe_comp, Function.comp_apply, FreeAlgebra.lift_ι_apply]
    change evalRawPoly (Y[i.1]'i.isLt) =
      binaryHomogEmbed K (pcpNumVars P)
        (FreeAlgebra.lift K _ ((freeAlgebraCongr eLen) (FreeAlgebra.ι K i)))
    simp only [freeAlgebraCongr, AlgEquiv.ofAlgHom_apply, FreeAlgebra.lift_ι_apply]
    have hYi : Y[i.1]'i.isLt =
        (encodeRawPolyToBinary (pcpNumVars P) (X[i.1]'(hlen ▸ i.isLt))).mapCoeff (Int.cast : ℤ → K) := by
      simp [Y, X]
    rw [hYi, encodeRawPolyToBinary_mapCoeff, evalRawPoly_encodeRawPolyToBinary]
    rfl
  rw [hcomp]
  have h1 : Function.Injective
      ((freeAlgebraCongr eLen : FreeAlgebra K (Fin Y.length) ≃ₐ[K] _).toAlgHom) :=
    (freeAlgebraCongr eLen).injective
  have h2 : Function.Injective (binaryHomogEmbed K (pcpNumVars P)) :=
    binaryHomogEmbed_injective K (pcpNumVars P)
  constructor
  · intro hinj a b hab
    have hcomp_eq : ((binaryHomogEmbed K (pcpNumVars P)).comp
        (L₂.comp (freeAlgebraCongr eLen).toAlgHom))
        ((freeAlgebraCongr eLen).symm a) =
      ((binaryHomogEmbed K (pcpNumVars P)).comp
        (L₂.comp (freeAlgebraCongr eLen).toAlgHom))
        ((freeAlgebraCongr eLen).symm b) := by
      simp only [AlgHom.coe_comp, Function.comp_apply]
      change binaryHomogEmbed K (pcpNumVars P)
          (L₂ ((freeAlgebraCongr eLen) ((freeAlgebraCongr eLen).symm a))) =
        binaryHomogEmbed K (pcpNumVars P)
          (L₂ ((freeAlgebraCongr eLen) ((freeAlgebraCongr eLen).symm b)))
      rw [AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply, hab]
    exact (freeAlgebraCongr eLen).symm.injective (hinj hcomp_eq)
  · intro hinj
    exact h2.comp (hinj.comp h1)

end ComputableEncodings

/-!
## 4. Main Undecidability, Degree-Bound, and Finite Presentability Theorems
-/

section DirectUndecidability

private lemma pcpWRS_hasCycle_iff (K : Type*) [Field K] (P : BinaryPCPInstance) :
    (pcpWRS K P).HasCycle ↔ HasBinaryPCPSolution P := by
  rw [pcpWRS, (pcpMachine K P).toWRS_hasCycle_iff]
  constructor
  · rintro ⟨cs, hcs⟩
    exact pcpMachine_sound hcs
  · rintro ⟨idxs, hne, hmatch, hval⟩
    obtain ⟨cs, hcore, _⟩ := pcpMachine_complete_core_of_idxs (K := K) idxs hne hmatch hval
    exact ⟨cs, hcore.1.1⟩

private lemma pcpWRS_isFreeAlgSubalgebra_iff (K : Type*) [Field K] (P : BinaryPCPInstance) :
    IsFreeAlgSubalgebra.{_, _, 0} (pcpWRS K P).subalgebra ↔ ¬ HasBinaryPCPSolution P := by
  rw [quadratic_rewrite_criterion (pcpWRS K P) (pcpWRS_weight_eq_one K P)
      (pcpWRS_outdegLeOne K P) (pcpWRS_oneCellAcyclic K P),
    pcpWRS_hasCycle_iff K P]

private lemma pcpQuadBinom_isFreeAlg_iff (K : Type*) [Field K] (P : BinaryPCPInstance) :
    IsFreeAlgSubalgebra.{_, 0, 0} (adjoinQuadBinom K (pcpToQuadBinom P)) ↔
      ¬ HasBinaryPCPSolution P := by
  rw [← pcpWRS_isFreeAlgSubalgebra_iff K P]
  exact ⟨IsFreeAlgSubalgebra.of_algEquiv (pcpQuadBinom_algEquiv K P).symm,
    IsFreeAlgSubalgebra.of_algEquiv (pcpQuadBinom_algEquiv K P)⟩

private lemma pcpQuadBinom_isFreeFin_iff (K : Type*) [Field K] (P : BinaryPCPInstance) :
    IsFreeFinAlgSubalgebra (adjoinQuadBinom K (pcpToQuadBinom P)) ↔
      ¬ HasBinaryPCPSolution P := by
  have hfin : ((fun g : RawPoly ℕ ℤ =>
      evalRawPolyFin (pcpNumVars P) (g.mapCoeff (Int.cast : ℤ → K))) ''
      { g | g ∈ pcpQuadBinomGens P }).Finite :=
    ((pcpQuadBinomGens P).finite_toSet).image _
  change IsFreeFinAlgSubalgebra (Algebra.adjoin K
      ((fun g : RawPoly ℕ ℤ =>
        evalRawPolyFin (pcpNumVars P) (g.mapCoeff (Int.cast : ℤ → K))) ''
        { g | g ∈ pcpQuadBinomGens P })) ↔ ¬ HasBinaryPCPSolution P
  rw [← (isFreeAlgSubalgebra_iff_exists_fin_basis.{_, 0, 0} _ hfin)]
  exact pcpQuadBinom_isFreeAlg_iff K P

private lemma pcpSignedTwoLetter_isFreeAlg_iff (K : Type*) [Field K] (P : BinaryPCPInstance) :
    IsFreeAlgSubalgebra.{_, 0, 0}
        (adjoinRawPolyList ((pcpToSignedTwoLetter P).1.map (RawPoly.mapCoeff (Int.cast : ℤ → K)))) ↔
      ¬ HasBinaryPCPSolution P := by
  rw [← pcpQuadBinom_isFreeAlg_iff K P]
  exact ⟨IsFreeAlgSubalgebra.of_algEquiv (pcpSignedTwoLetter_algEquiv K P).symm,
    IsFreeAlgSubalgebra.of_algEquiv (pcpSignedTwoLetter_algEquiv K P)⟩

private lemma pcpSignedTwoLetter_isFreeFin_iff (K : Type*) [Field K] (P : BinaryPCPInstance) :
    IsFreeFinAlgSubalgebra
        (adjoinRawPolyList ((pcpToSignedTwoLetter P).1.map (RawPoly.mapCoeff (Int.cast : ℤ → K)))) ↔
      ¬ HasBinaryPCPSolution P := by
  let L := ((pcpQuadBinomGens P).map (encodeRawPolyToBinary (pcpNumVars P))).map
    (RawPoly.mapCoeff (Int.cast : ℤ → K))
  have hfin : (evalRawPoly '' { p | p ∈ L }).Finite := (L.finite_toSet).image _
  change IsFreeFinAlgSubalgebra (Algebra.adjoin K (evalRawPoly '' { p | p ∈ L })) ↔
    ¬ HasBinaryPCPSolution P
  rw [← (isFreeAlgSubalgebra_iff_exists_fin_basis.{_, 0, 0} _ hfin)]
  exact pcpSignedTwoLetter_isFreeAlg_iff K P

private lemma pcpSignedTwoLetter_evalHom_inj_iff (K : Type*) [Field K] (P : BinaryPCPInstance) :
    Function.Injective
        (FreeAlgebra.lift K
          (fun i : Fin ((pcpToSignedTwoLetter P).1.map (RawPoly.mapCoeff (Int.cast : ℤ → K))).length =>
            evalRawPoly (((pcpToSignedTwoLetter P).1.map (RawPoly.mapCoeff (Int.cast : ℤ → K)))[i]))) ↔
      ¬ HasBinaryPCPSolution P := by
  rw [pcpSignedTwoLetter_lift_inj_iff K P,
    evalHom_injective_iff_simpleCycle_det_ne_zero (pcpWRS K P) (pcpWRS_outdegLeOne K P),
    ← pcpWRS_hasCycle_iff K P]
  constructor
  · rintro hno ⟨edges, hc⟩
    obtain ⟨edges', hc'⟩ := exists_isSimpleCycle_of_isCycle (pcpWRS K P) hc
    have hdet := hno edges' hc'
    rw [cycleProduct_eq_one_of_weight_eq_one (pcpWRS K P) (pcpWRS_weight_eq_one K P),
      sub_self, Matrix.det_zero] at hdet
    exact hdet rfl
  · intro hno edges hc
    exact absurd ⟨edges, hc.1⟩ hno

private lemma pcpQuadBinom_evalHom_inj_iff (K : Type*) [Field K] (P : BinaryPCPInstance) :
    Function.Injective
        (FreeAlgebra.lift K
          (fun i : Fin (pcpToQuadBinom P).1.2.length =>
            evalRawPolyFin (pcpToQuadBinom P).1.1
              ((pcpToQuadBinom P).1.2[i].mapCoeff (Int.cast : ℤ → K)))) ↔
      ¬ HasBinaryPCPSolution P := by
  rw [pcpQuadBinom_lift_inj_iff K P, ← pcpSignedTwoLetter_lift_inj_iff K P]
  exact pcpSignedTwoLetter_evalHom_inj_iff K P

theorem undecidable_free_two_letter_signedWordPairs :
    ∃ red : BinaryPCPInstance → SignedTwoLetterInput, Computable red ∧
      ∀ (P : BinaryPCPInstance) (K : Type) [Field K],
        IsFreeFinAlgSubalgebra
            (adjoinRawPolyList ((red P).1.map (RawPoly.mapCoeff (Int.cast : ℤ → K)))) ↔
          ¬ HasBinaryPCPSolution P :=
  ⟨pcpToSignedTwoLetter, computable_pcpToSignedTwoLetter,
    fun P K _ => pcpSignedTwoLetter_isFreeFin_iff K P⟩

theorem undecidable_free_varAlph_quadBinom
    (K : Type) [Field K] [DecidableEq K] [Primcodable K] [EffectiveField K] :
    ¬ ComputablePred (fun x : QuadBinomInput => IsFreeFinAlgSubalgebra (adjoinQuadBinom K x)) := by
  intro h
  have hmany : HasBinaryPCPSolution ≤₀ (fun x : QuadBinomInput =>
      ¬ IsFreeFinAlgSubalgebra (adjoinQuadBinom K x)) :=
    ⟨pcpToQuadBinom, computable_pcpToQuadBinom, fun P => by
      dsimp only
      rw [pcpQuadBinom_isFreeFin_iff K P, not_not]⟩
  exact not_computablePred_hasBinaryPCPSolution
    (ComputablePred.computable_of_manyOneReducible hmany h.not)

private lemma computable_pcpSignedTwoLetter_val :
    Computable (fun P : BinaryPCPInstance => (pcpToSignedTwoLetter P).1) := by
  unfold pcpToSignedTwoLetter
  exact computable_list_map_pcp
    (fun q : BinaryPCPInstance × RawPoly ℕ ℤ => encodeRawPolyToBinary (pcpNumVars q.1) q.2)
    computable_pcpQuadBinomGens
    (computable_encodeRawPolyToBinaryInt.comp
      (computable_pcpNumVars.comp Computable.fst) Computable.snd)

private lemma computable_mapCoeff_intCast (K : Type) [Field K] [DecidableEq K] [Primcodable K]
    [EffectiveField K] :
    Computable (RawPoly.mapCoeff (A := Fin 2) (Int.cast : ℤ → K)) :=
  computable_list_map_pcp
    (fun (q : RawPoly (Fin 2) ℤ × (List (Fin 2) × ℤ)) => (q.2.1, (q.2.2 : K)))
    Computable.id
    (Computable.pair (Computable.fst.comp Computable.snd)
      ((EffectiveField.computable_intCast K).comp (Computable.snd.comp Computable.snd)))

theorem undecidable_free_two_letter
    (K : Type) [Field K] [DecidableEq K] [Primcodable K] [EffectiveField K] :
    ¬ ComputablePred (FreeTwoLetterPred K) := by
  intro h
  let red : BinaryPCPInstance → RawPolyList (Fin 2) K :=
    fun P => (pcpToSignedTwoLetter P).1.map (RawPoly.mapCoeff (Int.cast : ℤ → K))
  have hred : Computable red :=
    (computable_list_map_pcp (fun q : BinaryPCPInstance × RawPoly (Fin 2) ℤ =>
        q.2.mapCoeff (Int.cast : ℤ → K))
      computable_pcpSignedTwoLetter_val
      ((computable_mapCoeff_intCast K).comp Computable.snd)).of_eq fun _ => rfl
  have hmany : HasBinaryPCPSolution ≤₀ (fun Y : RawPolyList (Fin 2) K => ¬ FreeTwoLetterPred K Y) :=
    ⟨red, hred, fun P => by
      change HasBinaryPCPSolution P ↔
        ¬ IsFreeAlgSubalgebra.{_, 0, 0}
          (adjoinRawPolyList ((pcpToSignedTwoLetter P).1.map (RawPoly.mapCoeff (Int.cast : ℤ → K))))
      rw [pcpSignedTwoLetter_isFreeAlg_iff K P, not_not]⟩
  exact not_computablePred_hasBinaryPCPSolution
    (ComputablePred.computable_of_manyOneReducible hmany h.not)

theorem undecidable_free_ring_two_letter
    (K : Type) [Field K] [DecidableEq K] [Primcodable K] [EffectiveField K] :
    ¬ ComputablePred (FreeTwoLetterRingPred K) := by
  intro h
  have heq : FreeTwoLetterRingPred K = FreeTwoLetterPred K := by
    ext Y
    exact isFreeRingSubalgebra_iff_isFreeAlgSubalgebra.{_, 0, 0} (adjoinRawPolyList Y)
  rw [heq] at h
  exact undecidable_free_two_letter K h

theorem pcp_nonfree_not_fp :
    ∃ red : BinaryPCPInstance → SignedTwoLetterInput, Computable red ∧
      ∀ (P : BinaryPCPInstance) (K : Type) [Field K],
        let R := adjoinRawPolyList ((red P).1.map (RawPoly.mapCoeff (Int.cast : ℤ → K)))
        (IsFreeFinAlgSubalgebra R ↔ ¬ HasBinaryPCPSolution P) ∧
        (IsFreeFinAlgSubalgebra R ↔ IsFinitelyPresentedAlg K R) := by
  refine ⟨pcpToSignedTwoLetter, computable_pcpToSignedTwoLetter, fun P K _ => ?_⟩
  dsimp only
  let R := adjoinRawPolyList ((pcpToSignedTwoLetter P).1.map (RawPoly.mapCoeff (Int.cast : ℤ → K)))
  have hfree : IsFreeFinAlgSubalgebra R ↔ ¬ HasBinaryPCPSolution P :=
    pcpSignedTwoLetter_isFreeFin_iff K P
  refine ⟨hfree, ⟨?_, ?_⟩⟩
  · rintro ⟨n, ⟨e⟩⟩
    refine ⟨n, e.symm.toAlgHom, e.symm.surjective, ∅, ?_⟩
    have hbot : TwoSidedIdeal.span ((∅ : Finset (FreeAlgebra K (Fin n))) : Set (FreeAlgebra K (Fin n))) = ⊥ :=
      le_antisymm (TwoSidedIdeal.span_le.mpr (by simp)) bot_le
    rw [hbot]
    ext x
    simp only [TwoSidedIdeal.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      TwoSidedIdeal.mem_bot]
    exact e.symm.map_eq_zero_iff
  · intro hfp
    by_contra hnotfree
    have hpcp : HasBinaryPCPSolution P := not_not.mp (hfree.not.mp hnotfree)
    have hinf := pcpWRS_infinite_core_cycles K hpcp
    have hwrs_fp : IsFinitelyPresentedAlg K (pcpWRS K P).subalgebra :=
      IsFinitelyPresentedAlg.of_algEquiv
        ((pcpQuadBinom_algEquiv K P).trans (pcpSignedTwoLetter_algEquiv K P)).symm hfp
    rw [weighted_fp_iff_finite_nonzero_cycles (one_pos) (pcpWRS K P)
      (pcpWRS_outdegLeOne K P)] at hwrs_fp
    exact hinf hwrs_fp

end DirectUndecidability

/-! ### Degree-Bounded Relation Checker & Corollary 4 -/

section DegreeBoundedRelationChecker

private def rawPolyMul (K : Type*) [Mul K] (p q : RawPoly ℕ K) : RawPoly ℕ K :=
  p.flatMap (fun (w₁, c₁) => q.map (fun (w₂, c₂) => (w₁ ++ w₂, c₁ * c₂)))

private def rawPolyMulStep (K : Type*) [Mul K] (r : RawPoly ℕ K × (List ℕ × K)) : RawPoly ℕ K :=
  r.1.map (fun t => (r.2.1 ++ t.1, r.2.2 * t.2))

private lemma computable_rawPolyMulStep (K : Type) [Field K] [DecidableEq K] [Primcodable K]
    [EffectiveField K] : Computable (rawPolyMulStep K) := by
  have hw1 : Computable (fun s : (RawPoly ℕ K × (List ℕ × K)) × (List ℕ × K) => s.1.2.1 ++ s.2.1) :=
    computable_list_append_pcp
      (Computable.fst.comp (Computable.snd.comp Computable.fst))
      (Computable.fst.comp Computable.snd)
  have hc1 : Computable (fun s : (RawPoly ℕ K × (List ℕ × K)) × (List ℕ × K) => s.1.2.2 * s.2.2) :=
    EffectiveField.computable_mul.comp
      (Computable.snd.comp (Computable.snd.comp Computable.fst))
      (Computable.snd.comp Computable.snd)
  have hpair := Computable.pair hw1 hc1
  exact (computable_list_map_pcp
    (fun s : (RawPoly ℕ K × (List ℕ × K)) × (List ℕ × K) => (s.1.2.1 ++ s.2.1, s.1.2.2 * s.2.2))
    Computable.fst hpair).of_eq fun _ => rfl

private lemma computable_rawPolyMul (K : Type) [Field K] [DecidableEq K] [Primcodable K]
    [EffectiveField K] : Computable₂ (rawPolyMul K) := by
  refine Computable₂.mk ?_
  have g : Computable (fun r : (RawPoly ℕ K × RawPoly ℕ K) × (List ℕ × K) =>
      ((r.1.2, r.2) : RawPoly ℕ K × (List ℕ × K))) :=
    Computable.pair (Computable.snd.comp Computable.fst) Computable.snd
  have hinner : Computable (fun r : (RawPoly ℕ K × RawPoly ℕ K) × (List ℕ × K) =>
      rawPolyMulStep K (r.1.2, r.2)) :=
    ((computable_rawPolyMulStep K).comp g).of_eq fun _ => rfl
  have hmain := computable_list_flatMap_pcp
    (fun r : (RawPoly ℕ K × RawPoly ℕ K) × (List ℕ × K) => rawPolyMulStep K (r.1.2, r.2))
    Computable.fst hinner
  exact hmain.of_eq fun ⟨p, q⟩ => rfl

private lemma evalRawPoly_cons {K A : Type*} [CommSemiring K] (t : List A × K) (ts : RawPoly A K) :
    evalRawPoly (t :: ts) = t.2 • evalWord t.1 + evalRawPoly ts := by
  simp [evalRawPoly]

private lemma evalRawPoly_append {K A : Type*} [CommSemiring K] (p q : RawPoly A K) :
    evalRawPoly (p ++ q) = evalRawPoly p + evalRawPoly q := by
  simp [evalRawPoly, List.map_append, List.sum_append]

private lemma evalRawPoly_rawPolyMul {K : Type*} [CommSemiring K] (p q : RawPoly ℕ K) :
    evalRawPoly (rawPolyMul K p q) = evalRawPoly p * evalRawPoly q := by
  induction p with
  | nil => simp [rawPolyMul, evalRawPoly]
  | cons t ts ih =>
    rcases t with ⟨w₁, c₁⟩
    dsimp only [rawPolyMul] at ih ⊢
    rw [List.flatMap_cons, evalRawPoly_append, evalRawPoly_cons, ih, add_mul]
    congr 1
    clear ih
    induction q with
    | nil => simp [evalRawPoly]
    | cons s qs ihq =>
      rcases s with ⟨w₂, c₂⟩
      simp only [List.map_cons, evalRawPoly_cons, ihq, mul_add]
      congr 1
      rw [evalWord_append, smul_mul_smul_comm]

private def rawPolyEvalGenWord (K : Type*) [One K] [Mul K] (gens : RawPolyList ℕ K)
    (idxWord : List ℕ) : RawPoly ℕ K :=
  idxWord.foldr (fun i acc => rawPolyMul K (gens.getD i []) acc) [([], 1)]

private lemma computable_rawPolyEvalGenWord (K : Type) [Field K] [DecidableEq K] [Primcodable K]
    [EffectiveField K] : Computable₂ (rawPolyEvalGenWord K) := by
  refine Computable₂.mk ?_
  refine computable_list_foldr_pcp
    (fun (r : (RawPolyList ℕ K × List ℕ) × (ℕ × RawPoly ℕ K)) =>
      rawPolyMul K (r.1.1.getD r.2.1 []) r.2.2)
    Computable.snd (Computable.const [([], (1 : K))]) ?_
  exact (computable_rawPolyMul K).comp
    (computable_list_getD_pcp (Computable.fst.comp Computable.fst)
      (Computable.fst.comp Computable.snd) (Computable.const ([] : RawPoly ℕ K)))
    (Computable.snd.comp Computable.snd)

private lemma evalRawPoly_rawPolyEvalGenWord {K : Type*} [CommSemiring K]
    (gens : RawPolyList ℕ K) (idxWord : List ℕ) :
    evalRawPoly (rawPolyEvalGenWord K gens idxWord) =
      (idxWord.map (fun i => evalRawPoly (gens.getD i []))).prod := by
  induction idxWord with
  | nil => simp [rawPolyEvalGenWord, evalRawPoly, evalWord_nil]
  | cons i ws ih =>
    simp only [rawPolyEvalGenWord, List.foldr_cons, List.map_cons, List.prod_cons]
    change evalRawPoly (rawPolyMul K (gens.getD i []) (rawPolyEvalGenWord K gens ws)) = _
    rw [evalRawPoly_rawPolyMul, ih]

private def wordsOfLen (m : ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | k + 1 => (List.range m).flatMap (fun i => (wordsOfLen m k).map (i :: ·))

private lemma computable_wordsOfLen : Computable₂ wordsOfLen := by
  refine Computable₂.mk ?_
  have hstep : Computable (fun p : (ℕ × ℕ) × (ℕ × List (List ℕ)) =>
      (List.range p.1.1).flatMap (fun i => p.2.2.map (i :: ·))) := by
    refine computable_list_flatMap_pcp
      (fun r : ((ℕ × ℕ) × (ℕ × List (List ℕ))) × ℕ =>
        r.1.2.2.map (r.2 :: ·))
      (computable_list_range_pcp.comp (Computable.fst.comp Computable.fst)) ?_
    refine computable_list_map_pcp
      (fun s : (((ℕ × ℕ) × (ℕ × List (List ℕ))) × ℕ) × List ℕ =>
        s.1.2 :: s.2)
      (Computable.snd.comp (Computable.snd.comp Computable.fst)) ?_
    exact Computable.list_cons.comp
      (Computable.snd.comp Computable.fst) Computable.snd
  have hrec : Computable (fun p : ℕ × ℕ =>
      Nat.rec (motive := fun _ => List (List ℕ)) [[]]
        (fun _ acc => (List.range p.1).flatMap (fun i => acc.map (i :: ·))) p.2) :=
    Computable.nat_rec Computable.snd (Computable.const [[]]) hstep.to₂
  refine hrec.of_eq fun ⟨m, k⟩ => ?_
  induction k with
  | zero => rfl
  | succ k ih =>
    dsimp only [wordsOfLen]
    rw [← ih]

private lemma mem_wordsOfLen_iff {m k : ℕ} {w : List ℕ} :
    w ∈ wordsOfLen m k ↔ w.length = k ∧ ∀ a ∈ w, a < m := by
  induction k generalizing w with
  | zero =>
    simp only [wordsOfLen, List.mem_singleton, List.length_eq_zero_iff]
    exact ⟨by rintro rfl; exact ⟨rfl, fun a ha => by simp at ha⟩, fun h => h.1⟩
  | succ k ih =>
    simp only [wordsOfLen, List.mem_flatMap, List.mem_range, List.mem_map]
    constructor
    · rintro ⟨i, hi, u, hu, rfl⟩
      obtain ⟨hlen, hall⟩ := ih.mp hu
      refine ⟨by simp [hlen], fun a ha => ?_⟩
      rcases List.mem_cons.mp ha with rfl | ha'
      · exact hi
      · exact hall a ha'
    · rintro ⟨hlen, hall⟩
      cases w with
      | nil => simp at hlen
      | cons a u =>
        simp only [List.length_cons, Nat.succ.injEq] at hlen
        refine ⟨a, hall a List.mem_cons_self, u,
          ih.mpr ⟨hlen, fun b hb => hall b (List.mem_cons_of_mem _ hb)⟩, rfl⟩

private lemma wordsOfLen_nodup (m k : ℕ) : (wordsOfLen m k).Nodup := by
  induction k with
  | zero => simp [wordsOfLen]
  | succ k ih =>
    refine List.nodup_flatMap.mpr ⟨?_, ?_⟩
    · intro i _
      exact ih.map (fun _ _ h => (List.cons.inj h).2)
    · refine List.nodup_range.imp_of_mem fun {i₁ i₂} _ _ hne x hx₁ hx₂ => ?_
      simp only [List.mem_map] at hx₁ hx₂
      rcases hx₁ with ⟨u₁, _, rfl⟩
      rcases hx₂ with ⟨u₂, _, h⟩
      exact hne (List.cons.inj h).1.symm

private def wordsUpTo (m d : ℕ) : List (List ℕ) :=
  (List.range (d + 1)).flatMap (wordsOfLen m)

private lemma computable_wordsUpTo : Computable₂ wordsUpTo := by
  refine Computable₂.mk ?_
  refine computable_list_flatMap_pcp
    (fun r : (ℕ × ℕ) × ℕ => wordsOfLen r.1.1 r.2)
    (computable_list_range_pcp.comp (Computable.succ.comp Computable.snd)) ?_
  exact computable_wordsOfLen.comp (Computable.fst.comp Computable.fst) Computable.snd

private lemma mem_wordsUpTo_iff {m d : ℕ} {w : List ℕ} :
    w ∈ wordsUpTo m d ↔ w.length ≤ d ∧ ∀ a ∈ w, a < m := by
  simp only [wordsUpTo, List.mem_flatMap, List.mem_range, mem_wordsOfLen_iff]
  constructor
  · rintro ⟨k, hk, hlen, hall⟩
    exact ⟨by omega, hall⟩
  · rintro ⟨hlen, hall⟩
    exact ⟨w.length, Nat.lt_succ_of_le hlen, rfl, hall⟩

private lemma wordsUpTo_nodup (m d : ℕ) : (wordsUpTo m d).Nodup := by
  refine List.nodup_flatMap.mpr ⟨?_, ?_⟩
  · intro k _; exact wordsOfLen_nodup m k
  · refine List.nodup_range.imp_of_mem fun {k₁ k₂} _ _ hne x hx₁ hx₂ => ?_
    exact hne ((mem_wordsOfLen_iff.mp hx₁).1.symm.trans (mem_wordsOfLen_iff.mp hx₂).1)

private def evalWordPolys (K : Type*) [One K] [Mul K] (gens : RawPolyList ℕ K) (d : ℕ) :
    List (RawPoly ℕ K) :=
  (wordsUpTo gens.length d).map (rawPolyEvalGenWord K gens)

private lemma computable_evalWordPolys (K : Type) [Field K] [DecidableEq K] [Primcodable K]
    [EffectiveField K] : Computable₂ (evalWordPolys K) := by
  refine Computable₂.mk ?_
  refine computable_list_map_pcp
    (fun r : (RawPolyList ℕ K × ℕ) × List ℕ => rawPolyEvalGenWord K r.1.1 r.2)
    (computable_wordsUpTo.comp (Computable.list_length.comp Computable.fst) Computable.snd) ?_
  exact (computable_rawPolyEvalGenWord K).comp (Computable.fst.comp Computable.fst) Computable.snd

private def collectMonos (K : Type*) (polys : List (RawPoly ℕ K)) : List (List ℕ) :=
  polys.flatMap (List.map Prod.fst)

private lemma computable_collectMonos (K : Type) [Primcodable K] :
    Computable (collectMonos K) := by
  refine computable_list_flatMap_pcp
    (fun r : List (RawPoly ℕ K) × RawPoly ℕ K => r.2.map Prod.fst) Computable.id ?_
  exact computable_list_map_pcp (fun s : _ × (List ℕ × K) => s.2.1)
    Computable.snd (Computable.fst.comp Computable.snd)

private def coeffOfMono (K : Type*) [Zero K] [Add K] (w : List ℕ) (p : RawPoly ℕ K) : K :=
  (p.map (fun (u, c) => if u = w then c else 0)).foldl (· + ·) 0

private lemma computable_coeffOfMono (K : Type) [Field K] [DecidableEq K] [Primcodable K]
    [EffectiveField K] : Computable₂ (coeffOfMono K) := by
  refine Computable₂.mk ?_
  have hmap : Computable (fun q : List ℕ × RawPoly ℕ K =>
      q.2.map (fun (u, c) => if u = q.1 then c else 0)) := by
    refine computable_list_map_pcp
      (fun s : (List ℕ × RawPoly ℕ K) × (List ℕ × K) =>
        if s.2.1 = s.1.1 then s.2.2 else 0)
      Computable.snd ?_
    exact computable_ite_pcp
      (computable_eq_pcp (Computable.fst.comp Computable.snd)
        (Computable.fst.comp Computable.fst))
      (Computable.snd.comp Computable.snd)
      (Computable.const (0 : K))
  exact computable_list_foldl_pcp
    (fun s : (List ℕ × RawPoly ℕ K) × K × K => s.2.1 + s.2.2)
    hmap (Computable.const (0 : K))
    (EffectiveField.computable_add.comp (Computable.fst.comp Computable.snd)
      (Computable.snd.comp Computable.snd))

private lemma coeffOfMono_eq_coeff {K : Type*} [CommSemiring K] (w : List ℕ) (p : RawPoly ℕ K) :
    coeffOfMono K w p = coeff w (evalRawPoly p) := by
  have hfold : ∀ (l : List K) (a : K), l.foldl (· + ·) a = a + l.sum := by
    intro l
    induction l with
    | nil => intro a; simp
    | cons x xs ih => intro a; simp [List.foldl_cons, ih, add_assoc]
  unfold coeffOfMono
  rw [hfold, zero_add]
  induction p with
  | nil => simp [evalRawPoly, coeff_zero]
  | cons t ts ih =>
    rcases t with ⟨u, c⟩
    rw [List.map_cons, List.sum_cons, ih, evalRawPoly_cons, coeff_add, coeff_smul, coeff_evalWord]
    congr 1
    by_cases h : u = w
    · simp [h]
    · simp [h]

private def vecOfPoly (K : Type*) [Zero K] [Add K] (monos : List (List ℕ)) (p : RawPoly ℕ K) :
    List K :=
  monos.map (fun w => coeffOfMono K w p)

private lemma computable_vecOfPoly (K : Type) [Field K] [DecidableEq K] [Primcodable K]
    [EffectiveField K] : Computable₂ (vecOfPoly K) := by
  refine Computable₂.mk ?_
  refine computable_list_map_pcp
    (fun s : (List (List ℕ) × RawPoly ℕ K) × List ℕ => coeffOfMono K s.2 s.1.2)
    Computable.fst ?_
  exact (computable_coeffOfMono K).comp Computable.snd (Computable.snd.comp Computable.fst)

private def extractPivotStep (K : Type*) [Zero K] [DecidableEq K]
    (v : List K) (acc : List (List K) × Option (K × List K × List (List K))) :
    List (List K) × Option (K × List K × List (List K)) :=
  match v.head? with
  | none => (v :: acc.1, acc.2)
  | some a =>
    if a = 0 then
      (v :: acc.1, acc.2.map (fun r => (r.1, r.2.1, v :: r.2.2)))
    else
      (v :: acc.1, some (a, v.tail, acc.1))

private lemma computable_extractPivotStep (K : Type) [Field K] [DecidableEq K] [Primcodable K]
    [EffectiveField K] :
    Computable₂ (extractPivotStep K) := by
  refine Computable₂.mk ?_
  let X := List K × (List (List K) × Option (K × List K × List (List K)))
  have hopt : Computable (fun q : X => q.1.head?) :=
    Primrec.list_head?.to_comp.comp Computable.fst
  have hnone : Computable (fun q : X => (q.1 :: q.2.1, q.2.2)) :=
    Computable.pair (Computable.list_cons.comp Computable.fst (Computable.fst.comp Computable.snd))
      (Computable.snd.comp Computable.snd)
  let armSome : X × K → List (List K) × Option (K × List K × List (List K)) := fun p =>
    if p.2 = 0 then
      (p.1.1 :: p.1.2.1, p.1.2.2.map (fun r => (r.1, r.2.1, p.1.1 :: r.2.2)))
    else
      (p.1.1 :: p.1.2.1, some (p.2, p.1.1.tail, p.1.2.1))
  have harmSome : Computable armSome := by
    let optMap : X × K → Option (K × List K × List (List K)) :=
      fun p => p.1.2.2.map (fun r => (r.1, r.2.1, p.1.1 :: r.2.2))
    have hoptMap : Computable optMap := by
      let mapSome : (X × K) × (K × List K × List (List K)) → Option (K × List K × List (List K)) :=
        fun z => some (z.2.1, z.2.2.1, z.1.1.1 :: z.2.2.2)
      have hmapSome : Computable mapSome :=
        Computable.option_some.comp
          (Computable.pair (Computable.fst.comp Computable.snd)
            (Computable.pair (Computable.fst.comp (Computable.snd.comp Computable.snd))
              (Computable.list_cons.comp (Computable.fst.comp (Computable.fst.comp Computable.fst))
                (Computable.snd.comp (Computable.snd.comp Computable.snd)))))
      refine (Computable.option_casesOn
        (Computable.snd.comp (Computable.snd.comp Computable.fst))
        (Computable.const none) hmapSome.to₂).of_eq fun p => ?_
      dsimp only [optMap, mapSome]
      cases p.1.2.2 <;> rfl
    exact computable_ite_pcp
      (computable_eq_pcp Computable.snd (Computable.const (0 : K)))
      (Computable.pair
        (Computable.list_cons.comp (Computable.fst.comp Computable.fst)
          (Computable.fst.comp (Computable.snd.comp Computable.fst)))
        hoptMap)
      (Computable.pair
        (Computable.list_cons.comp (Computable.fst.comp Computable.fst)
          (Computable.fst.comp (Computable.snd.comp Computable.fst)))
        (Computable.option_some.comp
          (Computable.pair Computable.snd
            (Computable.pair (Primrec.list_tail.to_comp.comp (Computable.fst.comp Computable.fst))
              (Computable.fst.comp (Computable.snd.comp Computable.fst))))))
  refine (Computable.option_casesOn hopt hnone harmSome.to₂).of_eq fun ⟨v, acc⟩ => ?_
  dsimp only [extractPivotStep, armSome]
  cases v.head? <;> rfl

private def extractPivotAux (K : Type*) [Zero K] [DecidableEq K] (vs : List (List K)) :
    List (List K) × Option (K × List K × List (List K)) :=
  vs.foldr (extractPivotStep K) ([], none)

private def extractPivot (K : Type*) [Zero K] [DecidableEq K] (vs : List (List K)) :
    Option (K × List K × List (List K)) :=
  (extractPivotAux K vs).2

private lemma computable_extractPivot (K : Type) [Field K] [DecidableEq K] [Primcodable K]
    [EffectiveField K] : Computable (extractPivot K) := by
  have haux : Computable (extractPivotAux K) :=
    computable_list_foldr_pcp
      (fun r : List (List K) × (List K × (List (List K) × Option (K × List K × List (List K)))) =>
        extractPivotStep K r.2.1 r.2.2)
      Computable.id (Computable.const ([], none))
      ((computable_extractPivotStep K).comp (Computable.fst.comp Computable.snd)
        (Computable.snd.comp Computable.snd))
  exact Computable.snd.comp haux

private lemma extractPivotAux_fst (K : Type*) [Zero K] [DecidableEq K] (vs : List (List K)) :
    (extractPivotAux K vs).1 = vs := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    dsimp only [extractPivotAux, List.foldr_cons]
    change (extractPivotStep K v (extractPivotAux K vs)).1 = v :: vs
    dsimp only [extractPivotStep]
    cases v with
    | nil => simp [ih]
    | cons _ _ =>
      dsimp only [List.head?]
      split_ifs <;> simp [ih]

private lemma extractPivot_none {K : Type*} [Zero K] [DecidableEq K] {vs : List (List K)}
    (h : extractPivot K vs = none) : ∀ v ∈ vs, v.head? = none ∨ v.head? = some 0 := by
  induction vs with
  | nil => intro v hv; simp at hv
  | cons v vs ih =>
    dsimp only [extractPivot, extractPivotAux, List.foldr_cons] at h
    change (extractPivotStep K v (extractPivotAux K vs)).2 = none at h
    dsimp only [extractPivotStep] at h
    cases v with
    | nil =>
      dsimp only [List.head?] at h
      intro u hu
      rcases List.mem_cons.mp hu with rfl | hu'
      · exact Or.inl rfl
      · exact ih h u hu'
    | cons a t =>
      dsimp only [List.head?] at h
      by_cases ha : a = 0
      · rw [ite_eq_left ha] at h
        have hprev : extractPivot K vs = none := by
          dsimp only [extractPivot]
          cases h2 : (extractPivotAux K vs).2 with
          | none => rfl
          | some _ => simp [h2] at h
        intro u hu
        rcases List.mem_cons.mp hu with rfl | hu'
        · exact Or.inr (by simp [ha])
        · exact ih hprev u hu'
      · rw [ite_eq_right ha] at h
        simp at h

private lemma extractPivot_some {K : Type*} [Zero K] [DecidableEq K] {vs : List (List K)}
    (hne : ∀ v ∈ vs, v ≠ [])
    {p : K} {pt : List K} {rest : List (List K)}
    (h : extractPivot K vs = some (p, pt, rest)) :
    p ≠ 0 ∧ ∃ pre post : List (List K), vs = pre ++ (p :: pt) :: post ∧ rest = pre ++ post := by
  induction vs generalizing rest with
  | nil => simp [extractPivot, extractPivotAux] at h
  | cons v vs ih =>
    have hne_v : v ≠ [] := hne v List.mem_cons_self
    have hne_vs : ∀ u ∈ vs, u ≠ [] := fun u hu => hne u (List.mem_cons_of_mem v hu)
    dsimp only [extractPivot, extractPivotAux, List.foldr_cons] at h
    change (extractPivotStep K v (extractPivotAux K vs)).2 = some (p, pt, rest) at h
    dsimp only [extractPivotStep] at h
    cases v with
    | nil => exact absurd rfl hne_v
    | cons a t =>
      dsimp only [List.head?] at h
      by_cases ha : a = 0
      · rw [ite_eq_left ha] at h
        cases h2 : (extractPivotAux K vs).2 with
        | none => simp [h2] at h
        | some r =>
          rw [h2] at h
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl, rfl⟩
          obtain ⟨hp, pre, post, hvs, hrest⟩ := ih hne_vs h2
          exact ⟨hp, (a :: t) :: pre, post, by simp [hvs], by simp [hrest]⟩
      · rw [ite_eq_right ha] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, hrest⟩
        rw [extractPivotAux_fst] at hrest
        exact ⟨ha, [], vs, rfl, hrest.symm⟩

private def elimRow (K : Type*) [Field K] [DecidableEq K] (pInv : K) (pt v : List K) : List K :=
  match v.head? with
  | none => []
  | some b =>
    if b = 0 then v.tail
    else (List.range (min v.tail.length pt.length)).map
      (fun k => v.tail.getD k 0 - (b * pInv) * pt.getD k 0)

private lemma computable_elimRow (K : Type) [Field K] [DecidableEq K] [Primcodable K]
    [EffectiveField K] :
    Computable (fun q : K × List K × List K => elimRow K q.1 q.2.1 q.2.2) := by
  have hopt : Computable (fun q : K × List K × List K => q.2.2.head?) :=
    Primrec.list_head?.to_comp.comp (Computable.snd.comp Computable.snd)
  have hnone : Computable (fun _ : K × List K × List K => ([] : List K)) :=
    Computable.const []
  have hsome : Computable₂ (fun (q : K × List K × List K) (b : K) =>
      if b = 0 then q.2.2.tail
      else (List.range (min q.2.2.tail.length q.2.1.length)).map
        (fun k => q.2.2.tail.getD k 0 - (b * q.1) * q.2.1.getD k 0)) := by
    refine Computable₂.mk ?_
    have hvt : Computable (fun p : (K × List K × List K) × K => p.1.2.2.tail) :=
      Primrec.list_tail.to_comp.comp (Computable.snd.comp (Computable.snd.comp Computable.fst))
    have hpt : Computable (fun p : (K × List K × List K) × K => p.1.2.1) :=
      Computable.fst.comp (Computable.snd.comp Computable.fst)
    have hmin : Computable (fun p : (K × List K × List K) × K =>
        min p.1.2.2.tail.length p.1.2.1.length) := by
      have hl1 := Computable.list_length.comp hvt
      have hl2 := Computable.list_length.comp hpt
      refine (computable_ite_pcp (computable_nat_lt_pcp hl1 hl2) hl1 hl2).of_eq fun p => ?_
      by_cases hlt : p.1.2.2.tail.length < p.1.2.1.length
      · rw [ite_eq_left hlt, min_eq_left (le_of_lt hlt)]
      · rw [ite_eq_right hlt, min_eq_right (Nat.le_of_not_lt hlt)]
    have hmap : Computable (fun p : (K × List K × List K) × K =>
        (List.range (min p.1.2.2.tail.length p.1.2.1.length)).map
          (fun k => p.1.2.2.tail.getD k 0 - (p.2 * p.1.1) * p.1.2.1.getD k 0)) := by
      refine computable_list_map_pcp
        (fun r : ((K × List K × List K) × K) × ℕ =>
          r.1.1.2.2.tail.getD r.2 0 - (r.1.2 * r.1.1.1) * r.1.1.2.1.getD r.2 0)
        (computable_list_range_pcp.comp hmin) ?_
      have h1 : Computable (fun r : ((K × List K × List K) × K) × ℕ =>
          r.1.1.2.2.tail.getD r.2 0) :=
        computable_list_getD_pcp (hvt.comp Computable.fst) Computable.snd (Computable.const (0 : K))
      have h2 : Computable (fun r : ((K × List K × List K) × K) × ℕ =>
          (r.1.2 * r.1.1.1) * r.1.1.2.1.getD r.2 0) :=
        EffectiveField.computable_mul.comp
          (EffectiveField.computable_mul.comp (Computable.snd.comp Computable.fst)
            (Computable.fst.comp (Computable.fst.comp Computable.fst)))
          (computable_list_getD_pcp (hpt.comp Computable.fst) Computable.snd (Computable.const (0 : K)))
      exact (EffectiveField.computable_sub K).comp h1 h2
    exact computable_ite_pcp (computable_eq_pcp Computable.snd (Computable.const (0 : K))) hvt hmap
  exact (Computable.option_casesOn hopt hnone hsome).of_eq fun ⟨pInv, pt, v⟩ => by
    dsimp only [elimRow]
    cases v.head? <;> rfl

private lemma elimRow_length {K : Type*} [Field K] [DecidableEq K] (pInv : K)
    {pt v : List K} {cols : ℕ} (hpt : pt.length = cols) (hv : v.length = cols + 1) :
    (elimRow K pInv pt v).length = cols := by
  cases v with
  | nil => simp at hv
  | cons b vt =>
    simp only [List.length_cons, Nat.succ.injEq] at hv
    simp only [elimRow, List.head?_cons, List.tail_cons]
    split_ifs <;> simp [List.length_map, List.length_range, hpt, hv]

private lemma elimRow_getD {K : Type*} [Field K] [DecidableEq K] (pInv : K)
    {pt v : List K} {cols : ℕ} (hpt : pt.length = cols) (hv : v.length = cols + 1)
    {k : ℕ} (hk : k < cols) :
    (elimRow K pInv pt v).getD k 0 =
      v.getD (k + 1) 0 - (v.getD 0 0 * pInv) * pt.getD k 0 := by
  cases v with
  | nil => simp at hv
  | cons b vt =>
    simp only [List.length_cons, Nat.succ.injEq] at hv
    simp only [elimRow, List.head?_cons, List.tail_cons]
    have hkmin : k < min vt.length pt.length := by omega
    by_cases hb : b = 0
    · simp [hb, List.getD_eq_getElem?_getD]
    · simp only [hb, ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, List.getElem?_map, List.getElem?_range, hkmin, ↓reduceIte,
        Option.map_some, Option.getD_some]

private def stepElim (K : Type*) [Field K] [DecidableEq K] (vs : List (List K)) : List (List K) :=
  match extractPivot K vs with
  | none => vs.map List.tail
  | some (p, pt, rest) => rest.map (elimRow K p⁻¹ pt)

private lemma computable_stepElim (K : Type) [Field K] [DecidableEq K] [Primcodable K]
    [EffectiveField K] : Computable (stepElim K) := by
  have hnone : Computable (fun vs : List (List K) => vs.map List.tail) :=
    computable_list_map_pcp (fun s : List (List K) × List K => s.2.tail) Computable.id
      (Primrec.list_tail.to_comp.comp Computable.snd)
  have hsome : Computable₂ (fun (_ : List (List K)) (r : K × List K × List (List K)) =>
      r.2.2.map (elimRow K r.1⁻¹ r.2.1)) := by
    refine Computable₂.mk ?_
    refine computable_list_map_pcp
      (fun s : (List (List K) × (K × List K × List (List K))) × List K =>
        elimRow K s.1.2.1⁻¹ s.1.2.2.1 s.2)
      (Computable.snd.comp (Computable.snd.comp Computable.snd)) ?_
    exact (computable_elimRow K).comp
      (Computable.pair
        (EffectiveField.computable_inv.comp (Computable.fst.comp (Computable.snd.comp Computable.fst)))
        (Computable.pair
          (Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.fst)))
          Computable.snd))
  exact (Computable.option_casesOn (computable_extractPivot K) hnone hsome).of_eq fun vs => by
    dsimp only [stepElim]
    cases extractPivot K vs <;> rfl

private def hasLinearDepAux (K : Type*) [Field K] [DecidableEq K]
    (cols : ℕ) (vs : List (List K)) : Bool :=
  Nat.rec (motive := fun _ => List (List K) → Bool)
    (fun rows => !rows.isEmpty)
    (fun _ rec rows => rec (stepElim K rows))
    cols vs

private lemma computable_hasLinearDepAux (K : Type) [Field K] [DecidableEq K] [Primcodable K]
    [EffectiveField K] : Computable₂ (hasLinearDepAux K) := by
  refine Computable₂.mk ?_
  have hstep : Computable (fun q : (ℕ × List (List K)) × (ℕ × List (List K)) =>
      stepElim K q.2.2) :=
    (computable_stepElim K).comp (Computable.snd.comp Computable.snd)
  have hfin : Computable (fun p : ℕ × List (List K) =>
      Nat.rec (motive := fun _ => List (List K)) p.2
        (fun _ acc => stepElim K acc) p.1) :=
    Computable.nat_rec Computable.fst Computable.snd hstep.to₂
  have hrec : Computable (fun p : ℕ × List (List K) =>
      !(Nat.rec (motive := fun _ => List (List K)) p.2
        (fun _ acc => stepElim K acc) p.1).isEmpty) :=
    (Computable.option_casesOn (Primrec.list_head?.to_comp.comp hfin)
      (Computable.const false) (Computable.to₂ (Computable.const true))).of_eq fun p => by
      cases Nat.rec (motive := fun _ => List (List K)) p.2 (fun _ acc => stepElim K acc) p.1 <;>
        rfl
  refine hrec.of_eq fun ⟨cols, vs⟩ => ?_
  induction cols generalizing vs with
  | zero => rfl
  | succ c ih =>
    dsimp only [hasLinearDepAux] at ih ⊢
    have hshift : ∀ (n : ℕ) (f : List (List K) → List (List K)) (g : List (List K) → Bool) (x : List (List K)),
        Nat.rec (motive := fun _ => List (List K) → Bool) g (fun _ rec r => rec (f r)) (n + 1) x =
          Nat.rec (motive := fun _ => List (List K) → Bool) g (fun _ rec r => rec (f r)) n (f x) :=
      fun _ _ _ _ => rfl
    have hshift2 : ∀ (n : ℕ) (f : List (List K) → List (List K)) (x : List (List K)),
        f (Nat.rec (motive := fun _ => List (List K)) x (fun _ acc => f acc) n) =
          Nat.rec (motive := fun _ => List (List K)) (f x) (fun _ acc => f acc) n := by
      intro n f x
      induction n with
      | zero => rfl
      | succ k ihk =>
        change f (f (Nat.rec (motive := fun _ => List (List K)) x (fun _ acc => f acc) k)) =
          f (Nat.rec (motive := fun _ => List (List K)) (f x) (fun _ acc => f acc) k)
        rw [ihk]
    rw [hshift c (stepElim K) (fun rows => !rows.isEmpty) vs, hshift2 c (stepElim K) vs]
    exact ih (stepElim K vs)

private lemma hasLinearDepAux_iff {K : Type*} [Field K] [DecidableEq K]
    (cols : ℕ) : ∀ (vs : List (List K)), (∀ v ∈ vs, v.length = cols) →
    (hasLinearDepAux K cols vs = true ↔
      ∃ c : Fin vs.length → K, (∃ i, c i ≠ 0) ∧
        ∀ k < cols, (∑ i : Fin vs.length, c i * (vs[i.1]'i.isLt).getD k 0) = 0) := by
  induction cols with
  | zero =>
    intro vs _
    simp only [hasLinearDepAux, Nat.not_lt_zero, IsEmpty.forall_iff, implies_true, and_true]
    constructor
    · intro h
      have hne : vs ≠ [] := by simpa using h
      obtain ⟨v, vs', rfl⟩ := List.exists_cons_of_ne_nil hne
      exact ⟨fun _ => 1, ⟨0, one_ne_zero⟩⟩
    · rintro ⟨c, ⟨i, _⟩⟩
      cases vs with
      | nil => exact Fin.elim0 i
      | cons _ _ => simp
  | succ cols ih =>
    intro vs hlen
    change hasLinearDepAux K cols (stepElim K vs) = true ↔ _
    dsimp only [stepElim]
    cases hpiv : extractPivot K vs with
    | none =>
      have htail_len : ∀ v ∈ vs.map List.tail, v.length = cols := by
        intro v hv
        rw [List.mem_map] at hv
        rcases hv with ⟨u, hu, rfl⟩
        have := hlen u hu
        cases u with
        | nil => simp at this
        | cons _ _ => simpa using this
      rw [ih (vs.map List.tail) htail_len]
      have hhead0 : ∀ i : Fin vs.length, (vs[i.1]'i.isLt).getD 0 0 = 0 := by
        intro i
        have hi := extractPivot_none hpiv _ (List.getElem_mem i.isLt)
        have hli := hlen _ (List.getElem_mem i.isLt)
        cases hu : vs[i.1]'i.isLt with
        | nil => simp [hu] at hli
        | cons a t =>
          rw [hu] at hi
          rcases hi with hnone | hsome
          · simp at hnone
          · simp only [List.head?_cons, Option.some.injEq] at hsome
            simp [hsome]
      have htail_getD : ∀ (i : Fin vs.length) (k : ℕ),
          ((vs.map List.tail)[i.1]'(by simp [i.isLt])).getD k 0 =
            (vs[i.1]'i.isLt).getD (k + 1) 0 := by
        intro i k
        rw [List.getElem_map]
        cases vs[i.1]'i.isLt with
        | nil => simp
        | cons _ _ => simp [List.getD_eq_getElem?_getD]
      let eLen : Fin vs.length ≃ Fin (vs.map List.tail).length := finCongr (by simp)
      constructor
      · rintro ⟨c, ⟨j, hj⟩, hsum⟩
        refine ⟨fun i => c (eLen i), ⟨eLen.symm j, by simpa using hj⟩, fun k hk => ?_⟩
        cases k with
        | zero =>
          simp only [hhead0, mul_zero, Finset.sum_const_zero]
        | succ k' =>
          have hsum' := hsum k' (Nat.succ_lt_succ_iff.mp hk)
          have hsum_eq : (∑ i : Fin vs.length, c (eLen i) * (vs[i.1]'i.isLt).getD (k' + 1) 0) =
              ∑ x : Fin (vs.map List.tail).length,
                c x * ((vs.map List.tail)[x.1]'x.isLt).getD k' 0 := by
            refine Fintype.sum_equiv eLen _ _ fun i => ?_
            simp only [eLen, finCongr]
            congr 1
            exact (htail_getD i k').symm
          rw [hsum_eq, hsum']
      · rintro ⟨c, ⟨i, hi⟩, hsum⟩
        refine ⟨fun j => c (eLen.symm j), ⟨eLen i, by simpa using hi⟩, fun k hk => ?_⟩
        have hsum' := hsum (k + 1) (Nat.succ_lt_succ hk)
        have hsum_eq : (∑ j : Fin (vs.map List.tail).length,
              c (eLen.symm j) * ((vs.map List.tail)[j.1]'j.isLt).getD k 0) =
            ∑ i : Fin vs.length, c i * (vs[i.1]'i.isLt).getD (k + 1) 0 := by
          refine Fintype.sum_equiv eLen.symm _ _ fun j => ?_
          simp only [eLen, finCongr]
          congr 1
          exact htail_getD (eLen.symm j) k
        rw [hsum_eq, hsum']
    | some r =>
      rcases r with ⟨p, pt, rest⟩
      have hne_vs : ∀ v ∈ vs, v ≠ [] := fun v hv h0 => by
        have := hlen v hv
        simp [h0] at this
      obtain ⟨hp, pre, post, rfl, rfl⟩ := extractPivot_some hne_vs hpiv
      have hpiv_len : (p :: pt).length = cols + 1 := hlen (p :: pt) (by simp)
      have hpt_len : pt.length = cols := by simpa using hpiv_len
      have hrest_len : ∀ v ∈ pre ++ post, v.length = cols + 1 :=
        fun v hv => hlen v (by
          simp only [List.mem_append, List.mem_cons] at hv ⊢
          rcases hv with h1 | h2
          · exact Or.inl h1
          · exact Or.inr (Or.inr h2))
      have helim_len : ∀ v ∈ (pre ++ post).map (elimRow K p⁻¹ pt), v.length = cols := by
        intro v hv
        rw [List.mem_map] at hv
        rcases hv with ⟨u, hu, rfl⟩
        exact elimRow_length p⁻¹ hpt_len (hrest_len u hu)
      rw [ih _ helim_len]
      let eFull : Fin (pre ++ (p :: pt) :: post).length ≃ Option (Fin (pre ++ post).length) :=
        { toFun := fun i =>
            if h : i.1 < pre.length then some ⟨i.1, by simp [List.length_append]; omega⟩
            else if h2 : i.1 = pre.length then none
            else some ⟨i.1 - 1, by
              have := i.isLt
              simp only [List.length_append, List.length_cons] at this ⊢
              omega⟩
          invFun := fun o => match o with
            | none => ⟨pre.length, by simp [List.length_append]⟩
            | some j =>
              if h : j.1 < pre.length then ⟨j.1, by simp [List.length_append]; omega⟩
              else ⟨j.1 + 1, by
                have := j.isLt
                simp only [List.length_append, List.length_cons] at this ⊢
                omega⟩
          left_inv := fun i => by
            dsimp only
            by_cases h1 : i.1 < pre.length
            · rw [dite_eq_left h1]
              dsimp only
              rw [dite_eq_left h1]
            · by_cases h2 : i.1 = pre.length
              · rw [dite_eq_right h1, dite_eq_left h2]
                exact Fin.ext h2.symm
              · have hge : ¬ (i.1 - 1 < pre.length) := by omega
                rw [dite_eq_right h1, dite_eq_right h2]
                dsimp only
                rw [dite_eq_right hge]
                exact Fin.ext (by dsimp; omega)
          right_inv := fun o => by
            cases o with
            | none =>
              dsimp only
              have hlt : ¬ (pre.length < pre.length) := lt_irrefl _
              rw [dite_eq_right hlt, dite_eq_left rfl]
            | some j =>
              dsimp only
              by_cases h1 : j.1 < pre.length
              · rw [dite_eq_left h1, dite_eq_left h1]
              · have hge : ¬ (j.1 + 1 < pre.length) := by omega
                have hne : ¬ (j.1 + 1 = pre.length) := by omega
                rw [dite_eq_right h1, dite_eq_right hge, dite_eq_right hne]
                exact congrArg some (Fin.ext (Nat.add_sub_cancel j.1 1)) }
      have heFull_get : ∀ i : Fin (pre ++ (p :: pt) :: post).length,
          (pre ++ (p :: pt) :: post)[i.1]'i.isLt =
            match eFull i with
            | none => p :: pt
            | some j => (pre ++ post)[j.1]'j.isLt := by
        intro i
        dsimp only [eFull]
        by_cases h1 : i.1 < pre.length
        · simp [h1, List.getElem_append_left]
        · by_cases h2 : i.1 = pre.length
          · simp [h2]
          · have hgt : pre.length ≤ i.1 - 1 := by omega
            simp only [Equiv.coe_fn_mk]
            rw [dite_eq_right h1, dite_eq_right h2]
            dsimp only
            rw [List.getElem_append_right (by omega), List.getElem_append_right hgt]
            have hidx : i.1 - pre.length = (i.1 - 1 - pre.length) + 1 := by omega
            simp [hidx]
      let eMap : Fin ((pre ++ post).map (elimRow K p⁻¹ pt)).length ≃ Fin (pre ++ post).length :=
        finCongr (by simp)
      constructor
      · rintro ⟨c', ⟨j₀, hj₀⟩, hsum⟩
        let c₀ : K := - ∑ j : Fin (pre ++ post).length,
          c' (eMap.symm j) * (((pre ++ post)[j.1]'j.isLt).getD 0 0 * p⁻¹)
        let c : Fin (pre ++ (p :: pt) :: post).length → K := fun i =>
          match eFull i with
          | none => c₀
          | some j => c' (eMap.symm j)
        refine ⟨c, ⟨eFull.symm (some (eMap j₀)), ?_⟩, fun k hk => ?_⟩
        · simpa [c] using hj₀
        · have hsum_full : (∑ i : Fin (pre ++ (p :: pt) :: post).length,
              c i * ((pre ++ (p :: pt) :: post)[i.1]'i.isLt).getD k 0) =
              c₀ * (p :: pt).getD k 0 + ∑ j : Fin (pre ++ post).length,
                c' (eMap.symm j) * ((pre ++ post)[j.1]'j.isLt).getD k 0 := by
            rw [Fintype.sum_equiv eFull _
              (fun o => match o with
                | none => c₀ * (p :: pt).getD k 0
                | some j => c' (eMap.symm j) * ((pre ++ post)[j.1]'j.isLt).getD k 0)
              (fun i => by simp only [c, heFull_get i]; cases eFull i <;> rfl),
              Fintype.sum_option]
          rw [hsum_full]
          cases k with
          | zero =>
            simp only [c₀, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
              Option.getD_some, neg_mul, Finset.sum_mul]
            rw [neg_add_eq_zero]
            refine Finset.sum_congr rfl fun j _ => ?_
            have hlj := hrest_len _ (List.getElem_mem j.isLt)
            cases hu : (pre ++ post)[j.1]'j.isLt with
            | nil => simp [hu] at hlj
            | cons b vt =>
              simp only [List.getElem?_cons_zero, Option.getD_some]
              rw [mul_assoc, mul_assoc, inv_mul_cancel₀ hp, mul_one]
          | succ k' =>
            have hsum' := hsum k' (Nat.succ_lt_succ_iff.mp hk)
            have hsum_map : (∑ l : Fin ((pre ++ post).map (elimRow K p⁻¹ pt)).length,
                c' l * ((pre ++ post).map (elimRow K p⁻¹ pt))[l.1].getD k' 0) =
                ∑ j : Fin (pre ++ post).length,
                  c' (eMap.symm j) * (elimRow K p⁻¹ pt ((pre ++ post)[j.1]'j.isLt)).getD k' 0 := by
              refine Fintype.sum_equiv eMap _ _ fun l => ?_
              dsimp only [eMap, finCongr]
              rw [List.getElem_map]
              rfl
            rw [hsum_map] at hsum'
            simp only [elimRow_getD p⁻¹ hpt_len (hrest_len _ (List.getElem_mem _))
              (Nat.succ_lt_succ_iff.mp hk), mul_sub, Finset.sum_sub_distrib] at hsum'
            have hptk : (p :: pt).getD (k' + 1) 0 = pt.getD k' 0 := by
              simp [List.getD_eq_getElem?_getD]
            rw [hptk]
            calc
              c₀ * pt.getD k' 0 + ∑ j : Fin (pre ++ post).length,
                  c' (eMap.symm j) * ((pre ++ post)[j.1]'j.isLt).getD (k' + 1) 0
                = c₀ * pt.getD k' 0 +
                    (∑ j : Fin (pre ++ post).length,
                      c' (eMap.symm j) * (((pre ++ post)[j.1]'j.isLt).getD 0 0 * p⁻¹) *
                        pt.getD k' 0) := by
                  have hsub : (∑ j : Fin (pre ++ post).length,
                      c' (eMap.symm j) * ((pre ++ post)[j.1]'j.isLt).getD (k' + 1) 0) =
                      ∑ j : Fin (pre ++ post).length,
                        c' (eMap.symm j) * (((pre ++ post)[j.1]'j.isLt).getD 0 0 * p⁻¹ * pt.getD k' 0) :=
                    sub_eq_zero.mp hsum'
                  rw [hsub]
                  refine congrArg (c₀ * pt.getD k' 0 + ·) (Finset.sum_congr rfl fun j _ => by ring)
              _ = 0 := by
                simp only [c₀, ← Finset.sum_mul, neg_mul, neg_add_cancel]
      · rintro ⟨c, ⟨i₀, hi₀⟩, hsum⟩
        let c₀ : K := c (eFull.symm none)
        let c' : Fin ((pre ++ post).map (elimRow K p⁻¹ pt)).length → K :=
          fun l => c (eFull.symm (some (eMap l)))
        have hsum0 := hsum 0 (Nat.zero_lt_succ cols)
        have hsum0_eq : (∑ i : Fin (pre ++ (p :: pt) :: post).length,
              c i * ((pre ++ (p :: pt) :: post)[i.1]'i.isLt).getD 0 0) =
            c₀ * p + ∑ j : Fin (pre ++ post).length,
              c' (eMap.symm j) * ((pre ++ post)[j.1]'j.isLt).getD 0 0 := by
          rw [Fintype.sum_equiv eFull _
            (fun o => match o with
              | none => c₀ * p
              | some j => c' (eMap.symm j) * ((pre ++ post)[j.1]'j.isLt).getD 0 0)
            (fun i => by
              simp only [c₀, c', heFull_get i]
              cases ho : eFull i with
              | none =>
                have hi : i = eFull.symm none := eFull.injective (by simp [ho])
                simp [hi, List.getD_eq_getElem?_getD]
              | some j =>
                have hi : i = eFull.symm (some j) := eFull.injective (by simp [ho])
                simp [hi]),
            Fintype.sum_option]
        rw [hsum0_eq] at hsum0
        have hex_nz : ∃ l, c' l ≠ 0 := by
          by_contra hall
          push Not at hall
          have hc0_eq : c₀ = 0 := by
            have hsum_zero : ∑ j : Fin (pre ++ post).length,
                c' (eMap.symm j) * ((pre ++ post)[j.1]'j.isLt).getD 0 0 = 0 :=
              Finset.sum_eq_zero fun j _ => by rw [hall (eMap.symm j), zero_mul]
            rw [hsum_zero, add_zero, mul_eq_zero] at hsum0
            exact hsum0.resolve_right hp
          apply hi₀
          cases ho : eFull i₀ with
          | none =>
            have : i₀ = eFull.symm none := eFull.injective (by simp [ho])
            rwa [this]
          | some j =>
            have : i₀ = eFull.symm (some (eMap (eMap.symm j))) := eFull.injective (by simp [ho])
            rw [this]
            exact hall (eMap.symm j)
        refine ⟨c', hex_nz, fun k hk => ?_⟩
        have hsumk := hsum (k + 1) (Nat.succ_lt_succ hk)
        have hsumk_eq : (∑ i : Fin (pre ++ (p :: pt) :: post).length,
              c i * ((pre ++ (p :: pt) :: post)[i.1]'i.isLt).getD (k + 1) 0) =
            c₀ * pt.getD k 0 + ∑ j : Fin (pre ++ post).length,
              c' (eMap.symm j) * ((pre ++ post)[j.1]'j.isLt).getD (k + 1) 0 := by
          rw [Fintype.sum_equiv eFull _
            (fun o => match o with
              | none => c₀ * pt.getD k 0
              | some j => c' (eMap.symm j) * ((pre ++ post)[j.1]'j.isLt).getD (k + 1) 0)
            (fun i => by
              simp only [c₀, c', heFull_get i]
              cases ho : eFull i with
              | none =>
                have hi : i = eFull.symm none := eFull.injective (by simp [ho])
                simp [hi, List.getD_eq_getElem?_getD]
              | some j =>
                have hi : i = eFull.symm (some j) := eFull.injective (by simp [ho])
                simp [hi]),
            Fintype.sum_option]
        rw [hsumk_eq] at hsumk
        have hsum_map : (∑ l : Fin ((pre ++ post).map (elimRow K p⁻¹ pt)).length,
            c' l * ((pre ++ post).map (elimRow K p⁻¹ pt))[l.1].getD k 0) =
            ∑ j : Fin (pre ++ post).length,
              c' (eMap.symm j) * (elimRow K p⁻¹ pt ((pre ++ post)[j.1]'j.isLt)).getD k 0 := by
          refine Fintype.sum_equiv eMap _ _ fun l => ?_
          dsimp only [eMap, finCongr]
          rw [List.getElem_map]
          rfl
        rw [hsum_map]
        simp_rw [elimRow_getD p⁻¹ hpt_len (hrest_len _ (List.getElem_mem _)) hk, mul_sub]
        rw [Finset.sum_sub_distrib, sub_eq_zero]
        have hc₀_mul : c₀ * p = - ∑ j : Fin (pre ++ post).length,
            c' (eMap.symm j) * ((pre ++ post)[j.1]'j.isLt).getD 0 0 :=
          eq_neg_of_add_eq_zero_left hsum0
        have hc₀_val : c₀ = (- ∑ j : Fin (pre ++ post).length,
            c' (eMap.symm j) * ((pre ++ post)[j.1]'j.isLt).getD 0 0) * p⁻¹ := by
          rw [← hc₀_mul, mul_assoc, mul_inv_cancel₀ hp, mul_one]
        have hsumk' : ∑ j : Fin (pre ++ post).length,
            c' (eMap.symm j) * ((pre ++ post)[j.1]'j.isLt).getD (k + 1) 0 =
            - (c₀ * pt.getD k 0) := eq_neg_of_add_eq_zero_right hsumk
        rw [hsumk', hc₀_val, neg_mul, neg_mul, neg_neg, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => by ring

private def hasRelUpToDegBool (K : Type*) [Field K] [DecidableEq K]
    (gens : RawPolyList ℕ K) (d : ℕ) : Bool :=
  let polys := evalWordPolys K gens d
  let monos := collectMonos K polys
  let vecs := polys.map (vecOfPoly K monos)
  hasLinearDepAux K monos.length vecs

private lemma computable_hasRelUpToDegBool (K : Type) [Field K] [DecidableEq K] [Primcodable K]
    [EffectiveField K] : Computable₂ (hasRelUpToDegBool K) := by
  refine Computable₂.mk ?_
  have hpolys : Computable (fun q : RawPolyList ℕ K × ℕ => evalWordPolys K q.1 q.2) :=
    (computable_evalWordPolys K).comp Computable.fst Computable.snd
  have hmonos : Computable (fun q : RawPolyList ℕ K × ℕ =>
      collectMonos K (evalWordPolys K q.1 q.2)) :=
    (computable_collectMonos K).comp hpolys
  have hvecs : Computable (fun q : RawPolyList ℕ K × ℕ =>
      (evalWordPolys K q.1 q.2).map (vecOfPoly K (collectMonos K (evalWordPolys K q.1 q.2)))) :=
    computable_list_map_pcp
      (fun r : (RawPolyList ℕ K × ℕ) × RawPoly ℕ K =>
        vecOfPoly K (collectMonos K (evalWordPolys K r.1.1 r.1.2)) r.2)
      hpolys
      ((computable_vecOfPoly K).comp (hmonos.comp Computable.fst) Computable.snd)
  exact ((computable_hasLinearDepAux K).comp
    (Computable.list_length.comp hmonos) hvecs).of_eq fun _ => rfl

private lemma freeAlgebra_eq_zero_iff_coeff {K A : Type*} [CommSemiring K] (f : FreeAlgebra K A) :
    f = 0 ↔ ∀ w : List A, coeff w f = 0 := by
  constructor
  · rintro rfl w; exact coeff_zero w
  · intro h
    rw [← sum_coeff_evalWord f]
    exact Finset.sum_eq_zero fun w _ => by
      have : (FreeAlgebra.equivMonoidAlgebraFreeMonoid f).coeff w = 0 := by
        simpa [coeff] using h (FreeMonoid.toList w)
      simp [this]

private lemma evalRawPoly_eq_freeAlgebra_lift {K : Type*} [CommSemiring K] (gens : RawPolyList ℕ K)
    (idxWord : List ℕ) (hall : ∀ a ∈ idxWord, a < gens.length) :
    FreeAlgebra.lift K (fun i : Fin gens.length => evalRawPoly (gens[i.1]'i.isLt))
        (evalWord (idxWord.pmap (fun a h => (⟨a, h⟩ : Fin gens.length)) hall)) =
      evalRawPoly (rawPolyEvalGenWord K gens idxWord) := by
  rw [evalRawPoly_rawPolyEvalGenWord]
  induction idxWord with
  | nil => simp [evalWord_nil]
  | cons a ws ih =>
    have ha : a < gens.length := hall a List.mem_cons_self
    simp only [List.pmap_cons, evalWord_cons, map_mul, FreeAlgebra.lift_ι_apply]
    rw [ih (fun b hb => hall b (List.mem_cons_of_mem _ hb))]
    congr 1
    simp [List.getD_eq_getElem?_getD, ha]

private lemma pmap_fin_length {n : ℕ} (w : List ℕ) (hw : ∀ a ∈ w, a < n) :
    (w.pmap (fun a h => (⟨a, h⟩ : Fin n)) hw).length = w.length :=
  List.length_pmap

private lemma map_val_pmap_fin {n : ℕ} (w : List ℕ) (hw : ∀ a ∈ w, a < n) :
    (w.pmap (fun a h => (⟨a, h⟩ : Fin n)) hw).map Fin.val = w := by
  induction w with
  | nil => rfl
  | cons a ws ih => simp [List.pmap_cons, ih]

private lemma hasRelUpToDegBool_eq_true_iff (K : Type) [Field K] [DecidableEq K]
    (gens : RawPolyList ℕ K) (d : ℕ) :
    hasRelUpToDegBool K gens d = true ↔
      ∃ r : FreeAlgebra K (Fin gens.length), r ≠ 0 ∧ polyDeg r ≤ d ∧
        FreeAlgebra.lift K (fun i : Fin gens.length => evalRawPoly (gens[i.1]'i.isLt)) r = 0 := by
  let polys := evalWordPolys K gens d
  let monos := collectMonos K polys
  let vecs := polys.map (vecOfPoly K monos)
  have hlen : ∀ v ∈ vecs, v.length = monos.length := by
    intro v hv
    rw [List.mem_map] at hv
    rcases hv with ⟨p, _, rfl⟩
    simp [vecOfPoly]
  change hasLinearDepAux K monos.length vecs = true ↔ _
  rw [hasLinearDepAux_iff monos.length vecs hlen]
  let B := wordsUpTo gens.length d
  have hB_nodup : B.Nodup := wordsUpTo_nodup gens.length d
  have hpolys_len : polys.length = B.length := by simp [polys, evalWordPolys, B]
  have hvecs_len : vecs.length = B.length := by simp [vecs, hpolys_len]
  let eB : Fin vecs.length ≃ Fin B.length := finCongr hvecs_len
  let u : Fin B.length → List (Fin gens.length) := fun j =>
    (B[j.1]'j.isLt).pmap (fun a h => (⟨a, h⟩ : Fin gens.length))
      (mem_wordsUpTo_iff.mp (List.getElem_mem j.isLt)).2
  have hu_map : ∀ j : Fin B.length, (u j).map Fin.val = B[j.1]'j.isLt :=
    fun j => map_val_pmap_fin _ _
  have hu_inj : Function.Injective u := by
    intro j₁ j₂ h
    have hm : B[j₁.1]'j₁.isLt = B[j₂.1]'j₂.isLt := by
      rw [← hu_map j₁, ← hu_map j₂, h]
    exact Fin.ext (hB_nodup.getElem_inj_iff.mp hm)
  have hu_len : ∀ j : Fin B.length, (u j).length ≤ d := by
    intro j
    simpa [u, pmap_fin_length] using (mem_wordsUpTo_iff.mp (List.getElem_mem j.isLt)).1
  have hlift_u : ∀ j : Fin B.length,
      FreeAlgebra.lift K (fun i : Fin gens.length => evalRawPoly (gens[i.1]'i.isLt))
          (evalWord (u j)) =
        evalRawPoly (polys[j.1]'(hpolys_len.symm ▸ j.isLt)) := by
    intro j
    simpa [polys, evalWordPolys, B] using
      evalRawPoly_eq_freeAlgebra_lift gens (B[j.1]'j.isLt)
        (mem_wordsUpTo_iff.mp (List.getElem_mem j.isLt)).2
  have hvec_getD : ∀ (j : Fin B.length) (k : ℕ) (hk : k < monos.length),
      (vecs[(eB.symm j).1]'(eB.symm j).isLt).getD k 0 =
        coeff (monos[k]'hk) (evalRawPoly (polys[j.1]'(hpolys_len.symm ▸ j.isLt))) := by
    intro j k hk
    have hidx : (eB.symm j).1 = j.1 := rfl
    have hj_polys : j.1 < polys.length := hpolys_len.symm ▸ j.isLt
    have hj_vecs : (eB.symm j).1 < vecs.length := (eB.symm j).isLt
    have hvec_eq : vecs[(eB.symm j).1]'hj_vecs = vecOfPoly K monos (polys[j.1]'hj_polys) := by
      simp [vecs, hidx]
    rw [hvec_eq]
    simp [vecOfPoly, List.getD_eq_getElem?_getD, hk, coeffOfMono_eq_coeff]
  have hsum_iff_lift : ∀ c : Fin B.length → K,
      (∀ (k : ℕ) (hk : k < monos.length),
        (∑ j : Fin B.length, c j *
          coeff (monos[k]'hk) (evalRawPoly (polys[j.1]'(hpolys_len.symm ▸ j.isLt)))) = 0) ↔
      FreeAlgebra.lift K (fun i : Fin gens.length => evalRawPoly (gens[i.1]'i.isLt))
        (∑ j : Fin B.length, c j • evalWord (u j)) = 0 := by
    intro c
    rw [map_sum]
    simp_rw [map_smul, hlift_u]
    rw [freeAlgebra_eq_zero_iff_coeff]
    constructor
    · intro hk m
      rw [coeff_sum]
      simp_rw [coeff_smul]
      by_cases hm : m ∈ monos
      · let idx := monos.idxOf m
        have hidx : idx < monos.length := List.idxOf_lt_length_iff.mpr hm
        have hm_eq : monos[idx]'hidx = m := List.getElem_idxOf hidx
        rw [← hm_eq]
        exact hk idx hidx
      · apply Finset.sum_eq_zero
        intro j _
        have hm_notin : m ∉ (polys[j.1]'(hpolys_len.symm ▸ j.isLt)).map Prod.fst := by
          intro hmem
          apply hm
          simp only [monos, collectMonos, List.mem_flatMap]
          exact ⟨polys[j.1]'(hpolys_len.symm ▸ j.isLt), List.getElem_mem _, hmem⟩
        have hzero : coeff m (evalRawPoly (polys[j.1]'(hpolys_len.symm ▸ j.isLt))) = 0 := by
          rw [← coeffOfMono_eq_coeff]
          have hmap0 : (polys[j.1]'(hpolys_len.symm ▸ j.isLt)).map
              (fun (w, x) => if w = m then x else 0) =
              List.replicate (polys[j.1]'(hpolys_len.symm ▸ j.isLt)).length (0 : K) := by
            apply List.ext_getElem (by simp)
            intro i hi1 hi2
            simp only [List.getElem_map, List.getElem_replicate]
            have hi1' : i < (polys[j.1]'(hpolys_len.symm ▸ j.isLt)).length := by simpa using hi1
            have hne : (polys[j.1]'(hpolys_len.symm ▸ j.isLt))[i].1 ≠ m := by
              intro heq
              apply hm_notin
              rw [← heq]
              exact List.mem_map.mpr ⟨_, List.getElem_mem hi1', rfl⟩
            simp [hne]
          dsimp only [coeffOfMono]
          rw [hmap0]
          have hfold0 : ∀ n : ℕ, (List.replicate n (0 : K)).foldl (· + ·) 0 = 0 := by
            intro n; induction n with
            | zero => rfl
            | succ n ihn => simp [List.replicate_succ, List.foldl_cons, ihn]
          exact hfold0 _
        rw [hzero, mul_zero]
    · intro hm k hk
      simpa [coeff_sum, coeff_smul] using hm (monos[k]'hk)
  constructor
  · rintro ⟨c, ⟨i₀, hi₀⟩, hsum⟩
    let c' : Fin B.length → K := fun j => c (eB.symm j)
    let r : FreeAlgebra K (Fin gens.length) := ∑ j : Fin B.length, c' j • evalWord (u j)
    have hcoeff_r : ∀ j₀ : Fin B.length, coeff (u j₀) r = c' j₀ := by
      intro j₀
      dsimp only [r]
      rw [coeff_sum]
      simp_rw [coeff_smul, coeff_evalWord, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single j₀]
      · simp
      · intro j _ hne
        rw [ite_eq_right (fun h => hne (hu_inj h))]
      · intro hnot; exact absurd (Finset.mem_univ j₀) hnot
    refine ⟨r, ?_, ?_, ?_⟩
    · intro hr0
      have hz := hcoeff_r (eB i₀)
      rw [hr0, coeff_zero] at hz
      have he : eB.symm (eB i₀) = i₀ := eB.symm_apply_apply i₀
      dsimp only [c'] at hz
      rw [he] at hz
      exact hi₀ hz.symm
    · rw [polyDeg_le_iff]
      intro v hv
      dsimp only [r]
      rw [coeff_sum]
      apply Finset.sum_eq_zero
      intro j _
      rw [coeff_smul, coeff_evalWord]
      have hne : u j ≠ v := fun heq => by
        have := hu_len j
        rw [heq] at this
        omega
      simp [hne]
    · refine (hsum_iff_lift c').mp fun k hk => ?_
      have hsumk := hsum k hk
      have hsum_eq : (∑ i : Fin vecs.length, c i * (vecs[i.1]'i.isLt).getD k 0) =
          ∑ j : Fin B.length,
            c' j * coeff (monos[k]'hk) (evalRawPoly (polys[j.1]'(hpolys_len.symm ▸ j.isLt))) := by
        refine Fintype.sum_equiv eB _ _ fun i => ?_
        have hi_eq : eB.symm (eB i) = i := eB.symm_apply_apply i
        change c i * (vecs[i.1]'i.isLt).getD k 0 =
          c' (eB i) * coeff (monos[k]'hk) (evalRawPoly (polys[(eB i).1]'(hpolys_len.symm ▸ (eB i).isLt)))
        rw [← hvec_getD (eB i) k hk, hi_eq]
        rfl
      rw [hsum_eq] at hsumk
      exact hsumk
  · rintro ⟨r, hr_ne, hr_deg, hr_lift⟩
    let c' : Fin B.length → K := fun j => coeff (u j) r
    have hr_eq : r = ∑ j : Fin B.length, c' j • evalWord (u j) := by
      rw [← sub_eq_zero, freeAlgebra_eq_zero_iff_coeff]
      intro v
      rw [coeff_sub, coeff_sum]
      simp_rw [coeff_smul, coeff_evalWord, mul_ite, mul_one, mul_zero]
      by_cases hv : v.length ≤ d
      · have hmap_mem : v.map Fin.val ∈ B := by
          rw [mem_wordsUpTo_iff]
          refine ⟨by simpa using hv, fun a ha => ?_⟩
          rw [List.mem_map] at ha
          rcases ha with ⟨b, _, rfl⟩
          exact b.isLt
        let idx := B.idxOf (v.map Fin.val)
        have hidx : idx < B.length := List.idxOf_lt_length_iff.mpr hmap_mem
        let j₀ : Fin B.length := ⟨idx, hidx⟩
        have hu_j0 : u j₀ = v := by
          apply List.map_injective_iff.mpr Fin.val_injective
          rw [hu_map j₀]
          exact List.getElem_idxOf hidx
        rw [Finset.sum_eq_single j₀]
        · simp [c', hu_j0]
        · intro j _ hne
          rw [ite_eq_right]
          intro h
          exact hne (hu_inj (h.trans hu_j0.symm))
        · intro hnot; exact absurd (Finset.mem_univ j₀) hnot
      · have hgt : polyDeg r < v.length := lt_of_le_of_lt hr_deg (Nat.lt_of_not_ge hv)
        rw [coeff_eq_zero_of_polyDeg_lt hgt, zero_sub, neg_eq_zero]
        apply Finset.sum_eq_zero
        intro j _
        have hne : u j ≠ v := fun heq => by
          have := hu_len j
          rw [heq] at this
          exact hv this
        simp [hne]
    have hc'_nz : ∃ j : Fin B.length, c' j ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hr_ne
      rw [hr_eq]
      exact Finset.sum_eq_zero fun j _ => by simp [hall j]
    have hsumk := (hsum_iff_lift c').mpr (hr_eq ▸ hr_lift)
    rcases hc'_nz with ⟨j₀, hj₀⟩
    refine ⟨fun i => c' (eB i), ⟨eB.symm j₀, by simpa using hj₀⟩, fun k hk => ?_⟩
    have hsum_eq : (∑ i : Fin vecs.length, c' (eB i) * (vecs[i.1]'i.isLt).getD k 0) =
        ∑ j : Fin B.length,
          c' j * coeff (monos[k]'hk) (evalRawPoly (polys[j.1]'(hpolys_len.symm ▸ j.isLt))) := by
      refine Fintype.sum_equiv eB _ _ fun i => ?_
      change c' (eB i) * (vecs[i.1]'i.isLt).getD k 0 =
        c' (eB i) * coeff (monos[k]'hk) (evalRawPoly (polys[(eB i).1]'(hpolys_len.symm ▸ (eB i).isLt)))
      have hi_eq : eB.symm (eB i) = i := eB.symm_apply_apply i
      have h1 := hvec_getD (eB i) k hk
      rw [hi_eq] at h1
      rw [h1]
    rw [hsum_eq]
    exact hsumk k hk

private noncomputable def embedFinNat (n : ℕ) (K : Type*) [Field K] :
    FreeAlgebra K (Fin n) →ₐ[K] FreeAlgebra K ℕ :=
  FreeAlgebra.lift K (fun a => FreeAlgebra.ι K a.1)

private lemma embedFinNat_injective (n : ℕ) (K : Type*) [Field K] :
    Function.Injective (embedFinNat n K) := by
  let ψ : FreeAlgebra K ℕ →ₐ[K] FreeAlgebra K (Fin n) :=
    FreeAlgebra.lift K (fun m => if h : m < n then FreeAlgebra.ι K ⟨m, h⟩ else 0)
  have hcomp : ψ.comp (embedFinNat n K) = AlgHom.id K _ := by
    ext a
    simp [embedFinNat, ψ]
  intro x y hxy
  have := congrArg ψ hxy
  change (ψ.comp (embedFinNat n K)) x = (ψ.comp (embedFinNat n K)) y at this
  rwa [hcomp] at this

private lemma embedFinNat_evalRawPoly_fin2 {K : Type*} [Field K] (p : RawPoly (Fin 2) K) :
    embedFinNat 2 K (evalRawPoly p) =
      evalRawPoly (p.map (fun (w, c) => (w.map Fin.val, c))) := by
  induction p with
  | nil => simp [evalRawPoly]
  | cons t ts ih =>
    rcases t with ⟨w, c⟩
    rw [evalRawPoly_cons, map_add, map_smul, ih, List.map_cons, evalRawPoly_cons]
    congr 1
    congr 1
    induction w with
    | nil => simp [evalWord_nil]
    | cons a ws ihw =>
      dsimp only
      rw [evalWord_cons, map_mul, ihw, List.map_cons, evalWord_cons]
      simp [embedFinNat]

private lemma embedFinNat_liftWordFin (n : ℕ) (K : Type*) [Field K] (w : List ℕ)
    (hw : ∀ a ∈ w, a < n) : embedFinNat n K (liftWordFin n w) = evalWord w := by
  induction w with
  | nil => simp [liftWordFin, evalWord_nil]
  | cons a ws ihw =>
    have ha : a < n := hw a List.mem_cons_self
    have hcons : liftWordFin n (a :: ws) = FreeAlgebra.ι K ⟨a, ha⟩ * liftWordFin n ws := by
      simp [liftWordFin, dite_eq_left ha]
    rw [hcons, map_mul, evalWord_cons, ihw (fun b hb => hw b (List.mem_cons_of_mem a hb))]
    simp [embedFinNat]

private lemma embedFinNat_evalRawPolyFin {K : Type*} [Field K] (n : ℕ)
    (p : RawPoly ℕ K) (hp : ∀ t ∈ p, ∀ a ∈ t.1, a < n) :
    embedFinNat n K (evalRawPolyFin n p) = evalRawPoly p := by
  induction p with
  | nil => simp [evalRawPolyFin, evalRawPoly]
  | cons t ts ih =>
    rcases t with ⟨w, c⟩
    simp only [evalRawPolyFin, List.map_cons, List.sum_cons, map_add, map_smul]
    rw [evalRawPoly_cons]
    congr 1
    · congr 1
      exact embedFinNat_liftWordFin n K w (hp (w, c) List.mem_cons_self)
    · exact ih (fun s hs => hp s (List.mem_cons_of_mem (w, c) hs))

private lemma freeAlgebraCongr_evalWord {K B₁ B₂ : Type*} [CommSemiring K] (e : B₁ ≃ B₂)
    (w : List B₁) : freeAlgebraCongr (K := K) e (evalWord w) = evalWord (w.map e) := by
  induction w with
  | nil => simp [evalWord_nil]
  | cons a ws ih =>
    rw [evalWord_cons, map_mul, ih]
    simp [freeAlgebraCongr, List.map_cons, evalWord_cons]

private lemma polyDeg_freeAlgebraCongr_le {K B₁ B₂ : Type*} [CommSemiring K] (e : B₁ ≃ B₂)
    (f : FreeAlgebra K B₁) :
    polyDeg (freeAlgebraCongr (K := K) e f) ≤ polyDeg f := by
  conv_lhs => rw [← sum_coeff_evalWord f, map_sum]
  rw [polyDeg_le_iff]
  intro v hv
  rw [coeff_sum]
  apply Finset.sum_eq_zero
  intro w hw
  rw [map_smul, freeAlgebraCongr_evalWord, coeff_smul, coeff_evalWord]
  have hlen_w : (FreeMonoid.toList w).length ≤ polyDeg f :=
    Finset.le_sup (f := fun z : FreeMonoid B₁ => (FreeMonoid.toList z).length) hw
  have hne : (FreeMonoid.toList w).map e ≠ v := fun heq => by
    have hlen_eq : ((FreeMonoid.toList w).map e).length = (FreeMonoid.toList w).length := by simp
    rw [heq] at hlen_eq
    omega
  simp [hne]

private lemma freeAlgebraCongr_symm_eq {K B₁ B₂ : Type*} [CommSemiring K] (e : B₁ ≃ B₂)
    (q : FreeAlgebra K B₂) :
    (freeAlgebraCongr (K := K) e).symm q = freeAlgebraCongr (K := K) e.symm q := rfl

private lemma freeAlgebraCongr_apply_ι {K B₁ B₂ : Type*} [CommSemiring K] (e : B₁ ≃ B₂) (b : B₁) :
    (freeAlgebraCongr (K := K) e).toAlgHom (FreeAlgebra.ι K b) = FreeAlgebra.ι K (e b) := by
  simp [freeAlgebraCongr]

private lemma freeAlgebraCongr_toAlgHom_apply {K B₁ B₂ : Type*} [CommSemiring K] (e : B₁ ≃ B₂)
    (q : FreeAlgebra K B₁) :
    (freeAlgebraCongr (K := K) e).toAlgHom q = freeAlgebraCongr (K := K) e q := rfl

private lemma polyDeg_freeAlgebraCongr {K B₁ B₂ : Type*} [CommSemiring K] (e : B₁ ≃ B₂)
    (q : FreeAlgebra K B₁) :
    polyDeg (freeAlgebraCongr (K := K) e q) = polyDeg q := by
  have h1 : polyDeg (freeAlgebraCongr (K := K) e q) ≤ polyDeg q :=
    polyDeg_freeAlgebraCongr_le e q
  have h2 : polyDeg (freeAlgebraCongr (K := K) e.symm (freeAlgebraCongr (K := K) e q)) ≤
      polyDeg (freeAlgebraCongr (K := K) e q) :=
    polyDeg_freeAlgebraCongr_le e.symm (freeAlgebraCongr (K := K) e q)
  rw [← freeAlgebraCongr_symm_eq e, (freeAlgebraCongr (K := K) e).symm_apply_apply q] at h2
  exact le_antisymm h1 h2

private lemma polyDeg_freeAlgebraCongr_symm {K B₁ B₂ : Type*} [CommSemiring K] (e : B₁ ≃ B₂)
    (q : FreeAlgebra K B₂) :
    polyDeg ((freeAlgebraCongr (K := K) e).symm q) = polyDeg q := by
  rw [freeAlgebraCongr_symm_eq, polyDeg_freeAlgebraCongr]

theorem no_computable_relation_degree_bound_binary
    (K : Type) [Field K] [DecidableEq K] [Primcodable K] [EffectiveField K] :
    ∃ red : BinaryPCPInstance → SignedTwoLetterInput, Computable red ∧
      (∀ (P : BinaryPCPInstance) (K' : Type) [Field K'],
        IsFreeFinAlgSubalgebra
            (adjoinRawPolyList ((red P).1.map (RawPoly.mapCoeff (Int.cast : ℤ → K')))) ↔
          ¬ HasBinaryPCPSolution P) ∧
      ∀ B : ℕ → ℕ, Computable B →
        ¬ (∀ P : BinaryPCPInstance, HasBinaryPCPSolution P →
            let Y := (red P).1.map (RawPoly.mapCoeff (Int.cast : ℤ → K))
            ∃ r : FreeAlgebra K (Fin Y.length), r ≠ 0 ∧
              polyDeg r ≤ B (Encodable.encode (red P)) ∧
              FreeAlgebra.lift K (fun i : Fin Y.length => evalRawPoly Y[i]) r = 0) := by
  refine ⟨pcpToSignedTwoLetter, computable_pcpToSignedTwoLetter,
    fun P K' _ => pcpSignedTwoLetter_isFreeFin_iff K' P, fun B hB hbound => ?_⟩
  let convPoly : RawPoly (Fin 2) ℤ → RawPoly ℕ K :=
    fun p => p.map (fun (w, c) => (w.map Fin.val, (c : K)))
  have hconvPoly : Computable convPoly := by
    refine computable_list_map_pcp
      (fun r : RawPoly (Fin 2) ℤ × (List (Fin 2) × ℤ) =>
        (r.2.1.map Fin.val, (r.2.2 : K)))
      Computable.id ?_
    have hfinVal : Computable (Fin.val : Fin 2 → ℕ) :=
      Computable.encode.of_eq fun _ => rfl
    exact Computable.pair
      (computable_list_map_pcp (fun s : _ × Fin 2 => s.2.1)
        (Computable.fst.comp Computable.snd) (hfinVal.comp Computable.snd))
      ((EffectiveField.computable_intCast K).comp (Computable.snd.comp Computable.snd))
  let gensBin : BinaryPCPInstance → RawPolyList ℕ K :=
    fun P => (pcpToSignedTwoLetter P).1.map convPoly
  have hgensBin : Computable gensBin :=
    (computable_list_map_pcp (fun r : BinaryPCPInstance × RawPoly (Fin 2) ℤ => convPoly r.2)
      computable_pcpSignedTwoLetter_val
      (hconvPoly.comp Computable.snd)).of_eq fun _ => rfl
  let predBool : BinaryPCPInstance → Bool :=
    fun P => hasRelUpToDegBool K (gensBin P) (B (Encodable.encode (pcpToSignedTwoLetter P)))
  have hpredBool : Computable predBool :=
    (computable_hasRelUpToDegBool K).comp hgensBin
      (hB.comp (Computable.encode.comp computable_pcpToSignedTwoLetter))
  have hpred_iff : ∀ P : BinaryPCPInstance, predBool P = true ↔ HasBinaryPCPSolution P := by
    intro P
    let Y := (pcpToSignedTwoLetter P).1.map (RawPoly.mapCoeff (Int.cast : ℤ → K))
    have hlen : (gensBin P).length = Y.length := by simp [gensBin, Y]
    let eLen : Fin (gensBin P).length ≃ Fin Y.length := finCongr hlen
    have hcomp_lift :
        FreeAlgebra.lift K (fun i : Fin (gensBin P).length =>
          evalRawPoly ((gensBin P)[i.1]'i.isLt)) =
        (embedFinNat 2 K).comp
          ((FreeAlgebra.lift K (fun i : Fin Y.length => evalRawPoly Y[i])).comp
            (freeAlgebraCongr eLen).toAlgHom) := by
      apply FreeAlgebra.hom_ext
      funext i
      simp only [AlgHom.coe_comp, Function.comp_apply]
      rw [FreeAlgebra.lift_ι_apply]
      have hgi : (gensBin P)[i.1]'i.isLt =
          (Y[i.1]'(hlen ▸ i.isLt)).map (fun (w, c) => (w.map Fin.val, c)) := by
        simp [gensBin, Y, convPoly, RawPoly.mapCoeff]
      rw [hgi, ← embedFinNat_evalRawPoly_fin2]
      congr 1
      rw [freeAlgebraCongr_apply_ι eLen i, FreeAlgebra.lift_ι_apply]
      rfl
    dsimp only [predBool]
    rw [hasRelUpToDegBool_eq_true_iff K (gensBin P) (B (Encodable.encode (pcpToSignedTwoLetter P)))]
    constructor
    · rintro ⟨r, hr_ne, _, hr_lift⟩
      rw [hcomp_lift] at hr_lift
      have hr0 : FreeAlgebra.lift K (fun i : Fin Y.length => evalRawPoly Y[i])
          ((freeAlgebraCongr eLen) r) = 0 :=
        embedFinNat_injective 2 K (by simpa using hr_lift)
      have hnot_inj : ¬ Function.Injective
          (FreeAlgebra.lift K (fun i : Fin Y.length => evalRawPoly Y[i])) := by
        intro hinj
        apply hr_ne
        exact (freeAlgebraCongr eLen).injective (hinj (by simpa using hr0))
      rw [pcpSignedTwoLetter_evalHom_inj_iff K P, not_not] at hnot_inj
      exact hnot_inj
    · intro hpcp
      obtain ⟨r, hr_ne, hr_deg, hr_lift⟩ := hbound P hpcp
      refine ⟨(freeAlgebraCongr eLen).symm r, ?_, ?_, ?_⟩
      · intro h0
        exact hr_ne ((freeAlgebraCongr eLen).symm.injective (by simpa using h0))
      · rw [polyDeg_freeAlgebraCongr_symm eLen r]
        exact hr_deg
      · rw [hcomp_lift]
        have hr_lift' : FreeAlgebra.lift K (fun i : Fin Y.length => evalRawPoly Y[i]) r = 0 := hr_lift
        simp only [AlgHom.coe_comp, Function.comp_apply, freeAlgebraCongr_toAlgHom_apply,
          AlgEquiv.apply_symm_apply, hr_lift', map_zero]
  exact not_computablePred_hasBinaryPCPSolution
    (ComputablePred.computable_iff.mpr ⟨predBool, hpredBool, funext fun P => propext (hpred_iff P).symm⟩)

theorem no_computable_relation_degree_bound_of_quad_reduction
    (K : Type) [Field K] [DecidableEq K] [Primcodable K] [EffectiveField K]
    (red : BinaryPCPInstance → QuadBinomInput) (hred : Computable red)
    (hind : ∀ P, Function.Injective
      (FreeAlgebra.lift K (fun i : Fin (red P).1.2.length =>
        evalRawPolyFin (red P).1.1 ((red P).1.2[i].mapCoeff (Int.cast : ℤ → K)))) ↔
          ¬ HasBinaryPCPSolution P) :
  ∀ B : ℕ → ℕ, Computable B →
    ¬ (∀ P : BinaryPCPInstance, HasBinaryPCPSolution P →
        let x := red P
        ∃ r : FreeAlgebra K (Fin x.1.2.length), r ≠ 0 ∧
          polyDeg r ≤ B (Encodable.encode x) ∧
          FreeAlgebra.lift K (fun i : Fin x.1.2.length =>
            evalRawPolyFin x.1.1 (x.1.2[i].mapCoeff (Int.cast : ℤ → K))) r = 0) := by
  intro B hB hbound
  let convPoly : RawPoly ℕ ℤ → RawPoly ℕ K := RawPoly.mapCoeff (Int.cast : ℤ → K)
  have hconvPoly : Computable convPoly :=
    computable_list_map_pcp
      (fun r : RawPoly ℕ ℤ × (List ℕ × ℤ) => (r.2.1, (r.2.2 : K)))
      Computable.id
      (Computable.pair (Computable.fst.comp Computable.snd)
        ((EffectiveField.computable_intCast K).comp (Computable.snd.comp Computable.snd)))
  let gensQuad : BinaryPCPInstance → RawPolyList ℕ K :=
    fun P => (red P).1.2.map convPoly
  have hval : Computable (fun P => (red P).1) := by
    have h : Computable (fun P => (Encodable.decode₂ (α := ℕ × RawPolyList ℕ ℤ)
        (Encodable.encode (red P))).getD (0, [])) :=
      Computable.option_getD (Primrec.decode₂.to_comp.comp (Computable.encode.comp hred))
        (Computable.const _)
    refine h.of_eq fun P => ?_
    change (Encodable.decode₂ (α := ℕ × RawPolyList ℕ ℤ) (Encodable.encode (red P).1)).getD
      (0, []) = (red P).1
    simp [Encodable.decode₂_encode]
  have hgensQuad : Computable gensQuad :=
    (computable_list_map_pcp (fun r : BinaryPCPInstance × RawPoly ℕ ℤ => convPoly r.2)
      (Computable.snd.comp hval)
      (hconvPoly.comp Computable.snd)).of_eq fun _ => rfl
  let predBool : BinaryPCPInstance → Bool :=
    fun P => hasRelUpToDegBool K (gensQuad P) (B (Encodable.encode (red P)))
  have hpredBool : Computable predBool :=
    (computable_hasRelUpToDegBool K).comp hgensQuad
      (hB.comp (Computable.encode.comp hred))
  have hpred_iff : ∀ P : BinaryPCPInstance, predBool P = true ↔ HasBinaryPCPSolution P := by
    intro P
    have hlen : (gensQuad P).length = (red P).1.2.length := by simp [gensQuad]
    let eLen : Fin (gensQuad P).length ≃ Fin (red P).1.2.length := finCongr hlen
    have hcomp_lift :
        FreeAlgebra.lift K (fun i : Fin (gensQuad P).length =>
          evalRawPoly ((gensQuad P)[i.1]'i.isLt)) =
        (embedFinNat (red P).1.1 K).comp
          ((FreeAlgebra.lift K (fun i : Fin (red P).1.2.length =>
              evalRawPolyFin (red P).1.1
                ((red P).1.2[i].mapCoeff (Int.cast : ℤ → K)))).comp
            (freeAlgebraCongr eLen).toAlgHom) := by
      apply FreeAlgebra.hom_ext
      funext i
      simp only [AlgHom.coe_comp, Function.comp_apply]
      rw [FreeAlgebra.lift_ι_apply]
      have hgi : (gensQuad P)[i.1]'i.isLt =
          ((red P).1.2[i.1]'(hlen ▸ i.isLt)).mapCoeff (Int.cast : ℤ → K) := by
        simp [gensQuad, convPoly]
      have hlt : ∀ t ∈ ((red P).1.2[i.1]'(hlen ▸ i.isLt)).mapCoeff (Int.cast : ℤ → K),
          ∀ a ∈ t.1, a < (red P).1.1 := by
        intro t ht a ha
        rw [RawPoly.mapCoeff, List.mem_map] at ht
        rcases ht with ⟨s, hs, rfl⟩
        have hvalid := (red P).2
          ((red P).1.2[i.1]'(hlen ▸ i.isLt)) (List.getElem_mem _)
        rcases hvalid with ⟨u, hu, hu_eq⟩ | ⟨x₁, y₁, x₂, y₂, hx₁, hy₁, hx₂, hy₂, h_eq⟩
        · rw [hu_eq] at hs; simp only [List.mem_singleton] at hs; subst hs
          simp only [List.mem_singleton] at ha; subst ha; exact hu
        · rw [h_eq] at hs
          rcases List.mem_cons.mp hs with rfl | hs'
          · rcases List.mem_cons.mp ha with rfl | ha'
            · exact hx₁
            · simp only [List.mem_singleton] at ha'; subst ha'; exact hy₁
          · simp only [List.mem_singleton] at hs'; subst hs'
            rcases List.mem_cons.mp ha with rfl | ha'
            · exact hx₂
            · simp only [List.mem_singleton] at ha'; subst ha'; exact hy₂
      rw [hgi, ← embedFinNat_evalRawPolyFin (red P).1.1 _ hlt]
      congr 1
      rw [freeAlgebraCongr_apply_ι eLen i, FreeAlgebra.lift_ι_apply]
      rfl
    dsimp only [predBool]
    rw [hasRelUpToDegBool_eq_true_iff K (gensQuad P) (B (Encodable.encode (red P)))]
    constructor
    · rintro ⟨r, hr_ne, _, hr_lift⟩
      rw [hcomp_lift] at hr_lift
      have hr0 : FreeAlgebra.lift K (fun i : Fin (red P).1.2.length =>
          evalRawPolyFin (red P).1.1
            ((red P).1.2[i].mapCoeff (Int.cast : ℤ → K)))
          ((freeAlgebraCongr eLen) r) = 0 :=
        embedFinNat_injective (red P).1.1 K (by simpa using hr_lift)
      have hnot_inj : ¬ Function.Injective
          (FreeAlgebra.lift K (fun i : Fin (red P).1.2.length =>
            evalRawPolyFin (red P).1.1
              ((red P).1.2[i].mapCoeff (Int.cast : ℤ → K)))) := by
        intro hinj
        apply hr_ne
        exact (freeAlgebraCongr eLen).injective (hinj (by simpa using hr0))
      rw [hind P, not_not] at hnot_inj
      exact hnot_inj
    · intro hpcp
      obtain ⟨r, hr_ne, hr_deg, hr_lift⟩ := hbound P hpcp
      refine ⟨(freeAlgebraCongr eLen).symm r, ?_, ?_, ?_⟩
      · intro h0
        exact hr_ne ((freeAlgebraCongr eLen).symm.injective (by simpa using h0))
      · rw [polyDeg_freeAlgebraCongr_symm eLen r]
        exact hr_deg
      · rw [hcomp_lift]
        simp only [AlgHom.coe_comp, Function.comp_apply, freeAlgebraCongr_toAlgHom_apply,
          AlgEquiv.apply_symm_apply, hr_lift, map_zero]
  exact not_computablePred_hasBinaryPCPSolution
    (ComputablePred.computable_iff.mpr ⟨predBool, hpredBool, funext fun P => propext (hpred_iff P).symm⟩)

theorem no_computable_relation_degree_bound_quad
    (K : Type) [Field K] [DecidableEq K] [Primcodable K] [EffectiveField K] :
    ∃ red : BinaryPCPInstance → QuadBinomInput, Computable red ∧
      (∀ (P : BinaryPCPInstance) (K' : Type) [Field K'],
        IsFreeFinAlgSubalgebra (adjoinQuadBinom K' (red P)) ↔ ¬ HasBinaryPCPSolution P) ∧
      ∀ B : ℕ → ℕ, Computable B →
        ¬ (∀ P : BinaryPCPInstance, HasBinaryPCPSolution P →
            let x := red P
            ∃ r : FreeAlgebra K (Fin x.1.2.length), r ≠ 0 ∧
              polyDeg r ≤ B (Encodable.encode x) ∧
              FreeAlgebra.lift K (fun i : Fin x.1.2.length =>
                evalRawPolyFin x.1.1 (x.1.2[i].mapCoeff (Int.cast : ℤ → K))) r = 0) :=
  ⟨pcpToQuadBinom, computable_pcpToQuadBinom, fun P K' _ => pcpQuadBinom_isFreeFin_iff K' P,
    no_computable_relation_degree_bound_of_quad_reduction K pcpToQuadBinom
      computable_pcpToQuadBinom (pcpQuadBinom_evalHom_inj_iff K)⟩

end DegreeBoundedRelationChecker

end DecidingAbstractFreenessFull
