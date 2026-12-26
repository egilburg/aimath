module

public import DecidingAbstractFreeness.RewriteCriterion
public import DecidingAbstractFreeness.BinaryPCP
public import Mathlib.Tactic

@[expose] public section

set_option autoImplicit false

namespace DecidingAbstractFreeness

open scoped Classical Matrix
open Encodable Denumerable

/-! ### 1. Deterministic Finite-Tape Machine Model -/

section FiniteTapeMachineModel

structure FiniteTapeMachine (Alph Q : Type) [Fintype Alph] [Fintype Q] [DecidableEq Alph] [DecidableEq Q]
    (K : Type*) [Field K] (r : ℕ) where
  step : Q → Alph → Option (Q × Alph × TMDir)
  weight : Q → Alph → Matrix (Fin r) (Fin r) K
  weight_inv : ∀ q a, IsUnit (weight q a).det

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


end FiniteTapeMachineModel

/-! ### 2. Twelve-State Post Correspondence Verifier Machine -/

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
              rw [← hst_t] at hst_next; simp at hst_next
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
              rw [← hst0] at hst_next0; simp at hst_next0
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

end PCPVerifierMachine

/-! ### 3. Common-Length Binary Encoding of Letters and Quadratic Binomials -/

section BinaryBlockEncoding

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

private lemma computable_nat_lt_pcp {α : Type*} [Primcodable α]
    {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable (fun a => decide (f a < g a)) :=
  Primrec.nat_lt.decide.to_comp.comp hf hg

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


end BinaryBlockEncoding

end DecidingAbstractFreeness
