module

public import Mathlib.Computability.TuringMachine.Computable
public import Mathlib.Data.Finset.Basic

/-!
# Structured Multi-Stack TM2 Compiler, Framing, and Lifting

This module provides the shared compiler and verification infrastructure for polynomial-time
decidability (`IsPolyTimeDecidable`):
- `IsPolyTimeDecidable`: non-vacuous polynomial-time decidability predicate via Mathlib's
  `Turing.TM2ComputableInPolyTime` with finite alphabets on all stacks (`∀ k, Fintype (M.tm.Γ k)`).
- `StructuredTM2Compiler`: structured imperative multi-stack programs (`Act`, `Prog`) compiling
  to `Turing.TM2.Stmt`, with compositional Hoare/runtime rules (`Spec.act`, `Spec.weaken`,
  `Spec.seq`, `Spec.ite`, `Spec.iteBounds`, `Spec.while`, `computableWhile`).
- `StkEqOutside`: stack-framing predicate and lemmas (`refl`, `mono`, `trans`, `apply`,
  `update_of_mem`, `trans_update_of_mem`, `act_push`, `act_pop`, `act_peek`, `act_load`).
- Zero-cast program and specification lifting (`Act.lift`, `Prog.lift`, `Spec.lift`) across
  stack embeddings `toK : K₁ → K₂` and register lenses `(getσ, setσ)`.
-/

set_option autoImplicit false


@[expose] public section

namespace BoundedCodeFactors

open Turing

section ComplexityDef

/-- A language `L ⊆ A*` over a finite alphabet `A` is polynomial-time decidable if there is a
deterministic multi-stack Turing machine (`Turing.TM2ComputableInPolyTime`) with finite alphabet
on every stack (`∀ k, Fintype (M.tm.Γ k)`), identity input encoding `id : List A → List A`, and
boolean output encoding `fun b => [b]`, deciding membership `w ∈ L` within `P.eval w.length` steps
for a fixed polynomial `P : Polynomial ℕ`. -/
def IsPolyTimeDecidable {A : Type} [Fintype A] (L : Set (List A)) : Prop :=
  ∃ (dec : List A → Bool)
    (M : Turing.TM2ComputableInPolyTime (id : List A → List A) (fun b : Bool => [b]) dec)
    (_ : ∀ k, Fintype (M.tm.Γ k)),
    ∀ w : List A, dec w = true ↔ w ∈ L

end ComplexityDef

section StructuredTM2Compiler

/-- Straight-line and finite-branching atomic action executed within one `TM2.step`. -/
inductive Act (K : Type) (Γ : K → Type) (σ : Type) : Type
  | nop
  | push (k : K) (f : σ → Γ k)
  | peek (k : K) (f : σ → Option (Γ k) → σ)
  | pop (k : K) (f : σ → Option (Γ k) → σ)
  | load (f : σ → σ)
  | seq (a b : Act K Γ σ)
  | ite (c : σ → Bool) (a b : Act K Γ σ)

/-- State component of a `TM2.Cfg` (registers plus all stack contents). -/
structure TMState (K : Type) (Γ : K → Type) (σ : Type) where
  var : σ
  stk : ∀ k, List (Γ k)

/-- Functional semantics of an atomic action `Act`. -/
def Act.eval {K : Type} [DecidableEq K] {Γ : K → Type} {σ : Type} :
    Act K Γ σ → TMState K Γ σ → TMState K Γ σ
  | .nop, s => s
  | .push k f, s => ⟨s.var, Function.update s.stk k (f s.var :: s.stk k)⟩
  | .peek k f, s => ⟨f s.var (s.stk k).head?, s.stk⟩
  | .pop k f, s => ⟨f s.var (s.stk k).head?, Function.update s.stk k (s.stk k).tail⟩
  | .load f, s => ⟨f s.var, s.stk⟩
  | .seq a b, s => b.eval (a.eval s)
  | .ite c a b, s => if c s.var then a.eval s else b.eval s

/-- Compile an atomic action into a `TM2.Stmt` followed by continuation `cont`. -/
def Act.toStmt {K : Type} {Γ : K → Type} {Λ σ : Type} :
    Act K Γ σ → Turing.TM2.Stmt Γ Λ σ → Turing.TM2.Stmt Γ Λ σ
  | .nop, cont => cont
  | .push k f, cont => .push k f cont
  | .peek k f, cont => .peek k f cont
  | .pop k f, cont => .pop k f cont
  | .load f, cont => .load f cont
  | .seq a b, cont => a.toStmt (b.toStmt cont)
  | .ite c a b, cont => .branch c (a.toStmt cont) (b.toStmt cont)

theorem Act.stepAux_toStmt {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (a : Act K Γ σ) (cont : Turing.TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) :
    Turing.TM2.stepAux (a.toStmt cont) v S =
      Turing.TM2.stepAux cont (a.eval ⟨v, S⟩).var (a.eval ⟨v, S⟩).stk := by
  induction a generalizing cont v S with
  | nop => rfl
  | push _ _ => rfl
  | peek _ _ => rfl
  | pop _ _ => rfl
  | load _ => rfl
  | seq a b iha ihb =>
    simp only [Act.toStmt, Act.eval]
    rw [iha, ihb]
  | ite c a b iha ihb =>
    simp only [Act.toStmt, Act.eval, Turing.TM2.stepAux]
    cases hc : c v
    · simp [ihb]
    · simp [iha]

/-- Structured imperative multi-stack programs compiling directly to finite `TM2`. -/
inductive Prog (K : Type) (Γ : K → Type) (σ : Type) : Type
  | act (a : Act K Γ σ)
  | seq (p q : Prog K Γ σ)
  | ite (c : σ → Bool) (p q : Prog K Γ σ)
  | while (c : σ → Bool) (body : Prog K Γ σ)

/-- Finite label space generated structurally from a `Prog`. -/
def Prog.Label {K : Type} {Γ : K → Type} {σ : Type} : Prog K Γ σ → Type
  | .act _ => Unit
  | .seq p q => p.Label ⊕ q.Label
  | .ite _ p q => Option (p.Label ⊕ q.Label)
  | .while _ body => Option body.Label

instance Prog.Label.fintype {K : Type} {Γ : K → Type} {σ : Type} :
    ∀ p : Prog K Γ σ, Fintype p.Label
  | .act _ => inferInstanceAs (Fintype Unit)
  | .seq p q =>
    letI := Prog.Label.fintype p
    letI := Prog.Label.fintype q
    inferInstanceAs (Fintype (p.Label ⊕ q.Label))
  | .ite _ p q =>
    letI := Prog.Label.fintype p
    letI := Prog.Label.fintype q
    inferInstanceAs (Fintype (Option (p.Label ⊕ q.Label)))
  | .while _ body =>
    letI := Prog.Label.fintype body
    inferInstanceAs (Fintype (Option body.Label))

instance Prog.Label.decidableEq {K : Type} {Γ : K → Type} {σ : Type} :
    ∀ p : Prog K Γ σ, DecidableEq p.Label
  | .act _ => inferInstanceAs (DecidableEq Unit)
  | .seq p q =>
    letI := Prog.Label.decidableEq p
    letI := Prog.Label.decidableEq q
    inferInstanceAs (DecidableEq (p.Label ⊕ q.Label))
  | .ite _ p q =>
    letI := Prog.Label.decidableEq p
    letI := Prog.Label.decidableEq q
    inferInstanceAs (DecidableEq (Option (p.Label ⊕ q.Label)))
  | .while _ body =>
    letI := Prog.Label.decidableEq body
    inferInstanceAs (DecidableEq (Option body.Label))

/-- Entry label of a `Prog`. -/
def Prog.start {K : Type} {Γ : K → Type} {σ : Type} : (p : Prog K Γ σ) → p.Label
  | .act _ => ()
  | .seq p _ => Sum.inl p.start
  | .ite _ _ _ => none
  | .while _ _ => none

/-- Compile a `Prog` into `TM2.Stmt`s under embedding `emb : p.Label → Λ` and exit label `next`. -/
def Prog.compile {K : Type} {Γ : K → Type} {σ Λ : Type} :
    (p : Prog K Γ σ) → (p.Label → Λ) → Λ → p.Label → Turing.TM2.Stmt Γ Λ σ
  | .act a, _, next, () => a.toStmt (.goto fun _ => next)
  | .seq p q, emb, _next, Sum.inl l => p.compile (emb ∘ Sum.inl) (emb (Sum.inr q.start)) l
  | .seq _p q, emb, next, Sum.inr l => q.compile (emb ∘ Sum.inr) next l
  | .ite c p q, emb, _, none =>
      .branch c
        (.goto fun _ => emb (some (Sum.inl p.start)))
        (.goto fun _ => emb (some (Sum.inr q.start)))
  | .ite _ p _q, emb, next, some (Sum.inl l) => p.compile (emb ∘ some ∘ Sum.inl) next l
  | .ite _ _p q, emb, next, some (Sum.inr l) => q.compile (emb ∘ some ∘ Sum.inr) next l
  | .while c body, emb, next, none =>
      .branch c
        (.goto fun _ => emb (some body.start))
        (.goto fun _ => next)
  | .while _ body, emb, _, some l => body.compile (emb ∘ some) (emb none) l

/-- Predicate that a `TM2` transition table `m` realizes `p` at embedding `emb` with exit `next`. -/
def Compiles {K : Type} {Γ : K → Type} {σ Λ : Type}
    (m : Λ → Turing.TM2.Stmt Γ Λ σ) (p : Prog K Γ σ) (emb : p.Label → Λ) (next : Λ) : Prop :=
  ∀ l : p.Label, m (emb l) = p.compile emb next l

/-- Outcome of executing a compiled `Prog` starting at `start` and ending at `next`. -/
structure SpecOut {K : Type} [DecidableEq K] {Γ : K → Type} {σ : Type}
    {Λ : Type} (m : Λ → Turing.TM2.Stmt Γ Λ σ) (start next : Λ)
    (s : TMState K Γ σ) (post : TMState K Γ σ → TMState K Γ σ → Prop) (bound : ℕ) : Type where
  final : TMState K Γ σ
  ok : post s final
  eval : StateTransition.EvalsToInTime (Turing.TM2.step m)
    ⟨some start, s.var, s.stk⟩ (some ⟨some next, final.var, final.stk⟩) bound

/-- Constructive Hoare/runtime specification for a structured program `p`. -/
structure Spec {K : Type} [DecidableEq K] {Γ : K → Type} {σ : Type}
    (p : Prog K Γ σ) (pre : TMState K Γ σ → Prop)
    (post : TMState K Γ σ → TMState K Γ σ → Prop) (bound : TMState K Γ σ → ℕ) : Type 1 where
  run : ∀ {Λ : Type} (m : Λ → Turing.TM2.Stmt Γ Λ σ) (emb : p.Label → Λ) (next : Λ),
    Compiles m p emb next →
    ∀ s : TMState K Γ σ, pre s → SpecOut m (emb p.start) next s post (bound s)

/-- Single-step `EvalsToInTime` witness. -/
def evalsToInTime_step {α : Type*} {f : α → Option α} {a b : α} (h : f a = some b) :
    StateTransition.EvalsToInTime f a (some b) 1 :=
  ⟨⟨1, by change Option.bind (some a) f = some b; exact h⟩, le_rfl⟩

/-- Monotonicity of the step bound in `EvalsToInTime`. -/
def evalsToInTime_mono {α : Type*} {f : α → Option α} {a : α} {b : Option α}
    {m₁ m₂ : ℕ} (hle : m₁ ≤ m₂) (h : StateTransition.EvalsToInTime f a b m₁) :
    StateTransition.EvalsToInTime f a b m₂ :=
  ⟨h.toEvalsTo, le_trans h.steps_le_m hle⟩

def Spec.act {K : Type} [DecidableEq K] {Γ : K → Type} {σ : Type}
    (a : Act K Γ σ) :
    Spec (.act a) (fun _ => True) (fun s s' => s' = a.eval s) (fun _ => 1) :=
  ⟨fun m emb next hcomp s _ =>
    ⟨a.eval s, rfl, evalsToInTime_step (by
      simp only [Turing.TM2.step, Prog.start, hcomp (), Prog.compile, Act.stepAux_toStmt,
        Turing.TM2.stepAux])⟩⟩

def Spec.weaken {K : Type} [DecidableEq K] {Γ : K → Type} {σ : Type}
    {p : Prog K Γ σ} {pre₁ pre₂ : TMState K Γ σ → Prop}
    {post₁ post₂ : TMState K Γ σ → TMState K Γ σ → Prop} {b₁ b₂ : TMState K Γ σ → ℕ}
    (hp : Spec p pre₁ post₁ b₁)
    (hpre : ∀ s, pre₂ s → pre₁ s)
    (hpost : ∀ s s', pre₂ s → post₁ s s' → post₂ s s')
    (hb : ∀ s, pre₂ s → b₁ s ≤ b₂ s) :
    Spec p pre₂ post₂ b₂ :=
  ⟨fun m emb next hcomp s hs =>
    let r := hp.run m emb next hcomp s (hpre s hs)
    ⟨r.final, hpost s r.final hs r.ok, evalsToInTime_mono (hb s hs) r.eval⟩⟩

def Spec.seq {K : Type} [DecidableEq K] {Γ : K → Type} {σ : Type}
    {p q : Prog K Γ σ} {pre₁ pre₂ : TMState K Γ σ → Prop}
    {post₁ post₂ : TMState K Γ σ → TMState K Γ σ → Prop}
    {b₁ b₂ totalTime : TMState K Γ σ → ℕ}
    (hp : Spec p pre₁ post₁ b₁)
    (hq : Spec q pre₂ post₂ b₂)
    (hmid : ∀ s s', pre₁ s → post₁ s s' → pre₂ s')
    (hb : ∀ s s', pre₁ s → post₁ s s' → b₁ s + b₂ s' ≤ totalTime s) :
    Spec (.seq p q) pre₁ (fun s s'' => ∃ s', post₁ s s' ∧ post₂ s' s'') totalTime :=
  ⟨fun m emb next hcomp s hs =>
    let hcomp₁ : Compiles m p (emb ∘ Sum.inl) (emb (Sum.inr q.start)) := fun l => hcomp (Sum.inl l)
    let hcomp₂ : Compiles m q (emb ∘ Sum.inr) next := fun l => hcomp (Sum.inr l)
    let r₁ := hp.run m (emb ∘ Sum.inl) (emb (Sum.inr q.start)) hcomp₁ s hs
    let r₂ := hq.run m (emb ∘ Sum.inr) next hcomp₂ r₁.final (hmid s r₁.final hs r₁.ok)
    let ht := StateTransition.EvalsToInTime.trans (Turing.TM2.step m) (b₁ s) (b₂ r₁.final)
      ⟨some (emb (Sum.inl p.start)), s.var, s.stk⟩
      ⟨some (emb (Sum.inr q.start)), r₁.final.var, r₁.final.stk⟩
      (some ⟨some next, r₂.final.var, r₂.final.stk⟩) r₁.eval r₂.eval
    let hle := hb s r₁.final hs r₁.ok
    ⟨r₂.final, ⟨r₁.final, r₁.ok, r₂.ok⟩, evalsToInTime_mono (m₂ := totalTime s) (by omega) ht⟩⟩

def Spec.ite {K : Type} [DecidableEq K] {Γ : K → Type} {σ : Type}
    {c : σ → Bool} {p q : Prog K Γ σ} {pre : TMState K Γ σ → Prop}
    {post₁ post₂ : TMState K Γ σ → TMState K Γ σ → Prop} {b₁ b₂ : TMState K Γ σ → ℕ}
    (hp : Spec p (fun s => pre s ∧ c s.var = true) post₁ b₁)
    (hq : Spec q (fun s => pre s ∧ c s.var = false) post₂ b₂) :
    Spec (.ite c p q) pre
      (fun s s' => if c s.var then post₁ s s' else post₂ s s')
      (fun s => 1 + if c s.var then b₁ s else b₂ s) := by
  refine ⟨fun {Λ} m emb next hcomp s hs => ?_⟩
  have hcomp₁ : Compiles m p (emb ∘ some ∘ Sum.inl) next :=
    fun l => hcomp (some (Sum.inl l))
  have hcomp₂ : Compiles m q (emb ∘ some ∘ Sum.inr) next :=
    fun l => hcomp (some (Sum.inr l))
  cases hc : c s.var
  · have hstep : Turing.TM2.step m ⟨some (emb none), s.var, s.stk⟩ =
        some ⟨some (emb (some (Sum.inr q.start))), s.var, s.stk⟩ := by
      simp [Turing.TM2.step, hcomp none, Prog.compile, Turing.TM2.stepAux, hc]
    have h1 := evalsToInTime_step hstep
    let r := hq.run m (emb ∘ some ∘ Sum.inr) next hcomp₂ s ⟨hs, hc⟩
    have ht := StateTransition.EvalsToInTime.trans (Turing.TM2.step m) 1 (b₂ s)
      ⟨some (emb none), s.var, s.stk⟩
      ⟨some (emb (some (Sum.inr q.start))), s.var, s.stk⟩
      (some ⟨some next, r.final.var, r.final.stk⟩) h1 r.eval
    refine ⟨r.final, by simpa [hc] using r.ok, ?_⟩
    simpa [Prog.start, hc, Nat.add_comm] using ht
  · have hstep : Turing.TM2.step m ⟨some (emb none), s.var, s.stk⟩ =
        some ⟨some (emb (some (Sum.inl p.start))), s.var, s.stk⟩ := by
      simp [Turing.TM2.step, hcomp none, Prog.compile, Turing.TM2.stepAux, hc]
    have h1 := evalsToInTime_step hstep
    let r := hp.run m (emb ∘ some ∘ Sum.inl) next hcomp₁ s ⟨hs, hc⟩
    have ht := StateTransition.EvalsToInTime.trans (Turing.TM2.step m) 1 (b₁ s)
      ⟨some (emb none), s.var, s.stk⟩
      ⟨some (emb (some (Sum.inl p.start))), s.var, s.stk⟩
      (some ⟨some next, r.final.var, r.final.stk⟩) h1 r.eval
    refine ⟨r.final, by simpa [hc] using r.ok, ?_⟩
    simpa [Prog.start, hc, Nat.add_comm] using ht

def Spec.iteBounds {K : Type} [DecidableEq K] {Γ : K → Type} {σ : Type}
    {c : σ → Bool} {p q : Prog K Γ σ} {pre : TMState K Γ σ → Prop}
    {post₁ post₂ : TMState K Γ σ → TMState K Γ σ → Prop} {b₁ b₂ : TMState K Γ σ → ℕ}
    (hp : Spec p (fun s => pre s ∧ c s.var = true) post₁ b₁)
    (hq : Spec q (fun s => pre s ∧ c s.var = false) post₂ b₂)
    (post : TMState K Γ σ → TMState K Γ σ → Prop)
    (b : TMState K Γ σ → ℕ)
    (hpost1 : ∀ s s', pre s → c s.var = true → post₁ s s' → post s s')
    (hpost2 : ∀ s s', pre s → c s.var = false → post₂ s s' → post s s')
    (hb1 : ∀ s, pre s → c s.var = true → 1 + b₁ s ≤ b s)
    (hb2 : ∀ s, pre s → c s.var = false → 1 + b₂ s ≤ b s) :
    Spec (.ite c p q) pre post b :=
  Spec.weaken (Spec.ite hp hq)
    (fun _ hs => hs)
    (fun s s' hs h => by
      cases hc : c s.var
      · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
        exact hpost2 s s' hs hc h
      · simp only [hc, ↓reduceIte] at h
        exact hpost1 s s' hs hc h)
    (fun s hs => by
      cases hc : c s.var
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact hb2 s hs hc
      · simp only [↓reduceIte]
        exact hb1 s hs hc)

noncomputable def Spec.while {K : Type} [DecidableEq K] {Γ : K → Type} {σ : Type}
    {c : σ → Bool} {body : Prog K Γ σ}
    (inv : TMState K Γ σ → Prop) (μ : TMState K Γ σ → ℕ)
    (stepRel post : TMState K Γ σ → TMState K Γ σ → Prop)
    (bodyTime totalTime : TMState K Γ σ → ℕ)
    (hbody : Spec body (fun s => inv s ∧ c s.var = true) stepRel bodyTime)
    (hstep : ∀ s s', inv s → c s.var = true → stepRel s s' →
      inv s' ∧ μ s' < μ s ∧ (∀ s'', post s' s'' → post s s'') ∧
        1 + bodyTime s + totalTime s' ≤ totalTime s)
    (hexit : ∀ s, inv s → c s.var = false → post s s ∧ 1 ≤ totalTime s) :
    Spec (.while c body) inv post totalTime := by
  refine ⟨fun {Λ} m emb next hcomp => ?_⟩
  have hcompB : Compiles m body (emb ∘ some) (emb none) := fun l => hcomp (some l)
  let Motive : ℕ → Type := fun n =>
    ∀ (s : TMState K Γ σ), inv s → μ s = n →
      SpecOut m (emb none) next s post (totalTime s)
  have hmain : ∀ n, Motive n := by
    intro n
    refine Nat.strongRecOn n (fun n ih s hs hμ => ?_)
    cases hc : c s.var
    · obtain ⟨hpost, hle⟩ := hexit s hs hc
      refine ⟨s, hpost, evalsToInTime_mono (m₂ := totalTime s) hle (evalsToInTime_step ?_)⟩
      simp [Turing.TM2.step, hcomp none, Prog.compile, Turing.TM2.stepAux, hc]
    · let r₁ := hbody.run m (emb ∘ some) (emb none) hcompB s ⟨hs, hc⟩
      obtain ⟨hinv', hlt, htrans, hbound⟩ := hstep s r₁.final hs hc r₁.ok
      let r₂ := ih (μ r₁.final) (hμ ▸ hlt) r₁.final hinv' rfl
      have hbr : Turing.TM2.step m ⟨some (emb none), s.var, s.stk⟩ =
          some ⟨some (emb (some body.start)), s.var, s.stk⟩ := by
        simp [Turing.TM2.step, hcomp none, Prog.compile, Turing.TM2.stepAux, hc]
      have h1 := evalsToInTime_step hbr
      have h12 := StateTransition.EvalsToInTime.trans (Turing.TM2.step m) 1 (bodyTime s)
        ⟨some (emb none), s.var, s.stk⟩
        ⟨some (emb (some body.start)), s.var, s.stk⟩
        (some ⟨some (emb none), r₁.final.var, r₁.final.stk⟩) h1 r₁.eval
      have h123 := StateTransition.EvalsToInTime.trans (Turing.TM2.step m)
        (bodyTime s + 1) (totalTime r₁.final)
        ⟨some (emb none), s.var, s.stk⟩
        ⟨some (emb none), r₁.final.var, r₁.final.stk⟩
        (some ⟨some next, r₂.final.var, r₂.final.stk⟩) h12 r₂.eval
      exact ⟨r₂.final, htrans r₂.final r₂.ok,
        evalsToInTime_mono (m₂ := totalTime s) (by omega) h123⟩
  intro s hs
  exact hmain (μ s) s hs rfl

/-- Computable (structural recursion) variant of `Spec.while`. -/
def computableWhile {K : Type} [DecidableEq K] {Γ : K → Type} {σ : Type}
    {c : σ → Bool} {body : Prog K Γ σ}
    (inv : TMState K Γ σ → Prop) (μ : TMState K Γ σ → ℕ)
    (stepRel post : TMState K Γ σ → TMState K Γ σ → Prop)
    (bodyTime totalTime : TMState K Γ σ → ℕ)
    (hbody : Spec body (fun s => inv s ∧ c s.var = true) stepRel bodyTime)
    (hstep : ∀ s s', inv s → c s.var = true → stepRel s s' →
      inv s' ∧ μ s' < μ s ∧ (∀ s'', post s' s'' → post s s'') ∧
        1 + bodyTime s + totalTime s' ≤ totalTime s)
    (hexit : ∀ s, inv s → c s.var = false → post s s ∧ 1 ≤ totalTime s) :
    Spec (.while c body) inv post totalTime :=
  ⟨fun {Λ} m emb next hcomp =>
    let hcompB : Compiles m body (emb ∘ some) (emb none) := fun l => hcomp (some l)
    let rec go : ∀ n : ℕ, ∀ s : TMState K Γ σ, inv s → μ s ≤ n →
        SpecOut m (emb none) next s post (totalTime s)
      | 0, s, hs, hμ =>
        match hc : c s.var with
        | false =>
          let ⟨hpost, hle⟩ := hexit s hs hc
          ⟨s, hpost, evalsToInTime_mono (m₂ := totalTime s) hle (evalsToInTime_step (by
            simp [Turing.TM2.step, hcomp none, Prog.compile, Turing.TM2.stepAux, hc]))⟩
        | true =>
          let r₁ := hbody.run m (emb ∘ some) (emb none) hcompB s ⟨hs, hc⟩
          let ⟨_, hlt, _, _⟩ := hstep s r₁.final hs hc r₁.ok
          False.elim (by omega)
      | n + 1, s, hs, hμ =>
        match hc : c s.var with
        | false =>
          let ⟨hpost, hle⟩ := hexit s hs hc
          ⟨s, hpost, evalsToInTime_mono (m₂ := totalTime s) hle (evalsToInTime_step (by
            simp [Turing.TM2.step, hcomp none, Prog.compile, Turing.TM2.stepAux, hc]))⟩
        | true =>
          let r₁ := hbody.run m (emb ∘ some) (emb none) hcompB s ⟨hs, hc⟩
          let ⟨hinv', hlt, htrans, hbound⟩ := hstep s r₁.final hs hc r₁.ok
          let r₂ := go n r₁.final hinv' (by omega)
          let hbr : Turing.TM2.step m ⟨some (emb none), s.var, s.stk⟩ =
              some ⟨some (emb (some body.start)), s.var, s.stk⟩ := by
            simp [Turing.TM2.step, hcomp none, Prog.compile, Turing.TM2.stepAux, hc]
          let h1 := evalsToInTime_step hbr
          let h12 := StateTransition.EvalsToInTime.trans (Turing.TM2.step m) 1 (bodyTime s)
            ⟨some (emb none), s.var, s.stk⟩
            ⟨some (emb (some body.start)), s.var, s.stk⟩
            (some ⟨some (emb none), r₁.final.var, r₁.final.stk⟩) h1 r₁.eval
          let h123 := StateTransition.EvalsToInTime.trans (Turing.TM2.step m)
            (bodyTime s + 1) (totalTime r₁.final)
            ⟨some (emb none), s.var, s.stk⟩
            ⟨some (emb none), r₁.final.var, r₁.final.stk⟩
            (some ⟨some next, r₂.final.var, r₂.final.stk⟩) h12 r₂.eval
          ⟨r₂.final, htrans r₂.final r₂.ok, evalsToInTime_mono (m₂ := totalTime s) (by omega) h123⟩
    fun s hs => go (μ s) s hs le_rfl⟩

end StructuredTM2Compiler

section FramingHelpers

/-- Framing predicate: stacks outside `touched` are unchanged from `s` to `s'`. -/
def StkEqOutside {K : Type} (touched : Finset K) {Γ : K → Type} {σ : Type}
    (s s' : TMState K Γ σ) : Prop :=
  ∀ k, k ∉ touched → s'.stk k = s.stk k

theorem StkEqOutside.refl {K : Type} (touched : Finset K) {Γ : K → Type} {σ : Type}
    (s : TMState K Γ σ) :
    StkEqOutside touched s s :=
  fun _ _ => rfl

theorem StkEqOutside.mono {K : Type} {touched₁ touched₂ : Finset K}
    {Γ : K → Type} {σ : Type} {s s' : TMState K Γ σ}
    (hsub : touched₁ ⊆ touched₂) (h : StkEqOutside touched₁ s s') :
    StkEqOutside touched₂ s s' :=
  fun k hk => h k (fun hk₁ => hk (hsub hk₁))

theorem StkEqOutside.trans {K : Type} {touched : Finset K}
    {Γ : K → Type} {σ : Type} {s₁ s₂ s₃ : TMState K Γ σ}
    (h₁₂ : StkEqOutside touched s₁ s₂) (h₂₃ : StkEqOutside touched s₂ s₃) :
    StkEqOutside touched s₁ s₃ :=
  fun k hk => (h₂₃ k hk).trans (h₁₂ k hk)

theorem StkEqOutside.apply {K : Type} {touched : Finset K}
    {Γ : K → Type} {σ : Type} {s s' : TMState K Γ σ}
    (h : StkEqOutside touched s s') {k : K} (hk : k ∉ touched) :
    s'.stk k = s.stk k :=
  h k hk

theorem StkEqOutside.update_of_mem {K : Type} [DecidableEq K] {touched : Finset K}
    {Γ : K → Type} {σ : Type} (s : TMState K Γ σ) {k₀ : K} (hk₀ : k₀ ∈ touched)
    (v' : σ) (xs : List (Γ k₀)) :
    StkEqOutside touched s ⟨v', Function.update s.stk k₀ xs⟩ := by
  intro k hk
  have hne : k ≠ k₀ := fun h => hk (h ▸ hk₀)
  exact Function.update_of_ne hne xs s.stk

theorem StkEqOutside.trans_update_of_mem {K : Type} [DecidableEq K] {touched : Finset K}
    {Γ : K → Type} {σ : Type} {s s₁ : TMState K Γ σ} (h : StkEqOutside touched s s₁)
    {k₀ : K} (hk₀ : k₀ ∈ touched) (v' : σ) (xs : List (Γ k₀)) :
    StkEqOutside touched s ⟨v', Function.update s₁.stk k₀ xs⟩ :=
  h.trans (StkEqOutside.update_of_mem s₁ hk₀ v' xs)

theorem StkEqOutside.act_push {K : Type} [DecidableEq K] {touched : Finset K}
    {Γ : K → Type} {σ : Type} {s : TMState K Γ σ} {k : K} (hk : k ∈ touched) (f : σ → Γ k) :
    StkEqOutside touched s ((Act.push k f).eval s) :=
  StkEqOutside.update_of_mem s hk s.var (f s.var :: s.stk k)

theorem StkEqOutside.act_pop {K : Type} [DecidableEq K] {touched : Finset K}
    {Γ : K → Type} {σ : Type} {s : TMState K Γ σ} {k : K} (hk : k ∈ touched)
    (f : σ → Option (Γ k) → σ) :
    StkEqOutside touched s ((Act.pop k f).eval s) :=
  StkEqOutside.update_of_mem s hk (f s.var (s.stk k).head?) (s.stk k).tail

theorem StkEqOutside.act_peek {K : Type} [DecidableEq K] (touched : Finset K)
    {Γ : K → Type} {σ : Type} (s : TMState K Γ σ) (k : K) (f : σ → Option (Γ k) → σ) :
    StkEqOutside touched s ((Act.peek k f).eval s) :=
  fun _ _ => rfl

theorem StkEqOutside.act_load {K : Type} [DecidableEq K] (touched : Finset K)
    {Γ : K → Type} {σ : Type} (s : TMState K Γ σ) (f : σ → σ) :
    StkEqOutside touched s ((Act.load f).eval s) :=
  fun _ _ => rfl

end FramingHelpers

section Lift

/-- Project an outer `TMState` onto the embedded inner stacks and registers. -/
def TMState.proj {K₁ K₂ : Type} {Γ₂ : K₂ → Type} {σ₁ σ₂ : Type}
    (toK : K₁ → K₂) (getσ : σ₂ → σ₁) (s : TMState K₂ Γ₂ σ₂) :
    TMState K₁ (Γ₂ ∘ toK) σ₁ :=
  ⟨getσ s.var, fun k₁ => s.stk (toK k₁)⟩

/-- Lift an atomic `Act` from inner stacks `K₁` and registers `σ₁` to outer `K₂` and `σ₂`,
with zero dependent casts because `(Γ₂ ∘ toK) k = Γ₂ (toK k)` definitionally. -/
def Act.lift {K₁ K₂ : Type} {Γ₂ : K₂ → Type} {σ₁ σ₂ : Type}
    (toK : K₁ → K₂) (getσ : σ₂ → σ₁) (setσ : σ₂ → σ₁ → σ₂) :
    Act K₁ (Γ₂ ∘ toK) σ₁ → Act K₂ Γ₂ σ₂
  | .nop => .nop
  | .push k f => .push (toK k) (fun r => f (getσ r))
  | .peek k f => .peek (toK k) (fun r opt => setσ r (f (getσ r) opt))
  | .pop k f => .pop (toK k) (fun r opt => setσ r (f (getσ r) opt))
  | .load f => .load (fun r => setσ r (f (getσ r)))
  | .seq a b => .seq (a.lift toK getσ setσ) (b.lift toK getσ setσ)
  | .ite c a b => .ite (fun r => c (getσ r)) (a.lift toK getσ setσ) (b.lift toK getσ setσ)

/-- Lift a structured `Prog` from inner stacks `K₁` and registers `σ₁` to outer `K₂` and `σ₂`. -/
def Prog.lift {K₁ K₂ : Type} {Γ₂ : K₂ → Type} {σ₁ σ₂ : Type}
    (toK : K₁ → K₂) (getσ : σ₂ → σ₁) (setσ : σ₂ → σ₁ → σ₂) :
    Prog K₁ (Γ₂ ∘ toK) σ₁ → Prog K₂ Γ₂ σ₂
  | .act a => .act (a.lift toK getσ setσ)
  | .seq p q => .seq (p.lift toK getσ setσ) (q.lift toK getσ setσ)
  | .ite c p q => .ite (fun r => c (getσ r)) (p.lift toK getσ setσ) (q.lift toK getσ setσ)
  | .while c body => .while (fun r => c (getσ r)) (body.lift toK getσ setσ)

/-- Structural bijection between the label space of `p.lift toK getσ setσ` and `p.Label`. -/
def Prog.liftLabelEquiv {K₁ K₂ : Type} {Γ₂ : K₂ → Type} {σ₁ σ₂ : Type}
    (toK : K₁ → K₂) (getσ : σ₂ → σ₁) (setσ : σ₂ → σ₁ → σ₂) :
    (p : Prog K₁ (Γ₂ ∘ toK) σ₁) → (p.lift toK getσ setσ).Label ≃ p.Label
  | .act _ => Equiv.refl Unit
  | .seq p q =>
      Equiv.sumCongr (p.liftLabelEquiv toK getσ setσ) (q.liftLabelEquiv toK getσ setσ)
  | .ite _ p q =>
      Equiv.optionCongr
        (Equiv.sumCongr (p.liftLabelEquiv toK getσ setσ) (q.liftLabelEquiv toK getσ setσ))
  | .while _ body =>
      Equiv.optionCongr (body.liftLabelEquiv toK getσ setσ)

theorem Prog.lift_label_eq {K₁ K₂ : Type} {Γ₂ : K₂ → Type} {σ₁ σ₂ : Type}
    (toK : K₁ → K₂) (getσ : σ₂ → σ₁) (setσ : σ₂ → σ₁ → σ₂)
    (p : Prog K₁ (Γ₂ ∘ toK) σ₁) :
    (p.lift toK getσ setσ).Label = p.Label := by
  induction p with
  | act _ => rfl
  | seq _ _ ihp ihq => simp only [Prog.lift, Prog.Label, ihp, ihq]
  | ite _ _ _ ihp ihq => simp only [Prog.lift, Prog.Label, ihp, ihq]
  | «while» _ _ ih => simp only [Prog.lift, Prog.Label, ih]

theorem Prog.liftLabelEquiv_symm_start {K₁ K₂ : Type} {Γ₂ : K₂ → Type} {σ₁ σ₂ : Type}
    (toK : K₁ → K₂) (getσ : σ₂ → σ₁) (setσ : σ₂ → σ₁ → σ₂)
    (p : Prog K₁ (Γ₂ ∘ toK) σ₁) :
    (p.liftLabelEquiv toK getσ setσ).symm p.start = (p.lift toK getσ setσ).start := by
  induction p with
  | act _ => rfl
  | seq p _ ihp _ =>
    change Sum.inl ((p.liftLabelEquiv toK getσ setσ).symm p.start) = _
    rw [ihp]
    rfl
  | ite _ _ _ _ _ => rfl
  | «while» _ _ _ => rfl

theorem Act.lift_eval {K₁ K₂ : Type} [DecidableEq K₁] [DecidableEq K₂]
    {Γ₂ : K₂ → Type} {σ₁ σ₂ : Type}
    (toK : K₁ → K₂) (getσ : σ₂ → σ₁) (setσ : σ₂ → σ₁ → σ₂)
    (hinj : Function.Injective toK)
    (hget_set : ∀ r v, getσ (setσ r v) = v)
    (hset_get : ∀ r, setσ r (getσ r) = r)
    (hset_set : ∀ r v₁ v₂, setσ (setσ r v₁) v₂ = setσ r v₂)
    (a : Act K₁ (Γ₂ ∘ toK) σ₁) (s₂ : TMState K₂ Γ₂ σ₂) :
    let s₂' := (a.lift toK getσ setσ).eval s₂
    let s₁' := a.eval (s₂.proj toK getσ)
    s₂'.proj toK getσ = s₁' ∧
    (∀ k₂, (∀ k₁, toK k₁ ≠ k₂) → s₂'.stk k₂ = s₂.stk k₂) ∧
    s₂'.var = setσ s₂.var (getσ s₂'.var) := by
  induction a generalizing s₂ with
  | nop =>
    refine ⟨rfl, fun _ _ => rfl, ?_⟩
    exact (hset_get s₂.var).symm
  | push k f =>
    refine ⟨?_, ?_, (hset_get s₂.var).symm⟩
    · simp only [Act.lift, Act.eval, TMState.proj]
      congr 1
      funext k₁
      by_cases hk : k₁ = k
      · subst hk
        simp [Function.update_self]
      · have hne : toK k₁ ≠ toK k := fun h => hk (hinj h)
        simp [Function.update_of_ne hk, Function.update_of_ne hne]
    · intro k₂ hk₂
      exact Function.update_of_ne (Ne.symm (hk₂ k)) _ s₂.stk
  | peek k f =>
    refine ⟨?_, fun _ _ => rfl, ?_⟩
    · simp only [Act.lift, Act.eval, TMState.proj, hget_set]
    · simp only [Act.lift, Act.eval, hget_set]
  | pop k f =>
    refine ⟨?_, ?_, ?_⟩
    · simp only [Act.lift, Act.eval, TMState.proj, hget_set]
      congr 1
      funext k₁
      by_cases hk : k₁ = k
      · subst hk
        simp [Function.update_self]
      · have hne : toK k₁ ≠ toK k := fun h => hk (hinj h)
        simp [Function.update_of_ne hk, Function.update_of_ne hne]
    · intro k₂ hk₂
      exact Function.update_of_ne (Ne.symm (hk₂ k)) _ s₂.stk
    · simp only [Act.lift, Act.eval, hget_set]
  | load f =>
    refine ⟨?_, fun _ _ => rfl, ?_⟩
    · simp only [Act.lift, Act.eval, TMState.proj, hget_set]
    · simp only [Act.lift, Act.eval, hget_set]
  | seq a b iha ihb =>
    obtain ⟨hproj_a, hunt_a, hvar_a⟩ := iha s₂
    obtain ⟨hproj_b, hunt_b, hvar_b⟩ := ihb ((a.lift toK getσ setσ).eval s₂)
    refine ⟨?_, ?_, ?_⟩
    · simp only [Act.lift, Act.eval]
      rw [hproj_b, hproj_a]
    · intro k₂ hk₂
      exact (hunt_b k₂ hk₂).trans (hunt_a k₂ hk₂)
    · simp only [Act.lift, Act.eval] at hvar_b ⊢
      calc ((b.lift toK getσ setσ).eval ((a.lift toK getσ setσ).eval s₂)).var
          = setσ ((a.lift toK getσ setσ).eval s₂).var
              (getσ ((b.lift toK getσ setσ).eval ((a.lift toK getσ setσ).eval s₂)).var) := hvar_b
        _ = setσ (setσ s₂.var (getσ ((a.lift toK getσ setσ).eval s₂).var))
              (getσ ((b.lift toK getσ setσ).eval ((a.lift toK getσ setσ).eval s₂)).var) := by
            conv_lhs => rw [hvar_a]
        _ = setσ s₂.var
              (getσ ((b.lift toK getσ setσ).eval ((a.lift toK getσ setσ).eval s₂)).var) :=
            hset_set _ _ _
  | ite c a b iha ihb =>
    cases hc : c (getσ s₂.var)
    · simpa [Act.lift, Act.eval, TMState.proj, hc] using ihb s₂
    · simpa [Act.lift, Act.eval, TMState.proj, hc] using iha s₂

private theorem liftLabelEquiv_symm_act {K₁ K₂ : Type} {Γ₂ : K₂ → Type} {σ₁ σ₂ : Type}
    (toK : K₁ → K₂) (getσ : σ₂ → σ₁) (setσ : σ₂ → σ₁ → σ₂)
    (a : Act K₁ (Γ₂ ∘ toK) σ₁) (l : Unit) :
    ((Prog.act a).liftLabelEquiv toK getσ setσ).symm l = l := rfl

private theorem liftLabelEquiv_symm_seq_inl {K₁ K₂ : Type} {Γ₂ : K₂ → Type} {σ₁ σ₂ : Type}
    (toK : K₁ → K₂) (getσ : σ₂ → σ₁) (setσ : σ₂ → σ₁ → σ₂)
    (p q : Prog K₁ (Γ₂ ∘ toK) σ₁) (lp : p.Label) :
    ((Prog.seq p q).liftLabelEquiv toK getσ setσ).symm (Sum.inl lp) =
      Sum.inl ((p.liftLabelEquiv toK getσ setσ).symm lp) := rfl

private theorem liftLabelEquiv_symm_seq_inr {K₁ K₂ : Type} {Γ₂ : K₂ → Type} {σ₁ σ₂ : Type}
    (toK : K₁ → K₂) (getσ : σ₂ → σ₁) (setσ : σ₂ → σ₁ → σ₂)
    (p q : Prog K₁ (Γ₂ ∘ toK) σ₁) (lq : q.Label) :
    ((Prog.seq p q).liftLabelEquiv toK getσ setσ).symm (Sum.inr lq) =
      Sum.inr ((q.liftLabelEquiv toK getσ setσ).symm lq) := rfl

private theorem liftLabelEquiv_symm_ite_none {K₁ K₂ : Type} {Γ₂ : K₂ → Type} {σ₁ σ₂ : Type}
    (toK : K₁ → K₂) (getσ : σ₂ → σ₁) (setσ : σ₂ → σ₁ → σ₂)
    (c : σ₁ → Bool) (p q : Prog K₁ (Γ₂ ∘ toK) σ₁) :
    ((Prog.ite c p q).liftLabelEquiv toK getσ setσ).symm none = none := rfl

private theorem liftLabelEquiv_symm_ite_inl {K₁ K₂ : Type} {Γ₂ : K₂ → Type} {σ₁ σ₂ : Type}
    (toK : K₁ → K₂) (getσ : σ₂ → σ₁) (setσ : σ₂ → σ₁ → σ₂)
    (c : σ₁ → Bool) (p q : Prog K₁ (Γ₂ ∘ toK) σ₁) (lp : p.Label) :
    ((Prog.ite c p q).liftLabelEquiv toK getσ setσ).symm (some (Sum.inl lp)) =
      some (Sum.inl ((p.liftLabelEquiv toK getσ setσ).symm lp)) := rfl

private theorem liftLabelEquiv_symm_ite_inr {K₁ K₂ : Type} {Γ₂ : K₂ → Type} {σ₁ σ₂ : Type}
    (toK : K₁ → K₂) (getσ : σ₂ → σ₁) (setσ : σ₂ → σ₁ → σ₂)
    (c : σ₁ → Bool) (p q : Prog K₁ (Γ₂ ∘ toK) σ₁) (lq : q.Label) :
    ((Prog.ite c p q).liftLabelEquiv toK getσ setσ).symm (some (Sum.inr lq)) =
      some (Sum.inr ((q.liftLabelEquiv toK getσ setσ).symm lq)) := rfl

private theorem liftLabelEquiv_symm_while_none {K₁ K₂ : Type} {Γ₂ : K₂ → Type} {σ₁ σ₂ : Type}
    (toK : K₁ → K₂) (getσ : σ₂ → σ₁) (setσ : σ₂ → σ₁ → σ₂)
    (c : σ₁ → Bool) (body : Prog K₁ (Γ₂ ∘ toK) σ₁) :
    ((Prog.while c body).liftLabelEquiv toK getσ setσ).symm none = none := rfl

private theorem liftLabelEquiv_symm_while_some {K₁ K₂ : Type} {Γ₂ : K₂ → Type} {σ₁ σ₂ : Type}
    (toK : K₁ → K₂) (getσ : σ₂ → σ₁) (setσ : σ₂ → σ₁ → σ₂)
    (c : σ₁ → Bool) (body : Prog K₁ (Γ₂ ∘ toK) σ₁) (lb : body.Label) :
    ((Prog.while c body).liftLabelEquiv toK getσ setσ).symm (some lb) =
      some ((body.liftLabelEquiv toK getσ setσ).symm lb) := rfl

theorem Prog.stepAux_lift {K₁ K₂ : Type} [DecidableEq K₁] [DecidableEq K₂]
    {Γ₂ : K₂ → Type} {σ₁ σ₂ : Type}
    (toK : K₁ → K₂) (getσ : σ₂ → σ₁) (setσ : σ₂ → σ₁ → σ₂)
    (hinj : Function.Injective toK)
    (hget_set : ∀ r v, getσ (setσ r v) = v)
    (hset_get : ∀ r, setσ r (getσ r) = r)
    (hset_set : ∀ r v₁ v₂, setσ (setσ r v₁) v₂ = setσ r v₂)
    (p : Prog K₁ (Γ₂ ∘ toK) σ₁) :
    ∀ {Λ₁ Λ₂ : Type}
      (emb₁ : p.Label → Λ₁) (next₁ : Λ₁)
      (emb₂ : (p.lift toK getσ setσ).Label → Λ₂) (next₂ : Λ₂)
      (fL : Λ₁ → Λ₂),
      (∀ l, fL (emb₁ l) = emb₂ ((p.liftLabelEquiv toK getσ setσ).symm l)) →
      fL next₁ = next₂ →
      ∀ (l : p.Label) (s₂ : TMState K₂ Γ₂ σ₂),
      let c₁ := Turing.TM2.stepAux (p.compile emb₁ next₁ l) (getσ s₂.var) (fun k₁ => s₂.stk (toK k₁))
      let c₂ := Turing.TM2.stepAux
        ((p.lift toK getσ setσ).compile emb₂ next₂ ((p.liftLabelEquiv toK getσ setσ).symm l))
        s₂.var s₂.stk
      c₁.l.isSome = true ∧
      c₂.l = c₁.l.map fL ∧
      getσ c₂.var = c₁.var ∧
      (∀ k₁, c₂.stk (toK k₁) = c₁.stk k₁) ∧
      (∀ k₂, (∀ k₁, toK k₁ ≠ k₂) → c₂.stk k₂ = s₂.stk k₂) ∧
      c₂.var = setσ s₂.var (getσ c₂.var) := by
  induction p with
  | act a =>
    intro Λ₁ Λ₂ emb₁ next₁ emb₂ next₂ fL _ hf_next l s₂
    cases l
    have hact := Act.lift_eval toK getσ setσ hinj hget_set hset_get hset_set a s₂
    rcases hact with ⟨hproj, hunt, hvar⟩
    dsimp only
    rw [liftLabelEquiv_symm_act]
    simp only [Prog.compile, Prog.lift, Act.stepAux_toStmt, Turing.TM2.stepAux,
      Option.isSome_some, Option.map_some]
    refine ⟨trivial, congrArg some hf_next.symm, ?_, ?_, hunt, hvar⟩
    · exact congrArg TMState.var hproj
    · intro k₁
      exact congrFun (congrArg TMState.stk hproj) k₁
  | seq p q ihp ihq =>
    intro Λ₁ Λ₂ emb₁ next₁ emb₂ next₂ fL hf_emb hf_next l s₂
    cases l with
    | inl lp =>
      dsimp only
      rw [liftLabelEquiv_symm_seq_inl]
      refine ihp (emb₁ ∘ Sum.inl) (emb₁ (Sum.inr q.start))
        (emb₂ ∘ Sum.inl) (emb₂ (Sum.inr (q.lift toK getσ setσ).start)) fL ?_ ?_ lp s₂
      · intro l'
        exact (hf_emb (Sum.inl l')).trans (congrArg emb₂ (liftLabelEquiv_symm_seq_inl toK getσ setσ p q l'))
      · rw [hf_emb (Sum.inr q.start), liftLabelEquiv_symm_seq_inr, Prog.liftLabelEquiv_symm_start]
    | inr lq =>
      dsimp only
      rw [liftLabelEquiv_symm_seq_inr]
      refine ihq (emb₁ ∘ Sum.inr) next₁ (emb₂ ∘ Sum.inr) next₂ fL ?_ hf_next lq s₂
      intro l'
      exact (hf_emb (Sum.inr l')).trans (congrArg emb₂ (liftLabelEquiv_symm_seq_inr toK getσ setσ p q l'))
  | ite c p q ihp ihq =>
    intro Λ₁ Λ₂ emb₁ next₁ emb₂ next₂ fL hf_emb hf_next l s₂
    cases l with
    | none =>
      dsimp only
      rw [liftLabelEquiv_symm_ite_none]
      simp only [Prog.compile, Prog.lift, Turing.TM2.stepAux]
      cases hc : c (getσ s₂.var)
      · simp only [Bool.cond_false, Option.isSome_some, Option.map_some]
        refine ⟨trivial, ?_, trivial, fun _ => trivial, fun _ _ => trivial, (hset_get s₂.var).symm⟩
        rw [hf_emb (some (Sum.inr q.start)), liftLabelEquiv_symm_ite_inr, Prog.liftLabelEquiv_symm_start]
      · simp only [Bool.cond_true, Option.isSome_some, Option.map_some]
        refine ⟨trivial, ?_, trivial, fun _ => trivial, fun _ _ => trivial, (hset_get s₂.var).symm⟩
        rw [hf_emb (some (Sum.inl p.start)), liftLabelEquiv_symm_ite_inl, Prog.liftLabelEquiv_symm_start]
    | some l' =>
      cases l' with
      | inl lp =>
        dsimp only
        rw [liftLabelEquiv_symm_ite_inl]
        refine ihp (emb₁ ∘ some ∘ Sum.inl) next₁ (emb₂ ∘ some ∘ Sum.inl) next₂ fL ?_ hf_next lp s₂
        intro l''
        exact (hf_emb (some (Sum.inl l''))).trans
          (congrArg emb₂ (liftLabelEquiv_symm_ite_inl toK getσ setσ c p q l''))
      | inr lq =>
        dsimp only
        rw [liftLabelEquiv_symm_ite_inr]
        refine ihq (emb₁ ∘ some ∘ Sum.inr) next₁ (emb₂ ∘ some ∘ Sum.inr) next₂ fL ?_ hf_next lq s₂
        intro l''
        exact (hf_emb (some (Sum.inr l''))).trans
          (congrArg emb₂ (liftLabelEquiv_symm_ite_inr toK getσ setσ c p q l''))
  | «while» c body ih =>
    intro Λ₁ Λ₂ emb₁ next₁ emb₂ next₂ fL hf_emb hf_next l s₂
    cases l with
    | none =>
      dsimp only
      rw [liftLabelEquiv_symm_while_none]
      simp only [Prog.compile, Prog.lift, Turing.TM2.stepAux]
      cases hc : c (getσ s₂.var)
      · simp only [Bool.cond_false, Option.isSome_some, Option.map_some]
        exact ⟨trivial, congrArg some hf_next.symm, trivial, fun _ => trivial,
          fun _ _ => trivial, (hset_get s₂.var).symm⟩
      · simp only [Bool.cond_true, Option.isSome_some, Option.map_some]
        refine ⟨trivial, ?_, trivial, fun _ => trivial, fun _ _ => trivial, (hset_get s₂.var).symm⟩
        rw [hf_emb (some body.start), liftLabelEquiv_symm_while_some, Prog.liftLabelEquiv_symm_start]
    | some lb =>
      dsimp only
      rw [liftLabelEquiv_symm_while_some]
      refine ih (emb₁ ∘ some) (emb₁ none) (emb₂ ∘ some) (emb₂ none) fL ?_ ?_ lb s₂
      · intro l''
        exact (hf_emb (some l'')).trans
          (congrArg emb₂ (liftLabelEquiv_symm_while_some toK getσ setσ c body l''))
      · exact (hf_emb none).trans
          (congrArg emb₂ (liftLabelEquiv_symm_while_none toK getσ setσ c body))

theorem iterate_bind_none {α : Type*} (f : α → Option α) :
    ∀ n : ℕ, (flip bind f)^[n] none = none
  | 0 => rfl
  | n + 1 => by
    rw [Function.iterate_succ_apply]
    exact iterate_bind_none f n

/-- Lift a `Spec` across an injective stack embedding `toK : K₁ → K₂` and a register lens
`(getσ, setσ)`. Untouched outer stacks and outer register fields are preserved identically,
with the exact same step bound on the projected state. -/
def Spec.lift {K₁ K₂ : Type} [DecidableEq K₁] [DecidableEq K₂]
    {Γ₂ : K₂ → Type} {σ₁ σ₂ : Type}
    (toK : K₁ → K₂) (getσ : σ₂ → σ₁) (setσ : σ₂ → σ₁ → σ₂)
    (hinj : Function.Injective toK)
    (hget_set : ∀ r v, getσ (setσ r v) = v)
    (hset_get : ∀ r, setσ r (getσ r) = r)
    (hset_set : ∀ r v₁ v₂, setσ (setσ r v₁) v₂ = setσ r v₂)
    {p : Prog K₁ (Γ₂ ∘ toK) σ₁}
    {pre₁ : TMState K₁ (Γ₂ ∘ toK) σ₁ → Prop}
    {post₁ : TMState K₁ (Γ₂ ∘ toK) σ₁ → TMState K₁ (Γ₂ ∘ toK) σ₁ → Prop}
    {bound : TMState K₁ (Γ₂ ∘ toK) σ₁ → ℕ}
    (hp : Spec p pre₁ post₁ bound) :
    Spec (p.lift toK getσ setσ)
      (fun s₂ => pre₁ (s₂.proj toK getσ))
      (fun s₂ s₂' =>
        post₁ (s₂.proj toK getσ) (s₂'.proj toK getσ) ∧
        (∀ k₂, (∀ k₁, toK k₁ ≠ k₂) → s₂'.stk k₂ = s₂.stk k₂) ∧
        s₂'.var = setσ s₂.var (getσ s₂'.var))
      (fun s₂ => bound (s₂.proj toK getσ)) := by
  refine ⟨fun {Λ₂} m₂ emb₂ next₂ hcomp₂ s₂ hs₂ => ?_⟩
  let m₁ : Option p.Label → Turing.TM2.Stmt (Γ₂ ∘ toK) (Option p.Label) σ₁ := fun
    | some l => p.compile some none l
    | none => .halt
  have hcomp₁ : Compiles m₁ p some none := fun _ => rfl
  let r := hp.run m₁ some none hcomp₁ (s₂.proj toK getσ) hs₂
  let fL : Option p.Label → Λ₂ := fun
    | some l => emb₂ ((p.liftLabelEquiv toK getσ setσ).symm l)
    | none => next₂
  let rec go : ∀ (n : ℕ) (l₁ : Option p.Label) (s : TMState K₂ Γ₂ σ₂)
      (v₁' : σ₁) (stk₁' : ∀ k₁, List (Γ₂ (toK k₁))),
      (flip bind (Turing.TM2.step m₁))^[n]
        (some ⟨some l₁, getσ s.var, fun k₁ => s.stk (toK k₁)⟩) =
        some ⟨some none, v₁', stk₁'⟩ →
      { s' : TMState K₂ Γ₂ σ₂ //
        (flip bind (Turing.TM2.step m₂))^[n] (some ⟨some (fL l₁), s.var, s.stk⟩) =
          some ⟨some next₂, s'.var, s'.stk⟩ ∧
        getσ s'.var = v₁' ∧
        (∀ k₁, s'.stk (toK k₁) = stk₁' k₁) ∧
        (∀ k₂, (∀ k₁, toK k₁ ≠ k₂) → s'.stk k₂ = s.stk k₂) ∧
        s'.var = setσ s.var (getσ s'.var) }
    | 0, l₁, s, v₁', stk₁', h => by
      simp only [Function.iterate_zero, id_eq, Option.some.injEq, Turing.TM2.Cfg.mk.injEq] at h
      rcases h with ⟨hl₁, hv₁, hstk₁⟩
      cases hl₁
      refine ⟨s, rfl, hv₁, ?_, fun _ _ => rfl, (hset_get s.var).symm⟩
      intro k₁
      exact congrFun hstk₁ k₁
    | n + 1, none, s, v₁', stk₁', h => by
      exfalso
      rw [Function.iterate_succ_apply] at h
      change (flip bind (Turing.TM2.step m₁))^[n]
        (Turing.TM2.step m₁ ⟨some none, getσ s.var, fun k₁ => s.stk (toK k₁)⟩) = _ at h
      have hstep0 : Turing.TM2.step m₁ ⟨some none, getσ s.var, fun k₁ => s.stk (toK k₁)⟩ =
          some ⟨none, getσ s.var, fun k₁ => s.stk (toK k₁)⟩ := rfl
      rw [hstep0] at h
      cases n with
      | zero => simp at h
      | succ m =>
        rw [Function.iterate_succ_apply] at h
        change (flip bind (Turing.TM2.step m₁))^[m] none = _ at h
        rw [iterate_bind_none] at h
        cases h
    | n + 1, some l, s, v₁', stk₁', h =>
      let c₁ := Turing.TM2.stepAux (p.compile some none l) (getσ s.var)
        (fun k₁ => s.stk (toK k₁))
      let c₂ := Turing.TM2.stepAux
        ((p.lift toK getσ setσ).compile emb₂ next₂ ((p.liftLabelEquiv toK getσ setσ).symm l))
        s.var s.stk
      have hsim := Prog.stepAux_lift toK getσ setσ hinj hget_set hset_get hset_set
        p some none emb₂ next₂ fL (fun _ => rfl) rfl l s
      match hl₁ : c₁.l with
      | none => False.elim (by simpa [c₁, hl₁] using hsim.1)
      | some l₁' => by
        rcases hsim with ⟨_, hl₂', hvar_sim, hstk_sim, hunt_sim, hvar_lens⟩
        have hl₂ : c₂.l = some (fL l₁') := by simpa [c₁, c₂, hl₁] using hl₂'
        let sMid : TMState K₂ Γ₂ σ₂ := ⟨c₂.var, c₂.stk⟩
        have hc₁ : c₁ = ⟨some l₁', getσ sMid.var, fun k₁ => sMid.stk (toK k₁)⟩ := by
          have hc₁_eta : c₁ = ⟨c₁.l, c₁.var, c₁.stk⟩ := rfl
          rw [hc₁_eta]
          simp only [Turing.TM2.Cfg.mk.injEq]
          exact ⟨hl₁, hvar_sim.symm, funext fun k₁ => (hstk_sim k₁).symm⟩
        rw [Function.iterate_succ_apply] at h
        change (flip bind (Turing.TM2.step m₁))^[n] (some c₁) = _ at h
        rw [hc₁] at h
        obtain ⟨s', hs'_eval, hs'_var, hs'_stk, hs'_unt, hs'_lens⟩ :=
          go n l₁' sMid v₁' stk₁' h
        refine ⟨s', ?_, hs'_var, hs'_stk, ?_, ?_⟩
        · have hstep2 : Turing.TM2.step m₂
              ⟨some (emb₂ ((p.liftLabelEquiv toK getσ setσ).symm l)), s.var, s.stk⟩ =
              some c₂ := by
            simp only [Turing.TM2.step, hcomp₂ ((p.liftLabelEquiv toK getσ setσ).symm l), c₂]
          rw [Function.iterate_succ_apply]
          change (flip bind (Turing.TM2.step m₂))^[n]
            (Turing.TM2.step m₂
              ⟨some (emb₂ ((p.liftLabelEquiv toK getσ setσ).symm l)), s.var, s.stk⟩) = _
          rw [hstep2]
          have hc₂ : c₂ = ⟨some (fL l₁'), sMid.var, sMid.stk⟩ := by
            have hc₂_eta : c₂ = ⟨c₂.l, c₂.var, c₂.stk⟩ := rfl
            rw [hc₂_eta, hl₂]
          change (flip bind (Turing.TM2.step m₂))^[n] (some c₂) = _
          rw [hc₂]
          exact hs'_eval
        · intro k₂ hk₂
          exact (hs'_unt k₂ hk₂).trans (hunt_sim k₂ hk₂)
        · calc s'.var
              = setσ sMid.var (getσ s'.var) := hs'_lens
            _ = setσ (setσ s.var (getσ c₂.var)) (getσ s'.var) := by
                change setσ c₂.var (getσ s'.var) = _
                conv_lhs => rw [hvar_lens]
            _ = setσ s.var (getσ s'.var) := hset_set _ _ _
  obtain ⟨s₂', hs₂'_eval, hs₂'_var, hs₂'_stk, hs₂'_unt, hs₂'_lens⟩ :=
    go r.eval.steps (some p.start) s₂ r.final.var r.final.stk r.eval.evals_in_steps
  have hproj' : s₂'.proj toK getσ = r.final := by
    cases hfin : r.final
    simp only [TMState.proj]
    congr 1
    · rw [hs₂'_var, hfin]
    · funext k₁
      rw [hs₂'_stk k₁, hfin]
  refine ⟨s₂', ⟨?_, hs₂'_unt, hs₂'_lens⟩, ⟨⟨r.eval.steps, ?_⟩, r.eval.steps_le_m⟩⟩
  · rw [hproj']
    exact r.ok
  · rw [← Prog.liftLabelEquiv_symm_start toK getσ setσ p]
    exact hs₂'_eval

end Lift

end BoundedCodeFactors
