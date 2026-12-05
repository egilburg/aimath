import BoundedCodeFactors.PolyTime
import Mathlib.Computability.TuringMachine.Computable

/-!
# Polynomial-Time Multi-Stack Turing Machine Core (`ComplexityFMCInclusion`)

This module provides a rock-solid, zero-axiom, Mathlib `Turing.FinTM2` complexity foundation
for `ComplexityFMCInclusion`, matching `BoundedCodeFactors.IsPolyTimeDecidable` with genuine
finite stack alphabets `∀ k, Fintype (tm.Γ k)`:

1. **Core Complexity Definitions**:
   - `PolyTimeTM`, `IsPolyTimeFn`, `InP`, `PolyManyOneReducible`, `InNP`.
   - Self-delimiting binary pairing `encodePair` with exact inverse `decodePair`, projections
     `pairFst` / `pairSnd`, injectivity, and linear length `2 * x.length + 1 + y.length`.
   - Equivalence `inP_iff_isPolyTimeDecidable : InP L ↔ BoundedCodeFactors.IsPolyTimeDecidable L`.
2. **Output-Length Bound & `TM2Embed` Simulation Layer**:
   - `PolyTimeTM.output_length_bound`: every `PolyTimeTM f` has an explicit polynomial
     `lenPoly` with `(f x).length ≤ lenPoly.eval x.length`.
   - `TM2Embed` and `polyTimeTMOfProg`: compositional embedding of arbitrary `Turing.FinTM2`s
     and `BoundedCodeFactors.Prog` subroutines into larger `FinTM2`s.
3. **Closure Combinators & Basic `List Bool` / Binary `ℕ` Primitives**:
   - `PolyTimeTM.id`, `PolyTimeTM.const`, `PolyTimeTM.comp`, `PolyTimeTM.pair`,
     `PolyTimeTM.fst`, `PolyTimeTM.snd`, `PolyTimeTM.ite`, `PolyTimeTM.boundedLoop`,
     `PolyTimeTM.repeatPoly` and their `IsPolyTimeFn` counterparts.
   - `PolyManyOneReducible.refl`, `PolyManyOneReducible.trans`,
     `inNP_of_inP`, `inNP_of_polyManyOneReducible`.
   - `List Bool` and LSB-first binary `ℕ` primitives (`reverse`, `append`, `eq`, `head`, `tail`,
     `cons`, `isEmpty`, `boolNot`, `boolAnd`, `boolOr`, `natAdd`, `natMul`, `natLe`, `natEq`,
     `unaryPoly`).
-/

set_option autoImplicit false

namespace ComplexityFMCInclusion

open Turing BoundedCodeFactors

section CoreDefs

/-- A polynomial-time multi-stack Turing machine (`Turing.FinTM2`) computing `f : List Bool → List Bool`,
with finite alphabets on every stack (`∀ k, Fintype (tm.Γ k)`). -/
structure PolyTimeTM (f : List Bool → List Bool) where
  tm : Turing.FinTM2
  stkFin : ∀ k, Fintype (tm.Γ k)
  inEquiv : tm.Γ tm.k₀ ≃ Bool
  outEquiv : tm.Γ tm.k₁ ≃ Bool
  time : Polynomial ℕ
  outputs : ∀ x : List Bool,
    Turing.TM2OutputsInTime tm (x.map inEquiv.invFun)
      (some ((f x).map outEquiv.invFun)) (time.eval x.length)

/-- `f : List Bool → List Bool` is polynomial-time computable by a finite-alphabet `FinTM2`. -/
def IsPolyTimeFn (f : List Bool → List Bool) : Prop :=
  Nonempty (PolyTimeTM f)

/-- Class `P` of polynomial-time decidable languages over `List Bool`. -/
def InP (L : Set (List Bool)) : Prop :=
  ∃ dec : List Bool → Bool, IsPolyTimeFn (fun x => [dec x]) ∧ ∀ x, dec x = true ↔ x ∈ L

/-- Polynomial-time many-one reducibility `L₁ ≤ₚ L₂`. -/
def PolyManyOneReducible (L₁ L₂ : Set (List Bool)) : Prop :=
  ∃ f : List Bool → List Bool, IsPolyTimeFn f ∧ ∀ x, x ∈ L₁ ↔ f x ∈ L₂

/-- Standard self-delimiting binary pairing `⟨x, y⟩`. -/
def encodePair (x y : List Bool) : List Bool :=
  x.flatMap (fun b => [true, b]) ++ [false] ++ y

private def decodePairAux (acc : List Bool) : List Bool → Option (List Bool × List Bool)
  | true :: b :: rest => decodePairAux (b :: acc) rest
  | false :: rest => some (acc.reverse, rest)
  | _ => none

/-- Exact partial inverse to `encodePair`. -/
def decodePair (z : List Bool) : Option (List Bool × List Bool) :=
  decodePairAux [] z

/-- Total first projection on `encodePair` (defaulting to `[]` on malformed input). -/
def pairFst (z : List Bool) : List Bool :=
  (decodePair z).elim [] Prod.fst

/-- Total second projection on `encodePair` (defaulting to `[]` on malformed input). -/
def pairSnd (z : List Bool) : List Bool :=
  (decodePair z).elim [] Prod.snd

@[simp]
theorem encodePair_length (x y : List Bool) :
    (encodePair x y).length = 2 * x.length + 1 + y.length := by
  unfold encodePair
  induction x with
  | nil => simp; omega
  | cons b xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil] at ih ⊢
    omega

private theorem decodePairAux_encodePair (acc x y : List Bool) :
    decodePairAux acc (x.flatMap (fun b => [true, b]) ++ [false] ++ y) =
      some (acc.reverse ++ x, y) := by
  induction x generalizing acc with
  | nil => simp [decodePairAux]
  | cons b xs ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, decodePairAux]
    rw [ih (b :: acc)]
    simp [List.append_assoc]

@[simp]
theorem decodePair_encodePair (x y : List Bool) :
    decodePair (encodePair x y) = some (x, y) := by
  simpa [decodePair, encodePair] using decodePairAux_encodePair [] x y

theorem encodePair_injective {x₁ y₁ x₂ y₂ : List Bool}
    (h : encodePair x₁ y₁ = encodePair x₂ y₂) : x₁ = x₂ ∧ y₁ = y₂ := by
  have hd := congrArg decodePair h
  simp only [decodePair_encodePair, Option.some.injEq, Prod.mk.injEq] at hd
  exact hd

@[simp]
theorem pairFst_encodePair (x y : List Bool) : pairFst (encodePair x y) = x := by
  simp [pairFst]

@[simp]
theorem pairSnd_encodePair (x y : List Bool) : pairSnd (encodePair x y) = y := by
  simp [pairSnd]

private theorem decodePairAux_length_bound :
    ∀ (z acc x y : List Bool),
      decodePairAux acc z = some (x, y) →
      2 * x.length + 1 + y.length ≤ 2 * acc.length + z.length
  | [], _, _, _, h => by simp [decodePairAux] at h
  | false :: rest, acc, x, y, h => by
    simp only [decodePairAux, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    simp only [List.length_reverse, List.length_cons]
    omega
  | true :: [], _, _, _, h => by simp [decodePairAux] at h
  | true :: b :: rest, acc, x, y, h => by
    simp only [decodePairAux] at h
    have ih := decodePairAux_length_bound rest (b :: acc) x y h
    simp only [List.length_cons] at ih ⊢
    omega

theorem pairFst_length_le (z : List Bool) : (pairFst z).length ≤ z.length := by
  unfold pairFst decodePair
  cases h : decodePairAux [] z with
  | none => simp
  | some p =>
    have hb := decodePairAux_length_bound z [] p.1 p.2 h
    simp only [List.length_nil, Nat.mul_zero, Nat.zero_add] at hb
    simp only [Option.elim_some]
    omega

theorem pairSnd_length_le (z : List Bool) : (pairSnd z).length ≤ z.length := by
  unfold pairSnd decodePair
  cases h : decodePairAux [] z with
  | none => simp
  | some p =>
    have hb := decodePairAux_length_bound z [] p.1 p.2 h
    simp only [List.length_nil, Nat.mul_zero, Nat.zero_add] at hb
    simp only [Option.elim_some]
    omega

/-- Class `NP` of polynomially verifiable languages over `List Bool`. -/
def InNP (L : Set (List Bool)) : Prop :=
  ∃ (V : List Bool → Bool) (p : Polynomial ℕ),
    IsPolyTimeFn (fun z => [V z]) ∧
      ∀ x : List Bool, x ∈ L ↔
        ∃ w : List Bool, w.length ≤ p.eval x.length ∧ V (encodePair x w) = true

/-- Exact compatibility between `InP` and `BoundedCodeFactors.IsPolyTimeDecidable`. -/
theorem inP_iff_isPolyTimeDecidable (L : Set (List Bool)) :
    InP L ↔ BoundedCodeFactors.IsPolyTimeDecidable L := by
  constructor
  · rintro ⟨dec, ⟨M⟩, hL⟩
    refine ⟨dec, ⟨⟨M.tm, M.inEquiv, M.outEquiv⟩, M.time, ?_⟩, M.stkFin, hL⟩
    intro x
    simpa using M.outputs x
  · rintro ⟨dec, M, hstk, hL⟩
    refine ⟨dec, ⟨⟨M.tm, hstk, M.inputAlphabet, M.outputAlphabet, M.time, ?_⟩⟩, hL⟩
    intro x
    simpa using M.outputsFun x

end CoreDefs

section OutputBound

/-- Polynomials over `ℕ` are monotone on `ℕ`. -/
theorem poly_eval_mono (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : p.eval a ≤ p.eval b := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add]
    exact Nat.add_le_add hp hq
  | monomial n c =>
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left h n)

/-- Upper bound on the number of elements pushed onto any stack in one `TM2.Stmt` execution. -/
def stmtPushBound {K : Type*} {Γ : K → Type*} {Λ σ : Type*} :
    Turing.TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => 1 + stmtPushBound q
  | .peek _ _ q => stmtPushBound q
  | .pop _ _ q => stmtPushBound q
  | .load _ q => stmtPushBound q
  | .branch _ q₁ q₂ => max (stmtPushBound q₁) (stmtPushBound q₂)
  | .goto _ => 0
  | .halt => 0

theorem stepAux_stk_length_le {K : Type*} [DecidableEq K] {Γ : K → Type*} {Λ σ : Type*}
    (q : Turing.TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) (k : K) :
    ((Turing.TM2.stepAux q v S).stk k).length ≤ (S k).length + stmtPushBound q := by
  induction q generalizing v S with
  | push j f q ih =>
    dsimp [Turing.TM2.stepAux, stmtPushBound]
    refine le_trans (ih _ _) ?_
    by_cases h : j = k
    · subst h
      simp only [Function.update_self, List.length_cons]
      omega
    · rw [Function.update_of_ne (Ne.symm h)]
      omega
  | peek _ _ q ih =>
    exact ih _ _
  | pop j _ q ih =>
    dsimp [Turing.TM2.stepAux, stmtPushBound]
    refine le_trans (ih _ _) ?_
    by_cases h : j = k
    · subst h
      simp only [Function.update_self]
      cases S j <;> simp
    · rw [Function.update_of_ne (Ne.symm h)]
  | load _ q ih =>
    exact ih _ _
  | branch c q₁ q₂ ih₁ ih₂ =>
    dsimp [Turing.TM2.stepAux, stmtPushBound]
    cases c v
    · exact le_trans (ih₂ _ _) (by omega)
    · exact le_trans (ih₁ _ _) (by omega)
  | goto _ => simp [Turing.TM2.stepAux, stmtPushBound]
  | halt => simp [Turing.TM2.stepAux, stmtPushBound]

/-- Maximum stack growth per `TM2.step` of a `FinTM2`. -/
noncomputable def maxPushPerStep (tm : Turing.FinTM2) : ℕ :=
  letI := tm.ΛFin
  Finset.univ.sup (fun l : tm.Λ => stmtPushBound (tm.m l))

private theorem iterate_flip_bind_none {α : Type*} (f : α → Option α) :
    ∀ n : ℕ, (flip bind f)^[n] none = none
  | 0 => rfl
  | n + 1 => by
    rw [Function.iterate_succ_apply]
    exact iterate_flip_bind_none f n

theorem tm2_steps_stk_length_le (tm : Turing.FinTM2) (k : tm.K) :
    ∀ (n : ℕ) (c₁ c₂ : tm.Cfg),
      (flip bind tm.step)^[n] (some c₁) = some c₂ →
      (c₂.stk k).length ≤ (c₁.stk k).length + n * maxPushPerStep tm
  | 0, c₁, c₂, h => by
    simp only [Function.iterate_zero_apply, Option.some.injEq] at h
    subst h
    simp
  | n + 1, c₁, c₂, h => by
    rw [Function.iterate_succ_apply] at h
    change (flip bind tm.step)^[n] (tm.step c₁) = some c₂ at h
    cases hstep : tm.step c₁ with
    | none =>
      rw [hstep, iterate_flip_bind_none] at h
      cases h
    | some cmid =>
      rw [hstep] at h
      have ih := tm2_steps_stk_length_le tm k n cmid c₂ h
      cases hl : c₁.l with
      | none =>
        have hc₁ : c₁ = ⟨none, c₁.var, c₁.stk⟩ := by cases c₁; simp only at hl; subst hl; rfl
        rw [hc₁] at hstep
        simp [FinTM2.step, Turing.TM2.step] at hstep
      | some l =>
        have hcmid : cmid = Turing.TM2.stepAux (tm.m l) c₁.var c₁.stk := by
          have hc₁ : c₁ = ⟨some l, c₁.var, c₁.stk⟩ := by cases c₁; simp only at hl; subst hl; rfl
          change Turing.TM2.step tm.m c₁ = some cmid at hstep
          rw [hc₁, Turing.TM2.step] at hstep
          exact (Option.some.inj hstep).symm
        have h1 := stepAux_stk_length_le (tm.m l) c₁.var c₁.stk k
        have hle : stmtPushBound (tm.m l) ≤ maxPushPerStep tm := by
          let _ := tm.ΛFin
          exact @Finset.le_sup ℕ tm.Λ _ _ Finset.univ (fun l' : tm.Λ => stmtPushBound (tm.m l')) l
            (@Finset.mem_univ _ tm.ΛFin l)
        rw [hcmid] at ih
        rw [Nat.succ_mul]
        omega

/-- Explicit polynomial upper bound on output length for any `PolyTimeTM`. -/
noncomputable def PolyTimeTM.lenPoly {f : List Bool → List Bool} (M : PolyTimeTM f) :
    Polynomial ℕ :=
  Polynomial.X + Polynomial.C (maxPushPerStep M.tm) * M.time

theorem PolyTimeTM.output_length_bound {f : List Bool → List Bool} (M : PolyTimeTM f) :
    ∀ x : List Bool, (f x).length ≤ M.lenPoly.eval x.length := by
  intro x
  obtain ⟨⟨steps, heval⟩, hle⟩ := M.outputs x
  have hstk := tm2_steps_stk_length_le M.tm M.tm.k₁ steps
    (Turing.initList M.tm (x.map M.inEquiv.invFun))
    (Turing.haltList M.tm ((f x).map M.outEquiv.invFun)) heval
  have hhalt : ((Turing.haltList M.tm ((f x).map M.outEquiv.invFun)).stk M.tm.k₁).length =
      (f x).length := by
    simp [Turing.haltList]
  have hinit : ((Turing.initList M.tm (x.map M.inEquiv.invFun)).stk M.tm.k₁).length ≤
      x.length := by
    dsimp [Turing.initList]
    by_cases hk : M.tm.k₁ = M.tm.k₀
    · rw [dif_pos hk]
      have hcast : ∀ {α β : Type} (h : α = β) (l : List α),
          (cast (congrArg List h) l).length = l.length := by
        rintro _ _ rfl _; rfl
      have hlen : (cast (congrArg List (congrArg M.tm.Γ hk.symm)) (x.map M.inEquiv.invFun)).length =
          x.length := by
        rw [hcast (congrArg M.tm.Γ hk.symm), List.length_map]
      simpa using hlen.le
    · rw [dif_neg hk]
      simp
  rw [hhalt] at hstk
  have hmul : steps * maxPushPerStep M.tm ≤ M.time.eval x.length * maxPushPerStep M.tm :=
    Nat.mul_le_mul_right _ hle
  simp only [PolyTimeTM.lenPoly, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_mul, Polynomial.eval_C]
  have hcomm : maxPushPerStep M.tm * M.time.eval x.length =
      M.time.eval x.length * maxPushPerStep M.tm := Nat.mul_comm _ _
  omega

theorem IsPolyTimeFn.output_length_bound {f : List Bool → List Bool} (hf : IsPolyTimeFn f) :
    ∃ p : Polynomial ℕ, ∀ x : List Bool, (f x).length ≤ p.eval x.length :=
  let ⟨M⟩ := hf
  ⟨M.lenPoly, M.output_length_bound⟩

end OutputBound

section SimulationAndProg

private def evalsToInTime_step {α : Type*} {f : α → Option α} {a b : α} (h : f a = some b) :
    StateTransition.EvalsToInTime f a (some b) 1 :=
  ⟨⟨1, by change Option.bind (some a) f = some b; exact h⟩, le_rfl⟩

private def evalsToInTime_mono {α : Type*} {f : α → Option α} {a : α} {b : Option α}
    {m₁ m₂ : ℕ} (hle : m₁ ≤ m₂) (h : StateTransition.EvalsToInTime f a b m₁) :
    StateTransition.EvalsToInTime f a b m₂ :=
  ⟨h.toEvalsTo, le_trans h.steps_le_m hle⟩

private def Spec.weakenPre {K : Type} [DecidableEq K] {Γ : K → Type} {σ : Type}
    {p : Prog K Γ σ} {pre₁ pre₂ : TMState K Γ σ → Prop}
    {post : TMState K Γ σ → TMState K Γ σ → Prop} {b : TMState K Γ σ → ℕ}
    (hp : Spec p pre₁ post b) (hpre : ∀ s, pre₂ s → pre₁ s) :
    Spec p pre₂ post b :=
  Spec.weaken hp hpre (fun _ _ _ h => h) (fun _ _ => le_rfl)

private def Spec.weakenTime {K : Type} [DecidableEq K] {Γ : K → Type} {σ : Type}
    {p : Prog K Γ σ} {pre : TMState K Γ σ → Prop}
    {post : TMState K Γ σ → TMState K Γ σ → Prop} {b₁ b₂ : TMState K Γ σ → ℕ}
    (hp : Spec p pre post b₁) (hb : ∀ s, pre s → b₁ s ≤ b₂ s) :
    Spec p pre post b₂ :=
  Spec.weaken hp (fun _ h => h) (fun _ _ _ h => h) hb

/-- Embedding of an arbitrary `Turing.FinTM2` inside a larger host `TM2` machine. -/
structure TM2Embed (tm : Turing.FinTM2) (KH ΛH σH Frame : Type) (ΓH : KH → Type) where
  embK : tm.K → KH
  embK_inj : Function.Injective embK
  eqΓ : ∀ k : tm.K, tm.Γ k ≃ ΓH (embK k)
  embΛ : tm.Λ → ΛH
  next : ΛH
  getVar : σH → tm.σ
  setVar : σH → tm.σ → σH
  frame : σH → Frame
  get_set : ∀ s v, getVar (setVar s v) = v
  frame_set : ∀ s v, frame (setVar s v) = frame s
  var_ext : ∀ s₁ s₂, frame s₁ = frame s₂ → getVar s₁ = getVar s₂ → s₁ = s₂

/-- Lift a `TM2.Stmt` along a `TM2Embed`, redirecting `halt` to `E.next`. -/
def TM2Embed.liftStmt {tm : Turing.FinTM2} {KH ΛH σH Frame : Type} {ΓH : KH → Type}
    (E : TM2Embed tm KH ΛH σH Frame ΓH) :
    Turing.TM2.Stmt tm.Γ tm.Λ tm.σ → Turing.TM2.Stmt ΓH ΛH σH
  | .push k f q => .push (E.embK k) (fun s => E.eqΓ k (f (E.getVar s))) (E.liftStmt q)
  | .peek k f q =>
      .peek (E.embK k) (fun s o => E.setVar s (f (E.getVar s) (o.map (E.eqΓ k).symm)))
        (E.liftStmt q)
  | .pop k f q =>
      .pop (E.embK k) (fun s o => E.setVar s (f (E.getVar s) (o.map (E.eqΓ k).symm)))
        (E.liftStmt q)
  | .load f q => .load (fun s => E.setVar s (f (E.getVar s))) (E.liftStmt q)
  | .branch c q₁ q₂ => .branch (fun s => c (E.getVar s)) (E.liftStmt q₁) (E.liftStmt q₂)
  | .goto f => .goto (fun s => E.embΛ (f (E.getVar s)))
  | .halt => .goto (fun _ => E.next)

/-- Simulation relation between an embedded `tm.Cfg` and a host `TM2.Cfg`. -/
structure TM2Embed.SimRel {tm : Turing.FinTM2} {KH ΛH σH Frame : Type} {ΓH : KH → Type}
    (E : TM2Embed tm KH ΛH σH Frame ΓH) (fr : Frame) (S_base : ∀ k, List (ΓH k))
    (c₁ : tm.Cfg) (cH : Turing.TM2.Cfg ΓH ΛH σH) : Prop where
  l_eq : cH.l = some (match c₁.l with | some l => E.embΛ l | none => E.next)
  frame_eq : E.frame cH.var = fr
  var_eq : E.getVar cH.var = c₁.var
  stk_emb : ∀ k : tm.K, cH.stk (E.embK k) = (c₁.stk k).map (E.eqΓ k)
  stk_other : ∀ kH : KH, (∀ k : tm.K, E.embK k ≠ kH) → cH.stk kH = S_base kH

theorem TM2Embed.stepAux_liftStmt {tm : Turing.FinTM2} {KH ΛH σH Frame : Type} {ΓH : KH → Type}
    [DecidableEq KH] (E : TM2Embed tm KH ΛH σH Frame ΓH)
    (q : Turing.TM2.Stmt tm.Γ tm.Λ tm.σ) (s : σH) (S : ∀ k, List (ΓH k))
    (S₁ : ∀ k, List (tm.Γ k)) (fr : Frame) (S_base : ∀ k, List (ΓH k))
    (hfr : E.frame s = fr)
    (hS : ∀ k : tm.K, S (E.embK k) = (S₁ k).map (E.eqΓ k))
    (hother : ∀ kH : KH, (∀ k : tm.K, E.embK k ≠ kH) → S kH = S_base kH) :
    E.SimRel fr S_base
      (Turing.TM2.stepAux q (E.getVar s) S₁)
      (Turing.TM2.stepAux (E.liftStmt q) s S) := by
  induction q generalizing s S S₁ with
  | push k f q ih =>
    dsimp [TM2Embed.liftStmt, Turing.TM2.stepAux]
    refine ih s _ _ hfr ?_ ?_
    · intro j
      by_cases hj : j = k
      · subst hj
        simp [Function.update_self, hS]
      · rw [Function.update_of_ne (fun h => hj (E.embK_inj h)), Function.update_of_ne hj, hS]
    · intro kH hkH
      rw [Function.update_of_ne (fun h => hkH k h.symm)]
      exact hother kH hkH
  | peek k f q ih =>
    dsimp [TM2Embed.liftStmt, Turing.TM2.stepAux]
    have hhead : (S (E.embK k)).head?.map (E.eqΓ k).symm = (S₁ k).head? := by
      rw [hS k, List.head?_map, Option.map_map]
      simp
    rw [hhead]
    have hih := ih (E.setVar s (f (E.getVar s) (S₁ k).head?)) S S₁
      (by rw [E.frame_set, hfr]) hS hother
    rwa [E.get_set] at hih
  | pop k f q ih =>
    dsimp [TM2Embed.liftStmt, Turing.TM2.stepAux]
    have hhead : (S (E.embK k)).head?.map (E.eqΓ k).symm = (S₁ k).head? := by
      rw [hS k, List.head?_map, Option.map_map]
      simp
    rw [hhead]
    have hih := ih (E.setVar s (f (E.getVar s) (S₁ k).head?))
      (Function.update S (E.embK k) (S (E.embK k)).tail)
      (Function.update S₁ k (S₁ k).tail)
      (by rw [E.frame_set, hfr])
      (fun j => by
        by_cases hj : j = k
        · subst hj
          rw [Function.update_self, Function.update_self, hS j, List.map_tail]
        · rw [Function.update_of_ne (fun h => hj (E.embK_inj h)), Function.update_of_ne hj, hS])
      (fun kH hkH => by
        rw [Function.update_of_ne (fun h => hkH k h.symm)]
        exact hother kH hkH)
    rwa [E.get_set] at hih
  | load f q ih =>
    dsimp [TM2Embed.liftStmt, Turing.TM2.stepAux]
    have hih := ih (E.setVar s (f (E.getVar s))) S S₁
      (by rw [E.frame_set, hfr]) hS hother
    rwa [E.get_set] at hih
  | branch c q₁ q₂ ih₁ ih₂ =>
    dsimp [TM2Embed.liftStmt, Turing.TM2.stepAux]
    cases c (E.getVar s)
    · exact ih₂ s S S₁ hfr hS hother
    · exact ih₁ s S S₁ hfr hS hother
  | goto f =>
    exact ⟨rfl, hfr, rfl, hS, hother⟩
  | halt =>
    exact ⟨rfl, hfr, rfl, hS, hother⟩

theorem TM2Embed.evals_sim {tm : Turing.FinTM2} {KH ΛH σH Frame : Type} {ΓH : KH → Type}
    [DecidableEq KH] (E : TM2Embed tm KH ΛH σH Frame ΓH)
    (mH : ΛH → Turing.TM2.Stmt ΓH ΛH σH)
    (hmH : ∀ l : tm.Λ, mH (E.embΛ l) = E.liftStmt (tm.m l))
    (fr : Frame) (S_base : ∀ k, List (ΓH k)) :
    ∀ (n : ℕ) (c₁ c₁' : tm.Cfg) (cH : Turing.TM2.Cfg ΓH ΛH σH),
      E.SimRel fr S_base c₁ cH →
      (flip bind tm.step)^[n] (some c₁) = some c₁' →
      ∃ cH' : Turing.TM2.Cfg ΓH ΛH σH,
        (flip bind (Turing.TM2.step mH))^[n] (some cH) = some cH' ∧
        E.SimRel fr S_base c₁' cH'
  | 0, c₁, c₁', cH, hrel, heval => by
    simp only [Function.iterate_zero_apply, Option.some.injEq] at heval
    subst heval
    exact ⟨cH, rfl, hrel⟩
  | n + 1, c₁, c₁', cH, hrel, heval => by
    rw [Function.iterate_succ_apply] at heval
    change (flip bind tm.step)^[n] (tm.step c₁) = some c₁' at heval
    cases hstep : tm.step c₁ with
    | none =>
      rw [hstep, iterate_flip_bind_none] at heval
      cases heval
    | some cmid =>
      rw [hstep] at heval
      cases hl : c₁.l with
      | none =>
        have hc₁ : c₁ = ⟨none, c₁.var, c₁.stk⟩ := by cases c₁; simp only at hl; subst hl; rfl
        change Turing.TM2.step tm.m c₁ = some cmid at hstep
        rw [hc₁, Turing.TM2.step] at hstep
        cases hstep
      | some l =>
        have hcmid : cmid = Turing.TM2.stepAux (tm.m l) c₁.var c₁.stk := by
          have hc₁ : c₁ = ⟨some l, c₁.var, c₁.stk⟩ := by cases c₁; simp only at hl; subst hl; rfl
          change Turing.TM2.step tm.m c₁ = some cmid at hstep
          rw [hc₁, Turing.TM2.step] at hstep
          exact (Option.some.inj hstep).symm
        have hlH : cH.l = some (E.embΛ l) := by simpa [hl] using hrel.l_eq
        have hcH_step : Turing.TM2.step mH cH =
            some (Turing.TM2.stepAux (E.liftStmt (tm.m l)) cH.var cH.stk) := by
          have hcH : cH = ⟨some (E.embΛ l), cH.var, cH.stk⟩ := by
            cases cH; simp only at hlH; subst hlH; rfl
          conv_lhs => rw [hcH]
          simp [Turing.TM2.step, hmH l]
        have hrel_mid : E.SimRel fr S_base cmid
            (Turing.TM2.stepAux (E.liftStmt (tm.m l)) cH.var cH.stk) := by
          rw [hcmid, ← hrel.var_eq]
          exact E.stepAux_liftStmt (tm.m l) cH.var cH.stk c₁.stk fr S_base
            hrel.frame_eq hrel.stk_emb hrel.stk_other
        obtain ⟨cH', heval', hrel'⟩ :=
          TM2Embed.evals_sim E mH hmH fr S_base n cmid c₁' _ hrel_mid heval
        refine ⟨cH', ?_, hrel'⟩
        rw [Function.iterate_succ_apply]
        change (flip bind (Turing.TM2.step mH))^[n] (Turing.TM2.step mH cH) = some cH'
        rw [hcH_step]
        exact heval'

/-- Result of executing an embedded `FinTM2` inside a host machine. -/
structure EmbedRunOut {tm : Turing.FinTM2} {KH ΛH σH Frame : Type} {ΓH : KH → Type}
    [DecidableEq KH]
    (E : TM2Embed tm KH ΛH σH Frame ΓH) (mH : ΛH → Turing.TM2.Stmt ΓH ΛH σH)
    (out : List (tm.Γ tm.k₁)) (T : ℕ) (s₀ : σH) (S₀ : ∀ k, List (ΓH k)) : Type where
  final : Turing.TM2.Cfg ΓH ΛH σH
  eval : StateTransition.EvalsToInTime (Turing.TM2.step mH)
    ⟨some (E.embΛ tm.main), s₀, S₀⟩ (some final) T
  l_eq : final.l = some E.next
  frame_eq : E.frame final.var = E.frame s₀
  var_eq : E.getVar final.var = tm.initialState
  stk_out : final.stk (E.embK tm.k₁) = out.map (E.eqΓ tm.k₁)
  stk_empty : ∀ k : tm.K, k ≠ tm.k₁ → final.stk (E.embK k) = []
  stk_other : ∀ kH : KH, (∀ k : tm.K, E.embK k ≠ kH) → final.stk kH = S₀ kH

/-- Execute an embedded `FinTM2` inside host machine `mH` from `embΛ tm.main` to `next`. -/
noncomputable def TM2Embed.run {tm : Turing.FinTM2} {KH ΛH σH Frame : Type} {ΓH : KH → Type}
    [DecidableEq KH] (E : TM2Embed tm KH ΛH σH Frame ΓH)
    (mH : ΛH → Turing.TM2.Stmt ΓH ΛH σH)
    (hmH : ∀ l : tm.Λ, mH (E.embΛ l) = E.liftStmt (tm.m l))
    (inp : List (tm.Γ tm.k₀)) (out : List (tm.Γ tm.k₁)) (T : ℕ)
    (hout : Turing.TM2OutputsInTime tm inp (some out) T)
    (s₀ : σH) (S₀ : ∀ k, List (ΓH k))
    (hs₀ : E.getVar s₀ = tm.initialState)
    (hS₀_in : S₀ (E.embK tm.k₀) = inp.map (E.eqΓ tm.k₀))
    (hS₀_empty : ∀ k : tm.K, k ≠ tm.k₀ → S₀ (E.embK k) = []) :
    EmbedRunOut E mH out T s₀ S₀ := by
  have hrel₀ : E.SimRel (E.frame s₀) S₀ (Turing.initList tm inp)
      ⟨some (E.embΛ tm.main), s₀, S₀⟩ := by
    refine ⟨rfl, rfl, hs₀, ?_, fun _ _ => rfl⟩
    intro k
    dsimp [Turing.initList]
    by_cases hk : k = tm.k₀
    · subst hk; simp [hS₀_in]
    · simp [hk, hS₀_empty k hk]
  have hex : ∃ cH' : Turing.TM2.Cfg ΓH ΛH σH,
      (flip bind (Turing.TM2.step mH))^[hout.steps]
        (some ⟨some (E.embΛ tm.main), s₀, S₀⟩) = some cH' ∧
      E.SimRel (E.frame s₀) S₀ (Turing.haltList tm out) cH' :=
    E.evals_sim mH hmH (E.frame s₀) S₀ hout.steps
      (Turing.initList tm inp) (Turing.haltList tm out)
      ⟨some (E.embΛ tm.main), s₀, S₀⟩ hrel₀ hout.evals_in_steps
  let cH' := Classical.choose hex
  have hcH' := Classical.choose_spec hex
  have hrel' := hcH'.2
  refine ⟨cH', ⟨⟨hout.steps, hcH'.1⟩, hout.steps_le_m⟩, ?_, hrel'.frame_eq, ?_, ?_, ?_, hrel'.stk_other⟩
  · simpa [cH', Turing.haltList] using hrel'.l_eq
  · simpa [cH', Turing.haltList] using hrel'.var_eq
  · have h1 := hrel'.stk_emb tm.k₁
    simp only [Turing.haltList, ↓reduceDIte] at h1
    exact h1
  · intro k hk
    have hk' := hrel'.stk_emb k
    dsimp [Turing.haltList] at hk'
    rw [dif_neg hk, List.map_nil] at hk'
    exact hk'

/-- Construct a `PolyTimeTM` directly from a `BoundedCodeFactors.Prog` and its `Spec`. -/
noncomputable def polyTimeTMOfProg {K : Type} [DecidableEq K] [Fintype K]
    (k₀ k₁ : K) (Γ : K → Type) [∀ k, Fintype (Γ k)]
    (inEquiv : Γ k₀ ≃ Bool) (outEquiv : Γ k₁ ≃ Bool)
    {σ : Type} [Fintype σ] (initVar : σ)
    (p : Prog K Γ σ) (f : List Bool → List Bool) (timePoly : Polynomial ℕ)
    (hspec : ∀ x : List Bool,
      Spec p
        (fun s => s.var = initVar ∧ s.stk k₀ = x.map inEquiv.invFun ∧
          ∀ k, k ≠ k₀ → s.stk k = [])
        (fun _ s' => s'.var = initVar ∧ s'.stk k₁ = (f x).map outEquiv.invFun ∧
          ∀ k, k ≠ k₁ → s'.stk k = [])
        (fun _ => timePoly.eval x.length)) :
    PolyTimeTM f where
  tm :=
    { K := K
      k₀ := k₀
      k₁ := k₁
      Γ := Γ
      Λ := Option p.Label
      main := some p.start
      σ := σ
      initialState := initVar
      m := fun l => match l with | none => .halt | some l' => p.compile some none l' }
  stkFin := inferInstance
  inEquiv := inEquiv
  outEquiv := outEquiv
  time := timePoly + 1
  outputs x := by
    let tm : Turing.FinTM2 :=
      { K := K, k₀ := k₀, k₁ := k₁, Γ := Γ, Λ := Option p.Label, main := some p.start,
        σ := σ, initialState := initVar,
        m := fun l => match l with | none => .halt | some l' => p.compile some none l' }
    let s₀ : TMState K Γ σ := ⟨(Turing.initList tm (x.map inEquiv.invFun)).var,
      (Turing.initList tm (x.map inEquiv.invFun)).stk⟩
    have hs₀ : s₀.var = initVar ∧ s₀.stk k₀ = x.map inEquiv.invFun ∧
        ∀ k, k ≠ k₀ → s₀.stk k = [] := by
      refine ⟨rfl, ?_, ?_⟩
      · simp [s₀, Turing.initList, tm]
      · intro k hk
        dsimp [s₀, Turing.initList]
        exact dif_neg hk
    have hcomp : Compiles tm.m p some none := fun _ => rfl
    obtain ⟨rf, ⟨hvar, hout, hother⟩, heval⟩ :=
      (hspec x).run tm.m some none hcomp s₀ hs₀
    have hstk : rf.stk = (Turing.haltList tm ((f x).map outEquiv.invFun)).stk := by
      funext k
      by_cases hk : k = k₁
      · subst hk
        simp [Turing.haltList, tm, hout]
      · dsimp [Turing.haltList]
        rw [dif_neg hk]
        exact hother k hk
    have hhalt : tm.step ⟨some none, rf.var, rf.stk⟩ =
        some (Turing.haltList tm ((f x).map outEquiv.invFun)) := by
      change Turing.TM2.step tm.m ⟨some none, rf.var, rf.stk⟩ = _
      simp only [Turing.TM2.step, Turing.TM2.stepAux, tm]
      congr 1
      change ({ l := none, var := rf.var, stk := rf.stk } : tm.Cfg) =
        { l := none, var := initVar,
          stk := (Turing.haltList tm ((f x).map outEquiv.invFun)).stk }
      rw [hvar, hstk]
    have htot := StateTransition.EvalsToInTime.trans tm.step
      (timePoly.eval x.length) 1
      (Turing.initList tm (x.map inEquiv.invFun))
      ⟨some none, rf.var, rf.stk⟩
      (some (Turing.haltList tm ((f x).map outEquiv.invFun)))
      heval (evalsToInTime_step hhalt)
    simp only [Polynomial.eval_add, Polynomial.eval_one]
    rw [Nat.add_comm]
    exact htot

/-- Specialization of `polyTimeTMOfProg` where all stacks hold `Bool`. -/
noncomputable def polyTimeTMOfBoolProg (n : ℕ) (k₀ k₁ : Fin n)
    {σ : Type} [Fintype σ] (initVar : σ)
    (p : Prog (Fin n) (fun _ => Bool) σ) (f : List Bool → List Bool) (timePoly : Polynomial ℕ)
    (hspec : ∀ x : List Bool,
      Spec p
        (fun s => s.var = initVar ∧ s.stk k₀ = x ∧ ∀ k, k ≠ k₀ → s.stk k = [])
        (fun _ s' => s'.var = initVar ∧ s'.stk k₁ = f x ∧ ∀ k, k ≠ k₁ → s'.stk k = [])
        (fun _ => timePoly.eval x.length)) :
    PolyTimeTM f :=
  polyTimeTMOfProg k₀ k₁ (fun _ => Bool) (Equiv.refl Bool) (Equiv.refl Bool)
    initVar p f timePoly (by
      intro x
      simpa [Equiv.invFun_as_coe] using hspec x)

/-- Accessor for a single `Option Bool` scratch field inside a finite register `σ`. -/
structure RegBoolAcc (σ Frame : Type) where
  get : σ → Option Bool
  set : σ → Option Bool → σ
  frame : σ → Frame
  get_set : ∀ s r, get (set s r) = r
  frame_set : ∀ s r, frame (set s r) = frame s
  ext : ∀ s₁ s₂, frame s₁ = frame s₂ → get s₁ = get s₂ → s₁ = s₂

/-- Generic `Prog` to pop all elements from stack `k`. -/
def clearStkProg {K : Type} (Γ : K → Type) {σ Frame : Type}
    (R : RegBoolAcc σ Frame) (k : K) : Prog K Γ σ :=
  .seq (.act (.peek k (fun s o => R.set s (o.map (fun _ => false)))))
    (.while (fun s => (R.get s).isSome)
      (.act (.seq (.pop k (fun s _ => s))
        (.peek k (fun s o => R.set s (o.map (fun _ => false)))))))

noncomputable def clearStkProg_spec {K : Type} [DecidableEq K] (Γ : K → Type) {σ Frame : Type}
    (R : RegBoolAcc σ Frame) (k : K) :
    Spec (clearStkProg Γ R k)
      (fun _ => True)
      (fun s s' =>
        s'.stk k = [] ∧
        (∀ j, j ≠ k → s'.stk j = s.stk j) ∧
        s'.var = R.set s.var none)
      (fun s => 2 + 2 * (s.stk k).length) := by
  let inv : TMState K Γ σ → Prop := fun s => R.get s.var = (s.stk k).head?.map (fun _ => false)
  let μ : TMState K Γ σ → ℕ := fun s => (s.stk k).length
  let bodyAct : Act K Γ σ :=
    .seq (.pop k (fun s _ => s)) (.peek k (fun s o => R.set s (o.map (fun _ => false))))
  let postLoop : TMState K Γ σ → TMState K Γ σ → Prop := fun s s' =>
    s'.stk k = [] ∧ (∀ j, j ≠ k → s'.stk j = s.stk j) ∧
    R.frame s'.var = R.frame s.var ∧ R.get s'.var = none
  refine Spec.weaken
    (Spec.seq
      (Spec.act (.peek k (fun s o => R.set s (o.map (fun _ => false)))))
      (Spec.while inv μ (fun s s' => s' = bodyAct.eval s) postLoop
        (fun _ => 1) (fun s => 1 + 2 * (s.stk k).length)
        (Spec.weaken (Spec.act bodyAct) (fun _ _ => trivial) (fun _ _ _ h => h) (fun _ _ => le_rfl))
        ?_ ?_)
      (fun s s₁ _ heq => by
        subst heq
        simp [inv, Act.eval, R.get_set])
      (fun s s₁ _ heq => by
        subst heq
        simp [Act.eval]
        omega))
    (fun _ h => h)
    (fun s s'' _ ⟨s₁, hs₁, hk, hother, hfr, hget⟩ => by
      subst hs₁
      refine ⟨hk, hother, R.ext _ _ ?_ ?_⟩
      · simpa [Act.eval, R.frame_set] using hfr
      · rw [hget, R.get_set])
    (fun _ _ => le_rfl)
  · intro s s' hinv hc heq
    subst heq
    cases hsk : s.stk k with
    | nil => simp [inv, hsk] at hinv; simp [hinv] at hc
    | cons a as =>
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp [inv, bodyAct, Act.eval, Function.update_self, hsk, R.get_set]
      · simp [μ, bodyAct, Act.eval, Function.update_self, hsk]
      · intro s'' ⟨hk, hother, hfr, hget⟩
        refine ⟨hk, fun j hj => ?_, ?_, hget⟩
        · exact (hother j hj).trans (by simp [bodyAct, Act.eval, Function.update_of_ne hj])
        · simpa [bodyAct, Act.eval, R.frame_set] using hfr
      · simp [bodyAct, Act.eval, Function.update_self, hsk]; omega
  · intro s hinv hc
    have hnone : R.get s.var = none := by
      cases h : R.get s.var <;> simp_all
    have hnil : s.stk k = [] := by
      dsimp [inv] at hinv
      rw [hnone] at hinv
      cases hsk : s.stk k <;> simp [hsk] at hinv
      rfl
    exact ⟨⟨hnil, fun _ _ => rfl, rfl, hnone⟩, by omega⟩

/-- Generic `Prog` to move elements from `src` to `dst` (reversing order) using `toBool`/`fromBool`. -/
def moveRevMapProg {K : Type} {Γ : K → Type} {σ Frame : Type}
    (R : RegBoolAcc σ Frame) (src dst : K)
    (toBool : Γ src → Bool) (fromBool : Bool → Γ dst) : Prog K Γ σ :=
  .seq (.act (.peek src (fun s o => R.set s (o.map toBool))))
    (.while (fun s => (R.get s).isSome)
      (.act (.seq (.pop src (fun s _ => s))
        (.seq (.push dst (fun s => fromBool ((R.get s).getD false)))
          (.peek src (fun s o => R.set s (o.map toBool)))))))

noncomputable def moveRevMapProg_spec {K : Type} [DecidableEq K] {Γ : K → Type} {σ Frame : Type}
    (R : RegBoolAcc σ Frame) (src dst : K) (hne : src ≠ dst)
    (toBool : Γ src → Bool) (fromBool : Bool → Γ dst) :
    Spec (moveRevMapProg R src dst toBool fromBool)
      (fun _ => True)
      (fun s s' =>
        s'.stk src = [] ∧
        s'.stk dst = (s.stk src).reverse.map (fun a => fromBool (toBool a)) ++ s.stk dst ∧
        (∀ j, j ≠ src → j ≠ dst → s'.stk j = s.stk j) ∧
        s'.var = R.set s.var none)
      (fun s => 2 + 2 * (s.stk src).length) := by
  let f := fun a => fromBool (toBool a)
  let inv : TMState K Γ σ → Prop := fun s => R.get s.var = (s.stk src).head?.map toBool
  let μ : TMState K Γ σ → ℕ := fun s => (s.stk src).length
  let bodyAct : Act K Γ σ :=
    .seq (.pop src (fun s _ => s))
      (.seq (.push dst (fun s => fromBool ((R.get s).getD false)))
        (.peek src (fun s o => R.set s (o.map toBool))))
  let postLoop : TMState K Γ σ → TMState K Γ σ → Prop := fun s s' =>
    s'.stk src = [] ∧
    s'.stk dst = (s.stk src).reverse.map f ++ s.stk dst ∧
    (∀ j, j ≠ src → j ≠ dst → s'.stk j = s.stk j) ∧
    R.frame s'.var = R.frame s.var ∧ R.get s'.var = none
  refine Spec.weaken
    (Spec.seq
      (Spec.act (.peek src (fun s o => R.set s (o.map toBool))))
      (Spec.while inv μ (fun s s' => s' = bodyAct.eval s) postLoop
        (fun _ => 1) (fun s => 1 + 2 * (s.stk src).length)
        (Spec.weaken (Spec.act bodyAct) (fun _ _ => trivial) (fun _ _ _ h => h) (fun _ _ => le_rfl))
        ?_ ?_)
      (fun s s₁ _ heq => by subst heq; simp [inv, Act.eval, R.get_set])
      (fun s s₁ _ heq => by subst heq; simp [Act.eval]; omega))
    (fun _ h => h)
    (fun s s'' _ ⟨s₁, hs₁, hsrc, hdst, hother, hfr, hget⟩ => by
      subst hs₁
      refine ⟨hsrc, hdst, hother, R.ext _ _ ?_ ?_⟩
      · simpa [Act.eval, R.frame_set] using hfr
      · rw [hget, R.get_set])
    (fun _ _ => le_rfl)
  · intro s s' hinv hc heq
    subst heq
    cases hsk : s.stk src with
    | nil => simp [inv, hsk] at hinv; simp [hinv] at hc
    | cons a as =>
      have hgeta : R.get s.var = some (toBool a) := by simpa [inv, hsk] using hinv
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp [inv, bodyAct, Act.eval, Function.update_of_ne hne, Function.update_self, hsk,
          R.get_set]
      · simp [μ, bodyAct, Act.eval, Function.update_of_ne hne, Function.update_self, hsk]
      · intro s'' ⟨hsrc, hdst, hother, hfr, hget⟩
        refine ⟨hsrc, ?_, fun j hj1 hj2 => ?_, ?_, hget⟩
        · rw [hdst]
          simp [bodyAct, Act.eval, Function.update_of_ne hne, Function.update_of_ne hne.symm,
            Function.update_self, hsk, hgeta, f, List.append_assoc]
        · exact (hother j hj1 hj2).trans
            (by simp [bodyAct, Act.eval, Function.update_of_ne hj2, Function.update_of_ne hj1])
        · simpa [bodyAct, Act.eval, R.frame_set] using hfr
      · simp [bodyAct, Act.eval, Function.update_of_ne hne, Function.update_self, hsk]
        omega
  · intro s hinv hc
    have hnone : R.get s.var = none := by
      cases h : R.get s.var <;> simp_all
    have hnil : s.stk src = [] := by
      dsimp [inv] at hinv
      rw [hnone] at hinv
      cases hsk : s.stk src <;> simp [hsk] at hinv
      rfl
    exact ⟨⟨hnil, by simp [hnil], fun _ _ _ => rfl, rfl, hnone⟩, by omega⟩

/-- Generic `Prog` to pop from `src` and push mapped elements onto both `dst1` and `dst2`. -/
def moveRevForkProg {K : Type} {Γ : K → Type} {σ Frame : Type}
    (R : RegBoolAcc σ Frame) (src dst1 dst2 : K)
    (toBool : Γ src → Bool) (fromBool1 : Bool → Γ dst1) (fromBool2 : Bool → Γ dst2) :
    Prog K Γ σ :=
  .seq (.act (.peek src (fun s o => R.set s (o.map toBool))))
    (.while (fun s => (R.get s).isSome)
      (.act (.seq (.pop src (fun s _ => s))
        (.seq (.push dst1 (fun s => fromBool1 ((R.get s).getD false)))
          (.seq (.push dst2 (fun s => fromBool2 ((R.get s).getD false)))
            (.peek src (fun s o => R.set s (o.map toBool))))))))

noncomputable def moveRevForkProg_spec {K : Type} [DecidableEq K] {Γ : K → Type} {σ Frame : Type}
    (R : RegBoolAcc σ Frame) (src dst1 dst2 : K)
    (hne1 : src ≠ dst1) (hne2 : src ≠ dst2) (hne12 : dst1 ≠ dst2)
    (toBool : Γ src → Bool) (fromBool1 : Bool → Γ dst1) (fromBool2 : Bool → Γ dst2) :
    Spec (moveRevForkProg R src dst1 dst2 toBool fromBool1 fromBool2)
      (fun _ => True)
      (fun s s' =>
        s'.stk src = [] ∧
        s'.stk dst1 = (s.stk src).reverse.map (fun a => fromBool1 (toBool a)) ++ s.stk dst1 ∧
        s'.stk dst2 = (s.stk src).reverse.map (fun a => fromBool2 (toBool a)) ++ s.stk dst2 ∧
        (∀ j, j ≠ src → j ≠ dst1 → j ≠ dst2 → s'.stk j = s.stk j) ∧
        s'.var = R.set s.var none)
      (fun s => 2 + 2 * (s.stk src).length) := by
  let f1 := fun a => fromBool1 (toBool a)
  let f2 := fun a => fromBool2 (toBool a)
  let inv : TMState K Γ σ → Prop := fun s => R.get s.var = (s.stk src).head?.map toBool
  let μ : TMState K Γ σ → ℕ := fun s => (s.stk src).length
  let bodyAct : Act K Γ σ :=
    .seq (.pop src (fun s _ => s))
      (.seq (.push dst1 (fun s => fromBool1 ((R.get s).getD false)))
        (.seq (.push dst2 (fun s => fromBool2 ((R.get s).getD false)))
          (.peek src (fun s o => R.set s (o.map toBool)))))
  let postLoop : TMState K Γ σ → TMState K Γ σ → Prop := fun s s' =>
    s'.stk src = [] ∧
    s'.stk dst1 = (s.stk src).reverse.map f1 ++ s.stk dst1 ∧
    s'.stk dst2 = (s.stk src).reverse.map f2 ++ s.stk dst2 ∧
    (∀ j, j ≠ src → j ≠ dst1 → j ≠ dst2 → s'.stk j = s.stk j) ∧
    R.frame s'.var = R.frame s.var ∧ R.get s'.var = none
  refine Spec.weaken
    (Spec.seq
      (Spec.act (.peek src (fun s o => R.set s (o.map toBool))))
      (Spec.while inv μ (fun s s' => s' = bodyAct.eval s) postLoop
        (fun _ => 1) (fun s => 1 + 2 * (s.stk src).length)
        (Spec.weaken (Spec.act bodyAct) (fun _ _ => trivial) (fun _ _ _ h => h) (fun _ _ => le_rfl))
        ?_ ?_)
      (fun s s₁ _ heq => by subst heq; simp [inv, Act.eval, R.get_set])
      (fun s s₁ _ heq => by subst heq; simp [Act.eval]; omega))
    (fun _ h => h)
    (fun s s'' _ ⟨s₁, hs₁, hsrc, hd1, hd2, hother, hfr, hget⟩ => by
      subst hs₁
      refine ⟨hsrc, hd1, hd2, hother, R.ext _ _ ?_ ?_⟩
      · simpa [Act.eval, R.frame_set] using hfr
      · rw [hget, R.get_set])
    (fun _ _ => le_rfl)
  · intro s s' hinv hc heq
    subst heq
    cases hsk : s.stk src with
    | nil => simp [inv, hsk] at hinv; simp [hinv] at hc
    | cons a as =>
      have hgeta : R.get s.var = some (toBool a) := by simpa [inv, hsk] using hinv
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp [inv, bodyAct, Act.eval, Function.update_of_ne hne1, Function.update_of_ne hne2,
          Function.update_self, hsk, R.get_set]
      · simp [μ, bodyAct, Act.eval, Function.update_of_ne hne1, Function.update_of_ne hne2,
          Function.update_self, hsk]
      · intro s'' ⟨hsrc, hd1, hd2, hother, hfr, hget⟩
        refine ⟨hsrc, ?_, ?_, fun j hj1 hj2 hj3 => ?_, ?_, hget⟩
        · rw [hd1]
          simp [bodyAct, Act.eval, Function.update_of_ne hne1.symm,
            Function.update_of_ne hne12.symm, Function.update_of_ne hne1,
            Function.update_of_ne hne2, Function.update_of_ne hne12,
            Function.update_self, hsk, hgeta, f1, List.append_assoc]
        · rw [hd2]
          simp [bodyAct, Act.eval, Function.update_of_ne hne2.symm,
            Function.update_of_ne hne12.symm, Function.update_of_ne hne1,
            Function.update_of_ne hne2, Function.update_self, hsk, hgeta, f2, List.append_assoc]
        · exact (hother j hj1 hj2 hj3).trans
            (by simp [bodyAct, Act.eval, Function.update_of_ne hj3, Function.update_of_ne hj2,
              Function.update_of_ne hj1])
        · simpa [bodyAct, Act.eval, R.frame_set] using hfr
      · simp [bodyAct, Act.eval, Function.update_of_ne hne1, Function.update_of_ne hne2,
          Function.update_self, hsk]
        omega
  · intro s hinv hc
    have hnone : R.get s.var = none := by
      cases h : R.get s.var <;> simp_all
    have hnil : s.stk src = [] := by
      dsimp [inv] at hinv
      rw [hnone] at hinv
      cases hsk : s.stk src <;> simp [hsk] at hinv
      rfl
    exact ⟨⟨hnil, by simp [hnil], by simp [hnil], fun _ _ _ _ => rfl, rfl, hnone⟩, by omega⟩

/-- Non-destructively copy `src` onto `dst` using scratch `buf` (`buf` initially empty). -/
def copyStkProg {K : Type} {Γ : K → Type} {σ Frame : Type}
    (R : RegBoolAcc σ Frame) (src dst buf : K)
    (toBoolSrc : Γ src → Bool) (fromBoolSrc : Bool → Γ src)
    (fromBoolDst : Bool → Γ dst) (toBoolBuf : Γ buf → Bool) (fromBoolBuf : Bool → Γ buf) :
    Prog K Γ σ :=
  .seq (moveRevMapProg R src buf toBoolSrc fromBoolBuf)
    (moveRevForkProg R buf src dst toBoolBuf fromBoolSrc fromBoolDst)

noncomputable def copyStkProg_spec {K : Type} [DecidableEq K] {Γ : K → Type} {σ Frame : Type}
    (R : RegBoolAcc σ Frame) (src dst buf : K)
    (hne1 : src ≠ dst) (hne2 : src ≠ buf) (hne3 : dst ≠ buf)
    (toBoolSrc : Γ src → Bool) (fromBoolSrc : Bool → Γ src)
    (fromBoolDst : Bool → Γ dst) (toBoolBuf : Γ buf → Bool) (fromBoolBuf : Bool → Γ buf)
    (hsrc_id : ∀ a, fromBoolSrc (toBoolSrc a) = a)
    (hbuf_id : ∀ b, toBoolBuf (fromBoolBuf b) = b) :
    Spec (copyStkProg R src dst buf toBoolSrc fromBoolSrc fromBoolDst toBoolBuf fromBoolBuf)
      (fun s => s.stk buf = [] ∧ s.stk dst = [])
      (fun s s' =>
        s'.stk src = s.stk src ∧
        s'.stk dst = (s.stk src).map (fun a => fromBoolDst (toBoolSrc a)) ∧
        s'.stk buf = [] ∧
        (∀ j, j ≠ src → j ≠ dst → j ≠ buf → s'.stk j = s.stk j) ∧
        s'.var = R.set s.var none)
      (fun s => 4 + 4 * (s.stk src).length) := by
  refine Spec.weaken
    (Spec.seq
      (Spec.weaken (moveRevMapProg_spec R src buf hne2 toBoolSrc fromBoolBuf)
        (fun _ _ => trivial) (fun _ _ _ h => h) (fun _ _ => le_rfl))
      (moveRevForkProg_spec R buf src dst hne2.symm hne3.symm hne1 toBoolBuf fromBoolSrc fromBoolDst)
      (fun _ _ _ _ => trivial)
      (fun s s₁ ⟨hbuf0, _⟩ ⟨_, hbuf, _, _⟩ => by
        rw [hbuf, hbuf0]
        simp only [List.append_nil, List.length_map, List.length_reverse]
        omega))
    (fun _ h => h)
    (fun s s' ⟨hbuf0, hdst0⟩ ⟨s₁, ⟨hsrc1, hbuf1, hother1, hvar1⟩,
        hbuf', hsrc', hdst', hother2, hvar2⟩ => by
      have hsrc_eq : s'.stk src = s.stk src := by
        rw [hsrc', hbuf1, hbuf0, List.append_nil, hsrc1, List.append_nil,
          ← List.map_reverse, List.reverse_reverse, List.map_map]
        have hcomp : ((fun a => fromBoolSrc (toBoolBuf a)) ∘ (fun a => fromBoolBuf (toBoolSrc a))) =
            id := by
          funext a; simp [hbuf_id, hsrc_id]
        simp [hcomp]
      have hdst_eq : s'.stk dst = (s.stk src).map (fun a => fromBoolDst (toBoolSrc a)) := by
        rw [hdst', hbuf1, hbuf0, List.append_nil, hother1 dst hne1.symm hne3, hdst0, List.append_nil,
          ← List.map_reverse, List.reverse_reverse, List.map_map]
        congr 1; funext a; simp [hbuf_id]
      refine ⟨hsrc_eq, hdst_eq, hbuf', fun j hj1 hj2 hj3 => ?_, ?_⟩
      · rw [hother2 j hj3 hj1 hj2, hother1 j hj1 hj3]
      · rw [hvar2, hvar1]
        exact R.ext _ _ (by simp [R.frame_set]) (by simp [R.get_set]))
    (fun _ _ => le_rfl)

/-- Helper loop for `encodePair`: pops `b` from `buf` and pushes `true`, `b` onto `out`. -/
def pushTaggedLoopProg {K : Type} {Γ : K → Type} {σ Frame : Type}
    (R : RegBoolAcc σ Frame) (buf out : K)
    (toBoolBuf : Γ buf → Bool) (fromBoolOut : Bool → Γ out) : Prog K Γ σ :=
  .seq (.act (.peek buf (fun s o => R.set s (o.map toBoolBuf))))
    (.while (fun s => (R.get s).isSome)
      (.act (.seq (.pop buf (fun s _ => s))
        (.seq (.push out (fun s => fromBoolOut ((R.get s).getD false)))
          (.seq (.push out (fun _ => fromBoolOut true))
            (.peek buf (fun s o => R.set s (o.map toBoolBuf))))))))

noncomputable def pushTaggedLoopProg_spec {K : Type} [DecidableEq K] {Γ : K → Type} {σ Frame : Type}
    (R : RegBoolAcc σ Frame) (buf out : K) (hne : buf ≠ out)
    (toBoolBuf : Γ buf → Bool) (fromBoolOut : Bool → Γ out) :
    Spec (pushTaggedLoopProg R buf out toBoolBuf fromBoolOut)
      (fun _ => True)
      (fun s s' =>
        s'.stk buf = [] ∧
        s'.stk out = ((s.stk buf).reverse.flatMap
          (fun a => [fromBoolOut true, fromBoolOut (toBoolBuf a)])) ++ s.stk out ∧
        (∀ j, j ≠ buf → j ≠ out → s'.stk j = s.stk j) ∧
        s'.var = R.set s.var none)
      (fun s => 2 + 2 * (s.stk buf).length) := by
  let inv : TMState K Γ σ → Prop := fun s => R.get s.var = (s.stk buf).head?.map toBoolBuf
  let μ : TMState K Γ σ → ℕ := fun s => (s.stk buf).length
  let bodyAct : Act K Γ σ :=
    .seq (.pop buf (fun s _ => s))
      (.seq (.push out (fun s => fromBoolOut ((R.get s).getD false)))
        (.seq (.push out (fun _ => fromBoolOut true))
          (.peek buf (fun s o => R.set s (o.map toBoolBuf)))))
  let postLoop : TMState K Γ σ → TMState K Γ σ → Prop := fun s s' =>
    s'.stk buf = [] ∧
    s'.stk out = ((s.stk buf).reverse.flatMap
      (fun a => [fromBoolOut true, fromBoolOut (toBoolBuf a)])) ++ s.stk out ∧
    (∀ j, j ≠ buf → j ≠ out → s'.stk j = s.stk j) ∧
    R.frame s'.var = R.frame s.var ∧ R.get s'.var = none
  refine Spec.weaken
    (Spec.seq
      (Spec.act (.peek buf (fun s o => R.set s (o.map toBoolBuf))))
      (Spec.while inv μ (fun s s' => s' = bodyAct.eval s) postLoop
        (fun _ => 1) (fun s => 1 + 2 * (s.stk buf).length)
        (Spec.weaken (Spec.act bodyAct) (fun _ _ => trivial) (fun _ _ _ h => h) (fun _ _ => le_rfl))
        ?_ ?_)
      (fun s s₁ _ heq => by subst heq; simp [inv, Act.eval, R.get_set])
      (fun s s₁ _ heq => by subst heq; simp [Act.eval]; omega))
    (fun _ h => h)
    (fun s s'' _ ⟨s₁, hs₁, hbuf, hout, hother, hfr, hget⟩ => by
      subst hs₁
      refine ⟨hbuf, hout, hother, R.ext _ _ ?_ ?_⟩
      · simpa [Act.eval, R.frame_set] using hfr
      · rw [hget, R.get_set])
    (fun _ _ => le_rfl)
  · intro s s' hinv hc heq
    subst heq
    cases hsk : s.stk buf with
    | nil => simp [inv, hsk] at hinv; simp [hinv] at hc
    | cons a as =>
      have hgeta : R.get s.var = some (toBoolBuf a) := by simpa [inv, hsk] using hinv
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp [inv, bodyAct, Act.eval, Function.update_of_ne hne, Function.update_self, hsk,
          R.get_set]
      · simp [μ, bodyAct, Act.eval, Function.update_of_ne hne, Function.update_self, hsk]
      · intro s'' ⟨hbuf, hout, hother, hfr, hget⟩
        refine ⟨hbuf, ?_, fun j hj1 hj2 => ?_, ?_, hget⟩
        · rw [hout]
          simp [bodyAct, Act.eval, Function.update_of_ne hne, Function.update_of_ne hne.symm,
            Function.update_self, hsk, hgeta, List.append_assoc]
        · exact (hother j hj1 hj2).trans
            (by simp [bodyAct, Act.eval, Function.update_of_ne hj2, Function.update_of_ne hj1])
        · simpa [bodyAct, Act.eval, R.frame_set] using hfr
      · simp [bodyAct, Act.eval, Function.update_of_ne hne, Function.update_self, hsk]
        omega
  · intro s hinv hc
    have hnone : R.get s.var = none := by
      cases h : R.get s.var <;> simp_all
    have hnil : s.stk buf = [] := by
      dsimp [inv] at hinv
      rw [hnone] at hinv
      cases hsk : s.stk buf <;> simp [hsk] at hinv
      rfl
    exact ⟨⟨hnil, by simp [hnil], fun _ _ _ => rfl, rfl, hnone⟩, by omega⟩

end SimulationAndProg

section Combinators

/-- `id` is polynomial-time computable. -/
noncomputable def PolyTimeTM.id : PolyTimeTM (fun x => x) where
  tm := Turing.idComputer Bool
  stkFin := fun _ => inferInstanceAs (Fintype Bool)
  inEquiv := Equiv.refl Bool
  outEquiv := Equiv.refl Bool
  time := 1
  outputs x :=
    { steps := 1
      evals_in_steps := by
        dsimp [Turing.idComputer, Turing.initList, Turing.haltList, FinTM2.step]
        congr 2
      steps_le_m := by simp }

theorem IsPolyTimeFn.id : IsPolyTimeFn (fun x => x) :=
  ⟨PolyTimeTM.id⟩

/-- Atomic action pushing a constant list onto stack `k` in a single `TM2.step`. -/
def Act.pushList {K : Type} {Γ : K → Type} {σ : Type} (k : K) :
    List (Γ k) → Act K Γ σ
  | [] => .nop
  | b :: bs => .seq (Act.pushList k bs) (.push k (fun _ => b))

theorem Act.eval_pushList {K : Type} [DecidableEq K] {Γ : K → Type} {σ : Type}
    (k : K) (c : List (Γ k)) (s : TMState K Γ σ) :
    (Act.pushList k c).eval s =
      ⟨s.var, Function.update s.stk k (c ++ s.stk k)⟩ := by
  induction c generalizing s with
  | nil =>
    cases s
    simp only [Act.pushList, Act.eval, List.nil_append, TMState.mk.injEq, true_and]
    funext j
    simp
  | cons b bs ih =>
    simp only [Act.pushList, Act.eval, ih, Function.update_self, Function.update_idem,
      List.cons_append]

private def unitRegAcc : RegBoolAcc (Option Bool) Unit where
  get r := r
  set _ o := o
  frame _ := ()
  get_set _ _ := rfl
  frame_set _ _ := rfl
  ext _ _ _ h := h

/-- Constant functions `fun _ => c` are polynomial-time computable. -/
noncomputable def PolyTimeTM.const (c : List Bool) : PolyTimeTM (fun _ => c) :=
  polyTimeTMOfBoolProg 1 0 0 (none : Option Bool)
    (.seq (clearStkProg (fun _ => Bool) unitRegAcc 0) (.act (Act.pushList 0 c)))
    (fun _ => c) (2 * Polynomial.X + 3)
    (fun x => by
      let actPush : Act (Fin 1) (fun _ => Bool) (Option Bool) := Act.pushList 0 c
      refine Spec.weaken
        (Spec.seq
          (Spec.weakenPre (clearStkProg_spec (fun _ => Bool) unitRegAcc 0) (fun _ _ => trivial))
          (Spec.act actPush)
          (fun _ _ _ _ => trivial)
          (fun s _ ⟨_, hs₀, _⟩ => by
            rw [hs₀]
            simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
              Polynomial.eval_X]
            omega))
        (fun _ h => h)
        (fun _ s' _ ⟨s₁, ⟨hclr, _, hvar1⟩, hs'⟩ => by
          subst hs'
          rw [Act.eval_pushList]
          refine ⟨hvar1, ?_, fun k hk => False.elim (hk (Subsingleton.elim k 0))⟩
          simp [Function.update_self, hclr])
        (fun _ _ => le_rfl))

theorem IsPolyTimeFn.const (c : List Bool) : IsPolyTimeFn (fun _ => c) :=
  ⟨PolyTimeTM.const c⟩

private def prodRegAcc {α β : Type} : RegBoolAcc (α × β × Option Bool) (α × β) where
  get r := r.2.2
  set r o := (r.1, r.2.1, o)
  frame r := (r.1, r.2.1)
  get_set _ _ := rfl
  frame_set _ _ := rfl
  ext s₁ s₂ hf hg := by
    rcases s₁ with ⟨a₁, b₁, c₁⟩
    rcases s₂ with ⟨a₂, b₂, c₂⟩
    simp only [Prod.mk.injEq] at hf
    rcases hf with ⟨rfl, rfl⟩
    dsimp at hg
    subst hg
    rfl

private def pairDecAcc : RegBoolAcc (Bool × Bool × Option Bool) (Bool × Bool) := prodRegAcc

private def pairDecStepAct : Act (Fin 3) (fun _ => Bool) (Bool × Bool × Option Bool) :=
  .seq
    (.pop 0 (fun _ o => match o with
      | some true => (true, false, some true)
      | some false => (false, true, none)
      | none => (false, false, none)))
    (.ite (fun r => r.2.2 == some true)
      (.pop 0 (fun _ o => match o with
        | some b => (true, false, some b)
        | none => (false, false, none)))
      .nop)

private def pairFstStepAct : Act (Fin 3) (fun _ => Bool) (Bool × Bool × Option Bool) :=
  .seq pairDecStepAct
    (.ite (fun r => r.1) (.push 2 (fun r => r.2.2.getD false)) .nop)

private def pairFstProg : Prog (Fin 3) (fun _ => Bool) (Bool × Bool × Option Bool) :=
  .seq (.act (.load (fun _ => (true, false, none))))
    (.seq (.while (fun r => r.1) (.act pairFstStepAct))
      (.seq (clearStkProg (fun _ => Bool) pairDecAcc 0)
        (.seq (.ite (fun r => r.2.1)
            (moveRevMapProg pairDecAcc 2 1 _root_.id _root_.id)
            (clearStkProg (fun _ => Bool) pairDecAcc 2))
          (.act (.load (fun _ => (false, false, none)))))))

private def pairSndProg : Prog (Fin 3) (fun _ => Bool) (Bool × Bool × Option Bool) :=
  .seq (.act (.load (fun _ => (true, false, none))))
    (.seq (.while (fun r => r.1) (.act pairDecStepAct))
      (.seq (.ite (fun r => r.2.1)
            (.seq (moveRevMapProg pairDecAcc 0 2 _root_.id _root_.id)
              (moveRevMapProg pairDecAcc 2 1 _root_.id _root_.id))
            (clearStkProg (fun _ => Bool) pairDecAcc 0))
          (.act (.load (fun _ => (false, false, none))))))

private theorem pairDecStep_cases (ok : Bool) (opt : Option Bool) (stk : Fin 3 → List Bool) :
    (∃ b rest, stk 0 = true :: b :: rest ∧
      pairDecStepAct.eval ⟨(true, ok, opt), stk⟩ =
        ⟨(true, false, some b), Function.update stk 0 rest⟩) ∨
    (stk 0 = [true] ∧
      pairDecStepAct.eval ⟨(true, ok, opt), stk⟩ =
        ⟨(false, false, none), Function.update stk 0 []⟩) ∨
    (∃ rest, stk 0 = false :: rest ∧
      pairDecStepAct.eval ⟨(true, ok, opt), stk⟩ =
        ⟨(false, true, none), Function.update stk 0 rest⟩) ∨
    (stk 0 = [] ∧
      pairDecStepAct.eval ⟨(true, ok, opt), stk⟩ =
        ⟨(false, false, none), Function.update stk 0 []⟩) := by
  cases h0 : stk 0 with
  | nil =>
    right; right; right
    refine ⟨rfl, ?_⟩
    simp [pairDecStepAct, Act.eval, h0]
  | cons b₁ xs =>
    cases b₁ with
    | false =>
      right; right; left
      refine ⟨xs, rfl, ?_⟩
      simp [pairDecStepAct, Act.eval, h0]
    | true =>
      cases xs with
      | nil =>
        right; left
        refine ⟨rfl, ?_⟩
        simp [pairDecStepAct, Act.eval, h0, Function.update_idem]
      | cons b₂ rest =>
        left
        refine ⟨b₂, rest, rfl, ?_⟩
        simp [pairDecStepAct, Act.eval, h0, Function.update_idem]

private noncomputable def pairFstLoop_spec (z : List Bool) :
    Spec (.while (fun r => r.1) (.act pairFstStepAct))
      (fun s =>
        (if s.var.1 then decodePairAux (s.stk 2) (s.stk 0) = decodePair z
         else if s.var.2.1 then decodePair z = some ((s.stk 2).reverse, s.stk 0)
         else decodePair z = none) ∧
        s.stk 1 = [] ∧
        (s.stk 2).length + (s.stk 0).length ≤ z.length)
      (fun _ s' =>
        s'.stk 1 = [] ∧
        (if s'.var.2.1 then decodePair z = some ((s'.stk 2).reverse, s'.stk 0)
         else decodePair z = none) ∧
        (s'.stk 2).length + (s'.stk 0).length ≤ z.length ∧
        s'.var.1 = false)
      (fun s => 1 + 2 * ((s.stk 0).length + if s.var.1 then 1 else 0)) := by
  let inv : TMState (Fin 3) (fun _ => Bool) (Bool × Bool × Option Bool) → Prop := fun s =>
    (if s.var.1 then decodePairAux (s.stk 2) (s.stk 0) = decodePair z
     else if s.var.2.1 then decodePair z = some ((s.stk 2).reverse, s.stk 0)
     else decodePair z = none) ∧
    s.stk 1 = [] ∧
    (s.stk 2).length + (s.stk 0).length ≤ z.length
  let μ : TMState (Fin 3) (fun _ => Bool) (Bool × Bool × Option Bool) → ℕ :=
    fun s => (s.stk 0).length + if s.var.1 then 1 else 0
  let postLoop : TMState (Fin 3) (fun _ => Bool) (Bool × Bool × Option Bool) →
      TMState (Fin 3) (fun _ => Bool) (Bool × Bool × Option Bool) → Prop := fun _ s' =>
    s'.stk 1 = [] ∧
    (if s'.var.2.1 then decodePair z = some ((s'.stk 2).reverse, s'.stk 0)
     else decodePair z = none) ∧
    (s'.stk 2).length + (s'.stk 0).length ≤ z.length ∧
    s'.var.1 = false
  refine Spec.while inv μ (fun s s' => s' = pairFstStepAct.eval s) postLoop
    (fun _ => 1) (fun s => 1 + 2 * μ s)
    (Spec.weakenPre (Spec.act pairFstStepAct) (fun _ _ => trivial))
    ?_ ?_
  · intro s s' ⟨hdec, h1, hlen⟩ hc heq
    subst heq
    have hsvar : s.var = (true, s.var.2.1, s.var.2.2) := by
      rcases h : s.var with ⟨c, ok, opt⟩
      rw [h] at hc
      dsimp at hc
      subst hc
      rfl
    have hdec' : decodePairAux (s.stk 2) (s.stk 0) = decodePair z := by
      simpa [hc] using hdec
    have hs_eq : s = ⟨(true, s.var.2.1, s.var.2.2), s.stk⟩ := by
      cases s; simp only at hsvar; rw [← hsvar]
    rcases pairDecStep_cases s.var.2.1 s.var.2.2 s.stk with
      ⟨b, rest, h0, hstep⟩ | ⟨h0, hstep⟩ | ⟨rest, h0, hstep⟩ | ⟨h0, hstep⟩
    · have heval : pairFstStepAct.eval s =
          ⟨(true, false, some b), Function.update (Function.update s.stk 0 rest) 2 (b :: s.stk 2)⟩ := by
        conv_lhs => rw [hs_eq]
        simp [pairFstStepAct, Act.eval, hstep]
      have hμlt : μ (pairFstStepAct.eval s) < μ s := by
        dsimp only [μ]; rw [heval]
        simp only [Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2), Function.update_self, h0,
          hc, List.length_cons, ↓reduceIte]
        omega
      refine ⟨⟨?_, ?_, ?_⟩, hμlt, fun _ h => h, ?_⟩
      · rw [heval]
        simpa [h0, decodePairAux] using hdec'
      · rw [heval]; simp [h1]
      · rw [heval]
        simp only [Function.update_self, Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2),
          List.length_cons]
        rw [h0] at hlen
        simp only [List.length_cons] at hlen
        omega
      · dsimp only [μ]; rw [heval]
        simp only [Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2), Function.update_self, h0,
          hc, List.length_cons, ↓reduceIte]
        omega
    · have heval : pairFstStepAct.eval s =
          ⟨(false, false, none), Function.update s.stk 0 []⟩ := by
        conv_lhs => rw [hs_eq]
        simp [pairFstStepAct, Act.eval, hstep]
      have hμlt : μ (pairFstStepAct.eval s) < μ s := by
        dsimp only [μ]; rw [heval]; simp [h0, hc]
      refine ⟨⟨?_, ?_, ?_⟩, hμlt, fun _ h => h, ?_⟩
      · rw [heval]
        simpa [h0, decodePairAux] using hdec'.symm
      · rw [heval]; simp [h1]
      · rw [heval]; simp only [Function.update_of_ne (by decide : (2 : Fin 3) ≠ 0),
          Function.update_self, List.length_nil]
        rw [h0] at hlen; simp at hlen; omega
      · dsimp only [μ]; rw [heval]; simp [h0, hc]
    · have heval : pairFstStepAct.eval s =
          ⟨(false, true, none), Function.update s.stk 0 rest⟩ := by
        conv_lhs => rw [hs_eq]
        simp [pairFstStepAct, Act.eval, hstep]
      have hμlt : μ (pairFstStepAct.eval s) < μ s := by
        dsimp only [μ]; rw [heval]; simp [h0, hc]
      refine ⟨⟨?_, ?_, ?_⟩, hμlt, fun _ h => h, ?_⟩
      · rw [heval]
        simpa [h0, decodePairAux] using hdec'.symm
      · rw [heval]; simp [h1]
      · rw [heval]; simp only [Function.update_of_ne (by decide : (2 : Fin 3) ≠ 0),
          Function.update_self]
        rw [h0] at hlen; simp only [List.length_cons] at hlen; omega
      · dsimp only [μ]; rw [heval]; simp [h0, hc]; omega
    · have heval : pairFstStepAct.eval s =
          ⟨(false, false, none), Function.update s.stk 0 []⟩ := by
        conv_lhs => rw [hs_eq]
        simp [pairFstStepAct, Act.eval, hstep]
      have hμlt : μ (pairFstStepAct.eval s) < μ s := by
        dsimp only [μ]; rw [heval]; simp [h0, hc]
      refine ⟨⟨?_, ?_, ?_⟩, hμlt, fun _ h => h, ?_⟩
      · rw [heval]
        simpa [h0, decodePairAux] using hdec'.symm
      · rw [heval]; simp [h1]
      · rw [heval]; simp only [Function.update_of_ne (by decide : (2 : Fin 3) ≠ 0),
          Function.update_self, List.length_nil]
        rw [h0] at hlen; simp at hlen; omega
      · dsimp only [μ]; rw [heval]; simp [h0, hc]
  · intro s ⟨hdec, h1, hlen⟩ hc
    simp only [hc, Bool.false_eq_true, ↓reduceIte] at hdec
    exact ⟨⟨h1, hdec, hlen, hc⟩, by omega⟩

private noncomputable def pairSndLoop_spec (z : List Bool) :
    Spec (.while (fun r => r.1) (.act pairDecStepAct))
      (fun s =>
        (if s.var.1 then ∃ acc, decodePairAux acc (s.stk 0) = decodePair z
         else if s.var.2.1 then ∃ a, decodePair z = some (a, s.stk 0)
         else decodePair z = none) ∧
        s.stk 1 = [] ∧ s.stk 2 = [] ∧ (s.stk 0).length ≤ z.length)
      (fun _ s' =>
        s'.stk 1 = [] ∧ s'.stk 2 = [] ∧
        (if s'.var.2.1 then ∃ a, decodePair z = some (a, s'.stk 0)
         else decodePair z = none) ∧
        (s'.stk 0).length ≤ z.length ∧
        s'.var.1 = false)
      (fun s => 1 + 2 * ((s.stk 0).length + if s.var.1 then 1 else 0)) := by
  let inv : TMState (Fin 3) (fun _ => Bool) (Bool × Bool × Option Bool) → Prop := fun s =>
    (if s.var.1 then ∃ acc, decodePairAux acc (s.stk 0) = decodePair z
     else if s.var.2.1 then ∃ a, decodePair z = some (a, s.stk 0)
     else decodePair z = none) ∧
    s.stk 1 = [] ∧ s.stk 2 = [] ∧ (s.stk 0).length ≤ z.length
  let μ : TMState (Fin 3) (fun _ => Bool) (Bool × Bool × Option Bool) → ℕ :=
    fun s => (s.stk 0).length + if s.var.1 then 1 else 0
  let postLoop : TMState (Fin 3) (fun _ => Bool) (Bool × Bool × Option Bool) →
      TMState (Fin 3) (fun _ => Bool) (Bool × Bool × Option Bool) → Prop := fun _ s' =>
    s'.stk 1 = [] ∧ s'.stk 2 = [] ∧
    (if s'.var.2.1 then ∃ a, decodePair z = some (a, s'.stk 0)
     else decodePair z = none) ∧
    (s'.stk 0).length ≤ z.length ∧
    s'.var.1 = false
  refine Spec.while inv μ (fun s s' => s' = pairDecStepAct.eval s) postLoop
    (fun _ => 1) (fun s => 1 + 2 * μ s)
    (Spec.weakenPre (Spec.act pairDecStepAct) (fun _ _ => trivial))
    ?_ ?_
  · intro s s' ⟨hdec, h1, h2, hlen⟩ hc heq
    subst heq
    have hsvar : s.var = (true, s.var.2.1, s.var.2.2) := by
      rcases h : s.var with ⟨c, ok, opt⟩
      rw [h] at hc
      dsimp at hc
      subst hc
      rfl
    obtain ⟨acc, hdec'⟩ : ∃ acc, decodePairAux acc (s.stk 0) = decodePair z := by
      simpa [hc] using hdec
    have hs_eq : s = ⟨(true, s.var.2.1, s.var.2.2), s.stk⟩ := by
      cases s; simp only at hsvar; rw [← hsvar]
    rcases pairDecStep_cases s.var.2.1 s.var.2.2 s.stk with
      ⟨b, rest, h0, hstep⟩ | ⟨h0, hstep⟩ | ⟨rest, h0, hstep⟩ | ⟨h0, hstep⟩
    · have heval : pairDecStepAct.eval s = ⟨(true, false, some b), Function.update s.stk 0 rest⟩ := by
        conv_lhs => rw [hs_eq]; exact hstep
      have hμlt : μ (pairDecStepAct.eval s) < μ s := by
        dsimp only [μ]; rw [heval]; simp [h0, hc]
      refine ⟨⟨?_, ?_, ?_, ?_⟩, hμlt, fun _ h => h, ?_⟩
      · rw [heval]; refine ⟨b :: acc, ?_⟩
        simpa [h0, decodePairAux] using hdec'
      · rw [heval]; simp [h1]
      · rw [heval]; simp [h2]
      · rw [heval]; simp only [Function.update_self]; rw [h0] at hlen; simp at hlen; omega
      · dsimp only [μ]; rw [heval]; simp [h0, hc]; omega
    · have heval : pairDecStepAct.eval s = ⟨(false, false, none), Function.update s.stk 0 []⟩ := by
        conv_lhs => rw [hs_eq]; exact hstep
      have hμlt : μ (pairDecStepAct.eval s) < μ s := by
        dsimp only [μ]; rw [heval]; simp [h0, hc]
      refine ⟨⟨?_, ?_, ?_, ?_⟩, hμlt, fun _ h => h, ?_⟩
      · rw [heval]; simpa [h0, decodePairAux] using hdec'.symm
      · rw [heval]; simp [h1]
      · rw [heval]; simp [h2]
      · rw [heval]; simp
      · dsimp only [μ]; rw [heval]; simp [h0, hc]
    · have heval : pairDecStepAct.eval s = ⟨(false, true, none), Function.update s.stk 0 rest⟩ := by
        conv_lhs => rw [hs_eq]; exact hstep
      have hμlt : μ (pairDecStepAct.eval s) < μ s := by
        dsimp only [μ]; rw [heval]; simp [h0, hc]
      refine ⟨⟨?_, ?_, ?_, ?_⟩, hμlt, fun _ h => h, ?_⟩
      · rw [heval]; refine ⟨acc.reverse, ?_⟩
        simpa [h0, decodePairAux] using hdec'.symm
      · rw [heval]; simp [h1]
      · rw [heval]; simp [h2]
      · rw [heval]; simp only [Function.update_self]; rw [h0] at hlen; simp at hlen; omega
      · dsimp only [μ]; rw [heval]; simp [h0, hc]; omega
    · have heval : pairDecStepAct.eval s = ⟨(false, false, none), Function.update s.stk 0 []⟩ := by
        conv_lhs => rw [hs_eq]; exact hstep
      have hμlt : μ (pairDecStepAct.eval s) < μ s := by
        dsimp only [μ]; rw [heval]; simp [h0, hc]
      refine ⟨⟨?_, ?_, ?_, ?_⟩, hμlt, fun _ h => h, ?_⟩
      · rw [heval]; simpa [h0, decodePairAux] using hdec'.symm
      · rw [heval]; simp [h1]
      · rw [heval]; simp [h2]
      · rw [heval]; simp
      · dsimp only [μ]; rw [heval]; simp [h0, hc]
  · intro s ⟨hdec, h1, h2, hlen⟩ hc
    simp only [hc, Bool.false_eq_true, ↓reduceIte] at hdec
    exact ⟨⟨h1, h2, hdec, hlen, hc⟩, by omega⟩

/-- `pairFst` is polynomial-time computable. -/
noncomputable def PolyTimeTM.fst : PolyTimeTM pairFst :=
  polyTimeTMOfBoolProg 3 0 1 (false, false, none) pairFstProg pairFst (8 * Polynomial.X + 12)
    (fun z => by
      let S := TMState (Fin 3) (fun _ => Bool) (Bool × Bool × Option Bool)
      let preInit : S → Prop := fun s =>
        s.var = (false, false, none) ∧ s.stk 0 = z ∧ ∀ k : Fin 3, k ≠ 0 → s.stk k = []
      let postFinal : S → S → Prop := fun _ s' =>
        s'.var = (false, false, none) ∧ s'.stk 1 = pairFst z ∧
        ∀ k : Fin 3, k ≠ 1 → s'.stk k = []
      let pThen : Prog (Fin 3) (fun _ => Bool) (Bool × Bool × Option Bool) :=
        moveRevMapProg pairDecAcc 2 1 _root_.id _root_.id
      let pElse : Prog (Fin 3) (fun _ => Bool) (Bool × Bool × Option Bool) :=
        clearStkProg (fun _ => Bool) pairDecAcc 2
      let postIte : S → S → Prop := fun s s' =>
        s'.stk 2 = [] ∧
        (if s.var.2.1 then s'.stk 1 = (s.stk 2).reverse ++ s.stk 1 else s'.stk 1 = s.stk 1) ∧
        s'.stk 0 = s.stk 0 ∧ s'.var = pairDecAcc.set s.var none
      have specThen : Spec pThen (fun s => True ∧ s.var.2.1 = true) postIte
          (fun s => 2 + 2 * (s.stk 2).length) :=
        Spec.weaken (moveRevMapProg_spec (K := Fin 3) (Γ := fun _ => Bool) pairDecAcc 2 1 (by decide) _root_.id _root_.id)
          (fun _ _ => trivial)
          (fun s s' ⟨_, hc⟩ ⟨h2, h1, hother, hvar⟩ => by
            refine ⟨h2, ?_, hother 0 (by decide) (by decide), hvar⟩
            simp [hc, h1])
          (fun _ _ => le_rfl)
      have specElse : Spec pElse (fun s => True ∧ s.var.2.1 = false) postIte
          (fun s => 2 + 2 * (s.stk 2).length) :=
        Spec.weaken (clearStkProg_spec (K := Fin 3) (fun _ => Bool) pairDecAcc 2)
          (fun _ _ => trivial)
          (fun s s' ⟨_, hc⟩ ⟨h2, hother, hvar⟩ => by
            refine ⟨h2, ?_, hother 0 (by decide), hvar⟩
            simp [hc, hother 1 (by decide)])
          (fun _ _ => le_rfl)
      have specIte : Spec (.ite (fun v => v.2.1) pThen pElse)
          (fun _ => True) postIte (fun s => 3 + 2 * (s.stk 2).length) :=
        Spec.weaken (Spec.ite specThen specElse)
          (fun _ h => h)
          (fun s s' _ h => by split_ifs at h <;> exact h)
          (fun s _ => by split_ifs <;> omega)
      let preAfter : S → Prop := fun s =>
        s.stk 1 = [] ∧
        (if s.var.2.1 then decodePair z = some ((s.stk 2).reverse, s.stk 0)
         else decodePair z = none) ∧
        (s.stk 2).length + (s.stk 0).length ≤ z.length
      let postClear0 : S → S → Prop := fun s s' =>
        s'.stk 0 = [] ∧ s'.stk 1 = [] ∧
        (if s'.var.2.1 then ∃ b, decodePair z = some ((s'.stk 2).reverse, b)
         else decodePair z = none) ∧
        (s'.stk 2).length ≤ z.length ∧ s'.stk 2 = s.stk 2
      have specClear0 : Spec (clearStkProg (K := Fin 3) (fun _ => Bool) pairDecAcc 0)
          preAfter postClear0 (fun s => 2 + 2 * (s.stk 0).length) :=
        Spec.weaken (clearStkProg_spec (K := Fin 3) (fun _ => Bool) pairDecAcc 0)
          (fun _ _ => trivial)
          (fun s s' ⟨h1, hdec, hlen⟩ ⟨h0', hother, hvar⟩ => by
            have h2' : s'.stk 2 = s.stk 2 := hother 2 (by decide)
            refine ⟨h0', (hother 1 (by decide)).trans h1, ?_, ?_, h2'⟩
            · rw [hvar, h2']
              have hvar21 : (pairDecAcc.set s.var none).2.1 = s.var.2.1 := rfl
              rw [hvar21]
              by_cases hok : s.var.2.1 = true <;> simp only [hok, ↓reduceIte] at hdec ⊢
              · exact ⟨s.stk 0, hdec⟩
              · exact hdec
            · rw [h2']; omega)
          (fun _ _ => le_rfl)
      have specTail : Spec (.seq (.ite (fun v => v.2.1) pThen pElse)
            (.act (.load (K := Fin 3) (Γ := fun _ => Bool) (fun _ => (false, false, none)))))
          (fun _ => True)
          (fun s s' => ∃ smid, postIte s smid ∧ s' = (Act.load (fun _ => (false, false, none))).eval smid)
          (fun s => 4 + 2 * (s.stk 2).length) :=
        Spec.seq (totalTime := fun s => 4 + 2 * (s.stk 2).length)
          specIte (Spec.act _)
          (fun _ _ _ _ => trivial)
          (fun _ _ _ _ => by omega)
      have specAfterLoop : Spec (.seq (clearStkProg (fun _ => Bool) pairDecAcc 0)
          (.seq (.ite (fun v => v.2.1) pThen pElse)
            (.act (.load (fun _ => (false, false, none))))))
          preAfter postFinal (fun s => 2 * (s.stk 0).length + 2 * (s.stk 2).length + 6) := by
        refine Spec.weaken
          (Spec.seq (totalTime := fun s => 2 * (s.stk 0).length + 2 * (s.stk 2).length + 6)
            specClear0 specTail
            (fun _ _ _ _ => trivial)
            (fun s s' _ ⟨_, _, _, _, h2'⟩ => by
              rw [h2']
              omega))
          (fun _ h => h)
          (fun _ s' _ ⟨s₁, hs₁, s₂, hs₂, hs₃⟩ => by
            rcases hs₂ with ⟨h2₂, h1₂, h0₂, _⟩
            rcases hs₁ with ⟨h0₁, h1₁, hdec₁, _, _⟩
            subst hs₃
            refine ⟨rfl, ?_, fun k hk => ?_⟩
            · cases hok : s₁.var.2.1 <;> simp only [hok, Bool.false_eq_true, ↓reduceIte] at h1₂ hdec₁
              · rw [Act.eval, h1₂, h1₁]
                simp [pairFst, hdec₁]
              · rcases hdec₁ with ⟨b, hb⟩
                rw [Act.eval, h1₂, h1₁, List.append_nil]
                simp [pairFst, hb]
            · fin_cases k
              · exact h0₂.trans h0₁
              · exact False.elim (hk rfl)
              · exact h2₂)
          (fun _ _ => le_rfl)
      have specInit : Spec (.act (.load (K := Fin 3) (Γ := fun _ => Bool) (fun _ => (true, false, none))))
          preInit (fun s s' => s' = (Act.load (fun _ => (true, false, none))).eval s) (fun _ => 1) :=
        Spec.weakenPre (Spec.act _) (fun _ _ => trivial)
      have specMid : Spec (.seq (.while (fun r => r.1) (.act pairFstStepAct))
          (.seq (clearStkProg (fun _ => Bool) pairDecAcc 0)
            (.seq (.ite (fun v => v.2.1) pThen pElse)
              (.act (.load (fun _ => (false, false, none)))))))
          (fun s =>
            (if s.var.1 then decodePairAux (s.stk 2) (s.stk 0) = decodePair z
             else if s.var.2.1 then decodePair z = some ((s.stk 2).reverse, s.stk 0)
             else decodePair z = none) ∧
            s.stk 1 = [] ∧ (s.stk 2).length + (s.stk 0).length ≤ z.length)
          (fun s s' => ∃ smid,
            (smid.stk 1 = [] ∧
              (if smid.var.2.1 then decodePair z = some ((smid.stk 2).reverse, smid.stk 0)
               else decodePair z = none) ∧
              (smid.stk 2).length + (smid.stk 0).length ≤ z.length ∧
              smid.var.1 = false) ∧
            postFinal smid s')
          (fun s => 1 + 2 * ((s.stk 0).length + if s.var.1 then 1 else 0) + (2 * z.length + 6)) :=
        Spec.seq (totalTime := fun s =>
            1 + 2 * ((s.stk 0).length + if s.var.1 then 1 else 0) + (2 * z.length + 6))
          (pairFstLoop_spec z) specAfterLoop
          (fun _ _ _ ⟨h1, hdec, hlen, _⟩ => ⟨h1, hdec, hlen⟩)
          (fun _ s' _ ⟨_, _, hlen', _⟩ => by omega)
      refine Spec.weaken
        (Spec.seq (totalTime := fun _ => Polynomial.eval z.length (8 * Polynomial.X + 12))
          specInit specMid
          (fun s s₁ ⟨_, hs₀, hother⟩ hs₁ => by
            subst hs₁
            refine ⟨?_, hother 1 (by decide), ?_⟩
            · simp [Act.eval, hother 2 (by decide), hs₀, decodePair]
            · simp [Act.eval, hs₀, hother 2 (by decide)])
          (fun s s₁ ⟨_, hs₀, _⟩ hs₁ => by
            subst hs₁
            simp only [Act.eval, hs₀, ↓reduceIte,
              Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
            omega))
        (fun _ h => h)
        (fun _ _ _ ⟨_, _, _, _, h⟩ => h)
        (fun _ _ => le_rfl))

/-- `pairSnd` is polynomial-time computable. -/
noncomputable def PolyTimeTM.snd : PolyTimeTM pairSnd :=
  polyTimeTMOfBoolProg 3 0 1 (false, false, none) pairSndProg pairSnd (8 * Polynomial.X + 12)
    (fun z => by
      let S := TMState (Fin 3) (fun _ => Bool) (Bool × Bool × Option Bool)
      let preInit : S → Prop := fun s =>
        s.var = (false, false, none) ∧ s.stk 0 = z ∧ ∀ k : Fin 3, k ≠ 0 → s.stk k = []
      let postFinal : S → S → Prop := fun _ s' =>
        s'.var = (false, false, none) ∧ s'.stk 1 = pairSnd z ∧
        ∀ k : Fin 3, k ≠ 1 → s'.stk k = []
      let pThen : Prog (Fin 3) (fun _ => Bool) (Bool × Bool × Option Bool) :=
        Prog.seq (moveRevMapProg pairDecAcc 0 2 _root_.id _root_.id)
          (moveRevMapProg pairDecAcc 2 1 _root_.id _root_.id)
      let pElse : Prog (Fin 3) (fun _ => Bool) (Bool × Bool × Option Bool) :=
        clearStkProg (fun _ => Bool) pairDecAcc 0
      let postIte : S → S → Prop := fun s s' =>
        s'.stk 0 = [] ∧ s'.stk 2 = [] ∧
        (if s.var.2.1 then s'.stk 1 = s.stk 0 ++ s.stk 1 else s'.stk 1 = s.stk 1) ∧
        s'.var = pairDecAcc.set s.var none
      have specThen : Spec pThen
          (fun s => s.stk 2 = [] ∧ s.var.2.1 = true)
          postIte (fun s => 4 + 4 * (s.stk 0).length) := by
        refine Spec.weaken
          (Spec.seq (totalTime := fun s => 4 + 4 * (s.stk 0).length)
            (Spec.weakenPre
              (moveRevMapProg_spec (K := Fin 3) (Γ := fun _ => Bool) pairDecAcc 0 2 (by decide) _root_.id _root_.id)
              (fun _ _ => trivial))
            (moveRevMapProg_spec (K := Fin 3) (Γ := fun _ => Bool) pairDecAcc 2 1 (by decide) _root_.id _root_.id)
            (fun _ _ _ _ => trivial)
            (fun s s₁ ⟨h2₀, _⟩ ⟨_, h2', _, _⟩ => by
              rw [h2', h2₀]
              simp only [List.append_nil, List.length_map, List.length_reverse]
              omega))
          (fun _ h => h)
          (fun s s' ⟨h2₀, hc⟩ ⟨smid, ⟨h0m, h2m, hotherm, hvarm⟩, h2', h1', hother', hvar'⟩ => by
            have h1m : smid.stk 1 = s.stk 1 := hotherm 1 (by decide) (by decide)
            have hvar_eq : pairDecAcc.set smid.var none = pairDecAcc.set s.var none := by
              rw [hvarm]
              rfl
            refine ⟨(hother' 0 (by decide) (by decide)).trans h0m, h2', ?_, hvar'.trans hvar_eq⟩
            rw [h1', h2m, h2₀, List.append_nil, h1m]
            simp [hc])
          (fun _ _ => le_rfl)
      have specElse : Spec pElse
          (fun s => s.stk 2 = [] ∧ s.var.2.1 = false)
          postIte (fun s => 4 + 4 * (s.stk 0).length) :=
        Spec.weaken (clearStkProg_spec (K := Fin 3) (fun _ => Bool) pairDecAcc 0)
          (fun _ _ => trivial)
          (fun s s' ⟨h2₀, hc⟩ ⟨h0', hother, hvar⟩ => by
            refine ⟨h0', (hother 2 (by decide)).trans h2₀, ?_, hvar⟩
            simp [hc, hother 1 (by decide)])
          (fun _ _ => by omega)
      have specIte : Spec (.ite (fun v => v.2.1) pThen pElse)
          (fun s => s.stk 2 = []) postIte (fun s => 5 + 4 * (s.stk 0).length) :=
        Spec.weaken (Spec.ite specThen specElse)
          (fun _ h => h)
          (fun s s' _ h => by split_ifs at h <;> exact h)
          (fun s _ => by split_ifs <;> omega)
      have specTail : Spec (.seq (.ite (fun v => v.2.1) pThen pElse)
            (.act (.load (K := Fin 3) (Γ := fun _ => Bool) (fun _ => (false, false, none)))))
          (fun s => s.stk 2 = [])
          (fun s s' => ∃ smid, postIte s smid ∧ s' = (Act.load (fun _ => (false, false, none))).eval smid)
          (fun s => 6 + 4 * (s.stk 0).length) :=
        Spec.seq (totalTime := fun s => 6 + 4 * (s.stk 0).length)
          specIte (Spec.act _)
          (fun _ _ _ _ => trivial)
          (fun _ _ _ _ => by omega)
      have specMid : Spec (.seq (.while (fun r => r.1) (.act pairDecStepAct))
          (.seq (.ite (fun v => v.2.1) pThen pElse)
            (.act (.load (K := Fin 3) (Γ := fun _ => Bool) (fun _ => (false, false, none))))))
          (fun s =>
            (if s.var.1 then ∃ acc, decodePairAux acc (s.stk 0) = decodePair z
             else if s.var.2.1 then ∃ a, decodePair z = some (a, s.stk 0)
             else decodePair z = none) ∧
            s.stk 1 = [] ∧ s.stk 2 = [] ∧ (s.stk 0).length ≤ z.length)
          (fun s s' => ∃ s₃,
            (s₃.stk 1 = [] ∧ s₃.stk 2 = [] ∧
              (if s₃.var.2.1 then ∃ a, decodePair z = some (a, s₃.stk 0)
               else decodePair z = none) ∧
              (s₃.stk 0).length ≤ z.length ∧
              s₃.var.1 = false) ∧
            ∃ s₄, postIte s₃ s₄ ∧ s' = (Act.load (fun _ => (false, false, none))).eval s₄)
          (fun s => 1 + 2 * ((s.stk 0).length + if s.var.1 then 1 else 0) + (6 + 4 * z.length)) :=
        Spec.seq (totalTime := fun s =>
            1 + 2 * ((s.stk 0).length + if s.var.1 then 1 else 0) + (6 + 4 * z.length))
          (pairSndLoop_spec z) specTail
          (fun _ _ _ ⟨_, h2, _⟩ => h2)
          (fun _ s' _ ⟨_, _, _, hlen, _⟩ => by omega)
      have specInit : Spec (.act (.load (K := Fin 3) (Γ := fun _ => Bool) (fun _ => (true, false, none))))
          preInit (fun s s' => s' = (Act.load (fun _ => (true, false, none))).eval s) (fun _ => 1) :=
        Spec.weakenPre (Spec.act _) (fun _ _ => trivial)
      refine Spec.weaken
        (Spec.seq (totalTime := fun _ => Polynomial.eval z.length (8 * Polynomial.X + 12))
          specInit specMid
          (fun s s₁ ⟨_, hs₀, hother⟩ hs₁ => by
            subst hs₁
            refine ⟨?_, hother 1 (by decide), hother 2 (by decide), ?_⟩
            · simp [Act.eval, hs₀]; exact ⟨[], rfl⟩
            · simp [Act.eval, hs₀])
          (fun s s₁ ⟨_, hs₀, _⟩ hs₁ => by
            subst hs₁
            simp only [Act.eval, hs₀, ↓reduceIte, Polynomial.eval_add, Polynomial.eval_mul,
              Polynomial.eval_ofNat, Polynomial.eval_X]
            omega))
        (fun _ h => h)
        (fun _ s' _ ⟨s₁, _, s₃, ⟨h1, _, hdec, _, _⟩, s₄, ⟨h0₄, h2₄, h1₄, _⟩, hs₄⟩ => by
          subst hs₄
          refine ⟨rfl, ?_, fun k hk => ?_⟩
          · cases hok : s₃.var.2.1 <;> simp only [hok, Bool.false_eq_true, ↓reduceIte] at h1₄ hdec
            · rw [Act.eval, h1₄, h1]; simp [pairSnd, hdec]
            · rcases hdec with ⟨a, ha⟩
              rw [Act.eval, h1₄, h1, List.append_nil]
              simp [pairSnd, ha]
          · fin_cases k
            · exact h0₄
            · exact False.elim (hk rfl)
            · exact h2₄)
        (fun _ _ => le_rfl))

theorem IsPolyTimeFn.fst : IsPolyTimeFn pairFst :=
  ⟨PolyTimeTM.fst⟩

theorem IsPolyTimeFn.snd : IsPolyTimeFn pairSnd :=
  ⟨PolyTimeTM.snd⟩

/-- Generic `Prog` to move elements in order from `src` to `dst` via empty scratch `buf`. -/
def moveOrderMapProg {K : Type} {Γ : K → Type} {σ Frame : Type}
    (R : RegBoolAcc σ Frame) (src buf dst : K)
    (toBoolSrc : Γ src → Bool) (fromBoolBuf : Bool → Γ buf)
    (toBoolBuf : Γ buf → Bool) (fromBoolDst : Bool → Γ dst) : Prog K Γ σ :=
  .seq (moveRevMapProg R src buf toBoolSrc fromBoolBuf)
    (moveRevMapProg R buf dst toBoolBuf fromBoolDst)

noncomputable def moveOrderMapProg_spec {K : Type} [DecidableEq K] {Γ : K → Type} {σ Frame : Type}
    (R : RegBoolAcc σ Frame) (src buf dst : K)
    (hne1 : src ≠ buf) (hne2 : buf ≠ dst) (hne3 : src ≠ dst)
    (toBoolSrc : Γ src → Bool) (fromBoolBuf : Bool → Γ buf)
    (toBoolBuf : Γ buf → Bool) (fromBoolDst : Bool → Γ dst)
    (hbuf_id : ∀ b, toBoolBuf (fromBoolBuf b) = b) :
    Spec (moveOrderMapProg R src buf dst toBoolSrc fromBoolBuf toBoolBuf fromBoolDst)
      (fun s => s.stk buf = [])
      (fun s s' =>
        s'.stk src = [] ∧
        s'.stk buf = [] ∧
        s'.stk dst = (s.stk src).map (fun a => fromBoolDst (toBoolSrc a)) ++ s.stk dst ∧
        (∀ j, j ≠ src → j ≠ buf → j ≠ dst → s'.stk j = s.stk j) ∧
        s'.var = R.set s.var none)
      (fun s => 4 + 4 * (s.stk src).length) := by
  refine Spec.weaken
    (Spec.seq
      (Spec.weaken (moveRevMapProg_spec R src buf hne1 toBoolSrc fromBoolBuf)
        (fun _ _ => trivial) (fun _ _ _ h => h) (fun _ _ => le_rfl))
      (moveRevMapProg_spec R buf dst hne2 toBoolBuf fromBoolDst)
      (fun _ _ _ _ => trivial)
      (fun s s₁ hbuf0 ⟨_, hbuf, _, _⟩ => by
        rw [hbuf, hbuf0]
        simp only [List.append_nil, List.length_map, List.length_reverse]
        omega))
    (fun _ h => h)
    (fun s s' hbuf0 ⟨s₁, ⟨hsrc1, hbuf1, hother1, hvar1⟩, hbuf', hdst', hother2, hvar2⟩ => by
      have hsrc' : s'.stk src = [] := by
        rw [hother2 src hne1 hne3, hsrc1]
      have hdst_eq : s'.stk dst =
          (s.stk src).map (fun a => fromBoolDst (toBoolSrc a)) ++ s.stk dst := by
        rw [hdst', hbuf1, hbuf0, List.append_nil, hother1 dst hne3.symm hne2.symm,
          ← List.map_reverse, List.reverse_reverse, List.map_map]
        congr 2; funext a; simp [hbuf_id]
      refine ⟨hsrc', hbuf', hdst_eq, fun j hj1 hj2 hj3 => ?_, ?_⟩
      · rw [hother2 j hj2 hj3, hother1 j hj1 hj2]
      · rw [hvar2, hvar1]
        exact R.ext _ _ (by simp [R.frame_set]) (by simp [R.get_set]))
    (fun _ _ => le_rfl)

/-- Composition of two `PolyTimeTM`s (`g ∘ f`), preserving finite stack alphabets. -/
noncomputable def PolyTimeTM.comp {f g : List Bool → List Bool}
    (M₁ : PolyTimeTM f) (M₂ : PolyTimeTM g) : PolyTimeTM (g ∘ f) :=
  letI := M₁.tm.kDecidableEq
  letI := M₁.tm.kFin
  letI := M₁.tm.ΛFin
  letI := M₁.tm.σFin
  letI := M₁.stkFin
  letI := M₂.tm.kDecidableEq
  letI := M₂.tm.kFin
  letI := M₂.tm.ΛFin
  letI := M₂.tm.σFin
  letI := M₂.stkFin
  let KH := M₁.tm.K ⊕ M₂.tm.K ⊕ Unit
  let ΓH : KH → Type := fun k => match k with
    | .inl k₁ => M₁.tm.Γ k₁
    | .inr (.inl k₂) => M₂.tm.Γ k₂
    | .inr (.inr ()) => Bool
  let σH := M₁.tm.σ × M₂.tm.σ × Option Bool
  let R : RegBoolAcc σH (M₁.tm.σ × M₂.tm.σ) := prodRegAcc
  let glueProg : Prog KH ΓH σH :=
    moveOrderMapProg R (.inl M₁.tm.k₁) (.inr (.inr ())) (.inr (.inl M₂.tm.k₀))
      M₁.outEquiv _root_.id _root_.id M₂.inEquiv.invFun
  let ΛH := M₁.tm.Λ ⊕ glueProg.Label ⊕ M₂.tm.Λ ⊕ Unit
  let E₁ : TM2Embed M₁.tm KH ΛH σH (M₂.tm.σ × Option Bool) ΓH :=
    { embK := Sum.inl
      embK_inj := Sum.inl_injective
      eqΓ := fun _ => Equiv.refl _
      embΛ := Sum.inl
      next := .inr (.inl glueProg.start)
      getVar := fun s => s.1
      setVar := fun s v => (v, s.2)
      frame := fun s => s.2
      get_set := fun _ _ => rfl
      frame_set := fun _ _ => rfl
      var_ext := fun _ _ hf hg => Prod.ext hg hf }
  let E₂ : TM2Embed M₂.tm KH ΛH σH (M₁.tm.σ × Option Bool) ΓH :=
    { embK := fun k => .inr (.inl k)
      embK_inj := fun _ _ h => Sum.inl.inj (Sum.inr.inj h)
      eqΓ := fun _ => Equiv.refl _
      embΛ := fun l => .inr (.inr (.inl l))
      next := .inr (.inr (.inr ()))
      getVar := fun s => s.2.1
      setVar := fun s v => (s.1, v, s.2.2)
      frame := fun s => (s.1, s.2.2)
      get_set := fun _ _ => rfl
      frame_set := fun _ _ => rfl
      var_ext := fun s₁ s₂ hf hg => by
        rcases s₁ with ⟨a₁, b₁, c₁⟩
        rcases s₂ with ⟨a₂, b₂, c₂⟩
        simp only [Prod.mk.injEq] at hf
        rcases hf with ⟨rfl, rfl⟩
        dsimp at hg; subst hg; rfl }
  let mH : ΛH → Turing.TM2.Stmt ΓH ΛH σH := fun l => match l with
    | .inl l₁ => E₁.liftStmt (M₁.tm.m l₁)
    | .inr (.inl lg) => glueProg.compile (fun l' => .inr (.inl l')) (.inr (.inr (.inl M₂.tm.main))) lg
    | .inr (.inr (.inl l₂)) => E₂.liftStmt (M₂.tm.m l₂)
    | .inr (.inr (.inr ())) => .halt
  let tm : Turing.FinTM2 :=
    { K := KH
      k₀ := .inl M₁.tm.k₀
      k₁ := .inr (.inl M₂.tm.k₁)
      Γ := ΓH
      Λ := ΛH
      main := .inl M₁.tm.main
      σ := σH
      initialState := (M₁.tm.initialState, M₂.tm.initialState, none)
      m := mH }
  { tm := tm
    stkFin := fun k => match k with
      | .inl _ => inferInstance
      | .inr (.inl _) => inferInstance
      | .inr (.inr ()) => inferInstanceAs (Fintype Bool)
    inEquiv := M₁.inEquiv
    outEquiv := M₂.outEquiv
    time := M₁.time + (Polynomial.C 4 + Polynomial.C 4 * M₁.lenPoly) +
      M₂.time.comp M₁.lenPoly + 1
    outputs x := by
      let cfg₀ := Turing.initList tm (x.map M₁.inEquiv.invFun)
      have hs₀_var : E₁.getVar cfg₀.var = M₁.tm.initialState := rfl
      have hS₀_in : cfg₀.stk (E₁.embK M₁.tm.k₀) =
          (x.map M₁.inEquiv.invFun).map (E₁.eqΓ M₁.tm.k₀) := by
        simp [cfg₀, Turing.initList, tm, E₁]
      have hS₀_empty : ∀ k : M₁.tm.K, k ≠ M₁.tm.k₀ → cfg₀.stk (E₁.embK k) = [] := by
        intro k hk
        dsimp [cfg₀, Turing.initList, tm, E₁]
        exact dif_neg (fun h => hk (Sum.inl.inj h))
      let r₁ := E₁.run mH (fun _ => rfl) (x.map M₁.inEquiv.invFun)
        ((f x).map M₁.outEquiv.invFun) (M₁.time.eval x.length) (M₁.outputs x)
        cfg₀.var cfg₀.stk hs₀_var hS₀_in hS₀_empty
      have hr₁_buf : r₁.final.stk (.inr (.inr ())) = [] := by
        rw [r₁.stk_other (.inr (.inr ())) (fun _ h => by cases h)]
        dsimp [cfg₀, Turing.initList, tm]
      have hr₁_inr : ∀ k₂ : M₂.tm.K, r₁.final.stk (.inr (.inl k₂)) = [] := by
        intro k₂
        rw [r₁.stk_other (.inr (.inl k₂)) (fun _ h => by cases h)]
        dsimp [cfg₀, Turing.initList, tm]
      have hr₁_out : r₁.final.stk (.inl M₁.tm.k₁) = (f x).map M₁.outEquiv.invFun := by
        simpa [E₁] using r₁.stk_out
      let s₁ : TMState KH ΓH σH := ⟨r₁.final.var, r₁.final.stk⟩
      have hglue := (moveOrderMapProg_spec R (.inl M₁.tm.k₁) (.inr (.inr ()))
        (.inr (.inl M₂.tm.k₀)) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
        M₁.outEquiv _root_.id _root_.id M₂.inEquiv.invFun (fun _ => rfl)).run
        mH (fun l => .inr (.inl l)) (.inr (.inr (.inl M₂.tm.main))) (fun _ => rfl) s₁ hr₁_buf
      have hcfg₀ : cfg₀ = ⟨some (E₁.embΛ M₁.tm.main), cfg₀.var, cfg₀.stk⟩ := rfl
      have hcfg1 : r₁.final = ⟨some (.inr (.inl glueProg.start)), s₁.var, s₁.stk⟩ := by
        cases h : r₁.final
        have hl := r₁.l_eq
        rw [h] at hl
        simp only [s₁, h]
        rw [← hl]
      have hev1 : StateTransition.EvalsToInTime (Turing.TM2.step mH) cfg₀
          (some ⟨some (.inr (.inl glueProg.start)), s₁.var, s₁.stk⟩) (M₁.time.eval x.length) := by
        rw [hcfg₀, ← hcfg1]
        exact r₁.eval
      have hev12 := StateTransition.EvalsToInTime.trans (Turing.TM2.step mH)
        (M₁.time.eval x.length) (4 + 4 * (s₁.stk (.inl M₁.tm.k₁)).length)
        cfg₀ ⟨some (.inr (.inl glueProg.start)), s₁.var, s₁.stk⟩
        (some ⟨some (.inr (.inr (.inl M₂.tm.main))), hglue.final.var, hglue.final.stk⟩)
        hev1 hglue.eval
      rcases hglue.ok with ⟨hg_src, hg_buf, hg_dst, hg_other, hg_var⟩
      have hvar2_get : E₂.getVar hglue.final.var = M₂.tm.initialState := by
        rw [hg_var]; exact congrArg Prod.fst r₁.frame_eq
      have hvar2_fr : E₂.frame hglue.final.var = (M₁.tm.initialState, none) := by
        rw [hg_var]
        have h1 : E₁.getVar r₁.final.var = M₁.tm.initialState := r₁.var_eq
        exact Prod.ext h1 rfl
      have hS2_in : hglue.final.stk (E₂.embK M₂.tm.k₀) =
          ((f x).map M₂.inEquiv.invFun).map (E₂.eqΓ M₂.tm.k₀) := by
        dsimp [E₂, s₁] at hg_dst ⊢
        rw [hg_dst, hr₁_out, hr₁_inr M₂.tm.k₀, List.append_nil, List.map_map, List.map_map]
        congr 1; funext b; simp
      have hS2_empty : ∀ k : M₂.tm.K, k ≠ M₂.tm.k₀ → hglue.final.stk (E₂.embK k) = [] := by
        intro k hk
        dsimp [E₂]
        rw [hg_other (.inr (.inl k)) (fun h => by cases h) (fun h => by cases h)
          (fun h => hk (Sum.inl.inj (Sum.inr.inj h)))]
        exact hr₁_inr k
      let r₂ := E₂.run mH (fun _ => rfl) ((f x).map M₂.inEquiv.invFun)
        ((g (f x)).map M₂.outEquiv.invFun) (M₂.time.eval (f x).length) (M₂.outputs (f x))
        hglue.final.var hglue.final.stk hvar2_get hS2_in hS2_empty
      have hev123 := StateTransition.EvalsToInTime.trans (Turing.TM2.step mH)
        ((4 + 4 * (s₁.stk (.inl M₁.tm.k₁)).length) + M₁.time.eval x.length)
        (M₂.time.eval (f x).length)
        cfg₀ ⟨some (.inr (.inr (.inl M₂.tm.main))), hglue.final.var, hglue.final.stk⟩
        (some r₂.final) hev12 r₂.eval
      have hhalt_cfg : (⟨none, r₂.final.var, r₂.final.stk⟩ : tm.Cfg) =
          Turing.haltList tm ((g (f x)).map M₂.outEquiv.invFun) := by
        have hvar_fin : r₂.final.var = tm.initialState := by
          apply E₂.var_ext
          · rw [r₂.frame_eq, hvar2_fr]
          · exact r₂.var_eq
        have hstk_fin : r₂.final.stk =
            (Turing.haltList tm ((g (f x)).map M₂.outEquiv.invFun)).stk := by
          funext k
          cases k with
          | inl k₁ =>
            rw [r₂.stk_other (.inl k₁) (fun _ h => by cases h)]
            simp only [Turing.haltList, tm, reduceCtorEq, ↓reduceDIte]
            by_cases hk₁ : k₁ = M₁.tm.k₁
            · subst hk₁; exact hg_src
            · rw [hg_other (.inl k₁) (fun h => hk₁ (Sum.inl.inj h)) (fun h => by cases h) (fun h => by cases h)]
              exact r₁.stk_empty k₁ hk₁
          | inr k' =>
            cases k' with
            | inl k₂ =>
              by_cases hk₂ : k₂ = M₂.tm.k₁
              · subst hk₂
                simpa [Turing.haltList, tm, E₂] using r₂.stk_out
              · dsimp [Turing.haltList, tm]
                rw [dif_neg (fun h => hk₂ (Sum.inl.inj (Sum.inr.inj h)))]
                exact r₂.stk_empty k₂ hk₂
            | inr u =>
              cases u
              rw [r₂.stk_other (.inr (.inr ())) (fun _ h => by cases h)]
              simp only [Turing.haltList, tm]
              exact hg_buf
        change ({ l := none, var := r₂.final.var, stk := r₂.final.stk } : tm.Cfg) =
          { l := none, var := tm.initialState,
            stk := (Turing.haltList tm ((g (f x)).map M₂.outEquiv.invFun)).stk }
        rw [hvar_fin, hstk_fin]
      have hstep_halt : Turing.TM2.step mH r₂.final =
          some (Turing.haltList tm ((g (f x)).map M₂.outEquiv.invFun)) := by
        have hr2l : r₂.final = ⟨some (.inr (.inr (.inr ()))), r₂.final.var, r₂.final.stk⟩ := by
          cases h : r₂.final
          have hl := r₂.l_eq
          rw [h] at hl
          simp only
          rw [← hl]
        rw [hr2l, Turing.TM2.step]
        dsimp only [mH, Turing.TM2.stepAux]
        exact congrArg some hhalt_cfg
      have htot := StateTransition.EvalsToInTime.trans (Turing.TM2.step mH)
        (M₂.time.eval (f x).length + ((4 + 4 * (s₁.stk (.inl M₁.tm.k₁)).length) + M₁.time.eval x.length))
        1 cfg₀ r₂.final (some (Turing.haltList tm ((g (f x)).map M₂.outEquiv.invFun)))
        hev123 (evalsToInTime_step hstep_halt)
      have hlen1 : (s₁.stk (.inl M₁.tm.k₁)).length ≤ M₁.lenPoly.eval x.length := by
        dsimp [s₁]
        rw [hr₁_out, List.length_map]
        exact M₁.output_length_bound x
      have hlen2 : M₂.time.eval (f x).length ≤ (M₂.time.comp M₁.lenPoly).eval x.length := by
        rw [Polynomial.eval_comp]
        exact poly_eval_mono M₂.time (M₁.output_length_bound x)
      refine evalsToInTime_mono ?_ htot
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_one]
      omega }

theorem IsPolyTimeFn.comp {f g : List Bool → List Bool}
    (hf : IsPolyTimeFn f) (hg : IsPolyTimeFn g) : IsPolyTimeFn (g ∘ f) :=
  let ⟨M₁⟩ := hf; let ⟨M₂⟩ := hg; ⟨M₁.comp M₂⟩

/-- Pairing combinator: computes `fun x => encodePair (f x) (g x)` in polynomial time. -/
noncomputable def PolyTimeTM.pair {f g : List Bool → List Bool}
    (M₁ : PolyTimeTM f) (M₂ : PolyTimeTM g) :
    PolyTimeTM (fun x => encodePair (f x) (g x)) :=
  letI := M₁.tm.kDecidableEq
  letI := M₁.tm.kFin
  letI := M₁.tm.ΛFin
  letI := M₁.tm.σFin
  letI := M₁.stkFin
  letI := M₂.tm.kDecidableEq
  letI := M₂.tm.kFin
  letI := M₂.tm.ΛFin
  letI := M₂.tm.σFin
  letI := M₂.stkFin
  let KH := M₁.tm.K ⊕ M₂.tm.K ⊕ Fin 2
  let ΓH : KH → Type := fun k => match k with
    | .inl k₁ => M₁.tm.Γ k₁
    | .inr (.inl k₂) => M₂.tm.Γ k₂
    | .inr (.inr _) => Bool
  let σH := M₁.tm.σ × M₂.tm.σ × Option Bool
  let R : RegBoolAcc σH (M₁.tm.σ × M₂.tm.σ) := prodRegAcc
  let copyProg : Prog KH ΓH σH :=
    copyStkProg R (.inl M₁.tm.k₀) (.inr (.inl M₂.tm.k₀)) (.inr (.inr 1))
      M₁.inEquiv M₁.inEquiv.invFun M₂.inEquiv.invFun _root_.id _root_.id
  let glueProg : Prog KH ΓH σH :=
    .seq (moveOrderMapProg R (.inr (.inl M₂.tm.k₁)) (.inr (.inr 1)) (.inr (.inr 0)) M₂.outEquiv _root_.id _root_.id _root_.id)
      (.seq (.act (.push (.inr (.inr 0)) (fun _ => false)))
        (.seq (moveRevMapProg R (.inl M₁.tm.k₁) (.inr (.inr 1)) M₁.outEquiv _root_.id)
          (pushTaggedLoopProg R (.inr (.inr 1)) (.inr (.inr 0)) _root_.id _root_.id)))
  let ΛH := copyProg.Label ⊕ M₁.tm.Λ ⊕ M₂.tm.Λ ⊕ glueProg.Label ⊕ Unit
  let E₁ : TM2Embed M₁.tm KH ΛH σH (M₂.tm.σ × Option Bool) ΓH :=
    { embK := Sum.inl
      embK_inj := Sum.inl_injective
      eqΓ := fun _ => Equiv.refl _
      embΛ := fun l => .inr (.inl l)
      next := .inr (.inr (.inl M₂.tm.main))
      getVar := fun s => s.1
      setVar := fun s v => (v, s.2)
      frame := fun s => s.2
      get_set := fun _ _ => rfl
      frame_set := fun _ _ => rfl
      var_ext := fun _ _ hf hg => Prod.ext hg hf }
  let E₂ : TM2Embed M₂.tm KH ΛH σH (M₁.tm.σ × Option Bool) ΓH :=
    { embK := fun k => .inr (.inl k)
      embK_inj := fun _ _ h => Sum.inl.inj (Sum.inr.inj h)
      eqΓ := fun _ => Equiv.refl _
      embΛ := fun l => .inr (.inr (.inl l))
      next := .inr (.inr (.inr (.inl glueProg.start)))
      getVar := fun s => s.2.1
      setVar := fun s v => (s.1, v, s.2.2)
      frame := fun s => (s.1, s.2.2)
      get_set := fun _ _ => rfl
      frame_set := fun _ _ => rfl
      var_ext := fun s₁ s₂ hf hg => by
        rcases s₁ with ⟨a₁, b₁, c₁⟩
        rcases s₂ with ⟨a₂, b₂, c₂⟩
        simp only [Prod.mk.injEq] at hf
        rcases hf with ⟨rfl, rfl⟩
        dsimp at hg; subst hg; rfl }
  let mH : ΛH → Turing.TM2.Stmt ΓH ΛH σH := fun l => match l with
    | .inl lc => Prog.compile copyProg (fun x => .inl x) (.inr (.inl M₁.tm.main)) lc
    | .inr (.inl l₁) => E₁.liftStmt (M₁.tm.m l₁)
    | .inr (.inr (.inl l₂)) => E₂.liftStmt (M₂.tm.m l₂)
    | .inr (.inr (.inr (.inl lg))) =>
      Prog.compile glueProg (fun x => .inr (.inr (.inr (.inl x)))) (.inr (.inr (.inr (.inr ())))) lg
    | .inr (.inr (.inr (.inr ()))) => .halt
  let tm : Turing.FinTM2 :=
    { K := KH
      k₀ := .inl M₁.tm.k₀
      k₁ := .inr (.inr 0)
      Γ := ΓH
      Λ := ΛH
      main := .inl copyProg.start
      σ := σH
      initialState := (M₁.tm.initialState, M₂.tm.initialState, none)
      m := mH }
  { tm := tm
    stkFin := fun k => match k with
      | .inl _ => inferInstance
      | .inr (.inl _) => inferInstance
      | .inr (.inr _) => inferInstanceAs (Fintype Bool)
    inEquiv := M₁.inEquiv
    outEquiv := Equiv.refl Bool
    time := (Polynomial.C 4 + Polynomial.C 4 * Polynomial.X) + M₁.time + M₂.time +
      (Polynomial.C 9 + Polynomial.C 4 * M₁.lenPoly + Polynomial.C 4 * M₂.lenPoly) + 1
    outputs x := by
      let cfg₀ := Turing.initList tm (x.map M₁.inEquiv.invFun)
      let s₀ : TMState KH ΓH σH := ⟨cfg₀.var, cfg₀.stk⟩
      have hs₀_empty : s₀.stk (.inr (.inr 1)) = [] ∧ s₀.stk (.inr (.inl M₂.tm.k₀)) = [] := by
        dsimp [s₀, cfg₀, Turing.initList, tm]
        exact ⟨rfl, rfl⟩
      have hcopy := (copyStkProg_spec R (.inl M₁.tm.k₀) (.inr (.inl M₂.tm.k₀)) (.inr (.inr 1))
        (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
        M₁.inEquiv M₁.inEquiv.invFun M₂.inEquiv.invFun _root_.id _root_.id
        (fun a => M₁.inEquiv.symm_apply_apply a) (fun _ => rfl)).run
        mH (fun l => .inl l) (.inr (.inl M₁.tm.main)) (fun _ => rfl) s₀ hs₀_empty
      rcases hcopy.ok with ⟨hc_src, hc_dst, hc_buf, hc_other, hc_var⟩
      have hvar1_get : E₁.getVar hcopy.final.var = M₁.tm.initialState := by
        rw [hc_var]; rfl
      have hS1_in : hcopy.final.stk (E₁.embK M₁.tm.k₀) =
          (x.map M₁.inEquiv.invFun).map (E₁.eqΓ M₁.tm.k₀) := by
        dsimp [E₁]
        rw [hc_src]
        simp [s₀, cfg₀, Turing.initList, tm]
      have hS1_empty : ∀ k : M₁.tm.K, k ≠ M₁.tm.k₀ → hcopy.final.stk (E₁.embK k) = [] := by
        intro k hk
        dsimp [E₁]
        rw [hc_other (.inl k) (fun h => hk (Sum.inl.inj h)) (fun h => by cases h) (fun h => by cases h)]
        dsimp [s₀, cfg₀, Turing.initList, tm]
        exact dif_neg (fun h => hk (Sum.inl.inj h))
      let r₁ := E₁.run mH (fun _ => rfl) (x.map M₁.inEquiv.invFun)
        ((f x).map M₁.outEquiv.invFun) (M₁.time.eval x.length) (M₁.outputs x)
        hcopy.final.var hcopy.final.stk hvar1_get hS1_in hS1_empty
      have hcfg₀ : cfg₀ = ⟨some (.inl copyProg.start), s₀.var, s₀.stk⟩ := rfl
      have hev01 := StateTransition.EvalsToInTime.trans (Turing.TM2.step mH)
        (4 + 4 * (s₀.stk (.inl M₁.tm.k₀)).length) (M₁.time.eval x.length)
        cfg₀ ⟨some (.inr (.inl M₁.tm.main)), hcopy.final.var, hcopy.final.stk⟩
        (some r₁.final) (by rw [hcfg₀]; exact hcopy.eval) r₁.eval
      have hr₁_out : r₁.final.stk (.inl M₁.tm.k₁) = (f x).map M₁.outEquiv.invFun := by
        simpa [E₁] using r₁.stk_out
      have hr₁_fr : r₁.final.var.2 = (M₂.tm.initialState, none) :=
        r₁.frame_eq.trans (by rw [hc_var]; rfl)
      have hvar2_get : E₂.getVar r₁.final.var = M₂.tm.initialState := by
        dsimp [E₂]; exact congrArg Prod.fst hr₁_fr
      have hS2_in : r₁.final.stk (E₂.embK M₂.tm.k₀) =
          (x.map M₂.inEquiv.invFun).map (E₂.eqΓ M₂.tm.k₀) := by
        dsimp [E₂]
        rw [r₁.stk_other (.inr (.inl M₂.tm.k₀)) (fun _ h => by cases h), hc_dst]
        simp [s₀, cfg₀, Turing.initList, tm, List.map_map]
      have hS2_empty : ∀ k : M₂.tm.K, k ≠ M₂.tm.k₀ → r₁.final.stk (E₂.embK k) = [] := by
        intro k hk
        dsimp [E₂]
        rw [r₁.stk_other (.inr (.inl k)) (fun _ h => by cases h)]
        rw [hc_other (.inr (.inl k)) (fun h => by cases h) (fun h => hk (Sum.inl.inj (Sum.inr.inj h)))
          (fun h => by cases h)]
        dsimp [s₀, cfg₀, Turing.initList, tm]
      let r₂ := E₂.run mH (fun _ => rfl) (x.map M₂.inEquiv.invFun)
        ((g x).map M₂.outEquiv.invFun) (M₂.time.eval x.length) (M₂.outputs x)
        r₁.final.var r₁.final.stk hvar2_get hS2_in hS2_empty
      have hcfg1 : r₁.final = ⟨some (.inr (.inr (.inl M₂.tm.main))), r₁.final.var, r₁.final.stk⟩ := by
        rcases h : r₁.final with ⟨l, v, st⟩
        have hl := r₁.l_eq; rw [h] at hl; dsimp [E₁] at hl
        exact congrArg (fun ll => (⟨ll, v, st⟩ : tm.Cfg)) hl
      have hev012 := StateTransition.EvalsToInTime.trans (Turing.TM2.step mH)
        (M₁.time.eval x.length + (4 + 4 * (s₀.stk (.inl M₁.tm.k₀)).length))
        (M₂.time.eval x.length) cfg₀ ⟨some (.inr (.inr (.inl M₂.tm.main))), r₁.final.var, r₁.final.stk⟩
        (some r₂.final)
        (by rw [← hcfg1]; exact hev01) r₂.eval
      let s₂ : TMState KH ΓH σH := ⟨r₂.final.var, r₂.final.stk⟩
      have hs₂_buf : s₂.stk (.inr (.inr 1)) = [] := by
        dsimp [s₂]
        rw [r₂.stk_other (.inr (.inr 1)) (fun _ h => by cases h),
          r₁.stk_other (.inr (.inr 1)) (fun _ h => by cases h), hc_buf]
      have hs₂_kOut : s₂.stk (.inr (.inr 0)) = [] := by
        dsimp [s₂]
        rw [r₂.stk_other (.inr (.inr 0)) (fun _ h => by cases h),
          r₁.stk_other (.inr (.inr 0)) (fun _ h => by cases h)]
        rw [hc_other (.inr (.inr 0)) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)]
        dsimp [s₀, cfg₀, Turing.initList, tm]
      have hs₂_out1 : s₂.stk (.inl M₁.tm.k₁) = (f x).map M₁.outEquiv.invFun := by
        dsimp [s₂]; exact (r₂.stk_other (.inl M₁.tm.k₁) (fun _ h => by cases h)).trans hr₁_out
      have hs₂_out2 : s₂.stk (.inr (.inl M₂.tm.k₁)) = (g x).map M₂.outEquiv.invFun := by
        have h := r₂.stk_out
        dsimp [E₂] at h
        rw [List.map_id] at h
        exact h
      have hspecGlue : Spec glueProg
          (fun s => s.stk (.inr (.inr 1)) = [] ∧ s.stk (.inr (.inr 0)) = [])
          (fun s s' =>
            s'.stk (.inr (.inl M₂.tm.k₁)) = [] ∧
            s'.stk (.inl M₁.tm.k₁) = [] ∧
            s'.stk (.inr (.inr 1)) = [] ∧
            s'.stk (.inr (.inr 0)) = encodePair ((s.stk (.inl M₁.tm.k₁)).map M₁.outEquiv)
              ((s.stk (.inr (.inl M₂.tm.k₁))).map M₂.outEquiv) ∧
            (∀ j, j ≠ .inr (.inl M₂.tm.k₁) → j ≠ .inl M₁.tm.k₁ → j ≠ .inr (.inr 1) → j ≠ .inr (.inr 0) →
              s'.stk j = s.stk j) ∧
            s'.var = R.set s.var none)
          (fun s => 9 + 4 * (s.stk (.inl M₁.tm.k₁)).length + 4 * (s.stk (.inr (.inl M₂.tm.k₁))).length) := by
        let p1 : Prog KH ΓH σH := moveOrderMapProg R (.inr (.inl M₂.tm.k₁)) (.inr (.inr 1)) (.inr (.inr 0)) M₂.outEquiv _root_.id _root_.id _root_.id
        let p2 : Prog KH ΓH σH := .act (.push (.inr (.inr 0)) (fun _ => false))
        let p3 : Prog KH ΓH σH := moveRevMapProg R (.inl M₁.tm.k₁) (.inr (.inr 1)) M₁.outEquiv _root_.id
        let p4 : Prog KH ΓH σH := pushTaggedLoopProg R (.inr (.inr 1)) (.inr (.inr 0)) _root_.id _root_.id
        have sp1₀ := moveOrderMapProg_spec (K := KH) (Γ := ΓH) R (.inr (.inl M₂.tm.k₁)) (.inr (.inr 1)) (.inr (.inr 0))
          (fun h => by cases h) (fun h => absurd (Sum.inr.inj (Sum.inr.inj h)) (by decide)) (fun h => by cases h)
          M₂.outEquiv _root_.id _root_.id _root_.id (fun _ => rfl)
        have sp1 : Spec p1 (fun s => s.stk (.inr (.inr 1)) = [])
            (fun s s' => s'.stk (.inr (.inl M₂.tm.k₁)) = [] ∧ s'.stk (.inr (.inr 1)) = [] ∧
              s'.stk (.inr (.inr 0)) = (s.stk (.inr (.inl M₂.tm.k₁))).map M₂.outEquiv ++ s.stk (.inr (.inr 0)) ∧
              (∀ j, j ≠ .inr (.inl M₂.tm.k₁) → j ≠ .inr (.inr 1) → j ≠ .inr (.inr 0) → s'.stk j = s.stk j) ∧
              s'.var = R.set s.var none)
            (fun s => 4 + 4 * (s.stk (.inr (.inl M₂.tm.k₁))).length) := sp1₀
        have sp3 := moveRevMapProg_spec (K := KH) (Γ := ΓH) R (.inl M₁.tm.k₁) (.inr (.inr 1)) (fun h => by cases h)
          M₁.outEquiv _root_.id
        have sp4 := pushTaggedLoopProg_spec (K := KH) (Γ := ΓH) R (.inr (.inr 1)) (.inr (.inr 0))
          (fun h => absurd (Sum.inr.inj (Sum.inr.inj h)) (by decide)) _root_.id _root_.id
        have sp34 : Spec (.seq p3 p4) (fun s => s.stk (.inr (.inr 1)) = [])
            (fun s s' => s'.stk (.inl M₁.tm.k₁) = [] ∧ s'.stk (.inr (.inr 1)) = [] ∧
              s'.stk (.inr (.inr 0)) = ((s.stk (.inl M₁.tm.k₁)).map M₁.outEquiv).flatMap (fun b => [true, b]) ++ s.stk (.inr (.inr 0)) ∧
              (∀ j, j ≠ .inl M₁.tm.k₁ → j ≠ .inr (.inr 1) → j ≠ .inr (.inr 0) → s'.stk j = s.stk j) ∧
              s'.var = R.set s.var none)
            (fun s => 4 + 4 * (s.stk (.inl M₁.tm.k₁)).length) := by
          refine Spec.weaken
            (Spec.seq (totalTime := fun s => 4 + 4 * (s.stk (.inl M₁.tm.k₁)).length)
              (Spec.weakenPre sp3 (fun _ _ => trivial))
              sp4
              (fun _ _ _ _ => trivial)
              (fun s s₁ hbuf0 ⟨_, hbuf1, _, _⟩ => by
                rw [hbuf1, hbuf0]
                simp only [List.append_nil, List.length_map, List.length_reverse]
                omega))
            (fun _ h => h)
            (fun s s' hbuf0 ⟨smid, ⟨hsrcm, hbufm, hotherm, hvarm⟩, hbuf', hout', hother', hvar'⟩ => by
              have hsrc' : s'.stk (.inl M₁.tm.k₁) = [] := by
                rw [hother' (.inl M₁.tm.k₁) (fun h => by cases h) (fun h => by cases h), hsrcm]
              have hout_eq : s'.stk (.inr (.inr 0)) =
                  ((s.stk (.inl M₁.tm.k₁)).map M₁.outEquiv).flatMap (fun b => [true, b]) ++ s.stk (.inr (.inr 0)) := by
                rw [hout', hbufm, hbuf0, List.append_nil, hotherm (.inr (.inr 0)) (fun h => by cases h)
                  (fun h => absurd (Sum.inr.inj (Sum.inr.inj h)) (by decide))]
                simp only [id_eq, List.map_reverse, List.reverse_reverse, List.flatMap_map]
                rfl
              refine ⟨hsrc', hbuf', hout_eq, fun j hj1 hj2 hj3 => ?_, ?_⟩
              · rw [hother' j hj2 hj3, hotherm j hj1 hj2]
              · rw [hvar', hvarm]; exact R.ext _ _ (by simp [R.frame_set]) (by simp [R.get_set]))
            (fun _ _ => le_rfl)
        have sp2 : Spec p2 (fun s => s.stk (.inr (.inr 1)) = [])
            (fun s s' => s' = (Act.push (K := KH) (Γ := ΓH) (.inr (.inr 0)) (fun _ => false)).eval s)
            (fun _ => 1) := Spec.weakenPre (Spec.act _) (fun _ _ => trivial)
        have sp234 : Spec (.seq p2 (.seq p3 p4)) (fun s => s.stk (.inr (.inr 1)) = [])
            (fun s s' => s'.stk (.inl M₁.tm.k₁) = [] ∧ s'.stk (.inr (.inr 1)) = [] ∧
              s'.stk (.inr (.inr 0)) = ((s.stk (.inl M₁.tm.k₁)).map M₁.outEquiv).flatMap (fun b => [true, b]) ++
                (false :: s.stk (.inr (.inr 0))) ∧
              (∀ j, j ≠ .inl M₁.tm.k₁ → j ≠ .inr (.inr 1) → j ≠ .inr (.inr 0) → s'.stk j = s.stk j) ∧
              s'.var = R.set s.var none)
            (fun s => 5 + 4 * (s.stk (.inl M₁.tm.k₁)).length) := by
          refine Spec.weaken
            (Spec.seq (totalTime := fun s => 5 + 4 * (s.stk (.inl M₁.tm.k₁)).length)
              sp2
              sp34
              (fun s s₁ hbuf0 hs₁ => by
                subst hs₁
                have hne : (.inr (.inr 1) : KH) ≠ .inr (.inr 0) :=
                  fun h => absurd (Sum.inr.inj (Sum.inr.inj h)) (by decide)
                simp [Act.eval, Function.update_of_ne hne, hbuf0])
              (fun s s₁ _ hs₁ => by
                subst hs₁
                simp [Act.eval]
                omega))
            (fun _ h => h)
            (fun s s' _ ⟨smid, hsmid, hsrc', hbuf', hout', hother', hvar'⟩ => by
              subst hsmid
              refine ⟨hsrc', hbuf', ?_, fun j hj1 hj2 hj3 => ?_, ?_⟩
              · rw [hout']
                simp [Act.eval, Function.update_self]
              · rw [hother' j hj1 hj2 hj3]
                simp [Act.eval, Function.update_of_ne hj3]
              · rw [hvar']; rfl)
            (fun _ _ => le_rfl)
        refine Spec.weaken
          (Spec.seq (totalTime := fun s => 9 + 4 * (s.stk (.inl M₁.tm.k₁)).length + 4 * (s.stk (.inr (.inl M₂.tm.k₁))).length)
            sp1 sp234
            (fun _ _ _ ⟨_, hbuf1, _⟩ => hbuf1)
            (fun s s₁ _ ⟨_, _, _, hother1, _⟩ => by
              rw [hother1 (.inl M₁.tm.k₁) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)]
              omega))
          (fun _ ⟨h, _⟩ => h)
          (fun s s' ⟨_, hOut0⟩ ⟨smid, ⟨hk2m, hbufm, houtm, hotherm, hvarm⟩, hk1', hbuf', hout', hother', hvar'⟩ => by
            refine ⟨?_, hk1', hbuf', ?_, fun j hj1 hj2 hj3 hj4 => ?_, ?_⟩
            · rw [hother' (.inr (.inl M₂.tm.k₁)) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h), hk2m]
            · rw [hout', hotherm (.inl M₁.tm.k₁) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h),
                houtm, hOut0, List.append_nil]
              simp [encodePair]
            · rw [hother' j hj2 hj3 hj4, hotherm j hj1 hj3 hj4]
            · rw [hvar', hvarm]; exact R.ext _ _ (by simp [R.frame_set]) (by simp [R.get_set]))
          (fun _ _ => le_rfl)
      have hglue := hspecGlue.run mH (fun l => .inr (.inr (.inr (.inl l))))
        (.inr (.inr (.inr (.inr ())))) (fun _ => rfl) s₂ ⟨hs₂_buf, hs₂_kOut⟩
      rcases hglue.ok with ⟨hg_2, hg_1, hg_buf, hg_out, hg_other, hg_var⟩
      have hcfg2 : r₂.final = ⟨some (.inr (.inr (.inr (.inl glueProg.start)))), s₂.var, s₂.stk⟩ := by
        rcases h : r₂.final with ⟨l, v, st⟩
        have hl := r₂.l_eq; rw [h] at hl; dsimp [E₂] at hl
        dsimp only [s₂]; rw [h]; exact congrArg (fun ll => (⟨ll, v, st⟩ : tm.Cfg)) hl
      have hev0123 := StateTransition.EvalsToInTime.trans (Turing.TM2.step mH)
        (M₂.time.eval x.length + (M₁.time.eval x.length + (4 + 4 * (s₀.stk (.inl M₁.tm.k₀)).length)))
        (9 + 4 * (s₂.stk (.inl M₁.tm.k₁)).length + 4 * (s₂.stk (.inr (.inl M₂.tm.k₁))).length)
        cfg₀ r₂.final
        (some ⟨some (.inr (.inr (.inr (.inr ())))), hglue.final.var, hglue.final.stk⟩)
        hev012 (by rw [hcfg2]; exact hglue.eval)
      have hhalt_cfg : (⟨none, hglue.final.var, hglue.final.stk⟩ : tm.Cfg) =
          Turing.haltList tm ((encodePair (f x) (g x)).map (Equiv.refl Bool).invFun) := by
        have hvar_fin : hglue.final.var = tm.initialState := by
          have hv2 : r₂.final.var = (M₁.tm.initialState, M₂.tm.initialState, none) :=
            E₂.var_ext _ _ (r₂.frame_eq.trans (by rw [← hr₁_fr]; exact Prod.ext r₁.var_eq rfl)) r₂.var_eq
          dsimp only [s₂] at hg_var
          rw [hg_var, hv2]
          rfl
        have hstk_fin : hglue.final.stk =
            (Turing.haltList tm ((encodePair (f x) (g x)).map (Equiv.refl Bool).invFun)).stk := by
          have hhalt_ne : ∀ (k : KH) (out : List (tm.Γ tm.k₁)), k ≠ .inr (.inr 0) →
              (Turing.haltList tm out).stk k = [] := fun k out hk => by
            dsimp [Turing.haltList, tm]; exact dif_neg hk
          funext k
          cases k with
          | inl k₁ =>
            rw [hhalt_ne (.inl k₁) _ (fun h => by cases h)]
            by_cases hk₁ : k₁ = M₁.tm.k₁
            · subst hk₁; exact hg_1
            · rw [hg_other (.inl k₁) (fun h => by cases h) (fun h => hk₁ (Sum.inl.inj h))
                (fun h => by cases h) (fun h => by cases h)]
              dsimp [s₂]
              rw [r₂.stk_other (.inl k₁) (fun _ h => by cases h)]
              exact r₁.stk_empty k₁ hk₁
          | inr k' =>
            cases k' with
            | inl k₂ =>
              rw [hhalt_ne (.inr (.inl k₂)) _ (fun h => by cases h)]
              by_cases hk₂ : k₂ = M₂.tm.k₁
              · subst hk₂; exact hg_2
              · rw [hg_other (.inr (.inl k₂)) (fun h => hk₂ (Sum.inl.inj (Sum.inr.inj h)))
                  (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)]
                dsimp [s₂]
                exact r₂.stk_empty k₂ hk₂
            | inr i =>
              fin_cases i
              · dsimp [Turing.haltList, tm]
                rw [hg_out, hs₂_out1, hs₂_out2]
                simp [List.map_map]
              · dsimp only
                rw [hhalt_ne _ _ (fun h => by have h' := congrArg Fin.val (Sum.inr.inj (Sum.inr.inj h)); simp at h')]
                exact hg_buf
        change ({ l := none, var := hglue.final.var, stk := hglue.final.stk } : tm.Cfg) =
          { l := none, var := tm.initialState,
            stk := (Turing.haltList tm ((encodePair (f x) (g x)).map (Equiv.refl Bool).invFun)).stk }
        rw [hvar_fin, hstk_fin]
      have hstep_halt : Turing.TM2.step mH
          ⟨some (.inr (.inr (.inr (.inr ())))), hglue.final.var, hglue.final.stk⟩ =
          some (Turing.haltList tm ((encodePair (f x) (g x)).map (Equiv.refl Bool).invFun)) := by
        rw [Turing.TM2.step]; dsimp only [mH, Turing.TM2.stepAux]; exact congrArg some hhalt_cfg
      have htot := StateTransition.EvalsToInTime.trans (Turing.TM2.step mH)
        ((9 + 4 * (s₂.stk (.inl M₁.tm.k₁)).length + 4 * (s₂.stk (.inr (.inl M₂.tm.k₁))).length) +
          (M₂.time.eval x.length + (M₁.time.eval x.length + (4 + 4 * (s₀.stk (.inl M₁.tm.k₀)).length))))
        1 cfg₀ ⟨some (.inr (.inr (.inr (.inr ())))), hglue.final.var, hglue.final.stk⟩
        (some (Turing.haltList tm ((encodePair (f x) (g x)).map (Equiv.refl Bool).invFun)))
        hev0123 (evalsToInTime_step hstep_halt)
      have hs0_len : (s₀.stk (.inl M₁.tm.k₀)).length = x.length := by
        simp [s₀, cfg₀, Turing.initList, tm]
      have hs2_len1 : (s₂.stk (.inl M₁.tm.k₁)).length ≤ M₁.lenPoly.eval x.length := by
        rw [hs₂_out1, List.length_map]; exact M₁.output_length_bound x
      have hs2_len2 : (s₂.stk (.inr (.inl M₂.tm.k₁))).length ≤ M₂.lenPoly.eval x.length := by
        rw [hs₂_out2, List.length_map]; exact M₂.output_length_bound x
      refine evalsToInTime_mono ?_ htot
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        Polynomial.eval_one]
      omega }

theorem IsPolyTimeFn.pair {f g : List Bool → List Bool}
    (hf : IsPolyTimeFn f) (hg : IsPolyTimeFn g) : IsPolyTimeFn (fun x => encodePair (f x) (g x)) :=
  let ⟨M₁⟩ := hf; let ⟨M₂⟩ := hg; ⟨M₁.pair M₂⟩

/-- Conditional combinator: computes `fun x => if c x then ft x else ff x` in polynomial time. -/
noncomputable def PolyTimeTM.ite {c : List Bool → Bool} {ft ff : List Bool → List Bool}
    (Mc : PolyTimeTM (fun x => [c x])) (Mt : PolyTimeTM ft) (Mf : PolyTimeTM ff) :
    PolyTimeTM (fun x => if c x then ft x else ff x) :=
  letI := Mc.tm.kDecidableEq
  letI := Mc.tm.kFin
  letI := Mc.tm.ΛFin
  letI := Mc.tm.σFin
  letI := Mc.stkFin
  letI := Mt.tm.kDecidableEq
  letI := Mt.tm.kFin
  letI := Mt.tm.ΛFin
  letI := Mt.tm.σFin
  letI := Mt.stkFin
  letI := Mf.tm.kDecidableEq
  letI := Mf.tm.kFin
  letI := Mf.tm.ΛFin
  letI := Mf.tm.σFin
  letI := Mf.stkFin
  let KH := Mc.tm.K ⊕ Mt.tm.K ⊕ Mf.tm.K ⊕ Fin 2
  let ΓH : KH → Type := fun k => match k with
    | .inl kc => Mc.tm.Γ kc
    | .inr (.inl kt) => Mt.tm.Γ kt
    | .inr (.inr (.inl kf)) => Mf.tm.Γ kf
    | .inr (.inr (.inr _)) => Bool
  let σH := Mc.tm.σ × Mt.tm.σ × Mf.tm.σ × Bool × Option Bool
  let R : RegBoolAcc σH (Mc.tm.σ × Mt.tm.σ × Mf.tm.σ × Bool) :=
    { get := fun v => v.2.2.2.2
      set := fun v o => (v.1, v.2.1, v.2.2.1, v.2.2.2.1, o)
      frame := fun v => (v.1, v.2.1, v.2.2.1, v.2.2.2.1)
      get_set := fun _ _ => rfl
      frame_set := fun _ _ => rfl
      ext := fun s₁ s₂ hf hg => by
        rcases s₁ with ⟨a₁, b₁, c₁, d₁, e₁⟩
        rcases s₂ with ⟨a₂, b₂, c₂, d₂, e₂⟩
        simp only [Prod.mk.injEq] at hf
        rcases hf with ⟨rfl, rfl, rfl, rfl⟩
        dsimp at hg; subst hg; rfl }
  let copyProg : Prog KH ΓH σH :=
    copyStkProg R (.inl Mc.tm.k₀) (.inr (.inr (.inr 0))) (.inr (.inr (.inr 1)))
      Mc.inEquiv Mc.inEquiv.invFun _root_.id _root_.id _root_.id
  let prepProg : Prog KH ΓH σH :=
    .seq (.act (.peek (.inl Mc.tm.k₁) (fun v o => (v.1, v.2.1, v.2.2.1, (o.map Mc.outEquiv).getD false, v.2.2.2.2))))
      (.seq (clearStkProg ΓH R (.inl Mc.tm.k₁))
        (.ite (fun v => v.2.2.2.1)
          (moveOrderMapProg R (.inr (.inr (.inr 0))) (.inr (.inr (.inr 1))) (.inr (.inl Mt.tm.k₀)) _root_.id _root_.id _root_.id Mt.inEquiv.invFun)
          (moveOrderMapProg R (.inr (.inr (.inr 0))) (.inr (.inr (.inr 1))) (.inr (.inr (.inl Mf.tm.k₀))) _root_.id _root_.id _root_.id Mf.inEquiv.invFun)))
  let outTProg : Prog KH ΓH σH :=
    .seq (.act (.load (fun v => (v.1, v.2.1, v.2.2.1, false, v.2.2.2.2))))
      (moveOrderMapProg R (.inr (.inl Mt.tm.k₁)) (.inr (.inr (.inr 1))) (.inr (.inr (.inr 0))) Mt.outEquiv _root_.id _root_.id _root_.id)
  let outFProg : Prog KH ΓH σH :=
    .seq (.act (.load (fun v => (v.1, v.2.1, v.2.2.1, false, v.2.2.2.2))))
      (moveOrderMapProg R (.inr (.inr (.inl Mf.tm.k₁))) (.inr (.inr (.inr 1))) (.inr (.inr (.inr 0))) Mf.outEquiv _root_.id _root_.id _root_.id)
  let ΛH := copyProg.Label ⊕ Mc.tm.Λ ⊕ prepProg.Label ⊕ Unit ⊕ Mt.tm.Λ ⊕ Mf.tm.Λ ⊕
    outTProg.Label ⊕ outFProg.Label ⊕ Unit
  let Ec : TM2Embed Mc.tm KH ΛH σH (Mt.tm.σ × Mf.tm.σ × Bool × Option Bool) ΓH :=
    { embK := Sum.inl
      embK_inj := Sum.inl_injective
      eqΓ := fun _ => Equiv.refl _
      embΛ := fun l => .inr (.inl l)
      next := .inr (.inr (.inl prepProg.start))
      getVar := fun s => s.1
      setVar := fun s v => (v, s.2)
      frame := fun s => s.2
      get_set := fun _ _ => rfl
      frame_set := fun _ _ => rfl
      var_ext := fun _ _ hf hg => Prod.ext hg hf }
  let Et : TM2Embed Mt.tm KH ΛH σH (Mc.tm.σ × Mf.tm.σ × Bool × Option Bool) ΓH :=
    { embK := fun k => .inr (.inl k)
      embK_inj := fun _ _ h => Sum.inl.inj (Sum.inr.inj h)
      eqΓ := fun _ => Equiv.refl _
      embΛ := fun l => .inr (.inr (.inr (.inr (.inl l))))
      next := .inr (.inr (.inr (.inr (.inr (.inr (.inl outTProg.start))))))
      getVar := fun s => s.2.1
      setVar := fun s v => (s.1, v, s.2.2)
      frame := fun s => (s.1, s.2.2)
      get_set := fun _ _ => rfl
      frame_set := fun _ _ => rfl
      var_ext := fun s₁ s₂ hf hg => by
        rcases s₁ with ⟨a₁, b₁, c₁⟩
        rcases s₂ with ⟨a₂, b₂, c₂⟩
        simp only [Prod.mk.injEq] at hf
        rcases hf with ⟨rfl, rfl⟩
        dsimp at hg; subst hg; rfl }
  let Ef : TM2Embed Mf.tm KH ΛH σH (Mc.tm.σ × Mt.tm.σ × Bool × Option Bool) ΓH :=
    { embK := fun k => .inr (.inr (.inl k))
      embK_inj := fun _ _ h => Sum.inl.inj (Sum.inr.inj (Sum.inr.inj h))
      eqΓ := fun _ => Equiv.refl _
      embΛ := fun l => .inr (.inr (.inr (.inr (.inr (.inl l)))))
      next := .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl outFProg.start)))))))
      getVar := fun s => s.2.2.1
      setVar := fun s v => (s.1, s.2.1, v, s.2.2.2)
      frame := fun s => (s.1, s.2.1, s.2.2.2)
      get_set := fun _ _ => rfl
      frame_set := fun _ _ => rfl
      var_ext := fun s₁ s₂ hf hg => by
        rcases s₁ with ⟨a₁, b₁, c₁, d₁⟩
        rcases s₂ with ⟨a₂, b₂, c₂, d₂⟩
        simp only [Prod.mk.injEq] at hf
        rcases hf with ⟨rfl, rfl, rfl⟩
        dsimp at hg; subst hg; rfl }
  let haltLbl : ΛH := .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ())))))))
  let branchLbl : ΛH := .inr (.inr (.inr (.inl ())))
  let mH : ΛH → Turing.TM2.Stmt ΓH ΛH σH := fun l => match l with
    | .inl lc => Prog.compile copyProg (fun x => .inl x) (.inr (.inl Mc.tm.main)) lc
    | .inr (.inl l₁) => Ec.liftStmt (Mc.tm.m l₁)
    | .inr (.inr (.inl lp)) => Prog.compile prepProg (fun x => .inr (.inr (.inl x))) branchLbl lp
    | .inr (.inr (.inr (.inl ()))) =>
      .branch (fun v => v.2.2.2.1)
        (.goto (fun _ => .inr (.inr (.inr (.inr (.inl Mt.tm.main))))))
        (.goto (fun _ => .inr (.inr (.inr (.inr (.inr (.inl Mf.tm.main)))))))
    | .inr (.inr (.inr (.inr (.inl lt)))) => Et.liftStmt (Mt.tm.m lt)
    | .inr (.inr (.inr (.inr (.inr (.inl lf))))) => Ef.liftStmt (Mf.tm.m lf)
    | .inr (.inr (.inr (.inr (.inr (.inr (.inl lto)))))) =>
      Prog.compile outTProg (fun x => .inr (.inr (.inr (.inr (.inr (.inr (.inl x))))))) haltLbl lto
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl lfo))))))) =>
      Prog.compile outFProg (fun x => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x)))))))) haltLbl lfo
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ()))))))) => .halt
  let tm : Turing.FinTM2 :=
    { K := KH
      k₀ := .inl Mc.tm.k₀
      k₁ := .inr (.inr (.inr 0))
      Γ := ΓH
      Λ := ΛH
      main := .inl copyProg.start
      σ := σH
      initialState := (Mc.tm.initialState, Mt.tm.initialState, Mf.tm.initialState, false, none)
      m := mH }
  { tm := tm
    stkFin := fun k => match k with
      | .inl _ => inferInstance
      | .inr (.inl _) => inferInstance
      | .inr (.inr (.inl _)) => inferInstance
      | .inr (.inr (.inr _)) => inferInstanceAs (Fintype Bool)
    inEquiv := Mc.inEquiv
    outEquiv := Equiv.refl Bool
    time := (Polynomial.C 4 + Polynomial.C 4 * Polynomial.X) + Mc.time +
      (Polynomial.C 12 + Polynomial.C 4 * Polynomial.X) + 1 +
      (Mt.time + Mf.time) + (Polynomial.C 5 + Polynomial.C 4 * (Mt.lenPoly + Mf.lenPoly)) + 1
    outputs x := by
      let cfg₀ := Turing.initList tm (x.map Mc.inEquiv.invFun)
      let s₀ : TMState KH ΓH σH := ⟨cfg₀.var, cfg₀.stk⟩
      have hs₀_empty : s₀.stk (.inr (.inr (.inr 1))) = [] ∧ s₀.stk (.inr (.inr (.inr 0))) = [] := by
        dsimp [s₀, cfg₀, Turing.initList, tm]; exact ⟨rfl, rfl⟩
      have hcopy := (copyStkProg_spec R (.inl Mc.tm.k₀) (.inr (.inr (.inr 0))) (.inr (.inr (.inr 1)))
        (fun h => by cases h) (fun h => by cases h) (fun h => absurd (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj h))) (by decide))
        Mc.inEquiv Mc.inEquiv.invFun _root_.id _root_.id _root_.id
        (fun a => Mc.inEquiv.symm_apply_apply a) (fun _ => rfl)).run
        mH (fun l => .inl l) (.inr (.inl Mc.tm.main)) (fun _ => rfl) s₀ hs₀_empty
      rcases hcopy.ok with ⟨hc_src, hc_out, hc_buf, hc_other, hc_var⟩
      have hvarc_get : Ec.getVar hcopy.final.var = Mc.tm.initialState := by
        rw [hc_var]; rfl
      have hSc_in : hcopy.final.stk (Ec.embK Mc.tm.k₀) =
          (x.map Mc.inEquiv.invFun).map (Ec.eqΓ Mc.tm.k₀) := by
        dsimp [Ec]; rw [hc_src]; simp [s₀, cfg₀, Turing.initList, tm]
      have hSc_empty : ∀ k : Mc.tm.K, k ≠ Mc.tm.k₀ → hcopy.final.stk (Ec.embK k) = [] := by
        intro k hk; dsimp [Ec]
        rw [hc_other (.inl k) (fun h => hk (Sum.inl.inj h)) (fun h => by cases h) (fun h => by cases h)]
        dsimp [s₀, cfg₀, Turing.initList, tm]; exact dif_neg (fun h => hk (Sum.inl.inj h))
      let rc := Ec.run mH (fun _ => rfl) (x.map Mc.inEquiv.invFun)
        ([c x].map Mc.outEquiv.invFun) (Mc.time.eval x.length) (Mc.outputs x)
        hcopy.final.var hcopy.final.stk hvarc_get hSc_in hSc_empty
      have hcfg₀ : cfg₀ = ⟨some (.inl copyProg.start), s₀.var, s₀.stk⟩ := rfl
      have hev0c := StateTransition.EvalsToInTime.trans (Turing.TM2.step mH)
        (4 + 4 * (s₀.stk (.inl Mc.tm.k₀)).length) (Mc.time.eval x.length)
        cfg₀ ⟨some (.inr (.inl Mc.tm.main)), hcopy.final.var, hcopy.final.stk⟩
        (some rc.final) (by rw [hcfg₀]; exact hcopy.eval) rc.eval
      let sc : TMState KH ΓH σH := ⟨rc.final.var, rc.final.stk⟩
      have hsc_out : sc.stk (.inr (.inr (.inr 0))) = x := by
        dsimp [sc]
        rw [rc.stk_other (.inr (.inr (.inr 0))) (fun _ h => by cases h), hc_out]
        simp [s₀, cfg₀, Turing.initList, tm, List.map_map]
      have hsc_buf : sc.stk (.inr (.inr (.inr 1))) = [] := by
        dsimp [sc]; rw [rc.stk_other (.inr (.inr (.inr 1))) (fun _ h => by cases h), hc_buf]
      have hsc_k1 : sc.stk (.inl Mc.tm.k₁) = [Mc.outEquiv.invFun (c x)] := by
        simpa [Ec, sc] using rc.stk_out
      have hsc_var : sc.var = (Mc.tm.initialState, Mt.tm.initialState, Mf.tm.initialState, false, none) := by
        have hfr : Ec.frame rc.final.var = (Mt.tm.initialState, Mf.tm.initialState, false, none) :=
          rc.frame_eq.trans (by rw [hc_var]; rfl)
        dsimp [Ec] at hfr
        exact Prod.ext rc.var_eq hfr
      have hspecPrep : Spec prepProg
          (fun s => s.stk (.inr (.inr (.inr 1))) = [] ∧ s.stk (.inl Mc.tm.k₁) = [Mc.outEquiv.invFun (c x)])
          (fun s s' =>
            s'.stk (.inl Mc.tm.k₁) = [] ∧ s'.stk (.inr (.inr (.inr 0))) = [] ∧ s'.stk (.inr (.inr (.inr 1))) = [] ∧
            (if c x then s'.stk (.inr (.inl Mt.tm.k₀)) = (s.stk (.inr (.inr (.inr 0)))).map Mt.inEquiv.invFun ++ s.stk (.inr (.inl Mt.tm.k₀)) ∧
              s'.stk (.inr (.inr (.inl Mf.tm.k₀))) = s.stk (.inr (.inr (.inl Mf.tm.k₀)))
             else s'.stk (.inr (.inr (.inl Mf.tm.k₀))) = (s.stk (.inr (.inr (.inr 0)))).map Mf.inEquiv.invFun ++ s.stk (.inr (.inr (.inl Mf.tm.k₀))) ∧
              s'.stk (.inr (.inl Mt.tm.k₀)) = s.stk (.inr (.inl Mt.tm.k₀))) ∧
            (∀ j, j ≠ .inl Mc.tm.k₁ → j ≠ .inr (.inr (.inr 0)) → j ≠ .inr (.inr (.inr 1)) →
              j ≠ .inr (.inl Mt.tm.k₀) → j ≠ .inr (.inr (.inl Mf.tm.k₀)) → s'.stk j = s.stk j) ∧
            s'.var = (s.var.1, s.var.2.1, s.var.2.2.1, c x, none))
          (fun s => 12 + 4 * (s.stk (.inr (.inr (.inr 0)))).length) := by
        let pClr := clearStkProg ΓH R (.inl Mc.tm.k₁)
        let pT : Prog KH ΓH σH := moveOrderMapProg R (.inr (.inr (.inr 0))) (.inr (.inr (.inr 1))) (.inr (.inl Mt.tm.k₀)) _root_.id _root_.id _root_.id Mt.inEquiv.invFun
        let pF : Prog KH ΓH σH := moveOrderMapProg R (.inr (.inr (.inr 0))) (.inr (.inr (.inr 1))) (.inr (.inr (.inl Mf.tm.k₀))) _root_.id _root_.id _root_.id Mf.inEquiv.invFun
        let postIte : TMState KH ΓH σH → TMState KH ΓH σH → Prop := fun s s' =>
          s'.stk (.inr (.inr (.inr 0))) = [] ∧ s'.stk (.inr (.inr (.inr 1))) = [] ∧
          (if s.var.2.2.2.1 then
            s'.stk (.inr (.inl Mt.tm.k₀)) = (s.stk (.inr (.inr (.inr 0)))).map Mt.inEquiv.invFun ++ s.stk (.inr (.inl Mt.tm.k₀)) ∧
            s'.stk (.inr (.inr (.inl Mf.tm.k₀))) = s.stk (.inr (.inr (.inl Mf.tm.k₀)))
           else
            s'.stk (.inr (.inr (.inl Mf.tm.k₀))) = (s.stk (.inr (.inr (.inr 0)))).map Mf.inEquiv.invFun ++ s.stk (.inr (.inr (.inl Mf.tm.k₀))) ∧
            s'.stk (.inr (.inl Mt.tm.k₀)) = s.stk (.inr (.inl Mt.tm.k₀))) ∧
          (∀ j, j ≠ .inr (.inr (.inr 0)) → j ≠ .inr (.inr (.inr 1)) → j ≠ .inr (.inl Mt.tm.k₀) → j ≠ .inr (.inr (.inl Mf.tm.k₀)) →
            s'.stk j = s.stk j) ∧
          s'.var = R.set s.var none
        have spT₀ := moveOrderMapProg_spec (K := KH) (Γ := ΓH) R (.inr (.inr (.inr 0))) (.inr (.inr (.inr 1))) (.inr (.inl Mt.tm.k₀))
          (fun h => absurd (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj h))) (by decide)) (fun h => by cases h) (fun h => by cases h)
          _root_.id _root_.id _root_.id Mt.inEquiv.invFun (fun _ => rfl)
        have spT : Spec pT (fun s => s.stk (.inr (.inr (.inr 1))) = [] ∧ s.var.2.2.2.1 = true) postIte
            (fun s => 4 + 4 * (s.stk (.inr (.inr (.inr 0)))).length) :=
          Spec.weaken spT₀
            (fun _ ⟨h, _⟩ => h)
            (fun s s' ⟨_, hc⟩ ⟨hk, hbuf, hdst, hother, hvar⟩ => by
              refine ⟨hk, hbuf, ?_, fun j hj1 hj2 hj3 hj4 => hother j hj1 hj2 hj3, hvar⟩
              simp [hc, hdst, hother (.inr (.inr (.inl Mf.tm.k₀))) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)])
            (fun _ _ => le_rfl)
        have spF₀ := moveOrderMapProg_spec (K := KH) (Γ := ΓH) R (.inr (.inr (.inr 0))) (.inr (.inr (.inr 1))) (.inr (.inr (.inl Mf.tm.k₀)))
          (fun h => absurd (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj h))) (by decide)) (fun h => by cases h) (fun h => by cases h)
          _root_.id _root_.id _root_.id Mf.inEquiv.invFun (fun _ => rfl)
        have spF : Spec pF (fun s => s.stk (.inr (.inr (.inr 1))) = [] ∧ s.var.2.2.2.1 = false) postIte
            (fun s => 4 + 4 * (s.stk (.inr (.inr (.inr 0)))).length) :=
          Spec.weaken spF₀
            (fun _ ⟨h, _⟩ => h)
            (fun s s' ⟨_, hc⟩ ⟨hk, hbuf, hdst, hother, hvar⟩ => by
              refine ⟨hk, hbuf, ?_, fun j hj1 hj2 hj3 hj4 => hother j hj1 hj2 hj4, hvar⟩
              simp [hc, hdst, hother (.inr (.inl Mt.tm.k₀)) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)])
            (fun _ _ => le_rfl)
        have spIte : Spec (.ite (fun v => v.2.2.2.1) pT pF) (fun s => s.stk (.inr (.inr (.inr 1))) = []) postIte
            (fun s => 5 + 4 * (s.stk (.inr (.inr (.inr 0)))).length) :=
          Spec.weaken (Spec.ite spT spF) (fun _ h => h)
            (fun s s' _ h => by split_ifs at h <;> exact h)
            (fun s _ => by split_ifs <;> omega)
        have sp23 : Spec (.seq pClr (.ite (fun v => v.2.2.2.1) pT pF))
            (fun s => s.stk (.inr (.inr (.inr 1))) = [])
            (fun s s' => s'.stk (.inl Mc.tm.k₁) = [] ∧ s'.stk (.inr (.inr (.inr 0))) = [] ∧ s'.stk (.inr (.inr (.inr 1))) = [] ∧
              (if s.var.2.2.2.1 then
                s'.stk (.inr (.inl Mt.tm.k₀)) = (s.stk (.inr (.inr (.inr 0)))).map Mt.inEquiv.invFun ++ s.stk (.inr (.inl Mt.tm.k₀)) ∧
                s'.stk (.inr (.inr (.inl Mf.tm.k₀))) = s.stk (.inr (.inr (.inl Mf.tm.k₀)))
               else
                s'.stk (.inr (.inr (.inl Mf.tm.k₀))) = (s.stk (.inr (.inr (.inr 0)))).map Mf.inEquiv.invFun ++ s.stk (.inr (.inr (.inl Mf.tm.k₀))) ∧
                s'.stk (.inr (.inl Mt.tm.k₀)) = s.stk (.inr (.inl Mt.tm.k₀))) ∧
              (∀ j, j ≠ .inl Mc.tm.k₁ → j ≠ .inr (.inr (.inr 0)) → j ≠ .inr (.inr (.inr 1)) →
                j ≠ .inr (.inl Mt.tm.k₀) → j ≠ .inr (.inr (.inl Mf.tm.k₀)) → s'.stk j = s.stk j) ∧
              s'.var = R.set s.var none)
            (fun s => 7 + 2 * (s.stk (.inl Mc.tm.k₁)).length + 4 * (s.stk (.inr (.inr (.inr 0)))).length) :=
          Spec.weaken
            (Spec.seq (totalTime := fun s => 7 + 2 * (s.stk (.inl Mc.tm.k₁)).length + 4 * (s.stk (.inr (.inr (.inr 0)))).length)
              (Spec.weakenPre (clearStkProg_spec ΓH R (.inl Mc.tm.k₁)) (fun _ _ => trivial))
              spIte
              (fun s s₁ hbuf ⟨_, hother, _⟩ => by rw [hother (.inr (.inr (.inr 1))) (fun h => by cases h), hbuf])
              (fun s s₁ _ ⟨_, hother, _⟩ => by
                rw [hother (.inr (.inr (.inr 0))) (fun h => by cases h)]; omega))
            (fun _ h => h)
            (fun s s' _ ⟨smid, ⟨hclr, hotherm, hvarm⟩, houts, hbufs, hconds, hothers, hvars⟩ => by
              have hfin_clr : s'.stk (.inl Mc.tm.k₁) = [] := by
                rw [hothers (.inl Mc.tm.k₁) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h), hclr]
              have hvar_eq : smid.var.2.2.2.1 = s.var.2.2.2.1 := by rw [hvarm]
              refine ⟨hfin_clr, houts, hbufs, ?_, fun j hj1 hj2 hj3 hj4 hj5 => ?_, ?_⟩
              · rw [hvar_eq, hotherm (.inr (.inr (.inr 0))) (fun h => by cases h),
                  hotherm (.inr (.inl Mt.tm.k₀)) (fun h => by cases h),
                  hotherm (.inr (.inr (.inl Mf.tm.k₀))) (fun h => by cases h)] at hconds
                exact hconds
              · rw [hothers j hj2 hj3 hj4 hj5, hotherm j hj1]
              · rw [hvars, hvarm])
            (fun _ _ => le_rfl)
        have spPeek : Spec (.act (Act.peek (K := KH) (Γ := ΓH) (.inl Mc.tm.k₁)
              (fun (v : σH) (o : Option (ΓH (.inl Mc.tm.k₁))) =>
                (v.1, v.2.1, v.2.2.1, (o.map Mc.outEquiv).getD false, v.2.2.2.2))))
            (fun s => s.stk (.inr (.inr (.inr 1))) = [] ∧ s.stk (.inl Mc.tm.k₁) = [Mc.outEquiv.invFun (c x)])
            (fun s s' => s' = (Act.peek (K := KH) (Γ := ΓH) (.inl Mc.tm.k₁)
              (fun (v : σH) (o : Option (ΓH (.inl Mc.tm.k₁))) =>
                (v.1, v.2.1, v.2.2.1, (o.map Mc.outEquiv).getD false, v.2.2.2.2))).eval s)
            (fun _ => 1) := Spec.weakenPre (Spec.act _) (fun _ _ => trivial)
        refine Spec.weaken
          (Spec.seq (totalTime := fun s => 12 + 4 * (s.stk (.inr (.inr (.inr 0)))).length)
            spPeek
            sp23
            (fun s s₁ ⟨hbuf0, _⟩ hs₁ => by subst hs₁; exact hbuf0)
            (fun s s₁ ⟨_, hk1⟩ hs₁ => by subst hs₁; simp [Act.eval, hk1]; omega))
          (fun _ h => h)
          (fun s s' ⟨_, hk1⟩ ⟨smid, hsmid, hc1, hc2, hc3, hc4, hc5, hc6⟩ => by
            subst hsmid
            have hflag : (Act.peek (.inl Mc.tm.k₁)
                (fun v o => (v.1, v.2.1, v.2.2.1, (o.map Mc.outEquiv).getD false, v.2.2.2.2))).eval s =
                ⟨(s.var.1, s.var.2.1, s.var.2.2.1, c x, s.var.2.2.2.2), s.stk⟩ := by
              simp [Act.eval, hk1]
            rw [hflag] at hc4 hc5 hc6
            refine ⟨hc1, hc2, hc3, ?_, hc5, ?_⟩
            · simpa using hc4
            · exact hc6)
          (fun _ _ => le_rfl)
      have hprep := hspecPrep.run mH (fun l => .inr (.inr (.inl l))) branchLbl (fun _ => rfl)
        sc ⟨hsc_buf, hsc_k1⟩
      rcases hprep.ok with ⟨hp_c1, hp_out, hp_buf, hp_branch, hp_other, hp_var⟩
      have hcfgs : rc.final = ⟨some (.inr (.inr (.inl prepProg.start))), sc.var, sc.stk⟩ := by
        rcases h : rc.final with ⟨l, v, st⟩
        have hl := rc.l_eq; rw [h] at hl; dsimp [Ec] at hl
        dsimp only [sc]; rw [h]; exact congrArg (fun ll => (⟨ll, v, st⟩ : tm.Cfg)) hl
      have hev_prep := StateTransition.EvalsToInTime.trans (Turing.TM2.step mH)
        (Mc.time.eval x.length + (4 + 4 * (s₀.stk (.inl Mc.tm.k₀)).length))
        (12 + 4 * (sc.stk (.inr (.inr (.inr 0)))).length)
        cfg₀ rc.final (some ⟨some branchLbl, hprep.final.var, hprep.final.stk⟩)
        hev0c (by rw [hcfgs]; exact hprep.eval)
      have hvar_prep : hprep.final.var =
          (Mc.tm.initialState, Mt.tm.initialState, Mf.tm.initialState, c x, none) := by
        rw [hp_var, hsc_var]
      have hhalt_ne : ∀ (k : KH) (out : List (tm.Γ tm.k₁)), k ≠ .inr (.inr (.inr 0)) →
          (Turing.haltList tm out).stk k = [] := fun k out hk => by
        dsimp [Turing.haltList, tm]; exact dif_neg hk
      by_cases hcx : c x = true
      · have hstep_br : Turing.TM2.step mH ⟨some branchLbl, hprep.final.var, hprep.final.stk⟩ =
            some ⟨some (.inr (.inr (.inr (.inr (.inl Mt.tm.main))))), hprep.final.var, hprep.final.stk⟩ := by
          rw [Turing.TM2.step]
          dsimp only [branchLbl, mH, Turing.TM2.stepAux]
          simp [hvar_prep, hcx]
        have hev_br := StateTransition.EvalsToInTime.trans (Turing.TM2.step mH)
          ((12 + 4 * (sc.stk (.inr (.inr (.inr 0)))).length) + (Mc.time.eval x.length + (4 + 4 * (s₀.stk (.inl Mc.tm.k₀)).length)))
          1 cfg₀ ⟨some branchLbl, hprep.final.var, hprep.final.stk⟩
          (some ⟨some (.inr (.inr (.inr (.inr (.inl Mt.tm.main))))), hprep.final.var, hprep.final.stk⟩)
          hev_prep (evalsToInTime_step hstep_br)
        have hvt_get : Et.getVar hprep.final.var = Mt.tm.initialState := by
          dsimp [Et]; rw [hvar_prep]
        have hSt_in : hprep.final.stk (Et.embK Mt.tm.k₀) =
            (x.map Mt.inEquiv.invFun).map (Et.eqΓ Mt.tm.k₀) := by
          dsimp [Et]
          simp only [hcx, ↓reduceIte] at hp_branch
          rw [hp_branch.1, hsc_out]
          dsimp [sc]
          rw [rc.stk_other (.inr (.inl Mt.tm.k₀)) (fun _ h => by cases h)]
          rw [hc_other (.inr (.inl Mt.tm.k₀)) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)]
          dsimp [s₀, cfg₀, Turing.initList, tm]
          simp
        have hSt_empty : ∀ k : Mt.tm.K, k ≠ Mt.tm.k₀ → hprep.final.stk (Et.embK k) = [] := by
          intro k hk; dsimp [Et]
          rw [hp_other (.inr (.inl k)) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
            (fun h => hk (Sum.inl.inj (Sum.inr.inj h))) (fun h => by cases h)]
          dsimp [sc]; rw [rc.stk_other (.inr (.inl k)) (fun _ h => by cases h)]
          rw [hc_other (.inr (.inl k)) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)]
          dsimp [s₀, cfg₀, Turing.initList, tm]
        let rt := Et.run mH (fun _ => rfl) (x.map Mt.inEquiv.invFun)
          ((ft x).map Mt.outEquiv.invFun) (Mt.time.eval x.length) (Mt.outputs x)
          hprep.final.var hprep.final.stk hvt_get hSt_in hSt_empty
        have hev_t := StateTransition.EvalsToInTime.trans (Turing.TM2.step mH)
          (1 + ((12 + 4 * (sc.stk (.inr (.inr (.inr 0)))).length) + (Mc.time.eval x.length + (4 + 4 * (s₀.stk (.inl Mc.tm.k₀)).length))))
          (Mt.time.eval x.length)
          cfg₀ ⟨some (.inr (.inr (.inr (.inr (.inl Mt.tm.main))))), hprep.final.var, hprep.final.stk⟩
          (some rt.final) hev_br rt.eval
        let st : TMState KH ΓH σH := ⟨rt.final.var, rt.final.stk⟩
        have hst_buf : st.stk (.inr (.inr (.inr 1))) = [] := by
          dsimp [st]; rw [rt.stk_other (.inr (.inr (.inr 1))) (fun _ h => by cases h), hp_buf]
        have hspecOutT : Spec outTProg (fun s => s.stk (.inr (.inr (.inr 1))) = [])
            (fun s s' =>
              s'.stk (.inr (.inl Mt.tm.k₁)) = [] ∧ s'.stk (.inr (.inr (.inr 1))) = [] ∧
              s'.stk (.inr (.inr (.inr 0))) = (s.stk (.inr (.inl Mt.tm.k₁))).map Mt.outEquiv ++ s.stk (.inr (.inr (.inr 0))) ∧
              (∀ j, j ≠ .inr (.inl Mt.tm.k₁) → j ≠ .inr (.inr (.inr 1)) → j ≠ .inr (.inr (.inr 0)) → s'.stk j = s.stk j) ∧
              s'.var = (s.var.1, s.var.2.1, s.var.2.2.1, false, none))
            (fun s => 5 + 4 * (s.stk (.inr (.inl Mt.tm.k₁))).length) := by
          have spAct : Spec (.act (.load (K := KH) (Γ := ΓH) (fun v : σH => (v.1, v.2.1, v.2.2.1, false, v.2.2.2.2))))
              (fun s => s.stk (.inr (.inr (.inr 1))) = [])
              (fun s s' => s' = (Act.load (K := KH) (Γ := ΓH) (fun v : σH => (v.1, v.2.1, v.2.2.1, false, v.2.2.2.2))).eval s)
              (fun _ => 1) := Spec.weakenPre (Spec.act _) (fun _ _ => trivial)
          have spMov := moveOrderMapProg_spec (K := KH) (Γ := ΓH) R (.inr (.inl Mt.tm.k₁)) (.inr (.inr (.inr 1))) (.inr (.inr (.inr 0)))
            (fun h => by cases h) (fun h => absurd (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj h))) (by decide)) (fun h => by cases h)
            Mt.outEquiv _root_.id _root_.id _root_.id (fun _ => rfl)
          refine Spec.weaken
            (Spec.seq (totalTime := fun s => 5 + 4 * (s.stk (.inr (.inl Mt.tm.k₁))).length)
              spAct spMov
              (fun s s₁ hbuf0 hs₁ => by subst hs₁; exact hbuf0)
              (fun s s₁ _ hs₁ => by subst hs₁; simp [Act.eval]; omega))
            (fun _ h => h)
            (fun s s' _ ⟨smid, hsmid, h1, h2, h3, h4, h5⟩ => by
              subst hsmid; exact ⟨h1, h2, h3, h4, h5⟩)
            (fun _ _ => le_rfl)
        have houtT := hspecOutT.run mH
          (fun l => .inr (.inr (.inr (.inr (.inr (.inr (.inl l))))))) haltLbl (fun _ => rfl)
          st hst_buf
        rcases houtT.ok with ⟨ht_k1, ht_buf, ht_out, ht_other, ht_var⟩
        have hcfgt : rt.final = ⟨some (.inr (.inr (.inr (.inr (.inr (.inr (.inl outTProg.start))))))), st.var, st.stk⟩ := by
          rcases h : rt.final with ⟨l, v, st'⟩
          have hl := rt.l_eq; rw [h] at hl; dsimp [Et] at hl
          dsimp only [st]; rw [h]; exact congrArg (fun ll => (⟨ll, v, st'⟩ : tm.Cfg)) hl
        have hev_outT := StateTransition.EvalsToInTime.trans (Turing.TM2.step mH)
          (Mt.time.eval x.length + (1 + ((12 + 4 * (sc.stk (.inr (.inr (.inr 0)))).length) +
            (Mc.time.eval x.length + (4 + 4 * (s₀.stk (.inl Mc.tm.k₀)).length)))))
          (5 + 4 * (st.stk (.inr (.inl Mt.tm.k₁))).length)
          cfg₀ rt.final (some ⟨some haltLbl, houtT.final.var, houtT.final.stk⟩)
          hev_t (by rw [hcfgt]; exact houtT.eval)
        have hhalt_cfg : (⟨none, houtT.final.var, houtT.final.stk⟩ : tm.Cfg) =
            Turing.haltList tm (((if c x then ft x else ff x)).map (Equiv.refl Bool).invFun) := by
          have hvar_fin : houtT.final.var = tm.initialState := by
            have hv_t : st.var = (Mc.tm.initialState, Mt.tm.initialState, Mf.tm.initialState, c x, none) := by
              dsimp [st]
              exact Et.var_ext _ _ (rt.frame_eq.trans (by rw [hvar_prep])) rt.var_eq
            dsimp only [st] at ht_var hv_t
            rw [ht_var, hv_t]
          have hstk_fin : houtT.final.stk =
              (Turing.haltList tm (((if c x then ft x else ff x)).map (Equiv.refl Bool).invFun)).stk := by
            funext k
            cases k with
            | inl kc =>
              rw [hhalt_ne (.inl kc) _ (fun h => by cases h)]
              rw [ht_other (.inl kc) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)]
              dsimp [st]; rw [rt.stk_other (.inl kc) (fun _ h => by cases h)]
              by_cases hkc : kc = Mc.tm.k₁
              · subst hkc; exact hp_c1
              · rw [hp_other (.inl kc) (fun h => hkc (Sum.inl.inj h)) (fun h => by cases h)
                  (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)]
                dsimp [sc]; exact rc.stk_empty kc hkc
            | inr k' =>
              cases k' with
              | inl kt =>
                rw [hhalt_ne (.inr (.inl kt)) _ (fun h => by cases h)]
                by_cases hkt : kt = Mt.tm.k₁
                · subst hkt; exact ht_k1
                · rw [ht_other (.inr (.inl kt)) (fun h => hkt (Sum.inl.inj (Sum.inr.inj h)))
                    (fun h => by cases h) (fun h => by cases h)]
                  dsimp [st]; exact rt.stk_empty kt hkt
              | inr k'' =>
                cases k'' with
                | inl kf =>
                  rw [hhalt_ne (.inr (.inr (.inl kf))) _ (fun h => by cases h)]
                  rw [ht_other (.inr (.inr (.inl kf))) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)]
                  dsimp [st]; rw [rt.stk_other (.inr (.inr (.inl kf))) (fun _ h => by cases h)]
                  by_cases hkf : kf = Mf.tm.k₀
                  · subst hkf
                    simp only [hcx, ↓reduceIte] at hp_branch
                    rw [hp_branch.2]
                    dsimp [sc]; rw [rc.stk_other (.inr (.inr (.inl Mf.tm.k₀))) (fun _ h => by cases h)]
                    rw [hc_other (.inr (.inr (.inl Mf.tm.k₀))) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)]
                    dsimp [s₀, cfg₀, Turing.initList, tm]
                  · rw [hp_other (.inr (.inr (.inl kf))) (fun h => by cases h) (fun h => by cases h)
                      (fun h => by cases h) (fun h => by cases h) (fun h => hkf (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj h))))]
                    dsimp [sc]; rw [rc.stk_other (.inr (.inr (.inl kf))) (fun _ h => by cases h)]
                    rw [hc_other (.inr (.inr (.inl kf))) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)]
                    dsimp [s₀, cfg₀, Turing.initList, tm]
                | inr i =>
                  fin_cases i
                  · dsimp [Turing.haltList, tm]
                    rw [ht_out]
                    have hst_out : st.stk (.inr (.inl Mt.tm.k₁)) = (ft x).map Mt.outEquiv.invFun := by
                      dsimp [st]; simpa [Et] using rt.stk_out
                    have hst_kOut : st.stk (.inr (.inr (.inr 0))) = [] := by
                      dsimp [st]; rw [rt.stk_other (.inr (.inr (.inr 0))) (fun _ h => by cases h), hp_out]
                    rw [hst_out, hst_kOut, List.append_nil, List.map_map]
                    simp [hcx]
                  · dsimp only
                    rw [hhalt_ne _ _ (fun h => by have h' := congrArg Fin.val (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj h))); simp at h')]
                    exact ht_buf
          change ({ l := none, var := houtT.final.var, stk := houtT.final.stk } : tm.Cfg) =
            { l := none, var := tm.initialState,
              stk := (Turing.haltList tm (((if c x then ft x else ff x)).map (Equiv.refl Bool).invFun)).stk }
          rw [hvar_fin, hstk_fin]
        have hstep_halt : Turing.TM2.step mH ⟨some haltLbl, houtT.final.var, houtT.final.stk⟩ =
            some (Turing.haltList tm (((if c x then ft x else ff x)).map (Equiv.refl Bool).invFun)) := by
          rw [Turing.TM2.step]; dsimp only [haltLbl, mH, Turing.TM2.stepAux]; exact congrArg some hhalt_cfg
        have htot := StateTransition.EvalsToInTime.trans (Turing.TM2.step mH)
          ((5 + 4 * (st.stk (.inr (.inl Mt.tm.k₁))).length) +
            (Mt.time.eval x.length + (1 + ((12 + 4 * (sc.stk (.inr (.inr (.inr 0)))).length) +
              (Mc.time.eval x.length + (4 + 4 * (s₀.stk (.inl Mc.tm.k₀)).length))))))
          1 cfg₀ ⟨some haltLbl, houtT.final.var, houtT.final.stk⟩
          (some (Turing.haltList tm (((if c x then ft x else ff x)).map (Equiv.refl Bool).invFun)))
          hev_outT (evalsToInTime_step hstep_halt)
        have hlen0 : (s₀.stk (.inl Mc.tm.k₀)).length = x.length := by
          simp [s₀, cfg₀, Turing.initList, tm]
        have hlenc : (sc.stk (.inr (.inr (.inr 0)))).length = x.length := by rw [hsc_out]
        have hlent : (st.stk (.inr (.inl Mt.tm.k₁))).length ≤ Mt.lenPoly.eval x.length := by
          dsimp [st]
          have : rt.final.stk (.inr (.inl Mt.tm.k₁)) = (ft x).map Mt.outEquiv.invFun := by
            simpa [Et] using rt.stk_out
          rw [this, List.length_map]; exact Mt.output_length_bound x
        refine evalsToInTime_mono ?_ htot
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
          Polynomial.eval_one]
        omega
      · have hcx_f : c x = false := Bool.eq_false_iff.mpr hcx
        have hstep_br : Turing.TM2.step mH ⟨some branchLbl, hprep.final.var, hprep.final.stk⟩ =
            some ⟨some (.inr (.inr (.inr (.inr (.inr (.inl Mf.tm.main)))))), hprep.final.var, hprep.final.stk⟩ := by
          rw [Turing.TM2.step]
          dsimp only [branchLbl, mH, Turing.TM2.stepAux]
          simp [hvar_prep, hcx_f]
        have hev_br := StateTransition.EvalsToInTime.trans (Turing.TM2.step mH)
          ((12 + 4 * (sc.stk (.inr (.inr (.inr 0)))).length) + (Mc.time.eval x.length + (4 + 4 * (s₀.stk (.inl Mc.tm.k₀)).length)))
          1 cfg₀ ⟨some branchLbl, hprep.final.var, hprep.final.stk⟩
          (some ⟨some (.inr (.inr (.inr (.inr (.inr (.inl Mf.tm.main)))))), hprep.final.var, hprep.final.stk⟩)
          hev_prep (evalsToInTime_step hstep_br)
        have hvf_get : Ef.getVar hprep.final.var = Mf.tm.initialState := by
          dsimp [Ef]; rw [hvar_prep]
        have hSf_in : hprep.final.stk (Ef.embK Mf.tm.k₀) =
            (x.map Mf.inEquiv.invFun).map (Ef.eqΓ Mf.tm.k₀) := by
          dsimp [Ef]
          simp only [hcx_f, Bool.false_eq_true, ↓reduceIte] at hp_branch
          rw [hp_branch.1, hsc_out]
          dsimp [sc]; rw [rc.stk_other (.inr (.inr (.inl Mf.tm.k₀))) (fun _ h => by cases h)]
          rw [hc_other (.inr (.inr (.inl Mf.tm.k₀))) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)]
          dsimp [s₀, cfg₀, Turing.initList, tm]
          simp
        have hSf_empty : ∀ k : Mf.tm.K, k ≠ Mf.tm.k₀ → hprep.final.stk (Ef.embK k) = [] := by
          intro k hk; dsimp [Ef]
          rw [hp_other (.inr (.inr (.inl k))) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
            (fun h => by cases h) (fun h => hk (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj h))))]
          dsimp [sc]; rw [rc.stk_other (.inr (.inr (.inl k))) (fun _ h => by cases h)]
          rw [hc_other (.inr (.inr (.inl k))) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)]
          dsimp [s₀, cfg₀, Turing.initList, tm]
        let rf := Ef.run mH (fun _ => rfl) (x.map Mf.inEquiv.invFun)
          ((ff x).map Mf.outEquiv.invFun) (Mf.time.eval x.length) (Mf.outputs x)
          hprep.final.var hprep.final.stk hvf_get hSf_in hSf_empty
        have hev_f := StateTransition.EvalsToInTime.trans (Turing.TM2.step mH)
          (1 + ((12 + 4 * (sc.stk (.inr (.inr (.inr 0)))).length) + (Mc.time.eval x.length + (4 + 4 * (s₀.stk (.inl Mc.tm.k₀)).length))))
          (Mf.time.eval x.length)
          cfg₀ ⟨some (.inr (.inr (.inr (.inr (.inr (.inl Mf.tm.main)))))), hprep.final.var, hprep.final.stk⟩
          (some rf.final) hev_br rf.eval
        let sf : TMState KH ΓH σH := ⟨rf.final.var, rf.final.stk⟩
        have hsf_buf : sf.stk (.inr (.inr (.inr 1))) = [] := by
          dsimp [sf]; rw [rf.stk_other (.inr (.inr (.inr 1))) (fun _ h => by cases h), hp_buf]
        have hspecOutF : Spec outFProg (fun s => s.stk (.inr (.inr (.inr 1))) = [])
            (fun s s' =>
              s'.stk (.inr (.inr (.inl Mf.tm.k₁))) = [] ∧ s'.stk (.inr (.inr (.inr 1))) = [] ∧
              s'.stk (.inr (.inr (.inr 0))) = (s.stk (.inr (.inr (.inl Mf.tm.k₁)))).map Mf.outEquiv ++ s.stk (.inr (.inr (.inr 0))) ∧
              (∀ j, j ≠ .inr (.inr (.inl Mf.tm.k₁)) → j ≠ .inr (.inr (.inr 1)) → j ≠ .inr (.inr (.inr 0)) → s'.stk j = s.stk j) ∧
              s'.var = (s.var.1, s.var.2.1, s.var.2.2.1, false, none))
            (fun s => 5 + 4 * (s.stk (.inr (.inr (.inl Mf.tm.k₁)))).length) := by
          have spAct : Spec (.act (.load (K := KH) (Γ := ΓH) (fun v : σH => (v.1, v.2.1, v.2.2.1, false, v.2.2.2.2))))
              (fun s => s.stk (.inr (.inr (.inr 1))) = [])
              (fun s s' => s' = (Act.load (K := KH) (Γ := ΓH) (fun v : σH => (v.1, v.2.1, v.2.2.1, false, v.2.2.2.2))).eval s)
              (fun _ => 1) := Spec.weakenPre (Spec.act _) (fun _ _ => trivial)
          have spMov := moveOrderMapProg_spec (K := KH) (Γ := ΓH) R (.inr (.inr (.inl Mf.tm.k₁))) (.inr (.inr (.inr 1))) (.inr (.inr (.inr 0)))
            (fun h => by cases h) (fun h => absurd (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj h))) (by decide)) (fun h => by cases h)
            Mf.outEquiv _root_.id _root_.id _root_.id (fun _ => rfl)
          refine Spec.weaken
            (Spec.seq (totalTime := fun s => 5 + 4 * (s.stk (.inr (.inr (.inl Mf.tm.k₁)))).length)
              spAct spMov
              (fun s s₁ hbuf0 hs₁ => by subst hs₁; exact hbuf0)
              (fun s s₁ _ hs₁ => by subst hs₁; simp [Act.eval]; omega))
            (fun _ h => h)
            (fun s s' _ ⟨smid, hsmid, h1, h2, h3, h4, h5⟩ => by
              subst hsmid; exact ⟨h1, h2, h3, h4, h5⟩)
            (fun _ _ => le_rfl)
        have houtF := hspecOutF.run mH
          (fun l => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl l)))))))) haltLbl (fun _ => rfl)
          sf hsf_buf
        rcases houtF.ok with ⟨hf_k1, hf_buf, hf_out, hf_other, hf_var⟩
        have hcfgf : rf.final = ⟨some (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl outFProg.start)))))))), sf.var, sf.stk⟩ := by
          rcases h : rf.final with ⟨l, v, st⟩
          have hl := rf.l_eq; rw [h] at hl; dsimp [Ef] at hl
          dsimp only [sf]; rw [h]; exact congrArg (fun ll => (⟨ll, v, st⟩ : tm.Cfg)) hl
        have hev_outF := StateTransition.EvalsToInTime.trans (Turing.TM2.step mH)
          (Mf.time.eval x.length + (1 + ((12 + 4 * (sc.stk (.inr (.inr (.inr 0)))).length) +
            (Mc.time.eval x.length + (4 + 4 * (s₀.stk (.inl Mc.tm.k₀)).length)))))
          (5 + 4 * (sf.stk (.inr (.inr (.inl Mf.tm.k₁)))).length)
          cfg₀ rf.final (some ⟨some haltLbl, houtF.final.var, houtF.final.stk⟩)
          hev_f (by rw [hcfgf]; exact houtF.eval)
        have hhalt_cfg : (⟨none, houtF.final.var, houtF.final.stk⟩ : tm.Cfg) =
            Turing.haltList tm (((if c x then ft x else ff x)).map (Equiv.refl Bool).invFun) := by
          have hvar_fin : houtF.final.var = tm.initialState := by
            have hv_f : sf.var = (Mc.tm.initialState, Mt.tm.initialState, Mf.tm.initialState, c x, none) := by
              dsimp [sf]
              exact Ef.var_ext _ _ (rf.frame_eq.trans (by rw [hvar_prep])) rf.var_eq
            dsimp only [sf] at hf_var hv_f
            rw [hf_var, hv_f]
          have hstk_fin : houtF.final.stk =
              (Turing.haltList tm (((if c x then ft x else ff x)).map (Equiv.refl Bool).invFun)).stk := by
            funext k
            cases k with
            | inl kc =>
              rw [hhalt_ne (.inl kc) _ (fun h => by cases h)]
              rw [hf_other (.inl kc) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)]
              dsimp [sf]; rw [rf.stk_other (.inl kc) (fun _ h => by cases h)]
              by_cases hkc : kc = Mc.tm.k₁
              · subst hkc; exact hp_c1
              · rw [hp_other (.inl kc) (fun h => hkc (Sum.inl.inj h)) (fun h => by cases h)
                  (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)]
                dsimp [sc]; exact rc.stk_empty kc hkc
            | inr k' =>
              cases k' with
              | inl kt =>
                rw [hhalt_ne (.inr (.inl kt)) _ (fun h => by cases h)]
                rw [hf_other (.inr (.inl kt)) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)]
                dsimp [sf]; rw [rf.stk_other (.inr (.inl kt)) (fun _ h => by cases h)]
                by_cases hkt : kt = Mt.tm.k₀
                · subst hkt
                  simp only [hcx_f, Bool.false_eq_true, ↓reduceIte] at hp_branch
                  rw [hp_branch.2]
                  dsimp [sc]; rw [rc.stk_other (.inr (.inl Mt.tm.k₀)) (fun _ h => by cases h)]
                  rw [hc_other (.inr (.inl Mt.tm.k₀)) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)]
                  dsimp [s₀, cfg₀, Turing.initList, tm]
                · rw [hp_other (.inr (.inl kt)) (fun h => by cases h) (fun h => by cases h)
                    (fun h => by cases h) (fun h => hkt (Sum.inl.inj (Sum.inr.inj h))) (fun h => by cases h)]
                  dsimp [sc]; rw [rc.stk_other (.inr (.inl kt)) (fun _ h => by cases h)]
                  rw [hc_other (.inr (.inl kt)) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)]
                  dsimp [s₀, cfg₀, Turing.initList, tm]
              | inr k'' =>
                cases k'' with
                | inl kf =>
                  rw [hhalt_ne (.inr (.inr (.inl kf))) _ (fun h => by cases h)]
                  by_cases hkf : kf = Mf.tm.k₁
                  · subst hkf; exact hf_k1
                  · rw [hf_other (.inr (.inr (.inl kf))) (fun h => hkf (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj h))))
                      (fun h => by cases h) (fun h => by cases h)]
                    dsimp [sf]; exact rf.stk_empty kf hkf
                | inr i =>
                  fin_cases i
                  · dsimp [Turing.haltList, tm]
                    rw [hf_out]
                    have hsf_out : sf.stk (.inr (.inr (.inl Mf.tm.k₁))) = (ff x).map Mf.outEquiv.invFun := by
                      dsimp [sf]; simpa [Ef] using rf.stk_out
                    have hsf_kOut : sf.stk (.inr (.inr (.inr 0))) = [] := by
                      dsimp [sf]; rw [rf.stk_other (.inr (.inr (.inr 0))) (fun _ h => by cases h), hp_out]
                    rw [hsf_out, hsf_kOut, List.append_nil, List.map_map]
                    simp [hcx_f]
                  · dsimp only
                    rw [hhalt_ne _ _ (fun h => by have h' := congrArg Fin.val (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj h))); simp at h')]
                    exact hf_buf
          change ({ l := none, var := houtF.final.var, stk := houtF.final.stk } : tm.Cfg) =
            { l := none, var := tm.initialState,
              stk := (Turing.haltList tm (((if c x then ft x else ff x)).map (Equiv.refl Bool).invFun)).stk }
          rw [hvar_fin, hstk_fin]
        have hstep_halt : Turing.TM2.step mH ⟨some haltLbl, houtF.final.var, houtF.final.stk⟩ =
            some (Turing.haltList tm (((if c x then ft x else ff x)).map (Equiv.refl Bool).invFun)) := by
          rw [Turing.TM2.step]; dsimp only [haltLbl, mH, Turing.TM2.stepAux]; exact congrArg some hhalt_cfg
        have htot := StateTransition.EvalsToInTime.trans (Turing.TM2.step mH)
          ((5 + 4 * (sf.stk (.inr (.inr (.inl Mf.tm.k₁)))).length) +
            (Mf.time.eval x.length + (1 + ((12 + 4 * (sc.stk (.inr (.inr (.inr 0)))).length) +
              (Mc.time.eval x.length + (4 + 4 * (s₀.stk (.inl Mc.tm.k₀)).length))))))
          1 cfg₀ ⟨some haltLbl, houtF.final.var, houtF.final.stk⟩
          (some (Turing.haltList tm (((if c x then ft x else ff x)).map (Equiv.refl Bool).invFun)))
          hev_outF (evalsToInTime_step hstep_halt)
        have hlen0 : (s₀.stk (.inl Mc.tm.k₀)).length = x.length := by
          simp [s₀, cfg₀, Turing.initList, tm]
        have hlenc : (sc.stk (.inr (.inr (.inr 0)))).length = x.length := by rw [hsc_out]
        have hlenf : (sf.stk (.inr (.inr (.inl Mf.tm.k₁)))).length ≤ Mf.lenPoly.eval x.length := by
          dsimp [sf]
          have : rf.final.stk (.inr (.inr (.inl Mf.tm.k₁))) = (ff x).map Mf.outEquiv.invFun := by
            simpa [Ef] using rf.stk_out
          rw [this, List.length_map]; exact Mf.output_length_bound x
        refine evalsToInTime_mono ?_ htot
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
          Polynomial.eval_one]
        omega }

theorem IsPolyTimeFn.ite {c : List Bool → Bool} {ft ff : List Bool → List Bool}
    (hc : IsPolyTimeFn (fun x => [c x])) (ht : IsPolyTimeFn ft) (hf : IsPolyTimeFn ff) :
    IsPolyTimeFn (fun x => if c x then ft x else ff x) :=
  let ⟨Mc⟩ := hc; let ⟨Mt⟩ := ht; let ⟨Mf⟩ := hf; ⟨PolyTimeTM.ite Mc Mt Mf⟩

/-- Bounded iteration of `step` while `cond` holds, stopping after at most `n` iterations. -/
def boundedLoopAux (cond : List Bool → Bool) (step : List Bool → List Bool) :
    ℕ → List Bool → List Bool
  | 0, s => s
  | n + 1, s => if cond s then boundedLoopAux cond step n (step s) else s

theorem boundedLoopAux_of_false {cond : List Bool → Bool} {step : List Bool → List Bool}
    {s : List Bool} (h : cond s = false) : ∀ n, boundedLoopAux cond step n s = s
  | 0 => rfl
  | _ + 1 => by simp [boundedLoopAux, h]

theorem boundedLoopAux_add (cond : List Bool → Bool) (step : List Bool → List Bool) :
    ∀ (a b : ℕ) (s : List Bool),
      boundedLoopAux cond step (a + b) s =
        boundedLoopAux cond step b (boundedLoopAux cond step a s)
  | 0, b, s => by simp [boundedLoopAux]
  | a + 1, b, s => by
    rw [Nat.add_right_comm]
    cases hc : cond s
    · simp [boundedLoopAux, hc, boundedLoopAux_of_false hc]
    · simp [boundedLoopAux, hc, boundedLoopAux_add cond step a b (step s)]

/-- Polynomial-step-bounded `while` loop on `List Bool`. -/
def boundedLoopFn (cond : List Bool → Bool) (step : List Bool → List Bool)
    (bound : Polynomial ℕ) (x : List Bool) : List Bool :=
  boundedLoopAux cond step (bound.eval x.length) x

/-- Bounded `while` loop combinator for `PolyTimeTM`, preserving finite stack alphabets. -/
noncomputable def PolyTimeTM.boundedLoop {cond : List Bool → Bool} {step : List Bool → List Bool}
    (Mcond : PolyTimeTM (fun x => [cond x])) (Mstep : PolyTimeTM step)
    (bound sizePoly : Polynomial ℕ)
    (hterm : ∀ x : List Bool, cond (boundedLoopAux cond step (bound.eval x.length) x) = false)
    (hsize : ∀ x : List Bool, ∀ k ≤ bound.eval x.length,
      (boundedLoopAux cond step k x).length ≤ sizePoly.eval x.length) :
    PolyTimeTM (boundedLoopFn cond step bound) :=
  letI := Mcond.tm.kDecidableEq
  letI := Mcond.tm.kFin
  letI := Mcond.tm.ΛFin
  letI := Mcond.tm.σFin
  letI := Mcond.stkFin
  letI := Mstep.tm.kDecidableEq
  letI := Mstep.tm.kFin
  letI := Mstep.tm.ΛFin
  letI := Mstep.tm.σFin
  letI := Mstep.stkFin
  let KH := Mcond.tm.K ⊕ Mstep.tm.K ⊕ Fin 3
  let ΓH : KH → Type := fun k => match k with
    | .inl kc => Mcond.tm.Γ kc
    | .inr (.inl ks) => Mstep.tm.Γ ks
    | .inr (.inr _) => Bool
  let σH := Mcond.tm.σ × (Mstep.tm.σ × Bool) × Option Bool
  let R : RegBoolAcc σH (Mcond.tm.σ × (Mstep.tm.σ × Bool)) := prodRegAcc
  -- kState = .inr (.inr 2), kBuf = .inr (.inr 1), kOut = .inr (.inr 0)
  let prepCondProg : Prog KH ΓH σH :=
    copyStkProg R (.inr (.inr 2)) (.inl Mcond.tm.k₀) (.inr (.inr 1))
      _root_.id _root_.id Mcond.inEquiv.invFun _root_.id _root_.id
  let postCondProg : Prog KH ΓH σH :=
    .seq (.act (.peek (.inl Mcond.tm.k₁)
      (fun (v : σH) (o : Option (ΓH (.inl Mcond.tm.k₁))) =>
        (v.1, (v.2.1.1, (o.map Mcond.outEquiv).getD false), v.2.2))))
      (clearStkProg ΓH R (.inl Mcond.tm.k₁))
  let prepStepProg : Prog KH ΓH σH :=
    .seq (.act (.load (fun v : σH => (v.1, (v.2.1.1, false), v.2.2))))
      (moveOrderMapProg R (.inr (.inr 2)) (.inr (.inr 1)) (.inr (.inl Mstep.tm.k₀))
        _root_.id _root_.id _root_.id Mstep.inEquiv.invFun)
  let postStepProg : Prog KH ΓH σH :=
    moveOrderMapProg R (.inr (.inl Mstep.tm.k₁)) (.inr (.inr 1)) (.inr (.inr 2))
      Mstep.outEquiv _root_.id _root_.id _root_.id
  let exitProg : Prog KH ΓH σH :=
    moveOrderMapProg R (.inr (.inr 2)) (.inr (.inr 1)) (.inr (.inr 0))
      _root_.id _root_.id _root_.id _root_.id
  let ΛH := prepCondProg.Label ⊕ Mcond.tm.Λ ⊕ postCondProg.Label ⊕ Unit ⊕
    prepStepProg.Label ⊕ Mstep.tm.Λ ⊕ postStepProg.Label ⊕ exitProg.Label ⊕ Unit
  let Ec : TM2Embed Mcond.tm KH ΛH σH ((Mstep.tm.σ × Bool) × Option Bool) ΓH :=
    { embK := Sum.inl
      embK_inj := Sum.inl_injective
      eqΓ := fun _ => Equiv.refl _
      embΛ := fun l => .inr (.inl l)
      next := .inr (.inr (.inl postCondProg.start))
      getVar := fun s => s.1
      setVar := fun s v => (v, s.2)
      frame := fun s => s.2
      get_set := fun _ _ => rfl
      frame_set := fun _ _ => rfl
      var_ext := fun _ _ hf hg => Prod.ext hg hf }
  let Es : TM2Embed Mstep.tm KH ΛH σH (Mcond.tm.σ × Bool × Option Bool) ΓH :=
    { embK := fun k => .inr (.inl k)
      embK_inj := fun _ _ h => Sum.inl.inj (Sum.inr.inj h)
      eqΓ := fun _ => Equiv.refl _
      embΛ := fun l => .inr (.inr (.inr (.inr (.inr (.inl l)))))
      next := .inr (.inr (.inr (.inr (.inr (.inr (.inl postStepProg.start))))))
      getVar := fun s => s.2.1.1
      setVar := fun s v => (s.1, (v, s.2.1.2), s.2.2)
      frame := fun s => (s.1, s.2.1.2, s.2.2)
      get_set := fun _ _ => rfl
      frame_set := fun _ _ => rfl
      var_ext := fun s₁ s₂ hf hg => by
        rcases s₁ with ⟨a₁, ⟨b₁, c₁⟩, d₁⟩
        rcases s₂ with ⟨a₂, ⟨b₂, c₂⟩, d₂⟩
        simp only [Prod.mk.injEq] at hf
        rcases hf with ⟨rfl, rfl, rfl⟩
        dsimp at hg; subst hg; rfl }
  let branchLbl : ΛH := .inr (.inr (.inr (.inl ())))
  let haltLbl : ΛH := .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ())))))))
  let mH : ΛH → Turing.TM2.Stmt ΓH ΛH σH := fun l => match l with
    | .inl lpc => Prog.compile prepCondProg (fun x => .inl x) (.inr (.inl Mcond.tm.main)) lpc
    | .inr (.inl lc) => Ec.liftStmt (Mcond.tm.m lc)
    | .inr (.inr (.inl lqc)) => Prog.compile postCondProg (fun x => .inr (.inr (.inl x))) branchLbl lqc
    | .inr (.inr (.inr (.inl ()))) =>
      .branch (fun v => v.2.1.2)
        (.goto (fun _ => .inr (.inr (.inr (.inr (.inl prepStepProg.start))))))
        (.goto (fun _ => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl exitProg.start)))))))))
    | .inr (.inr (.inr (.inr (.inl lps)))) =>
      Prog.compile prepStepProg (fun x => .inr (.inr (.inr (.inr (.inl x))))) (.inr (.inr (.inr (.inr (.inr (.inl Mstep.tm.main)))))) lps
    | .inr (.inr (.inr (.inr (.inr (.inl ls))))) => Es.liftStmt (Mstep.tm.m ls)
    | .inr (.inr (.inr (.inr (.inr (.inr (.inl lqs)))))) =>
      Prog.compile postStepProg (fun x => .inr (.inr (.inr (.inr (.inr (.inr (.inl x))))))) (.inl prepCondProg.start) lqs
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl le))))))) =>
      Prog.compile exitProg (fun x => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x)))))))) haltLbl le
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ()))))))) => .halt
  let tm : Turing.FinTM2 :=
    { K := KH
      k₀ := .inr (.inr 2)
      k₁ := .inr (.inr 0)
      Γ := ΓH
      Λ := ΛH
      main := .inl prepCondProg.start
      σ := σH
      initialState := (Mcond.tm.initialState, (Mstep.tm.initialState, false), none)
      m := mH }
  let iterPoly : Polynomial ℕ :=
    (Polynomial.C 19 + Polynomial.C 12 * sizePoly) + Mcond.time.comp sizePoly + Mstep.time.comp sizePoly
  let exitPoly : Polynomial ℕ :=
    (Polynomial.C 15 + Polynomial.C 8 * sizePoly) + Mcond.time.comp sizePoly
  { tm := tm
    stkFin := fun k => match k with
      | .inl _ => inferInstance
      | .inr (.inl _) => inferInstance
      | .inr (.inr _) => inferInstanceAs (Fintype Bool)
    inEquiv := Equiv.refl Bool
    outEquiv := Equiv.refl Bool
    time := bound * iterPoly + exitPoly
    outputs x := by
      let N := bound.eval x.length
      let S := sizePoly.eval x.length
      let iterB := iterPoly.eval x.length
      let exitB := exitPoly.eval x.length
      have hfin01 : (0 : Fin 3) ≠ 1 := by decide
      have hfin02 : (0 : Fin 3) ≠ 2 := by decide
      have hfin12 : (1 : Fin 3) ≠ 2 := by decide
      have hk_ne20 : (.inr (.inr 2) : KH) ≠ .inr (.inr 0) := fun h => hfin02 (Sum.inr.inj (Sum.inr.inj h)).symm
      have hk_ne21 : (.inr (.inr 2) : KH) ≠ .inr (.inr 1) := fun h => hfin12 (Sum.inr.inj (Sum.inr.inj h)).symm
      have hk_ne10 : (.inr (.inr 1) : KH) ≠ .inr (.inr 0) := fun h => hfin01 (Sum.inr.inj (Sum.inr.inj h)).symm
      have hspecPrepCond := copyStkProg_spec (K := KH) (Γ := ΓH) R (.inr (.inr 2)) (.inl Mcond.tm.k₀) (.inr (.inr 1))
        (fun h => by cases h) hk_ne21 (fun h => by cases h)
        _root_.id _root_.id Mcond.inEquiv.invFun _root_.id _root_.id
        (fun _ => rfl) (fun _ => rfl)
      have hspecPostCond : Spec postCondProg (fun _ => True)
          (fun s s' => s'.stk (.inl Mcond.tm.k₁) = [] ∧
            (∀ j, j ≠ .inl Mcond.tm.k₁ → s'.stk j = s.stk j) ∧
            s'.var = (s.var.1, (s.var.2.1.1, ((s.stk (.inl Mcond.tm.k₁)).head?.map Mcond.outEquiv).getD false), none))
          (fun s => 3 + 2 * (s.stk (.inl Mcond.tm.k₁)).length) := by
        have spPeek : Spec (.act (Act.peek (K := KH) (Γ := ΓH) (.inl Mcond.tm.k₁)
              (fun (v : σH) (o : Option (ΓH (.inl Mcond.tm.k₁))) =>
                (v.1, (v.2.1.1, (o.map Mcond.outEquiv).getD false), v.2.2))))
            (fun _ => True)
            (fun s s' => s' = (Act.peek (K := KH) (Γ := ΓH) (.inl Mcond.tm.k₁)
              (fun (v : σH) (o : Option (ΓH (.inl Mcond.tm.k₁))) =>
                (v.1, (v.2.1.1, (o.map Mcond.outEquiv).getD false), v.2.2))).eval s)
            (fun _ => 1) := Spec.weakenPre (Spec.act _) (fun _ _ => trivial)
        have spClr := clearStkProg_spec (K := KH) (Γ := ΓH) R (.inl Mcond.tm.k₁)
        refine Spec.weaken
          (Spec.seq (totalTime := fun s => 3 + 2 * (s.stk (.inl Mcond.tm.k₁)).length)
            spPeek spClr (fun _ _ _ _ => trivial)
            (fun s s₁ _ hs₁ => by subst hs₁; simp [Act.eval]; omega))
          (fun _ h => h)
          (fun s s' _ ⟨smid, hsmid, hclr, hother, hvar⟩ => by
            subst hsmid
            refine ⟨hclr, fun j hj => hother j hj, ?_⟩
            rw [hvar]
            rfl)
          (fun _ _ => le_rfl)
      have hspecPrepStep : Spec prepStepProg (fun s => s.stk (.inr (.inr 1)) = [])
          (fun s s' => s'.stk (.inr (.inr 2)) = [] ∧ s'.stk (.inr (.inr 1)) = [] ∧
            s'.stk (.inr (.inl Mstep.tm.k₀)) = (s.stk (.inr (.inr 2))).map Mstep.inEquiv.invFun ++ s.stk (.inr (.inl Mstep.tm.k₀)) ∧
            (∀ j, j ≠ .inr (.inr 2) → j ≠ .inr (.inr 1) → j ≠ .inr (.inl Mstep.tm.k₀) → s'.stk j = s.stk j) ∧
            s'.var = (s.var.1, (s.var.2.1.1, false), none))
          (fun s => 5 + 4 * (s.stk (.inr (.inr 2))).length) := by
        have spLoad : Spec (.act (.load (K := KH) (Γ := ΓH) (fun v : σH => (v.1, (v.2.1.1, false), v.2.2))))
            (fun s => s.stk (.inr (.inr 1)) = [])
            (fun s s' => s' = (Act.load (K := KH) (Γ := ΓH) (fun v : σH => (v.1, (v.2.1.1, false), v.2.2))).eval s)
            (fun _ => 1) := Spec.weakenPre (Spec.act _) (fun _ _ => trivial)
        have spMov := moveOrderMapProg_spec (K := KH) (Γ := ΓH) R (.inr (.inr 2)) (.inr (.inr 1)) (.inr (.inl Mstep.tm.k₀))
          hk_ne21 (fun h => by cases h) (fun h => by cases h)
          _root_.id _root_.id _root_.id Mstep.inEquiv.invFun (fun _ => rfl)
        refine Spec.weaken
          (Spec.seq (totalTime := fun s => 5 + 4 * (s.stk (.inr (.inr 2))).length)
            spLoad spMov
            (fun s s₁ hbuf hs₁ => by subst hs₁; exact hbuf)
            (fun s s₁ _ hs₁ => by subst hs₁; simp [Act.eval]; omega))
          (fun _ h => h)
          (fun s s' _ ⟨smid, hsmid, h1, h2, h3, h4, h5⟩ => by
            subst hsmid; exact ⟨h1, h2, h3, h4, h5⟩)
          (fun _ _ => le_rfl)
      have hspecPostStep := moveOrderMapProg_spec (K := KH) (Γ := ΓH) R
        (.inr (.inl Mstep.tm.k₁)) (.inr (.inr 1)) (.inr (.inr 2))
        (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
        Mstep.outEquiv _root_.id _root_.id _root_.id (fun _ => rfl)
      have hspecExit := moveOrderMapProg_spec (K := KH) (Γ := ΓH) R
        (.inr (.inr 2)) (.inr (.inr 1)) (.inr (.inr 0))
        hk_ne21 hk_ne10 hk_ne20
        _root_.id _root_.id _root_.id _root_.id (fun _ => rfl)
      have hhalt_ne : ∀ (k : KH) (out : List (tm.Γ tm.k₁)), k ≠ .inr (.inr 0) →
          (Turing.haltList tm out).stk k = [] := fun k out hk => by
        dsimp [Turing.haltList, tm]; exact dif_neg hk
      have loopRun : ∀ (m j : ℕ), j + m = N →
          ∀ (v_in : σH) (stk_in : ∀ k, List (ΓH k)),
            v_in = tm.initialState →
            stk_in (.inr (.inr 2)) = boundedLoopAux cond step j x →
            (∀ k : KH, k ≠ .inr (.inr 2) → stk_in k = []) →
            StateTransition.EvalsToInTime (Turing.TM2.step mH)
              ⟨some (.inl prepCondProg.start), v_in, stk_in⟩
              (some (Turing.haltList tm ((boundedLoopFn cond step bound x).map (Equiv.refl Bool).invFun)))
              (m * iterB + exitB) := by
        intro m
        refine Nat.rec (motive := fun m => ∀ j, j + m = N →
            ∀ (v_in : σH) (stk_in : ∀ k, List (ΓH k)),
              v_in = tm.initialState →
              stk_in (.inr (.inr 2)) = boundedLoopAux cond step j x →
              (∀ k : KH, k ≠ .inr (.inr 2) → stk_in k = []) →
              StateTransition.EvalsToInTime (Turing.TM2.step mH)
                ⟨some (.inl prepCondProg.start), v_in, stk_in⟩
                (some (Turing.haltList tm ((boundedLoopFn cond step bound x).map (Equiv.refl Bool).invFun)))
                (m * iterB + exitB))
          (fun j hj v_in stk_in hv hst hother => ?base)
          (fun m ih j hj v_in stk_in hv hst hother => ?step)
          m
        · have hjN : j = N := by omega
          subst hjN
          let sj := boundedLoopAux cond step N x
          let s_in : TMState KH ΓH σH := ⟨v_in, stk_in⟩
          have hs_prep_pre : s_in.stk (.inr (.inr 1)) = [] ∧ s_in.stk (.inl Mcond.tm.k₀) = [] :=
            ⟨hother (.inr (.inr 1)) hk_ne21.symm, hother (.inl Mcond.tm.k₀) (fun h => by cases h)⟩
          have hpc := hspecPrepCond.run mH (fun l => .inl l) (.inr (.inl Mcond.tm.main)) (fun _ => rfl)
            s_in hs_prep_pre
          rcases hpc.ok with ⟨hpc_src, hpc_dst, hpc_buf, hpc_other, hpc_var⟩
          have hvc_get : Ec.getVar hpc.final.var = Mcond.tm.initialState := by
            dsimp only [s_in] at hpc_var; rw [hpc_var, hv]; rfl
          have hSc_in : hpc.final.stk (Ec.embK Mcond.tm.k₀) =
              (sj.map Mcond.inEquiv.invFun).map (Ec.eqΓ Mcond.tm.k₀) := by
            dsimp [Ec]; rw [hpc_dst]; dsimp [s_in]; rw [hst]; simp [sj]
          have hSc_empty : ∀ kc : Mcond.tm.K, kc ≠ Mcond.tm.k₀ → hpc.final.stk (Ec.embK kc) = [] := by
            intro kc hkc; dsimp [Ec]
            rw [hpc_other (.inl kc) (fun h => by cases h) (fun h => hkc (Sum.inl.inj h)) (fun h => by cases h)]
            exact hother (.inl kc) (fun h => by cases h)
          let rc := Ec.run mH (fun _ => rfl) (sj.map Mcond.inEquiv.invFun)
            ([cond sj].map Mcond.outEquiv.invFun) (Mcond.time.eval sj.length) (Mcond.outputs sj)
            hpc.final.var hpc.final.stk hvc_get hSc_in hSc_empty
          have hev1 := StateTransition.EvalsToInTime.trans (Turing.TM2.step mH)
            (4 + 4 * (s_in.stk (.inr (.inr 2))).length) (Mcond.time.eval sj.length)
            ⟨some (.inl prepCondProg.start), v_in, stk_in⟩
            ⟨some (.inr (.inl Mcond.tm.main)), hpc.final.var, hpc.final.stk⟩
            (some rc.final) hpc.eval rc.eval
          let sc : TMState KH ΓH σH := ⟨rc.final.var, rc.final.stk⟩
          have hqc := hspecPostCond.run mH (fun l => .inr (.inr (.inl l))) branchLbl (fun _ => rfl) sc trivial
          rcases hqc.ok with ⟨hqc_k1, hqc_other, hqc_var⟩
          have hcfgrc : rc.final = ⟨some (.inr (.inr (.inl postCondProg.start))), sc.var, sc.stk⟩ := by
            rcases h : rc.final with ⟨l, v, st⟩
            have hl := rc.l_eq; rw [h] at hl; dsimp [Ec] at hl
            dsimp only [sc]; rw [h]; exact congrArg (fun ll => (⟨ll, v, st⟩ : tm.Cfg)) hl
          have hev2 := StateTransition.EvalsToInTime.trans (Turing.TM2.step mH)
            (Mcond.time.eval sj.length + (4 + 4 * (s_in.stk (.inr (.inr 2))).length))
            (3 + 2 * (sc.stk (.inl Mcond.tm.k₁)).length)
            ⟨some (.inl prepCondProg.start), v_in, stk_in⟩ rc.final
            (some ⟨some branchLbl, hqc.final.var, hqc.final.stk⟩)
            hev1 (by rw [hcfgrc]; exact hqc.eval)
          have hsc_k1 : sc.stk (.inl Mcond.tm.k₁) = [Mcond.outEquiv.invFun (cond sj)] := by
            have h := rc.stk_out; dsimp [Ec] at h; rw [List.map_id] at h; exact h
          have hcond_sj : cond sj = false := hterm x
          have hqc_var_eq : hqc.final.var = tm.initialState := by
            have hfr : rc.final.var.2 = ((Mstep.tm.initialState, false), none) :=
              rc.frame_eq.trans (by dsimp only [s_in] at hpc_var; rw [hpc_var, hv]; rfl)
            have hrc_v : rc.final.var = tm.initialState :=
              Ec.var_ext _ _ hfr rc.var_eq
            dsimp only [sc] at hqc_var hsc_k1
            rw [hqc_var, hrc_v, hsc_k1]
            simp [hcond_sj, tm]
          have hstep_br : Turing.TM2.step mH ⟨some branchLbl, hqc.final.var, hqc.final.stk⟩ =
              some ⟨some (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl exitProg.start)))))))),
                hqc.final.var, hqc.final.stk⟩ := by
            rw [Turing.TM2.step]; dsimp only [branchLbl, mH, Turing.TM2.stepAux]
            simp [hqc_var_eq, tm]
          have hev3 := StateTransition.EvalsToInTime.trans (Turing.TM2.step mH)
            ((3 + 2 * (sc.stk (.inl Mcond.tm.k₁)).length) +
              (Mcond.time.eval sj.length + (4 + 4 * (s_in.stk (.inr (.inr 2))).length)))
            1
            ⟨some (.inl prepCondProg.start), v_in, stk_in⟩
            ⟨some branchLbl, hqc.final.var, hqc.final.stk⟩
            (some ⟨some (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl exitProg.start)))))))),
              hqc.final.var, hqc.final.stk⟩)
            hev2 (evalsToInTime_step hstep_br)
          let sq : TMState KH ΓH σH := ⟨hqc.final.var, hqc.final.stk⟩
          have hsq_buf : sq.stk (.inr (.inr 1)) = [] := by
            dsimp [sq]
            rw [hqc_other (.inr (.inr 1)) (fun h => by cases h)]
            dsimp [sc]; rw [rc.stk_other (.inr (.inr 1)) (fun _ h => by cases h)]
            exact hpc_buf
          have hex := hspecExit.run mH (fun l => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl l))))))))
            haltLbl (fun _ => rfl) sq hsq_buf
          rcases hex.ok with ⟨hex_2, hex_1, hex_0, hex_other, hex_var⟩
          have hev4 := StateTransition.EvalsToInTime.trans (Turing.TM2.step mH)
            (1 + ((3 + 2 * (sc.stk (.inl Mcond.tm.k₁)).length) +
              (Mcond.time.eval sj.length + (4 + 4 * (s_in.stk (.inr (.inr 2))).length))))
            (4 + 4 * (sq.stk (.inr (.inr 2))).length)
            ⟨some (.inl prepCondProg.start), v_in, stk_in⟩
            ⟨some (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl exitProg.start)))))))),
              hqc.final.var, hqc.final.stk⟩
            (some ⟨some haltLbl, hex.final.var, hex.final.stk⟩)
            hev3 hex.eval
          have hsq_2 : sq.stk (.inr (.inr 2)) = sj := by
            dsimp [sq]
            rw [hqc_other (.inr (.inr 2)) (fun h => by cases h)]
            dsimp [sc]; rw [rc.stk_other (.inr (.inr 2)) (fun _ h => by cases h)]
            rw [hpc_src]; exact hst
          have hsq_0 : sq.stk (.inr (.inr 0)) = [] := by
            dsimp [sq]
            rw [hqc_other (.inr (.inr 0)) (fun h => by cases h)]
            dsimp [sc]; rw [rc.stk_other (.inr (.inr 0)) (fun _ h => by cases h)]
            rw [hpc_other (.inr (.inr 0)) hk_ne20.symm (fun h => by cases h) hk_ne10.symm]
            exact hother (.inr (.inr 0)) hk_ne20.symm
          have hhalt_cfg : (⟨none, hex.final.var, hex.final.stk⟩ : tm.Cfg) =
              Turing.haltList tm ((boundedLoopFn cond step bound x).map (Equiv.refl Bool).invFun) := by
            have hv_fin : hex.final.var = tm.initialState := by
              dsimp only [sq] at hex_var
              rw [hex_var, hqc_var_eq]; rfl
            have hstk_fin : hex.final.stk =
                (Turing.haltList tm ((boundedLoopFn cond step bound x).map (Equiv.refl Bool).invFun)).stk := by
              funext k
              cases k with
              | inl kc =>
                rw [hhalt_ne (.inl kc) _ (fun h => by cases h)]
                rw [hex_other (.inl kc) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)]
                dsimp [sq]
                by_cases hkc : kc = Mcond.tm.k₁
                · subst hkc; exact hqc_k1
                · rw [hqc_other (.inl kc) (fun h => hkc (Sum.inl.inj h))]
                  dsimp [sc]; exact rc.stk_empty kc hkc
              | inr k' =>
                cases k' with
                | inl ks =>
                  rw [hhalt_ne (.inr (.inl ks)) _ (fun h => by cases h)]
                  rw [hex_other (.inr (.inl ks)) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)]
                  dsimp [sq]; rw [hqc_other (.inr (.inl ks)) (fun h => by cases h)]
                  dsimp [sc]; rw [rc.stk_other (.inr (.inl ks)) (fun _ h => by cases h)]
                  rw [hpc_other (.inr (.inl ks)) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)]
                  exact hother (.inr (.inl ks)) (fun h => by cases h)
                | inr i =>
                  fin_cases i
                  · change hex.final.stk (.inr (.inr 0)) =
                      (Turing.haltList tm ((boundedLoopFn cond step bound x).map (Equiv.refl Bool).invFun)).stk (.inr (.inr 0))
                    dsimp [Turing.haltList, tm]
                    rw [hex_0, hsq_2, hsq_0, List.append_nil]
                    simp [boundedLoopFn, sj]
                    rfl
                  · dsimp only
                    rw [hhalt_ne _ _ (fun h => by have h' := congrArg Fin.val (Sum.inr.inj (Sum.inr.inj h)); simp at h')]
                    exact hex_1
                  · dsimp only
                    rw [hhalt_ne _ _ (fun h => by have h' := congrArg Fin.val (Sum.inr.inj (Sum.inr.inj h)); simp at h')]
                    exact hex_2
            change ({ l := none, var := hex.final.var, stk := hex.final.stk } : tm.Cfg) =
              { l := none, var := tm.initialState,
                stk := (Turing.haltList tm ((boundedLoopFn cond step bound x).map (Equiv.refl Bool).invFun)).stk }
            rw [hv_fin, hstk_fin]
          have hstep_halt : Turing.TM2.step mH ⟨some haltLbl, hex.final.var, hex.final.stk⟩ =
              some (Turing.haltList tm ((boundedLoopFn cond step bound x).map (Equiv.refl Bool).invFun)) := by
            rw [Turing.TM2.step]; dsimp only [haltLbl, mH, Turing.TM2.stepAux]; exact congrArg some hhalt_cfg
          have htot := StateTransition.EvalsToInTime.trans (Turing.TM2.step mH)
            ((4 + 4 * (sq.stk (.inr (.inr 2))).length) +
              (1 + ((3 + 2 * (sc.stk (.inl Mcond.tm.k₁)).length) +
                (Mcond.time.eval sj.length + (4 + 4 * (s_in.stk (.inr (.inr 2))).length)))))
            1
            ⟨some (.inl prepCondProg.start), v_in, stk_in⟩
            ⟨some haltLbl, hex.final.var, hex.final.stk⟩
            (some (Turing.haltList tm ((boundedLoopFn cond step bound x).map (Equiv.refl Bool).invFun)))
            hev4 (evalsToInTime_step hstep_halt)
          have hlen_sj : sj.length ≤ S := hsize x N (le_refl N)
          have hcond_mono : Mcond.time.eval sj.length ≤ (Mcond.time.comp sizePoly).eval x.length := by
            rw [Polynomial.eval_comp]; exact poly_eval_mono Mcond.time hlen_sj
          have hlen_s_in : (s_in.stk (.inr (.inr 2))).length = sj.length := by dsimp [s_in]; rw [hst]
          have hlen_sc_k1 : (sc.stk (.inl Mcond.tm.k₁)).length = 1 := by rw [hsc_k1]; rfl
          have hlen_sq_2 : (sq.stk (.inr (.inr 2))).length = sj.length := by rw [hsq_2]
          refine evalsToInTime_mono ?_ htot
          change _ ≤ 0 * iterB + exitB
          have hexit_eq : exitB = (15 + 8 * S) + (Mcond.time.comp sizePoly).eval x.length := by
            dsimp [exitB, exitPoly, S]
            simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
          rw [Nat.zero_mul, Nat.zero_add, hexit_eq]
          omega
        · let sj := boundedLoopAux cond step j x
          let s_in : TMState KH ΓH σH := ⟨v_in, stk_in⟩
          have hs_prep_pre : s_in.stk (.inr (.inr 1)) = [] ∧ s_in.stk (.inl Mcond.tm.k₀) = [] :=
            ⟨hother (.inr (.inr 1)) hk_ne21.symm, hother (.inl Mcond.tm.k₀) (fun h => by cases h)⟩
          have hpc := hspecPrepCond.run mH (fun l => .inl l) (.inr (.inl Mcond.tm.main)) (fun _ => rfl)
            s_in hs_prep_pre
          rcases hpc.ok with ⟨hpc_src, hpc_dst, hpc_buf, hpc_other, hpc_var⟩
          have hvc_get : Ec.getVar hpc.final.var = Mcond.tm.initialState := by
            dsimp only [s_in] at hpc_var; rw [hpc_var, hv]; rfl
          have hSc_in : hpc.final.stk (Ec.embK Mcond.tm.k₀) =
              (sj.map Mcond.inEquiv.invFun).map (Ec.eqΓ Mcond.tm.k₀) := by
            dsimp [Ec]; rw [hpc_dst]; dsimp [s_in]; rw [hst]; simp [sj]
          have hSc_empty : ∀ kc : Mcond.tm.K, kc ≠ Mcond.tm.k₀ → hpc.final.stk (Ec.embK kc) = [] := by
            intro kc hkc; dsimp [Ec]
            rw [hpc_other (.inl kc) (fun h => by cases h) (fun h => hkc (Sum.inl.inj h)) (fun h => by cases h)]
            exact hother (.inl kc) (fun h => by cases h)
          let rc := Ec.run mH (fun _ => rfl) (sj.map Mcond.inEquiv.invFun)
            ([cond sj].map Mcond.outEquiv.invFun) (Mcond.time.eval sj.length) (Mcond.outputs sj)
            hpc.final.var hpc.final.stk hvc_get hSc_in hSc_empty
          have hev1 := StateTransition.EvalsToInTime.trans (Turing.TM2.step mH)
            (4 + 4 * (s_in.stk (.inr (.inr 2))).length) (Mcond.time.eval sj.length)
            ⟨some (.inl prepCondProg.start), v_in, stk_in⟩
            ⟨some (.inr (.inl Mcond.tm.main)), hpc.final.var, hpc.final.stk⟩
            (some rc.final) hpc.eval rc.eval
          let sc : TMState KH ΓH σH := ⟨rc.final.var, rc.final.stk⟩
          have hqc := hspecPostCond.run mH (fun l => .inr (.inr (.inl l))) branchLbl (fun _ => rfl) sc trivial
          rcases hqc.ok with ⟨hqc_k1, hqc_other, hqc_var⟩
          have hcfgrc : rc.final = ⟨some (.inr (.inr (.inl postCondProg.start))), sc.var, sc.stk⟩ := by
            rcases h : rc.final with ⟨l, v, st⟩
            have hl := rc.l_eq; rw [h] at hl; dsimp [Ec] at hl
            dsimp only [sc]; rw [h]; exact congrArg (fun ll => (⟨ll, v, st⟩ : tm.Cfg)) hl
          have hev2 := StateTransition.EvalsToInTime.trans (Turing.TM2.step mH)
            (Mcond.time.eval sj.length + (4 + 4 * (s_in.stk (.inr (.inr 2))).length))
            (3 + 2 * (sc.stk (.inl Mcond.tm.k₁)).length)
            ⟨some (.inl prepCondProg.start), v_in, stk_in⟩ rc.final
            (some ⟨some branchLbl, hqc.final.var, hqc.final.stk⟩)
            hev1 (by rw [hcfgrc]; exact hqc.eval)
          have hsc_k1 : sc.stk (.inl Mcond.tm.k₁) = [Mcond.outEquiv.invFun (cond sj)] := by
            have h := rc.stk_out; dsimp [Ec] at h; rw [List.map_id] at h; exact h
          have hrc_v : rc.final.var = tm.initialState :=
            Ec.var_ext _ _ (rc.frame_eq.trans (by dsimp only [s_in] at hpc_var; rw [hpc_var, hv]; rfl)) rc.var_eq
          have hqc_var_eq : hqc.final.var = (Mcond.tm.initialState, (Mstep.tm.initialState, cond sj), none) := by
            dsimp only [sc] at hqc_var hsc_k1
            rw [hqc_var, hrc_v, hsc_k1]
            simp [tm]
          let sq : TMState KH ΓH σH := ⟨hqc.final.var, hqc.final.stk⟩
          have hsq_buf : sq.stk (.inr (.inr 1)) = [] := by
            dsimp [sq]; rw [hqc_other (.inr (.inr 1)) (fun h => by cases h)]
            dsimp [sc]; rw [rc.stk_other (.inr (.inr 1)) (fun _ h => by cases h)]
            exact hpc_buf
          have hsq_2 : sq.stk (.inr (.inr 2)) = sj := by
            dsimp [sq]; rw [hqc_other (.inr (.inr 2)) (fun h => by cases h)]
            dsimp [sc]; rw [rc.stk_other (.inr (.inr 2)) (fun _ h => by cases h)]
            rw [hpc_src]; exact hst
          have hsq_0 : sq.stk (.inr (.inr 0)) = [] := by
            dsimp [sq]; rw [hqc_other (.inr (.inr 0)) (fun h => by cases h)]
            dsimp [sc]; rw [rc.stk_other (.inr (.inr 0)) (fun _ h => by cases h)]
            rw [hpc_other (.inr (.inr 0)) hk_ne20.symm (fun h => by cases h) hk_ne10.symm]
            exact hother (.inr (.inr 0)) hk_ne20.symm
          have hlen_sj : sj.length ≤ S := hsize x j (by omega)
          have hcond_mono : Mcond.time.eval sj.length ≤ (Mcond.time.comp sizePoly).eval x.length := by
            rw [Polynomial.eval_comp]; exact poly_eval_mono Mcond.time hlen_sj
          have hlen_s_in : (s_in.stk (.inr (.inr 2))).length = sj.length := by dsimp [s_in]; rw [hst]
          have hlen_sc_k1 : (sc.stk (.inl Mcond.tm.k₁)).length = 1 := by rw [hsc_k1]; rfl
          have hlen_sq_2 : (sq.stk (.inr (.inr 2))).length = sj.length := by rw [hsq_2]
          by_cases hcj : cond sj = true
          · have hstep_br : Turing.TM2.step mH ⟨some branchLbl, hqc.final.var, hqc.final.stk⟩ =
                some ⟨some (.inr (.inr (.inr (.inr (.inl prepStepProg.start))))),
                  hqc.final.var, hqc.final.stk⟩ := by
              rw [Turing.TM2.step]; dsimp only [branchLbl, mH, Turing.TM2.stepAux]
              simp [hqc_var_eq, hcj]
            have hev3 := StateTransition.EvalsToInTime.trans (Turing.TM2.step mH)
              ((3 + 2 * (sc.stk (.inl Mcond.tm.k₁)).length) +
                (Mcond.time.eval sj.length + (4 + 4 * (s_in.stk (.inr (.inr 2))).length)))
              1
              ⟨some (.inl prepCondProg.start), v_in, stk_in⟩
              ⟨some branchLbl, hqc.final.var, hqc.final.stk⟩
              (some ⟨some (.inr (.inr (.inr (.inr (.inl prepStepProg.start))))),
                hqc.final.var, hqc.final.stk⟩)
              hev2 (evalsToInTime_step hstep_br)
            have hps := hspecPrepStep.run mH
              (fun l => .inr (.inr (.inr (.inr (.inl l)))))
              (.inr (.inr (.inr (.inr (.inr (.inl Mstep.tm.main))))))
              (fun _ => rfl) sq hsq_buf
            rcases hps.ok with ⟨hps_2, hps_buf, hps_dst, hps_other, hps_var⟩
            have hev4 := StateTransition.EvalsToInTime.trans (Turing.TM2.step mH)
              (1 + ((3 + 2 * (sc.stk (.inl Mcond.tm.k₁)).length) +
                (Mcond.time.eval sj.length + (4 + 4 * (s_in.stk (.inr (.inr 2))).length))))
              (5 + 4 * (sq.stk (.inr (.inr 2))).length)
              ⟨some (.inl prepCondProg.start), v_in, stk_in⟩
              ⟨some (.inr (.inr (.inr (.inr (.inl prepStepProg.start))))), hqc.final.var, hqc.final.stk⟩
              (some ⟨some (.inr (.inr (.inr (.inr (.inr (.inl Mstep.tm.main)))))),
                hps.final.var, hps.final.stk⟩)
              hev3 hps.eval
            have hvs_get : Es.getVar hps.final.var = Mstep.tm.initialState := by
              dsimp [Es]; dsimp only [sq] at hps_var; rw [hps_var, hqc_var_eq]
            have hSs_in : hps.final.stk (Es.embK Mstep.tm.k₀) =
                (sj.map Mstep.inEquiv.invFun).map (Es.eqΓ Mstep.tm.k₀) := by
              dsimp [Es]; rw [hps_dst, hsq_2]
              have hsq_sk0 : sq.stk (.inr (.inl Mstep.tm.k₀)) = [] := by
                dsimp [sq]; rw [hqc_other (.inr (.inl Mstep.tm.k₀)) (fun h => by cases h)]
                dsimp [sc]; rw [rc.stk_other (.inr (.inl Mstep.tm.k₀)) (fun _ h => by cases h)]
                rw [hpc_other (.inr (.inl Mstep.tm.k₀)) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)]
                exact hother (.inr (.inl Mstep.tm.k₀)) (fun h => by cases h)
              rw [hsq_sk0, List.append_nil, List.map_id]; rfl
            have hSs_empty : ∀ ks : Mstep.tm.K, ks ≠ Mstep.tm.k₀ → hps.final.stk (Es.embK ks) = [] := by
              intro ks hks; dsimp [Es]
              rw [hps_other (.inr (.inl ks)) (fun h => by cases h) (fun h => by cases h)
                (fun h => hks (Sum.inl.inj (Sum.inr.inj h)))]
              dsimp [sq]; rw [hqc_other (.inr (.inl ks)) (fun h => by cases h)]
              dsimp [sc]; rw [rc.stk_other (.inr (.inl ks)) (fun _ h => by cases h)]
              rw [hpc_other (.inr (.inl ks)) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)]
              exact hother (.inr (.inl ks)) (fun h => by cases h)
            let rs := Es.run mH (fun _ => rfl) (sj.map Mstep.inEquiv.invFun)
              ((step sj).map Mstep.outEquiv.invFun) (Mstep.time.eval sj.length) (Mstep.outputs sj)
              hps.final.var hps.final.stk hvs_get hSs_in hSs_empty
            have hev5 := StateTransition.EvalsToInTime.trans (Turing.TM2.step mH)
              ((5 + 4 * (sq.stk (.inr (.inr 2))).length) +
                (1 + ((3 + 2 * (sc.stk (.inl Mcond.tm.k₁)).length) +
                  (Mcond.time.eval sj.length + (4 + 4 * (s_in.stk (.inr (.inr 2))).length)))))
              (Mstep.time.eval sj.length)
              ⟨some (.inl prepCondProg.start), v_in, stk_in⟩
              ⟨some (.inr (.inr (.inr (.inr (.inr (.inl Mstep.tm.main)))))),
                hps.final.var, hps.final.stk⟩
              (some rs.final) hev4 rs.eval
            let ss : TMState KH ΓH σH := ⟨rs.final.var, rs.final.stk⟩
            have hss_buf : ss.stk (.inr (.inr 1)) = [] := by
              dsimp [ss]; rw [rs.stk_other (.inr (.inr 1)) (fun _ h => by cases h)]; exact hps_buf
            have hqs := hspecPostStep.run mH
              (fun l => .inr (.inr (.inr (.inr (.inr (.inr (.inl l)))))))
              (.inl prepCondProg.start) (fun _ => rfl) ss hss_buf
            rcases hqs.ok with ⟨hqs_src, hqs_buf, hqs_dst, hqs_other, hqs_var⟩
            have hcfgrs : rs.final = ⟨some (.inr (.inr (.inr (.inr (.inr (.inr (.inl postStepProg.start))))))),
                ss.var, ss.stk⟩ := by
              rcases h : rs.final with ⟨l, v, st⟩
              have hl := rs.l_eq; rw [h] at hl; dsimp [Es] at hl
              dsimp only [ss]; rw [h]; exact congrArg (fun ll => (⟨ll, v, st⟩ : tm.Cfg)) hl
            have hev6 := StateTransition.EvalsToInTime.trans (Turing.TM2.step mH)
              (Mstep.time.eval sj.length +
                ((5 + 4 * (sq.stk (.inr (.inr 2))).length) +
                  (1 + ((3 + 2 * (sc.stk (.inl Mcond.tm.k₁)).length) +
                    (Mcond.time.eval sj.length + (4 + 4 * (s_in.stk (.inr (.inr 2))).length))))))
              (4 + 4 * (ss.stk (.inr (.inl Mstep.tm.k₁))).length)
              ⟨some (.inl prepCondProg.start), v_in, stk_in⟩
              rs.final
              (some ⟨some (.inl prepCondProg.start), hqs.final.var, hqs.final.stk⟩)
              hev5 (by rw [hcfgrs]; exact hqs.eval)
            have hqs_var_fin : hqs.final.var = tm.initialState := by
              have hss_v : ss.var = tm.initialState := by
                dsimp [ss]
                apply Es.var_ext
                · exact rs.frame_eq.trans (by dsimp only [sq] at hps_var; rw [hps_var, hqc_var_eq])
                · exact rs.var_eq
              dsimp only [ss] at hqs_var hss_v
              rw [hqs_var, hss_v]; rfl
            have hsj1 : boundedLoopAux cond step (j + 1) x = step sj := by
              have h1 := boundedLoopAux_add cond step j 1 x
              simpa [boundedLoopAux, hcj, sj] using h1
            have hqs_stk_2 : hqs.final.stk (.inr (.inr 2)) = boundedLoopAux cond step (j + 1) x := by
              have hrs_k1 : ss.stk (.inr (.inl Mstep.tm.k₁)) = (step sj).map Mstep.outEquiv.invFun := by
                have h := rs.stk_out; dsimp [Es] at h; rw [List.map_id] at h; exact h
              have hss_2 : ss.stk (.inr (.inr 2)) = [] := by
                dsimp [ss]; rw [rs.stk_other (.inr (.inr 2)) (fun _ h => by cases h)]; exact hps_2
              rw [hqs_dst, hrs_k1, hss_2, List.append_nil, List.map_map, hsj1]
              simp
            have hqs_stk_other : ∀ k : KH, k ≠ .inr (.inr 2) → hqs.final.stk k = [] := by
              intro k hk
              cases k with
              | inl kc =>
                rw [hqs_other (.inl kc) (fun h => by cases h) (fun h => by cases h) hk]
                dsimp [ss]; rw [rs.stk_other (.inl kc) (fun _ h => by cases h)]
                rw [hps_other (.inl kc) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)]
                dsimp [sq]
                by_cases hkc : kc = Mcond.tm.k₁
                · subst hkc; exact hqc_k1
                · rw [hqc_other (.inl kc) (fun h => hkc (Sum.inl.inj h))]
                  dsimp [sc]; exact rc.stk_empty kc hkc
              | inr k' =>
                cases k' with
                | inl ks =>
                  by_cases hks : ks = Mstep.tm.k₁
                  · subst hks; exact hqs_src
                  · rw [hqs_other (.inr (.inl ks)) (fun h => hks (Sum.inl.inj (Sum.inr.inj h)))
                      (fun h => by cases h) hk]
                    dsimp [ss]; exact rs.stk_empty ks hks
                | inr i =>
                  fin_cases i
                  · change hqs.final.stk (.inr (.inr 0)) = []
                    rw [hqs_other (.inr (.inr 0)) (fun h => by cases h) hk_ne10.symm hk]
                    dsimp [ss]; rw [rs.stk_other (.inr (.inr 0)) (fun _ h => by cases h)]
                    rw [hps_other (.inr (.inr 0)) hk_ne20.symm hk_ne10.symm (fun h => by cases h)]
                    exact hsq_0
                  · exact hqs_buf
                  · exact False.elim (hk rfl)
            have htail := ih (j + 1) (by omega) hqs.final.var hqs.final.stk hqs_var_fin hqs_stk_2 hqs_stk_other
            have htot := StateTransition.EvalsToInTime.trans (Turing.TM2.step mH)
              ((4 + 4 * (ss.stk (.inr (.inl Mstep.tm.k₁))).length) +
                (Mstep.time.eval sj.length +
                  ((5 + 4 * (sq.stk (.inr (.inr 2))).length) +
                    (1 + ((3 + 2 * (sc.stk (.inl Mcond.tm.k₁)).length) +
                      (Mcond.time.eval sj.length + (4 + 4 * (s_in.stk (.inr (.inr 2))).length)))))))
              (m * iterB + exitB)
              ⟨some (.inl prepCondProg.start), v_in, stk_in⟩
              ⟨some (.inl prepCondProg.start), hqs.final.var, hqs.final.stk⟩
              (some (Turing.haltList tm ((boundedLoopFn cond step bound x).map (Equiv.refl Bool).invFun)))
              hev6 htail
            have hlen_step_sj : (step sj).length ≤ S := by
              rw [← hsj1]; exact hsize x (j + 1) (by omega)
            have hstep_mono : Mstep.time.eval sj.length ≤ (Mstep.time.comp sizePoly).eval x.length := by
              rw [Polynomial.eval_comp]; exact poly_eval_mono Mstep.time hlen_sj
            have hlen_ss_k1 : (ss.stk (.inr (.inl Mstep.tm.k₁))).length = (step sj).length := by
              have h := rs.stk_out; dsimp [Es, ss] at h ⊢; rw [List.map_id] at h; rw [h, List.length_map]
            refine evalsToInTime_mono ?_ htot
            change _ ≤ (m + 1) * iterB + exitB
            have hiter_eq : iterB = (19 + 12 * S) + (Mcond.time.comp sizePoly).eval x.length +
                (Mstep.time.comp sizePoly).eval x.length := by
              dsimp [iterB, iterPoly, S]
              simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
            rw [Nat.add_mul, Nat.one_mul, hiter_eq]
            omega
          · have hcj_f : cond sj = false := Bool.eq_false_iff.mpr hcj
            have hqc_var_f : hqc.final.var = tm.initialState := by
              rw [hqc_var_eq, hcj_f]
            have hstep_br : Turing.TM2.step mH ⟨some branchLbl, hqc.final.var, hqc.final.stk⟩ =
                some ⟨some (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl exitProg.start)))))))),
                  hqc.final.var, hqc.final.stk⟩ := by
              rw [Turing.TM2.step]; dsimp only [branchLbl, mH, Turing.TM2.stepAux]
              simp [hqc_var_f, tm]
            have hev3 := StateTransition.EvalsToInTime.trans (Turing.TM2.step mH)
              ((3 + 2 * (sc.stk (.inl Mcond.tm.k₁)).length) +
                (Mcond.time.eval sj.length + (4 + 4 * (s_in.stk (.inr (.inr 2))).length)))
              1
              ⟨some (.inl prepCondProg.start), v_in, stk_in⟩
              ⟨some branchLbl, hqc.final.var, hqc.final.stk⟩
              (some ⟨some (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl exitProg.start)))))))),
                hqc.final.var, hqc.final.stk⟩)
              hev2 (evalsToInTime_step hstep_br)
            have hex := hspecExit.run mH (fun l => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl l))))))))
              haltLbl (fun _ => rfl) sq hsq_buf
            rcases hex.ok with ⟨hex_2, hex_1, hex_0, hex_other, hex_var⟩
            have hev4 := StateTransition.EvalsToInTime.trans (Turing.TM2.step mH)
              (1 + ((3 + 2 * (sc.stk (.inl Mcond.tm.k₁)).length) +
                (Mcond.time.eval sj.length + (4 + 4 * (s_in.stk (.inr (.inr 2))).length))))
              (4 + 4 * (sq.stk (.inr (.inr 2))).length)
              ⟨some (.inl prepCondProg.start), v_in, stk_in⟩
              ⟨some (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl exitProg.start)))))))),
                hqc.final.var, hqc.final.stk⟩
              (some ⟨some haltLbl, hex.final.var, hex.final.stk⟩)
              hev3 hex.eval
            have hsj_eq_fn : sj = boundedLoopFn cond step bound x := by
              change sj = boundedLoopAux cond step N x
              rw [← hj, boundedLoopAux_add, boundedLoopAux_of_false hcj_f]
            have hhalt_cfg : (⟨none, hex.final.var, hex.final.stk⟩ : tm.Cfg) =
                Turing.haltList tm ((boundedLoopFn cond step bound x).map (Equiv.refl Bool).invFun) := by
              have hv_fin : hex.final.var = tm.initialState := by
                dsimp only [sq] at hex_var; rw [hex_var, hqc_var_f]; rfl
              have hstk_fin : hex.final.stk =
                  (Turing.haltList tm ((boundedLoopFn cond step bound x).map (Equiv.refl Bool).invFun)).stk := by
                funext k
                cases k with
                | inl kc =>
                  rw [hhalt_ne (.inl kc) _ (fun h => by cases h)]
                  rw [hex_other (.inl kc) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)]
                  dsimp [sq]
                  by_cases hkc : kc = Mcond.tm.k₁
                  · subst hkc; exact hqc_k1
                  · rw [hqc_other (.inl kc) (fun h => hkc (Sum.inl.inj h))]
                    dsimp [sc]; exact rc.stk_empty kc hkc
                | inr k' =>
                  cases k' with
                  | inl ks =>
                    rw [hhalt_ne (.inr (.inl ks)) _ (fun h => by cases h)]
                    rw [hex_other (.inr (.inl ks)) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)]
                    dsimp [sq]; rw [hqc_other (.inr (.inl ks)) (fun h => by cases h)]
                    dsimp [sc]; rw [rc.stk_other (.inr (.inl ks)) (fun _ h => by cases h)]
                    rw [hpc_other (.inr (.inl ks)) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)]
                    exact hother (.inr (.inl ks)) (fun h => by cases h)
                  | inr i =>
                    fin_cases i
                    · change hex.final.stk (.inr (.inr 0)) =
                        (Turing.haltList tm ((boundedLoopFn cond step bound x).map (Equiv.refl Bool).invFun)).stk (.inr (.inr 0))
                      dsimp [Turing.haltList, tm]
                      rw [hex_0, hsq_2, hsq_0, List.append_nil, ← hsj_eq_fn]
                      simp
                    · dsimp only
                      rw [hhalt_ne _ _ (fun h => by have h' := congrArg Fin.val (Sum.inr.inj (Sum.inr.inj h)); simp at h')]
                      exact hex_1
                    · dsimp only
                      rw [hhalt_ne _ _ (fun h => by have h' := congrArg Fin.val (Sum.inr.inj (Sum.inr.inj h)); simp at h')]
                      exact hex_2
              change ({ l := none, var := hex.final.var, stk := hex.final.stk } : tm.Cfg) =
                { l := none, var := tm.initialState,
                  stk := (Turing.haltList tm ((boundedLoopFn cond step bound x).map (Equiv.refl Bool).invFun)).stk }
              rw [hv_fin, hstk_fin]
            have hstep_halt : Turing.TM2.step mH ⟨some haltLbl, hex.final.var, hex.final.stk⟩ =
                some (Turing.haltList tm ((boundedLoopFn cond step bound x).map (Equiv.refl Bool).invFun)) := by
              rw [Turing.TM2.step]; dsimp only [haltLbl, mH, Turing.TM2.stepAux]; exact congrArg some hhalt_cfg
            have htot := StateTransition.EvalsToInTime.trans (Turing.TM2.step mH)
              ((4 + 4 * (sq.stk (.inr (.inr 2))).length) +
                (1 + ((3 + 2 * (sc.stk (.inl Mcond.tm.k₁)).length) +
                  (Mcond.time.eval sj.length + (4 + 4 * (s_in.stk (.inr (.inr 2))).length)))))
              1
              ⟨some (.inl prepCondProg.start), v_in, stk_in⟩
              ⟨some haltLbl, hex.final.var, hex.final.stk⟩
              (some (Turing.haltList tm ((boundedLoopFn cond step bound x).map (Equiv.refl Bool).invFun)))
              hev4 (evalsToInTime_step hstep_halt)
            refine evalsToInTime_mono ?_ htot
            change _ ≤ (m + 1) * iterB + exitB
            have hexit_eq : exitB = (15 + 8 * S) + (Mcond.time.comp sizePoly).eval x.length := by
              dsimp [exitB, exitPoly, S]
              simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
            rw [hexit_eq]
            omega
      let cfg₀ := Turing.initList tm (x.map (Equiv.refl Bool).invFun)
      have hres := loopRun N 0 (Nat.zero_add N) cfg₀.var cfg₀.stk rfl
        (by simp [cfg₀, Turing.initList, tm, boundedLoopAux])
        (fun k hk => by dsimp [cfg₀, Turing.initList, tm]; exact dif_neg hk)
      refine evalsToInTime_mono ?_ hres
      simp [N, iterB, exitB, Polynomial.eval_add, Polynomial.eval_mul] }

theorem IsPolyTimeFn.boundedLoop {cond : List Bool → Bool} {step : List Bool → List Bool}
    (hc : IsPolyTimeFn (fun x => [cond x])) (hs : IsPolyTimeFn step)
    (bound sizePoly : Polynomial ℕ)
    (hterm : ∀ x : List Bool, cond (boundedLoopAux cond step (bound.eval x.length) x) = false)
    (hsize : ∀ x : List Bool, ∀ k ≤ bound.eval x.length,
      (boundedLoopAux cond step k x).length ≤ sizePoly.eval x.length) :
    IsPolyTimeFn (boundedLoopFn cond step bound) :=
  let ⟨Mc⟩ := hc; let ⟨Ms⟩ := hs; ⟨PolyTimeTM.boundedLoop Mc Ms bound sizePoly hterm hsize⟩

end Combinators

section ComplexityClosure

theorem PolyManyOneReducible.refl (L : Set (List Bool)) : PolyManyOneReducible L L :=
  ⟨_root_.id, IsPolyTimeFn.id, fun _ => Iff.rfl⟩

theorem PolyManyOneReducible.trans {L₁ L₂ L₃ : Set (List Bool)}
    (h₁₂ : PolyManyOneReducible L₁ L₂) (h₂₃ : PolyManyOneReducible L₂ L₃) :
    PolyManyOneReducible L₁ L₃ := by
  rcases h₁₂ with ⟨f, hf, hiff₁⟩
  rcases h₂₃ with ⟨g, hg, hiff₂⟩
  exact ⟨g ∘ f, hf.comp hg, fun x => (hiff₁ x).trans (hiff₂ (f x))⟩

theorem inNP_of_inP {L : Set (List Bool)} (hL : InP L) : InNP L := by
  rcases hL with ⟨dec, hdec, hiff⟩
  refine ⟨fun z => dec (pairFst z), 0, IsPolyTimeFn.fst.comp hdec, fun x => ?_⟩
  constructor
  · intro hx
    exact ⟨[], by simp, by simp [pairFst_encodePair, (hiff x).mpr hx]⟩
  · rintro ⟨w, _, hw⟩
    simp only [pairFst_encodePair] at hw
    exact (hiff x).mp hw

end ComplexityClosure

section ListPrimitives

private abbrev boolAcc : RegBoolAcc (Option Bool) Unit := unitRegAcc

theorem isPolyTimeFn_reverse : IsPolyTimeFn List.reverse := by
  refine ⟨polyTimeTMOfBoolProg 2 0 1 (none : Option Bool)
    (moveRevMapProg boolAcc 0 1 _root_.id _root_.id) List.reverse (2 * Polynomial.X + 2) (fun x => ?_)⟩
  refine Spec.weaken (moveRevMapProg_spec (K := Fin 2) (Γ := fun _ => Bool) boolAcc 0 1 (by decide) _root_.id _root_.id)
    (fun _ _ => trivial)
    (fun s s' ⟨hvar, h0, hother⟩ ⟨h0', h1', hoth', hvar'⟩ => by
      refine ⟨hvar', ?_, fun k hk => ?_⟩
      · simp [h1', h0, hother 1 (by decide)]
      · fin_cases k
        · exact h0'
        · exact False.elim (hk rfl))
    (fun s ⟨_, h0, _⟩ => by
      rw [h0]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
      omega)

theorem IsPolyTimeFn.reverse {f : List Bool → List Bool} (hf : IsPolyTimeFn f) :
    IsPolyTimeFn (fun x => (f x).reverse) :=
  hf.comp isPolyTimeFn_reverse

theorem isPolyTimeFn_isEmpty : IsPolyTimeFn (fun x : List Bool => [x.isEmpty]) := by
  let prog : Prog (Fin 2) (fun _ => Bool) (Option Bool) :=
    .seq (.act (.peek 0 (fun _ o => some o.isNone)))
      (.seq (.act (.push 1 (fun o => o.getD true)))
        (.seq (clearStkProg (fun _ => Bool) boolAcc 0)
          (.act (.load (fun _ => none)))))
  refine ⟨polyTimeTMOfBoolProg 2 0 1 (none : Option Bool) prog
    (fun x => [x.isEmpty]) (2 * Polynomial.X + 5) (fun x => ?_)⟩
  have sp1 : Spec (.act (.peek (K := Fin 2) (Γ := fun _ => Bool) 0 (fun (_ : Option Bool) o => some o.isNone)))
      (fun _ => True)
      (fun s s' => s' = (Act.peek (K := Fin 2) (Γ := fun _ => Bool) 0 (fun (_ : Option Bool) o => some o.isNone)).eval s)
      (fun _ => 1) := Spec.act _
  have sp2 : Spec (.act (.push (K := Fin 2) (Γ := fun _ => Bool) 1 (fun o : Option Bool => o.getD true)))
      (fun _ => True)
      (fun s s' => s' = (Act.push (K := Fin 2) (Γ := fun _ => Bool) 1 (fun o : Option Bool => o.getD true)).eval s)
      (fun _ => 1) := Spec.act _
  have sp3 := clearStkProg_spec (K := Fin 2) (Γ := fun _ => Bool) boolAcc 0
  have sp4 : Spec (.act (.load (K := Fin 2) (Γ := fun _ => Bool) (fun _ : Option Bool => none)))
      (fun _ => True)
      (fun s s' => s' = (Act.load (K := Fin 2) (Γ := fun _ => Bool) (fun _ : Option Bool => none)).eval s)
      (fun _ => 1) := Spec.act _
  have sp34 : Spec (K := Fin 2) (.seq (clearStkProg (fun _ => Bool) boolAcc 0) (.act (.load (fun _ => none))))
      (fun _ => True)
      (fun s s' => s'.stk 0 = [] ∧ (∀ j : Fin 2, j ≠ 0 → s'.stk j = s.stk j) ∧ s'.var = none)
      (fun s => 3 + 2 * (s.stk 0).length) :=
    Spec.weaken
      (Spec.seq (totalTime := fun s => 3 + 2 * (s.stk 0).length)
        sp3 sp4 (fun _ _ _ _ => trivial) (fun _ _ _ _ => by omega))
      (fun _ _ => trivial)
      (fun s s' _ ⟨smid, ⟨h0m, hothm, _⟩, hs'⟩ => by
        subst hs'
        exact ⟨h0m, fun j hj => hothm j hj, rfl⟩)
      (fun _ _ => le_rfl)
  have sp234 : Spec (K := Fin 2) (.seq (.act (.push (1 : Fin 2) (fun o => o.getD true)))
        (.seq (clearStkProg (fun _ => Bool) boolAcc 0) (.act (.load (fun _ => none)))))
      (fun _ => True)
      (fun s s' => s'.stk 0 = [] ∧ s'.stk 1 = s.var.getD true :: s.stk 1 ∧ s'.var = none)
      (fun s => 4 + 2 * (s.stk 0).length) :=
    Spec.weaken
      (Spec.seq (totalTime := fun s => 4 + 2 * (s.stk 0).length)
        sp2 sp34 (fun _ _ _ _ => trivial)
        (fun s _ _ hs₁ => by subst hs₁; simp [Act.eval]; omega))
      (fun _ _ => trivial)
      (fun s s' _ ⟨smid, hsmid, h0', h1', hvar'⟩ => by
        subst hsmid
        refine ⟨h0', ?_, hvar'⟩
        rw [h1' 1 (by decide)]
        simp [Act.eval])
      (fun _ _ => le_rfl)
  refine Spec.weaken
    (Spec.seq (totalTime := fun s => 5 + 2 * (s.stk 0).length)
      sp1 sp234 (fun _ _ _ _ => trivial)
      (fun s _ _ hs₁ => by subst hs₁; simp [Act.eval]; omega))
    (fun _ _ => trivial)
    (fun s s' ⟨_, h0, hother⟩ ⟨smid, hsmid, h0', h1', hvar'⟩ => by
      subst hsmid
      refine ⟨hvar', ?_, fun k hk => ?_⟩
      · rw [h1']
        cases x <;> simp [Act.eval, h0, hother 1 (by decide)]
      · fin_cases k
        · exact h0'
        · exact False.elim (hk rfl))
    (fun s ⟨_, h0, _⟩ => by
      rw [h0]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
      omega)

theorem IsPolyTimeFn.isEmpty {f : List Bool → List Bool} (hf : IsPolyTimeFn f) :
    IsPolyTimeFn (fun x => [(f x).isEmpty]) :=
  hf.comp isPolyTimeFn_isEmpty

theorem isPolyTimeFn_head :
    IsPolyTimeFn (fun x : List Bool => match x with | [] => [] | b :: _ => [b]) := by
  let actPop : Act (Fin 2) (fun _ => Bool) (Option Bool) := .pop 0 (fun _ o => o)
  let actPush : Act (Fin 2) (fun _ => Bool) (Option Bool) :=
    .ite (fun o => o.isSome) (.push 1 (fun o => o.getD false)) .nop
  let actClr : Act (Fin 2) (fun _ => Bool) (Option Bool) := .load (fun _ => none)
  let prog : Prog (Fin 2) (fun _ => Bool) (Option Bool) :=
    .seq (.act actPop) (.seq (.act actPush) (.seq (clearStkProg (fun _ => Bool) boolAcc 0) (.act actClr)))
  refine ⟨polyTimeTMOfBoolProg 2 0 1 (none : Option Bool) prog
    (fun x => match x with | [] => [] | b :: _ => [b]) (2 * Polynomial.X + 5) (fun x => ?_)⟩
  have sp1 : Spec (.act actPop) (fun _ => True) (fun s s' => s' = actPop.eval s) (fun _ => 1) := Spec.act _
  have sp2 : Spec (.act actPush) (fun _ => True) (fun s s' => s' = actPush.eval s) (fun _ => 1) := Spec.act _
  have sp3 := clearStkProg_spec (K := Fin 2) (Γ := fun _ => Bool) boolAcc 0
  have sp4 : Spec (.act actClr) (fun _ => True) (fun s s' => s' = actClr.eval s) (fun _ => 1) := Spec.act _
  have sp34 : Spec (K := Fin 2) (.seq (clearStkProg (fun _ => Bool) boolAcc 0) (.act actClr))
      (fun _ => True)
      (fun s s' => s'.stk 0 = [] ∧ (∀ j : Fin 2, j ≠ 0 → s'.stk j = s.stk j) ∧ s'.var = none)
      (fun s => 3 + 2 * (s.stk 0).length) :=
    Spec.weaken
      (Spec.seq (totalTime := fun s => 3 + 2 * (s.stk 0).length)
        sp3 sp4 (fun _ _ _ _ => trivial) (fun _ _ _ _ => by omega))
      (fun _ _ => trivial)
      (fun s s' _ ⟨smid, ⟨h0m, hothm, _⟩, hs'⟩ => by
        subst hs'; exact ⟨h0m, fun j hj => hothm j hj, rfl⟩)
      (fun _ _ => le_rfl)
  have sp234 : Spec (K := Fin 2) (.seq (.act actPush) (.seq (clearStkProg (fun _ => Bool) boolAcc 0) (.act actClr)))
      (fun _ => True)
      (fun s s' => s'.stk 0 = [] ∧
        s'.stk 1 = (if s.var.isSome then s.var.getD false :: s.stk 1 else s.stk 1) ∧
        s'.var = none)
      (fun s => 4 + 2 * (s.stk 0).length) :=
    Spec.weaken
      (Spec.seq (totalTime := fun s => 4 + 2 * (s.stk 0).length)
        sp2 sp34 (fun _ _ _ _ => trivial)
        (fun s _ _ hs₁ => by
          subst hs₁
          cases hv : s.var <;> (simp [actPush, Act.eval, hv]; omega)))
      (fun _ _ => trivial)
      (fun s s' _ ⟨smid, hsmid, h0', h1', hvar'⟩ => by
        subst hsmid
        refine ⟨h0', ?_, hvar'⟩
        rw [h1' 1 (by decide)]
        cases hv : s.var <;> simp [actPush, Act.eval, hv])
      (fun _ _ => le_rfl)
  refine Spec.weaken
    (Spec.seq (totalTime := fun s => 5 + 2 * (s.stk 0).length)
      sp1 sp234 (fun _ _ _ _ => trivial)
      (fun s _ _ hs₁ => by
        subst hs₁
        cases hs0 : s.stk 0
        · simp [actPop, Act.eval, hs0]
        · simp [actPop, Act.eval, hs0]; omega))
    (fun _ _ => trivial)
    (fun s s' ⟨_, h0, hother⟩ ⟨smid, hsmid, h0', h1', hvar'⟩ => by
      subst hsmid
      refine ⟨hvar', ?_, fun k hk => ?_⟩
      · rw [h1']
        cases hx : x with
        | nil => simp [actPop, Act.eval, h0, hx, hother 1 (by decide)]
        | cons b bs => simp [actPop, Act.eval, h0, hx, hother 1 (by decide)]
      · fin_cases k
        · exact h0'
        · exact False.elim (hk rfl))
    (fun s ⟨_, h0, _⟩ => by
      rw [h0]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
      omega)

theorem isPolyTimeFn_tail : IsPolyTimeFn List.tail := by
  let actPop : Act (Fin 3) (fun _ => Bool) (Option Bool) := .pop 0 (fun _ _ => none)
  let prog : Prog (Fin 3) (fun _ => Bool) (Option Bool) :=
    .seq (.act actPop) (moveOrderMapProg boolAcc 0 2 1 _root_.id _root_.id _root_.id _root_.id)
  refine ⟨polyTimeTMOfBoolProg 3 0 1 (none : Option Bool) prog List.tail (4 * Polynomial.X + 5) (fun x => ?_)⟩
  have sp1 : Spec (.act actPop) (fun s => ∀ k : Fin 3, k ≠ 0 → s.stk k = [])
      (fun s s' => s' = actPop.eval s) (fun _ => 1) := Spec.weakenPre (Spec.act _) (fun _ _ => trivial)
  have sp2 := moveOrderMapProg_spec (K := Fin 3) (Γ := fun _ => Bool) boolAcc 0 2 1
    (by decide) (by decide) (by decide) _root_.id _root_.id _root_.id _root_.id (fun _ => rfl)
  refine Spec.weaken
    (Spec.seq (totalTime := fun s => 5 + 4 * (s.stk 0).length)
      sp1 sp2
      (fun s _ hother hs₁ => by
        subst hs₁; simp [actPop, Act.eval, hother 2 (by decide)])
      (fun s _ _ hs₁ => by
        subst hs₁
        cases hs0 : s.stk 0
        · simp [actPop, Act.eval, hs0]
        · simp [actPop, Act.eval, hs0]; omega))
    (fun _ ⟨_, _, hother⟩ => hother)
    (fun s s' ⟨_, h0, hother⟩ ⟨smid, hsmid, h0', h2', h1', _, hvar'⟩ => by
      subst hsmid
      refine ⟨hvar', ?_, fun k hk => ?_⟩
      · rw [h1']
        cases hx : x with
        | nil => simp [actPop, Act.eval, h0, hx, hother 1 (by decide)]
        | cons b bs => simp [actPop, Act.eval, h0, hx, hother 1 (by decide)]
      · fin_cases k
        · exact h0'
        · exact False.elim (hk rfl)
        · exact h2')
    (fun s ⟨_, h0, _⟩ => by
      rw [h0]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
      omega)

theorem IsPolyTimeFn.tail {f : List Bool → List Bool} (hf : IsPolyTimeFn f) :
    IsPolyTimeFn (fun x => (f x).tail) :=
  hf.comp isPolyTimeFn_tail

theorem isPolyTimeFn_cons (b : Bool) : IsPolyTimeFn (fun x : List Bool => b :: x) := by
  let actPush : Act (Fin 3) (fun _ => Bool) (Option Bool) := .push 1 (fun _ => b)
  let prog : Prog (Fin 3) (fun _ => Bool) (Option Bool) :=
    .seq (moveOrderMapProg boolAcc 0 2 1 _root_.id _root_.id _root_.id _root_.id) (.act actPush)
  refine ⟨polyTimeTMOfBoolProg 3 0 1 (none : Option Bool) prog (fun x => b :: x) (4 * Polynomial.X + 5) (fun x => ?_)⟩
  have sp1 := moveOrderMapProg_spec (K := Fin 3) (Γ := fun _ => Bool) boolAcc 0 2 1
    (by decide) (by decide) (by decide) _root_.id _root_.id _root_.id _root_.id (fun _ => rfl)
  have sp2 : Spec (.act actPush) (fun _ => True) (fun s s' => s' = actPush.eval s) (fun _ => 1) := Spec.act _
  refine Spec.weaken
    (Spec.seq (totalTime := fun s => 5 + 4 * (s.stk 0).length)
      sp1 sp2 (fun _ _ _ _ => trivial) (fun _ _ _ _ => by omega))
    (fun _ ⟨_, _, hother⟩ => hother 2 (by decide))
    (fun s s' ⟨_, h0, hother⟩ ⟨smid, ⟨h0m, h2m, h1m, _, hvarm⟩, hs'⟩ => by
      subst hs'
      refine ⟨?_, ?_, fun k hk => ?_⟩
      · dsimp [boolAcc, unitRegAcc] at hvarm
        simpa [actPush, Act.eval] using hvarm
      · simp [actPush, Act.eval, h1m, h0, hother 1 (by decide)]
      · fin_cases k
        · simpa [actPush, Act.eval] using h0m
        · exact False.elim (hk rfl)
        · simpa [actPush, Act.eval] using h2m)
    (fun s ⟨_, h0, _⟩ => by
      rw [h0]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
      omega)

theorem IsPolyTimeFn.cons (b : Bool) {f : List Bool → List Bool} (hf : IsPolyTimeFn f) :
    IsPolyTimeFn (fun x => b :: f x) :=
  hf.comp (isPolyTimeFn_cons b)

theorem IsPolyTimeFn.boolNot {c : List Bool → Bool} (hc : IsPolyTimeFn (fun x => [c x])) :
    IsPolyTimeFn (fun x => [!c x]) := by
  have h := IsPolyTimeFn.ite hc (IsPolyTimeFn.const [false]) (IsPolyTimeFn.const [true])
  convert h using 2
  cases c _ <;> rfl

theorem IsPolyTimeFn.boolAnd {c₁ c₂ : List Bool → Bool}
    (h₁ : IsPolyTimeFn (fun x => [c₁ x])) (h₂ : IsPolyTimeFn (fun x => [c₂ x])) :
    IsPolyTimeFn (fun x => [c₁ x && c₂ x]) := by
  have h := IsPolyTimeFn.ite h₁ h₂ (IsPolyTimeFn.const [false])
  convert h using 2
  cases c₁ _ <;> rfl

theorem IsPolyTimeFn.boolOr {c₁ c₂ : List Bool → Bool}
    (h₁ : IsPolyTimeFn (fun x => [c₁ x])) (h₂ : IsPolyTimeFn (fun x => [c₂ x])) :
    IsPolyTimeFn (fun x => [c₁ x || c₂ x]) := by
  have h := IsPolyTimeFn.ite h₁ (IsPolyTimeFn.const [true]) h₂
  convert h using 2
  cases c₁ _ <;> rfl

theorem isPolyTimeFn_headD (d : Bool) : IsPolyTimeFn (fun x : List Bool => [x.headD d]) := by
  have h := IsPolyTimeFn.ite isPolyTimeFn_isEmpty (IsPolyTimeFn.const [d]) isPolyTimeFn_head
  convert h using 2
  cases ‹List Bool› <;> rfl

theorem IsPolyTimeFn.headD (d : Bool) {f : List Bool → List Bool} (hf : IsPolyTimeFn f) :
    IsPolyTimeFn (fun x => [(f x).headD d]) :=
  hf.comp (isPolyTimeFn_headD d)

theorem IsPolyTimeFn.consBool {c : List Bool → Bool} {f : List Bool → List Bool}
    (hc : IsPolyTimeFn (fun x => [c x])) (hf : IsPolyTimeFn f) :
    IsPolyTimeFn (fun x => c x :: f x) := by
  have h := IsPolyTimeFn.ite hc (hf.cons true) (hf.cons false)
  convert h using 2
  cases c _ <;> rfl

theorem isPolyTimeFn_boolNot : IsPolyTimeFn (fun x : List Bool => [!x.headD false]) :=
  IsPolyTimeFn.boolNot (isPolyTimeFn_headD false)

theorem isPolyTimeFn_boolAnd :
    IsPolyTimeFn (fun z : List Bool => [(pairFst z).headD false && (pairSnd z).headD false]) :=
  IsPolyTimeFn.boolAnd (IsPolyTimeFn.fst.headD false) (IsPolyTimeFn.snd.headD false)

theorem isPolyTimeFn_boolOr :
    IsPolyTimeFn (fun z : List Bool => [(pairFst z).headD false || (pairSnd z).headD false]) :=
  IsPolyTimeFn.boolOr (IsPolyTimeFn.fst.headD false) (IsPolyTimeFn.snd.headD false)

private def appendStepCond (s : List Bool) : Bool := !(pairFst s).isEmpty
private def appendStepFn (s : List Bool) : List Bool :=
  encodePair (pairFst s).tail ((pairFst s).headD false :: pairSnd s)

private theorem boundedLoopAux_append :
    ∀ (a : List Bool) (k : ℕ) (b : List Bool), k ≥ a.length →
      boundedLoopAux appendStepCond appendStepFn k (encodePair a b) =
        encodePair [] (a.reverse ++ b)
  | [], k, b, _ => by
    have hc : appendStepCond (encodePair [] b) = false := by simp [appendStepCond]
    simp [boundedLoopAux_of_false hc]
  | c :: cs, k, b, hk => by
    rcases Nat.exists_eq_succ_of_ne_zero (by simp at hk; omega : k ≠ 0) with ⟨k', rfl⟩
    have hc : appendStepCond (encodePair (c :: cs) b) = true := by simp [appendStepCond]
    have hstep : appendStepFn (encodePair (c :: cs) b) = encodePair cs (c :: b) := by
      simp [appendStepFn]
    simp only [boundedLoopAux, hc, ↓reduceIte, hstep]
    rw [boundedLoopAux_append cs k' (c :: b) (by simp at hk; omega)]
    simp [List.reverse_cons, List.append_assoc]

private theorem boundedLoopAux_append_len :
    ∀ (k : ℕ) (a b : List Bool),
      (boundedLoopAux appendStepCond appendStepFn k (encodePair a b)).length ≤
        2 * (a.length + b.length) + 1
  | 0, a, b => by simp [boundedLoopAux]; omega
  | k + 1, [], b => by
    have hc : appendStepCond (encodePair [] b) = false := by simp [appendStepCond]
    simp [boundedLoopAux, hc]; omega
  | k + 1, c :: cs, b => by
    have hc : appendStepCond (encodePair (c :: cs) b) = true := by simp [appendStepCond]
    have hstep : appendStepFn (encodePair (c :: cs) b) = encodePair cs (c :: b) := by
      simp [appendStepFn]
    simp only [boundedLoopAux, hc, ↓reduceIte, hstep]
    have ih := boundedLoopAux_append_len k cs (c :: b)
    simp only [List.length_cons] at ih ⊢
    omega

private theorem decodePairAux_sound :
    ∀ (z acc a b : List Bool),
      decodePairAux acc z = some (a, b) →
      ∃ r : List Bool, a = acc.reverse ++ r ∧ z = r.flatMap (fun x => [true, x]) ++ [false] ++ b
  | [], _, _, _, h => by simp [decodePairAux] at h
  | false :: rest, acc, a, b, h => by
    simp only [decodePairAux, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨[], by simp, by simp⟩
  | true :: [], _, _, _, h => by simp [decodePairAux] at h
  | true :: c :: rest, acc, a, b, h => by
    simp only [decodePairAux] at h
    rcases decodePairAux_sound rest (c :: acc) a b h with ⟨r, hr1, hr2⟩
    refine ⟨c :: r, ?_, ?_⟩
    · rw [hr1]; simp [List.reverse_cons, List.append_assoc]
    · rw [hr2]; simp [List.flatMap_cons]

theorem decodePair_eq_some {z a b : List Bool} (h : decodePair z = some (a, b)) :
    z = encodePair a b := by
  rcases decodePairAux_sound z [] a b h with ⟨r, hr1, hr2⟩
  simp only [List.reverse_nil, List.nil_append] at hr1
  subst hr1
  exact hr2

theorem isPolyTimeFn_append :
    IsPolyTimeFn (fun z : List Bool => pairFst z ++ pairSnd z) := by
  have hInit : IsPolyTimeFn (fun z => encodePair (pairFst z).reverse (pairSnd z)) :=
    (IsPolyTimeFn.fst.reverse).pair IsPolyTimeFn.snd
  have hCond : IsPolyTimeFn (fun s => [appendStepCond s]) :=
    IsPolyTimeFn.boolNot (IsPolyTimeFn.fst.isEmpty)
  have hStep : IsPolyTimeFn appendStepFn :=
    (IsPolyTimeFn.fst.tail).pair (IsPolyTimeFn.consBool (IsPolyTimeFn.fst.headD false) IsPolyTimeFn.snd)
  have hLoop : IsPolyTimeFn (boundedLoopFn appendStepCond appendStepFn Polynomial.X) := by
    refine IsPolyTimeFn.boundedLoop hCond hStep Polynomial.X (2 * Polynomial.X + 1) ?_ ?_
    · intro x
      cases hp : decodePair x with
      | none =>
        have hc : appendStepCond x = false := by simp [appendStepCond, pairFst, hp]
        rw [boundedLoopAux_of_false hc]
        exact hc
      | some p =>
        rcases p with ⟨a, b⟩
        have hx : x = encodePair a b := decodePair_eq_some hp
        have ha : a.length ≤ x.length := by
          have : pairFst x = a := by simp [pairFst, hp]
          rw [← this]; exact pairFst_length_le x
        rw [hx] at ha ⊢
        simp only [Polynomial.eval_X]
        rw [boundedLoopAux_append a (encodePair a b).length b ha]
        simp [appendStepCond]
    · intro x k _
      cases hp : decodePair x with
      | none =>
        have hc : appendStepCond x = false := by simp [appendStepCond, pairFst, hp]
        rw [boundedLoopAux_of_false hc]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X, Polynomial.eval_one]
        omega
      | some p =>
        rcases p with ⟨a, b⟩
        have hx : x = encodePair a b := decodePair_eq_some hp
        rw [hx]
        have hb := boundedLoopAux_append_len k a b
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X, Polynomial.eval_one,
          encodePair_length]
        omega
  have hComp : IsPolyTimeFn (fun z => pairSnd (boundedLoopFn appendStepCond appendStepFn Polynomial.X
      (encodePair (pairFst z).reverse (pairSnd z)))) :=
    (hInit.comp hLoop).comp IsPolyTimeFn.snd
  convert hComp using 2
  rename_i z
  dsimp [boundedLoopFn]
  have hlen : (pairFst z).reverse.length ≤ (encodePair (pairFst z).reverse (pairSnd z)).length := by
    simp only [encodePair_length, List.length_reverse]; omega
  simp only [Polynomial.eval_X]
  rw [boundedLoopAux_append (pairFst z).reverse _ (pairSnd z) hlen]
  simp [pairSnd_encodePair]

theorem IsPolyTimeFn.append {f g : List Bool → List Bool} (hf : IsPolyTimeFn f) (hg : IsPolyTimeFn g) :
    IsPolyTimeFn (fun x => f x ++ g x) := by
  simpa [Function.comp_def, pairFst_encodePair, pairSnd_encodePair] using
    (hf.pair hg).comp isPolyTimeFn_append

private def eqStepCond (s : List Bool) : Bool :=
  !(pairFst s).isEmpty && !(pairSnd s).isEmpty &&
    (((pairFst s).headD false && (pairSnd s).headD false) ||
      (!(pairFst s).headD false && !(pairSnd s).headD false))

private def eqStepFn (s : List Bool) : List Bool :=
  encodePair (pairFst s).tail (pairSnd s).tail

private theorem eqStepCond_cons (c d : Bool) (cs ds : List Bool) :
    eqStepCond (encodePair (c :: cs) (d :: ds)) = (c == d) := by
  simp only [eqStepCond, pairFst_encodePair, pairSnd_encodePair, List.isEmpty_cons,
    Bool.not_false, Bool.true_and, List.headD_cons]
  cases c <;> cases d <;> rfl

private theorem boundedLoopAux_eq :
    ∀ (a : List Bool) (k : ℕ) (b : List Bool), k ≥ a.length →
      let res := boundedLoopAux eqStepCond eqStepFn k (encodePair a b)
      eqStepCond res = false ∧ ((pairFst res).isEmpty && (pairSnd res).isEmpty) = (a == b)
  | [], k, b, _ => by
    have hc : eqStepCond (encodePair [] b) = false := by simp [eqStepCond]
    simp [boundedLoopAux_of_false hc, hc]
  | c :: cs, k, [], _ => by
    have hc : eqStepCond (encodePair (c :: cs) []) = false := by simp [eqStepCond]
    simp [boundedLoopAux_of_false hc, hc]
  | c :: cs, k, d :: ds, hk => by
    rcases Nat.exists_eq_succ_of_ne_zero (by simp at hk; omega : k ≠ 0) with ⟨k', rfl⟩
    by_cases hcd : (c == d) = true
    · have hc : eqStepCond (encodePair (c :: cs) (d :: ds)) = true := by
        rw [eqStepCond_cons, hcd]
      have hstep : eqStepFn (encodePair (c :: cs) (d :: ds)) = encodePair cs ds := by
        simp [eqStepFn]
      have hbeq : c = d := beq_iff_eq.mp hcd
      subst hbeq
      have ih := boundedLoopAux_eq cs k' ds (by simp at hk; omega)
      simpa [boundedLoopAux, hc, hstep] using ih
    · have hcdf : (c == d) = false := Bool.eq_false_iff.mpr hcd
      have hc : eqStepCond (encodePair (c :: cs) (d :: ds)) = false := by
        rw [eqStepCond_cons, hcdf]
      simp [boundedLoopAux_of_false hc, hc, hcdf]

private theorem boundedLoopAux_eq_len :
    ∀ (k : ℕ) (a b : List Bool),
      (boundedLoopAux eqStepCond eqStepFn k (encodePair a b)).length ≤ (encodePair a b).length
  | 0, a, b => by simp [boundedLoopAux]
  | k + 1, [], b => by
    have hc : eqStepCond (encodePair [] b) = false := by simp [eqStepCond]
    simp [boundedLoopAux, hc]
  | k + 1, c :: cs, [] => by
    have hc : eqStepCond (encodePair (c :: cs) []) = false := by simp [eqStepCond]
    simp [boundedLoopAux, hc]
  | k + 1, c :: cs, d :: ds => by
    by_cases hcd : (c == d) = true
    · have hc : eqStepCond (encodePair (c :: cs) (d :: ds)) = true := by
        rw [eqStepCond_cons, hcd]
      have hstep : eqStepFn (encodePair (c :: cs) (d :: ds)) = encodePair cs ds := by
        simp [eqStepFn]
      simp only [boundedLoopAux, hc, ↓reduceIte, hstep]
      have ih := boundedLoopAux_eq_len k cs ds
      simp only [encodePair_length, List.length_cons] at ih ⊢
      omega
    · have hcdf : (c == d) = false := Bool.eq_false_iff.mpr hcd
      have hc : eqStepCond (encodePair (c :: cs) (d :: ds)) = false := by
        rw [eqStepCond_cons, hcdf]
      simp [boundedLoopAux, hc]

theorem isPolyTimeFn_eq :
    IsPolyTimeFn (fun z : List Bool => [pairFst z == pairSnd z]) := by
  have hCond : IsPolyTimeFn (fun s => [eqStepCond s]) :=
    IsPolyTimeFn.boolAnd
      (IsPolyTimeFn.boolAnd (IsPolyTimeFn.boolNot IsPolyTimeFn.fst.isEmpty)
        (IsPolyTimeFn.boolNot IsPolyTimeFn.snd.isEmpty))
      (IsPolyTimeFn.boolOr
        (IsPolyTimeFn.boolAnd (IsPolyTimeFn.fst.headD false) (IsPolyTimeFn.snd.headD false))
        (IsPolyTimeFn.boolAnd (IsPolyTimeFn.boolNot (IsPolyTimeFn.fst.headD false))
          (IsPolyTimeFn.boolNot (IsPolyTimeFn.snd.headD false))))
  have hStep : IsPolyTimeFn eqStepFn :=
    (IsPolyTimeFn.fst.tail).pair (IsPolyTimeFn.snd.tail)
  have hLoop : IsPolyTimeFn (boundedLoopFn eqStepCond eqStepFn Polynomial.X) := by
    refine IsPolyTimeFn.boundedLoop hCond hStep Polynomial.X Polynomial.X ?_ ?_
    · intro x
      cases hp : decodePair x with
      | none =>
        have hc : eqStepCond x = false := by simp [eqStepCond, pairFst, hp]
        rw [boundedLoopAux_of_false hc]
        exact hc
      | some p =>
        rcases p with ⟨a, b⟩
        have hx : x = encodePair a b := decodePair_eq_some hp
        have ha : a.length ≤ x.length := by
          have : pairFst x = a := by simp [pairFst, hp]
          rw [← this]; exact pairFst_length_le x
        rw [hx] at ha ⊢
        simpa [Polynomial.eval_X] using (boundedLoopAux_eq a (encodePair a b).length b ha).1
    · intro x k _
      cases hp : decodePair x with
      | none =>
        have hc : eqStepCond x = false := by simp [eqStepCond, pairFst, hp]
        rw [boundedLoopAux_of_false hc]
        simp
      | some p =>
        rcases p with ⟨a, b⟩
        have hx : x = encodePair a b := decodePair_eq_some hp
        rw [hx]
        have hb := boundedLoopAux_eq_len k a b
        simpa [← hx] using hb
  have hInit : IsPolyTimeFn (fun z => encodePair (pairFst z) (pairSnd z)) :=
    IsPolyTimeFn.fst.pair IsPolyTimeFn.snd
  have hOut : IsPolyTimeFn (fun s => [(pairFst s).isEmpty && (pairSnd s).isEmpty]) :=
    IsPolyTimeFn.boolAnd IsPolyTimeFn.fst.isEmpty IsPolyTimeFn.snd.isEmpty
  have hComp := (hInit.comp hLoop).comp hOut
  convert hComp using 2
  rename_i z
  dsimp [boundedLoopFn]
  have hlen : (pairFst z).length ≤ (encodePair (pairFst z) (pairSnd z)).length := by
    simp only [encodePair_length]; omega
  simpa [Polynomial.eval_X] using (boundedLoopAux_eq (pairFst z) _ (pairSnd z) hlen).2.symm

theorem IsPolyTimeFn.eq {f g : List Bool → List Bool} (hf : IsPolyTimeFn f) (hg : IsPolyTimeFn g) :
    IsPolyTimeFn (fun x => [f x == g x]) := by
  simpa [Function.comp_def, pairFst_encodePair, pairSnd_encodePair] using
    (hf.pair hg).comp isPolyTimeFn_eq

private def lenLeStepCond (s : List Bool) : Bool :=
  !(pairFst s).isEmpty && !(pairSnd s).isEmpty

private def lenLeStepFn (s : List Bool) : List Bool :=
  encodePair (pairFst s).tail (pairSnd s).tail

private theorem boundedLoopAux_lenLe :
    ∀ (a : List Bool) (k : ℕ) (b : List Bool), k ≥ a.length →
      let res := boundedLoopAux lenLeStepCond lenLeStepFn k (encodePair a b)
      lenLeStepCond res = false ∧ (pairFst res).isEmpty = decide (a.length ≤ b.length)
  | [], k, b, _ => by
    have hc : lenLeStepCond (encodePair [] b) = false := by simp [lenLeStepCond]
    simp [boundedLoopAux_of_false hc, hc]
  | c :: cs, k, [], _ => by
    have hc : lenLeStepCond (encodePair (c :: cs) []) = false := by simp [lenLeStepCond]
    simp [boundedLoopAux_of_false hc, hc]
  | c :: cs, k, d :: ds, hk => by
    rcases Nat.exists_eq_succ_of_ne_zero (by simp at hk; omega : k ≠ 0) with ⟨k', rfl⟩
    have hc : lenLeStepCond (encodePair (c :: cs) (d :: ds)) = true := by simp [lenLeStepCond]
    have hstep : lenLeStepFn (encodePair (c :: cs) (d :: ds)) = encodePair cs ds := by
      simp [lenLeStepFn]
    have ih := boundedLoopAux_lenLe cs k' ds (by simp at hk; omega)
    simpa [boundedLoopAux, hc, hstep] using ih

private theorem boundedLoopAux_lenLe_len :
    ∀ (k : ℕ) (a b : List Bool),
      (boundedLoopAux lenLeStepCond lenLeStepFn k (encodePair a b)).length ≤ (encodePair a b).length
  | 0, a, b => by simp [boundedLoopAux]
  | k + 1, [], b => by
    have hc : lenLeStepCond (encodePair [] b) = false := by simp [lenLeStepCond]
    simp [boundedLoopAux, hc]
  | k + 1, c :: cs, [] => by
    have hc : lenLeStepCond (encodePair (c :: cs) []) = false := by simp [lenLeStepCond]
    simp [boundedLoopAux, hc]
  | k + 1, c :: cs, d :: ds => by
    have hc : lenLeStepCond (encodePair (c :: cs) (d :: ds)) = true := by simp [lenLeStepCond]
    have hstep : lenLeStepFn (encodePair (c :: cs) (d :: ds)) = encodePair cs ds := by
      simp [lenLeStepFn]
    simp only [boundedLoopAux, hc, ↓reduceIte, hstep]
    have ih := boundedLoopAux_lenLe_len k cs ds
    simp only [encodePair_length, List.length_cons] at ih ⊢
    omega

theorem isPolyTimeFn_lenLe :
    IsPolyTimeFn (fun z : List Bool => [decide ((pairFst z).length ≤ (pairSnd z).length)]) := by
  have hCond : IsPolyTimeFn (fun s => [lenLeStepCond s]) :=
    IsPolyTimeFn.boolAnd (IsPolyTimeFn.boolNot IsPolyTimeFn.fst.isEmpty)
      (IsPolyTimeFn.boolNot IsPolyTimeFn.snd.isEmpty)
  have hStep : IsPolyTimeFn lenLeStepFn :=
    (IsPolyTimeFn.fst.tail).pair (IsPolyTimeFn.snd.tail)
  have hLoop : IsPolyTimeFn (boundedLoopFn lenLeStepCond lenLeStepFn Polynomial.X) := by
    refine IsPolyTimeFn.boundedLoop hCond hStep Polynomial.X Polynomial.X ?_ ?_
    · intro x
      cases hp : decodePair x with
      | none =>
        have hc : lenLeStepCond x = false := by simp [lenLeStepCond, pairFst, hp]
        rw [boundedLoopAux_of_false hc]
        exact hc
      | some p =>
        rcases p with ⟨a, b⟩
        have hx : x = encodePair a b := decodePair_eq_some hp
        have ha : a.length ≤ x.length := by
          have : pairFst x = a := by simp [pairFst, hp]
          rw [← this]; exact pairFst_length_le x
        rw [hx] at ha ⊢
        simpa [Polynomial.eval_X] using (boundedLoopAux_lenLe a (encodePair a b).length b ha).1
    · intro x k _
      cases hp : decodePair x with
      | none =>
        have hc : lenLeStepCond x = false := by simp [lenLeStepCond, pairFst, hp]
        rw [boundedLoopAux_of_false hc]
        simp
      | some p =>
        rcases p with ⟨a, b⟩
        have hx : x = encodePair a b := decodePair_eq_some hp
        rw [hx]
        have hb := boundedLoopAux_lenLe_len k a b
        simpa [← hx] using hb
  have hInit : IsPolyTimeFn (fun z => encodePair (pairFst z) (pairSnd z)) :=
    IsPolyTimeFn.fst.pair IsPolyTimeFn.snd
  have hComp := (hInit.comp hLoop).comp IsPolyTimeFn.fst.isEmpty
  convert hComp using 2
  rename_i z
  dsimp [boundedLoopFn]
  have hlen : (pairFst z).length ≤ (encodePair (pairFst z) (pairSnd z)).length := by
    simp only [encodePair_length]; omega
  simpa [Polynomial.eval_X] using (boundedLoopAux_lenLe (pairFst z) _ (pairSnd z) hlen).2.symm

theorem IsPolyTimeFn.lenLe {f g : List Bool → List Bool} (hf : IsPolyTimeFn f) (hg : IsPolyTimeFn g) :
    IsPolyTimeFn (fun x => [decide ((f x).length ≤ (g x).length)]) := by
  simpa [Function.comp_def, pairFst_encodePair, pairSnd_encodePair] using
    (hf.pair hg).comp isPolyTimeFn_lenLe

end ListPrimitives

section UnaryAndNatPrimitives

theorem isPolyTimeFn_unaryX : IsPolyTimeFn (fun x : List Bool => List.replicate x.length true) := by
  let prog : Prog (Fin 3) (fun _ => Bool) (Option Bool) :=
    moveOrderMapProg boolAcc 0 2 1 (fun _ => true) _root_.id _root_.id _root_.id
  refine ⟨polyTimeTMOfBoolProg 3 0 1 (none : Option Bool) prog
    (fun x => List.replicate x.length true) (4 * Polynomial.X + 4) (fun x => ?_)⟩
  refine Spec.weaken (moveOrderMapProg_spec (K := Fin 3) (Γ := fun _ => Bool) boolAcc 0 2 1
      (by decide) (by decide) (by decide) (fun _ => true) _root_.id _root_.id _root_.id (fun _ => rfl))
    (fun _ ⟨_, _, hother⟩ => hother 2 (by decide))
    (fun s s' ⟨hvar, h0, hother⟩ ⟨h0', h2', h1', _, hvar'⟩ => by
      refine ⟨?_, ?_, fun k hk => ?_⟩
      · dsimp [boolAcc, unitRegAcc] at hvar'; exact hvar'
      · rw [h1', h0, hother 1 (by decide), List.append_nil]
        simp [List.map_const']
      · fin_cases k
        · exact h0'
        · exact False.elim (hk rfl)
        · exact h2')
    (fun s ⟨_, h0, _⟩ => by
      rw [h0]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
      omega)

private def unaryMulCond (s : List Bool) : Bool := !(pairFst (pairSnd s)).isEmpty
private def unaryMulStep (s : List Bool) : List Bool :=
  encodePair (pairSnd (pairSnd s) ++ pairFst s)
    (encodePair (pairFst (pairSnd s)).tail (pairSnd (pairSnd s)))

private theorem boundedLoopAux_unaryMul :
    ∀ (a : List Bool) (k : ℕ) (out b : List Bool), k ≥ a.length →
      boundedLoopAux unaryMulCond unaryMulStep k (encodePair out (encodePair a b)) =
        encodePair ((List.replicate a.length b).flatten ++ out) (encodePair [] b)
  | [], k, out, b, _ => by
    have hc : unaryMulCond (encodePair out (encodePair [] b)) = false := by simp [unaryMulCond]
    simp [boundedLoopAux_of_false hc]
  | c :: cs, k, out, b, hk => by
    rcases Nat.exists_eq_succ_of_ne_zero (by simp at hk; omega : k ≠ 0) with ⟨k', rfl⟩
    have hc : unaryMulCond (encodePair out (encodePair (c :: cs) b)) = true := by simp [unaryMulCond]
    have hstep : unaryMulStep (encodePair out (encodePair (c :: cs) b)) =
        encodePair (b ++ out) (encodePair cs b) := by
      simp [unaryMulStep]
    simp only [boundedLoopAux, hc, ↓reduceIte, hstep]
    rw [boundedLoopAux_unaryMul cs k' (b ++ out) b (by simp at hk; omega)]
    clear hk
    have hcomm : ∀ (n : ℕ) (u : List Bool),
        (List.replicate n u).flatten ++ u = u ++ (List.replicate n u).flatten := by
      intro n u
      induction n with
      | zero => simp
      | succ n ih =>
        simp only [List.replicate_succ, List.flatten_cons, List.append_assoc]
        rw [ih]
    simp only [List.length_cons, List.replicate_succ, List.flatten_cons, ← List.append_assoc]
    rw [hcomm cs.length b]

private theorem boundedLoopAux_unaryMul_len :
    ∀ (k : ℕ) (out a b : List Bool),
      (boundedLoopAux unaryMulCond unaryMulStep k (encodePair out (encodePair a b))).length ≤
        2 * (out.length + a.length * b.length) + 1 + (2 * a.length + 1 + b.length)
  | 0, out, a, b => by
    simp only [boundedLoopAux, encodePair_length]; omega
  | k + 1, out, [], b => by
    have hc : unaryMulCond (encodePair out (encodePair [] b)) = false := by simp [unaryMulCond]
    simp only [boundedLoopAux, hc, ↓reduceIte, Bool.false_eq_true, encodePair_length, List.length_nil]
    omega
  | k + 1, out, c :: cs, b => by
    have hc : unaryMulCond (encodePair out (encodePair (c :: cs) b)) = true := by simp [unaryMulCond]
    have hstep : unaryMulStep (encodePair out (encodePair (c :: cs) b)) =
        encodePair (b ++ out) (encodePair cs b) := by
      simp [unaryMulStep]
    simp only [boundedLoopAux, hc, ↓reduceIte, hstep]
    have ih := boundedLoopAux_unaryMul_len k (b ++ out) cs b
    simp only [List.length_append, List.length_cons] at ih ⊢
    have hmul : (cs.length + 1) * b.length = b.length + cs.length * b.length := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    omega

private theorem flatten_replicate_replicate (a b : ℕ) :
    (List.replicate a (List.replicate b true)).flatten = List.replicate (a * b) true := by
  induction a with
  | zero => simp
  | succ a ih =>
    simp only [List.replicate_succ, List.flatten_cons, ih, Nat.succ_mul]
    rw [← List.replicate_add, Nat.add_comm b (a * b)]

theorem isPolyTimeFn_unaryMul {p q : Polynomial ℕ}
    (hp : IsPolyTimeFn (fun x => List.replicate (p.eval x.length) true))
    (hq : IsPolyTimeFn (fun x => List.replicate (q.eval x.length) true)) :
    IsPolyTimeFn (fun x => List.replicate ((p * q).eval x.length) true) := by
  have hCond : IsPolyTimeFn (fun s => [unaryMulCond s]) :=
    IsPolyTimeFn.boolNot (IsPolyTimeFn.snd.comp IsPolyTimeFn.fst.isEmpty)
  have hStep : IsPolyTimeFn unaryMulStep :=
    ((IsPolyTimeFn.snd.comp IsPolyTimeFn.snd).append IsPolyTimeFn.fst).pair
      ((IsPolyTimeFn.snd.comp IsPolyTimeFn.fst.tail).pair (IsPolyTimeFn.snd.comp IsPolyTimeFn.snd))
  have hLoop : IsPolyTimeFn (boundedLoopFn unaryMulCond unaryMulStep Polynomial.X) := by
    refine IsPolyTimeFn.boundedLoop hCond hStep Polynomial.X
        (2 * Polynomial.X * Polynomial.X + 5 * Polynomial.X + 2) ?_ ?_
    · intro x
      cases hp₁ : decodePair x with
      | none =>
        have hsnd : pairSnd x = [] := by simp [pairSnd, hp₁]
        have hc : unaryMulCond x = false := by
          simp [unaryMulCond, hsnd, pairFst, decodePair, decodePairAux]
        rw [boundedLoopAux_of_false hc]
        exact hc
      | some p₁ =>
        rcases p₁ with ⟨out, rest⟩
        cases hp₂ : decodePair rest with
        | none =>
          have hrest : pairSnd x = rest := by simp [pairSnd, hp₁]
          have hc : unaryMulCond x = false := by simp [unaryMulCond, hrest, pairFst, hp₂]
          rw [boundedLoopAux_of_false hc]
          exact hc
        | some p₂ =>
          rcases p₂ with ⟨a, b⟩
          have hrest : rest = encodePair a b := decodePair_eq_some hp₂
          have hx : x = encodePair out (encodePair a b) := by
            rw [← hrest]; exact decodePair_eq_some hp₁
          have ha : a.length ≤ x.length := by
            rw [hx]; simp only [encodePair_length]; omega
          rw [hx] at ha ⊢
          simp only [Polynomial.eval_X]
          rw [boundedLoopAux_unaryMul a (encodePair out (encodePair a b)).length out b ha]
          simp [unaryMulCond]
    · intro x k _
      cases hp₁ : decodePair x with
      | none =>
        have hsnd : pairSnd x = [] := by simp [pairSnd, hp₁]
        have hc : unaryMulCond x = false := by
          simp [unaryMulCond, hsnd, pairFst, decodePair, decodePairAux]
        rw [boundedLoopAux_of_false hc]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
        omega
      | some p₁ =>
        rcases p₁ with ⟨out, rest⟩
        cases hp₂ : decodePair rest with
        | none =>
          have hrest : pairSnd x = rest := by simp [pairSnd, hp₁]
          have hc : unaryMulCond x = false := by simp [unaryMulCond, hrest, pairFst, hp₂]
          rw [boundedLoopAux_of_false hc]
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
          omega
        | some p₂ =>
          rcases p₂ with ⟨a, b⟩
          have hrest : rest = encodePair a b := decodePair_eq_some hp₂
          have hx : x = encodePair out (encodePair a b) := by
            rw [← hrest]; exact decodePair_eq_some hp₁
          have hlen_x : (encodePair out (encodePair a b)).length = 2 * out.length + 1 + (2 * a.length + 1 + b.length) := by
            simp only [encodePair_length]
          have hab : a.length * b.length ≤ (encodePair out (encodePair a b)).length * (encodePair out (encodePair a b)).length :=
            Nat.mul_le_mul (by omega) (by omega)
          have hmul2 : 2 * (encodePair out (encodePair a b)).length * (encodePair out (encodePair a b)).length =
              2 * ((encodePair out (encodePair a b)).length * (encodePair out (encodePair a b)).length) :=
            Nat.mul_assoc 2 _ _
          rw [hx]
          have hb := boundedLoopAux_unaryMul_len k out a b
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
          rw [hmul2]
          omega
  have hInit : IsPolyTimeFn (fun x => encodePair [] (encodePair (List.replicate (p.eval x.length) true)
      (List.replicate (q.eval x.length) true))) :=
    (IsPolyTimeFn.const []).pair (hp.pair hq)
  have hComp := (hInit.comp hLoop).comp IsPolyTimeFn.fst
  convert hComp using 2
  rename_i x
  dsimp [boundedLoopFn]
  have hlen : (List.replicate (p.eval x.length) true).length ≤
      (encodePair [] (encodePair (List.replicate (p.eval x.length) true)
        (List.replicate (q.eval x.length) true))).length := by
    simp only [encodePair_length, List.length_replicate]; omega
  simp only [Polynomial.eval_X]
  rw [boundedLoopAux_unaryMul _ _ [] _ hlen]
  simp only [List.length_replicate, flatten_replicate_replicate, List.append_nil,
    pairFst_encodePair, Polynomial.eval_mul]

theorem isPolyTimeFn_unaryPoly (p : Polynomial ℕ) :
    IsPolyTimeFn (fun x : List Bool => List.replicate (p.eval x.length) true) := by
  induction p using Polynomial.induction_on with
  | C a =>
    simpa [Polynomial.eval_C] using IsPolyTimeFn.const (List.replicate a true)
  | add p q hp hq =>
    have h := hp.append hq
    convert h using 2
    rename_i x
    simp only [Polynomial.eval_add, List.replicate_add]
  | monomial n a ih =>
    have hX : IsPolyTimeFn (fun x => List.replicate (Polynomial.X.eval x.length) true) := by
      simpa [Polynomial.eval_X] using isPolyTimeFn_unaryX
    simpa [pow_succ, ← mul_assoc, Polynomial.eval_mul, Polynomial.eval_X] using
      isPolyTimeFn_unaryMul ih hX

theorem inNP_of_polyManyOneReducible {L₁ L₂ : Set (List Bool)}
    (hred : PolyManyOneReducible L₁ L₂) (hL₂ : InNP L₂) : InNP L₁ := by
  rcases hred with ⟨f, ⟨Mf⟩, hf_iff⟩
  rcases hL₂ with ⟨V₂, p₂, hV₂, hV₂_iff⟩
  let V₁ : List Bool → Bool := fun z =>
    decide ((pairSnd z).length ≤ p₂.eval (f (pairFst z)).length) &&
      V₂ (encodePair (f (pairFst z)) (pairSnd z))
  have hLenCheck : IsPolyTimeFn (fun z => [decide ((pairSnd z).length ≤ p₂.eval (f (pairFst z)).length)]) := by
    have h := IsPolyTimeFn.lenLe IsPolyTimeFn.snd
      ((IsPolyTimeFn.fst.comp ⟨Mf⟩).comp (isPolyTimeFn_unaryPoly p₂))
    convert h using 3
    simp [List.length_replicate]
  have hPair : IsPolyTimeFn (fun z => encodePair (f (pairFst z)) (pairSnd z)) :=
    (IsPolyTimeFn.fst.comp ⟨Mf⟩).pair IsPolyTimeFn.snd
  have hV₁ : IsPolyTimeFn (fun z => [V₁ z]) :=
    IsPolyTimeFn.boolAnd hLenCheck (hPair.comp hV₂)
  refine ⟨V₁, p₂.comp Mf.lenPoly, hV₁, fun x => ?_⟩
  rw [hf_iff x, hV₂_iff (f x)]
  constructor
  · rintro ⟨w, hw_len, hw_ok⟩
    refine ⟨w, le_trans hw_len ?_, ?_⟩
    · rw [Polynomial.eval_comp]; exact poly_eval_mono p₂ (Mf.output_length_bound x)
    · simp [V₁, pairFst_encodePair, pairSnd_encodePair, hw_len, hw_ok]
  · rintro ⟨w, _, hw_ok⟩
    simp only [V₁, pairFst_encodePair, pairSnd_encodePair, Bool.and_eq_true, decide_eq_true_eq] at hw_ok
    exact ⟨w, hw_ok.1, hw_ok.2⟩

/-- Iterate `step` for `bound.eval x.length` steps starting from `init x`. -/
def repeatPolyFn (init step : List Bool → List Bool) (bound : Polynomial ℕ) (x : List Bool) : List Bool :=
  Nat.iterate step (bound.eval x.length) (init x)

private def repeatCond (sizePoly : Polynomial ℕ) (s : List Bool) : Bool :=
  !(pairFst s).isEmpty &&
    decide ((pairFst (pairSnd s)).length ≤ sizePoly.eval (pairSnd (pairSnd s)).length)

private def repeatStep (step : List Bool → List Bool) (s : List Bool) : List Bool :=
  encodePair (pairFst s).tail (encodePair (step (pairFst (pairSnd s))) (pairSnd (pairSnd s)))

private theorem boundedLoopAux_repeat_real (step : List Bool → List Bool) (sizePoly : Polynomial ℕ)
    (n₀ : ℕ) (init_x orig : List Bool)
    (hsize : ∀ k ≤ n₀, (Nat.iterate step k init_x).length ≤ sizePoly.eval orig.length) :
    ∀ (m j : ℕ), j + m = n₀ →
      boundedLoopAux (repeatCond sizePoly) (repeatStep step) m
        (encodePair (List.replicate m true) (encodePair (Nat.iterate step j init_x) orig)) =
        encodePair [] (encodePair (Nat.iterate step n₀ init_x) orig)
  | 0, j, hj => by
    have hj0 : j = n₀ := by omega
    subst hj0
    have hc : repeatCond sizePoly (encodePair [] (encodePair (Nat.iterate step j init_x) orig)) = false := by
      simp [repeatCond]
    simpa [List.replicate_zero] using boundedLoopAux_of_false hc 0
  | m + 1, j, hj => by
    have hj_le : j ≤ n₀ := by omega
    have hlen : (Nat.iterate step j init_x).length ≤ sizePoly.eval orig.length := hsize j hj_le
    have hc : repeatCond sizePoly
        (encodePair (List.replicate (m + 1) true) (encodePair (Nat.iterate step j init_x) orig)) = true := by
      simp [repeatCond, List.replicate_succ, hlen]
    have hstep : repeatStep step
        (encodePair (List.replicate (m + 1) true) (encodePair (Nat.iterate step j init_x) orig)) =
        encodePair (List.replicate m true) (encodePair (Nat.iterate step (j + 1) init_x) orig) := by
      simp [repeatStep, List.replicate_succ, Function.iterate_succ_apply']
    simp only [boundedLoopAux, hc, ↓reduceIte, hstep]
    exact boundedLoopAux_repeat_real step sizePoly n₀ init_x orig hsize m (j + 1) (by omega)

private theorem boundedLoopAux_repeat_term (step : List Bool → List Bool) (sizePoly : Polynomial ℕ) :
    ∀ (k : ℕ) (s : List Bool), k ≥ (pairFst s).length →
      repeatCond sizePoly (boundedLoopAux (repeatCond sizePoly) (repeatStep step) k s) = false
  | k, s, hk => by
    by_cases hc : repeatCond sizePoly s = true
    · have hne : (pairFst s).length ≠ 0 := by
        intro h0
        have hnil : pairFst s = [] := List.length_eq_zero_iff.mp h0
        simp [repeatCond, hnil] at hc
      rcases Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0) with ⟨k', rfl⟩
      simp only [boundedLoopAux, hc, ↓reduceIte]
      apply boundedLoopAux_repeat_term step sizePoly k' (repeatStep step s)
      simp only [repeatStep, pairFst_encodePair, List.length_tail]
      omega
    · have hcf : repeatCond sizePoly s = false := Bool.eq_false_iff.mpr hc
      rw [boundedLoopAux_of_false hcf]
      exact hcf

private theorem boundedLoopAux_repeat_len_aux {step : List Bool → List Bool} (Mstep : PolyTimeTM step)
    (sizePoly : Polynomial ℕ) :
    ∀ (k : ℕ) (s : List Bool),
      (boundedLoopAux (repeatCond sizePoly) (repeatStep step) k s).length ≤
        max s.length (2 * (pairFst s).length + 1 +
          (2 * max (pairFst (pairSnd s)).length ((Mstep.lenPoly.comp sizePoly).eval (pairSnd (pairSnd s)).length) + 1 +
            (pairSnd (pairSnd s)).length))
  | 0, s => by simp [boundedLoopAux]
  | k + 1, s => by
    by_cases hc : repeatCond sizePoly s = true
    · simp only [boundedLoopAux, hc, ↓reduceIte]
      have hc' := hc
      simp only [repeatCond, Bool.and_eq_true, decide_eq_true_eq] at hc'
      let s₁ := repeatStep step s
      have ih := boundedLoopAux_repeat_len_aux Mstep sizePoly k s₁
      have hcnt : (pairFst s₁).length ≤ (pairFst s).length := by
        dsimp [s₁, repeatStep]; simp only [pairFst_encodePair, List.length_tail]; omega
      have horig : (pairSnd (pairSnd s₁)).length = (pairSnd (pairSnd s)).length := by
        dsimp [s₁, repeatStep]; simp only [pairSnd_encodePair]
      have hcnt_pos : (pairFst s).length ≥ 1 := by
        apply List.length_pos_of_ne_nil
        intro h0
        simp [repeatCond, h0] at hc
      have hcnt_eq : (pairFst s₁).length = (pairFst s).length - 1 := by
        dsimp [s₁, repeatStep]; simp only [pairFst_encodePair, List.length_tail]
      have hstep_st : (pairFst (pairSnd s₁)).length ≤
          (Mstep.lenPoly.comp sizePoly).eval (pairSnd (pairSnd s)).length := by
        dsimp [s₁, repeatStep]; simp only [pairSnd_encodePair, pairFst_encodePair]
        rw [Polynomial.eval_comp]
        exact le_trans (Mstep.output_length_bound _) (poly_eval_mono Mstep.lenPoly hc'.2)
      have hmax_le : max (pairFst (pairSnd s₁)).length ((Mstep.lenPoly.comp sizePoly).eval (pairSnd (pairSnd s)).length) ≤
          max (pairFst (pairSnd s)).length ((Mstep.lenPoly.comp sizePoly).eval (pairSnd (pairSnd s)).length) :=
        max_le (le_trans hstep_st (le_max_right _ _)) (le_max_right _ _)
      have hm_le : (Mstep.lenPoly.comp sizePoly).eval (pairSnd (pairSnd s)).length ≤
          max (pairFst (pairSnd s)).length ((Mstep.lenPoly.comp sizePoly).eval (pairSnd (pairSnd s)).length) :=
        le_max_right _ _
      have hs₁_len : s₁.length ≤ 2 * (pairFst s).length + 1 +
          (2 * max (pairFst (pairSnd s)).length ((Mstep.lenPoly.comp sizePoly).eval (pairSnd (pairSnd s)).length) + 1 +
            (pairSnd (pairSnd s)).length) := by
        dsimp [s₁, repeatStep]
        rw [encodePair_length, encodePair_length]
        have hst' := hstep_st
        dsimp [s₁, repeatStep] at hst'
        simp only [pairSnd_encodePair, pairFst_encodePair] at hst'
        simp only [List.length_tail]
        omega
      rw [horig] at ih
      have ih_rhs : 2 * (pairFst s₁).length + 1 +
          (2 * max (pairFst (pairSnd s₁)).length ((Mstep.lenPoly.comp sizePoly).eval (pairSnd (pairSnd s)).length) + 1 +
            (pairSnd (pairSnd s)).length) ≤
          2 * (pairFst s).length + 1 +
          (2 * max (pairFst (pairSnd s)).length ((Mstep.lenPoly.comp sizePoly).eval (pairSnd (pairSnd s)).length) + 1 +
            (pairSnd (pairSnd s)).length) := by omega
      change (boundedLoopAux (repeatCond sizePoly) (repeatStep step) k s₁).length ≤ _
      omega
    · have hcf : repeatCond sizePoly s = false := Bool.eq_false_iff.mpr hc
      simp [boundedLoopAux_of_false hcf]

theorem IsPolyTimeFn.repeatPoly {init step : List Bool → List Bool}
    (hinit : IsPolyTimeFn init) (hstep : IsPolyTimeFn step)
    (bound sizePoly : Polynomial ℕ)
    (hsize : ∀ x : List Bool, ∀ k ≤ bound.eval x.length,
      (Nat.iterate step k (init x)).length ≤ sizePoly.eval x.length) :
    IsPolyTimeFn (repeatPolyFn init step bound) := by
  rcases hstep with ⟨Mstep⟩
  have hCond : IsPolyTimeFn (fun s => [repeatCond sizePoly s]) := by
    have hLen := IsPolyTimeFn.lenLe (IsPolyTimeFn.snd.comp IsPolyTimeFn.fst)
      ((IsPolyTimeFn.snd.comp IsPolyTimeFn.snd).comp (isPolyTimeFn_unaryPoly sizePoly))
    have hLen' : IsPolyTimeFn (fun s => [decide ((pairFst (pairSnd s)).length ≤ sizePoly.eval (pairSnd (pairSnd s)).length)]) := by
      convert hLen using 3
      simp [List.length_replicate]
    exact IsPolyTimeFn.boolAnd (IsPolyTimeFn.boolNot IsPolyTimeFn.fst.isEmpty) hLen'
  have hStepFn : IsPolyTimeFn (repeatStep step) :=
    (IsPolyTimeFn.fst.tail).pair
      (((IsPolyTimeFn.snd.comp IsPolyTimeFn.fst).comp ⟨Mstep⟩).pair
        (IsPolyTimeFn.snd.comp IsPolyTimeFn.snd))
  let loopSizePoly : Polynomial ℕ :=
    2 * Polynomial.X + 1 + (2 * (Polynomial.X + Mstep.lenPoly.comp sizePoly) + 1 + Polynomial.X)
  have hLoop : IsPolyTimeFn (boundedLoopFn (repeatCond sizePoly) (repeatStep step) Polynomial.X) := by
    refine IsPolyTimeFn.boundedLoop hCond hStepFn Polynomial.X loopSizePoly ?_ ?_
    · intro s
      simpa [Polynomial.eval_X] using boundedLoopAux_repeat_term step sizePoly s.length s (pairFst_length_le s)
    · intro s k _
      have hb := boundedLoopAux_repeat_len_aux Mstep sizePoly k s
      have h1 : (pairFst s).length ≤ s.length := pairFst_length_le s
      have h2 : (pairFst (pairSnd s)).length ≤ s.length :=
        le_trans (pairFst_length_le _) (pairSnd_length_le s)
      have h3 : (pairSnd (pairSnd s)).length ≤ s.length :=
        le_trans (pairSnd_length_le _) (pairSnd_length_le s)
      have h4 : (Mstep.lenPoly.comp sizePoly).eval (pairSnd (pairSnd s)).length ≤
          (Mstep.lenPoly.comp sizePoly).eval s.length :=
        poly_eval_mono (Mstep.lenPoly.comp sizePoly) h3
      dsimp only [loopSizePoly]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X, Polynomial.eval_one]
      omega
  have hInitPair : IsPolyTimeFn (fun x => encodePair (List.replicate (bound.eval x.length) true) (encodePair (init x) x)) :=
    (isPolyTimeFn_unaryPoly bound).pair (hinit.pair IsPolyTimeFn.id)
  have hOut : IsPolyTimeFn (fun s => pairFst (pairSnd s)) :=
    IsPolyTimeFn.snd.comp IsPolyTimeFn.fst
  have hComp := (hInitPair.comp hLoop).comp hOut
  change IsPolyTimeFn (fun x => Nat.iterate step (bound.eval x.length) (init x))
  convert hComp using 2
  rename_i x
  dsimp [boundedLoopFn]
  have hlen : bound.eval x.length ≤
      (encodePair (List.replicate (bound.eval x.length) true) (encodePair (init x) x)).length := by
    simp only [encodePair_length, List.length_replicate]; omega
  have hsplit : ∀ a b : ℕ, a ≤ b → b = a + (b - a) := fun a b h => (Nat.add_sub_of_le h).symm
  simp only [Polynomial.eval_X]
  rw [hsplit (bound.eval x.length) _ hlen, boundedLoopAux_add]
  have hreal := boundedLoopAux_repeat_real step sizePoly (bound.eval x.length) (init x) x (hsize x) (bound.eval x.length) 0 (Nat.zero_add _)
  simp only [Function.iterate_zero, id_eq] at hreal
  rw [hreal]
  have hc : repeatCond sizePoly (encodePair [] (encodePair (Nat.iterate step (bound.eval x.length) (init x)) x)) = false := by
    simp [repeatCond]
  rw [boundedLoopAux_of_false hc]
  simp [pairFst_encodePair, pairSnd_encodePair]

noncomputable def PolyTimeTM.repeatPoly {init step : List Bool → List Bool}
    (Minit : PolyTimeTM init) (Mstep : PolyTimeTM step)
    (bound sizePoly : Polynomial ℕ)
    (hsize : ∀ x : List Bool, ∀ k ≤ bound.eval x.length,
      (Nat.iterate step k (init x)).length ≤ sizePoly.eval x.length) :
    PolyTimeTM (repeatPolyFn init step bound) :=
  Classical.choice (IsPolyTimeFn.repeatPoly ⟨Minit⟩ ⟨Mstep⟩ bound sizePoly hsize)

/-- Value of an LSB-first binary list of Booleans. -/
def bitsToNat : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * bitsToNat bs

/-- Canonical LSB-first binary encoding of a natural number (with no trailing `false`s). -/
def natToBits : ℕ → List Bool
  | 0 => []
  | n + 1 => decide ((n + 1) % 2 = 1) :: natToBits ((n + 1) / 2)

@[simp]
theorem bitsToNat_natToBits : ∀ n : ℕ, bitsToNat (natToBits n) = n
  | 0 => by simp [natToBits, bitsToNat]
  | n + 1 => by
    rw [natToBits, bitsToNat, bitsToNat_natToBits ((n + 1) / 2)]
    have hmod : (n + 1) % 2 = 0 ∨ (n + 1) % 2 = 1 := Nat.mod_two_eq_zero_or_one (n + 1)
    rcases hmod with h | h <;> simp [h] <;> omega

theorem bitsToNat_lt_two_pow : ∀ u : List Bool, bitsToNat u < 2 ^ u.length
  | [] => by simp [bitsToNat]
  | b :: bs => by
    have ih := bitsToNat_lt_two_pow bs
    cases b <;> simp [bitsToNat, pow_succ'] <;> omega

theorem natToBits_length_le : ∀ (m n : ℕ), n < 2 ^ m → (natToBits n).length ≤ m
  | 0, 0, _ => by simp [natToBits]
  | 0, n + 1, h => by simp at h
  | m + 1, 0, _ => by simp [natToBits]
  | m + 1, n + 1, h => by
    simp only [natToBits, List.length_cons]
    have hd : (n + 1) / 2 < 2 ^ m := by
      rw [pow_succ'] at h
      omega
    have ih := natToBits_length_le m ((n + 1) / 2) hd
    omega

private def stripLeadingFalse : List Bool → List Bool
  | false :: xs => stripLeadingFalse xs
  | xs => xs

private theorem bitsToNat_append_false : ∀ ys : List Bool, bitsToNat (ys ++ [false]) = bitsToNat ys
  | [] => by simp [bitsToNat]
  | b :: bs => by simp [bitsToNat, bitsToNat_append_false bs]

private theorem bitsToNat_append_true : ∀ ys : List Bool, 0 < bitsToNat (ys ++ [true])
  | [] => by simp [bitsToNat]
  | b :: bs => by
    have ih := bitsToNat_append_true bs
    simp [bitsToNat]; omega

private theorem natToBits_bitsToNat_append_true :
    ∀ ys : List Bool, natToBits (bitsToNat (ys ++ [true])) = ys ++ [true]
  | [] => by simp [bitsToNat, natToBits]
  | b :: bs => by
    have ih := natToBits_bitsToNat_append_true bs
    have hpos := bitsToNat_append_true bs
    simp only [List.cons_append, bitsToNat]
    set m := bitsToNat (bs ++ [true])
    cases b
    · have hne : 2 * m ≠ 0 := by omega
      rcases Nat.exists_eq_succ_of_ne_zero hne with ⟨k, hk⟩
      rw [if_neg Bool.false_ne_true, Nat.zero_add, hk, natToBits]
      have h1 : (k + 1) % 2 = 0 := by omega
      have h2 : (k + 1) / 2 = m := by omega
      simp [h1, h2, ih]
    · have hne : 1 + 2 * m ≠ 0 := by omega
      rcases Nat.exists_eq_succ_of_ne_zero hne with ⟨k, hk⟩
      rw [if_pos rfl, hk, natToBits]
      have h1 : (k + 1) % 2 = 1 := by omega
      have h2 : (k + 1) / 2 = m := by omega
      simp [h1, h2, ih]

private theorem stripLeadingFalse_reverse (xs : List Bool) :
    (stripLeadingFalse xs.reverse).reverse = natToBits (bitsToNat xs) := by
  induction xs using List.reverseRecOn with
  | nil => simp [stripLeadingFalse, bitsToNat, natToBits]
  | append_singleton ys b ih =>
    cases b
    · simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.singleton_append, stripLeadingFalse, ih, bitsToNat_append_false]
    · simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.singleton_append, stripLeadingFalse, List.reverse_cons, List.reverse_reverse]
      exact (natToBits_bitsToNat_append_true ys).symm

private def natLeStepCond (s : List Bool) : Bool :=
  !(pairFst s.tail).isEmpty || !(pairSnd s.tail).isEmpty

private def natLeStepFn (s : List Bool) : List Bool :=
  let res := s.headD true
  let a := pairFst s.tail
  let b := pairSnd s.tail
  let a0 := a.headD false
  let b0 := b.headD false
  let res' := (!a0 && b0) || (((a0 && b0) || (!a0 && !b0)) && res)
  res' :: encodePair a.tail b.tail

private theorem boundedLoopAux_natLe :
    ∀ (k : ℕ) (a b : List Bool) (res : Bool), k ≥ max a.length b.length →
      let out := boundedLoopAux natLeStepCond natLeStepFn k (res :: encodePair a b)
      natLeStepCond out = false ∧
        out.headD false = decide (bitsToNat a < bitsToNat b ∨ (bitsToNat a = bitsToNat b ∧ res = true))
  | k, [], [], res, _ => by
    have hc : natLeStepCond (res :: encodePair [] []) = false := by simp [natLeStepCond]
    simp [boundedLoopAux_of_false hc, hc, bitsToNat]
  | 0, _ :: _, _, _, hk => by simp at hk
  | 0, _, _ :: _, _, hk => by simp at hk
  | k' + 1, a0 :: as, b, res, hk => by
    have hc : natLeStepCond (res :: encodePair (a0 :: as) b) = true := by simp [natLeStepCond]
    let res' := (!a0 && b.headD false) || (((a0 && b.headD false) || (!a0 && !b.headD false)) && res)
    have hstep : natLeStepFn (res :: encodePair (a0 :: as) b) = res' :: encodePair as b.tail := by
      simp [natLeStepFn, res']
    have hk' : k' ≥ max as.length b.tail.length := by
      cases b <;> simp at hk ⊢ <;> omega
    have ih := boundedLoopAux_natLe k' as b.tail res' hk'
    simp only [boundedLoopAux, hc, ↓reduceIte, hstep]
    refine ⟨ih.1, ?_⟩
    rw [ih.2]
    congr 1; apply propext
    rcases b with _ | ⟨b0, bs⟩
    · simp only [bitsToNat, List.tail_nil]
      cases a0 <;> cases res <;> simp [res']
    · simp only [bitsToNat, List.tail_cons]
      cases a0 <;> cases b0 <;> cases res <;> simp [res'] <;> omega
  | k' + 1, [], b0 :: bs, res, hk => by
    have hc : natLeStepCond (res :: encodePair [] (b0 :: bs)) = true := by simp [natLeStepCond]
    let res' := b0 || (!b0 && res)
    have hstep : natLeStepFn (res :: encodePair [] (b0 :: bs)) = res' :: encodePair [] bs := by
      simp [natLeStepFn, res']
    have hk' : k' ≥ max ([] : List Bool).length bs.length := by
      simp at hk ⊢; omega
    have ih := boundedLoopAux_natLe k' [] bs res' hk'
    simp only [boundedLoopAux, hc, ↓reduceIte, hstep]
    refine ⟨ih.1, ?_⟩
    rw [ih.2]
    congr 1; apply propext
    simp only [bitsToNat]
    cases b0 <;> cases res <;> simp [res'] <;> omega

private theorem boundedLoopAux_natLe_len :
    ∀ (k : ℕ) (res : Bool) (a b : List Bool),
      (boundedLoopAux natLeStepCond natLeStepFn k (res :: encodePair a b)).length ≤
        (res :: encodePair a b).length
  | 0, res, a, b => by simp [boundedLoopAux]
  | k + 1, res, [], [] => by
    have hc : natLeStepCond (res :: encodePair [] []) = false := by simp [natLeStepCond]
    simp [boundedLoopAux, hc]
  | k + 1, res, a, b => by
    by_cases hc : natLeStepCond (res :: encodePair a b) = true
    · simp only [boundedLoopAux, hc, ↓reduceIte]
      have ih := boundedLoopAux_natLe_len k
        ((!a.headD false && b.headD false) ||
          (((a.headD false && b.headD false) || (!a.headD false && !b.headD false)) && res))
        a.tail b.tail
      simp only [natLeStepFn, List.headD_cons, List.tail_cons, pairFst_encodePair, pairSnd_encodePair] at ih ⊢
      have ha : a.tail.length ≤ a.length := by simp
      have hb : b.tail.length ≤ b.length := by simp
      simp only [List.length_cons, encodePair_length] at ih ⊢
      omega
    · have hcf : natLeStepCond (res :: encodePair a b) = false := Bool.eq_false_iff.mpr hc
      simp [boundedLoopAux_of_false hcf]

theorem isPolyTimeFn_natLe :
    IsPolyTimeFn (fun z : List Bool => [decide (bitsToNat (pairFst z) ≤ bitsToNat (pairSnd z))]) := by
  have hCond : IsPolyTimeFn (fun s => [natLeStepCond s]) :=
    IsPolyTimeFn.boolOr
      (IsPolyTimeFn.boolNot (isPolyTimeFn_tail.comp IsPolyTimeFn.fst).isEmpty)
      (IsPolyTimeFn.boolNot (isPolyTimeFn_tail.comp IsPolyTimeFn.snd).isEmpty)
  have hStep : IsPolyTimeFn natLeStepFn := by
    have hRes := isPolyTimeFn_headD true
    have ha := isPolyTimeFn_tail.comp IsPolyTimeFn.fst
    have hb := isPolyTimeFn_tail.comp IsPolyTimeFn.snd
    have ha0 := ha.headD false
    have hb0 := hb.headD false
    have hNewRes := IsPolyTimeFn.boolOr
      (IsPolyTimeFn.boolAnd (IsPolyTimeFn.boolNot ha0) hb0)
      (IsPolyTimeFn.boolAnd
        (IsPolyTimeFn.boolOr (IsPolyTimeFn.boolAnd ha0 hb0)
          (IsPolyTimeFn.boolAnd (IsPolyTimeFn.boolNot ha0) (IsPolyTimeFn.boolNot hb0)))
        hRes)
    exact IsPolyTimeFn.consBool hNewRes (ha.tail.pair hb.tail)
  have hLoop : IsPolyTimeFn (boundedLoopFn natLeStepCond natLeStepFn Polynomial.X) := by
    refine IsPolyTimeFn.boundedLoop hCond hStep Polynomial.X Polynomial.X ?_ ?_
    · intro s
      cases hs : s with
      | nil =>
        have hc : natLeStepCond [] = false := by simp [natLeStepCond, pairFst, pairSnd, decodePair, decodePairAux]
        rw [boundedLoopAux_of_false hc]; exact hc
      | cons res rest =>
        cases hp : decodePair rest with
        | none =>
          have hc : natLeStepCond (res :: rest) = false := by
            simp [natLeStepCond, pairFst, pairSnd, hp]
          rw [boundedLoopAux_of_false hc]; exact hc
        | some p =>
          rcases p with ⟨a, b⟩
          have hr : rest = encodePair a b := decodePair_eq_some hp
          have hm : max a.length b.length ≤ (res :: rest).length := by
            rw [hr]; simp only [List.length_cons, encodePair_length]; omega
          rw [hr] at hm ⊢
          simp only [Polynomial.eval_X]
          exact (boundedLoopAux_natLe (res :: encodePair a b).length a b res hm).1
    · intro s k _
      cases hs : s with
      | nil =>
        have hc : natLeStepCond [] = false := by simp [natLeStepCond, pairFst, pairSnd, decodePair, decodePairAux]
        rw [boundedLoopAux_of_false hc]; simp
      | cons res rest =>
        cases hp : decodePair rest with
        | none =>
          have hc : natLeStepCond (res :: rest) = false := by
            simp [natLeStepCond, pairFst, pairSnd, hp]
          rw [boundedLoopAux_of_false hc]; simp
        | some p =>
          rcases p with ⟨a, b⟩
          have hr : rest = encodePair a b := decodePair_eq_some hp
          rw [hr]
          simpa [Polynomial.eval_X] using boundedLoopAux_natLe_len k res a b
  have hInit : IsPolyTimeFn (fun z => true :: encodePair (pairFst z) (pairSnd z)) :=
    (IsPolyTimeFn.fst.pair IsPolyTimeFn.snd).cons true
  have hComp := (hInit.comp hLoop).comp (isPolyTimeFn_headD false)
  convert hComp using 2
  rename_i z
  dsimp [boundedLoopFn]
  have hm : max (pairFst z).length (pairSnd z).length ≤ (encodePair (pairFst z) (pairSnd z)).length + 1 := by
    simp only [encodePair_length]; omega
  simp only [Polynomial.eval_X]
  rw [(boundedLoopAux_natLe ((encodePair (pairFst z) (pairSnd z)).length + 1) (pairFst z) (pairSnd z) true hm).2]
  congr 1; apply decide_eq_decide.mpr; simp only [and_true]; exact Nat.le_iff_lt_or_eq

theorem IsPolyTimeFn.natLe {f g : List Bool → List Bool} (hf : IsPolyTimeFn f) (hg : IsPolyTimeFn g) :
    IsPolyTimeFn (fun x => [decide (bitsToNat (f x) ≤ bitsToNat (g x))]) := by
  simpa [Function.comp_def, pairFst_encodePair, pairSnd_encodePair] using
    (hf.pair hg).comp isPolyTimeFn_natLe

theorem isPolyTimeFn_natEq :
    IsPolyTimeFn (fun z : List Bool => [decide (bitsToNat (pairFst z) = bitsToNat (pairSnd z))]) := by
  have h := IsPolyTimeFn.boolAnd
    (IsPolyTimeFn.natLe IsPolyTimeFn.fst IsPolyTimeFn.snd)
    (IsPolyTimeFn.natLe IsPolyTimeFn.snd IsPolyTimeFn.fst)
  convert h using 3
  simp [Nat.le_antisymm_iff]

theorem IsPolyTimeFn.natEq {f g : List Bool → List Bool} (hf : IsPolyTimeFn f) (hg : IsPolyTimeFn g) :
    IsPolyTimeFn (fun x => [decide (bitsToNat (f x) = bitsToNat (g x))]) := by
  simpa [Function.comp_def, pairFst_encodePair, pairSnd_encodePair] using
    (hf.pair hg).comp isPolyTimeFn_natEq

private def addBitsAux : Bool → List Bool → List Bool → List Bool
  | false, [], [] => []
  | true, [], [] => [true]
  | c, a0 :: as, b =>
    let b0 := b.headD false
    let sum := xor a0 (xor b0 c)
    let c' := (a0 && b0) || (c && (a0 || b0))
    sum :: addBitsAux c' as b.tail
  | c, [], b0 :: bs =>
    let sum := xor false (xor b0 c)
    let c' := (false && b0) || (c && (false || b0))
    sum :: addBitsAux c' [] bs
termination_by _ a b => a.length + b.length

private theorem bitsToNat_addBitsAux :
    ∀ (c : Bool) (a b : List Bool),
      bitsToNat (addBitsAux c a b) = (if c then 1 else 0) + bitsToNat a + bitsToNat b
  | false, [], [] => by simp [addBitsAux, bitsToNat]
  | true, [], [] => by simp [addBitsAux, bitsToNat]
  | c, a0 :: as, b => by
    have ih := bitsToNat_addBitsAux
      ((a0 && b.headD false) || (c && (a0 || b.headD false))) as b.tail
    have hb_val : bitsToNat b = (if b.headD false then 1 else 0) + 2 * bitsToNat b.tail := by
      cases b <;> simp [bitsToNat]
    simp only [addBitsAux, bitsToNat, ih, hb_val]
    cases a0 <;> cases b.headD false <;> cases c <;> simp <;> omega
  | c, [], b0 :: bs => by
    have ih := bitsToNat_addBitsAux ((false && b0) || (c && (false || b0))) [] bs
    simp only [addBitsAux, bitsToNat, ih]
    cases b0 <;> cases c <;> simp
    all_goals omega
termination_by _ a b => a.length + b.length

private def natAddCond (s : List Bool) : Bool :=
  s.headD false || !(pairFst (pairSnd s.tail)).isEmpty || !(pairSnd (pairSnd s.tail)).isEmpty

private def natAddStep (s : List Bool) : List Bool :=
  let c := s.headD false
  let outRev := pairFst s.tail
  let a := pairFst (pairSnd s.tail)
  let b := pairSnd (pairSnd s.tail)
  let a0 := a.headD false
  let b0 := b.headD false
  let sum := xor a0 (xor b0 c)
  let c' := (a0 && b0) || (c && (a0 || b0))
  c' :: encodePair (sum :: outRev) (encodePair a.tail b.tail)

private theorem boundedLoopAux_natAdd :
    ∀ (k : ℕ) (c : Bool) (outRev a b : List Bool),
      k ≥ max a.length b.length + (if !c && a.isEmpty && b.isEmpty then 0 else 1) →
      let res := boundedLoopAux natAddCond natAddStep k (c :: encodePair outRev (encodePair a b))
      natAddCond res = false ∧
        res = false :: encodePair ((addBitsAux c a b).reverse ++ outRev) (encodePair [] [])
  | k, false, outRev, [], [], _ => by
    have hc : natAddCond (false :: encodePair outRev (encodePair [] [])) = false := by
      simp [natAddCond]
    simp [boundedLoopAux_of_false hc, hc, addBitsAux]
  | 0, true, outRev, [], [], hk => by simp at hk
  | 0, _, outRev, _ :: _, _, hk => by simp at hk
  | 0, _, outRev, _, _ :: _, hk => by simp at hk
  | k' + 1, true, outRev, [], [], _ => by
    have hc : natAddCond (true :: encodePair outRev (encodePair [] [])) = true := by simp [natAddCond]
    have hstep : natAddStep (true :: encodePair outRev (encodePair [] [])) =
        false :: encodePair (true :: outRev) (encodePair [] []) := by
      simp [natAddStep]
    have hc2 : natAddCond (false :: encodePair (true :: outRev) (encodePair [] [])) = false := by
      simp [natAddCond]
    simp [boundedLoopAux, hc, hstep, boundedLoopAux_of_false hc2, hc2, addBitsAux]
  | k' + 1, c, outRev, a0 :: as, b, hk => by
    have hc : natAddCond (c :: encodePair outRev (encodePair (a0 :: as) b)) = true := by
      simp [natAddCond]
    let b0 := b.headD false
    let sum := xor a0 (xor b0 c)
    let c' := (a0 && b0) || (c && (a0 || b0))
    have hstep : natAddStep (c :: encodePair outRev (encodePair (a0 :: as) b)) =
        c' :: encodePair (sum :: outRev) (encodePair as b.tail) := by
      simp [natAddStep, b0, sum, c']
    have hb_tail : b.tail.length ≤ b.length := by simp
    have hif_le : (if !c' && as.isEmpty && b.tail.isEmpty then 0 else 1) ≤ 1 := by
      cases (!c' && as.isEmpty && b.tail.isEmpty) <;> simp
    have hk' : k' ≥ max as.length b.tail.length + (if !c' && as.isEmpty && b.tail.isEmpty then 0 else 1) := by
      rcases b with _ | ⟨b0', bs⟩ <;>
        simp only [List.length_cons, List.length_nil, List.tail_nil, List.tail_cons,
          List.isEmpty_cons, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hk hif_le ⊢ <;>
        omega
    have ih := boundedLoopAux_natAdd k' c' (sum :: outRev) as b.tail hk'
    simp only [boundedLoopAux, hc, ↓reduceIte, hstep]
    refine ⟨ih.1, ?_⟩
    rw [ih.2]
    simp [addBitsAux, b0, sum, c', List.reverse_cons, List.append_assoc]
  | k' + 1, c, outRev, [], b0 :: bs, hk => by
    have hc : natAddCond (c :: encodePair outRev (encodePair [] (b0 :: bs))) = true := by
      simp [natAddCond]
    let sum := xor false (xor b0 c)
    let c' := (false && b0) || (c && (false || b0))
    have hstep : natAddStep (c :: encodePair outRev (encodePair [] (b0 :: bs))) =
        c' :: encodePair (sum :: outRev) (encodePair [] bs) := by
      simp [natAddStep, sum, c']
    have hk' : k' ≥ max ([] : List Bool).length bs.length +
        (if !c' && ([] : List Bool).isEmpty && bs.isEmpty then 0 else 1) := by
      simp only [List.length_nil, List.length_cons, List.isEmpty_cons, Bool.and_false,
        Bool.false_eq_true, ↓reduceIte] at hk
      simp only [List.length_nil]
      split_ifs <;> omega
    have ih := boundedLoopAux_natAdd k' c' (sum :: outRev) [] bs hk'
    simp only [boundedLoopAux, hc, ↓reduceIte, hstep]
    refine ⟨ih.1, ?_⟩
    rw [ih.2]
    simp [addBitsAux, sum, c', List.reverse_cons, List.append_assoc]

private theorem boundedLoopAux_natAdd_len :
    ∀ (k : ℕ) (c : Bool) (outRev a b : List Bool),
      (boundedLoopAux natAddCond natAddStep k (c :: encodePair outRev (encodePair a b))).length ≤
        1 + (2 * (outRev.length + max a.length b.length + 1) + 1 + (2 * a.length + 1 + b.length))
  | 0, c, outRev, a, b => by
    simp only [boundedLoopAux, List.length_cons, encodePair_length]; omega
  | k + 1, c, outRev, [], [] => by
    cases c
    · have hc : natAddCond (false :: encodePair outRev (encodePair [] [])) = false := by
        simp [natAddCond]
      simp only [boundedLoopAux_of_false hc, List.length_cons, encodePair_length, List.length_nil]
      omega
    · have hc : natAddCond (true :: encodePair outRev (encodePair [] [])) = true := by
        simp [natAddCond]
      have hstep : natAddStep (true :: encodePair outRev (encodePair [] [])) =
          false :: encodePair (true :: outRev) (encodePair [] []) := by
        simp [natAddStep]
      have hc2 : natAddCond (false :: encodePair (true :: outRev) (encodePair [] [])) = false := by
        simp [natAddCond]
      simp only [boundedLoopAux, hc, ↓reduceIte, hstep, boundedLoopAux_of_false hc2,
        List.length_cons, encodePair_length, List.length_nil]
      omega
  | k + 1, c, outRev, a0 :: as, b => by
    have hc : natAddCond (c :: encodePair outRev (encodePair (a0 :: as) b)) = true := by
      simp [natAddCond]
    simp only [boundedLoopAux, hc, ↓reduceIte]
    have ih := boundedLoopAux_natAdd_len k
      ((a0 && b.headD false) || (c && (a0 || b.headD false)))
      (xor a0 (xor (b.headD false) c) :: outRev) as b.tail
    simp only [natAddStep, List.headD_cons, List.tail_cons, pairFst_encodePair, pairSnd_encodePair] at ih ⊢
    cases b <;> simp [List.length_cons] at ih ⊢ <;> omega
  | k + 1, c, outRev, [], b0 :: bs => by
    have hc : natAddCond (c :: encodePair outRev (encodePair [] (b0 :: bs))) = true := by
      simp [natAddCond]
    simp only [boundedLoopAux, hc, ↓reduceIte]
    have ih := boundedLoopAux_natAdd_len k
      ((false && b0) || (c && (false || b0)))
      (xor false (xor b0 c) :: outRev) [] bs
    simp only [natAddStep, List.headD_cons, List.tail_cons, pairFst_encodePair, pairSnd_encodePair] at ih ⊢
    simp [List.length_cons] at ih ⊢
    omega

private def stripCond (s : List Bool) : Bool := !s.isEmpty && !s.headD true
private def stripStep (s : List Bool) : List Bool := s.tail

private theorem boundedLoopAux_strip :
    ∀ (k : ℕ) (s : List Bool), k ≥ s.length →
      boundedLoopAux stripCond stripStep k s = stripLeadingFalse s
  | k, [], _ => by
    have hc : stripCond [] = false := by simp [stripCond]
    simp [boundedLoopAux_of_false hc, stripLeadingFalse]
  | k, true :: rest, _ => by
    have hc : stripCond (true :: rest) = false := by simp [stripCond]
    simp [boundedLoopAux_of_false hc, stripLeadingFalse]
  | k, false :: rest, hk => by
    rcases Nat.exists_eq_succ_of_ne_zero (by simp at hk; omega : k ≠ 0) with ⟨k', rfl⟩
    have hc : stripCond (false :: rest) = true := by simp [stripCond]
    have hstep : stripStep (false :: rest) = rest := rfl
    simp only [boundedLoopAux, hc, ↓reduceIte, hstep, stripLeadingFalse]
    exact boundedLoopAux_strip k' rest (by simp at hk; omega)

private theorem boundedLoopAux_strip_len :
    ∀ (k : ℕ) (s : List Bool), (boundedLoopAux stripCond stripStep k s).length ≤ s.length
  | 0, s => by simp [boundedLoopAux]
  | k + 1, [] => by simp [boundedLoopAux, stripCond]
  | k + 1, true :: rest => by simp [boundedLoopAux, stripCond]
  | k + 1, false :: rest => by
    simp only [boundedLoopAux, stripCond, List.isEmpty_cons, Bool.not_false, List.headD_cons,
      Bool.and_self, ↓reduceIte, stripStep, List.tail_cons]
    have ih := boundedLoopAux_strip_len k rest
    simp only [List.length_cons]; omega

theorem isPolyTimeFn_natAdd :
    IsPolyTimeFn (fun z : List Bool => natToBits (bitsToNat (pairFst z) + bitsToNat (pairSnd z))) := by
  have hcFn : IsPolyTimeFn (fun s => [s.headD false]) := isPolyTimeFn_headD false
  have houtFn : IsPolyTimeFn (fun s => pairFst s.tail) := isPolyTimeFn_tail.comp IsPolyTimeFn.fst
  have haFn : IsPolyTimeFn (fun s => pairFst (pairSnd s.tail)) :=
    (isPolyTimeFn_tail.comp IsPolyTimeFn.snd).comp IsPolyTimeFn.fst
  have hbFn : IsPolyTimeFn (fun s => pairSnd (pairSnd s.tail)) :=
    (isPolyTimeFn_tail.comp IsPolyTimeFn.snd).comp IsPolyTimeFn.snd
  have hCond : IsPolyTimeFn (fun s => [natAddCond s]) :=
    IsPolyTimeFn.boolOr (IsPolyTimeFn.boolOr hcFn (IsPolyTimeFn.boolNot haFn.isEmpty))
      (IsPolyTimeFn.boolNot hbFn.isEmpty)
  have hStep : IsPolyTimeFn natAddStep := by
    have ha0 := haFn.headD false
    have hb0 := hbFn.headD false
    -- xor a0 (xor b0 c): (a0 != b0) != c
    have hXor : ∀ {u v : List Bool → Bool}, IsPolyTimeFn (fun x => [u x]) → IsPolyTimeFn (fun x => [v x]) →
        IsPolyTimeFn (fun x => [xor (u x) (v x)]) := fun {u v} hu hv => by
      have h := IsPolyTimeFn.boolOr
        (IsPolyTimeFn.boolAnd hu (IsPolyTimeFn.boolNot hv))
        (IsPolyTimeFn.boolAnd (IsPolyTimeFn.boolNot hu) hv)
      convert h using 3
      rename_i x
      cases u x <;> cases v x <;> rfl
    have hsum := hXor ha0 (hXor hb0 hcFn)
    have hc' := IsPolyTimeFn.boolOr (IsPolyTimeFn.boolAnd ha0 hb0)
      (IsPolyTimeFn.boolAnd hcFn (IsPolyTimeFn.boolOr ha0 hb0))
    exact IsPolyTimeFn.consBool hc'
      ((IsPolyTimeFn.consBool hsum houtFn).pair (haFn.tail.pair hbFn.tail))
  have hLoop : IsPolyTimeFn (boundedLoopFn natAddCond natAddStep (Polynomial.X + 1)) := by
    refine IsPolyTimeFn.boundedLoop hCond hStep (Polynomial.X + 1) (8 * Polynomial.X + 6) ?_ ?_
    · intro s
      cases hs : s with
      | nil =>
        have hc : natAddCond [] = false := by
          simp [natAddCond, pairFst, pairSnd, decodePair, decodePairAux]
        rw [boundedLoopAux_of_false hc]; exact hc
      | cons c rest =>
        by_cases hc : natAddCond (c :: rest) = true
        · simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one, List.length_cons]
          simp only [Nat.add_comm rest.length 1]
          rw [Nat.add_comm 1 rest.length]
          simp only [boundedLoopAux, hc, ↓reduceIte]
          let outRev := pairFst rest
          let a := pairFst (pairSnd rest)
          let b := pairSnd (pairSnd rest)
          let a0 := a.headD false
          let b0 := b.headD false
          let sum := xor a0 (xor b0 c)
          let c' := (a0 && b0) || (c && (a0 || b0))
          have hstep : natAddStep (c :: rest) = c' :: encodePair (sum :: outRev) (encodePair a.tail b.tail) := rfl
          rw [hstep]
          have ha_le : a.length ≤ rest.length := le_trans (pairFst_length_le _) (pairSnd_length_le rest)
          have hb_le : b.length ≤ rest.length := le_trans (pairSnd_length_le _) (pairSnd_length_le rest)
          have hlen1 : rest.length + 1 ≥
              max a.tail.length b.tail.length + (if !c' && a.tail.isEmpty && b.tail.isEmpty then 0 else 1) := by
            have hat : a.tail.length ≤ a.length := by simp
            have hbt : b.tail.length ≤ b.length := by simp
            have hmax_le : max a.tail.length b.tail.length ≤ rest.length :=
              max_le (le_trans hat ha_le) (le_trans hbt hb_le)
            split_ifs <;> omega
          exact (boundedLoopAux_natAdd (rest.length + 1) c' (sum :: outRev) a.tail b.tail hlen1).1
        · have hcf : natAddCond (c :: rest) = false := Bool.eq_false_iff.mpr hc
          rw [boundedLoopAux_of_false hcf]; exact hcf
    · intro s k hk
      cases hs : s with
      | nil =>
        have hc : natAddCond [] = false := by
          simp [natAddCond, pairFst, pairSnd, decodePair, decodePairAux]
        rw [boundedLoopAux_of_false hc]; simp
      | cons c rest =>
        cases k with
        | zero =>
          simp only [boundedLoopAux, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
            Polynomial.eval_X, List.length_cons]
          omega
        | succ k' =>
          by_cases hc : natAddCond (c :: rest) = true
          · simp only [boundedLoopAux, hc, ↓reduceIte]
            let outRev := pairFst rest
            let a := pairFst (pairSnd rest)
            let b := pairSnd (pairSnd rest)
            let a0 := a.headD false
            let b0 := b.headD false
            let sum := xor a0 (xor b0 c)
            let c' := (a0 && b0) || (c && (a0 || b0))
            have hstep : natAddStep (c :: rest) = c' :: encodePair (sum :: outRev) (encodePair a.tail b.tail) := rfl
            rw [hstep]
            have hb := boundedLoopAux_natAdd_len k' c' (sum :: outRev) a.tail b.tail
            have hout : outRev.length ≤ rest.length := pairFst_length_le rest
            have ha_le : a.length ≤ rest.length := le_trans (pairFst_length_le _) (pairSnd_length_le rest)
            have hb_le : b.length ≤ rest.length := le_trans (pairSnd_length_le _) (pairSnd_length_le rest)
            have hat : a.tail.length ≤ a.length := by simp
            have hbt : b.tail.length ≤ b.length := by simp
            simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X,
              List.length_cons] at hb ⊢
            omega
          · have hcf : natAddCond (c :: rest) = false := Bool.eq_false_iff.mpr hc
            rw [boundedLoopAux_of_false hcf]
            simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X,
              List.length_cons]
            omega
  have hStripCond : IsPolyTimeFn (fun s => [stripCond s]) := by
    have h := IsPolyTimeFn.boolAnd (IsPolyTimeFn.boolNot isPolyTimeFn_isEmpty)
      (IsPolyTimeFn.boolNot (isPolyTimeFn_headD true))
    convert h using 3
    rename_i s
    simp [stripCond]
  have hStripStep : IsPolyTimeFn stripStep := isPolyTimeFn_tail
  have hStrip : IsPolyTimeFn (boundedLoopFn stripCond stripStep Polynomial.X) := by
    refine IsPolyTimeFn.boundedLoop hStripCond hStripStep Polynomial.X Polynomial.X ?_ ?_
    · intro x
      rw [Polynomial.eval_X, boundedLoopAux_strip x.length x (le_refl _)]
      induction x with
      | nil => simp [stripCond, stripLeadingFalse]
      | cons b bs ih =>
        cases b
        · exact ih
        · simp [stripCond, stripLeadingFalse]
    · intro x k _
      simpa [Polynomial.eval_X] using boundedLoopAux_strip_len k x
  have hInit : IsPolyTimeFn (fun z => false :: encodePair [] (encodePair (pairFst z) (pairSnd z))) :=
    ((IsPolyTimeFn.const []).pair (IsPolyTimeFn.fst.pair IsPolyTimeFn.snd)).cons false
  have hExtract : IsPolyTimeFn (fun s => pairFst s.tail) :=
    isPolyTimeFn_tail.comp IsPolyTimeFn.fst
  have hComp := (((hInit.comp hLoop).comp hExtract).comp hStrip).comp isPolyTimeFn_reverse
  convert hComp using 2
  rename_i z
  dsimp [boundedLoopFn]
  have hk : (encodePair [] (encodePair (pairFst z) (pairSnd z))).length + 1 + 1 ≥
      max (pairFst z).length (pairSnd z).length +
        (if !false && (pairFst z).isEmpty && (pairSnd z).isEmpty then 0 else 1) := by
    simp only [encodePair_length, List.length_nil]
    split_ifs <;> omega
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
  rw [(boundedLoopAux_natAdd _ false [] (pairFst z) (pairSnd z) hk).2]
  simp only [List.tail_cons, pairFst_encodePair, List.append_nil]
  rw [boundedLoopAux_strip _ _ (le_refl _)]
  rw [stripLeadingFalse_reverse, bitsToNat_addBitsAux]
  simp

theorem IsPolyTimeFn.natAdd {f g : List Bool → List Bool} (hf : IsPolyTimeFn f) (hg : IsPolyTimeFn g) :
    IsPolyTimeFn (fun x => natToBits (bitsToNat (f x) + bitsToNat (g x))) := by
  simpa [Function.comp_def, pairFst_encodePair, pairSnd_encodePair] using
    (hf.pair hg).comp isPolyTimeFn_natAdd

private def natMulCond (s : List Bool) : Bool := !(pairFst (pairSnd s)).isEmpty

private def natMulStep (s : List Bool) : List Bool :=
  let acc := pairFst s
  let a := pairFst (pairSnd s)
  let b := pairSnd (pairSnd s)
  let acc' := if a.headD false then natToBits (bitsToNat acc + bitsToNat b) else acc
  let b' := if b.isEmpty then [] else false :: b
  encodePair acc' (encodePair a.tail b')

private theorem natToBits_add_length_le (u v : List Bool) :
    (natToBits (bitsToNat u + bitsToNat v)).length ≤ max u.length v.length + 1 := by
  apply natToBits_length_le
  have hu := bitsToNat_lt_two_pow u
  have hv := bitsToNat_lt_two_pow v
  have h1 : 2 ^ u.length ≤ 2 ^ max u.length v.length := Nat.pow_le_pow_right (by decide) (le_max_left _ _)
  have h2 : 2 ^ v.length ≤ 2 ^ max u.length v.length := Nat.pow_le_pow_right (by decide) (le_max_right _ _)
  rw [pow_succ']
  omega

private theorem boundedLoopAux_natMul :
    ∀ (a : List Bool) (k : ℕ) (acc b : List Bool),
      k ≥ a.length →
      acc = natToBits (bitsToNat acc) →
      let res := boundedLoopAux natMulCond natMulStep k (encodePair acc (encodePair a b))
      natMulCond res = false ∧ pairFst res = natToBits (bitsToNat acc + bitsToNat a * bitsToNat b)
  | [], k, acc, b, _, hcan => by
    have hc : natMulCond (encodePair acc (encodePair [] b)) = false := by simp [natMulCond]
    simp [boundedLoopAux_of_false hc, hc, bitsToNat, ← hcan]
  | a0 :: as, k, acc, b, hk, hcan => by
    rcases Nat.exists_eq_succ_of_ne_zero (by simp at hk; omega : k ≠ 0) with ⟨k', rfl⟩
    have hc : natMulCond (encodePair acc (encodePair (a0 :: as) b)) = true := by simp [natMulCond]
    let acc' := if a0 then natToBits (bitsToNat acc + bitsToNat b) else acc
    let b' := if b.isEmpty then [] else false :: b
    have hstep : natMulStep (encodePair acc (encodePair (a0 :: as) b)) =
        encodePair acc' (encodePair as b') := by
      simp [natMulStep, acc', b']
    have hcan' : acc' = natToBits (bitsToNat acc') := by
      cases a0
      · exact hcan
      · simp [acc']
    have hb' : bitsToNat b' = 2 * bitsToNat b := by
      cases b <;> simp [b', bitsToNat]
    have ih := boundedLoopAux_natMul as k' acc' b' (by simp at hk; omega) hcan'
    simp only [boundedLoopAux, hc, ↓reduceIte, hstep]
    refine ⟨ih.1, ?_⟩
    rw [ih.2, hb']
    cases a0
    · simp only [Bool.false_eq_true, ↓reduceIte, bitsToNat, Nat.zero_add, acc']
      have hmul : (2 * bitsToNat as) * bitsToNat b = bitsToNat as * (2 * bitsToNat b) := by ring
      rw [hmul]
    · simp only [↓reduceIte, bitsToNat, bitsToNat_natToBits, acc']
      have hmul : (1 + 2 * bitsToNat as) * bitsToNat b = bitsToNat b + bitsToNat as * (2 * bitsToNat b) := by ring
      rw [hmul, Nat.add_assoc]

private theorem boundedLoopAux_natMul_len :
    ∀ (k : ℕ) (s : List Bool),
      (boundedLoopAux natMulCond natMulStep k s).length ≤
        max s.length (8 * (max (pairFst s).length (pairSnd (pairSnd s)).length + (pairFst (pairSnd s)).length) + 2)
  | 0, s => by simp [boundedLoopAux]
  | k + 1, s => by
    by_cases hc : natMulCond s = true
    · simp only [boundedLoopAux, hc, ↓reduceIte]
      let acc := pairFst s
      let a := pairFst (pairSnd s)
      let b := pairSnd (pairSnd s)
      let acc' := if a.headD false then natToBits (bitsToNat acc + bitsToNat b) else acc
      let b' := if b.isEmpty then [] else false :: b
      have hs₁ : natMulStep s = encodePair acc' (encodePair a.tail b') := rfl
      rw [hs₁]
      have ih := boundedLoopAux_natMul_len k (encodePair acc' (encodePair a.tail b'))
      simp only [pairFst_encodePair, pairSnd_encodePair] at ih
      have ha_ne : a ≠ [] := by
        intro h0; simp [natMulCond, a, h0] at hc
      have ha_pos : a.length ≥ 1 := List.length_pos_of_ne_nil ha_ne
      have hacc' : acc'.length ≤ max acc.length b.length + 1 := by
        dsimp [acc']
        split_ifs
        · exact natToBits_add_length_le acc b
        · exact le_trans (le_max_left _ _) (Nat.le_succ _)
      have hb' : b'.length ≤ max acc.length b.length + 1 := by
        dsimp [b']
        split_ifs
        · simp
        · simp only [List.length_cons]
          exact Nat.succ_le_succ (le_max_right _ _)
      have htail_len : a.tail.length = a.length - 1 := by
        cases ha : a
        · exact False.elim (ha_ne ha)
        · simp
      have hinv : max acc'.length b'.length + a.tail.length ≤ max acc.length b.length + a.length := by
        have hm : max acc'.length b'.length ≤ max acc.length b.length + 1 := max_le hacc' hb'
        omega
      have hs₁_len : (encodePair acc' (encodePair a.tail b')).length ≤
          8 * (max acc.length b.length + a.length) + 2 := by
        simp only [encodePair_length]
        omega
      have ih_bound : 8 * (max acc'.length b'.length + a.tail.length) + 2 ≤
          8 * (max acc.length b.length + a.length) + 2 := by omega
      dsimp only [acc, a, b] at hs₁_len ih_bound ih ⊢
      omega
    · have hcf : natMulCond s = false := Bool.eq_false_iff.mpr hc
      simp [boundedLoopAux_of_false hcf]

private theorem boundedLoopAux_natMul_term :
    ∀ (k : ℕ) (s : List Bool), k ≥ (pairFst (pairSnd s)).length →
      natMulCond (boundedLoopAux natMulCond natMulStep k s) = false
  | k, s, hk => by
    by_cases hc : natMulCond s = true
    · have hne : (pairFst (pairSnd s)).length ≠ 0 := by
        intro h0
        have hnil : pairFst (pairSnd s) = [] := List.length_eq_zero_iff.mp h0
        simp [natMulCond, hnil] at hc
      rcases Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0) with ⟨k', rfl⟩
      simp only [boundedLoopAux, hc, ↓reduceIte]
      apply boundedLoopAux_natMul_term k' (natMulStep s)
      simp only [natMulStep, pairSnd_encodePair, pairFst_encodePair, List.length_tail]
      omega
    · have hcf : natMulCond s = false := Bool.eq_false_iff.mpr hc
      rw [boundedLoopAux_of_false hcf]
      exact hcf

theorem isPolyTimeFn_natMul :
    IsPolyTimeFn (fun z : List Bool => natToBits (bitsToNat (pairFst z) * bitsToNat (pairSnd z))) := by
  have hacc := IsPolyTimeFn.fst
  have ha := IsPolyTimeFn.snd.comp IsPolyTimeFn.fst
  have hb := IsPolyTimeFn.snd.comp IsPolyTimeFn.snd
  have hCond : IsPolyTimeFn (fun s => [natMulCond s]) :=
    IsPolyTimeFn.boolNot ha.isEmpty
  have hStep : IsPolyTimeFn natMulStep := by
    have hacc' := IsPolyTimeFn.ite (ha.headD false) (IsPolyTimeFn.natAdd hacc hb) hacc
    have hb' := IsPolyTimeFn.ite hb.isEmpty (IsPolyTimeFn.const []) (hb.cons false)
    have hStep' := hacc'.pair (ha.tail.pair hb')
    convert hStep' using 2
    rename_i s
    simp [natMulStep]
  have hLoop : IsPolyTimeFn (boundedLoopFn natMulCond natMulStep Polynomial.X) := by
    refine IsPolyTimeFn.boundedLoop hCond hStep Polynomial.X (16 * Polynomial.X + 2) ?_ ?_
    · intro s
      simpa [Polynomial.eval_X] using
        boundedLoopAux_natMul_term s.length s (le_trans (pairFst_length_le _) (pairSnd_length_le s))
    · intro s k _
      have hb' := boundedLoopAux_natMul_len k s
      have h1 : (pairFst s).length ≤ s.length := pairFst_length_le s
      have h2 : (pairFst (pairSnd s)).length ≤ s.length :=
        le_trans (pairFst_length_le _) (pairSnd_length_le s)
      have h3 : (pairSnd (pairSnd s)).length ≤ s.length :=
        le_trans (pairSnd_length_le _) (pairSnd_length_le s)
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
      omega
  have hInit : IsPolyTimeFn (fun z => encodePair [] (encodePair (pairFst z) (pairSnd z))) :=
    (IsPolyTimeFn.const []).pair (IsPolyTimeFn.fst.pair IsPolyTimeFn.snd)
  have hComp := (hInit.comp hLoop).comp IsPolyTimeFn.fst
  convert hComp using 2
  rename_i z
  dsimp [boundedLoopFn]
  have ha_le : (pairFst z).length ≤ (encodePair [] (encodePair (pairFst z) (pairSnd z))).length := by
    simp only [encodePair_length, List.length_nil]; omega
  simp only [Polynomial.eval_X]
  rw [(boundedLoopAux_natMul (pairFst z) _ ([] : List Bool) (pairSnd z) ha_le (by simp [bitsToNat, natToBits])).2]
  simp [bitsToNat]

theorem IsPolyTimeFn.natMul {f g : List Bool → List Bool} (hf : IsPolyTimeFn f) (hg : IsPolyTimeFn g) :
    IsPolyTimeFn (fun x => natToBits (bitsToNat (f x) * bitsToNat (g x))) := by
  simpa [Function.comp_def, pairFst_encodePair, pairSnd_encodePair] using
    (hf.pair hg).comp isPolyTimeFn_natMul

end UnaryAndNatPrimitives

end ComplexityFMCInclusion







