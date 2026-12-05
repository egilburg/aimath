import ComplexityFMCInclusion.TM2Algorithms

/-!
# Cook–Levin Foundations and Atomic Micro-Machine (`ComplexityFMCInclusion`)

Part 1 of the unconditional, zero-axiom Cook–Levin theorem for Mathlib's `Turing.FinTM2`:

1. **Unconditional `NPHard` and `NPComplete` Definitions** (`NPHard`, `NPComplete`,
   `NPHard.of_polyManyOneReducible`, `NPComplete.of_inNP_of_reducible`).
2. **Explicit `ThreeSATInst` & `ThreeSATLanguage`**:
   Reusing the exact binary encoding `encodeNAE3SAT` / `isValidNAE3SAT` from `TM2Algorithms`
   (`ThreeSATInst`, `ThreeSATInst.Satisfiable`, `encodeThreeSAT`, `isValidThreeSAT`,
   `ThreeSATLanguage`, `encodeThreeSAT_injective`, `encodeThreeSAT_ne_nil`, `threeSAT_inNP`).
3. **`MicroTM` Atomic Micro-Machine Model**:
   Single-read, single-push/pop stack machine (`MicroTM`, `MicroCfg`, `MicroTM.cellOf`,
   `MicroTM.init`, `MicroTM.step`) with halting, stack-length, nonzero-symbol, and
   cell-transition lemmas.
4. **Compiler `compileFinTM2` and Exact Step-Simulation Theorem**:
   Compiles any `M : PolyTimeTM (fun z => [V z])` into `MicroTM` by flattening
   `Turing.TM2.stmts₁ (M.tm.m l)` into atomic micro-states, and proves
   `compileFinTM2_simulates`.
-/

set_option autoImplicit false

namespace ComplexityFMCInclusion

open Turing

/-! ## Section 1: Unconditional `NPHard` and `NPComplete` -/

section ComplexityClasses

/-- A language `L` over `List Bool` is NP-hard if every language in `NP` reduces to `L`
in polynomial time via `PolyManyOneReducible`. -/
def NPHard (L : Set (List Bool)) : Prop :=
  ∀ L' : Set (List Bool), InNP L' → PolyManyOneReducible L' L

/-- A language `L` over `List Bool` is NP-complete if `L ∈ NP` and `L` is NP-hard. -/
def NPComplete (L : Set (List Bool)) : Prop :=
  InNP L ∧ NPHard L

theorem NPHard.of_polyManyOneReducible {L₁ L₂ : Set (List Bool)}
    (h₁ : NPHard L₁) (hred : PolyManyOneReducible L₁ L₂) : NPHard L₂ :=
  fun L' hL' => (h₁ L' hL').trans hred

theorem NPComplete.of_inNP_of_reducible {L₁ L₂ : Set (List Bool)}
    (h₁ : NPHard L₁) (h₂ : InNP L₂) (hred : PolyManyOneReducible L₁ L₂) : NPComplete L₂ :=
  ⟨h₂, h₁.of_polyManyOneReducible hred⟩

end ComplexityClasses

/-! ## Section 2: Explicit `ThreeSATInst` and `ThreeSATLanguage` -/

section ThreeSAT

/-- An instance of 3-SAT with `numVars` variables and a list of 3-literal clauses.
Each literal `(v, b)` represents `x_v` if `b = true` and `¬x_v` if `b = false`. -/
structure ThreeSATInst where
  numVars : ℕ
  clauses : List ((Fin numVars × Bool) × (Fin numVars × Bool) × (Fin numVars × Bool))

/-- `Φ` is 3-SAT satisfiable if there exists a truth assignment under which every clause
has at least one true literal. -/
def ThreeSATInst.Satisfiable (Φ : ThreeSATInst) : Prop :=
  ∃ val : Fin Φ.numVars → Bool,
    ∀ cl ∈ Φ.clauses,
      evalLit val cl.1 = true ∨ evalLit val cl.2.1 = true ∨ evalLit val cl.2.2 = true

/-- Explicit binary encoding of a `ThreeSATInst`, matching `encodeNAE3SAT`. -/
def encodeThreeSAT (Φ : ThreeSATInst) : List Bool :=
  encodeNAE3SAT ⟨Φ.numVars, Φ.clauses⟩

/-- Polynomial-time syntactic validity checker for `encodeThreeSAT`. -/
noncomputable def isValidThreeSAT : List Bool → Bool :=
  isValidNAE3SAT

/-- Language of binary encodings of satisfiable 3-SAT instances. -/
def ThreeSATLanguage : Set (List Bool) :=
  {x | ∃ Φ : ThreeSATInst, x = encodeThreeSAT Φ ∧ Φ.Satisfiable}

theorem encodeThreeSAT_injective : Function.Injective encodeThreeSAT := by
  intro Φ₁ Φ₂ h
  have hnae : (⟨Φ₁.numVars, Φ₁.clauses⟩ : NAE3SATInst) = ⟨Φ₂.numVars, Φ₂.clauses⟩ :=
    encodeNAE3SAT_injective h
  cases Φ₁
  cases Φ₂
  simp only [NAE3SATInst.mk.injEq] at hnae
  rcases hnae with ⟨rfl, hcls⟩
  subst hcls
  rfl

theorem encodeThreeSAT_ne_nil (Φ : ThreeSATInst) : encodeThreeSAT Φ ≠ [] := by
  intro h
  have hlen := congrArg List.length h
  simp only [encodeThreeSAT, encodeNAE3SAT, encodePair_length, List.length_nil] at hlen
  omega

theorem isValidThreeSAT_iff (x : List Bool) :
    isValidThreeSAT x = true ↔ ∃ Φ : ThreeSATInst, x = encodeThreeSAT Φ := by
  rw [isValidThreeSAT, isValidNAE3SAT_iff]
  constructor
  · rintro ⟨⟨n, cls⟩, rfl⟩
    exact ⟨⟨n, cls⟩, rfl⟩
  · rintro ⟨⟨n, cls⟩, rfl⟩
    exact ⟨⟨n, cls⟩, rfl⟩

private theorem IsPolyTimeFn.threeSATBitEq {c₁ c₂ : List Bool → Bool}
    (h₁ : IsPolyTimeFn (fun x => [c₁ x])) (h₂ : IsPolyTimeFn (fun x => [c₂ x])) :
    IsPolyTimeFn (fun x => [c₁ x == c₂ x]) := by
  have h := h₁.eq h₂
  convert h using 3
  simp

private noncomputable def evalThreeSATLitFromWitness (w litBits : List Bool) : Bool :=
  let v := pairFst litBits
  let b := (pairSnd litBits).headD false
  let valV := (listGetNat w v).headD false
  b == valV

private theorem evalThreeSATLitFromWitness_spec {n : ℕ} (val : Fin n → Bool) (lit : Fin n × Bool) :
    evalThreeSATLitFromWitness
        (encodeList (List.ofFn fun i : Fin n => [val i]))
        (encodeNAELitBits lit.1.val lit.2) = evalLit val lit := by
  dsimp [evalThreeSATLitFromWitness, encodeNAELitBits]
  simp only [pairFst_encodePair, pairSnd_encodePair, List.headD_cons]
  rw [listGetNat_encodeList (List.ofFn fun i : Fin n => [val i]) (by simp)]
  simp only [List.getElem_ofFn, List.headD_cons, evalLit]
  cases lit.2 <;> cases val lit.1 <;> rfl

private noncomputable def checkThreeSATClauseWithWitness (q : List Bool) : Bool :=
  let w := pairFst q
  let cl := pairSnd q
  let e1 := evalThreeSATLitFromWitness w (pairFst cl)
  let e2 := evalThreeSATLitFromWitness w (pairFst (pairSnd cl))
  let e3 := evalThreeSATLitFromWitness w (pairSnd (pairSnd cl))
  e1 || e2 || e3

private theorem isPolyTimeFn_evalThreeSATLitFromWitness :
    IsPolyTimeFn (fun q => [evalThreeSATLitFromWitness (pairFst q) (pairSnd q)]) := by
  have hw := IsPolyTimeFn.fst
  have hlit := IsPolyTimeFn.snd
  have hb := (hlit.comp IsPolyTimeFn.snd).headD false
  have hval := (hw.listGetNat (hlit.comp IsPolyTimeFn.fst)).headD false
  exact IsPolyTimeFn.threeSATBitEq hb hval

private theorem isPolyTimeFn_checkThreeSATClauseWithWitness :
    IsPolyTimeFn (fun q => [checkThreeSATClauseWithWitness q]) := by
  have hw := IsPolyTimeFn.fst
  have hcl := IsPolyTimeFn.snd
  have he1 : IsPolyTimeFn (fun q =>
      [evalThreeSATLitFromWitness (pairFst q) (pairFst (pairSnd q))]) := by
    simpa [Function.comp_def, pairFst_encodePair, pairSnd_encodePair] using
      (hw.pair (hcl.comp IsPolyTimeFn.fst)).comp isPolyTimeFn_evalThreeSATLitFromWitness
  have he2 : IsPolyTimeFn (fun q =>
      [evalThreeSATLitFromWitness (pairFst q) (pairFst (pairSnd (pairSnd q)))]) := by
    simpa [Function.comp_def, pairFst_encodePair, pairSnd_encodePair] using
      (hw.pair ((hcl.comp IsPolyTimeFn.snd).comp IsPolyTimeFn.fst)).comp
        isPolyTimeFn_evalThreeSATLitFromWitness
  have he3 : IsPolyTimeFn (fun q =>
      [evalThreeSATLitFromWitness (pairFst q) (pairSnd (pairSnd (pairSnd q)))]) := by
    simpa [Function.comp_def, pairFst_encodePair, pairSnd_encodePair] using
      (hw.pair ((hcl.comp IsPolyTimeFn.snd).comp IsPolyTimeFn.snd)).comp
        isPolyTimeFn_evalThreeSATLitFromWitness
  exact IsPolyTimeFn.boolOr (IsPolyTimeFn.boolOr he1 he2) he3

/-- Polynomial-time NP verifier for `ThreeSATLanguage` on `encodePair x w`. -/
noncomputable def threeSATVerifier (z : List Bool) : Bool :=
  let x := pairFst z
  let w := pairSnd z
  isValidThreeSAT x &&
    isValidList w &&
    decide (bitsToNat (listLength w) = bitsToNat (unaryToNat (pairFst x))) &&
    listAll (fun b => !b.isEmpty && b.tail.isEmpty) w &&
    listAllWithEnv checkThreeSATClauseWithWitness (encodePair w (pairSnd x))

private theorem ofFn_singleton_encodeList_length' {n : ℕ} (val : Fin n → Bool) :
    (encodeList (List.ofFn fun i : Fin n => [val i])).length = 4 * n := by
  rw [encodeList_length]
  have hmap : List.map (fun x => 2 * x.length + 2) (List.ofFn fun i : Fin n => [val i]) =
      List.replicate n 4 := by
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp at hi1 hi2 ⊢
  rw [hmap, List.sum_replicate, smul_eq_mul]
  ring

theorem threeSAT_inNP : InNP ThreeSATLanguage := by
  have hV : IsPolyTimeFn (fun z => [threeSATVerifier z]) := by
    have hx := IsPolyTimeFn.fst
    have hw := IsPolyTimeFn.snd
    have h1 := hx.comp isPolyTimeFn_isValidNAE3SAT
    have h2 := hw.isValidList
    have h3 : IsPolyTimeFn (fun z => [decide (bitsToNat (listLength (pairSnd z)) =
        bitsToNat (unaryToNat (pairFst (pairFst z))))]) := by
      have h := hw.listLength.natEq (hx.comp IsPolyTimeFn.fst |>.unaryToNat)
      convert h using 3; simp
    have h4 := hw.comp (IsPolyTimeFn.listAll
      (IsPolyTimeFn.boolAnd (IsPolyTimeFn.boolNot IsPolyTimeFn.id.isEmpty)
        IsPolyTimeFn.id.tail.isEmpty))
    have h5 := (hw.pair (hx.comp IsPolyTimeFn.snd)).comp
      (IsPolyTimeFn.listAllWithEnv isPolyTimeFn_checkThreeSATClauseWithWitness)
    exact IsPolyTimeFn.boolAnd
      (IsPolyTimeFn.boolAnd (IsPolyTimeFn.boolAnd (IsPolyTimeFn.boolAnd h1 h2) h3) h4) h5
  refine ⟨threeSATVerifier, 4 * Polynomial.X, hV, fun x => ?_⟩
  constructor
  · rintro ⟨Φ, rfl, ⟨val, hval⟩⟩
    let w := encodeList (List.ofFn fun i : Fin Φ.numVars => [val i])
    refine ⟨w, ?_, ?_⟩
    · have hwlen : w.length = 4 * Φ.numVars := ofFn_singleton_encodeList_length' val
      have hxlen : Φ.numVars ≤ (encodeThreeSAT Φ).length := by
        simp only [encodeThreeSAT, encodeNAE3SAT, encodePair_length, List.length_replicate]
        omega
      simp only [Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
      omega
    · dsimp [threeSATVerifier, w]
      simp only [pairFst_encodePair, pairSnd_encodePair, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨⟨⟨⟨(isValidThreeSAT_iff _).mpr ⟨Φ, rfl⟩,
          (isValidList_iff_exists _).mpr ⟨_, rfl⟩⟩, ?_⟩, ?_⟩, ?_⟩
      · simp [encodeThreeSAT, encodeNAE3SAT, unaryToNat_replicate, listLength_encodeList]
      · simp only [listAll_encodeList, List.all_eq_true, List.mem_ofFn, Bool.and_eq_true,
          Bool.not_eq_true']
        rintro _ ⟨i, rfl⟩; simp
      · simp only [encodeThreeSAT, encodeNAE3SAT, pairSnd_encodePair,
          listAllWithEnv_encodeList, List.all_eq_true, List.mem_map]
        rintro _ ⟨cl, hcl, rfl⟩
        dsimp [checkThreeSATClauseWithWitness]
        simp only [encodeNAEClauseBits, pairFst_encodePair, pairSnd_encodePair]
        rw [evalThreeSATLitFromWitness_spec, evalThreeSATLitFromWitness_spec,
          evalThreeSATLitFromWitness_spec]
        simpa [Bool.or_eq_true, or_assoc] using hval cl hcl
  · rintro ⟨w, _, hw⟩
    dsimp [threeSATVerifier] at hw
    simp only [pairFst_encodePair, pairSnd_encodePair, Bool.and_eq_true, decide_eq_true_eq] at hw
    rcases hw with ⟨⟨⟨⟨hvx, hvw⟩, hlen⟩, hbits⟩, hcls⟩
    rcases (isValidThreeSAT_iff x).mp hvx with ⟨Φ, rfl⟩
    rcases (isValidList_iff_exists w).mp hvw with ⟨W, rfl⟩
    simp only [encodeThreeSAT, encodeNAE3SAT, pairFst_encodePair, listLength_encodeList,
      unaryToNat_replicate, bitsToNat_natToBits] at hlen
    simp only [listAll_encodeList, List.all_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hbits
    let val : Fin Φ.numVars → Bool := fun i => (W[i.val]'(by omega)).headD false
    refine ⟨Φ, rfl, ⟨val, fun cl hcl => ?_⟩⟩
    have hW_eq : W = List.ofFn (fun i : Fin Φ.numVars => [val i]) := by
      apply List.ext_getElem
      · simp [hlen]
      · intro i hi1 hi2
        have hbi := hbits W[i] (List.getElem_mem hi1)
        cases hWi : W[i] with
        | nil => simp [hWi] at hbi
        | cons bit rest =>
          cases rest with
          | cons _ _ => simp [hWi] at hbi
          | nil =>
            simp only [List.getElem_ofFn]
            have hval_i : val ⟨i, by omega⟩ = bit := by simp [val, hWi]
            rw [hval_i]
    rw [hW_eq] at hcls
    simp only [encodeThreeSAT, encodeNAE3SAT, pairSnd_encodePair, listAllWithEnv_encodeList,
      List.all_eq_true, List.mem_map] at hcls
    have hcl_ok := hcls _ ⟨cl, hcl, rfl⟩
    dsimp [checkThreeSATClauseWithWitness] at hcl_ok
    simp only [encodeNAEClauseBits, pairFst_encodePair, pairSnd_encodePair] at hcl_ok
    rw [evalThreeSATLitFromWitness_spec, evalThreeSATLitFromWitness_spec,
      evalThreeSATLitFromWitness_spec] at hcl_ok
    simpa [Bool.or_eq_true, or_assoc] using hcl_ok

end ThreeSAT

/-! ## Section 3: `MicroTM` Atomic Micro-Machine Model -/

section MicroMachine

/-- An atomic multi-stack micro-machine: in each step it reads at most one stack top
and performs at most one stack operation (no-op, push of a nonzero symbol, or pop).
Symbol `0` denotes an empty cell; `1` and `2` denote input `false` and `true`. -/
structure MicroTM where
  nStk : ℕ
  hnStk : 0 < nStk
  inIdx : Fin nStk
  outIdx : Fin nStk
  nSym : ℕ
  hnSym : 3 ≤ nSym
  outTrueSym : Fin nSym
  nState : ℕ
  hnState : 0 < nState
  initState : Fin nState
  haltState : Fin nState
  readStk : Fin nState → Option (Fin nStk)
  nextStateNoRead : Fin nState → Fin nState
  nextStateRead : Fin nState → Fin nSym → Fin nState
  stkOp : Fin nState → Option (Fin nStk × Option (Fin nSym))
  halt_fix_read : readStk haltState = none
  halt_fix_next : nextStateNoRead haltState = haltState
  halt_fix_op : stkOp haltState = none
  push_nonzero : ∀ q k s, stkOp q = some (k, some s) → s.val ≠ 0

/-- Configuration of a `MicroTM`: a finite state and a finite stack list for each stack index. -/
structure MicroCfg (μ : MicroTM) where
  state : Fin μ.nState
  stk : Fin μ.nStk → List (Fin μ.nSym)

/-- Symbol at depth `p` on stack `k` (or `0` if `p ≥ (c.stk k).length`). -/
def MicroTM.cellOf (μ : MicroTM) (c : MicroCfg μ) (k : Fin μ.nStk) (p : ℕ) : Fin μ.nSym :=
  (c.stk k)[p]?.getD ⟨0, by have := μ.hnSym; omega⟩

/-- Initial configuration of `μ` on binary input `z`: puts `1`/`2` on `μ.inIdx` and `[]` elsewhere. -/
def MicroTM.init (μ : MicroTM) (z : List Bool) : MicroCfg μ where
  state := μ.initState
  stk k :=
    if k = μ.inIdx then
      z.map (fun b => if b then ⟨2, by have := μ.hnSym; omega⟩ else ⟨1, by have := μ.hnSym; omega⟩)
    else []

/-- Single atomic transition of `μ`. -/
def MicroTM.step (μ : MicroTM) (c : MicroCfg μ) : MicroCfg μ where
  state :=
    match μ.readStk c.state with
    | none => μ.nextStateNoRead c.state
    | some k => μ.nextStateRead c.state (μ.cellOf c k 0)
  stk :=
    match μ.stkOp c.state with
    | none => c.stk
    | some (k, some s) => Function.update c.stk k (s :: c.stk k)
    | some (k, none) => Function.update c.stk k (c.stk k).tail

theorem MicroTM.step_halt (μ : MicroTM) {c : MicroCfg μ} (hc : c.state = μ.haltState) :
    μ.step c = c := by
  cases c with
  | mk st stk =>
    dsimp at hc
    subst hc
    simp [MicroTM.step, μ.halt_fix_read, μ.halt_fix_next, μ.halt_fix_op]

theorem MicroTM.iterate_step_halt (μ : MicroTM) {c : MicroCfg μ} (hc : c.state = μ.haltState) :
    ∀ t : ℕ, μ.step^[t] c = c
  | 0 => rfl
  | t + 1 => by
    rw [Function.iterate_succ_apply, μ.step_halt hc]
    exact μ.iterate_step_halt hc t

theorem MicroTM.step_stk_length_le (μ : MicroTM) (c : MicroCfg μ) (k : Fin μ.nStk) :
    ((μ.step c).stk k).length ≤ (c.stk k).length + 1 := by
  dsimp [MicroTM.step]
  cases h : μ.stkOp c.state with
  | none => simp
  | some op =>
    rcases op with ⟨k', os⟩
    cases os with
    | none =>
      by_cases hk : k = k'
      · subst hk; simp; omega
      · simp [Function.update_of_ne hk]
    | some s =>
      by_cases hk : k = k'
      · subst hk; simp
      · simp [Function.update_of_ne hk]

theorem MicroTM.iterate_step_stk_length_le (μ : MicroTM) (c : MicroCfg μ) (k : Fin μ.nStk) :
    ∀ t : ℕ, ((μ.step^[t] c).stk k).length ≤ (c.stk k).length + t
  | 0 => by simp
  | t + 1 => by
    rw [Function.iterate_succ_apply']
    have h1 := μ.step_stk_length_le (μ.step^[t] c) k
    have ih := μ.iterate_step_stk_length_le c k t
    omega

theorem MicroTM.step_nonzero (μ : MicroTM) (c : MicroCfg μ)
    (hc : ∀ k s, s ∈ c.stk k → s.val ≠ 0) :
    ∀ k s, s ∈ (μ.step c).stk k → s.val ≠ 0 := by
  intro k s hs
  dsimp [MicroTM.step] at hs
  cases h : μ.stkOp c.state with
  | none =>
    rw [h] at hs
    exact hc k s hs
  | some op =>
    rw [h] at hs
    rcases op with ⟨k', os⟩
    cases os with
    | none =>
      dsimp at hs
      by_cases hk : k = k'
      · subst hk
        rw [Function.update_self] at hs
        exact hc k s (List.mem_of_mem_tail hs)
      · rw [Function.update_of_ne hk] at hs
        exact hc k s hs
    | some s' =>
      dsimp at hs
      by_cases hk : k = k'
      · subst hk
        rw [Function.update_self, List.mem_cons] at hs
        rcases hs with rfl | hs'
        · exact μ.push_nonzero c.state k s h
        · exact hc k s hs'
      · rw [Function.update_of_ne hk] at hs
        exact hc k s hs

theorem MicroTM.init_nonzero (μ : MicroTM) (z : List Bool) :
    ∀ k s, s ∈ (μ.init z).stk k → s.val ≠ 0 := by
  intro k s hs
  dsimp [MicroTM.init] at hs
  split_ifs at hs with hk
  · simp only [List.mem_map] at hs
    rcases hs with ⟨b, _, rfl⟩
    cases b <;> simp
  · simp at hs

theorem MicroTM.iterate_step_nonzero (μ : MicroTM) (z : List Bool) :
    ∀ t k s, s ∈ (μ.step^[t] (μ.init z)).stk k → s.val ≠ 0
  | 0 => μ.init_nonzero z
  | t + 1 => by
    rw [Function.iterate_succ_apply']
    exact μ.step_nonzero (μ.step^[t] (μ.init z)) (μ.iterate_step_nonzero z t)

theorem MicroTM.cellOf_eq_zero_iff (μ : MicroTM) (c : MicroCfg μ) (k : Fin μ.nStk) (p : ℕ)
    (hnz : ∀ s, s ∈ c.stk k → s.val ≠ 0) :
    μ.cellOf c k p = ⟨0, by have := μ.hnSym; omega⟩ ↔ (c.stk k).length ≤ p := by
  dsimp [MicroTM.cellOf]
  cases hget : (c.stk k)[p]? with
  | none =>
    simp only [Option.getD_none, true_iff]
    exact List.getElem?_eq_none_iff.mp hget
  | some s =>
    simp only [Option.getD_some]
    constructor
    · intro hs
      have hmem : s ∈ c.stk k := List.mem_of_getElem? hget
      have hne := hnz s hmem
      have hval : s.val = 0 := congrArg Fin.val hs
      exact absurd hval hne
    · intro hle
      have hnone : (c.stk k)[p]? = none := List.getElem?_eq_none hle
      rw [hnone] at hget
      cases hget

theorem MicroTM.cellOf_init_inIdx (μ : MicroTM) (z : List Bool) (p : ℕ) :
    μ.cellOf (μ.init z) μ.inIdx p =
      match z[p]? with
      | none => ⟨0, by have := μ.hnSym; omega⟩
      | some false => ⟨1, by have := μ.hnSym; omega⟩
      | some true => ⟨2, by have := μ.hnSym; omega⟩ := by
  dsimp [MicroTM.cellOf, MicroTM.init]
  simp only [↓reduceIte, List.getElem?_map]
  cases hz : z[p]? with
  | none => rfl
  | some b => cases b <;> rfl

theorem MicroTM.cellOf_init_of_ne (μ : MicroTM) (z : List Bool) {k : Fin μ.nStk}
    (hk : k ≠ μ.inIdx) (p : ℕ) :
    μ.cellOf (μ.init z) k p = ⟨0, by have := μ.hnSym; omega⟩ := by
  dsimp [MicroTM.cellOf, MicroTM.init]
  simp [hk]

theorem MicroTM.cellOf_step_noop (μ : MicroTM) (c : MicroCfg μ) (k : Fin μ.nStk) (p : ℕ)
    (hop : μ.stkOp c.state = none) :
    μ.cellOf (μ.step c) k p = μ.cellOf c k p := by
  dsimp [MicroTM.cellOf, MicroTM.step]
  rw [hop]

theorem MicroTM.cellOf_step_of_ne (μ : MicroTM) (c : MicroCfg μ) {k k' : Fin μ.nStk}
    (p : ℕ) (op : Option (Fin μ.nSym)) (hop : μ.stkOp c.state = some (k', op)) (hk : k ≠ k') :
    μ.cellOf (μ.step c) k p = μ.cellOf c k p := by
  dsimp [MicroTM.cellOf, MicroTM.step]
  rw [hop]
  cases op <;> simp [Function.update_of_ne hk]

theorem MicroTM.cellOf_step_push_zero (μ : MicroTM) (c : MicroCfg μ) (k : Fin μ.nStk)
    (s : Fin μ.nSym) (hop : μ.stkOp c.state = some (k, some s)) :
    μ.cellOf (μ.step c) k 0 = s := by
  dsimp [MicroTM.cellOf, MicroTM.step]
  rw [hop]
  simp

theorem MicroTM.cellOf_step_push_succ (μ : MicroTM) (c : MicroCfg μ) (k : Fin μ.nStk)
    (s : Fin μ.nSym) (p : ℕ) (hop : μ.stkOp c.state = some (k, some s)) :
    μ.cellOf (μ.step c) k (p + 1) = μ.cellOf c k p := by
  dsimp [MicroTM.cellOf, MicroTM.step]
  rw [hop]
  simp

theorem MicroTM.cellOf_step_pop (μ : MicroTM) (c : MicroCfg μ) (k : Fin μ.nStk) (p : ℕ)
    (hop : μ.stkOp c.state = some (k, none)) :
    μ.cellOf (μ.step c) k p = μ.cellOf c k (p + 1) := by
  dsimp [MicroTM.cellOf, MicroTM.step]
  rw [hop]
  simp only [Function.update_self]
  cases hstk : c.stk k with
  | nil => simp
  | cons a as => simp

end MicroMachine

/-! ## Section 4: Compiling `Turing.FinTM2` to `MicroTM` and Exact Simulation -/

section CompileFinTM2

open scoped Classical

private noncomputable def allStmts (tm : Turing.FinTM2) :
    Finset (Turing.TM2.Stmt tm.Γ tm.Λ tm.σ) :=
  letI := tm.ΛFin
  Finset.univ.biUnion fun l : tm.Λ => Turing.TM2.stmts₁ (tm.m l)

private theorem mem_allStmts (tm : Turing.FinTM2) (l : tm.Λ) :
    tm.m l ∈ allStmts tm := by
  dsimp [allStmts]
  exact Finset.mem_biUnion.mpr ⟨l, @Finset.mem_univ _ tm.ΛFin l, Turing.TM2.stmts₁_self⟩

private theorem mem_allStmts_of_mem_stmts₁ {tm : Turing.FinTM2}
    {q₁ q₂ : Turing.TM2.Stmt tm.Γ tm.Λ tm.σ}
    (hq₂ : q₂ ∈ allStmts tm) (hq₁ : q₁ ∈ Turing.TM2.stmts₁ q₂) :
    q₁ ∈ allStmts tm := by
  dsimp [allStmts] at hq₂ ⊢
  rw [Finset.mem_biUnion] at hq₂ ⊢
  rcases hq₂ with ⟨l, hl, hq₂l⟩
  exact ⟨l, hl, Turing.TM2.stmts₁_trans hq₂l hq₁⟩

private abbrev MicroStateType (tm : Turing.FinTM2) : Type :=
  Option ({q : Turing.TM2.Stmt tm.Γ tm.Λ tm.σ // q ∈ allStmts tm} × tm.σ)

private noncomputable def compileStkEquiv {V : List Bool → Bool}
    (M : PolyTimeTM (fun z => [V z])) :
    M.tm.K ≃ Fin (@Fintype.card M.tm.K M.tm.kFin) :=
  letI := M.tm.kFin
  Fintype.equivFin M.tm.K

private noncomputable def compileMaxCard {V : List Bool → Bool}
    (M : PolyTimeTM (fun z => [V z])) : ℕ :=
  letI := M.tm.kFin
  Finset.univ.sup (fun k : M.tm.K => @Fintype.card (M.tm.Γ k) (M.stkFin k))

private theorem card_le_compileMaxCard {V : List Bool → Bool}
    (M : PolyTimeTM (fun z => [V z])) (k : M.tm.K) :
    @Fintype.card (M.tm.Γ k) (M.stkFin k) ≤ compileMaxCard M := by
  dsimp [compileMaxCard]
  exact @Finset.le_sup ℕ M.tm.K _ _ (@Finset.univ _ M.tm.kFin)
    (fun k' : M.tm.K => @Fintype.card (M.tm.Γ k') (M.stkFin k')) k
    (@Finset.mem_univ _ M.tm.kFin k)

private noncomputable def compileNSym {V : List Bool → Bool}
    (M : PolyTimeTM (fun z => [V z])) : ℕ :=
  1 + compileMaxCard M

private theorem compileNSym_ge_three {V : List Bool → Bool}
    (M : PolyTimeTM (fun z => [V z])) : 3 ≤ compileNSym M := by
  have hle := card_le_compileMaxCard M M.tm.k₀
  have hcard : @Fintype.card (M.tm.Γ M.tm.k₀) (M.stkFin M.tm.k₀) = 2 := by
    let _ := M.stkFin M.tm.k₀
    rw [Fintype.card_congr M.inEquiv, Fintype.card_bool]
  dsimp [compileNSym]
  omega

private noncomputable def compileSymOf {V : List Bool → Bool}
    (M : PolyTimeTM (fun z => [V z])) (k : M.tm.K) (a : M.tm.Γ k) : Fin (compileNSym M) :=
  if hk : k = M.tm.k₀ then
    if M.inEquiv (cast (congrArg M.tm.Γ hk) a) then
      ⟨2, by have := compileNSym_ge_three M; omega⟩
    else
      ⟨1, by have := compileNSym_ge_three M; omega⟩
  else
    letI := M.stkFin k
    ⟨1 + ((Fintype.equivFin (M.tm.Γ k)) a).val, by
      have h1 : ((Fintype.equivFin (M.tm.Γ k)) a).val < Fintype.card (M.tm.Γ k) :=
        ((Fintype.equivFin (M.tm.Γ k)) a).isLt
      have h2 := card_le_compileMaxCard M k
      dsimp [compileNSym]
      omega⟩

private theorem compileSymOf_ne_zero {V : List Bool → Bool}
    (M : PolyTimeTM (fun z => [V z])) (k : M.tm.K) (a : M.tm.Γ k) :
    (compileSymOf M k a).val ≠ 0 := by
  dsimp [compileSymOf]
  split_ifs <;> simp

private theorem compileSymOf_inj {V : List Bool → Bool}
    (M : PolyTimeTM (fun z => [V z])) (k : M.tm.K) :
    Function.Injective (compileSymOf M k) := by
  intro a b hab
  dsimp [compileSymOf] at hab
  by_cases hk : k = M.tm.k₀
  · subst hk
    simp only [↓reduceDIte, cast_eq] at hab
    have hin : M.inEquiv a = M.inEquiv b := by
      cases ha : M.inEquiv a <;> cases hb : M.inEquiv b <;> simp_all [Fin.ext_iff]
    exact M.inEquiv.injective hin
  · simp only [dif_neg hk] at hab
    let _ := M.stkFin k
    have hval : ((Fintype.equivFin (M.tm.Γ k)) a).val =
        ((Fintype.equivFin (M.tm.Γ k)) b).val := by
      have := congrArg Fin.val hab
      dsimp at this
      omega
    exact (Fintype.equivFin (M.tm.Γ k)).injective (Fin.ext hval)

private theorem compileSymOf_in_false {V : List Bool → Bool}
    (M : PolyTimeTM (fun z => [V z])) :
    compileSymOf M M.tm.k₀ (M.inEquiv.invFun false) =
      ⟨1, by have := compileNSym_ge_three M; omega⟩ := by
  simp [compileSymOf]

private theorem compileSymOf_in_true {V : List Bool → Bool}
    (M : PolyTimeTM (fun z => [V z])) :
    compileSymOf M M.tm.k₀ (M.inEquiv.invFun true) =
      ⟨2, by have := compileNSym_ge_three M; omega⟩ := by
  simp [compileSymOf]

private noncomputable def compileDecodeSym {V : List Bool → Bool}
    (M : PolyTimeTM (fun z => [V z])) (k : M.tm.K) (s : Fin (compileNSym M)) :
    Option (M.tm.Γ k) :=
  letI := M.stkFin k
  Finset.univ.toList.find? (fun a => compileSymOf M k a == s)

private theorem compileDecodeSym_zero {V : List Bool → Bool}
    (M : PolyTimeTM (fun z => [V z])) (k : M.tm.K) :
    compileDecodeSym M k ⟨0, by have := compileNSym_ge_three M; omega⟩ = none := by
  dsimp [compileDecodeSym]
  rw [List.find?_eq_none]
  intro a _
  simp only [beq_iff_eq]
  intro h
  exact compileSymOf_ne_zero M k a (congrArg Fin.val h)

private theorem compileDecodeSym_symOf {V : List Bool → Bool}
    (M : PolyTimeTM (fun z => [V z])) (k : M.tm.K) (a : M.tm.Γ k) :
    compileDecodeSym M k (compileSymOf M k a) = some a := by
  let _ := M.stkFin k
  cases h : compileDecodeSym M k (compileSymOf M k a) with
  | none =>
    dsimp [compileDecodeSym] at h
    rw [List.find?_eq_none] at h
    exact False.elim (h a (Finset.mem_toList.mpr (Finset.mem_univ a)) (by simp))
  | some b =>
    dsimp [compileDecodeSym] at h
    have hb : (compileSymOf M k b == compileSymOf M k a) = true :=
      (List.find?_eq_some_iff_getElem.mp h).1
    rw [beq_iff_eq] at hb
    rw [compileSymOf_inj M k hb]

@[instance_reducible]
private noncomputable def instFintypeMicroState (tm : Turing.FinTM2) :
    Fintype (MicroStateType tm) :=
  letI := tm.σFin
  inferInstance

private noncomputable def compileStateEquiv {V : List Bool → Bool}
    (M : PolyTimeTM (fun z => [V z])) :
    MicroStateType M.tm ≃ Fin (@Fintype.card (MicroStateType M.tm) (instFintypeMicroState M.tm)) :=
  letI := instFintypeMicroState M.tm
  Fintype.equivFin (MicroStateType M.tm)

/-- Compile any `PolyTimeTM (fun z => [V z])` into an atomic `MicroTM`. -/
noncomputable def compileFinTM2 {V : List Bool → Bool}
    (M : PolyTimeTM (fun z => [V z])) : MicroTM where
  nStk := @Fintype.card M.tm.K M.tm.kFin
  hnStk := @Fintype.card_pos M.tm.K M.tm.kFin ⟨M.tm.k₀⟩
  inIdx := compileStkEquiv M M.tm.k₀
  outIdx := compileStkEquiv M M.tm.k₁
  nSym := compileNSym M
  hnSym := compileNSym_ge_three M
  outTrueSym := compileSymOf M M.tm.k₁ (M.outEquiv.invFun true)
  nState := @Fintype.card (MicroStateType M.tm) (instFintypeMicroState M.tm)
  hnState := @Fintype.card_pos (MicroStateType M.tm) (instFintypeMicroState M.tm) ⟨none⟩
  initState :=
    compileStateEquiv M (some (⟨M.tm.m M.tm.main, mem_allStmts M.tm M.tm.main⟩, M.tm.initialState))
  haltState := compileStateEquiv M none
  readStk q :=
    match (compileStateEquiv M).symm q with
    | none => none
    | some (⟨stmt, _⟩, _) =>
      match stmt with
      | .peek k _ _ => some (compileStkEquiv M k)
      | .pop k _ _ => some (compileStkEquiv M k)
      | _ => none
  nextStateNoRead q :=
    match (compileStateEquiv M).symm q with
    | none => compileStateEquiv M none
    | some (⟨stmt, hstmt⟩, v) =>
      match stmt with
      | .push _ _ q' =>
        compileStateEquiv M (some (⟨q', mem_allStmts_of_mem_stmts₁ hstmt
          (Finset.mem_insert_of_mem Turing.TM2.stmts₁_self)⟩, v))
      | .peek _ _ _ => compileStateEquiv M none
      | .pop _ _ _ => compileStateEquiv M none
      | .load f q' =>
        compileStateEquiv M (some (⟨q', mem_allStmts_of_mem_stmts₁ hstmt
          (Finset.mem_insert_of_mem Turing.TM2.stmts₁_self)⟩, f v))
      | .branch c q₁ q₂ =>
        if c v then
          compileStateEquiv M (some (⟨q₁, mem_allStmts_of_mem_stmts₁ hstmt
            (Finset.mem_insert_of_mem (Finset.mem_union_left _ Turing.TM2.stmts₁_self))⟩, v))
        else
          compileStateEquiv M (some (⟨q₂, mem_allStmts_of_mem_stmts₁ hstmt
            (Finset.mem_insert_of_mem (Finset.mem_union_right _ Turing.TM2.stmts₁_self))⟩, v))
      | .goto f =>
        compileStateEquiv M (some (⟨M.tm.m (f v), mem_allStmts M.tm (f v)⟩, v))
      | .halt => compileStateEquiv M none
  nextStateRead q s :=
    match (compileStateEquiv M).symm q with
    | none => compileStateEquiv M none
    | some (⟨stmt, hstmt⟩, v) =>
      match stmt with
      | .peek k f q' =>
        compileStateEquiv M (some (⟨q', mem_allStmts_of_mem_stmts₁ hstmt
          (Finset.mem_insert_of_mem Turing.TM2.stmts₁_self)⟩, f v (compileDecodeSym M k s)))
      | .pop k f q' =>
        compileStateEquiv M (some (⟨q', mem_allStmts_of_mem_stmts₁ hstmt
          (Finset.mem_insert_of_mem Turing.TM2.stmts₁_self)⟩, f v (compileDecodeSym M k s)))
      | _ => compileStateEquiv M none
  stkOp q :=
    match (compileStateEquiv M).symm q with
    | none => none
    | some (⟨stmt, _⟩, v) =>
      match stmt with
      | .push k f _ => some (compileStkEquiv M k, some (compileSymOf M k (f v)))
      | .pop k _ _ => some (compileStkEquiv M k, none)
      | _ => none
  halt_fix_read := by simp
  halt_fix_next := by simp
  halt_fix_op := by simp
  push_nonzero := by
    intro q k s h
    cases hst : (compileStateEquiv M).symm q with
    | none => simp [hst] at h
    | some p =>
      rcases p with ⟨⟨stmt, hstmt⟩, v⟩
      rw [hst] at h
      cases stmt with
      | push k' f q' =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨_, hs⟩
        cases hs
        exact compileSymOf_ne_zero M k' (f v)
      | peek _ _ _ => simp at h
      | pop _ _ _ => simp at h
      | load _ _ => simp at h
      | branch _ _ _ => simp at h
      | goto _ => simp at h
      | halt => simp at h

/-- Number of micro-steps required to execute a single `Turing.TM2.Stmt`. -/
def stmtMicroSteps {K : Type*} {Γ : K → Type*} {Λ σ : Type*} :
    Turing.TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => 1 + stmtMicroSteps q
  | .peek _ _ q => 1 + stmtMicroSteps q
  | .pop _ _ q => 1 + stmtMicroSteps q
  | .load _ q => 1 + stmtMicroSteps q
  | .branch _ q₁ q₂ => 1 + max (stmtMicroSteps q₁) (stmtMicroSteps q₂)
  | .goto _ => 1
  | .halt => 1

/-- Uniform upper bound on micro-steps per macro-step of `M.tm`. -/
noncomputable def compileMacroBound {V : List Bool → Bool}
    (M : PolyTimeTM (fun z => [V z])) : ℕ :=
  letI := M.tm.ΛFin
  max 1 (Finset.univ.sup (fun l : M.tm.Λ => stmtMicroSteps (M.tm.m l)))

theorem one_le_compileMacroBound {V : List Bool → Bool}
    (M : PolyTimeTM (fun z => [V z])) : 1 ≤ compileMacroBound M :=
  le_max_left _ _

private theorem stmtMicroSteps_le_compileMacroBound {V : List Bool → Bool}
    (M : PolyTimeTM (fun z => [V z])) (l : M.tm.Λ) :
    stmtMicroSteps (M.tm.m l) ≤ compileMacroBound M := by
  dsimp [compileMacroBound]
  refine le_trans ?_ (le_max_right _ _)
  exact @Finset.le_sup ℕ M.tm.Λ _ _ (@Finset.univ _ M.tm.ΛFin)
    (fun l' : M.tm.Λ => stmtMicroSteps (M.tm.m l')) l (@Finset.mem_univ _ M.tm.ΛFin l)

private theorem compileFinTM2_readStk {V : List Bool → Bool}
    (M : PolyTimeTM (fun z => [V z]))
    (stmt : Turing.TM2.Stmt M.tm.Γ M.tm.Λ M.tm.σ) (hstmt : stmt ∈ allStmts M.tm)
    (v : M.tm.σ) :
    (compileFinTM2 M).readStk (compileStateEquiv M (some (⟨stmt, hstmt⟩, v))) =
      match stmt with
      | .peek k _ _ => some (compileStkEquiv M k)
      | .pop k _ _ => some (compileStkEquiv M k)
      | _ => none := by
  change (match (compileStateEquiv M).symm (compileStateEquiv M (some (⟨stmt, hstmt⟩, v))) with
    | none => none
    | some (⟨s, _⟩, _) => match s with
      | .peek k _ _ => some (compileStkEquiv M k)
      | .pop k _ _ => some (compileStkEquiv M k)
      | _ => none) = _
  rw [Equiv.symm_apply_apply]
  cases stmt <;> rfl

private theorem compileFinTM2_stkOp {V : List Bool → Bool}
    (M : PolyTimeTM (fun z => [V z]))
    (stmt : Turing.TM2.Stmt M.tm.Γ M.tm.Λ M.tm.σ) (hstmt : stmt ∈ allStmts M.tm)
    (v : M.tm.σ) :
    (compileFinTM2 M).stkOp (compileStateEquiv M (some (⟨stmt, hstmt⟩, v))) =
      match stmt with
      | .push k f _ => some (compileStkEquiv M k, some (compileSymOf M k (f v)))
      | .pop k _ _ => some (compileStkEquiv M k, none)
      | _ => none := by
  change (match (compileStateEquiv M).symm (compileStateEquiv M (some (⟨stmt, hstmt⟩, v))) with
    | none => none
    | some (⟨s, _⟩, w) => match s with
      | .push k f _ => some (compileStkEquiv M k, some (compileSymOf M k (f w)))
      | .pop k _ _ => some (compileStkEquiv M k, none)
      | _ => none) = _
  rw [Equiv.symm_apply_apply]
  cases stmt <;> rfl

private theorem compileFinTM2_nextStateNoRead {V : List Bool → Bool}
    (M : PolyTimeTM (fun z => [V z]))
    (stmt : Turing.TM2.Stmt M.tm.Γ M.tm.Λ M.tm.σ) (hstmt : stmt ∈ allStmts M.tm)
    (v : M.tm.σ) :
    (compileFinTM2 M).nextStateNoRead (compileStateEquiv M (some (⟨stmt, hstmt⟩, v))) =
      match stmt with
      | .push _ _ q' =>
        compileStateEquiv M (some (⟨q', mem_allStmts_of_mem_stmts₁ hstmt
          (Finset.mem_insert_of_mem Turing.TM2.stmts₁_self)⟩, v))
      | .peek _ _ _ => compileStateEquiv M none
      | .pop _ _ _ => compileStateEquiv M none
      | .load f q' =>
        compileStateEquiv M (some (⟨q', mem_allStmts_of_mem_stmts₁ hstmt
          (Finset.mem_insert_of_mem Turing.TM2.stmts₁_self)⟩, f v))
      | .branch c q₁ q₂ =>
        if c v then
          compileStateEquiv M (some (⟨q₁, mem_allStmts_of_mem_stmts₁ hstmt
            (Finset.mem_insert_of_mem (Finset.mem_union_left _ Turing.TM2.stmts₁_self))⟩, v))
        else
          compileStateEquiv M (some (⟨q₂, mem_allStmts_of_mem_stmts₁ hstmt
            (Finset.mem_insert_of_mem (Finset.mem_union_right _ Turing.TM2.stmts₁_self))⟩, v))
      | .goto f =>
        compileStateEquiv M (some (⟨M.tm.m (f v), mem_allStmts M.tm (f v)⟩, v))
      | .halt => compileStateEquiv M none := by
  change (match (compileStateEquiv M).symm (compileStateEquiv M (some (⟨stmt, hstmt⟩, v))) with
    | none => compileStateEquiv M none
    | some (⟨s, hs⟩, w) => match s with
      | .push _ _ q' =>
        compileStateEquiv M (some (⟨q', mem_allStmts_of_mem_stmts₁ hs
          (Finset.mem_insert_of_mem Turing.TM2.stmts₁_self)⟩, w))
      | .peek _ _ _ => compileStateEquiv M none
      | .pop _ _ _ => compileStateEquiv M none
      | .load f q' =>
        compileStateEquiv M (some (⟨q', mem_allStmts_of_mem_stmts₁ hs
          (Finset.mem_insert_of_mem Turing.TM2.stmts₁_self)⟩, f w))
      | .branch c q₁ q₂ =>
        if c w then
          compileStateEquiv M (some (⟨q₁, mem_allStmts_of_mem_stmts₁ hs
            (Finset.mem_insert_of_mem (Finset.mem_union_left _ Turing.TM2.stmts₁_self))⟩, w))
        else
          compileStateEquiv M (some (⟨q₂, mem_allStmts_of_mem_stmts₁ hs
            (Finset.mem_insert_of_mem (Finset.mem_union_right _ Turing.TM2.stmts₁_self))⟩, w))
      | .goto f =>
        compileStateEquiv M (some (⟨M.tm.m (f w), mem_allStmts M.tm (f w)⟩, w))
      | .halt => compileStateEquiv M none) = _
  rw [Equiv.symm_apply_apply]
  cases stmt with
  | branch c q₁ q₂ => cases c v <;> rfl
  | _ => rfl

private theorem compileFinTM2_nextStateRead {V : List Bool → Bool}
    (M : PolyTimeTM (fun z => [V z]))
    (stmt : Turing.TM2.Stmt M.tm.Γ M.tm.Λ M.tm.σ) (hstmt : stmt ∈ allStmts M.tm)
    (v : M.tm.σ) (s : Fin (compileFinTM2 M).nSym) :
    (compileFinTM2 M).nextStateRead (compileStateEquiv M (some (⟨stmt, hstmt⟩, v))) s =
      match stmt with
      | .peek k f q' =>
        compileStateEquiv M (some (⟨q', mem_allStmts_of_mem_stmts₁ hstmt
          (Finset.mem_insert_of_mem Turing.TM2.stmts₁_self)⟩, f v (compileDecodeSym M k s)))
      | .pop k f q' =>
        compileStateEquiv M (some (⟨q', mem_allStmts_of_mem_stmts₁ hstmt
          (Finset.mem_insert_of_mem Turing.TM2.stmts₁_self)⟩, f v (compileDecodeSym M k s)))
      | _ => compileStateEquiv M none := by
  change (match (compileStateEquiv M).symm (compileStateEquiv M (some (⟨stmt, hstmt⟩, v))) with
    | none => compileStateEquiv M none
    | some (⟨st, hst⟩, w) => match st with
      | .peek k f q' =>
        compileStateEquiv M (some (⟨q', mem_allStmts_of_mem_stmts₁ hst
          (Finset.mem_insert_of_mem Turing.TM2.stmts₁_self)⟩, f w (compileDecodeSym M k s)))
      | .pop k f q' =>
        compileStateEquiv M (some (⟨q', mem_allStmts_of_mem_stmts₁ hst
          (Finset.mem_insert_of_mem Turing.TM2.stmts₁_self)⟩, f w (compileDecodeSym M k s)))
      | _ => compileStateEquiv M none) = _
  rw [Equiv.symm_apply_apply]
  cases stmt <;> rfl

private def MicroCfgRel {V : List Bool → Bool} (M : PolyTimeTM (fun z => [V z]))
    (c : M.tm.Cfg) (mc : MicroCfg (compileFinTM2 M)) : Prop :=
  mc.state = (match c.l with
    | none => (compileFinTM2 M).haltState
    | some l => compileStateEquiv M (some (⟨M.tm.m l, mem_allStmts M.tm l⟩, c.var))) ∧
  ∀ k : M.tm.K, mc.stk (compileStkEquiv M k) = (c.stk k).map (compileSymOf M k)

private theorem microCfgRel_init {V : List Bool → Bool}
    (M : PolyTimeTM (fun z => [V z])) (z : List Bool) :
    MicroCfgRel M (Turing.initList M.tm (z.map M.inEquiv.invFun))
      ((compileFinTM2 M).init z) := by
  refine ⟨rfl, fun k => ?_⟩
  by_cases hk : k = M.tm.k₀
  · subst hk
    change (if compileStkEquiv M M.tm.k₀ = compileStkEquiv M M.tm.k₀ then _ else []) =
      (@dite (List (M.tm.Γ M.tm.k₀)) (M.tm.k₀ = M.tm.k₀) (M.tm.kDecidableEq _ _)
        (fun h => by rw [h]; exact z.map M.inEquiv.invFun) (fun _ => [])).map
        (compileSymOf M M.tm.k₀)
    simp only [↓reduceIte, ↓reduceDIte, eq_mpr_eq_cast, cast_eq, List.map_map]
    refine List.map_congr_left (fun b _ => ?_)
    cases b
    · exact (compileSymOf_in_false M).symm
    · exact (compileSymOf_in_true M).symm
  · have hkne : compileStkEquiv M k ≠ compileStkEquiv M M.tm.k₀ :=
      fun h => hk ((compileStkEquiv M).injective h)
    dsimp [Turing.initList, MicroTM.init]
    change (if compileStkEquiv M k = compileStkEquiv M M.tm.k₀ then _ else []) =
      (@dite (List (M.tm.Γ k)) (k = M.tm.k₀) (M.tm.kDecidableEq k M.tm.k₀) _ _).map _
    rw [dif_neg hk, if_neg hkne]
    exact List.map_nil.symm

private theorem decode_cellOf_zero {V : List Bool → Bool}
    (M : PolyTimeTM (fun z => [V z])) (mc : MicroCfg (compileFinTM2 M))
    (k : M.tm.K) (S : ∀ k', List (M.tm.Γ k'))
    (hstk : mc.stk (compileStkEquiv M k) = (S k).map (compileSymOf M k)) :
    compileDecodeSym M k ((compileFinTM2 M).cellOf mc (compileStkEquiv M k) 0) = (S k).head? := by
  dsimp [MicroTM.cellOf]
  rw [hstk]
  cases hSk : S k with
  | nil =>
    simp only [List.map_nil, List.head?_nil]
    exact compileDecodeSym_zero M k
  | cons a as =>
    simp only [List.map_cons, List.head?_cons]
    exact compileDecodeSym_symOf M k a

private theorem stmt_simulates {V : List Bool → Bool} (M : PolyTimeTM (fun z => [V z])) :
    ∀ (q : Turing.TM2.Stmt M.tm.Γ M.tm.Λ M.tm.σ) (hq : q ∈ allStmts M.tm)
      (v : M.tm.σ) (S : ∀ k, List (M.tm.Γ k)) (mc : MicroCfg (compileFinTM2 M)),
      mc.state = compileStateEquiv M (some (⟨q, hq⟩, v)) →
      (∀ k : M.tm.K, mc.stk (compileStkEquiv M k) = (S k).map (compileSymOf M k)) →
      ∃ t : ℕ, 1 ≤ t ∧ t ≤ stmtMicroSteps q ∧
        MicroCfgRel M (Turing.TM2.stepAux q v S) ((compileFinTM2 M).step^[t] mc)
  | .push k f q', hq, v, S, mc, hst, hstk => by
    let μ := compileFinTM2 M
    have hq' : q' ∈ allStmts M.tm :=
      mem_allStmts_of_mem_stmts₁ hq (Finset.mem_insert_of_mem Turing.TM2.stmts₁_self)
    have hstep_st : (μ.step mc).state = compileStateEquiv M (some (⟨q', hq'⟩, v)) := by
      dsimp [MicroTM.step]
      rw [hst, compileFinTM2_readStk, compileFinTM2_nextStateNoRead]
    have hstep_stk : ∀ j : M.tm.K,
        (μ.step mc).stk (compileStkEquiv M j) =
          (Function.update S k (f v :: S k) j).map (compileSymOf M j) := by
      intro j
      dsimp [MicroTM.step]
      rw [hst, compileFinTM2_stkOp]
      dsimp
      by_cases hj : j = k
      · subst hj
        exact (Function.update_self (compileStkEquiv M j : Fin μ.nStk) _ mc.stk).trans
          (by rw [hstk j, Function.update_self, List.map_cons]; rfl)
      · have hjne : (compileStkEquiv M j : Fin μ.nStk) ≠ compileStkEquiv M k :=
          fun h => hj ((compileStkEquiv M).injective h)
        exact (Function.update_of_ne hjne _ mc.stk).trans
          ((hstk j).trans (by rw [Function.update_of_ne hj]))
    obtain ⟨t, ht1, htle, hrel⟩ :=
      stmt_simulates M q' hq' v (Function.update S k (f v :: S k)) (μ.step mc) hstep_st hstep_stk
    refine ⟨t + 1, by omega, by dsimp [stmtMicroSteps]; omega, ?_⟩
    rw [Function.iterate_succ_apply]
    exact hrel
  | .peek k f q', hq, v, S, mc, hst, hstk => by
    let μ := compileFinTM2 M
    have hq' : q' ∈ allStmts M.tm :=
      mem_allStmts_of_mem_stmts₁ hq (Finset.mem_insert_of_mem Turing.TM2.stmts₁_self)
    have hdec := decode_cellOf_zero M mc k S (hstk k)
    have hstep_st : (μ.step mc).state =
        compileStateEquiv M (some (⟨q', hq'⟩, f v (S k).head?)) := by
      dsimp [MicroTM.step]
      rw [hst, compileFinTM2_readStk]
      dsimp
      rw [compileFinTM2_nextStateRead]
      dsimp
      rw [hdec]
    have hstep_stk : ∀ j : M.tm.K,
        (μ.step mc).stk (compileStkEquiv M j) = (S j).map (compileSymOf M j) := by
      intro j
      dsimp [MicroTM.step]
      rw [hst, compileFinTM2_stkOp]
      exact hstk j
    obtain ⟨t, ht1, htle, hrel⟩ :=
      stmt_simulates M q' hq' (f v (S k).head?) S (μ.step mc) hstep_st hstep_stk
    refine ⟨t + 1, by omega, by dsimp [stmtMicroSteps]; omega, ?_⟩
    rw [Function.iterate_succ_apply]
    exact hrel
  | .pop k f q', hq, v, S, mc, hst, hstk => by
    let μ := compileFinTM2 M
    have hq' : q' ∈ allStmts M.tm :=
      mem_allStmts_of_mem_stmts₁ hq (Finset.mem_insert_of_mem Turing.TM2.stmts₁_self)
    have hdec := decode_cellOf_zero M mc k S (hstk k)
    have hstep_st : (μ.step mc).state =
        compileStateEquiv M (some (⟨q', hq'⟩, f v (S k).head?)) := by
      dsimp [MicroTM.step]
      rw [hst, compileFinTM2_readStk]
      dsimp
      rw [compileFinTM2_nextStateRead]
      dsimp
      rw [hdec]
    have hstep_stk : ∀ j : M.tm.K,
        (μ.step mc).stk (compileStkEquiv M j) =
          (Function.update S k (S k).tail j).map (compileSymOf M j) := by
      intro j
      dsimp [MicroTM.step]
      rw [hst, compileFinTM2_stkOp]
      dsimp
      by_cases hj : j = k
      · subst hj
        exact (Function.update_self (compileStkEquiv M j : Fin μ.nStk) _ mc.stk).trans
          (by rw [hstk j, Function.update_self]; exact List.map_tail.symm)
      · have hjne : (compileStkEquiv M j : Fin μ.nStk) ≠ compileStkEquiv M k :=
          fun h => hj ((compileStkEquiv M).injective h)
        exact (Function.update_of_ne hjne _ mc.stk).trans
          ((hstk j).trans (by rw [Function.update_of_ne hj]))
    obtain ⟨t, ht1, htle, hrel⟩ :=
      stmt_simulates M q' hq' (f v (S k).head?) (Function.update S k (S k).tail)
        (μ.step mc) hstep_st hstep_stk
    refine ⟨t + 1, by omega, by dsimp [stmtMicroSteps]; omega, ?_⟩
    rw [Function.iterate_succ_apply]
    exact hrel
  | .load f q', hq, v, S, mc, hst, hstk => by
    let μ := compileFinTM2 M
    have hq' : q' ∈ allStmts M.tm :=
      mem_allStmts_of_mem_stmts₁ hq (Finset.mem_insert_of_mem Turing.TM2.stmts₁_self)
    have hstep_st : (μ.step mc).state = compileStateEquiv M (some (⟨q', hq'⟩, f v)) := by
      dsimp [MicroTM.step]
      rw [hst, compileFinTM2_readStk, compileFinTM2_nextStateNoRead]
    have hstep_stk : ∀ j : M.tm.K,
        (μ.step mc).stk (compileStkEquiv M j) = (S j).map (compileSymOf M j) := by
      intro j
      dsimp [MicroTM.step]
      rw [hst, compileFinTM2_stkOp]
      exact hstk j
    obtain ⟨t, ht1, htle, hrel⟩ :=
      stmt_simulates M q' hq' (f v) S (μ.step mc) hstep_st hstep_stk
    refine ⟨t + 1, by omega, by dsimp [stmtMicroSteps]; omega, ?_⟩
    rw [Function.iterate_succ_apply]
    exact hrel
  | .branch c q₁ q₂, hq, v, S, mc, hst, hstk => by
    let μ := compileFinTM2 M
    have hq₁ : q₁ ∈ allStmts M.tm :=
      mem_allStmts_of_mem_stmts₁ hq
        (Finset.mem_insert_of_mem (Finset.mem_union_left _ Turing.TM2.stmts₁_self))
    have hq₂ : q₂ ∈ allStmts M.tm :=
      mem_allStmts_of_mem_stmts₁ hq
        (Finset.mem_insert_of_mem (Finset.mem_union_right _ Turing.TM2.stmts₁_self))
    have hstep_stk : ∀ j : M.tm.K,
        (μ.step mc).stk (compileStkEquiv M j) = (S j).map (compileSymOf M j) := by
      intro j
      dsimp [MicroTM.step]
      rw [hst, compileFinTM2_stkOp]
      exact hstk j
    cases hcv : c v
    · have hstep_st : (μ.step mc).state = compileStateEquiv M (some (⟨q₂, hq₂⟩, v)) := by
        dsimp [MicroTM.step]
        rw [hst, compileFinTM2_readStk, compileFinTM2_nextStateNoRead]
        simp only [hcv, Bool.false_eq_true, ↓reduceIte]
        rfl
      obtain ⟨t, ht1, htle, hrel⟩ :=
        stmt_simulates M q₂ hq₂ v S (μ.step mc) hstep_st hstep_stk
      refine ⟨t + 1, by omega, by dsimp [stmtMicroSteps]; omega, ?_⟩
      rw [Function.iterate_succ_apply]
      simpa [Turing.TM2.stepAux, hcv] using hrel
    · have hstep_st : (μ.step mc).state = compileStateEquiv M (some (⟨q₁, hq₁⟩, v)) := by
        dsimp [MicroTM.step]
        rw [hst, compileFinTM2_readStk, compileFinTM2_nextStateNoRead]
        simp only [hcv, ↓reduceIte]
        rfl
      obtain ⟨t, ht1, htle, hrel⟩ :=
        stmt_simulates M q₁ hq₁ v S (μ.step mc) hstep_st hstep_stk
      refine ⟨t + 1, by omega, by dsimp [stmtMicroSteps]; omega, ?_⟩
      rw [Function.iterate_succ_apply]
      simpa [Turing.TM2.stepAux, hcv] using hrel
  | .goto f, hq, v, S, mc, hst, hstk => by
    let μ := compileFinTM2 M
    refine ⟨1, le_rfl, le_rfl, ?_⟩
    rw [Function.iterate_one]
    refine ⟨?_, ?_⟩
    · dsimp [MicroTM.step, Turing.TM2.stepAux]
      rw [hst, compileFinTM2_readStk, compileFinTM2_nextStateNoRead]
    · intro j
      dsimp [MicroTM.step, Turing.TM2.stepAux]
      rw [hst, compileFinTM2_stkOp]
      exact hstk j
  | .halt, hq, v, S, mc, hst, hstk => by
    let μ := compileFinTM2 M
    refine ⟨1, le_rfl, le_rfl, ?_⟩
    rw [Function.iterate_one]
    refine ⟨?_, ?_⟩
    · dsimp [MicroTM.step, Turing.TM2.stepAux]
      rw [hst, compileFinTM2_readStk, compileFinTM2_nextStateNoRead]
      rfl
    · intro j
      dsimp [MicroTM.step, Turing.TM2.stepAux]
      rw [hst, compileFinTM2_stkOp]
      exact hstk j

private theorem iterate_flip_bind_none' {α : Type*} (f : α → Option α) :
    ∀ n : ℕ, (flip bind f)^[n] none = none
  | 0 => rfl
  | n + 1 => by
    rw [Function.iterate_succ_apply]
    exact iterate_flip_bind_none' f n

private theorem steps_simulates {V : List Bool → Bool} (M : PolyTimeTM (fun z => [V z])) :
    ∀ (n : ℕ) (c₁ c₂ : M.tm.Cfg) (mc₁ : MicroCfg (compileFinTM2 M)),
      (flip bind M.tm.step)^[n] (some c₁) = some c₂ →
      MicroCfgRel M c₁ mc₁ →
      ∃ t : ℕ, t ≤ n * compileMacroBound M ∧
        MicroCfgRel M c₂ ((compileFinTM2 M).step^[t] mc₁)
  | 0, c₁, c₂, mc₁, heval, hrel => by
    simp only [Function.iterate_zero_apply, Option.some.injEq] at heval
    subst heval
    exact ⟨0, by simp, hrel⟩
  | n + 1, c₁, c₂, mc₁, heval, hrel => by
    rw [Function.iterate_succ_apply] at heval
    change (flip bind M.tm.step)^[n] (M.tm.step c₁) = some c₂ at heval
    cases hstep : M.tm.step c₁ with
    | none =>
      rw [hstep, iterate_flip_bind_none'] at heval
      cases heval
    | some cmid =>
      rw [hstep] at heval
      cases hl : c₁.l with
      | none =>
        have hc₁ : c₁ = ⟨none, c₁.var, c₁.stk⟩ := by
          cases c₁; simp only at hl; subst hl; rfl
        change Turing.TM2.step M.tm.m c₁ = some cmid at hstep
        rw [hc₁, Turing.TM2.step] at hstep
        cases hstep
      | some l =>
        have hcmid : cmid = Turing.TM2.stepAux (M.tm.m l) c₁.var c₁.stk := by
          have hc₁ : c₁ = ⟨some l, c₁.var, c₁.stk⟩ := by
            cases c₁; simp only at hl; subst hl; rfl
          change Turing.TM2.step M.tm.m c₁ = some cmid at hstep
          rw [hc₁, Turing.TM2.step] at hstep
          exact (Option.some.inj hstep).symm
        have hmc₁_st : mc₁.state =
            compileStateEquiv M (some (⟨M.tm.m l, mem_allStmts M.tm l⟩, c₁.var)) := by
          simpa [hl] using hrel.1
        obtain ⟨t₁, _, ht₁_le, hrel_mid⟩ :=
          stmt_simulates M (M.tm.m l) (mem_allStmts M.tm l) c₁.var c₁.stk mc₁ hmc₁_st hrel.2
        rw [← hcmid] at hrel_mid
        obtain ⟨t₂, ht₂_le, hrel_end⟩ :=
          steps_simulates M n cmid c₂ ((compileFinTM2 M).step^[t₁] mc₁) heval hrel_mid
        refine ⟨t₂ + t₁, ?_, ?_⟩
        · have hl_bound : stmtMicroSteps (M.tm.m l) ≤ compileMacroBound M :=
            stmtMicroSteps_le_compileMacroBound M l
          rw [Nat.succ_mul]
          omega
        · rw [Function.iterate_add_apply]
          exact hrel_end

/-- Exact simulation of any `PolyTimeTM (fun z => [V z])` by its compiled `MicroTM`. -/
theorem compileFinTM2_simulates {V : List Bool → Bool}
    (M : PolyTimeTM (fun z => [V z])) (z : List Bool) (T' : ℕ)
    (hT' : compileMacroBound M * M.time.eval z.length + 1 ≤ T') :
    let μ := compileFinTM2 M
    (μ.step^[T'] (μ.init z)).state = μ.haltState ∧
      (μ.cellOf (μ.step^[T'] (μ.init z)) μ.outIdx 0 = μ.outTrueSym ↔ V z = true) := by
  intro μ
  obtain ⟨⟨steps, heval⟩, hle⟩ := M.outputs z
  have heval' : (flip bind M.tm.step)^[steps]
      (some (Turing.initList M.tm (z.map M.inEquiv.invFun))) =
      some (Turing.haltList M.tm ([M.outEquiv.invFun (V z)])) := by
    simpa using heval
  obtain ⟨T₀, hT₀_le, hrel⟩ :=
    steps_simulates M steps _ _ (μ.init z) heval' (microCfgRel_init M z)
  have hT₀_lt : T₀ ≤ T' := by
    have hmul : steps * compileMacroBound M ≤ M.time.eval z.length * compileMacroBound M :=
      Nat.mul_le_mul_right _ hle
    have hcomm : compileMacroBound M * M.time.eval z.length =
        M.time.eval z.length * compileMacroBound M := Nat.mul_comm _ _
    omega
  have hhalt₀ : (μ.step^[T₀] (μ.init z)).state = μ.haltState := by
    simpa [Turing.haltList] using hrel.1
  have hfreeze : μ.step^[T'] (μ.init z) = μ.step^[T₀] (μ.init z) := by
    have hsub : T' = (T' - T₀) + T₀ := (Nat.sub_add_cancel hT₀_lt).symm
    conv_lhs => rw [hsub, Function.iterate_add_apply]
    exact μ.iterate_step_halt hhalt₀ (T' - T₀)
  rw [hfreeze]
  refine ⟨hhalt₀, ?_⟩
  have hout_stk : (μ.step^[T₀] (μ.init z)).stk μ.outIdx =
      [compileSymOf M M.tm.k₁ (M.outEquiv.invFun (V z))] := by
    have h := hrel.2 M.tm.k₁
    change (μ.step^[T₀] (μ.init z)).stk (compileStkEquiv M M.tm.k₁) = _
    simpa [Turing.haltList] using h
  have hcell : μ.cellOf (μ.step^[T₀] (μ.init z)) μ.outIdx 0 =
      compileSymOf M M.tm.k₁ (M.outEquiv.invFun (V z)) := by
    dsimp [MicroTM.cellOf]
    rw [hout_stk]
    rfl
  rw [hcell]
  change compileSymOf M M.tm.k₁ (M.outEquiv.invFun (V z)) =
      compileSymOf M M.tm.k₁ (M.outEquiv.invFun true) ↔ V z = true
  constructor
  · intro h
    exact M.outEquiv.symm.injective (compileSymOf_inj M M.tm.k₁ h)
  · intro h
    rw [h]

end CompileFinTM2

end ComplexityFMCInclusion
