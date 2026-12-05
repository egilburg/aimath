import BoundedCodeFactors.BinaryExtension
import BoundedCodeFactors.PolyTimeFourLetterBase

/-!
# Binary Polynomial-Time Decidability Part 1: Functional & TM2 Binary Decoder

This module provides the binary-to-four-letter decoding layer for polynomial-time decidability
of `binaryCode = hMap4 '' fourLetterCode`:
1. **Functional 4-word binary decoder (`decodeHMap4`, `decBinary`):**
   - `decodeHMap4Aux`, `decodeHMap4`, `decodeHMap4_iff`, `decodeHMap4_length_le`
   - `decBinary`, `decBinary_iff`
2. **Lifted binary machine types (`BinStkId`, `BinStkAlpha`, `BinReg`, `BinProg`, `BinState`):**
   - Zero-cast stack embedding `binToK : SrcStkId → BinStkId := Sum.inr`
   - Register lens `(binGetReg, binSetReg)` with lens laws and `binToK_injective`
3. **TM2 binary decoder program & linear-time specification (`decodeHMap4Prog`, `decodeHMap4Prog_spec`):**
   - Decodes `.inl ()` in `O(|w|)` steps onto `.inr (.inr .src)` via `.inr (.inr .srcAux)`,
     setting `flagHMap`, clearing `.inl ()` and `.inr (.inr .srcAux)` (and `.inr (.inr .src)` on
     invalid inputs), framing all other stacks via `StkEqOutside`, and preserving `s'.var.src`.
-/

set_option autoImplicit false

namespace BoundedCodeFactors

open Turing BoundedCodeFactors.WordBasis BoundedCodeFactors.WordMorphism

section FunctionalBinaryDecoder

/-- Run-length 3-state DFA decoding of `hMap4 : List A4 → List Bin`. -/
def decodeHMap4Aux : Fin 3 → List A4 → List Bin → Option (List A4)
  | 0, acc, [] => some acc.reverse
  | _, _, [] => none
  | ones, acc, false :: rest =>
      let x : A4 := match ones.val with
        | 0 => .test false
        | 1 => .test true
        | _ => .sep
      decodeHMap4Aux 0 (x :: acc) rest
  | ones, acc, true :: rest =>
      if ones == 2 then
        decodeHMap4Aux 0 (.tag :: acc) rest
      else
        decodeHMap4Aux ⟨(ones.val + 1) % 3, Nat.mod_lt _ (by omega)⟩ acc rest

/-- Deterministic linear-time inverse to `hMap4`. -/
def decodeHMap4 (w : List Bin) : Option (List A4) :=
  decodeHMap4Aux 0 [] w

private theorem decodeHMap4Aux_sound :
    ∀ (w : List Bin) (k : Fin 3) (acc u : List A4),
      decodeHMap4Aux k acc w = some u →
      hMap4 acc.reverse ++ List.replicate k.val true ++ w = hMap4 u := by
  intro w
  induction w with
  | nil =>
    intro k acc u h
    fin_cases k <;> simp [decodeHMap4Aux] at h
    subst h
    simp
  | cons b rest ih =>
    intro k acc u h
    cases b with
    | false =>
      fin_cases k <;> simp only [decodeHMap4Aux] at h <;>
      · have ih' := ih 0 _ u h
        simp only [Fin.val_zero, List.replicate_zero, List.append_nil, List.reverse_cons,
          hMap4_append, hMap4_cons, hMap4_nil] at ih'
        simpa [hDict4, List.append_assoc] using ih'
    | true =>
      fin_cases k <;> simp only [decodeHMap4Aux] at h
      case _ =>
        have ih' := ih 1 acc u h
        simpa [List.replicate_succ, List.append_assoc] using ih'
      case _ =>
        have ih' := ih 2 acc u h
        simpa [List.replicate_succ, List.append_assoc] using ih'
      case _ =>
        have ih' := ih 0 (.tag :: acc) u h
        simp only [Fin.val_zero, List.replicate_zero, List.append_nil, List.reverse_cons,
          hMap4_append, hMap4_cons, hMap4_nil] at ih'
        simpa [hDict4, List.append_assoc] using ih'

private theorem decodeHMap4Aux_hDict4 (x : A4) (acc : List A4) (r : List Bin) :
    decodeHMap4Aux 0 acc (hDict4 x ++ r) = decodeHMap4Aux 0 (x :: acc) r := by
  cases x with
  | test b => cases b <;> rfl
  | sep => rfl
  | tag => rfl

private theorem decodeHMap4Aux_hMap4 (u acc : List A4) (r : List Bin) :
    decodeHMap4Aux 0 acc (hMap4 u ++ r) = decodeHMap4Aux 0 (u.reverse ++ acc) r := by
  induction u generalizing acc with
  | nil => simp [hMap4_nil]
  | cons x xs ih =>
    rw [hMap4_cons, List.append_assoc, decodeHMap4Aux_hDict4, ih]
    simp [List.append_assoc]

/-- Exact correctness of `decodeHMap4` as the inverse of `hMap4`. -/
theorem decodeHMap4_iff (w : List Bin) (u : List A4) :
    decodeHMap4 w = some u ↔ hMap4 u = w := by
  constructor
  · intro h
    have hs := decodeHMap4Aux_sound w 0 [] u h
    simpa [hMap4_nil] using hs.symm
  · intro h
    subst h
    unfold decodeHMap4
    have hm := decodeHMap4Aux_hMap4 u [] []
    simp only [List.append_nil] at hm
    rw [hm]
    simp [decodeHMap4Aux]

private theorem length_le_hMap4_length (u : List A4) : u.length ≤ (hMap4 u).length := by
  induction u with
  | nil => simp [hMap4_nil]
  | cons x xs ih =>
    rw [hMap4_cons, List.length_cons, List.length_append]
    have hpos : 1 ≤ (hDict4 x).length := by
      cases x with
      | test b => cases b <;> simp [hDict4]
      | sep => simp [hDict4]
      | tag => simp [hDict4]
    omega

/-- Decoded source length never exceeds binary input length. -/
theorem decodeHMap4_length_le {w : List Bin} {u : List A4} (h : decodeHMap4 w = some u) :
    u.length ≤ w.length := by
  have hw := (decodeHMap4_iff w u).mp h
  rw [← hw]
  exact length_le_hMap4_length u

/-- Executable binary decider for `binaryCode = hMap4 '' fourLetterCode`. -/
def decBinary (w : List Bin) : Bool :=
  match decodeHMap4 w with
  | none => false
  | some u => decFourLetter u

/-- Soundness and completeness of `decBinary` for `binaryCode`. -/
theorem decBinary_iff (w : List Bin) : decBinary w = true ↔ w ∈ binaryCode := by
  unfold decBinary binaryCode
  cases hdec : decodeHMap4 w with
  | none =>
    simp only [Bool.false_eq_true, false_iff]
    rintro ⟨u, _, hu⟩
    have hsome := (decodeHMap4_iff w u).mpr hu
    rw [hdec] at hsome
    cases hsome
  | some u =>
    have hu : hMap4 u = w := (decodeHMap4_iff w u).mp hdec
    rw [decFourLetter_iff u]
    constructor
    · intro hmem
      exact ⟨u, hmem, hu⟩
    · rintro ⟨u', hu'mem, hu'eq⟩
      have heq : u' = u := hMap4_injective (hu'eq.trans hu.symm)
      subst heq
      exact hu'mem

end FunctionalBinaryDecoder

section BinaryMachineTypes

/-- Stack identifiers of the lifted binary `FinTM2`: `.inl ()` is the binary input stack,
and `.inr k` embeds all source stacks `k : SrcStkId`. -/
abbrev BinStkId : Type := Unit ⊕ SrcStkId

/-- Stack alphabet `Γ : BinStkId → Type`. Note `BinStkAlpha ∘ Sum.inr` is definitionally `SrcStkAlpha`. -/
abbrev BinStkAlpha : BinStkId → Type
  | .inl () => Bin
  | .inr k => SrcStkAlpha k

instance instFintypeBinStkAlpha : ∀ k : BinStkId, Fintype (BinStkAlpha k)
  | .inl () => inferInstanceAs (Fintype Bool)
  | .inr k => instFintypeSrcStkAlpha k

instance instDecidableEqBinStkAlpha : ∀ k : BinStkId, DecidableEq (BinStkAlpha k)
  | .inl () => inferInstanceAs (DecidableEq Bool)
  | .inr k => instDecidableEqSrcStkAlpha k

/-- Finite register memory for the binary `FinTM2`, extending `SrcReg` with DFA state and HMap flag. -/
structure BinReg : Type where
  src      : SrcReg := default
  dfa      : Fin 3 := 0
  flagHMap : Bool := false
  deriving DecidableEq, Repr, Inhabited

private def binRegEquiv : BinReg ≃ SrcReg × Fin 3 × Bool where
  toFun r := (r.src, r.dfa, r.flagHMap)
  invFun x := ⟨x.1, x.2.1, x.2.2⟩
  left_inv r := by cases r; rfl
  right_inv x := by rcases x with ⟨a, b, c⟩; rfl

instance : Fintype BinReg :=
  Fintype.ofEquiv _ binRegEquiv.symm

abbrev BinAct := Act BinStkId BinStkAlpha BinReg
abbrev BinProg := Prog BinStkId BinStkAlpha BinReg
abbrev BinState := TMState BinStkId BinStkAlpha BinReg

/-- Stack embedding from `SrcStkId` into `BinStkId`. -/
def binToK : SrcStkId → BinStkId := Sum.inr

/-- Register lens getter from `BinReg` to `SrcReg`. -/
def binGetReg (r : BinReg) : SrcReg := r.src

/-- Register lens setter from `BinReg` and `SrcReg` to `BinReg`. -/
def binSetReg (r : BinReg) (s : SrcReg) : BinReg := { r with src := s }

theorem binToK_injective : Function.Injective binToK := Sum.inr_injective

theorem binGetReg_set (r : BinReg) (s : SrcReg) : binGetReg (binSetReg r s) = s := rfl

theorem binSetReg_get (r : BinReg) : binSetReg r (binGetReg r) = r := by
  cases r; rfl

theorem binSetReg_set (r : BinReg) (s₁ s₂ : SrcReg) :
    binSetReg (binSetReg r s₁) s₂ = binSetReg r s₂ := rfl

end BinaryMachineTypes

section BinaryDecodeProg

private def popInp (f : BinReg → Option Bin → BinReg) : BinAct :=
  .pop (.inl ()) f

private def pushSrcAux (f : BinReg → A4) : BinAct :=
  .push (.inr (.inr .srcAux)) f

private def binLiftProg (p : SrcProg) : BinProg :=
  @Prog.lift SrcStkId BinStkId BinStkAlpha SrcReg BinReg binToK binGetReg binSetReg p

/-- Decode binary bits from `.inl ()` in reverse onto `.inr (.inr .srcAux)`, then reverse onto
`.inr (.inr .src)` if `dfa == 0` (setting `flagHMap := true`), or clear `.inr (.inr .srcAux)` and
`.inr (.inr .src)` otherwise (setting `flagHMap := false`). -/
def decodeHMap4Prog : BinProg :=
  .seq (.act (.load fun r => { r with dfa := 0, flagHMap := true }))
    (.seq (.act (popInp fun r x => { r with src := { r.src with curBool := x } }))
      (.seq (.while (fun r => r.src.curBool.isSome)
              (.act (.seq (.ite (fun r => r.src.curBool == some true)
                      (.ite (fun r => r.dfa == 2)
                        (.seq (pushSrcAux fun _ => .tag)
                          (.load fun r => { r with dfa := 0 }))
                        (.load fun r =>
                          { r with dfa := ⟨(r.dfa.val + 1) % 3, Nat.mod_lt _ (by omega)⟩ }))
                      (.seq (pushSrcAux fun r =>
                              match r.dfa.val with
                              | 0 => .test false
                              | 1 => .test true
                              | _ => .sep)
                        (.load fun r => { r with dfa := 0 })))
                (popInp fun r x => { r with src := { r.src with curBool := x } }))))
        (.ite (fun r => r.dfa == 0)
          (.seq (binLiftProg (moveRevA .srcAux .src))
            (.act (.load fun r => { r with flagHMap := true })))
          (.seq (binLiftProg (clearA .srcAux))
            (.seq (binLiftProg (clearA .src))
              (.act (.load fun r => { r with flagHMap := false })))))))

private def nextDfa4 (d : Fin 3) : Fin 3 :=
  ⟨(d.val + 1) % 3, Nat.mod_lt _ (by omega)⟩

private def decodeHMap4Char (d : Fin 3) : A4 :=
  match d.val with
  | 0 => .test false
  | 1 => .test true
  | _ => .sep

private theorem decodeHMap4Aux_nil_ne_zero (d : Fin 3) (hd : d ≠ 0) (acc : List A4) :
    decodeHMap4Aux d acc [] = none := by
  fin_cases d
  · exact absurd rfl hd
  all_goals rfl

private theorem decodeHMap4Aux_step (d : Fin 3) (acc : List A4) (b : Bool) (rest : List Bin) :
    decodeHMap4Aux d acc (b :: rest) =
      match b with
      | true =>
        if d == 2 then decodeHMap4Aux 0 (.tag :: acc) rest
        else decodeHMap4Aux (nextDfa4 d) acc rest
      | false => decodeHMap4Aux 0 (decodeHMap4Char d :: acc) rest := by
  fin_cases d <;> cases b <;> rfl

private theorem head?_toList_append_tail {α : Type*} (l : List α) :
    l.head?.toList ++ l.tail = l := by
  cases l <;> rfl

private theorem step_decodeHMap4_eval (s : BinState) (b : Bool) (hb : s.var.src.curBool = some b) :
    ((Act.seq (.ite (fun r => r.src.curBool == some true)
        (.ite (fun r => r.dfa == 2)
          (.seq (pushSrcAux fun _ => .tag)
            (.load fun r => { r with dfa := 0 }))
          (.load fun r =>
            { r with dfa := ⟨(r.dfa.val + 1) % 3, Nat.mod_lt _ (by omega)⟩ }))
        (.seq (pushSrcAux fun r =>
                match r.dfa.val with
                | 0 => .test false
                | 1 => .test true
                | _ => .sep)
          (.load fun r => { r with dfa := 0 })))
      (popInp fun r x => { r with src := { r.src with curBool := x } })).eval s) =
    match b with
    | true =>
      if s.var.dfa == 2 then
        ⟨{ s.var with dfa := 0, src := { s.var.src with curBool := (s.stk (.inl ())).head? } },
          Function.update
            (Function.update s.stk (.inr (.inr .srcAux)) (.tag :: s.stk (.inr (.inr .srcAux))))
            (.inl ()) (s.stk (.inl ())).tail⟩
      else
        ⟨{ s.var with dfa := nextDfa4 s.var.dfa, src := { s.var.src with curBool := (s.stk (.inl ())).head? } },
          Function.update s.stk (.inl ()) (s.stk (.inl ())).tail⟩
    | false =>
      ⟨{ s.var with dfa := 0, src := { s.var.src with curBool := (s.stk (.inl ())).head? } },
        Function.update
          (Function.update s.stk (.inr (.inr .srcAux))
            (decodeHMap4Char s.var.dfa :: s.stk (.inr (.inr .srcAux))))
          (.inl ()) (s.stk (.inl ())).tail⟩ := by
  cases b
  · simp [Act.eval, hb, pushSrcAux, popInp, decodeHMap4Char]
  · by_cases h2 : s.var.dfa == 2
    · simp [Act.eval, hb, h2, pushSrcAux, popInp]
    · simp [Act.eval, hb, h2, popInp, nextDfa4]

private def binMoveRevASrcAuxToSrc_spec :
    Spec (binLiftProg (moveRevA .srcAux .src))
      (fun _ => True)
      (fun s s' =>
        s'.stk (.inr (.inr .srcAux)) = [] ∧
        s'.stk (.inr (.inr .src)) =
          (s.stk (.inr (.inr .srcAux))).reverse ++ s.stk (.inr (.inr .src)) ∧
        StkEqOutside {.inr (.inr .srcAux), .inr (.inr .src)} s s' ∧
        s'.var.src = { s.var.src with curA4 := none } ∧
        s'.var.dfa = s.var.dfa ∧
        s'.var.flagHMap = s.var.flagHMap)
      (fun s => 2 + 3 * (s.stk (.inr (.inr .srcAux))).length) := by
  refine Spec.weaken
    (@Spec.lift SrcStkId BinStkId _ _ BinStkAlpha SrcReg BinReg
      binToK binGetReg binSetReg binToK_injective binGetReg_set binSetReg_get binSetReg_set
      (moveRevA .srcAux .src) _ _ _ (moveRevA_spec .srcAux .src (by decide)))
    (fun _ _ => trivial) ?_ (fun _ _ => le_rfl)
  rintro s s' _ ⟨⟨haux, hsrc, hout, hvar⟩, hunt, hvar_lens⟩
  refine ⟨haux, hsrc, ?_, hvar, ?_, ?_⟩
  · intro k hk
    cases k with
    | inl u =>
      cases u
      exact hunt (.inl ()) (fun _ h => by cases h)
    | inr ks =>
      have hks : ks ∉ ({.inr .srcAux, .inr .src} : Finset SrcStkId) := by
        intro hmem
        apply hk
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
        rcases hmem with rfl | rfl <;> simp
      exact hout.apply hks
  · rw [hvar_lens]; rfl
  · rw [hvar_lens]; rfl

private def binClearA_spec (kA : SrcA4Stk) :
    Spec (binLiftProg (clearA kA))
      (fun _ => True)
      (fun s s' =>
        s'.stk (.inr (.inr kA)) = [] ∧
        StkEqOutside {.inr (.inr kA)} s s' ∧
        s'.var.src = { s.var.src with curA4 := none } ∧
        s'.var.dfa = s.var.dfa ∧
        s'.var.flagHMap = s.var.flagHMap)
      (fun s => 2 + 2 * (s.stk (.inr (.inr kA))).length) := by
  refine Spec.weaken
    (@Spec.lift SrcStkId BinStkId _ _ BinStkAlpha SrcReg BinReg
      binToK binGetReg binSetReg binToK_injective binGetReg_set binSetReg_get binSetReg_set
      (clearA kA) _ _ _ (clearA_spec kA))
    (fun _ _ => trivial) ?_ (fun _ _ => le_rfl)
  rintro s s' _ ⟨⟨hkA, hout, hvar⟩, hunt, hvar_lens⟩
  refine ⟨hkA, ?_, hvar, ?_, ?_⟩
  · intro k hk
    cases k with
    | inl u =>
      cases u
      exact hunt (.inl ()) (fun _ h => by cases h)
    | inr ks =>
      have hks : ks ∉ ({.inr kA} : Finset SrcStkId) := by
        intro hmem
        apply hk
        simp only [Finset.mem_singleton] at hmem ⊢
        subst hmem
        rfl
      exact hout.apply hks
  · rw [hvar_lens]; rfl
  · rw [hvar_lens]; rfl

/-- Full specification for `decodeHMap4Prog` without initial `curBool`/`curA4` constraints. -/
def decodeHMap4Prog_spec_full :
    Spec decodeHMap4Prog
      (fun s => s.stk (.inr (.inr .src)) = [] ∧ s.stk (.inr (.inr .srcAux)) = [])
      (fun s s' =>
        s'.stk (.inl ()) = [] ∧
        s'.stk (.inr (.inr .srcAux)) = [] ∧
        StkEqOutside {.inl (), .inr (.inr .src), .inr (.inr .srcAux)} s s' ∧
        s'.var.src = { s.var.src with curBool := none, curA4 := none } ∧
        match decodeHMap4 (s.stk (.inl ())) with
        | none => s'.var.flagHMap = false ∧ s'.stk (.inr (.inr .src)) = []
        | some u => s'.var.flagHMap = true ∧ s'.stk (.inr (.inr .src)) = u)
      (fun s => 10 * (s.stk (.inl ())).length + 20) := by
  let bodyAct : BinAct :=
    .seq (.ite (fun r => r.src.curBool == some true)
      (.ite (fun r => r.dfa == 2)
        (.seq (pushSrcAux fun _ => .tag)
          (.load fun r => { r with dfa := 0 }))
        (.load fun r =>
          { r with dfa := ⟨(r.dfa.val + 1) % 3, Nat.mod_lt _ (by omega)⟩ }))
      (.seq (pushSrcAux fun r =>
              match r.dfa.val with
              | 0 => .test false
              | 1 => .test true
              | _ => .sep)
        (.load fun r => { r with dfa := 0 })))
      (popInp fun r x => { r with src := { r.src with curBool := x } })
  let rem : BinState → List Bin := fun s => s.var.src.curBool.toList ++ s.stk (.inl ())
  let loopInv : BinState → Prop := fun s => s.var.src.curBool = none → s.stk (.inl ()) = []
  let μ : BinState → ℕ :=
    fun s => (s.stk (.inl ())).length + if s.var.src.curBool.isSome then 1 else 0
  let postLoop : BinState → BinState → Prop := fun s s' =>
    s'.stk (.inl ()) = [] ∧
    s'.var.src.curBool = none ∧
    decodeHMap4Aux s'.var.dfa (s'.stk (.inr (.inr .srcAux))) [] =
      decodeHMap4Aux s.var.dfa (s.stk (.inr (.inr .srcAux))) (rem s) ∧
    (s'.stk (.inr (.inr .srcAux))).length ≤ (s.stk (.inr (.inr .srcAux))).length + μ s ∧
    StkEqOutside {.inl (), .inr (.inr .srcAux)} s s' ∧
    ∃ d, s'.var = { s.var with dfa := d, src := { s.var.src with curBool := none } }
  have hLoop : Spec (.while (fun r => r.src.curBool.isSome) (.act bodyAct))
      loopInv postLoop (fun s => 1 + 2 * μ s) := by
    refine computableWhile loopInv μ (fun s s' => s' = bodyAct.eval s) postLoop
      (fun _ => 1) (fun s => 1 + 2 * μ s)
      (Spec.weaken (Spec.act _) (fun _ _ => trivial) (fun _ _ _ h => h) (fun _ _ => le_rfl))
      ?_ ?_
    · intro s s' _ hc heq
      subst heq
      have hsome : s.var.src.curBool.isSome = true := hc
      obtain ⟨b, hb⟩ : ∃ b, s.var.src.curBool = some b := Option.isSome_iff_exists.mp hsome
      have heval := step_decodeHMap4_eval s b hb
      change bodyAct.eval s = _ at heval
      rw [heval]
      have hrem_b : rem s = b :: s.stk (.inl ()) := by simp [rem, hb]
      cases b with
      | false =>
        dsimp only
        let s_next : BinState :=
          ⟨{ s.var with dfa := 0, src := { s.var.src with curBool := (s.stk (.inl ())).head? } },
            Function.update
              (Function.update s.stk (.inr (.inr .srcAux))
                (decodeHMap4Char s.var.dfa :: s.stk (.inr (.inr .srcAux))))
              (.inl ()) (s.stk (.inl ())).tail⟩
        have hμ : μ s_next + 1 = μ s := by
          dsimp [s_next, μ]
          rw [Function.update_self, hsome]
          cases hstk : s.stk (.inl ()) <;> simp
        have hlen_aux : (s_next.stk (.inr (.inr .srcAux))).length =
            (s.stk (.inr (.inr .srcAux))).length + 1 := by
          dsimp [s_next]
          rw [Function.update_of_ne (by simp), Function.update_self, List.length_cons]
        have hrem' : rem s_next = s.stk (.inl ()) := by
          dsimp [s_next, rem]
          rw [Function.update_self]
          exact head?_toList_append_tail (s.stk (.inl ()))
        have hbound : 1 + 1 + (1 + 2 * μ s_next) ≤ 1 + 2 * μ s := by
          rw [← hμ]; omega
        refine ⟨?_, Nat.lt_of_succ_le hμ.le, ?_, hbound⟩
        · intro hhead
          dsimp [s_next] at hhead ⊢
          rw [Function.update_self]
          cases hstk : s.stk (.inl ()) with
          | nil => rfl
          | cons a as => simp [hstk] at hhead
        · intro s'' ⟨hinp'', hcb'', hdec'', hlen'', hother'', d, hvar''⟩
          have hs_dfa : s_next.var.dfa = 0 := rfl
          have hs_aux : s_next.stk (.inr (.inr .srcAux)) =
              decodeHMap4Char s.var.dfa :: s.stk (.inr (.inr .srcAux)) := by
            dsimp [s_next]
            rw [Function.update_of_ne (by simp), Function.update_self]
          have hlen_sub : (s_next.stk (.inr (.inr .srcAux))).length + μ s_next ≤
              (s.stk (.inr (.inr .srcAux))).length + μ s := by
            rw [← hμ, hlen_aux]; omega
          have hstep_out : StkEqOutside {.inl (), .inr (.inr .srcAux)} s s_next :=
            (StkEqOutside.update_of_mem s (by simp) s.var _).trans
              (StkEqOutside.update_of_mem _ (by simp) _ _)
          refine ⟨hinp'', hcb'', ?_, le_trans hlen'' hlen_sub, hstep_out.trans hother'', ⟨d, ?_⟩⟩
          · rw [hdec'', hrem', hrem_b, decodeHMap4Aux_step, hs_dfa, hs_aux]
          · rw [hvar'']
      | true =>
        by_cases h2 : s.var.dfa == 2
        · dsimp only
          rw [if_pos h2]
          let s_next : BinState :=
            ⟨{ s.var with dfa := 0, src := { s.var.src with curBool := (s.stk (.inl ())).head? } },
              Function.update
                (Function.update s.stk (.inr (.inr .srcAux)) (.tag :: s.stk (.inr (.inr .srcAux))))
                (.inl ()) (s.stk (.inl ())).tail⟩
          have hμ : μ s_next + 1 = μ s := by
            dsimp [s_next, μ]
            rw [Function.update_self, hsome]
            cases hstk : s.stk (.inl ()) <;> simp
          have hlen_aux : (s_next.stk (.inr (.inr .srcAux))).length =
              (s.stk (.inr (.inr .srcAux))).length + 1 := by
            dsimp [s_next]
            rw [Function.update_of_ne (by simp), Function.update_self, List.length_cons]
          have hrem' : rem s_next = s.stk (.inl ()) := by
            dsimp [s_next, rem]
            rw [Function.update_self]
            exact head?_toList_append_tail (s.stk (.inl ()))
          have hbound : 1 + 1 + (1 + 2 * μ s_next) ≤ 1 + 2 * μ s := by
            rw [← hμ]; omega
          refine ⟨?_, Nat.lt_of_succ_le hμ.le, ?_, hbound⟩
          · intro hhead
            dsimp [s_next] at hhead ⊢
            rw [Function.update_self]
            cases hstk : s.stk (.inl ()) with
            | nil => rfl
            | cons a as => simp [hstk] at hhead
          · intro s'' ⟨hinp'', hcb'', hdec'', hlen'', hother'', d, hvar''⟩
            have hs_dfa : s_next.var.dfa = 0 := rfl
            have hs_aux : s_next.stk (.inr (.inr .srcAux)) =
                .tag :: s.stk (.inr (.inr .srcAux)) := by
              dsimp [s_next]
              rw [Function.update_of_ne (by simp), Function.update_self]
            have hlen_sub : (s_next.stk (.inr (.inr .srcAux))).length + μ s_next ≤
                (s.stk (.inr (.inr .srcAux))).length + μ s := by
              rw [← hμ, hlen_aux]; omega
            have hstep_out : StkEqOutside {.inl (), .inr (.inr .srcAux)} s s_next :=
              (StkEqOutside.update_of_mem s (by simp) s.var _).trans
                (StkEqOutside.update_of_mem _ (by simp) _ _)
            refine ⟨hinp'', hcb'', ?_, le_trans hlen'' hlen_sub, hstep_out.trans hother'', ⟨d, ?_⟩⟩
            · rw [hdec'', hrem', hrem_b, decodeHMap4Aux_step, if_pos h2, hs_dfa, hs_aux]
            · rw [hvar'']
        · dsimp only
          rw [if_neg h2]
          let s_next : BinState :=
            ⟨{ s.var with dfa := nextDfa4 s.var.dfa, src := { s.var.src with curBool := (s.stk (.inl ())).head? } },
              Function.update s.stk (.inl ()) (s.stk (.inl ())).tail⟩
          have hμ : μ s_next + 1 = μ s := by
            dsimp [s_next, μ]
            rw [Function.update_self, hsome]
            cases hstk : s.stk (.inl ()) <;> simp
          have hlen_aux : (s_next.stk (.inr (.inr .srcAux))).length =
              (s.stk (.inr (.inr .srcAux))).length := by
            dsimp [s_next]
            rw [Function.update_of_ne (by simp)]
          have hrem' : rem s_next = s.stk (.inl ()) := by
            dsimp [s_next, rem]
            rw [Function.update_self]
            exact head?_toList_append_tail (s.stk (.inl ()))
          have hbound : 1 + 1 + (1 + 2 * μ s_next) ≤ 1 + 2 * μ s := by
            rw [← hμ]; omega
          refine ⟨?_, Nat.lt_of_succ_le hμ.le, ?_, hbound⟩
          · intro hhead
            dsimp [s_next] at hhead ⊢
            rw [Function.update_self]
            cases hstk : s.stk (.inl ()) with
            | nil => rfl
            | cons a as => simp [hstk] at hhead
          · intro s'' ⟨hinp'', hcb'', hdec'', hlen'', hother'', d, hvar''⟩
            have hs_dfa : s_next.var.dfa = nextDfa4 s.var.dfa := rfl
            have hs_aux : s_next.stk (.inr (.inr .srcAux)) = s.stk (.inr (.inr .srcAux)) := by
              dsimp [s_next]; rw [Function.update_of_ne (by simp)]
            have hlen_sub : (s_next.stk (.inr (.inr .srcAux))).length + μ s_next ≤
                (s.stk (.inr (.inr .srcAux))).length + μ s := by
              rw [← hμ, hlen_aux]; omega
            have hstep_out : StkEqOutside {.inl (), .inr (.inr .srcAux)} s s_next :=
              StkEqOutside.update_of_mem s (by simp) _ _
            refine ⟨hinp'', hcb'', ?_, le_trans hlen'' hlen_sub, hstep_out.trans hother'', ⟨d, ?_⟩⟩
            · rw [hdec'', hrem', hrem_b, decodeHMap4Aux_step, if_neg h2, hs_dfa, hs_aux]
            · rw [hvar'']
    · intro s hinv hc
      have hcb : s.var.src.curBool = none := by cases h : s.var.src.curBool <;> simp_all
      have hinp : s.stk (.inl ()) = [] := hinv hcb
      have hrem : rem s = [] := by simp [rem, hcb, hinp]
      refine ⟨⟨hinp, hcb, by rw [hrem], by omega, StkEqOutside.refl _ _, ⟨s.var.dfa, ?_⟩⟩, by omega⟩
      cases hvar : s.var with
      | mk src dfa flagHMap =>
        cases hsrc : src
        simp only [hvar, hsrc] at hcb
        subst hcb
        rfl
  let postTail : BinState → BinState → Prop := fun s₁ s₂ =>
    s₂.stk (.inr (.inr .srcAux)) = [] ∧
    StkEqOutside {.inr (.inr .src), .inr (.inr .srcAux)} s₁ s₂ ∧
    (if s₁.var.dfa == 0 then
      s₂.var.flagHMap = true ∧
      s₂.stk (.inr (.inr .src)) =
        (s₁.stk (.inr (.inr .srcAux))).reverse ++ s₁.stk (.inr (.inr .src))
    else
      s₂.var.flagHMap = false ∧ s₂.stk (.inr (.inr .src)) = []) ∧
    s₂.var.src = { s₁.var.src with curA4 := none }
  have hFalseTail :
      Spec (.seq (binLiftProg (clearA .srcAux))
        (.seq (binLiftProg (clearA .src))
          (.act (.load fun r => { r with flagHMap := false }))))
        (fun _ => True)
        (fun s₁ s₄ =>
          s₄.stk (.inr (.inr .srcAux)) = [] ∧
          StkEqOutside {.inr (.inr .src), .inr (.inr .srcAux)} s₁ s₄ ∧
          s₄.var.flagHMap = false ∧
          s₄.stk (.inr (.inr .src)) = [] ∧
          s₄.var.src = { s₁.var.src with curA4 := none })
        (fun s₁ => 5 + 2 * (s₁.stk (.inr (.inr .srcAux))).length +
          2 * (s₁.stk (.inr (.inr .src))).length) := by
    have hClearSrcLoad :
        Spec (.seq (binLiftProg (clearA .src))
          (.act (.load fun r => { r with flagHMap := false })))
          (fun _ => True)
          (fun s₂ s₄ =>
            s₄.stk (.inr (.inr .src)) = [] ∧
            StkEqOutside {.inr (.inr .src)} s₂ s₄ ∧
            s₄.var.src = { s₂.var.src with curA4 := none } ∧
            s₄.var.flagHMap = false)
          (fun s₂ => 3 + 2 * (s₂.stk (.inr (.inr .src))).length) := by
      refine Spec.weaken
        (Spec.seq (binClearA_spec .src) (Spec.act (.load fun r : BinReg => { r with flagHMap := false }))
          (fun _ _ _ _ => trivial) (fun _ _ _ _ => by omega))
        (fun _ _ => trivial) ?_ (fun _ _ => le_rfl)
      rintro s₂ s₄ _ ⟨s₃, ⟨hsrc₃, hout₃, hvar₃, _, _⟩, hs₄⟩
      subst hs₄
      exact ⟨hsrc₃, hout₃, hvar₃, rfl⟩
    refine Spec.weaken
      (Spec.seq (binClearA_spec .srcAux) hClearSrcLoad (fun _ _ _ _ => trivial)
        (totalTime := fun s₁ => 5 + 2 * (s₁.stk (.inr (.inr .srcAux))).length +
          2 * (s₁.stk (.inr (.inr .src))).length) ?_)
      (fun _ _ => trivial) ?_ (fun _ _ => le_rfl)
    · intro s₁ s₂ _ ⟨_, hout₂, _, _, _⟩
      have hsrc₂ : s₂.stk (.inr (.inr .src)) = s₁.stk (.inr (.inr .src)) :=
        hout₂.apply (by decide)
      rw [hsrc₂]
      omega
    · rintro s₁ s₄ _ ⟨s₂, ⟨haux₂, hout₂, hvar₂, _, _⟩, hsrc₄, hout₄, hvar₄, hflag₄⟩
      have haux₄ : s₄.stk (.inr (.inr .srcAux)) = [] :=
        (hout₄.apply (by decide)).trans haux₂
      have hout₂' : StkEqOutside {.inr (.inr .src), .inr (.inr .srcAux)} s₁ s₂ :=
        hout₂.mono (by decide)
      have hout₄' : StkEqOutside {.inr (.inr .src), .inr (.inr .srcAux)} s₂ s₄ :=
        hout₄.mono (by decide)
      refine ⟨haux₄, hout₂'.trans hout₄', hflag₄, hsrc₄, ?_⟩
      rw [hvar₄, hvar₂]
  have hTail : Spec (.ite (fun r => r.dfa == 0)
        (.seq (binLiftProg (moveRevA .srcAux .src))
          (.act (.load fun r => { r with flagHMap := true })))
        (.seq (binLiftProg (clearA .srcAux))
          (.seq (binLiftProg (clearA .src))
            (.act (.load fun r => { r with flagHMap := false })))))
      (fun s₁ => s₁.stk (.inr (.inr .src)) = []) postTail
      (fun s₁ => 6 + 3 * (s₁.stk (.inr (.inr .srcAux))).length) := by
    refine Spec.iteBounds
      (Spec.weaken
        (Spec.seq binMoveRevASrcAuxToSrc_spec
          (Spec.act (.load fun r : BinReg => { r with flagHMap := true }))
          (fun _ _ _ _ => trivial) (totalTime := fun s₁ => 3 + 3 * (s₁.stk (.inr (.inr .srcAux))).length)
          (fun _ _ _ _ => by omega))
        (fun _ _ => trivial) (fun _ _ _ h => h) (fun _ _ => le_rfl))
      (Spec.weaken hFalseTail (fun _ _ => trivial) (fun _ _ _ h => h) (fun _ _ => le_rfl))
      postTail (fun s₁ => 6 + 3 * (s₁.stk (.inr (.inr .srcAux))).length)
      ?_ ?_ (fun _ _ _ => by omega) (fun s₁ hs₁ _ => by simp [hs₁]; omega)
    · rintro s₁ s₃ _ hdfa ⟨s₂, ⟨haux₂, hsrc₂, hout₂, hvar₂, _, _⟩, hs₃⟩
      subst hs₃
      refine ⟨haux₂, fun k hk => hout₂.apply (by simpa [Finset.mem_insert, Finset.mem_singleton, or_comm] using hk),
        ?_, hvar₂⟩
      simp only [hdfa, ↓reduceIte]
      exact ⟨rfl, hsrc₂⟩
    · rintro s₁ s₄ _ hdfa ⟨haux₄, hout₄, hflag₄, hsrc₄, hvar₄⟩
      refine ⟨haux₄, hout₄, ?_, hvar₄⟩
      simp only [hdfa, Bool.false_eq_true, ↓reduceIte]
      exact ⟨hflag₄, hsrc₄⟩
  have hLoop' : Spec (.while (fun r => r.src.curBool.isSome) (.act bodyAct))
      (fun s => loopInv s ∧ s.stk (.inr (.inr .src)) = [])
      (fun s s' => postLoop s s' ∧ s'.stk (.inr (.inr .src)) = [])
      (fun s => 1 + 2 * μ s) :=
    Spec.weaken hLoop (fun _ h => h.1)
      (fun _ _ ⟨_, hsrc⟩ hp => ⟨hp, (hp.2.2.2.2.1.apply (by decide)).trans hsrc⟩)
      (fun _ _ => le_rfl)
  have hLoopTail := Spec.seq hLoop' hTail
    (fun _ _ _ ⟨_, hsrc₂⟩ => hsrc₂)
    (totalTime := fun s₁ => 7 + 3 * (s₁.stk (.inr (.inr .srcAux))).length + 5 * μ s₁)
    (fun _ _ _ ⟨⟨_, _, _, hlen, _, _⟩, _⟩ => by omega)
  have hInitPop :
      Spec (.act (popInp fun r x => { r with src := { r.src with curBool := x } }))
        (fun s => s.stk (.inr (.inr .src)) = [])
        (fun s s' => s.stk (.inr (.inr .src)) = [] ∧
          s' = (popInp fun r x => { r with src := { r.src with curBool := x } }).eval s)
        (fun _ => 1) :=
    Spec.weaken (Spec.act _) (fun _ _ => trivial) (fun _ _ h hs' => ⟨h, hs'⟩) (fun _ _ => le_rfl)
  have hAfterLoad := Spec.seq hInitPop hLoopTail
    (fun s s₁ _ ⟨hsrc₀, hs₁⟩ => by
      subst hs₁
      refine ⟨?_, ?_⟩
      · intro hhead
        dsimp [Act.eval, popInp] at hhead ⊢
        rw [Function.update_self]
        cases hstk : s.stk (.inl ()) with
        | nil => rfl
        | cons a as => simp [hstk] at hhead
      · dsimp [Act.eval, popInp]
        rw [Function.update_of_ne (by decide)]
        exact hsrc₀)
    (totalTime := fun s => 8 + 3 * (s.stk (.inr (.inr .srcAux))).length + 5 * (s.stk (.inl ())).length)
    (fun s s₁ _ ⟨_, hs₁⟩ => by
      subst hs₁
      have hμ₁ : μ ((popInp fun r x => { r with src := { r.src with curBool := x } }).eval s) =
          (s.stk (.inl ())).length := by
        dsimp [μ, Act.eval, popInp]
        rw [Function.update_self]
        cases hstk : s.stk (.inl ()) <;> simp
      have haux₁ : ((popInp fun r x => { r with src := { r.src with curBool := x } }).eval s).stk
          (.inr (.inr .srcAux)) = s.stk (.inr (.inr .srcAux)) := by
        dsimp [Act.eval, popInp]
        rw [Function.update_of_ne (by decide)]
      rw [hμ₁, haux₁]
      omega)
  have hInitLoad :
      Spec ((.act (.load fun r : BinReg => { r with dfa := 0, flagHMap := true })) : BinProg)
        (fun s => s.stk (.inr (.inr .src)) = [])
        (fun s s' => s.stk (.inr (.inr .src)) = [] ∧
          s' = (Act.load fun r : BinReg => { r with dfa := 0, flagHMap := true }).eval s)
        (fun _ => 1) :=
    Spec.weaken (Spec.act _) (fun _ _ => trivial) (fun _ _ h hs' => ⟨h, hs'⟩) (fun _ _ => le_rfl)
  refine Spec.weaken
    (Spec.seq hInitLoad hAfterLoad
      (fun _ _ _ ⟨hsrc₀, hs₁⟩ => by subst hs₁; exact hsrc₀)
      (totalTime := fun s => 9 + 3 * (s.stk (.inr (.inr .srcAux))).length + 5 * (s.stk (.inl ())).length)
      (fun s s₁ _ ⟨_, hs₁⟩ => by
        subst hs₁
        change 1 + (8 + 3 * (s.stk (.inr (.inr .srcAux))).length + 5 * (s.stk (.inl ())).length) ≤ _
        omega))
    (fun _ h => h.1)
    ?_
    (fun s ⟨_, haux₀⟩ => by simp only [haux₀, List.length_nil, Nat.mul_zero, Nat.add_zero]; omega)
  intro s s₄ ⟨hsrc₀, haux₀⟩ ⟨s₀, ⟨_, hs₀⟩, s₁, ⟨_, hs₁⟩, s₂,
      ⟨⟨hinp₂, hcb₂, hdec₂, _, hout₂, d₂, hvar₂⟩, hsrc₂⟩,
      haux₃, hout₃, hmatch₃, hsrcVar₃⟩
  have hout₁ : StkEqOutside {.inl ()} s s₁ := by
    rw [hs₁, hs₀]
    exact StkEqOutside.act_pop (by simp) _
  have hrem₁ : rem s₁ = s.stk (.inl ()) := by
    rw [hs₁, hs₀]
    dsimp [rem, Act.eval, popInp]
    rw [Function.update_self]
    exact head?_toList_append_tail (s.stk (.inl ()))
  have haux₁ : s₁.stk (.inr (.inr .srcAux)) = [] :=
    (hout₁.apply (by decide)).trans haux₀
  have hdfa₁ : s₁.var.dfa = 0 := by
    rw [hs₁, hs₀]; rfl
  have hdec_eq : decodeHMap4Aux s₂.var.dfa (s₂.stk (.inr (.inr .srcAux))) [] =
      decodeHMap4 (s.stk (.inl ())) := by
    rw [hdec₂, hrem₁, haux₁, hdfa₁]
    rfl
  have hinp₃ : s₄.stk (.inl ()) = [] :=
    (hout₃.apply (by decide)).trans hinp₂
  have hout₁' : StkEqOutside {.inl (), .inr (.inr .src), .inr (.inr .srcAux)} s s₁ :=
    hout₁.mono (by decide)
  have hout₂' : StkEqOutside {.inl (), .inr (.inr .src), .inr (.inr .srcAux)} s₁ s₂ :=
    hout₂.mono (by decide)
  have hout₃' : StkEqOutside {.inl (), .inr (.inr .src), .inr (.inr .srcAux)} s₂ s₄ :=
    hout₃.mono (by decide)
  refine ⟨hinp₃, haux₃, (hout₁'.trans hout₂').trans hout₃', ?_, ?_⟩
  · rw [hsrcVar₃, hvar₂, hs₁, hs₀]
    rfl
  · by_cases hdfa : s₂.var.dfa == 0
    · have hd0 : s₂.var.dfa = 0 := by simpa using hdfa
      rw [if_pos hdfa] at hmatch₃
      rw [← hdec_eq, hd0, decodeHMap4Aux]
      refine ⟨hmatch₃.1, ?_⟩
      rw [hmatch₃.2, hsrc₂, List.append_nil]
    · have hd0 : s₂.var.dfa ≠ 0 := by simpa using hdfa
      rw [if_neg hdfa] at hmatch₃
      rw [← hdec_eq, decodeHMap4Aux_nil_ne_zero s₂.var.dfa hd0]
      exact hmatch₃

/-- Linear-time specification for `decodeHMap4Prog`, preserving all stacks outside
`{.inl (), .inr (.inr .src), .inr (.inr .srcAux)}` via `StkEqOutside` and preserving `s'.var.src = s.var.src`. -/
def decodeHMap4Prog_spec :
    Spec decodeHMap4Prog
      (fun s => s.stk (.inr (.inr .src)) = [] ∧ s.stk (.inr (.inr .srcAux)) = [] ∧
        s.var.src.curBool = none ∧ s.var.src.curA4 = none)
      (fun s s' =>
        s'.stk (.inl ()) = [] ∧
        s'.stk (.inr (.inr .srcAux)) = [] ∧
        StkEqOutside {.inl (), .inr (.inr .src), .inr (.inr .srcAux)} s s' ∧
        s'.var.src = s.var.src ∧
        match decodeHMap4 (s.stk (.inl ())) with
        | none => s'.var.flagHMap = false ∧ s'.stk (.inr (.inr .src)) = []
        | some u => s'.var.flagHMap = true ∧ s'.stk (.inr (.inr .src)) = u)
      (fun s => 10 * (s.stk (.inl ())).length + 20) :=
  Spec.weaken decodeHMap4Prog_spec_full
    (fun _ h => ⟨h.1, h.2.1⟩)
    (fun s s' h ⟨hinp, haux, hout, hsrc, hmatch⟩ => by
      refine ⟨hinp, haux, hout, ?_, hmatch⟩
      rw [hsrc]
      cases hsrc0 : s.var.src
      simp only [hsrc0] at h
      rcases h with ⟨_, _, hcb, hca⟩
      subst hcb hca
      rfl)
    (fun _ _ => le_rfl)

end BinaryDecodeProg

end BoundedCodeFactors

