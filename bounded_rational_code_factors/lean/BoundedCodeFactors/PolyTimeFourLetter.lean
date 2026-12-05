import BoundedCodeFactors.PolyTimeFourLetterClique
import BoundedCodeFactors.FourLetterCounterexample

/-!
# Four-Letter Polynomial-Time Decidability & Complete Theorem 1

This module completes polynomial-time decidability for `fourLetterCode` over the four-letter
alphabet `A4 = TaggedLetter Bool` and establishes the complete four-letter **Theorem 1**
(`theorem_1_fourLetter_complete`), staying strictly inside the `FourLetterEdition` closure:
- `checkLangMulJI4Prog` / `checkLangMulJI4Prog_spec`: `O((seg.length + 1)^5)` decider for
  `checkLangMulJI4` on `.inr .seg`.
- `readSegUntilSepProg` / `readSegUntilSepProg_spec`: `O(src.length + 1)` segment scanner up to
  the first `.sep` (matching `splitFirstSep`).
- `checkSource4Prog` / `checkSource4Prog_spec`: full decider reading from `.inr .src` and writing
  `[decFourLetter u]` to `.inl .out` in `≤ C_src * (u.length + 1)^6` steps, cleanly framed for
  lifting in `PolyTimeBinary`.
- `fourLetterFinTM2`, `fourLetterTimePoly`, `fourLetterProg_outputs_in_poly_time`,
  `fourLetterTM2Poly`, `fourLetterCode_isPolyTimeDecidable`, and `theorem_1_fourLetter_complete`.
-/

set_option autoImplicit false

namespace BoundedCodeFactors

open Turing BoundedCodeFactors.WordBasis

section Constants

/-- Polynomial step-bound coefficient for `checkLangMulJI4Prog`. -/
def C_ji : ℕ := 2200

/-- Polynomial step-bound coefficient for `checkSource4Prog`. -/
def C_src : ℕ := 4095

end Constants

section Programs

/-- Copy reversed prefix from `.jiPrefixRev` onto `.segWork` in forward order,
preserving `.jiPrefixRev`. -/
private def copyPrefixFromRev4Prog : SrcProg :=
  .seq (.act (popA .jiPrefixRev fun r x => { r with curA4 := x }))
    (.seq (.while (fun r => r.curA4.isSome)
            (.act (.seq (pushA .srcAux fun r => r.curA4.getD .sep)
              (.seq (pushA .segWork fun r => r.curA4.getD .sep)
                (popA .jiPrefixRev fun r x => { r with curA4 := x })))))
      (moveRevA .srcAux .jiPrefixRev))

/-- Check `checkLangMulJI4` on `.inr .seg`, storing the result in `flagJI` and clearing `.seg`
and scratch stacks. -/
def checkLangMulJI4Prog : SrcProg :=
  .seq (.act (.load fun r => { r with flagJI := false, flagLoopJI := true }))
    (.seq (.while (fun r => r.flagLoopJI)
            (.seq copyPrefixFromRev4Prog
              (.seq checkTaggedJ4Prog
                (.seq (.ite (fun r => r.flagJ)
                        (.seq (copyA .seg .segWork .srcAux)
                          (.seq checkTaggedI4Prog
                            (.act (.load fun r => { r with flagJI := r.flagI }))))
                        (.act .nop))
                  (.ite (fun r => r.flagJI)
                    (.act (.load fun r => { r with flagLoopJI := false }))
                    (.seq (.act (popA .seg fun r x => { r with curA4 := x }))
                      (.ite (fun r => r.curA4.isSome)
                        (.act (pushA .jiPrefixRev fun r => r.curA4.getD .sep))
                        (.act (.load fun r => { r with flagLoopJI := false })))))))))
      (.seq (clearA .seg) (clearA .jiPrefixRev)))

/-- Pop symbols from `.inr .src` onto `.inr .seg` up to the first `.sep` (consuming `.sep` and
setting `flagEnd := false`), or to the end of `.src` (setting `flagEnd := true`). -/
def readSegUntilSepProg : SrcProg :=
  .seq (.act (peekA .src fun r x => { r with curA4 := x }))
    (.seq (.while (fun r => r.curA4.isSome && (r.curA4 != some .sep))
            (.act (.seq (popA .src fun r x => { r with curA4 := x })
              (.seq (pushA .srcAux fun r => r.curA4.getD .sep)
                (peekA .src fun r x => { r with curA4 := x })))))
      (.seq (moveRevA .srcAux .seg)
        (.seq (.act (popA .src fun r x => { r with curA4 := x }))
          (.act (.load fun r => { r with flagEnd := !(r.curA4 == some .sep) })))))

/-- Main four-letter decider program reading from `.inr .src` and writing `[decFourLetter u]` to
`.inl .out`, clearing all other stacks and resetting registers to `default`. -/
def checkSource4Prog : SrcProg :=
  .seq
    (.seq readSegUntilSepProg
      (.ite (fun r => r.flagEnd)
        (.seq (clearA .seg)
          (.act (.load fun r => { r with flagFinal := false })))
        (.seq (.seq (moveRevA .seg .srcAux) (moveRevA .srcAux .segWork))
          (.seq checkTaggedI4Prog
            (.ite (fun r => !r.flagI)
              (.seq (clearA .src)
                (.act (.load fun r => { r with flagFinal := false })))
              (.seq (.act (.load fun r => { r with flagFinal := true, flagLoopMain := true }))
                (.while (fun r => r.flagLoopMain)
                  (.seq readSegUntilSepProg
                    (.ite (fun r => r.flagEnd)
                      (.seq (.seq (moveRevA .seg .srcAux) (moveRevA .srcAux .segWork))
                        (.seq checkTaggedJ4Prog
                          (.act (.load fun r => { r with flagFinal := r.flagJ, flagLoopMain := false }))))
                      (.seq checkLangMulJI4Prog
                        (.ite (fun r => r.flagJI)
                          (.seq (clearA .src)
                            (.act (.load fun r => { r with flagFinal := false, flagLoopMain := false })))
                          (.act .nop))))))))))))
    (.seq (.act (pushB .out fun r => r.flagFinal))
      (.act (.load fun _ => default)))

end Programs

section Helpers

private theorem head?_toList_append_tail {α : Type*} (l : List α) :
    l.head?.toList ++ l.tail = l := by
  cases l <;> rfl

private theorem any_range_succ_eq (n : ℕ) (p : ℕ → Bool) :
    (List.range (n + 1)).any p = ((List.range n).any p || p n) := by
  rw [List.range_succ, List.any_append]
  simp

private theorem splitFirstSep_append_sep (seg rest : List A4) (hns : TaggedLetter.sep ∉ seg) :
    splitFirstSep (seg ++ .sep :: rest) = some (seg, rest) := by
  induction seg with
  | nil => simp [splitFirstSep]
  | cons x xs ih =>
    simp only [List.mem_cons, not_or] at hns
    have hxs : splitFirstSep (xs ++ .sep :: rest) = some (xs, rest) := ih hns.2
    cases x with
    | sep => exact absurd rfl hns.1
    | test _ => simp [splitFirstSep, hxs]
    | tag => simp [splitFirstSep, hxs]

private theorem checkInteriorAndEnd4_eq_none {rest : List A4}
    (h : splitFirstSep rest = none) :
    checkInteriorAndEnd4 rest = checkTaggedJ4 rest := by
  conv_lhs => unfold checkInteriorAndEnd4
  split
  · rfl
  · next heq => rw [h] at heq; cases heq

private theorem checkInteriorAndEnd4_eq_some {rest seg rest' : List A4}
    (h : splitFirstSep rest = some (seg, rest')) :
    checkInteriorAndEnd4 rest = (!checkLangMulJI4 seg && checkInteriorAndEnd4 rest') := by
  conv_lhs => unfold checkInteriorAndEnd4
  split
  · next heq => rw [h] at heq; cases heq
  · next heq =>
    rw [h] at heq
    rcases Option.some.inj heq with ⟨rfl, rfl⟩
    rfl

private theorem step_copyPrefixBody4_eval (s : SrcState) (ch : A4) (hc : s.var.curA4 = some ch) :
    (Act.seq (pushA .srcAux fun r => r.curA4.getD .sep)
      (.seq (pushA .segWork fun r => r.curA4.getD .sep)
        (popA .jiPrefixRev fun r x => { r with curA4 := x }))).eval s =
      ⟨{ s.var with curA4 := (astk s .jiPrefixRev).head? },
        Function.update
          (Function.update
            (Function.update s.stk (.inr .srcAux) (ch :: astk s .srcAux))
            (.inr .segWork) (ch :: astk s .segWork))
          (.inr .jiPrefixRev) (astk s .jiPrefixRev).tail⟩ := by
  dsimp only [Act.eval, pushA, popA, astk]
  rw [hc, Option.getD_some]
  have h1 : (Sum.inr .segWork : SrcStkId) ≠ .inr .srcAux := by decide
  have h2 : (Sum.inr .jiPrefixRev : SrcStkId) ≠ .inr .srcAux := by decide
  have h3 : (Sum.inr .jiPrefixRev : SrcStkId) ≠ .inr .segWork := by decide
  rw [Function.update_of_ne h1, Function.update_of_ne h3, Function.update_of_ne h2]

private theorem step_readSegBody4_eval (s : SrcState) (x : A4) (xs : List A4)
    (hx : astk s .src = x :: xs) :
    (Act.seq (popA .src fun r x => { r with curA4 := x })
      (.seq (pushA .srcAux fun r => r.curA4.getD .sep)
        (peekA .src fun r x => { r with curA4 := x }))).eval s =
      ⟨{ s.var with curA4 := xs.head? },
        Function.update
          (Function.update s.stk (.inr .src) xs)
          (.inr .srcAux) (x :: astk s .srcAux)⟩ := by
  dsimp only [Act.eval, popA, pushA, peekA, astk] at hx ⊢
  rw [hx, List.head?_cons, List.tail_cons, Option.getD_some,
    Function.update_of_ne (by decide : (Sum.inr .srcAux : SrcStkId) ≠ .inr .src),
    Function.update_of_ne (by decide : (Sum.inr .src : SrcStkId) ≠ .inr .srcAux),
    Function.update_self]

end Helpers

section SubSpecs

private noncomputable def copyPrefixFromRev4Prog_spec :
    Spec copyPrefixFromRev4Prog
      (fun s => astk s .srcAux = [] ∧ astk s .segWork = [])
      (fun s s' =>
        astk s' .jiPrefixRev = astk s .jiPrefixRev ∧
        astk s' .segWork = (astk s .jiPrefixRev).reverse ∧
        astk s' .srcAux = [] ∧
        StkEqOutside {.inr .jiPrefixRev, .inr .segWork, .inr .srcAux} s s' ∧
        s'.var = { s.var with curA4 := none })
      (fun s => 4 + 5 * (astk s .jiPrefixRev).length) := by
  have hFor (origRev : List A4) :
      Spec copyPrefixFromRev4Prog
        (fun s => astk s .jiPrefixRev = origRev ∧ astk s .srcAux = [] ∧ astk s .segWork = [])
        (fun s s' =>
          astk s' .jiPrefixRev = astk s .jiPrefixRev ∧
          astk s' .segWork = (astk s .jiPrefixRev).reverse ∧
          astk s' .srcAux = [] ∧
          StkEqOutside {.inr .jiPrefixRev, .inr .segWork, .inr .srcAux} s s' ∧
          s'.var = { s.var with curA4 := none })
        (fun _ => 4 + 5 * origRev.length) := by
    let cond : SrcReg → Bool := fun r => r.curA4.isSome
    let bodyAct : SrcAct :=
      .seq (pushA .srcAux fun r => r.curA4.getD .sep)
        (.seq (pushA .segWork fun r => r.curA4.getD .sep)
          (popA .jiPrefixRev fun r x => { r with curA4 := x }))
    let inv : SrcState → Prop := fun s =>
      (astk s .srcAux).reverse ++ (s.var.curA4.toList ++ astk s .jiPrefixRev) = origRev ∧
      astk s .segWork = astk s .srcAux ∧
      (s.var.curA4 = none → astk s .jiPrefixRev = [])
    let μ : SrcState → ℕ := fun s =>
      (astk s .jiPrefixRev).length + if s.var.curA4.isSome then 1 else 0
    let loopPost : SrcState → SrcState → Prop := fun s s' =>
      (astk s' .srcAux).reverse = origRev ∧
      astk s' .segWork = astk s' .srcAux ∧
      astk s' .jiPrefixRev = [] ∧
      s'.var.curA4 = none ∧
      StkEqOutside {.inr .jiPrefixRev, .inr .segWork, .inr .srcAux} s s' ∧
      s'.var = { s.var with curA4 := none }
    have hLoop :
        Spec (.while cond (.act bodyAct)) inv loopPost (fun s => 1 + 2 * μ s) := by
      refine computableWhile inv μ (fun s s' => s' = bodyAct.eval s) loopPost
        (fun _ => 1) (fun s => 1 + 2 * μ s)
        (Spec.weaken (Spec.act (K := SrcStkId) (Γ := SrcStkAlpha) bodyAct)
          (fun _ _ => trivial) (fun _ _ _ h => h) (fun _ _ => le_rfl))
        ?_ ?_
      · intro s s' ⟨hsplit, heqStk, _⟩ hc heq
        subst heq
        have hcs_some : ∃ ch, s.var.curA4 = some ch := by
          cases h : s.var.curA4 with
          | none => simp [cond, h] at hc
          | some ch => exact ⟨ch, rfl⟩
        rcases hcs_some with ⟨ch, hcs⟩
        have heval := step_copyPrefixBody4_eval s ch hcs
        have haux' : astk (bodyAct.eval s) .srcAux = ch :: astk s .srcAux := by
          dsimp [bodyAct]; rw [heval]; dsimp [astk]
          rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide), Function.update_self]
        have hsw' : astk (bodyAct.eval s) .segWork = ch :: astk s .segWork := by
          dsimp [bodyAct]; rw [heval]; dsimp [astk]
          rw [Function.update_of_ne (by decide), Function.update_self]
        have hji' : astk (bodyAct.eval s) .jiPrefixRev = (astk s .jiPrefixRev).tail := by
          dsimp [bodyAct]; rw [heval]; dsimp [astk]
          rw [Function.update_self]
        have hcs' : (bodyAct.eval s).var.curA4 = (astk s .jiPrefixRev).head? := by
          dsimp [bodyAct]; rw [heval]
        have hinv' : inv (bodyAct.eval s) := by
          refine ⟨?_, ?_, ?_⟩
          · rw [haux', hcs', hji', List.reverse_cons, List.append_assoc,
              List.singleton_append, head?_toList_append_tail]
            simpa [hcs] using hsplit
          · rw [hsw', haux', heqStk]
          · intro hnone
            rw [hcs'] at hnone
            cases hji : astk s .jiPrefixRev with
            | nil => rw [hji', hji]; rfl
            | cons _ _ => simp [hji] at hnone
        have hμ : μ (bodyAct.eval s) < μ s := by
          dsimp [μ]; rw [hji', hcs', hcs]
          cases astk s .jiPrefixRev <;> simp
        have hstep_out : StkEqOutside {.inr .jiPrefixRev, .inr .segWork, .inr .srcAux} s (bodyAct.eval s) := by
          intro j hj
          dsimp [bodyAct]; rw [heval]
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
          dsimp only
          rw [Function.update_of_ne hj.1, Function.update_of_ne hj.2.1, Function.update_of_ne hj.2.2]
        have hpost : ∀ s'', loopPost (bodyAct.eval s) s'' → loopPost s s'' := by
          intro s'' ⟨hrev'', hsw'', hji'', hcs'', hother'', hvar''⟩
          refine ⟨hrev'', hsw'', hji'', hcs'', hstep_out.trans hother'', ?_⟩
          rw [hvar'']; dsimp [bodyAct]; rw [heval]
        exact ⟨hinv', hμ, hpost, by omega⟩
      · intro s ⟨hsplit, heqStk, hnil⟩ hnc
        have hcs_none : s.var.curA4 = none := by
          cases h : s.var.curA4 with
          | none => rfl
          | some _ => simp [cond, h] at hnc
        have hji_nil : astk s .jiPrefixRev = [] := hnil hcs_none
        have hrev : (astk s .srcAux).reverse = origRev := by
          simpa [hcs_none, hji_nil] using hsplit
        exact ⟨⟨hrev, heqStk, hji_nil, hcs_none, StkEqOutside.refl _ _,
          by rw [← hcs_none]⟩, by omega⟩
    have hLoopMove :
        Spec (.seq (.while cond (.act bodyAct)) (moveRevA .srcAux .jiPrefixRev))
          inv
          (fun s s' =>
            astk s' .jiPrefixRev = origRev ∧
            astk s' .segWork = origRev.reverse ∧
            astk s' .srcAux = [] ∧
            StkEqOutside {.inr .jiPrefixRev, .inr .segWork, .inr .srcAux} s s' ∧
            s'.var = { s.var with curA4 := none })
          (fun _ => 3 + 5 * origRev.length) := by
      refine Spec.weaken
        (Spec.seq hLoop (moveRevA_spec .srcAux .jiPrefixRev (by decide))
          (fun _ _ _ _ => trivial)
          (totalTime := fun _ => 3 + 5 * origRev.length)
          (fun s s₁ ⟨hsplit₀, _, _⟩ ⟨hrev₁, _, _, _, _, _⟩ => by
            have haux_len : (astk s₁ .srcAux).length = origRev.length := by
              rw [← List.length_reverse, hrev₁]
            have hji_len : (astk s .jiPrefixRev).length + (if s.var.curA4.isSome then 1 else 0) ≤ origRev.length := by
              have hlen_sp := congrArg List.length hsplit₀
              simp only [List.length_append] at hlen_sp
              cases hc : s.var.curA4 with
              | none => simp [hc] at hlen_sp ⊢; omega
              | some _ => simp [hc] at hlen_sp ⊢; omega
            dsimp only [μ]
            rw [haux_len]
            omega))
        (fun _ hs => hs)
        (fun s s₂ _ ⟨s₁, ⟨hrev₁, hsw₁, hji₁, _, hother₁, hvar₁⟩, ⟨haux₂, hji₂, hother₂, hvar₂⟩⟩ => by
          refine ⟨?_, ?_, haux₂, hother₁.trans (hother₂.mono (by decide)), ?_⟩
          · rw [hji₂, hrev₁, hji₁, List.append_nil]
          · have hsw_eq : astk s₂ .segWork = astk s₁ .segWork := hother₂.apply (by decide)
            rw [hsw_eq, hsw₁, ← List.reverse_reverse (astk s₁ .srcAux), hrev₁]
          · rw [hvar₂, hvar₁])
        (fun _ _ => le_rfl)
    have hPop : Spec (.act (popA .jiPrefixRev fun r x => { r with curA4 := x }))
        (fun s => astk s .jiPrefixRev = origRev ∧ astk s .srcAux = [] ∧ astk s .segWork = [])
        (fun s s₁ => s₁ = (popA .jiPrefixRev fun r x => { r with curA4 := x }).eval s ∧
          astk s .jiPrefixRev = origRev ∧ astk s .srcAux = [] ∧ astk s .segWork = [])
        (fun _ => 1) :=
      Spec.weaken (Spec.act (K := SrcStkId) (Γ := SrcStkAlpha) _) (fun _ _ => trivial)
        (fun _ _ hs heq => ⟨heq, hs⟩) (fun _ _ => le_rfl)
    refine Spec.weaken
      (Spec.seq hPop hLoopMove
        (fun s s₁ _ ⟨hs₁, horig, haux₀, hsw₀⟩ => by
          subst hs₁
          have haux₁ : astk ((popA .jiPrefixRev fun r x => { r with curA4 := x }).eval s) .srcAux = [] := by
            dsimp [astk, Act.eval, popA]; rw [Function.update_of_ne (by decide)]; exact haux₀
          have hsw₁ : astk ((popA .jiPrefixRev fun r x => { r with curA4 := x }).eval s) .segWork = [] := by
            dsimp [astk, Act.eval, popA]; rw [Function.update_of_ne (by decide)]; exact hsw₀
          refine ⟨?_, ?_, ?_⟩
          · rw [haux₁, List.reverse_nil, List.nil_append]
            dsimp only [astk] at horig
            dsimp [astk, Act.eval, popA]; rw [Function.update_self, horig, head?_toList_append_tail]
          · rw [hsw₁, haux₁]
          · intro hnone
            dsimp only [astk] at horig
            dsimp [Act.eval, popA] at hnone
            rw [horig] at hnone
            dsimp [astk, Act.eval, popA]; rw [Function.update_self, horig]
            cases origRev with
            | nil => rfl
            | cons _ _ => simp at hnone)
        (totalTime := fun _ => 4 + 5 * origRev.length)
        (fun _ _ _ _ => by omega))
      (fun _ hs => hs)
      (fun s s₂ ⟨horig, _, _⟩ ⟨s₁, ⟨hs₁, _⟩, ⟨hji₂, hsw₂, haux₂, hother₂, hvar₂⟩⟩ => by
        subst hs₁
        refine ⟨?_, ?_, haux₂, (StkEqOutside.act_pop (by decide) _).trans hother₂, ?_⟩
        · rw [hji₂, horig]
        · rw [hsw₂, horig]
        · rw [hvar₂]; rfl)
      (fun _ _ => le_rfl)
  exact ⟨fun m emb next hcomp s hs => (hFor (astk s .jiPrefixRev)).run m emb next hcomp s ⟨rfl, hs⟩⟩

/-- Touched stack set for `checkLangMulJI4Prog`. -/
private def jiTouched : Finset SrcStkId :=
  {.inr .seg, .inr .jiPrefixRev, .inr .segWork, .inr .srcAux,
   .inl .word, .inl .maskCtr, .inl .maskBits, .inl .maskBits1, .inl .maskBits2,
   .inl .idx1, .inl .idx2, .inl .w1, .inl .w2, .inl .boolAux1, .inl .boolAux2}

/-- Specification for `checkLangMulJI4Prog`: computes `flagJI = checkLangMulJI4 (astk s .seg)`
and clears `.inr .seg`, `.inr .jiPrefixRev`, `.inr .segWork`, `.inr .srcAux`, and all boolean
scratch stacks, framing all other stacks (including `.inr .src`, `.inr .jiSuffix`, `.inl .out`)
via `StkEqOutside` and preserving `flagLoopMain` and `flagFinal`. -/
noncomputable def checkLangMulJI4Prog_spec :
    Spec checkLangMulJI4Prog
      (fun s => taggedScratchPre s ∧ astk s .srcAux = [] ∧ astk s .segWork = [] ∧
        astk s .jiPrefixRev = [])
      (fun s s' =>
        s'.var.flagJI = checkLangMulJI4 (astk s .seg) ∧
        astk s' .seg = [] ∧
        astk s' .jiPrefixRev = [] ∧
        astk s' .segWork = [] ∧
        astk s' .srcAux = [] ∧
        taggedScratchPre s' ∧
        StkEqOutside jiTouched s s' ∧
        s'.var.flagLoopMain = s.var.flagLoopMain ∧
        s'.var.flagFinal = s.var.flagFinal)
      (fun s => C_ji * ((astk s .seg).length + 1) ^ 5) := by
  have hFor (seg₀ : List A4) (flm₀ ff₀ : Bool) :
      Spec checkLangMulJI4Prog
        (fun s =>
          astk s .seg = seg₀ ∧
          s.var.flagLoopMain = flm₀ ∧
          s.var.flagFinal = ff₀ ∧
          taggedScratchPre s ∧
          astk s .srcAux = [] ∧ astk s .segWork = [] ∧ astk s .jiPrefixRev = [])
        (fun s s' =>
          s'.var.flagJI = checkLangMulJI4 seg₀ ∧
          astk s' .seg = [] ∧
          astk s' .jiPrefixRev = [] ∧
          astk s' .segWork = [] ∧
          astk s' .srcAux = [] ∧
          taggedScratchPre s' ∧
          StkEqOutside jiTouched s s' ∧
          s'.var.flagLoopMain = flm₀ ∧
          s'.var.flagFinal = ff₀)
        (fun _ => C_ji * (seg₀.length + 1) ^ 5) := by
    let N := seg₀.length
    have hpow1 : 1 ≤ (N + 1) ^ 4 := Nat.one_le_pow _ _ (by omega)
    have hpowN : N + 1 ≤ (N + 1) ^ 4 := Nat.le_self_pow (by decide) _
    let pred : ℕ → Bool := fun i => checkTaggedJ4 (seg₀.take i) && checkTaggedI4 (seg₀.drop i)
    let invJI : SrcState → Prop := fun s =>
      (astk s .jiPrefixRev).reverse ++ astk s .seg = seg₀ ∧
      astk s .srcAux = [] ∧ astk s .segWork = [] ∧
      taggedScratchPre s ∧
      s.var.flagLoopMain = flm₀ ∧
      s.var.flagFinal = ff₀ ∧
      (if s.var.flagLoopJI then
        s.var.flagJI = false ∧
        (List.range (astk s .jiPrefixRev).length).any pred = false
      else
        s.var.flagJI = checkLangMulJI4 seg₀)
    let bodyJI : SrcProg :=
      .seq copyPrefixFromRev4Prog
        (.seq checkTaggedJ4Prog
          (.seq (.ite (fun r => r.flagJ)
                  (.seq (copyA .seg .segWork .srcAux)
                    (.seq checkTaggedI4Prog
                      (.act (.load fun r => { r with flagJI := r.flagI }))))
                  (.act .nop))
            (.ite (fun r => r.flagJI)
              (.act (.load fun r => { r with flagLoopJI := false }))
              (.seq (.act (popA .seg fun r x => { r with curA4 := x }))
                (.ite (fun r => r.curA4.isSome)
                  (.act (pushA .jiPrefixRev fun r => r.curA4.getD .sep))
                  (.act (.load fun r => { r with flagLoopJI := false })))))))
    let μJI : SrcState → ℕ := fun s => (astk s .seg).length + if s.var.flagLoopJI then 1 else 0
    let bodyB : ℕ := 2100 * (N + 1) ^ 4
    let stepPost : SrcState → SrcState → Prop := fun s s' =>
      invJI s' ∧ μJI s' < μJI s ∧ StkEqOutside jiTouched s s'
    have hBodyJI :
        Spec bodyJI
          (fun s => invJI s ∧ s.var.flagLoopJI = true)
          stepPost
          (fun _ => bodyB) := by
      let mid3Pre : SrcState → Prop := fun s =>
        (astk s .jiPrefixRev).reverse ++ astk s .seg = seg₀ ∧
        astk s .srcAux = [] ∧ astk s .segWork = [] ∧
        taggedScratchPre s ∧
        s.var.flagLoopMain = flm₀ ∧
        s.var.flagFinal = ff₀ ∧
        s.var.flagLoopJI = true ∧
        s.var.flagJI = pred (astk s .jiPrefixRev).length ∧
        (List.range (astk s .jiPrefixRev).length).any pred = false
      have hTail :
          Spec (.ite (fun r => r.flagJI)
              (.act (.load fun r => { r with flagLoopJI := false }))
              (.seq (.act (popA .seg fun r x => { r with curA4 := x }))
                (.ite (fun r => r.curA4.isSome)
                  (.act (pushA .jiPrefixRev fun r => r.curA4.getD .sep))
                  (.act (.load fun r => { r with flagLoopJI := false })))))
            mid3Pre
            stepPost
            (fun _ => 6) := by
        let falseTailPre : SrcState → Prop := fun s => mid3Pre s ∧ s.var.flagJI = false
        have hPopTail :
            Spec (.seq (.act (popA .seg fun r x => { r with curA4 := x }))
                (.ite (fun r => r.curA4.isSome)
                  (.act (pushA .jiPrefixRev fun r => r.curA4.getD .sep))
                  (.act (.load fun r => { r with flagLoopJI := false }))))
              falseTailPre
              stepPost
              (fun _ => 4) := by
          let afterPopPre : SrcState → Prop := fun s =>
            ∃ segPrev : List A4,
              (astk s .jiPrefixRev).reverse ++ segPrev = seg₀ ∧
              s.var.curA4 = segPrev.head? ∧
              astk s .seg = segPrev.tail ∧
              astk s .srcAux = [] ∧ astk s .segWork = [] ∧
              taggedScratchPre s ∧
              s.var.flagLoopMain = flm₀ ∧
              s.var.flagFinal = ff₀ ∧
              s.var.flagLoopJI = true ∧
              s.var.flagJI = false ∧
              (List.range ((astk s .jiPrefixRev).length + 1)).any pred = false
          have hItePush :
              Spec (.ite (fun r => r.curA4.isSome)
                  (.act (pushA .jiPrefixRev fun r => r.curA4.getD .sep))
                  (.act (.load fun r => { r with flagLoopJI := false })))
                afterPopPre
                (fun s s' => invJI s' ∧
                  (astk s' .seg).length + (if s'.var.flagLoopJI then 1 else 0) <
                    (astk s .seg).length + (if s.var.curA4.isSome then 1 else 0) + (if s.var.flagLoopJI then 1 else 0) ∧
                  StkEqOutside jiTouched s s')
                (fun _ => 2) := by
            refine Spec.iteBounds
              (pre := afterPopPre)
              (Spec.weaken (Spec.act (K := SrcStkId) (Γ := SrcStkAlpha) _)
                (fun _ _ => trivial)
                (fun s s' ⟨⟨segPrev, hsplitP, hcurP, hsegP, hauxP, hswP, hpreP, hflmP, hffP, hfljiP, hfjiP, hanyP⟩, hsome⟩ heq => by
                  subst heq
                  cases segPrev with
                  | nil => simp [hcurP] at hsome
                  | cons x xs =>
                    have hcur_x : s.var.curA4 = some x := hcurP
                    have hseg_xs : astk s .seg = xs := hsegP
                    have hstep_out : StkEqOutside {.inr .jiPrefixRev} s
                        ((pushA .jiPrefixRev fun r => r.curA4.getD .sep).eval s) :=
                      StkEqOutside.act_push (by decide) _
                    have hinv' : invJI ((pushA .jiPrefixRev fun r => r.curA4.getD .sep).eval s) := by
                      refine ⟨?_, ?_, ?_, ?_, hflmP, hffP, ?_⟩
                      · dsimp [astk, Act.eval, pushA]
                        rw [Function.update_self, Function.update_of_ne (by decide), hcur_x,
                          Option.getD_some, List.reverse_cons, List.append_assoc, List.singleton_append]
                        simpa [hseg_xs] using hsplitP
                      · exact (hstep_out.apply (by decide)).trans hauxP
                      · exact (hstep_out.apply (by decide)).trans hswP
                      · refine ⟨(hstep_out.apply (by decide)).trans hpreP.1,
                          (hstep_out.apply (by decide)).trans hpreP.2.1,
                          (hstep_out.apply (by decide)).trans hpreP.2.2.1,
                          (hstep_out.apply (by decide)).trans hpreP.2.2.2.1,
                          (hstep_out.apply (by decide)).trans hpreP.2.2.2.2.1,
                          (hstep_out.apply (by decide)).trans hpreP.2.2.2.2.2.1,
                          (hstep_out.apply (by decide)).trans hpreP.2.2.2.2.2.2.1,
                          (hstep_out.apply (by decide)).trans hpreP.2.2.2.2.2.2.2.1,
                          (hstep_out.apply (by decide)).trans hpreP.2.2.2.2.2.2.2.2.1,
                          (hstep_out.apply (by decide)).trans hpreP.2.2.2.2.2.2.2.2.2.1,
                          (hstep_out.apply (by decide)).trans hpreP.2.2.2.2.2.2.2.2.2.2⟩
                      · dsimp [Act.eval, pushA]
                        simp only [hfljiP, ↓reduceIte]
                        refine ⟨hfjiP, ?_⟩
                        dsimp [astk]; rw [Function.update_self, List.length_cons]
                        exact hanyP
                    refine ⟨hinv', ?_, hstep_out.mono (by decide)⟩
                    dsimp [astk, Act.eval, pushA]
                    rw [Function.update_of_ne (by decide)]
                    simp [hfljiP, hsome])
                (fun _ _ => le_rfl))
              (Spec.weaken (Spec.act (K := SrcStkId) (Γ := SrcStkAlpha) _)
                (fun _ _ => trivial)
                (fun s s' ⟨⟨segPrev, hsplitP, hcurP, hsegP, hauxP, hswP, hpreP, hflmP, hffP, hfljiP, hfjiP, hanyP⟩, hnone⟩ heq => by
                  subst heq
                  cases segPrev with
                  | cons _ _ => simp [hcurP] at hnone
                  | nil =>
                    have hseg_nil : astk s .seg = [] := hsegP
                    have hk_eq : (astk s .jiPrefixRev).length = seg₀.length := by
                      have := congrArg List.length hsplitP
                      simp at this; exact this
                    have hchk_f : checkLangMulJI4 seg₀ = false := by
                      change (List.range (seg₀.length + 1)).any pred = false
                      rw [← hk_eq]; exact hanyP
                    refine ⟨⟨by change (astk s .jiPrefixRev).reverse ++ astk s .seg = seg₀; simpa [hseg_nil] using hsplitP,
                      hauxP, hswP, hpreP, hflmP, hffP, ?_⟩, ?_, StkEqOutside.act_load _ _ _⟩
                    · simp [Act.eval, hfjiP, hchk_f]
                    · dsimp [astk, Act.eval]; simp [hfljiP, hseg_nil])
                (fun _ _ => le_rfl))
              _ (fun _ => 2)
              (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
              (fun _ _ _ => by omega) (fun _ _ _ => by omega)
          have hPopA : Spec (.act (popA .seg fun r x => { r with curA4 := x }))
              falseTailPre
              (fun s s₁ => s₁ = (popA .seg fun r x => { r with curA4 := x }).eval s ∧ falseTailPre s)
              (fun _ => 1) :=
            Spec.weaken (Spec.act (K := SrcStkId) (Γ := SrcStkAlpha) _) (fun _ _ => trivial)
              (fun _ _ hs heq => ⟨heq, hs⟩) (fun _ _ => le_rfl)
          refine Spec.weaken
            (Spec.seq hPopA hItePush
              (fun s s₁ _ ⟨hs₁, ⟨hsplit, haux, hsw, hpre, hflm, hff, hflji, hfjipred, hany⟩, hfji⟩ => by
                subst hs₁
                have hany1 : (List.range ((astk s .jiPrefixRev).length + 1)).any pred = false := by
                  rw [any_range_succ_eq, hany, ← hfjipred, hfji]; rfl
                have hstep_out : StkEqOutside {.inr .seg} s
                    ((popA .seg fun r x => { r with curA4 := x }).eval s) :=
                  StkEqOutside.act_pop (by decide) _
                have hji_eq : astk ((popA .seg fun r x => { r with curA4 := x }).eval s) .jiPrefixRev =
                    astk s .jiPrefixRev := hstep_out.apply (by decide)
                refine ⟨astk s .seg,
                  by rw [hji_eq]; exact hsplit, rfl,
                  rfl,
                  (hstep_out.apply (by decide)).trans haux,
                  (hstep_out.apply (by decide)).trans hsw,
                  ⟨(hstep_out.apply (by decide)).trans hpre.1,
                   (hstep_out.apply (by decide)).trans hpre.2.1,
                   (hstep_out.apply (by decide)).trans hpre.2.2.1,
                   (hstep_out.apply (by decide)).trans hpre.2.2.2.1,
                   (hstep_out.apply (by decide)).trans hpre.2.2.2.2.1,
                   (hstep_out.apply (by decide)).trans hpre.2.2.2.2.2.1,
                   (hstep_out.apply (by decide)).trans hpre.2.2.2.2.2.2.1,
                   (hstep_out.apply (by decide)).trans hpre.2.2.2.2.2.2.2.1,
                   (hstep_out.apply (by decide)).trans hpre.2.2.2.2.2.2.2.2.1,
                   (hstep_out.apply (by decide)).trans hpre.2.2.2.2.2.2.2.2.2.1,
                   (hstep_out.apply (by decide)).trans hpre.2.2.2.2.2.2.2.2.2.2⟩,
                  hflm, hff, hflji, hfji, ?_⟩
                rw [hji_eq]; exact hany1)
              (totalTime := fun _ => 4)
              (fun _ _ _ _ => by omega))
            (fun _ hs => hs)
            (fun s s₂ hs ⟨s₁, ⟨hs₁, _⟩, ⟨hinv₂, hμ₂, hother₂⟩⟩ => by
              subst hs₁
              refine ⟨hinv₂, ?_, (StkEqOutside.act_pop (by decide) _).trans hother₂⟩
              dsimp only [μJI]
              dsimp [astk, Act.eval, popA] at hμ₂ ⊢
              rw [Function.update_self] at hμ₂
              have hfl : s.var.flagLoopJI = true := hs.1.2.2.2.2.2.2.1
              cases hsw_s : astk s .seg with
              | nil =>
                dsimp only [astk] at hsw_s
                simp [hsw_s, hfl] at hμ₂ ⊢
                exact hμ₂
              | cons _ _ =>
                dsimp only [astk] at hsw_s
                simp [hsw_s, hfl] at hμ₂ ⊢
                omega)
            (fun _ _ => le_rfl)
        refine Spec.iteBounds
          (pre := mid3Pre)
          (Spec.weaken (Spec.act (K := SrcStkId) (Γ := SrcStkAlpha) _)
            (fun _ _ => trivial)
            (fun s s' ⟨⟨hsplit, haux, hsw, hpre, hflm, hff, hflji, hfjipred, _⟩, hji⟩ heq => by
              subst heq
              have hk_le : (astk s .jiPrefixRev).length ≤ N := by
                have := congrArg List.length hsplit
                simp only [List.length_append, List.length_reverse] at this
                dsimp only [N]; omega
              have hpred_t : pred (astk s .jiPrefixRev).length = true := by rw [← hfjipred, hji]
              have hchk_t : checkLangMulJI4 seg₀ = true := by
                change (List.range (seg₀.length + 1)).any pred = true
                exact List.any_eq_true.mpr ⟨_, List.mem_range.mpr (by dsimp only [N] at hk_le; omega), hpred_t⟩
              refine ⟨⟨hsplit, haux, hsw, hpre, hflm, hff, ?_⟩, ?_, StkEqOutside.act_load _ _ _⟩
              · simp [Act.eval, hji, hchk_t]
              · simp [μJI, Act.eval, hflji])
            (fun _ _ => le_rfl))
          hPopTail
          _ (fun _ => 6)
          (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
          (fun _ _ _ => by omega) (fun _ _ _ => by omega)
      -- Step 3: ite flagJ (copyA ;; checkTaggedI4 ;; load flagJI := flagI) nop
      let step3Pre : SrcState → Prop := fun s =>
        (astk s .jiPrefixRev).reverse ++ astk s .seg = seg₀ ∧
        astk s .srcAux = [] ∧ astk s .segWork = [] ∧
        taggedScratchPre s ∧
        s.var.flagLoopMain = flm₀ ∧
        s.var.flagFinal = ff₀ ∧
        s.var.flagLoopJI = true ∧
        s.var.flagJI = false ∧
        s.var.flagJ = checkTaggedJ4 (seg₀.take (astk s .jiPrefixRev).length) ∧
        (List.range (astk s .jiPrefixRev).length).any pred = false
      have hStep3 :
          Spec (.ite (fun r => r.flagJ)
              (.seq (copyA .seg .segWork .srcAux)
                (.seq checkTaggedI4Prog
                  (.act (.load fun r => { r with flagJI := r.flagI }))))
              (.act .nop))
            step3Pre
            (fun s s' => mid3Pre s' ∧ astk s' .seg = astk s .seg ∧ StkEqOutside jiTouched s s')
            (fun _ => 1040 * (N + 1) ^ 4) := by
        let thenJPre : SrcState → Prop := fun s => step3Pre s ∧ s.var.flagJ = true
        let checkLoadPre : SrcState → Prop := fun s =>
          taggedScratchPre s ∧ (astk s .segWork).length ≤ N ∧ s.var.flagLoopJI = true ∧
          s.var.flagLoopMain = flm₀ ∧ s.var.flagFinal = ff₀ ∧
          checkTaggedJ4 (seg₀.take (astk s .jiPrefixRev).length) = true ∧
          (astk s .jiPrefixRev).reverse ++ astk s .seg = seg₀ ∧
          astk s .srcAux = [] ∧ astk s .segWork = seg₀.drop (astk s .jiPrefixRev).length ∧
          (List.range (astk s .jiPrefixRev).length).any pred = false
        have hCheckLoad :
            Spec (.seq checkTaggedI4Prog (.act (.load fun r => { r with flagJI := r.flagI })))
              checkLoadPre
              (fun s s' => mid3Pre s' ∧ astk s' .seg = astk s .seg ∧ StkEqOutside jiTouched s s')
              (fun _ => 1026 * (N + 1) ^ 4) := by
          have hi : Spec checkTaggedI4Prog
              checkLoadPre
              (fun s s₁ =>
                checkLoadPre s ∧
                s₁.var.flagI = checkTaggedI4 (astk s .segWork) ∧
                taggedScratchCleared s₁ ∧
                StkEqOutside {.inr .segWork, .inl .word, .inl .maskCtr, .inl .maskBits,
                  .inl .maskBits1, .inl .maskBits2, .inl .idx1, .inl .idx2,
                  .inl .w1, .inl .w2, .inl .boolAux1, .inl .boolAux2} s s₁ ∧
                ∃ cb cb2 ca4 fpar feq fbit ff fo fne fb lb, s₁.var =
                  { s.var with
                    curBool := cb, curBool2 := cb2, curA4 := ca4, flagParity := fpar,
                    flagEq := feq, flagBit := fbit, flagFound := ff, flagOk := fo,
                    flagNonempty := fne, firstBit := fb, lastBit := lb,
                    flagI := checkTaggedI4 (astk s .segWork) })
              (fun s => 1024 * ((astk s .segWork).length + 1) ^ 4) :=
            Spec.weaken checkTaggedI4Prog_spec
              (fun _ hs => hs.1) (fun _ _ hs hpost => ⟨hs, hpost⟩) (fun _ _ => le_rfl)
          refine Spec.weaken
            (Spec.seq hi (Spec.act (K := SrcStkId) (Γ := SrcStkAlpha) _)
              (fun _ _ _ _ => trivial)
              (totalTime := fun _ => 1026 * (N + 1) ^ 4)
              (fun s _ ⟨_, hlen, _⟩ _ => by
                have hpow : ((astk s .segWork).length + 1) ^ 4 ≤ (N + 1) ^ 4 :=
                  Nat.pow_le_pow_left (by omega) 4
                omega))
            (fun _ hs => hs)
            (fun s s₂ _ ⟨s₁, ⟨⟨_, _, hflji, hflm, hff, hjt, hsplit, haux, hdrop, hany⟩,
                hfi₁, ⟨hsw₁, hclr₁⟩, hother₁, _, _, _, _, _, _, _, _, _, _, _, hvar₁⟩, hs₂⟩ => by
              subst hs₂
              have hji₁ : astk s₁ .jiPrefixRev = astk s .jiPrefixRev := hother₁.apply (by decide)
              have hseg₁ : astk s₁ .seg = astk s .seg := hother₁.apply (by decide)
              have haux₁ : astk s₁ .srcAux = [] := (hother₁.apply (by decide)).trans haux
              have hpred_eq : pred (astk s .jiPrefixRev).length = checkTaggedI4 (astk s .segWork) := by
                dsimp only [pred]; rw [hjt, Bool.true_and, hdrop]
              have hflm₁ : s₁.var.flagLoopMain = flm₀ := by rw [hvar₁]; exact hflm
              have hff₁ : s₁.var.flagFinal = ff₀ := by rw [hvar₁]; exact hff
              have hflji₁ : s₁.var.flagLoopJI = true := by rw [hvar₁]; exact hflji
              refine ⟨⟨by change (astk s₁ .jiPrefixRev).reverse ++ astk s₁ .seg = seg₀; rw [hji₁, hseg₁]; exact hsplit,
                haux₁, hsw₁, hclr₁, hflm₁, hff₁, hflji₁,
                by change s₁.var.flagI = pred (astk s₁ .jiPrefixRev).length; rw [hji₁, hfi₁, hpred_eq],
                by change (List.range (astk s₁ .jiPrefixRev).length).any pred = false; rw [hji₁]; exact hany⟩,
                hseg₁, (hother₁.mono (by decide)).trans (StkEqOutside.act_load _ _ _)⟩)
            (fun _ _ => le_rfl)
        have hCopyA :
            Spec (copyA .seg .segWork .srcAux)
              thenJPre
              (fun s s₁ =>
                thenJPre s ∧
                astk s₁ .seg = astk s .seg ∧
                astk s₁ .segWork = astk s .seg ++ astk s .segWork ∧
                astk s₁ .srcAux = [] ∧
                StkEqOutside {.inr .seg, .inr .segWork, .inr .srcAux} s s₁ ∧
                s₁.var = { s.var with curA4 := none })
              (fun s => 4 + 6 * (astk s .seg).length) :=
          Spec.weaken (copyA_spec .seg .segWork .srcAux (by decide) (by decide) (by decide))
            (fun _ ⟨⟨_, haux, _⟩, _⟩ => haux)
            (fun _ _ hs hpost => ⟨hs, hpost⟩)
            (fun _ _ => le_rfl)
        have hCopyCheckLoad :
            Spec (.seq (copyA .seg .segWork .srcAux)
                (.seq checkTaggedI4Prog (.act (.load fun r => { r with flagJI := r.flagI }))))
              thenJPre
              (fun s s' => mid3Pre s' ∧ astk s' .seg = astk s .seg ∧ StkEqOutside jiTouched s s')
              (fun _ => 1036 * (N + 1) ^ 4) := by
          refine Spec.weaken
            (Spec.seq hCopyA hCheckLoad
              (fun s s₁ _ ⟨⟨⟨hsplit, _, hsw, hpre, hflm, hff, hflji, _, hfj_eq, hany⟩, hfj⟩,
                  hseg₁, hsw₁, haux₁, hother₁, hvar₁⟩ => by
                have hji₁ : astk s₁ .jiPrefixRev = astk s .jiPrefixRev := hother₁.apply (by decide)
                have hlen_seg : (astk s .seg).length ≤ N := by
                  have h := congrArg List.length hsplit
                  simp only [List.length_append, List.length_reverse] at h
                  dsimp only [N]; omega
                have hdrop0 : seg₀.drop (astk s .jiPrefixRev).length = astk s .seg := by
                  have hl : (astk s .jiPrefixRev).length = (astk s .jiPrefixRev).reverse.length :=
                    List.length_reverse.symm
                  rw [← hsplit, hl]
                  exact List.drop_left
                refine ⟨⟨(hother₁.apply (by decide)).trans hpre.1,
                  (hother₁.apply (by decide)).trans hpre.2.1,
                  (hother₁.apply (by decide)).trans hpre.2.2.1,
                  (hother₁.apply (by decide)).trans hpre.2.2.2.1,
                  (hother₁.apply (by decide)).trans hpre.2.2.2.2.1,
                  (hother₁.apply (by decide)).trans hpre.2.2.2.2.2.1,
                  (hother₁.apply (by decide)).trans hpre.2.2.2.2.2.2.1,
                  (hother₁.apply (by decide)).trans hpre.2.2.2.2.2.2.2.1,
                  (hother₁.apply (by decide)).trans hpre.2.2.2.2.2.2.2.2.1,
                  (hother₁.apply (by decide)).trans hpre.2.2.2.2.2.2.2.2.2.1,
                  (hother₁.apply (by decide)).trans hpre.2.2.2.2.2.2.2.2.2.2⟩,
                  by rw [hsw₁, hsw, List.append_nil]; exact hlen_seg,
                  by rw [hvar₁]; exact hflji,
                  by rw [hvar₁]; exact hflm,
                  by rw [hvar₁]; exact hff,
                  by rw [hji₁, ← hfj_eq, hfj],
                  by rw [hji₁, hseg₁]; exact hsplit,
                  haux₁,
                  by rw [hsw₁, hsw, List.append_nil, hji₁, hdrop0],
                  by rw [hji₁]; exact hany⟩)
              (totalTime := fun _ => 1036 * (N + 1) ^ 4)
              (fun s _ ⟨⟨hsplit, _⟩, _⟩ _ => by
                have hlen_seg : (astk s .seg).length ≤ N := by
                  have h := congrArg List.length hsplit
                  simp only [List.length_append, List.length_reverse] at h
                  dsimp only [N]; omega
                omega))
            (fun _ hs => hs)
            (fun _ _ _ ⟨_, ⟨_, hseg₁, _, _, hother₁, _⟩, hs₂, hseg₂, hother₂⟩ =>
              ⟨hs₂, hseg₂.trans hseg₁, (hother₁.mono (by decide)).trans hother₂⟩)
            (fun _ _ => le_rfl)
        refine Spec.iteBounds
          (pre := step3Pre)
          hCopyCheckLoad
          (Spec.weaken (Spec.act .nop)
            (fun _ _ => trivial)
            (fun s s' ⟨⟨hsplit, haux, hsw, hpre, hflm, hff, hflji, hfji, hfj_eq, hany⟩, hfj⟩ heq => by
              rw [heq]
              have hpred_f : pred (astk s .jiPrefixRev).length = false := by
                dsimp only [pred]; rw [← hfj_eq, hfj]; rfl
              refine ⟨⟨hsplit, haux, hsw, hpre, hflm, hff, hflji,
                by dsimp [Act.eval]; rw [hfji, hpred_f], hany⟩, rfl, StkEqOutside.refl _ _⟩)
            (fun _ _ => le_rfl))
          _ (fun _ => 1040 * (N + 1) ^ 4)
          (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
          (fun _ _ _ => by omega) (fun _ _ _ => by omega)
      have hStep34 :
          Spec (.seq (.ite (fun r => r.flagJ)
                (.seq (copyA .seg .segWork .srcAux)
                  (.seq checkTaggedI4Prog
                    (.act (.load fun r => { r with flagJI := r.flagI }))))
                (.act .nop))
              (.ite (fun r => r.flagJI)
                (.act (.load fun r => { r with flagLoopJI := false }))
                (.seq (.act (popA .seg fun r x => { r with curA4 := x }))
                  (.ite (fun r => r.curA4.isSome)
                    (.act (pushA .jiPrefixRev fun r => r.curA4.getD .sep))
                    (.act (.load fun r => { r with flagLoopJI := false }))))))
            step3Pre
            stepPost
            (fun _ => 1050 * (N + 1) ^ 4) := by
        exact Spec.weaken
          (Spec.seq hStep3 hTail (fun _ _ _ h => h.1) (totalTime := fun _ => 1050 * (N + 1) ^ 4)
            (fun _ _ _ _ => by omega))
          (fun _ hs => hs)
          (fun s s₂ hs ⟨s₁, ⟨hmid₁, hseg₁, hother₁⟩, ⟨hinv₂, hμ₂, hother₂⟩⟩ => by
            refine ⟨hinv₂, ?_, hother₁.trans hother₂⟩
            have hμ_eq : μJI s₁ = μJI s := by
              dsimp only [μJI]
              rw [hseg₁, hmid₁.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.1]
            exact lt_of_lt_of_eq hμ₂ hμ_eq)
          (fun _ _ => le_rfl)
      let step2Pre : SrcState → Prop := fun s =>
        (astk s .jiPrefixRev).reverse ++ astk s .seg = seg₀ ∧
        astk s .srcAux = [] ∧
        astk s .segWork = (astk s .jiPrefixRev).reverse ∧
        taggedScratchPre s ∧
        s.var.flagLoopMain = flm₀ ∧
        s.var.flagFinal = ff₀ ∧
        s.var.flagLoopJI = true ∧
        s.var.flagJI = false ∧
        (List.range (astk s .jiPrefixRev).length).any pred = false
      have hStep234 :
          Spec (.seq checkTaggedJ4Prog
              (.seq (.ite (fun r => r.flagJ)
                  (.seq (copyA .seg .segWork .srcAux)
                    (.seq checkTaggedI4Prog
                      (.act (.load fun r => { r with flagJI := r.flagI }))))
                  (.act .nop))
                (.ite (fun r => r.flagJI)
                  (.act (.load fun r => { r with flagLoopJI := false }))
                  (.seq (.act (popA .seg fun r x => { r with curA4 := x }))
                    (.ite (fun r => r.curA4.isSome)
                      (.act (pushA .jiPrefixRev fun r => r.curA4.getD .sep))
                      (.act (.load fun r => { r with flagLoopJI := false })))))))
            step2Pre
            stepPost
            (fun _ => 2080 * (N + 1) ^ 4) := by
        have hj : Spec checkTaggedJ4Prog step2Pre
            (fun s s₁ =>
              step2Pre s ∧
              s₁.var.flagJ = checkTaggedJ4 (astk s .segWork) ∧
              taggedScratchCleared s₁ ∧
              StkEqOutside {.inr .segWork, .inl .word, .inl .maskCtr, .inl .maskBits,
                .inl .maskBits1, .inl .maskBits2, .inl .idx1, .inl .idx2,
                .inl .w1, .inl .w2, .inl .boolAux1, .inl .boolAux2} s s₁ ∧
              ∃ cb cb2 ca4 fpar feq fbit ff fo fne fb lb, s₁.var =
                { s.var with
                  curBool := cb, curBool2 := cb2, curA4 := ca4, flagParity := fpar,
                  flagEq := feq, flagBit := fbit, flagFound := ff, flagOk := fo,
                  flagNonempty := fne, firstBit := fb, lastBit := lb,
                  flagJ := checkTaggedJ4 (astk s .segWork) })
            (fun s => 1024 * ((astk s .segWork).length + 1) ^ 4) :=
          Spec.weaken checkTaggedJ4Prog_spec
            (fun _ hs => hs.2.2.2.1) (fun _ _ hs hpost => ⟨hs, hpost⟩) (fun _ _ => le_rfl)
        refine Spec.weaken
          (Spec.seq hj hStep34
            (fun s s₁ _ ⟨⟨hsplit, haux, hsw, _, hflm, hff, hflji, hfji, hany⟩,
                hfj₁, ⟨hsw₁, hclr₁⟩, hother₁, _, _, _, _, _, _, _, _, _, _, _, hvar₁⟩ => by
              have hji₁ : astk s₁ .jiPrefixRev = astk s .jiPrefixRev := hother₁.apply (by decide)
              have hseg₁ : astk s₁ .seg = astk s .seg := hother₁.apply (by decide)
              have haux₁ : astk s₁ .srcAux = [] := (hother₁.apply (by decide)).trans haux
              have htake0 : astk s .segWork = seg₀.take (astk s .jiPrefixRev).length := by
                have hl : (astk s .jiPrefixRev).length = (astk s .jiPrefixRev).reverse.length :=
                  List.length_reverse.symm
                rw [hsw, ← hsplit, hl]
                exact List.take_left.symm
              refine ⟨by rw [hji₁, hseg₁]; exact hsplit, haux₁, hsw₁, hclr₁,
                by rw [hvar₁]; exact hflm, by rw [hvar₁]; exact hff,
                by rw [hvar₁]; exact hflji, by rw [hvar₁]; exact hfji,
                by rw [hfj₁, htake0, hji₁], by rw [hji₁]; exact hany⟩)
            (totalTime := fun _ => 2080 * (N + 1) ^ 4)
            (fun s _ ⟨hsplit, _, hsw, _⟩ _ => by
              have hji_le : (astk s .jiPrefixRev).length ≤ N := by
                have h := congrArg List.length hsplit
                simp only [List.length_append, List.length_reverse] at h
                dsimp only [N]; omega
              have hsw_le : (astk s .segWork).length ≤ N := by
                rw [hsw, List.length_reverse]; exact hji_le
              have hpow : ((astk s .segWork).length + 1) ^ 4 ≤ (N + 1) ^ 4 :=
                Nat.pow_le_pow_left (by omega) 4
              omega))
          (fun _ hs => hs)
          (fun s s₂ _ ⟨s₁, ⟨_, _, _, hother₁, _, _, _, _, _, _, _, _, _, _, _, hvar₁⟩, ⟨hinv₂, hμ₂, hother₂⟩⟩ => by
            refine ⟨hinv₂, ?_, (hother₁.mono (by decide)).trans hother₂⟩
            have hμ_eq : μJI s₁ = μJI s := by
              dsimp only [μJI]
              have hseg_eq : astk s₁ .seg = astk s .seg := hother₁.apply (by decide)
              rw [hseg_eq, hvar₁]
            exact lt_of_lt_of_eq hμ₂ hμ_eq)
          (fun _ _ => le_rfl)
      have hcp :
          Spec copyPrefixFromRev4Prog
            (fun s => invJI s ∧ s.var.flagLoopJI = true)
            (fun s s₁ =>
              (invJI s ∧ s.var.flagLoopJI = true) ∧
              astk s₁ .jiPrefixRev = astk s .jiPrefixRev ∧
              astk s₁ .segWork = (astk s .jiPrefixRev).reverse ∧
              astk s₁ .srcAux = [] ∧
              StkEqOutside {.inr .jiPrefixRev, .inr .segWork, .inr .srcAux} s s₁ ∧
              s₁.var = { s.var with curA4 := none })
            (fun s => 4 + 5 * (astk s .jiPrefixRev).length) :=
        Spec.weaken copyPrefixFromRev4Prog_spec
          (fun _ ⟨⟨_, haux, hsw, _⟩, _⟩ => ⟨haux, hsw⟩)
          (fun _ _ hs hpost => ⟨hs, hpost⟩)
          (fun _ _ => le_rfl)
      exact Spec.weaken
        (Spec.seq hcp hStep234
          (fun s s₁ _ ⟨⟨⟨hsplit, _, _, hpre, hflm, hff, hif⟩, hflji⟩,
              hji₁, hsw₁, haux₁, hother₁, hvar₁⟩ => by
            simp only [hflji, ↓reduceIte] at hif
            obtain ⟨hfji, hany⟩ := hif
            have hpre₁ : taggedScratchPre s₁ :=
              ⟨(hother₁.apply (by decide)).trans hpre.1,
               (hother₁.apply (by decide)).trans hpre.2.1,
               (hother₁.apply (by decide)).trans hpre.2.2.1,
               (hother₁.apply (by decide)).trans hpre.2.2.2.1,
               (hother₁.apply (by decide)).trans hpre.2.2.2.2.1,
               (hother₁.apply (by decide)).trans hpre.2.2.2.2.2.1,
               (hother₁.apply (by decide)).trans hpre.2.2.2.2.2.2.1,
               (hother₁.apply (by decide)).trans hpre.2.2.2.2.2.2.2.1,
               (hother₁.apply (by decide)).trans hpre.2.2.2.2.2.2.2.2.1,
               (hother₁.apply (by decide)).trans hpre.2.2.2.2.2.2.2.2.2.1,
               (hother₁.apply (by decide)).trans hpre.2.2.2.2.2.2.2.2.2.2⟩
            have hseg_eq : astk s₁ .seg = astk s .seg := hother₁.apply (by decide)
            refine ⟨by rw [hji₁, hseg_eq]; exact hsplit,
              haux₁, by rw [hsw₁, hji₁], hpre₁,
              by rw [hvar₁]; exact hflm,
              by rw [hvar₁]; exact hff,
              by rw [hvar₁]; exact hflji,
              by rw [hvar₁]; exact hfji,
              by rw [hji₁]; exact hany⟩)
          (totalTime := fun _ => bodyB)
          (fun s _ ⟨⟨hsplit, _⟩, _⟩ _ => by
            have hji_le : (astk s .jiPrefixRev).length ≤ N := by
              have h := congrArg List.length hsplit
              simp only [List.length_append, List.length_reverse] at h
              dsimp only [N]; omega
            dsimp only [bodyB]; omega))
        (fun _ hs => hs)
        (fun s s₂ _ ⟨s₁, ⟨_, _, _, _, hother₁, hvar₁⟩, ⟨hinv₂, hμ₂, hother₂⟩⟩ => by
          refine ⟨hinv₂, ?_, (hother₁.mono (by decide)).trans hother₂⟩
          have hμ_eq : μJI s₁ = μJI s := by
            dsimp only [μJI]
            have hseg_eq : astk s₁ .seg = astk s .seg := hother₁.apply (by decide)
            rw [hseg_eq, hvar₁]
          exact lt_of_lt_of_eq hμ₂ hμ_eq)
        (fun _ _ => le_rfl)
    have hWhileJI :
        Spec (.while (fun r => r.flagLoopJI) bodyJI)
          invJI
          (fun s s' => invJI s' ∧ s'.var.flagLoopJI = false ∧ StkEqOutside jiTouched s s')
          (fun s => 1 + (bodyB + 1) * μJI s) :=
      Spec.while invJI μJI stepPost
        (fun s s' => invJI s' ∧ s'.var.flagLoopJI = false ∧ StkEqOutside jiTouched s s')
        (fun _ => bodyB) (fun s => 1 + (bodyB + 1) * μJI s)
        hBodyJI
        (fun s s' _ _ ⟨hinv', hμ, hother'⟩ => by
          refine ⟨hinv', hμ, fun s'' ⟨hinv'', hfl'', hother''⟩ =>
            ⟨hinv'', hfl'', hother'.trans hother''⟩, ?_⟩
          have hmul : (bodyB + 1) * μJI s' + (bodyB + 1) ≤ (bodyB + 1) * μJI s := by
            rw [← Nat.mul_succ]
            exact Nat.mul_le_mul_left _ hμ
          omega)
        (fun s hinv hc => ⟨⟨hinv, hc, StkEqOutside.refl _ _⟩, by omega⟩)
    have hClear :
        Spec (.seq (clearA .seg) (clearA .jiPrefixRev))
          (fun s => invJI s ∧ s.var.flagLoopJI = false)
          (fun s s' =>
            s'.var.flagJI = checkLangMulJI4 seg₀ ∧
            astk s' .seg = [] ∧
            astk s' .jiPrefixRev = [] ∧
            astk s' .segWork = [] ∧
            astk s' .srcAux = [] ∧
            taggedScratchPre s' ∧
            StkEqOutside jiTouched s s' ∧
            s'.var.flagLoopMain = flm₀ ∧
            s'.var.flagFinal = ff₀)
          (fun _ => 4 + 4 * N) := by
      let clearPre : SrcState → Prop := fun s => invJI s ∧ s.var.flagLoopJI = false
      have hcSeg :
          Spec (clearA .seg)
            clearPre
            (fun s s' =>
              clearPre s ∧
              astk s' .seg = [] ∧
              StkEqOutside {.inr .seg} s s' ∧
              s'.var = { s.var with curA4 := none })
            (fun s => 2 + 2 * (astk s .seg).length) :=
        Spec.weaken (clearA_spec .seg) (fun _ _ => trivial) (fun _ _ hs h => ⟨hs, h⟩) (fun _ _ => le_rfl)
      exact Spec.weaken
        (Spec.seq hcSeg (clearA_spec .jiPrefixRev)
          (fun _ _ _ _ => trivial)
          (totalTime := fun _ => 4 + 4 * N)
          (fun s s₁ ⟨⟨hsplit, _⟩, _⟩ ⟨_, _, hother₁, _⟩ => by
            have hlen_sp := congrArg List.length hsplit
            simp only [List.length_append, List.length_reverse] at hlen_sp
            have hji₁ : astk s₁ .jiPrefixRev = astk s .jiPrefixRev := hother₁.apply (by decide)
            rw [hji₁]
            dsimp only [N]; omega))
        (fun _ hs => hs)
        (fun s s₂ ⟨⟨hsplit, haux, hsw, hpre, hflm, hff, hif⟩, hflji⟩
            ⟨s₁, ⟨_, hseg₁, hother₁, hvar₁⟩, ⟨hji₂, hother₂, hvar₂⟩⟩ => by
          simp [hflji] at hif
          have hother_small : StkEqOutside {.inr .seg, .inr .jiPrefixRev} s s₂ :=
            (hother₁.mono (by decide)).trans (hother₂.mono (by decide))
          have hother : StkEqOutside jiTouched s s₂ := hother_small.mono (by decide)
          refine ⟨by rw [hvar₂, hvar₁]; exact hif,
            (hother₂.apply (by decide)).trans hseg₁,
            hji₂,
            (hother_small.apply (by decide)).trans hsw,
            (hother_small.apply (by decide)).trans haux,
            ⟨(hother_small.apply (by decide)).trans hpre.1,
             (hother_small.apply (by decide)).trans hpre.2.1,
             (hother_small.apply (by decide)).trans hpre.2.2.1,
             (hother_small.apply (by decide)).trans hpre.2.2.2.1,
             (hother_small.apply (by decide)).trans hpre.2.2.2.2.1,
             (hother_small.apply (by decide)).trans hpre.2.2.2.2.2.1,
             (hother_small.apply (by decide)).trans hpre.2.2.2.2.2.2.1,
             (hother_small.apply (by decide)).trans hpre.2.2.2.2.2.2.2.1,
             (hother_small.apply (by decide)).trans hpre.2.2.2.2.2.2.2.2.1,
             (hother_small.apply (by decide)).trans hpre.2.2.2.2.2.2.2.2.2.1,
             (hother_small.apply (by decide)).trans hpre.2.2.2.2.2.2.2.2.2.2⟩,
            hother,
            by rw [hvar₂, hvar₁]; exact hflm,
            by rw [hvar₂, hvar₁]; exact hff⟩)
        (fun _ _ => le_rfl)
    have hWhileClear :
        Spec (.seq (.while (fun r => r.flagLoopJI) bodyJI) (.seq (clearA .seg) (clearA .jiPrefixRev)))
          invJI
          (fun s s' =>
            s'.var.flagJI = checkLangMulJI4 seg₀ ∧
            astk s' .seg = [] ∧
            astk s' .jiPrefixRev = [] ∧
            astk s' .segWork = [] ∧
            astk s' .srcAux = [] ∧
            taggedScratchPre s' ∧
            StkEqOutside jiTouched s s' ∧
            s'.var.flagLoopMain = flm₀ ∧
            s'.var.flagFinal = ff₀)
          (fun s => (1 + (bodyB + 1) * μJI s) + (4 + 4 * N)) :=
      Spec.weaken
        (Spec.seq hWhileJI hClear
          (fun _ _ _ ⟨hinv, hfl, _⟩ => ⟨hinv, hfl⟩)
          (totalTime := fun s => (1 + (bodyB + 1) * μJI s) + (4 + 4 * N))
          (fun _ _ _ _ => le_rfl))
        (fun _ hs => hs)
        (fun _ _ _ ⟨s₁, ⟨_, _, hother₁⟩, hji, hseg, hjip, hsw, haux, hpre, hother₂, hflm, hff⟩ =>
          ⟨hji, hseg, hjip, hsw, haux, hpre, hother₁.trans hother₂, hflm, hff⟩)
        (fun _ _ => le_rfl)
    let initPre : SrcState → Prop := fun s =>
      astk s .seg = seg₀ ∧ s.var.flagLoopMain = flm₀ ∧ s.var.flagFinal = ff₀ ∧
      taggedScratchPre s ∧ astk s .srcAux = [] ∧ astk s .segWork = [] ∧ astk s .jiPrefixRev = []
    have hInit :
        Spec (.act (.load fun r => { r with flagJI := false, flagLoopJI := true }))
          initPre
          (fun s s₁ =>
            s₁ = (Act.load (K := SrcStkId) (Γ := SrcStkAlpha)
              fun r => { r with flagJI := false, flagLoopJI := true }).eval s ∧ initPre s)
          (fun _ => 1) :=
      Spec.weaken (Spec.act (K := SrcStkId) (Γ := SrcStkAlpha) _) (fun _ _ => trivial)
        (fun _ _ hs heq => ⟨heq, hs⟩) (fun _ _ => le_rfl)
    refine Spec.weaken
      (Spec.seq hInit hWhileClear
        (fun s s₁ _ ⟨hs₁, hseg₀, hflm₀, hff₀, hpre₀, haux₀, hsw₀, hji₀⟩ => by
          subst hs₁
          refine ⟨by change (astk s .jiPrefixRev).reverse ++ astk s .seg = seg₀; rw [hji₀, hseg₀]; rfl,
            haux₀, hsw₀, hpre₀, hflm₀, hff₀, ?_⟩
          dsimp [Act.eval, astk]
          dsimp only [astk] at hji₀
          refine ⟨rfl, ?_⟩
          rw [hji₀]; rfl)
        (totalTime := fun _ => C_ji * (seg₀.length + 1) ^ 5)
        (fun s s₁ ⟨hseg₀, _⟩ ⟨hs₁, _⟩ => by
          subst hs₁
          have hμ₁ : μJI ((Act.load (K := SrcStkId) (Γ := SrcStkAlpha)
              fun r => { r with flagJI := false, flagLoopJI := true }).eval s) = N + 1 := by
            dsimp only [μJI, astk, Act.eval]
            dsimp only [astk] at hseg₀
            rw [hseg₀]; simp [N]
          rw [hμ₁]
          have h1 : (bodyB + 1) * (N + 1) ≤ (2101 * (N + 1) ^ 4) * (N + 1) :=
            Nat.mul_le_mul_right _ (by dsimp only [bodyB]; omega)
          have h2 : (2101 * (N + 1) ^ 4) * (N + 1) = 2101 * (N + 1) ^ 5 := by
            rw [Nat.mul_assoc, ← Nat.pow_succ]
          have hpow5 : N + 1 ≤ (N + 1) ^ 5 := Nat.le_self_pow (by decide) _
          dsimp only [N, C_ji] at *
          omega))
      (fun _ hs => hs)
      (fun s s₂ _ ⟨s₁, ⟨hs₁, _⟩, hpost⟩ => by
        subst hs₁
        exact hpost)
      (fun _ _ => le_rfl)
  exact ⟨fun m emb next hcomp s ⟨hpre, haux, hsw, hji⟩ =>
    let r := (hFor (astk s .seg) s.var.flagLoopMain s.var.flagFinal).run m emb next hcomp s
      ⟨rfl, rfl, rfl, hpre, haux, hsw, hji⟩
    ⟨r.final, r.ok, r.eval⟩⟩

/-- Linear-time specification for `readSegUntilSepProg`, matching `splitFirstSep`. -/
def readSegUntilSepProg_spec :
    Spec readSegUntilSepProg
      (fun s => astk s .srcAux = [] ∧ astk s .seg = [])
      (fun s s' =>
        astk s' .srcAux = [] ∧
        StkEqOutside {.inr .src, .inr .srcAux, .inr .seg} s s' ∧
        (∃ ca4, s'.var = { s.var with curA4 := ca4, flagEnd := s'.var.flagEnd }) ∧
        match splitFirstSep (astk s .src) with
        | none => s'.var.flagEnd = true ∧ astk s' .seg = astk s .src ∧ astk s' .src = []
        | some (seg, rest) => s'.var.flagEnd = false ∧ astk s' .seg = seg ∧ astk s' .src = rest)
      (fun s => 6 + 5 * (astk s .src).length) := by
  have hFor (origSrc : List A4) :
      Spec readSegUntilSepProg
        (fun s => astk s .src = origSrc ∧ astk s .srcAux = [] ∧ astk s .seg = [])
        (fun s s' =>
          astk s' .srcAux = [] ∧
          StkEqOutside {.inr .src, .inr .srcAux, .inr .seg} s s' ∧
          (∃ ca4, s'.var = { s.var with curA4 := ca4, flagEnd := s'.var.flagEnd }) ∧
          match splitFirstSep origSrc with
          | none => s'.var.flagEnd = true ∧ astk s' .seg = origSrc ∧ astk s' .src = []
          | some (seg, rest) => s'.var.flagEnd = false ∧ astk s' .seg = seg ∧ astk s' .src = rest)
        (fun _ => 6 + 5 * origSrc.length) := by
    let cond : SrcReg → Bool := fun r => r.curA4.isSome && (r.curA4 != some .sep)
    let bodyAct : SrcAct :=
      .seq (popA .src fun r x => { r with curA4 := x })
        (.seq (pushA .srcAux fun r => r.curA4.getD .sep)
          (peekA .src fun r x => { r with curA4 := x }))
    let inv : SrcState → Prop := fun s =>
      s.var.curA4 = (astk s .src).head? ∧
      (astk s .srcAux).reverse ++ astk s .src = origSrc ∧
      TaggedLetter.sep ∉ astk s .srcAux ∧
      astk s .seg = []
    let μ : SrcState → ℕ := fun s => (astk s .src).length
    let loopPost : SrcState → SrcState → Prop := fun s s' =>
      (astk s' .srcAux).reverse ++ astk s' .src = origSrc ∧
      TaggedLetter.sep ∉ astk s' .srcAux ∧
      astk s' .seg = [] ∧
      (astk s' .src = [] ∨ ∃ rest, astk s' .src = .sep :: rest) ∧
      StkEqOutside {.inr .src, .inr .srcAux} s s' ∧
      ∃ ca4, s'.var = { s.var with curA4 := ca4 }
    have hLoop :
        Spec (.while cond (.act bodyAct)) inv loopPost (fun s => 1 + 2 * μ s) := by
      refine computableWhile inv μ (fun s s' => s' = bodyAct.eval s) loopPost
        (fun _ => 1) (fun s => 1 + 2 * μ s)
        (Spec.weaken (Spec.act (K := SrcStkId) (Γ := SrcStkAlpha) bodyAct)
          (fun _ _ => trivial) (fun _ _ _ h => h) (fun _ _ => le_rfl))
        ?_ ?_
      · intro s s' ⟨hcur, hsplit, hns, hseg⟩ hc heq
        subst heq
        cases hsrc : astk s .src with
        | nil => rw [hsrc] at hcur; simp [cond, hcur] at hc
        | cons x xs =>
          have hne_sep : x ≠ .sep := by
            intro hxsep
            rw [hsrc, hxsep] at hcur
            simp [cond, hcur] at hc
          have heval := step_readSegBody4_eval s x xs hsrc
          have hsrc' : astk (bodyAct.eval s) .src = xs := by
            dsimp [bodyAct]; rw [heval]; dsimp [astk]
            rw [Function.update_of_ne (by decide), Function.update_self]
          have haux' : astk (bodyAct.eval s) .srcAux = x :: astk s .srcAux := by
            dsimp [bodyAct]; rw [heval]; dsimp [astk]; rw [Function.update_self]
          have hseg' : astk (bodyAct.eval s) .seg = [] := by
            dsimp [bodyAct]; rw [heval]; dsimp [astk]
            rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
            exact hseg
          have hcur' : (bodyAct.eval s).var.curA4 = (astk (bodyAct.eval s) .src).head? := by
            rw [hsrc']; dsimp [bodyAct]; rw [heval]
          have hinv' : inv (bodyAct.eval s) := by
            refine ⟨hcur', ?_, ?_, hseg'⟩
            · rw [haux', hsrc', List.reverse_cons, List.append_assoc, List.singleton_append]
              simpa [hsrc] using hsplit
            · rw [haux', List.mem_cons]
              rintro (h | hm)
              · exact hne_sep h.symm
              · exact hns hm
          have hμ : μ (bodyAct.eval s) < μ s := by
            dsimp [μ]; rw [hsrc', hsrc]; simp
          have hstep_out : StkEqOutside {.inr .src, .inr .srcAux} s (bodyAct.eval s) := by
            intro j hj
            dsimp [bodyAct]; rw [heval]
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
            dsimp only
            rw [Function.update_of_ne hj.2, Function.update_of_ne hj.1]
          have hpost : ∀ s'', loopPost (bodyAct.eval s) s'' → loopPost s s'' := by
            intro s'' ⟨hsp'', hns'', hseg'', hcase'', hother'', ca4'', hvar''⟩
            refine ⟨hsp'', hns'', hseg'', hcase'', hstep_out.trans hother'', ca4'', ?_⟩
            rw [hvar'']; dsimp [bodyAct]; rw [heval]
          have htime : 1 + 1 + (1 + 2 * μ (bodyAct.eval s)) ≤ 1 + 2 * μ s := by
            dsimp [μ]; rw [hsrc', hsrc]; simp; omega
          exact ⟨hinv', hμ, hpost, htime⟩
      · intro s ⟨hcur, hsplit, hns, hseg⟩ hnc
        have hcase : astk s .src = [] ∨ ∃ rest, astk s .src = .sep :: rest := by
          cases hsrc : astk s .src with
          | nil => exact Or.inl rfl
          | cons x xs =>
            rw [hsrc] at hcur
            have hxsep : x = .sep := by
              cases x <;> simp [cond, hcur] at hnc ⊢
            exact Or.inr ⟨xs, by rw [hxsep]⟩
        exact ⟨⟨hsplit, hns, hseg, hcase, StkEqOutside.refl _ _, s.var.curA4, by cases s.var; rfl⟩, by omega⟩
    let tailPre : SrcState → Prop := fun s =>
      (astk s .srcAux).reverse ++ astk s .src = origSrc ∧
      TaggedLetter.sep ∉ astk s .srcAux ∧
      astk s .seg = [] ∧
      (astk s .src = [] ∨ ∃ rest, astk s .src = .sep :: rest)
    have hPopFlag :
        Spec (.seq (.act (popA .src fun r x => { r with curA4 := x }))
            (.act (.load fun r => { r with flagEnd := !(r.curA4 == some .sep) })))
          (fun _ => True)
          (fun s s' =>
            astk s' .src = (astk s .src).tail ∧
            StkEqOutside {.inr .src} s s' ∧
            s'.var = { s.var with
              curA4 := (astk s .src).head?
              flagEnd := !((astk s .src).head? == some .sep) })
          (fun _ => 2) :=
      Spec.weaken
        (Spec.seq (Spec.act (K := SrcStkId) (Γ := SrcStkAlpha) _)
          (Spec.act (K := SrcStkId) (Γ := SrcStkAlpha) _)
          (fun _ _ _ _ => trivial) (totalTime := fun _ => 2) (fun _ _ _ _ => le_rfl))
        (fun _ hs => hs)
        (fun s s₂ _ ⟨s₁, hs₁, hs₂⟩ => by
          subst hs₁ hs₂
          exact ⟨by dsimp [astk, Act.eval, popA]; rw [Function.update_self],
            (StkEqOutside.act_pop (by decide) _).trans (StkEqOutside.act_load _ _ _), rfl⟩)
        (fun _ _ => le_rfl)
    have hMovePopFlag :
        Spec (.seq (moveRevA .srcAux .seg)
            (.seq (.act (popA .src fun r x => { r with curA4 := x }))
              (.act (.load fun r => { r with flagEnd := !(r.curA4 == some .sep) }))))
          tailPre
          (fun s s' =>
            astk s' .srcAux = [] ∧
            StkEqOutside {.inr .src, .inr .srcAux, .inr .seg} s s' ∧
            (∃ ca4, s'.var = { s.var with curA4 := ca4, flagEnd := s'.var.flagEnd }) ∧
            match splitFirstSep origSrc with
            | none => s'.var.flagEnd = true ∧ astk s' .seg = origSrc ∧ astk s' .src = []
            | some (seg, rest) => s'.var.flagEnd = false ∧ astk s' .seg = seg ∧ astk s' .src = rest)
          (fun s => 4 + 3 * (astk s .srcAux).length) := by
      have hm :
          Spec (moveRevA .srcAux .seg)
            tailPre
            (fun s s₁ =>
              tailPre s ∧
              astk s₁ .srcAux = [] ∧
              astk s₁ .seg = (astk s .srcAux).reverse ++ astk s .seg ∧
              StkEqOutside {.inr .srcAux, .inr .seg} s s₁ ∧
              s₁.var = { s.var with curA4 := none })
            (fun s => 2 + 3 * (astk s .srcAux).length) :=
        Spec.weaken (moveRevA_spec .srcAux .seg (by decide))
          (fun _ _ => trivial) (fun _ _ hs hpost => ⟨hs, hpost⟩) (fun _ _ => le_rfl)
      refine Spec.weaken
        (Spec.seq hm hPopFlag (fun _ _ _ _ => trivial)
          (totalTime := fun s => 4 + 3 * (astk s .srcAux).length)
          (fun _ _ _ _ => by omega))
        (fun _ hs => hs)
        (fun s s₂ _ ⟨s₁, ⟨⟨hsplit, hns, hseg₀, hcase⟩, haux₁, hseg₁, hother₁, hvar₁⟩,
            ⟨hsrc₂, hother₂, hvar₂⟩⟩ => by
          have hsrc₁ : astk s₁ .src = astk s .src := hother₁.apply (by decide)
          have haux₂ : astk s₂ .srcAux = [] := (hother₂.apply (by decide)).trans haux₁
          have hseg₂ : astk s₂ .seg = (astk s .srcAux).reverse := by
            have hseg_eq : astk s₂ .seg = astk s₁ .seg := hother₂.apply (by decide)
            rw [hseg_eq]
            simpa [hseg₀] using hseg₁
          have hns_rev : TaggedLetter.sep ∉ (astk s .srcAux).reverse := by
            simpa [List.mem_reverse] using hns
          refine ⟨haux₂, (hother₁.mono (by decide)).trans (hother₂.mono (by decide)),
            ⟨s₂.var.curA4, by rw [hvar₂, hvar₁]⟩, ?_⟩
          rcases hcase with hnil | ⟨rest, hsep⟩
          · have horig : origSrc = (astk s .srcAux).reverse := by simpa [hnil] using hsplit.symm
            have hsf : splitFirstSep origSrc = none :=
              (splitFirstSep_none_iff origSrc).mpr (by rw [horig]; exact hns_rev)
            rw [hsf]
            refine ⟨by rw [hvar₂, hsrc₁, hnil]; rfl, by rw [hseg₂, horig], by rw [hsrc₂, hsrc₁, hnil]; rfl⟩
          · have horig : origSrc = (astk s .srcAux).reverse ++ .sep :: rest := by
              rw [← hsplit, hsep]
            have hsf : splitFirstSep origSrc = some ((astk s .srcAux).reverse, rest) := by
              rw [horig]; exact splitFirstSep_append_sep _ _ hns_rev
            rw [hsf]
            refine ⟨by rw [hvar₂, hsrc₁, hsep]; rfl, hseg₂, by rw [hsrc₂, hsrc₁, hsep]; rfl⟩)
        (fun _ _ => le_rfl)
    have hLoopTail :
        Spec (.seq (.while cond (.act bodyAct))
            (.seq (moveRevA .srcAux .seg)
              (.seq (.act (popA .src fun r x => { r with curA4 := x }))
                (.act (.load fun r => { r with flagEnd := !(r.curA4 == some .sep) })))))
          inv
          (fun s s' =>
            astk s' .srcAux = [] ∧
            StkEqOutside {.inr .src, .inr .srcAux, .inr .seg} s s' ∧
            (∃ ca4, s'.var = { s.var with curA4 := ca4, flagEnd := s'.var.flagEnd }) ∧
            match splitFirstSep origSrc with
            | none => s'.var.flagEnd = true ∧ astk s' .seg = origSrc ∧ astk s' .src = []
            | some (seg, rest) => s'.var.flagEnd = false ∧ astk s' .seg = seg ∧ astk s' .src = rest)
          (fun _ => 5 + 5 * origSrc.length) :=
      Spec.weaken
        (Spec.seq hLoop hMovePopFlag
          (fun _ _ _ ⟨hsp, hns, hseg, hcase, _⟩ => ⟨hsp, hns, hseg, hcase⟩)
          (totalTime := fun _ => 5 + 5 * origSrc.length)
          (fun s s₁ ⟨_, hsplit, _⟩ ⟨hsp₁, _⟩ => by
            have h1 := congrArg List.length hsplit
            have h2 := congrArg List.length hsp₁
            simp only [List.length_append, List.length_reverse] at h1 h2
            dsimp only [μ]; omega))
        (fun _ hs => hs)
        (fun _ _ _ ⟨_, ⟨_, _, _, _, hother₁, _, hvar₁⟩, ⟨haux₂, hother₂, ⟨ca4₂, hvar₂⟩, hmatch⟩⟩ =>
          ⟨haux₂, (hother₁.mono (by decide)).trans hother₂, ⟨ca4₂, by rw [hvar₂, hvar₁]⟩, hmatch⟩)
        (fun _ _ => le_rfl)
    have hPeek :
        Spec (.act (peekA .src fun r x => { r with curA4 := x }))
          (fun s => astk s .src = origSrc ∧ astk s .srcAux = [] ∧ astk s .seg = [])
          (fun s s₁ =>
            s₁ = (peekA .src fun r x => { r with curA4 := x }).eval s ∧
            astk s .src = origSrc ∧ astk s .srcAux = [] ∧ astk s .seg = [])
          (fun _ => 1) :=
      Spec.weaken (Spec.act (K := SrcStkId) (Γ := SrcStkAlpha) _) (fun _ _ => trivial)
        (fun _ _ hs heq => ⟨heq, hs⟩) (fun _ _ => le_rfl)
    refine Spec.weaken
      (Spec.seq hPeek hLoopTail
        (fun s s₁ _ ⟨hs₁, hsrc₀, haux₀, hseg₀⟩ => by
          subst hs₁
          refine ⟨rfl, ?_, ?_, hseg₀⟩
          · change (astk s .srcAux).reverse ++ astk s .src = origSrc
            rw [haux₀, hsrc₀]; rfl
          · change TaggedLetter.sep ∉ astk s .srcAux
            rw [haux₀]; simp)
        (totalTime := fun _ => 6 + 5 * origSrc.length)
        (fun _ _ _ _ => by omega))
      (fun _ hs => hs)
      (fun s s₂ _ ⟨s₁, ⟨hs₁, _⟩, ⟨haux₂, hother₂, ⟨ca4₂, hvar₂⟩, hmatch⟩⟩ => by
        subst hs₁
        exact ⟨haux₂, (StkEqOutside.act_peek _ _ _ _).trans hother₂,
          ⟨ca4₂, by rw [hvar₂]; rfl⟩, hmatch⟩)
      (fun _ _ => le_rfl)
  exact ⟨fun m emb next hcomp s hs =>
    let r := (hFor (astk s .src)).run m emb next hcomp s ⟨rfl, hs⟩
    ⟨r.final, r.ok, r.eval⟩⟩

private def moveSegToWork4Prog_spec :
    Spec (.seq (moveRevA .seg .srcAux) (moveRevA .srcAux .segWork))
      (fun s => astk s .srcAux = [] ∧ astk s .segWork = [])
      (fun s s' =>
        astk s' .seg = [] ∧
        astk s' .srcAux = [] ∧
        astk s' .segWork = astk s .seg ∧
        StkEqOutside {.inr .seg, .inr .srcAux, .inr .segWork} s s' ∧
        s'.var = { s.var with curA4 := none })
      (fun s => 4 + 6 * (astk s .seg).length) := by
  have hm1 :
      Spec (moveRevA .seg .srcAux)
        (fun s => astk s .srcAux = [] ∧ astk s .segWork = [])
        (fun s s₁ =>
          (astk s .srcAux = [] ∧ astk s .segWork = []) ∧
          astk s₁ .seg = [] ∧
          astk s₁ .srcAux = (astk s .seg).reverse ++ astk s .srcAux ∧
          StkEqOutside {.inr .seg, .inr .srcAux} s s₁ ∧
          s₁.var = { s.var with curA4 := none })
        (fun s => 2 + 3 * (astk s .seg).length) :=
    Spec.weaken (moveRevA_spec .seg .srcAux (by decide))
      (fun _ _ => trivial) (fun _ _ hs hpost => ⟨hs, hpost⟩) (fun _ _ => le_rfl)
  refine Spec.weaken
    (Spec.seq hm1 (moveRevA_spec .srcAux .segWork (by decide))
      (fun _ _ _ _ => trivial)
      (totalTime := fun s => 4 + 6 * (astk s .seg).length)
      (fun s s₁ ⟨haux₀, _⟩ ⟨_, _, haux₁, _⟩ => by
        rw [haux₁, haux₀, List.append_nil, List.length_reverse]; omega))
    (fun _ hs => hs)
    (fun s s₂ ⟨haux₀, hsw₀⟩ ⟨s₁, ⟨_, hseg₁, haux₁, hother₁, hvar₁⟩, ⟨haux₂, hsw₂, hother₂, hvar₂⟩⟩ => by
      have hsw₁ : astk s₁ .segWork = [] := (hother₁.apply (by decide)).trans hsw₀
      refine ⟨(hother₂.apply (by decide)).trans hseg₁,
        haux₂,
        by rw [hsw₂, haux₁, haux₀, List.append_nil, List.reverse_reverse, hsw₁, List.append_nil],
        (hother₁.mono (by decide)).trans (hother₂.mono (by decide)),
        by rw [hvar₂, hvar₁]⟩)
    (fun _ _ => le_rfl)

end SubSpecs

section MainSpec

private def mainCleanStk4 (s : SrcState) : Prop :=
  taggedScratchPre s ∧ bstk s .out = [] ∧
  astk s .seg = [] ∧ astk s .segWork = [] ∧ astk s .jiPrefixRev = [] ∧
  astk s .jiSuffix = [] ∧ astk s .srcAux = []

private theorem mainCleanStk4_eq_nil {s : SrcState} (h : mainCleanStk4 s) (k : SrcStkId)
    (hk : k ≠ .inr .src) : s.stk k = [] := by
  rcases h with ⟨hpre, hout, hseg, hsw, hji, hjisuf, haux⟩
  rcases k with bk | sk
  · cases bk <;> simp_all [taggedScratchPre, bstk]
  · cases sk <;> simp_all [astk]

private theorem mainCleanStk4_of_stkEq_src {s₁ s₂ : SrcState}
    (h1 : mainCleanStk4 s₁) (hother : StkEqOutside {.inr .src} s₁ s₂) :
    mainCleanStk4 s₂ :=
  ⟨⟨(hother.apply (by decide)).trans h1.1.1,
    (hother.apply (by decide)).trans h1.1.2.1,
    (hother.apply (by decide)).trans h1.1.2.2.1,
    (hother.apply (by decide)).trans h1.1.2.2.2.1,
    (hother.apply (by decide)).trans h1.1.2.2.2.2.1,
    (hother.apply (by decide)).trans h1.1.2.2.2.2.2.1,
    (hother.apply (by decide)).trans h1.1.2.2.2.2.2.2.1,
    (hother.apply (by decide)).trans h1.1.2.2.2.2.2.2.2.1,
    (hother.apply (by decide)).trans h1.1.2.2.2.2.2.2.2.2.1,
    (hother.apply (by decide)).trans h1.1.2.2.2.2.2.2.2.2.2.1,
    (hother.apply (by decide)).trans h1.1.2.2.2.2.2.2.2.2.2.2⟩,
   (hother.apply (by decide)).trans h1.2.1,
   (hother.apply (by decide)).trans h1.2.2.1,
   (hother.apply (by decide)).trans h1.2.2.2.1,
   (hother.apply (by decide)).trans h1.2.2.2.2.1,
   (hother.apply (by decide)).trans h1.2.2.2.2.2.1,
   (hother.apply (by decide)).trans h1.2.2.2.2.2.2⟩

private noncomputable def mainLoop4Prog_spec (target : Bool) (M : ℕ) :
    Spec (.while (fun r => r.flagLoopMain)
        (.seq readSegUntilSepProg
          (.ite (fun r => r.flagEnd)
            (.seq (.seq (moveRevA .seg .srcAux) (moveRevA .srcAux .segWork))
              (.seq checkTaggedJ4Prog
                (.act (.load fun r => { r with flagFinal := r.flagJ, flagLoopMain := false }))))
            (.seq checkLangMulJI4Prog
              (.ite (fun r => r.flagJI)
                (.seq (clearA .src)
                  (.act (.load fun r => { r with flagFinal := false, flagLoopMain := false })))
                (.act .nop))))))
      (fun s =>
        mainCleanStk4 s ∧ (astk s .src).length ≤ M ∧
        if s.var.flagLoopMain then
          s.var.flagFinal = true ∧ checkInteriorAndEnd4 (astk s .src) = target
        else
          astk s .src = [] ∧ s.var.flagFinal = target)
      (fun _ s' => mainCleanStk4 s' ∧ astk s' .src = [] ∧ s'.var.flagFinal = target)
      (fun s => 1 + (2220 * (M + 1) ^ 5 + 1) * ((astk s .src).length + if s.var.flagLoopMain then 1 else 0)) := by
  have hpow1 : 1 ≤ (M + 1) ^ 5 := Nat.one_le_pow _ _ (by omega)
  have hpowM : M + 1 ≤ (M + 1) ^ 5 := Nat.le_self_pow (by decide) _
  have hpow45 : (M + 1) ^ 4 ≤ (M + 1) ^ 5 := Nat.pow_le_pow_right (by omega) (by decide)
  let invMain : SrcState → Prop := fun s =>
    mainCleanStk4 s ∧ (astk s .src).length ≤ M ∧
    if s.var.flagLoopMain then
      s.var.flagFinal = true ∧ checkInteriorAndEnd4 (astk s .src) = target
    else
      astk s .src = [] ∧ s.var.flagFinal = target
  let μMain : SrcState → ℕ := fun s =>
    (astk s .src).length + if s.var.flagLoopMain then 1 else 0
  let bodyMain : SrcProg :=
    .seq readSegUntilSepProg
      (.ite (fun r => r.flagEnd)
        (.seq (.seq (moveRevA .seg .srcAux) (moveRevA .srcAux .segWork))
          (.seq checkTaggedJ4Prog
            (.act (.load fun r => { r with flagFinal := r.flagJ, flagLoopMain := false }))))
        (.seq checkLangMulJI4Prog
          (.ite (fun r => r.flagJI)
            (.seq (clearA .src)
              (.act (.load fun r => { r with flagFinal := false, flagLoopMain := false })))
            (.act .nop))))
  let bodyB : ℕ := 2220 * (M + 1) ^ 5
  have hBodyMain :
      Spec bodyMain
        (fun s => invMain s ∧ s.var.flagLoopMain = true)
        (fun s s' => invMain s' ∧ μMain s' < μMain s)
        (fun _ => bodyB) := by
    have hFor (origμ : ℕ) :
        Spec bodyMain
          (fun s => invMain s ∧ s.var.flagLoopMain = true ∧ μMain s = origμ)
          (fun _ s' => invMain s' ∧ μMain s' < origμ)
          (fun _ => bodyB) := by
      let afterReadPre : SrcState → Prop := fun s =>
        taggedScratchPre s ∧ bstk s .out = [] ∧
        astk s .segWork = [] ∧ astk s .jiPrefixRev = [] ∧
        astk s .jiSuffix = [] ∧ astk s .srcAux = [] ∧
        s.var.flagLoopMain = true ∧ s.var.flagFinal = true ∧
        (astk s .seg).length ≤ M ∧ (astk s .src).length ≤ M ∧
        if s.var.flagEnd then
          astk s .src = [] ∧ checkTaggedJ4 (astk s .seg) = target ∧ 0 < origμ
        else
          (!checkLangMulJI4 (astk s .seg) && checkInteriorAndEnd4 (astk s .src)) = target ∧
          (astk s .src).length + 1 < origμ
      have hTrueEnd :
          Spec (.seq (.seq (moveRevA .seg .srcAux) (moveRevA .srcAux .segWork))
              (.seq checkTaggedJ4Prog
                (.act (.load fun r => { r with flagFinal := r.flagJ, flagLoopMain := false }))))
            (fun s => afterReadPre s ∧ s.var.flagEnd = true)
            (fun _ s' => invMain s' ∧ μMain s' < origμ)
            (fun _ => 1040 * (M + 1) ^ 5) := by
        let afterMovePre : SrcState → Prop := fun s =>
          taggedScratchPre s ∧ bstk s .out = [] ∧
          astk s .seg = [] ∧ astk s .jiPrefixRev = [] ∧
          astk s .jiSuffix = [] ∧ astk s .srcAux = [] ∧
          astk s .src = [] ∧
          checkTaggedJ4 (astk s .segWork) = target ∧ (astk s .segWork).length ≤ M ∧ 0 < origμ
        have hCheckLoadJ :
            Spec (.seq checkTaggedJ4Prog
                (.act (.load fun r => { r with flagFinal := r.flagJ, flagLoopMain := false })))
              afterMovePre
              (fun _ s' => invMain s' ∧ μMain s' < origμ)
              (fun _ => 1030 * (M + 1) ^ 5) := by
          have hj : Spec checkTaggedJ4Prog afterMovePre
              (fun s s₁ =>
                afterMovePre s ∧
                s₁.var.flagJ = checkTaggedJ4 (astk s .segWork) ∧
                taggedScratchCleared s₁ ∧
                StkEqOutside {.inr .segWork, .inl .word, .inl .maskCtr, .inl .maskBits,
                  .inl .maskBits1, .inl .maskBits2, .inl .idx1, .inl .idx2,
                  .inl .w1, .inl .w2, .inl .boolAux1, .inl .boolAux2} s s₁)
              (fun s => 1024 * ((astk s .segWork).length + 1) ^ 4) :=
            Spec.weaken checkTaggedJ4Prog_spec
              (fun _ hs => hs.1) (fun _ _ hs ⟨hfj, hclr, hother, _⟩ => ⟨hs, hfj, hclr, hother⟩)
              (fun _ _ => le_rfl)
          refine Spec.weaken
            (Spec.seq hj (Spec.act (K := SrcStkId) (Γ := SrcStkAlpha) _)
              (fun _ _ _ _ => trivial)
              (totalTime := fun _ => 1030 * (M + 1) ^ 5)
              (fun s _ ⟨_, _, _, _, _, _, _, _, hlen, _⟩ _ => by
                have hpow : ((astk s .segWork).length + 1) ^ 4 ≤ (M + 1) ^ 4 :=
                  Nat.pow_le_pow_left (by omega) 4
                omega))
            (fun _ hs => hs)
            (fun s s₂ _ ⟨s₁, ⟨⟨hpre, hout, hseg, hji, hjisuf, haux, hsrc, hchk, _, horig⟩,
                hfj₁, ⟨hsw₁, hclr₁⟩, hother₁⟩, hs₂⟩ => by
              subst hs₂
              have hnil₁ : astk s₁ .src = [] := (hother₁.apply (by decide)).trans hsrc
              have hclean₁ : mainCleanStk4 s₁ :=
                ⟨hclr₁, (hother₁.apply (by decide)).trans hout,
                  (hother₁.apply (by decide)).trans hseg, hsw₁,
                  (hother₁.apply (by decide)).trans hji,
                  (hother₁.apply (by decide)).trans hjisuf,
                  (hother₁.apply (by decide)).trans haux⟩
              refine ⟨⟨hclean₁, by change (astk s₁ .src).length ≤ M; rw [hnil₁]; simp, ?_⟩, ?_⟩
              · dsimp [Act.eval]
                exact ⟨hnil₁, hfj₁.trans hchk⟩
              · dsimp only [μMain, Act.eval]; rw [if_neg Bool.false_ne_true]
                change (astk s₁ .src).length + 0 < origμ
                rw [hnil₁]; simp [horig])
            (fun _ _ => le_rfl)
        have hMove2 :
            Spec (.seq (moveRevA .seg .srcAux) (moveRevA .srcAux .segWork))
              (fun s => afterReadPre s ∧ s.var.flagEnd = true)
              (fun s s₁ => (afterReadPre s ∧ s.var.flagEnd = true) ∧
                astk s₁ .seg = [] ∧ astk s₁ .srcAux = [] ∧ astk s₁ .segWork = astk s .seg ∧
                StkEqOutside {.inr .seg, .inr .srcAux, .inr .segWork} s s₁ ∧
                s₁.var = { s.var with curA4 := none })
              (fun s => 4 + 6 * (astk s .seg).length) :=
          Spec.weaken moveSegToWork4Prog_spec
            (fun _ ⟨⟨_, _, hsw, _, _, haux, _⟩, _⟩ => ⟨haux, hsw⟩)
            (fun _ _ hs hpost => ⟨hs, hpost⟩)
            (fun _ _ => le_rfl)
        refine Spec.weaken
          (Spec.seq hMove2 hCheckLoadJ
            (fun s s₁ _ ⟨⟨⟨hpre, hout, _, hji, hjisuf, _, _, _, hseg_le, _, hif⟩, hfe⟩,
                hseg₁, haux₁, hsw₁, hother₁, _⟩ => by
              simp [hfe] at hif
              rcases hif with ⟨hsrc, hchk, horig⟩
              have hpre₁ : taggedScratchPre s₁ :=
                ⟨(hother₁.apply (by decide)).trans hpre.1,
                 (hother₁.apply (by decide)).trans hpre.2.1,
                 (hother₁.apply (by decide)).trans hpre.2.2.1,
                 (hother₁.apply (by decide)).trans hpre.2.2.2.1,
                 (hother₁.apply (by decide)).trans hpre.2.2.2.2.1,
                 (hother₁.apply (by decide)).trans hpre.2.2.2.2.2.1,
                 (hother₁.apply (by decide)).trans hpre.2.2.2.2.2.2.1,
                 (hother₁.apply (by decide)).trans hpre.2.2.2.2.2.2.2.1,
                 (hother₁.apply (by decide)).trans hpre.2.2.2.2.2.2.2.2.1,
                 (hother₁.apply (by decide)).trans hpre.2.2.2.2.2.2.2.2.2.1,
                 (hother₁.apply (by decide)).trans hpre.2.2.2.2.2.2.2.2.2.2⟩
              refine ⟨hpre₁,
                (hother₁.apply (by decide)).trans hout,
                hseg₁,
                (hother₁.apply (by decide)).trans hji,
                (hother₁.apply (by decide)).trans hjisuf,
                haux₁,
                (hother₁.apply (by decide)).trans hsrc,
                by rw [hsw₁]; exact hchk, by rw [hsw₁]; exact hseg_le, horig⟩)
            (totalTime := fun _ => 1040 * (M + 1) ^ 5)
            (fun s _ ⟨⟨_, _, _, _, _, _, _, _, hseg_le, _⟩, _⟩ _ => by omega))
          (fun _ hs => hs)
          (fun _ _ _ ⟨_, _, h⟩ => h)
          (fun _ _ => le_rfl)
      have hFalseCont :
          Spec (.seq checkLangMulJI4Prog
              (.ite (fun r => r.flagJI)
                (.seq (clearA .src)
                  (.act (.load fun r => { r with flagFinal := false, flagLoopMain := false })))
                (.act .nop)))
            (fun s => afterReadPre s ∧ s.var.flagEnd = false)
            (fun _ s' => invMain s' ∧ μMain s' < origμ)
            (fun _ => 2210 * (M + 1) ^ 5) := by
        let afterJIPre : SrcState → Prop := fun s =>
          mainCleanStk4 s ∧ (astk s .src).length ≤ M ∧
          s.var.flagLoopMain = true ∧ s.var.flagFinal = true ∧
          (!s.var.flagJI && checkInteriorAndEnd4 (astk s .src)) = target ∧
          (astk s .src).length + 1 < origμ
        have hClearLoad :
            Spec (.seq (clearA .src)
                (.act (.load fun r => { r with flagFinal := false, flagLoopMain := false })))
              (fun s => afterJIPre s ∧ s.var.flagJI = true)
              (fun _ s' => invMain s' ∧ μMain s' < origμ)
              (fun _ => 3 + 2 * M) := by
          have hcSrc :
              Spec (clearA .src)
                (fun s => afterJIPre s ∧ s.var.flagJI = true)
                (fun s s₁ => (afterJIPre s ∧ s.var.flagJI = true) ∧
                  astk s₁ .src = [] ∧
                  StkEqOutside {.inr .src} s s₁ ∧
                  s₁.var = { s.var with curA4 := none })
                (fun s => 2 + 2 * (astk s .src).length) :=
            Spec.weaken (clearA_spec .src) (fun _ _ => trivial) (fun _ _ hs h => ⟨hs, h⟩) (fun _ _ => le_rfl)
          refine Spec.weaken
            (Spec.seq hcSrc (Spec.act (K := SrcStkId) (Γ := SrcStkAlpha) _)
              (fun _ _ _ _ => trivial)
              (totalTime := fun _ => 3 + 2 * M)
              (fun s _ ⟨⟨_, hlen, _⟩, _⟩ _ => by omega))
            (fun _ hs => hs)
            (fun s s₂ _ ⟨s₁, ⟨⟨⟨hclean, _, _, _, heq, horig⟩, hji_t⟩, hsrc₁, hother₁, _⟩, hs₂⟩ => by
              subst hs₂
              have hclean₁ : mainCleanStk4 s₁ := mainCleanStk4_of_stkEq_src hclean hother₁
              have hft : false = target := by simp [hji_t] at heq; exact heq.symm
              refine ⟨⟨hclean₁, by change (astk s₁ .src).length ≤ M; rw [hsrc₁]; simp, ?_⟩, ?_⟩
              · change if false = true then _ else astk s₁ .src = [] ∧ false = target
                rw [if_neg Bool.false_ne_true]
                exact ⟨hsrc₁, hft⟩
              · dsimp only [μMain, Act.eval]
                change (astk s₁ .src).length + (if false = true then 1 else 0) < origμ
                rw [hsrc₁]; simp; omega)
            (fun _ _ => le_rfl)
        have hIteJI :
            Spec (.ite (fun r => r.flagJI)
                (.seq (clearA .src)
                  (.act (.load fun r => { r with flagFinal := false, flagLoopMain := false })))
                (.act .nop))
              afterJIPre
              (fun _ s' => invMain s' ∧ μMain s' < origμ)
              (fun _ => 4 + 2 * M) :=
          Spec.iteBounds
            (pre := afterJIPre)
            hClearLoad
            (Spec.weaken (Spec.act .nop)
              (fun _ _ => trivial)
              (fun s s' ⟨⟨hclean, hlen, hflm, hff, heq, horig⟩, hji_f⟩ heq_s => by
                change s' = s at heq_s; subst s'
                have hcie : checkInteriorAndEnd4 (astk s .src) = target := by
                  simp [hji_f] at heq; exact heq
                refine ⟨⟨hclean, hlen, ?_⟩, by dsimp [μMain]; rw [if_pos hflm]; exact horig⟩
                rw [if_pos hflm]; exact ⟨hff, hcie⟩)
              (fun _ _ => le_rfl))
            _ (fun _ => 4 + 2 * M)
            (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
            (fun _ _ _ => by omega) (fun _ _ _ => by omega)
        have hCheckJI :
            Spec checkLangMulJI4Prog
              (fun s => afterReadPre s ∧ s.var.flagEnd = false)
              (fun s s₁ => (afterReadPre s ∧ s.var.flagEnd = false) ∧
                s₁.var.flagJI = checkLangMulJI4 (astk s .seg) ∧
                astk s₁ .seg = [] ∧ astk s₁ .jiPrefixRev = [] ∧
                astk s₁ .segWork = [] ∧ astk s₁ .srcAux = [] ∧
                taggedScratchPre s₁ ∧
                StkEqOutside jiTouched s s₁ ∧
                s₁.var.flagLoopMain = s.var.flagLoopMain ∧
                s₁.var.flagFinal = s.var.flagFinal)
              (fun s => C_ji * ((astk s .seg).length + 1) ^ 5) :=
          Spec.weaken checkLangMulJI4Prog_spec
            (fun _ ⟨⟨hpre, _, hsw, hji, _, haux, _⟩, _⟩ => ⟨hpre, haux, hsw, hji⟩)
            (fun _ _ hs hpost => ⟨hs, hpost⟩)
            (fun _ _ => le_rfl)
        refine Spec.weaken
          (Spec.seq hCheckJI hIteJI
            (fun s s₁ _ ⟨⟨⟨_, hout, _, _, hjisuf, _, hflm, hff, _, hsrc_le, hif⟩, hfe⟩,
                hfji₁, hseg₁, hji₁, hsw₁, haux₁, hpre₁, hother₁, hflm₁, hff₁⟩ => by
              simp [hfe] at hif
              have hclean₁ : mainCleanStk4 s₁ :=
                ⟨hpre₁, (hother₁.apply (by decide)).trans hout, hseg₁, hsw₁, hji₁,
                 (hother₁.apply (by decide)).trans hjisuf, haux₁⟩
              have hsrc₁ : astk s₁ .src = astk s .src := hother₁.apply (by decide)
              refine ⟨hclean₁, by rw [hsrc₁]; exact hsrc_le, hflm₁.trans hflm, hff₁.trans hff,
                by rw [hfji₁, hsrc₁]; exact hif.1, by rw [hsrc₁]; exact hif.2⟩)
            (totalTime := fun _ => 2210 * (M + 1) ^ 5)
            (fun s _ ⟨⟨_, _, _, _, _, _, _, _, hseg_le, _⟩, _⟩ _ => by
              have hpow : ((astk s .seg).length + 1) ^ 5 ≤ (M + 1) ^ 5 :=
                Nat.pow_le_pow_left (by omega) 5
              have hcj : C_ji * ((astk s .seg).length + 1) ^ 5 ≤ 2200 * (M + 1) ^ 5 := by
                unfold C_ji
                exact Nat.mul_le_mul_left _ hpow
              omega))
          (fun _ hs => hs)
          (fun _ _ _ ⟨_, _, h⟩ => h)
          (fun _ _ => le_rfl)
      have hStepIte :
          Spec (.ite (fun r => r.flagEnd)
              (.seq (.seq (moveRevA .seg .srcAux) (moveRevA .srcAux .segWork))
                (.seq checkTaggedJ4Prog
                  (.act (.load fun r => { r with flagFinal := r.flagJ, flagLoopMain := false }))))
              (.seq checkLangMulJI4Prog
                (.ite (fun r => r.flagJI)
                  (.seq (clearA .src)
                    (.act (.load fun r => { r with flagFinal := false, flagLoopMain := false })))
                  (.act .nop))))
            afterReadPre
            (fun _ s' => invMain s' ∧ μMain s' < origμ)
            (fun _ => 2212 * (M + 1) ^ 5) :=
        Spec.iteBounds
          (pre := afterReadPre)
          hTrueEnd
          hFalseCont
          _ (fun _ => 2212 * (M + 1) ^ 5)
          (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
          (fun _ _ _ => by omega) (fun _ _ _ => by omega)
      have hRead :
          Spec readSegUntilSepProg
            (fun s => invMain s ∧ s.var.flagLoopMain = true ∧ μMain s = origμ)
            (fun s s₁ => (invMain s ∧ s.var.flagLoopMain = true ∧ μMain s = origμ) ∧
              astk s₁ .srcAux = [] ∧
              StkEqOutside {.inr .src, .inr .srcAux, .inr .seg} s s₁ ∧
              (∃ ca4, s₁.var = { s.var with curA4 := ca4, flagEnd := s₁.var.flagEnd }) ∧
              match splitFirstSep (astk s .src) with
              | none => s₁.var.flagEnd = true ∧ astk s₁ .seg = astk s .src ∧ astk s₁ .src = []
              | some (seg, rest) => s₁.var.flagEnd = false ∧ astk s₁ .seg = seg ∧ astk s₁ .src = rest)
            (fun s => 6 + 5 * (astk s .src).length) :=
        Spec.weaken readSegUntilSepProg_spec
          (fun _ ⟨⟨hclean, _⟩, _⟩ => ⟨hclean.2.2.2.2.2.2, hclean.2.2.1⟩)
          (fun _ _ hs hpost => ⟨hs, hpost⟩)
          (fun _ _ => le_rfl)
      refine Spec.weaken
        (Spec.seq hRead hStepIte
          (fun s s₁ _ ⟨⟨⟨⟨hpre, hout, _, hsw, hji, hjisuf, _⟩, hsrc_le, hif⟩, hflm, hμ⟩,
              haux₁, hother₁, ⟨_, hvar₁⟩, hmatch⟩ => by
            simp [hflm] at hif
            rcases hif with ⟨hff, hcie⟩
            have hpre₁ : taggedScratchPre s₁ :=
              ⟨(hother₁.apply (by decide)).trans hpre.1,
               (hother₁.apply (by decide)).trans hpre.2.1,
               (hother₁.apply (by decide)).trans hpre.2.2.1,
               (hother₁.apply (by decide)).trans hpre.2.2.2.1,
               (hother₁.apply (by decide)).trans hpre.2.2.2.2.1,
               (hother₁.apply (by decide)).trans hpre.2.2.2.2.2.1,
               (hother₁.apply (by decide)).trans hpre.2.2.2.2.2.2.1,
               (hother₁.apply (by decide)).trans hpre.2.2.2.2.2.2.2.1,
               (hother₁.apply (by decide)).trans hpre.2.2.2.2.2.2.2.2.1,
               (hother₁.apply (by decide)).trans hpre.2.2.2.2.2.2.2.2.2.1,
               (hother₁.apply (by decide)).trans hpre.2.2.2.2.2.2.2.2.2.2⟩
            refine ⟨hpre₁,
              (hother₁.apply (by decide)).trans hout,
              (hother₁.apply (by decide)).trans hsw,
              (hother₁.apply (by decide)).trans hji,
              (hother₁.apply (by decide)).trans hjisuf,
              haux₁,
              by rw [hvar₁]; exact hflm, by rw [hvar₁]; exact hff, ?_⟩
            cases hsf : splitFirstSep (astk s .src) with
            | none =>
              rw [hsf] at hmatch
              rcases hmatch with ⟨hfe₁, hseg₁, hsrc₁⟩
              have hμ_pos : 0 < origμ := by
                rw [← hμ]; dsimp [μMain]; rw [if_pos hflm]; omega
              have hchk : checkTaggedJ4 (astk s₁ .seg) = target := by
                rw [hseg₁, ← checkInteriorAndEnd4_eq_none hsf, hcie]
              refine ⟨by rw [hseg₁]; exact hsrc_le, by rw [hsrc₁]; simp, ?_⟩
              simp [hfe₁, hsrc₁, hchk, hμ_pos]
            | some p =>
              rcases p with ⟨seg, rest'⟩
              rw [hsf] at hmatch
              rcases hmatch with ⟨hfe₁, hseg₁, hsrc₁⟩
              have hsplit_eq : astk s .src = seg ++ [.sep] ++ rest' := (splitFirstSep_some hsf).2
              have hlt : rest'.length < (astk s .src).length := splitFirstSep_snd_length_lt hsf
              have hseg_le : seg.length ≤ M := by
                have := congrArg List.length hsplit_eq; simp at this; omega
              have hrest_le : rest'.length ≤ M := by omega
              have hlt_μ : rest'.length + 1 < origμ := by
                rw [← hμ]; dsimp [μMain]; rw [if_pos hflm]; omega
              have hcie' : (!checkLangMulJI4 seg && checkInteriorAndEnd4 rest') = target := by
                rw [← checkInteriorAndEnd4_eq_some hsf, hcie]
              refine ⟨by rw [hseg₁]; exact hseg_le, by rw [hsrc₁]; exact hrest_le, ?_⟩
              simp [hfe₁, hseg₁, hsrc₁, hcie', hlt_μ])
          (totalTime := fun _ => bodyB)
          (fun _ _ ⟨⟨_, hsrc_le, _⟩, _⟩ _ => by
            dsimp only [bodyB]; omega))
        (fun _ hs => hs)
        (fun _ _ _ ⟨_, _, h⟩ => h)
        (fun _ _ => le_rfl)
    exact ⟨fun m emb next hcomp s hs =>
      let ⟨rf, hok, heval⟩ := (hFor (μMain s)).run m emb next hcomp s ⟨hs.1, hs.2, rfl⟩
      ⟨rf, hok, heval⟩⟩
  exact Spec.while invMain μMain (fun s s' => invMain s' ∧ μMain s' < μMain s)
    (fun _ s' => mainCleanStk4 s' ∧ astk s' .src = [] ∧ s'.var.flagFinal = target)
    (fun _ => bodyB) (fun s => 1 + (bodyB + 1) * μMain s)
    hBodyMain
    (fun s s' _ _ ⟨hinv', hμ⟩ => by
      refine ⟨hinv', hμ, fun _ h => h, ?_⟩
      have hmul : (bodyB + 1) * μMain s' + (bodyB + 1) ≤ (bodyB + 1) * μMain s := by
        rw [← Nat.mul_succ]
        exact Nat.mul_le_mul_left _ hμ
      omega)
    (fun s ⟨hclean, _, hif⟩ hc => by
      simp [hc] at hif
      exact ⟨⟨hclean, hif.1, hif.2⟩, by omega⟩)

/-- Full specification for `checkSource4Prog`, requiring no assumptions on `s.var` and only that all
stacks other than `.inr .src` are initially empty. Leaves `[decFourLetter (astk s .src)]` on
`.inl .out`, all other stacks empty, and `s'.var = default` within `C_src * (u.length + 1)^6`
steps. -/
noncomputable def checkSource4Prog_spec :
    Spec checkSource4Prog
      (fun s => ∀ k : SrcStkId, k ≠ .inr .src → s.stk k = [])
      (fun s s' =>
        s'.var = default ∧
        bstk s' .out = [decFourLetter (astk s .src)] ∧
        ∀ k : SrcStkId, k ≠ .inl .out → s'.stk k = [])
      (fun s => C_src * ((astk s .src).length + 1) ^ 6) := by
  have hFor (u : List A4) :
      Spec checkSource4Prog
        (fun s => astk s .src = u ∧ ∀ k : SrcStkId, k ≠ .inr .src → s.stk k = [])
        (fun _ s' =>
          s'.var = default ∧
          bstk s' .out = [decFourLetter u] ∧
          ∀ k : SrcStkId, k ≠ .inl .out → s'.stk k = [])
        (fun _ => C_src * (u.length + 1) ^ 6) := by
    let M : ℕ := u.length
    have hpow1 : 1 ≤ (M + 1) ^ 6 := Nat.one_le_pow _ _ (by omega)
    have hpowM : M + 1 ≤ (M + 1) ^ 6 := Nat.le_self_pow (by decide) _
    have hpow46 : (M + 1) ^ 4 ≤ (M + 1) ^ 6 := Nat.pow_le_pow_right (by omega) (by decide)
    let afterMidPre : SrcState → Prop := fun s =>
      mainCleanStk4 s ∧ astk s .src = [] ∧ s.var.flagFinal = decFourLetter u
    let hasU : SrcState → Prop := fun s =>
      mainCleanStk4 s ∧ (astk s .src).length ≤ M ∧ astk s .src = u
    let afterReadU : SrcState → Prop := fun s =>
      taggedScratchPre s ∧ bstk s .out = [] ∧
      astk s .segWork = [] ∧ astk s .jiPrefixRev = [] ∧
      astk s .jiSuffix = [] ∧ astk s .srcAux = [] ∧
      (astk s .seg).length ≤ M ∧ (astk s .src).length ≤ M ∧
      if s.var.flagEnd then
        astk s .src = [] ∧ decFourLetter u = false
      else
        decFourLetter u = (checkTaggedI4 (astk s .seg) && checkInteriorAndEnd4 (astk s .src))
    have hClearEnd :
        Spec (.seq (clearA .seg) (.act (.load fun r => { r with flagFinal := false })))
          (fun s => afterReadU s ∧ s.var.flagEnd = true)
          (fun _ s' => afterMidPre s')
          (fun _ => 3 + 2 * M) := by
      have hcSeg :
          Spec (clearA .seg)
            (fun s => afterReadU s ∧ s.var.flagEnd = true)
            (fun s s₁ => (afterReadU s ∧ s.var.flagEnd = true) ∧
              astk s₁ .seg = [] ∧
              StkEqOutside {.inr .seg} s s₁ ∧
              s₁.var = { s.var with curA4 := none })
            (fun s => 2 + 2 * (astk s .seg).length) :=
        Spec.weaken (clearA_spec .seg) (fun _ _ => trivial) (fun _ _ hs h => ⟨hs, h⟩) (fun _ _ => le_rfl)
      refine Spec.weaken
        (Spec.seq hcSeg (Spec.act (K := SrcStkId) (Γ := SrcStkAlpha) _)
          (fun _ _ _ _ => trivial)
          (totalTime := fun _ => 3 + 2 * M)
          (fun s _ ⟨⟨_, _, _, _, _, _, hseg_le, _⟩, _⟩ _ => by omega))
        (fun _ hs => hs)
        (fun s s₂ _ ⟨s₁, ⟨⟨⟨hpre, hout, hsw, hji, hjisuf, haux, _, _, hif⟩, hfe⟩,
            hseg₁, hother₁, _⟩, hs₂⟩ => by
          subst hs₂
          simp [hfe] at hif
          rcases hif with ⟨hsrc, hdec⟩
          have hpre₁ : taggedScratchPre s₁ :=
            ⟨(hother₁.apply (by decide)).trans hpre.1,
             (hother₁.apply (by decide)).trans hpre.2.1,
             (hother₁.apply (by decide)).trans hpre.2.2.1,
             (hother₁.apply (by decide)).trans hpre.2.2.2.1,
             (hother₁.apply (by decide)).trans hpre.2.2.2.2.1,
             (hother₁.apply (by decide)).trans hpre.2.2.2.2.2.1,
             (hother₁.apply (by decide)).trans hpre.2.2.2.2.2.2.1,
             (hother₁.apply (by decide)).trans hpre.2.2.2.2.2.2.2.1,
             (hother₁.apply (by decide)).trans hpre.2.2.2.2.2.2.2.2.1,
             (hother₁.apply (by decide)).trans hpre.2.2.2.2.2.2.2.2.2.1,
             (hother₁.apply (by decide)).trans hpre.2.2.2.2.2.2.2.2.2.2⟩
          have hclean₁ : mainCleanStk4 s₁ :=
            ⟨hpre₁, (hother₁.apply (by decide)).trans hout, hseg₁,
             (hother₁.apply (by decide)).trans hsw,
             (hother₁.apply (by decide)).trans hji,
             (hother₁.apply (by decide)).trans hjisuf,
             (hother₁.apply (by decide)).trans haux⟩
          refine ⟨hclean₁, (hother₁.apply (by decide)).trans hsrc, by dsimp [Act.eval]; rw [hdec]⟩)
        (fun _ _ => le_rfl)
    have hHasSeg0 :
        Spec (.seq (.seq (moveRevA .seg .srcAux) (moveRevA .srcAux .segWork))
            (.seq checkTaggedI4Prog
              (.ite (fun r => !r.flagI)
                (.seq (clearA .src)
                  (.act (.load fun r => { r with flagFinal := false })))
                (.seq (.act (.load fun r => { r with flagFinal := true, flagLoopMain := true }))
                  (.while (fun r => r.flagLoopMain)
                    (.seq readSegUntilSepProg
                      (.ite (fun r => r.flagEnd)
                        (.seq (.seq (moveRevA .seg .srcAux) (moveRevA .srcAux .segWork))
                          (.seq checkTaggedJ4Prog
                            (.act (.load fun r => { r with flagFinal := r.flagJ, flagLoopMain := false }))))
                        (.seq checkLangMulJI4Prog
                          (.ite (fun r => r.flagJI)
                            (.seq (clearA .src)
                              (.act (.load fun r => { r with flagFinal := false, flagLoopMain := false })))
                            (.act .nop))))))))))
          (fun s => afterReadU s ∧ s.var.flagEnd = false)
          (fun _ s' => afterMidPre s')
          (fun _ => 3500 * (M + 1) ^ 6) := by
      let afterCheckIPre : SrcState → Prop := fun s =>
        mainCleanStk4 s ∧ (astk s .src).length ≤ M ∧
        decFourLetter u = (s.var.flagI && checkInteriorAndEnd4 (astk s .src))
      have hClearSrcI :
          Spec (.seq (clearA .src) (.act (.load fun r => { r with flagFinal := false })))
            (fun s => afterCheckIPre s ∧ (!s.var.flagI) = true)
            (fun _ s' => afterMidPre s')
            (fun _ => 3 + 2 * M) := by
        have hcSrc :
            Spec (clearA .src)
              (fun s => afterCheckIPre s ∧ (!s.var.flagI) = true)
              (fun s s₁ => (afterCheckIPre s ∧ (!s.var.flagI) = true) ∧
                astk s₁ .src = [] ∧
                StkEqOutside {.inr .src} s s₁ ∧
                s₁.var = { s.var with curA4 := none })
              (fun s => 2 + 2 * (astk s .src).length) :=
          Spec.weaken (clearA_spec .src) (fun _ _ => trivial) (fun _ _ hs h => ⟨hs, h⟩) (fun _ _ => le_rfl)
        refine Spec.weaken
          (Spec.seq hcSrc (Spec.act (K := SrcStkId) (Γ := SrcStkAlpha) _)
            (fun _ _ _ _ => trivial)
            (totalTime := fun _ => 3 + 2 * M)
            (fun s _ ⟨⟨_, hsrc_le, _⟩, _⟩ _ => by omega))
          (fun _ hs => hs)
          (fun s s₂ _ ⟨s₁, ⟨⟨⟨hclean, _, hdec⟩, hni⟩, hsrc₁, hother₁, _⟩, hs₂⟩ => by
            subst hs₂
            have hfi_f : s.var.flagI = false := by cases h : s.var.flagI <;> simp [h] at hni ⊢
            exact ⟨mainCleanStk4_of_stkEq_src hclean hother₁, hsrc₁, by simp [Act.eval, hdec, hfi_f]⟩)
          (fun _ _ => le_rfl)
      have hRunLoop :
          Spec (.seq (.act (.load fun r => { r with flagFinal := true, flagLoopMain := true }))
              (.while (fun r => r.flagLoopMain)
                (.seq readSegUntilSepProg
                  (.ite (fun r => r.flagEnd)
                    (.seq (.seq (moveRevA .seg .srcAux) (moveRevA .srcAux .segWork))
                      (.seq checkTaggedJ4Prog
                        (.act (.load fun r => { r with flagFinal := r.flagJ, flagLoopMain := false }))))
                    (.seq checkLangMulJI4Prog
                      (.ite (fun r => r.flagJI)
                        (.seq (clearA .src)
                          (.act (.load fun r => { r with flagFinal := false, flagLoopMain := false })))
                        (.act .nop)))))))
            (fun s => afterCheckIPre s ∧ (!s.var.flagI) = false)
            (fun _ s' => afterMidPre s')
            (fun _ => 2225 * (M + 1) ^ 6) := by
        have hLoadMain :
            Spec (.act (.load fun r => { r with flagFinal := true, flagLoopMain := true }))
              (fun s => afterCheckIPre s ∧ (!s.var.flagI) = false)
              (fun s s₁ => s₁ = (Act.load (K := SrcStkId) (Γ := SrcStkAlpha)
                  fun r => { r with flagFinal := true, flagLoopMain := true }).eval s ∧
                afterCheckIPre s ∧ (!s.var.flagI) = false)
              (fun _ => 1) :=
          Spec.weaken (Spec.act (K := SrcStkId) (Γ := SrcStkAlpha) _) (fun _ _ => trivial)
            (fun _ _ hs heq => ⟨heq, hs⟩) (fun _ _ => le_rfl)
        exact Spec.weaken
          (Spec.seq hLoadMain (mainLoop4Prog_spec (decFourLetter u) M)
            (fun s s₁ _ ⟨hs₁, ⟨hclean, hsrc_le, hdec⟩, hni⟩ => by
              subst hs₁
              have hfi_t : s.var.flagI = true := by cases h : s.var.flagI <;> simp [h] at hni ⊢
              refine ⟨hclean, hsrc_le, ?_⟩
              simp [Act.eval, hdec, hfi_t])
            (totalTime := fun _ => 2225 * (M + 1) ^ 6)
            (fun s s₁ ⟨⟨_, hsrc_le, _⟩, _⟩ ⟨hs₁, _⟩ => by
              subst hs₁
              have hpow15 : 1 ≤ (M + 1) ^ 5 := Nat.one_le_pow _ _ (by omega)
              have hle : (astk s .src).length + 1 ≤ M + 1 := by omega
              have hmul : (2220 * (M + 1) ^ 5 + 1) * ((astk s .src).length + 1) ≤
                  (2221 * (M + 1) ^ 5) * (M + 1) :=
                Nat.mul_le_mul (by omega) hle
              have hpow : (2221 * (M + 1) ^ 5) * (M + 1) = 2221 * (M + 1) ^ 6 := by
                rw [Nat.mul_assoc, ← Nat.pow_succ]
              dsimp only [Act.eval]
              change 1 + (1 + (2220 * (M + 1) ^ 5 + 1) * ((astk s .src).length + if true = true then 1 else 0)) ≤ 2225 * (M + 1) ^ 6
              rw [if_pos rfl]
              omega))
          (fun _ hs => hs)
          (fun _ _ _ ⟨_, _, h⟩ => h)
          (fun _ _ => le_rfl)
      have hIteFlagI :
          Spec (.ite (fun r => !r.flagI)
              (.seq (clearA .src) (.act (.load fun r => { r with flagFinal := false })))
              (.seq (.act (.load fun r => { r with flagFinal := true, flagLoopMain := true }))
                (.while (fun r => r.flagLoopMain)
                  (.seq readSegUntilSepProg
                    (.ite (fun r => r.flagEnd)
                      (.seq (.seq (moveRevA .seg .srcAux) (moveRevA .srcAux .segWork))
                        (.seq checkTaggedJ4Prog
                          (.act (.load fun r => { r with flagFinal := r.flagJ, flagLoopMain := false }))))
                      (.seq checkLangMulJI4Prog
                        (.ite (fun r => r.flagJI)
                          (.seq (clearA .src)
                            (.act (.load fun r => { r with flagFinal := false, flagLoopMain := false })))
                          (.act .nop))))))))
            afterCheckIPre
            (fun _ s' => afterMidPre s')
            (fun _ => 2226 * (M + 1) ^ 6) :=
        Spec.iteBounds
          (pre := afterCheckIPre)
          hClearSrcI
          hRunLoop
          _ (fun _ => 2226 * (M + 1) ^ 6)
          (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
          (fun _ _ _ => by omega) (fun _ _ _ => by omega)
      let afterMoveIPre : SrcState → Prop := fun s =>
        taggedScratchPre s ∧ bstk s .out = [] ∧
        astk s .seg = [] ∧ astk s .jiPrefixRev = [] ∧
        astk s .jiSuffix = [] ∧ astk s .srcAux = [] ∧
        (astk s .segWork).length ≤ M ∧ (astk s .src).length ≤ M ∧
        decFourLetter u = (checkTaggedI4 (astk s .segWork) && checkInteriorAndEnd4 (astk s .src))
      have hCheckIte :
          Spec (.seq checkTaggedI4Prog
              (.ite (fun r => !r.flagI)
                (.seq (clearA .src) (.act (.load fun r => { r with flagFinal := false })))
                (.seq (.act (.load fun r => { r with flagFinal := true, flagLoopMain := true }))
                  (.while (fun r => r.flagLoopMain)
                    (.seq readSegUntilSepProg
                      (.ite (fun r => r.flagEnd)
                        (.seq (.seq (moveRevA .seg .srcAux) (moveRevA .srcAux .segWork))
                          (.seq checkTaggedJ4Prog
                            (.act (.load fun r => { r with flagFinal := r.flagJ, flagLoopMain := false }))))
                        (.seq checkLangMulJI4Prog
                          (.ite (fun r => r.flagJI)
                            (.seq (clearA .src)
                              (.act (.load fun r => { r with flagFinal := false, flagLoopMain := false })))
                            (.act .nop)))))))))
            afterMoveIPre
            (fun _ s' => afterMidPre s')
            (fun _ => 3260 * (M + 1) ^ 6) := by
        have hi : Spec checkTaggedI4Prog afterMoveIPre
            (fun s s₁ =>
              afterMoveIPre s ∧
              s₁.var.flagI = checkTaggedI4 (astk s .segWork) ∧
              taggedScratchCleared s₁ ∧
              StkEqOutside {.inr .segWork, .inl .word, .inl .maskCtr, .inl .maskBits,
                .inl .maskBits1, .inl .maskBits2, .inl .idx1, .inl .idx2,
                .inl .w1, .inl .w2, .inl .boolAux1, .inl .boolAux2} s s₁)
            (fun s => 1024 * ((astk s .segWork).length + 1) ^ 4) :=
          Spec.weaken checkTaggedI4Prog_spec
            (fun _ hs => hs.1) (fun _ _ hs ⟨hfi, hclr, hother, _⟩ => ⟨hs, hfi, hclr, hother⟩)
            (fun _ _ => le_rfl)
        refine Spec.weaken
          (Spec.seq hi hIteFlagI
            (fun s s₁ _ ⟨⟨_, hout, hseg, hji, hjisuf, haux, _, hsrc_le, hdec⟩,
                hfi₁, ⟨hsw₁, hclr₁⟩, hother₁⟩ => by
              have hclean₁ : mainCleanStk4 s₁ :=
                ⟨hclr₁, (hother₁.apply (by decide)).trans hout,
                 (hother₁.apply (by decide)).trans hseg, hsw₁,
                 (hother₁.apply (by decide)).trans hji,
                 (hother₁.apply (by decide)).trans hjisuf,
                 (hother₁.apply (by decide)).trans haux⟩
              have hsrc₁ : astk s₁ .src = astk s .src := hother₁.apply (by decide)
              refine ⟨hclean₁, by rw [hsrc₁]; exact hsrc_le, by rw [hfi₁, hsrc₁]; exact hdec⟩)
            (totalTime := fun _ => 3260 * (M + 1) ^ 6)
            (fun s _ ⟨_, _, _, _, _, _, hsw_le, _⟩ _ => by
              have hpow : ((astk s .segWork).length + 1) ^ 4 ≤ (M + 1) ^ 4 :=
                Nat.pow_le_pow_left (by omega) 4
              omega))
          (fun _ hs => hs)
          (fun _ _ _ ⟨_, _, h⟩ => h)
          (fun _ _ => le_rfl)
      have hMoveI :
          Spec (.seq (moveRevA .seg .srcAux) (moveRevA .srcAux .segWork))
            (fun s => afterReadU s ∧ s.var.flagEnd = false)
            (fun s s₁ => (afterReadU s ∧ s.var.flagEnd = false) ∧
              astk s₁ .seg = [] ∧ astk s₁ .srcAux = [] ∧ astk s₁ .segWork = astk s .seg ∧
              StkEqOutside {.inr .seg, .inr .srcAux, .inr .segWork} s s₁ ∧
              s₁.var = { s.var with curA4 := none })
            (fun s => 4 + 6 * (astk s .seg).length) :=
        Spec.weaken moveSegToWork4Prog_spec
          (fun _ ⟨⟨_, _, hsw, _, _, haux, _⟩, _⟩ => ⟨haux, hsw⟩)
          (fun _ _ hs hpost => ⟨hs, hpost⟩)
          (fun _ _ => le_rfl)
      refine Spec.weaken
        (Spec.seq hMoveI hCheckIte
          (fun s s₁ _ ⟨⟨⟨hpre, hout, _, hji, hjisuf, _, hseg_le, hsrc_le, hif⟩, hfe⟩,
              hseg₁, haux₁, hsw₁, hother₁, _⟩ => by
            simp [hfe] at hif
            have hpre₁ : taggedScratchPre s₁ :=
              ⟨(hother₁.apply (by decide)).trans hpre.1,
               (hother₁.apply (by decide)).trans hpre.2.1,
               (hother₁.apply (by decide)).trans hpre.2.2.1,
               (hother₁.apply (by decide)).trans hpre.2.2.2.1,
               (hother₁.apply (by decide)).trans hpre.2.2.2.2.1,
               (hother₁.apply (by decide)).trans hpre.2.2.2.2.2.1,
               (hother₁.apply (by decide)).trans hpre.2.2.2.2.2.2.1,
               (hother₁.apply (by decide)).trans hpre.2.2.2.2.2.2.2.1,
               (hother₁.apply (by decide)).trans hpre.2.2.2.2.2.2.2.2.1,
               (hother₁.apply (by decide)).trans hpre.2.2.2.2.2.2.2.2.2.1,
               (hother₁.apply (by decide)).trans hpre.2.2.2.2.2.2.2.2.2.2⟩
            have hsrc₁ : astk s₁ .src = astk s .src := hother₁.apply (by decide)
            refine ⟨hpre₁,
              (hother₁.apply (by decide)).trans hout,
              hseg₁,
              (hother₁.apply (by decide)).trans hji,
              (hother₁.apply (by decide)).trans hjisuf,
              haux₁,
              by rw [hsw₁]; exact hseg_le, by rw [hsrc₁]; exact hsrc_le,
              by rw [hsw₁, hsrc₁]; exact hif⟩)
          (totalTime := fun _ => 3500 * (M + 1) ^ 6)
          (fun s _ ⟨⟨_, _, _, _, _, _, hseg_le, _⟩, _⟩ _ => by omega))
        (fun _ hs => hs)
        (fun _ _ _ ⟨_, _, h⟩ => h)
        (fun _ _ => le_rfl)
    have hIteEnd :
        Spec (.ite (fun r => r.flagEnd)
            (.seq (clearA .seg) (.act (.load fun r => { r with flagFinal := false })))
            (.seq (.seq (moveRevA .seg .srcAux) (moveRevA .srcAux .segWork))
              (.seq checkTaggedI4Prog
                (.ite (fun r => !r.flagI)
                  (.seq (clearA .src) (.act (.load fun r => { r with flagFinal := false })))
                  (.seq (.act (.load fun r => { r with flagFinal := true, flagLoopMain := true }))
                    (.while (fun r => r.flagLoopMain)
                      (.seq readSegUntilSepProg
                        (.ite (fun r => r.flagEnd)
                          (.seq (.seq (moveRevA .seg .srcAux) (moveRevA .srcAux .segWork))
                            (.seq checkTaggedJ4Prog
                              (.act (.load fun r => { r with flagFinal := r.flagJ, flagLoopMain := false }))))
                          (.seq checkLangMulJI4Prog
                            (.ite (fun r => r.flagJI)
                              (.seq (clearA .src)
                                (.act (.load fun r => { r with flagFinal := false, flagLoopMain := false })))
                              (.act .nop)))))))))))
          afterReadU
          (fun _ s' => afterMidPre s')
          (fun _ => 3505 * (M + 1) ^ 6) :=
      Spec.iteBounds
        (pre := afterReadU)
        hClearEnd
        hHasSeg0
        _ (fun _ => 3505 * (M + 1) ^ 6)
        (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
        (fun _ _ _ => by omega) (fun _ _ _ => by omega)
    have hReadU :
        Spec readSegUntilSepProg
          hasU
          (fun s s₁ => hasU s ∧
            astk s₁ .srcAux = [] ∧
            StkEqOutside {.inr .src, .inr .srcAux, .inr .seg} s s₁ ∧
            (∃ ca4, s₁.var = { s.var with curA4 := ca4, flagEnd := s₁.var.flagEnd }) ∧
            match splitFirstSep (astk s .src) with
            | none => s₁.var.flagEnd = true ∧ astk s₁ .seg = astk s .src ∧ astk s₁ .src = []
            | some (seg, rest) => s₁.var.flagEnd = false ∧ astk s₁ .seg = seg ∧ astk s₁ .src = rest)
          (fun s => 6 + 5 * (astk s .src).length) :=
      Spec.weaken readSegUntilSepProg_spec
        (fun _ ⟨hclean, _⟩ => ⟨hclean.2.2.2.2.2.2, hclean.2.2.1⟩)
        (fun _ _ hs hpost => ⟨hs, hpost⟩)
        (fun _ _ => le_rfl)
    have hMid :
        Spec (.seq readSegUntilSepProg
            (.ite (fun r => r.flagEnd)
              (.seq (clearA .seg) (.act (.load fun r => { r with flagFinal := false })))
              (.seq (.seq (moveRevA .seg .srcAux) (moveRevA .srcAux .segWork))
                (.seq checkTaggedI4Prog
                  (.ite (fun r => !r.flagI)
                    (.seq (clearA .src) (.act (.load fun r => { r with flagFinal := false })))
                    (.seq (.act (.load fun r => { r with flagFinal := true, flagLoopMain := true }))
                      (.while (fun r => r.flagLoopMain)
                        (.seq readSegUntilSepProg
                          (.ite (fun r => r.flagEnd)
                            (.seq (.seq (moveRevA .seg .srcAux) (moveRevA .srcAux .segWork))
                              (.seq checkTaggedJ4Prog
                                (.act (.load fun r => { r with flagFinal := r.flagJ, flagLoopMain := false }))))
                            (.seq checkLangMulJI4Prog
                              (.ite (fun r => r.flagJI)
                                (.seq (clearA .src)
                                  (.act (.load fun r => { r with flagFinal := false, flagLoopMain := false })))
                                (.act .nop))))))))))))
          hasU
          (fun _ s' => afterMidPre s')
          (fun _ => 4000 * (M + 1) ^ 6) :=
      Spec.weaken
        (Spec.seq hReadU hIteEnd
          (fun s s₁ _ ⟨⟨⟨hpre, hout, _, hsw, hji, hjisuf, _⟩, hsrc_le, hu_eq⟩,
              haux₁, hother₁, _, hmatch⟩ => by
            have hpre₁ : taggedScratchPre s₁ :=
              ⟨(hother₁.apply (by decide)).trans hpre.1,
               (hother₁.apply (by decide)).trans hpre.2.1,
               (hother₁.apply (by decide)).trans hpre.2.2.1,
               (hother₁.apply (by decide)).trans hpre.2.2.2.1,
               (hother₁.apply (by decide)).trans hpre.2.2.2.2.1,
               (hother₁.apply (by decide)).trans hpre.2.2.2.2.2.1,
               (hother₁.apply (by decide)).trans hpre.2.2.2.2.2.2.1,
               (hother₁.apply (by decide)).trans hpre.2.2.2.2.2.2.2.1,
               (hother₁.apply (by decide)).trans hpre.2.2.2.2.2.2.2.2.1,
               (hother₁.apply (by decide)).trans hpre.2.2.2.2.2.2.2.2.2.1,
               (hother₁.apply (by decide)).trans hpre.2.2.2.2.2.2.2.2.2.2⟩
            refine ⟨hpre₁,
              (hother₁.apply (by decide)).trans hout,
              (hother₁.apply (by decide)).trans hsw,
              (hother₁.apply (by decide)).trans hji,
              (hother₁.apply (by decide)).trans hjisuf,
              haux₁, ?_⟩
            cases hsf : splitFirstSep (astk s .src) with
            | none =>
              rw [hsf] at hmatch
              rcases hmatch with ⟨hfe₁, hseg₁, hsrc₁⟩
              have hdec_f : decFourLetter u = false := by
                rw [← hu_eq]; unfold decFourLetter; rw [hsf]
              refine ⟨by rw [hseg₁]; exact hsrc_le, by rw [hsrc₁]; simp, ?_⟩
              simp [hfe₁, hsrc₁, hdec_f]
            | some p =>
              rcases p with ⟨seg, rest'⟩
              rw [hsf] at hmatch
              rcases hmatch with ⟨hfe₁, hseg₁, hsrc₁⟩
              have hsplit_eq : astk s .src = seg ++ [.sep] ++ rest' := (splitFirstSep_some hsf).2
              have hlen_sp := congrArg List.length hsplit_eq
              simp only [List.length_append, List.length_singleton] at hlen_sp
              have hdec_t : decFourLetter u = (checkTaggedI4 seg && checkInteriorAndEnd4 rest') := by
                rw [← hu_eq]; unfold decFourLetter; rw [hsf]
              refine ⟨by rw [hseg₁]; omega, by rw [hsrc₁]; omega, ?_⟩
              simp [hfe₁, hseg₁, hsrc₁, hdec_t])
          (totalTime := fun _ => 4000 * (M + 1) ^ 6)
          (fun _ _ ⟨_, hsrc_le, _⟩ _ => by omega))
        (fun _ hs => hs)
        (fun _ _ _ ⟨_, _, h⟩ => h)
        (fun _ _ => le_rfl)
    have hOutHalt :
        Spec (.seq (.act (pushB .out fun r => r.flagFinal)) (.act (.load fun _ => default)))
          afterMidPre
          (fun _ s' =>
            s'.var = default ∧
            bstk s' .out = [decFourLetter u] ∧
            ∀ k : SrcStkId, k ≠ .inl .out → s'.stk k = [])
          (fun _ => 2) := by
      have hPushOut :
          Spec (.act (pushB .out fun r => r.flagFinal))
            afterMidPre
            (fun s s₁ => s₁ = (pushB .out fun r => r.flagFinal).eval s ∧ afterMidPre s)
            (fun _ => 1) :=
        Spec.weaken (Spec.act (K := SrcStkId) (Γ := SrcStkAlpha) _) (fun _ _ => trivial)
          (fun _ _ hs heq => ⟨heq, hs⟩) (fun _ _ => le_rfl)
      exact Spec.weaken
        (Spec.seq hPushOut (Spec.act (K := SrcStkId) (Γ := SrcStkAlpha) _)
          (fun _ _ _ _ => trivial) (totalTime := fun _ => 2) (fun _ _ _ _ => le_rfl))
        (fun _ hs => hs)
        (fun s s₂ _ ⟨s₁, ⟨hs₁, hclean, hsrc, hff⟩, hs₂⟩ => by
          subst hs₁ hs₂
          have hstk_nil : ∀ k : SrcStkId, s.stk k = [] := by
            intro k
            by_cases hk : k = .inr .src
            · subst hk; exact hsrc
            · exact mainCleanStk4_eq_nil hclean k hk
          refine ⟨rfl, ?_, ?_⟩
          · dsimp [bstk, Act.eval, pushB]
            rw [Function.update_self, hstk_nil (.inl .out), hff]
          · intro k hk
            dsimp [Act.eval, pushB]
            rw [Function.update_of_ne hk, hstk_nil k])
        (fun _ _ => le_rfl)
    refine Spec.weaken
      (Spec.seq hMid hOutHalt (fun _ _ _ h => h)
        (totalTime := fun _ => C_src * (u.length + 1) ^ 6)
        (fun _ _ _ _ => by unfold C_src; dsimp only [M] at *; omega))
      (fun s ⟨hsrc, hother⟩ => by
        have hpre : taggedScratchPre s :=
          ⟨hother (.inl .word) (by decide), hother (.inl .maskCtr) (by decide),
           hother (.inl .maskBits) (by decide), hother (.inl .maskBits1) (by decide),
           hother (.inl .maskBits2) (by decide), hother (.inl .idx1) (by decide),
           hother (.inl .idx2) (by decide), hother (.inl .w1) (by decide),
           hother (.inl .w2) (by decide), hother (.inl .boolAux1) (by decide),
           hother (.inl .boolAux2) (by decide)⟩
        have hclean : mainCleanStk4 s :=
          ⟨hpre, hother (.inl .out) (by decide),
           hother (.inr .seg) (by decide), hother (.inr .segWork) (by decide),
           hother (.inr .jiPrefixRev) (by decide), hother (.inr .jiSuffix) (by decide),
           hother (.inr .srcAux) (by decide)⟩
        exact ⟨hclean, by rw [hsrc], hsrc⟩)
      (fun _ _ _ ⟨_, _, h⟩ => h)
      (fun _ _ => le_rfl)
  exact ⟨fun m emb next hcomp s hs =>
    let r := (hFor (astk s .src)).run m emb next hcomp s ⟨rfl, hs⟩
    ⟨r.final, r.ok, r.eval⟩⟩

end MainSpec

section TopLevelMachineAndTheorem1

/-- Bundled Mathlib `FinTM2` realizing `checkSource4Prog` with finite alphabets on every stack. -/
def fourLetterFinTM2 : Turing.FinTM2 where
  K := SrcStkId
  kDecidableEq := inferInstance
  kFin := inferInstance
  k₀ := .inr .src
  k₁ := .inl .out
  Γ := SrcStkAlpha
  Λ := Option checkSource4Prog.Label
  main := some checkSource4Prog.start
  ΛFin := inferInstance
  σ := SrcReg
  initialState := default
  σFin := inferInstance
  Γk₀Fin := inferInstance
  m l := match l with
    | none => .halt
    | some lbl => checkSource4Prog.compile some none lbl

theorem checkSource4Prog_compiles :
    Compiles fourLetterFinTM2.m checkSource4Prog some none :=
  fun _ => rfl

/-- Step-count polynomial for `fourLetterFinTM2`: `(C_src + 1) * (X + 1)^6`. -/
noncomputable def fourLetterTimePoly : Polynomial ℕ :=
  Polynomial.C (C_src + 1) * (Polynomial.X + 1) ^ 6

/-- Main correctness and polynomial step bound for `fourLetterFinTM2` on input `u : List A4`. -/
noncomputable def fourLetterProg_outputs_in_poly_time (u : List A4) :
    Turing.TM2OutputsInTime fourLetterFinTM2 u (some [decFourLetter u])
      (fourLetterTimePoly.eval u.length) := by
  let s₀ : SrcState :=
    ⟨(Turing.initList fourLetterFinTM2 u).var, (Turing.initList fourLetterFinTM2 u).stk⟩
  have hs₀ : ∀ k : SrcStkId, k ≠ .inr .src → s₀.stk k = [] := by
    intro k hk
    have hk0 : k ≠ fourLetterFinTM2.k₀ := hk
    dsimp only [s₀, Turing.initList]
    exact dif_neg hk0
  have hu₀ : astk s₀ .src = u := by
    change (Turing.initList fourLetterFinTM2 u).stk fourLetterFinTM2.k₀ = u
    dsimp only [Turing.initList]
    rw [dif_pos rfl]
    rfl
  obtain ⟨rf, ⟨hvar, hout, hother⟩, heval⟩ :=
    checkSource4Prog_spec.run fourLetterFinTM2.m some none checkSource4Prog_compiles s₀ hs₀
  rw [hu₀] at hout
  have hstk : rf.stk = (Turing.haltList fourLetterFinTM2 [decFourLetter u]).stk := by
    funext k
    by_cases hk : k = .inl .out
    · subst hk
      change rf.stk fourLetterFinTM2.k₁ =
        (Turing.haltList fourLetterFinTM2 [decFourLetter u]).stk fourLetterFinTM2.k₁
      dsimp only [Turing.haltList]
      rw [dif_pos rfl]
      exact hout
    · have hk1 : (k : fourLetterFinTM2.K) ≠ fourLetterFinTM2.k₁ := hk
      have hrhs : (Turing.haltList fourLetterFinTM2 [decFourLetter u]).stk (k : fourLetterFinTM2.K) = [] :=
        dif_neg hk1
      exact (hother k hk).trans hrhs.symm
  have hm_none : fourLetterFinTM2.m none = Turing.TM2.Stmt.halt := rfl
  have hstep0 : fourLetterFinTM2.step ⟨some none, rf.var, rf.stk⟩ =
      some ⟨none, rf.var, rf.stk⟩ := by
    change Turing.TM2.step fourLetterFinTM2.m ⟨some none, rf.var, rf.stk⟩ = _
    simp only [Turing.TM2.step, hm_none, Turing.TM2.stepAux]
    rfl
  have hcfg : (⟨none, rf.var, rf.stk⟩ : fourLetterFinTM2.Cfg) =
      Turing.haltList fourLetterFinTM2 [decFourLetter u] := by
    change ({ l := none, var := rf.var, stk := rf.stk } : fourLetterFinTM2.Cfg) =
      { l := none, var := fourLetterFinTM2.initialState,
        stk := (Turing.haltList fourLetterFinTM2 [decFourLetter u]).stk }
    rw [hvar, hstk]
    rfl
  have hhalt : fourLetterFinTM2.step ⟨some none, rf.var, rf.stk⟩ =
      some (Turing.haltList fourLetterFinTM2 [decFourLetter u]) :=
    hstep0.trans (congrArg some hcfg)
  have h1 := evalsToInTime_step hhalt
  have heval' : StateTransition.EvalsToInTime fourLetterFinTM2.step
      (Turing.initList fourLetterFinTM2 u)
      (some ⟨some none, rf.var, rf.stk⟩)
      (C_src * (u.length + 1) ^ 6) := by
    rw [hu₀] at heval
    exact heval
  have htot := StateTransition.EvalsToInTime.trans fourLetterFinTM2.step
    (C_src * (u.length + 1) ^ 6) 1
    (Turing.initList fourLetterFinTM2 u)
    ⟨some none, rf.var, rf.stk⟩
    (some (Turing.haltList fourLetterFinTM2 [decFourLetter u]))
    heval' h1
  have hle : 1 + C_src * (u.length + 1) ^ 6 ≤ fourLetterTimePoly.eval u.length := by
    have hpow : 1 ≤ (u.length + 1) ^ 6 := Nat.one_le_pow _ _ (by omega)
    simp only [fourLetterTimePoly, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
    unfold C_src
    rw [Nat.add_mul, Nat.one_mul]
    omega
  exact evalsToInTime_mono hle htot

/-- `fourLetterTM2Poly` witnesses `TM2ComputableInPolyTime` for `decFourLetter` with identity
input encoding, boolean output encoding, and finite stack alphabets everywhere. -/
noncomputable def fourLetterTM2Poly :
    Turing.TM2ComputableInPolyTime (id : List A4 → List A4) (fun b : Bool => [b])
      decFourLetter where
  tm := fourLetterFinTM2
  inputAlphabet := Equiv.refl A4
  outputAlphabet := Equiv.refl Bool
  time := fourLetterTimePoly
  outputsFun u :=
    Eq.mpr
      (congrArg
        (fun x : List (fourLetterFinTM2.Γ fourLetterFinTM2.k₀) =>
          Turing.TM2OutputsInTime fourLetterFinTM2 x (some [decFourLetter u])
            (fourLetterTimePoly.eval u.length))
        (List.map_id (u : List (fourLetterFinTM2.Γ fourLetterFinTM2.k₀))))
      (fourLetterProg_outputs_in_poly_time u)

/-- `fourLetterCode` is polynomial-time decidable in the strict non-vacuous Mathlib
`TM2ComputableInPolyTime` sense with all stack alphabets finite. -/
theorem fourLetterCode_isPolyTimeDecidable :
    IsPolyTimeDecidable fourLetterCode :=
  ⟨decFourLetter, fourLetterTM2Poly, instFintypeSrcStkAlpha, decFourLetter_iff⟩

/-- **Complete Theorem 1 for the 4-letter code**:
`fourLetterCode` is an infinite, nonregular, polynomial-time decidable, thin (nondense),
maximal code over `A4` for which `C - 1 = P * (A - 1) * Q` has NO solution by bounded complex
formal series with both supports thin. -/
theorem theorem_1_fourLetter_complete :
    fourLetterCode.Infinite ∧
    ¬ Language.IsRegular fourLetterCode ∧
    IsPolyTimeDecidable fourLetterCode ∧
    IsThin fourLetterCode ∧
    IsMaximalCode fourLetterCode ∧
    ¬ ∃ P Q : WordSeries A4 ℂ,
      IsBoundedComplex P ∧ IsBoundedComplex Q ∧
      IsThin (wsSupport P) ∧ IsThin (wsSupport Q) ∧
      wsSub (wsChar fourLetterCode) wsOne = wsMul (wsMul P (wsSub (wsAlpha A4) wsOne)) Q :=
  ⟨theorem_1_fourLetter_math.1,
   theorem_1_fourLetter_math.2.1,
   fourLetterCode_isPolyTimeDecidable,
   theorem_1_fourLetter_math.2.2.1,
   theorem_1_fourLetter_math.2.2.2.1,
   theorem_1_fourLetter_math.2.2.2.2⟩

end TopLevelMachineAndTheorem1

end BoundedCodeFactors
