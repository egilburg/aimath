import BoundedCodeFactors.PolyTimeBinaryDecode
import BoundedCodeFactors.PolyTimeFourLetter

/-!
# Binary Polynomial-Time Decidability & Complete Theorem 1

This module composes the linear-time binary-to-four-letter decoder (`decodeHMap4Prog_spec`)
with the zero-cast lifted four-letter decider (`Spec.lift` applied to `checkSource4Prog_spec`)
to establish polynomial-time decidability (`IsPolyTimeDecidable binaryCode`) and complete the
binary and combined **Theorem 1** (`theorem_1_binary_complete`, `theorem_1_combined_complete`):
- `checkSource4LiftedProg` / `checkSource4LiftedProg_spec`: zero-cast lifted decider via
  `Spec.lift` on `checkSource4Prog_spec`.
- `binaryMainProg` / `binaryMainProg_spec`: decodes `.inl ()` onto `.inr (.inr .src)`, dispatches
  on `flagHMap` to either `checkSource4LiftedProg` or pushing `false` to `.inr (.inl .out)`, and
  resets registers to `default` within `(C_src + 22) * (w.length + 1)^6` steps.
- `binaryFinTM2`, `binaryTimePoly`, `binaryProg_outputs_in_poly_time`, `binaryTM2Poly`,
  `binaryCode_isPolyTimeDecidable`, `theorem_1_binary_complete`, and `theorem_1_combined_complete`.
-/

set_option autoImplicit false

namespace BoundedCodeFactors

open Turing BoundedCodeFactors.WordBasis BoundedCodeFactors.WordMorphism

section LiftedProgramAndSpec

/-- Zero-cast lifting of `checkSource4Prog` from `SrcStkId`/`SrcReg` to `BinStkId`/`BinReg`. -/
def checkSource4LiftedProg : BinProg :=
  @Prog.lift SrcStkId BinStkId BinStkAlpha SrcReg BinReg binToK binGetReg binSetReg checkSource4Prog

/-- Specification of `checkSource4LiftedProg` obtained via `Spec.lift` on `checkSource4Prog_spec`. -/
noncomputable def checkSource4LiftedProg_spec :
    Spec checkSource4LiftedProg
      (fun s => ∀ k : SrcStkId, k ≠ .inr .src → s.stk (.inr k) = [])
      (fun s s' =>
        s'.var.src = default ∧
        s'.stk (.inr (.inl .out)) = [decFourLetter (s.stk (.inr (.inr .src)))] ∧
        (∀ k : SrcStkId, k ≠ .inl .out → s'.stk (.inr k) = []) ∧
        s'.stk (.inl ()) = s.stk (.inl ()) ∧
        s'.var.dfa = s.var.dfa ∧
        s'.var.flagHMap = s.var.flagHMap)
      (fun s => C_src * ((s.stk (.inr (.inr .src))).length + 1) ^ 6) := by
  refine Spec.weaken
    (@Spec.lift SrcStkId BinStkId _ _ BinStkAlpha SrcReg BinReg
      binToK binGetReg binSetReg binToK_injective binGetReg_set binSetReg_get binSetReg_set
      checkSource4Prog _ _ _ checkSource4Prog_spec)
    (fun _ h => h)
    ?_
    (fun _ _ => le_rfl)
  rintro s s' _ ⟨⟨hvar, hout, hother⟩, hunt, hvar_lens⟩
  refine ⟨hvar, hout, hother, hunt (.inl ()) (fun k hk => by cases hk), ?_, ?_⟩
  · rw [hvar_lens]; rfl
  · rw [hvar_lens]; rfl

/-- Complete binary decider program: decode binary input from `.inl ()` onto `.inr (.inr .src)`,
run `checkSource4LiftedProg` if `flagHMap` holds (otherwise push `false` onto `.inr (.inl .out)`),
and reset registers to `default` for `FinTM2.haltList`. -/
def binaryMainProg : BinProg :=
  .seq
    (.seq decodeHMap4Prog
      (.ite (fun r => r.flagHMap)
        checkSource4LiftedProg
        (.act (.push (.inr (.inl .out)) (fun _ => false)))))
    (.act (.load fun _ => default))

/-- Full polynomial-time specification for `binaryMainProg`. -/
noncomputable def binaryMainProg_spec :
    Spec binaryMainProg
      (fun s => s.var = default ∧ ∀ k : BinStkId, k ≠ .inl () → s.stk k = [])
      (fun s s' =>
        s'.var = default ∧
        s'.stk (.inr (.inl .out)) = [decBinary (s.stk (.inl ()))] ∧
        ∀ k : BinStkId, k ≠ .inr (.inl .out) → s'.stk k = [])
      (fun s => (C_src + 22) * ((s.stk (.inl ())).length + 1) ^ 6) := by
  have hFor (w : List Bin) :
      Spec binaryMainProg
        (fun s => s.stk (.inl ()) = w ∧ s.var = default ∧
          ∀ k : BinStkId, k ≠ .inl () → s.stk k = [])
        (fun _ s' =>
          s'.var = default ∧
          s'.stk (.inr (.inl .out)) = [decBinary w] ∧
          ∀ k : BinStkId, k ≠ .inr (.inl .out) → s'.stk k = [])
        (fun _ => (C_src + 22) * (w.length + 1) ^ 6) := by
    let innerPre : BinState → Prop := fun s₁ =>
      s₁.stk (.inl ()) = [] ∧
      (∀ k : SrcStkId, k ≠ .inr .src → s₁.stk (.inr k) = []) ∧
      s₁.var.src = default ∧
      match decodeHMap4 w with
      | none => s₁.var.flagHMap = false ∧ s₁.stk (.inr (.inr .src)) = []
      | some u => s₁.var.flagHMap = true ∧ s₁.stk (.inr (.inr .src)) = u
    have hDecode :
        Spec decodeHMap4Prog
          (fun s => s.stk (.inl ()) = w ∧ s.var = default ∧
            ∀ k : BinStkId, k ≠ .inl () → s.stk k = [])
          (fun _ s₁ => innerPre s₁)
          (fun _ => 10 * w.length + 20) := by
      refine Spec.weaken decodeHMap4Prog_spec
        (fun s ⟨_, hvar, hstk⟩ => ⟨hstk (.inr (.inr .src)) (by decide),
          hstk (.inr (.inr .srcAux)) (by decide),
          by rw [hvar]; rfl, by rw [hvar]; rfl⟩)
        (fun s s₁ ⟨hw, hvar, hstk⟩ ⟨hinp, haux, hout, hsrcVar, hmatch⟩ => by
          refine ⟨hinp, ?_, by rw [hsrcVar, hvar]; rfl, ?_⟩
          · intro k hk
            by_cases hkaux : k = .inr .srcAux
            · subst hkaux; exact haux
            · have hnot : (Sum.inr k : BinStkId) ∉
                  ({.inl (), .inr (.inr .src), .inr (.inr .srcAux)} : Finset BinStkId) := by
                simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                refine ⟨by simp, ?_, ?_⟩
                · intro h; apply hk; exact Sum.inr.inj h
                · intro h; apply hkaux; exact Sum.inr.inj h
              exact (hout.apply hnot).trans (hstk (.inr k) (by simp))
          · rwa [hw] at hmatch)
        (fun s ⟨hw, _⟩ => by rw [hw])
    let postIte : BinState → Prop := fun s₂ =>
      s₂.stk (.inr (.inl .out)) = [decBinary w] ∧
      ∀ k : BinStkId, k ≠ .inr (.inl .out) → s₂.stk k = []
    have hIte :
        Spec (.ite (fun r => r.flagHMap)
            checkSource4LiftedProg
            (.act (.push (.inr (.inl .out)) (fun _ => false))))
          innerPre
          (fun _ s₂ => postIte s₂)
          (fun _ => 1 + C_src * (w.length + 1) ^ 6) := by
      have hThen :
          Spec checkSource4LiftedProg
            (fun s₁ => innerPre s₁ ∧ s₁.var.flagHMap = true)
            (fun _ s₂ => postIte s₂)
            (fun _ => C_src * (w.length + 1) ^ 6) := by
        refine Spec.weaken checkSource4LiftedProg_spec
          (fun _ ⟨⟨_, hother, _⟩, _⟩ => hother)
          (fun s₁ s₂ ⟨⟨hinp₁, _, _, hmatch⟩, hflag⟩ ⟨_, hout₂, hother₂, hinp₂, _, _⟩ => by
            cases hdec : decodeHMap4 w with
            | none =>
              rw [hdec] at hmatch
              have hf : s₁.var.flagHMap = false := hmatch.1
              rw [hf] at hflag
              cases hflag
            | some u =>
              rw [hdec] at hmatch
              have hu_eq : s₁.stk (.inr (.inr .src)) = u := hmatch.2
              have hdecBin : decBinary w = decFourLetter u := by
                unfold decBinary; rw [hdec]
              refine ⟨?_, ?_⟩
              · rw [hout₂, hu_eq, hdecBin]
              · intro k hk
                cases k with
                | inl u0 =>
                  cases u0
                  exact hinp₂.trans hinp₁
                | inr ks =>
                  have hks : ks ≠ .inl .out := fun h => hk (congrArg Sum.inr h)
                  exact hother₂ ks hks)
          (fun s₁ ⟨⟨_, _, _, hmatch⟩, hflag⟩ => by
            cases hdec : decodeHMap4 w with
            | none =>
              rw [hdec] at hmatch
              have hf : s₁.var.flagHMap = false := hmatch.1
              rw [hf] at hflag
              cases hflag
            | some u =>
              rw [hdec] at hmatch
              have hu_eq : s₁.stk (.inr (.inr .src)) = u := hmatch.2
              have hlen : u.length ≤ w.length := decodeHMap4_length_le hdec
              have hpow : (u.length + 1) ^ 6 ≤ (w.length + 1) ^ 6 :=
                Nat.pow_le_pow_left (by omega) 6
              rw [hu_eq]
              exact Nat.mul_le_mul_left C_src hpow)
      have hElse :
          Spec (.act (.push (.inr (.inl .out)) (fun _ => false)))
            (fun s₁ => innerPre s₁ ∧ s₁.var.flagHMap = false)
            (fun _ s₂ => postIte s₂)
            (fun _ => 1) := by
        refine Spec.weaken (Spec.act (K := BinStkId) (Γ := BinStkAlpha) _)
          (fun _ _ => trivial)
          (fun s₁ s₂ ⟨⟨hinp₁, hother₁, _, hmatch⟩, hflag⟩ heq => by
            subst heq
            cases hdec : decodeHMap4 w with
            | some u =>
              rw [hdec] at hmatch
              have ht : s₁.var.flagHMap = true := hmatch.1
              rw [ht] at hflag
              cases hflag
            | none =>
              rw [hdec] at hmatch
              have hsrc₁ : s₁.stk (.inr (.inr .src)) = [] := hmatch.2
              have hdecBin : decBinary w = false := by
                unfold decBinary; rw [hdec]
              have hnil₁ : ∀ k : BinStkId, s₁.stk k = [] := by
                intro k
                cases k with
                | inl u0 => cases u0; exact hinp₁
                | inr ks =>
                  by_cases hks : ks = .inr .src
                  · subst hks; exact hsrc₁
                  · exact hother₁ ks hks
              refine ⟨?_, ?_⟩
              · dsimp [Act.eval]
                rw [Function.update_self, hnil₁ (.inr (.inl .out)), hdecBin]
              · intro k hk
                dsimp [Act.eval]
                rw [Function.update_of_ne hk, hnil₁ k])
          (fun _ _ => le_rfl)
      exact Spec.iteBounds hThen hElse (fun _ s₂ => postIte s₂)
        (fun _ => 1 + C_src * (w.length + 1) ^ 6)
        (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
        (fun _ _ _ => le_rfl)
        (fun _ _ _ => by
          have hpow : 1 ≤ (w.length + 1) ^ 6 := Nat.one_le_pow _ _ (by omega)
          unfold C_src
          omega)
    have hSeq1 :
        Spec (.seq decodeHMap4Prog
            (.ite (fun r => r.flagHMap)
              checkSource4LiftedProg
              (.act (.push (.inr (.inl .out)) (fun _ => false)))))
          (fun s => s.stk (.inl ()) = w ∧ s.var = default ∧
            ∀ k : BinStkId, k ≠ .inl () → s.stk k = [])
          (fun _ s₂ => postIte s₂)
          (fun _ => 10 * w.length + 21 + C_src * (w.length + 1) ^ 6) :=
      Spec.weaken
        (Spec.seq hDecode hIte (fun _ _ _ h => h)
          (totalTime := fun _ => 10 * w.length + 21 + C_src * (w.length + 1) ^ 6)
          (fun _ _ _ _ => by omega))
        (fun _ h => h)
        (fun _ _ _ ⟨_, _, h⟩ => h)
        (fun _ _ => le_rfl)
    exact Spec.weaken
      (Spec.seq hSeq1 (Spec.act (K := BinStkId) (Γ := BinStkAlpha) (.load fun _ => default))
        (fun _ _ _ _ => trivial)
        (totalTime := fun _ => (C_src + 22) * (w.length + 1) ^ 6)
        (fun _ _ _ _ => by
          have hpow : w.length + 1 ≤ (w.length + 1) ^ 6 := Nat.le_self_pow (by decide) _
          have hmul : 22 * (w.length + 1) ≤ 22 * (w.length + 1) ^ 6 :=
            Nat.mul_le_mul_left 22 hpow
          rw [Nat.add_mul]
          omega))
      (fun _ h => h)
      (fun _ s' _ ⟨s₂, ⟨hout₂, hother₂⟩, hs'⟩ => by
        subst hs'
        exact ⟨rfl, hout₂, hother₂⟩)
      (fun _ _ => le_rfl)
  exact ⟨fun m emb next hcomp s hs =>
    let r := (hFor (s.stk (.inl ()))).run m emb next hcomp s ⟨rfl, hs⟩
    ⟨r.final, r.ok, r.eval⟩⟩

end LiftedProgramAndSpec

section TopLevelMachineAndTheorems

/-- Bundled Mathlib `FinTM2` realizing `binaryMainProg` with finite alphabets on every stack. -/
def binaryFinTM2 : Turing.FinTM2 where
  K := BinStkId
  kDecidableEq := inferInstance
  kFin := inferInstance
  k₀ := .inl ()
  k₁ := .inr (.inl .out)
  Γ := BinStkAlpha
  Λ := Option binaryMainProg.Label
  main := some binaryMainProg.start
  ΛFin := inferInstance
  σ := BinReg
  initialState := default
  σFin := inferInstance
  Γk₀Fin := inferInstance
  m l := match l with
    | none => .halt
    | some lbl => binaryMainProg.compile some none lbl

theorem binaryMainProg_compiles :
    Compiles binaryFinTM2.m binaryMainProg some none :=
  fun _ => rfl

/-- Step-count polynomial for `binaryFinTM2`: `(C_src + 23) * (X + 1)^6`. -/
noncomputable def binaryTimePoly : Polynomial ℕ :=
  Polynomial.C (C_src + 23) * (Polynomial.X + 1) ^ 6

/-- Main correctness and polynomial step bound for `binaryFinTM2` on input `w : List Bin`. -/
noncomputable def binaryProg_outputs_in_poly_time (w : List Bin) :
    Turing.TM2OutputsInTime binaryFinTM2 w (some [decBinary w])
      (binaryTimePoly.eval w.length) := by
  let s₀ : BinState :=
    ⟨(Turing.initList binaryFinTM2 w).var, (Turing.initList binaryFinTM2 w).stk⟩
  have hs₀_var : s₀.var = default := rfl
  have hs₀_stk : ∀ k : BinStkId, k ≠ .inl () → s₀.stk k = [] := by
    intro k hk
    have hk0 : k ≠ binaryFinTM2.k₀ := hk
    dsimp only [s₀, Turing.initList]
    exact dif_neg hk0
  have hw₀ : s₀.stk (.inl ()) = w := by
    change (Turing.initList binaryFinTM2 w).stk binaryFinTM2.k₀ = w
    dsimp only [Turing.initList]
    rw [dif_pos rfl]
    rfl
  obtain ⟨rf, ⟨hvar, hout, hother⟩, heval⟩ :=
    binaryMainProg_spec.run binaryFinTM2.m some none binaryMainProg_compiles s₀
      ⟨hs₀_var, hs₀_stk⟩
  rw [hw₀] at hout
  have hstk : rf.stk = (Turing.haltList binaryFinTM2 [decBinary w]).stk := by
    funext k
    by_cases hk : k = .inr (.inl .out)
    · subst hk
      change rf.stk binaryFinTM2.k₁ =
        (Turing.haltList binaryFinTM2 [decBinary w]).stk binaryFinTM2.k₁
      dsimp only [Turing.haltList]
      rw [dif_pos rfl]
      exact hout
    · have hk1 : (k : binaryFinTM2.K) ≠ binaryFinTM2.k₁ := hk
      have hrhs : (Turing.haltList binaryFinTM2 [decBinary w]).stk (k : binaryFinTM2.K) = [] :=
        dif_neg hk1
      exact (hother k hk).trans hrhs.symm
  have hm_none : binaryFinTM2.m none = Turing.TM2.Stmt.halt := rfl
  have hstep0 : binaryFinTM2.step ⟨some none, rf.var, rf.stk⟩ =
      some ⟨none, rf.var, rf.stk⟩ := by
    change Turing.TM2.step binaryFinTM2.m ⟨some none, rf.var, rf.stk⟩ = _
    simp only [Turing.TM2.step, hm_none, Turing.TM2.stepAux]
    rfl
  have hcfg : (⟨none, rf.var, rf.stk⟩ : binaryFinTM2.Cfg) =
      Turing.haltList binaryFinTM2 [decBinary w] := by
    change ({ l := none, var := rf.var, stk := rf.stk } : binaryFinTM2.Cfg) =
      { l := none, var := binaryFinTM2.initialState,
        stk := (Turing.haltList binaryFinTM2 [decBinary w]).stk }
    rw [hvar, hstk]
    rfl
  have hhalt : binaryFinTM2.step ⟨some none, rf.var, rf.stk⟩ =
      some (Turing.haltList binaryFinTM2 [decBinary w]) :=
    hstep0.trans (congrArg some hcfg)
  have h1 := evalsToInTime_step hhalt
  have heval' : StateTransition.EvalsToInTime binaryFinTM2.step
      (Turing.initList binaryFinTM2 w)
      (some ⟨some none, rf.var, rf.stk⟩)
      ((C_src + 22) * (w.length + 1) ^ 6) := by
    rw [hw₀] at heval
    exact heval
  have htot := StateTransition.EvalsToInTime.trans binaryFinTM2.step
    ((C_src + 22) * (w.length + 1) ^ 6) 1
    (Turing.initList binaryFinTM2 w)
    ⟨some none, rf.var, rf.stk⟩
    (some (Turing.haltList binaryFinTM2 [decBinary w]))
    heval' h1
  have hle : 1 + (C_src + 22) * (w.length + 1) ^ 6 ≤ binaryTimePoly.eval w.length := by
    have hpow : 1 ≤ (w.length + 1) ^ 6 := Nat.one_le_pow _ _ (by omega)
    simp only [binaryTimePoly, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
    have hmul : (C_src + 23) * (w.length + 1) ^ 6 =
        (C_src + 22) * (w.length + 1) ^ 6 + (w.length + 1) ^ 6 := by
      rw [show C_src + 23 = (C_src + 22) + 1 from rfl, Nat.add_mul, Nat.one_mul]
    omega
  exact evalsToInTime_mono hle htot

/-- `binaryTM2Poly` witnesses `TM2ComputableInPolyTime` for `decBinary` with identity
input encoding, boolean output encoding, and finite stack alphabets everywhere. -/
noncomputable def binaryTM2Poly :
    Turing.TM2ComputableInPolyTime (id : List Bin → List Bin) (fun b : Bool => [b])
      decBinary where
  tm := binaryFinTM2
  inputAlphabet := Equiv.refl Bin
  outputAlphabet := Equiv.refl Bool
  time := binaryTimePoly
  outputsFun w :=
    Eq.mpr
      (congrArg
        (fun x : List (binaryFinTM2.Γ binaryFinTM2.k₀) =>
          Turing.TM2OutputsInTime binaryFinTM2 x (some [decBinary w])
            (binaryTimePoly.eval w.length))
        (List.map_id (w : List (binaryFinTM2.Γ binaryFinTM2.k₀))))
      (binaryProg_outputs_in_poly_time w)

/-- `binaryCode` is polynomial-time decidable in the strict non-vacuous Mathlib
`TM2ComputableInPolyTime` sense with all stack alphabets finite. -/
theorem binaryCode_isPolyTimeDecidable :
    IsPolyTimeDecidable binaryCode :=
  ⟨decBinary, binaryTM2Poly, instFintypeBinStkAlpha, decBinary_iff⟩

/-- **Complete Theorem 1 for the binary code**:
`binaryCode` is an infinite, nonregular, polynomial-time decidable, thin (nondense),
maximal code over `Bin = Bool` for which `W - 1 = P * (A - 1) * Q` has NO solution by
bounded complex formal series with both supports thin. -/
theorem theorem_1_binary_complete :
    binaryCode.Infinite ∧
    ¬ Language.IsRegular binaryCode ∧
    IsPolyTimeDecidable binaryCode ∧
    IsThin binaryCode ∧
    IsMaximalCode binaryCode ∧
    ¬ ∃ P Q : WordSeries Bin ℂ,
      IsBoundedComplex P ∧ IsBoundedComplex Q ∧
      IsThin (wsSupport P) ∧ IsThin (wsSupport Q) ∧
      wsSub (wsChar binaryCode) wsOne = wsMul (wsMul P (wsSub (wsAlpha Bin) wsOne)) Q :=
  ⟨theorem_1_binary_math.1,
   theorem_1_binary_math.2.1,
   binaryCode_isPolyTimeDecidable,
   theorem_1_binary_math.2.2.1,
   theorem_1_binary_math.2.2.2.1,
   theorem_1_binary_math.2.2.2.2⟩

/-- **Combined Theorem 1 (four-letter and binary counterexamples)**:
Both `fourLetterCode` (over `A4`) and `binaryCode` (over `Bin = Bool`) are infinite,
nonregular, polynomial-time decidable, thin (nondense), maximal codes for which
`C - 1 = P * (A - 1) * Q` has NO solution by bounded complex formal series with both
supports thin. -/
theorem theorem_1_combined_complete :
    (fourLetterCode.Infinite ∧
     ¬ Language.IsRegular fourLetterCode ∧
     IsPolyTimeDecidable fourLetterCode ∧
     IsThin fourLetterCode ∧
     IsMaximalCode fourLetterCode ∧
     ¬ ∃ P Q : WordSeries A4 ℂ,
       IsBoundedComplex P ∧ IsBoundedComplex Q ∧
       IsThin (wsSupport P) ∧ IsThin (wsSupport Q) ∧
       wsSub (wsChar fourLetterCode) wsOne = wsMul (wsMul P (wsSub (wsAlpha A4) wsOne)) Q) ∧
    (binaryCode.Infinite ∧
     ¬ Language.IsRegular binaryCode ∧
     IsPolyTimeDecidable binaryCode ∧
     IsThin binaryCode ∧
     IsMaximalCode binaryCode ∧
     ¬ ∃ P Q : WordSeries Bin ℂ,
       IsBoundedComplex P ∧ IsBoundedComplex Q ∧
       IsThin (wsSupport P) ∧ IsThin (wsSupport Q) ∧
       wsSub (wsChar binaryCode) wsOne = wsMul (wsMul P (wsSub (wsAlpha Bin) wsOne)) Q) :=
  ⟨theorem_1_fourLetter_complete, theorem_1_binary_complete⟩

end TopLevelMachineAndTheorems

end BoundedCodeFactors
