module

public import DecidingAbstractFreenessFull.PowerOfTwoClock
public import Mathlib.Tactic

@[expose] public section

set_option autoImplicit false

/-!
# Theorem 2: Nonfree-Promised $\Sigma^0_2$-Completeness and Hilbert-Series Separation

This file proves the four nonfree-promised $\Sigma^0_2$-completeness and
rational-vs-transcendental Hilbert-series separation theorems of Theorem 2
across all four algebraic/computational regimes, plus the exact `SpecCheck.lean`
corollaries `sigma02_hard_fp_*_nonfree_promised`:

1. Variable alphabet, quadratic binomials (`QuadBinomInput`), every `[EffectiveField K]`.
2. Two letters `K⟨a, b⟩`, homogeneous unrestricted degree (`HomogTwoLetterInput K`),
   every `[EffectiveField K]`.
3. Two letters `K⟨a, b⟩`, fixed degree bound `d_K` (`HomogBoundedDegInput K d_K`),
   every `[EffectiveField K] [Infinite K]`.
4. Uniform varying finite extensions of `𝔽_p`, fixed degree bound `d_p`
   (`HomogBoundedFinExtInput p d_p`), every `[Fact p.Prime]`.
-/

namespace DecidingAbstractFreenessFull

open Encodable Denumerable
open scoped Classical Matrix

/-! ### 1. Pair Extraction for `clockInputWord` and `REPred` Helpers -/

section ClockPairAndREPred

def extractClockPairStep {Digit : Type} :
    Option Digit → List Digit × ℕ × ℕ → List Digit × ℕ × ℕ
  | none, (_, _, len) => ([], len, len + 1)
  | some d, (acc, nRes, len) => (d :: acc, nRes, len + 1)

def extractClockPair {Digit : Type} (w : List (Option Digit)) : List Digit × ℕ :=
  let r := w.foldr extractClockPairStep ([], 0, 0)
  (r.1, r.2.1)

lemma extractClockPair_primrec {Digit : Type} [Primcodable Digit] :
    Primrec (extractClockPair (Digit := Digit)) := by
  have hstep : Primrec (fun p : Option Digit × (List Digit × ℕ × ℕ) =>
      extractClockPairStep p.1 p.2) := by
    have hnone : Primrec (fun p : Option Digit × (List Digit × ℕ × ℕ) =>
        (([] : List Digit), p.2.2.2, p.2.2.2 + 1)) :=
      Primrec.pair (Primrec.const [])
        (Primrec.pair (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
          (Primrec.succ.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
    have hsome : Primrec₂ (fun (p : Option Digit × (List Digit × ℕ × ℕ)) (d : Digit) =>
        (d :: p.2.1, p.2.2.1, p.2.2.2 + 1)) :=
      Primrec₂.mk <|
        Primrec.pair
          (Primrec.list_cons.comp Primrec.snd (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))
          (Primrec.pair
            (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
            (Primrec.succ.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))))
    refine (Primrec.option_casesOn Primrec.fst hnone hsome).of_eq fun p => ?_
    cases p.1 <;> rfl
  have hfold : Primrec (fun w : List (Option Digit) =>
      w.foldr extractClockPairStep ([], 0, 0)) :=
    Primrec.list_foldr Primrec.id (Primrec.const ([], 0, 0))
      (show Primrec₂ (fun (_ : List (Option Digit)) (bs : Option Digit × (List Digit × ℕ × ℕ)) =>
        extractClockPairStep bs.1 bs.2) from hstep.comp Primrec.snd)
  exact (Primrec.pair (Primrec.fst.comp hfold) (Primrec.fst.comp (Primrec.snd.comp hfold))).of_eq
    fun w => rfl

private lemma foldr_replicate_none {Digit : Type} (m : ℕ) :
    (List.replicate m (none : Option Digit)).foldr extractClockPairStep ([], 0, 0) =
      ([], match m with | 0 => 0 | k + 1 => k, m) := by
  induction m with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, List.foldr_cons, ih]
    rfl

private lemma foldr_map_some {Digit : Type} (w_e : List Digit) (n : ℕ) :
    (w_e.map some).foldr extractClockPairStep ([], n, n + 1) =
      (w_e, n, n + 1 + w_e.length) := by
  induction w_e with
  | nil => simp
  | cons d ds ih =>
    rw [List.map_cons, List.foldr_cons, ih]
    simp [extractClockPairStep, Nat.add_assoc]

@[simp]
lemma extractClockPair_clockInputWord {Digit : Type} (w_e : List Digit) (n : ℕ) :
    extractClockPair (clockInputWord w_e n) = (w_e, n) := by
  dsimp only [extractClockPair, clockInputWord]
  rw [List.foldr_append, foldr_replicate_none (n + 1), foldr_map_some]

private lemma runSteps_add {Γ₀ : Type} (M : OneSidedTM Γ₀) (t₁ t₂ : ℕ) (c : M.Cfg) :
    M.runSteps (t₁ + t₂) c = (M.runSteps t₁ c).bind (M.runSteps t₂) := by
  induction t₁ generalizing c with
  | zero => simp [OneSidedTM.runSteps]
  | succ t₁ ih =>
    rw [Nat.add_right_comm, OneSidedTM.runSteps, OneSidedTM.runSteps]
    cases M.stepCfg c with
    | none => rfl
    | some c' => exact ih c'

lemma rePred_pair_to_clockedTM_cf {Digit : Type} [Fintype Digit] [DecidableEq Digit]
    [Primcodable Digit] (R : List Digit × ℕ → Prop) (hR : REPred R) :
    ∃ M : OneSidedTM (Option Digit),
      (∀ w_e n, M.Accepts (clockInputWord w_e n) ↔ R (w_e, n)) ∧
      M.ClockFriendly := by
  have hP : REPred (fun w : List (Option Digit) => R (extractClockPair w)) :=
    hR.comp extractClockPair_primrec.to_comp
  obtain ⟨M, hM_acc, hM_time, hM_head⟩ := rePred_to_oneSidedTM _ hP
  refine ⟨M, fun w_e n => ?_, fun w T cfg hrun hstate => ?_⟩
  · simpa [extractClockPair_clockInputWord] using hM_acc (clockInputWord w_e n)
  · have haccTime : M.AcceptTime w T := ⟨cfg, hrun, hstate⟩
    refine ⟨hM_time w T haccTime, fun t ht => ?_⟩
    cases hrt : M.runSteps t (M.initCfg w) with
    | none =>
      exfalso
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le ht
      rw [hk, runSteps_add, hrt] at hrun
      simp at hrun
    | some cfg_t =>
      exact ⟨cfg_t, rfl, hM_head w T t cfg_t haccTime ht hrt⟩

lemma rePred_encodedSeq_halt {Digit : Type} [Primcodable Digit]
    (f : ℕ → List Digit) (hf : Computable f) :
    REPred (fun q : List Digit × ℕ =>
      ∃ j : ℕ, q.1 = f j ∧ ((ofNat Nat.Partrec.Code j).eval q.2).Dom) := by
  let p : (List Digit × ℕ) × ℕ → Bool := fun r =>
    let j := r.2.unpair.1
    let s := r.2.unpair.2
    decide (r.1.1 = f j) &&
      (Nat.Partrec.Code.evaln s (ofNat Nat.Partrec.Code j) r.1.2).isSome
  have hf_j : Computable (fun r : (List Digit × ℕ) × ℕ => f r.2.unpair.1) :=
    hf.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)).to_comp
  have hdec_eq : Computable (fun r : (List Digit × ℕ) × ℕ => decide (r.1.1 = f r.2.unpair.1)) := by
    have hpred : ComputablePred (fun a : List Digit × List Digit => a.1 = a.2) :=
      (Primrec.eq (α := List Digit)).computablePred
    exact (hpred.decide.comp (Computable.pair (Computable.fst.comp Computable.fst) hf_j)).of_eq
      fun _ => rfl
  have hevaln : Computable (fun r : (List Digit × ℕ) × ℕ =>
      (Nat.Partrec.Code.evaln r.2.unpair.2
        (ofNat Nat.Partrec.Code r.2.unpair.1) r.1.2).isSome) := by
    have hprim : Primrec (fun r : (List Digit × ℕ) × ℕ =>
        (Nat.Partrec.Code.evaln r.2.unpair.2
          (ofNat Nat.Partrec.Code r.2.unpair.1) r.1.2).isSome) :=
      Primrec.option_isSome.comp <|
        Nat.Partrec.Code.primrec_evaln.comp <|
          Primrec.pair
            (Primrec.pair
              (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd))
              ((Primrec.ofNat Nat.Partrec.Code).comp
                (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd))))
            (Primrec.snd.comp Primrec.fst)
    exact hprim.to_comp
  have hp : Computable p :=
    (Primrec.and.to_comp.comp hdec_eq hevaln).of_eq fun _ => rfl
  have hrfind : Partrec (fun q : List Digit × ℕ => Nat.rfind (fun k => Part.some (p (q, k)))) :=
    Partrec.rfind (hp.partrec.to₂)
  refine hrfind.dom_re.of_eq fun q => ?_
  constructor
  · intro hdom
    obtain ⟨k, hk⟩ := Part.dom_iff_mem.mp hdom
    have htrue : p (q, k) = true := by
      simpa using (Nat.mem_rfind.mp hk).1
    dsimp only [p] at htrue
    simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isSome_iff_exists] at htrue
    rcases htrue with ⟨heq, x, hx⟩
    exact ⟨k.unpair.1, heq, Part.dom_iff_mem.mpr ⟨x, Nat.Partrec.Code.evaln_sound hx⟩⟩
  · rintro ⟨j, heq, hdom⟩
    obtain ⟨x, hx⟩ := Part.dom_iff_mem.mp hdom
    obtain ⟨s, hs⟩ := Nat.Partrec.Code.evaln_complete.mp hx
    let k₀ := Nat.pair j s
    have hsome : (Nat.Partrec.Code.evaln s (ofNat Nat.Partrec.Code j) q.2).isSome = true :=
      Option.isSome_iff_exists.mpr ⟨x, hs⟩
    have hk0 : p (q, k₀) = true := by
      dsimp only [p, k₀]
      simp [Nat.unpair_pair, heq, hsome]
    have hex : ∃ k, p (q, k) = true := ⟨k₀, hk0⟩
    let k := Nat.find hex
    refine Part.dom_iff_mem.mpr ⟨k, Nat.mem_rfind.mpr ⟨?_, fun {m} hm => ?_⟩⟩
    · simpa using Nat.find_spec hex
    · have hfalse : p (q, m) = false := Bool.eq_false_iff.mpr (Nat.find_min hex hm)
      simpa using hfalse

lemma rePred_univ_pair :
    REPred (fun q : List Unit × ℕ =>
      ((ofNat Nat.Partrec.Code q.1.length).eval q.2).Dom) := by
  have hev : Partrec (fun q : List Unit × ℕ =>
      (ofNat Nat.Partrec.Code q.1.length).eval q.2) :=
    Nat.Partrec.Code.eval_part.comp
      ((Primrec.ofNat Nat.Partrec.Code).comp (Primrec.list_length.comp Primrec.fst)).to_comp
      (Primrec.snd.to_comp)
  exact hev.dom_re

end ClockPairAndREPred

/-! ### 2. Computable Field Cast Helpers -/

section ComputableFieldHelpers

lemma computable_natCast_field (K : Type) [Field K] [DecidableEq K] [Primcodable K]
    [EffectiveField K] : Computable (Nat.cast : ℕ → K) := by
  have hstep : Computable (fun q : ℕ × K => q.2 + 1) :=
    EffectiveField.computable_add.comp Computable.snd (Computable.const (1 : K))
  have hrec := Computable.nat_rec Computable.id (Computable.const (0 : K))
    (show Computable₂ (fun (_ : ℕ) (q : ℕ × K) => q.2 + 1) from hstep.comp Computable.snd)
  refine hrec.of_eq fun n => ?_
  dsimp only [id_eq]
  induction n with
  | zero => simp
  | succ k ih => simp [Nat.cast_succ, ih]

lemma computable_pow_const {K : Type} [Field K] [DecidableEq K] [Primcodable K]
    [EffectiveField K] (g : K) : Computable (fun n : ℕ => g ^ n) := by
  have hstep : Computable (fun q : ℕ × K => q.2 * g) :=
    EffectiveField.computable_mul.comp Computable.snd (Computable.const g)
  have hrec := Computable.nat_rec Computable.id (Computable.const (1 : K))
    (show Computable₂ (fun (_ : ℕ) (q : ℕ × K) => q.2 * g) from hstep.comp Computable.snd)
  refine hrec.of_eq fun n => ?_
  dsimp only [id_eq]
  induction n with
  | zero => simp
  | succ k ih => simp [pow_succ, ih]

def signedUnitToField {K : Type*} [Ring K] (z : ℤ) : K :=
  if z = 1 then 1 else if z = -1 then -1 else 0

lemma signedUnitToField_eq_cast {K : Type*} [Ring K] {z : ℤ} (hz : z = 1 ∨ z = -1) :
    signedUnitToField z = (z : K) := by
  rcases hz with rfl | rfl <;> simp [signedUnitToField]

lemma computable_signedUnitToField (K : Type) [Field K] [DecidableEq K] [Primcodable K]
    [EffectiveField K] : Computable (signedUnitToField (K := K)) := by
  have h1 : Computable (fun z : ℤ => decide (z = 1)) :=
    ((Primrec.eq (α := ℤ)).computablePred.decide.comp
      (Computable.pair Computable.id (Computable.const (1 : ℤ)))).of_eq fun _ => rfl
  have hm1 : Computable (fun z : ℤ => decide (z = -1)) :=
    ((Primrec.eq (α := ℤ)).computablePred.decide.comp
      (Computable.pair Computable.id (Computable.const (-1 : ℤ)))).of_eq fun _ => rfl
  have hneg1 : Computable (fun _ : ℤ => (-1 : K)) := Computable.const (-1 : K)
  have h0 : Computable (fun _ : ℤ => (0 : K)) := Computable.const (0 : K)
  have inner := Computable.cond hm1 hneg1 h0
  have outer := Computable.cond h1 (Computable.const (1 : K)) inner
  exact outer.of_eq fun z => by
    dsimp only [signedUnitToField]
    by_cases h : z = 1
    · simp [h]
    · by_cases h' : z = -1 <;> simp [h, h']

end ComputableFieldHelpers

/-! ### 3. Generic `WeightedRewriteSystem` → `RawPolyList` and Binary Bridges -/

section WRSRawPolyBridge

def wrsVarEquiv {Alph Z : Type*} {nAlph nZ r : ℕ} (hr : 0 < r)
    (eAlph : Alph ≃ Fin nAlph) (eZ : Z ≃ Fin nZ) :
    Alph ⊕ Z × Fin r ≃ Fin (nAlph + nZ * r) where
  toFun
    | Sum.inl a => ⟨(eAlph a).1, Nat.lt_add_right _ (eAlph a).2⟩
    | Sum.inr (z, j) =>
      ⟨nAlph + (eZ z).1 * r + j.1, by
        have hz := (eZ z).2
        have hj := j.2
        have hmul : (eZ z).1 * r + r ≤ nZ * r := by
          rw [← Nat.succ_mul]
          exact Nat.mul_le_mul_right r hz
        omega⟩
  invFun v :=
    if hv : v.1 < nAlph then
      Sum.inl (eAlph.symm ⟨v.1, hv⟩)
    else
      let k := v.1 - nAlph
      have hk : k < nZ * r := by have := v.2; omega
      have hdiv : k / r < nZ := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
      Sum.inr (eZ.symm ⟨k / r, hdiv⟩, ⟨k % r, Nat.mod_lt k hr⟩)
  left_inv x := by
    rcases x with a | ⟨z, j⟩
    · simp [(eAlph a).2]
    · have hge : ¬ (nAlph + (eZ z).1 * r + j.1 < nAlph) := by omega
      simp only [hge, ↓reduceDIte, Sum.inr.injEq, Prod.mk.injEq]
      have hk : nAlph + (eZ z).1 * r + j.1 - nAlph = j.1 + r * (eZ z).1 := by
        rw [Nat.mul_comm]; omega
      constructor
      · apply eZ.symm_apply_eq.mpr
        ext
        simp only [hk, Nat.add_mul_div_left _ _ hr, Nat.div_eq_of_lt j.2, zero_add]
      · ext
        simp only [hk, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.2]
  right_inv v := by
    by_cases hv : v.1 < nAlph
    · simp [hv]
    · simp only [hv, ↓reduceDIte]
      ext
      simp only [Fin.val_mk, Equiv.apply_symm_apply]
      have hdm := Nat.div_add_mod (v.1 - nAlph) r
      have hmul : (v.1 - nAlph) / r * r = r * ((v.1 - nAlph) / r) := Nat.mul_comm _ _
      omega

def wrsPatWord {Alph Z : Type*} {nAlph nZ r : ℕ}
    (eAlph : Alph ≃ Fin nAlph) (eZ : Z ≃ Fin nZ)
    (pat : OneMarkerPattern Alph Z) (i : Fin r) : List ℕ :=
  let t := (eAlph pat.tape).1
  let m := nAlph + (eZ pat.marker).1 * r + i.1
  if pat.markerRight then [t, m] else [m, t]

lemma wrsPatWord_length {Alph Z : Type*} {nAlph nZ r : ℕ}
    (eAlph : Alph ≃ Fin nAlph) (eZ : Z ≃ Fin nZ)
    (pat : OneMarkerPattern Alph Z) (i : Fin r) :
    (wrsPatWord eAlph eZ pat i).length = 2 := by
  dsimp only [wrsPatWord]
  split_ifs <;> rfl

lemma wrsPatWord_lt {Alph Z : Type*} {nAlph nZ r : ℕ} (_hr : 0 < r)
    (eAlph : Alph ≃ Fin nAlph) (eZ : Z ≃ Fin nZ)
    (pat : OneMarkerPattern Alph Z) (i : Fin r) :
    ∀ x ∈ wrsPatWord eAlph eZ pat i, x < nAlph + nZ * r := by
  have ht : (eAlph pat.tape).1 < nAlph + nZ * r := Nat.lt_add_right _ (eAlph pat.tape).2
  have hm : nAlph + (eZ pat.marker).1 * r + i.1 < nAlph + nZ * r := by
    have hz := (eZ pat.marker).2
    have hi := i.2
    have hmul : (eZ pat.marker).1 * r + r ≤ nZ * r := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right r hz
    omega
  intro x hx
  dsimp only [wrsPatWord] at hx
  split_ifs at hx <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hx <;>
    rcases hx with rfl | rfl <;> assumption

def wrsRawPolys {K Alph Z RuleIdx : Type*} [Field K] {nAlph nZ nRule r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r)
    (eAlph : Alph ≃ Fin nAlph) (eZ : Z ≃ Fin nZ) (eRule : RuleIdx ≃ Fin nRule) :
    RawPolyList ℕ K :=
  (List.ofFn fun a : Fin nAlph => [([a.1], (1 : K))]) ++
  (List.ofFn fun k : Fin (nRule * r) =>
    let p := finProdFinEquiv.symm k
    let ρ := eRule.symm p.1
    (wrsPatWord eAlph eZ (W.lhs ρ) p.2, (1 : K)) ::
      List.ofFn fun i : Fin r =>
        (wrsPatWord eAlph eZ (W.rhs ρ) i, -W.weight ρ i p.2))

lemma evalRawPolyFin_wrsPatWord {K Alph Z : Type*} [Field K] {nAlph nZ r : ℕ} (hr : 0 < r)
    (eAlph : Alph ≃ Fin nAlph) (eZ : Z ≃ Fin nZ)
    (pat : OneMarkerPattern Alph Z) (i : Fin r) :
    evalWord (K := K) [wrsVarEquiv hr eAlph eZ (if pat.markerRight then Sum.inl pat.tape else Sum.inr (pat.marker, i)),
      wrsVarEquiv hr eAlph eZ (if pat.markerRight then Sum.inr (pat.marker, i) else Sum.inl pat.tape)] =
      liftWordFin (nAlph + nZ * r) (wrsPatWord eAlph eZ pat i) := by
  dsimp only [evalWord, liftWordFin, wrsPatWord, wrsVarEquiv]
  by_cases hmr : pat.markerRight = true
  · simp only [hmr, ↓reduceIte, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    have ht : (eAlph pat.tape).1 < nAlph + nZ * r := Nat.lt_add_right _ (eAlph pat.tape).2
    have hm : nAlph + (eZ pat.marker).1 * r + i.1 < nAlph + nZ * r := by
      have hz := (eZ pat.marker).2; have hi := i.2
      have hmul : (eZ pat.marker).1 * r + r ≤ nZ * r := by
        rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right r hz
      omega
    simp [ht, hm]
  · have hmr' : pat.markerRight = false := Bool.eq_false_iff.mpr hmr
    simp only [hmr', Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one]
    have ht : (eAlph pat.tape).1 < nAlph + nZ * r := Nat.lt_add_right _ (eAlph pat.tape).2
    have hm : nAlph + (eZ pat.marker).1 * r + i.1 < nAlph + nZ * r := by
      have hz := (eZ pat.marker).2; have hi := i.2
      have hmul : (eZ pat.marker).1 * r + r ≤ nZ * r := by
        rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right r hz
      omega
    simp [ht, hm]

lemma freeAlgebraCongr_patWord {K Alph Z : Type*} [Field K] {nAlph nZ r : ℕ} (hr : 0 < r)
    (eAlph : Alph ≃ Fin nAlph) (eZ : Z ≃ Fin nZ)
    (pat : OneMarkerPattern Alph Z) (i : Fin r) :
    freeAlgebraCongr (K := K) (wrsVarEquiv hr eAlph eZ)
        (if pat.markerRight = true then
          FreeAlgebra.ι K (Sum.inl pat.tape) * FreeAlgebra.ι K (Sum.inr (pat.marker, i))
        else
          FreeAlgebra.ι K (Sum.inr (pat.marker, i)) * FreeAlgebra.ι K (Sum.inl pat.tape)) =
      liftWordFin (nAlph + nZ * r) (wrsPatWord eAlph eZ pat i) := by
  rw [← evalRawPolyFin_wrsPatWord hr eAlph eZ pat i]
  by_cases hmr : pat.markerRight = true
  · simp [hmr, evalWord, freeAlgebraCongr]
  · simp [hmr, evalWord, freeAlgebraCongr]

lemma adjoinRawPolyListFin_wrsRawPolys {K Alph Z RuleIdx : Type*} [Field K] {nAlph nZ nRule r : ℕ}
    (hr : 0 < r) (W : WeightedRewriteSystem K Alph Z RuleIdx r)
    (eAlph : Alph ≃ Fin nAlph) (eZ : Z ≃ Fin nZ) (eRule : RuleIdx ≃ Fin nRule) :
    Subalgebra.map (freeAlgebraCongr (wrsVarEquiv hr eAlph eZ)).toAlgHom W.subalgebra =
      Algebra.adjoin K (evalRawPolyFin (nAlph + nZ * r) ''
        { p | p ∈ wrsRawPolys W eAlph eZ eRule }) := by
  have hf_pat : ∀ pat i,
      (freeAlgebraCongr (K := K) (wrsVarEquiv hr eAlph eZ)).toAlgHom
        (if pat.markerRight = true then
          FreeAlgebra.ι K (Sum.inl pat.tape) * FreeAlgebra.ι K (Sum.inr (pat.marker, i))
        else
          FreeAlgebra.ι K (Sum.inr (pat.marker, i)) * FreeAlgebra.ι K (Sum.inl pat.tape)) =
        liftWordFin (nAlph + nZ * r) (wrsPatWord eAlph eZ pat i) :=
    freeAlgebraCongr_patWord hr eAlph eZ
  dsimp only [WeightedRewriteSystem.subalgebra]
  rw [AlgHom.map_adjoin, Set.image_union]
  congr 1
  ext x
  constructor
  · rintro (⟨y, ⟨a, rfl⟩, rfl⟩ | ⟨y, ⟨⟨ρ, j⟩, rfl⟩, rfl⟩)
    · refine ⟨[([(eAlph a).1], 1)], List.mem_append_left _ (List.mem_ofFn.mpr ⟨eAlph a, rfl⟩), ?_⟩
      have hlt : (eAlph a).1 < nAlph + nZ * r := Nat.lt_add_right _ (eAlph a).2
      simp [evalRawPolyFin, liftWordFin, freeAlgebraCongr, wrsVarEquiv, hlt]
    · refine ⟨(wrsPatWord eAlph eZ (W.lhs ρ) j, 1) ::
          List.ofFn fun i : Fin r => (wrsPatWord eAlph eZ (W.rhs ρ) i, -W.weight ρ i j),
        List.mem_append_right _ (List.mem_ofFn.mpr ⟨finProdFinEquiv (eRule ρ, j), by simp⟩), ?_⟩
      dsimp only [WeightedRewriteSystem.diffPoly, evalRawPolyFin]
      rw [map_sub, map_sum, List.map_cons, List.sum_cons, one_smul, hf_pat (W.lhs ρ) j]
      simp only [List.map_ofFn, Function.comp_def, List.sum_ofFn, neg_smul, Finset.sum_neg_distrib,
        sub_eq_add_neg]
      congr 2
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, hf_pat (W.rhs ρ) i]
  · rintro ⟨p, hp, rfl⟩
    change p ∈ wrsRawPolys W eAlph eZ eRule at hp
    rw [wrsRawPolys, List.mem_append] at hp
    rcases hp with hp | hp
    · obtain ⟨a', rfl⟩ := List.mem_ofFn.mp hp
      left
      refine ⟨FreeAlgebra.ι K (Sum.inl (eAlph.symm a')), ⟨eAlph.symm a', rfl⟩, ?_⟩
      have hlt : a'.1 < nAlph + nZ * r := Nat.lt_add_right _ a'.2
      simp [evalRawPolyFin, liftWordFin, freeAlgebraCongr, wrsVarEquiv, hlt]
    · obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hp
      rcases hpk : finProdFinEquiv.symm k with ⟨ρ', j⟩
      right
      refine ⟨W.diffPoly (eRule.symm ρ') j, ⟨(eRule.symm ρ', j), rfl⟩, ?_⟩
      dsimp only [WeightedRewriteSystem.diffPoly, evalRawPolyFin]
      rw [map_sub, map_sum, List.map_cons, List.sum_cons, one_smul, hf_pat (W.lhs (eRule.symm ρ')) j]
      simp only [List.map_ofFn, Function.comp_def, List.sum_ofFn, neg_smul, Finset.sum_neg_distrib,
        sub_eq_add_neg]
      congr 2
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, hf_pat (W.rhs (eRule.symm ρ')) i]

lemma wrsRawPolys_homog_lt {K Alph Z RuleIdx : Type*} [Field K] {nAlph nZ nRule r : ℕ}
    (hr : 0 < r) (W : WeightedRewriteSystem K Alph Z RuleIdx r)
    (eAlph : Alph ≃ Fin nAlph) (eZ : Z ≃ Fin nZ) (eRule : RuleIdx ≃ Fin nRule)
    {p : RawPoly ℕ K} (hp : p ∈ wrsRawPolys W eAlph eZ eRule) :
    (∀ t ∈ p, ∀ x ∈ t.1, x < nAlph + nZ * r) ∧
      ((∀ t ∈ p, t.1.length = 1) ∨ (∀ t ∈ p, t.1.length = 2)) := by
  rw [wrsRawPolys, List.mem_append] at hp
  rcases hp with hp | hp
  · obtain ⟨a', rfl⟩ := List.mem_ofFn.mp hp
    refine ⟨fun t ht x hx => ?_, Or.inl fun t ht => ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; subst ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; subst hx
      exact Nat.lt_add_right _ a'.2
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; subst ht; rfl
  · obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hp
    rcases hpk : finProdFinEquiv.symm k with ⟨ρ', j⟩
    refine ⟨fun t ht x hx => ?_, Or.inr fun t ht => ?_⟩
    · simp only [List.mem_cons, List.mem_ofFn] at ht
      rcases ht with rfl | ⟨i, rfl⟩
      · exact wrsPatWord_lt hr eAlph eZ _ j x hx
      · exact wrsPatWord_lt hr eAlph eZ _ i x hx
    · simp only [List.mem_cons, List.mem_ofFn] at ht
      rcases ht with rfl | ⟨i, rfl⟩
      · exact wrsPatWord_length eAlph eZ _ j
      · exact wrsPatWord_length eAlph eZ _ i

lemma encodeWordToBinary_length_of_lt {n : ℕ} {w : List ℕ} (hw : ∀ x ∈ w, x < n) :
    ∃ w' : List (Fin 2), encodeWordToBinary n w = some w' ∧ w'.length = w.length * n := by
  refine ⟨List.flatMap (fun a => if ha : a < n then binaryFixedLenCode n ⟨a, ha⟩ else []) w,
    encodeWordToBinary_some hw, ?_⟩
  rw [List.length_flatMap]
  induction w with
  | nil => simp
  | cons a ws ih =>
    have ha : a < n := hw a (by simp)
    have hws : ∀ x ∈ ws, x < n := fun x hx => hw x (by simp [hx])
    simp only [List.map_cons, List.sum_cons, dite_eq_left ha, binaryFixedLenCode_length,
      ih hws, List.length_cons, Nat.succ_mul]
    omega

lemma encodeRawPolyToBinary_homogDegLe {K : Type*} {n d₀ : ℕ} {p : RawPoly ℕ K}
    (hlt : ∀ t ∈ p, ∀ x ∈ t.1, x < n) (hlen : ∀ t ∈ p, t.1.length = d₀) :
    IsSyntacticHomog (encodeRawPolyToBinary n p) ∧
      ∀ t ∈ encodeRawPolyToBinary n p, t.1.length ≤ d₀ * n := by
  refine ⟨⟨d₀ * n, ?_⟩, ?_⟩
  · intro t ht
    induction p with
    | nil => simp [encodeRawPolyToBinary] at ht
    | cons x xs ih =>
      rw [encodeRawPolyToBinary_cons] at ht
      obtain ⟨w', hw', hw'len⟩ := encodeWordToBinary_length_of_lt (hlt x (by simp))
      rw [hw'] at ht
      simp only [List.mem_cons] at ht
      rcases ht with rfl | ht
      · rw [hw'len, hlen x (by simp)]
      · exact ih (fun t' ht' => hlt t' (by simp [ht'])) (fun t' ht' => hlen t' (by simp [ht'])) ht
  · intro t ht
    induction p with
    | nil => simp [encodeRawPolyToBinary] at ht
    | cons x xs ih =>
      rw [encodeRawPolyToBinary_cons] at ht
      obtain ⟨w', hw', hw'len⟩ := encodeWordToBinary_length_of_lt (hlt x (by simp))
      rw [hw'] at ht
      simp only [List.mem_cons] at ht
      rcases ht with rfl | ht
      · rw [hw'len, hlen x (by simp)]
      · exact ih (fun t' ht' => hlt t' (by simp [ht'])) (fun t' ht' => hlen t' (by simp [ht'])) ht

lemma wrsRawPolys_binary_algEquiv_and_hilbert {K Alph Z RuleIdx : Type*} [Field K]
    {nAlph nZ nRule r : ℕ} (hr : 0 < r) (hn : 1 ≤ nAlph + nZ * r)
    (W : WeightedRewriteSystem K Alph Z RuleIdx r)
    (eAlph : Alph ≃ Fin nAlph) (eZ : Z ≃ Fin nZ) (eRule : RuleIdx ≃ Fin nRule) :
    let nVar := nAlph + nZ * r
    let Y := (wrsRawPolys W eAlph eZ eRule).map (encodeRawPolyToBinary nVar)
    (∀ p ∈ Y, IsSyntacticHomog p ∧ ∀ t ∈ p, t.1.length ≤ 2 * nVar) ∧
    Nonempty (↥(adjoinRawPolyList Y) ≃ₐ[K] ↥W.subalgebra) ∧
    hilbertSeries (adjoinRawPolyList Y) = substPow nVar (hilbertSeries W.subalgebra) := by
  intro nVar Y
  have hhom : ∀ p ∈ Y, IsSyntacticHomog p ∧ ∀ t ∈ p, t.1.length ≤ 2 * nVar := by
    intro p hp
    rcases List.mem_map.mp hp with ⟨p₀, hp₀, rfl⟩
    obtain ⟨hlt, hlen⟩ := wrsRawPolys_homog_lt hr W eAlph eZ eRule hp₀
    rcases hlen with h1 | h2
    · obtain ⟨hsym, hle⟩ := encodeRawPolyToBinary_homogDegLe hlt h1
      exact ⟨hsym, fun t ht => (hle t ht).trans (by omega)⟩
    · exact encodeRawPolyToBinary_homogDegLe hlt h2
  let S_fin : Subalgebra K (FreeAlgebra K (Fin nVar)) :=
    Algebra.adjoin K (evalRawPolyFin nVar '' { q | q ∈ wrsRawPolys W eAlph eZ eRule })
  have hS_fin_eq : S_fin = Subalgebra.map (freeAlgebraCongr (wrsVarEquiv hr eAlph eZ)).toAlgHom W.subalgebra :=
    (adjoinRawPolyListFin_wrsRawPolys hr W eAlph eZ eRule).symm
  have hY_eq : adjoinRawPolyList Y = Subalgebra.map (binaryHomogEmbed K nVar) S_fin := by
    dsimp only [adjoinRawPolyList, S_fin, Y]
    rw [AlgHom.map_adjoin, ← Set.image_comp]
    congr 1
    ext x
    simp only [Set.mem_image, Set.mem_ofPred_eq, List.mem_map, Function.comp_def]
    constructor
    · rintro ⟨p, ⟨q, hq, rfl⟩, rfl⟩
      refine ⟨q, hq, ?_⟩
      exact (evalRawPoly_encodeRawPolyToBinary nVar q).symm
    · rintro ⟨q, hq, rfl⟩
      refine ⟨encodeRawPolyToBinary nVar q, ⟨q, hq, rfl⟩, ?_⟩
      exact evalRawPoly_encodeRawPolyToBinary nVar q
  have h_e1 : ↥W.subalgebra ≃ₐ[K] ↥S_fin := by
    rw [hS_fin_eq]
    exact (freeAlgebraCongr (wrsVarEquiv hr eAlph eZ)).subalgebraMap W.subalgebra
  have h_e2 : ↥S_fin ≃ₐ[K] ↥(adjoinRawPolyList Y) := by
    rw [hY_eq]
    exact Subalgebra.equivMapOfInjective S_fin (binaryHomogEmbed K nVar)
      (binaryHomogEmbed_injective K nVar)
  have hhilb : hilbertSeries (adjoinRawPolyList Y) = substPow nVar (hilbertSeries W.subalgebra) := by
    rw [hY_eq, hilbertSeries_map_binaryHomogEmbed, Nat.max_eq_left hn, hS_fin_eq,
      hilbertSeries_map_freeAlgebraCongr]
  exact ⟨hhom, ⟨(h_e1.trans h_e2).symm⟩, hhilb⟩

end WRSRawPolyBridge

section ComputableEncodingHelpers

lemma primrec_list_replicate {α : Type*} [Primcodable α] :
    Primrec₂ (fun (n : ℕ) (x : α) => List.replicate n x) := by
  have hrec := Primrec.nat_rec (f := fun _ : α => ([] : List α))
    (g := fun (x : α) (q : ℕ × List α) => x :: q.2)
    (Primrec.const [])
    (Primrec₂.mk (Primrec.list_cons.comp Primrec.fst (Primrec.snd.comp Primrec.snd)))
  exact Primrec₂.mk <| (hrec.comp Primrec.snd Primrec.fst).of_eq fun p => by
    dsimp only
    induction p.1 with
    | zero => rfl
    | succ k ih => simp [List.replicate_succ, ih]

lemma primrec_encodeWordToBinary :
    Primrec₂ encodeWordToBinary := by
  let encChar : ℕ → ℕ → List (Fin 2) := fun n a =>
    List.replicate a 0 ++ [1] ++ List.replicate (n - 1 - a) 0
  have hencChar : Primrec₂ encChar := by
    refine Primrec₂.mk ?_
    have h1 : Primrec (fun p : ℕ × ℕ => List.replicate p.2 (0 : Fin 2)) :=
      primrec_list_replicate.comp Primrec.snd (Primrec.const (0 : Fin 2))
    have h2 : Primrec (fun p : ℕ × ℕ => List.replicate (p.1 - 1 - p.2) (0 : Fin 2)) :=
      primrec_list_replicate.comp
        (Primrec.nat_sub.comp (Primrec.nat_sub.comp Primrec.fst (Primrec.const 1)) Primrec.snd)
        (Primrec.const (0 : Fin 2))
    exact Primrec.list_append.comp (Primrec.list_append.comp h1 (Primrec.const [(1 : Fin 2)])) h2
  let step : ℕ → Option (List (Fin 2)) × ℕ → Option (List (Fin 2)) := fun n q =>
    if q.2 < n then
      Option.map (fun l => l ++ encChar n q.2) q.1
    else none
  have hstep : Primrec₂ step := by
    refine Primrec₂.mk ?_
    have hlt : PrimrecPred (fun r : ℕ × (Option (List (Fin 2)) × ℕ) => r.2.2 < r.1) :=
      Primrec.nat_lt.comp (Primrec.snd.comp Primrec.snd) Primrec.fst
    have hsome : Primrec (fun r : ℕ × (Option (List (Fin 2)) × ℕ) =>
        Option.map (fun l => l ++ encChar r.1 r.2.2) r.2.1) := by
      have hsome₂ : Primrec₂ (fun (r : ℕ × (Option (List (Fin 2)) × ℕ)) (l : List (Fin 2)) =>
          some (l ++ encChar r.1 r.2.2)) :=
        Primrec.option_some.comp <|
          Primrec.list_append.comp Primrec.snd
            (hencChar.comp (Primrec.fst.comp Primrec.fst)
              (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
      refine (Primrec.option_casesOn (Primrec.fst.comp Primrec.snd) (Primrec.const none)
        hsome₂).of_eq fun r => ?_
      cases r.2.1 <;> rfl
    exact Primrec.ite hlt hsome (Primrec.const none)
  have hfold : Primrec (fun p : ℕ × List ℕ =>
      p.2.foldl (fun acc a => step p.1 (acc, a)) (some [])) :=
    Primrec.list_foldl Primrec.snd (Primrec.const (some []))
      (Primrec₂.mk <| hstep.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
  refine Primrec₂.mk <| hfold.of_eq fun ⟨n, w⟩ => ?_
  dsimp only
  have hgen : ∀ (acc : List (Fin 2)),
      w.foldl (fun a x => step n (a, x)) (some acc) =
        if ∀ a ∈ w, a < n then
          some (acc ++ List.flatMap (fun a => if ha : a < n then binaryFixedLenCode n ⟨a, ha⟩ else []) w)
        else none := by
    induction w with
    | nil => intro acc; simp
    | cons a ws ih =>
      intro acc
      rw [List.foldl_cons]
      dsimp only [step]
      by_cases ha : a < n
      · rw [ite_eq_left ha, Option.map_some, ih]
        by_cases hws : ∀ x ∈ ws, x < n
        · rw [ite_eq_left hws, ite_eq_left (by intro x hx; rcases List.mem_cons.mp hx with rfl | hx <;> [exact ha; exact hws x hx])]
          simp [encChar, binaryFixedLenCode, ha, List.append_assoc]
        · rw [ite_eq_right hws, ite_eq_right (fun h => hws fun x hx => h x (by simp [hx]))]
      · rw [ite_eq_right ha]
        have hnone : ∀ l : List ℕ, l.foldl (fun a x => step n (a, x)) none = none := by
          intro l; induction l with
          | nil => rfl
          | cons b bs ihb =>
            rw [List.foldl_cons]
            have hsn : step n (none, b) = none := by
              dsimp only [step]; split_ifs <;> rfl
            rw [hsn, ihb]
        rw [hnone, ite_eq_right (fun h => ha (h a (by simp)))]
  simpa [encodeWordToBinary] using hgen []

lemma computable_encodeRawPolyToBinary {K : Type*} [Primcodable K] :
    Computable₂ (encodeRawPolyToBinary (K := K)) := by
  let step : (ℕ × RawPoly ℕ K) × RawPoly (Fin 2) K × (List ℕ × K) → RawPoly (Fin 2) K :=
    fun r =>
      match encodeWordToBinary r.1.1 r.2.2.1 with
      | none => r.2.1
      | some w' => (w', r.2.2.2) :: r.2.1
  have hstep : Computable step := by
    have henc : Computable (fun r : (ℕ × RawPoly ℕ K) × RawPoly (Fin 2) K × (List ℕ × K) =>
        encodeWordToBinary r.1.1 r.2.2.1) :=
      primrec_encodeWordToBinary.to_comp.comp
        (Computable.fst.comp Computable.fst)
        (Computable.fst.comp (Computable.snd.comp Computable.snd))
    have hnone : Computable (fun r : (ℕ × RawPoly ℕ K) × RawPoly (Fin 2) K × (List ℕ × K) => r.2.1) :=
      Computable.fst.comp Computable.snd
    have hsome : Computable₂ (fun (r : (ℕ × RawPoly ℕ K) × RawPoly (Fin 2) K × (List ℕ × K))
        (w' : List (Fin 2)) => (w', r.2.2.2) :: r.2.1) :=
      Computable₂.mk <| Computable.list_cons.comp
        (Computable.pair Computable.snd
          (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.fst))))
        (Computable.fst.comp (Computable.snd.comp Computable.fst))
    exact (Computable.option_casesOn henc hnone hsome).of_eq fun r => by
      dsimp only [step]
      cases encodeWordToBinary r.1.1 r.2.2.1 <;> rfl
  have hfold := computable_list_foldl step
    (Primrec.list_reverse.to_comp.comp Computable.snd)
    (Computable.const ([] : RawPoly (Fin 2) K))
    hstep
  refine Computable₂.mk <| hfold.of_eq fun ⟨n, p⟩ => ?_
  dsimp only
  induction p with
  | nil => rfl
  | cons wc rest ih =>
    rw [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
    dsimp only [encodeRawPolyToBinary, List.filterMap_cons, step]
    cases encodeWordToBinary n wc.1 <;> rfl

lemma computable_list_ofFn {α σ : Type*} [Primcodable α] [Primcodable σ] :
    ∀ (N : ℕ) (f : α → Fin N → σ),
      (∀ i : Fin N, Computable (fun a => f a i)) →
      Computable (fun a => List.ofFn (f a))
  | 0, _, _ => (Computable.const []).of_eq fun _ => rfl
  | N + 1, f, hf =>
    (Computable.list_cons.comp (hf 0)
      (computable_list_ofFn N (fun a i => f a i.succ) (fun i => hf i.succ))).of_eq
      fun a => (List.ofFn_succ (f := f a)).symm

end ComputableEncodingHelpers

/-! ### 4. Polynomial, `AdjoinRoot`, and Torsion-Field Helpers -/

section FieldPolyHelpers

lemma listToPoly_inj_of_getLast_one {p : ℕ} [Fact p.Prime]
    {cs₁ cs₂ : List (ZMod p)} (h₁ : cs₁.getLast? = some 1) (h₂ : cs₂.getLast? = some 1)
    (heq : listToPoly cs₁ = listToPoly cs₂) : cs₁ = cs₂ :=
  listToPoly_eq_of_getLast_one h₁ h₂ heq

lemma evalZModList_eq_zero_iff_eq_of_irred {p : ℕ} [Fact p.Prime]
    {K : Type*} [Field K] [CharP K p] {τ : K} {q : Polynomial (ZMod p)}
    (hq_mon : q.Monic) (hq_irr : Irreducible q)
    (hτ_root : letI : Algebra (ZMod p) K := ZMod.algebra K p; Polynomial.aeval τ q = 0)
    {cs : List (ZMod p)} (hcs_valid : ValidFinExtPoly cs) :
    evalZModList K cs τ = 0 ↔ listToPoly cs = q := by
  let : Algebra (ZMod p) K := ZMod.algebra K p
  have hmin : q = minpoly (ZMod p) τ := minpoly.eq_of_irreducible_of_monic hq_irr hτ_root hq_mon
  rw [evalZModList_eq_aeval p]
  constructor
  · intro hev
    have hdvd : q ∣ listToPoly cs := by
      rw [hmin]
      exact minpoly.dvd (ZMod p) τ hev
    have hassoc : Associated q (listToPoly cs) := hq_irr.associated_of_dvd hcs_valid.2.2 hdvd
    exact (Polynomial.eq_of_monic_of_associated hq_mon hcs_valid.1 hassoc).symm
  · intro heq
    rw [heq]
    exact hτ_root

lemma adjoinRoot_root_ne_zero {p : ℕ} [Fact p.Prime] {q : Polynomial (ZMod p)}
    (hq_mon : q.Monic) (hq_irr : Irreducible q) (hq_neX : q ≠ Polynomial.X) :
    letI : Fact (Irreducible q) := ⟨hq_irr⟩
    AdjoinRoot.root q ≠ 0 := by
  intro h0
  let : Fact (Irreducible q) := ⟨hq_irr⟩
  change AdjoinRoot.mk q Polynomial.X = 0 at h0
  rw [AdjoinRoot.mk_eq_zero] at h0
  have hassoc : Associated q Polynomial.X := hq_irr.associated_of_dvd Polynomial.irreducible_X h0
  exact hq_neX (Polynomial.eq_of_monic_of_associated hq_mon Polynomial.monic_X hassoc)

lemma charP_adjoinRoot_zmod (p : ℕ) [Fact p.Prime] {q : Polynomial (ZMod p)}
    (hq_irr : Irreducible q) :
    letI : Fact (Irreducible q) := ⟨hq_irr⟩
    CharP (AdjoinRoot q) p := by
  let : Fact (Irreducible q) := ⟨hq_irr⟩
  exact charP_of_injective_ringHom (AdjoinRoot.of q).injective p

lemma exists_charP_prime_of_torsion (K : Type*) [Field K]
    (htors : ∀ g : K, g ≠ 0 → ∃ n : ℕ, 0 < n ∧ g ^ n = 1) :
    ∃ p : ℕ, p.Prime ∧ CharP K p := by
  have hn0 : ¬ CharZero K := by
    intro hcz
    obtain ⟨n, hn_pos, hn_pow⟩ := htors (2 : K) (by norm_num)
    have hcast : ((2 ^ n : ℕ) : K) = ((1 : ℕ) : K) := by simpa using hn_pow
    have hnat : 2 ^ n = 1 := Nat.cast_injective hcast
    have hgt : 1 < 2 ^ n := Nat.one_lt_two_pow (by omega)
    omega
  rcases CharP.char_is_prime_or_zero K (ringChar K) with hp | h0
  · exact ⟨ringChar K, hp, ringChar.charP K⟩
  · have : CharP K 0 := h0 ▸ ringChar.charP K
    exact absurd (CharP.charP_to_charZero K) hn0

end FieldPolyHelpers

/-! ### 5. Regimes 1 & 2: Variable Alphabet Quadratic Binomials and Two-Letter Homogeneous -/

section Regime1And2

private lemma primrec_list_flatMap {α β γ : Type*} [Primcodable α] [Primcodable β] [Primcodable γ]
    {l : α → List β} {f : α → β → List γ} (hl : Primrec l) (hf : Primrec₂ f) :
    Primrec (fun a => (l a).flatMap (f a)) := by
  have hstep : Primrec₂ (fun (a : α) (s : List γ × β) => s.1 ++ f a s.2) := by
    refine Primrec₂.mk ?_
    exact Primrec.list_append.comp (Primrec.fst.comp Primrec.snd)
      (hf.comp Primrec.fst (Primrec.snd.comp Primrec.snd))
  have hfold := Primrec.list_foldl hl (Primrec.const ([] : List γ)) hstep
  refine hfold.of_eq fun a => ?_
  have hgen : ∀ (init : List γ) (xs : List β),
      xs.foldl (fun acc x => acc ++ f a x) init = init ++ xs.flatMap (f a) := by
    intro init xs
    induction xs generalizing init with
    | nil => simp
    | cons x xs ih => simp [List.foldl_cons, ih, List.append_assoc]
  rw [hgen [] (l a)]
  simp

private lemma computable_list_map' {α β γ : Type*} [Primcodable α] [Primcodable β] [Primcodable γ]
    {l : α → List β} {f : α → β → γ} (hl : Computable l) (hf : Computable₂ f) :
    Computable (fun a => (l a).map (f a)) := by
  let step : α × List γ × β → List γ := fun r => f r.1 r.2.2 :: r.2.1
  have hstep : Computable step :=
    Computable.list_cons.comp (hf.comp Computable.fst (Computable.snd.comp Computable.snd))
      (Computable.fst.comp Computable.snd)
  have hfold := computable_list_foldl step
    (Primrec.list_reverse.to_comp.comp hl) (Computable.const ([] : List γ)) hstep
  refine hfold.of_eq fun a => ?_
  have hgen : ∀ xs : List β, xs.reverse.foldl (fun acc x => f a x :: acc) [] = xs.map (f a) := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rw [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
      rfl
  exact hgen (l a)

private lemma primrecPred_listAll_quadBinom :
    PrimrecPred (fun np : ℕ × RawPolyList ℕ ℤ => ∀ g ∈ np.2, IsLetterOrQuadBinom np.1 g) := by
  have hdec : Primrec (fun np : ℕ × RawPolyList ℕ ℤ =>
      np.2.all (fun g => decide (IsLetterOrQuadBinom np.1 g))) := by
    have hmem : Primrec (fun q : ℕ × RawPoly ℕ ℤ => decide (IsLetterOrQuadBinom q.1 q.2)) := by
      have hlen : Primrec (fun q : ℕ × RawPoly ℕ ℤ => q.2.length) :=
        Primrec.list_length.comp Primrec.snd
      have hlt_all : Primrec (fun q : ℕ × List ℕ => q.2.all (fun x => decide (x < q.1))) := by
        have hstep : Primrec₂ (fun (q : ℕ × List ℕ) (s : Bool × ℕ) => s.1 && decide (s.2 < q.1)) := by
          refine Primrec₂.mk ?_
          exact Primrec.and.comp (Primrec.fst.comp Primrec.snd)
            ((Primrec.nat_lt.comp (Primrec.snd.comp Primrec.snd)
              (Primrec.fst.comp Primrec.fst)).decide)
        have hf := Primrec.list_foldl Primrec.snd (Primrec.const true) hstep
        refine hf.of_eq fun q => ?_
        have hgen : ∀ (b : Bool) (xs : List ℕ),
            xs.foldl (fun acc x => acc && decide (x < q.1)) b =
              (b && xs.all (fun x => decide (x < q.1))) := by
          intro b xs
          induction xs generalizing b with
          | nil => simp
          | cons x xs ih =>
            rw [List.foldl_cons, ih]
            simp [Bool.and_assoc]
        simpa using hgen true q.2
      have ht_all1 : Primrec (fun q : ℕ × RawPoly ℕ ℤ =>
          q.2.all (fun t => decide (t.1.length = 1) &&
            t.1.all (fun x => decide (x < q.1)) && decide (t.2 = 1))) := by
        have hstep : Primrec₂ (fun (q : ℕ × RawPoly ℕ ℤ) (s : Bool × (List ℕ × ℤ)) =>
            s.1 && (decide (s.2.1.length = 1) &&
              (s.2.1.all (fun x => decide (x < q.1)) && decide (s.2.2 = 1)))) := by
          refine Primrec₂.mk ?_
          exact Primrec.and.comp (Primrec.fst.comp Primrec.snd)
            (Primrec.and.comp
              ((Primrec.eq.comp (Primrec.list_length.comp
                (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))) (Primrec.const 1)).decide)
              (Primrec.and.comp
                (hlt_all.comp (Primrec.pair (Primrec.fst.comp Primrec.fst)
                  (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))))
                ((Primrec.eq.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
                  (Primrec.const (1 : ℤ))).decide)))
        have hf := Primrec.list_foldl Primrec.snd (Primrec.const true) hstep
        refine hf.of_eq fun q => ?_
        have hgen : ∀ (b : Bool) (xs : RawPoly ℕ ℤ),
            xs.foldl (fun acc t => acc && (decide (t.1.length = 1) &&
              (t.1.all (fun x => decide (x < q.1)) && decide (t.2 = 1)))) b =
              (b && xs.all (fun t => decide (t.1.length = 1) &&
                t.1.all (fun x => decide (x < q.1)) && decide (t.2 = 1))) := by
          intro b xs
          induction xs generalizing b with
          | nil => simp
          | cons x xs ih =>
            rw [List.foldl_cons, ih]
            simp [Bool.and_assoc]
        simpa using hgen true q.2
      have ht_all2 : Primrec (fun q : ℕ × RawPoly ℕ ℤ =>
          q.2.all (fun t => decide (t.1.length = 2) &&
            t.1.all (fun x => decide (x < q.1)))) := by
        have hstep : Primrec₂ (fun (q : ℕ × RawPoly ℕ ℤ) (s : Bool × (List ℕ × ℤ)) =>
            s.1 && (decide (s.2.1.length = 2) &&
              s.2.1.all (fun x => decide (x < q.1)))) := by
          refine Primrec₂.mk ?_
          exact Primrec.and.comp (Primrec.fst.comp Primrec.snd)
            (Primrec.and.comp
              ((Primrec.eq.comp (Primrec.list_length.comp
                (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))) (Primrec.const 2)).decide)
              (hlt_all.comp (Primrec.pair (Primrec.fst.comp Primrec.fst)
                (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))))
        have hf := Primrec.list_foldl Primrec.snd (Primrec.const true) hstep
        refine hf.of_eq fun q => ?_
        have hgen : ∀ (b : Bool) (xs : RawPoly ℕ ℤ),
            xs.foldl (fun acc t => acc && (decide (t.1.length = 2) &&
              t.1.all (fun x => decide (x < q.1)))) b =
              (b && xs.all (fun t => decide (t.1.length = 2) &&
                t.1.all (fun x => decide (x < q.1)))) := by
          intro b xs
          induction xs generalizing b with
          | nil => simp
          | cons x xs ih =>
            rw [List.foldl_cons, ih]
            simp [Bool.and_assoc]
        simpa using hgen true q.2
      have hsnd0 : Primrec (fun q : ℕ × RawPoly ℕ ℤ => q.2[0]?.map Prod.snd) :=
        (Primrec.option_map₁ Primrec.snd).comp
          (Primrec.list_getElem?.comp Primrec.snd (Primrec.const 0))
      have hsnd1 : Primrec (fun q : ℕ × RawPoly ℕ ℤ => q.2[1]?.map Prod.snd) :=
        (Primrec.option_map₁ Primrec.snd).comp
          (Primrec.list_getElem?.comp Primrec.snd (Primrec.const 1))
      have hbody := Primrec.or.comp
        (Primrec.and.comp ((Primrec.eq.comp hlen (Primrec.const 1)).decide) ht_all1)
        (Primrec.and.comp ((Primrec.eq.comp hlen (Primrec.const 2)).decide)
          (Primrec.and.comp ht_all2
            (Primrec.and.comp
              ((Primrec.eq.comp hsnd0 (Primrec.const (some (1 : ℤ)))).decide)
              ((Primrec.eq.comp hsnd1 (Primrec.const (some (-1 : ℤ)))).decide))))
      refine hbody.of_eq fun q => ?_
      rcases q with ⟨n, p⟩
      rw [Bool.eq_iff_iff]
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
      rcases p with _ | ⟨⟨w₁, c₁⟩, _ | ⟨⟨w₂, c₂⟩, _ | ⟨t₃, rest⟩⟩⟩
      · simp [IsLetterOrQuadBinom]
      · rcases w₁ with _ | ⟨x, _ | ⟨x', xs⟩⟩
        · simp [IsLetterOrQuadBinom]
        · simp [IsLetterOrQuadBinom]
        · simp [IsLetterOrQuadBinom]
      · rcases w₁ with _ | ⟨x₁, _ | ⟨y₁, _ | ⟨z₁, ws₁⟩⟩⟩ <;>
          rcases w₂ with _ | ⟨x₂, _ | ⟨y₂, _ | ⟨z₂, ws₂⟩⟩⟩ <;>
          (simp [IsLetterOrQuadBinom, and_assoc])
      · simp [IsLetterOrQuadBinom]
    have hstep : Primrec₂ (fun (np : ℕ × RawPolyList ℕ ℤ) (s : Bool × RawPoly ℕ ℤ) =>
        s.1 && decide (IsLetterOrQuadBinom np.1 s.2)) := by
      refine Primrec₂.mk ?_
      exact Primrec.and.comp (Primrec.fst.comp Primrec.snd)
        (hmem.comp (Primrec.pair (Primrec.fst.comp Primrec.fst)
          (Primrec.snd.comp Primrec.snd)))
    have hfold := Primrec.list_foldl Primrec.snd (Primrec.const true) hstep
    refine hfold.of_eq fun np => ?_
    have hgen : ∀ (b : Bool) (xs : RawPolyList ℕ ℤ),
        xs.foldl (fun acc g => acc && decide (IsLetterOrQuadBinom np.1 g)) b =
          (b && xs.all (fun g => decide (IsLetterOrQuadBinom np.1 g))) := by
      intro b xs
      induction xs generalizing b with
      | nil => simp
      | cons x xs ih =>
        rw [List.foldl_cons, ih]
        simp [Bool.and_assoc]
    simpa using hgen true np.2
  have hiff : ∀ np : ℕ × RawPolyList ℕ ℤ,
      np.2.all (fun g => decide (IsLetterOrQuadBinom np.1 g)) = true ↔
        ∀ g ∈ np.2, IsLetterOrQuadBinom np.1 g := by
    intro np
    simp [List.all_eq_true]
  let d_out : DecidablePred (fun np : ℕ × RawPolyList ℕ ℤ => ∀ g ∈ np.2, IsLetterOrQuadBinom np.1 g) :=
    fun np => decidable_of_iff _ (hiff np)
  exact ⟨d_out, hdec.of_eq fun np => by
    rw [Bool.eq_iff_iff, @decide_eq_true_iff _ (d_out np), hiff]⟩

private abbrev Pow2NonIdxState (Q : Type) : Type :=
  Fin 14 ⊕ Pow2Parity ⊕ Bool ⊕ (Fin 5 × Q) ⊕ (Q × Bool)

private def pow2FromNonIdx {Q : Type} (k : ℕ) : Pow2NonIdxState Q → Pow2State Q k
  | Sum.inl 0 => .start
  | Sum.inl 1 => .valTally
  | Sum.inl 2 => .valPad
  | Sum.inl 3 => .valRewind
  | Sum.inl 4 => .pow2Rewind
  | Sum.inl 5 => .pow2DoneRewind
  | Sum.inl 6 => .majFindZero
  | Sum.inl 7 => .majRewindForOne
  | Sum.inl 8 => .majFindOne
  | Sum.inl 9 => .majRewindLoop
  | Sum.inl 10 => .majRewindFinal
  | Sum.inl 11 => .majCheckLeftover
  | Sum.inl 12 => .majSuccessRewind
  | Sum.inl 13 => .resetRewind
  | Sum.inr (Sum.inl p) => .pow2Scan p
  | Sum.inr (Sum.inr (Sum.inl b)) => .resetScan b
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl (0, q)))) => .clockSeek q
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl (1, q)))) => .clockRewind q
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl (2, q)))) => .placeHeadRight q
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl (3, q)))) => .placeHeadLeft q
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl (4, q)))) => .simRewind q
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (q, b)))) => .headSeek q b

private def pow2StateSplit {Q : Type} (k : ℕ) :
    Pow2State Q k ≃ Pow2NonIdxState Q ⊕ Fin (k + 2) where
  toFun
    | .start => Sum.inl (Sum.inl 0)
    | .valTally => Sum.inl (Sum.inl 1)
    | .valPad => Sum.inl (Sum.inl 2)
    | .valRewind => Sum.inl (Sum.inl 3)
    | .pow2Rewind => Sum.inl (Sum.inl 4)
    | .pow2DoneRewind => Sum.inl (Sum.inl 5)
    | .majFindZero => Sum.inl (Sum.inl 6)
    | .majRewindForOne => Sum.inl (Sum.inl 7)
    | .majFindOne => Sum.inl (Sum.inl 8)
    | .majRewindLoop => Sum.inl (Sum.inl 9)
    | .majRewindFinal => Sum.inl (Sum.inl 10)
    | .majCheckLeftover => Sum.inl (Sum.inl 11)
    | .majSuccessRewind => Sum.inl (Sum.inl 12)
    | .resetRewind => Sum.inl (Sum.inl 13)
    | .valIdx i => Sum.inr i
    | .pow2Scan p => Sum.inl (Sum.inr (Sum.inl p))
    | .resetScan b => Sum.inl (Sum.inr (Sum.inr (Sum.inl b)))
    | .clockSeek q => Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (0, q)))))
    | .clockRewind q => Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (1, q)))))
    | .placeHeadRight q => Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (2, q)))))
    | .placeHeadLeft q => Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (3, q)))))
    | .simRewind q => Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (4, q)))))
    | .headSeek q b => Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (q, b)))))
  invFun
    | Sum.inl q₀ => pow2FromNonIdx k q₀
    | Sum.inr i => .valIdx i
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with (u | p | b | ⟨j, q⟩ | ⟨q, b⟩) | i
    · fin_cases u <;> rfl
    · rfl
    · rfl
    · fin_cases j <;> rfl
    · rfl
    · rfl

private lemma pow2Step_nonIdx_eq {Digit : Type} [DecidableEq Digit]
    (M : OneSidedTM (Option Digit)) {k : ℕ}
    (exactTarget : Option { t : List Digit // t.length = k })
    (q₀ : Pow2NonIdxState M.State) (a : Pow2Alph Digit M.Γ) :
    (match pow2Step M exactTarget ((pow2StateSplit k).symm (Sum.inl q₀)) a with
      | none => none
      | some (q', a', dir) => some (pow2StateSplit k q', a', dir)) =
    (match pow2Step M (none : Option { t : List Digit // t.length = 0 })
        ((pow2StateSplit 0).symm (Sum.inl q₀)) a with
      | none => none
      | some (q', a', dir) =>
        some (match pow2StateSplit 0 q' with
          | Sum.inl q'₀ => Sum.inl q'₀
          | Sum.inr _ => Sum.inr ⟨0, by omega⟩, a', dir)) := by
  change (match pow2Step M exactTarget (pow2FromNonIdx k q₀) a with
      | none => none
      | some (q', a', dir) => some (pow2StateSplit k q', a', dir)) =
    (match pow2Step M (none : Option { t : List Digit // t.length = 0 })
        (pow2FromNonIdx 0 q₀) a with
      | none => none
      | some (q', a', dir) =>
        some (match pow2StateSplit 0 q' with
          | Sum.inl q'₀ => Sum.inl q'₀
          | Sum.inr _ => Sum.inr ⟨0, by omega⟩, a', dir))
  rcases q₀ with i | p | b | ⟨j, q⟩ | ⟨q, b⟩
  · fin_cases i
    · cases a <;> rfl
    · cases a with
      | L | R => rfl
      | cell c =>
        rcases c with ⟨lbl, w, hh, cl, ac, ma⟩
        dsimp only [pow2FromNonIdx, pow2Step]
        split_ifs
        · cases lbl <;> rfl
        · rfl
    · cases a with
      | L | R => rfl
      | cell c =>
        dsimp only [pow2FromNonIdx, pow2Step]
        split_ifs <;> rfl
    · cases a <;> rfl
    · cases a <;> rfl
    · cases a with
      | R | cell _ => rfl
      | L =>
        dsimp only [pow2FromNonIdx, pow2Step]
        split_ifs <;> rfl
    · cases a with
      | L | R => rfl
      | cell c =>
        dsimp only [pow2FromNonIdx, pow2Step]
        split_ifs <;> rfl
    · cases a <;> rfl
    · cases a with
      | L | R => rfl
      | cell c =>
        dsimp only [pow2FromNonIdx, pow2Step]
        split_ifs <;> rfl
    · cases a <;> rfl
    · cases a <;> rfl
    · cases a with
      | L | R => rfl
      | cell c =>
        dsimp only [pow2FromNonIdx, pow2Step]
        split_ifs <;> rfl
    · cases a <;> rfl
    · cases a <;> rfl
  · cases a with
    | L => rfl
    | R => cases p <;> rfl
    | cell c =>
      dsimp only [pow2FromNonIdx, pow2Step]
      split_ifs
      · rfl
      · cases p <;> rfl
  · cases a <;> rfl
  · fin_cases j
    · cases a with
      | L | R => rfl
      | cell c =>
        dsimp only [pow2FromNonIdx, pow2Step]
        split_ifs <;> rfl
    · cases a <;> rfl
    · cases a <;> rfl
    · cases a <;> rfl
    · cases a with
      | R | cell _ => rfl
      | L =>
        dsimp only [pow2FromNonIdx, pow2Step]
        split_ifs <;> rfl
  · cases a with
    | L | R => rfl
    | cell c =>
      by_cases hhh : c.hasHead = false
      · dsimp only [pow2FromNonIdx, pow2Step]; simp only [hhh]; rfl
      · dsimp only [pow2FromNonIdx, pow2Step]; simp only [hhh]
        cases b <;> cases M.step q _ c.work with
        | none => rfl
        | some val =>
          rcases val with ⟨q', a', dir⟩
          cases dir <;> rfl

private def qbEvalMarker (nAlph nS₀ e : ℕ) (m : ℕ × ℕ) : ℕ :=
  if m.1 = 0 then nAlph + m.2
  else if m.1 = 1 then nAlph + nS₀ + m.2
  else if m.1 = 2 then nAlph + (nS₀ + e + 2) + m.2
  else if m.1 = 3 then nAlph + (nS₀ + e + 2) + nS₀ + m.2
  else nAlph + 2 * (nS₀ + e + 2) + m.2

private lemma primrec_qbEvalMarker (nAlph nS₀ : ℕ) :
    Primrec₂ (qbEvalMarker nAlph nS₀) := by
  refine Primrec₂.mk ?_
  have hc0 : Primrec (fun p : ℕ × (ℕ × ℕ) => decide (p.2.1 = 0)) :=
    (Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 0)).decide
  have hc1 : Primrec (fun p : ℕ × (ℕ × ℕ) => decide (p.2.1 = 1)) :=
    (Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 1)).decide
  have hc2 : Primrec (fun p : ℕ × (ℕ × ℕ) => decide (p.2.1 = 2)) :=
    (Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 2)).decide
  have hc3 : Primrec (fun p : ℕ × (ℕ × ℕ) => decide (p.2.1 = 3)) :=
    (Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 3)).decide
  have hb0 : Primrec (fun p : ℕ × (ℕ × ℕ) => nAlph + p.2.2) :=
    Primrec.nat_add.comp (Primrec.const nAlph) (Primrec.snd.comp Primrec.snd)
  have hb1 : Primrec (fun p : ℕ × (ℕ × ℕ) => nAlph + nS₀ + p.2.2) :=
    Primrec.nat_add.comp (Primrec.const (nAlph + nS₀)) (Primrec.snd.comp Primrec.snd)
  have hb2 : Primrec (fun p : ℕ × (ℕ × ℕ) => nAlph + (nS₀ + p.1 + 2) + p.2.2) :=
    Primrec.nat_add.comp
      (Primrec.nat_add.comp (Primrec.const nAlph)
        (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.const nS₀) Primrec.fst)
          (Primrec.const 2)))
      (Primrec.snd.comp Primrec.snd)
  have hb3 : Primrec (fun p : ℕ × (ℕ × ℕ) => nAlph + (nS₀ + p.1 + 2) + nS₀ + p.2.2) :=
    Primrec.nat_add.comp
      (Primrec.nat_add.comp
        (Primrec.nat_add.comp (Primrec.const nAlph)
          (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.const nS₀) Primrec.fst)
            (Primrec.const 2)))
        (Primrec.const nS₀))
      (Primrec.snd.comp Primrec.snd)
  have hb4 : Primrec (fun p : ℕ × (ℕ × ℕ) => nAlph + 2 * (nS₀ + p.1 + 2) + p.2.2) :=
    Primrec.nat_add.comp
      (Primrec.nat_add.comp (Primrec.const nAlph)
        (Primrec.nat_mul.comp (Primrec.const 2)
          (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.const nS₀) Primrec.fst)
            (Primrec.const 2))))
      (Primrec.snd.comp Primrec.snd)
  exact (Primrec.cond hc0 hb0
    (Primrec.cond hc1 hb1
      (Primrec.cond hc2 hb2
        (Primrec.cond hc3 hb3 hb4)))).of_eq fun ⟨e, k, v⟩ => by
    rcases k with _ | _ | _ | _ | k <;> simp [qbEvalMarker]

private abbrev QBRuleDesc := (Bool × ℕ × (ℕ × ℕ)) × (Bool × ℕ × (ℕ × ℕ))

private def qbEvalPat (nAlph nS₀ e : ℕ) (p : Bool × ℕ × (ℕ × ℕ)) : List ℕ :=
  let m := qbEvalMarker nAlph nS₀ e p.2.2
  if p.1 then [p.2.1, m] else [m, p.2.1]

private def qbEvalRule (nAlph nS₀ e : ℕ) (r : QBRuleDesc) : RawPoly ℕ ℤ :=
  [(qbEvalPat nAlph nS₀ e r.1, 1), (qbEvalPat nAlph nS₀ e r.2, -1)]

private lemma primrec_qbEvalRule (nAlph nS₀ : ℕ) :
    Primrec₂ (qbEvalRule nAlph nS₀) := by
  have hevalPat : Primrec₂ (qbEvalPat nAlph nS₀) := by
    refine Primrec₂.mk ?_
    have hm : Primrec (fun q : ℕ × (Bool × ℕ × (ℕ × ℕ)) => qbEvalMarker nAlph nS₀ q.1 q.2.2.2) :=
      (primrec_qbEvalMarker nAlph nS₀).comp Primrec.fst (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
    have ht : Primrec (fun q : ℕ × (Bool × ℕ × (ℕ × ℕ)) => q.2.2.1) :=
      Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
    have hpT : Primrec (fun q : ℕ × (Bool × ℕ × (ℕ × ℕ)) =>
        [q.2.2.1, qbEvalMarker nAlph nS₀ q.1 q.2.2.2]) :=
      Primrec.list_cons.comp ht (Primrec.list_cons.comp hm (Primrec.const []))
    have hpF : Primrec (fun q : ℕ × (Bool × ℕ × (ℕ × ℕ)) =>
        [qbEvalMarker nAlph nS₀ q.1 q.2.2.2, q.2.2.1]) :=
      Primrec.list_cons.comp hm (Primrec.list_cons.comp ht (Primrec.const []))
    exact (Primrec.cond (Primrec.fst.comp Primrec.snd) hpT hpF).of_eq fun q => by
      dsimp only [qbEvalPat]; cases q.2.1 <;> rfl
  refine Primrec₂.mk ?_
  exact Primrec.list_cons.comp
    (Primrec.pair (hevalPat.comp Primrec.fst (Primrec.fst.comp Primrec.snd)) (Primrec.const (1 : ℤ)))
    (Primrec.list_cons.comp
      (Primrec.pair (hevalPat.comp Primrec.fst (Primrec.snd.comp Primrec.snd)) (Primrec.const (-1 : ℤ)))
      (Primrec.const []))

private lemma quadBinom_builder (M : OneSidedTM (Option Unit)) :
    ∃ build : ℕ → ℕ × RawPolyList ℕ ℤ,
      Primrec build ∧
      (∀ e : ℕ, 1 ≤ (build e).1) ∧
      (∀ e : ℕ, ∀ g ∈ (build e).2, IsLetterOrQuadBinom (build e).1 g) ∧
      (∀ (K : Type) [Field K] (e : ℕ),
        let exactTarget : Option { t : List Unit // t.length = e } :=
          some ⟨List.replicate e (), List.length_replicate⟩
        let idxWeight : Unit → Matrix (Fin 1) (Fin 1) K := fun _ => 1
        let closeWeight : Matrix (Fin 1) (Fin 1) K := 1
        let V := pow2Verifier M exactTarget idxWeight (fun _ => by simp [idxWeight]) closeWeight (by simp [closeWeight])
        let W := V.toWRS.disjointUnion (fourRuleSystem K 1)
        ∃ (nAlph nZ nRule : ℕ)
          (eAlph : (Pow2Alph Unit M.Γ ⊕ Fin 2) ≃ Fin nAlph)
          (eZ : ((Pow2State M.State e ⊕ Pow2State M.State e) ⊕ Fin 4) ≃ Fin nZ)
          (eRule : (FTMRuleIdx V ⊕ Fin 4) ≃ Fin nRule),
          (build e).1 = nAlph + nZ * 1 ∧
          (∀ p : RawPoly ℕ K,
            p ∈ (build e).2.map (RawPoly.mapCoeff (Int.cast : ℤ → K)) ↔
              p ∈ wrsRawPolys W eAlph eZ eRule)) := by
  classical
  let nAlph₁ : ℕ := Fintype.card (Pow2Alph Unit M.Γ)
  let eAlph₁ : Pow2Alph Unit M.Γ ≃ Fin nAlph₁ := Fintype.equivFin (Pow2Alph Unit M.Γ)
  let nAlph : ℕ := nAlph₁ + 2
  let eAlph : (Pow2Alph Unit M.Γ ⊕ Fin 2) ≃ Fin nAlph :=
    { toFun := fun x => match x with
        | Sum.inl a => ⟨(eAlph₁ a).1, Nat.lt_add_right 2 (eAlph₁ a).2⟩
        | Sum.inr b => ⟨nAlph₁ + b.1, by omega⟩
      invFun := fun i => if h : i.1 < nAlph₁ then Sum.inl (eAlph₁.symm ⟨i.1, h⟩)
        else Sum.inr ⟨i.1 - nAlph₁, by omega⟩
      left_inv := fun x => by
        rcases x with a | b
        · simp [(eAlph₁ a).2]
        · have hge : ¬ (nAlph₁ + b.1 < nAlph₁) := by omega
          simp [hge]
      right_inv := fun i => by
        by_cases h : i.1 < nAlph₁
        · simp [h]
        · simp only [h, ↓reduceDIte]
          ext; dsimp; omega }
  let nS₀ : ℕ := Fintype.card (Pow2NonIdxState M.State)
  let eS₀ : Pow2NonIdxState M.State ≃ Fin nS₀ := Fintype.equivFin (Pow2NonIdxState M.State)
  let nZ : ℕ → ℕ := fun e => 2 * (nS₀ + (e + 2)) + 4
  let eS : ∀ e : ℕ, Pow2State M.State e ≃ Fin (nS₀ + (e + 2)) := fun e =>
    { toFun := fun q => match pow2StateSplit e q with
        | Sum.inl q₀ => ⟨(eS₀ q₀).1, Nat.lt_add_right (e + 2) (eS₀ q₀).2⟩
        | Sum.inr i => ⟨nS₀ + i.1, by omega⟩
      invFun := fun k => if h : k.1 < nS₀ then
        (pow2StateSplit e).symm (Sum.inl (eS₀.symm ⟨k.1, h⟩))
        else (pow2StateSplit e).symm (Sum.inr ⟨k.1 - nS₀, by omega⟩)
      left_inv := fun q => by
        cases hq : pow2StateSplit e q with
        | inl q₀ =>
          dsimp only; rw [hq]
          simp only [(eS₀ q₀).2, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply]
          exact ((pow2StateSplit e).symm_apply_eq.mpr hq.symm)
        | inr i =>
          dsimp only; rw [hq]
          have hge : ¬ (nS₀ + i.1 < nS₀) := by omega
          simp only [hge, ↓reduceDIte]
          have heq : (⟨nS₀ + i.1 - nS₀, by omega⟩ : Fin (e + 2)) = i := by ext; simp
          rw [heq]
          exact ((pow2StateSplit e).symm_apply_eq.mpr hq.symm)
      right_inv := fun k => by
        by_cases h : k.1 < nS₀
        · simp [h]
        · simp only [h, ↓reduceDIte, Equiv.apply_symm_apply]
          ext; dsimp; omega }
  let eZ : ∀ e : ℕ, ((Pow2State M.State e ⊕ Pow2State M.State e) ⊕ Fin 4) ≃ Fin (nZ e) := fun e =>
    { toFun := fun z => match z with
        | Sum.inl (Sum.inl q) => ⟨(eS e q).1, by have := (eS e q).2; dsimp [nZ]; omega⟩
        | Sum.inl (Sum.inr q) => ⟨(nS₀ + (e + 2)) + (eS e q).1, by have := (eS e q).2; dsimp [nZ]; omega⟩
        | Sum.inr k => ⟨2 * (nS₀ + (e + 2)) + k.1, by dsimp [nZ]; omega⟩
      invFun := fun i =>
        if h1 : i.1 < nS₀ + (e + 2) then
          Sum.inl (Sum.inl ((eS e).symm ⟨i.1, h1⟩))
        else if h2 : i.1 < 2 * (nS₀ + (e + 2)) then
          Sum.inl (Sum.inr ((eS e).symm ⟨i.1 - (nS₀ + (e + 2)), by omega⟩))
        else
          Sum.inr ⟨i.1 - 2 * (nS₀ + (e + 2)), by dsimp [nZ] at *; omega⟩
      left_inv := fun z => by
        rcases z with (q | q) | k
        · simp [(eS e q).2]
        · have h1 : ¬ (nS₀ + (e + 2) + (eS e q).1 < nS₀ + (e + 2)) := by omega
          have h2 : nS₀ + (e + 2) + (eS e q).1 < 2 * (nS₀ + (e + 2)) := by
            have := (eS e q).2; omega
          simp only [h1, h2, ↓reduceDIte, Sum.inl.injEq, Sum.inr.injEq]
          have heq : (⟨nS₀ + (e + 2) + (eS e q).1 - (nS₀ + (e + 2)), by omega⟩ :
              Fin (nS₀ + (e + 2))) = eS e q := by ext; simp
          rw [heq, Equiv.symm_apply_apply]
        · have h1 : ¬ (2 * (nS₀ + (e + 2)) + k.1 < nS₀ + (e + 2)) := by omega
          have h2 : ¬ (2 * (nS₀ + (e + 2)) + k.1 < 2 * (nS₀ + (e + 2))) := by omega
          simp only [h1, h2, ↓reduceDIte, Sum.inr.injEq]
          ext; simp
      right_inv := fun i => by
        by_cases h1 : i.1 < nS₀ + (e + 2)
        · simp [h1]
        · by_cases h2 : i.1 < 2 * (nS₀ + (e + 2))
          · simp only [h1, h2, ↓reduceDIte, Equiv.apply_symm_apply]
            ext; dsimp; omega
          · simp only [h1, h2, ↓reduceDIte]
            ext; dsimp; omega }
  let tapePolys : RawPolyList ℕ ℤ := List.ofFn fun a : Fin nAlph => [([a.1], (1 : ℤ))]
  let fourDescs : List QBRuleDesc :=
    [ ((false, nAlph₁, (4, 0)), (true, nAlph₁, (4, 1))),
      ((false, nAlph₁ + 1, (4, 1)), (false, nAlph₁ + 1, (4, 2))),
      ((true, nAlph₁, (4, 2)), (false, nAlph₁, (4, 3))),
      ((false, nAlph₁, (4, 3)), (false, nAlph₁, (4, 0))) ]
  let nonIdxInrDescs : List QBRuleDesc :=
    List.ofFn fun p : Fin (nS₀ * nAlph₁) =>
      let ij := finProdFinEquiv.symm p
      ((true, ij.2.1, (2, ij.1.1)), (false, ij.2.1, (0, ij.1.1)))
  let nonIdxInlDescs : List QBRuleDesc :=
    (List.finRange (nS₀ * nAlph₁)).filterMap fun p =>
      let ij := finProdFinEquiv.symm p
      let q₀ := eS₀.symm ij.1
      let a := eAlph₁.symm ij.2
      match pow2Step M (none : Option { t : List Unit // t.length = 0 })
          ((pow2StateSplit 0).symm (Sum.inl q₀)) a with
      | none => none
      | some (q', a', dir) =>
        let lhs : Bool × ℕ × (ℕ × ℕ) := (false, ij.2.1, (0, ij.1.1))
        let rhsM : ℕ × ℕ := match dir with
          | .left => match pow2StateSplit 0 q' with
            | Sum.inl q'₀ => (2, (eS₀ q'₀).1)
            | Sum.inr _ => (3, 0)
          | _ => match pow2StateSplit 0 q' with
            | Sum.inl q'₀ => (0, (eS₀ q'₀).1)
            | Sum.inr _ => (1, 0)
        let rhs : Bool × ℕ × (ℕ × ℕ) := (decide (dir = .right), (eAlph₁ a').1, rhsM)
        some (lhs, rhs)
  let fixedDescs : List QBRuleDesc := fourDescs ++ nonIdxInrDescs ++ nonIdxInlDescs
  let valIdxInrAlphs : List ℕ := List.ofFn fun a : Fin nAlph₁ => a.1
  let valIdxInlAlphs (hasHead isIdx : Bool) : List ℕ :=
    (List.finRange nAlph₁).filterMap fun k =>
      match eAlph₁.symm k with
      | .cell c =>
        if c.work = c.label.initWork M ∧ c.hasHead = hasHead ∧ c.clock = false ∧
            c.active = true ∧ c.matched = false ∧
            (if isIdx then c.label = .indexDigit () else c.label = .sepHash) then
          some k.1
        else none
      | _ => none
  let L_TT := valIdxInlAlphs true true
  let L_TF := valIdxInlAlphs true false
  let L_FT := valIdxInlAlphs false true
  let L_FF := valIdxInlAlphs false false
  let valTallyIdx : ℕ := (eS₀ (Sum.inl 1)).1
  let valIdxRules : ℕ → ℕ → RawPolyList ℕ ℤ := fun e i =>
    (valIdxInrAlphs.map fun a => qbEvalRule nAlph nS₀ e ((true, a, (3, i)), (false, a, (1, i)))) ++
    (if i < e then
      ((if i = 0 then L_TT else L_FT).map fun a =>
        qbEvalRule nAlph nS₀ e ((false, a, (1, i)), (true, a, (1, i + 1))))
     else
      ((if i = 0 then L_TF else L_FF).map fun a =>
        qbEvalRule nAlph nS₀ e ((false, a, (1, i)), (true, a, (0, valTallyIdx)))))
  let build : ℕ → ℕ × RawPolyList ℕ ℤ := fun e =>
    (nAlph + nZ e,
      tapePolys ++ fixedDescs.map (qbEvalRule nAlph nS₀ e) ++
        (List.range (e + 2)).flatMap (valIdxRules e))
  have hbuild_prim : Primrec build := by
    have hev := primrec_qbEvalRule nAlph nS₀
    have hdim : Primrec (fun e : ℕ => nAlph + nZ e) := by
      have hnS : Primrec (fun e : ℕ => nS₀ + (e + 2)) :=
        Primrec.nat_add.comp (Primrec.const nS₀) (Primrec.nat_add.comp Primrec.id (Primrec.const 2))
      exact Primrec.nat_add.comp (Primrec.const nAlph)
        (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) hnS) (Primrec.const 4))
    have hfixed : Primrec (fun e : ℕ => fixedDescs.map (qbEvalRule nAlph nS₀ e)) :=
      Primrec.list_map (Primrec.const fixedDescs) hev
    have hvalIdx : Primrec₂ valIdxRules := by
      refine Primrec₂.mk ?_
      have h1 : Primrec (fun q : ℕ × ℕ => valIdxInrAlphs.map fun a =>
          qbEvalRule nAlph nS₀ q.1 ((true, a, (3, q.2)), (false, a, (1, q.2)))) := by
        have hdesc : Primrec₂ (fun (q : ℕ × ℕ) (a : ℕ) =>
            qbEvalRule nAlph nS₀ q.1 ((true, a, (3, q.2)), (false, a, (1, q.2)))) :=
          Primrec₂.mk <| hev.comp (Primrec.fst.comp Primrec.fst)
            (Primrec.pair
              (Primrec.pair (Primrec.const true)
                (Primrec.pair Primrec.snd (Primrec.pair (Primrec.const 3) (Primrec.snd.comp Primrec.fst))))
              (Primrec.pair (Primrec.const false)
                (Primrec.pair Primrec.snd (Primrec.pair (Primrec.const 1) (Primrec.snd.comp Primrec.fst)))))
        exact Primrec.list_map (Primrec.const valIdxInrAlphs) hdesc
      have h0 : Primrec (fun q : ℕ × ℕ => decide (q.2 = 0)) :=
        (Primrec.eq.comp Primrec.snd (Primrec.const 0)).decide
      have hL1 : Primrec (fun q : ℕ × ℕ => if q.2 = 0 then L_TT else L_FT) :=
        (Primrec.cond h0 (Primrec.const L_TT) (Primrec.const L_FT)).of_eq fun q => by
          by_cases h : q.2 = 0 <;> simp [h]
      have hL2 : Primrec (fun q : ℕ × ℕ => if q.2 = 0 then L_TF else L_FF) :=
        (Primrec.cond h0 (Primrec.const L_TF) (Primrec.const L_FF)).of_eq fun q => by
          by_cases h : q.2 = 0 <;> simp [h]
      have hbranch1 : Primrec (fun q : ℕ × ℕ =>
          (if q.2 = 0 then L_TT else L_FT).map fun a =>
            qbEvalRule nAlph nS₀ q.1 ((false, a, (1, q.2)), (true, a, (1, q.2 + 1)))) := by
        have hdesc : Primrec₂ (fun (q : ℕ × ℕ) (a : ℕ) =>
            qbEvalRule nAlph nS₀ q.1 ((false, a, (1, q.2)), (true, a, (1, q.2 + 1)))) :=
          Primrec₂.mk <| hev.comp (Primrec.fst.comp Primrec.fst)
            (Primrec.pair
              (Primrec.pair (Primrec.const false)
                (Primrec.pair Primrec.snd (Primrec.pair (Primrec.const 1) (Primrec.snd.comp Primrec.fst))))
              (Primrec.pair (Primrec.const true)
                (Primrec.pair Primrec.snd (Primrec.pair (Primrec.const 1)
                  (Primrec.succ.comp (Primrec.snd.comp Primrec.fst))))))
        exact Primrec.list_map hL1 hdesc
      have hbranch2 : Primrec (fun q : ℕ × ℕ =>
          (if q.2 = 0 then L_TF else L_FF).map fun a =>
            qbEvalRule nAlph nS₀ q.1 ((false, a, (1, q.2)), (true, a, (0, valTallyIdx)))) := by
        have hdesc : Primrec₂ (fun (q : ℕ × ℕ) (a : ℕ) =>
            qbEvalRule nAlph nS₀ q.1 ((false, a, (1, q.2)), (true, a, (0, valTallyIdx)))) :=
          Primrec₂.mk <| hev.comp (Primrec.fst.comp Primrec.fst)
            (Primrec.pair
              (Primrec.pair (Primrec.const false)
                (Primrec.pair Primrec.snd (Primrec.pair (Primrec.const 1) (Primrec.snd.comp Primrec.fst))))
              (Primrec.pair (Primrec.const true)
                (Primrec.pair Primrec.snd (Primrec.pair (Primrec.const 0) (Primrec.const valTallyIdx)))))
        exact Primrec.list_map hL2 hdesc
      have h2 := Primrec.ite (Primrec.nat_lt.comp Primrec.snd Primrec.fst) hbranch1 hbranch2
      exact Primrec.list_append.comp h1 h2
    have hflat : Primrec (fun e : ℕ => (List.range (e + 2)).flatMap (valIdxRules e)) :=
      primrec_list_flatMap (Primrec.list_range.comp (Primrec.nat_add.comp Primrec.id (Primrec.const 2)))
        hvalIdx
    exact Primrec.pair hdim
      (Primrec.list_append.comp (Primrec.list_append.comp (Primrec.const tapePolys) hfixed) hflat)
  have hdim_pos : ∀ e : ℕ, 1 ≤ (build e).1 := fun e => by
    dsimp only [build, nZ, nAlph]
    omega
  have hdesc_valid : ∀ e r,
      r.1.2.1 < nAlph → r.2.2.1 < nAlph →
      qbEvalMarker nAlph nS₀ e r.1.2.2 < nAlph + nZ e →
      qbEvalMarker nAlph nS₀ e r.2.2.2 < nAlph + nZ e →
      IsLetterOrQuadBinom (nAlph + nZ e) (qbEvalRule nAlph nS₀ e r) := by
    intro e ⟨⟨b₁, t₁, m₁⟩, ⟨b₂, t₂, m₂⟩⟩ ht1 ht2 hm1 hm2
    right
    dsimp only [qbEvalRule, qbEvalPat]
    by_cases hb1 : b₁ = true <;> by_cases hb2 : b₂ = true <;> simp [hb1, hb2] <;>
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
      first | exact Nat.lt_add_right _ ht1 | exact Nat.lt_add_right _ ht2 | exact hm1 | exact hm2
  have hmarker_lt : ∀ (e : ℕ) (m : ℕ × ℕ),
      (m.1 = 0 → m.2 < nS₀) →
      (m.1 = 1 → m.2 < e + 2) →
      (m.1 = 2 → m.2 < nS₀) →
      (m.1 = 3 → m.2 < e + 2) →
      (m.1 ≠ 0 → m.1 ≠ 1 → m.1 ≠ 2 → m.1 ≠ 3 → m.2 < 4) →
      qbEvalMarker nAlph nS₀ e m < nAlph + nZ e := by
    intro e ⟨k, v⟩ h0 h1 h2 h3 h4
    rcases k with _ | _ | _ | _ | k
    · have := h0 rfl; simp [qbEvalMarker, nZ]; omega
    · have := h1 rfl; simp [qbEvalMarker, nZ]; omega
    · have := h2 rfl; simp [qbEvalMarker, nZ]; omega
    · have := h3 rfl; simp [qbEvalMarker, nZ]; omega
    · have := h4 (by omega) (by omega) (by omega) (by omega); simp [qbEvalMarker, nZ]; omega
  have hvalid : ∀ e : ℕ, ∀ g ∈ (build e).2, IsLetterOrQuadBinom (build e).1 g := by
    intro e g hg
    dsimp only [build] at hg ⊢
    simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range] at hg
    rcases hg with (hg | ⟨r, hr, rfl⟩) | ⟨i, hi, hg⟩
    · obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hg
      left
      exact ⟨a.1, Nat.lt_add_right (nZ e) a.2, rfl⟩
    · simp only [fixedDescs, List.mem_append] at hr
      rcases hr with (hr | hr) | hr
      · simp only [fourDescs, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl <;>
          refine hdesc_valid e _ (by dsimp [nAlph]; omega) (by dsimp [nAlph]; omega)
            (hmarker_lt e _ (by simp) (by simp) (by simp) (by simp) (by simp))
            (hmarker_lt e _ (by simp) (by simp) (by simp) (by simp) (by simp))
      · obtain ⟨p, rfl⟩ := List.mem_ofFn.mp hr
        refine hdesc_valid e _
          (Nat.lt_add_right 2 (finProdFinEquiv.symm p).2.2)
          (Nat.lt_add_right 2 (finProdFinEquiv.symm p).2.2)
          (hmarker_lt e _ (by simp) (by simp) (fun _ => (finProdFinEquiv.symm p).1.2) (by simp) (by simp))
          (hmarker_lt e _ (fun _ => (finProdFinEquiv.symm p).1.2) (by simp) (by simp) (by simp) (by simp))
      · simp only [nonIdxInlDescs, List.mem_filterMap, List.mem_finRange, true_and] at hr
        rcases hr with ⟨p, hp⟩
        cases hstep : pow2Step M (none : Option { t : List Unit // t.length = 0 })
            ((pow2StateSplit 0).symm (Sum.inl (eS₀.symm (finProdFinEquiv.symm p).1)))
            (eAlph₁.symm (finProdFinEquiv.symm p).2) with
        | none => rw [hstep] at hp; cases hp
        | some val =>
          rcases val with ⟨q', a', dir⟩
          rw [hstep] at hp
          simp only [Option.some.injEq] at hp
          subst hp
          refine hdesc_valid e _
            (Nat.lt_add_right 2 (finProdFinEquiv.symm p).2.2)
            (Nat.lt_add_right 2 (eAlph₁ a').2)
            (hmarker_lt e _ (fun _ => (finProdFinEquiv.symm p).1.2) (by simp) (by simp) (by simp) (by simp)) ?_
          cases dir
          · cases pow2StateSplit 0 q' with
            | inl q'₀ => exact hmarker_lt e _ (fun _ => (eS₀ q'₀).2) (by simp) (by simp) (by simp) (by simp)
            | inr _ => exact hmarker_lt e _ (by simp) (by intro _; dsimp only; omega) (by simp) (by simp) (by simp)
          · cases pow2StateSplit 0 q' with
            | inl q'₀ => exact hmarker_lt e _ (by simp) (by simp) (fun _ => (eS₀ q'₀).2) (by simp) (by simp)
            | inr _ => exact hmarker_lt e _ (by simp) (by simp) (by simp) (by intro _; dsimp only; omega) (by simp)
          · cases pow2StateSplit 0 q' with
            | inl q'₀ => exact hmarker_lt e _ (fun _ => (eS₀ q'₀).2) (by simp) (by simp) (by simp) (by simp)
            | inr _ => exact hmarker_lt e _ (by simp) (by intro _; dsimp only; omega) (by simp) (by simp) (by simp)
    · dsimp only [valIdxRules] at hg
      rw [List.mem_append] at hg
      rcases hg with hg | hg
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hg
        obtain ⟨k, rfl⟩ := List.mem_ofFn.mp ha
        refine hdesc_valid e _ (Nat.lt_add_right 2 k.2) (Nat.lt_add_right 2 k.2)
          (hmarker_lt e _ (by simp) (by simp) (by simp) (fun _ => hi) (by simp))
          (hmarker_lt e _ (by simp) (fun _ => hi) (by simp) (by simp) (by simp))
      · have halphs_lt : ∀ L ∈ [L_TT, L_FT, L_TF, L_FF], ∀ a ∈ L, a < nAlph := by
          intro L hL a ha
          have hmem_fn : ∀ (hb hi' : Bool), a ∈ valIdxInlAlphs hb hi' → a < nAlph := by
            intro hb hi' ha'
            simp only [valIdxInlAlphs, List.mem_filterMap, List.mem_finRange, true_and] at ha'
            rcases ha' with ⟨k, hk⟩
            cases hc : eAlph₁.symm k with
            | L | R => rw [hc] at hk; cases hk
            | cell c =>
              rw [hc] at hk; dsimp only at hk
              by_cases hc_cond :
                  c.work = ClockLabel.initWork M c.label ∧ c.hasHead = hb ∧
                    c.clock = false ∧ c.active = true ∧ c.matched = false ∧
                      (if hi' = true then c.label = ClockLabel.indexDigit ()
                       else c.label = ClockLabel.sepHash)
              · rw [ite_eq_left hc_cond] at hk
                simp only [Option.some.injEq] at hk; subst hk; exact Nat.lt_add_right 2 k.2
              · rw [ite_eq_right hc_cond] at hk; cases hk
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
          rcases hL with rfl | rfl | rfl | rfl
          · exact hmem_fn true true ha
          · exact hmem_fn false true ha
          · exact hmem_fn true false ha
          · exact hmem_fn false false ha
        by_cases hlt : i < e
        · rw [ite_eq_left hlt] at hg
          obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hg
          have ha_lt : a < nAlph := by
            by_cases hi0 : i = 0
            · rw [ite_eq_left hi0] at ha; exact halphs_lt L_TT (by simp) a ha
            · rw [ite_eq_right hi0] at ha; exact halphs_lt L_FT (by simp) a ha
          refine hdesc_valid e _ ha_lt ha_lt
            (hmarker_lt e _ (by simp) (fun _ => hi) (by simp) (by simp) (by simp))
            (hmarker_lt e _ (by simp) (fun _ => by dsimp; omega) (by simp) (by simp) (by simp))
        · rw [ite_eq_right hlt] at hg
          obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hg
          have ha_lt : a < nAlph := by
            by_cases hi0 : i = 0
            · rw [ite_eq_left hi0] at ha; exact halphs_lt L_TF (by simp) a ha
            · rw [ite_eq_right hi0] at ha; exact halphs_lt L_FF (by simp) a ha
          refine hdesc_valid e _ ha_lt ha_lt
            (hmarker_lt e _ (by simp) (fun _ => hi) (by simp) (by simp) (by simp))
            (hmarker_lt e _ (fun _ => (eS₀ (Sum.inl 1)).2) (by simp) (by simp) (by simp) (by simp))
  refine ⟨build, hbuild_prim, hdim_pos, hvalid, fun K _ e => ?_⟩
  intro exactTarget idxWeight closeWeight V W
  let nRule : ℕ := Fintype.card (FTMRuleIdx V ⊕ Fin 4)
  let eRule : (FTMRuleIdx V ⊕ Fin 4) ≃ Fin nRule := Fintype.equivFin (FTMRuleIdx V ⊕ Fin 4)
  refine ⟨nAlph, nZ e, nRule, eAlph, eZ e, eRule, by simp [build], fun p => ?_⟩
  have hW_weight : ∀ ρ, W.weight ρ = 1 := by
    intro ρ
    rcases ρ with (⟨⟨q, a⟩, _⟩ | _) | k
    · change V.weight q a = 1
      dsimp only [V, pow2Verifier]
      cases q <;> cases a <;> simp [pow2Weight, idxWeight, closeWeight]
      split <;> rfl
    · rfl
    · rfl
  have hwrs_rule : ∀ (ρ : FTMRuleIdx V ⊕ Fin 4),
      (wrsPatWord eAlph (eZ e) (W.lhs ρ) (0 : Fin 1), (1 : K)) ::
        List.ofFn (fun i : Fin 1 => (wrsPatWord eAlph (eZ e) (W.rhs ρ) i, -W.weight ρ i (0 : Fin 1))) =
      [(wrsPatWord eAlph (eZ e) (W.lhs ρ) (0 : Fin 1), (1 : K)),
       (wrsPatWord eAlph (eZ e) (W.rhs ρ) (0 : Fin 1), -(1 : K))] := by
    intro ρ
    simp only [List.ofFn_succ, List.ofFn_zero, hW_weight ρ, Matrix.one_apply_eq]
  have hevalRule_cast : ∀ (r : QBRuleDesc),
      (qbEvalRule nAlph nS₀ e r).mapCoeff (Int.cast : ℤ → K) =
        [(qbEvalPat nAlph nS₀ e r.1, (1 : K)), (qbEvalPat nAlph nS₀ e r.2, -(1 : K))] := by
    intro r; simp [qbEvalRule, RawPoly.mapCoeff]
  have hpat_eq : ∀ (pat : OneMarkerPattern (Pow2Alph Unit M.Γ ⊕ Fin 2)
        ((Pow2State M.State e ⊕ Pow2State M.State e) ⊕ Fin 4)),
      wrsPatWord eAlph (eZ e) pat (0 : Fin 1) =
        qbEvalPat nAlph nS₀ e
          (pat.markerRight, (eAlph pat.tape).1,
            match pat.marker with
            | Sum.inl (Sum.inl q) => match pow2StateSplit e q with
              | Sum.inl q₀ => (0, (eS₀ q₀).1)
              | Sum.inr i => (1, i.1)
            | Sum.inl (Sum.inr q) => match pow2StateSplit e q with
              | Sum.inl q₀ => (2, (eS₀ q₀).1)
              | Sum.inr i => (3, i.1)
            | Sum.inr k => (4, k.1)) := by
    intro pat
    dsimp only [wrsPatWord, qbEvalPat, qbEvalMarker]
    have hm : nAlph + (eZ e pat.marker).1 * 1 + (0 : Fin 1).1 =
        qbEvalMarker nAlph nS₀ e
          (match pat.marker with
            | Sum.inl (Sum.inl q) => match pow2StateSplit e q with
              | Sum.inl q₀ => (0, (eS₀ q₀).1)
              | Sum.inr i => (1, i.1)
            | Sum.inl (Sum.inr q) => match pow2StateSplit e q with
              | Sum.inl q₀ => (2, (eS₀ q₀).1)
              | Sum.inr i => (3, i.1)
            | Sum.inr k => (4, k.1)) := by
      rcases pat.marker with (q | q) | k
      · cases hq : pow2StateSplit e q with
        | inl q₀ => simp [eZ, eS, hq, qbEvalMarker]
        | inr i => simp [eZ, eS, hq, qbEvalMarker]; omega
      · cases hq : pow2StateSplit e q with
        | inl q₀ => simp [eZ, eS, hq, qbEvalMarker]; omega
        | inr i => simp [eZ, eS, hq, qbEvalMarker]; omega
      · simp [eZ, qbEvalMarker]; omega
    dsimp only [qbEvalMarker] at hm
    rw [hm]
  have hmem_inlAlphs_iff : ∀ (hb hi' : Bool) (aIdx : ℕ),
      aIdx ∈ valIdxInlAlphs hb hi' ↔
        ∃ k : Fin nAlph₁, k.1 = aIdx ∧ ∃ c : Pow2Cell Unit M.Γ, eAlph₁.symm k = .cell c ∧
          c.work = c.label.initWork M ∧ c.hasHead = hb ∧ c.clock = false ∧
          c.active = true ∧ c.matched = false ∧
          (if hi' = true then c.label = .indexDigit () else c.label = .sepHash) := by
    intro hb hi' aIdx
    simp only [valIdxInlAlphs, List.mem_filterMap, List.mem_finRange, true_and]
    constructor
    · rintro ⟨k, hk⟩
      cases ha' : eAlph₁.symm k with
      | L | R => rw [ha'] at hk; cases hk
      | cell c =>
        rw [ha'] at hk; dsimp only at hk
        by_cases hcond :
            c.work = c.label.initWork M ∧ c.hasHead = hb ∧ c.clock = false ∧
              c.active = true ∧ c.matched = false ∧
              (if hi' = true then c.label = .indexDigit () else c.label = .sepHash)
        · rw [ite_eq_left hcond] at hk
          simp only [Option.some.injEq] at hk
          exact ⟨k, hk, c, ha', hcond.1, hcond.2.1, hcond.2.2.1, hcond.2.2.2.1,
            hcond.2.2.2.2.1, hcond.2.2.2.2.2⟩
        · rw [ite_eq_right hcond] at hk; cases hk
    · rintro ⟨k, rfl, c, hc, h1, h2, h3, h4, h5, h6⟩
      refine ⟨k, ?_⟩
      rw [hc]; dsimp only
      rw [ite_eq_left ⟨h1, h2, h3, h4, h5, h6⟩]
  have hmem_val : ∀ (hb hi' : Bool) (a : Pow2Alph Unit M.Γ),
      (eAlph₁ a).1 ∈ valIdxInlAlphs hb hi' ↔
        ∃ c : Pow2Cell Unit M.Γ, a = .cell c ∧
          c.work = c.label.initWork M ∧ c.hasHead = hb ∧ c.clock = false ∧
          c.active = true ∧ c.matched = false ∧
          (if hi' = true then c.label = .indexDigit () else c.label = .sepHash) := by
    intro hb hi' a
    rw [hmem_inlAlphs_iff]
    constructor
    · rintro ⟨k, hk, c, hc, h1, h2, h3, h4, h5, h6⟩
      have ha_eq : a = .cell c := by
        apply eAlph₁.injective
        have : eAlph₁ a = k := Fin.ext hk.symm
        rw [this, ← hc, Equiv.apply_symm_apply]
      exact ⟨c, ha_eq, h1, h2, h3, h4, h5, h6⟩
    · rintro ⟨c, rfl, h1, h2, h3, h4, h5, h6⟩
      exact ⟨eAlph₁ (.cell c), rfl, c, eAlph₁.symm_apply_apply _, h1, h2, h3, h4, h5, h6⟩
  have hvalIdxStep_iff : ∀ (i : Fin (e + 2)) (a : Pow2Alph Unit M.Γ),
      ((pow2Step M exactTarget (.valIdx i) a).isSome = true ↔
        (i.1 < e ∧ (eAlph₁ a).1 ∈ (if i.1 = 0 then L_TT else L_FT)) ∨
        (¬ i.1 < e ∧ (eAlph₁ a).1 ∈ (if i.1 = 0 then L_TF else L_FF))) := by
    intro i a
    by_cases hlt : i.1 < e
    · rw [or_iff_left (by omega)]
      simp only [hlt, true_and]
      cases a with
      | L | R =>
        simp only [pow2Step, Option.isSome_none, Bool.false_eq_true, false_iff]
        split_ifs <;> rw [hmem_val] <;> rintro ⟨c, hc, _⟩ <;> cases hc
      | cell c =>
        dsimp only [pow2Step]
        by_cases hc : c.work = c.label.initWork M ∧ c.hasHead = decide (i.1 = 0) ∧
            c.clock = false ∧ c.active = true ∧ c.matched = false
        · rw [ite_eq_left hc]
          dsimp only [exactTarget]
          rw [dite_eq_left hlt]
          cases hlab : c.label with
          | indexDigit d =>
            obtain rfl : d = () := rfl
            dsimp only
            rw [ite_eq_left (Subsingleton.elim (() : Unit) _)]
            simp only [Option.isSome_some, true_iff]
            by_cases hi0 : i.1 = 0 <;> simp only [hi0, ↓reduceIte]
            · exact (hmem_val true true (.cell c)).mpr
                ⟨c, rfl, hc.1, by simpa [hi0] using hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2, by simp [hlab]⟩
            · exact (hmem_val false true (.cell c)).mpr
                ⟨c, rfl, hc.1, by simpa [hi0] using hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2, by simp [hlab]⟩
          | sepHash | tally1 | bang | pad =>
            simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
            by_cases hi0 : i.1 = 0 <;> simp only [hi0, ↓reduceIte]
            · rw [hmem_val true true]; rintro ⟨c', hc', hcond⟩; cases hc'; simp [hlab] at hcond
            · rw [hmem_val false true]; rintro ⟨c', hc', hcond⟩; cases hc'; simp [hlab] at hcond
        · rw [ite_eq_right hc]
          simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
          by_cases hi0 : i.1 = 0 <;> simp only [hi0, ↓reduceIte]
          · rw [hmem_val true true]; rintro ⟨c', hc', hcond⟩; cases hc'
            exact hc ⟨hcond.1, by simp [hi0, hcond.2.1], hcond.2.2.1, hcond.2.2.2.1, hcond.2.2.2.2.1⟩
          · rw [hmem_val false true]; rintro ⟨c', hc', hcond⟩; cases hc'
            exact hc ⟨hcond.1, by simp [hi0, hcond.2.1], hcond.2.2.1, hcond.2.2.2.1, hcond.2.2.2.2.1⟩
    · rw [or_iff_right (by intro h; exact hlt h.1)]
      simp only [hlt, not_false_eq_true, true_and]
      cases a with
      | L | R =>
        simp only [pow2Step, Option.isSome_none, Bool.false_eq_true, false_iff]
        split_ifs <;> rw [hmem_val] <;> rintro ⟨c, hc, _⟩ <;> cases hc
      | cell c =>
        dsimp only [pow2Step]
        by_cases hc : c.work = c.label.initWork M ∧ c.hasHead = decide (i.1 = 0) ∧
            c.clock = false ∧ c.active = true ∧ c.matched = false
        · rw [ite_eq_left hc]
          dsimp only [exactTarget]
          rw [dite_eq_right hlt]
          cases hlab : c.label with
          | sepHash =>
            simp only [Option.isSome_some, true_iff]
            by_cases hi0 : i.1 = 0 <;> simp only [hi0, ↓reduceIte]
            · exact (hmem_val true false (.cell c)).mpr
                ⟨c, rfl, hc.1, by simpa [hi0] using hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2, by simp [hlab]⟩
            · exact (hmem_val false false (.cell c)).mpr
                ⟨c, rfl, hc.1, by simpa [hi0] using hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2, by simp [hlab]⟩
          | indexDigit _ | tally1 | bang | pad =>
            simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
            by_cases hi0 : i.1 = 0 <;> simp only [hi0, ↓reduceIte]
            · rw [hmem_val true false]; rintro ⟨c', hc', hcond⟩; cases hc'; simp [hlab] at hcond
            · rw [hmem_val false false]; rintro ⟨c', hc', hcond⟩; cases hc'; simp [hlab] at hcond
        · rw [ite_eq_right hc]
          simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
          by_cases hi0 : i.1 = 0 <;> simp only [hi0, ↓reduceIte]
          · rw [hmem_val true false]; rintro ⟨c', hc', hcond⟩; cases hc'
            exact hc ⟨hcond.1, by simp [hi0, hcond.2.1], hcond.2.2.1, hcond.2.2.2.1, hcond.2.2.2.2.1⟩
          · rw [hmem_val false false]; rintro ⟨c', hc', hcond⟩; cases hc'
            exact hc ⟨hcond.1, by simp [hi0, hcond.2.1], hcond.2.2.1, hcond.2.2.2.1, hcond.2.2.2.2.1⟩
  constructor
  · intro hp
    simp only [build, List.mem_map, List.mem_append, List.mem_flatMap, List.mem_range] at hp
    rcases hp with ⟨g, (hg | ⟨r, hr, rfl⟩) | ⟨i, hi, hg⟩, rfl⟩
    · obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hg
      rw [wrsRawPolys, List.mem_append]
      left
      refine List.mem_ofFn.mpr ⟨a, ?_⟩
      simp [RawPoly.mapCoeff]
    · rw [wrsRawPolys, List.mem_append]
      right
      simp only [fixedDescs, List.mem_append] at hr
      rcases hr with (hr | hr) | hr
      · simp only [fourDescs, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl
        · refine List.mem_ofFn.mpr ⟨finProdFinEquiv (eRule (Sum.inr 0), 0), ?_⟩
          simp only [Equiv.symm_apply_apply, finProdFinEquiv.symm_apply_apply]
          rw [hwrs_rule, hevalRule_cast, hpat_eq, hpat_eq]
          simp [W, WeightedRewriteSystem.disjointUnion, fourRuleSystem, eAlph, qbEvalPat]
        · refine List.mem_ofFn.mpr ⟨finProdFinEquiv (eRule (Sum.inr 1), 0), ?_⟩
          simp only [Equiv.symm_apply_apply, finProdFinEquiv.symm_apply_apply]
          rw [hwrs_rule, hevalRule_cast, hpat_eq, hpat_eq]
          simp [W, WeightedRewriteSystem.disjointUnion, fourRuleSystem, eAlph, qbEvalPat]
        · refine List.mem_ofFn.mpr ⟨finProdFinEquiv (eRule (Sum.inr 2), 0), ?_⟩
          simp only [Equiv.symm_apply_apply, finProdFinEquiv.symm_apply_apply]
          rw [hwrs_rule, hevalRule_cast, hpat_eq, hpat_eq]
          simp [W, WeightedRewriteSystem.disjointUnion, fourRuleSystem, eAlph, qbEvalPat]
        · refine List.mem_ofFn.mpr ⟨finProdFinEquiv (eRule (Sum.inr 3), 0), ?_⟩
          simp only [Equiv.symm_apply_apply, finProdFinEquiv.symm_apply_apply]
          rw [hwrs_rule, hevalRule_cast, hpat_eq, hpat_eq]
          simp [W, WeightedRewriteSystem.disjointUnion, fourRuleSystem, eAlph, qbEvalPat]
      · obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hr
        let q₀ := eS₀.symm (finProdFinEquiv.symm k).1
        let a := eAlph₁.symm (finProdFinEquiv.symm k).2
        let q := (pow2StateSplit e).symm (Sum.inl q₀)
        refine List.mem_ofFn.mpr ⟨finProdFinEquiv (eRule (Sum.inl (Sum.inr (q, a))), 0), ?_⟩
        simp only [Equiv.symm_apply_apply, finProdFinEquiv.symm_apply_apply]
        rw [hwrs_rule, hevalRule_cast, hpat_eq, hpat_eq]
        simp [W, WeightedRewriteSystem.disjointUnion, V, pow2Verifier, FiniteTapeMachine.toWRS,
          eAlph, q, q₀, a]
      · simp only [nonIdxInlDescs, List.mem_filterMap, List.mem_finRange, true_and] at hr
        rcases hr with ⟨k, hk⟩
        let q₀ := eS₀.symm (finProdFinEquiv.symm k).1
        let a := eAlph₁.symm (finProdFinEquiv.symm k).2
        cases hstep0 : pow2Step M (none : Option { t : List Unit // t.length = 0 })
            ((pow2StateSplit 0).symm (Sum.inl q₀)) a with
        | none => rw [hstep0] at hk; cases hk
        | some val =>
          rcases val with ⟨q'₀, a', dir⟩
          rw [hstep0] at hk
          simp only [Option.some.injEq] at hk
          subst hk
          have hstep_e := pow2Step_nonIdx_eq M exactTarget q₀ a
          rw [hstep0] at hstep_e
          have hsome : (pow2Step M exactTarget ((pow2StateSplit e).symm (Sum.inl q₀)) a).isSome = true := by
            cases hse : pow2Step M exactTarget ((pow2StateSplit e).symm (Sum.inl q₀)) a with
            | none => rw [hse] at hstep_e; cases hstep_e
            | some _ => rfl
          let q := (pow2StateSplit e).symm (Sum.inl q₀)
          refine List.mem_ofFn.mpr ⟨finProdFinEquiv (eRule (Sum.inl (Sum.inl ⟨(q, a), hsome⟩)), 0), ?_⟩
          simp only [Equiv.symm_apply_apply, finProdFinEquiv.symm_apply_apply]
          rw [hwrs_rule, hevalRule_cast, hpat_eq, hpat_eq]
          cases hse : pow2Step M exactTarget ((pow2StateSplit e).symm (Sum.inl q₀)) a with
          | none => simp [hse] at hsome
          | some val_e =>
            rcases val_e with ⟨q', a'_e, dir_e⟩
            rw [hse] at hstep_e
            simp only [Option.some.injEq, Prod.mk.injEq] at hstep_e
            rcases hstep_e with ⟨hq'_eq, rfl, rfl⟩
            have hstep_q : pow2Step M exactTarget q a = some (q', a'_e, dir_e) := hse
            simp only [W, WeightedRewriteSystem.disjointUnion, V, pow2Verifier, FiniteTapeMachine.toWRS]
            have hget : (pow2Step M exactTarget q a).get hsome = (q', a'_e, dir_e) := by simp [hstep_q]
            rw [hget]
            cases dir_e <;> cases hq'₀ : pow2StateSplit 0 q'₀ <;>
              simp [eAlph, q, q₀, a, hq'_eq, hq'₀]
    · rw [wrsRawPolys, List.mem_append]
      right
      dsimp only [valIdxRules] at hg
      rw [List.mem_append] at hg
      rcases hg with hg | hg
      · obtain ⟨aIdx, ha, rfl⟩ := List.mem_map.mp hg
        obtain ⟨k, rfl⟩ := List.mem_ofFn.mp ha
        let a := eAlph₁.symm k
        refine List.mem_ofFn.mpr ⟨finProdFinEquiv (eRule (Sum.inl (Sum.inr (.valIdx ⟨i, hi⟩, a))), 0), ?_⟩
        simp only [Equiv.symm_apply_apply, finProdFinEquiv.symm_apply_apply]
        rw [hwrs_rule, hevalRule_cast, hpat_eq, hpat_eq]
        simp [W, WeightedRewriteSystem.disjointUnion, V, pow2Verifier, FiniteTapeMachine.toWRS,
          eAlph, a, pow2StateSplit]
      · by_cases hlt : i < e
        · rw [ite_eq_left hlt] at hg
          obtain ⟨aIdx, ha, rfl⟩ := List.mem_map.mp hg
          have hcond_a : ∃ k : Fin nAlph₁, k.1 = aIdx ∧ ∃ c : Pow2Cell Unit M.Γ, eAlph₁.symm k = .cell c ∧
              c.work = c.label.initWork M ∧ c.hasHead = decide (i = 0) ∧ c.clock = false ∧
              c.active = true ∧ c.matched = false ∧ c.label = .indexDigit () := by
            by_cases hi0 : i = 0
            · rw [ite_eq_left hi0] at ha
              obtain ⟨k, hk, c, hc, h1, h2, h3, h4, h5, h6⟩ := (hmem_inlAlphs_iff true true aIdx).mp ha
              exact ⟨k, hk, c, hc, h1, by simpa [hi0] using h2, h3, h4, h5, by simpa using h6⟩
            · rw [ite_eq_right hi0] at ha
              obtain ⟨k, hk, c, hc, h1, h2, h3, h4, h5, h6⟩ := (hmem_inlAlphs_iff false true aIdx).mp ha
              exact ⟨k, hk, c, hc, h1, by simpa [hi0] using h2, h3, h4, h5, by simpa using h6⟩
          rcases hcond_a with ⟨k, rfl, c, hc, h1, h2, h3, h4, h5, h6⟩
          let a := eAlph₁.symm k
          have hsome : (pow2Step M exactTarget (.valIdx ⟨i, hi⟩) a).isSome = true :=
            (hvalIdxStep_iff ⟨i, hi⟩ a).mpr (Or.inl ⟨hlt, by simpa [a] using ha⟩)
          refine List.mem_ofFn.mpr ⟨finProdFinEquiv (eRule (Sum.inl (Sum.inl ⟨(.valIdx ⟨i, hi⟩, a), hsome⟩)), 0), ?_⟩
          simp only [Equiv.symm_apply_apply, finProdFinEquiv.symm_apply_apply]
          rw [hwrs_rule, hevalRule_cast, hpat_eq, hpat_eq]
          have hstep_eq : pow2Step M exactTarget (.valIdx ⟨i, hi⟩) a =
              some (.valIdx ⟨i + 1, by omega⟩, .cell c, .right) := by
            dsimp only [a]; rw [hc]; dsimp only [pow2Step]
            rw [ite_eq_left ⟨h1, h2, h3, h4, h5⟩]; dsimp only [exactTarget]; rw [dite_eq_left hlt, h6]
            dsimp only
            rw [ite_eq_left (Subsingleton.elim (() : Unit) _)]
          simp only [W, WeightedRewriteSystem.disjointUnion, V, pow2Verifier, FiniteTapeMachine.toWRS]
          have hget : (pow2Step M exactTarget (.valIdx ⟨i, hi⟩) a).get hsome =
              (.valIdx ⟨i + 1, by omega⟩, .cell c, .right) := by simp [hstep_eq]
          rw [hget]
          simp [eAlph, a, ← hc, pow2StateSplit]
        · rw [ite_eq_right hlt] at hg
          obtain ⟨aIdx, ha, rfl⟩ := List.mem_map.mp hg
          have hcond_a : ∃ k : Fin nAlph₁, k.1 = aIdx ∧ ∃ c : Pow2Cell Unit M.Γ, eAlph₁.symm k = .cell c ∧
              c.work = c.label.initWork M ∧ c.hasHead = decide (i = 0) ∧ c.clock = false ∧
              c.active = true ∧ c.matched = false ∧ c.label = .sepHash := by
            by_cases hi0 : i = 0
            · rw [ite_eq_left hi0] at ha
              obtain ⟨k, hk, c, hc, h1, h2, h3, h4, h5, h6⟩ := (hmem_inlAlphs_iff true false aIdx).mp ha
              exact ⟨k, hk, c, hc, h1, by simpa [hi0] using h2, h3, h4, h5, by simpa using h6⟩
            · rw [ite_eq_right hi0] at ha
              obtain ⟨k, hk, c, hc, h1, h2, h3, h4, h5, h6⟩ := (hmem_inlAlphs_iff false false aIdx).mp ha
              exact ⟨k, hk, c, hc, h1, by simpa [hi0] using h2, h3, h4, h5, by simpa using h6⟩
          rcases hcond_a with ⟨k, rfl, c, hc, h1, h2, h3, h4, h5, h6⟩
          let a := eAlph₁.symm k
          have hsome : (pow2Step M exactTarget (.valIdx ⟨i, hi⟩) a).isSome = true :=
            (hvalIdxStep_iff ⟨i, hi⟩ a).mpr (Or.inr ⟨hlt, by simpa [a] using ha⟩)
          refine List.mem_ofFn.mpr ⟨finProdFinEquiv (eRule (Sum.inl (Sum.inl ⟨(.valIdx ⟨i, hi⟩, a), hsome⟩)), 0), ?_⟩
          simp only [Equiv.symm_apply_apply, finProdFinEquiv.symm_apply_apply]
          rw [hwrs_rule, hevalRule_cast, hpat_eq, hpat_eq]
          have hstep_eq : pow2Step M exactTarget (.valIdx ⟨i, hi⟩) a =
              some (.valTally, .cell c, .right) := by
            dsimp only [a]; rw [hc]; dsimp only [pow2Step]
            rw [ite_eq_left ⟨h1, h2, h3, h4, h5⟩]; dsimp only [exactTarget]; rw [dite_eq_right hlt, h6]
          simp only [W, WeightedRewriteSystem.disjointUnion, V, pow2Verifier, FiniteTapeMachine.toWRS]
          have hget : (pow2Step M exactTarget (.valIdx ⟨i, hi⟩) a).get hsome =
              (.valTally, .cell c, .right) := by simp [hstep_eq]
          rw [hget]
          simp [eAlph, a, ← hc, pow2StateSplit, valTallyIdx]
  · intro hp
    rw [wrsRawPolys, List.mem_append] at hp
    rcases hp with hp | hp
    · obtain ⟨a', rfl⟩ := List.mem_ofFn.mp hp
      simp only [build, List.mem_map, List.mem_append]
      refine ⟨[([a'.1], 1)], Or.inl (Or.inl (List.mem_ofFn.mpr ⟨a', rfl⟩)), ?_⟩
      simp [RawPoly.mapCoeff]
    · obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hp
      rcases hpk : finProdFinEquiv.symm k with ⟨ρ', j⟩
      obtain rfl : j = 0 := Fin.eq_zero j
      dsimp only
      simp only [build, List.mem_map, List.mem_append, List.mem_flatMap, List.mem_range]
      rcases eRule.symm ρ' with (⟨⟨q, a⟩, hsome⟩ | ⟨q, a⟩) | k4
      · rw [hwrs_rule]
        cases hq : pow2StateSplit e q with
        | inl q₀ =>
          have hstep_e := pow2Step_nonIdx_eq M exactTarget q₀ a
          have hq_eq : q = (pow2StateSplit e).symm (Sum.inl q₀) :=
            ((pow2StateSplit e).symm_apply_eq.mpr hq.symm).symm
          rw [← hq_eq] at hstep_e
          dsimp only [V, pow2Verifier] at hsome
          cases hse : pow2Step M exactTarget q a with
          | none => rw [hse] at hsome; simp at hsome
          | some val_e =>
            rcases val_e with ⟨q', a'_e, dir_e⟩
            rw [hse] at hstep_e
            cases hs0 : pow2Step M (none : Option { t : List Unit // t.length = 0 })
                ((pow2StateSplit 0).symm (Sum.inl q₀)) a with
            | none => rw [hs0] at hstep_e; cases hstep_e
            | some val_0 =>
              rcases val_0 with ⟨q'₀, a'₀, dir₀⟩
              rw [hs0] at hstep_e
              simp only [Option.some.injEq, Prod.mk.injEq] at hstep_e
              rcases hstep_e with ⟨hq'_eq, rfl, rfl⟩
              let r : QBRuleDesc :=
                ((false, (eAlph₁ a).1, (0, (eS₀ q₀).1)),
                 (decide (dir_e = .right), (eAlph₁ a'_e).1,
                   match dir_e with
                   | .left => match pow2StateSplit 0 q'₀ with
                     | Sum.inl q'₁ => (2, (eS₀ q'₁).1)
                     | Sum.inr _ => (3, 0)
                   | _ => match pow2StateSplit 0 q'₀ with
                     | Sum.inl q'₁ => (0, (eS₀ q'₁).1)
                     | Sum.inr _ => (1, 0)))
              refine ⟨qbEvalRule nAlph nS₀ e r, Or.inl (Or.inr ⟨r, ?_, rfl⟩), ?_⟩
              · simp only [fixedDescs, List.mem_append]
                right
                simp only [nonIdxInlDescs, List.mem_filterMap, List.mem_finRange, true_and]
                refine ⟨finProdFinEquiv (eS₀ q₀, eAlph₁ a), ?_⟩
                simp only [finProdFinEquiv.symm_apply_apply, Equiv.symm_apply_apply, hs0]
                cases dir_e <;> cases hq'₀ : pow2StateSplit 0 q'₀ <;> simp [r, hq'₀]
              · rw [hevalRule_cast, hpat_eq, hpat_eq]
                simp only [W, WeightedRewriteSystem.disjointUnion, V, pow2Verifier, FiniteTapeMachine.toWRS]
                have hget : (pow2Step M exactTarget q a).get hsome = (q', a'_e, dir_e) := by simp [hse]
                rw [hget]
                cases dir_e <;> cases hq'₀ : pow2StateSplit 0 q'₀ <;>
                  simp [r, eAlph, hq, hq'_eq, hq'₀]
        | inr i =>
          have hq_eq : q = .valIdx i := ((pow2StateSplit e).symm_apply_eq.mpr hq.symm).symm
          subst hq_eq
          dsimp only [V, pow2Verifier] at hsome
          have hmem := (hvalIdxStep_iff i a).mp hsome
          rcases hmem with ⟨hlt, ha⟩ | ⟨hlt, ha⟩
          · let r : QBRuleDesc := ((false, (eAlph₁ a).1, (1, i.1)), (true, (eAlph₁ a).1, (1, i.1 + 1)))
            refine ⟨qbEvalRule nAlph nS₀ e r, Or.inr ⟨i.1, i.2, ?_⟩, ?_⟩
            · dsimp only [valIdxRules]
              rw [List.mem_append]; right; rw [ite_eq_left hlt]
              exact List.mem_map.mpr ⟨(eAlph₁ a).1, ha, rfl⟩
            · rw [hevalRule_cast, hpat_eq, hpat_eq]
              have hstep_val : ∃ (c : Pow2Cell Unit M.Γ), a = .cell c ∧
                  pow2Step M exactTarget (.valIdx i) a =
                    some (.valIdx ⟨i.1 + 1, by omega⟩, .cell c, .right) := by
                cases a with
                | L | R => simp [pow2Step] at hsome
                | cell c =>
                  dsimp only [pow2Step] at hsome
                  by_cases hc : c.work = c.label.initWork M ∧ c.hasHead = decide (i.1 = 0) ∧
                      c.clock = false ∧ c.active = true ∧ c.matched = false
                  · rw [ite_eq_left hc] at hsome
                    dsimp only [exactTarget] at hsome
                    rw [dite_eq_left hlt] at hsome
                    cases hlab : c.label with
                    | indexDigit d =>
                      obtain rfl : d = () := rfl
                      refine ⟨c, rfl, ?_⟩
                      dsimp only [pow2Step]; rw [ite_eq_left hc]; dsimp only [exactTarget]; rw [dite_eq_left hlt, hlab]
                      dsimp only; rw [ite_eq_left (Subsingleton.elim (() : Unit) _)]
                    | sepHash | tally1 | bang | pad => simp [hlab] at hsome
                  · rw [ite_eq_right hc] at hsome; simp at hsome
              rcases hstep_val with ⟨c, ha_c, hstep_eq⟩
              simp only [W, WeightedRewriteSystem.disjointUnion, V, pow2Verifier, FiniteTapeMachine.toWRS]
              have hget : (pow2Step M exactTarget (.valIdx i) a).get hsome =
                  (.valIdx ⟨i.1 + 1, by omega⟩, .cell c, .right) := by simp [hstep_eq]
              rw [hget]
              simp [r, eAlph, ha_c, pow2StateSplit]
          · let r : QBRuleDesc := ((false, (eAlph₁ a).1, (1, i.1)), (true, (eAlph₁ a).1, (0, valTallyIdx)))
            refine ⟨qbEvalRule nAlph nS₀ e r, Or.inr ⟨i.1, i.2, ?_⟩, ?_⟩
            · dsimp only [valIdxRules]
              rw [List.mem_append]; right; rw [ite_eq_right hlt]
              exact List.mem_map.mpr ⟨(eAlph₁ a).1, ha, rfl⟩
            · rw [hevalRule_cast, hpat_eq, hpat_eq]
              have hstep_val : ∃ (c : Pow2Cell Unit M.Γ), a = .cell c ∧
                  pow2Step M exactTarget (.valIdx i) a =
                    some (.valTally, .cell c, .right) := by
                cases a with
                | L | R => simp [pow2Step] at hsome
                | cell c =>
                  dsimp only [pow2Step] at hsome
                  by_cases hc : c.work = c.label.initWork M ∧ c.hasHead = decide (i.1 = 0) ∧
                      c.clock = false ∧ c.active = true ∧ c.matched = false
                  · rw [ite_eq_left hc] at hsome
                    dsimp only [exactTarget] at hsome
                    rw [dite_eq_right hlt] at hsome
                    cases hlab : c.label with
                    | sepHash =>
                      refine ⟨c, rfl, ?_⟩
                      dsimp only [pow2Step]; rw [ite_eq_left hc]; dsimp only [exactTarget]; rw [dite_eq_right hlt, hlab]
                    | indexDigit _ | tally1 | bang | pad => simp [hlab] at hsome
                  · rw [ite_eq_right hc] at hsome; simp at hsome
              rcases hstep_val with ⟨c, ha_c, hstep_eq⟩
              simp only [W, WeightedRewriteSystem.disjointUnion, V, pow2Verifier, FiniteTapeMachine.toWRS]
              have hget : (pow2Step M exactTarget (.valIdx i) a).get hsome =
                  (.valTally, .cell c, .right) := by simp [hstep_eq]
              rw [hget]
              simp [r, eAlph, ha_c, pow2StateSplit, valTallyIdx]
      · rw [hwrs_rule]
        cases hq : pow2StateSplit e q with
        | inl q₀ =>
          let r : QBRuleDesc := ((true, (eAlph₁ a).1, (2, (eS₀ q₀).1)), (false, (eAlph₁ a).1, (0, (eS₀ q₀).1)))
          refine ⟨qbEvalRule nAlph nS₀ e r, Or.inl (Or.inr ⟨r, ?_, rfl⟩), ?_⟩
          · simp only [fixedDescs, List.mem_append]
            left; right
            refine List.mem_ofFn.mpr ⟨finProdFinEquiv (eS₀ q₀, eAlph₁ a), ?_⟩
            simp [r]
          · rw [hevalRule_cast, hpat_eq, hpat_eq]
            simp [r, W, WeightedRewriteSystem.disjointUnion, V, pow2Verifier,
              FiniteTapeMachine.toWRS, eAlph, hq]
        | inr i =>
          let r : QBRuleDesc := ((true, (eAlph₁ a).1, (3, i.1)), (false, (eAlph₁ a).1, (1, i.1)))
          refine ⟨qbEvalRule nAlph nS₀ e r, Or.inr ⟨i.1, i.2, ?_⟩, ?_⟩
          · dsimp only [valIdxRules]
            rw [List.mem_append]; left
            exact List.mem_map.mpr ⟨(eAlph₁ a).1, List.mem_ofFn.mpr ⟨eAlph₁ a, rfl⟩, rfl⟩
          · rw [hevalRule_cast, hpat_eq, hpat_eq]
            simp [r, W, WeightedRewriteSystem.disjointUnion, V, pow2Verifier,
              FiniteTapeMachine.toWRS, eAlph, hq]
      · rw [hwrs_rule]
        fin_cases k4
        · refine ⟨qbEvalRule nAlph nS₀ e ((false, nAlph₁, (4, 0)), (true, nAlph₁, (4, 1))),
            Or.inl (Or.inr ⟨_, by simp [fixedDescs, fourDescs], rfl⟩), ?_⟩
          rw [hevalRule_cast, hpat_eq, hpat_eq]
          simp [W, WeightedRewriteSystem.disjointUnion, fourRuleSystem, eAlph, qbEvalPat]
        · refine ⟨qbEvalRule nAlph nS₀ e ((false, nAlph₁ + 1, (4, 1)), (false, nAlph₁ + 1, (4, 2))),
            Or.inl (Or.inr ⟨_, by simp [fixedDescs, fourDescs], rfl⟩), ?_⟩
          rw [hevalRule_cast, hpat_eq, hpat_eq]
          simp [W, WeightedRewriteSystem.disjointUnion, fourRuleSystem, eAlph, qbEvalPat]
        · refine ⟨qbEvalRule nAlph nS₀ e ((true, nAlph₁, (4, 2)), (false, nAlph₁, (4, 3))),
            Or.inl (Or.inr ⟨_, by simp [fixedDescs, fourDescs], rfl⟩), ?_⟩
          rw [hevalRule_cast, hpat_eq, hpat_eq]
          simp [W, WeightedRewriteSystem.disjointUnion, fourRuleSystem, eAlph, qbEvalPat]
        · refine ⟨qbEvalRule nAlph nS₀ e ((false, nAlph₁, (4, 3)), (false, nAlph₁, (4, 0))),
            Or.inl (Or.inr ⟨_, by simp [fixedDescs, fourDescs], rfl⟩), ?_⟩
          rw [hevalRule_cast, hpat_eq, hpat_eq]
          simp [W, WeightedRewriteSystem.disjointUnion, fourRuleSystem, eAlph, qbEvalPat]

private lemma clockedHornerProd_unit_one {K : Type*} [Field K] (w_e : List Unit) :
    clockedHornerProd (fun _ : Unit => (1 : Matrix (Fin 1) (Fin 1) K)) 1 w_e = 1 := by
  dsimp only [clockedHornerProd]
  have hfold : ∀ l : List Unit,
      l.foldl (fun acc (_ : Unit) => (1 : Matrix (Fin 1) (Fin 1) K) * acc) 1 = 1 := by
    intro l
    induction l with
    | nil => rfl
    | cons _ _ ih => rw [List.foldl_cons, one_mul, ih]
  rw [hfold, mul_one]

private lemma adjoinQuadBinom_equiv_W {K Alph Z RuleIdx : Type*} [Field K]
    {n₁ nAlph nZ nRule : ℕ} (hdim : n₁ = nAlph + nZ * 1)
    (gs₁ : RawPolyList ℕ ℤ)
    (W : WeightedRewriteSystem K Alph Z RuleIdx 1)
    (eAlph : Alph ≃ Fin nAlph) (eZ : Z ≃ Fin nZ) (eRule : RuleIdx ≃ Fin nRule)
    (hmem : ∀ p : RawPoly ℕ K,
      p ∈ gs₁.map (RawPoly.mapCoeff (Int.cast : ℤ → K)) ↔ p ∈ wrsRawPolys W eAlph eZ eRule) :
    Nonempty (↥(Algebra.adjoin K ((fun g : RawPoly ℕ ℤ =>
        evalRawPolyFin n₁ (g.mapCoeff (Int.cast : ℤ → K))) '' { g | g ∈ gs₁ })) ≃ₐ[K] ↥W.subalgebra) ∧
    hilbertSeries (Algebra.adjoin K ((fun g : RawPoly ℕ ℤ =>
        evalRawPolyFin n₁ (g.mapCoeff (Int.cast : ℤ → K))) '' { g | g ∈ gs₁ })) =
      hilbertSeries W.subalgebra := by
  subst hdim
  have hadj : Algebra.adjoin K ((fun g : RawPoly ℕ ℤ =>
        evalRawPolyFin (nAlph + nZ * 1) (g.mapCoeff (Int.cast : ℤ → K))) '' { g | g ∈ gs₁ }) =
      Subalgebra.map (freeAlgebraCongr (wrsVarEquiv one_pos eAlph eZ)).toAlgHom W.subalgebra := by
    rw [adjoinRawPolyListFin_wrsRawPolys one_pos W eAlph eZ eRule]
    congr 1
    ext x
    simp only [Set.mem_image, Set.mem_ofPred_eq, List.mem_map] at hmem ⊢
    constructor
    · rintro ⟨g, hg, rfl⟩
      exact ⟨g.mapCoeff Int.cast, (hmem _).mp ⟨g, hg, rfl⟩, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨g, hg, rfl⟩ := (hmem p).mpr hp
      exact ⟨g, hg, rfl⟩
  let eCongr := freeAlgebraCongr (K := K) (wrsVarEquiv one_pos eAlph eZ)
  refine ⟨⟨(Subalgebra.equivOfEq _ _ hadj).trans (eCongr.subalgebraMap W.subalgebra).symm⟩, ?_⟩
  rw [hadj, hilbertSeries_map_freeAlgebraCongr]

/-- **Regime 1** (Theorem 2, variable alphabet quadratic binomials):
Hilbert-series separation (rational vs. transcendental) and nonfree-promised $\Sigma^0_2$-completeness. -/
theorem sigma02_sep_varAlph_quadBinom_nonfree_promised
    (K : Type) [Field K] [DecidableEq K] [Primcodable K] [EffectiveField K] :
    ∃ red : Nat.Partrec.Code → QuadBinomInput, Computable red ∧
      (∀ c, ¬ IsFreeFinAlgSubalgebra (adjoinQuadBinom K (red c))) ∧
      (∀ c, FinCodeDomain c →
        IsFinitelyPresentedAlg K (adjoinQuadBinom K (red c)) ∧
        IsRationalSeries (hilbertSeries (adjoinQuadBinom K (red c)))) ∧
      (∀ c, ¬ FinCodeDomain c →
        ¬ IsFinitelyPresentedAlg K (adjoinQuadBinom K (red c)) ∧
        ¬ IsAlgebraicSeries (hilbertSeries (adjoinQuadBinom K (red c)))) := by
  obtain ⟨M, hM_acc, hM_cf⟩ := rePred_pair_to_clockedTM_cf _ rePred_univ_pair
  obtain ⟨build, hbuild_prim, _, hbuild_valid, hbuild_bridge⟩ := quadBinom_builder M
  let red : Nat.Partrec.Code → QuadBinomInput := fun c =>
    ⟨build (Encodable.encode c), hbuild_valid (Encodable.encode c)⟩
  have hred_comp : Computable red :=
    Computable.subtype_mk primrecPred_listAll_quadBinom
      (hbuild_prim.comp Primrec.encode).to_comp
  refine ⟨red, hred_comp, ?_, ?_, ?_⟩
  · intro c hfree
    let e := Encodable.encode c
    let exactTarget : Option { t : List Unit // t.length = e } :=
      some ⟨List.replicate e (), List.length_replicate⟩
    let idxWeight : Unit → Matrix (Fin 1) (Fin 1) K := fun _ => 1
    let closeWeight : Matrix (Fin 1) (Fin 1) K := 1
    let V := pow2Verifier M exactTarget idxWeight (fun _ => by simp [idxWeight]) closeWeight (by simp [closeWeight])
    let W := V.toWRS.disjointUnion (fourRuleSystem K 1)
    obtain ⟨nAlph, nZ, nRule, eAlph, eZ, eRule, hdim_eq, hmem_iff⟩ := hbuild_bridge K e
    obtain ⟨⟨eqv⟩, _⟩ := adjoinQuadBinom_equiv_W hdim_eq (build e).2 W eAlph eZ eRule hmem_iff
    have hS_fin : ((fun g : RawPoly ℕ ℤ =>
        evalRawPolyFin (red c).1.1 (g.mapCoeff (Int.cast : ℤ → K))) '' { g | g ∈ (red c).1.2 }).Finite :=
      Set.Finite.image _ (List.finite_toSet _)
    have hfree_W : IsFreeAlgSubalgebra.{_, _, 0} W.subalgebra :=
      IsFreeAlgSubalgebra.of_algEquiv eqv ((isFreeFinAlgSubalgebra_iff_isFreeAlg_adjoin_finite hS_fin).mp hfree)
    exact (pow2Verifier_disjointUnion_spec M hM_cf exactTarget one_pos idxWeight
      (fun _ => by simp [idxWeight]) closeWeight (by simp [closeWeight])).1 hfree_W
  · intro c hfin
    let e := Encodable.encode c
    let exactTarget : Option { t : List Unit // t.length = e } :=
      some ⟨List.replicate e (), List.length_replicate⟩
    let idxWeight : Unit → Matrix (Fin 1) (Fin 1) K := fun _ => 1
    let closeWeight : Matrix (Fin 1) (Fin 1) K := 1
    let V := pow2Verifier M exactTarget idxWeight (fun _ => by simp [idxWeight]) closeWeight (by simp [closeWeight])
    let W := V.toWRS.disjointUnion (fourRuleSystem K 1)
    obtain ⟨nAlph, nZ, nRule, eAlph, eZ, eRule, hdim_eq, hmem_iff⟩ := hbuild_bridge K e
    obtain ⟨⟨eqv⟩, hhilb⟩ := adjoinQuadBinom_equiv_W hdim_eq (build e).2 W eAlph eZ eRule hmem_iff
    have hS_acc_fin : { q : List Unit × ℕ |
        (∀ target hlen, exactTarget = some ⟨target, hlen⟩ → q.1 = target) ∧
        M.Accepts (clockInputWord q.1 q.2) ∧
        (1 - clockedHornerProd idxWeight closeWeight q.1).det = 0 }.Finite := by
      have hsub : { q : List Unit × ℕ |
          (∀ target hlen, exactTarget = some ⟨target, hlen⟩ → q.1 = target) ∧
          M.Accepts (clockInputWord q.1 q.2) ∧
          (1 - clockedHornerProd idxWeight closeWeight q.1).det = 0 } ⊆
          (fun n => (List.replicate e (), n)) '' { n : ℕ | (c.eval n).Dom } := by
        rintro ⟨w_e, n⟩ ⟨htarg, hacc, _⟩
        have hw : w_e = List.replicate e () := htarg (List.replicate e ()) List.length_replicate rfl
        subst hw
        rw [hM_acc, List.length_replicate, ofNat_encode] at hacc
        exact ⟨n, hacc, rfl⟩
      exact (hfin.image _).subset hsub
    have hspec := (pow2Verifier_disjointUnion_spec M hM_cf exactTarget one_pos idxWeight
      (fun _ => by simp [idxWeight]) closeWeight (by simp [closeWeight])).2.1 hS_acc_fin
    refine ⟨IsFinitelyPresentedAlg.of_algEquiv eqv.symm hspec.1, ?_⟩
    change hilbertSeries (Algebra.adjoin K ((fun g : RawPoly ℕ ℤ =>
        evalRawPolyFin (build e).1 (g.mapCoeff (Int.cast : ℤ → K))) '' { g | g ∈ (build e).2 })) = _ at hhilb
    dsimp only [adjoinQuadBinom, red]
    rw [hhilb]
    exact hspec.2.1
  · intro c hnfin
    let e := Encodable.encode c
    let exactTarget : Option { t : List Unit // t.length = e } :=
      some ⟨List.replicate e (), List.length_replicate⟩
    let idxWeight : Unit → Matrix (Fin 1) (Fin 1) K := fun _ => 1
    let closeWeight : Matrix (Fin 1) (Fin 1) K := 1
    let V := pow2Verifier M exactTarget idxWeight (fun _ => by simp [idxWeight]) closeWeight (by simp [closeWeight])
    let W := V.toWRS.disjointUnion (fourRuleSystem K 1)
    obtain ⟨nAlph, nZ, nRule, eAlph, eZ, eRule, hdim_eq, hmem_iff⟩ := hbuild_bridge K e
    obtain ⟨⟨eqv⟩, hhilb⟩ := adjoinQuadBinom_equiv_W hdim_eq (build e).2 W eAlph eZ eRule hmem_iff
    have hS_acc_inf : { q : List Unit × ℕ |
        (∀ target hlen, exactTarget = some ⟨target, hlen⟩ → q.1 = target) ∧
        M.Accepts (clockInputWord q.1 q.2) ∧
        (1 - clockedHornerProd idxWeight closeWeight q.1).det = 0 }.Infinite := by
      have hinj : Function.Injective (fun n : ℕ => (List.replicate e (), n)) :=
        fun _ _ h => (Prod.mk.inj h).2
      have hsub : (fun n => (List.replicate e (), n)) '' { n : ℕ | (c.eval n).Dom } ⊆
          { q : List Unit × ℕ |
            (∀ target hlen, exactTarget = some ⟨target, hlen⟩ → q.1 = target) ∧
            M.Accepts (clockInputWord q.1 q.2) ∧
            (1 - clockedHornerProd idxWeight closeWeight q.1).det = 0 } := by
        rintro _ ⟨n, hn, rfl⟩
        refine ⟨fun target hlen htarg => ?_, ?_, ?_⟩
        · have := Option.some.inj htarg
          exact congrArg Subtype.val this
        · rw [hM_acc, List.length_replicate, ofNat_encode]
          exact hn
        · rw [clockedHornerProd_unit_one, sub_self, Matrix.det_zero]
      exact (Set.Infinite.image hinj.injOn hnfin).mono hsub
    have hspec := (pow2Verifier_disjointUnion_spec M hM_cf exactTarget one_pos idxWeight
      (fun _ => by simp [idxWeight]) closeWeight (by simp [closeWeight])).2.2 hS_acc_inf
    refine ⟨fun hfp => hspec.1 (IsFinitelyPresentedAlg.of_algEquiv eqv hfp), ?_⟩
    change hilbertSeries (Algebra.adjoin K ((fun g : RawPoly ℕ ℤ =>
        evalRawPolyFin (build e).1 (g.mapCoeff (Int.cast : ℤ → K))) '' { g | g ∈ (build e).2 })) = _ at hhilb
    dsimp only [adjoinQuadBinom, red]
    rw [hhilb]
    exact hspec.2.1

theorem sigma02_hard_fp_varAlph_quadBinom_nonfree_promised
    (K : Type) [Field K] [DecidableEq K] [Primcodable K] [EffectiveField K] :
    ∃ red : Nat.Partrec.Code → QuadBinomInput, Computable red ∧
      (∀ c, ¬ IsFreeFinAlgSubalgebra (adjoinQuadBinom K (red c))) ∧
      (∀ c, FinCodeDomain c ↔ IsFinitelyPresentedAlg K (adjoinQuadBinom K (red c))) := by
  obtain ⟨red, hcomp, hnf, hfin, hnfin⟩ := sigma02_sep_varAlph_quadBinom_nonfree_promised K
  refine ⟨red, hcomp, hnf, fun c => ⟨fun h => (hfin c h).1, fun hfp => ?_⟩⟩
  by_contra hnf_dom
  exact (hnfin c hnf_dom).1 hfp

/-- **Regime 2** (Theorem 2, two-letter homogeneous unrestricted degree):
Hilbert-series separation (rational vs. transcendental) and nonfree-promised $\Sigma^0_2$-completeness. -/
theorem sigma02_sep_two_letter_homog_nonfree_promised
    (K : Type) [Field K] [DecidableEq K] [Primcodable K] [EffectiveField K] :
    ∃ red : Nat.Partrec.Code → HomogTwoLetterInput K, Computable red ∧
      (∀ c, ¬ FreeTwoLetterPred K (red c).1) ∧
      (∀ c, FinCodeDomain c →
        FPTwoLetterHomogPred K (red c) ∧
        IsRationalSeries (hilbertSeries (adjoinRawPolyList (red c).1))) ∧
      (∀ c, ¬ FinCodeDomain c →
        ¬ FPTwoLetterHomogPred K (red c) ∧
        ¬ IsAlgebraicSeries (hilbertSeries (adjoinRawPolyList (red c).1))) := by
  obtain ⟨M, hM_acc, hM_cf⟩ := rePred_pair_to_clockedTM_cf _ rePred_univ_pair
  obtain ⟨build, hbuild_prim, hbuild_pos, hbuild_valid, hbuild_bridge⟩ := quadBinom_builder M
  let encList : ℕ → RawPolyList (Fin 2) K := fun e =>
    (build e).2.map fun g => encodeRawPolyToBinary (build e).1 (g.mapCoeff (signedUnitToField (K := K)))
  have henc_hom : ∀ e, ∀ p ∈ encList e, IsSyntacticHomog p := by
    intro e p hp
    rcases List.mem_map.mp hp with ⟨g, hg, rfl⟩
    refine encodeRawPolyToBinary_isSyntacticHomog (build e).1 ?_
    rcases hbuild_valid e g hg with ⟨v, _, rfl⟩ | ⟨x₁, y₁, x₂, y₂, _, _, _, _, rfl⟩
    · exact ⟨1, by simp [RawPoly.mapCoeff]⟩
    · exact ⟨2, by simp [RawPoly.mapCoeff]⟩
  let red : Nat.Partrec.Code → HomogTwoLetterInput K := fun c =>
    ⟨encList (Encodable.encode c), henc_hom (Encodable.encode c)⟩
  have hred_comp : Computable red := by
    refine Computable.subtype_mk primrecPred_listAll_homog ?_
    have hterm : Computable₂ (fun (_ : RawPoly ℕ ℤ) (t : List ℕ × ℤ) =>
        (t.1, signedUnitToField (K := K) t.2)) :=
      Computable₂.mk <| Computable.pair (Primrec.fst.to_comp.comp Computable.snd)
        ((computable_signedUnitToField K).comp (Computable.snd.comp Computable.snd))
    have hmapCoeff : Computable (fun g : RawPoly ℕ ℤ => g.mapCoeff (signedUnitToField (K := K))) :=
      (computable_list_map' Computable.id hterm).of_eq fun g => rfl
    have henc₂ : Computable₂ (fun (n : ℕ) (g : RawPoly ℕ ℤ) =>
        encodeRawPolyToBinary n (g.mapCoeff (signedUnitToField (K := K)))) :=
      Computable₂.mk <| computable_encodeRawPolyToBinary.comp Computable.fst (hmapCoeff.comp Computable.snd)
    have hpair_comp : Computable (fun p : ℕ × RawPolyList ℕ ℤ =>
        p.2.map fun g => encodeRawPolyToBinary p.1 (g.mapCoeff (signedUnitToField (K := K)))) :=
      computable_list_map' Computable.snd
        (Computable₂.mk <| henc₂.comp (Computable.fst.comp Computable.fst) Computable.snd)
    exact hpair_comp.comp (hbuild_prim.comp Primrec.encode).to_comp
  have hred_eq : ∀ c : Nat.Partrec.Code,
      let e := Encodable.encode c
      let exactTarget : Option { t : List Unit // t.length = e } :=
        some ⟨List.replicate e (), List.length_replicate⟩
      let idxWeight : Unit → Matrix (Fin 1) (Fin 1) K := fun _ => 1
      let closeWeight : Matrix (Fin 1) (Fin 1) K := 1
      let V := pow2Verifier M exactTarget idxWeight (fun _ => by simp [idxWeight]) closeWeight (by simp [closeWeight])
      let W := V.toWRS.disjointUnion (fourRuleSystem K 1)
      ∃ (nAlph nZ nRule : ℕ)
        (eAlph : (Pow2Alph Unit M.Γ ⊕ Fin 2) ≃ Fin nAlph)
        (eZ : ((Pow2State M.State e ⊕ Pow2State M.State e) ⊕ Fin 4) ≃ Fin nZ)
        (eRule : (FTMRuleIdx V ⊕ Fin 4) ≃ Fin nRule),
        1 ≤ nAlph + nZ * 1 ∧
        adjoinRawPolyList (red c).1 =
          adjoinRawPolyList ((wrsRawPolys W eAlph eZ eRule).map (encodeRawPolyToBinary (nAlph + nZ * 1))) := by
    intro c
    let e := Encodable.encode c
    obtain ⟨nAlph, nZ, nRule, eAlph, eZ, eRule, hdim_eq, hmem_iff⟩ := hbuild_bridge K e
    refine ⟨nAlph, nZ, nRule, eAlph, eZ, eRule, ?_, ?_⟩
    · rw [← hdim_eq]; exact hbuild_pos e
    · dsimp only [adjoinRawPolyList, red, encList]
      congr 1
      ext z
      simp only [Set.mem_image, Set.mem_ofPred_eq, List.mem_map] at hmem_iff ⊢
      have hmap_eq : ∀ g ∈ (build e).2,
          g.mapCoeff (signedUnitToField (K := K)) = g.mapCoeff (Int.cast : ℤ → K) := by
        intro g hg
        rcases hbuild_valid e g hg with ⟨v, _, rfl⟩ | ⟨x₁, y₁, x₂, y₂, _, _, _, _, rfl⟩ <;>
          simp [RawPoly.mapCoeff, signedUnitToField]
      constructor
      · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩
        rw [hmap_eq g hg, hdim_eq]
        exact ⟨encodeRawPolyToBinary (nAlph + nZ * 1) (g.mapCoeff Int.cast),
          ⟨g.mapCoeff Int.cast, (hmem_iff _).mp ⟨g, hg, rfl⟩, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
        obtain ⟨g, hg, rfl⟩ := (hmem_iff p).mpr hp
        rw [← hdim_eq, ← hmap_eq g hg]
        exact ⟨encodeRawPolyToBinary (build e).1 (g.mapCoeff signedUnitToField),
          ⟨g, hg, rfl⟩, rfl⟩
  refine ⟨red, hred_comp, ?_, ?_, ?_⟩
  · intro c hfree
    let e := Encodable.encode c
    let exactTarget : Option { t : List Unit // t.length = e } :=
      some ⟨List.replicate e (), List.length_replicate⟩
    let idxWeight : Unit → Matrix (Fin 1) (Fin 1) K := fun _ => 1
    let closeWeight : Matrix (Fin 1) (Fin 1) K := 1
    let V := pow2Verifier M exactTarget idxWeight (fun _ => by simp [idxWeight]) closeWeight (by simp [closeWeight])
    let W := V.toWRS.disjointUnion (fourRuleSystem K 1)
    obtain ⟨nAlph, nZ, nRule, eAlph, eZ, eRule, hn_pos, hadj_eq⟩ := hred_eq c
    obtain ⟨_, ⟨heqv⟩, _⟩ := wrsRawPolys_binary_algEquiv_and_hilbert one_pos hn_pos W eAlph eZ eRule
    have hfree_Y : IsFreeAlgSubalgebra.{_, _, 0}
        (adjoinRawPolyList ((wrsRawPolys W eAlph eZ eRule).map (encodeRawPolyToBinary (nAlph + nZ * 1)))) := by
      dsimp only [FreeTwoLetterPred] at hfree
      rwa [hadj_eq] at hfree
    exact (pow2Verifier_disjointUnion_spec M hM_cf exactTarget one_pos idxWeight
      (fun _ => by simp [idxWeight]) closeWeight (by simp [closeWeight])).1
      (IsFreeAlgSubalgebra.of_algEquiv heqv hfree_Y)
  · intro c hfin
    let e := Encodable.encode c
    let exactTarget : Option { t : List Unit // t.length = e } :=
      some ⟨List.replicate e (), List.length_replicate⟩
    let idxWeight : Unit → Matrix (Fin 1) (Fin 1) K := fun _ => 1
    let closeWeight : Matrix (Fin 1) (Fin 1) K := 1
    let V := pow2Verifier M exactTarget idxWeight (fun _ => by simp [idxWeight]) closeWeight (by simp [closeWeight])
    let W := V.toWRS.disjointUnion (fourRuleSystem K 1)
    obtain ⟨nAlph, nZ, nRule, eAlph, eZ, eRule, hn_pos, hadj_eq⟩ := hred_eq c
    obtain ⟨_, ⟨heqv⟩, hhilb⟩ := wrsRawPolys_binary_algEquiv_and_hilbert one_pos hn_pos W eAlph eZ eRule
    have hS_acc_fin : { q : List Unit × ℕ |
        (∀ target hlen, exactTarget = some ⟨target, hlen⟩ → q.1 = target) ∧
        M.Accepts (clockInputWord q.1 q.2) ∧
        (1 - clockedHornerProd idxWeight closeWeight q.1).det = 0 }.Finite := by
      have hsub : { q : List Unit × ℕ |
          (∀ target hlen, exactTarget = some ⟨target, hlen⟩ → q.1 = target) ∧
          M.Accepts (clockInputWord q.1 q.2) ∧
          (1 - clockedHornerProd idxWeight closeWeight q.1).det = 0 } ⊆
          (fun n => (List.replicate e (), n)) '' { n : ℕ | (c.eval n).Dom } := by
        rintro ⟨w_e, n⟩ ⟨htarg, hacc, _⟩
        have hw : w_e = List.replicate e () := htarg (List.replicate e ()) List.length_replicate rfl
        subst hw
        rw [hM_acc, List.length_replicate, ofNat_encode] at hacc
        exact ⟨n, hacc, rfl⟩
      exact (hfin.image _).subset hsub
    have hspec := (pow2Verifier_disjointUnion_spec M hM_cf exactTarget one_pos idxWeight
      (fun _ => by simp [idxWeight]) closeWeight (by simp [closeWeight])).2.1 hS_acc_fin
    refine ⟨?_, ?_⟩
    · dsimp only [FPTwoLetterHomogPred]
      rw [hadj_eq]
      exact IsFinitelyPresentedAlg.of_algEquiv heqv.symm hspec.1
    · rw [hadj_eq, hhilb]
      exact hspec.2.2 (nAlph + nZ * 1) hn_pos
  · intro c hnfin
    let e := Encodable.encode c
    let exactTarget : Option { t : List Unit // t.length = e } :=
      some ⟨List.replicate e (), List.length_replicate⟩
    let idxWeight : Unit → Matrix (Fin 1) (Fin 1) K := fun _ => 1
    let closeWeight : Matrix (Fin 1) (Fin 1) K := 1
    let V := pow2Verifier M exactTarget idxWeight (fun _ => by simp [idxWeight]) closeWeight (by simp [closeWeight])
    let W := V.toWRS.disjointUnion (fourRuleSystem K 1)
    obtain ⟨nAlph, nZ, nRule, eAlph, eZ, eRule, hn_pos, hadj_eq⟩ := hred_eq c
    obtain ⟨_, ⟨heqv⟩, hhilb⟩ := wrsRawPolys_binary_algEquiv_and_hilbert one_pos hn_pos W eAlph eZ eRule
    have hS_acc_inf : { q : List Unit × ℕ |
        (∀ target hlen, exactTarget = some ⟨target, hlen⟩ → q.1 = target) ∧
        M.Accepts (clockInputWord q.1 q.2) ∧
        (1 - clockedHornerProd idxWeight closeWeight q.1).det = 0 }.Infinite := by
      have hinj : Function.Injective (fun n : ℕ => (List.replicate e (), n)) :=
        fun _ _ h => (Prod.mk.inj h).2
      have hsub : (fun n => (List.replicate e (), n)) '' { n : ℕ | (c.eval n).Dom } ⊆
          { q : List Unit × ℕ |
            (∀ target hlen, exactTarget = some ⟨target, hlen⟩ → q.1 = target) ∧
            M.Accepts (clockInputWord q.1 q.2) ∧
            (1 - clockedHornerProd idxWeight closeWeight q.1).det = 0 } := by
        rintro _ ⟨n, hn, rfl⟩
        refine ⟨fun target hlen htarg => ?_, ?_, ?_⟩
        · have := Option.some.inj htarg
          exact congrArg Subtype.val this
        · rw [hM_acc, List.length_replicate, ofNat_encode]
          exact hn
        · rw [clockedHornerProd_unit_one, sub_self, Matrix.det_zero]
      exact (Set.Infinite.image hinj.injOn hnfin).mono hsub
    have hspec := (pow2Verifier_disjointUnion_spec M hM_cf exactTarget one_pos idxWeight
      (fun _ => by simp [idxWeight]) closeWeight (by simp [closeWeight])).2.2 hS_acc_inf
    refine ⟨?_, ?_⟩
    · dsimp only [FPTwoLetterHomogPred]
      rw [hadj_eq]
      exact fun hfp => hspec.1 (IsFinitelyPresentedAlg.of_algEquiv heqv hfp)
    · rw [hadj_eq, hhilb]
      exact hspec.2.2 (nAlph + nZ * 1) hn_pos

theorem sigma02_hard_fp_two_letter_homog_nonfree_promised
    (K : Type) [Field K] [DecidableEq K] [Primcodable K] [EffectiveField K] :
    ∃ red : Nat.Partrec.Code → HomogTwoLetterInput K, Computable red ∧
      (∀ c, ¬ FreeTwoLetterPred K (red c).1) ∧
      (∀ c, FinCodeDomain c ↔ FPTwoLetterHomogPred K (red c)) := by
  obtain ⟨red, hcomp, hnf, hfin, hnfin⟩ := sigma02_sep_two_letter_homog_nonfree_promised K
  refine ⟨red, hcomp, hnf, fun c => ⟨fun h => (hfin c h).1, fun hfp => ?_⟩⟩
  by_contra hnf_dom
  exact (hnfin c hnf_dom).1 hfp

end Regime1And2

/-! ### 6. Shared `exactTarget = none` `pow2Verifier` Builders and Regime 3 -/

section Pow2NoneHelpers

abbrev Pow2NoneAlph (Digit Γ : Type) : Type := (Pow2Alph Digit Γ) ⊕ Fin 2
abbrev Pow2NoneZ (Q : Type) : Type := (Pow2State Q 0 ⊕ Pow2State Q 0) ⊕ Fin 4

noncomputable def pow2NoneV₀ (Digit : Type) [Fintype Digit] [DecidableEq Digit]
    (M : OneSidedTM (Option Digit)) (r : ℕ) :
    FiniteTapeMachine (Pow2Alph Digit M.Γ) (Pow2State M.State 0) ℚ r :=
  pow2Verifier M (none : Option { t : List Digit // t.length = 0 })
    (fun _ => (1 : Matrix (Fin r) (Fin r) ℚ)) (fun _ => by simp)
    (1 : Matrix (Fin r) (Fin r) ℚ) (by simp)

noncomputable def pow2NoneW₀ (Digit : Type) [Fintype Digit] [DecidableEq Digit]
    (M : OneSidedTM (Option Digit)) (r : ℕ) :
    WeightedRewriteSystem ℚ (Pow2NoneAlph Digit M.Γ) (Pow2NoneZ M.State)
      (FTMRuleIdx (pow2NoneV₀ Digit M r) ⊕ Fin 4) r :=
  (pow2NoneV₀ Digit M r).toWRS.disjointUnion (fourRuleSystem ℚ r)

noncomputable def pow2NoneNVar (Digit : Type) [Fintype Digit] [DecidableEq Digit]
    (M : OneSidedTM (Option Digit)) (r : ℕ) : ℕ :=
  Fintype.card (Pow2NoneAlph Digit M.Γ) + Fintype.card (Pow2NoneZ M.State) * r

lemma pow2NoneNVar_pos (Digit : Type) [Fintype Digit] [DecidableEq Digit]
    (M : OneSidedTM (Option Digit)) (r : ℕ) :
    1 ≤ pow2NoneNVar Digit M r := by
  have h1 : 1 ≤ Fintype.card (Pow2NoneAlph Digit M.Γ) := by
    rw [Fintype.card_sum, Fintype.card_fin]
    omega
  exact le_trans h1 (Nat.le_add_right _ _)

noncomputable def pow2NoneRuleWords {Digit : Type} [Fintype Digit] [DecidableEq Digit]
    (M : OneSidedTM (Option Digit)) (r : ℕ)
    (k : Fin (Fintype.card (FTMRuleIdx (pow2NoneV₀ Digit M r) ⊕ Fin 4) * r)) :
    List (List ℕ) :=
  let eAlph := Fintype.equivFin (Pow2NoneAlph Digit M.Γ)
  let eZ := Fintype.equivFin (Pow2NoneZ M.State)
  let eRule := Fintype.equivFin (FTMRuleIdx (pow2NoneV₀ Digit M r) ⊕ Fin 4)
  let W₀ := pow2NoneW₀ Digit M r
  let pj := finProdFinEquiv.symm k
  let ρ := eRule.symm pj.1
  wrsPatWord eAlph eZ (W₀.lhs ρ) pj.2 ::
    List.ofFn (fun i : Fin r => wrsPatWord eAlph eZ (W₀.rhs ρ) i)

noncomputable def pow2NoneTapePolys (Digit : Type) [Fintype Digit] [DecidableEq Digit]
    (M : OneSidedTM (Option Digit)) (r : ℕ) {C : Type*} (oneC : C) :
    RawPolyList (Fin 2) C :=
  let nAlph := Fintype.card (Pow2NoneAlph Digit M.Γ)
  let nVar := pow2NoneNVar Digit M r
  List.ofFn fun a' : Fin nAlph => encodeRawPolyToBinary nVar [([a'.1], oneC)]

noncomputable def pow2NoneAllPolys (Digit : Type) [Fintype Digit] [DecidableEq Digit]
    (M : OneSidedTM (Option Digit)) (r : ℕ) {C : Type*} (oneC : C)
    (negW : Fin (Fintype.card (FTMRuleIdx (pow2NoneV₀ Digit M r) ⊕ Fin 4) * r) → Fin r → C) :
    RawPolyList (Fin 2) C :=
  let nVar := pow2NoneNVar Digit M r
  pow2NoneTapePolys Digit M r oneC ++
    List.ofFn fun k =>
      encodeRawPolyToBinary nVar ((pow2NoneRuleWords M r k).zip (oneC :: List.ofFn (negW k)))

lemma pow2NoneAllPolys_homogDegLe (Digit : Type) [Fintype Digit] [DecidableEq Digit]
    (M : OneSidedTM (Option Digit)) {r : ℕ} (hr : 0 < r) {C : Type*} (oneC : C)
    (negW : Fin (Fintype.card (FTMRuleIdx (pow2NoneV₀ Digit M r) ⊕ Fin 4) * r) → Fin r → C) :
    ∀ p ∈ pow2NoneAllPolys Digit M r oneC negW,
      IsSyntacticHomog p ∧ ∀ t ∈ p, t.1.length ≤ 2 * pow2NoneNVar Digit M r := by
  intro p hp
  dsimp only [pow2NoneAllPolys, pow2NoneTapePolys] at hp
  rw [List.mem_append] at hp
  rcases hp with hp | hp
  · obtain ⟨a', rfl⟩ := List.mem_ofFn.mp hp
    have h1 := encodeRawPolyToBinary_homogDegLe (K := C)
      (n := pow2NoneNVar Digit M r) (d₀ := 1) (p := [([a'.1], oneC)])
      (fun t ht x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; subst ht
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; subst hx
        exact Nat.lt_add_right _ a'.2)
      (fun t ht => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; subst ht; rfl)
    refine ⟨h1.1, fun t ht => le_trans (h1.2 t ht) ?_⟩
    omega
  · obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hp
    let eAlph := Fintype.equivFin (Pow2NoneAlph Digit M.Γ)
    let eZ := Fintype.equivFin (Pow2NoneZ M.State)
    let eRule := Fintype.equivFin (FTMRuleIdx (pow2NoneV₀ Digit M r) ⊕ Fin 4)
    let W₀ := pow2NoneW₀ Digit M r
    let pj := finProdFinEquiv.symm k
    let ρ := eRule.symm pj.1
    have h1 := encodeRawPolyToBinary_homogDegLe (K := C)
      (n := pow2NoneNVar Digit M r) (d₀ := 2)
      (p := (pow2NoneRuleWords M r k).zip (oneC :: List.ofFn (negW k)))
      (fun t ht x hx => by
        have hw : t.1 ∈ pow2NoneRuleWords M r k := (List.of_mem_zip ht).1
        dsimp only [pow2NoneRuleWords] at hw
        rw [List.mem_cons, List.mem_ofFn] at hw
        rcases hw with hw | ⟨i, hw⟩
        · rw [hw] at hx
          exact wrsPatWord_lt hr eAlph eZ (W₀.lhs ρ) pj.2 x hx
        · rw [← hw] at hx
          exact wrsPatWord_lt hr eAlph eZ (W₀.rhs ρ) i x hx)
      (fun t ht => by
        have hw : t.1 ∈ pow2NoneRuleWords M r k := (List.of_mem_zip ht).1
        dsimp only [pow2NoneRuleWords] at hw
        rw [List.mem_cons, List.mem_ofFn] at hw
        rcases hw with hw | ⟨i, hw⟩
        · rw [hw]
          exact wrsPatWord_length eAlph eZ (W₀.lhs ρ) pj.2
        · rw [← hw]
          exact wrsPatWord_length eAlph eZ (W₀.rhs ρ) i)
    exact h1

lemma list_zip_ofFn_eq {α β : Type*} {n : ℕ} (f : Fin n → α) (g : Fin n → β) :
    (List.ofFn f).zip (List.ofFn g) = List.ofFn (fun i : Fin n => (f i, g i)) := by
  refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
  simp only [List.getElem_zip, List.getElem_ofFn]

lemma rawPoly_mapCoeff_zip {α C₁ C₂ : Type*} (f : C₁ → C₂)
    (ws : List (List α)) (cs : List C₁) :
    RawPoly.mapCoeff f (ws.zip cs) = ws.zip (cs.map f) := by
  induction ws generalizing cs with
  | nil => rfl
  | cons w ws ih =>
    cases cs with
    | nil => rfl
    | cons c cs =>
      simp only [RawPoly.mapCoeff, List.zip_cons_cons, List.map_cons]
      exact congrArg ((w, f c) :: ·) (ih cs)

lemma pow2NoneAllPolys_mapCoeff (Digit : Type) [Fintype Digit] [DecidableEq Digit]
    (M : OneSidedTM (Option Digit)) (r : ℕ) {C₁ C₂ : Type*} (f : C₁ → C₂)
    (oneC : C₁)
    (negW : Fin (Fintype.card (FTMRuleIdx (pow2NoneV₀ Digit M r) ⊕ Fin 4) * r) → Fin r → C₁) :
    (pow2NoneAllPolys Digit M r oneC negW).map (RawPoly.mapCoeff f) =
      pow2NoneAllPolys Digit M r (f oneC) (fun k i => f (negW k i)) := by
  dsimp only [pow2NoneAllPolys, pow2NoneTapePolys]
  rw [List.map_append, List.map_ofFn, List.map_ofFn]
  congr 1
  · refine congrArg List.ofFn (funext fun a' => ?_)
    dsimp only [Function.comp_def]
    rw [rawPoly_mapCoeff_encodeRawPolyToBinary]
    rfl
  · refine congrArg List.ofFn (funext fun k => ?_)
    dsimp only [Function.comp_def]
    rw [rawPoly_mapCoeff_encodeRawPolyToBinary, rawPoly_mapCoeff_zip, List.map_cons, List.map_ofFn]
    rfl

lemma computable_pow2NoneAllPolys (Digit : Type) [Fintype Digit] [DecidableEq Digit]
    (M : OneSidedTM (Option Digit)) (r : ℕ) {α C : Type*}
    [Primcodable α] [Primcodable C] (oneC : C)
    (negW : α → Fin (Fintype.card (FTMRuleIdx (pow2NoneV₀ Digit M r) ⊕ Fin 4) * r) → Fin r → C)
    (hneg : ∀ k i, Computable (fun a => negW a k i)) :
    Computable (fun a => pow2NoneAllPolys Digit M r oneC (negW a)) := by
  have hrules : Computable (fun a =>
      List.ofFn fun k : Fin (Fintype.card (FTMRuleIdx (pow2NoneV₀ Digit M r) ⊕ Fin 4) * r) =>
        encodeRawPolyToBinary (pow2NoneNVar Digit M r)
          ((pow2NoneRuleWords M r k).zip (oneC :: List.ofFn (negW a k)))) := by
    refine computable_ofFn _ fun k => ?_
    have hcs : Computable (fun a => oneC :: List.ofFn (negW a k)) :=
      Computable.list_cons.comp (Computable.const oneC)
        (computable_list_ofFn r (fun a i => negW a k i) (hneg k))
    exact (primrec_encodeRawPolyToBinary_fixedWords (pow2NoneNVar Digit M r)
      (pow2NoneRuleWords M r k)).to_comp.comp hcs
  exact computable_list_append.comp (Computable.const (pow2NoneTapePolys Digit M r oneC)) hrules

lemma pow2NoneAllPolys_bridge {Digit : Type} [Fintype Digit] [DecidableEq Digit]
    (M : OneSidedTM (Option Digit)) {K : Type*} [Field K] {r : ℕ}
    (idxW : Digit → Matrix (Fin r) (Fin r) K) (h_idx_inv : ∀ d, IsUnit (idxW d).det)
    (closeW : Matrix (Fin r) (Fin r) K) (h_close_inv : IsUnit closeW.det) :
    let V := pow2Verifier M (none : Option { t : List Digit // t.length = 0 })
      idxW h_idx_inv closeW h_close_inv
    let W := V.toWRS.disjointUnion (fourRuleSystem K r)
    let eAlph := Fintype.equivFin (Pow2NoneAlph Digit M.Γ)
    let eZ := Fintype.equivFin (Pow2NoneZ M.State)
    let eRule := Fintype.equivFin (FTMRuleIdx (pow2NoneV₀ Digit M r) ⊕ Fin 4)
    let negW : Fin (Fintype.card (FTMRuleIdx (pow2NoneV₀ Digit M r) ⊕ Fin 4) * r) → Fin r → K :=
      fun k i =>
        let pj := finProdFinEquiv.symm k;
        -(W.weight (eRule.symm pj.1) i pj.2)
    pow2NoneAllPolys Digit M r (1 : K) negW =
      (wrsRawPolys W eAlph eZ eRule).map (encodeRawPolyToBinary (pow2NoneNVar Digit M r)) := by
  intro V W eAlph eZ eRule negW
  dsimp only [pow2NoneAllPolys, pow2NoneTapePolys, wrsRawPolys]
  rw [List.map_append, List.map_ofFn, List.map_ofFn]
  congr 1
  refine congrArg List.ofFn (funext fun k => ?_)
  dsimp only [Function.comp_def, pow2NoneRuleWords]
  have hlhs : (pow2NoneW₀ Digit M r).lhs (eRule.symm (finProdFinEquiv.symm k).1) =
      W.lhs (eRule.symm (finProdFinEquiv.symm k).1) := by
    cases eRule.symm (finProdFinEquiv.symm k).1 with
    | inl ρ₁ =>
      rcases ρ₁ with ⟨⟨q, β⟩, hp⟩ | ⟨q', α⟩ <;> rfl
    | inr ρ₂ => cases ρ₂; rfl
  have hrhs : (pow2NoneW₀ Digit M r).rhs (eRule.symm (finProdFinEquiv.symm k).1) =
      W.rhs (eRule.symm (finProdFinEquiv.symm k).1) := by
    cases eRule.symm (finProdFinEquiv.symm k).1 with
    | inl ρ₁ =>
      rcases ρ₁ with ⟨⟨q, β⟩, hp⟩ | ⟨q', α⟩ <;> rfl
    | inr ρ₂ => cases ρ₂; rfl
  rw [hlhs, hrhs, List.zip_cons_cons, list_zip_ofFn_eq]
  rfl

lemma pow2None_disjointUnion_summary {Digit : Type} [Fintype Digit] [DecidableEq Digit]
    (M : OneSidedTM (Option Digit)) (hM_cf : M.ClockFriendly)
    {K : Type} [Field K] {r : ℕ} (hr : 0 < r)
    (idxW : Digit → Matrix (Fin r) (Fin r) K) (h_idx_inv : ∀ d, IsUnit (idxW d).det)
    (closeW : Matrix (Fin r) (Fin r) K) (h_close_inv : IsUnit closeW.det) :
    let V := pow2Verifier M (none : Option { t : List Digit // t.length = 0 })
      idxW h_idx_inv closeW h_close_inv
    let W := V.toWRS.disjointUnion (fourRuleSystem K r)
    let eRule := Fintype.equivFin (FTMRuleIdx (pow2NoneV₀ Digit M r) ⊕ Fin 4)
    let negW : Fin (Fintype.card (FTMRuleIdx (pow2NoneV₀ Digit M r) ⊕ Fin 4) * r) → Fin r → K :=
      fun k i =>
        let pj := finProdFinEquiv.symm k;
        -(W.weight (eRule.symm pj.1) i pj.2)
    let Y := pow2NoneAllPolys Digit M r (1 : K) negW
    let S_acc : Set (List Digit × ℕ) :=
      { q | M.Accepts (clockInputWord q.1 q.2) ∧
            (1 - clockedHornerProd idxW closeW q.1).det = 0 }
    (¬ FreeTwoLetterPred K Y) ∧
    (S_acc.Finite →
      IsFinitelyPresentedAlg K (adjoinRawPolyList Y) ∧
      IsRationalSeries (hilbertSeries (adjoinRawPolyList Y))) ∧
    (S_acc.Infinite →
      ¬ IsFinitelyPresentedAlg K (adjoinRawPolyList Y) ∧
      ¬ IsAlgebraicSeries (hilbertSeries (adjoinRawPolyList Y))) := by
  intro V W eRule negW Y S_acc
  let eAlph := Fintype.equivFin (Pow2NoneAlph Digit M.Γ)
  let eZ := Fintype.equivFin (Pow2NoneZ M.State)
  let eRuleV : FTMRuleIdx V ⊕ Fin 4 ≃
      Fin (Fintype.card (FTMRuleIdx (pow2NoneV₀ Digit M r) ⊕ Fin 4)) := eRule
  have hbridge : Y = (wrsRawPolys W eAlph eZ eRuleV).map
      (encodeRawPolyToBinary (Fintype.card (Pow2NoneAlph Digit M.Γ) + Fintype.card (Pow2NoneZ M.State) * r)) :=
    pow2NoneAllPolys_bridge M idxW h_idx_inv closeW h_close_inv
  have hpos := pow2NoneNVar_pos Digit M r
  obtain ⟨_, ⟨he⟩, hhilb⟩ := wrsRawPolys_binary_algEquiv_and_hilbert hr hpos W eAlph eZ eRuleV
  rw [← hbridge] at he hhilb
  obtain ⟨hnfree_W, hfin_W, hinf_W⟩ :=
    pow2Verifier_disjointUnion_spec M hM_cf (none : Option { t : List Digit // t.length = 0 })
      hr idxW h_idx_inv closeW h_close_inv
  have hS_eq : S_acc =
      { q | (∀ (target : List Digit) (hlen : target.length = 0),
          (none : Option { t : List Digit // t.length = 0 }) = some ⟨target, hlen⟩ → q.1 = target) ∧
            M.Accepts (clockInputWord q.1 q.2) ∧
            (1 - clockedHornerProd idxW closeW q.1).det = 0 } := by
    ext q
    simp [S_acc]
  have h_not_free : ¬ FreeTwoLetterPred K Y := fun hfree =>
    hnfree_W (IsFreeAlgSubalgebra.of_algEquiv he hfree)
  refine ⟨h_not_free, ?_, ?_⟩
  · intro hfin
    rw [hS_eq] at hfin
    obtain ⟨hfp_W, _, hrat_sub⟩ := hfin_W hfin
    refine ⟨IsFinitelyPresentedAlg.of_algEquiv he.symm hfp_W, ?_⟩
    rw [hhilb]
    exact hrat_sub (pow2NoneNVar Digit M r) hpos
  · intro hinf
    rw [hS_eq] at hinf
    obtain ⟨hnfp_W, _, htrans_sub⟩ := hinf_W hinf
    refine ⟨fun hfp_Y => hnfp_W (IsFinitelyPresentedAlg.of_algEquiv he hfp_Y), ?_⟩
    rw [hhilb]
    exact htrans_sub (pow2NoneNVar Digit M r) hpos

lemma pow2Weight_eq_of_ne_resetRewind_L {Digit Q Γ : Type} {k : ℕ} {K : Type*} [Field K] {r : ℕ}
    (idxW : Digit → Matrix (Fin r) (Fin r) K) (closeW₁ closeW₂ : Matrix (Fin r) (Fin r) K)
    {q : Pow2State Q k} {a : Pow2Alph Digit Γ} (hnot : ¬ (q = .resetRewind ∧ a = .L)) :
    pow2Weight idxW closeW₁ q a = pow2Weight idxW closeW₂ q a := by
  cases q with
  | resetRewind => cases a <;> simp_all [pow2Weight]
  | valIdx _ =>
    cases a with
    | L | R => rfl
    | cell c => cases c.label <;> rfl
  | start | valTally | valPad | valRewind | pow2Scan _ | pow2Rewind | pow2DoneRewind
    | clockSeek _ | clockRewind _ | headSeek _ _ | placeHeadRight _ | placeHeadLeft _
    | simRewind _ | majFindZero | majRewindForOne | majFindOne | majRewindLoop
    | majRewindFinal | majCheckLeftover | majSuccessRewind | resetScan _ => rfl

lemma pow2Weight_eq_of_not_valIdx_digit {Digit Q Γ : Type} {k : ℕ} {K : Type*} [Field K] {r : ℕ}
    (idxW₁ idxW₂ : Digit → Matrix (Fin r) (Fin r) K) (closeW : Matrix (Fin r) (Fin r) K)
    {q : Pow2State Q k} {a : Pow2Alph Digit Γ}
    (hnot : ¬ ∃ idx cell d, q = .valIdx idx ∧ a = .cell cell ∧ cell.label = .indexDigit d) :
    pow2Weight idxW₁ closeW q a = pow2Weight idxW₂ closeW q a := by
  cases q with
  | valIdx idx =>
    cases a with
    | L | R => rfl
    | cell c =>
      cases hc : c.label with
      | indexDigit d => exact absurd ⟨idx, c, d, rfl, rfl, hc⟩ hnot
      | sepHash | tally1 | bang | pad => simp [pow2Weight, hc]
  | resetRewind => cases a <;> rfl
  | start | valTally | valPad | valRewind | pow2Scan _ | pow2Rewind | pow2DoneRewind
    | clockSeek _ | clockRewind _ | headSeek _ _ | placeHeadRight _ | placeHeadLeft _
    | simRewind _ | majFindZero | majRewindForOne | majFindOne | majRewindLoop
    | majRewindFinal | majCheckLeftover | majSuccessRewind | resetScan _ => rfl

end Pow2NoneHelpers

/-! ### 7. Regime 3: Two Letters, Fixed Degree Bound over Infinite Effective Fields -/

section Regime3

lemma bounded_deg_infinite_order_sep
    (K : Type) [Field K] [DecidableEq K] [Primcodable K] [EffectiveField K]
    (g : K) (hg0 : g ≠ 0) (hg_ord : ∀ n : ℕ, 0 < n → g ^ n ≠ 1) :
    ∃ d : ℕ, ∃ red : Nat.Partrec.Code → HomogBoundedDegInput K d, Computable red ∧
      (∀ c, ¬ FreeTwoLetterPred K (red c).1) ∧
      (∀ c, FinCodeDomain c →
        FPBoundedDegHomogPred K d (red c) ∧
        IsRationalSeries (hilbertSeries (adjoinRawPolyList (red c).1))) ∧
      (∀ c, ¬ FinCodeDomain c →
        ¬ FPBoundedDegHomogPred K d (red c) ∧
        ¬ IsAlgebraicSeries (hilbertSeries (adjoinRawPolyList (red c).1))) := by
  obtain ⟨M, hM_acc, hM_cf⟩ := rePred_pair_to_clockedTM_cf _ rePred_univ_pair
  let d := 2 * pow2NoneNVar Unit M 1
  let idxW : Unit → Matrix (Fin 1) (Fin 1) K := fun _ => !![g]
  have h_idx_inv : ∀ u, IsUnit (idxW u).det := fun _ => by
    simpa [idxW, Matrix.det_fin_one] using isUnit_iff_ne_zero.mpr hg0
  let closeW : ℕ → Matrix (Fin 1) (Fin 1) K := fun m => !![(g ^ m)⁻¹]
  have h_close_inv : ∀ m, IsUnit (closeW m).det := fun m => by
    simpa [closeW, Matrix.det_fin_one] using isUnit_iff_ne_zero.mpr (inv_ne_zero (pow_ne_zero m hg0))
  let eRule := Fintype.equivFin (FTMRuleIdx (pow2NoneV₀ Unit M 1) ⊕ Fin 4)
  let negW : Nat.Partrec.Code →
      Fin (Fintype.card (FTMRuleIdx (pow2NoneV₀ Unit M 1) ⊕ Fin 4) * 1) → Fin 1 → K :=
    fun c k i =>
      let m := Encodable.encode c
      let V := pow2Verifier M (none : Option { t : List Unit // t.length = 0 })
        idxW h_idx_inv (closeW m) (h_close_inv m)
      let W := V.toWRS.disjointUnion (fourRuleSystem K 1)
      let pj := finProdFinEquiv.symm k;
      -(W.weight (eRule.symm pj.1) i pj.2)
  let red : Nat.Partrec.Code → HomogBoundedDegInput K d := fun c =>
    ⟨pow2NoneAllPolys Unit M 1 (1 : K) (negW c),
      fun p hp => pow2NoneAllPolys_homogDegLe Unit M Nat.one_pos (1 : K) (negW c) p hp⟩
  have hred_comp : Computable red := by
    refine Computable.subtype_mk (primrecPred_listAll_homogDegLe d) ?_
    refine computable_pow2NoneAllPolys Unit M 1 (1 : K) negW fun k i => ?_
    obtain rfl : i = 0 := Fin.eq_zero i
    rcases hpk : finProdFinEquiv.symm k with ⟨ρ', j⟩
    obtain rfl : j = 0 := Fin.eq_zero j
    rcases hpρ : eRule.symm ρ' with ρ | ρ
    · rcases ρ with ⟨⟨q, a⟩, hp⟩ | ⟨q', α⟩
      · by_cases hqa : q = .resetRewind ∧ a = .L
        · rcases hqa with ⟨rfl, rfl⟩
          have hc : Computable (fun c : Nat.Partrec.Code => -((g ^ Encodable.encode c)⁻¹)) :=
            EffectiveField.computable_neg.comp
              (EffectiveField.computable_inv.comp
                ((computable_pow_const g).comp Primrec.encode.to_comp))
          refine hc.of_eq fun c => ?_
          dsimp only [negW]
          rw [hpk, hpρ]
          simp [WeightedRewriteSystem.disjointUnion, FiniteTapeMachine.toWRS,
            pow2Verifier, pow2Weight, closeW]
        · have hconst : ∀ c : Nat.Partrec.Code,
              negW c k 0 = -pow2Weight idxW (closeW 0) q a 0 0 := by
            intro c
            dsimp only [negW]
            rw [hpk, hpρ]
            simp only [WeightedRewriteSystem.disjointUnion, FiniteTapeMachine.toWRS,
              pow2Verifier, pow2Weight_eq_of_ne_resetRewind_L idxW (closeW (Encodable.encode c))
                (closeW 0) hqa]
          exact (Computable.const (-pow2Weight idxW (closeW 0) q a 0 0)).of_eq
            (fun c => (hconst c).symm)
      · exact (Computable.const (-(1 : K))).of_eq fun c => by
          dsimp only [negW]
          rw [hpk, hpρ]
          simp [WeightedRewriteSystem.disjointUnion, FiniteTapeMachine.toWRS]
    · exact (Computable.const (-(1 : K))).of_eq fun c => by
        dsimp only [negW]
        rw [hpk, hpρ]
        simp [WeightedRewriteSystem.disjointUnion, fourRuleSystem]
  have hhorner : ∀ (m : ℕ) (w_e : List Unit),
      (1 - clockedHornerProd idxW (closeW m) w_e).det = 1 - (g ^ m)⁻¹ * g ^ w_e.length := by
    intro m w_e
    have hfold : ∀ l : List Unit,
        l.foldl (fun acc u => idxW u * acc) 1 = !![g ^ l.length] := by
      intro l
      induction l using List.reverseRecOn with
      | nil => ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]; simp
      | append_singleton l u ih =>
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
        ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]
        simp [idxW, Matrix.mul_apply, pow_succ, mul_comm]
    dsimp only [clockedHornerProd]
    rw [hfold, Matrix.det_fin_one]
    simp [closeW]
  have hpow_eq_iff : ∀ (m n : ℕ), (1 - (g ^ m)⁻¹ * g ^ n = 0) ↔ n = m := by
    intro m n
    constructor
    · intro h0
      have hmul : (g ^ m)⁻¹ * g ^ n = 1 := (sub_eq_zero.mp h0).symm
      have heq_pow : g ^ n = g ^ m := by
        calc g ^ n = g ^ m * ((g ^ m)⁻¹ * g ^ n) := by
              rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero m hg0), one_mul]
          _ = g ^ m := by rw [hmul, mul_one]
      rcases lt_trichotomy n m with hlt | rfl | hgt
      · exfalso
        have hdiv : g ^ (m - n) = 1 := by
          have hpow : g ^ m = g ^ n * g ^ (m - n) := by
            rw [← pow_add, Nat.add_sub_of_le (le_of_lt hlt)]
          rw [← heq_pow] at hpow
          exact mul_left_cancel₀ (pow_ne_zero _ hg0) (by simpa using hpow.symm)
        exact hg_ord (m - n) (by omega) hdiv
      · rfl
      · exfalso
        have hdiv : g ^ (n - m) = 1 := by
          have hpow : g ^ n = g ^ m * g ^ (n - m) := by
            rw [← pow_add, Nat.add_sub_of_le (le_of_lt hgt)]
          rw [heq_pow] at hpow
          exact mul_left_cancel₀ (pow_ne_zero _ hg0) (by simpa using hpow.symm)
        exact hg_ord (n - m) (by omega) hdiv
    · rintro rfl
      rw [inv_mul_cancel₀ (pow_ne_zero _ hg0), sub_self]
  refine ⟨d, red, hred_comp, ?_, ?_, ?_⟩
  · intro c
    exact (pow2None_disjointUnion_summary M hM_cf Nat.one_pos idxW h_idx_inv
      (closeW (Encodable.encode c)) (h_close_inv (Encodable.encode c))).1
  · intro c hfin
    have hsum := pow2None_disjointUnion_summary M hM_cf Nat.one_pos idxW h_idx_inv
      (closeW (Encodable.encode c)) (h_close_inv (Encodable.encode c))
    refine hsum.2.1 ?_
    have hsub : { q : List Unit × ℕ |
        M.Accepts (clockInputWord q.1 q.2) ∧
          (1 - clockedHornerProd idxW (closeW (Encodable.encode c)) q.1).det = 0 } ⊆
        (fun n => (List.replicate (Encodable.encode c) (), n)) ''
          { n : ℕ | (c.eval n).Dom } := by
      rintro ⟨w_e, n⟩ ⟨hacc, hdet0⟩
      rw [hhorner, hpow_eq_iff] at hdet0
      have hw : w_e = List.replicate (Encodable.encode c) () := by
        apply List.ext_getElem (by simpa using hdet0)
        intro i _ _
        simp
      rw [hM_acc, hdet0, Denumerable.ofNat_encode] at hacc
      exact ⟨n, hacc, by simp [hw]⟩
    exact (hfin.image _).subset hsub
  · intro c hnfin
    have hsum := pow2None_disjointUnion_summary M hM_cf Nat.one_pos idxW h_idx_inv
      (closeW (Encodable.encode c)) (h_close_inv (Encodable.encode c))
    refine hsum.2.2 ?_
    have hsub : (fun n : ℕ => (List.replicate (Encodable.encode c) (), n)) ''
        { n : ℕ | (c.eval n).Dom } ⊆
        { q : List Unit × ℕ |
          M.Accepts (clockInputWord q.1 q.2) ∧
            (1 - clockedHornerProd idxW (closeW (Encodable.encode c)) q.1).det = 0 } := by
      rintro _ ⟨n, hn, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [hM_acc, List.length_replicate, Denumerable.ofNat_encode]
        exact hn
      · rw [hhorner, hpow_eq_iff, List.length_replicate]
    have hinj : Function.Injective (fun n : ℕ => (List.replicate (Encodable.encode c) (), n)) :=
      fun _ _ h => (Prod.mk.inj h).2
    have hdom_inf : Set.Infinite { n : ℕ | (c.eval n).Dom } := hnfin
    exact (hdom_inf.image (hinj.injOn)).mono hsub

lemma bounded_deg_torsion_charP_sep
    (K : Type) [Field K] [DecidableEq K] [Primcodable K] [EffectiveField K] [Infinite K]
    (p : ℕ) [Fact p.Prime] [CharP K p]
    (htors : ∀ g : K, g ≠ 0 → ∃ n : ℕ, 0 < n ∧ g ^ n = 1) :
    ∃ d : ℕ, ∃ red : Nat.Partrec.Code → HomogBoundedDegInput K d, Computable red ∧
      (∀ c, ¬ FreeTwoLetterPred K (red c).1) ∧
      (∀ c, FinCodeDomain c →
        FPBoundedDegHomogPred K d (red c) ∧
        IsRationalSeries (hilbertSeries (adjoinRawPolyList (red c).1))) ∧
      (∀ c, ¬ FinCodeDomain c →
        ¬ FPBoundedDegHomogPred K d (red c) ∧
        ¬ IsAlgebraicSeries (hilbertSeries (adjoinRawPolyList (red c).1))) := by
  obtain ⟨hseq_comp, hseq_spec, hseq_inj⟩ := effective_minpoly_seq K p htors
  let seq := effectiveMinPolySeq K p htors
  let f : ℕ → List (ZMod p) := fun m => (seq m).2.reverse
  have hf_comp : Computable f := Primrec.list_reverse.to_comp.comp (Computable.snd.comp hseq_comp)
  obtain ⟨M, hM_acc, hM_cf⟩ := rePred_pair_to_clockedTM_cf _ (rePred_encodedSeq_halt f hf_comp)
  let d := 2 * pow2NoneNVar (ZMod p) M 2
  let idxW : ℕ → ZMod p → Matrix (Fin 2) (Fin 2) K :=
    fun m d₀ => !![(seq m).1, (d₀.val : K); 0, 1]
  have h_idx_inv : ∀ m d₀, IsUnit (idxW m d₀).det := fun m d₀ => by
    have hτ0 : (seq m).1 ≠ 0 := (hseq_spec m).1
    simpa [idxW, Matrix.det_fin_two] using isUnit_iff_ne_zero.mpr hτ0
  let closeW : Matrix (Fin 2) (Fin 2) K := !![1, 0; 1, 1]
  have h_close_inv : IsUnit closeW.det := by simp [closeW, Matrix.det_fin_two]
  let eRule := Fintype.equivFin (FTMRuleIdx (pow2NoneV₀ (ZMod p) M 2) ⊕ Fin 4)
  let negW : Nat.Partrec.Code →
      Fin (Fintype.card (FTMRuleIdx (pow2NoneV₀ (ZMod p) M 2) ⊕ Fin 4) * 2) → Fin 2 → K :=
    fun c k i =>
      let m := Encodable.encode c
      let V := pow2Verifier M (none : Option { t : List (ZMod p) // t.length = 0 })
        (idxW m) (h_idx_inv m) closeW h_close_inv
      let W := V.toWRS.disjointUnion (fourRuleSystem K 2)
      let pj := finProdFinEquiv.symm k;
      -(W.weight (eRule.symm pj.1) i pj.2)
  let red : Nat.Partrec.Code → HomogBoundedDegInput K d := fun c =>
    ⟨pow2NoneAllPolys (ZMod p) M 2 (1 : K) (negW c),
      fun g hg => pow2NoneAllPolys_homogDegLe (ZMod p) M (by omega) (1 : K) (negW c) g hg⟩
  have hred_comp : Computable red := by
    refine Computable.subtype_mk (primrecPred_listAll_homogDegLe d) ?_
    have hτ_comp : Computable (fun c : Nat.Partrec.Code => (seq (Encodable.encode c)).1) :=
      (Computable.fst.comp hseq_comp).comp Primrec.encode.to_comp
    refine computable_pow2NoneAllPolys (ZMod p) M 2 (1 : K) negW fun k i => ?_
    rcases hpk : finProdFinEquiv.symm k with ⟨ρ', j⟩
    rcases hpρ : eRule.symm ρ' with ρ | ρ
    · rcases ρ with ⟨⟨q, a⟩, hp⟩ | ⟨q', α⟩
      · by_cases hvd : ∃ idx cell c₀,
            q = .valIdx idx ∧ a = .cell cell ∧ cell.label = .indexDigit c₀
        · rcases hvd with ⟨idx, cell, c₀, rfl, rfl, hc₀⟩
          fin_cases i <;> fin_cases j
          · exact (EffectiveField.computable_neg.comp hτ_comp).of_eq fun c => by
              dsimp only [negW]; rw [hpk, hpρ]
              simp [WeightedRewriteSystem.disjointUnion, FiniteTapeMachine.toWRS,
                pow2Verifier, pow2Weight, hc₀, idxW]
          · exact (Computable.const (-(c₀.val : K))).of_eq fun c => by
              dsimp only [negW]; rw [hpk, hpρ]
              simp [WeightedRewriteSystem.disjointUnion, FiniteTapeMachine.toWRS,
                pow2Verifier, pow2Weight, hc₀, idxW]
          · exact (Computable.const (0 : K)).of_eq fun c => by
              dsimp only [negW]; rw [hpk, hpρ]
              simp [WeightedRewriteSystem.disjointUnion, FiniteTapeMachine.toWRS,
                pow2Verifier, pow2Weight, hc₀, idxW]
          · exact (Computable.const (-(1 : K))).of_eq fun c => by
              dsimp only [negW]; rw [hpk, hpρ]
              simp [WeightedRewriteSystem.disjointUnion, FiniteTapeMachine.toWRS,
                pow2Verifier, pow2Weight, hc₀, idxW]
        · have hconst : ∀ c : Nat.Partrec.Code,
              negW c k i = -pow2Weight (idxW 0) closeW q a i j := by
            intro c
            dsimp only [negW]; rw [hpk, hpρ]
            simp only [WeightedRewriteSystem.disjointUnion, FiniteTapeMachine.toWRS,
              pow2Verifier, pow2Weight_eq_of_not_valIdx_digit (idxW (Encodable.encode c))
                (idxW 0) closeW hvd]
          exact (Computable.const (-pow2Weight (idxW 0) closeW q a i j)).of_eq
            (fun c => (hconst c).symm)
      · exact (Computable.const (-((1 : Matrix (Fin 2) (Fin 2) K) i j))).of_eq fun c => by
          dsimp only [negW]; rw [hpk, hpρ]
          simp [WeightedRewriteSystem.disjointUnion, FiniteTapeMachine.toWRS]
    · exact (Computable.const (-((1 : Matrix (Fin 2) (Fin 2) K) i j))).of_eq fun c => by
        dsimp only [negW]; rw [hpk, hpρ]
        simp [WeightedRewriteSystem.disjointUnion, fourRuleSystem]
  refine ⟨d, red, hred_comp, ?_, ?_, ?_⟩
  · intro c
    exact (pow2None_disjointUnion_summary M hM_cf (by omega) (idxW (Encodable.encode c))
      (h_idx_inv (Encodable.encode c)) closeW h_close_inv).1
  · intro c hfin
    have hsum := pow2None_disjointUnion_summary M hM_cf (by omega) (idxW (Encodable.encode c))
      (h_idx_inv (Encodable.encode c)) closeW h_close_inv
    refine hsum.2.1 ?_
    let m := Encodable.encode c
    have hsub : { q : List (ZMod p) × ℕ |
        M.Accepts (clockInputWord q.1 q.2) ∧
          (1 - clockedHornerProd (idxW m) closeW q.1).det = 0 } ⊆
        (fun n => (f m, n)) '' { n : ℕ | (c.eval n).Dom } := by
      rintro ⟨w_e, n⟩ ⟨hacc, hdet0⟩
      rw [hM_acc] at hacc
      rcases hacc with ⟨j, rfl, hj⟩
      rw [horner_fold_det p (seq m).1 (f j), neg_eq_zero] at hdet0
      dsimp only [f] at hdet0
      rw [List.reverse_reverse] at hdet0
      obtain ⟨_, hm_last, hm_val, _, hm_aeval, _⟩ := hseq_spec m
      obtain ⟨_, hj_last, hj_val, _, _, _⟩ := hseq_spec j
      have hpoly_eq : listToPoly (seq j).2 = listToPoly (seq m).2 :=
        (evalZModList_eq_zero_iff_eq_of_irred hm_val.1 hm_val.2.2 hm_aeval hj_val).mp hdet0
      have hcs_eq : (seq j).2 = (seq m).2 :=
        listToPoly_inj_of_getLast_one hj_last hm_last hpoly_eq
      have hjm : j = m := hseq_inj hcs_eq
      subst hjm
      dsimp only [m] at hj ⊢
      rw [Denumerable.ofNat_encode] at hj
      exact ⟨n, hj, rfl⟩
    exact (hfin.image _).subset hsub
  · intro c hnfin
    have hsum := pow2None_disjointUnion_summary M hM_cf (by omega) (idxW (Encodable.encode c))
      (h_idx_inv (Encodable.encode c)) closeW h_close_inv
    refine hsum.2.2 ?_
    let m := Encodable.encode c
    have hsub : (fun n : ℕ => (f m, n)) '' { n : ℕ | (c.eval n).Dom } ⊆
        { q : List (ZMod p) × ℕ |
          M.Accepts (clockInputWord q.1 q.2) ∧
            (1 - clockedHornerProd (idxW m) closeW q.1).det = 0 } := by
      rintro _ ⟨n, hn, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [hM_acc]
        refine ⟨m, rfl, ?_⟩
        dsimp only [m]
        rw [Denumerable.ofNat_encode]
        exact hn
      · rw [horner_fold_det p (seq m).1 (f m), neg_eq_zero]
        dsimp only [f]
        rw [List.reverse_reverse]
        obtain ⟨_, _, hm_val, _, hm_aeval, _⟩ := hseq_spec m
        exact (evalZModList_eq_zero_iff_eq_of_irred hm_val.1 hm_val.2.2 hm_aeval hm_val).mpr rfl
    have hinj : Function.Injective (fun n : ℕ => (f m, n)) :=
      fun _ _ h => (Prod.mk.inj h).2
    have hdom_inf : Set.Infinite { n : ℕ | (c.eval n).Dom } := hnfin
    exact (hdom_inf.image (hinj.injOn)).mono hsub

theorem sigma02_sep_bounded_deg_infinite_nonfree_promised
    (K : Type) [Field K] [DecidableEq K] [Primcodable K] [EffectiveField K] [Infinite K] :
    ∃ d : ℕ, ∃ red : Nat.Partrec.Code → HomogBoundedDegInput K d, Computable red ∧
      (∀ c, ¬ FreeTwoLetterPred K (red c).1) ∧
      (∀ c, FinCodeDomain c →
        FPBoundedDegHomogPred K d (red c) ∧
        IsRationalSeries (hilbertSeries (adjoinRawPolyList (red c).1))) ∧
      (∀ c, ¬ FinCodeDomain c →
        ¬ FPBoundedDegHomogPred K d (red c) ∧
        ¬ IsAlgebraicSeries (hilbertSeries (adjoinRawPolyList (red c).1))) := by
  by_cases hinf_ord : ∃ g : K, g ≠ 0 ∧ ∀ n : ℕ, 0 < n → g ^ n ≠ 1
  · rcases hinf_ord with ⟨g, hg0, hg_ord⟩
    exact bounded_deg_infinite_order_sep K g hg0 hg_ord
  · push Not at hinf_ord
    obtain ⟨p, hp, hchar⟩ := exists_charP_prime_of_torsion K hinf_ord
    have : Fact p.Prime := ⟨hp⟩
    have : CharP K p := hchar
    exact bounded_deg_torsion_charP_sep K p hinf_ord

theorem sigma02_hard_fp_bounded_deg_infinite_nonfree_promised
    (K : Type) [Field K] [DecidableEq K] [Primcodable K] [EffectiveField K] [Infinite K] :
    ∃ d : ℕ, ∃ red : Nat.Partrec.Code → HomogBoundedDegInput K d, Computable red ∧
      (∀ c, ¬ FreeTwoLetterPred K (red c).1) ∧
      (∀ c, FinCodeDomain c ↔ FPBoundedDegHomogPred K d (red c)) := by
  obtain ⟨d, red, hcomp, hnf, hfin, hnfin⟩ :=
    sigma02_sep_bounded_deg_infinite_nonfree_promised K
  refine ⟨d, red, hcomp, hnf, fun c => ⟨fun h => (hfin c h).1, fun hfp => ?_⟩⟩
  by_contra hnf_dom
  exact (hnfin c hnf_dom).1 hfp

end Regime3

/-! ### 8. Regime 4: Uniform Varying Finite Extensions of `𝔽_p`, Fixed Degree Bound -/

section Regime4

theorem sigma02_sep_uniform_finExt_nonfree_promised (p : ℕ) [Fact p.Prime] :
    ∃ d : ℕ, ∃ red : Nat.Partrec.Code → HomogBoundedFinExtInput p d, Computable red ∧
      (∀ c, ValidFinExtPoly (red c).1.1) ∧
      (∀ c, ¬ FreeFinExtBoundedDegPred p d ⟨(red c).1, fun g hg t ht => ((red c).2 g hg).2 t ht⟩) ∧
      (∀ c, FinCodeDomain c →
        FPFinExtHomogBoundedDegPred p d (red c) ∧
        ∀ (h_val : ValidFinExtPoly (red c).1.1),
          let : Fact (Irreducible (listToPoly (red c).1.1)) := ⟨h_val.2.2⟩
          IsRationalSeries (hilbertSeries (adjoinFinExt (listToPoly (red c).1.1) (red c).1.2))) ∧
      (∀ c, ¬ FinCodeDomain c →
        ¬ FPFinExtHomogBoundedDegPred p d (red c) ∧
        ∀ (h_val : ValidFinExtPoly (red c).1.1),
          let : Fact (Irreducible (listToPoly (red c).1.1)) := ⟨h_val.2.2⟩
          ¬ IsAlgebraicSeries (hilbertSeries (adjoinFinExt (listToPoly (red c).1.1) (red c).1.2))) := by
  let f : ℕ → List (ZMod p) := fun m => (monicIrredSeq p m).reverse
  have hf_comp : Computable f := Primrec.list_reverse.to_comp.comp (computable_monicIrredSeq p)
  obtain ⟨M, hM_acc, hM_cf⟩ := rePred_pair_to_clockedTM_cf _ (rePred_encodedSeq_halt f hf_comp)
  let d := 2 * pow2NoneNVar (ZMod p) M 2
  let eRule := Fintype.equivFin (FTMRuleIdx (pow2NoneV₀ (ZMod p) M 2) ⊕ Fin 4)
  let negWList :
      Fin (Fintype.card (FTMRuleIdx (pow2NoneV₀ (ZMod p) M 2) ⊕ Fin 4) * 2) → Fin 2 → List (ZMod p) :=
    fun k i =>
      let pj := finProdFinEquiv.symm k
      let j := pj.2
      match eRule.symm pj.1 with
      | Sum.inl (Sum.inl ⟨(q, a), _⟩) =>
        match q, a with
        | .valIdx _, .cell cell =>
          match cell.label with
          | .indexDigit c₀ =>
            match i.1, j.1 with
            | 0, 0 => [0, -1]
            | 0, 1 => [-c₀]
            | 1, 0 => []
            | _, _ => [-1]
          | _ => if i = j then [-1] else []
        | .resetRewind, .L =>
          if i.1 = 0 ∧ j.1 = 1 then [] else [-1]
        | _, _ => if i = j then [-1] else []
      | Sum.inl (Sum.inr _) => if i = j then [-1] else []
      | Sum.inr _ => if i = j then [-1] else []
  let fixedGens : RawPolyList (Fin 2) (List (ZMod p)) :=
    pow2NoneAllPolys (ZMod p) M 2 ([1] : List (ZMod p)) negWList
  let red : Nat.Partrec.Code → HomogBoundedFinExtInput p d := fun c =>
    ⟨(monicIrredSeq p (Encodable.encode c), fixedGens),
      fun g hg => pow2NoneAllPolys_homogDegLe (ZMod p) M (by omega) [1] negWList g hg⟩
  have hred_comp : Computable red :=
    Computable.subtype_mk
      ((primrecPred_listAll_homogDegLe d).comp
        (Primrec.snd : Primrec (fun x : List (ZMod p) × RawPolyList (Fin 2) (List (ZMod p)) => x.2)))
      (Computable.pair ((computable_monicIrredSeq p).comp Primrec.encode.to_comp)
        (Computable.const fixedGens))
  have hbridge_of_valid : ∀ (c : Nat.Partrec.Code) (h_val : ValidFinExtPoly (red c).1.1),
      let m := Encodable.encode c
      let cs := monicIrredSeq p m
      let q := listToPoly cs
      let F := AdjoinRoot q
      let : Fact (Irreducible q) := ⟨h_val.2.2⟩
      let R := adjoinFinExt q fixedGens
      (¬ IsFreeFinAlgSubalgebra R) ∧
      (FinCodeDomain c → IsFinitelyPresentedAlg F R ∧ IsRationalSeries (hilbertSeries R)) ∧
      (¬ FinCodeDomain c → ¬ IsFinitelyPresentedAlg F R ∧ ¬ IsAlgebraicSeries (hilbertSeries R)) := by
    intro c h_val m cs q F _ R
    have hspec := (monicIrredSeq_spec p).1 m
    let τ : F := AdjoinRoot.root q
    have hτ0 : τ ≠ 0 := adjoinRoot_root_ne_zero h_val.1 h_val.2.2 hspec.2.2
    have hchar : CharP F p := charP_adjoinRoot_zmod p h_val.2.2
    let idxW : ZMod p → Matrix (Fin 2) (Fin 2) F := fun d₀ => !![τ, (d₀.val : F); 0, 1]
    have h_idx_inv : ∀ d₀, IsUnit (idxW d₀).det := fun d₀ => by
      rw [Matrix.det_fin_two]
      simp only [idxW, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, mul_one, mul_zero, sub_zero]
      exact isUnit_iff_ne_zero.mpr hτ0
    let closeW : Matrix (Fin 2) (Fin 2) F := !![1, 0; 1, 1]
    have h_close_inv : IsUnit closeW.det := by simp [closeW, Matrix.det_fin_two]
    let V := pow2Verifier M (none : Option { t : List (ZMod p) // t.length = 0 })
      idxW h_idx_inv closeW h_close_inv
    let W := V.toWRS.disjointUnion (fourRuleSystem F 2)
    let negW : Fin (Fintype.card (FTMRuleIdx (pow2NoneV₀ (ZMod p) M 2) ⊕ Fin 4) * 2) → Fin 2 → F :=
      fun k i =>
        let pj := finProdFinEquiv.symm k;
        -(W.weight (eRule.symm pj.1) i pj.2)
    let mapC : List (ZMod p) → F := fun cs' => AdjoinRoot.mk q (listToPoly cs')
    have hmap_one : mapC [1] = (1 : F) := by
      simp [mapC, listToPoly]
    have hmap_negW : ∀ k i, mapC (negWList k i) = negW k i := by
      intro k i
      have hc_eq : ∀ c₀ : ZMod p, mapC [-c₀] = -((c₀.val : F)) := by
        intro c₀
        simp only [mapC, listToPoly, List.foldr_cons, List.foldr_nil, mul_zero, add_zero,
          map_neg, AdjoinRoot.mk_C]
        congr 1
        have hval : (c₀.val : ZMod p) = c₀ := ZMod.natCast_zmod_val c₀
        nth_rw 1 [← hval]
        rw [map_natCast]
      have h1_eq : mapC [-1] = -(1 : F) := by simp [mapC, listToPoly]
      have h0_eq : mapC [] = (0 : F) := by simp [mapC, listToPoly]
      have hτ_eq : mapC [0, -1] = -τ := by simp [mapC, listToPoly, AdjoinRoot.mk_X, τ]
      have h1_mat : ∀ j : Fin 2, mapC (if i = j then [-1] else []) =
          -((1 : Matrix (Fin 2) (Fin 2) F) i j) := fun j => by
        by_cases hij : i = j <;> simp [hij, Matrix.one_apply, h1_eq, h0_eq]
      dsimp only [negW, negWList]
      rcases hpk : finProdFinEquiv.symm k with ⟨ρ', j⟩
      rcases hpρ : eRule.symm ρ' with ρ | ρ
      · rcases ρ with ⟨⟨st, a⟩, hp⟩ | ⟨st', α⟩
        · cases st with
          | valIdx idx =>
            cases a with
            | L | R =>
              simpa [W, V, WeightedRewriteSystem.disjointUnion, FiniteTapeMachine.toWRS,
                pow2Verifier, pow2Weight] using h1_mat j
            | cell cell =>
              cases hlab : cell.label with
              | indexDigit c₀ =>
                have hZ1 : ((1 : ZMod p).val : F) = 1 := by
                  rw [ZMod.val_one, Nat.cast_one]
                fin_cases i <;> fin_cases j <;>
                  simp [W, V, WeightedRewriteSystem.disjointUnion, FiniteTapeMachine.toWRS,
                    pow2Verifier, pow2Weight, hlab, idxW, hτ_eq, hc_eq, h0_eq, hZ1]
              | sepHash | tally1 | bang | pad =>
                simpa [W, V, WeightedRewriteSystem.disjointUnion, FiniteTapeMachine.toWRS,
                  pow2Verifier, pow2Weight, hlab] using h1_mat j
          | resetRewind =>
            cases a with
            | L =>
              fin_cases i <;> fin_cases j <;>
                simp [W, V, WeightedRewriteSystem.disjointUnion, FiniteTapeMachine.toWRS,
                  pow2Verifier, pow2Weight, closeW, h1_eq, h0_eq]
            | R | cell _ =>
              simpa [W, V, WeightedRewriteSystem.disjointUnion, FiniteTapeMachine.toWRS,
                pow2Verifier, pow2Weight] using h1_mat j
          | start | valTally | valPad | valRewind | pow2Scan _ | pow2Rewind | pow2DoneRewind
            | clockSeek _ | clockRewind _ | headSeek _ _ | placeHeadRight _ | placeHeadLeft _
            | simRewind _ | majFindZero | majRewindForOne | majFindOne | majRewindLoop
            | majRewindFinal | majCheckLeftover | majSuccessRewind | resetScan _ =>
            simpa [W, V, WeightedRewriteSystem.disjointUnion, FiniteTapeMachine.toWRS,
              pow2Verifier, pow2Weight] using h1_mat j
        · simpa [W, V, WeightedRewriteSystem.disjointUnion, FiniteTapeMachine.toWRS] using h1_mat j
      · simpa [W, WeightedRewriteSystem.disjointUnion, fourRuleSystem] using h1_mat j
    let Y := pow2NoneAllPolys (ZMod p) M 2 (1 : F) negW
    have hgens_eq : fixedGens.map (RawPoly.mapCoeff mapC) = Y := by
      dsimp only [fixedGens, Y]
      rw [pow2NoneAllPolys_mapCoeff, hmap_one]
      congr 1
      funext k i
      exact hmap_negW k i
    have hR_eq : R = adjoinRawPolyList Y := by
      rw [← hgens_eq]
      dsimp only [R, adjoinFinExt, adjoinRawPolyList]
      congr 1
      ext x
      simp only [Set.mem_image, Set.mem_ofPred_eq, List.mem_map]
      constructor
      · rintro ⟨g, hg, rfl⟩
        exact ⟨RawPoly.mapCoeff mapC g, ⟨g, hg, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩
        exact ⟨g, hg, rfl⟩
    have hsum := pow2None_disjointUnion_summary M hM_cf (by omega) idxW h_idx_inv closeW h_close_inv
    have h_not_free_fin : ¬ IsFreeFinAlgSubalgebra R := by
      intro hfree_fin
      rw [hR_eq] at hfree_fin
      have hfin_gen : (evalRawPoly (K := F) '' { g | g ∈ Y }).Finite :=
        (List.finite_toSet Y).image _
      have hfree_alg : FreeTwoLetterPred F Y :=
        (isFreeFinAlgSubalgebra_iff_isFreeAlg_adjoin_finite hfin_gen).mp hfree_fin
      exact hsum.1 hfree_alg
    have hAlg_eq : (ZMod.algebra F p : Algebra (ZMod p) F) = AdjoinRoot.instAlgebra q :=
      Algebra.algebra_ext _ _ fun c₀ => by
        rw [← ZMod.natCast_zmod_val c₀, map_natCast, map_natCast]
    have hdet_eq : ∀ j : ℕ,
        (1 - clockedHornerProd idxW closeW (f j)).det = 0 ↔ j = m := by
      intro j
      rw [horner_fold_det p τ (f j), neg_eq_zero]
      dsimp only [f]
      rw [List.reverse_reverse, evalZModList_eq_aeval p, hAlg_eq,
        AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero]
      constructor
      · intro hdvd
        have hassoc := h_val.2.2.associated_of_dvd ((monicIrredSeq_spec p).1 j).2.1.2.2 hdvd
        have hpoly_eq := Polynomial.eq_of_monic_of_associated h_val.1
          ((monicIrredSeq_spec p).1 j).2.1.1 hassoc
        exact monicIrredSeq_poly_injective p hpoly_eq.symm
      · rintro rfl
        exact dvd_refl _
    refine ⟨h_not_free_fin, ?_, ?_⟩
    · intro hfin
      rw [hR_eq]
      refine hsum.2.1 ?_
      have hsub : { q_in : List (ZMod p) × ℕ |
          M.Accepts (clockInputWord q_in.1 q_in.2) ∧
            (1 - clockedHornerProd idxW closeW q_in.1).det = 0 } ⊆
          (fun n => (f m, n)) '' { n : ℕ | (c.eval n).Dom } := by
        rintro ⟨w_e, n⟩ ⟨hacc, hdet0⟩
        rw [hM_acc] at hacc
        rcases hacc with ⟨j, rfl, hj⟩
        rw [hdet_eq] at hdet0
        subst hdet0
        dsimp only [m] at hj ⊢
        rw [Denumerable.ofNat_encode] at hj
        exact ⟨n, hj, rfl⟩
      exact (hfin.image _).subset hsub
    · intro hnfin
      rw [hR_eq]
      refine hsum.2.2 ?_
      have hsub : (fun n : ℕ => (f m, n)) '' { n : ℕ | (c.eval n).Dom } ⊆
          { q_in : List (ZMod p) × ℕ |
            M.Accepts (clockInputWord q_in.1 q_in.2) ∧
              (1 - clockedHornerProd idxW closeW q_in.1).det = 0 } := by
        rintro _ ⟨n, hn, rfl⟩
        refine ⟨?_, ?_⟩
        · rw [hM_acc]
          refine ⟨m, rfl, ?_⟩
          dsimp only [m]
          rw [Denumerable.ofNat_encode]
          exact hn
        · exact (hdet_eq m).mpr rfl
      have hinj : Function.Injective (fun n : ℕ => (f m, n)) :=
        fun _ _ h => (Prod.mk.inj h).2
      have hdom_inf : Set.Infinite { n : ℕ | (c.eval n).Dom } := hnfin
      exact (hdom_inf.image (hinj.injOn)).mono hsub
  refine ⟨d, red, hred_comp, fun c => ((monicIrredSeq_spec p).1 (Encodable.encode c)).2.1, ?_, ?_, ?_⟩
  · intro c hfree
    rcases hfree with ⟨h_val, hfree_sub⟩
    exact (hbridge_of_valid c h_val).1 hfree_sub
  · intro c hfin
    have h_val : ValidFinExtPoly (red c).1.1 := ((monicIrredSeq_spec p).1 (Encodable.encode c)).2.1
    refine ⟨⟨h_val, (hbridge_of_valid c h_val).2.1 hfin |>.1⟩, ?_⟩
    intro h_val' _
    exact ((hbridge_of_valid c h_val').2.1 hfin).2
  · intro c hnfin
    refine ⟨?_, ?_⟩
    · rintro ⟨h_val, hfp⟩
      exact ((hbridge_of_valid c h_val).2.2 hnfin).1 hfp
    · intro h_val _
      exact ((hbridge_of_valid c h_val).2.2 hnfin).2

theorem sigma02_hard_fp_uniform_finExt_nonfree_promised (p : ℕ) [Fact p.Prime] :
    ∃ d : ℕ, ∃ red : Nat.Partrec.Code → HomogBoundedFinExtInput p d, Computable red ∧
      (∀ c, ValidFinExtPoly (red c).1.1) ∧
      (∀ c, ¬ FreeFinExtBoundedDegPred p d ⟨(red c).1, fun g hg t ht => ((red c).2 g hg).2 t ht⟩) ∧
      (∀ c, FinCodeDomain c ↔ FPFinExtHomogBoundedDegPred p d (red c)) := by
  obtain ⟨d, red, hcomp, hval, hnf, hfin, hnfin⟩ :=
    sigma02_sep_uniform_finExt_nonfree_promised p
  refine ⟨d, red, hcomp, hval, hnf, fun c => ⟨fun h => (hfin c h).1, fun hfp => ?_⟩⟩
  by_contra hnf_dom
  exact (hnfin c hnf_dom).1 hfp

end Regime4

end DecidingAbstractFreenessFull
