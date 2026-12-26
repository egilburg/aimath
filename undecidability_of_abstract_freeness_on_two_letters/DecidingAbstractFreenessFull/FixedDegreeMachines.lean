module

public import DecidingAbstractFreenessFull.TwelveMarkerPCP
public import DecidingAbstractFreenessFull.CyclePresentation
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.Tactic

@[expose] public section

set_option autoImplicit false

/-!
# Fixed-Degree Undecidability, Clocked Finite-Tape Verifier, and $\Pi^0_1$-Completeness

This file formalizes §5, §6 (fixed-degree separation), and Appendix B of `the revised full manuscript`:
1. $\Pi^0_1$-completeness (`IsPi01`, `IsPi01Hard`, `IsPi01Complete`) of `EmptyCodeDomain` and
   `fun n => ¬ HaltingCode n`.
2. Contraction lemmas for `FiniteTapeMachine.toWRS` (`toWRS_contract_isSimpleCycle`,
   `toWRS_contract_det_zero_iff`).
3. Reusable Appendix B Clocked Finite-Tape Verifier (`clockedVerifier`, `clockedVerifier_cycle_sound`,
   `clockedVerifier_cycle_complete`, `clockedVerifier_isFree_iff`,
   `clockedVerifier_not_fp_of_witness`), exported cleanly for `PowerOfTwoClock.lean`.
4. All §5 fixed-degree undecidability and decidability theorems (`undecidable_bounded_deg_infinite_order`,
   `undecidable_bounded_deg_charZero_affine`, `effective_minpoly_seq`,
   `undecidable_bounded_deg_algebraic_charP`, `undecidable_bounded_deg_of_infinite`,
   `decidable_bounded_deg_of_fintype`, `undecidable_uniform_finExt_bounded_deg`), plus §6
   free-vs-non-FP separation (`bounded_deg_nonfree_not_fp`, `uniform_finExt_nonfree_not_fp`).
5. $\Pi^0_1$-completeness of homogeneous abstract freeness across all four undecidability regimes.
-/

namespace DecidingAbstractFreenessFull

open Encodable Denumerable
open scoped Classical Matrix

/-! ### 1. Arithmetical Hierarchy ($\Pi^0_1$) and `EmptyCodeDomain` -/

section Pi01Hierarchy

def IsPi01 {α : Type*} [Primcodable α] (P : α → Prop) : Prop :=
  ∃ R : α → ℕ → Prop,
    ComputablePred (fun p : α × ℕ => R p.1 p.2) ∧
    ∀ x, P x ↔ ∀ n : ℕ, R x n

def IsPi01Hard {α : Type*} [Primcodable α] (P : α → Prop) : Prop :=
  ∀ {β : Type} [Primcodable β] (Q : β → Prop), IsPi01 Q → Q ≤₀ P

def IsPi01Complete {α : Type*} [Primcodable α] (P : α → Prop) : Prop :=
  IsPi01 P ∧ IsPi01Hard P

theorem IsPi01Hard.of_manyOneReducible {α β : Type*} [Primcodable α] [Primcodable β]
    {P : α → Prop} {Q : β → Prop} (h : P ≤₀ Q) (hP : IsPi01Hard P) : IsPi01Hard Q :=
  fun {_γ} _ R hR => (hP R hR).trans h

theorem IsPi01.of_manyOneReducible {α β : Type*} [Primcodable α] [Primcodable β]
    {P : α → Prop} {Q : β → Prop} (h : P ≤₀ Q) (hQ : IsPi01 Q) : IsPi01 P := by
  rcases h with ⟨f, hf, hiff⟩
  rcases hQ with ⟨R, ⟨decR, hdecR⟩, hRiff⟩
  refine ⟨fun x n => R (f x) n, ?_, fun x => (hiff x).trans (hRiff (f x))⟩
  exact ⟨fun p => decR (f p.1, p.2), hdecR.comp ((hf.comp Computable.fst).pair Computable.snd)⟩

def EmptyCodeDomain (c : Nat.Partrec.Code) : Prop :=
  ∀ n : ℕ, ¬ (Nat.Partrec.Code.eval c n).Dom

private lemma emptyCodeDomain_iff_evaln (c : Nat.Partrec.Code) :
    EmptyCodeDomain c ↔
      ∀ k : ℕ, (Nat.Partrec.Code.evaln k.unpair.1 c k.unpair.2).isNone = true := by
  constructor
  · intro h k
    cases he : Nat.Partrec.Code.evaln k.unpair.1 c k.unpair.2 with
    | none => rfl
    | some x =>
      exfalso
      have hdom : (Nat.Partrec.Code.eval c k.unpair.2).Dom :=
        Part.dom_iff_mem.mpr ⟨x, Nat.Partrec.Code.evaln_sound he⟩
      exact h k.unpair.2 hdom
  · intro h n hdom
    obtain ⟨x, hx⟩ := Part.dom_iff_mem.mp hdom
    obtain ⟨m, hm⟩ := Nat.Partrec.Code.evaln_complete.mp hx
    have hnone := h (Nat.pair m n)
    rw [Nat.unpair_pair, hm] at hnone
    simp at hnone

theorem emptyCodeDomain_isPi01 : IsPi01 EmptyCodeDomain := by
  refine ⟨fun c k => (Nat.Partrec.Code.evaln k.unpair.1 c k.unpair.2).isNone = true, ?_,
    emptyCodeDomain_iff_evaln⟩
  have hevaln : Primrec (fun p : Nat.Partrec.Code × ℕ =>
      Nat.Partrec.Code.evaln p.2.unpair.1 p.1 p.2.unpair.2) :=
    Nat.Partrec.Code.primrec_evaln.comp <|
      Primrec.pair
        (Primrec.pair (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)) Primrec.fst)
        (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd))
  have hisNone : Primrec (fun p : Nat.Partrec.Code × ℕ =>
      (Nat.Partrec.Code.evaln p.2.unpair.1 p.1 p.2.unpair.2).isNone) :=
    (Primrec.not.comp (Primrec.option_isSome.comp hevaln)).of_eq fun p => by
      cases Nat.Partrec.Code.evaln p.2.unpair.1 p.1 p.2.unpair.2 <;> rfl
  exact (Primrec.eq.comp hisNone (Primrec.const true)).computablePred

theorem emptyCodeDomain_pi01_complete : IsPi01Complete EmptyCodeDomain := by
  refine ⟨emptyCodeDomain_isPi01, fun {β} _ Q hQ => ?_⟩
  rcases hQ with ⟨R, hR, hQ_iff⟩
  let f : β × ℕ →. ℕ := fun p => Part.assert (¬ R p.1 p.2) fun _ => Part.some 0
  have hf : Partrec f := (hR.not.to_re).map (Computable.const 0).to₂
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp hf
  refine ⟨fun x => Nat.Partrec.Code.curry c (encode x),
    Nat.Partrec.Code.primrec₂_curry.to_comp.comp (Computable.const c) Computable.encode, ?_⟩
  intro x
  rw [hQ_iff x]
  dsimp only [EmptyCodeDomain]
  refine forall_congr' fun n => ?_
  rw [Nat.Partrec.Code.eval_curry, hc]
  have hdec : decode (α := β × ℕ) (Nat.pair (encode x) n) = some (x, n) := by
    simp [decode_prod_val, encodek]
  simp only [hdec, Part.coe_some, Part.bind_some, f]
  constructor
  · intro hR_xn hdom
    obtain ⟨_, hmem⟩ := Part.dom_iff_mem.mp hdom
    exact (Part.mem_assert_iff.mp hmem).1 hR_xn
  · intro hndom
    by_contra hnot
    apply hndom
    exact Part.dom_iff_mem.mpr ⟨0, Part.mem_assert_iff.mpr ⟨hnot, Part.mem_some_iff.mpr rfl⟩⟩

theorem not_haltingCode_pi01_complete : IsPi01Complete (fun n : ℕ => ¬ HaltingCode n) := by
  have hpi01 : IsPi01 (fun n : ℕ => ¬ HaltingCode n) := by
    refine ⟨fun n k => (Nat.Partrec.Code.evaln k (ofNat Nat.Partrec.Code n) 0).isNone = true,
      ?_, fun n => ?_⟩
    · have hevaln : Primrec (fun p : ℕ × ℕ =>
          Nat.Partrec.Code.evaln p.2 (ofNat Nat.Partrec.Code p.1) 0) :=
        Nat.Partrec.Code.primrec_evaln.comp <|
          Primrec.pair (Primrec.pair Primrec.snd ((Primrec.ofNat Nat.Partrec.Code).comp Primrec.fst))
            (Primrec.const 0)
      have hisNone : Primrec (fun p : ℕ × ℕ =>
          (Nat.Partrec.Code.evaln p.2 (ofNat Nat.Partrec.Code p.1) 0).isNone) :=
        (Primrec.not.comp (Primrec.option_isSome.comp hevaln)).of_eq fun p => by
          cases Nat.Partrec.Code.evaln p.2 (ofNat Nat.Partrec.Code p.1) 0 <;> rfl
      exact (Primrec.eq.comp hisNone (Primrec.const true)).computablePred
    · constructor
      · intro hnhalt k
        cases he : Nat.Partrec.Code.evaln k (ofNat Nat.Partrec.Code n) 0 with
        | none => rfl
        | some x =>
          exfalso
          exact hnhalt (Part.dom_iff_mem.mpr ⟨x, Nat.Partrec.Code.evaln_sound he⟩)
      · intro hall hdom
        obtain ⟨x, hx⟩ := Part.dom_iff_mem.mp hdom
        obtain ⟨k, hk⟩ := Nat.Partrec.Code.evaln_complete.mp hx
        have hnone := hall k
        dsimp only at hnone
        rw [hk] at hnone
        simp at hnone
  refine ⟨hpi01, fun {β} _ Q hQ => ?_⟩
  rcases hQ with ⟨R, ⟨decR, hdecR⟩, hQ_iff⟩
  have hdec_iff : ∀ x k, @decide (R x k) (decR (x, k)) = true ↔ R x k :=
    fun x k => (@decide_eq_true_eq (R x k) (decR (x, k))).to_iff
  let f : β × ℕ →. ℕ := fun p =>
    Nat.rfind (fun k => Part.some (!@decide (R p.1 k) (decR (p.1, k))))
  have hf : Partrec f := by
    refine Partrec.rfind ?_
    exact (Primrec.not.to_comp.comp (hdecR.comp (Computable.pair (Computable.fst.comp Computable.fst)
      Computable.snd))).partrec.of_eq fun _ => rfl
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp hf
  refine ⟨fun x => encode (Nat.Partrec.Code.curry c (encode x)),
    Computable.encode.comp
      (Nat.Partrec.Code.primrec₂_curry.to_comp.comp (Computable.const c) Computable.encode), ?_⟩
  intro x
  rw [hQ_iff x]
  dsimp only [HaltingCode]
  rw [ofNat_encode, Nat.Partrec.Code.eval_curry, hc]
  have hdec : decode (α := β × ℕ) (Nat.pair (encode x) 0) = some (x, 0) := by
    simp [decode_prod_val, encodek]
  simp only [hdec, Part.coe_some, Part.bind_some, f]
  have hdom_iff : (Part.map encode (Nat.rfind (fun k => Part.some (!@decide (R x k) (decR (x, k)))))).Dom ↔
      ∃ k, ¬ R x k := by
    have hmap : (Part.map encode (Nat.rfind (fun k => Part.some (!@decide (R x k) (decR (x, k)))))).Dom ↔
        (Nat.rfind (fun k => Part.some (!@decide (R x k) (decR (x, k)))) : Part ℕ).Dom := by
      rw [Part.dom_iff_mem, Part.dom_iff_mem]
      simp [Part.mem_map_iff]
    rw [hmap]
    have hr := @Nat.rfind_dom (fun k => Part.some (!@decide (R x k) (decR (x, k))))
    change (Nat.rfind (fun k => Part.some (!@decide (R x k) (decR (x, k)))) : Part ℕ).Dom ↔ ∃ k, ¬ R x k
    rw [hr]
    constructor
    · rintro ⟨k, hk, _⟩
      exact ⟨k, fun hR => by
        have hmem : true ∈ Part.some (!@decide (R x k) (decR (x, k))) := hk
        rw [Part.mem_some_iff, (hdec_iff x k).mpr hR] at hmem
        simp at hmem⟩
    · rintro ⟨k, hk⟩
      refine ⟨k, ?_, fun _ => trivial⟩
      rw [Part.mem_some_iff]
      simp [((hdec_iff x k).not).mpr hk]
  rw [hdom_iff, not_exists]
  exact forall_congr' fun k => not_not.symm

theorem not_computablePred_emptyCodeDomain : ¬ ComputablePred EmptyCodeDomain := by
  intro hcomp
  have hred : (fun n : ℕ => ¬ HaltingCode n) ≤₀ EmptyCodeDomain :=
    emptyCodeDomain_pi01_complete.2 (fun n => ¬ HaltingCode n) not_haltingCode_pi01_complete.1
  have hnh : ComputablePred (fun n : ℕ => ¬ HaltingCode n) :=
    ComputablePred.computable_of_manyOneReducible hred hcomp
  exact not_computablePred_haltingCode (by simpa using hnh.not)

end Pi01Hierarchy

/-! ### 2. General `FiniteTapeMachine` Contraction Lemmas -/

section FTMContractLemmas

private lemma det_one_sub_mul_comm_ftm {K : Type*} [Field K] {r : ℕ}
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

lemma FiniteTapeMachine.toWRS_contract_isSimpleCycle {Alph Q : Type} [Fintype Alph] [Fintype Q]
    [DecidableEq Alph] [DecidableEq Q] {K : Type*} [Field K] {r : ℕ}
    (M : FiniteTapeMachine Alph Q K r) {edges : List (List Alph × FTMRuleIdx M × List Alph)}
    (hedges : M.toWRS.IsSimpleCycle edges) :
    M.IsSimpleCycle (M.contractCycle edges) := by
  refine ⟨M.toWRS_contract_isCycle hedges.1, ?_⟩
  have hnod : (edges.map M.toWRS.source).Nodup := hedges.2
  let fOpt : (List Alph × FTMRuleIdx M × List Alph) → Option (FTMCfg Alph Q) := fun e =>
    match e.2.1 with
    | Sum.inl ⟨(q, β), _⟩ => some ⟨e.1, q, β :: e.2.2⟩
    | Sum.inr _ => none
  have haux : ∀ l : List (List Alph × FTMRuleIdx M × List Alph),
      (l.map M.toWRS.source).Nodup → (l.filterMap fOpt).Nodup := by
    intro l hl
    induction l with
    | nil => simp
    | cons e es ih =>
      rw [List.map_cons, List.nodup_cons] at hl
      have ih' := ih hl.2
      dsimp only [List.filterMap_cons]
      cases hf : fOpt e with
      | none => exact ih'
      | some c =>
        rw [List.nodup_cons]
        refine ⟨?_, ih'⟩
        intro hc_mem
        rw [List.mem_filterMap] at hc_mem
        rcases hc_mem with ⟨e', he', hfe'⟩
        apply hl.1
        have heq_src : M.toWRS.source e' = M.toWRS.source e := by
          rcases e with ⟨u₁, ρ₁, v₁⟩
          rcases e' with ⟨u₂, ρ₂, v₂⟩
          rcases ρ₁ with ⟨⟨q₁, β₁⟩, h₁⟩ | ⟨q₁, α₁⟩ <;>
            rcases ρ₂ with ⟨⟨q₂, β₂⟩, h₂⟩ | ⟨q₂, α₂⟩ <;>
            simp [fOpt] at hf hfe'
          subst hf
          simp [FTMCfg.mk.injEq, List.cons.injEq] at hfe'
          rcases hfe' with ⟨hu, rfl, hβ, hv⟩
          simp [FiniteTapeMachine.toWRS, WeightedRewriteSystem.source, hu, hβ, hv]
        rw [← heq_src]
        exact List.mem_map_of_mem he'
  exact haux edges hnod

private lemma contractCycle_rotate_one_of_inr {Alph Q : Type} [Fintype Alph] [Fintype Q]
    [DecidableEq Alph] [DecidableEq Q] {K : Type*} [Field K] {r : ℕ}
    (M : FiniteTapeMachine Alph Q K r) (e₀ : List Alph × FTMRuleIdx M × List Alph)
    (rest : List (List Alph × FTMRuleIdx M × List Alph))
    (hinr : ∃ p, e₀.2.1 = Sum.inr p) :
    M.contractCycle ((e₀ :: rest).rotate 1) = M.contractCycle (e₀ :: rest) := by
  rcases hinr with ⟨p, hp⟩
  simp [List.rotate_cons_succ, FiniteTapeMachine.contractCycle, hp]

private lemma wrs_cycleProduct_rotate_one_det_zero_iff {K Alph Z RuleIdx : Type*} [Field K]
    {r : ℕ} (W : WeightedRewriteSystem K Alph Z RuleIdx r)
    (e₀ : List Alph × RuleIdx × List Alph) (rest : List (List Alph × RuleIdx × List Alph)) :
    (1 - W.cycleProduct (((e₀ :: rest).rotate 1).map fun e => e.2.1)).det = 0 ↔
      (1 - W.cycleProduct ((e₀ :: rest).map fun e => e.2.1)).det = 0 := by
  have hfold_cons : ∀ (l : List RuleIdx) (acc : Matrix (Fin r) (Fin r) K),
      l.foldl (fun x ρ => W.weight ρ * x) acc =
        l.foldl (fun x ρ => W.weight ρ * x) 1 * acc := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons b bs ih =>
      intro acc
      simp only [List.foldl_cons, mul_one]
      rw [ih (W.weight b * acc), ih (W.weight b), Matrix.mul_assoc]
  have h1 : W.cycleProduct ((e₀ :: rest).map fun e => e.2.1) =
      W.cycleProduct (rest.map fun e => e.2.1) * W.weight e₀.2.1 := by
    simp only [WeightedRewriteSystem.cycleProduct, List.map_cons, List.foldl_cons, mul_one]
    exact hfold_cons (rest.map fun e => e.2.1) (W.weight e₀.2.1)
  have h2 : W.cycleProduct (((e₀ :: rest).rotate 1).map fun e => e.2.1) =
      W.weight e₀.2.1 * W.cycleProduct (rest.map fun e => e.2.1) := by
    simp only [List.rotate_cons_succ, List.rotate_zero, WeightedRewriteSystem.cycleProduct,
      List.map_append, List.map_singleton, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rw [h1, h2]
  exact det_one_sub_mul_comm_ftm (W.weight e₀.2.1) (W.cycleProduct (rest.map fun e => e.2.1))
    (W.weight_invertible e₀.2.1)

lemma FiniteTapeMachine.toWRS_contract_det_zero_iff {Alph Q : Type} [Fintype Alph] [Fintype Q]
    [DecidableEq Alph] [DecidableEq Q] {K : Type*} [Field K] {r : ℕ}
    (M : FiniteTapeMachine Alph Q K r) {edges : List (List Alph × FTMRuleIdx M × List Alph)}
    (hedges : M.toWRS.IsSimpleCycle edges) :
    (1 - M.toWRS.cycleProduct (edges.map fun e => e.2.1)).det = 0 ↔
      (1 - M.cycleProduct (M.contractCycle edges)).det = 0 := by
  have hprod_of_head_inl : ∀ es : List (List Alph × FTMRuleIdx M × List Alph),
      M.toWRS.IsCycle es → (hne : es ≠ []) → (∃ p, (es.head hne).2.1 = Sum.inl p) →
      M.toWRS.cycleProduct (es.map fun e => e.2.1) = M.cycleProduct (M.contractCycle es) := by
    intro es hes hne hhead
    have hlink := (isCycle_getElem_pub hes).1
    have hwrap := (isCycle_getElem_pub hes).2 hne
    have haux : ∀ (n : ℕ) (l : List (List Alph × FTMRuleIdx M × List Alph))
        (e_next : List Alph × FTMRuleIdx M × List Alph)
        (acc : Matrix (Fin r) (Fin r) K),
        l.length ≤ n → (hl_ne : l ≠ []) →
        (∃ p, (l.head hl_ne).2.1 = Sum.inl p) →
        (∃ p, e_next.2.1 = Sum.inl p) →
        (∀ t (ht : t + 1 < l.length), M.toWRS.target l[t] = M.toWRS.source l[t + 1]) →
        M.toWRS.target (l.getLast hl_ne) = M.toWRS.source e_next →
        (l.map fun e => e.2.1).foldl (fun a ρ => M.toWRS.weight ρ * a) acc =
          (M.contractCycle l).foldl (fun a c => M.cfgWeight c * a) acc := by
      intro n
      induction n with
      | zero =>
        intro l _ _ hle hl_ne
        have := List.length_pos_of_ne_nil hl_ne
        omega
      | succ n ih =>
        intro l e_next acc hle hl_ne ⟨⟨⟨q₁, β₁⟩, h₁⟩, hl_hd⟩ ⟨p_next, hnext⟩ hlinks hlast
        rcases l with _ | ⟨e₁, l'⟩
        · exact (hl_ne rfl).elim
        · simp only [List.head_cons] at hl_hd
          have hw1 : M.toWRS.weight e₁.2.1 = M.cfgWeight ⟨e₁.1, q₁, β₁ :: e₁.2.2⟩ := by
            simp [FiniteTapeMachine.toWRS, FiniteTapeMachine.cfgWeight, hl_hd]
          rcases l' with _ | ⟨e₂, l''⟩
          · simp only [FiniteTapeMachine.contractCycle, List.filterMap_cons, hl_hd,
              List.filterMap_nil, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]
            rw [hl_hd] at hw1
            rw [hw1]
          · rcases e₂ with ⟨u₂, ρ₂, v₂⟩
            rcases ρ₂ with p₂ | ⟨q', α⟩
            · have hcons : M.contractCycle (e₁ :: (u₂, Sum.inl p₂, v₂) :: l'') =
                  ⟨e₁.1, q₁, β₁ :: e₁.2.2⟩ :: M.contractCycle ((u₂, Sum.inl p₂, v₂) :: l'') := by
                simp [FiniteTapeMachine.contractCycle, hl_hd]
              rw [hcons, List.map_cons, List.foldl_cons, List.foldl_cons, hw1]
              exact ih ((u₂, Sum.inl p₂, v₂) :: l'') e_next _
                (by simp only [List.length_cons] at hle ⊢; omega)
                (List.cons_ne_nil _ _) ⟨p₂, rfl⟩ ⟨p_next, hnext⟩
                (fun t ht => by
                  have hlt' : t + 1 + 1 < (e₁ :: (u₂, Sum.inl p₂, v₂) :: l'').length := by
                    simp only [List.length_cons] at ht ⊢; omega
                  simpa [List.getElem_cons_succ] using hlinks (t + 1) hlt')
                (by simpa using hlast)
            · have hw2 : M.toWRS.weight (u₂, Sum.inr (q', α), v₂).2.1 = 1 := rfl
              rcases l'' with _ | ⟨e₃, l'''⟩
              · have hcons : M.contractCycle [e₁, (u₂, Sum.inr (q', α), v₂)] =
                    [⟨e₁.1, q₁, β₁ :: e₁.2.2⟩] := by
                  simp [FiniteTapeMachine.contractCycle, hl_hd]
                rw [hcons, List.map_cons, List.map_cons, List.map_nil,
                  List.foldl_cons, List.foldl_cons, List.foldl_nil,
                  List.foldl_cons, List.foldl_nil, hw1, hw2, one_mul]
              · have h12 : M.toWRS.target (u₂, Sum.inr (q', α), v₂) = M.toWRS.source e₃ := by
                  have h := hlinks 1 (by simp)
                  simpa using h
                have he3_inl : ∃ p₃, e₃.2.1 = Sum.inl p₃ := by
                  rcases e₃ with ⟨u₃, ρ₃, v₃⟩
                  rcases ρ₃ with p₃ | p₃
                  · exact ⟨p₃, rfl⟩
                  · simp [FiniteTapeMachine.toWRS, WeightedRewriteSystem.target,
                      WeightedRewriteSystem.source] at h12
                have hcons : M.contractCycle (e₁ :: (u₂, Sum.inr (q', α), v₂) :: e₃ :: l''') =
                    ⟨e₁.1, q₁, β₁ :: e₁.2.2⟩ :: M.contractCycle (e₃ :: l''') := by
                  simp [FiniteTapeMachine.contractCycle, hl_hd]
                rw [hcons, List.map_cons, List.map_cons, List.foldl_cons, List.foldl_cons,
                  List.foldl_cons, hw1, hw2, one_mul]
                exact ih (e₃ :: l''') e_next _
                  (by simp only [List.length_cons] at hle ⊢; omega)
                  (List.cons_ne_nil _ _) he3_inl ⟨p_next, hnext⟩
                  (fun t ht => by
                    have hlt' : t + 2 + 1 <
                        (e₁ :: (u₂, Sum.inr (q', α), v₂) :: e₃ :: l''').length := by
                      simp only [List.length_cons] at ht ⊢; omega
                    simpa [List.getElem_cons_succ] using hlinks (t + 2) hlt')
                  (by simpa using hlast)
    exact haux es.length es (es.head hne) 1 le_rfl hne hhead hhead hlink
      (by simpa [List.getLast_eq_getElem, List.head_eq_getElem] using hwrap)
  rcases hedges.1 with ⟨hne, _⟩
  rcases edges with _ | ⟨e₀, rest⟩
  · exact (hne rfl).elim
  · rcases h0 : e₀.2.1 with p₀ | ⟨q₀, α₀⟩
    · rw [hprod_of_head_inl (e₀ :: rest) hedges.1 hne ⟨p₀, by simp [h0]⟩]
    · have hrot_cyc : M.toWRS.IsCycle ((e₀ :: rest).rotate 1) := isCycle_rotate hedges.1 1
      have hrot_ne : (e₀ :: rest).rotate 1 ≠ [] := hrot_cyc.1
      have hrot_head : ∃ p, (((e₀ :: rest).rotate 1).head hrot_ne).2.1 = Sum.inl p := by
        have hstep0 : M.toWRS.target e₀ =
            M.toWRS.source (((e₀ :: rest).rotate 1).head hrot_ne) := by
          rcases rest with _ | ⟨e₁, rest'⟩
          · have hwrap := (isCycle_getElem_pub hedges.1).2 hne
            simp only [List.length_singleton, Nat.sub_self, List.getElem_cons_zero] at hwrap
            simpa [List.rotate_singleton] using hwrap
          · have hlink0 := (isCycle_getElem_pub hedges.1).1 0 (by simp)
            simpa [List.rotate_cons_succ] using hlink0
        rcases h1 : (((e₀ :: rest).rotate 1).head hrot_ne).2.1 with p₁ | p₁
        · exact ⟨p₁, rfl⟩
        · exfalso
          simp only [List.rotate_cons_succ, List.rotate_zero] at h1
          simp [FiniteTapeMachine.toWRS, WeightedRewriteSystem.target,
            WeightedRewriteSystem.source, h0, h1] at hstep0
      rw [← wrs_cycleProduct_rotate_one_det_zero_iff M.toWRS e₀ rest,
        hprod_of_head_inl _ hrot_cyc hrot_ne hrot_head,
        contractCycle_rotate_one_of_inr M e₀ rest ⟨_, h0⟩]

end FTMContractLemmas

/-! ### 3. Reusable Appendix B Clocked Finite-Tape Verifier -/

section ClockedVerifier

inductive ClockLabel (Digit : Type) : Type where
  | indexDigit (d : Digit)
  | sepHash
  | tally1
  | bang
  | pad
  deriving DecidableEq

def clockLabelEquiv {Digit : Type} :
    ClockLabel Digit ≃ Digit ⊕ Unit ⊕ Unit ⊕ Unit ⊕ Unit where
  toFun
    | .indexDigit d => Sum.inl d
    | .sepHash => Sum.inr (Sum.inl ())
    | .tally1 => Sum.inr (Sum.inr (Sum.inl ()))
    | .bang => Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))
    | .pad => Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))
  invFun
    | Sum.inl d => .indexDigit d
    | Sum.inr (Sum.inl ()) => .sepHash
    | Sum.inr (Sum.inr (Sum.inl ())) => .tally1
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))) => .bang
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))) => .pad
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with _ | _ | _ | _ | _ <;> rfl

instance instFintypeClockLabel {Digit : Type} [Fintype Digit] : Fintype (ClockLabel Digit) :=
  Fintype.ofEquiv _ clockLabelEquiv.symm

def ClockLabel.initWork {Digit : Type} (M : OneSidedTM (Option Digit)) :
    ClockLabel Digit → M.Γ
  | .indexDigit d => M.embed (some d)
  | .sepHash => M.embed none
  | .tally1 => M.embed none
  | .bang => M.blank
  | .pad => M.blank

def clockInputWord {Digit : Type} (w_e : List Digit) (n : ℕ) : List (Option Digit) :=
  w_e.map some ++ List.replicate (n + 1) none

def canonClockLabels {Digit : Type} (w_e : List Digit) (n p : ℕ) : List (ClockLabel Digit) :=
  w_e.map .indexDigit ++ [.sepHash] ++ List.replicate n .tally1 ++ [.bang] ++ List.replicate p .pad

lemma canonClockLabels_length {Digit : Type} (w_e : List Digit) (n p : ℕ) :
    (canonClockLabels w_e n p).length = w_e.length + n + 2 + p := by
  simp only [canonClockLabels, List.length_append, List.length_map, List.length_singleton,
    List.length_replicate]
  omega

lemma canonClockLabels_initWork {Digit : Type} (M : OneSidedTM (Option Digit))
    (w_e : List Digit) (n p i : ℕ) (hi : i < (canonClockLabels w_e n p).length) :
    ((canonClockLabels w_e n p)[i]'hi).initWork M =
      M.initTape (clockInputWord w_e n) i := by
  have hi' : i < w_e.length + n + 2 + p := by rwa [canonClockLabels_length] at hi
  simp only [OneSidedTM.initTape]
  split_ifs with h_in
  · have h_in' : i < w_e.length + (n + 1) := by
      simpa [clockInputWord, List.length_append, List.length_map, List.length_replicate] using h_in
    by_cases h1 : i < w_e.length
    · have hget : (canonClockLabels w_e n p)[i]'hi = .indexDigit w_e[i] := by
        simp only [canonClockLabels, List.append_assoc]
        rw [List.getElem_append_left (by simp [h1]), List.getElem_map]
      have hget_in : (clockInputWord w_e n)[i]'h_in = some w_e[i] := by
        simp only [clockInputWord]
        rw [List.getElem_append_left (by simp [h1]), List.getElem_map]
      rw [hget, hget_in]; rfl
    · by_cases h2 : i = w_e.length
      · subst h2
        have hget : (canonClockLabels w_e n p)[w_e.length]'hi = .sepHash := by
          simp only [canonClockLabels, List.append_assoc]
          rw [List.getElem_append_right (by simp)]
          simp
        have hget_in : (clockInputWord w_e n)[w_e.length]'h_in = none := by
          simp only [clockInputWord]
          rw [List.getElem_append_right (by simp)]
          simp
        rw [hget, hget_in]; rfl
      · have h3 : i < w_e.length + 1 + n := by omega
        have hget : (canonClockLabels w_e n p)[i]'hi = .tally1 := by
          simp only [canonClockLabels, List.append_assoc]
          rw [List.getElem_append_right (by simp only [List.length_map]; omega)]
          obtain ⟨k, hk⟩ : ∃ k, i - (w_e.map (ClockLabel.indexDigit : Digit → ClockLabel Digit)).length = k + 1 :=
            ⟨i - w_e.length - 1, by simp only [List.length_map]; omega⟩
          simp only [List.singleton_append, hk, List.getElem_cons_succ]
          simp only [List.length_map] at hk
          rw [List.getElem_append_left (by simp only [List.length_replicate]; omega)]
          simp
        have hget_in : (clockInputWord w_e n)[i]'h_in = none := by
          simp only [clockInputWord]
          rw [List.getElem_append_right (by simp only [List.length_map]; omega)]
          simp
        rw [hget, hget_in]; rfl
  · have h_in' : w_e.length + (n + 1) ≤ i := by
      simp only [clockInputWord, List.length_append, List.length_map, List.length_replicate] at h_in
      omega
    by_cases h4 : i = w_e.length + 1 + n
    · subst h4
      have hsub : w_e.length + 1 + n -
          (w_e.map (ClockLabel.indexDigit : Digit → ClockLabel Digit)).length = n + 1 := by
        rw [List.length_map]; omega
      have hget : (canonClockLabels w_e n p)[w_e.length + 1 + n]'hi = .bang := by
        simp only [canonClockLabels, List.append_assoc]
        rw [List.getElem_append_right (by simp only [List.length_map]; omega)]
        simp only [List.singleton_append, hsub, List.getElem_cons_succ]
        rw [List.getElem_append_right (by simp only [List.length_replicate]; omega)]
        simp
      rw [hget]; rfl
    · have hget : (canonClockLabels w_e n p)[i]'hi = .pad := by
        simp only [canonClockLabels, List.append_assoc]
        rw [List.getElem_append_right (by simp only [List.length_map]; omega)]
        obtain ⟨k, hk⟩ : ∃ k, i - (w_e.map (ClockLabel.indexDigit : Digit → ClockLabel Digit)).length = k + 1 :=
          ⟨i - w_e.length - 1, by simp only [List.length_map]; omega⟩
        simp only [List.singleton_append, hk, List.getElem_cons_succ]
        simp only [List.length_map] at hk
        have hk_ge : (List.replicate n (ClockLabel.tally1 : ClockLabel Digit)).length ≤ k := by
          simp only [List.length_replicate]
          omega
        rw [List.getElem_append_right hk_ge]
        obtain ⟨m, hm⟩ : ∃ m, k - (List.replicate n (ClockLabel.tally1 : ClockLabel Digit)).length = m + 1 :=
          ⟨k - n - 1, by simp only [List.length_replicate] at hk_ge ⊢; omega⟩
        simp only [hm]
        simp
      rw [hget]; rfl

structure ClockCell (Digit Γ : Type) : Type where
  label : ClockLabel Digit
  work : Γ
  hasHead : Bool
  clock : Bool
  deriving DecidableEq

def clockCellEquiv {Digit Γ : Type} :
    ClockCell Digit Γ ≃ ClockLabel Digit × Γ × Bool × Bool where
  toFun c := (c.label, c.work, c.hasHead, c.clock)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩
  left_inv c := by cases c; rfl
  right_inv p := by rcases p with ⟨_, _, _, _⟩; rfl

instance instFintypeClockCell {Digit Γ : Type} [Fintype Digit] [Fintype Γ] :
    Fintype (ClockCell Digit Γ) :=
  Fintype.ofEquiv _ clockCellEquiv.symm

inductive ClockAlph (Digit Γ : Type) : Type where
  | L
  | R
  | cell (c : ClockCell Digit Γ)
  deriving DecidableEq

def clockAlphEquiv {Digit Γ : Type} :
    ClockAlph Digit Γ ≃ Unit ⊕ Unit ⊕ ClockCell Digit Γ where
  toFun
    | .L => Sum.inl ()
    | .R => Sum.inr (Sum.inl ())
    | .cell c => Sum.inr (Sum.inr c)
  invFun
    | Sum.inl () => .L
    | Sum.inr (Sum.inl ()) => .R
    | Sum.inr (Sum.inr c) => .cell c
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with _ | _ | _ <;> rfl

instance instFintypeClockAlph {Digit Γ : Type} [Fintype Digit] [Fintype Γ] :
    Fintype (ClockAlph Digit Γ) :=
  Fintype.ofEquiv _ clockAlphEquiv.symm

inductive ClockState (Q : Type) : Type where
  | start
  | valIndex (isFirst : Bool)
  | valTally
  | valPad
  | valRewind
  | clockSeek (q : Q)
  | clockRewind (q : Q)
  | headSeek (q : Q) (isZero : Bool)
  | placeHeadRight (q' : Q)
  | placeHeadLeft (q' : Q)
  | simRewind (q : Q)
  | resetScan (isFirst : Bool)
  | resetRewind
  deriving DecidableEq

def clockStateEquiv {Q : Type} :
    ClockState Q ≃
      Unit ⊕ Bool ⊕ Unit ⊕ Unit ⊕ Unit ⊕ Q ⊕ Q ⊕ (Q × Bool) ⊕ Q ⊕ Q ⊕ Q ⊕ Bool ⊕ Unit where
  toFun
    | .start => Sum.inl ()
    | .valIndex b => Sum.inr (Sum.inl b)
    | .valTally => Sum.inr (Sum.inr (Sum.inl ()))
    | .valPad => Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))
    | .valRewind => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))
    | .clockSeek q => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl q)))))
    | .clockRewind q => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl q))))))
    | .headSeek q b => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (q, b))))))))
    | .placeHeadRight q => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl q))))))))
    | .placeHeadLeft q => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl q)))))))))
    | .simRewind q => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl q))))))))))
    | .resetScan b => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl b)))))))))))
    | .resetRewind => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))))))))))
  invFun
    | Sum.inl () => .start
    | Sum.inr (Sum.inl b) => .valIndex b
    | Sum.inr (Sum.inr (Sum.inl ())) => .valTally
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))) => .valPad
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))) => .valRewind
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl q))))) => .clockSeek q
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl q)))))) => .clockRewind q
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (q, b)))))))) => .headSeek q b
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl q)))))))) => .placeHeadRight q
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl q))))))))) => .placeHeadLeft q
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl q)))))))))) => .simRewind q
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl b))))))))))) => .resetScan b
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))))) => .resetRewind
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with _ | _ | _ | _ | _ | _ | _ | ⟨_, _⟩ | _ | _ | _ | _ | _ <;> rfl

instance instFintypeClockState {Q : Type} [Fintype Q] : Fintype (ClockState Q) :=
  Fintype.ofEquiv _ clockStateEquiv.symm

def clockedStep {Digit : Type} [DecidableEq Digit] (M : OneSidedTM (Option Digit))
    (q : ClockState M.State) (a : ClockAlph Digit M.Γ) :
    Option (ClockState M.State × ClockAlph Digit M.Γ × TMDir) :=
  match q, a with
  | .start, .L => some (.valIndex true, .L, .right)
  | .valIndex isFirst, .cell c =>
    if c.work = c.label.initWork M ∧ c.hasHead = isFirst ∧ c.clock = false then
      match c.label with
      | .indexDigit _ => some (.valIndex false, .cell c, .right)
      | .sepHash => some (.valTally, .cell c, .right)
      | _ => none
    else none
  | .valTally, .cell c =>
    if c.work = c.label.initWork M ∧ c.hasHead = false ∧ c.clock = false then
      match c.label with
      | .tally1 => some (.valTally, .cell c, .right)
      | .bang => some (.valPad, .cell c, .right)
      | _ => none
    else none
  | .valPad, .cell c =>
    if c.work = c.label.initWork M ∧ c.hasHead = false ∧ c.clock = false ∧ c.label = .pad then
      some (.valPad, .cell c, .right)
    else none
  | .valPad, .R => some (.valRewind, .R, .left)
  | .valRewind, .cell c => some (.valRewind, .cell c, .left)
  | .valRewind, .L =>
    some (if M.start = M.accept then .resetScan true else .clockSeek M.start, .L, .right)
  | .clockSeek q₀, .cell c =>
    if c.clock = false then
      some (.clockRewind q₀, .cell { c with clock := true }, .left)
    else
      some (.clockSeek q₀, .cell c, .right)
  | .clockRewind q₀, .cell c => some (.clockRewind q₀, .cell c, .left)
  | .clockRewind q₀, .L => some (.headSeek q₀ true, .L, .right)
  | .headSeek q₀ isZero, .cell c =>
    if c.hasHead = false then
      some (.headSeek q₀ false, .cell c, .right)
    else
      match M.step q₀ isZero c.work with
      | none => none
      | some (q', a', .stay) =>
        some (.simRewind q', .cell { c with work := a', hasHead := true }, .left)
      | some (q', a', .right) =>
        some (.placeHeadRight q', .cell { c with work := a', hasHead := false }, .right)
      | some (q', a', .left) =>
        if isZero then none
        else some (.placeHeadLeft q', .cell { c with work := a', hasHead := false }, .left)
  | .placeHeadRight q', .cell c =>
    some (.simRewind q', .cell { c with hasHead := true }, .left)
  | .placeHeadLeft q', .cell c =>
    some (.simRewind q', .cell { c with hasHead := true }, .left)
  | .simRewind q₀, .cell c => some (.simRewind q₀, .cell c, .left)
  | .simRewind q₀, .L =>
    some (if q₀ = M.accept then .resetScan true else .clockSeek q₀, .L, .right)
  | .resetScan isFirst, .cell c =>
    some (.resetScan false,
      .cell ⟨c.label, c.label.initWork M, isFirst, false⟩, .right)
  | .resetScan _, .R => some (.resetRewind, .R, .left)
  | .resetRewind, .cell c => some (.resetRewind, .cell c, .left)
  | .resetRewind, .L => some (.start, .L, .stay)
  | _, _ => none

def clockedWeight {Digit Q Γ : Type} {K : Type*} [Field K] {r : ℕ}
    (idxWeight : Digit → Matrix (Fin r) (Fin r) K)
    (closeWeight : Matrix (Fin r) (Fin r) K)
    (q : ClockState Q) (a : ClockAlph Digit Γ) : Matrix (Fin r) (Fin r) K :=
  match q, a with
  | .valIndex _, .cell c =>
    match c.label with
    | .indexDigit d => idxWeight d
    | _ => 1
  | .resetRewind, .L => closeWeight
  | _, _ => 1

def clockedVerifier {Digit : Type} [Fintype Digit] [DecidableEq Digit]
    (M : OneSidedTM (Option Digit))
    {K : Type*} [Field K] {r : ℕ}
    (idxWeight : Digit → Matrix (Fin r) (Fin r) K)
    (h_idx_inv : ∀ d, IsUnit (idxWeight d).det)
    (closeWeight : Matrix (Fin r) (Fin r) K)
    (h_close_inv : IsUnit closeWeight.det) :
    FiniteTapeMachine (ClockAlph Digit M.Γ) (ClockState M.State) K r where
  step := clockedStep M
  weight := clockedWeight idxWeight closeWeight
  weight_inv q a := by
    cases q <;> cases a <;> simp [clockedWeight]
    · rename_i isFirst c
      cases c.label with
      | indexDigit d => simpa using h_idx_inv d
      | sepHash | tally1 | bang | pad => simp
    · simpa using h_close_inv

private lemma clockedVerifier_stepCfg_cons {Digit : Type} [Fintype Digit] [DecidableEq Digit]
    (M : OneSidedTM (Option Digit)) {K : Type*} [Field K] {r : ℕ}
    (idxWeight : Digit → Matrix (Fin r) (Fin r) K) (h_idx_inv : ∀ d, IsUnit (idxWeight d).det)
    (closeWeight : Matrix (Fin r) (Fin r) K) (h_close_inv : IsUnit closeWeight.det)
    (u : List (ClockAlph Digit M.Γ)) (q : ClockState M.State) (β : ClockAlph Digit M.Γ)
    (v : List (ClockAlph Digit M.Γ)) :
    (clockedVerifier M idxWeight h_idx_inv closeWeight h_close_inv).stepCfg ⟨u, q, β :: v⟩ =
      match clockedStep M q β with
      | none => none
      | some (q', β', .left) =>
        if h : u = [] then none else some ⟨u.dropLast, q', u.getLast h :: β' :: v⟩
      | some (q', β', .right) => some ⟨u ++ [β'], q', v⟩
      | some (q', β', .stay) => some ⟨u, q', β' :: v⟩ := by
  simp only [clockedVerifier, FiniteTapeMachine.stepCfg]
  cases hs : clockedStep M q β with
  | none => rfl
  | some val => rcases val with ⟨q', β', dir⟩; cases dir <;> rfl

lemma clockedVerifier_outdegLeOne {Digit : Type} [Fintype Digit] [DecidableEq Digit]
    (M : OneSidedTM (Option Digit)) {K : Type*} [Field K] {r : ℕ}
    (idxWeight : Digit → Matrix (Fin r) (Fin r) K) (h_idx_inv : ∀ d, IsUnit (idxWeight d).det)
    (closeWeight : Matrix (Fin r) (Fin r) K) (h_close_inv : IsUnit closeWeight.det) :
    (clockedVerifier M idxWeight h_idx_inv closeWeight h_close_inv).toWRS.outdegLeOne :=
  (clockedVerifier M idxWeight h_idx_inv closeWeight h_close_inv).toWRS_outdegLeOne

private lemma clockedStep_stay_eq {Digit : Type} [DecidableEq Digit] (M : OneSidedTM (Option Digit))
    {q q' : ClockState M.State} {a a' : ClockAlph Digit M.Γ}
    (h : clockedStep M q a = some (q', a', .stay)) :
    q = .resetRewind ∧ a = .L ∧ q' = .start ∧ a' = .L := by
  cases q <;> cases a <;> simp only [clockedStep] at h
  all_goals try (cases h; done)
  · rename_i isFirst c
    split_ifs at h
    cases hx : c.label <;> simp only [hx] at h <;> cases h
  · rename_i c
    split_ifs at h
    cases hx : c.label <;> simp only [hx] at h <;> cases h
  · rename_i c
    split_ifs at h
    cases h
  · rename_i q₀ c
    split_ifs at h <;> cases h
  · rename_i q₀ isZero c
    by_cases hhead : c.hasHead = false <;> simp only [hhead, ↓reduceIte] at h
    · cases h
    · cases hs : M.step q₀ isZero c.work with
      | none => simp [hs] at h
      | some val =>
        rcases val with ⟨q₁, a₁, dir⟩
        simp only [hs] at h
        cases dir with
        | left =>
          simp only at h
          by_cases hiz : isZero = true <;> simp only [hiz, ↓reduceIte] at h <;> cases h
        | right => simp only at h; cases h
        | stay => simp only at h; cases h
  · cases h; exact ⟨rfl, rfl, rfl, rfl⟩

lemma clockedVerifier_oneCellAcyclic {Digit : Type} [Fintype Digit] [DecidableEq Digit]
    (M : OneSidedTM (Option Digit)) {K : Type*} [Field K] {r : ℕ}
    (idxWeight : Digit → Matrix (Fin r) (Fin r) K) (h_idx_inv : ∀ d, IsUnit (idxWeight d).det)
    (closeWeight : Matrix (Fin r) (Fin r) K) (h_close_inv : IsUnit closeWeight.det) :
    (clockedVerifier M idxWeight h_idx_inv closeWeight h_close_inv).toWRS.OneCellAcyclic := by
  apply (clockedVerifier M idxWeight h_idx_inv closeWeight h_close_inv).toWRS_oneCellAcyclic_of_no_stay_cycle
  rintro ⟨cs, hne, hchain⟩
  have hmem := List.forall_iff_forall_mem.mp hchain
  have hpos : 0 < cs.length := List.length_pos_of_ne_nil hne
  have hzip0 : 0 < (cs.zip (cs.tail ++ [cs.head hne])).length := by
    rw [List.length_zip, List.length_append, List.length_tail, List.length_singleton]; omega
  have hz0 := hmem _ (List.getElem_mem hzip0)
  rw [List.getElem_zip] at hz0
  rcases hz0 with ⟨q₁, β₁, hstay₀, heq₀⟩
  change clockedStep M (cs[0]).1 (cs[0]).2 = some (q₁, β₁, .stay) at hstay₀
  obtain ⟨_, _, hq₁, hβ₁⟩ := clockedStep_stay_eq M hstay₀
  have hcs1 : cs[1 % cs.length]'(Nat.mod_lt _ hpos) = (.start, .L) := by
    have h0_eq : (cs.tail ++ [cs.head hne])[0]'(by
        rw [List.length_append, List.length_tail, List.length_singleton]; omega) =
        cs[1 % cs.length]'(Nat.mod_lt _ hpos) := by
      by_cases hlt : 1 < cs.length
      · rw [List.getElem_append_left (by rw [List.length_tail]; omega), List.getElem_tail]
        simp [Nat.mod_eq_of_lt hlt]
      · have hlen1 : cs.length = 1 := by omega
        rw [List.getElem_append_right (by rw [List.length_tail, hlen1])]
        simp [List.length_tail, hlen1, List.head_eq_getElem]
    rw [← h0_eq]
    simpa [hq₁, hβ₁] using heq₀
  have hzip1 : 1 % cs.length < (cs.zip (cs.tail ++ [cs.head hne])).length := by
    rw [List.length_zip, List.length_append, List.length_tail, List.length_singleton]
    have := Nat.mod_lt 1 hpos; omega
  have hz1 := hmem _ (List.getElem_mem hzip1)
  rw [List.getElem_zip, hcs1] at hz1
  rcases hz1 with ⟨q₂, β₂, hstay₁, _⟩
  change clockedStep M .start .L = some (q₂, β₂, .stay) at hstay₁
  obtain ⟨habs, _⟩ := clockedStep_stay_eq M hstay₁
  cases habs

def clockedCloseRule {Digit : Type} [Fintype Digit] [DecidableEq Digit]
    (M : OneSidedTM (Option Digit)) {K : Type*} [Field K] {r : ℕ}
    (idxWeight : Digit → Matrix (Fin r) (Fin r) K) (h_idx_inv : ∀ d, IsUnit (idxWeight d).det)
    (closeWeight : Matrix (Fin r) (Fin r) K) (h_close_inv : IsUnit closeWeight.det) :
    FTMRuleIdx (clockedVerifier M idxWeight h_idx_inv closeWeight h_close_inv) :=
  Sum.inl ⟨(.resetRewind, .L), rfl⟩

def clockedHornerProd {Digit : Type} {K : Type*} [Field K] {r : ℕ}
    (idxWeight : Digit → Matrix (Fin r) (Fin r) K)
    (closeWeight : Matrix (Fin r) (Fin r) K) (w_e : List Digit) : Matrix (Fin r) (Fin r) K :=
  closeWeight * w_e.foldl (fun acc d => idxWeight d * acc) 1

def canonInitCells {Digit : Type} (M : OneSidedTM (Option Digit))
    (w_e : List Digit) (n p : ℕ) : List (ClockCell Digit M.Γ) :=
  let lbls := canonClockLabels w_e n p
  (List.range lbls.length).map fun i =>
    let lbl := lbls.getD i .pad
    ⟨lbl, lbl.initWork M, decide (i = 0), false⟩

lemma canonInitCells_length {Digit : Type} (M : OneSidedTM (Option Digit))
    (w_e : List Digit) (n p : ℕ) :
    (canonInitCells M w_e n p).length = w_e.length + n + 2 + p := by
  simp [canonInitCells, canonClockLabels_length]

lemma canonInitCells_getElem {Digit : Type} (M : OneSidedTM (Option Digit))
    (w_e : List Digit) (n p i : ℕ) (hi : i < (canonClockLabels w_e n p).length) :
    (canonInitCells M w_e n p)[i]'(by simpa [canonInitCells] using hi) =
      ⟨(canonClockLabels w_e n p)[i]'hi, ((canonClockLabels w_e n p)[i]'hi).initWork M,
        decide (i = 0), false⟩ := by
  simp [canonInitCells, List.getD_eq_getElem?_getD, hi]

/-! #### Soundness and Completeness of `clockedVerifier` -/

section ClockedCycleProof

private def clockAlphIsClockTrue {Digit Γ : Type} : ClockAlph Digit Γ → Bool
  | .cell c => c.clock
  | _ => false

private def clockCount {Digit Γ : Type} (l : List (ClockAlph Digit Γ)) : ℕ :=
  (l.map clockAlphIsClockTrue).count true

private lemma clockCount_append {Digit Γ : Type} (l₁ l₂ : List (ClockAlph Digit Γ)) :
    clockCount (l₁ ++ l₂) = clockCount l₁ + clockCount l₂ := by
  simp [clockCount, List.count_append]

private lemma clockCount_cons {Digit Γ : Type} (a : ClockAlph Digit Γ) (l : List (ClockAlph Digit Γ)) :
    clockCount (a :: l) = (if clockAlphIsClockTrue a then 1 else 0) + clockCount l := by
  simp [clockCount, List.count_cons, add_comm]

private lemma clockCount_append_singleton {Digit Γ : Type}
    (u : List (ClockAlph Digit Γ)) (a : ClockAlph Digit Γ) :
    clockCount (u ++ [a]) = clockCount u + (if clockAlphIsClockTrue a then 1 else 0) := by
  simp [clockCount, List.count_append, List.count_cons]

private lemma clockCount_dropLast_add_getLast {Digit Γ : Type}
    (u : List (ClockAlph Digit Γ)) (hu : u ≠ []) :
    clockCount u.dropLast + (if clockAlphIsClockTrue (u.getLast hu) then 1 else 0) = clockCount u := by
  conv_rhs => rw [← List.dropLast_append_getLast hu]
  simp [clockCount_append_singleton]

private lemma clockCount_cfg_eq {Digit Q Γ : Type} (c : FTMCfg (ClockAlph Digit Γ) Q) :
    clockCount c.tape = clockCount c.left + clockCount c.right :=
  clockCount_append c.left c.right

private def isResetState {Q : Type} : ClockState Q → Bool
  | .resetScan _ => true
  | .resetRewind => true
  | _ => false

private def phaseRank {Q : Type} : ClockState Q → ℕ
  | .start => 10
  | .valIndex _ => 9
  | .valTally => 8
  | .valPad => 7
  | .valRewind => 6
  | .clockRewind _ => 5
  | .headSeek _ _ => 4
  | .placeHeadRight _ => 3
  | .placeHeadLeft _ => 3
  | .simRewind _ => 2
  | .clockSeek _ => 1
  | .resetScan _ => 0
  | .resetRewind => 0

private def dirMeasure {Digit Q Γ : Type} (c : FTMCfg (ClockAlph Digit Γ) (ClockState Q)) : ℕ :=
  match c.state with
  | .valIndex _ | .valTally | .valPad | .headSeek _ _ | .clockSeek _ | .resetScan _ => c.right.length
  | .valRewind | .clockRewind _ | .simRewind _ | .resetRewind => c.left.length
  | _ => 0

private def nonResetPot {Digit Q Γ : Type} (c : FTMCfg (ClockAlph Digit Γ) (ClockState Q)) : ℕ :=
  phaseRank c.state * (c.tape.length + 1) + dirMeasure c

private lemma dirMeasure_le_tape {Digit Q Γ : Type}
    (c : FTMCfg (ClockAlph Digit Γ) (ClockState Q)) :
    dirMeasure c ≤ c.tape.length := by
  dsimp only [dirMeasure, FTMCfg.tape]
  rw [List.length_append]
  cases c.state <;> simp

private lemma stepCfg_tape_length {Alph Q : Type} [Fintype Alph] [Fintype Q]
    [DecidableEq Alph] [DecidableEq Q] {K : Type*} [Field K] {r : ℕ}
    (V : FiniteTapeMachine Alph Q K r) {c c' : FTMCfg Alph Q}
    (h : V.stepCfg c = some c') : c'.tape.length = c.tape.length := by
  rcases c with ⟨u, q, _ | ⟨β, v⟩⟩
  · simp [FiniteTapeMachine.stepCfg] at h
  · dsimp only [FiniteTapeMachine.stepCfg] at h
    cases hs : V.step q β with
    | none => rw [hs] at h; cases h
    | some val =>
      rcases val with ⟨q', β', dir⟩
      rw [hs] at h
      cases dir with
      | right | stay =>
        simp only [Option.some.injEq] at h; subst h
        simp [FTMCfg.tape, List.length_append]
      | left =>
        split_ifs at h with hu
        simp only [Option.some.injEq] at h; subst h
        simp only [FTMCfg.tape, List.length_append, List.length_cons, List.length_dropLast]
        have hpos := List.length_pos_of_ne_nil hu
        omega

private lemma clocked_step_not_reset_preserve {Digit : Type} [Fintype Digit] [DecidableEq Digit]
    (M : OneSidedTM (Option Digit)) {K : Type*} [Field K] {r : ℕ}
    (idxWeight : Digit → Matrix (Fin r) (Fin r) K) (h_idx_inv : ∀ d, IsUnit (idxWeight d).det)
    (closeWeight : Matrix (Fin r) (Fin r) K) (h_close_inv : IsUnit closeWeight.det)
    {c c' : FTMCfg (ClockAlph Digit M.Γ) (ClockState M.State)}
    (hstep : (clockedVerifier M idxWeight h_idx_inv closeWeight h_close_inv).stepCfg c = some c') :
    (isResetState c.state = true → isResetState c'.state = true ∨ (c.state = .resetRewind ∧ c.right.head? = some .L)) ∧
    (isResetState c.state = false →
      clockCount c.tape ≤ clockCount c'.tape ∧
      (isResetState c'.state = false →
        (clockCount c.tape = clockCount c'.tape → nonResetPot c' < nonResetPot c))) := by
  let V := clockedVerifier M idxWeight h_idx_inv closeWeight h_close_inv
  have hlen : c'.tape.length = c.tape.length := stepCfg_tape_length V hstep
  rcases c with ⟨u, q, _ | ⟨β, v⟩⟩
  · simp [FiniteTapeMachine.stepCfg] at hstep
  · dsimp only [FiniteTapeMachine.stepCfg, V, clockedVerifier] at hstep
    cases q with
    | start =>
      cases β <;> simp only [clockedStep] at hstep <;> cases hstep
      refine ⟨fun h => by simp [isResetState] at h, fun _ => ⟨?_, fun _ _ => ?_⟩⟩
      · simp [clockCount_cfg_eq, clockCount_append_singleton, clockCount_cons, clockAlphIsClockTrue]
      · simp [nonResetPot, phaseRank, dirMeasure, FTMCfg.tape]; omega
    | valIndex isFirst =>
      cases β with
      | L | R => simp [clockedStep] at hstep
      | cell x =>
        dsimp only [clockedStep] at hstep
        by_cases hval : x.work = x.label.initWork M ∧ x.hasHead = isFirst ∧ x.clock = false <;>
          simp only [hval, ↓reduceIte] at hstep
        · cases hx : x.label <;> simp only [hx] at hstep <;> cases hstep
          · refine ⟨fun h => by simp [isResetState] at h, fun _ => ⟨?_, fun _ _ => ?_⟩⟩
            · simp [clockCount_cfg_eq, clockCount_append_singleton, clockCount_cons]; omega
            · simp [nonResetPot, phaseRank, dirMeasure, FTMCfg.tape]
          · refine ⟨fun h => by simp [isResetState] at h, fun _ => ⟨?_, fun _ _ => ?_⟩⟩
            · simp [clockCount_cfg_eq, clockCount_append_singleton, clockCount_cons]; omega
            · simp [nonResetPot, phaseRank, dirMeasure, FTMCfg.tape]; omega
        · cases hstep
    | valTally =>
      cases β with
      | L | R => simp [clockedStep] at hstep
      | cell x =>
        dsimp only [clockedStep] at hstep
        by_cases hval : x.work = x.label.initWork M ∧ x.hasHead = false ∧ x.clock = false <;>
          simp only [hval, ↓reduceIte] at hstep
        · cases hx : x.label <;> simp only [hx] at hstep <;> cases hstep
          · refine ⟨fun h => by simp [isResetState] at h, fun _ => ⟨?_, fun _ _ => ?_⟩⟩
            · simp [clockCount_cfg_eq, clockCount_append_singleton, clockCount_cons]; omega
            · simp [nonResetPot, phaseRank, dirMeasure, FTMCfg.tape]
          · refine ⟨fun h => by simp [isResetState] at h, fun _ => ⟨?_, fun _ _ => ?_⟩⟩
            · simp [clockCount_cfg_eq, clockCount_append_singleton, clockCount_cons]; omega
            · simp [nonResetPot, phaseRank, dirMeasure, FTMCfg.tape]; omega
        · cases hstep
    | valPad =>
      cases β with
      | L => simp [clockedStep] at hstep
      | R =>
        simp only [clockedStep] at hstep
        by_cases hu : u = [] <;> simp only [hu] at hstep <;> cases hstep
        refine ⟨fun h => by simp [isResetState] at h, fun _ => ⟨?_, fun _ _ => ?_⟩⟩
        · simp only [clockCount_cfg_eq, clockCount_cons]
          rw [← clockCount_dropLast_add_getLast u hu]
          omega
        · have hpos := List.length_pos_of_ne_nil hu
          simp [nonResetPot, phaseRank, dirMeasure, FTMCfg.tape]; omega
      | cell x =>
        dsimp only [clockedStep] at hstep
        by_cases hval : x.work = x.label.initWork M ∧ x.hasHead = false ∧ x.clock = false ∧ x.label = .pad <;>
          simp only [hval, ↓reduceIte] at hstep <;> cases hstep
        refine ⟨fun h => by simp [isResetState] at h, fun _ => ⟨?_, fun _ _ => ?_⟩⟩
        · simp [clockCount_cfg_eq, clockCount_append_singleton, clockCount_cons]; omega
        · simp [nonResetPot, phaseRank, dirMeasure, FTMCfg.tape]
    | valRewind =>
      cases β with
      | R => simp [clockedStep] at hstep
      | L =>
        simp only [clockedStep] at hstep
        cases hstep
        refine ⟨fun h => by simp [isResetState] at h, fun _ => ⟨?_, fun hn _ => ?_⟩⟩
        · simp [clockCount_cfg_eq, clockCount_append_singleton, clockCount_cons, clockAlphIsClockTrue]
        · split_ifs at hn with hacc
          · simp [isResetState] at hn
          · simp [ite_eq_right hacc, nonResetPot, phaseRank, dirMeasure, FTMCfg.tape]; omega
      | cell x =>
        simp only [clockedStep] at hstep
        by_cases hu : u = [] <;> simp only [hu] at hstep <;> cases hstep
        refine ⟨fun h => by simp [isResetState] at h, fun _ => ⟨?_, fun _ _ => ?_⟩⟩
        · simp only [clockCount_cfg_eq, clockCount_cons]
          rw [← clockCount_dropLast_add_getLast u hu]
          omega
        · have hpos := List.length_pos_of_ne_nil hu
          simp [nonResetPot, phaseRank, dirMeasure, FTMCfg.tape]; omega
    | clockSeek q₀ =>
      cases β with
      | L | R => simp [clockedStep] at hstep
      | cell x =>
        dsimp only [clockedStep] at hstep
        by_cases hx : x.clock = false <;> simp only [hx, ↓reduceIte] at hstep
        · by_cases hu : u = [] <;> simp only [hu] at hstep <;> cases hstep
          have hclk1 : clockAlphIsClockTrue (ClockAlph.cell { x with clock := true }) = true := rfl
          have hclk0 : clockAlphIsClockTrue (ClockAlph.cell x) = false := hx
          refine ⟨fun h => by simp [isResetState] at h, fun _ => ⟨?_, fun _ hcc => ?_⟩⟩
          · simp only [clockCount_cfg_eq, clockCount_cons, hclk1, hclk0]
            rw [← clockCount_dropLast_add_getLast u hu]
            simp only [Bool.false_eq_true, ↓reduceIte]
            omega
          · exfalso
            simp only [clockCount_cfg_eq, clockCount_cons, hclk1, hclk0] at hcc
            rw [← clockCount_dropLast_add_getLast u hu] at hcc
            simp only [Bool.false_eq_true, ↓reduceIte] at hcc
            omega
        · cases hstep
          refine ⟨fun h => by simp [isResetState] at h, fun _ => ⟨?_, fun _ _ => ?_⟩⟩
          · simp [clockCount_cfg_eq, clockCount_append_singleton, clockCount_cons]; omega
          · simp [nonResetPot, phaseRank, dirMeasure, FTMCfg.tape]
    | clockRewind q₀ =>
      cases β with
      | R => simp [clockedStep] at hstep
      | L =>
        simp only [clockedStep] at hstep
        cases hstep
        refine ⟨fun h => by simp [isResetState] at h, fun _ => ⟨?_, fun _ _ => ?_⟩⟩
        · simp [clockCount_cfg_eq, clockCount_append_singleton, clockCount_cons, clockAlphIsClockTrue]
        · simp [nonResetPot, phaseRank, dirMeasure, FTMCfg.tape]; omega
      | cell x =>
        simp only [clockedStep] at hstep
        by_cases hu : u = [] <;> simp only [hu] at hstep <;> cases hstep
        refine ⟨fun h => by simp [isResetState] at h, fun _ => ⟨?_, fun _ _ => ?_⟩⟩
        · simp only [clockCount_cfg_eq, clockCount_cons]
          rw [← clockCount_dropLast_add_getLast u hu]
          omega
        · have hpos := List.length_pos_of_ne_nil hu
          simp [nonResetPot, phaseRank, dirMeasure, FTMCfg.tape]; omega
    | headSeek q₀ isZero =>
      cases β with
      | L | R => simp [clockedStep] at hstep
      | cell x =>
        dsimp only [clockedStep] at hstep
        by_cases hx : x.hasHead = false <;> simp only [hx, ↓reduceIte] at hstep
        · cases hstep
          refine ⟨fun h => by simp [isResetState] at h, fun _ => ⟨?_, fun _ _ => ?_⟩⟩
          · simp [clockCount_cfg_eq, clockCount_append_singleton, clockCount_cons]; omega
          · simp [nonResetPot, phaseRank, dirMeasure, FTMCfg.tape]
        · cases hm : M.step q₀ isZero x.work with
          | none => simp only [hm] at hstep; cases hstep
          | some val =>
            rcases val with ⟨q', a', dir⟩
            simp only [hm] at hstep
            cases dir with
            | stay =>
              simp only at hstep
              by_cases hu : u = [] <;> simp only [hu] at hstep <;> cases hstep
              have hite1 : (if clockAlphIsClockTrue
                  (ClockAlph.cell { x with work := a', hasHead := true }) = true then 1 else 0) =
                  (if clockAlphIsClockTrue (ClockAlph.cell x) = true then 1 else 0) := rfl
              refine ⟨fun h => by simp [isResetState] at h, fun _ => ⟨?_, fun _ _ => ?_⟩⟩
              · simp only [clockCount_cfg_eq, clockCount_cons, hite1]
                rw [← clockCount_dropLast_add_getLast u hu]
                omega
              · have hpos := List.length_pos_of_ne_nil hu
                simp [nonResetPot, phaseRank, dirMeasure, FTMCfg.tape]; omega
            | right =>
              cases hstep
              have hite1 : (if clockAlphIsClockTrue
                  (ClockAlph.cell { x with work := a', hasHead := false }) = true then 1 else 0) =
                  (if clockAlphIsClockTrue (ClockAlph.cell x) = true then 1 else 0) := rfl
              refine ⟨fun h => by simp [isResetState] at h, fun _ => ⟨?_, fun _ _ => ?_⟩⟩
              · simp only [clockCount_cfg_eq, clockCount_append_singleton, clockCount_cons, hite1]
                omega
              · simp [nonResetPot, phaseRank, dirMeasure, FTMCfg.tape]; omega
            | left =>
              simp only at hstep
              by_cases hiz : isZero = true <;> simp only [hiz, ↓reduceIte] at hstep
              · cases hstep
              · by_cases hu : u = [] <;> simp only [hu] at hstep <;> cases hstep
                have hite1 : (if clockAlphIsClockTrue
                    (ClockAlph.cell { x with work := a', hasHead := false }) = true then 1 else 0) =
                    (if clockAlphIsClockTrue (ClockAlph.cell x) = true then 1 else 0) := rfl
                refine ⟨fun h => by simp [isResetState] at h, fun _ => ⟨?_, fun _ _ => ?_⟩⟩
                · simp only [clockCount_cfg_eq, clockCount_cons, hite1]
                  rw [← clockCount_dropLast_add_getLast u hu]
                  omega
                · have hpos := List.length_pos_of_ne_nil hu
                  simp [nonResetPot, phaseRank, dirMeasure, FTMCfg.tape]; omega
    | placeHeadRight q' =>
      cases β with
      | L | R => simp [clockedStep] at hstep
      | cell x =>
        dsimp only [clockedStep] at hstep
        by_cases hu : u = [] <;> simp only [hu] at hstep <;> cases hstep
        have hite1 : (if clockAlphIsClockTrue
            (ClockAlph.cell { x with hasHead := true }) = true then 1 else 0) =
            (if clockAlphIsClockTrue (ClockAlph.cell x) = true then 1 else 0) := rfl
        refine ⟨fun h => by simp [isResetState] at h, fun _ => ⟨?_, fun _ _ => ?_⟩⟩
        · simp only [clockCount_cfg_eq, clockCount_cons, hite1]
          rw [← clockCount_dropLast_add_getLast u hu]
          omega
        · have hpos := List.length_pos_of_ne_nil hu
          simp [nonResetPot, phaseRank, dirMeasure, FTMCfg.tape]; omega
    | placeHeadLeft q' =>
      cases β with
      | L | R => simp [clockedStep] at hstep
      | cell x =>
        dsimp only [clockedStep] at hstep
        by_cases hu : u = [] <;> simp only [hu] at hstep <;> cases hstep
        have hite1 : (if clockAlphIsClockTrue
            (ClockAlph.cell { x with hasHead := true }) = true then 1 else 0) =
            (if clockAlphIsClockTrue (ClockAlph.cell x) = true then 1 else 0) := rfl
        refine ⟨fun h => by simp [isResetState] at h, fun _ => ⟨?_, fun _ _ => ?_⟩⟩
        · simp only [clockCount_cfg_eq, clockCount_cons, hite1]
          rw [← clockCount_dropLast_add_getLast u hu]
          omega
        · have hpos := List.length_pos_of_ne_nil hu
          simp [nonResetPot, phaseRank, dirMeasure, FTMCfg.tape]; omega
    | simRewind q₀ =>
      cases β with
      | R => simp [clockedStep] at hstep
      | L =>
        simp only [clockedStep] at hstep
        cases hstep
        refine ⟨fun h => by simp [isResetState] at h, fun _ => ⟨?_, fun hn _ => ?_⟩⟩
        · simp [clockCount_cfg_eq, clockCount_append_singleton, clockCount_cons, clockAlphIsClockTrue]
        · split_ifs at hn with hacc
          · simp [isResetState] at hn
          · simp [ite_eq_right hacc, nonResetPot, phaseRank, dirMeasure, FTMCfg.tape]; omega
      | cell x =>
        simp only [clockedStep] at hstep
        by_cases hu : u = [] <;> simp only [hu] at hstep <;> cases hstep
        refine ⟨fun h => by simp [isResetState] at h, fun _ => ⟨?_, fun _ _ => ?_⟩⟩
        · simp only [clockCount_cfg_eq, clockCount_cons]
          rw [← clockCount_dropLast_add_getLast u hu]
          omega
        · have hpos := List.length_pos_of_ne_nil hu
          simp [nonResetPot, phaseRank, dirMeasure, FTMCfg.tape]; omega
    | resetScan isFirst =>
      cases β with
      | L => simp [clockedStep] at hstep
      | R =>
        simp only [clockedStep] at hstep
        by_cases hu : u = [] <;> simp only [hu] at hstep <;> cases hstep
        refine ⟨fun _ => Or.inl rfl, fun h => by simp [isResetState] at h⟩
      | cell x =>
        simp only [clockedStep] at hstep
        cases hstep
        refine ⟨fun _ => Or.inl rfl, fun h => by simp [isResetState] at h⟩
    | resetRewind =>
      cases β with
      | R => simp [clockedStep] at hstep
      | L =>
        simp only [clockedStep] at hstep
        cases hstep
        refine ⟨fun _ => Or.inr ⟨rfl, rfl⟩, fun h => by simp [isResetState] at h⟩
      | cell x =>
        simp only [clockedStep] at hstep
        by_cases hu : u = [] <;> simp only [hu] at hstep <;> cases hstep
        refine ⟨fun _ => Or.inl rfl, fun h => by simp [isResetState] at h⟩

private lemma reset_pot_decreases {Digit : Type} [Fintype Digit] [DecidableEq Digit]
    (M : OneSidedTM (Option Digit)) {K : Type*} [Field K] {r : ℕ}
    (idxWeight : Digit → Matrix (Fin r) (Fin r) K) (h_idx_inv : ∀ d, IsUnit (idxWeight d).det)
    (closeWeight : Matrix (Fin r) (Fin r) K) (h_close_inv : IsUnit closeWeight.det)
    {c c' : FTMCfg (ClockAlph Digit M.Γ) (ClockState M.State)}
    (hstep : (clockedVerifier M idxWeight h_idx_inv closeWeight h_close_inv).stepCfg c = some c')
    (hc : isResetState c.state = true) (hnot : ¬ (c.state = .resetRewind ∧ c.right.head? = some .L)) :
    (match c'.state with | .resetScan _ => c'.right.length | .resetRewind => c'.left.length | _ => 0) +
      (if c'.state = .resetRewind then 0 else c'.tape.length + 1) <
    (match c.state with | .resetScan _ => c.right.length | .resetRewind => c.left.length | _ => 0) +
      (if c.state = .resetRewind then 0 else c.tape.length + 1) := by
  have hlen := stepCfg_tape_length _ hstep
  rcases c with ⟨u, q, _ | ⟨β, v⟩⟩
  · simp [FiniteTapeMachine.stepCfg] at hstep
  · dsimp only [FiniteTapeMachine.stepCfg, clockedVerifier] at hstep
    cases q with
    | resetScan isFirst =>
      cases β with
      | L => simp [clockedStep] at hstep
      | R =>
        simp only [clockedStep] at hstep
        by_cases hu : u = [] <;> simp only [hu] at hstep <;> cases hstep
        have hpos := List.length_pos_of_ne_nil hu
        simp [FTMCfg.tape] at hlen ⊢
        omega
      | cell x =>
        simp only [clockedStep] at hstep
        cases hstep
        simp [FTMCfg.tape] at hlen ⊢
    | resetRewind =>
      cases β with
      | R => simp [clockedStep] at hstep
      | L => exact absurd ⟨rfl, rfl⟩ hnot
      | cell x =>
        simp only [clockedStep] at hstep
        by_cases hu : u = [] <;> simp only [hu] at hstep <;> cases hstep
        have hpos := List.length_pos_of_ne_nil hu
        simp
        omega
    | _ => simp [isResetState] at hc

private lemma clockedCycle_has_close {Digit : Type} [Fintype Digit] [DecidableEq Digit]
    (M : OneSidedTM (Option Digit)) {K : Type*} [Field K] {r : ℕ}
    (idxWeight : Digit → Matrix (Fin r) (Fin r) K) (h_idx_inv : ∀ d, IsUnit (idxWeight d).det)
    (closeWeight : Matrix (Fin r) (Fin r) K) (h_close_inv : IsUnit closeWeight.det)
    {cs : List (FTMCfg (ClockAlph Digit M.Γ) (ClockState M.State))}
    (hcs : (clockedVerifier M idxWeight h_idx_inv closeWeight h_close_inv).IsCycle cs) :
    ∃ c ∈ cs, c.state = .resetRewind ∧ c.right.head? = some .L := by
  by_contra hno
  push Not at hno
  have hpos : 0 < cs.length := List.length_pos_of_ne_nil hcs.1
  let V := clockedVerifier M idxWeight h_idx_inv closeWeight h_close_inv
  have hstep_at : ∀ i (hi : i < cs.length),
      V.stepCfg (cs[i]'hi) = some (cs[(i + 1) % cs.length]'(Nat.mod_lt _ hpos)) := by
    intro i hi
    have hmem := List.forall_iff_forall_mem.mp hcs.2
    have hi_zip : i < (cs.zip (cs.tail ++ [cs.head hcs.1])).length := by
      rw [List.length_zip, List.length_append, List.length_tail, List.length_singleton]; omega
    have hz := hmem _ (List.getElem_mem hi_zip)
    rw [List.getElem_zip] at hz
    by_cases hlt1 : i + 1 < cs.length
    · rw [List.getElem_append_left (by rw [List.length_tail]; omega), List.getElem_tail] at hz
      simpa [Nat.mod_eq_of_lt hlt1] using hz
    · have heq : i = cs.length - 1 := by omega
      rw [List.getElem_append_right (by rw [List.length_tail]; omega)] at hz
      have hidx : i - cs.tail.length = 0 := by rw [List.length_tail]; omega
      simp only [hidx, List.getElem_singleton, List.head_eq_getElem] at hz
      have hm : (i + 1) % cs.length = 0 := by rw [heq, Nat.sub_add_cancel hpos, Nat.mod_self]
      simpa [hm] using hz
  have hno_reset : ∀ c ∈ cs, isResetState c.state = false := by
    intro c hc
    by_contra hr
    have hr_t : isResetState c.state = true := Bool.eq_true_of_not_eq_false hr
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
    let rPot : FTMCfg (ClockAlph Digit M.Γ) (ClockState M.State) → ℕ := fun x =>
      (match x.state with | .resetScan _ => x.right.length | .resetRewind => x.left.length | _ => 0) +
        (if x.state = .resetRewind then 0 else x.tape.length + 1)
    have hwalk : ∀ k : ℕ, isResetState (cs[(i + k) % cs.length]'(Nat.mod_lt _ hpos)).state = true ∧
        rPot (cs[(i + k) % cs.length]'(Nat.mod_lt _ hpos)) + k ≤ rPot (cs[i]'hi) := by
      intro k
      induction k with
      | zero =>
        simp only [add_zero, Nat.mod_eq_of_lt hi, hr_t, le_rfl, and_self]
      | succ k ih =>
        set idx := (i + k) % cs.length
        have hidx : idx < cs.length := Nat.mod_lt _ hpos
        have hnext : (idx + 1) % cs.length = (i + (k + 1)) % cs.length := by
          dsimp [idx]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
        have hst : V.stepCfg (cs[idx]'hidx) =
            some (cs[(i + (k + 1)) % cs.length]'(Nat.mod_lt _ hpos)) := by
          simpa only [hnext] using hstep_at idx hidx
        have hnot_c : ¬ ((cs[idx]'hidx).state = .resetRewind ∧
            (cs[idx]'hidx).right.head? = some .L) := fun h => hno _ (List.getElem_mem hidx) h.1 h.2
        have hr_next : isResetState (cs[(i + (k + 1)) % cs.length]'(Nat.mod_lt _ hpos)).state = true := by
          rcases (clocked_step_not_reset_preserve M idxWeight h_idx_inv closeWeight h_close_inv hst).1
            ih.1 with h1 | h2
          · exact h1
          · exact absurd h2 hnot_c
        have hdec := reset_pot_decreases M idxWeight h_idx_inv closeWeight h_close_inv hst ih.1 hnot_c
        refine ⟨hr_next, ?_⟩
        change rPot (cs[(i + (k + 1)) % cs.length]'(Nat.mod_lt _ hpos)) < rPot (cs[idx]'hidx) at hdec
        dsimp only [idx] at hdec
        omega
    have hbad := (hwalk (rPot (cs[i]'hi) + 1)).2
    omega
  have hcc_le : ∀ i (hi : i < cs.length),
      clockCount (cs[i]'hi).tape ≤ clockCount (cs[(i + 1) % cs.length]'(Nat.mod_lt _ hpos)).tape := by
    intro i hi
    exact (clocked_step_not_reset_preserve M idxWeight h_idx_inv closeWeight h_close_inv
      (hstep_at i hi)).2 (hno_reset _ (List.getElem_mem hi)) |>.1
  have hcc_const : ∀ i (hi : i < cs.length),
      clockCount (cs[i]'hi).tape = clockCount (cs[(i + 1) % cs.length]'(Nat.mod_lt _ hpos)).tape := by
    intro i hi
    apply le_antisymm (hcc_le i hi)
    have h1 : clockCount (cs[(i + 1) % cs.length]'(Nat.mod_lt _ hpos)).tape ≤
        clockCount (cs[(i + cs.length) % cs.length]'(Nat.mod_lt _ hpos)).tape := by
      have hk := Nat.exists_eq_add_of_le (show i + 1 ≤ i + cs.length by omega)
      rcases hk with ⟨d, hd⟩
      have haux : ∀ d, clockCount (cs[(i + 1) % cs.length]'(Nat.mod_lt _ hpos)).tape ≤
          clockCount (cs[(i + 1 + d) % cs.length]'(Nat.mod_lt _ hpos)).tape := by
        intro d
        induction d with
        | zero => simp
        | succ d ih =>
          have hstep := hcc_le ((i + 1 + d) % cs.length) (Nat.mod_lt _ hpos)
          have hm : ((i + 1 + d) % cs.length + 1) % cs.length = (i + 1 + (d + 1)) % cs.length := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
          have hstep' : clockCount (cs[(i + 1 + d) % cs.length]'(Nat.mod_lt _ hpos)).tape ≤
              clockCount (cs[(i + 1 + (d + 1)) % cs.length]'(Nat.mod_lt _ hpos)).tape := by
            simpa only [hm] using hstep
          exact le_trans ih hstep'
      have := haux d
      simpa only [← hd] using this
    simpa [Nat.add_mod_right, Nat.mod_eq_of_lt hi] using h1
  have hpot_walk : ∀ k : ℕ,
      nonResetPot (cs[k % cs.length]'(Nat.mod_lt _ hpos)) + k ≤
        nonResetPot (cs[0]'hpos) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      set idx := k % cs.length
      have hidx : idx < cs.length := Nat.mod_lt _ hpos
      have hnext : (idx + 1) % cs.length = (k + 1) % cs.length := by
        dsimp [idx]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have hst : V.stepCfg (cs[idx]'hidx) =
          some (cs[(k + 1) % cs.length]'(Nat.mod_lt _ hpos)) := by
        simpa only [hnext] using hstep_at idx hidx
      have hdec := (clocked_step_not_reset_preserve M idxWeight h_idx_inv closeWeight h_close_inv hst).2
        (hno_reset _ (List.getElem_mem hidx)) |>.2
        (hno_reset _ (List.getElem_mem (Nat.mod_lt _ hpos))) (by
          have := hcc_const idx hidx
          simpa only [hnext] using this)
      dsimp only [idx] at hdec
      omega
  have hbad := hpot_walk (nonResetPot (cs[0]'hpos) + 1)
  omega

private lemma FTM_isCycle_rotate {Alph Q : Type} [Fintype Alph] [Fintype Q]
    [DecidableEq Alph] [DecidableEq Q] {K : Type*} [Field K] {r : ℕ}
    (M : FiniteTapeMachine Alph Q K r) {cs : List (FTMCfg Alph Q)}
    (hcs : M.IsCycle cs) (k : ℕ) : M.IsCycle (cs.rotate k) := by
  rcases hcs with ⟨hne, hfor⟩
  have hpos : 0 < cs.length := List.length_pos_of_ne_nil hne
  have hrot_ne : cs.rotate k ≠ [] := by simp [List.rotate_eq_nil_iff, hne]
  refine ⟨hrot_ne, ?_⟩
  rw [List.forall_iff_forall_mem]
  intro p hp
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
  rw [List.length_zip, List.length_append, List.length_tail, List.length_singleton,
    List.length_rotate] at hi
  have hi_lt : i < cs.length := by omega
  rw [List.getElem_zip]
  have hmem := List.forall_iff_forall_mem.mp hfor
  have hj : (i + k) % cs.length < (cs.zip (cs.tail ++ [cs.head hne])).length := by
    rw [List.length_zip, List.length_append, List.length_tail, List.length_singleton]
    have hm := Nat.mod_lt (i + k) hpos
    omega
  have hz := hmem _ (List.getElem_mem hj)
  rw [List.getElem_zip] at hz
  have hfst : (cs.rotate k)[i]'(by rw [List.length_rotate]; exact hi_lt) =
      cs[(i + k) % cs.length]'(Nat.mod_lt _ hpos) :=
    List.getElem_rotate cs k i (by rw [List.length_rotate]; exact hi_lt)
  have hidx : ∀ (l : List (FTMCfg Alph Q)) (hl : l ≠ []) (j : ℕ) (hj₁ : j < l.length)
      (hj₂ : j < (l.tail ++ [l.head hl]).length),
      (l.tail ++ [l.head hl])[j]'hj₂ =
      l[(j + 1) % l.length]'(Nat.mod_lt _ (List.length_pos_of_ne_nil hl)) := by
    intro l hl j hj₁ hj₂
    by_cases hlt1 : j + 1 < l.length
    · rw [List.getElem_append_left (by rw [List.length_tail]; omega), List.getElem_tail]
      simp [Nat.mod_eq_of_lt hlt1]
    · have heq : j = l.length - 1 := by omega
      rw [List.getElem_append_right (by rw [List.length_tail]; omega)]
      have hsub : j - l.tail.length = 0 := by rw [List.length_tail]; omega
      simp only [hsub, List.getElem_singleton, List.head_eq_getElem]
      have hm : (j + 1) % l.length = 0 := by
        rw [heq, Nat.sub_add_cancel (List.length_pos_of_ne_nil hl), Nat.mod_self]
      have hl' : l[(j + 1) % l.length]'(Nat.mod_lt _ (List.length_pos_of_ne_nil hl)) =
          l[0]'(List.length_pos_of_ne_nil hl) := by
        simp only [hm]
      exact hl'.symm
  have hsnd : ((cs.rotate k).tail ++ [(cs.rotate k).head hrot_ne])[i]'(by
      rw [List.length_append, List.length_tail, List.length_singleton, List.length_rotate]
      omega) =
      (cs.tail ++ [cs.head hne])[(i + k) % cs.length]'(by
        rw [List.length_append, List.length_tail, List.length_singleton]
        have := Nat.mod_lt (i + k) hpos
        omega) := by
    rw [hidx (cs.rotate k) hrot_ne i (by rw [List.length_rotate]; exact hi_lt),
      hidx cs hne ((i + k) % cs.length) (Nat.mod_lt _ hpos)]
    simp only [List.length_rotate]
    rw [List.getElem_rotate cs k ((i + 1) % cs.length) (by
      rw [List.length_rotate]; exact Nat.mod_lt _ hpos)]
    congr 1
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    simp [Nat.add_assoc, Nat.add_comm]
  rw [hfst, hsnd]
  exact hz

private lemma FTM_isSimpleCycle_rotate {Alph Q : Type} [Fintype Alph] [Fintype Q]
    [DecidableEq Alph] [DecidableEq Q] {K : Type*} [Field K] {r : ℕ}
    (M : FiniteTapeMachine Alph Q K r) {cs : List (FTMCfg Alph Q)}
    (hcs : M.IsSimpleCycle cs) (k : ℕ) : M.IsSimpleCycle (cs.rotate k) :=
  ⟨FTM_isCycle_rotate M hcs.1 k, List.nodup_rotate.mpr hcs.2⟩

private lemma FTM_cfgWeight_isUnit {Alph Q : Type} [Fintype Alph] [Fintype Q]
    [DecidableEq Alph] [DecidableEq Q] {K : Type*} [Field K] {r : ℕ}
    (M : FiniteTapeMachine Alph Q K r) (c : FTMCfg Alph Q) : IsUnit (M.cfgWeight c).det := by
  cases h : c.right with
  | nil => simp [FiniteTapeMachine.cfgWeight, h]
  | cons β v => simpa [FiniteTapeMachine.cfgWeight, h] using M.weight_inv c.state β

private lemma FTM_cycleProduct_rotate_det_zero_iff {Alph Q : Type} [Fintype Alph] [Fintype Q]
    [DecidableEq Alph] [DecidableEq Q] {K : Type*} [Field K] {r : ℕ}
    (M : FiniteTapeMachine Alph Q K r) (cs : List (FTMCfg Alph Q)) (k : ℕ) :
    (1 - M.cycleProduct (cs.rotate k)).det = 0 ↔ (1 - M.cycleProduct cs).det = 0 := by
  have h1 : ∀ l : List (FTMCfg Alph Q),
      (1 - M.cycleProduct (l.rotate 1)).det = 0 ↔ (1 - M.cycleProduct l).det = 0 := by
    intro l
    rcases l with _ | ⟨c₀, rest⟩
    · simp
    · have hfold_cons : ∀ (bs : List (FTMCfg Alph Q)) (acc : Matrix (Fin r) (Fin r) K),
          bs.foldl (fun x c => M.cfgWeight c * x) acc =
            bs.foldl (fun x c => M.cfgWeight c * x) 1 * acc := by
        intro bs
        induction bs with
        | nil => intro acc; simp
        | cons b bs ih =>
          intro acc
          simp only [List.foldl_cons, mul_one]
          rw [ih (M.cfgWeight b * acc), ih (M.cfgWeight b), Matrix.mul_assoc]
      have ha : M.cycleProduct (c₀ :: rest) = M.cycleProduct rest * M.cfgWeight c₀ := by
        simp only [FiniteTapeMachine.cycleProduct, List.foldl_cons, mul_one]
        exact hfold_cons rest (M.cfgWeight c₀)
      have hb : M.cycleProduct ((c₀ :: rest).rotate 1) = M.cfgWeight c₀ * M.cycleProduct rest := by
        simp only [List.rotate_cons_succ, List.rotate_zero, FiniteTapeMachine.cycleProduct,
          List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [ha, hb]
      exact det_one_sub_mul_comm_ftm (M.cfgWeight c₀) (M.cycleProduct rest) (FTM_cfgWeight_isUnit M c₀)
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← List.rotate_rotate]
    exact (h1 (cs.rotate k)).trans ih

private def runCfgProd {Alph Q : Type} [Fintype Alph] [Fintype Q]
    [DecidableEq Alph] [DecidableEq Q] {K : Type*} [Field K] {r : ℕ}
    (M : FiniteTapeMachine Alph Q K r) :
    ℕ → FTMCfg Alph Q → Matrix (Fin r) (Fin r) K → Matrix (Fin r) (Fin r) K
  | 0, _, acc => acc
  | n + 1, c, acc =>
    match M.stepCfg c with
    | none => M.cfgWeight c * acc
    | some c' => runCfgProd M n c' (M.cfgWeight c * acc)

private lemma runCfgProd_add {Alph Q : Type} [Fintype Alph] [Fintype Q]
    [DecidableEq Alph] [DecidableEq Q] {K : Type*} [Field K] {r : ℕ}
    (M : FiniteTapeMachine Alph Q K r) (a b : ℕ) (c ca : FTMCfg Alph Q)
    (ha : M.runCfg a c = some ca) (acc : Matrix (Fin r) (Fin r) K) :
    runCfgProd M (a + b) c acc = runCfgProd M b ca (runCfgProd M a c acc) := by
  induction a generalizing c acc with
  | zero =>
    simp [FiniteTapeMachine.runCfg] at ha
    subst ha
    simp [runCfgProd]
  | succ a ih =>
    rw [Nat.succ_add, runCfgProd]
    conv_rhs => rw [runCfgProd]
    rw [Nat.add_comm a 1, M.runCfg_add 1 a c, M.runCfg_one] at ha
    cases hs : M.stepCfg c with
    | none => simp [hs] at ha
    | some c1 =>
      rw [hs, Option.bind_some] at ha
      simp only
      exact ih c1 ha (M.cfgWeight c * acc)

private lemma runCfgProd_one {Alph Q : Type} [Fintype Alph] [Fintype Q]
    [DecidableEq Alph] [DecidableEq Q] {K : Type*} [Field K] {r : ℕ}
    (M : FiniteTapeMachine Alph Q K r) (c : FTMCfg Alph Q) (acc : Matrix (Fin r) (Fin r) K) :
    runCfgProd M 1 c acc = M.cfgWeight c * acc := by
  cases hs : M.stepCfg c <;> simp [runCfgProd, hs]

private lemma cycleProduct_eq_runCfgProd_of_isCycle {Alph Q : Type} [Fintype Alph] [Fintype Q]
    [DecidableEq Alph] [DecidableEq Q] {K : Type*} [Field K] {r : ℕ}
    (M : FiniteTapeMachine Alph Q K r) {cs : List (FTMCfg Alph Q)}
    (hcs : M.IsCycle cs) :
    M.cycleProduct cs = runCfgProd M cs.length (cs[0]'(List.length_pos_of_ne_nil hcs.1)) 1 := by
  have hpos := List.length_pos_of_ne_nil hcs.1
  have hstep_at : ∀ i (hi : i < cs.length),
      M.stepCfg (cs[i]'hi) = some (cs[(i + 1) % cs.length]'(Nat.mod_lt _ hpos)) := by
    intro i hi
    have hrun := M.runCfg_isCycle hcs (i + 1)
    have hrun_i := M.runCfg_isCycle hcs i
    rw [M.runCfg_add i 1 (cs[0]'hpos), hrun_i, Option.bind_some, M.runCfg_one] at hrun
    simpa [Nat.mod_eq_of_lt hi] using hrun
  have haux : ∀ (k i : ℕ) (acc : Matrix (Fin r) (Fin r) K),
      ((List.range k).map (fun j => cs[(i + j) % cs.length]'(Nat.mod_lt _ hpos))).foldl
          (fun a c => M.cfgWeight c * a) acc =
        runCfgProd M k (cs[i % cs.length]'(Nat.mod_lt _ hpos)) acc := by
    intro k
    induction k with
    | zero => intro i acc; simp [runCfgProd]
    | succ k ih =>
      intro i acc
      rw [List.range_succ_eq_map, List.map_cons, List.foldl_cons]
      simp only [add_zero, List.map_map, Function.comp_def]
      have hst := hstep_at (i % cs.length) (Nat.mod_lt _ hpos)
      have hmod : (i % cs.length + 1) % cs.length = (i + 1) % cs.length := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [runCfgProd, hst]
      simp only [hmod]
      have ih' := ih (i + 1) (M.cfgWeight (cs[i % cs.length]'(Nat.mod_lt _ hpos)) * acc)
      convert ih' using 2
      apply List.map_congr_left
      intro j _
      congr 1
      congr 1
      omega
  have hmap : (List.range cs.length).map (fun j => cs[(0 + j) % cs.length]'(Nat.mod_lt _ hpos)) = cs := by
    apply List.ext_getElem
    · simp
    · intro j hj1 hj2
      simp [Nat.mod_eq_of_lt hj2]
  have hres := haux cs.length 0 1
  rw [hmap] at hres
  simpa [FiniteTapeMachine.cycleProduct, Nat.mod_eq_of_lt hpos] using hres

private lemma clocked_rewind_cells {Digit : Type} [Fintype Digit] [DecidableEq Digit]
    (M : OneSidedTM (Option Digit)) {K : Type*} [Field K] {r : ℕ}
    (idxWeight : Digit → Matrix (Fin r) (Fin r) K) (h_idx_inv : ∀ d, IsUnit (idxWeight d).det)
    (closeWeight : Matrix (Fin r) (Fin r) K) (h_close_inv : IsUnit closeWeight.det)
    (q_rew : ClockState M.State)
    (hq : q_rew = .valRewind ∨ (∃ q, q_rew = .clockRewind q) ∨
      (∃ q, q_rew = .simRewind q) ∨ q_rew = .resetRewind)
    (u₀ : List (ClockAlph Digit M.Γ)) (cells : List (ClockCell Digit M.Γ))
    (x : ClockCell Digit M.Γ) (post : List (ClockAlph Digit M.Γ)) :
    let V := clockedVerifier M idxWeight h_idx_inv closeWeight h_close_inv
    V.runCfg (cells.length + 1)
      ⟨u₀ ++ [ClockAlph.L] ++ cells.map ClockAlph.cell, q_rew, ClockAlph.cell x :: post⟩ =
      some ⟨u₀, q_rew, ClockAlph.L :: (cells.map ClockAlph.cell) ++ ClockAlph.cell x :: post⟩ ∧
    ∀ acc, runCfgProd V (cells.length + 1)
      ⟨u₀ ++ [ClockAlph.L] ++ cells.map ClockAlph.cell, q_rew, ClockAlph.cell x :: post⟩ acc = acc := by
  intro V
  have hstep_cell : ∀ u y p, V.stepCfg ⟨u, q_rew, .cell y :: p⟩ =
      if hu : u = [] then none else some ⟨u.dropLast, q_rew, u.getLast hu :: .cell y :: p⟩ := by
    intro u y p
    rcases hq with rfl | ⟨q, rfl⟩ | ⟨q, rfl⟩ | rfl <;>
      simp [V, clockedVerifier, FiniteTapeMachine.stepCfg, clockedStep]
  have hw_cell : ∀ u y p, V.cfgWeight ⟨u, q_rew, .cell y :: p⟩ = 1 := by
    intro u y p
    rcases hq with rfl | ⟨q, rfl⟩ | ⟨q, rfl⟩ | rfl <;>
      simp [V, clockedVerifier, FiniteTapeMachine.cfgWeight, clockedWeight]
  have hmid : ∀ (pref : List (ClockCell Digit M.Γ)) (y : ClockCell Digit M.Γ)
      (p : List (ClockAlph Digit M.Γ)),
      V.runCfg pref.length ⟨u₀ ++ [ClockAlph.L] ++ pref.map ClockAlph.cell, q_rew, ClockAlph.cell y :: p⟩ =
        some ⟨u₀ ++ [ClockAlph.L], q_rew, (pref.map ClockAlph.cell) ++ ClockAlph.cell y :: p⟩ ∧
      ∀ acc, runCfgProd V pref.length
        ⟨u₀ ++ [ClockAlph.L] ++ pref.map ClockAlph.cell, q_rew, ClockAlph.cell y :: p⟩ acc = acc := by
    intro pref
    induction pref using List.reverseRecOn with
    | nil =>
      intro y p
      simp [FiniteTapeMachine.runCfg, runCfgProd]
    | append_singleton pref z ih =>
      intro y p
      have hlast : (u₀ ++ [ClockAlph.L] ++ (pref ++ [z]).map ClockAlph.cell).dropLast =
          u₀ ++ [ClockAlph.L] ++ pref.map ClockAlph.cell := by
        rw [List.map_append, List.map_cons, List.map_nil, ← List.append_assoc, List.dropLast_concat]
      have hget : (u₀ ++ [ClockAlph.L] ++ (pref ++ [z]).map ClockAlph.cell).getLast
          (by simp [List.map_append]) = ClockAlph.cell z := by
        simp only [List.map_append, List.map_cons, List.map_nil, ← List.append_assoc, List.getLast_concat]
      have h1 : V.stepCfg ⟨u₀ ++ [ClockAlph.L] ++ (pref ++ [z]).map ClockAlph.cell, q_rew, ClockAlph.cell y :: p⟩ =
          some ⟨u₀ ++ [ClockAlph.L] ++ pref.map ClockAlph.cell, q_rew, ClockAlph.cell z :: ClockAlph.cell y :: p⟩ := by
        rw [hstep_cell]
        by_cases h0 : u₀ ++ [ClockAlph.L] ++ (pref ++ [z]).map ClockAlph.cell = []
        · simp [List.map_append] at h0
        · simp only [h0, ↓reduceDIte, hlast, hget]
      obtain ⟨ih_run, ih_prod⟩ := ih z (ClockAlph.cell y :: p)
      have hlen : (pref ++ [z]).length = 1 + pref.length := by simp; omega
      refine ⟨?_, ?_⟩
      · rw [hlen, V.runCfg_add 1 pref.length, V.runCfg_one, h1, Option.bind_some]
        simpa [List.map_append, List.append_assoc] using ih_run
      · intro acc
        rw [hlen, runCfgProd_add V 1 pref.length _ _ (by rw [V.runCfg_one, h1]),
          runCfgProd_one, hw_cell, one_mul]
        exact ih_prod acc
  obtain ⟨hr, hp⟩ := hmid cells x post
  have hlast_step : V.stepCfg ⟨u₀ ++ [ClockAlph.L], q_rew, (cells.map ClockAlph.cell) ++ ClockAlph.cell x :: post⟩ =
      some ⟨u₀, q_rew, ClockAlph.L :: (cells.map ClockAlph.cell) ++ ClockAlph.cell x :: post⟩ := by
    cases cells with
    | nil =>
      rw [List.map_nil, List.nil_append, hstep_cell]
      by_cases h0 : u₀ ++ [ClockAlph.L] = []
      · simp at h0
      · simp [h0]
    | cons c₀ cs₀ =>
      rw [List.map_cons, List.cons_append, hstep_cell]
      by_cases h0 : u₀ ++ [ClockAlph.L] = []
      · simp at h0
      · simp [h0]
  have hlast_w : V.cfgWeight ⟨u₀ ++ [ClockAlph.L], q_rew, (cells.map ClockAlph.cell) ++ ClockAlph.cell x :: post⟩ = 1 := by
    cases cells with
    | nil => rw [List.map_nil, List.nil_append]; exact hw_cell _ _ _
    | cons c₀ cs₀ => rw [List.map_cons, List.cons_append]; exact hw_cell _ _ _
  refine ⟨?_, ?_⟩
  · rw [V.runCfg_add cells.length 1, hr, Option.bind_some, V.runCfg_one]
    exact hlast_step
  · intro acc
    rw [runCfgProd_add V cells.length 1 _ _ hr, runCfgProd_one, hlast_w, one_mul]
    exact hp acc

private def clockedReachReset {Digit : Type} [Fintype Digit] [DecidableEq Digit]
    (M : OneSidedTM (Option Digit)) {K : Type*} [Field K] {r : ℕ}
    (idxWeight : Digit → Matrix (Fin r) (Fin r) K) (h_idx_inv : ∀ d, IsUnit (idxWeight d).det)
    (closeWeight : Matrix (Fin r) (Fin r) K) (h_close_inv : IsUnit closeWeight.det)
    (c : FTMCfg (ClockAlph Digit M.Γ) (ClockState M.State)) : Prop :=
  ∃ t c_end,
    (clockedVerifier M idxWeight h_idx_inv closeWeight h_close_inv).runCfg t c = some c_end ∧
    c_end.state = .resetRewind ∧ c_end.right.head? = some .L

private lemma clocked_reachReset_step {Digit : Type} [Fintype Digit] [DecidableEq Digit]
    (M : OneSidedTM (Option Digit)) {K : Type*} [Field K] {r : ℕ}
    (idxWeight : Digit → Matrix (Fin r) (Fin r) K) (h_idx_inv : ∀ d, IsUnit (idxWeight d).det)
    (closeWeight : Matrix (Fin r) (Fin r) K) (h_close_inv : IsUnit closeWeight.det)
    {c c' : FTMCfg (ClockAlph Digit M.Γ) (ClockState M.State)}
    (hnot : ¬ (c.state = .resetRewind ∧ c.right.head? = some .L))
    (hstep : (clockedVerifier M idxWeight h_idx_inv closeWeight h_close_inv).stepCfg c = some c')
    (hreach : clockedReachReset M idxWeight h_idx_inv closeWeight h_close_inv c) :
    clockedReachReset M idxWeight h_idx_inv closeWeight h_close_inv c' := by
  let V := clockedVerifier M idxWeight h_idx_inv closeWeight h_close_inv
  rcases hreach with ⟨t, c_end, hrun, hs, hl⟩
  cases t with
  | zero =>
    simp [FiniteTapeMachine.runCfg] at hrun
    subst hrun
    exact absurd ⟨hs, hl⟩ hnot
  | succ t =>
    rw [Nat.add_comm, V.runCfg_add 1 t, V.runCfg_one, hstep, Option.bind_some] at hrun
    exact ⟨t, c_end, hrun, hs, hl⟩

private lemma clocked_valPad_sound {Digit : Type} [Fintype Digit] [DecidableEq Digit]
    (M : OneSidedTM (Option Digit)) {K : Type*} [Field K] {r : ℕ}
    (idxWeight : Digit → Matrix (Fin r) (Fin r) K) (h_idx_inv : ∀ d, IsUnit (idxWeight d).det)
    (closeWeight : Matrix (Fin r) (Fin r) K) (h_close_inv : IsUnit closeWeight.det) :
    ∀ (rest u : List (ClockAlph Digit M.Γ)),
      clockedReachReset M idxWeight h_idx_inv closeWeight h_close_inv ⟨u, .valPad, rest⟩ →
      ∃ (p : ℕ) (v_tail : List (ClockAlph Digit M.Γ)),
        rest = (List.replicate p (ClockCell.mk .pad M.blank false false)).map .cell ++ .R :: v_tail := by
  intro rest
  induction rest with
  | nil =>
    intro u ⟨t, c_end, hrun, hs, hl⟩
    cases t with
    | zero => simp [FiniteTapeMachine.runCfg] at hrun; subst hrun; cases hs
    | succ t =>
      rw [Nat.add_comm, FiniteTapeMachine.runCfg_add, FiniteTapeMachine.runCfg_one] at hrun
      simp [FiniteTapeMachine.stepCfg] at hrun
  | cons a rest ih =>
    intro u hreach
    let V := clockedVerifier M idxWeight h_idx_inv closeWeight h_close_inv
    cases a with
    | L =>
      exfalso
      rcases hreach with ⟨t, c_end, hrun, hs, _⟩
      cases t with
      | zero => simp [FiniteTapeMachine.runCfg] at hrun; subst hrun; cases hs
      | succ t =>
        rw [Nat.add_comm, FiniteTapeMachine.runCfg_add, FiniteTapeMachine.runCfg_one] at hrun
        simp [FiniteTapeMachine.stepCfg, clockedVerifier, clockedStep] at hrun
    | R =>
      exact ⟨0, rest, by simp⟩
    | cell x =>
      have hst : ∃ c', V.stepCfg ⟨u, .valPad, .cell x :: rest⟩ = some c' := by
        rcases hreach with ⟨t, c_end, hrun, hs, _⟩
        cases t with
        | zero => simp [FiniteTapeMachine.runCfg] at hrun; subst hrun; cases hs
        | succ t =>
          rw [Nat.add_comm, V.runCfg_add 1 t, V.runCfg_one] at hrun
          cases hs' : V.stepCfg ⟨u, .valPad, .cell x :: rest⟩ with
          | none => rw [hs'] at hrun; simp at hrun
          | some c' => exact ⟨c', rfl⟩
      rcases hst with ⟨c', hc'⟩
      have hcond : x.work = x.label.initWork M ∧ x.hasHead = false ∧ x.clock = false ∧ x.label = .pad ∧
          c' = ⟨u ++ [.cell x], .valPad, rest⟩ := by
        dsimp only [V, clockedVerifier, FiniteTapeMachine.stepCfg, clockedStep] at hc'
        by_cases h1 : x.work = x.label.initWork M ∧ x.hasHead = false ∧ x.clock = false ∧ x.label = .pad <;>
          simp only [h1, ↓reduceIte] at hc'
        · cases hc'
          exact ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2, rfl⟩
        · cases hc'
      rcases hcond with ⟨hw, hh, hc, hlbl, rfl⟩
      have hx : x = ⟨.pad, M.blank, false, false⟩ := by
        cases x; dsimp only at hw hh hc hlbl; subst hlbl; simp [ClockLabel.initWork] at hw; simp [hw, hh, hc]
      have hreach' := clocked_reachReset_step M idxWeight h_idx_inv closeWeight h_close_inv
        (fun h => by cases h.1) hc' hreach
      obtain ⟨p, v_tail, hrest⟩ := ih (u ++ [.cell x]) hreach'
      refine ⟨p + 1, v_tail, ?_⟩
      simp [List.replicate_succ, hx, hrest]

private lemma clocked_valTally_sound {Digit : Type} [Fintype Digit] [DecidableEq Digit]
    (M : OneSidedTM (Option Digit)) {K : Type*} [Field K] {r : ℕ}
    (idxWeight : Digit → Matrix (Fin r) (Fin r) K) (h_idx_inv : ∀ d, IsUnit (idxWeight d).det)
    (closeWeight : Matrix (Fin r) (Fin r) K) (h_close_inv : IsUnit closeWeight.det) :
    ∀ (rest u : List (ClockAlph Digit M.Γ)),
      clockedReachReset M idxWeight h_idx_inv closeWeight h_close_inv ⟨u, .valTally, rest⟩ →
      ∃ (n p : ℕ) (v_tail : List (ClockAlph Digit M.Γ)),
        rest = (List.replicate n (ClockCell.mk .tally1 (M.embed none) false false) ++
          [ClockCell.mk .bang M.blank false false] ++
          List.replicate p (ClockCell.mk .pad M.blank false false)).map .cell ++ .R :: v_tail := by
  intro rest
  induction rest with
  | nil =>
    intro u ⟨t, c_end, hrun, hs, _⟩
    cases t with
    | zero => simp [FiniteTapeMachine.runCfg] at hrun; subst hrun; cases hs
    | succ t =>
      rw [Nat.add_comm, FiniteTapeMachine.runCfg_add, FiniteTapeMachine.runCfg_one] at hrun
      simp [FiniteTapeMachine.stepCfg] at hrun
  | cons a rest ih =>
    intro u hreach
    let V := clockedVerifier M idxWeight h_idx_inv closeWeight h_close_inv
    cases a with
    | L | R =>
      exfalso
      rcases hreach with ⟨t, c_end, hrun, hs, _⟩
      cases t with
      | zero => simp [FiniteTapeMachine.runCfg] at hrun; subst hrun; cases hs
      | succ t =>
        rw [Nat.add_comm, FiniteTapeMachine.runCfg_add, FiniteTapeMachine.runCfg_one] at hrun
        simp [FiniteTapeMachine.stepCfg, clockedVerifier, clockedStep] at hrun
    | cell x =>
      have hst : ∃ c', V.stepCfg ⟨u, .valTally, .cell x :: rest⟩ = some c' := by
        rcases hreach with ⟨t, c_end, hrun, hs, _⟩
        cases t with
        | zero => simp [FiniteTapeMachine.runCfg] at hrun; subst hrun; cases hs
        | succ t =>
          rw [Nat.add_comm, V.runCfg_add 1 t, V.runCfg_one] at hrun
          cases hs' : V.stepCfg ⟨u, .valTally, .cell x :: rest⟩ with
          | none => rw [hs'] at hrun; simp at hrun
          | some c' => exact ⟨c', rfl⟩
      rcases hst with ⟨c', hc'⟩
      have hcases : x.work = x.label.initWork M ∧ x.hasHead = false ∧ x.clock = false ∧
          ((x.label = .tally1 ∧ c' = ⟨u ++ [.cell x], .valTally, rest⟩) ∨
           (x.label = .bang ∧ c' = ⟨u ++ [.cell x], .valPad, rest⟩)) := by
        dsimp only [V, clockedVerifier, FiniteTapeMachine.stepCfg, clockedStep] at hc'
        by_cases h1 : x.work = x.label.initWork M ∧ x.hasHead = false ∧ x.clock = false <;>
          simp only [h1, ↓reduceIte] at hc'
        · cases hx : x.label <;> simp only [hx] at hc'
          all_goals try (cases hc'; done)
          · rw [hx] at h1; cases hc'; exact ⟨h1.1, h1.2.1, h1.2.2, Or.inl ⟨rfl, rfl⟩⟩
          · rw [hx] at h1; cases hc'; exact ⟨h1.1, h1.2.1, h1.2.2, Or.inr ⟨rfl, rfl⟩⟩
        · cases hc'
      rcases hcases with ⟨hw, hh, hc, ⟨hlbl, rfl⟩ | ⟨hlbl, rfl⟩⟩
      · have hx : x = ⟨.tally1, M.embed none, false, false⟩ := by
          cases x; dsimp only at hw hh hc hlbl; subst hlbl; simp [ClockLabel.initWork] at hw; simp [hw, hh, hc]
        have hreach' := clocked_reachReset_step M idxWeight h_idx_inv closeWeight h_close_inv
          (fun h => by cases h.1) hc' hreach
        obtain ⟨n, p, v_tail, hrest⟩ := ih (u ++ [.cell x]) hreach'
        refine ⟨n + 1, p, v_tail, ?_⟩
        simp [List.replicate_succ, hx, hrest, List.append_assoc]
      · have hx : x = ⟨.bang, M.blank, false, false⟩ := by
          cases x; dsimp only at hw hh hc hlbl; subst hlbl; simp [ClockLabel.initWork] at hw; simp [hw, hh, hc]
        have hreach' := clocked_reachReset_step M idxWeight h_idx_inv closeWeight h_close_inv
          (fun h => by cases h.1) hc' hreach
        obtain ⟨p, v_tail, hrest⟩ := clocked_valPad_sound M idxWeight h_idx_inv closeWeight h_close_inv
          rest (u ++ [.cell x]) hreach'
        refine ⟨0, p, v_tail, ?_⟩
        simp [hx, hrest]

private def clockIndexCells {Digit : Type} (M : OneSidedTM (Option Digit)) :
    Bool → List Digit → List (ClockCell Digit M.Γ)
  | _, [] => []
  | isFirst, d :: ds =>
    ClockCell.mk (.indexDigit d) (M.embed (some d)) isFirst false ::
      clockIndexCells M false ds

private lemma clockIndexCells_length {Digit : Type} (M : OneSidedTM (Option Digit)) :
    ∀ (isFirst : Bool) (ds : List Digit), (clockIndexCells M isFirst ds).length = ds.length
  | _, [] => rfl
  | isFirst, _ :: ds => by simp [clockIndexCells, clockIndexCells_length M false ds]

private lemma clockIndexCells_getElem {Digit : Type} (M : OneSidedTM (Option Digit)) :
    ∀ (isFirst : Bool) (ds : List Digit) (i : ℕ) (hi : i < (clockIndexCells M isFirst ds).length),
      (clockIndexCells M isFirst ds)[i]'hi =
        ClockCell.mk (.indexDigit (ds[i]'(by simpa [clockIndexCells_length] using hi)))
          (M.embed (some (ds[i]'(by simpa [clockIndexCells_length] using hi))))
          (isFirst && decide (i = 0)) false
  | _, [], i, hi => by simp [clockIndexCells] at hi
  | isFirst, d :: ds, 0, _ => by simp [clockIndexCells]
  | isFirst, _ :: ds, i + 1, hi => by
    simp only [clockIndexCells, List.getElem_cons_succ]
    simpa [Bool.false_and] using clockIndexCells_getElem M false ds i (by simpa [clockIndexCells] using hi)

private lemma clocked_valIndex_sound {Digit : Type} [Fintype Digit] [DecidableEq Digit]
    (M : OneSidedTM (Option Digit)) {K : Type*} [Field K] {r : ℕ}
    (idxWeight : Digit → Matrix (Fin r) (Fin r) K) (h_idx_inv : ∀ d, IsUnit (idxWeight d).det)
    (closeWeight : Matrix (Fin r) (Fin r) K) (h_close_inv : IsUnit closeWeight.det) :
    ∀ (rest u : List (ClockAlph Digit M.Γ)) (isFirst : Bool),
      clockedReachReset M idxWeight h_idx_inv closeWeight h_close_inv ⟨u, .valIndex isFirst, rest⟩ →
      ∃ (w_e : List Digit) (n p : ℕ) (v_tail : List (ClockAlph Digit M.Γ)),
        let cells :=
          clockIndexCells M isFirst w_e ++
            [ClockCell.mk .sepHash (M.embed none) (isFirst && decide (w_e = [])) false] ++
            List.replicate n (ClockCell.mk .tally1 (M.embed none) false false) ++
            [ClockCell.mk .bang M.blank false false] ++
            List.replicate p (ClockCell.mk .pad M.blank false false)
        rest = cells.map .cell ++ .R :: v_tail := by
  intro rest
  induction rest with
  | nil =>
    intro u isFirst ⟨t, c_end, hrun, hs, _⟩
    cases t with
    | zero => simp [FiniteTapeMachine.runCfg] at hrun; subst hrun; cases hs
    | succ t =>
      rw [Nat.add_comm, FiniteTapeMachine.runCfg_add, FiniteTapeMachine.runCfg_one] at hrun
      simp [FiniteTapeMachine.stepCfg] at hrun
  | cons a rest ih =>
    intro u isFirst hreach
    let V := clockedVerifier M idxWeight h_idx_inv closeWeight h_close_inv
    cases a with
    | L | R =>
      exfalso
      rcases hreach with ⟨t, c_end, hrun, hs, _⟩
      cases t with
      | zero => simp [FiniteTapeMachine.runCfg] at hrun; subst hrun; cases hs
      | succ t =>
        rw [Nat.add_comm, FiniteTapeMachine.runCfg_add, FiniteTapeMachine.runCfg_one] at hrun
        simp [FiniteTapeMachine.stepCfg, clockedVerifier, clockedStep] at hrun
    | cell x =>
      have hst : ∃ c', V.stepCfg ⟨u, .valIndex isFirst, .cell x :: rest⟩ = some c' := by
        rcases hreach with ⟨t, c_end, hrun, hs, _⟩
        cases t with
        | zero => simp [FiniteTapeMachine.runCfg] at hrun; subst hrun; cases hs
        | succ t =>
          rw [Nat.add_comm, V.runCfg_add 1 t, V.runCfg_one] at hrun
          cases hs' : V.stepCfg ⟨u, .valIndex isFirst, .cell x :: rest⟩ with
          | none => rw [hs'] at hrun; simp at hrun
          | some c' => exact ⟨c', rfl⟩
      rcases hst with ⟨c', hc'⟩
      have hcases : x.work = x.label.initWork M ∧ x.hasHead = isFirst ∧ x.clock = false ∧
          ((∃ d, x.label = .indexDigit d ∧ c' = ⟨u ++ [.cell x], .valIndex false, rest⟩) ∨
           (x.label = .sepHash ∧ c' = ⟨u ++ [.cell x], .valTally, rest⟩)) := by
        dsimp only [V, clockedVerifier, FiniteTapeMachine.stepCfg, clockedStep] at hc'
        by_cases h1 : x.work = x.label.initWork M ∧ x.hasHead = isFirst ∧ x.clock = false <;>
          simp only [h1, ↓reduceIte] at hc'
        · cases hx : x.label <;> simp only [hx] at hc'
          all_goals try (cases hc'; done)
          · rename_i d
            rw [hx] at h1; cases hc'; exact ⟨h1.1, h1.2.1, h1.2.2, Or.inl ⟨d, rfl, rfl⟩⟩
          · rw [hx] at h1; cases hc'; exact ⟨h1.1, h1.2.1, h1.2.2, Or.inr ⟨rfl, rfl⟩⟩
        · cases hc'
      rcases hcases with ⟨hw, hh, hc, ⟨d, hlbl, rfl⟩ | ⟨hlbl, rfl⟩⟩
      · have hx : x = ⟨.indexDigit d, M.embed (some d), isFirst, false⟩ := by
          cases x; dsimp only at hw hh hc hlbl; subst hlbl; simp [ClockLabel.initWork] at hw; simp [hw, hh, hc]
        have hreach' := clocked_reachReset_step M idxWeight h_idx_inv closeWeight h_close_inv
          (fun h => by cases h.1) hc' hreach
        obtain ⟨w', n, p, v_tail, hrest⟩ := ih (u ++ [.cell x]) false hreach'
        refine ⟨d :: w', n, p, v_tail, ?_⟩
        simp [clockIndexCells, hx, hrest, List.append_assoc]
      · have hx : x = ⟨.sepHash, M.embed none, isFirst, false⟩ := by
          cases x; dsimp only at hw hh hc hlbl; subst hlbl; simp [ClockLabel.initWork] at hw; simp [hw, hh, hc]
        have hreach' := clocked_reachReset_step M idxWeight h_idx_inv closeWeight h_close_inv
          (fun h => by cases h.1) hc' hreach
        obtain ⟨n, p, v_tail, hrest⟩ := clocked_valTally_sound M idxWeight h_idx_inv closeWeight h_close_inv
          rest (u ++ [.cell x]) hreach'
        refine ⟨[], n, p, v_tail, ?_⟩
        simp [clockIndexCells, hx, hrest, List.append_assoc]

private lemma list_take_add_one_eq_append {α : Type*} {l : List α} {k : ℕ} (hk : k < l.length) :
    l.take (k + 1) = l.take k ++ [l[k]] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some]

private lemma valCells_eq_canonInitCells {Digit : Type} (M : OneSidedTM (Option Digit))
    (w_e : List Digit) (n p : ℕ) :
    clockIndexCells M true w_e ++
      [ClockCell.mk .sepHash (M.embed none) (true && decide (w_e = [])) false] ++
      List.replicate n (ClockCell.mk .tally1 (M.embed none) false false) ++
      [ClockCell.mk .bang M.blank false false] ++
      List.replicate p (ClockCell.mk .pad M.blank false false) =
    canonInitCells M w_e n p := by
  apply List.ext_getElem
  · simp [canonInitCells, canonClockLabels_length, clockIndexCells_length, List.length_append,
      List.length_replicate]
    omega
  · intro i hi1 hi2
    rw [canonInitCells_length] at hi2
    have hlbl_len : (canonClockLabels w_e n p).length = w_e.length + n + 2 + p :=
      canonClockLabels_length w_e n p
    rw [canonInitCells_getElem M w_e n p i (by omega)]
    by_cases h1 : i < w_e.length
    · have hget_lbl : (canonClockLabels w_e n p)[i]'(by omega) = .indexDigit w_e[i] := by
        simp only [canonClockLabels, List.append_assoc]
        rw [List.getElem_append_left (by simp [h1]), List.getElem_map]
      simp only [hget_lbl, ClockLabel.initWork, List.append_assoc]
      rw [List.getElem_append_left (by simp [clockIndexCells_length, h1]), clockIndexCells_getElem]
      simp
    · by_cases h2 : i = w_e.length
      · subst h2
        have hget_lbl : (canonClockLabels w_e n p)[w_e.length]'(by omega) = .sepHash := by
          simp only [canonClockLabels, List.append_assoc]
          rw [List.getElem_append_right (by simp)]
          simp
        simp only [hget_lbl, ClockLabel.initWork, List.append_assoc]
        rw [List.getElem_append_right (by simp [clockIndexCells_length])]
        simp only [clockIndexCells_length, Nat.sub_self]
        have heq_b : decide (w_e = []) = decide (w_e.length = 0) := by
          cases w_e <;> simp
        simp [heq_b]
      · by_cases h3 : i < w_e.length + 1 + n
        · have hget_lbl : (canonClockLabels w_e n p)[i]'(by omega) = .tally1 := by
            simp only [canonClockLabels, List.append_assoc]
            rw [List.getElem_append_right (by simp only [List.length_map]; omega)]
            obtain ⟨k, hk⟩ : ∃ k, i - (w_e.map (ClockLabel.indexDigit : Digit → ClockLabel Digit)).length = k + 1 :=
              ⟨i - w_e.length - 1, by simp only [List.length_map]; omega⟩
            simp only [List.singleton_append, hk, List.getElem_cons_succ]
            simp only [List.length_map] at hk
            rw [List.getElem_append_left (by simp only [List.length_replicate]; omega)]
            simp
          simp only [hget_lbl, ClockLabel.initWork, List.append_assoc]
          rw [List.getElem_append_right (by simp only [clockIndexCells_length]; omega)]
          obtain ⟨k, hk⟩ : ∃ k, i - (clockIndexCells M true w_e).length = k + 1 :=
            ⟨i - w_e.length - 1, by simp only [clockIndexCells_length]; omega⟩
          simp only [List.singleton_append, hk, List.getElem_cons_succ]
          simp only [clockIndexCells_length] at hk
          rw [List.getElem_append_left (by simp only [List.length_replicate]; omega), List.getElem_replicate]
          simp [show i ≠ 0 by omega]
        · by_cases h4 : i = w_e.length + 1 + n
          · subst h4
            have hsub1 : w_e.length + 1 + n -
                (w_e.map (ClockLabel.indexDigit : Digit → ClockLabel Digit)).length = n + 1 := by
              rw [List.length_map]; omega
            have hget_lbl : (canonClockLabels w_e n p)[w_e.length + 1 + n]'(by omega) = .bang := by
              simp only [canonClockLabels, List.append_assoc]
              rw [List.getElem_append_right (by simp only [List.length_map]; omega)]
              simp only [List.singleton_append, hsub1, List.getElem_cons_succ]
              rw [List.getElem_append_right (by simp only [List.length_replicate]; omega)]
              simp
            have hsub2 : w_e.length + 1 + n - (clockIndexCells M true w_e).length = n + 1 := by
              simp only [clockIndexCells_length]; omega
            simp only [hget_lbl, ClockLabel.initWork, List.append_assoc]
            rw [List.getElem_append_right (by simp only [clockIndexCells_length]; omega)]
            simp only [List.singleton_append, hsub2, List.getElem_cons_succ]
            rw [List.getElem_append_right (by simp only [List.length_replicate]; omega)]
            simp
          · have hget_lbl : (canonClockLabels w_e n p)[i]'(by omega) = .pad := by
              simp only [canonClockLabels, List.append_assoc]
              rw [List.getElem_append_right (by simp only [List.length_map]; omega)]
              obtain ⟨k, hk⟩ : ∃ k, i - (w_e.map (ClockLabel.indexDigit : Digit → ClockLabel Digit)).length = k + 1 :=
                ⟨i - w_e.length - 1, by simp only [List.length_map]; omega⟩
              simp only [List.singleton_append, hk, List.getElem_cons_succ]
              simp only [List.length_map] at hk
              have hk_ge : (List.replicate n (ClockLabel.tally1 : ClockLabel Digit)).length ≤ k := by
                simp only [List.length_replicate]
                omega
              rw [List.getElem_append_right hk_ge]
              obtain ⟨m, hm⟩ : ∃ m, k - (List.replicate n (ClockLabel.tally1 : ClockLabel Digit)).length = m + 1 :=
                ⟨k - n - 1, by simp only [List.length_replicate] at hk_ge ⊢; omega⟩
              simp only [hm]
              simp
            simp only [hget_lbl, ClockLabel.initWork, List.append_assoc]
            rw [List.getElem_append_right (by simp only [clockIndexCells_length]; omega)]
            obtain ⟨k, hk⟩ : ∃ k, i - (clockIndexCells M true w_e).length = k + 1 :=
              ⟨i - w_e.length - 1, by simp only [clockIndexCells_length]; omega⟩
            simp only [List.singleton_append, hk, List.getElem_cons_succ]
            simp only [clockIndexCells_length] at hk
            have hk_ge : (List.replicate n (ClockCell.mk (.tally1 : ClockLabel Digit) (M.embed none) false false)).length ≤ k := by
              simp only [List.length_replicate]
              omega
            rw [List.getElem_append_right hk_ge]
            obtain ⟨m, hm⟩ : ∃ m, k - (List.replicate n (ClockCell.mk (.tally1 : ClockLabel Digit) (M.embed none) false false)).length = m + 1 :=
              ⟨k - n - 1, by simp only [List.length_replicate] at hk_ge ⊢; omega⟩
            simp only [hm, List.getElem_cons_succ]
            simp [show i ≠ 0 by omega]

private lemma clocked_val_phase_run {Digit : Type} [Fintype Digit] [DecidableEq Digit]
    (M : OneSidedTM (Option Digit)) {K : Type*} [Field K] {r : ℕ}
    (idxWeight : Digit → Matrix (Fin r) (Fin r) K) (h_idx_inv : ∀ d, IsUnit (idxWeight d).det)
    (closeWeight : Matrix (Fin r) (Fin r) K) (h_close_inv : IsUnit closeWeight.det)
    (w_e : List Digit) (n p : ℕ) (u₀ v_tail : List (ClockAlph Digit M.Γ)) :
    let V := clockedVerifier M idxWeight h_idx_inv closeWeight h_close_inv
    let cells := canonInitCells M w_e n p
    let c₀ : FTMCfg (ClockAlph Digit M.Γ) (ClockState M.State) :=
      ⟨u₀, .start, .L :: cells.map .cell ++ .R :: v_tail⟩
    let c_valEnd : FTMCfg (ClockAlph Digit M.Γ) (ClockState M.State) :=
      ⟨u₀, .valRewind, .L :: cells.map .cell ++ .R :: v_tail⟩
    let T_val := 2 * cells.length + 2
    V.runCfg T_val c₀ = some c_valEnd ∧
    (∀ t < T_val, ∃ ct, V.runCfg t c₀ = some ct ∧ isResetState ct.state = false) ∧
    (∃ t_R < T_val, ∃ cR, V.runCfg t_R c₀ = some cR ∧
      cR.state = .valPad ∧ cR.right = .R :: v_tail) ∧
    (∀ acc, runCfgProd V T_val c₀ acc =
      w_e.foldl (fun a d => idxWeight d * a) acc) := by
  intro V cells c₀ c_valEnd T_val
  have hcells_len : cells.length = w_e.length + n + 2 + p := canonInitCells_length M w_e n p
  have hcells_pos : 0 < cells.length := by omega
  have hlbl_i : ∀ i (hi : i < cells.length),
      let hi' : i < (canonClockLabels w_e n p).length := by
        rw [canonClockLabels_length, ← canonInitCells_length M w_e n p]; exact hi
      (cells[i]'hi).label = (canonClockLabels w_e n p)[i]'hi' ∧
      (cells[i]'hi).work = (cells[i]'hi).label.initWork M ∧
      (cells[i]'hi).hasHead = decide (i = 0) ∧
      (cells[i]'hi).clock = false := by
    intro i hi hi'
    have h := canonInitCells_getElem M w_e n p i hi'
    simp only [cells] at h ⊢
    rw [h]
    exact ⟨rfl, rfl, rfl, rfl⟩
  -- Step 0: `.start` at `.L` -> `.valIndex true`
  have hc0_step : V.stepCfg c₀ =
      some ⟨u₀ ++ [.L], .valIndex true, cells.map .cell ++ .R :: v_tail⟩ := by
    simp [V, clockedVerifier, FiniteTapeMachine.stepCfg, clockedStep, c₀]
  have hc0_w : V.cfgWeight c₀ = 1 := by
    simp [V, clockedVerifier, FiniteTapeMachine.cfgWeight, clockedWeight, c₀]
  -- Helper: run along prefix of `cells` in `.valIndex` / `.valTally` / `.valPad`.
  have hscan_w : ∀ (k : ℕ) (hk : k ≤ w_e.length) (acc : Matrix (Fin r) (Fin r) K),
      V.runCfg k ⟨u₀ ++ [.L], .valIndex true, cells.map .cell ++ .R :: v_tail⟩ =
        some ⟨u₀ ++ [.L] ++ (cells.take k).map .cell, .valIndex (decide (k = 0)),
          (cells.drop k).map .cell ++ .R :: v_tail⟩ ∧
      (∀ t < k, ∃ ct, V.runCfg t ⟨u₀ ++ [.L], .valIndex true, cells.map .cell ++ .R :: v_tail⟩ = some ct ∧
        isResetState ct.state = false) ∧
      runCfgProd V k ⟨u₀ ++ [.L], .valIndex true, cells.map .cell ++ .R :: v_tail⟩ acc =
        (w_e.take k).foldl (fun a d => idxWeight d * a) acc := by
    intro k hk acc
    induction k generalizing acc with
    | zero => simp [FiniteTapeMachine.runCfg, runCfgProd, isResetState]
    | succ k ih =>
      obtain ⟨ih_run, ih_nr, ih_prod⟩ := ih (by omega) acc
      have hk_len : k < cells.length := by omega
      have hdrop : cells.drop k = cells[k] :: cells.drop (k + 1) := List.drop_eq_getElem_cons hk_len
      have htake : cells.take (k + 1) = cells.take k ++ [cells[k]] := list_take_add_one_eq_append hk_len
      obtain ⟨hlbl, hwork, hh, hclk⟩ := hlbl_i k hk_len
      have hlbl_d : (cells[k]'hk_len).label = .indexDigit (w_e[k]'(by omega)) := by
        rw [hlbl]
        simp only [canonClockLabels, List.append_assoc]
        rw [List.getElem_append_left (by simp [show k < w_e.length by omega]), List.getElem_map]
      have hstep : V.stepCfg ⟨u₀ ++ [.L] ++ (cells.take k).map .cell, .valIndex (decide (k = 0)),
          (cells.drop k).map .cell ++ .R :: v_tail⟩ =
          some ⟨u₀ ++ [.L] ++ (cells.take (k + 1)).map .cell, .valIndex false,
            (cells.drop (k + 1)).map .cell ++ .R :: v_tail⟩ := by
        rw [hdrop, List.map_cons, List.cons_append]
        dsimp only [V, clockedVerifier, FiniteTapeMachine.stepCfg, clockedStep]
        rw [ite_eq_left ⟨hwork, hh, hclk⟩, hlbl_d]
        rw [htake]
        simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc]
      have hw_step : V.cfgWeight ⟨u₀ ++ [.L] ++ (cells.take k).map .cell, .valIndex (decide (k = 0)),
          (cells.drop k).map .cell ++ .R :: v_tail⟩ = idxWeight (w_e[k]'(by omega)) := by
        rw [hdrop, List.map_cons, List.cons_append]
        simp [V, clockedVerifier, FiniteTapeMachine.cfgWeight, clockedWeight, hlbl_d]
      refine ⟨?_, ?_, ?_⟩
      · rw [V.runCfg_add k 1, ih_run, Option.bind_some, V.runCfg_one]
        simpa [Nat.add_eq_zero_iff] using hstep
      · intro t ht
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp ht) with hlt | rfl
        · exact ih_nr t hlt
        · exact ⟨_, ih_run, by simp [isResetState]⟩
      · rw [runCfgProd_add V k 1 _ _ ih_run, runCfgProd_one, hw_step, ih_prod,
          List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some,
          List.foldl_append, List.foldl_cons, List.foldl_nil]
  -- Step at `#` (`k = w_e.length`)
  obtain ⟨hw_run, hw_nr, hw_prod⟩ := hscan_w w_e.length le_rfl 1
  have hhash_lt : w_e.length < cells.length := by omega
  have hhash_lbl : (cells[w_e.length]'hhash_lt).label = .sepHash := by
    rw [(hlbl_i w_e.length hhash_lt).1]
    simp only [canonClockLabels, List.append_assoc]
    rw [List.getElem_append_right (by simp)]
    simp
  have hhash_step : V.stepCfg ⟨u₀ ++ [.L] ++ (cells.take w_e.length).map .cell,
      .valIndex (decide (w_e.length = 0)),
      (cells.drop w_e.length).map .cell ++ .R :: v_tail⟩ =
      some ⟨u₀ ++ [.L] ++ (cells.take (w_e.length + 1)).map .cell, .valTally,
        (cells.drop (w_e.length + 1)).map .cell ++ .R :: v_tail⟩ := by
    rw [List.drop_eq_getElem_cons hhash_lt, List.map_cons, List.cons_append]
    obtain ⟨_, hwork, hh, hclk⟩ := hlbl_i w_e.length hhash_lt
    dsimp only [V, clockedVerifier, FiniteTapeMachine.stepCfg, clockedStep]
    rw [ite_eq_left ⟨hwork, hh, hclk⟩, hhash_lbl]
    rw [list_take_add_one_eq_append hhash_lt]
    simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc]
  have hhash_w : V.cfgWeight ⟨u₀ ++ [.L] ++ (cells.take w_e.length).map .cell,
      .valIndex (decide (w_e.length = 0)),
      (cells.drop w_e.length).map .cell ++ .R :: v_tail⟩ = 1 := by
    rw [List.drop_eq_getElem_cons hhash_lt, List.map_cons, List.cons_append]
    simp [V, clockedVerifier, FiniteTapeMachine.cfgWeight, clockedWeight, hhash_lbl]
  -- Tally scan (`j ≤ n`)
  have hscan_t : ∀ (j : ℕ) (hj : j ≤ n),
      V.runCfg j ⟨u₀ ++ [.L] ++ (cells.take (w_e.length + 1)).map .cell, .valTally,
        (cells.drop (w_e.length + 1)).map .cell ++ .R :: v_tail⟩ =
        some ⟨u₀ ++ [.L] ++ (cells.take (w_e.length + 1 + j)).map .cell, .valTally,
          (cells.drop (w_e.length + 1 + j)).map .cell ++ .R :: v_tail⟩ ∧
      (∀ t < j, ∃ ct, V.runCfg t ⟨u₀ ++ [.L] ++ (cells.take (w_e.length + 1)).map .cell, .valTally,
        (cells.drop (w_e.length + 1)).map .cell ++ .R :: v_tail⟩ = some ct ∧
        isResetState ct.state = false) ∧
      ∀ acc, runCfgProd V j ⟨u₀ ++ [.L] ++ (cells.take (w_e.length + 1)).map .cell, .valTally,
        (cells.drop (w_e.length + 1)).map .cell ++ .R :: v_tail⟩ acc = acc := by
    intro j hj
    induction j with
    | zero => simp [FiniteTapeMachine.runCfg, runCfgProd]
    | succ j ih =>
      obtain ⟨ih_run, ih_nr, ih_prod⟩ := ih (by omega)
      have hidx : w_e.length + 1 + j < cells.length := by omega
      obtain ⟨hlbl, hwork, hh, hclk⟩ := hlbl_i (w_e.length + 1 + j) hidx
      have hh_f : (cells[w_e.length + 1 + j]'hidx).hasHead = false := by rw [hh]; simp
      have hlbl_t : (cells[w_e.length + 1 + j]'hidx).label = .tally1 := by
        rw [hlbl]
        simp only [canonClockLabels, List.append_assoc]
        rw [List.getElem_append_right (by simp only [List.length_map]; omega)]
        obtain ⟨k, hk⟩ : ∃ k, w_e.length + 1 + j - (w_e.map (ClockLabel.indexDigit : Digit → ClockLabel Digit)).length = k + 1 :=
          ⟨j, by simp only [List.length_map]; omega⟩
        simp only [List.singleton_append, hk, List.getElem_cons_succ]
        simp only [List.length_map] at hk
        rw [List.getElem_append_left (by simp only [List.length_replicate]; omega)]
        simp
      have hstep : V.stepCfg ⟨u₀ ++ [.L] ++ (cells.take (w_e.length + 1 + j)).map .cell, .valTally,
          (cells.drop (w_e.length + 1 + j)).map .cell ++ .R :: v_tail⟩ =
          some ⟨u₀ ++ [.L] ++ (cells.take (w_e.length + 1 + (j + 1))).map .cell, .valTally,
            (cells.drop (w_e.length + 1 + (j + 1))).map .cell ++ .R :: v_tail⟩ := by
        rw [List.drop_eq_getElem_cons hidx, List.map_cons, List.cons_append]
        dsimp only [V]; rw [clockedVerifier_stepCfg_cons]; dsimp only [clockedStep]
        rw [ite_eq_left ⟨hwork, hh_f, hclk⟩, hlbl_t]
        rw [show w_e.length + 1 + (j + 1) = (w_e.length + 1 + j) + 1 by omega,
          list_take_add_one_eq_append hidx]
        simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc]
      have hw : V.cfgWeight ⟨u₀ ++ [.L] ++ (cells.take (w_e.length + 1 + j)).map .cell, .valTally,
          (cells.drop (w_e.length + 1 + j)).map .cell ++ .R :: v_tail⟩ = 1 := by
        rw [List.drop_eq_getElem_cons hidx, List.map_cons, List.cons_append]
        simp [V, clockedVerifier, FiniteTapeMachine.cfgWeight, clockedWeight]
      refine ⟨?_, ?_, ?_⟩
      · rw [V.runCfg_add j 1, ih_run, Option.bind_some, V.runCfg_one]; exact hstep
      · intro t ht
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp ht) with hlt | rfl
        · exact ih_nr t hlt
        · exact ⟨_, ih_run, by simp [isResetState]⟩
      · intro acc
        rw [runCfgProd_add V j 1 _ _ ih_run, runCfgProd_one, hw, one_mul, ih_prod]
  -- Bang step at `w_e.length + 1 + n`
  have hbang_lt : w_e.length + 1 + n < cells.length := by omega
  have hbang_lbl : (cells[w_e.length + 1 + n]'hbang_lt).label = .bang := by
    rw [(hlbl_i _ hbang_lt).1]
    simp only [canonClockLabels, List.append_assoc]
    rw [List.getElem_append_right (by simp only [List.length_map]; omega)]
    have hsub : w_e.length + 1 + n -
        (w_e.map (ClockLabel.indexDigit : Digit → ClockLabel Digit)).length = n + 1 := by
      simp only [List.length_map]; omega
    simp only [List.singleton_append, hsub, List.getElem_cons_succ]
    rw [List.getElem_append_right (by simp only [List.length_replicate]; omega)]
    simp
  have hbang_step : V.stepCfg ⟨u₀ ++ [.L] ++ (cells.take (w_e.length + 1 + n)).map .cell, .valTally,
      (cells.drop (w_e.length + 1 + n)).map .cell ++ .R :: v_tail⟩ =
      some ⟨u₀ ++ [.L] ++ (cells.take (w_e.length + 2 + n)).map .cell, .valPad,
        (cells.drop (w_e.length + 2 + n)).map .cell ++ .R :: v_tail⟩ := by
    rw [List.drop_eq_getElem_cons hbang_lt, List.map_cons, List.cons_append]
    obtain ⟨_, hwork, hh, hclk⟩ := hlbl_i _ hbang_lt
    have hh_f : (cells[w_e.length + 1 + n]'hbang_lt).hasHead = false := by rw [hh]; simp
    dsimp only [V]; rw [clockedVerifier_stepCfg_cons]; dsimp only [clockedStep]
    rw [ite_eq_left ⟨hwork, hh_f, hclk⟩, hbang_lbl]
    rw [show w_e.length + 2 + n = (w_e.length + 1 + n) + 1 by omega,
      list_take_add_one_eq_append hbang_lt]
    simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc]
  have hbang_w : V.cfgWeight ⟨u₀ ++ [.L] ++ (cells.take (w_e.length + 1 + n)).map .cell, .valTally,
      (cells.drop (w_e.length + 1 + n)).map .cell ++ .R :: v_tail⟩ = 1 := by
    rw [List.drop_eq_getElem_cons hbang_lt, List.map_cons, List.cons_append]
    simp [V, clockedVerifier, FiniteTapeMachine.cfgWeight, clockedWeight]
  -- Pad scan (`k ≤ p`)
  have hscan_p : ∀ (k : ℕ) (hk : k ≤ p),
      V.runCfg k ⟨u₀ ++ [.L] ++ (cells.take (w_e.length + 2 + n)).map .cell, .valPad,
        (cells.drop (w_e.length + 2 + n)).map .cell ++ .R :: v_tail⟩ =
        some ⟨u₀ ++ [.L] ++ (cells.take (w_e.length + 2 + n + k)).map .cell, .valPad,
          (cells.drop (w_e.length + 2 + n + k)).map .cell ++ .R :: v_tail⟩ ∧
      (∀ t < k, ∃ ct, V.runCfg t ⟨u₀ ++ [.L] ++ (cells.take (w_e.length + 2 + n)).map .cell, .valPad,
        (cells.drop (w_e.length + 2 + n)).map .cell ++ .R :: v_tail⟩ = some ct ∧
        isResetState ct.state = false) ∧
      ∀ acc, runCfgProd V k ⟨u₀ ++ [.L] ++ (cells.take (w_e.length + 2 + n)).map .cell, .valPad,
        (cells.drop (w_e.length + 2 + n)).map .cell ++ .R :: v_tail⟩ acc = acc := by
    intro k hk
    induction k with
    | zero => simp [FiniteTapeMachine.runCfg, runCfgProd]
    | succ k ih =>
      obtain ⟨ih_run, ih_nr, ih_prod⟩ := ih (by omega)
      have hidx : w_e.length + 2 + n + k < cells.length := by omega
      obtain ⟨hlbl, hwork, hh, hclk⟩ := hlbl_i _ hidx
      have hh_f : (cells[w_e.length + 2 + n + k]'hidx).hasHead = false := by rw [hh]; simp
      have hlbl_p : (cells[w_e.length + 2 + n + k]'hidx).label = .pad := by
        rw [hlbl]
        simp only [canonClockLabels, List.append_assoc]
        rw [List.getElem_append_right (by simp only [List.length_map]; omega)]
        have hk₁ : w_e.length + 2 + n + k -
            (w_e.map (ClockLabel.indexDigit : Digit → ClockLabel Digit)).length = (n + 1 + k) + 1 := by
          simp only [List.length_map]; omega
        simp only [List.singleton_append, hk₁, List.getElem_cons_succ]
        rw [List.getElem_append_right (by simp only [List.length_replicate]; omega)]
        have hm : n + 1 + k - (List.replicate n (ClockLabel.tally1 : ClockLabel Digit)).length = k + 1 := by
          simp only [List.length_replicate]; omega
        simp only [hm, List.getElem_cons_succ, List.getElem_replicate]
      have hstep : V.stepCfg ⟨u₀ ++ [.L] ++ (cells.take (w_e.length + 2 + n + k)).map .cell, .valPad,
          (cells.drop (w_e.length + 2 + n + k)).map .cell ++ .R :: v_tail⟩ =
          some ⟨u₀ ++ [.L] ++ (cells.take (w_e.length + 2 + n + (k + 1))).map .cell, .valPad,
            (cells.drop (w_e.length + 2 + n + (k + 1))).map .cell ++ .R :: v_tail⟩ := by
        rw [List.drop_eq_getElem_cons hidx, List.map_cons, List.cons_append]
        dsimp only [V]; rw [clockedVerifier_stepCfg_cons]; dsimp only [clockedStep]
        rw [ite_eq_left ⟨hwork, hh_f, hclk, hlbl_p⟩]
        rw [show w_e.length + 2 + n + (k + 1) = (w_e.length + 2 + n + k) + 1 by omega,
          list_take_add_one_eq_append hidx]
        simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc]
      have hw : V.cfgWeight ⟨u₀ ++ [.L] ++ (cells.take (w_e.length + 2 + n + k)).map .cell, .valPad,
          (cells.drop (w_e.length + 2 + n + k)).map .cell ++ .R :: v_tail⟩ = 1 := by
        rw [List.drop_eq_getElem_cons hidx, List.map_cons, List.cons_append]
        simp [V, clockedVerifier, FiniteTapeMachine.cfgWeight, clockedWeight]
      refine ⟨?_, ?_, ?_⟩
      · rw [V.runCfg_add k 1, ih_run, Option.bind_some, V.runCfg_one]; exact hstep
      · intro t ht
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp ht) with hlt | rfl
        · exact ih_nr t hlt
        · exact ⟨_, ih_run, by simp [isResetState]⟩
      · intro acc
        rw [runCfgProd_add V k 1 _ _ ih_run, runCfgProd_one, hw, one_mul, ih_prod]
  -- `.R` step and rewind
  obtain ⟨ht_run, ht_nr, ht_prod⟩ := hscan_t n le_rfl
  obtain ⟨hp_run, hp_nr, hp_prod⟩ := hscan_p p le_rfl
  have htake_all : cells.take (w_e.length + 2 + n + p) = cells :=
    List.take_of_length_le (by omega)
  have hdrop_all : cells.drop (w_e.length + 2 + n + p) = [] :=
    List.drop_eq_nil_of_le (by omega)
  obtain ⟨pre, x, hcells_eq⟩ : ∃ pre x, cells = pre ++ [x] :=
    ⟨cells.dropLast, cells.getLast (List.ne_nil_of_length_pos hcells_pos),
      (List.dropLast_append_getLast (List.ne_nil_of_length_pos hcells_pos)).symm⟩
  have hpre_len : pre.length + 1 = cells.length := by
    have := congrArg List.length hcells_eq; simp at this; omega
  have hpre_eq : pre.length + 1 = w_e.length + n + 2 + p := hpre_len.trans hcells_len
  have hT_val : T_val = 2 * (w_e.length + n + 2 + p) + 2 := by
    dsimp only [T_val]; rw [hcells_len]
  have hR_step : V.stepCfg ⟨u₀ ++ [ClockAlph.L] ++ cells.map ClockAlph.cell, .valPad, ClockAlph.R :: v_tail⟩ =
      some ⟨u₀ ++ [ClockAlph.L] ++ pre.map ClockAlph.cell, .valRewind, ClockAlph.cell x :: ClockAlph.R :: v_tail⟩ := by
    have hne : u₀ ++ [ClockAlph.L] ++ cells.map ClockAlph.cell ≠ [] := by simp
    have hd : (u₀ ++ [ClockAlph.L] ++ cells.map ClockAlph.cell).dropLast = u₀ ++ [ClockAlph.L] ++ pre.map ClockAlph.cell := by
      rw [hcells_eq, List.map_append, List.map_cons, List.map_nil, ← List.append_assoc, List.dropLast_concat]
    have hg : (u₀ ++ [ClockAlph.L] ++ cells.map ClockAlph.cell).getLast hne = ClockAlph.cell x := by
      simp only [hcells_eq, List.map_append, List.map_cons, List.map_nil, ← List.append_assoc, List.getLast_concat]
    dsimp only [V, clockedVerifier, FiniteTapeMachine.stepCfg, clockedStep]
    by_cases h0 : u₀ ++ [ClockAlph.L] ++ cells.map ClockAlph.cell = []
    · exact absurd h0 hne
    · simp only [h0, ↓reduceDIte, hd, hg]
  have hR_w : V.cfgWeight ⟨u₀ ++ [ClockAlph.L] ++ cells.map ClockAlph.cell, .valPad, ClockAlph.R :: v_tail⟩ = 1 := by
    simp [V, clockedVerifier, FiniteTapeMachine.cfgWeight, clockedWeight]
  obtain ⟨hrew_run, hrew_prod⟩ := clocked_rewind_cells M idxWeight h_idx_inv closeWeight h_close_inv
    .valRewind (Or.inl rfl) u₀ pre x (ClockAlph.R :: v_tail)
  -- Stitch all sub-runs together!
  have h_to_R : V.runCfg (cells.length + 1) c₀ =
      some ⟨u₀ ++ [ClockAlph.L] ++ cells.map ClockAlph.cell, .valPad, ClockAlph.R :: v_tail⟩ := by
    have h1 : 1 + (w_e.length + (1 + (n + (1 + p)))) = cells.length + 1 := by omega
    rw [← h1, V.runCfg_add 1, V.runCfg_one, hc0_step, Option.bind_some]
    rw [V.runCfg_add w_e.length, hw_run, Option.bind_some]
    rw [V.runCfg_add 1, V.runCfg_one, hhash_step, Option.bind_some]
    rw [V.runCfg_add n, ht_run, Option.bind_some]
    rw [V.runCfg_add 1, V.runCfg_one, hbang_step, Option.bind_some]
    rw [hp_run, htake_all, hdrop_all]
    rfl
  have h_to_end : V.runCfg T_val c₀ = some c_valEnd := by
    have hlen : (cells.length + 1) + (1 + (pre.length + 1)) = T_val := by
      rw [hT_val, ← hcells_len, hpre_len]; omega
    rw [← hlen, V.runCfg_add (cells.length + 1), h_to_R, Option.bind_some,
      V.runCfg_add 1, V.runCfg_one, hR_step, Option.bind_some]
    simpa [c_valEnd, hcells_eq, List.map_append, List.append_assoc] using hrew_run
  refine ⟨h_to_end, ?_, ⟨cells.length + 1, by rw [hT_val, hcells_len]; omega, _, h_to_R, rfl, rfl⟩, ?_⟩
  · -- `isResetState = false` for every step `< T_val`
    intro t ht
    have h_exist : ∃ ct, V.runCfg t c₀ = some ct := by
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt ht)
      rw [hd, V.runCfg_add] at h_to_end
      cases hct : V.runCfg t c₀ with
      | none => rw [hct] at h_to_end; cases h_to_end
      | some ct => exact ⟨ct, rfl⟩
    rcases h_exist with ⟨ct, hct⟩
    refine ⟨ct, hct, ?_⟩
    by_cases ht0 : t = 0
    · subst ht0; simp [FiniteTapeMachine.runCfg] at hct; subst hct; simp [c₀, isResetState]
    · by_cases ht1 : t < 1 + w_e.length
      · have := hw_nr (t - 1) (by omega)
        rw [show t = 1 + (t - 1) by omega, V.runCfg_add 1, V.runCfg_one, hc0_step, Option.bind_some] at hct
        rcases this with ⟨ct', hct', hnr⟩
        rw [hct] at hct'; cases hct'; exact hnr
      · by_cases ht2 : t = 1 + w_e.length
        · subst ht2
          rw [V.runCfg_add 1, V.runCfg_one, hc0_step, Option.bind_some, hw_run] at hct
          cases hct; simp [isResetState]
        · by_cases ht3 : t < 1 + w_e.length + 1 + n
          · have hct_eq : V.runCfg (t - (1 + w_e.length + 1))
                ⟨u₀ ++ [.L] ++ (cells.take (w_e.length + 1)).map .cell, .valTally,
                  (cells.drop (w_e.length + 1)).map .cell ++ .R :: v_tail⟩ = some ct := by
              rw [show t = 1 + (w_e.length + (1 + (t - (1 + w_e.length + 1)))) by omega,
                V.runCfg_add 1, V.runCfg_one, hc0_step, Option.bind_some,
                V.runCfg_add w_e.length, hw_run, Option.bind_some,
                V.runCfg_add 1, V.runCfg_one, hhash_step, Option.bind_some] at hct
              exact hct
            rcases ht_nr (t - (1 + w_e.length + 1)) (by omega) with ⟨ct', hct', hnr⟩
            rw [hct_eq] at hct'; cases hct'; exact hnr
          · by_cases ht4 : t = 1 + w_e.length + 1 + n
            · subst ht4
              rw [show 1 + w_e.length + 1 + n = 1 + (w_e.length + (1 + n)) by omega,
                V.runCfg_add 1, V.runCfg_one, hc0_step, Option.bind_some,
                V.runCfg_add w_e.length, hw_run, Option.bind_some,
                V.runCfg_add 1, V.runCfg_one, hhash_step, Option.bind_some, ht_run] at hct
              cases hct; simp [isResetState]
            · by_cases ht5 : t ≤ cells.length + 1
              · rcases Nat.lt_or_eq_of_le ht5 with hlt | heq5
                · have hct_eq : V.runCfg (t - (1 + w_e.length + 1 + n + 1))
                      ⟨u₀ ++ [.L] ++ (cells.take (w_e.length + 2 + n)).map .cell, .valPad,
                        (cells.drop (w_e.length + 2 + n)).map .cell ++ .R :: v_tail⟩ = some ct := by
                    rw [show t = 1 + (w_e.length + (1 + (n + (1 + (t - (1 + w_e.length + 1 + n + 1)))))) by omega,
                      V.runCfg_add 1, V.runCfg_one, hc0_step, Option.bind_some,
                      V.runCfg_add w_e.length, hw_run, Option.bind_some,
                      V.runCfg_add 1, V.runCfg_one, hhash_step, Option.bind_some,
                      V.runCfg_add n, ht_run, Option.bind_some,
                      V.runCfg_add 1, V.runCfg_one, hbang_step, Option.bind_some] at hct
                    exact hct
                  rcases hp_nr (t - (1 + w_e.length + 1 + n + 1)) (by omega) with ⟨ct', hct', hnr⟩
                  rw [hct_eq] at hct'; cases hct'; exact hnr
                · rw [heq5, h_to_R] at hct; cases hct; simp [isResetState]
              · have hct_eq : ∀ k ≤ pre.length,
                    V.runCfg k ⟨u₀ ++ [ClockAlph.L] ++ pre.map ClockAlph.cell, .valRewind,
                      ClockAlph.cell x :: ClockAlph.R :: v_tail⟩ = some ct →
                    isResetState ct.state = false := by
                  have hgen : ∀ (pref : List (ClockCell Digit M.Γ)) (y : ClockCell Digit M.Γ)
                      (p' : List (ClockAlph Digit M.Γ)) (m : ℕ), m ≤ pref.length →
                      ∃ cf, V.runCfg m ⟨u₀ ++ [ClockAlph.L] ++ pref.map ClockAlph.cell, .valRewind,
                          ClockAlph.cell y :: p'⟩ = some cf ∧ cf.state = .valRewind := by
                    intro pref
                    induction pref using List.reverseRecOn with
                    | nil =>
                      intro y p' m hm
                      have hm0 : m = 0 := by simp at hm; omega
                      subst hm0; exact ⟨_, rfl, rfl⟩
                    | append_singleton pref z ih =>
                      intro y p' m hm
                      cases m with
                      | zero => exact ⟨_, rfl, rfl⟩
                      | succ m =>
                        have hne' : u₀ ++ [ClockAlph.L] ++ (pref ++ [z]).map ClockAlph.cell ≠ [] := by simp
                        have hd' : (u₀ ++ [ClockAlph.L] ++ (pref ++ [z]).map ClockAlph.cell).dropLast =
                            u₀ ++ [ClockAlph.L] ++ pref.map ClockAlph.cell := by
                          rw [List.map_append, List.map_singleton, ← List.append_assoc, List.dropLast_concat]
                        have hg' : (u₀ ++ [ClockAlph.L] ++ (pref ++ [z]).map ClockAlph.cell).getLast hne' =
                            ClockAlph.cell z := by
                          simp only [List.map_append, List.map_singleton, ← List.append_assoc, List.getLast_concat]
                        have hstep' : V.stepCfg ⟨u₀ ++ [ClockAlph.L] ++ (pref ++ [z]).map ClockAlph.cell,
                              .valRewind, ClockAlph.cell y :: p'⟩ =
                            some ⟨u₀ ++ [ClockAlph.L] ++ pref.map ClockAlph.cell, .valRewind,
                              ClockAlph.cell z :: ClockAlph.cell y :: p'⟩ := by
                          dsimp only [V, clockedVerifier, FiniteTapeMachine.stepCfg]
                          dsimp only [clockedStep]
                          simp only [hne', ↓reduceDIte, hd', hg']
                        obtain ⟨cf, hcf, hst_cf⟩ := ih z (ClockAlph.cell y :: p') m (by simp at hm; omega)
                        refine ⟨cf, ?_, hst_cf⟩
                        rw [Nat.add_comm, V.runCfg_add 1 m, V.runCfg_one, hstep', Option.bind_some]
                        exact hcf
                  intro k hk hrun_k
                  obtain ⟨cf, hcf, hst_cf⟩ := hgen pre x (ClockAlph.R :: v_tail) k hk
                  rw [hcf] at hrun_k; cases hrun_k; rw [hst_cf]; rfl
                rw [show t = (cells.length + 1) + (1 + (t - (cells.length + 2))) by omega,
                  V.runCfg_add (cells.length + 1), h_to_R, Option.bind_some,
                  V.runCfg_add 1, V.runCfg_one, hR_step, Option.bind_some] at hct
                exact hct_eq _ (by rw [hT_val, ← hcells_len, ← hpre_len] at ht; omega) hct
  · intro acc
    have h1 : 1 + (w_e.length + (1 + (n + (1 + (p + (1 + (pre.length + 1))))))) = T_val := by
      rw [hT_val, ← hcells_len, hpre_len]; omega
    rw [← h1]
    rw [runCfgProd_add V 1 _ c₀ _ (by rw [V.runCfg_one, hc0_step]), runCfgProd_one, hc0_w, one_mul]
    rw [runCfgProd_add V w_e.length _ _ _ hw_run]
    have hw_prod_acc := hscan_w w_e.length le_rfl acc |>.2.2
    rw [hw_prod_acc, List.take_length]
    rw [runCfgProd_add V 1 _ _ _ (by rw [V.runCfg_one, hhash_step]), runCfgProd_one, hhash_w, one_mul]
    rw [runCfgProd_add V n _ _ _ ht_run, ht_prod]
    rw [runCfgProd_add V 1 _ _ _ (by rw [V.runCfg_one, hbang_step]), runCfgProd_one, hbang_w, one_mul]
    rw [runCfgProd_add V p _ _ _ hp_run, hp_prod, htake_all, hdrop_all]
    simp only [List.map_nil, List.nil_append]
    rw [runCfgProd_add V 1 _ _ _ (by rw [V.runCfg_one, hR_step]), runCfgProd_one, hR_w, one_mul]
    exact hrew_prod _

private lemma clocked_sim_one_step {Digit : Type} [Fintype Digit] [DecidableEq Digit]
    (M : OneSidedTM (Option Digit)) {K : Type*} [Field K] {r : ℕ}
    (idxWeight : Digit → Matrix (Fin r) (Fin r) K) (h_idx_inv : ∀ d, IsUnit (idxWeight d).det)
    (closeWeight : Matrix (Fin r) (Fin r) K) (h_close_inv : IsUnit closeWeight.det) :
    ∀ (u₀ v_tail : List (ClockAlph Digit M.Γ)) (w_e : List Digit) (n p : ℕ)
      (st_L : ClockState M.State) (q : M.State)
      (hst : (st_L = .valRewind ∧ q = M.start) ∨ st_L = .simRewind q)
      (hq_ne : q ≠ M.accept)
      (cells : List (ClockCell Digit M.Γ)) (cfg : M.Cfg)
      (hc_len : cells.length = w_e.length + n + 2 + p)
      (hh_lt : cfg.head < cells.length)
      (hstate : cfg.state = q)
      (hlbl : ∀ i (hi : i < cells.length),
        (cells[i]'hi).label = (canonClockLabels w_e n p)[i]'(by rw [canonClockLabels_length]; omega))
      (hwork : ∀ i (hi : i < cells.length), (cells[i]'hi).work = cfg.tape i)
      (hhead : ∀ i (hi : i < cells.length), (cells[i]'hi).hasHead = decide (i = cfg.head))
      (hreach : clockedReachReset M idxWeight h_idx_inv closeWeight h_close_inv
        ⟨u₀, st_L, .L :: cells.map .cell ++ .R :: v_tail⟩),
      ∃ (cfg' : M.Cfg) (cells' : List (ClockCell Digit M.Γ)) (t_step : ℕ)
        (_ : cells'.length = cells.length),
        0 < t_step ∧
        M.stepCfg cfg = some cfg' ∧
        cfg'.head < cells'.length ∧
        (∀ i (hi : i < cells'.length),
          (cells'[i]'hi).label = (canonClockLabels w_e n p)[i]'(by rw [canonClockLabels_length]; omega)) ∧
        (∀ i (hi : i < cells'.length), (cells'[i]'hi).work = cfg'.tape i) ∧
        (∀ i (hi : i < cells'.length), (cells'[i]'hi).hasHead = decide (i = cfg'.head)) ∧
        (clockedVerifier M idxWeight h_idx_inv closeWeight h_close_inv).runCfg t_step
          ⟨u₀, st_L, .L :: cells.map .cell ++ .R :: v_tail⟩ =
          some ⟨u₀, .simRewind cfg'.state, .L :: cells'.map .cell ++ .R :: v_tail⟩ ∧
        (∀ t < t_step, ∃ ct,
          (clockedVerifier M idxWeight h_idx_inv closeWeight h_close_inv).runCfg t
            ⟨u₀, st_L, .L :: cells.map .cell ++ .R :: v_tail⟩ = some ct ∧
          isResetState ct.state = false) ∧
        (∀ acc, runCfgProd (clockedVerifier M idxWeight h_idx_inv closeWeight h_close_inv) t_step
          ⟨u₀, st_L, .L :: cells.map .cell ++ .R :: v_tail⟩ acc = acc) := by
  intro u₀ v_tail w_e n p st_L q hst hq_ne cells cfg hc_len hh_lt hstate hlbl hwork hhead hreach
  let V := clockedVerifier M idxWeight h_idx_inv closeWeight h_close_inv
  have hcells_pos : 0 < cells.length := by omega
  -- Step 1: from `L` into `clockSeek q`
  have hstepL : V.stepCfg ⟨u₀, st_L, .L :: cells.map .cell ++ .R :: v_tail⟩ =
      some ⟨u₀ ++ [.L], .clockSeek q, cells.map .cell ++ .R :: v_tail⟩ := by
    rcases hst with ⟨rfl, rfl⟩ | rfl <;>
      simp [V, clockedVerifier, FiniteTapeMachine.stepCfg, clockedStep, hq_ne]
  have hwL : V.cfgWeight ⟨u₀, st_L, .L :: cells.map .cell ++ .R :: v_tail⟩ = 1 := by
    rcases hst with ⟨rfl, rfl⟩ | rfl <;>
      simp [V, clockedVerifier, FiniteTapeMachine.cfgWeight, clockedWeight]
  have hreach_cs := clocked_reachReset_step M idxWeight h_idx_inv closeWeight h_close_inv
    (fun h => by
      rcases hst with ⟨rfl, rfl⟩ | rfl
      · simp at h
      · cases h.1) hstepL hreach
  -- Must have some cell with `clock = false`, otherwise `clockSeek` walks to `.R` and halts!
  have hex_clk : ∃ j, ∃ hj : j < cells.length, (cells[j]'hj).clock = false := by
    by_contra hall_clk
    push Not at hall_clk
    have hall_t : ∀ i (hi : i < cells.length), (cells[i]'hi).clock = true := fun i hi =>
      Bool.eq_true_of_not_eq_false (hall_clk i hi)
    have hwalk : ∀ k (hk : k ≤ cells.length),
        V.runCfg k ⟨u₀ ++ [.L], .clockSeek q, cells.map .cell ++ .R :: v_tail⟩ =
          some ⟨u₀ ++ [.L] ++ (cells.take k).map .cell, .clockSeek q,
            (cells.drop k).map .cell ++ .R :: v_tail⟩ := by
      intro k hk
      induction k with
      | zero => simp [FiniteTapeMachine.runCfg]
      | succ k ih =>
        have hlt : k < cells.length := by omega
        rw [V.runCfg_add k 1, ih (by omega), Option.bind_some, V.runCfg_one,
          List.drop_eq_getElem_cons hlt, List.map_cons, List.cons_append]
        dsimp only [V, clockedVerifier, FiniteTapeMachine.stepCfg, clockedStep]
        rw [ite_eq_right (by simp [hall_t k hlt]), list_take_add_one_eq_append hlt]
        simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc]
    have hreach_R : clockedReachReset M idxWeight h_idx_inv closeWeight h_close_inv
        ⟨u₀ ++ [.L] ++ cells.map .cell, .clockSeek q, .R :: v_tail⟩ := by
      rcases hreach_cs with ⟨t, c_end, hrun, hs, hl⟩
      have hge : cells.length ≤ t := by
        by_contra hlt
        have hrun_t := hwalk t (by omega)
        rw [hrun_t] at hrun
        cases hrun; cases hs
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hge
      rw [hd, V.runCfg_add, hwalk cells.length le_rfl, Option.bind_some,
        List.take_of_length_le le_rfl, List.drop_eq_nil_of_le le_rfl] at hrun
      exact ⟨d, c_end, hrun, hs, hl⟩
    rcases hreach_R with ⟨d, c_end, hrun, hs, _⟩
    cases d with
    | zero => simp [FiniteTapeMachine.runCfg] at hrun; subst hrun; cases hs
    | succ d =>
      rw [Nat.add_comm, V.runCfg_add 1 d, V.runCfg_one] at hrun
      simp [V, clockedVerifier, FiniteTapeMachine.stepCfg, clockedStep] at hrun
  -- Let `k_clk` be the FIRST index with `clock = false`.
  let k_clk := Nat.find hex_clk
  have hk_spec := Nat.find_spec hex_clk
  have hk_lt : k_clk < cells.length := hk_spec.1
  have hk_clk_f : (cells[k_clk]'hk_lt).clock = false := hk_spec.2
  have hk_prev_t : ∀ i (hi : i < k_clk), (cells[i]'(by omega)).clock = true := fun i hi =>
    Bool.eq_true_of_not_eq_false fun h => Nat.find_min hex_clk hi ⟨by omega, h⟩
  have hwalk_clk : ∀ m (hm : m ≤ k_clk),
      V.runCfg m ⟨u₀ ++ [.L], .clockSeek q, cells.map .cell ++ .R :: v_tail⟩ =
        some ⟨u₀ ++ [.L] ++ (cells.take m).map .cell, .clockSeek q,
          (cells.drop m).map .cell ++ .R :: v_tail⟩ ∧
      ∀ acc, runCfgProd V m ⟨u₀ ++ [.L], .clockSeek q, cells.map .cell ++ .R :: v_tail⟩ acc = acc := by
    intro m hm
    induction m with
    | zero => simp [FiniteTapeMachine.runCfg, runCfgProd]
    | succ m ih =>
      obtain ⟨ih_r, ih_p⟩ := ih (by omega)
      have hlt : m < cells.length := by omega
      have hm_t : (cells[m]'hlt).clock = true := hk_prev_t m (by omega)
      have hst_m : V.stepCfg ⟨u₀ ++ [.L] ++ (cells.take m).map .cell, .clockSeek q,
          (cells.drop m).map .cell ++ .R :: v_tail⟩ =
          some ⟨u₀ ++ [.L] ++ (cells.take (m + 1)).map .cell, .clockSeek q,
            (cells.drop (m + 1)).map .cell ++ .R :: v_tail⟩ := by
        rw [List.drop_eq_getElem_cons hlt, List.map_cons, List.cons_append]
        dsimp only [V, clockedVerifier, FiniteTapeMachine.stepCfg, clockedStep]
        rw [ite_eq_right (by simp [hm_t]), list_take_add_one_eq_append hlt]
        simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc]
      have hw_m : V.cfgWeight ⟨u₀ ++ [.L] ++ (cells.take m).map .cell, .clockSeek q,
          (cells.drop m).map .cell ++ .R :: v_tail⟩ = 1 := by
        rw [List.drop_eq_getElem_cons hlt, List.map_cons, List.cons_append]
        simp [V, clockedVerifier, FiniteTapeMachine.cfgWeight, clockedWeight]
      refine ⟨?_, ?_⟩
      · rw [V.runCfg_add m 1, ih_r, Option.bind_some, V.runCfg_one]; exact hst_m
      · intro acc
        rw [runCfgProd_add V m 1 _ _ ih_r, runCfgProd_one, hw_m, one_mul, ih_p]
  -- Helper for list point update and `.left` rewind to `.L`
  let listSet : List (ClockCell Digit M.Γ) → ℕ → ClockCell Digit M.Γ → List (ClockCell Digit M.Γ) :=
    fun l k x => l.take k ++ [x] ++ l.drop (k + 1)
  have hlistSet_len : ∀ l k x, k < l.length → (listSet l k x).length = l.length := by
    intro l k x hk; simp [listSet, List.length_take, List.length_drop]; omega
  have hlistSet_get : ∀ l k x (hk : k < l.length) i (hi : i < l.length),
      (listSet l k x)[i]'(by rw [hlistSet_len l k x hk]; exact hi) =
        if i = k then x else l[i]'hi := by
    intro l k x hk i hi
    by_cases h1 : i < k
    · have hne : i ≠ k := by omega
      simp only [listSet, List.append_assoc, hne, ↓reduceIte]
      rw [List.getElem_append_left (by simp only [List.length_take]; omega), List.getElem_take]
    · by_cases h2 : i = k
      · subst h2
        simp [listSet, List.append_assoc, List.getElem_append_right, List.length_take,
          Nat.min_eq_left (Nat.le_of_lt hk)]
      · have hne : i ≠ k := h2
        simp only [listSet, List.append_assoc, hne, ↓reduceIte]
        rw [List.getElem_append_right (by simp only [List.length_take]; omega)]
        obtain ⟨d, hd⟩ : ∃ d, i - (l.take k).length = d + 1 := by
          simp only [List.length_take, Nat.min_eq_left (Nat.le_of_lt hk)]
          exact ⟨i - k - 1, by omega⟩
        simp only [List.singleton_append, hd, List.getElem_cons_succ, List.getElem_drop]
        congr 1
        simp only [List.length_take, Nat.min_eq_left (Nat.le_of_lt hk)] at hd
        omega
  have hleft_rew : ∀ (l : List (ClockCell Digit M.Γ)) (k : ℕ) (hk : k < l.length)
      (q_src q_rew : ClockState M.State) (x' : ClockCell Digit M.Γ)
      (hq_rew : q_rew = .valRewind ∨ (∃ q₁, q_rew = .clockRewind q₁) ∨
        (∃ q₁, q_rew = .simRewind q₁) ∨ q_rew = .resetRewind)
      (hstep_at : V.stepCfg ⟨u₀ ++ [ClockAlph.L] ++ (l.take k).map ClockAlph.cell, q_src,
        ClockAlph.cell (l[k]'hk) :: (l.drop (k + 1)).map ClockAlph.cell ++ ClockAlph.R :: v_tail⟩ =
        if h0 : (u₀ ++ [ClockAlph.L] ++ (l.take k).map ClockAlph.cell) = [] then none else
          some ⟨(u₀ ++ [ClockAlph.L] ++ (l.take k).map ClockAlph.cell).dropLast, q_rew,
            (u₀ ++ [ClockAlph.L] ++ (l.take k).map ClockAlph.cell).getLast h0 ::
              ClockAlph.cell x' :: (l.drop (k + 1)).map ClockAlph.cell ++ ClockAlph.R :: v_tail⟩)
      (hw_at : V.cfgWeight ⟨u₀ ++ [ClockAlph.L] ++ (l.take k).map ClockAlph.cell, q_src,
        ClockAlph.cell (l[k]'hk) :: (l.drop (k + 1)).map ClockAlph.cell ++ ClockAlph.R :: v_tail⟩ = 1),
      V.runCfg (k + 1) ⟨u₀ ++ [ClockAlph.L] ++ (l.take k).map ClockAlph.cell, q_src,
        (l.drop k).map ClockAlph.cell ++ ClockAlph.R :: v_tail⟩ =
        some ⟨u₀, q_rew, ClockAlph.L :: (listSet l k x').map ClockAlph.cell ++ ClockAlph.R :: v_tail⟩ ∧
      ∀ acc, runCfgProd V (k + 1) ⟨u₀ ++ [ClockAlph.L] ++ (l.take k).map ClockAlph.cell, q_src,
        (l.drop k).map ClockAlph.cell ++ ClockAlph.R :: v_tail⟩ acc = acc := by
    intro l k hk q_src q_rew x' hq_rew hstep_at hw_at
    have hne : u₀ ++ [ClockAlph.L] ++ (l.take k).map ClockAlph.cell ≠ [] := by simp
    have hst1 : V.stepCfg ⟨u₀ ++ [ClockAlph.L] ++ (l.take k).map ClockAlph.cell, q_src,
        (l.drop k).map ClockAlph.cell ++ ClockAlph.R :: v_tail⟩ =
        some ⟨(u₀ ++ [ClockAlph.L] ++ (l.take k).map ClockAlph.cell).dropLast, q_rew,
          (u₀ ++ [ClockAlph.L] ++ (l.take k).map ClockAlph.cell).getLast hne ::
            ClockAlph.cell x' :: (l.drop (k + 1)).map ClockAlph.cell ++ ClockAlph.R :: v_tail⟩ := by
      rw [List.drop_eq_getElem_cons hk, List.map_cons, hstep_at]
      simp
    have hw1 : V.cfgWeight ⟨u₀ ++ [ClockAlph.L] ++ (l.take k).map ClockAlph.cell, q_src,
        (l.drop k).map ClockAlph.cell ++ ClockAlph.R :: v_tail⟩ = 1 := by
      rw [List.drop_eq_getElem_cons hk, List.map_cons, hw_at]
    cases k with
    | zero =>
      refine ⟨?_, ?_⟩
      · rw [Nat.zero_add, V.runCfg_one, hst1]
        simp [listSet]
      · intro acc
        rw [Nat.zero_add, runCfgProd_one, hw1, one_mul]
    | succ m =>
      have htake_split : l.take (m + 1) = l.take m ++ [l[m]'(by omega)] :=
        list_take_add_one_eq_append (by omega)
      have hd : (u₀ ++ [ClockAlph.L] ++ (l.take (m + 1)).map ClockAlph.cell).dropLast =
          u₀ ++ [ClockAlph.L] ++ (l.take m).map ClockAlph.cell := by
        rw [htake_split, List.map_append, List.map_cons, List.map_nil, ← List.append_assoc, List.dropLast_concat]
      have hg : (u₀ ++ [ClockAlph.L] ++ (l.take (m + 1)).map ClockAlph.cell).getLast hne =
          ClockAlph.cell (l[m]'(by omega)) := by
        simp only [htake_split, List.map_append, List.map_cons, List.map_nil, ← List.append_assoc, List.getLast_concat]
      have hst1' : V.stepCfg ⟨u₀ ++ [ClockAlph.L] ++ (l.take (m + 1)).map ClockAlph.cell, q_src,
          (l.drop (m + 1)).map ClockAlph.cell ++ ClockAlph.R :: v_tail⟩ =
          some ⟨u₀ ++ [ClockAlph.L] ++ (l.take m).map ClockAlph.cell, q_rew,
            ClockAlph.cell (l[m]'(by omega)) :: ClockAlph.cell x' :: (l.drop (m + 2)).map ClockAlph.cell ++ ClockAlph.R :: v_tail⟩ := by
        rw [hst1, hd, hg]
      obtain ⟨hr_rew, hp_rew⟩ := clocked_rewind_cells M idxWeight h_idx_inv closeWeight h_close_inv
        q_rew hq_rew u₀ (l.take m) (l[m]'(by omega)) (ClockAlph.cell x' :: (l.drop (m + 2)).map ClockAlph.cell ++ ClockAlph.R :: v_tail)
      have htake_len : (l.take m).length = m := by simp [List.length_take]; omega
      have hlist_eq : ((l.take m).map ClockAlph.cell) ++ ClockAlph.cell (l[m]'(by omega)) ::
          ClockAlph.cell x' :: (l.drop (m + 2)).map ClockAlph.cell ++ ClockAlph.R :: v_tail =
          (listSet l (m + 1) x').map ClockAlph.cell ++ ClockAlph.R :: v_tail := by
        dsimp only [listSet]
        rw [htake_split, List.map_append, List.map_append, List.map_append,
          List.map_cons, List.map_nil, List.map_cons, List.map_nil,
          show (m + 1) + 1 = m + 2 from rfl]
        simp only [List.append_assoc, List.cons_append, List.nil_append]
      have hlen_m : (m + 1) + 1 = 1 + ((l.take m).length + 1) := by omega
      refine ⟨?_, ?_⟩
      · rw [hlen_m, V.runCfg_add 1 ((l.take m).length + 1), V.runCfg_one, hst1', Option.bind_some]
        simp only [List.append_assoc, List.cons_append] at hr_rew hlist_eq ⊢
        rw [hlist_eq] at hr_rew
        exact hr_rew
      · intro acc
        rw [hlen_m, runCfgProd_add V 1 ((l.take m).length + 1) _ _ (by rw [V.runCfg_one, hst1']),
          runCfgProd_one, hw1, one_mul]
        exact hp_rew acc
  -- Helper: advance `clockedReachReset` along any run whose intermediate states are non-reset.
  have hreach_advance : ∀ {c₀ c₁ : FTMCfg (ClockAlph Digit M.Γ) (ClockState M.State)} {k : ℕ},
      V.runCfg k c₀ = some c₁ →
      (∀ t < k, ∃ ct, V.runCfg t c₀ = some ct ∧ isResetState ct.state = false) →
      clockedReachReset M idxWeight h_idx_inv closeWeight h_close_inv c₀ →
      clockedReachReset M idxWeight h_idx_inv closeWeight h_close_inv c₁ := by
    intro c₀ c₁ k hk hnr ⟨t, c_end, ht, hs, hl⟩
    have hge : k ≤ t := by
      by_contra hlt
      obtain ⟨ct, hct, hfalse⟩ := hnr t (by omega)
      rw [hct] at ht; cases ht
      simp [isResetState, hs] at hfalse
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hge
    rw [hd, V.runCfg_add, hk, Option.bind_some] at ht
    exact ⟨d, c_end, ht, hs, hl⟩
  -- Non-reset property for `hleft_rew` when `q_src` and `q_rew` are non-reset.
  have hleft_rew_nr : ∀ (l : List (ClockCell Digit M.Γ)) (k : ℕ) (hk : k < l.length)
      (q_src q_rew : ClockState M.State) (x' : ClockCell Digit M.Γ)
      (hq_src_nr : isResetState q_src = false)
      (hq_rew : q_rew = .valRewind ∨ (∃ q₁, q_rew = .clockRewind q₁) ∨ (∃ q₁, q_rew = .simRewind q₁))
      (hstep_at : V.stepCfg ⟨u₀ ++ [ClockAlph.L] ++ (l.take k).map ClockAlph.cell, q_src,
        ClockAlph.cell (l[k]'hk) :: (l.drop (k + 1)).map ClockAlph.cell ++ ClockAlph.R :: v_tail⟩ =
        if h0 : (u₀ ++ [ClockAlph.L] ++ (l.take k).map ClockAlph.cell) = [] then none else
          some ⟨(u₀ ++ [ClockAlph.L] ++ (l.take k).map ClockAlph.cell).dropLast, q_rew,
            (u₀ ++ [ClockAlph.L] ++ (l.take k).map ClockAlph.cell).getLast h0 ::
              ClockAlph.cell x' :: (l.drop (k + 1)).map ClockAlph.cell ++ ClockAlph.R :: v_tail⟩),
      ∀ t < k + 1, ∃ ct, V.runCfg t ⟨u₀ ++ [ClockAlph.L] ++ (l.take k).map ClockAlph.cell, q_src,
        (l.drop k).map ClockAlph.cell ++ ClockAlph.R :: v_tail⟩ = some ct ∧ isResetState ct.state = false := by
    intro l k hk q_src q_rew x' hq_src_nr hq_rew hstep_at t ht
    have hrew_nr : isResetState q_rew = false := by
      rcases hq_rew with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
    rcases Nat.eq_zero_or_pos t with rfl | ht_pos
    · exact ⟨_, rfl, hq_src_nr⟩
    · have hne : u₀ ++ [ClockAlph.L] ++ (l.take k).map ClockAlph.cell ≠ [] := by simp
      have hst1 : V.stepCfg ⟨u₀ ++ [ClockAlph.L] ++ (l.take k).map ClockAlph.cell, q_src,
          (l.drop k).map ClockAlph.cell ++ ClockAlph.R :: v_tail⟩ =
          some ⟨(u₀ ++ [ClockAlph.L] ++ (l.take k).map ClockAlph.cell).dropLast, q_rew,
            (u₀ ++ [ClockAlph.L] ++ (l.take k).map ClockAlph.cell).getLast hne ::
              ClockAlph.cell x' :: (l.drop (k + 1)).map ClockAlph.cell ++ ClockAlph.R :: v_tail⟩ := by
        rw [List.drop_eq_getElem_cons hk, List.map_cons, hstep_at]
        simp
      cases k with
      | zero => omega
      | succ m =>
        have htake_split : l.take (m + 1) = l.take m ++ [l[m]'(by omega)] :=
          list_take_add_one_eq_append (by omega)
        have hd : (u₀ ++ [ClockAlph.L] ++ (l.take (m + 1)).map ClockAlph.cell).dropLast =
            u₀ ++ [ClockAlph.L] ++ (l.take m).map ClockAlph.cell := by
          rw [htake_split, List.map_append, List.map_cons, List.map_nil, ← List.append_assoc, List.dropLast_concat]
        have hg : (u₀ ++ [ClockAlph.L] ++ (l.take (m + 1)).map ClockAlph.cell).getLast hne =
            ClockAlph.cell (l[m]'(by omega)) := by
          simp only [htake_split, List.map_append, List.map_cons, List.map_nil, ← List.append_assoc, List.getLast_concat]
        have hst1' : V.stepCfg ⟨u₀ ++ [ClockAlph.L] ++ (l.take (m + 1)).map ClockAlph.cell, q_src,
            (l.drop (m + 1)).map ClockAlph.cell ++ ClockAlph.R :: v_tail⟩ =
            some ⟨u₀ ++ [ClockAlph.L] ++ (l.take m).map ClockAlph.cell, q_rew,
              ClockAlph.cell (l[m]'(by omega)) :: ClockAlph.cell x' :: (l.drop (m + 2)).map ClockAlph.cell ++ ClockAlph.R :: v_tail⟩ := by
          rw [hst1, hd, hg]
        have hstay : ∀ j ≤ m, ∃ cf,
            V.runCfg j ⟨u₀ ++ [ClockAlph.L] ++ (l.take m).map ClockAlph.cell, q_rew,
              ClockAlph.cell (l[m]'(by omega)) :: ClockAlph.cell x' :: (l.drop (m + 2)).map ClockAlph.cell ++ ClockAlph.R :: v_tail⟩ = some cf ∧
            cf.state = q_rew := by
          have hgen : ∀ (pref : List (ClockCell Digit M.Γ)) (y : ClockCell Digit M.Γ)
              (p : List (ClockAlph Digit M.Γ)) (j : ℕ), j ≤ pref.length →
              ∃ cf, V.runCfg j ⟨u₀ ++ [ClockAlph.L] ++ pref.map ClockAlph.cell, q_rew, ClockAlph.cell y :: p⟩ = some cf ∧
                cf.state = q_rew := by
            intro pref
            induction pref using List.reverseRecOn with
            | nil =>
              intro y p j hj
              have hj0 : j = 0 := by simp at hj; omega
              subst hj0; exact ⟨_, rfl, rfl⟩
            | append_singleton pref z ih =>
              intro y p j hj
              cases j with
              | zero => exact ⟨_, rfl, rfl⟩
              | succ j =>
                have hne' : u₀ ++ [ClockAlph.L] ++ (pref ++ [z]).map ClockAlph.cell ≠ [] := by simp
                have hd' : (u₀ ++ [ClockAlph.L] ++ (pref ++ [z]).map ClockAlph.cell).dropLast =
                    u₀ ++ [ClockAlph.L] ++ pref.map ClockAlph.cell := by
                  rw [List.map_append, List.map_singleton, ← List.append_assoc, List.dropLast_concat]
                have hg' : (u₀ ++ [ClockAlph.L] ++ (pref ++ [z]).map ClockAlph.cell).getLast hne' =
                    ClockAlph.cell z := by
                  simp only [List.map_append, List.map_singleton, ← List.append_assoc, List.getLast_concat]
                have hstep' : V.stepCfg ⟨u₀ ++ [ClockAlph.L] ++ (pref ++ [z]).map ClockAlph.cell, q_rew, ClockAlph.cell y :: p⟩ =
                    some ⟨u₀ ++ [ClockAlph.L] ++ pref.map ClockAlph.cell, q_rew, ClockAlph.cell z :: ClockAlph.cell y :: p⟩ := by
                  rcases hq_rew with rfl | ⟨q₁, rfl⟩ | ⟨q₁, rfl⟩ <;> (
                    dsimp only [V, clockedVerifier, FiniteTapeMachine.stepCfg]
                    dsimp only [clockedStep]
                    simp only [hne', ↓reduceDIte, hd', hg'])
                obtain ⟨cf, hcf, hst⟩ := ih z (ClockAlph.cell y :: p) j (by simp at hj; omega)
                refine ⟨cf, ?_, hst⟩
                rw [Nat.add_comm, V.runCfg_add 1 j, V.runCfg_one, hstep', Option.bind_some]
                exact hcf
          intro j hj
          exact hgen (l.take m) (l[m]'(by omega)) _ j (by simp [List.length_take]; omega)
        obtain ⟨cf, hcf, hst_eq⟩ := hstay (t - 1) (by omega)
        refine ⟨cf, ?_, by rw [hst_eq]; exact hrew_nr⟩
        rw [show t = 1 + (t - 1) by omega, V.runCfg_add 1 (t - 1), V.runCfg_one, hst1', Option.bind_some]
        exact hcf
  -- Flip clock bit at `k_clk` and rewind!
  let x_clk' : ClockCell Digit M.Γ := { cells[k_clk]'hk_lt with clock := true }
  let cells₁ : List (ClockCell Digit M.Γ) := listSet cells k_clk x_clk'
  have hcells₁_len : cells₁.length = cells.length := hlistSet_len cells k_clk x_clk' hk_lt
  have hcells₁_get : ∀ i (hi : i < cells₁.length),
      (cells₁[i]'hi).label = (cells[i]'(by omega)).label ∧
      (cells₁[i]'hi).work = (cells[i]'(by omega)).work ∧
      (cells₁[i]'hi).hasHead = (cells[i]'(by omega)).hasHead := by
    intro i hi
    have hi0 : i < cells.length := by omega
    have h := hlistSet_get cells k_clk x_clk' hk_lt i hi0
    simp only [cells₁] at h ⊢
    rw [h]
    split_ifs with heq
    · subst heq; simp [x_clk']
    · simp
  have hclk_step_eq : V.stepCfg ⟨u₀ ++ [ClockAlph.L] ++ (cells.take k_clk).map ClockAlph.cell, .clockSeek q,
      ClockAlph.cell (cells[k_clk]'hk_lt) :: (cells.drop (k_clk + 1)).map ClockAlph.cell ++ ClockAlph.R :: v_tail⟩ =
      if h0 : u₀ ++ [ClockAlph.L] ++ (cells.take k_clk).map ClockAlph.cell = [] then none else
        some ⟨(u₀ ++ [ClockAlph.L] ++ (cells.take k_clk).map ClockAlph.cell).dropLast, .clockRewind q,
          (u₀ ++ [ClockAlph.L] ++ (cells.take k_clk).map ClockAlph.cell).getLast h0 ::
            ClockAlph.cell x_clk' :: (cells.drop (k_clk + 1)).map ClockAlph.cell ++ ClockAlph.R :: v_tail⟩ := by
    rw [List.cons_append]
    dsimp only [V]
    rw [clockedVerifier_stepCfg_cons]
    dsimp only [clockedStep]
    rw [ite_eq_left hk_clk_f]; rfl
  obtain ⟨hclk_rew_run, hclk_rew_prod⟩ := hleft_rew cells k_clk hk_lt (.clockSeek q) (.clockRewind q)
    x_clk' (Or.inr (Or.inl ⟨q, rfl⟩)) hclk_step_eq
    (by simp [V, clockedVerifier, FiniteTapeMachine.cfgWeight, clockedWeight])
  have hclk_rew_nr := hleft_rew_nr cells k_clk hk_lt (.clockSeek q) (.clockRewind q)
    x_clk' (by simp [isResetState]) (Or.inr (Or.inl ⟨q, rfl⟩)) hclk_step_eq
  let T₁ := 1 + k_clk + (k_clk + 1)
  have hto_clkRewL : V.runCfg T₁ ⟨u₀, st_L, .L :: cells.map .cell ++ .R :: v_tail⟩ =
      some ⟨u₀, .clockRewind q, .L :: cells₁.map .cell ++ .R :: v_tail⟩ := by
    obtain ⟨hw_r, _⟩ := hwalk_clk k_clk le_rfl
    rw [show T₁ = (1 + k_clk) + (k_clk + 1) from rfl,
      V.runCfg_add (1 + k_clk) (k_clk + 1), V.runCfg_add 1 k_clk, V.runCfg_one, hstepL,
      Option.bind_some, hw_r, Option.bind_some]
    exact hclk_rew_run
  have hto_clkRewL_prod : ∀ acc, runCfgProd V T₁
      ⟨u₀, st_L, .L :: cells.map .cell ++ .R :: v_tail⟩ acc = acc := by
    intro acc
    obtain ⟨hw_r, hw_p⟩ := hwalk_clk k_clk le_rfl
    rw [show T₁ = (1 + k_clk) + (k_clk + 1) from rfl,
      runCfgProd_add V (1 + k_clk) (k_clk + 1) _ _ (by
        rw [V.runCfg_add 1 k_clk, V.runCfg_one, hstepL, Option.bind_some]; exact hw_r),
      runCfgProd_add V 1 k_clk _ _ (by rw [V.runCfg_one, hstepL]),
      runCfgProd_one, hwL, one_mul, hw_p, hclk_rew_prod]
  have hto_clkRewL_nr : ∀ t < T₁, ∃ ct,
      V.runCfg t ⟨u₀, st_L, .L :: cells.map .cell ++ .R :: v_tail⟩ = some ct ∧
      isResetState ct.state = false := by
    intro t ht
    by_cases ht0 : t = 0
    · subst ht0
      refine ⟨_, rfl, ?_⟩
      rcases hst with ⟨rfl, rfl⟩ | rfl <;> rfl
    · by_cases ht1 : t ≤ 1 + k_clk
      · obtain ⟨hw_r, _⟩ := hwalk_clk (t - 1) (by omega)
        have hst_t : V.runCfg t ⟨u₀, st_L, .L :: cells.map .cell ++ .R :: v_tail⟩ =
            some ⟨u₀ ++ [.L] ++ (cells.take (t - 1)).map .cell, .clockSeek q,
              (cells.drop (t - 1)).map .cell ++ .R :: v_tail⟩ := by
          have ht_eq : 1 + (t - 1) = t := by omega
          conv_lhs => rw [← ht_eq]
          rw [V.runCfg_add 1 (t - 1), V.runCfg_one, hstepL, Option.bind_some]
          exact hw_r
        exact ⟨_, hst_t, rfl⟩
      · obtain ⟨hw_r, _⟩ := hwalk_clk k_clk le_rfl
        obtain ⟨ct, hct, hnr⟩ := hclk_rew_nr (t - (1 + k_clk)) (by omega)
        refine ⟨ct, ?_, hnr⟩
        rw [show t = (1 + k_clk) + (t - (1 + k_clk)) by omega,
          V.runCfg_add (1 + k_clk), V.runCfg_add 1 k_clk, V.runCfg_one, hstepL,
          Option.bind_some, hw_r, Option.bind_some]
        exact hct
  have hreach_clkRewL := hreach_advance hto_clkRewL hto_clkRewL_nr hreach
  -- Step from `.clockRewind q` at `.L` to `.headSeek q true` and scan to `cfg.head`
  have hstep_hs0 : V.stepCfg ⟨u₀, .clockRewind q, .L :: cells₁.map .cell ++ .R :: v_tail⟩ =
      some ⟨u₀ ++ [.L], .headSeek q true, cells₁.map .cell ++ .R :: v_tail⟩ := by
    simp [V, clockedVerifier, FiniteTapeMachine.stepCfg, clockedStep]
  have hw_hs0 : V.cfgWeight ⟨u₀, .clockRewind q, .L :: cells₁.map .cell ++ .R :: v_tail⟩ = 1 := by
    simp [V, clockedVerifier, FiniteTapeMachine.cfgWeight, clockedWeight]
  have hwalk_head : ∀ m (hm : m ≤ cfg.head),
      V.runCfg m ⟨u₀ ++ [.L], .headSeek q true, cells₁.map .cell ++ .R :: v_tail⟩ =
        some ⟨u₀ ++ [.L] ++ (cells₁.take m).map .cell, .headSeek q (decide (m = 0)),
          (cells₁.drop m).map .cell ++ .R :: v_tail⟩ ∧
      ∀ acc, runCfgProd V m ⟨u₀ ++ [.L], .headSeek q true, cells₁.map .cell ++ .R :: v_tail⟩ acc = acc := by
    intro m hm
    induction m with
    | zero => simp [FiniteTapeMachine.runCfg, runCfgProd]
    | succ m ih =>
      obtain ⟨ih_r, ih_p⟩ := ih (by omega)
      have hlt1 : m < cells₁.length := by omega
      have hhh : (cells₁[m]'hlt1).hasHead = false := by
        rw [(hcells₁_get m hlt1).2.2, hhead m (by omega)]
        simp; omega
      have hst_m : V.stepCfg ⟨u₀ ++ [.L] ++ (cells₁.take m).map .cell, .headSeek q (decide (m = 0)),
          (cells₁.drop m).map .cell ++ .R :: v_tail⟩ =
          some ⟨u₀ ++ [.L] ++ (cells₁.take (m + 1)).map .cell, .headSeek q false,
            (cells₁.drop (m + 1)).map .cell ++ .R :: v_tail⟩ := by
        rw [List.drop_eq_getElem_cons hlt1, List.map_cons, List.cons_append]
        dsimp only [V, clockedVerifier, FiniteTapeMachine.stepCfg, clockedStep]
        rw [ite_eq_left hhh, list_take_add_one_eq_append hlt1]
        simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc]
      have hw_m : V.cfgWeight ⟨u₀ ++ [.L] ++ (cells₁.take m).map .cell, .headSeek q (decide (m = 0)),
          (cells₁.drop m).map .cell ++ .R :: v_tail⟩ = 1 := by
        rw [List.drop_eq_getElem_cons hlt1, List.map_cons, List.cons_append]
        simp [V, clockedVerifier, FiniteTapeMachine.cfgWeight, clockedWeight]
      refine ⟨?_, ?_⟩
      · rw [V.runCfg_add m 1, ih_r, Option.bind_some, V.runCfg_one]
        simpa [Nat.add_eq_zero_iff] using hst_m
      · intro acc
        rw [runCfgProd_add V m 1 _ _ ih_r, runCfgProd_one, hw_m, one_mul, ih_p]
  obtain ⟨hhs_r, hhs_p⟩ := hwalk_head cfg.head le_rfl
  let T₂ := 1 + cfg.head
  have hto_head : V.runCfg T₂ ⟨u₀, .clockRewind q, .L :: cells₁.map .cell ++ .R :: v_tail⟩ =
      some ⟨u₀ ++ [.L] ++ (cells₁.take cfg.head).map .cell, .headSeek q (decide (cfg.head = 0)),
        (cells₁.drop cfg.head).map .cell ++ .R :: v_tail⟩ := by
    rw [show T₂ = 1 + cfg.head from rfl, V.runCfg_add 1 cfg.head, V.runCfg_one, hstep_hs0,
      Option.bind_some]
    exact hhs_r
  have hto_head_nr : ∀ t < T₂, ∃ ct,
      V.runCfg t ⟨u₀, .clockRewind q, .L :: cells₁.map .cell ++ .R :: v_tail⟩ = some ct ∧
      isResetState ct.state = false := by
    intro t ht
    cases t with
    | zero => exact ⟨_, rfl, rfl⟩
    | succ t =>
      obtain ⟨hw_r, _⟩ := hwalk_head t (by omega)
      exact ⟨_, by
        rw [Nat.add_comm, V.runCfg_add 1 t, V.runCfg_one, hstep_hs0, Option.bind_some]
        exact hw_r, rfl⟩
  have hreach_head := hreach_advance hto_head hto_head_nr hreach_clkRewL
  have hhd_lt1 : cfg.head < cells₁.length := by omega
  have hhd_hasHead : (cells₁[cfg.head]'hhd_lt1).hasHead = true := by
    rw [(hcells₁_get cfg.head hhd_lt1).2.2, hhead cfg.head hh_lt]; simp
  have hhd_work : (cells₁[cfg.head]'hhd_lt1).work = cfg.tape cfg.head := by
    rw [(hcells₁_get cfg.head hhd_lt1).2.1, hwork cfg.head hh_lt]
  have hMstep : ∃ res, M.step q (decide (cfg.head = 0)) (cfg.tape cfg.head) = some res := by
    cases hm : M.step q (decide (cfg.head = 0)) (cfg.tape cfg.head) with
    | some res => exact ⟨res, rfl⟩
    | none =>
      exfalso
      rcases hreach_head with ⟨t, c_end, hrun, hs, _⟩
      cases t with
      | zero => simp [FiniteTapeMachine.runCfg] at hrun; subst hrun; cases hs
      | succ t =>
        rw [Nat.add_comm, V.runCfg_add 1 t, V.runCfg_one,
          List.drop_eq_getElem_cons hhd_lt1, List.map_cons, List.cons_append] at hrun
        dsimp only [V] at hrun
        rw [clockedVerifier_stepCfg_cons] at hrun
        dsimp only [clockedStep] at hrun
        rw [ite_eq_right (by simp [hhd_hasHead]), hhd_work, hm] at hrun
        simp at hrun
  rcases hMstep with ⟨⟨q', a', dir⟩, hMstep⟩
  have hMstepCfg : M.stepCfg cfg = some ⟨q',
      match dir with | .left => cfg.head - 1 | .stay => cfg.head | .right => cfg.head + 1,
      Function.update cfg.tape cfg.head a'⟩ := by
    cases dir <;> simp [OneSidedTM.stepCfg, hstate, hMstep]
  let cfg' : M.Cfg := ⟨q',
    match dir with | .left => cfg.head - 1 | .stay => cfg.head | .right => cfg.head + 1,
    Function.update cfg.tape cfg.head a'⟩
  have hcombine_nr : ∀ (T₃ : ℕ) (c₂ : FTMCfg (ClockAlph Digit M.Γ) (ClockState M.State)),
      V.runCfg T₂ ⟨u₀, .clockRewind q, .L :: cells₁.map .cell ++ .R :: v_tail⟩ = some c₂ →
      (∀ t < T₃, ∃ ct, V.runCfg t c₂ = some ct ∧ isResetState ct.state = false) →
      ∀ t < T₁ + T₂ + T₃, ∃ ct,
        V.runCfg t ⟨u₀, st_L, .L :: cells.map .cell ++ .R :: v_tail⟩ = some ct ∧
        isResetState ct.state = false := by
    intro T₃ c₂ hc₂ hnr3 t ht
    by_cases h1 : t < T₁
    · exact hto_clkRewL_nr t h1
    · by_cases h2 : t < T₁ + T₂
      · obtain ⟨ct, hct, hnr⟩ := hto_head_nr (t - T₁) (by omega)
        refine ⟨ct, ?_, hnr⟩
        rw [show t = T₁ + (t - T₁) by omega, V.runCfg_add T₁, hto_clkRewL, Option.bind_some]
        exact hct
      · obtain ⟨ct, hct, hnr⟩ := hnr3 (t - (T₁ + T₂)) (by omega)
        refine ⟨ct, ?_, hnr⟩
        rw [show t = (T₁ + T₂) + (t - (T₁ + T₂)) by omega, V.runCfg_add (T₁ + T₂),
          V.runCfg_add T₁ T₂, hto_clkRewL, Option.bind_some, hc₂, Option.bind_some]
        exact hct
  cases dir with
  | stay =>
    let x_new : ClockCell Digit M.Γ := { cells₁[cfg.head]'hhd_lt1 with work := a', hasHead := true }
    let cells' := listSet cells₁ cfg.head x_new
    have hstep_at : V.stepCfg ⟨u₀ ++ [ClockAlph.L] ++ (cells₁.take cfg.head).map ClockAlph.cell,
        .headSeek q (decide (cfg.head = 0)),
        ClockAlph.cell (cells₁[cfg.head]'hhd_lt1) :: (cells₁.drop (cfg.head + 1)).map ClockAlph.cell ++ ClockAlph.R :: v_tail⟩ =
        if h0 : u₀ ++ [ClockAlph.L] ++ (cells₁.take cfg.head).map ClockAlph.cell = [] then none else
          some ⟨(u₀ ++ [ClockAlph.L] ++ (cells₁.take cfg.head).map ClockAlph.cell).dropLast, .simRewind q',
            (u₀ ++ [ClockAlph.L] ++ (cells₁.take cfg.head).map ClockAlph.cell).getLast h0 ::
              ClockAlph.cell x_new :: (cells₁.drop (cfg.head + 1)).map ClockAlph.cell ++ ClockAlph.R :: v_tail⟩ := by
      rw [List.cons_append]
      dsimp only [V]
      rw [clockedVerifier_stepCfg_cons]
      dsimp only [clockedStep]
      rw [ite_eq_right (by simp [hhd_hasHead]), hhd_work, hMstep]
      rfl
    obtain ⟨hrew_r, hrew_p⟩ := hleft_rew cells₁ cfg.head hhd_lt1
      (.headSeek q (decide (cfg.head = 0))) (.simRewind q') x_new
      (Or.inr (Or.inr (Or.inl ⟨q', rfl⟩))) hstep_at
      (by simp [V, clockedVerifier, FiniteTapeMachine.cfgWeight, clockedWeight])
    have hrew_nr := hleft_rew_nr cells₁ cfg.head hhd_lt1
      (.headSeek q (decide (cfg.head = 0))) (.simRewind q') x_new
      rfl (Or.inr (Or.inr ⟨q', rfl⟩)) hstep_at
    refine ⟨cfg', cells', T₁ + T₂ + (cfg.head + 1),
      by simp [cells', hlistSet_len cells₁ cfg.head x_new hhd_lt1, hcells₁_len],
      by omega, hMstepCfg, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [cfg', cells', hlistSet_len cells₁ cfg.head x_new hhd_lt1, hcells₁_len, hh_lt]
    · intro i hi
      have hi1 : i < cells₁.length := by
        simpa [cells', hlistSet_len cells₁ cfg.head x_new hhd_lt1] using hi
      have h := hlistSet_get cells₁ cfg.head x_new hhd_lt1 i hi1
      simp only [cells'] at h ⊢
      rw [h]
      split_ifs with heq
      · subst heq; simp [x_new, (hcells₁_get cfg.head hhd_lt1).1, hlbl cfg.head hh_lt]
      · rw [(hcells₁_get i hi1).1, hlbl i (by omega)]
    · intro i hi
      have hi1 : i < cells₁.length := by
        simpa [cells', hlistSet_len cells₁ cfg.head x_new hhd_lt1] using hi
      have h := hlistSet_get cells₁ cfg.head x_new hhd_lt1 i hi1
      simp only [cells'] at h ⊢
      rw [h]
      split_ifs with heq
      · subst heq; simp [x_new, cfg', Function.update_self]
      · simp [cfg', Function.update_of_ne heq, (hcells₁_get i hi1).2.1, hwork i (by omega)]
    · intro i hi
      have hi1 : i < cells₁.length := by
        simpa [cells', hlistSet_len cells₁ cfg.head x_new hhd_lt1] using hi
      have h := hlistSet_get cells₁ cfg.head x_new hhd_lt1 i hi1
      simp only [cells'] at h ⊢
      rw [h]
      split_ifs with heq
      · subst heq; simp [x_new, cfg']
      · simp [cfg', (hcells₁_get i hi1).2.2, hhead i (by omega)]
    · rw [V.runCfg_add (T₁ + T₂) (cfg.head + 1), V.runCfg_add T₁ T₂, hto_clkRewL, Option.bind_some,
        hto_head, Option.bind_some]
      exact hrew_r
    · exact hcombine_nr (cfg.head + 1) _ hto_head hrew_nr
    · intro acc
      rw [runCfgProd_add V (T₁ + T₂) (cfg.head + 1) _ _ (by
          rw [V.runCfg_add T₁ T₂, hto_clkRewL, Option.bind_some]; exact hto_head),
        runCfgProd_add V T₁ T₂ _ _ hto_clkRewL, hto_clkRewL_prod,
        runCfgProd_add V 1 cfg.head _ _ (by rw [V.runCfg_one, hstep_hs0]),
        runCfgProd_one, hw_hs0, one_mul, hhs_p, hrew_p]
  | right =>
    let x_mid : ClockCell Digit M.Γ := { cells₁[cfg.head]'hhd_lt1 with work := a', hasHead := false }
    let cells₂ := listSet cells₁ cfg.head x_mid
    have hcells₂_len : cells₂.length = cells₁.length := hlistSet_len cells₁ cfg.head x_mid hhd_lt1
    have hstep_hs_r : V.stepCfg ⟨u₀ ++ [.L] ++ (cells₁.take cfg.head).map .cell,
        .headSeek q (decide (cfg.head = 0)),
        (cells₁.drop cfg.head).map .cell ++ .R :: v_tail⟩ =
        some ⟨u₀ ++ [.L] ++ (cells₂.take (cfg.head + 1)).map .cell,
          .placeHeadRight q',
          (cells₂.drop (cfg.head + 1)).map .cell ++ .R :: v_tail⟩ := by
      rw [List.drop_eq_getElem_cons hhd_lt1, List.map_cons, List.cons_append]
      dsimp only [V]
      rw [clockedVerifier_stepCfg_cons]
      dsimp only [clockedStep]
      rw [ite_eq_right (by simp [hhd_hasHead]), hhd_work, hMstep]
      have hlen_pre : (cells₁.take cfg.head ++ [x_mid]).length = cfg.head + 1 := by
        simp [List.length_take]; omega
      have htk : cells₂.take (cfg.head + 1) = cells₁.take cfg.head ++ [x_mid] := by
        dsimp only [cells₂, listSet]
        rw [List.take_append_of_le_length hlen_pre.ge, List.take_of_length_le hlen_pre.le]
      have hdr : cells₂.drop (cfg.head + 1) = cells₁.drop (cfg.head + 1) := by
        dsimp only [cells₂, listSet]
        rw [List.drop_append_of_le_length hlen_pre.ge, List.drop_eq_nil_of_le hlen_pre.le,
          List.nil_append]
      simp only [htk, hdr, List.map_append, List.map_cons, List.map_nil, List.append_assoc]
      rfl
    have hw_hs_r : V.cfgWeight ⟨u₀ ++ [.L] ++ (cells₁.take cfg.head).map .cell,
        .headSeek q (decide (cfg.head = 0)),
        (cells₁.drop cfg.head).map .cell ++ .R :: v_tail⟩ = 1 := by
      rw [List.drop_eq_getElem_cons hhd_lt1, List.map_cons, List.cons_append]
      simp [V, clockedVerifier, FiniteTapeMachine.cfgWeight, clockedWeight]
    have hreach_phr := clocked_reachReset_step M idxWeight h_idx_inv closeWeight h_close_inv
      (fun h => by cases h.1) hstep_hs_r hreach_head
    have hlt_succ : cfg.head + 1 < cells₂.length := by
      by_contra hge
      have hdr : cells₂.drop (cfg.head + 1) = [] := List.drop_eq_nil_of_le (by omega)
      rw [hdr] at hreach_phr
      rcases hreach_phr with ⟨t, c_end, hrun, hs, _⟩
      cases t with
      | zero => simp [FiniteTapeMachine.runCfg] at hrun; subst hrun; cases hs
      | succ t =>
        rw [Nat.add_comm, V.runCfg_add 1 t, V.runCfg_one] at hrun
        simp [V, clockedVerifier, FiniteTapeMachine.stepCfg, clockedStep] at hrun
    let x_new : ClockCell Digit M.Γ := { cells₂[cfg.head + 1]'hlt_succ with hasHead := true }
    let cells' := listSet cells₂ (cfg.head + 1) x_new
    have hstep_phr : V.stepCfg ⟨u₀ ++ [ClockAlph.L] ++ (cells₂.take (cfg.head + 1)).map ClockAlph.cell,
        .placeHeadRight q',
        ClockAlph.cell (cells₂[cfg.head + 1]'hlt_succ) :: (cells₂.drop (cfg.head + 2)).map ClockAlph.cell ++ ClockAlph.R :: v_tail⟩ =
        if h0 : u₀ ++ [ClockAlph.L] ++ (cells₂.take (cfg.head + 1)).map ClockAlph.cell = [] then none else
          some ⟨(u₀ ++ [ClockAlph.L] ++ (cells₂.take (cfg.head + 1)).map ClockAlph.cell).dropLast, .simRewind q',
            (u₀ ++ [ClockAlph.L] ++ (cells₂.take (cfg.head + 1)).map ClockAlph.cell).getLast h0 ::
              ClockAlph.cell x_new :: (cells₂.drop (cfg.head + 2)).map ClockAlph.cell ++ ClockAlph.R :: v_tail⟩ := by
      simp [V, clockedVerifier, FiniteTapeMachine.stepCfg, clockedStep, x_new]
    obtain ⟨hrew_r, hrew_p⟩ := hleft_rew cells₂ (cfg.head + 1) hlt_succ
      (.placeHeadRight q') (.simRewind q') x_new
      (Or.inr (Or.inr (Or.inl ⟨q', rfl⟩))) hstep_phr
      (by simp [V, clockedVerifier, FiniteTapeMachine.cfgWeight, clockedWeight])
    have hrew_nr := hleft_rew_nr cells₂ (cfg.head + 1) hlt_succ
      (.placeHeadRight q') (.simRewind q') x_new
      rfl (Or.inr (Or.inr ⟨q', rfl⟩)) hstep_phr
    have hcells₂_get : ∀ i (hi : i < cells₂.length),
        (cells₂[i]'hi).label = (cells₁[i]'(by omega)).label ∧
        (cells₂[i]'hi).work = (if i = cfg.head then a' else (cells₁[i]'(by omega)).work) ∧
        (cells₂[i]'hi).hasHead = (if i = cfg.head then false else (cells₁[i]'(by omega)).hasHead) := by
      intro i hi
      have hi1 : i < cells₁.length := by omega
      have h := hlistSet_get cells₁ cfg.head x_mid hhd_lt1 i hi1
      simp only [cells₂] at h ⊢
      rw [h]
      split_ifs with heq
      · subst heq; simp [x_mid]
      · simp
    refine ⟨cfg', cells', T₁ + T₂ + (1 + (cfg.head + 2)),
      by simp [cells', hlistSet_len cells₂ (cfg.head + 1) x_new hlt_succ, hcells₂_len, hcells₁_len],
      by omega, hMstepCfg, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [cfg', cells', hlistSet_len cells₂ (cfg.head + 1) x_new hlt_succ, hcells₂_len]; omega
    · intro i hi
      have hi2 : i < cells₂.length := by
        simpa [cells', hlistSet_len cells₂ (cfg.head + 1) x_new hlt_succ] using hi
      have h := hlistSet_get cells₂ (cfg.head + 1) x_new hlt_succ i hi2
      simp only [cells'] at h ⊢
      rw [h]
      split_ifs with heq
      · subst heq; simp [x_new, (hcells₂_get (cfg.head + 1) hlt_succ).1,
          (hcells₁_get (cfg.head + 1) (by omega)).1, hlbl (cfg.head + 1) (by omega)]
      · rw [(hcells₂_get i hi2).1, (hcells₁_get i (by omega)).1, hlbl i (by omega)]
    · intro i hi
      have hi2 : i < cells₂.length := by
        simpa [cells', hlistSet_len cells₂ (cfg.head + 1) x_new hlt_succ] using hi
      have h := hlistSet_get cells₂ (cfg.head + 1) x_new hlt_succ i hi2
      simp only [cells'] at h ⊢
      rw [h]
      split_ifs with heq
      · subst heq
        have hne_hd : cfg.head + 1 ≠ cfg.head := by omega
        simp [x_new, cfg',
          (hcells₂_get (cfg.head + 1) hlt_succ).2.1,
          (hcells₁_get (cfg.head + 1) (by omega)).2.1, hwork (cfg.head + 1) (by omega)]
      · rw [(hcells₂_get i hi2).2.1]
        split_ifs with heq0
        · subst heq0; simp [cfg', Function.update_self]
        · simp [cfg', Function.update_of_ne heq0, (hcells₁_get i (by omega)).2.1, hwork i (by omega)]
    · intro i hi
      have hi2 : i < cells₂.length := by
        simpa [cells', hlistSet_len cells₂ (cfg.head + 1) x_new hlt_succ] using hi
      have h := hlistSet_get cells₂ (cfg.head + 1) x_new hlt_succ i hi2
      simp only [cells'] at h ⊢
      rw [h]
      split_ifs with heq
      · subst heq; simp [x_new, cfg']
      · rw [(hcells₂_get i hi2).2.2]
        split_ifs with heq0
        · subst heq0; simp [cfg']
        · have hne1 : i ≠ cfg.head + 1 := heq
          simp [cfg', hne1, (hcells₁_get i (by omega)).2.2, hhead i (by omega), heq0]
    · rw [V.runCfg_add (T₁ + T₂) (1 + (cfg.head + 2)), V.runCfg_add T₁ T₂,
        hto_clkRewL, Option.bind_some, hto_head, Option.bind_some,
        V.runCfg_add 1 (cfg.head + 2), V.runCfg_one, hstep_hs_r, Option.bind_some]
      exact hrew_r
    · refine hcombine_nr (1 + (cfg.head + 2)) _ hto_head fun t ht => ?_
      cases t with
      | zero => exact ⟨_, rfl, rfl⟩
      | succ t =>
        obtain ⟨ct, hct, hnr⟩ := hrew_nr t (by omega)
        refine ⟨ct, ?_, hnr⟩
        rw [Nat.add_comm, V.runCfg_add 1 t, V.runCfg_one, hstep_hs_r, Option.bind_some]
        exact hct
    · intro acc
      rw [runCfgProd_add V (T₁ + T₂) (1 + (cfg.head + 2)) _ _ (by
          rw [V.runCfg_add T₁ T₂, hto_clkRewL, Option.bind_some]; exact hto_head),
        runCfgProd_add V T₁ T₂ _ _ hto_clkRewL, hto_clkRewL_prod,
        runCfgProd_add V 1 cfg.head _ _ (by rw [V.runCfg_one, hstep_hs0]),
        runCfgProd_one, hw_hs0, one_mul, hhs_p,
        runCfgProd_add V 1 (cfg.head + 2) _ _ (by rw [V.runCfg_one, hstep_hs_r]),
        runCfgProd_one, hw_hs_r, one_mul, hrew_p]
  | left =>
    have hnot_zero : cfg.head ≠ 0 := by
      intro hz
      exact absurd rfl (M.no_left_at_zero q (cfg.tape cfg.head) q' a' .left (by simpa [hz] using hMstep))
    obtain ⟨h₀, hh₀⟩ : ∃ h₀, cfg.head = h₀ + 1 := Nat.exists_eq_add_one.mpr (Nat.pos_of_ne_zero hnot_zero)
    let x_mid : ClockCell Digit M.Γ := { cells₁[cfg.head]'hhd_lt1 with work := a', hasHead := false }
    let cells₂ := listSet cells₁ cfg.head x_mid
    have hcells₂_len : cells₂.length = cells₁.length := hlistSet_len cells₁ cfg.head x_mid hhd_lt1
    have hlt_h₀ : h₀ < cells₂.length := by omega
    have htake_split : cells₁.take cfg.head = cells₁.take h₀ ++ [cells₁[h₀]'(by omega)] := by
      rw [hh₀]; exact list_take_add_one_eq_append (by omega)
    have hstep_hs_l : V.stepCfg ⟨u₀ ++ [ClockAlph.L] ++ (cells₁.take cfg.head).map ClockAlph.cell,
        .headSeek q (decide (cfg.head = 0)),
        (cells₁.drop cfg.head).map ClockAlph.cell ++ ClockAlph.R :: v_tail⟩ =
        some ⟨u₀ ++ [ClockAlph.L] ++ (cells₂.take h₀).map ClockAlph.cell,
          .placeHeadLeft q',
          (cells₂.drop h₀).map ClockAlph.cell ++ ClockAlph.R :: v_tail⟩ := by
      rw [List.drop_eq_getElem_cons hhd_lt1, List.map_cons, List.cons_append]
      dsimp only [V]
      rw [clockedVerifier_stepCfg_cons]
      dsimp only [clockedStep]
      rw [ite_eq_right (by simp [hhd_hasHead]), hhd_work, hMstep]
      dsimp only
      rw [ite_eq_right (by simp [hnot_zero])]
      have hne : u₀ ++ [ClockAlph.L] ++ (cells₁.take cfg.head).map ClockAlph.cell ≠ [] := by simp
      have htk2 : cells₂.take h₀ = cells₁.take h₀ := by
        simp only [cells₂, listSet, List.append_assoc]
        rw [List.take_append_of_le_length (by simp [List.length_take, hh₀]; omega),
          List.take_take, Nat.min_eq_left (by omega)]
      have hget2 : cells₂[h₀]'hlt_h₀ = cells₁[h₀]'(by omega) := by
        have := hlistSet_get cells₁ cfg.head x_mid hhd_lt1 h₀ (by omega)
        simp only [cells₂, hh₀] at this ⊢
        simpa [show h₀ ≠ h₀ + 1 by omega] using this
      have hd : (u₀ ++ [ClockAlph.L] ++ (cells₁.take cfg.head).map ClockAlph.cell).dropLast =
          u₀ ++ [ClockAlph.L] ++ (cells₂.take h₀).map ClockAlph.cell := by
        rw [htake_split, List.map_append, List.map_cons, List.map_nil, ← List.append_assoc,
          List.dropLast_concat, htk2]
      have hg : (u₀ ++ [ClockAlph.L] ++ (cells₁.take cfg.head).map ClockAlph.cell).getLast hne =
          ClockAlph.cell (cells₂[h₀]'hlt_h₀) := by
        simp only [htake_split, List.map_append, List.map_cons, List.map_nil, ← List.append_assoc,
          List.getLast_concat, hget2]
      have hdr2 : cells₂.drop h₀ =
          cells₂[h₀]'hlt_h₀ :: x_mid :: cells₁.drop (cfg.head + 1) := by
        simp only [cells₂, listSet, htake_split, List.append_assoc]
        rw [List.drop_append_of_le_length (by simp [List.length_take]; omega)]
        simp [List.length_take, Nat.min_eq_left (by omega : h₀ ≤ cells₁.length)]
      dsimp only
      rw [dite_eq_right hne, hd, hg, hdr2]
      simp only [List.map_cons, List.cons_append, List.append_assoc]
      rfl
    have hw_hs_l : V.cfgWeight ⟨u₀ ++ [.L] ++ (cells₁.take cfg.head).map .cell,
        .headSeek q (decide (cfg.head = 0)),
        (cells₁.drop cfg.head).map .cell ++ .R :: v_tail⟩ = 1 := by
      rw [List.drop_eq_getElem_cons hhd_lt1, List.map_cons, List.cons_append]
      simp [V, clockedVerifier, FiniteTapeMachine.cfgWeight, clockedWeight]
    let x_new : ClockCell Digit M.Γ := { cells₂[h₀]'hlt_h₀ with hasHead := true }
    let cells' := listSet cells₂ h₀ x_new
    have hstep_phl : V.stepCfg ⟨u₀ ++ [ClockAlph.L] ++ (cells₂.take h₀).map ClockAlph.cell,
        .placeHeadLeft q',
        ClockAlph.cell (cells₂[h₀]'hlt_h₀) :: (cells₂.drop (h₀ + 1)).map ClockAlph.cell ++ ClockAlph.R :: v_tail⟩ =
        if h0 : u₀ ++ [ClockAlph.L] ++ (cells₂.take h₀).map ClockAlph.cell = [] then none else
          some ⟨(u₀ ++ [ClockAlph.L] ++ (cells₂.take h₀).map ClockAlph.cell).dropLast, .simRewind q',
            (u₀ ++ [ClockAlph.L] ++ (cells₂.take h₀).map ClockAlph.cell).getLast h0 ::
              ClockAlph.cell x_new :: (cells₂.drop (h₀ + 1)).map ClockAlph.cell ++ ClockAlph.R :: v_tail⟩ := by
      simp [V, clockedVerifier, FiniteTapeMachine.stepCfg, clockedStep, x_new]
    obtain ⟨hrew_r, hrew_p⟩ := hleft_rew cells₂ h₀ hlt_h₀
      (.placeHeadLeft q') (.simRewind q') x_new
      (Or.inr (Or.inr (Or.inl ⟨q', rfl⟩))) hstep_phl
      (by simp [V, clockedVerifier, FiniteTapeMachine.cfgWeight, clockedWeight])
    have hrew_nr := hleft_rew_nr cells₂ h₀ hlt_h₀
      (.placeHeadLeft q') (.simRewind q') x_new
      rfl (Or.inr (Or.inr ⟨q', rfl⟩)) hstep_phl
    have hcells₂_get : ∀ i (hi : i < cells₂.length),
        (cells₂[i]'hi).label = (cells₁[i]'(by omega)).label ∧
        (cells₂[i]'hi).work = (if i = cfg.head then a' else (cells₁[i]'(by omega)).work) ∧
        (cells₂[i]'hi).hasHead = (if i = cfg.head then false else (cells₁[i]'(by omega)).hasHead) := by
      intro i hi
      have hi1 : i < cells₁.length := by omega
      have h := hlistSet_get cells₁ cfg.head x_mid hhd_lt1 i hi1
      simp only [cells₂] at h ⊢
      rw [h]
      split_ifs with heq
      · subst heq; simp [x_mid]
      · simp
    refine ⟨cfg', cells', T₁ + T₂ + (1 + (h₀ + 1)),
      by simp [cells', hlistSet_len cells₂ h₀ x_new hlt_h₀, hcells₂_len, hcells₁_len],
      by omega, hMstepCfg, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [cfg', cells', hlistSet_len cells₂ h₀ x_new hlt_h₀, hcells₂_len]; omega
    · intro i hi
      have hi2 : i < cells₂.length := by
        simpa [cells', hlistSet_len cells₂ h₀ x_new hlt_h₀] using hi
      have h := hlistSet_get cells₂ h₀ x_new hlt_h₀ i hi2
      simp only [cells'] at h ⊢
      rw [h]
      split_ifs with heq
      · have hxl : x_new.label = (cells₂[h₀]'hlt_h₀).label := rfl
        rw [hxl, (hcells₂_get h₀ hlt_h₀).1, (hcells₁_get h₀ (by omega)).1, hlbl h₀ (by omega)]
        simp only [heq]
      · rw [(hcells₂_get i hi2).1, (hcells₁_get i (by omega)).1, hlbl i (by omega)]
    · intro i hi
      have hi2 : i < cells₂.length := by
        simpa [cells', hlistSet_len cells₂ h₀ x_new hlt_h₀] using hi
      have h := hlistSet_get cells₂ h₀ x_new hlt_h₀ i hi2
      simp only [cells'] at h ⊢
      rw [h]
      split_ifs with heq
      · rw [heq]
        have hne_hd : h₀ ≠ cfg.head := by omega
        simp [x_new, cfg', hne_hd,
          (hcells₂_get h₀ hlt_h₀).2.1,
          (hcells₁_get h₀ (by omega)).2.1, hwork h₀ (by omega)]
      · rw [(hcells₂_get i hi2).2.1]
        split_ifs with heq0
        · subst heq0; simp [cfg', Function.update_self]
        · simp [cfg', Function.update_of_ne heq0, (hcells₁_get i (by omega)).2.1, hwork i (by omega)]
    · intro i hi
      have hi2 : i < cells₂.length := by
        simpa [cells', hlistSet_len cells₂ h₀ x_new hlt_h₀] using hi
      have h := hlistSet_get cells₂ h₀ x_new hlt_h₀ i hi2
      simp only [cells'] at h ⊢
      rw [h]
      split_ifs with heq
      · subst heq; simp [x_new, cfg', hh₀]
      · rw [(hcells₂_get i hi2).2.2]
        split_ifs with heq0
        · subst heq0; simp [cfg', hh₀]
        · have hne0 : i ≠ h₀ + 1 := by omega
          simp [cfg', hh₀, decide_eq_false hne0, decide_eq_false heq,
            (hcells₁_get i (by omega)).2.2, hhead i (by omega)]
    · rw [V.runCfg_add (T₁ + T₂) (1 + (h₀ + 1)), V.runCfg_add T₁ T₂,
        hto_clkRewL, Option.bind_some, hto_head, Option.bind_some,
        V.runCfg_add 1 (h₀ + 1), V.runCfg_one, hstep_hs_l, Option.bind_some]
      exact hrew_r
    · refine hcombine_nr (1 + (h₀ + 1)) _ hto_head fun t ht => ?_
      cases t with
      | zero => exact ⟨_, rfl, rfl⟩
      | succ t =>
        obtain ⟨ct, hct, hnr⟩ := hrew_nr t (by omega)
        refine ⟨ct, ?_, hnr⟩
        rw [Nat.add_comm, V.runCfg_add 1 t, V.runCfg_one, hstep_hs_l, Option.bind_some]
        exact hct
    · intro acc
      rw [runCfgProd_add V (T₁ + T₂) (1 + (h₀ + 1)) _ _ (by
          rw [V.runCfg_add T₁ T₂, hto_clkRewL, Option.bind_some]; exact hto_head),
        runCfgProd_add V T₁ T₂ _ _ hto_clkRewL, hto_clkRewL_prod,
        runCfgProd_add V 1 cfg.head _ _ (by rw [V.runCfg_one, hstep_hs0]),
        runCfgProd_one, hw_hs0, one_mul, hhs_p,
        runCfgProd_add V 1 (h₀ + 1) _ _ (by rw [V.runCfg_one, hstep_hs_l]),
        runCfgProd_one, hw_hs_l, one_mul, hrew_p]

private lemma clocked_sim_phase_sound {Digit : Type} [Fintype Digit] [DecidableEq Digit]
    (M : OneSidedTM (Option Digit)) {K : Type*} [Field K] {r : ℕ}
    (idxWeight : Digit → Matrix (Fin r) (Fin r) K) (h_idx_inv : ∀ d, IsUnit (idxWeight d).det)
    (closeWeight : Matrix (Fin r) (Fin r) K) (h_close_inv : IsUnit closeWeight.det) :
    ∀ (t_rem : ℕ) (u₀ v_tail : List (ClockAlph Digit M.Γ)) (w_e : List Digit) (n p : ℕ)
      (st_L : ClockState M.State) (q : M.State)
      (hst : (st_L = .valRewind ∧ q = M.start) ∨ st_L = .simRewind q)
      (cells : List (ClockCell Digit M.Γ)) (cfg : M.Cfg)
      (hc_len : cells.length = w_e.length + n + 2 + p)
      (hh_lt : cfg.head < cells.length)
      (hstate : cfg.state = q)
      (hlbl : ∀ i (hi : i < cells.length),
        (cells[i]'hi).label = (canonClockLabels w_e n p)[i]'(by rw [canonClockLabels_length]; omega))
      (hwork : ∀ i (hi : i < cells.length), (cells[i]'hi).work = cfg.tape i)
      (hhead : ∀ i (hi : i < cells.length), (cells[i]'hi).hasHead = decide (i = cfg.head))
      (c_end : FTMCfg (ClockAlph Digit M.Γ) (ClockState M.State))
      (hrun : (clockedVerifier M idxWeight h_idx_inv closeWeight h_close_inv).runCfg t_rem
        ⟨u₀, st_L, .L :: cells.map .cell ++ .R :: v_tail⟩ = some c_end)
      (hs_end : c_end.state = .resetRewind) (hl_end : c_end.right.head? = some .L),
      ∃ (k_tm t_sim : ℕ) (cfg_acc : M.Cfg) (cells_end : List (ClockCell Digit M.Γ))
        (_ : cells_end.length = cells.length),
        t_sim ≤ t_rem ∧
        M.runSteps k_tm cfg = some cfg_acc ∧ cfg_acc.state = M.accept ∧
        (∀ i (hi : i < cells_end.length),
          (cells_end[i]'hi).label = (canonClockLabels w_e n p)[i]'(by rw [canonClockLabels_length]; omega)) ∧
        (clockedVerifier M idxWeight h_idx_inv closeWeight h_close_inv).runCfg t_sim
          ⟨u₀, st_L, .L :: cells.map .cell ++ .R :: v_tail⟩ =
          some ⟨u₀ ++ [.L], .resetScan true, cells_end.map .cell ++ .R :: v_tail⟩ ∧
        (∀ t < t_sim, ∃ ct,
          (clockedVerifier M idxWeight h_idx_inv closeWeight h_close_inv).runCfg t
            ⟨u₀, st_L, .L :: cells.map .cell ++ .R :: v_tail⟩ = some ct ∧
          isResetState ct.state = false) ∧
        (∀ acc, runCfgProd (clockedVerifier M idxWeight h_idx_inv closeWeight h_close_inv) t_sim
          ⟨u₀, st_L, .L :: cells.map .cell ++ .R :: v_tail⟩ acc = acc) := by
  intro t_rem
  induction t_rem using Nat.strong_induction_on with
  | ind t_rem ih =>
    intro u₀ v_tail w_e n p st_L q hst cells cfg hc_len hh_lt hstate hlbl hwork hhead
      c_end hrun hs_end hl_end
    let V := clockedVerifier M idxWeight h_idx_inv closeWeight h_close_inv
    by_cases hacc : q = M.accept
    · have hstep_acc : V.stepCfg ⟨u₀, st_L, .L :: cells.map .cell ++ .R :: v_tail⟩ =
          some ⟨u₀ ++ [.L], .resetScan true, cells.map .cell ++ .R :: v_tail⟩ := by
        rcases hst with ⟨rfl, rfl⟩ | rfl <;>
          simp [V, clockedVerifier, FiniteTapeMachine.stepCfg, clockedStep, hacc]
      have hw_acc : V.cfgWeight ⟨u₀, st_L, .L :: cells.map .cell ++ .R :: v_tail⟩ = 1 := by
        rcases hst with ⟨rfl, rfl⟩ | rfl <;>
          simp [V, clockedVerifier, FiniteTapeMachine.cfgWeight, clockedWeight]
      have ht_pos : 1 ≤ t_rem := by
        cases t_rem with
        | zero =>
          simp [FiniteTapeMachine.runCfg] at hrun; subst hrun
          rcases hst with ⟨rfl, _⟩ | rfl <;> cases hs_end
        | succ t' => omega
      refine ⟨0, 1, cfg, cells, rfl, ht_pos, rfl, by rw [hstate, hacc], hlbl,
        by rw [V.runCfg_one, hstep_acc], ?_, fun acc => by rw [runCfgProd_one, hw_acc, one_mul]⟩
      intro t ht
      have ht0 : t = 0 := by omega
      subst ht0
      refine ⟨_, rfl, ?_⟩
      rcases hst with ⟨rfl, _⟩ | rfl <;> rfl
    · have hreach : clockedReachReset M idxWeight h_idx_inv closeWeight h_close_inv
          ⟨u₀, st_L, .L :: cells.map .cell ++ .R :: v_tail⟩ :=
        ⟨t_rem, c_end, hrun, hs_end, hl_end⟩
      obtain ⟨cfg', cells', t_step, hc'_len, ht_step_pos, hMstep, hh'_lt, hlbl', hwork', hhead',
        hrun_step, hnr_step, hprod_step⟩ :=
        clocked_sim_one_step M idxWeight h_idx_inv closeWeight h_close_inv u₀ v_tail w_e n p st_L q
          hst hacc cells cfg hc_len hh_lt hstate hlbl hwork hhead hreach
      have ht_step_le : t_step ≤ t_rem := by
        by_contra hlt
        obtain ⟨ct, hct, hfalse⟩ := hnr_step t_rem (by omega)
        rw [hct] at hrun; cases hrun
        simp [isResetState, hs_end] at hfalse
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le ht_step_le
      rw [hd, V.runCfg_add, hrun_step, Option.bind_some] at hrun
      obtain ⟨k_tm, t_sim', cfg_acc, cells_end, hc_end_len, ht_sim_le, hMrun', hacc',
        hlbl_end, hrun_end, hnr_end, hprod_end⟩ :=
        ih d (by omega) u₀ v_tail w_e n p (.simRewind cfg'.state) cfg'.state (Or.inr rfl)
          cells' cfg' (by rw [hc'_len, hc_len]) hh'_lt rfl hlbl' hwork' hhead' c_end hrun hs_end hl_end
      refine ⟨k_tm + 1, t_step + t_sim', cfg_acc, cells_end, by rw [hc_end_len, hc'_len], by omega,
        ?_, hacc', hlbl_end, ?_, ?_, ?_⟩
      · rw [OneSidedTM.runSteps.eq_def]; simp only [hMstep, Option.bind_some]; exact hMrun'
      · rw [V.runCfg_add, hrun_step, Option.bind_some]; exact hrun_end
      · intro t ht
        by_cases h1 : t < t_step
        · exact hnr_step t h1
        · obtain ⟨ct, hct, hnr⟩ := hnr_end (t - t_step) (by omega)
          refine ⟨ct, ?_, hnr⟩
          rw [show t = t_step + (t - t_step) by omega, V.runCfg_add, hrun_step, Option.bind_some]
          exact hct
      · intro acc; rw [runCfgProd_add V t_step t_sim' _ _ hrun_step, hprod_step, hprod_end]

private lemma clocked_reset_phase_run {Digit : Type} [Fintype Digit] [DecidableEq Digit]
    (M : OneSidedTM (Option Digit)) {K : Type*} [Field K] {r : ℕ}
    (idxWeight : Digit → Matrix (Fin r) (Fin r) K) (h_idx_inv : ∀ d, IsUnit (idxWeight d).det)
    (closeWeight : Matrix (Fin r) (Fin r) K) (h_close_inv : IsUnit closeWeight.det)
    (u₀ v_tail : List (ClockAlph Digit M.Γ)) (w_e : List Digit) (n p : ℕ)
    (cells : List (ClockCell Digit M.Γ))
    (hc_len : cells.length = w_e.length + n + 2 + p)
    (hlbl : ∀ i (hi : i < cells.length),
      (cells[i]'hi).label = (canonClockLabels w_e n p)[i]'(by rw [canonClockLabels_length]; omega)) :
    let V := clockedVerifier M idxWeight h_idx_inv closeWeight h_close_inv
    let initCells := canonInitCells M w_e n p
    let T_rst := 2 * cells.length + 1
    V.runCfg T_rst ⟨u₀ ++ [.L], .resetScan true, cells.map .cell ++ .R :: v_tail⟩ =
      some ⟨u₀, .resetRewind, .L :: initCells.map .cell ++ .R :: v_tail⟩ ∧
    (∀ t < T_rst, ∃ ct,
      V.runCfg t ⟨u₀ ++ [.L], .resetScan true, cells.map .cell ++ .R :: v_tail⟩ = some ct ∧
      ¬ (ct.state = .resetRewind ∧ ct.right.head? = some .L)) ∧
    (∀ acc, runCfgProd V T_rst
      ⟨u₀ ++ [.L], .resetScan true, cells.map .cell ++ .R :: v_tail⟩ acc = acc) := by
  intro V initCells T_rst
  have hinit_len : initCells.length = cells.length := by
    rw [canonInitCells_length, hc_len]
  have hcells_pos : 0 < cells.length := by omega
  have hscan : ∀ m (hm : m ≤ cells.length),
      V.runCfg m ⟨u₀ ++ [.L], .resetScan true, cells.map .cell ++ .R :: v_tail⟩ =
        some ⟨u₀ ++ [.L] ++ (initCells.take m).map .cell, .resetScan (decide (m = 0)),
          (cells.drop m).map .cell ++ .R :: v_tail⟩ ∧
      (∀ t < m, ∃ ct,
        V.runCfg t ⟨u₀ ++ [.L], .resetScan true, cells.map .cell ++ .R :: v_tail⟩ = some ct ∧
        ¬ (ct.state = .resetRewind ∧ ct.right.head? = some .L)) ∧
      ∀ acc, runCfgProd V m
        ⟨u₀ ++ [.L], .resetScan true, cells.map .cell ++ .R :: v_tail⟩ acc = acc := by
    intro m hm
    induction m with
    | zero => simp [FiniteTapeMachine.runCfg, runCfgProd]
    | succ m ih =>
      obtain ⟨ih_r, ih_nr, ih_p⟩ := ih (by omega)
      have hlt : m < cells.length := by omega
      have hlt_i : m < (canonClockLabels w_e n p).length := by rw [canonClockLabels_length]; omega
      have hget_init : initCells[m]'(by omega) =
          ⟨(cells[m]'hlt).label, (cells[m]'hlt).label.initWork M, decide (m = 0), false⟩ := by
        simpa [initCells, hlbl m hlt] using canonInitCells_getElem M w_e n p m hlt_i
      have hst : V.stepCfg ⟨u₀ ++ [.L] ++ (initCells.take m).map .cell, .resetScan (decide (m = 0)),
          (cells.drop m).map .cell ++ .R :: v_tail⟩ =
          some ⟨u₀ ++ [.L] ++ (initCells.take (m + 1)).map .cell, .resetScan false,
            (cells.drop (m + 1)).map .cell ++ .R :: v_tail⟩ := by
        rw [List.drop_eq_getElem_cons hlt, List.map_cons, List.cons_append]
        simp [V, clockedVerifier, FiniteTapeMachine.stepCfg, clockedStep,
          list_take_add_one_eq_append (by omega : m < initCells.length), hget_init,
          List.map_append, List.append_assoc]
      have hw : V.cfgWeight ⟨u₀ ++ [.L] ++ (initCells.take m).map .cell, .resetScan (decide (m = 0)),
          (cells.drop m).map .cell ++ .R :: v_tail⟩ = 1 := by
        rw [List.drop_eq_getElem_cons hlt, List.map_cons, List.cons_append]
        simp [V, clockedVerifier, FiniteTapeMachine.cfgWeight, clockedWeight]
      refine ⟨?_, ?_, ?_⟩
      · rw [V.runCfg_add m 1, ih_r, Option.bind_some, V.runCfg_one]
        simpa [Nat.add_eq_zero_iff] using hst
      · intro t ht
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp ht) with hlt_t | rfl
        · exact ih_nr t hlt_t
        · exact ⟨_, ih_r, fun h => by cases h.1⟩
      · intro acc
        rw [runCfgProd_add V m 1 _ _ ih_r, runCfgProd_one, hw, one_mul, ih_p]
  obtain ⟨hscan_r, hscan_nr, hscan_p⟩ := hscan cells.length le_rfl
  have htake_all : initCells.take cells.length = initCells := List.take_of_length_le (by omega)
  have hdrop_all : cells.drop cells.length = [] := List.drop_eq_nil_of_le le_rfl
  obtain ⟨pre, x, hinit_eq⟩ : ∃ pre x, initCells = pre ++ [x] :=
    ⟨initCells.dropLast, initCells.getLast (List.ne_nil_of_length_pos (by omega)),
      (List.dropLast_append_getLast (List.ne_nil_of_length_pos (by omega))).symm⟩
  have hpre_len : pre.length + 1 = cells.length := by
    have := congrArg List.length hinit_eq; simp at this; omega
  have hR_step : V.stepCfg ⟨u₀ ++ [ClockAlph.L] ++ initCells.map ClockAlph.cell,
      .resetScan (decide (cells.length = 0)), ClockAlph.R :: v_tail⟩ =
      some ⟨u₀ ++ [ClockAlph.L] ++ pre.map ClockAlph.cell, .resetRewind,
        ClockAlph.cell x :: ClockAlph.R :: v_tail⟩ := by
    have hne : u₀ ++ [ClockAlph.L] ++ initCells.map ClockAlph.cell ≠ [] := by simp
    have hd : (u₀ ++ [ClockAlph.L] ++ initCells.map ClockAlph.cell).dropLast =
        u₀ ++ [ClockAlph.L] ++ pre.map ClockAlph.cell := by
      rw [hinit_eq, List.map_append, List.map_singleton, ← List.append_assoc, List.dropLast_concat]
    have hg : (u₀ ++ [ClockAlph.L] ++ initCells.map ClockAlph.cell).getLast hne = ClockAlph.cell x := by
      simp only [hinit_eq, List.map_append, List.map_singleton, ← List.append_assoc, List.getLast_concat]
    dsimp only [V, clockedVerifier, FiniteTapeMachine.stepCfg]
    dsimp only [clockedStep]
    simp only [hne, ↓reduceDIte, hd, hg]
  have hR_w : V.cfgWeight ⟨u₀ ++ [.L] ++ initCells.map .cell, .resetScan (decide (cells.length = 0)),
      .R :: v_tail⟩ = 1 := by
    simp [V, clockedVerifier, FiniteTapeMachine.cfgWeight, clockedWeight]
  obtain ⟨hrew_r, hrew_p⟩ := clocked_rewind_cells M idxWeight h_idx_inv closeWeight h_close_inv
    .resetRewind (Or.inr (Or.inr (Or.inr rfl))) u₀ pre x (.R :: v_tail)
  have hrew_stay : ∀ k ≤ pre.length, ∃ ct,
      V.runCfg k ⟨u₀ ++ [.L] ++ pre.map .cell, .resetRewind, .cell x :: .R :: v_tail⟩ = some ct ∧
      ¬ (ct.state = .resetRewind ∧ ct.right.head? = some .L) := by
    have hgen : ∀ (pref : List (ClockCell Digit M.Γ)) (y : ClockCell Digit M.Γ)
        (p' : List (ClockAlph Digit M.Γ)) (k : ℕ), k ≤ pref.length →
        ∃ ct, V.runCfg k ⟨u₀ ++ [ClockAlph.L] ++ pref.map ClockAlph.cell, .resetRewind, ClockAlph.cell y :: p'⟩ = some ct ∧
          (ct.right.head? = some (ClockAlph.cell y) ∨
          (∃ z, ct.right.head? = some (ClockAlph.cell z))) := by
      -- Even simpler: by `reverseRecOn` on `pref`, prove `ct.right` starts with `.cell _`.
      intro pref
      induction pref using List.reverseRecOn with
      | nil =>
        intro y p' k hk
        have hk0 : k = 0 := by simp at hk; omega
        subst hk0; exact ⟨_, rfl, Or.inl rfl⟩
      | append_singleton pref z ih =>
        intro y p' k hk
        cases k with
        | zero => exact ⟨_, rfl, Or.inl rfl⟩
        | succ k =>
          have hne' : u₀ ++ [ClockAlph.L] ++ (pref ++ [z]).map ClockAlph.cell ≠ [] := by simp
          have hd' : (u₀ ++ [ClockAlph.L] ++ (pref ++ [z]).map ClockAlph.cell).dropLast =
              u₀ ++ [ClockAlph.L] ++ pref.map ClockAlph.cell := by
            rw [List.map_append, List.map_singleton, ← List.append_assoc, List.dropLast_concat]
          have hg' : (u₀ ++ [ClockAlph.L] ++ (pref ++ [z]).map ClockAlph.cell).getLast hne' =
              ClockAlph.cell z := by
            simp only [List.map_append, List.map_singleton, ← List.append_assoc, List.getLast_concat]
          have hstep' : V.stepCfg ⟨u₀ ++ [ClockAlph.L] ++ (pref ++ [z]).map ClockAlph.cell, .resetRewind, ClockAlph.cell y :: p'⟩ =
              some ⟨u₀ ++ [ClockAlph.L] ++ pref.map ClockAlph.cell, .resetRewind, ClockAlph.cell z :: ClockAlph.cell y :: p'⟩ := by
            dsimp only [V, clockedVerifier, FiniteTapeMachine.stepCfg]
            dsimp only [clockedStep]
            simp only [hne', ↓reduceDIte, hd', hg']
          obtain ⟨ct, hct, hhd⟩ := ih z (ClockAlph.cell y :: p') k (by simp at hk; omega)
          refine ⟨ct, ?_, ?_⟩
          · rw [Nat.add_comm, V.runCfg_add 1 k, V.runCfg_one, hstep', Option.bind_some]
            exact hct
          · rcases hhd with h1 | ⟨w, h1⟩ <;> exact Or.inr ⟨_, h1⟩
    intro k hk
    obtain ⟨ct, hct, hhd⟩ := hgen pre x (.R :: v_tail) k hk
    refine ⟨ct, hct, fun h => ?_⟩
    rcases hhd with h1 | ⟨z, h1⟩ <;> rw [h.2] at h1 <;> simp at h1
  refine ⟨?_, ?_, ?_⟩
  · have hlen : cells.length + (1 + (pre.length + 1)) = T_rst := by dsimp only [T_rst]; omega
    rw [← hlen, V.runCfg_add cells.length, hscan_r, htake_all, hdrop_all, Option.bind_some]
    simp only [List.map_nil, List.nil_append]
    rw [V.runCfg_add 1, V.runCfg_one, hR_step, Option.bind_some]
    simpa [initCells, hinit_eq] using hrew_r
  · intro t ht
    by_cases h1 : t < cells.length
    · exact hscan_nr t h1
    · by_cases h2 : t = cells.length
      · subst h2; exact ⟨_, hscan_r, fun h => by cases h.1⟩
      · obtain ⟨ct, hct, hnot⟩ := hrew_stay (t - (cells.length + 1)) (by dsimp only [T_rst] at ht; omega)
        refine ⟨ct, ?_, hnot⟩
        rw [show t = cells.length + (1 + (t - (cells.length + 1))) by omega,
          V.runCfg_add cells.length, hscan_r, htake_all, hdrop_all, Option.bind_some]
        simp only [List.map_nil, List.nil_append]
        rw [V.runCfg_add 1, V.runCfg_one, hR_step, Option.bind_some]
        exact hct
  · intro acc
    have hlen : cells.length + (1 + (pre.length + 1)) = T_rst := by dsimp only [T_rst]; omega
    rw [← hlen, runCfgProd_add V cells.length _ _ _ hscan_r, hscan_p,
      htake_all, hdrop_all]
    simp only [List.map_nil, List.nil_append]
    rw [runCfgProd_add V 1 _ _ _ (by rw [V.runCfg_one, hR_step]),
      runCfgProd_one, hR_w, one_mul]
    exact hrew_p acc

private lemma clockedStep_to_start {Digit : Type} [DecidableEq Digit]
    (M : OneSidedTM (Option Digit)) {ql : ClockState M.State} {βl β₁ : ClockAlph Digit M.Γ} {dir : TMDir}
    (hs : clockedStep M ql βl = some (.start, β₁, dir)) :
    ql = .resetRewind ∧ βl = .L ∧ β₁ = .L ∧ dir = .stay := by
  cases ql with
  | start => cases βl <;> simp [clockedStep] at hs
  | valIndex b =>
    cases βl with
    | L | R => simp [clockedStep] at hs
    | cell c =>
      simp only [clockedStep] at hs
      split_ifs at hs
      cases hl : c.label <;> simp [hl] at hs
  | valTally =>
    cases βl with
    | L | R => simp [clockedStep] at hs
    | cell c =>
      simp only [clockedStep] at hs
      split_ifs at hs
      cases hl : c.label <;> simp [hl] at hs
  | valPad =>
    cases βl with
    | L | R => simp [clockedStep] at hs
    | cell c =>
      simp only [clockedStep] at hs
      split_ifs at hs
      cases hs
  | valRewind =>
    cases βl with
    | L =>
      simp only [clockedStep, Option.some.injEq, Prod.mk.injEq] at hs
      rcases hs with ⟨h1, _⟩
      by_cases hq : M.start = M.accept <;> simp [hq] at h1
    | R | cell _ => simp [clockedStep] at hs
  | clockSeek q₀ =>
    cases βl with
    | L | R => simp [clockedStep] at hs
    | cell c =>
      simp only [clockedStep] at hs
      split_ifs at hs <;> cases hs
  | clockRewind q₀ => cases βl <;> simp [clockedStep] at hs
  | headSeek q₀ isZero =>
    cases βl with
    | L | R => simp [clockedStep] at hs
    | cell c =>
      simp only [clockedStep] at hs
      by_cases hhh : c.hasHead = false
      · simp only [hhh] at hs; cases hs
      · simp only [hhh] at hs
        cases hm : M.step q₀ isZero c.work with
        | none => simp [hm] at hs
        | some v =>
          rcases v with ⟨q', a', d'⟩
          cases d' with
          | left =>
            simp only [hm] at hs
            by_cases hz : isZero = true <;> simp [hz] at hs
          | right | stay => simp [hm] at hs
  | placeHeadRight q' => cases βl <;> simp [clockedStep] at hs
  | placeHeadLeft q' => cases βl <;> simp [clockedStep] at hs
  | simRewind q₀ =>
    cases βl with
    | L =>
      simp only [clockedStep, Option.some.injEq, Prod.mk.injEq] at hs
      rcases hs with ⟨h1, _⟩
      by_cases hq : q₀ = M.accept <;> simp [hq] at h1
    | R | cell _ => simp [clockedStep] at hs
  | resetScan b => cases βl <;> simp [clockedStep] at hs
  | resetRewind =>
    cases βl with
    | L =>
      simp only [clockedStep, Option.some.injEq, Prod.mk.injEq] at hs
      rcases hs with ⟨_, rfl, rfl⟩
      exact ⟨rfl, rfl, rfl, rfl⟩
    | R | cell _ => simp [clockedStep] at hs

theorem clockedVerifier_cycle_sound {Digit : Type} [Fintype Digit] [DecidableEq Digit]
    (M : OneSidedTM (Option Digit)) {K : Type*} [Field K] {r : ℕ}
    (idxWeight : Digit → Matrix (Fin r) (Fin r) K) (h_idx_inv : ∀ d, IsUnit (idxWeight d).det)
    (closeWeight : Matrix (Fin r) (Fin r) K) (h_close_inv : IsUnit closeWeight.det)
    {cs : List (FTMCfg (ClockAlph Digit M.Γ) (ClockState M.State))}
    (hcs : (clockedVerifier M idxWeight h_idx_inv closeWeight h_close_inv).IsSimpleCycle cs) :
    ∃ (w_e : List Digit) (n : ℕ),
      M.Accepts (clockInputWord w_e n) ∧
      ((1 - (clockedVerifier M idxWeight h_idx_inv closeWeight h_close_inv).cycleProduct cs).det = 0 ↔
        (1 - clockedHornerProd idxWeight closeWeight w_e).det = 0) := by
  let V := clockedVerifier M idxWeight h_idx_inv closeWeight h_close_inv
  obtain ⟨c_close, hc_mem, hc_st, hc_hd⟩ :=
    clockedCycle_has_close M idxWeight h_idx_inv closeWeight h_close_inv hcs.1
  obtain ⟨i_c, hi_c, rfl⟩ := List.mem_iff_getElem.mp hc_mem
  have hpos : 0 < cs.length := List.length_pos_of_ne_nil hcs.1.1
  let rot := (i_c + 1) % cs.length
  let cs' := cs.rotate rot
  have hcs' : V.IsSimpleCycle cs' := FTM_isSimpleCycle_rotate V hcs rot
  have hlen' : cs'.length = cs.length := List.length_rotate cs rot
  have hrot_det : (1 - V.cycleProduct cs).det = 0 ↔ (1 - V.cycleProduct cs').det = 0 :=
    (FTM_cycleProduct_rotate_det_zero_iff V cs rot).symm
  have hc_step : V.stepCfg (cs[i_c]'hi_c) = some (cs'[0]'(by rw [hlen']; exact hpos)) := by
    have hmem := List.forall_iff_forall_mem.mp hcs.1.2
    have hi_zip : i_c < (cs.zip (cs.tail ++ [cs.head hcs.1.1])).length := by
      rw [List.length_zip, List.length_append, List.length_tail, List.length_singleton]; omega
    have hz := hmem _ (List.getElem_mem hi_zip)
    rw [List.getElem_zip] at hz
    have hrot_get : cs'[0]'(by rw [hlen']; exact hpos) = cs[rot]'(Nat.mod_lt _ hpos) := by
      simp [cs', rot, List.getElem_rotate]
    rw [hrot_get]
    by_cases hlt1 : i_c + 1 < cs.length
    · rw [List.getElem_append_left (by rw [List.length_tail]; omega), List.getElem_tail] at hz
      simpa [rot, Nat.mod_eq_of_lt hlt1] using hz
    · have heq : i_c = cs.length - 1 := by omega
      rw [List.getElem_append_right (by rw [List.length_tail]; omega)] at hz
      have hidx : i_c - cs.tail.length = 0 := by rw [List.length_tail]; omega
      simp only [hidx, List.getElem_singleton, List.head_eq_getElem] at hz
      have hm : rot = 0 := by dsimp [rot]; rw [heq, Nat.sub_add_cancel hpos, Nat.mod_self]
      simpa [hm] using hz
  -- Decode `cs'[0]` from `V.stepCfg (cs[i_c])`: it has `.start` at `.L`!
  have hc0_form : ∃ u₀ v₀, cs'[0]'(by rw [hlen']; exact hpos) = ⟨u₀, .start, .L :: v₀⟩ := by
    rcases hc_close_eq : cs[i_c]'hi_c with ⟨u₀, q₀, _ | ⟨β₀, vr₀⟩⟩
    · simp [hc_close_eq] at hc_hd
    · simp only [hc_close_eq] at hc_st hc_hd hc_step
      subst hc_st
      cases hc_hd
      simp only [V, clockedVerifier, FiniteTapeMachine.stepCfg, clockedStep, Option.some.injEq] at hc_step
      exact ⟨u₀, vr₀, hc_step.symm⟩
  rcases hc0_form with ⟨u₀, v₀, hc0_eq⟩
  have hlast_form : cs'[cs'.length - 1]'(by rw [hlen']; exact Nat.sub_lt hpos Nat.one_pos) =
      ⟨u₀, .resetRewind, .L :: v₀⟩ := by
    have hmem := List.forall_iff_forall_mem.mp hcs'.1.2
    have hpos' : 0 < cs'.length := by omega
    have hzip : cs'.length - 1 < (cs'.zip (cs'.tail ++ [cs'.head hcs'.1.1])).length := by
      rw [List.length_zip, List.length_append, List.length_tail, List.length_singleton]; omega
    have hz := hmem _ (List.getElem_mem hzip)
    rw [List.getElem_zip] at hz
    have hge : cs'.tail.length ≤ cs'.length - 1 := by rw [List.length_tail]
    rw [List.getElem_append_right hge] at hz
    have hidx : cs'.length - 1 - cs'.tail.length = 0 := by rw [List.length_tail, Nat.sub_self]
    simp only [hidx, List.getElem_singleton, List.head_eq_getElem, hc0_eq] at hz
    rcases hcl : cs'[cs'.length - 1]'(Nat.sub_lt hpos' Nat.one_pos) with ⟨ul, ql, _ | ⟨βl, vl⟩⟩
    · simp [hcl, FiniteTapeMachine.stepCfg] at hz
    · rw [hcl] at hz
      have hwrap_step : V.stepCfg ⟨ul, ql, βl :: vl⟩ = some ⟨u₀, .start, .L :: v₀⟩ := hz
      dsimp only [V, clockedVerifier, FiniteTapeMachine.stepCfg] at hwrap_step
      cases hs : clockedStep M ql βl with
      | none => rw [hs] at hwrap_step; cases hwrap_step
      | some val =>
        rcases val with ⟨q₁, β₁, dir⟩
        rw [hs] at hwrap_step
        cases dir with
        | stay =>
          simp only [Option.some.injEq, FTMCfg.mk.injEq] at hwrap_step
          obtain ⟨rfl, rfl, hβ⟩ := hwrap_step
          rcases clockedStep_to_start M hs with ⟨rfl, rfl, rfl, _⟩
          cases hβ; rfl
        | right =>
          simp only [Option.some.injEq, FTMCfg.mk.injEq] at hwrap_step
          obtain ⟨_, rfl, _⟩ := hwrap_step
          have hdir := (clockedStep_to_start M hs).2.2.2
          cases hdir
        | left =>
          by_cases hu : ul = []
          · simp only [hu, ↓reduceDIte] at hwrap_step; cases hwrap_step
          · simp only [hu, ↓reduceDIte, Option.some.injEq, FTMCfg.mk.injEq] at hwrap_step
            obtain ⟨_, rfl, _⟩ := hwrap_step
            have hdir := (clockedStep_to_start M hs).2.2.2
            cases hdir
  -- Trace forward from `cs'[0]`!
  have hrun_last : V.runCfg (cs'.length - 1) ⟨u₀, .start, .L :: v₀⟩ =
      some ⟨u₀, .resetRewind, .L :: v₀⟩ := by
    have h1 := V.runCfg_isCycle hcs'.1 (cs'.length - 1)
    have hmod : (cs'.length - 1) % cs'.length = cs'.length - 1 :=
      Nat.mod_eq_of_lt (Nat.sub_lt (by omega) Nat.one_pos)
    simp only [hc0_eq, hmod, hlast_form] at h1
    exact h1
  have hge1 : 1 ≤ cs'.length - 1 := by
    cases hlen_eq : cs'.length with
    | zero => omega
    | succ k =>
      cases k with
      | zero =>
        have h0_eq : cs'.length - 1 = 0 := by omega
        have hlast0 : cs'[0]'(by omega) = ⟨u₀, .resetRewind, .L :: v₀⟩ := by
          simpa [h0_eq] using hlast_form
        rw [hc0_eq] at hlast0
        cases hlast0
      | succ k => omega
  have hrun_val : V.runCfg (cs'.length - 2) ⟨u₀ ++ [.L], .valIndex true, v₀⟩ =
      some ⟨u₀, .resetRewind, .L :: v₀⟩ := by
    have hstep0 : V.stepCfg ⟨u₀, .start, .L :: v₀⟩ = some ⟨u₀ ++ [.L], .valIndex true, v₀⟩ := by
      simp [V, clockedVerifier, FiniteTapeMachine.stepCfg, clockedStep]
    rw [show cs'.length - 1 = 1 + (cs'.length - 2) by omega, V.runCfg_add 1, V.runCfg_one,
      hstep0, Option.bind_some] at hrun_last
    exact hrun_last
  obtain ⟨w_e, n, p, v_tail, hv₀⟩ := clocked_valIndex_sound M idxWeight h_idx_inv closeWeight h_close_inv
    v₀ (u₀ ++ [.L]) true ⟨cs'.length - 2, _, hrun_val, rfl, rfl⟩
  rw [valCells_eq_canonInitCells] at hv₀
  dsimp only at hv₀
  let cells := canonInitCells M w_e n p
  let T_val := 2 * cells.length + 2
  obtain ⟨hval_run, hval_nr, _, hval_prod⟩ := clocked_val_phase_run M idxWeight h_idx_inv closeWeight h_close_inv
    w_e n p u₀ v_tail
  have hv₀' : ClockAlph.L :: v₀ = ClockAlph.L :: cells.map ClockAlph.cell ++ ClockAlph.R :: v_tail := by
    rw [hv₀]; simp [cells]
  have hval_le : T_val ≤ cs'.length - 1 := by
    by_contra hlt
    obtain ⟨ct, hct, hnr⟩ := hval_nr (cs'.length - 1) (by dsimp only [T_val, cells] at hlt; omega)
    rw [← hv₀'] at hct
    rw [hct] at hrun_last; cases hrun_last; cases hnr
  obtain ⟨t_after_val, ht_av⟩ := Nat.exists_eq_add_of_le hval_le
  rw [hv₀'] at hrun_last
  rw [ht_av, V.runCfg_add, hval_run, Option.bind_some] at hrun_last
  have hcells_len : cells.length = w_e.length + n + 2 + p := canonInitCells_length M w_e n p
  have hinit_lbl : ∀ i (hi : i < cells.length),
      (cells[i]'hi).label = (canonClockLabels w_e n p)[i]'(by rw [canonClockLabels_length]; omega) := by
    intro i hi
    have hi' : i < (canonClockLabels w_e n p).length := by rw [canonClockLabels_length]; omega
    have h := canonInitCells_getElem M w_e n p i hi'
    dsimp only [cells]
    rw [h]
  have hinit_work : ∀ i (hi : i < cells.length), (cells[i]'hi).work = (M.initCfg (clockInputWord w_e n)).tape i := by
    intro i hi
    have hi' : i < (canonClockLabels w_e n p).length := by rw [canonClockLabels_length]; omega
    have h := canonInitCells_getElem M w_e n p i hi'
    dsimp only [cells]
    rw [h]
    exact canonClockLabels_initWork M w_e n p i hi'
  have hinit_head : ∀ i (hi : i < cells.length),
      (cells[i]'hi).hasHead = decide (i = (M.initCfg (clockInputWord w_e n)).head) := by
    intro i hi
    have hi' : i < (canonClockLabels w_e n p).length := by rw [canonClockLabels_length]; omega
    have h := canonInitCells_getElem M w_e n p i hi'
    dsimp only [cells]
    rw [h]
    rfl
  obtain ⟨k_tm, t_sim, cfg_acc, cells_end, hc_end_len, ht_sim_le, hMrun, hacc, hlbl_end,
    hsim_run, hsim_nr, hsim_prod⟩ :=
    clocked_sim_phase_sound M idxWeight h_idx_inv closeWeight h_close_inv t_after_val u₀ v_tail
      w_e n p .valRewind M.start (Or.inl ⟨rfl, rfl⟩) cells (M.initCfg (clockInputWord w_e n))
      hcells_len (by simp [OneSidedTM.initCfg, hcells_len]) rfl hinit_lbl hinit_work hinit_head
      ⟨u₀, .resetRewind, .L :: cells.map .cell ++ .R :: v_tail⟩
      hrun_last rfl rfl
  obtain ⟨t_after_sim, ht_as⟩ := Nat.exists_eq_add_of_le ht_sim_le
  rw [ht_as, V.runCfg_add, hsim_run, Option.bind_some] at hrun_last
  obtain ⟨hrst_run, hrst_nr, hrst_prod⟩ := clocked_reset_phase_run M idxWeight h_idx_inv closeWeight h_close_inv
    u₀ v_tail w_e n p cells_end (by rw [hc_end_len, hcells_len]) (by simpa [hc_end_len] using hlbl_end)
  let T_rst := 2 * cells_end.length + 1
  have hrst_le : T_rst ≤ t_after_sim := by
    by_contra hlt
    obtain ⟨ct, hct, hnot⟩ := hrst_nr t_after_sim (by omega)
    rw [hct] at hrun_last; cases hrun_last
    exact absurd ⟨rfl, rfl⟩ hnot
  have htotal_eq : T_val + t_sim + T_rst = cs'.length - 1 := by
    -- If `T_val + t_sim + T_rst < cs'.length - 1`, then at `T_val + t_sim + T_rst + 1 < cs'.length`,
    -- we hit `⟨u₀, .start, .L :: v₀⟩ = cs'[0]`, contradicting `cs'.Nodup`!
    by_contra hne
    have hlt_len : T_val + t_sim + T_rst < cs'.length - 1 := by omega
    have hhit_close : V.runCfg (T_val + t_sim + T_rst) ⟨u₀, .start, .L :: v₀⟩ =
        some ⟨u₀, .resetRewind, .L :: cells.map .cell ++ .R :: v_tail⟩ := by
      rw [hv₀', V.runCfg_add (T_val + t_sim) T_rst, V.runCfg_add T_val t_sim,
        hval_run, Option.bind_some, hsim_run, Option.bind_some]
      exact hrst_run
    have hstep_close : V.stepCfg ⟨u₀, .resetRewind, .L :: cells.map .cell ++ .R :: v_tail⟩ =
        some ⟨u₀, .start, .L :: cells.map .cell ++ .R :: v_tail⟩ := by
      simp [V, clockedVerifier, FiniteTapeMachine.stepCfg, clockedStep]
    have hhit_start : V.runCfg (T_val + t_sim + T_rst + 1) ⟨u₀, .start, .L :: v₀⟩ =
        some ⟨u₀, .start, .L :: v₀⟩ := by
      rw [V.runCfg_add (T_val + t_sim + T_rst) 1, hhit_close, Option.bind_some, V.runCfg_one,
        hstep_close, ← hv₀']
    have hcyc_at := V.runCfg_isCycle hcs'.1 (T_val + t_sim + T_rst + 1)
    have hmod : (T_val + t_sim + T_rst + 1) % cs'.length = T_val + t_sim + T_rst + 1 :=
      Nat.mod_eq_of_lt (by omega)
    simp only [hc0_eq, hmod, hhit_start, Option.some.injEq] at hcyc_at
    have hinj := (List.nodup_iff_injective_getElem.mp hcs'.2)
    have h0 : (⟨0, by omega⟩ : Fin cs'.length) = ⟨T_val + t_sim + T_rst + 1, by omega⟩ := by
      apply hinj
      dsimp only
      rw [hc0_eq]
      exact hcyc_at
    cases h0
  refine ⟨w_e, n, ⟨k_tm, cfg_acc, hMrun, hacc⟩, ?_⟩
  rw [hrot_det, cycleProduct_eq_runCfgProd_of_isCycle V hcs'.1, hc0_eq, hv₀']
  have hcs_len_eq : cs'.length = (T_val + t_sim + T_rst) + 1 := by omega
  have hw_close : V.cfgWeight ⟨u₀, .resetRewind, .L :: cells.map .cell ++ .R :: v_tail⟩ = closeWeight := by
    simp [V, clockedVerifier, FiniteTapeMachine.cfgWeight, clockedWeight]
  have hprod_eq : runCfgProd V cs'.length ⟨u₀, .start, .L :: cells.map .cell ++ .R :: v_tail⟩ 1 =
      clockedHornerProd idxWeight closeWeight w_e := by
    rw [hcs_len_eq, runCfgProd_add V (T_val + t_sim + T_rst) 1 _ _ (by
        rw [V.runCfg_add (T_val + t_sim) T_rst, V.runCfg_add T_val t_sim,
          hval_run, Option.bind_some, hsim_run, Option.bind_some]
        exact hrst_run),
      runCfgProd_one, hw_close,
      runCfgProd_add V (T_val + t_sim) T_rst _ _ (by
        rw [V.runCfg_add T_val t_sim, hval_run, Option.bind_some]; exact hsim_run),
      hrst_prod,
      runCfgProd_add V T_val t_sim _ _ hval_run, hsim_prod, hval_prod]
    rfl
  rw [hprod_eq]

private lemma FTM_contractCycle_nodup {Alph Q : Type} [Fintype Alph] [Fintype Q]
    [DecidableEq Alph] [DecidableEq Q] {K : Type*} [Field K] {r : ℕ}
    (M : FiniteTapeMachine Alph Q K r)
    {edges : List (List Alph × FTMRuleIdx M × List Alph)}
    (hedges : edges.Nodup) :
    (M.contractCycle edges).Nodup := by
  let f : List Alph × FTMRuleIdx M × List Alph → Option (FTMCfg Alph Q) := fun e =>
    match e.2.1 with
    | Sum.inl ⟨(q, β), _⟩ => some ⟨e.1, q, β :: e.2.2⟩
    | Sum.inr _ => none
  have hinj : ∀ e₁ e₂ c, f e₁ = some c → f e₂ = some c → e₁ = e₂ := by
    rintro ⟨u₁, ρ₁, v₁⟩ ⟨u₂, ρ₂, v₂⟩ c h1 h2
    rcases ρ₁ with ⟨⟨q₁, β₁⟩, h₁⟩ | p₁
    · rcases ρ₂ with ⟨⟨q₂, β₂⟩, h₂⟩ | p₂
      · simp only [f, Option.some.injEq] at h1 h2
        rw [← h1] at h2
        simp only [FTMCfg.mk.injEq, List.cons.injEq] at h2
        rcases h2 with ⟨rfl, rfl, rfl, rfl⟩
        rfl
      · simp [f] at h2
    · simp [f] at h1
  change (edges.filterMap f).Nodup
  induction edges with
  | nil => simp
  | cons e es ih =>
    rw [List.nodup_cons] at hedges
    rcases hedges with ⟨he_not, hes_nodup⟩
    specialize ih hes_nodup
    cases hfe : f e with
    | none => simpa [List.filterMap_cons, hfe] using ih
    | some c =>
      rw [List.filterMap_cons, hfe, List.nodup_cons]
      refine ⟨?_, ih⟩
      intro hc_mem
      rw [List.mem_filterMap] at hc_mem
      rcases hc_mem with ⟨e', he'_mem, hfe'⟩
      have he_eq : e' = e := hinj e' e c hfe' hfe
      exact he_not (he_eq ▸ he'_mem)

lemma FTM_toWRS_contract_isSimpleCycle {Alph Q : Type} [Fintype Alph] [Fintype Q]
    [DecidableEq Alph] [DecidableEq Q] {K : Type*} [Field K] {r : ℕ}
    (M : FiniteTapeMachine Alph Q K r)
    {edges : List (List Alph × FTMRuleIdx M × List Alph)}
    (hedges : M.toWRS.IsSimpleCycle edges) :
    M.IsSimpleCycle (M.contractCycle edges) :=
  ⟨M.toWRS_contract_isCycle hedges.1,
    FTM_contractCycle_nodup M (List.Nodup.of_map M.toWRS.source hedges.2)⟩

lemma FTM_toWRS_contract_cycleProduct {Alph Q : Type} [Fintype Alph] [Fintype Q]
    [DecidableEq Alph] [DecidableEq Q] {K : Type*} [Field K] {r : ℕ}
    (M : FiniteTapeMachine Alph Q K r)
    (edges : List (List Alph × FTMRuleIdx M × List Alph)) :
    M.toWRS.cycleProduct (edges.map fun e => e.2.1) = M.cycleProduct (M.contractCycle edges) := by
  have haux : ∀ acc : Matrix (Fin r) (Fin r) K,
      (edges.map fun e => e.2.1).foldl (fun a ρ => M.toWRS.weight ρ * a) acc =
        (M.contractCycle edges).foldl (fun a c => M.cfgWeight c * a) acc := by
    induction edges with
    | nil => intro acc; rfl
    | cons e es ih =>
      intro acc
      rcases e with ⟨u, ρ, v⟩
      rcases ρ with ⟨⟨q, β⟩, hq⟩ | ⟨q, α⟩
      · simp only [List.map_cons, List.foldl_cons, FiniteTapeMachine.contractCycle,
          List.filterMap_cons]
        have hw : M.toWRS.weight (Sum.inl ⟨(q, β), hq⟩) = M.cfgWeight ⟨u, q, β :: v⟩ := rfl
        rw [hw]
        exact ih _
      · simp only [List.map_cons, List.foldl_cons, FiniteTapeMachine.contractCycle,
          List.filterMap_cons]
        have hw : M.toWRS.weight (Sum.inr (q, α)) = 1 := rfl
        rw [hw, one_mul]
        exact ih acc
  exact haux 1

private lemma oneSidedTM_runSteps_add {Γ₀ : Type} (M : OneSidedTM Γ₀) (t₁ t₂ : ℕ) (c : M.Cfg) :
    M.runSteps (t₁ + t₂) c = (M.runSteps t₁ c).bind (M.runSteps t₂) := by
  induction t₁ generalizing c with
  | zero => simp [OneSidedTM.runSteps]
  | succ t₁ ih =>
    rw [Nat.add_right_comm, OneSidedTM.runSteps, OneSidedTM.runSteps]
    cases M.stepCfg c with
    | none => rfl
    | some c' => exact ih c'

private lemma oneSidedTM_runSteps_succ_right {Γ₀ : Type} (M : OneSidedTM Γ₀) (t : ℕ) (c : M.Cfg) :
    M.runSteps (t + 1) c = (M.runSteps t c).bind M.stepCfg := by
  rw [oneSidedTM_runSteps_add]
  simp [OneSidedTM.runSteps]

private lemma oneSidedTM_head_le {Γ₀ : Type} (M : OneSidedTM Γ₀) (w : List Γ₀) :
    ∀ t (cfg : M.Cfg), M.runSteps t (M.initCfg w) = some cfg → cfg.head ≤ t := by
  intro t
  induction t with
  | zero =>
    intro cfg h
    simp [OneSidedTM.runSteps, OneSidedTM.initCfg] at h
    subst cfg
    simp
  | succ t ih =>
    intro cfg h
    rw [oneSidedTM_runSteps_succ_right] at h
    cases hr : M.runSteps t (M.initCfg w) with
    | none => rw [hr] at h; cases h
    | some cprev =>
      rw [hr, Option.bind_some] at h
      have hle := ih cprev hr
      dsimp only [OneSidedTM.stepCfg] at h
      cases hs : M.step cprev.state (decide (cprev.head = 0)) (cprev.tape cprev.head) with
      | none => rw [hs] at h; cases h
      | some val =>
        rcases val with ⟨q', a', dir⟩
        rw [hs] at h
        simp only [Option.some.injEq] at h
        subst cfg
        cases dir <;> simp only [] <;> omega

private def clockTrueCount {Digit Γ Q : Type} (c : FTMCfg (ClockAlph Digit Γ) (ClockState Q)) : ℕ :=
  c.tape.countP fun a => match a with | .cell x => x.clock | _ => false

private def clockRank {Digit Γ Q : Type} (N : ℕ)
    (c : FTMCfg (ClockAlph Digit Γ) (ClockState Q)) : ℕ × ℕ × ℕ × ℕ :=
  match c.state with
  | .start => (0, 0, 0, 0)
  | .valIndex _ | .valTally | .valPad => (0, 1, c.left.length, 0)
  | .valRewind =>
      if c.left.isEmpty then (1, 0, 4, 0)
      else (0, 2, N + 2 - c.left.length, 0)
  | .clockSeek _ => (1, clockTrueCount c, 5, c.left.length)
  | .clockRewind _ => (1, clockTrueCount c, 0, N + 2 - c.left.length)
  | .headSeek _ _ => (1, clockTrueCount c, 1, c.left.length)
  | .placeHeadRight _ | .placeHeadLeft _ => (1, clockTrueCount c, 2, 0)
  | .simRewind _ =>
      if c.left.isEmpty then (1, clockTrueCount c, 4, 0)
      else (1, clockTrueCount c, 3, N + 2 - c.left.length)
  | .resetScan _ => (2, 0, c.left.length, 0)
  | .resetRewind =>
      if c.left.isEmpty then (2, 2, 0, 0)
      else (2, 1, N + 2 - c.left.length, 0)

private def lex4Lt (a b : ℕ × ℕ × ℕ × ℕ) : Prop :=
  a.1 < b.1 ∨
  (a.1 = b.1 ∧ (a.2.1 < b.2.1 ∨
    (a.2.1 = b.2.1 ∧ (a.2.2.1 < b.2.2.1 ∨
      (a.2.2.1 = b.2.2.1 ∧ a.2.2.2 < b.2.2.2)))))

private lemma lex4Lt_tuple (a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : ℕ) :
    lex4Lt (a₁, a₂, a₃, a₄) (b₁, b₂, b₃, b₄) ↔
      a₁ < b₁ ∨ (a₁ = b₁ ∧ (a₂ < b₂ ∨ (a₂ = b₂ ∧ (a₃ < b₃ ∨ (a₃ = b₃ ∧ a₄ < b₄))))) :=
  Iff.rfl

private lemma lex4Lt_trans {a b c : ℕ × ℕ × ℕ × ℕ} (hab : lex4Lt a b) (hbc : lex4Lt b c) :
    lex4Lt a c := by
  simp only [lex4Lt] at hab hbc ⊢
  omega

private lemma lex4Lt_ne {a b : ℕ × ℕ × ℕ × ℕ} (h : lex4Lt a b) : a ≠ b := by
  intro heq
  subst heq
  simp only [lex4Lt] at h
  omega

private lemma clockTrueCount_dropLast_eq {Digit Γ Q : Type}
    {u v : List (ClockAlph Digit Γ)} {q q' : ClockState Q}
    {x x' : ClockCell Digit Γ} (hx : x'.clock = x.clock) (hu : u ≠ []) :
    clockTrueCount ⟨u.dropLast, q', u.getLast hu :: ClockAlph.cell x' :: v⟩ =
      clockTrueCount ⟨u, q, ClockAlph.cell x :: v⟩ := by
  have htape := List.dropLast_append_getLast hu
  dsimp only [clockTrueCount, FTMCfg.tape]
  conv_rhs => rw [← htape]
  simp only [List.countP_append, List.countP_cons, List.countP_nil, hx]
  omega

private lemma clockTrueCount_append_eq {Digit Γ Q : Type}
    {u v : List (ClockAlph Digit Γ)} {q q' : ClockState Q}
    {x x' : ClockCell Digit Γ} (hx : x'.clock = x.clock) :
    clockTrueCount ⟨u ++ [ClockAlph.cell x'], q', v⟩ =
      clockTrueCount ⟨u, q, ClockAlph.cell x :: v⟩ := by
  simp only [clockTrueCount, FTMCfg.tape, List.countP_append, List.countP_cons,
    List.countP_nil, hx]
  omega

private lemma clockRank_lt_of_stepCfg {Digit : Type} [Fintype Digit] [DecidableEq Digit]
    (M : OneSidedTM (Option Digit)) {K : Type*} [Field K] {r : ℕ}
    (idxWeight : Digit → Matrix (Fin r) (Fin r) K) (h_idx_inv : ∀ d, IsUnit (idxWeight d).det)
    (closeWeight : Matrix (Fin r) (Fin r) K) (h_close_inv : IsUnit closeWeight.det)
    (N : ℕ) {c c' : FTMCfg (ClockAlph Digit M.Γ) (ClockState M.State)}
    (hstep : (clockedVerifier M idxWeight h_idx_inv closeWeight h_close_inv).stepCfg c = some c')
    (hlen : c.tape.length = N + 2)
    (hval0 : c.state = .valRewind → clockTrueCount c = 0)
    (hnot_close : ¬ (c.state = .resetRewind ∧ c.right.head? = some .L)) :
    lex4Lt (clockRank N c) (clockRank N c') := by
  rcases c with ⟨u, q, _ | ⟨β, v⟩⟩
  · simp [FiniteTapeMachine.stepCfg] at hstep
  · have hu_le : u.length ≤ N + 1 := by
      simp only [FTMCfg.tape, List.length_append, List.length_cons] at hlen
      omega
    clear hlen
    have hdrop_empty_1 : ∀ {α : Type} {l : List α}, l.length = 1 → l.dropLast.isEmpty = true := by
      intro α l hl; rw [List.isEmpty_iff_length_eq_zero, List.length_dropLast, hl]
    have hdrop_empty_gt : ∀ {α : Type} {l : List α}, 1 < l.length → l.dropLast.isEmpty = false := by
      intro α l hl
      cases h : l.dropLast.isEmpty
      · rfl
      · exfalso
        have := List.isEmpty_iff_length_eq_zero.mp h
        rw [List.length_dropLast] at this
        omega
    rw [clockedVerifier_stepCfg_cons] at hstep
    cases q with
    | start =>
      cases β with
      | L =>
        simp only [clockedStep, Option.some.injEq] at hstep
        subst c'
        dsimp only [clockRank]; rw [lex4Lt_tuple]; omega
      | R | cell _ => simp [clockedStep] at hstep
    | valIndex b =>
      cases β with
      | L | R => simp [clockedStep] at hstep
      | cell x =>
        dsimp only [clockedStep] at hstep
        by_cases hc : x.work = x.label.initWork M ∧ x.hasHead = b ∧ x.clock = false
        · rw [ite_eq_left hc] at hstep
          cases hl : x.label <;> rw [hl] at hstep <;> cases hstep <;>
            · dsimp only [clockRank]
              simp only [List.length_append, List.length_singleton]
              rw [lex4Lt_tuple]; omega
        · rw [ite_eq_right hc] at hstep; cases hstep
    | valTally =>
      cases β with
      | L | R => simp [clockedStep] at hstep
      | cell x =>
        dsimp only [clockedStep] at hstep
        by_cases hc : x.work = x.label.initWork M ∧ x.hasHead = false ∧ x.clock = false
        · rw [ite_eq_left hc] at hstep
          cases hl : x.label <;> rw [hl] at hstep <;> cases hstep <;>
            · dsimp only [clockRank]
              simp only [List.length_append, List.length_singleton]
              rw [lex4Lt_tuple]; omega
        · rw [ite_eq_right hc] at hstep; cases hstep
    | valPad =>
      cases β with
      | L => simp [clockedStep] at hstep
      | R =>
        dsimp only [clockedStep] at hstep
        by_cases hu : u = []
        · rw [dite_eq_left hu] at hstep; cases hstep
        · rw [dite_eq_right hu] at hstep; cases hstep
          by_cases he : u.dropLast.isEmpty <;>
            · dsimp only [clockRank]
              simp only [he, Bool.false_eq_true, ↓reduceIte]
              rw [lex4Lt_tuple]; omega
      | cell x =>
        dsimp only [clockedStep] at hstep
        by_cases hc : x.work = x.label.initWork M ∧ x.hasHead = false ∧ x.clock = false ∧ x.label = .pad
        · rw [ite_eq_left hc] at hstep; cases hstep
          dsimp only [clockRank]
          simp only [List.length_append, List.length_singleton]
          rw [lex4Lt_tuple]; omega
        · rw [ite_eq_right hc] at hstep; cases hstep
    | valRewind =>
      cases β with
      | L =>
        simp only [clockedStep, Option.some.injEq] at hstep
        subst c'
        have hck0 : clockTrueCount ⟨u, .valRewind, ClockAlph.L :: v⟩ = 0 := hval0 rfl
        have hck' : clockTrueCount ⟨u ++ [ClockAlph.L],
            if M.start = M.accept then .resetScan true else .clockSeek M.start, v⟩ = 0 := by
          simpa [clockTrueCount, FTMCfg.tape, List.countP_append] using hck0
        by_cases hacc : M.start = M.accept
        · simp only [hacc, ↓reduceIte]
          dsimp only [clockRank]
          by_cases hu : u.isEmpty <;>
            · simp only [hu, Bool.false_eq_true, ↓reduceIte]
              rw [lex4Lt_tuple]; omega
        · simp only [hacc, ↓reduceIte] at hck' ⊢
          dsimp only [clockRank]
          simp only [hck']
          by_cases hu : u.isEmpty <;>
            · simp only [hu, Bool.false_eq_true, ↓reduceIte]
              rw [lex4Lt_tuple]; omega
      | R => simp [clockedStep] at hstep
      | cell x =>
        dsimp only [clockedStep] at hstep
        by_cases hu : u = []
        · rw [dite_eq_left hu] at hstep; cases hstep
        · rw [dite_eq_right hu] at hstep; cases hstep
          have huf : u.isEmpty = false := List.isEmpty_eq_false_iff.mpr hu
          have hupos : 0 < u.length := List.length_pos_of_ne_nil hu
          by_cases hu1 : u.length = 1
          · dsimp only [clockRank]
            simp only [huf, hdrop_empty_1 hu1, Bool.false_eq_true, ↓reduceIte]
            rw [lex4Lt_tuple]; omega
          · have he := hdrop_empty_gt (show 1 < u.length by omega)
            dsimp only [clockRank]
            simp only [huf, he, Bool.false_eq_true, ↓reduceIte, List.length_dropLast]
            rw [lex4Lt_tuple]; omega
    | clockSeek q₀ =>
      cases β with
      | L | R => simp [clockedStep] at hstep
      | cell x =>
        dsimp only [clockedStep] at hstep
        by_cases hc : x.clock = false
        · rw [ite_eq_left hc] at hstep; dsimp only at hstep
          by_cases hu : u = []
          · rw [dite_eq_left hu] at hstep; cases hstep
          · rw [dite_eq_right hu] at hstep; cases hstep
            have htape := List.dropLast_append_getLast hu
            have hck_lt : clockTrueCount ⟨u, .clockSeek q₀, ClockAlph.cell x :: v⟩ <
                clockTrueCount ⟨u.dropLast, .clockRewind q₀,
                  u.getLast hu :: ClockAlph.cell { x with clock := true } :: v⟩ := by
              dsimp only [clockTrueCount, FTMCfg.tape]
              conv_lhs => rw [← htape]
              simp only [List.countP_append, List.countP_cons, List.countP_nil, hc,
                Bool.false_eq_true, ↓reduceIte]
              omega
            dsimp only [clockRank]; rw [lex4Lt_tuple]; omega
        · rw [ite_eq_right hc] at hstep; cases hstep
          have hck_eq' := clockTrueCount_append_eq (q := .clockSeek q₀) (q' := .clockSeek q₀)
            (u := u) (v := v) (x := x) (x' := x) rfl
          dsimp only [clockRank]
          simp only [hck_eq', List.length_append, List.length_singleton]
          rw [lex4Lt_tuple]; omega
    | clockRewind q₀ =>
      cases β with
      | R => simp [clockedStep] at hstep
      | L =>
        simp only [clockedStep, Option.some.injEq] at hstep
        subst c'
        have hck_eq' : clockTrueCount ⟨u ++ [ClockAlph.L], .headSeek q₀ true, v⟩ =
            clockTrueCount ⟨u, .clockRewind q₀, ClockAlph.L :: v⟩ := by
          simp [clockTrueCount, FTMCfg.tape, List.countP_append]
        dsimp only [clockRank]
        simp only [hck_eq']
        rw [lex4Lt_tuple]; omega
      | cell x =>
        dsimp only [clockedStep] at hstep
        by_cases hu : u = []
        · rw [dite_eq_left hu] at hstep; cases hstep
        · rw [dite_eq_right hu] at hstep; cases hstep
          have hck_eq' := clockTrueCount_dropLast_eq (q := .clockRewind q₀) (q' := .clockRewind q₀)
            (v := v) (x := x) (x' := x) rfl hu
          have hupos : 0 < u.length := List.length_pos_of_ne_nil hu
          dsimp only [clockRank]
          simp only [hck_eq', List.length_dropLast]
          rw [lex4Lt_tuple]; omega
    | headSeek q₀ isZero =>
      cases β with
      | L | R => simp [clockedStep] at hstep
      | cell x =>
        dsimp only [clockedStep] at hstep
        by_cases hh : x.hasHead = false
        · rw [ite_eq_left hh] at hstep; cases hstep
          have hck_eq' := clockTrueCount_append_eq (q := .headSeek q₀ isZero)
            (q' := .headSeek q₀ false) (u := u) (v := v) (x := x) (x' := x) rfl
          dsimp only [clockRank]
          simp only [hck_eq', List.length_append, List.length_singleton]
          rw [lex4Lt_tuple]; omega
        · rw [ite_eq_right hh] at hstep
          cases hm : M.step q₀ isZero x.work with
          | none => rw [hm] at hstep; cases hstep
          | some val =>
            rcases val with ⟨q', a', dir⟩
            rw [hm] at hstep
            cases dir with
            | stay =>
              dsimp only at hstep
              by_cases hu : u = []
              · rw [dite_eq_left hu] at hstep; cases hstep
              · rw [dite_eq_right hu] at hstep; cases hstep
                have hck_eq' := clockTrueCount_dropLast_eq (q := .headSeek q₀ isZero)
                  (q' := .simRewind q') (v := v) (x := x) (x' := { x with work := a', hasHead := true })
                  rfl hu
                by_cases he : u.dropLast.isEmpty <;>
                  · dsimp only [clockRank]
                    simp only [hck_eq', he, Bool.false_eq_true, ↓reduceIte]
                    rw [lex4Lt_tuple]; omega
            | right =>
              cases hstep
              have hck_eq' := clockTrueCount_append_eq (q := .headSeek q₀ isZero)
                (q' := .placeHeadRight q') (u := u) (v := v) (x := x)
                (x' := { x with work := a', hasHead := false }) rfl
              dsimp only [clockRank]
              simp only [hck_eq']
              rw [lex4Lt_tuple]; omega
            | left =>
              dsimp only at hstep
              by_cases hz : isZero = true
              · rw [ite_eq_left hz] at hstep; cases hstep
              · rw [ite_eq_right hz] at hstep; dsimp only at hstep
                by_cases hu : u = []
                · rw [dite_eq_left hu] at hstep; cases hstep
                · rw [dite_eq_right hu] at hstep; cases hstep
                  have hck_eq' := clockTrueCount_dropLast_eq (q := .headSeek q₀ isZero)
                    (q' := .placeHeadLeft q') (v := v) (x := x)
                    (x' := { x with work := a', hasHead := false }) rfl hu
                  dsimp only [clockRank]
                  simp only [hck_eq']
                  rw [lex4Lt_tuple]; omega
    | placeHeadRight q' =>
      cases β with
      | L | R => simp [clockedStep] at hstep
      | cell x =>
        dsimp only [clockedStep] at hstep
        by_cases hu : u = []
        · rw [dite_eq_left hu] at hstep; cases hstep
        · rw [dite_eq_right hu] at hstep; cases hstep
          have hck_eq' := clockTrueCount_dropLast_eq (q := .placeHeadRight q')
            (q' := .simRewind q') (v := v) (x := x) (x' := { x with hasHead := true }) rfl hu
          by_cases he : u.dropLast.isEmpty <;>
            · dsimp only [clockRank]
              simp only [hck_eq', he, Bool.false_eq_true, ↓reduceIte]
              rw [lex4Lt_tuple]; omega
    | placeHeadLeft q' =>
      cases β with
      | L | R => simp [clockedStep] at hstep
      | cell x =>
        dsimp only [clockedStep] at hstep
        by_cases hu : u = []
        · rw [dite_eq_left hu] at hstep; cases hstep
        · rw [dite_eq_right hu] at hstep; cases hstep
          have hck_eq' := clockTrueCount_dropLast_eq (q := .placeHeadLeft q')
            (q' := .simRewind q') (v := v) (x := x) (x' := { x with hasHead := true }) rfl hu
          by_cases he : u.dropLast.isEmpty <;>
            · dsimp only [clockRank]
              simp only [hck_eq', he, Bool.false_eq_true, ↓reduceIte]
              rw [lex4Lt_tuple]; omega
    | simRewind q₀ =>
      cases β with
      | R => simp [clockedStep] at hstep
      | L =>
        simp only [clockedStep, Option.some.injEq] at hstep
        subst c'
        have hck_eq' : clockTrueCount ⟨u ++ [ClockAlph.L],
            if q₀ = M.accept then .resetScan true else .clockSeek q₀, v⟩ =
            clockTrueCount ⟨u, .simRewind q₀, ClockAlph.L :: v⟩ := by
          simp [clockTrueCount, FTMCfg.tape, List.countP_append]
        by_cases hacc : q₀ = M.accept
        · simp only [hacc, ↓reduceIte]
          dsimp only [clockRank]
          by_cases hu : u.isEmpty <;>
            · simp only [hu, Bool.false_eq_true, ↓reduceIte]
              rw [lex4Lt_tuple]; omega
        · simp only [hacc, ↓reduceIte] at hck_eq' ⊢
          dsimp only [clockRank]
          simp only [hck_eq']
          by_cases hu : u.isEmpty <;>
            · simp only [hu, Bool.false_eq_true, ↓reduceIte]
              rw [lex4Lt_tuple]; omega
      | cell x =>
        dsimp only [clockedStep] at hstep
        by_cases hu : u = []
        · rw [dite_eq_left hu] at hstep; cases hstep
        · rw [dite_eq_right hu] at hstep; cases hstep
          have hck_eq' := clockTrueCount_dropLast_eq (q := .simRewind q₀)
            (q' := .simRewind q₀) (v := v) (x := x) (x' := x) rfl hu
          have huf : u.isEmpty = false := List.isEmpty_eq_false_iff.mpr hu
          have hupos : 0 < u.length := List.length_pos_of_ne_nil hu
          by_cases hu1 : u.length = 1
          · dsimp only [clockRank]
            simp only [hck_eq', huf, hdrop_empty_1 hu1, Bool.false_eq_true, ↓reduceIte]
            rw [lex4Lt_tuple]; omega
          · have he := hdrop_empty_gt (show 1 < u.length by omega)
            dsimp only [clockRank]
            simp only [hck_eq', huf, he, Bool.false_eq_true, ↓reduceIte,
              List.length_dropLast]
            rw [lex4Lt_tuple]; omega
    | resetScan isFirst =>
      cases β with
      | L => simp [clockedStep] at hstep
      | cell x =>
        simp only [clockedStep, Option.some.injEq] at hstep
        subst c'
        dsimp only [clockRank]
        simp only [List.length_append, List.length_singleton]
        rw [lex4Lt_tuple]; omega
      | R =>
        dsimp only [clockedStep] at hstep
        by_cases hu : u = []
        · rw [dite_eq_left hu] at hstep; cases hstep
        · rw [dite_eq_right hu] at hstep; cases hstep
          by_cases he : u.dropLast.isEmpty <;>
            · dsimp only [clockRank]
              simp only [he, Bool.false_eq_true, ↓reduceIte]
              rw [lex4Lt_tuple]; omega
    | resetRewind =>
      cases β with
      | L => exact absurd ⟨rfl, rfl⟩ hnot_close
      | R => simp [clockedStep] at hstep
      | cell x =>
        dsimp only [clockedStep] at hstep
        by_cases hu : u = []
        · rw [dite_eq_left hu] at hstep; cases hstep
        · rw [dite_eq_right hu] at hstep; cases hstep
          have huf : u.isEmpty = false := List.isEmpty_eq_false_iff.mpr hu
          have hupos : 0 < u.length := List.length_pos_of_ne_nil hu
          by_cases hu1 : u.length = 1
          · dsimp only [clockRank]
            simp only [huf, hdrop_empty_1 hu1, Bool.false_eq_true, ↓reduceIte]
            rw [lex4Lt_tuple]; omega
          · have he := hdrop_empty_gt (show 1 < u.length by omega)
            dsimp only [clockRank]
            simp only [huf, he, Bool.false_eq_true, ↓reduceIte,
              List.length_dropLast]
            rw [lex4Lt_tuple]; omega

private def listSet {α : Type*} (l : List α) (k : ℕ) (x : α) : List α :=
  l.take k ++ [x] ++ l.drop (k + 1)

private lemma listSet_length {α : Type*} (l : List α) (k : ℕ) (x : α) (hk : k < l.length) :
    (listSet l k x).length = l.length := by
  simp only [listSet, List.length_append, List.length_take, List.length_cons,
    List.length_nil, List.length_drop]
  omega

private lemma listSet_getElem {α : Type*} (l : List α) (k : ℕ) (x : α)
    (hk : k < l.length) (i : ℕ) (hi : i < l.length) :
    (listSet l k x)[i]'(by rw [listSet_length l k x hk]; exact hi) =
      if i = k then x else l[i]'hi := by
  by_cases h1 : i < k
  · have hne : i ≠ k := by omega
    simp only [listSet, hne, ↓reduceIte]
    rw [List.getElem_append_left (by simp only [List.length_append, List.length_take, List.length_singleton]; omega),
      List.getElem_append_left (by simp only [List.length_take]; omega), List.getElem_take]
  · by_cases h2 : i = k
    · subst h2
      simp only [listSet, ↓reduceIte]
      rw [List.getElem_append_left (by simp only [List.length_append, List.length_take, List.length_singleton]; omega),
        List.getElem_append_right (by simp only [List.length_take]; omega)]
      simp [List.length_take, Nat.min_eq_left hk.le]
    · have hgt : k < i := by omega
      simp only [listSet, h2, ↓reduceIte]
      rw [List.getElem_append_right (by simp only [List.length_append, List.length_take, List.length_singleton]; omega)]
      simp only [List.length_append, List.length_take, List.length_singleton, Nat.min_eq_left hk.le]
      rw [List.getElem_drop]
      congr 1; omega

private lemma clocked_rewind_one_step {Digit : Type} [Fintype Digit] [DecidableEq Digit]
    (M : OneSidedTM (Option Digit)) {K : Type*} [Field K] {r : ℕ}
    (idxWeight : Digit → Matrix (Fin r) (Fin r) K) (h_idx_inv : ∀ d, IsUnit (idxWeight d).det)
    (closeWeight : Matrix (Fin r) (Fin r) K) (h_close_inv : IsUnit closeWeight.det)
    (l : List (ClockCell Digit M.Γ)) (m : ℕ) (hm : m < l.length)
    (q_src q_rew : ClockState M.State) (x' : ClockCell Digit M.Γ)
    (hq_rew : ∃ q0, q_rew = .clockRewind q0 ∨ q_rew = .simRewind q0)
    (hq_src : q_src ≠ .valRewind ∧ ¬ (q_src = .resetRewind))
    (hstep1 : (clockedVerifier M idxWeight h_idx_inv closeWeight h_close_inv).stepCfg
        ⟨[ClockAlph.L] ++ (l.take m).map ClockAlph.cell, q_src,
          ClockAlph.cell (l[m]'hm) :: (l.drop (m + 1)).map ClockAlph.cell ++ [ClockAlph.R]⟩ =
      if h0 : [ClockAlph.L] ++ (l.take m).map ClockAlph.cell = [] then none else
        some ⟨([ClockAlph.L] ++ (l.take m).map ClockAlph.cell).dropLast, q_rew,
          ([ClockAlph.L] ++ (l.take m).map ClockAlph.cell).getLast h0 ::
            ClockAlph.cell x' :: (l.drop (m + 1)).map ClockAlph.cell ++ [ClockAlph.R]⟩)
    (hw1 : (clockedVerifier M idxWeight h_idx_inv closeWeight h_close_inv).cfgWeight
        ⟨[ClockAlph.L] ++ (l.take m).map ClockAlph.cell, q_src,
          ClockAlph.cell (l[m]'hm) :: (l.drop (m + 1)).map ClockAlph.cell ++ [ClockAlph.R]⟩ = 1) :
    let V := clockedVerifier M idxWeight h_idx_inv closeWeight h_close_inv
    V.runCfg (m + 1) ⟨[ClockAlph.L] ++ (l.take m).map ClockAlph.cell, q_src,
        (l.drop m).map ClockAlph.cell ++ [ClockAlph.R]⟩ =
      some ⟨[], q_rew, ClockAlph.L :: (listSet l m x').map ClockAlph.cell ++ [ClockAlph.R]⟩ ∧
    (∀ t, t < m + 1 → ∃ ct, V.runCfg t ⟨[ClockAlph.L] ++ (l.take m).map ClockAlph.cell, q_src,
        (l.drop m).map ClockAlph.cell ++ [ClockAlph.R]⟩ = some ct ∧
      ct.state ≠ .valRewind ∧ ¬ (ct.state = .resetRewind ∧ ct.right.head? = some ClockAlph.L)) ∧
    ∀ acc, runCfgProd V (m + 1) ⟨[ClockAlph.L] ++ (l.take m).map ClockAlph.cell, q_src,
        (l.drop m).map ClockAlph.cell ++ [ClockAlph.R]⟩ acc = acc := by
  let V := clockedVerifier M idxWeight h_idx_inv closeWeight h_close_inv
  have hq_rew_nr : q_rew ≠ .valRewind ∧ ¬ (q_rew = .resetRewind) := by
    rcases hq_rew with ⟨q0, rfl | rfl⟩ <;> constructor <;> simp
  have hne : [ClockAlph.L] ++ (l.take m).map ClockAlph.cell ≠ [] := by simp
  rw [dite_eq_right hne] at hstep1
  have hdrop : (l.drop m).map ClockAlph.cell ++ [ClockAlph.R] =
      ClockAlph.cell (l[m]'hm) :: (l.drop (m + 1)).map ClockAlph.cell ++ [ClockAlph.R] := by
    rw [List.drop_eq_getElem_cons hm, List.map_cons, List.cons_append]
  rw [hdrop]
  cases m with
  | zero =>
    simp only [List.take_zero, List.map_nil, List.append_nil, List.dropLast_singleton,
      List.getLast_singleton] at hstep1 ⊢
    refine ⟨?_, ?_, ?_⟩
    · rw [V.runCfg_one]
      have hl1 : listSet l 0 x' = x' :: l.drop 1 := by simp [listSet]
      simpa [hl1] using hstep1
    · intro t ht
      have ht0 : t = 0 := by omega
      subst ht0
      exact ⟨_, rfl, hq_src.1, fun h => hq_src.2 h.1⟩
    · intro acc
      rw [runCfgProd_one]
      have hw1' : V.cfgWeight ⟨[ClockAlph.L], q_src,
          ClockAlph.cell (l[0]'hm) :: (l.drop (0 + 1)).map ClockAlph.cell ++ [ClockAlph.R]⟩ = 1 := by
        simpa [List.take_zero, List.map_nil, List.append_nil] using hw1
      rw [hw1', one_mul]
  | succ m =>
    have htake_split : l.take (m + 1) = l.take m ++ [l[m]'(by omega)] :=
      list_take_add_one_eq_append (by omega)
    have hd : ([ClockAlph.L] ++ (l.take (m + 1)).map ClockAlph.cell).dropLast =
        [ClockAlph.L] ++ (l.take m).map ClockAlph.cell := by
      rw [htake_split, List.map_append, List.map_cons, List.map_nil, ← List.append_assoc, List.dropLast_concat]
    have hg : ([ClockAlph.L] ++ (l.take (m + 1)).map ClockAlph.cell).getLast hne =
        ClockAlph.cell (l[m]'(by omega)) := by
      simp only [htake_split, List.map_append, List.map_cons, List.map_nil, ← List.append_assoc,
        List.getLast_concat]
    have hst1' : V.stepCfg ⟨[ClockAlph.L] ++ (l.take (m + 1)).map ClockAlph.cell, q_src,
        ClockAlph.cell (l[m + 1]'hm) :: (l.drop (m + 2)).map ClockAlph.cell ++ [ClockAlph.R]⟩ =
        some ⟨[ClockAlph.L] ++ (l.take m).map ClockAlph.cell, q_rew,
          ClockAlph.cell (l[m]'(by omega)) :: ClockAlph.cell x' ::
            (l.drop (m + 2)).map ClockAlph.cell ++ [ClockAlph.R]⟩ := by
      rw [hstep1, hd, hg]
    have hq_rew' : q_rew = .valRewind ∨ (∃ q, q_rew = .clockRewind q) ∨
        (∃ q, q_rew = .simRewind q) ∨ q_rew = .resetRewind := by
      rcases hq_rew with ⟨q0, rfl | rfl⟩
      · exact Or.inr (Or.inl ⟨q0, rfl⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨q0, rfl⟩))
    obtain ⟨hr_rew, hp_rew⟩ := clocked_rewind_cells M idxWeight h_idx_inv closeWeight h_close_inv
      q_rew hq_rew' [] (l.take m) (l[m]'(by omega))
      (ClockAlph.cell x' :: (l.drop (m + 2)).map ClockAlph.cell ++ [ClockAlph.R])
    have htake_len : (l.take m).length = m := by simp [List.length_take]; omega
    have hlist_eq : ((l.take m).map ClockAlph.cell) ++ ClockAlph.cell (l[m]'(by omega)) ::
        ClockAlph.cell x' :: (l.drop (m + 2)).map ClockAlph.cell ++ [ClockAlph.R] =
        (listSet l (m + 1) x').map ClockAlph.cell ++ [ClockAlph.R] := by
      dsimp only [listSet]
      rw [htake_split, List.map_append, List.map_append, List.map_append,
        List.map_cons, List.map_nil, List.map_cons, List.map_nil,
        show (m + 1) + 1 = m + 2 from rfl]
      simp only [List.append_assoc, List.cons_append, List.nil_append]
    have hrew_st : ∀ t < m + 1,
        ∃ ct, V.runCfg t ⟨[ClockAlph.L] ++ (l.take m).map ClockAlph.cell, q_rew,
          ClockAlph.cell (l[m]'(by omega)) :: ClockAlph.cell x' ::
            (l.drop (m + 2)).map ClockAlph.cell ++ [ClockAlph.R]⟩ = some ct ∧
        ct.state = q_rew := by
      have hgen : ∀ (pref : List (ClockCell Digit M.Γ)) (y : ClockCell Digit M.Γ)
          (p' : List (ClockAlph Digit M.Γ)) (k : ℕ), k < pref.length + 1 →
          ∃ ct, V.runCfg k ⟨[ClockAlph.L] ++ pref.map ClockAlph.cell, q_rew,
            ClockAlph.cell y :: p'⟩ = some ct ∧ ct.state = q_rew := by
        intro pref
        induction pref using List.reverseRecOn with
        | nil =>
          intro y p' k hk
          have hk0 : k = 0 := by simp at hk; omega
          subst hk0; exact ⟨_, rfl, rfl⟩
        | append_singleton pref z ih =>
          intro y p' k hk
          cases k with
          | zero => exact ⟨_, rfl, rfl⟩
          | succ k =>
            have hne' : [ClockAlph.L] ++ (pref ++ [z]).map ClockAlph.cell ≠ [] := by simp
            have hd' : ([ClockAlph.L] ++ (pref ++ [z]).map ClockAlph.cell).dropLast =
                [ClockAlph.L] ++ pref.map ClockAlph.cell := by
              rw [List.map_append, List.map_singleton, List.cons_append, List.nil_append,
                List.dropLast_cons_of_ne_nil (by simp), List.dropLast_concat, List.cons_append,
                List.nil_append]
            have hg' : ([ClockAlph.L] ++ (pref ++ [z]).map ClockAlph.cell).getLast hne' =
                ClockAlph.cell z := by
              simp only [List.map_append, List.map_singleton, ← List.append_assoc, List.getLast_concat]
            have hstep' : V.stepCfg ⟨[ClockAlph.L] ++ (pref ++ [z]).map ClockAlph.cell, q_rew,
                ClockAlph.cell y :: p'⟩ =
                some ⟨[ClockAlph.L] ++ pref.map ClockAlph.cell, q_rew,
                  ClockAlph.cell z :: ClockAlph.cell y :: p'⟩ := by
              rw [clockedVerifier_stepCfg_cons]
              rcases hq_rew with ⟨q0, rfl | rfl⟩ <;>
                · dsimp only [clockedStep]
                  rw [dite_eq_right hne', hd', hg']
            obtain ⟨ct, hct, hst⟩ := ih z (ClockAlph.cell y :: p') k (by simp at hk; omega)
            refine ⟨ct, ?_, hst⟩
            rw [Nat.add_comm, V.runCfg_add 1 k, V.runCfg_one, hstep', Option.bind_some]
            exact hct
      intro t ht
      have hres := hgen (l.take m) (l[m]'(by omega))
        (ClockAlph.cell x' :: (l.drop (m + 2)).map ClockAlph.cell ++ [ClockAlph.R]) t
        (by rw [htake_len]; exact ht)
      simpa only [List.cons_append, List.append_assoc] using hres
    refine ⟨?_, ?_, ?_⟩
    · nth_rw 1 [show (m + 1) + 1 = 1 + (m + 1) by omega]
      rw [V.runCfg_add 1 (m + 1), V.runCfg_one, hst1', Option.bind_some]
      rw [htake_len] at hr_rew
      simp only [List.nil_append, List.append_assoc, List.cons_append] at hr_rew hlist_eq ⊢
      rw [hlist_eq] at hr_rew
      exact hr_rew
    · intro t ht
      cases t with
      | zero => exact ⟨_, rfl, hq_src.1, fun h => hq_src.2 h.1⟩
      | succ t =>
        obtain ⟨ct, hct, hst⟩ := hrew_st t (by omega)
        refine ⟨ct, ?_, ?_, ?_⟩
        · rw [Nat.add_comm, V.runCfg_add 1 t, V.runCfg_one, hst1', Option.bind_some]
          exact hct
        · rw [hst]; exact hq_rew_nr.1
        · intro h; rw [hst] at h; exact hq_rew_nr.2 h.1
    · intro acc
      nth_rw 1 [show (m + 1) + 1 = 1 + (m + 1) by omega]
      rw [runCfgProd_add V 1 (m + 1) _ _ (by rw [V.runCfg_one]; exact hst1'),
        runCfgProd_one, hw1, one_mul]
      rw [htake_len] at hp_rew
      simpa using hp_rew acc

private lemma clocked_concat_run3 {α Q : Type} [Fintype α] [Fintype Q] [DecidableEq α] [DecidableEq Q]
    {K : Type*} [Field K] {r : ℕ}
    (V : FiniteTapeMachine α Q K r)
    (c₀ c₁ c₂ c₃ : FTMCfg α Q) (T₁ T₂ T₃ : ℕ) (P : FTMCfg α Q → Prop)
    (h₁ : V.runCfg T₁ c₀ = some c₁) (h₂ : V.runCfg T₂ c₁ = some c₂) (h₃ : V.runCfg T₃ c₂ = some c₃)
    (p₁ : ∀ acc, runCfgProd V T₁ c₀ acc = acc)
    (p₂ : ∀ acc, runCfgProd V T₂ c₁ acc = acc)
    (p₃ : ∀ acc, runCfgProd V T₃ c₂ acc = acc)
    (nr₁ : ∀ t, 0 < t → t ≤ T₁ → ∃ ct, V.runCfg t c₀ = some ct ∧ P ct)
    (nr₂ : ∀ t < T₂, ∃ ct, V.runCfg t c₁ = some ct ∧ P ct)
    (nr₃ : ∀ t ≤ T₃, ∃ ct, V.runCfg t c₂ = some ct ∧ P ct) :
    V.runCfg (T₁ + T₂ + T₃) c₀ = some c₃ ∧
    (∀ t, 0 < t → t ≤ T₁ + T₂ + T₃ → ∃ ct, V.runCfg t c₀ = some ct ∧ P ct) ∧
    ∀ acc, runCfgProd V (T₁ + T₂ + T₃) c₀ acc = acc := by
  have h₁₂ : V.runCfg (T₁ + T₂) c₀ = some c₂ := by
    rw [V.runCfg_add T₁ T₂, h₁, Option.bind_some]; exact h₂
  refine ⟨?_, ?_, ?_⟩
  · rw [V.runCfg_add (T₁ + T₂) T₃, h₁₂, Option.bind_some]; exact h₃
  · intro t ht0 ht_le
    by_cases hA : t ≤ T₁
    · exact nr₁ t ht0 hA
    · by_cases hB : t < T₁ + T₂
      · obtain ⟨ct, hct, hp⟩ := nr₂ (t - T₁) (by omega)
        refine ⟨ct, ?_, hp⟩
        rw [show t = T₁ + (t - T₁) by omega, V.runCfg_add T₁, h₁, Option.bind_some]; exact hct
      · obtain ⟨ct, hct, hp⟩ := nr₃ (t - (T₁ + T₂)) (by omega)
        refine ⟨ct, ?_, hp⟩
        rw [show t = (T₁ + T₂) + (t - (T₁ + T₂)) by omega,
          V.runCfg_add (T₁ + T₂), h₁₂, Option.bind_some]; exact hct
  · intro acc
    rw [runCfgProd_add V (T₁ + T₂) T₃ c₀ c₂ h₁₂, runCfgProd_add V T₁ T₂ c₀ c₁ h₁, p₁, p₂, p₃]

private lemma clocked_sim_phase1 {Digit : Type} [Fintype Digit] [DecidableEq Digit]
    (M : OneSidedTM (Option Digit)) {K : Type*} [Field K] {r : ℕ}
    (idxWeight : Digit → Matrix (Fin r) (Fin r) K) (h_idx_inv : ∀ d, IsUnit (idxWeight d).det)
    (closeWeight : Matrix (Fin r) (Fin r) K) (h_close_inv : IsUnit closeWeight.det)
    (t_clk : ℕ) (st_L : ClockState M.State) (q : M.State)
    (hst : (st_L = .valRewind ∧ q = M.start) ∨ st_L = .simRewind q)
    (hq_ne : q ≠ M.accept)
    (cells : List (ClockCell Digit M.Γ)) (ht_lt : t_clk < cells.length)
    (hclk : ∀ i (hi : i < cells.length), (cells[i]'hi).clock = decide (i < t_clk)) :
    let V := clockedVerifier M idxWeight h_idx_inv closeWeight h_close_inv
    let cells₁ := listSet cells t_clk { cells[t_clk]'ht_lt with clock := true }
    let T₁ := 1 + t_clk + (t_clk + 1)
    cells₁.length = cells.length ∧
    (∀ i (hi : i < cells₁.length),
      (cells₁[i]'hi).label = (cells[i]'(by rw [listSet_length _ _ _ ht_lt] at hi; exact hi)).label ∧
      (cells₁[i]'hi).work = (cells[i]'(by rw [listSet_length _ _ _ ht_lt] at hi; exact hi)).work ∧
      (cells₁[i]'hi).hasHead = (cells[i]'(by rw [listSet_length _ _ _ ht_lt] at hi; exact hi)).hasHead ∧
      (cells₁[i]'hi).clock = decide (i < t_clk + 1)) ∧
    V.runCfg T₁ ⟨[], st_L, ClockAlph.L :: cells.map ClockAlph.cell ++ [ClockAlph.R]⟩ =
      some ⟨[], .clockRewind q, ClockAlph.L :: cells₁.map ClockAlph.cell ++ [ClockAlph.R]⟩ ∧
    (∀ t, 0 < t → t ≤ T₁ → ∃ ct,
      V.runCfg t ⟨[], st_L, ClockAlph.L :: cells.map ClockAlph.cell ++ [ClockAlph.R]⟩ = some ct ∧
      ct.state ≠ .valRewind ∧ ¬ (ct.state = .resetRewind ∧ ct.right.head? = some ClockAlph.L)) ∧
    ∀ acc, runCfgProd V T₁ ⟨[], st_L, ClockAlph.L :: cells.map ClockAlph.cell ++ [ClockAlph.R]⟩ acc = acc := by
  let V := clockedVerifier M idxWeight h_idx_inv closeWeight h_close_inv
  let x_clk' : ClockCell Digit M.Γ := { cells[t_clk]'ht_lt with clock := true }
  let cells₁ := listSet cells t_clk x_clk'
  have hcells₁_len : cells₁.length = cells.length := listSet_length cells t_clk x_clk' ht_lt
  have hcells₁_get : ∀ i (hi : i < cells₁.length),
      (cells₁[i]'hi).label = (cells[i]'(by rw [← hcells₁_len]; exact hi)).label ∧
      (cells₁[i]'hi).work = (cells[i]'(by rw [← hcells₁_len]; exact hi)).work ∧
      (cells₁[i]'hi).hasHead = (cells[i]'(by rw [← hcells₁_len]; exact hi)).hasHead ∧
      (cells₁[i]'hi).clock = decide (i < t_clk + 1) := by
    intro i hi
    have hi0 : i < cells.length := by rw [← hcells₁_len]; exact hi
    have h := listSet_getElem cells t_clk x_clk' ht_lt i hi0
    dsimp only [cells₁] at h ⊢; rw [h]
    split_ifs with heq
    · subst heq; exact ⟨rfl, rfl, rfl, (decide_eq_true (by omega)).symm⟩
    · refine ⟨rfl, rfl, rfl, ?_⟩
      rw [hclk i hi0]
      by_cases hlt : i < t_clk
      · have hlt' : i < t_clk + 1 := by omega
        simp [hlt, hlt']
      · have hlt' : ¬ (i < t_clk + 1) := by omega
        simp [hlt, hlt']
  have hstepL : V.stepCfg ⟨[], st_L, ClockAlph.L :: cells.map ClockAlph.cell ++ [ClockAlph.R]⟩ =
      some ⟨[ClockAlph.L], .clockSeek q, cells.map ClockAlph.cell ++ [ClockAlph.R]⟩ := by
    rcases hst with ⟨rfl, rfl⟩ | rfl <;>
      simp [V, clockedVerifier, FiniteTapeMachine.stepCfg, clockedStep, hq_ne]
  have hwL : V.cfgWeight ⟨[], st_L, ClockAlph.L :: cells.map ClockAlph.cell ++ [ClockAlph.R]⟩ = 1 := by
    rcases hst with ⟨rfl, rfl⟩ | rfl <;>
      simp [V, clockedVerifier, FiniteTapeMachine.cfgWeight, clockedWeight]
  have hwalk_clk : ∀ m ≤ t_clk,
      V.runCfg m ⟨[ClockAlph.L], .clockSeek q, cells.map ClockAlph.cell ++ [ClockAlph.R]⟩ =
        some ⟨[ClockAlph.L] ++ (cells.take m).map ClockAlph.cell, .clockSeek q,
          (cells.drop m).map ClockAlph.cell ++ [ClockAlph.R]⟩ ∧
      ∀ acc, runCfgProd V m ⟨[ClockAlph.L], .clockSeek q, cells.map ClockAlph.cell ++ [ClockAlph.R]⟩ acc = acc := by
    intro m hm
    induction m with
    | zero => simp [FiniteTapeMachine.runCfg, runCfgProd]
    | succ m ih =>
      obtain ⟨ih_r, ih_p⟩ := ih (by omega)
      have hmlt : m < cells.length := by omega
      have hclk_t : (cells[m]'hmlt).clock = true := by
        rw [hclk m hmlt]; exact decide_eq_true (by omega)
      have hst_m : V.stepCfg ⟨[ClockAlph.L] ++ (cells.take m).map ClockAlph.cell, .clockSeek q,
          (cells.drop m).map ClockAlph.cell ++ [ClockAlph.R]⟩ =
          some ⟨[ClockAlph.L] ++ (cells.take (m + 1)).map ClockAlph.cell, .clockSeek q,
            (cells.drop (m + 1)).map ClockAlph.cell ++ [ClockAlph.R]⟩ := by
        rw [List.drop_eq_getElem_cons hmlt, List.map_cons]
        nth_rw 2 [List.cons_append]
        dsimp only [V]; rw [clockedVerifier_stepCfg_cons]; dsimp only [clockedStep]
        simp only [hclk_t, Bool.true_eq_false, ↓reduceIte, list_take_add_one_eq_append hmlt,
          List.map_append, List.map_cons, List.map_nil, List.append_assoc]
      have hw_m : V.cfgWeight ⟨[ClockAlph.L] ++ (cells.take m).map ClockAlph.cell, .clockSeek q,
          (cells.drop m).map ClockAlph.cell ++ [ClockAlph.R]⟩ = 1 := by
        rw [List.drop_eq_getElem_cons hmlt, List.map_cons]
        nth_rw 2 [List.cons_append]
        simp [V, clockedVerifier, FiniteTapeMachine.cfgWeight, clockedWeight]
      refine ⟨?_, ?_⟩
      · rw [V.runCfg_add m 1, ih_r, Option.bind_some, V.runCfg_one]; exact hst_m
      · intro acc; rw [runCfgProd_add V m 1 _ _ ih_r, runCfgProd_one, hw_m, one_mul, ih_p]
  have hclk_f : (cells[t_clk]'ht_lt).clock = false := by
    rw [hclk t_clk ht_lt]; exact decide_eq_false (Nat.lt_irrefl _)
  have hclk_step_eq : V.stepCfg ⟨[ClockAlph.L] ++ (cells.take t_clk).map ClockAlph.cell, .clockSeek q,
      ClockAlph.cell (cells[t_clk]'ht_lt) :: (cells.drop (t_clk + 1)).map ClockAlph.cell ++ [ClockAlph.R]⟩ =
      if h0 : [ClockAlph.L] ++ (cells.take t_clk).map ClockAlph.cell = [] then none else
        some ⟨([ClockAlph.L] ++ (cells.take t_clk).map ClockAlph.cell).dropLast, .clockRewind q,
          ([ClockAlph.L] ++ (cells.take t_clk).map ClockAlph.cell).getLast h0 ::
            ClockAlph.cell x_clk' :: (cells.drop (t_clk + 1)).map ClockAlph.cell ++ [ClockAlph.R]⟩ := by
    nth_rw 2 [List.cons_append]
    dsimp only [V]; rw [clockedVerifier_stepCfg_cons]; dsimp only [clockedStep]
    rw [ite_eq_left hclk_f]; rfl
  obtain ⟨hclk_rew_run, hclk_rew_nr, hclk_rew_prod⟩ :=
    clocked_rewind_one_step M idxWeight h_idx_inv closeWeight h_close_inv
      cells t_clk ht_lt (.clockSeek q) (.clockRewind q) x_clk' ⟨q, Or.inl rfl⟩ ⟨by simp, by simp⟩
      hclk_step_eq (by simp [clockedVerifier, FiniteTapeMachine.cfgWeight, clockedWeight])
  let T₁ := 1 + t_clk + (t_clk + 1)
  have hto_clkRewL : V.runCfg T₁ ⟨[], st_L, ClockAlph.L :: cells.map ClockAlph.cell ++ [ClockAlph.R]⟩ =
      some ⟨[], .clockRewind q, ClockAlph.L :: cells₁.map ClockAlph.cell ++ [ClockAlph.R]⟩ := by
    obtain ⟨hw_r, _⟩ := hwalk_clk t_clk le_rfl
    rw [show T₁ = (1 + t_clk) + (t_clk + 1) from rfl,
      V.runCfg_add (1 + t_clk) (t_clk + 1), V.runCfg_add 1 t_clk, V.runCfg_one, hstepL,
      Option.bind_some, hw_r, Option.bind_some]
    exact hclk_rew_run
  have hto_clkRewL_prod : ∀ acc,
      runCfgProd V T₁ ⟨[], st_L, ClockAlph.L :: cells.map ClockAlph.cell ++ [ClockAlph.R]⟩ acc = acc := by
    intro acc
    obtain ⟨hw_r, hw_p⟩ := hwalk_clk t_clk le_rfl
    rw [show T₁ = (1 + t_clk) + (t_clk + 1) from rfl,
      runCfgProd_add V (1 + t_clk) (t_clk + 1) _ _ (by
        rw [V.runCfg_add 1 t_clk, V.runCfg_one, hstepL, Option.bind_some]; exact hw_r),
      hclk_rew_prod, runCfgProd_add V 1 t_clk _ _ (by rw [V.runCfg_one, hstepL]),
      runCfgProd_one, hwL, one_mul, hw_p]
  have hto_clkRewL_nr : ∀ t, 0 < t → t ≤ T₁ → ∃ ct,
      V.runCfg t ⟨[], st_L, ClockAlph.L :: cells.map ClockAlph.cell ++ [ClockAlph.R]⟩ = some ct ∧
      ct.state ≠ .valRewind ∧ ¬ (ct.state = .resetRewind ∧ ct.right.head? = some ClockAlph.L) := by
    intro t ht0 ht1
    by_cases h1 : t < 1 + t_clk
    · obtain ⟨hw_r, _⟩ := hwalk_clk (t - 1) (by omega)
      refine ⟨⟨[ClockAlph.L] ++ (cells.take (t - 1)).map ClockAlph.cell, .clockSeek q,
          (cells.drop (t - 1)).map ClockAlph.cell ++ [ClockAlph.R]⟩, ?_, by simp, by simp⟩
      rw [show t = 1 + (t - 1) by omega, V.runCfg_add 1 (t - 1), V.runCfg_one, hstepL, Option.bind_some]
      simpa using hw_r
    · by_cases h2 : t = T₁
      · subst h2; exact ⟨_, hto_clkRewL, by simp, by simp⟩
      · obtain ⟨hw_r, _⟩ := hwalk_clk t_clk le_rfl
        obtain ⟨ct, hct, hnv, hnr⟩ := hclk_rew_nr (t - (1 + t_clk)) (by dsimp only [T₁] at ht1 h2; omega)
        refine ⟨ct, ?_, hnv, hnr⟩
        rw [show t = (1 + t_clk) + (t - (1 + t_clk)) by omega,
          V.runCfg_add (1 + t_clk), V.runCfg_add 1 t_clk, V.runCfg_one, hstepL,
          Option.bind_some, hw_r, Option.bind_some]
        exact hct
  exact ⟨hcells₁_len, hcells₁_get, hto_clkRewL, hto_clkRewL_nr, hto_clkRewL_prod⟩

private lemma clocked_sim_phase2 {Digit : Type} [Fintype Digit] [DecidableEq Digit]
    (M : OneSidedTM (Option Digit)) {K : Type*} [Field K] {r : ℕ}
    (idxWeight : Digit → Matrix (Fin r) (Fin r) K) (h_idx_inv : ∀ d, IsUnit (idxWeight d).det)
    (closeWeight : Matrix (Fin r) (Fin r) K) (h_close_inv : IsUnit closeWeight.det)
    (q : M.State) (cells₁ : List (ClockCell Digit M.Γ)) (hd : ℕ) (hh_lt : hd < cells₁.length)
    (hhead : ∀ i (hi : i < cells₁.length), (cells₁[i]'hi).hasHead = decide (i = hd)) :
    let V := clockedVerifier M idxWeight h_idx_inv closeWeight h_close_inv
    let T₂ := 1 + hd
    V.runCfg T₂ ⟨[], .clockRewind q, ClockAlph.L :: cells₁.map ClockAlph.cell ++ [ClockAlph.R]⟩ =
      some ⟨[ClockAlph.L] ++ (cells₁.take hd).map ClockAlph.cell, .headSeek q (decide (hd = 0)),
        (cells₁.drop hd).map ClockAlph.cell ++ [ClockAlph.R]⟩ ∧
    (∀ t < T₂, ∃ ct,
      V.runCfg t ⟨[], .clockRewind q, ClockAlph.L :: cells₁.map ClockAlph.cell ++ [ClockAlph.R]⟩ = some ct ∧
      ct.state ≠ .valRewind ∧ ¬ (ct.state = .resetRewind ∧ ct.right.head? = some ClockAlph.L)) ∧
    ∀ acc, runCfgProd V T₂ ⟨[], .clockRewind q, ClockAlph.L :: cells₁.map ClockAlph.cell ++ [ClockAlph.R]⟩ acc = acc := by
  let V := clockedVerifier M idxWeight h_idx_inv closeWeight h_close_inv
  have hstep_hs0 : V.stepCfg ⟨[], .clockRewind q, ClockAlph.L :: cells₁.map ClockAlph.cell ++ [ClockAlph.R]⟩ =
      some ⟨[ClockAlph.L], .headSeek q true, cells₁.map ClockAlph.cell ++ [ClockAlph.R]⟩ := by
    simp [V, clockedVerifier, FiniteTapeMachine.stepCfg, clockedStep]
  have hw_hs0 : V.cfgWeight ⟨[], .clockRewind q, ClockAlph.L :: cells₁.map ClockAlph.cell ++ [ClockAlph.R]⟩ = 1 := by
    simp [V, clockedVerifier, FiniteTapeMachine.cfgWeight, clockedWeight]
  have hwalk_head : ∀ m ≤ hd,
      V.runCfg m ⟨[ClockAlph.L], .headSeek q true, cells₁.map ClockAlph.cell ++ [ClockAlph.R]⟩ =
        some ⟨[ClockAlph.L] ++ (cells₁.take m).map ClockAlph.cell, .headSeek q (decide (m = 0)),
          (cells₁.drop m).map ClockAlph.cell ++ [ClockAlph.R]⟩ ∧
      ∀ acc, runCfgProd V m ⟨[ClockAlph.L], .headSeek q true, cells₁.map ClockAlph.cell ++ [ClockAlph.R]⟩ acc = acc := by
    intro m hm
    induction m with
    | zero => simp [FiniteTapeMachine.runCfg, runCfgProd]
    | succ m ih =>
      obtain ⟨ih_r, ih_p⟩ := ih (by omega)
      have hmlt : m < cells₁.length := by omega
      have hhh : (cells₁[m]'hmlt).hasHead = false := by
        rw [hhead m hmlt]; exact decide_eq_false (by omega)
      have hst_m : V.stepCfg ⟨[ClockAlph.L] ++ (cells₁.take m).map ClockAlph.cell, .headSeek q (decide (m = 0)),
          (cells₁.drop m).map ClockAlph.cell ++ [ClockAlph.R]⟩ =
          some ⟨[ClockAlph.L] ++ (cells₁.take (m + 1)).map ClockAlph.cell, .headSeek q (decide (m + 1 = 0)),
            (cells₁.drop (m + 1)).map ClockAlph.cell ++ [ClockAlph.R]⟩ := by
        rw [List.drop_eq_getElem_cons hmlt, List.map_cons]
        nth_rw 2 [List.cons_append]
        dsimp only [V]; rw [clockedVerifier_stepCfg_cons]; dsimp only [clockedStep]
        simp only [hhh, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, decide_false,
          list_take_add_one_eq_append hmlt, List.map_append, List.map_cons, List.map_nil,
          List.append_assoc]
      have hw_m : V.cfgWeight ⟨[ClockAlph.L] ++ (cells₁.take m).map ClockAlph.cell, .headSeek q (decide (m = 0)),
          (cells₁.drop m).map ClockAlph.cell ++ [ClockAlph.R]⟩ = 1 := by
        rw [List.drop_eq_getElem_cons hmlt, List.map_cons]
        nth_rw 2 [List.cons_append]
        simp [V, clockedVerifier, FiniteTapeMachine.cfgWeight, clockedWeight]
      refine ⟨?_, ?_⟩
      · rw [V.runCfg_add m 1, ih_r, Option.bind_some, V.runCfg_one]; exact hst_m
      · intro acc; rw [runCfgProd_add V m 1 _ _ ih_r, runCfgProd_one, hw_m, one_mul, ih_p]
  obtain ⟨hhs_r, hhs_p⟩ := hwalk_head hd le_rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [V.runCfg_add 1 hd, V.runCfg_one, hstep_hs0, Option.bind_some]; exact hhs_r
  · intro t ht
    cases t with
    | zero => exact ⟨_, rfl, by simp, by simp⟩
    | succ t =>
      obtain ⟨hw_r, _⟩ := hwalk_head t (by omega)
      refine ⟨⟨[ClockAlph.L] ++ (cells₁.take t).map ClockAlph.cell, .headSeek q (decide (t = 0)),
          (cells₁.drop t).map ClockAlph.cell ++ [ClockAlph.R]⟩, ?_, by simp, by simp⟩
      rw [Nat.add_comm, V.runCfg_add 1 t, V.runCfg_one, hstep_hs0, Option.bind_some]; exact hw_r
  · intro acc
    rw [runCfgProd_add V 1 hd _ _ (by rw [V.runCfg_one, hstep_hs0]),
      runCfgProd_one, hw_hs0, one_mul, hhs_p]

private lemma clocked_sim_phase3_stay {Digit : Type} [Fintype Digit] [DecidableEq Digit]
    (M : OneSidedTM (Option Digit)) {K : Type*} [Field K] {r : ℕ}
    (idxWeight : Digit → Matrix (Fin r) (Fin r) K) (h_idx_inv : ∀ d, IsUnit (idxWeight d).det)
    (closeWeight : Matrix (Fin r) (Fin r) K) (h_close_inv : IsUnit closeWeight.det)
    (cells₁ : List (ClockCell Digit M.Γ)) (q q' : M.State) (a' : M.Γ) (hd : ℕ)
    (hh_lt : hd < cells₁.length)
    (hhd_hasHead : (cells₁[hd]'hh_lt).hasHead = true)
    (hm_step : M.step q (decide (hd = 0)) (cells₁[hd]'hh_lt).work = some (q', a', .stay)) :
    let V := clockedVerifier M idxWeight h_idx_inv closeWeight h_close_inv
    let cells' := listSet cells₁ hd { cells₁[hd]'hh_lt with work := a', hasHead := true }
    let T₃ := hd + 1
    cells'.length = cells₁.length ∧
    (∀ i (hi : i < cells'.length),
      (cells'[i]'hi).label = (cells₁[i]'(by rw [listSet_length _ _ _ hh_lt] at hi; exact hi)).label ∧
      (cells'[i]'hi).work = (if i = hd then a' else (cells₁[i]'(by rw [listSet_length _ _ _ hh_lt] at hi; exact hi)).work) ∧
      (cells'[i]'hi).hasHead = (if i = hd then true else (cells₁[i]'(by rw [listSet_length _ _ _ hh_lt] at hi; exact hi)).hasHead) ∧
      (cells'[i]'hi).clock = (cells₁[i]'(by rw [listSet_length _ _ _ hh_lt] at hi; exact hi)).clock) ∧
    V.runCfg T₃ ⟨[ClockAlph.L] ++ (cells₁.take hd).map ClockAlph.cell, .headSeek q (decide (hd = 0)),
        (cells₁.drop hd).map ClockAlph.cell ++ [ClockAlph.R]⟩ =
      some ⟨[], .simRewind q', ClockAlph.L :: cells'.map ClockAlph.cell ++ [ClockAlph.R]⟩ ∧
    (∀ t ≤ T₃, ∃ ct,
      V.runCfg t ⟨[ClockAlph.L] ++ (cells₁.take hd).map ClockAlph.cell, .headSeek q (decide (hd = 0)),
        (cells₁.drop hd).map ClockAlph.cell ++ [ClockAlph.R]⟩ = some ct ∧
      ct.state ≠ .valRewind ∧ ¬ (ct.state = .resetRewind ∧ ct.right.head? = some ClockAlph.L)) ∧
    ∀ acc, runCfgProd V T₃ ⟨[ClockAlph.L] ++ (cells₁.take hd).map ClockAlph.cell, .headSeek q (decide (hd = 0)),
        (cells₁.drop hd).map ClockAlph.cell ++ [ClockAlph.R]⟩ acc = acc := by
  let V := clockedVerifier M idxWeight h_idx_inv closeWeight h_close_inv
  let x_new : ClockCell Digit M.Γ := { cells₁[hd]'hh_lt with work := a', hasHead := true }
  let cells' := listSet cells₁ hd x_new
  have hlen' : cells'.length = cells₁.length := listSet_length cells₁ hd x_new hh_lt
  have hget' : ∀ i (hi : i < cells'.length),
      (cells'[i]'hi).label = (cells₁[i]'(by rw [← hlen']; exact hi)).label ∧
      (cells'[i]'hi).work = (if i = hd then a' else (cells₁[i]'(by rw [← hlen']; exact hi)).work) ∧
      (cells'[i]'hi).hasHead = (if i = hd then true else (cells₁[i]'(by rw [← hlen']; exact hi)).hasHead) ∧
      (cells'[i]'hi).clock = (cells₁[i]'(by rw [← hlen']; exact hi)).clock := by
    intro i hi
    have hi1 : i < cells₁.length := by rw [← hlen']; exact hi
    have h := listSet_getElem cells₁ hd x_new hh_lt i hi1
    dsimp only [cells'] at h ⊢; rw [h]
    split_ifs with heq
    · subst heq; exact ⟨rfl, rfl, rfl, rfl⟩
    · simp
  have hstep_at : V.stepCfg ⟨[ClockAlph.L] ++ (cells₁.take hd).map ClockAlph.cell,
      .headSeek q (decide (hd = 0)),
      ClockAlph.cell (cells₁[hd]'hh_lt) :: (cells₁.drop (hd + 1)).map ClockAlph.cell ++ [ClockAlph.R]⟩ =
      if h0 : [ClockAlph.L] ++ (cells₁.take hd).map ClockAlph.cell = [] then none else
        some ⟨([ClockAlph.L] ++ (cells₁.take hd).map ClockAlph.cell).dropLast, .simRewind q',
          ([ClockAlph.L] ++ (cells₁.take hd).map ClockAlph.cell).getLast h0 ::
            ClockAlph.cell x_new :: (cells₁.drop (hd + 1)).map ClockAlph.cell ++ [ClockAlph.R]⟩ := by
    nth_rw 2 [List.cons_append]
    dsimp only [V]; rw [clockedVerifier_stepCfg_cons]; dsimp only [clockedStep]
    rw [ite_eq_right (by simp [hhd_hasHead]), hm_step]; rfl
  obtain ⟨hrew_r, hrew_nr, hrew_p⟩ :=
    clocked_rewind_one_step M idxWeight h_idx_inv closeWeight h_close_inv
      cells₁ hd hh_lt (.headSeek q (decide (hd = 0))) (.simRewind q') x_new ⟨q', Or.inr rfl⟩
      ⟨by simp, by simp⟩ hstep_at (by simp [clockedVerifier, FiniteTapeMachine.cfgWeight, clockedWeight])
  refine ⟨hlen', hget', hrew_r, ?_, hrew_p⟩
  intro t ht
  by_cases hlt : t < hd + 1
  · exact hrew_nr t hlt
  · have heq : t = hd + 1 := by omega
    subst heq; exact ⟨_, hrew_r, by simp, by simp⟩

private lemma clocked_sim_phase3_right {Digit : Type} [Fintype Digit] [DecidableEq Digit]
    (M : OneSidedTM (Option Digit)) {K : Type*} [Field K] {r : ℕ}
    (idxWeight : Digit → Matrix (Fin r) (Fin r) K) (h_idx_inv : ∀ d, IsUnit (idxWeight d).det)
    (closeWeight : Matrix (Fin r) (Fin r) K) (h_close_inv : IsUnit closeWeight.det)
    (cells₁ : List (ClockCell Digit M.Γ)) (q q' : M.State) (a' : M.Γ) (hd : ℕ)
    (hh_lt : hd < cells₁.length) (hh_suc : hd + 1 < cells₁.length)
    (hhd_hasHead : (cells₁[hd]'hh_lt).hasHead = true)
    (hm_step : M.step q (decide (hd = 0)) (cells₁[hd]'hh_lt).work = some (q', a', .right)) :
    let V := clockedVerifier M idxWeight h_idx_inv closeWeight h_close_inv
    let cells₂ := listSet cells₁ hd { cells₁[hd]'hh_lt with work := a', hasHead := false }
    let cells' := listSet cells₂ (hd + 1) { cells₂[hd + 1]'(by rw [listSet_length _ _ _ hh_lt]; exact hh_suc) with hasHead := true }
    let T₃ := 1 + (hd + 2)
    cells'.length = cells₁.length ∧
    (∀ i (hi : i < cells'.length),
      (cells'[i]'hi).label = (cells₁[i]'(by rw [listSet_length _ _ _ (by rw [listSet_length _ _ _ hh_lt]; exact hh_suc), listSet_length _ _ _ hh_lt] at hi; exact hi)).label ∧
      (cells'[i]'hi).work = (if i = hd then a' else (cells₁[i]'(by rw [listSet_length _ _ _ (by rw [listSet_length _ _ _ hh_lt]; exact hh_suc), listSet_length _ _ _ hh_lt] at hi; exact hi)).work) ∧
      (cells'[i]'hi).hasHead = (if i = hd + 1 then true else if i = hd then false else (cells₁[i]'(by rw [listSet_length _ _ _ (by rw [listSet_length _ _ _ hh_lt]; exact hh_suc), listSet_length _ _ _ hh_lt] at hi; exact hi)).hasHead) ∧
      (cells'[i]'hi).clock = (cells₁[i]'(by rw [listSet_length _ _ _ (by rw [listSet_length _ _ _ hh_lt]; exact hh_suc), listSet_length _ _ _ hh_lt] at hi; exact hi)).clock) ∧
    V.runCfg T₃ ⟨[ClockAlph.L] ++ (cells₁.take hd).map ClockAlph.cell, .headSeek q (decide (hd = 0)),
        (cells₁.drop hd).map ClockAlph.cell ++ [ClockAlph.R]⟩ =
      some ⟨[], .simRewind q', ClockAlph.L :: cells'.map ClockAlph.cell ++ [ClockAlph.R]⟩ ∧
    (∀ t ≤ T₃, ∃ ct,
      V.runCfg t ⟨[ClockAlph.L] ++ (cells₁.take hd).map ClockAlph.cell, .headSeek q (decide (hd = 0)),
        (cells₁.drop hd).map ClockAlph.cell ++ [ClockAlph.R]⟩ = some ct ∧
      ct.state ≠ .valRewind ∧ ¬ (ct.state = .resetRewind ∧ ct.right.head? = some ClockAlph.L)) ∧
    ∀ acc, runCfgProd V T₃ ⟨[ClockAlph.L] ++ (cells₁.take hd).map ClockAlph.cell, .headSeek q (decide (hd = 0)),
        (cells₁.drop hd).map ClockAlph.cell ++ [ClockAlph.R]⟩ acc = acc := by
  let V := clockedVerifier M idxWeight h_idx_inv closeWeight h_close_inv
  let x_mid : ClockCell Digit M.Γ := { cells₁[hd]'hh_lt with work := a', hasHead := false }
  let cells₂ := listSet cells₁ hd x_mid
  have hcells₂_len : cells₂.length = cells₁.length := listSet_length cells₁ hd x_mid hh_lt
  have hlt_suc : hd + 1 < cells₂.length := by rw [hcells₂_len]; exact hh_suc
  have hstep_hs_r : V.stepCfg ⟨[ClockAlph.L] ++ (cells₁.take hd).map ClockAlph.cell,
      .headSeek q (decide (hd = 0)), (cells₁.drop hd).map ClockAlph.cell ++ [ClockAlph.R]⟩ =
      some ⟨[ClockAlph.L] ++ (cells₂.take (hd + 1)).map ClockAlph.cell, .placeHeadRight q',
        (cells₂.drop (hd + 1)).map ClockAlph.cell ++ [ClockAlph.R]⟩ := by
    rw [List.drop_eq_getElem_cons hh_lt, List.map_cons]
    nth_rw 2 [List.cons_append]
    dsimp only [V]; rw [clockedVerifier_stepCfg_cons]; dsimp only [clockedStep]
    rw [ite_eq_right (by simp [hhd_hasHead]), hm_step]
    have hlen_pre : (cells₁.take hd ++ [x_mid]).length = hd + 1 := by
      simp [List.length_take]; omega
    have htk : cells₂.take (hd + 1) = cells₁.take hd ++ [x_mid] := by
      dsimp only [cells₂, listSet]
      rw [List.take_append_of_le_length hlen_pre.ge, List.take_of_length_le hlen_pre.le]
    have hdr : cells₂.drop (hd + 1) = cells₁.drop (hd + 1) := by
      dsimp only [cells₂, listSet]
      rw [List.drop_append_of_le_length hlen_pre.ge, List.drop_eq_nil_of_le hlen_pre.le, List.nil_append]
    simp only [htk, hdr, List.map_append, List.map_cons, List.map_nil, List.append_assoc]; rfl
  have hw_hs_r : V.cfgWeight ⟨[ClockAlph.L] ++ (cells₁.take hd).map ClockAlph.cell,
      .headSeek q (decide (hd = 0)), (cells₁.drop hd).map ClockAlph.cell ++ [ClockAlph.R]⟩ = 1 := by
    rw [List.drop_eq_getElem_cons hh_lt, List.map_cons]
    nth_rw 2 [List.cons_append]
    simp [V, clockedVerifier, FiniteTapeMachine.cfgWeight, clockedWeight]
  let x_new : ClockCell Digit M.Γ := { cells₂[hd + 1]'hlt_suc with hasHead := true }
  let cells' := listSet cells₂ (hd + 1) x_new
  have hstep_phr : V.stepCfg ⟨[ClockAlph.L] ++ (cells₂.take (hd + 1)).map ClockAlph.cell,
      .placeHeadRight q',
      ClockAlph.cell (cells₂[hd + 1]'hlt_suc) ::
        (cells₂.drop ((hd + 1) + 1)).map ClockAlph.cell ++ [ClockAlph.R]⟩ =
      if h0 : [ClockAlph.L] ++ (cells₂.take (hd + 1)).map ClockAlph.cell = [] then none else
        some ⟨([ClockAlph.L] ++ (cells₂.take (hd + 1)).map ClockAlph.cell).dropLast, .simRewind q',
          ([ClockAlph.L] ++ (cells₂.take (hd + 1)).map ClockAlph.cell).getLast h0 ::
            ClockAlph.cell x_new :: (cells₂.drop ((hd + 1) + 1)).map ClockAlph.cell ++ [ClockAlph.R]⟩ := by
    nth_rw 2 [List.cons_append]
    dsimp only [V]; rw [clockedVerifier_stepCfg_cons]; dsimp only [clockedStep]; rfl
  obtain ⟨hrew_r, hrew_nr, hrew_p⟩ :=
    clocked_rewind_one_step M idxWeight h_idx_inv closeWeight h_close_inv
      cells₂ (hd + 1) hlt_suc (.placeHeadRight q') (.simRewind q') x_new ⟨q', Or.inr rfl⟩
      ⟨by simp, by simp⟩ hstep_phr (by simp [clockedVerifier, FiniteTapeMachine.cfgWeight, clockedWeight])
  have hcells₂_get : ∀ i (hi : i < cells₂.length),
      (cells₂[i]'hi).label = (cells₁[i]'(by rw [← hcells₂_len]; exact hi)).label ∧
      (cells₂[i]'hi).work = (if i = hd then a' else (cells₁[i]'(by rw [← hcells₂_len]; exact hi)).work) ∧
      (cells₂[i]'hi).hasHead = (if i = hd then false else (cells₁[i]'(by rw [← hcells₂_len]; exact hi)).hasHead) ∧
      (cells₂[i]'hi).clock = (cells₁[i]'(by rw [← hcells₂_len]; exact hi)).clock := by
    intro i hi
    have hi1 : i < cells₁.length := by rw [← hcells₂_len]; exact hi
    have h := listSet_getElem cells₁ hd x_mid hh_lt i hi1
    dsimp only [cells₂] at h ⊢; rw [h]
    split_ifs with heq
    · subst heq; exact ⟨rfl, rfl, rfl, rfl⟩
    · simp
  have hlen' : cells'.length = cells₁.length := by
    rw [listSet_length cells₂ (hd + 1) x_new hlt_suc, hcells₂_len]
  refine ⟨hlen', ?_, ?_, ?_, ?_⟩
  · intro i hi
    have hi2 : i < cells₂.length := by rw [listSet_length cells₂ (hd + 1) x_new hlt_suc] at hi; exact hi
    have h := listSet_getElem cells₂ (hd + 1) x_new hlt_suc i hi2
    dsimp only [cells'] at h ⊢; rw [h]
    by_cases heq : i = hd + 1
    · simp only [ite_eq_left heq]; dsimp only [x_new]
      have hne_s : hd + 1 ≠ hd := by omega
      have h1 := (hcells₂_get (hd + 1) hlt_suc).1
      have h2 := (hcells₂_get (hd + 1) hlt_suc).2.1
      have h4 := (hcells₂_get (hd + 1) hlt_suc).2.2.2
      rw [ite_eq_right hne_s] at h2
      exact ⟨by simpa [heq] using h1,
        by simp only [heq, ite_eq_right hne_s]; exact h2,
        rfl,
        by simpa [heq] using h4⟩
    · simp only [ite_eq_right heq]
      exact hcells₂_get i hi2
  · rw [V.runCfg_add 1 (hd + 2), V.runCfg_one, hstep_hs_r, Option.bind_some]; exact hrew_r
  · intro t ht
    cases t with
    | zero => exact ⟨_, rfl, by simp, by simp⟩
    | succ t =>
      by_cases hlt : t < hd + 2
      · obtain ⟨ct, hct, hnv, hnr⟩ := hrew_nr t hlt
        refine ⟨ct, ?_, hnv, hnr⟩
        rw [Nat.add_comm, V.runCfg_add 1 t, V.runCfg_one, hstep_hs_r, Option.bind_some]; exact hct
      · have heq : t = hd + 2 := by omega
        subst heq
        refine ⟨⟨[], .simRewind q', ClockAlph.L :: cells'.map ClockAlph.cell ++ [ClockAlph.R]⟩,
          ?_, by simp, by simp⟩
        rw [Nat.add_comm, V.runCfg_add 1 (hd + 2), V.runCfg_one, hstep_hs_r, Option.bind_some]; exact hrew_r
  · intro acc
    rw [runCfgProd_add V 1 (hd + 2) _ _ (by rw [V.runCfg_one, hstep_hs_r]),
      runCfgProd_one, hw_hs_r, one_mul, hrew_p]

private lemma clocked_sim_phase3_left {Digit : Type} [Fintype Digit] [DecidableEq Digit]
    (M : OneSidedTM (Option Digit)) {K : Type*} [Field K] {r : ℕ}
    (idxWeight : Digit → Matrix (Fin r) (Fin r) K) (h_idx_inv : ∀ d, IsUnit (idxWeight d).det)
    (closeWeight : Matrix (Fin r) (Fin r) K) (h_close_inv : IsUnit closeWeight.det)
    (cells₁ : List (ClockCell Digit M.Γ)) (q q' : M.State) (a' : M.Γ) (h₀ : ℕ)
    (hh_lt : h₀ + 1 < cells₁.length)
    (hhd_hasHead : (cells₁[h₀ + 1]'hh_lt).hasHead = true)
    (hm_step : M.step q (decide (h₀ + 1 = 0)) (cells₁[h₀ + 1]'hh_lt).work = some (q', a', .left)) :
    let V := clockedVerifier M idxWeight h_idx_inv closeWeight h_close_inv
    let cells₂ := listSet cells₁ (h₀ + 1) { cells₁[h₀ + 1]'hh_lt with work := a', hasHead := false }
    let cells' := listSet cells₂ h₀ { cells₂[h₀]'(by rw [listSet_length _ _ _ hh_lt]; omega) with hasHead := true }
    let T₃ := 1 + (h₀ + 1)
    cells'.length = cells₁.length ∧
    (∀ i (hi : i < cells'.length),
      (cells'[i]'hi).label = (cells₁[i]'(by rw [listSet_length _ _ _ (by rw [listSet_length _ _ _ hh_lt]; omega), listSet_length _ _ _ hh_lt] at hi; exact hi)).label ∧
      (cells'[i]'hi).work = (if i = h₀ + 1 then a' else (cells₁[i]'(by rw [listSet_length _ _ _ (by rw [listSet_length _ _ _ hh_lt]; omega), listSet_length _ _ _ hh_lt] at hi; exact hi)).work) ∧
      (cells'[i]'hi).hasHead = (if i = h₀ then true else if i = h₀ + 1 then false else (cells₁[i]'(by rw [listSet_length _ _ _ (by rw [listSet_length _ _ _ hh_lt]; omega), listSet_length _ _ _ hh_lt] at hi; exact hi)).hasHead) ∧
      (cells'[i]'hi).clock = (cells₁[i]'(by rw [listSet_length _ _ _ (by rw [listSet_length _ _ _ hh_lt]; omega), listSet_length _ _ _ hh_lt] at hi; exact hi)).clock) ∧
    V.runCfg T₃ ⟨[ClockAlph.L] ++ (cells₁.take (h₀ + 1)).map ClockAlph.cell, .headSeek q (decide (h₀ + 1 = 0)),
        (cells₁.drop (h₀ + 1)).map ClockAlph.cell ++ [ClockAlph.R]⟩ =
      some ⟨[], .simRewind q', ClockAlph.L :: cells'.map ClockAlph.cell ++ [ClockAlph.R]⟩ ∧
    (∀ t ≤ T₃, ∃ ct,
      V.runCfg t ⟨[ClockAlph.L] ++ (cells₁.take (h₀ + 1)).map ClockAlph.cell, .headSeek q (decide (h₀ + 1 = 0)),
        (cells₁.drop (h₀ + 1)).map ClockAlph.cell ++ [ClockAlph.R]⟩ = some ct ∧
      ct.state ≠ .valRewind ∧ ¬ (ct.state = .resetRewind ∧ ct.right.head? = some ClockAlph.L)) ∧
    ∀ acc, runCfgProd V T₃ ⟨[ClockAlph.L] ++ (cells₁.take (h₀ + 1)).map ClockAlph.cell, .headSeek q (decide (h₀ + 1 = 0)),
        (cells₁.drop (h₀ + 1)).map ClockAlph.cell ++ [ClockAlph.R]⟩ acc = acc := by
  let V := clockedVerifier M idxWeight h_idx_inv closeWeight h_close_inv
  let x_mid : ClockCell Digit M.Γ := { cells₁[h₀ + 1]'hh_lt with work := a', hasHead := false }
  let cells₂ := listSet cells₁ (h₀ + 1) x_mid
  have hcells₂_len : cells₂.length = cells₁.length := listSet_length cells₁ (h₀ + 1) x_mid hh_lt
  have hlt_h₀ : h₀ < cells₂.length := by rw [hcells₂_len]; omega
  have htake_split : cells₁.take (h₀ + 1) = cells₁.take h₀ ++ [cells₁[h₀]'(by omega)] :=
    list_take_add_one_eq_append (by omega)
  have hstep_hs_l : V.stepCfg ⟨[ClockAlph.L] ++ (cells₁.take (h₀ + 1)).map ClockAlph.cell,
      .headSeek q (decide (h₀ + 1 = 0)),
      (cells₁.drop (h₀ + 1)).map ClockAlph.cell ++ [ClockAlph.R]⟩ =
      some ⟨[ClockAlph.L] ++ (cells₂.take h₀).map ClockAlph.cell, .placeHeadLeft q',
        (cells₂.drop h₀).map ClockAlph.cell ++ [ClockAlph.R]⟩ := by
    rw [List.drop_eq_getElem_cons hh_lt, List.map_cons]
    nth_rw 2 [List.cons_append]
    dsimp only [V]; rw [clockedVerifier_stepCfg_cons]; dsimp only [clockedStep]
    rw [ite_eq_right (by simp [hhd_hasHead]), hm_step]
    dsimp only
    rw [ite_eq_right (by simp)]
    dsimp only
    have hne : [ClockAlph.L] ++ (cells₁.take (h₀ + 1)).map ClockAlph.cell ≠ [] := by simp
    rw [dite_eq_right hne]
    have htk2 : cells₂.take h₀ = cells₁.take h₀ := by
      simp only [cells₂, listSet, List.append_assoc]
      rw [List.take_append_of_le_length (by simp [List.length_take]; omega),
        List.take_take, Nat.min_eq_left (by omega)]
    have hget2 : cells₂[h₀]'hlt_h₀ = cells₁[h₀]'(by omega) := by
      have := listSet_getElem cells₁ (h₀ + 1) x_mid hh_lt h₀ (by omega)
      dsimp only [cells₂] at this ⊢
      simpa [show h₀ ≠ h₀ + 1 by omega] using this
    have hd : ([ClockAlph.L] ++ (cells₁.take (h₀ + 1)).map ClockAlph.cell).dropLast =
        [ClockAlph.L] ++ (cells₂.take h₀).map ClockAlph.cell := by
      rw [htake_split, List.map_append, List.map_cons, List.map_nil, ← List.append_assoc,
        List.dropLast_concat, htk2]
    have hg : ([ClockAlph.L] ++ (cells₁.take (h₀ + 1)).map ClockAlph.cell).getLast hne =
        ClockAlph.cell (cells₂[h₀]'hlt_h₀) := by
      simp only [htake_split, List.map_append, List.map_cons, List.map_nil, ← List.append_assoc,
        List.getLast_concat, hget2]
    have hdr2 : cells₂.drop h₀ = cells₂[h₀]'hlt_h₀ :: x_mid :: cells₁.drop ((h₀ + 1) + 1) := by
      simp only [cells₂, listSet, htake_split, List.append_assoc]
      rw [List.drop_append_of_le_length (by simp [List.length_take]; omega)]
      simp [List.length_take, Nat.min_eq_left (by omega : h₀ ≤ cells₁.length)]
    rw [hd, hg, hdr2]
    simp only [List.map_cons, List.cons_append, List.nil_append]
    rfl
  have hw_hs_l : V.cfgWeight ⟨[ClockAlph.L] ++ (cells₁.take (h₀ + 1)).map ClockAlph.cell,
      .headSeek q (decide (h₀ + 1 = 0)),
      (cells₁.drop (h₀ + 1)).map ClockAlph.cell ++ [ClockAlph.R]⟩ = 1 := by
    rw [List.drop_eq_getElem_cons hh_lt, List.map_cons]
    nth_rw 2 [List.cons_append]
    simp [V, clockedVerifier, FiniteTapeMachine.cfgWeight, clockedWeight]
  let x_new : ClockCell Digit M.Γ := { cells₂[h₀]'hlt_h₀ with hasHead := true }
  let cells' := listSet cells₂ h₀ x_new
  have hstep_phl : V.stepCfg ⟨[ClockAlph.L] ++ (cells₂.take h₀).map ClockAlph.cell, .placeHeadLeft q',
      ClockAlph.cell (cells₂[h₀]'hlt_h₀) :: (cells₂.drop (h₀ + 1)).map ClockAlph.cell ++ [ClockAlph.R]⟩ =
      if h0 : [ClockAlph.L] ++ (cells₂.take h₀).map ClockAlph.cell = [] then none else
        some ⟨([ClockAlph.L] ++ (cells₂.take h₀).map ClockAlph.cell).dropLast, .simRewind q',
          ([ClockAlph.L] ++ (cells₂.take h₀).map ClockAlph.cell).getLast h0 ::
            ClockAlph.cell x_new :: (cells₂.drop (h₀ + 1)).map ClockAlph.cell ++ [ClockAlph.R]⟩ := by
    nth_rw 2 [List.cons_append]
    dsimp only [V]; rw [clockedVerifier_stepCfg_cons]; dsimp only [clockedStep]; rfl
  obtain ⟨hrew_r, hrew_nr, hrew_p⟩ :=
    clocked_rewind_one_step M idxWeight h_idx_inv closeWeight h_close_inv
      cells₂ h₀ hlt_h₀ (.placeHeadLeft q') (.simRewind q') x_new ⟨q', Or.inr rfl⟩
      ⟨by simp, by simp⟩ hstep_phl (by simp [clockedVerifier, FiniteTapeMachine.cfgWeight, clockedWeight])
  have hcells₂_get : ∀ i (hi : i < cells₂.length),
      (cells₂[i]'hi).label = (cells₁[i]'(by rw [← hcells₂_len]; exact hi)).label ∧
      (cells₂[i]'hi).work = (if i = h₀ + 1 then a' else (cells₁[i]'(by rw [← hcells₂_len]; exact hi)).work) ∧
      (cells₂[i]'hi).hasHead = (if i = h₀ + 1 then false else (cells₁[i]'(by rw [← hcells₂_len]; exact hi)).hasHead) ∧
      (cells₂[i]'hi).clock = (cells₁[i]'(by rw [← hcells₂_len]; exact hi)).clock := by
    intro i hi
    have hi1 : i < cells₁.length := by rw [← hcells₂_len]; exact hi
    have h := listSet_getElem cells₁ (h₀ + 1) x_mid hh_lt i hi1
    dsimp only [cells₂] at h ⊢; rw [h]
    split_ifs with heq
    · subst heq; exact ⟨rfl, rfl, rfl, rfl⟩
    · simp
  have hlen' : cells'.length = cells₁.length := by
    rw [listSet_length cells₂ h₀ x_new hlt_h₀, hcells₂_len]
  refine ⟨hlen', ?_, ?_, ?_, ?_⟩
  · intro i hi
    have hi2 : i < cells₂.length := by rw [listSet_length cells₂ h₀ x_new hlt_h₀] at hi; exact hi
    have h := listSet_getElem cells₂ h₀ x_new hlt_h₀ i hi2
    dsimp only [cells'] at h ⊢; rw [h]
    by_cases heq : i = h₀
    · simp only [ite_eq_left heq]; dsimp only [x_new]
      have hne_s : h₀ ≠ h₀ + 1 := by omega
      have h1 := (hcells₂_get h₀ hlt_h₀).1
      have h2 := (hcells₂_get h₀ hlt_h₀).2.1
      have h4 := (hcells₂_get h₀ hlt_h₀).2.2.2
      rw [ite_eq_right hne_s] at h2
      exact ⟨by simpa [heq] using h1,
        by simp only [heq, ite_eq_right hne_s]; exact h2,
        rfl,
        by simpa [heq] using h4⟩
    · simp only [ite_eq_right heq]
      exact hcells₂_get i hi2
  · rw [V.runCfg_add 1 (h₀ + 1), V.runCfg_one, hstep_hs_l, Option.bind_some]; exact hrew_r
  · intro t ht
    cases t with
    | zero => exact ⟨_, rfl, by simp, by simp⟩
    | succ t =>
      by_cases hlt : t < h₀ + 1
      · obtain ⟨ct, hct, hnv, hnr⟩ := hrew_nr t hlt
        refine ⟨ct, ?_, hnv, hnr⟩
        rw [Nat.add_comm, V.runCfg_add 1 t, V.runCfg_one, hstep_hs_l, Option.bind_some]; exact hct
      · have heq : t = h₀ + 1 := by omega
        subst heq
        refine ⟨⟨[], .simRewind q', ClockAlph.L :: cells'.map ClockAlph.cell ++ [ClockAlph.R]⟩,
          ?_, by simp, by simp⟩
        rw [Nat.add_comm, V.runCfg_add 1 (h₀ + 1), V.runCfg_one, hstep_hs_l, Option.bind_some]; exact hrew_r
  · intro acc
    rw [runCfgProd_add V 1 (h₀ + 1) _ _ (by rw [V.runCfg_one, hstep_hs_l]),
      runCfgProd_one, hw_hs_l, one_mul, hrew_p]

private lemma clocked_sim_one_step_complete {Digit : Type} [Fintype Digit] [DecidableEq Digit]
    (M : OneSidedTM (Option Digit)) {K : Type*} [Field K] {r : ℕ}
    (idxWeight : Digit → Matrix (Fin r) (Fin r) K) (h_idx_inv : ∀ d, IsUnit (idxWeight d).det)
    (closeWeight : Matrix (Fin r) (Fin r) K) (h_close_inv : IsUnit closeWeight.det)
    (w_e : List Digit) (n p t_clk : ℕ)
    (st_L : ClockState M.State) (q : M.State)
    (hst : (st_L = .valRewind ∧ q = M.start) ∨ st_L = .simRewind q)
    (hq_ne : q ≠ M.accept)
    (cells : List (ClockCell Digit M.Γ)) (cfg cfg' : M.Cfg)
    (_hc_len : cells.length = w_e.length + n + 2 + p)
    (ht_lt : t_clk < cells.length)
    (hh_lt : cfg.head < cells.length)
    (hstate : cfg.state = q)
    (hMstep : M.stepCfg cfg = some cfg')
    (hh'_lt : cfg'.head < cells.length)
    (hlbl : ∀ i (hi : i < cells.length) (hi' : i < (canonClockLabels w_e n p).length),
      (cells[i]'hi).label = (canonClockLabels w_e n p)[i]'hi')
    (hwork : ∀ i (hi : i < cells.length), (cells[i]'hi).work = cfg.tape i)
    (hhead : ∀ i (hi : i < cells.length), (cells[i]'hi).hasHead = decide (i = cfg.head))
    (hclk : ∀ i (hi : i < cells.length), (cells[i]'hi).clock = decide (i < t_clk)) :
    let V := clockedVerifier M idxWeight h_idx_inv closeWeight h_close_inv
    ∃ (cells' : List (ClockCell Digit M.Γ)) (t_step : ℕ),
      cells'.length = cells.length ∧ 0 < t_step ∧
      (∀ i (hi : i < cells'.length) (hi' : i < (canonClockLabels w_e n p).length),
        (cells'[i]'hi).label = (canonClockLabels w_e n p)[i]'hi') ∧
      (∀ i (hi : i < cells'.length), (cells'[i]'hi).work = cfg'.tape i) ∧
      (∀ i (hi : i < cells'.length), (cells'[i]'hi).hasHead = decide (i = cfg'.head)) ∧
      (∀ i (hi : i < cells'.length), (cells'[i]'hi).clock = decide (i < t_clk + 1)) ∧
      V.runCfg t_step ⟨[], st_L, .L :: cells.map .cell ++ .R :: []⟩ =
        some ⟨[], .simRewind cfg'.state, .L :: cells'.map .cell ++ .R :: []⟩ ∧
      (∀ t, 0 < t → t ≤ t_step → ∃ ct,
        V.runCfg t ⟨[], st_L, .L :: cells.map .cell ++ .R :: []⟩ = some ct ∧
        ct.state ≠ .valRewind ∧ ¬ (ct.state = .resetRewind ∧ ct.right.head? = some .L)) ∧
      ∀ acc, runCfgProd V t_step ⟨[], st_L, .L :: cells.map .cell ++ .R :: []⟩ acc = acc := by
  let V := clockedVerifier M idxWeight h_idx_inv closeWeight h_close_inv
  obtain ⟨hcells₁_len, hcells₁_get, hto_clkRewL, hto_clkRewL_nr, hto_clkRewL_prod⟩ :=
    clocked_sim_phase1 M idxWeight h_idx_inv closeWeight h_close_inv t_clk st_L q hst hq_ne cells ht_lt hclk
  let cells₁ := listSet cells t_clk { cells[t_clk]'ht_lt with clock := true }
  let T₁ := 1 + t_clk + (t_clk + 1)
  have hhh_lt1 : cfg.head < cells₁.length := by rw [hcells₁_len]; exact hh_lt
  obtain ⟨hto_head, hto_head_nr, hto_head_prod⟩ :=
    clocked_sim_phase2 M idxWeight h_idx_inv closeWeight h_close_inv q cells₁ cfg.head hhh_lt1
      (fun i hi => by rw [(hcells₁_get i hi).2.2.1, hhead i (by rw [← hcells₁_len]; exact hi)])
  let T₂ := 1 + cfg.head
  have hhd_hasHead : (cells₁[cfg.head]'hhh_lt1).hasHead = true := by
    rw [(hcells₁_get cfg.head hhh_lt1).2.2.1, hhead cfg.head hh_lt]; simp
  have hhd_work : (cells₁[cfg.head]'hhh_lt1).work = cfg.tape cfg.head := by
    rw [(hcells₁_get cfg.head hhh_lt1).2.1, hwork cfg.head hh_lt]
  dsimp only [OneSidedTM.stepCfg] at hMstep
  rw [hstate] at hMstep
  cases hm_step : M.step q (decide (cfg.head = 0)) (cfg.tape cfg.head) with
  | none => rw [hm_step] at hMstep; cases hMstep
  | some val =>
    rcases val with ⟨q', a', dir⟩
    rw [hm_step] at hMstep
    simp only [Option.some.injEq] at hMstep
    subst cfg'
    have hm_step' : M.step q (decide (cfg.head = 0)) (cells₁[cfg.head]'hhh_lt1).work = some (q', a', dir) := by
      rw [hhd_work]; exact hm_step
    let P : FTMCfg (ClockAlph Digit M.Γ) (ClockState M.State) → Prop :=
      fun ct => ct.state ≠ .valRewind ∧ ¬ (ct.state = .resetRewind ∧ ct.right.head? = some ClockAlph.L)
    cases dir with
    | stay =>
      obtain ⟨hlen', hget', h3_r, h3_nr, h3_p⟩ :=
        clocked_sim_phase3_stay M idxWeight h_idx_inv closeWeight h_close_inv
          cells₁ q q' a' cfg.head hhh_lt1 hhd_hasHead hm_step'
      obtain ⟨hcat_r, hcat_nr, hcat_p⟩ := clocked_concat_run3 V _ _ _ _ T₁ T₂ (cfg.head + 1) P
        hto_clkRewL hto_head h3_r hto_clkRewL_prod hto_head_prod h3_p hto_clkRewL_nr hto_head_nr h3_nr
      refine ⟨_, T₁ + T₂ + (cfg.head + 1), by rw [hlen', hcells₁_len], by omega, ?_, ?_, ?_, ?_,
        hcat_r, hcat_nr, hcat_p⟩
      · intro i hi hi'
        have hi1 : i < cells₁.length := by rw [← hlen']; exact hi
        have hic : i < cells.length := by rw [← hcells₁_len]; exact hi1
        rw [(hget' i hi).1, (hcells₁_get i hi1).1, hlbl i hic hi']
      · intro i hi
        have hi1 : i < cells₁.length := by rw [← hlen']; exact hi
        have hic : i < cells.length := by rw [← hcells₁_len]; exact hi1
        rw [(hget' i hi).2.1]
        split_ifs with heq
        · subst heq; simp [Function.update_self]
        · rw [(hcells₁_get i hi1).2.1, hwork i hic]
          simp [Function.update_of_ne heq]
      · intro i hi
        have hi1 : i < cells₁.length := by rw [← hlen']; exact hi
        have hic : i < cells.length := by rw [← hcells₁_len]; exact hi1
        rw [(hget' i hi).2.2.1]
        split_ifs with heq
        · subst heq; simp
        · rw [(hcells₁_get i hi1).2.2.1, hhead i hic]
      · intro i hi
        have hi1 : i < cells₁.length := by rw [← hlen']; exact hi
        rw [(hget' i hi).2.2.2, (hcells₁_get i hi1).2.2.2]
    | right =>
      have hhh_suc1 : cfg.head + 1 < cells₁.length := by
        dsimp at hh'_lt; rw [hcells₁_len]; exact hh'_lt
      obtain ⟨hlen', hget', h3_r, h3_nr, h3_p⟩ :=
        clocked_sim_phase3_right M idxWeight h_idx_inv closeWeight h_close_inv
          cells₁ q q' a' cfg.head hhh_lt1 hhh_suc1 hhd_hasHead hm_step'
      obtain ⟨hcat_r, hcat_nr, hcat_p⟩ := clocked_concat_run3 V _ _ _ _ T₁ T₂ (1 + (cfg.head + 2)) P
        hto_clkRewL hto_head h3_r hto_clkRewL_prod hto_head_prod h3_p hto_clkRewL_nr hto_head_nr h3_nr
      refine ⟨_, T₁ + T₂ + (1 + (cfg.head + 2)), by rw [hlen', hcells₁_len], by omega, ?_, ?_, ?_, ?_,
        hcat_r, hcat_nr, hcat_p⟩
      · intro i hi hi'
        have hi1 : i < cells₁.length := by rw [← hlen']; exact hi
        have hic : i < cells.length := by rw [← hcells₁_len]; exact hi1
        rw [(hget' i hi).1, (hcells₁_get i hi1).1, hlbl i hic hi']
      · intro i hi
        have hi1 : i < cells₁.length := by rw [← hlen']; exact hi
        have hic : i < cells.length := by rw [← hcells₁_len]; exact hi1
        rw [(hget' i hi).2.1]
        split_ifs with heq
        · subst heq; simp [Function.update_self]
        · rw [(hcells₁_get i hi1).2.1, hwork i hic]
          simp [Function.update_of_ne heq]
      · intro i hi
        have hi1 : i < cells₁.length := by rw [← hlen']; exact hi
        have hic : i < cells.length := by rw [← hcells₁_len]; exact hi1
        rw [(hget' i hi).2.2.1]
        split_ifs with heq1 heq0
        · subst heq1; simp
        · subst heq0; simp
        · rw [(hcells₁_get i hi1).2.2.1, hhead i hic]
          simp [decide_eq_false heq0, decide_eq_false heq1]
      · intro i hi
        have hi1 : i < cells₁.length := by rw [← hlen']; exact hi
        rw [(hget' i hi).2.2.2, (hcells₁_get i hi1).2.2.2]
    | left =>
      have hnot_zero : cfg.head ≠ 0 := by
        intro hz
        have hzero : decide (cfg.head = 0) = true := decide_eq_true hz
        rw [hzero] at hm_step
        exact absurd rfl (M.no_left_at_zero _ _ _ _ _ hm_step)
      obtain ⟨h₀, hh₀⟩ := Nat.exists_eq_succ_of_ne_zero hnot_zero
      have hh₀' : cfg.head = h₀ + 1 := hh₀
      have hlt_h₀1 : h₀ + 1 < cells₁.length := by omega
      have hhd_hasHead' : (cells₁[h₀ + 1]'hlt_h₀1).hasHead = true := by
        simpa [hh₀'] using hhd_hasHead
      have hm_step'' : M.step q (decide (h₀ + 1 = 0)) (cells₁[h₀ + 1]'hlt_h₀1).work = some (q', a', .left) := by
        simpa [hh₀'] using hm_step'
      obtain ⟨hlen', hget', h3_r, h3_nr, h3_p⟩ :=
        clocked_sim_phase3_left M idxWeight h_idx_inv closeWeight h_close_inv
          cells₁ q q' a' h₀ hlt_h₀1 hhd_hasHead' hm_step''
      have hto_head' : V.runCfg (1 + (h₀ + 1))
          ⟨[], .clockRewind q, ClockAlph.L :: cells₁.map ClockAlph.cell ++ [ClockAlph.R]⟩ =
          some ⟨[ClockAlph.L] ++ (cells₁.take (h₀ + 1)).map ClockAlph.cell, .headSeek q (decide (h₀ + 1 = 0)),
            (cells₁.drop (h₀ + 1)).map ClockAlph.cell ++ [ClockAlph.R]⟩ := by
        simpa [hh₀'] using hto_head
      have hto_head_nr' : ∀ t < 1 + (h₀ + 1), ∃ ct,
          V.runCfg t ⟨[], .clockRewind q, ClockAlph.L :: cells₁.map ClockAlph.cell ++ [ClockAlph.R]⟩ = some ct ∧
          P ct := fun t ht => hto_head_nr t (by omega)
      have hto_head_prod' : ∀ acc, runCfgProd V (1 + (h₀ + 1))
          ⟨[], .clockRewind q, ClockAlph.L :: cells₁.map ClockAlph.cell ++ [ClockAlph.R]⟩ acc = acc := by
        simpa [hh₀'] using hto_head_prod
      obtain ⟨hcat_r, hcat_nr, hcat_p⟩ := clocked_concat_run3 V _ _ _ _ T₁ (1 + (h₀ + 1)) (1 + (h₀ + 1)) P
        hto_clkRewL hto_head' h3_r hto_clkRewL_prod hto_head_prod' h3_p hto_clkRewL_nr hto_head_nr' h3_nr
      refine ⟨_, T₁ + (1 + (h₀ + 1)) + (1 + (h₀ + 1)), by rw [hlen', hcells₁_len], by omega, ?_, ?_, ?_, ?_,
        hcat_r, hcat_nr, hcat_p⟩
      · intro i hi hi'
        have hi1 : i < cells₁.length := by rw [← hlen']; exact hi
        have hic : i < cells.length := by rw [← hcells₁_len]; exact hi1
        rw [(hget' i hi).1, (hcells₁_get i hi1).1, hlbl i hic hi']
      · intro i hi
        have hi1 : i < cells₁.length := by rw [← hlen']; exact hi
        have hic : i < cells.length := by rw [← hcells₁_len]; exact hi1
        rw [(hget' i hi).2.1]
        split_ifs with heq
        · rw [heq, hh₀']; simp [Function.update_self]
        · have hne : i ≠ cfg.head := by omega
          rw [(hcells₁_get i hi1).2.1, hwork i hic]
          simp [Function.update_of_ne hne]
      · intro i hi
        have hi1 : i < cells₁.length := by rw [← hlen']; exact hi
        have hic : i < cells.length := by rw [← hcells₁_len]; exact hi1
        rw [(hget' i hi).2.2.1]
        split_ifs with heq1 heq0
        · subst heq1; simp [hh₀']
        · subst heq0; simp [hh₀']
        · have hne : i ≠ cfg.head := by omega
          have hne1 : i ≠ cfg.head - 1 := by omega
          rw [(hcells₁_get i hi1).2.2.1, hhead i hic]
          simp [decide_eq_false hne, decide_eq_false hne1]
      · intro i hi
        have hi1 : i < cells₁.length := by rw [← hlen']; exact hi
        rw [(hget' i hi).2.2.2, (hcells₁_get i hi1).2.2.2]

private lemma clocked_sim_run_complete {Digit : Type} [Fintype Digit] [DecidableEq Digit]
    (M : OneSidedTM (Option Digit)) {K : Type*} [Field K] {r : ℕ}
    (idxWeight : Digit → Matrix (Fin r) (Fin r) K) (h_idx_inv : ∀ d, IsUnit (idxWeight d).det)
    (closeWeight : Matrix (Fin r) (Fin r) K) (h_close_inv : IsUnit closeWeight.det)
    (w_e : List Digit) (n p T : ℕ) (hp : T + 1 ≤ p)
    (cfg_acc : M.Cfg) (hMrun : M.runSteps T (M.initCfg (clockInputWord w_e n)) = some cfg_acc)
    (hacc : cfg_acc.state = M.accept) :
    let V := clockedVerifier M idxWeight h_idx_inv closeWeight h_close_inv
    let cells₀ := canonInitCells M w_e n p
    ∃ (cells_T : List (ClockCell Digit M.Γ)) (t_sim : ℕ),
      cells_T.length = cells₀.length ∧
      (∀ i (hi : i < cells_T.length) (hi' : i < (canonClockLabels w_e n p).length),
        (cells_T[i]'hi).label = (canonClockLabels w_e n p)[i]'hi') ∧
      V.runCfg t_sim ⟨[], .valRewind, .L :: cells₀.map .cell ++ [.R]⟩ =
        some ⟨[], if T = 0 then .valRewind else .simRewind M.accept, .L :: cells_T.map .cell ++ [.R]⟩ ∧
      (∀ t, 0 < t → t ≤ t_sim → ∃ ct,
        V.runCfg t ⟨[], .valRewind, .L :: cells₀.map .cell ++ [.R]⟩ = some ct ∧
        ct.state ≠ .valRewind ∧ ¬ (ct.state = .resetRewind ∧ ct.right.head? = some .L)) ∧
      ∀ acc, runCfgProd V t_sim ⟨[], .valRewind, .L :: cells₀.map .cell ++ [.R]⟩ acc = acc := by
  let V := clockedVerifier M idxWeight h_idx_inv closeWeight h_close_inv
  let cells₀ := canonInitCells M w_e n p
  have hcells₀_len : cells₀.length = w_e.length + n + 2 + p := canonInitCells_length M w_e n p
  have hinv_aux : ∀ k ≤ T, ∃ (cfg_k : M.Cfg) (cells_k : List (ClockCell Digit M.Γ)) (t_k : ℕ),
      M.runSteps k (M.initCfg (clockInputWord w_e n)) = some cfg_k ∧
      cells_k.length = cells₀.length ∧
      (∀ i (hi : i < cells_k.length) (hi' : i < (canonClockLabels w_e n p).length),
        (cells_k[i]'hi).label = (canonClockLabels w_e n p)[i]'hi') ∧
      (∀ i (hi : i < cells_k.length), (cells_k[i]'hi).work = cfg_k.tape i) ∧
      (∀ i (hi : i < cells_k.length), (cells_k[i]'hi).hasHead = decide (i = cfg_k.head)) ∧
      (∀ i (hi : i < cells_k.length), (cells_k[i]'hi).clock = decide (i < k)) ∧
      V.runCfg t_k ⟨[], .valRewind, .L :: cells₀.map .cell ++ [.R]⟩ =
        some ⟨[], if k = 0 then .valRewind else .simRewind cfg_k.state, .L :: cells_k.map .cell ++ [.R]⟩ ∧
      (∀ t, 0 < t → t ≤ t_k → ∃ ct,
        V.runCfg t ⟨[], .valRewind, .L :: cells₀.map .cell ++ [.R]⟩ = some ct ∧
        ct.state ≠ .valRewind ∧ ¬ (ct.state = .resetRewind ∧ ct.right.head? = some .L)) ∧
      ∀ acc, runCfgProd V t_k ⟨[], .valRewind, .L :: cells₀.map .cell ++ [.R]⟩ acc = acc := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨M.initCfg (clockInputWord w_e n), cells₀, 0, rfl, rfl, ?_, ?_, ?_, ?_, rfl,
        fun t ht0 ht => by omega, fun acc => rfl⟩
      · intro i hi hi'
        rw [canonInitCells_getElem M w_e n p i hi']
      · intro i hi
        have hi' : i < (canonClockLabels w_e n p).length := by
          rw [canonClockLabels_length, ← hcells₀_len]; exact hi
        rw [canonInitCells_getElem M w_e n p i hi']
        exact canonClockLabels_initWork M w_e n p i hi'
      · intro i hi
        have hi' : i < (canonClockLabels w_e n p).length := by
          rw [canonClockLabels_length, ← hcells₀_len]; exact hi
        rw [canonInitCells_getElem M w_e n p i hi']
        rfl
      · intro i hi
        have hi' : i < (canonClockLabels w_e n p).length := by
          rw [canonClockLabels_length, ← hcells₀_len]; exact hi
        rw [canonInitCells_getElem M w_e n p i hi']
        simp
    | succ k ih =>
      obtain ⟨cfg_k, cells_k, t_k, hMk, hlen_k, hlbl_k, hwork_k, hhead_k, hclk_k,
        hrun_k, hnr_k, hprod_k⟩ := ih (by omega)
      have hsucc : M.runSteps (k + 1) (M.initCfg (clockInputWord w_e n)) =
          (M.runSteps k (M.initCfg (clockInputWord w_e n))).bind M.stepCfg :=
        oneSidedTM_runSteps_succ_right M k (M.initCfg (clockInputWord w_e n))
      have hM_some : ∃ cfg', M.runSteps (k + 1) (M.initCfg (clockInputWord w_e n)) = some cfg' := by
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk
        rw [hd, oneSidedTM_runSteps_add] at hMrun
        cases hr : M.runSteps (k + 1) (M.initCfg (clockInputWord w_e n)) with
        | none => rw [hr] at hMrun; cases hMrun
        | some cfg' => exact ⟨cfg', rfl⟩
      obtain ⟨cfg', hM'⟩ := hM_some
      have hstep_k : M.stepCfg cfg_k = some cfg' := by
        rw [hsucc, hMk, Option.bind_some] at hM'
        exact hM'
      have hq_ne : cfg_k.state ≠ M.accept := by
        intro hq
        simp [OneSidedTM.stepCfg, hq, M.accept_halts] at hstep_k
      have hst : ((if k = 0 then ClockState.valRewind else ClockState.simRewind cfg_k.state) = .valRewind ∧
            cfg_k.state = M.start) ∨
          (if k = 0 then ClockState.valRewind else ClockState.simRewind cfg_k.state) =
            .simRewind cfg_k.state := by
        cases k with
        | zero =>
          simp only [OneSidedTM.runSteps, Option.some.injEq] at hMk
          subst cfg_k
          exact Or.inl ⟨rfl, rfl⟩
        | succ _ => exact Or.inr rfl
      have hhd_k_lt : cfg_k.head < cells_k.length := by
        have := oneSidedTM_head_le M (clockInputWord w_e n) k cfg_k hMk
        omega
      have hhd'_lt : cfg'.head < cells_k.length := by
        have := oneSidedTM_head_le M (clockInputWord w_e n) (k + 1) cfg' hM'
        omega
      obtain ⟨cells', t_step, hlen', ht_pos, hlbl', hwork', hhead', hclk',
        hrun_step, hnr_step, hprod_step⟩ :=
        clocked_sim_one_step_complete M idxWeight h_idx_inv closeWeight h_close_inv
          w_e n p k (if k = 0 then .valRewind else .simRewind cfg_k.state) cfg_k.state
          hst hq_ne cells_k cfg_k cfg' (by rw [hlen_k, hcells₀_len]) (by omega) hhd_k_lt
          rfl hstep_k hhd'_lt
          (fun i hi hi' => hlbl_k i hi hi')
          hwork_k hhead_k hclk_k
      refine ⟨cfg', cells', t_k + t_step, hM', by rw [hlen', hlen_k],
        (fun i hi hi' => hlbl' i hi hi'),
        hwork', hhead', hclk', ?_, ?_, ?_⟩
      · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
        rw [V.runCfg_add t_k t_step, hrun_k, Option.bind_some]
        exact hrun_step
      · intro t ht0 htle
        by_cases h1 : t ≤ t_k
        · exact hnr_k t ht0 h1
        · obtain ⟨ct, hct, hnv, hnr⟩ := hnr_step (t - t_k) (by omega) (by omega)
          refine ⟨ct, ?_, hnv, hnr⟩
          rw [show t = t_k + (t - t_k) by omega, V.runCfg_add t_k, hrun_k, Option.bind_some]
          exact hct
      · intro acc
        rw [runCfgProd_add V t_k t_step _ _ hrun_k, hprod_k, hprod_step]
  obtain ⟨cfg_T, cells_T, t_sim, hMT, hlen_T, hlbl_T, _, _, _, hrun_T, hnr_T, hprod_T⟩ := hinv_aux T le_rfl
  rw [hMrun, Option.some.injEq] at hMT
  subst cfg_T
  rw [hacc] at hrun_T
  exact ⟨cells_T, t_sim, hlen_T, hlbl_T, hrun_T, hnr_T, hprod_T⟩

private def isStrictVal {Q : Type} : ClockState Q → Bool
  | .valIndex _ | .valTally | .valPad | .valRewind => true
  | _ => false

private lemma clocked_step_strictVal {Digit : Type} [Fintype Digit] [DecidableEq Digit]
    (M : OneSidedTM (Option Digit)) {K : Type*} [Field K] {r : ℕ}
    (idxWeight : Digit → Matrix (Fin r) (Fin r) K) (h_idx_inv : ∀ d, IsUnit (idxWeight d).det)
    (closeWeight : Matrix (Fin r) (Fin r) K) (h_close_inv : IsUnit closeWeight.det)
    {c c' : FTMCfg (ClockAlph Digit M.Γ) (ClockState M.State)}
    (hs : (clockedVerifier M idxWeight h_idx_inv closeWeight h_close_inv).stepCfg c = some c')
    (hsv : isStrictVal c'.state = true) :
    (isStrictVal c.state = true ∨ c.state = .start) ∧ clockTrueCount c' = clockTrueCount c := by
  rcases c with ⟨u, q, _ | ⟨β, v⟩⟩
  · simp [FiniteTapeMachine.stepCfg] at hs
  · rw [clockedVerifier_stepCfg_cons] at hs
    cases q with
    | start =>
      cases β with
      | L =>
        simp only [clockedStep, Option.some.injEq] at hs
        subst c'; exact ⟨Or.inr rfl, by simp [clockTrueCount, FTMCfg.tape, List.countP_append]⟩
      | R | cell _ => simp [clockedStep] at hs
    | valIndex b =>
      cases β with
      | L | R => simp [clockedStep] at hs
      | cell x =>
        dsimp only [clockedStep] at hs
        by_cases hv : x.work = x.label.initWork M ∧ x.hasHead = b ∧ x.clock = false
        · rw [ite_eq_left hv] at hs
          cases hl : x.label <;> simp only [hl] at hs
          · simp only [Option.some.injEq] at hs; subst c'
            exact ⟨Or.inl rfl, by simp [clockTrueCount, FTMCfg.tape, List.countP_append]⟩
          · simp only [Option.some.injEq] at hs; subst c'
            exact ⟨Or.inl rfl, by simp [clockTrueCount, FTMCfg.tape, List.countP_append]⟩
          all_goals cases hs
        · rw [ite_eq_right hv] at hs; cases hs
    | valTally =>
      cases β with
      | L | R => simp [clockedStep] at hs
      | cell x =>
        dsimp only [clockedStep] at hs
        by_cases hv : x.work = x.label.initWork M ∧ x.hasHead = false ∧ x.clock = false
        · rw [ite_eq_left hv] at hs
          cases hl : x.label <;> simp only [hl] at hs
          · cases hs
          · cases hs
          · simp only [Option.some.injEq] at hs; subst c'
            exact ⟨Or.inl rfl, by simp [clockTrueCount, FTMCfg.tape, List.countP_append]⟩
          · simp only [Option.some.injEq] at hs; subst c'
            exact ⟨Or.inl rfl, by simp [clockTrueCount, FTMCfg.tape, List.countP_append]⟩
          · cases hs
        · rw [ite_eq_right hv] at hs; cases hs
    | valPad =>
      cases β with
      | L => simp [clockedStep] at hs
      | R =>
        by_cases hu : u = []
        · simp [hu, clockedStep] at hs
        · simp only [clockedStep, hu, ↓reduceDIte, Option.some.injEq] at hs; subst c'
          have htape := List.dropLast_append_getLast hu
          refine ⟨Or.inl rfl, ?_⟩
          dsimp only [clockTrueCount, FTMCfg.tape]
          conv_rhs => rw [← htape]
          simp [List.countP_append]
      | cell x =>
        dsimp only [clockedStep] at hs
        by_cases hv : x.work = x.label.initWork M ∧ x.hasHead = false ∧ x.clock = false ∧ x.label = .pad
        · rw [ite_eq_left hv] at hs
          simp only [Option.some.injEq] at hs; subst c'
          exact ⟨Or.inl rfl, by simp [clockTrueCount, FTMCfg.tape, List.countP_append]⟩
        · rw [ite_eq_right hv] at hs; cases hs
    | valRewind =>
      cases β with
      | L =>
        simp only [clockedStep, Option.some.injEq] at hs; subst c'
        by_cases hq : M.start = M.accept <;> simp [isStrictVal, hq] at hsv
      | R => simp [clockedStep] at hs
      | cell x =>
        by_cases hu : u = []
        · simp [hu, clockedStep] at hs
        · simp only [clockedStep, hu, ↓reduceDIte, Option.some.injEq] at hs; subst c'
          have htape := List.dropLast_append_getLast hu
          refine ⟨Or.inl rfl, ?_⟩
          dsimp only [clockTrueCount, FTMCfg.tape]
          conv_rhs => rw [← htape]
          simp [List.countP_append]
    | clockSeek _ =>
      cases β with
      | L | R => simp [clockedStep] at hs
      | cell x =>
        dsimp only [clockedStep] at hs
        by_cases hc : x.clock = false
        · rw [ite_eq_left hc] at hs; dsimp only at hs
          by_cases hu : u = []
          · simp [hu] at hs
          · simp only [hu, ↓reduceDIte, Option.some.injEq] at hs; subst c'; simp [isStrictVal] at hsv
        · rw [ite_eq_right hc] at hs; simp only [Option.some.injEq] at hs; subst c'
          simp [isStrictVal] at hsv
    | clockRewind _ =>
      cases β with
      | R => simp [clockedStep] at hs
      | L => simp only [clockedStep, Option.some.injEq] at hs; subst c'; simp [isStrictVal] at hsv
      | cell x =>
        by_cases hu : u = [] <;> simp [hu, clockedStep] at hs
        subst c'; simp [isStrictVal] at hsv
    | headSeek _ isZero =>
      cases β with
      | L | R => simp [clockedStep] at hs
      | cell x =>
        dsimp only [clockedStep] at hs
        by_cases hh : x.hasHead = false
        · rw [ite_eq_left hh] at hs; simp only [Option.some.injEq] at hs; subst c'; simp [isStrictVal] at hsv
        · rw [ite_eq_right hh] at hs
          cases hm : M.step _ _ x.work with
          | none => rw [hm] at hs; cases hs
          | some val =>
            rcases val with ⟨q', a', d'⟩
            rw [hm] at hs
            cases d' with
            | stay =>
              dsimp only at hs
              by_cases hu : u = []
              · simp [hu] at hs
              · simp only [hu, ↓reduceDIte, Option.some.injEq] at hs; subst c'; simp [isStrictVal] at hsv
            | right => simp only [Option.some.injEq] at hs; subst c'; simp [isStrictVal] at hsv
            | left =>
              dsimp only at hs
              by_cases hiz : isZero = true
              · simp [hiz] at hs
              · have hizf : isZero = false := Bool.eq_false_iff.mpr hiz
                rw [hizf] at hs
                by_cases hu : u = [] <;> simp [hu] at hs
                subst c'; simp [isStrictVal] at hsv
    | placeHeadRight _ | placeHeadLeft _ =>
      cases β with
      | L | R => simp [clockedStep] at hs
      | cell x =>
        by_cases hu : u = [] <;> simp [hu, clockedStep] at hs
        subst c'; simp [isStrictVal] at hsv
    | simRewind q₀ =>
      cases β with
      | R => simp [clockedStep] at hs
      | L =>
        simp only [clockedStep, Option.some.injEq] at hs; subst c'
        by_cases hq : q₀ = M.accept <;> simp [isStrictVal, hq] at hsv
      | cell x =>
        by_cases hu : u = [] <;> simp [hu, clockedStep] at hs
        subst c'; simp [isStrictVal] at hsv
    | resetScan _ =>
      cases β with
      | L => simp [clockedStep] at hs
      | cell _ => simp only [clockedStep, Option.some.injEq] at hs; subst c'; simp [isStrictVal] at hsv
      | R =>
        by_cases hu : u = [] <;> simp [hu, clockedStep] at hs
        subst c'; simp [isStrictVal] at hsv
    | resetRewind =>
      cases β with
      | L => simp only [clockedStep, Option.some.injEq] at hs; subst c'; simp [isStrictVal] at hsv
      | R => simp [clockedStep] at hs
      | cell _ =>
        by_cases hu : u = [] <;> simp [hu, clockedStep] at hs
        subst c'; simp [isStrictVal] at hsv

private lemma clocked_step_tape_length {Digit : Type} [Fintype Digit] [DecidableEq Digit]
    (M : OneSidedTM (Option Digit)) {K : Type*} [Field K] {r : ℕ}
    (idxWeight : Digit → Matrix (Fin r) (Fin r) K) (h_idx_inv : ∀ d, IsUnit (idxWeight d).det)
    (closeWeight : Matrix (Fin r) (Fin r) K) (h_close_inv : IsUnit closeWeight.det)
    {c c' : FTMCfg (ClockAlph Digit M.Γ) (ClockState M.State)}
    (hs : (clockedVerifier M idxWeight h_idx_inv closeWeight h_close_inv).stepCfg c = some c') :
    c'.tape.length = c.tape.length := by
  rcases c with ⟨u, q, _ | ⟨β, v⟩⟩
  · simp [FiniteTapeMachine.stepCfg] at hs
  · rw [clockedVerifier_stepCfg_cons] at hs
    cases hc : clockedStep M q β with
    | none => rw [hc] at hs; cases hs
    | some val =>
      rcases val with ⟨q', β', dir⟩
      rw [hc] at hs
      cases dir with
      | right => simp only [Option.some.injEq] at hs; subst c'; simp [FTMCfg.tape]
      | stay => simp only [Option.some.injEq] at hs; subst c'; simp [FTMCfg.tape]
      | left =>
        by_cases hu : u = []
        · simp [hu] at hs
        · simp only [hu, ↓reduceDIte, Option.some.injEq] at hs; subst c'
          have hup := List.length_pos_of_ne_nil hu
          simp only [FTMCfg.tape, List.length_append, List.length_cons, List.length_dropLast]
          omega

theorem clockedVerifier_cycle_complete {Digit : Type} [Fintype Digit] [DecidableEq Digit]
    (M : OneSidedTM (Option Digit)) {K : Type*} [Field K] {r : ℕ}
    (idxWeight : Digit → Matrix (Fin r) (Fin r) K) (h_idx_inv : ∀ d, IsUnit (idxWeight d).det)
    (closeWeight : Matrix (Fin r) (Fin r) K) (h_close_inv : IsUnit closeWeight.det)
    {w_e : List Digit} {n : ℕ} (hM : M.Accepts (clockInputWord w_e n)) :
    ∃ base : ℕ, ∀ k : ℕ,
      ∃ cs : List (FTMCfg (ClockAlph Digit M.Γ) (ClockState M.State)),
        (clockedVerifier M idxWeight h_idx_inv closeWeight h_close_inv).IsCoreCycle cs ∧
        (∀ h : cs ≠ [], (cs.head h).right.length = base + k) ∧
        (clockedVerifier M idxWeight h_idx_inv closeWeight h_close_inv).cycleProduct cs =
          clockedHornerProd idxWeight closeWeight w_e := by
  classical
  rcases hM with ⟨T, cfg_acc, hMrun, hacc⟩
  refine ⟨w_e.length + n + 4 + (T + 1), fun k => ?_⟩
  let p := T + 1 + k
  let V := clockedVerifier M idxWeight h_idx_inv closeWeight h_close_inv
  let cells₀ := canonInitCells M w_e n p
  have hcells₀_len : cells₀.length = w_e.length + n + 2 + p := canonInitCells_length M w_e n p
  let N := cells₀.length
  let c₀ : FTMCfg (ClockAlph Digit M.Γ) (ClockState M.State) :=
    ⟨[], .start, .L :: cells₀.map .cell ++ [.R]⟩
  let T_val := 2 * cells₀.length + 2
  obtain ⟨hval_run, hval_nr, _, hval_prod⟩ :=
    clocked_val_phase_run M idxWeight h_idx_inv closeWeight h_close_inv w_e n p [] []
  obtain ⟨cells_T, t_sim, hT_len, hlbl_T, hsim_run, hsim_nr, hsim_prod⟩ :=
    clocked_sim_run_complete M idxWeight h_idx_inv closeWeight h_close_inv w_e n p T (by omega)
      cfg_acc hMrun hacc
  let st_acc : ClockState M.State := if T = 0 then .valRewind else .simRewind M.accept
  have hstep_acc : V.stepCfg ⟨[], st_acc, .L :: cells_T.map .cell ++ [.R]⟩ =
      some ⟨[.L], .resetScan true, cells_T.map .cell ++ [.R]⟩ := by
    cases T with
    | zero =>
      simp only [OneSidedTM.runSteps, OneSidedTM.initCfg, Option.some.injEq] at hMrun
      have hst0 : M.start = M.accept := by rw [← hMrun] at hacc; exact hacc
      simp [V, st_acc, clockedVerifier, FiniteTapeMachine.stepCfg, clockedStep, hst0]
    | succ _ => simp [V, st_acc, clockedVerifier, FiniteTapeMachine.stepCfg, clockedStep]
  have hw_acc : V.cfgWeight ⟨[], st_acc, .L :: cells_T.map .cell ++ [.R]⟩ = 1 := by
    cases T <;> simp [V, st_acc, clockedVerifier, FiniteTapeMachine.cfgWeight, clockedWeight]
  obtain ⟨hrst_run, hrst_nr, hrst_prod⟩ :=
    clocked_reset_phase_run M idxWeight h_idx_inv closeWeight h_close_inv [] [] w_e n p cells_T
      (by rw [hT_len, hcells₀_len])
      (fun i hi => hlbl_T i hi (by rw [canonClockLabels_length, ← hcells₀_len, ← hT_len]; exact hi))
  simp only [List.nil_append] at hrst_nr
  let T_rst := 2 * cells_T.length + 1
  let L := T_val + t_sim + 1 + T_rst + 1
  have hL_pos : 0 < L := by dsimp only [L]; omega
  have hstep_strictVal := @clocked_step_strictVal Digit _ _ M K _ r idxWeight h_idx_inv closeWeight h_close_inv
  have hstep_tape := @clocked_step_tape_length Digit _ _ M K _ r idxWeight h_idx_inv closeWeight h_close_inv
  -- Run facts for every `t ≤ L - 1`
  have hc₀_ck : clockTrueCount c₀ = 0 := by
    have hfalse : ∀ x ∈ cells₀, x.clock = false := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
      have hi' : i < (canonClockLabels w_e n p).length := by
        rw [canonClockLabels_length, ← hcells₀_len]; exact hi
      rw [canonInitCells_getElem M w_e n p i hi']
    dsimp only [clockTrueCount, FTMCfg.tape, c₀]
    rw [List.countP_eq_zero]
    intro a ha
    simp only [List.nil_append, List.mem_append, List.mem_cons, List.mem_map] at ha
    rcases ha with (rfl | ⟨x, hx, rfl⟩) | hR
    · simp
    · simp [hfalse x hx]
    · simp at hR; subst hR; simp
  have hrun_tape : ∀ t ct, V.runCfg t c₀ = some ct → ct.tape.length = N + 2 := by
    intro t
    induction t with
    | zero =>
      intro ct h; simp [FiniteTapeMachine.runCfg] at h; subst ct; simp [c₀, FTMCfg.tape, N]
    | succ t ih =>
      intro ct h
      rw [V.runCfg_add t 1] at h
      cases hr : V.runCfg t c₀ with
      | none => rw [hr] at h; cases h
      | some cm => rw [hr, Option.bind_some, V.runCfg_one] at h; rw [hstep_tape h, ih cm hr]
  have hrun_not_close : ∀ t < L - 1, ∃ ct, V.runCfg t c₀ = some ct ∧
      ¬ (ct.state = .resetRewind ∧ ct.right.head? = some .L) := by
    intro t ht
    by_cases h1 : t < T_val
    · obtain ⟨ct, hct, hnr⟩ := hval_nr t h1
      refine ⟨ct, hct, fun h => ?_⟩
      rw [h.1] at hnr; cases hnr
    · by_cases h2 : t = T_val
      · subst h2
        refine ⟨_, hval_run, by simp⟩
      · by_cases h3 : t ≤ T_val + t_sim
        · obtain ⟨ct, hct, _, hnc⟩ := hsim_nr (t - T_val) (by omega) (by omega)
          refine ⟨ct, ?_, hnc⟩
          rw [show t = T_val + (t - T_val) by omega, V.runCfg_add T_val, hval_run, Option.bind_some]
          exact hct
        · by_cases h4 : t = T_val + t_sim + 1
          · subst h4
            refine ⟨⟨[.L], .resetScan true, cells_T.map .cell ++ [.R]⟩, ?_, by simp⟩
            rw [V.runCfg_add (T_val + t_sim) 1, V.runCfg_add T_val t_sim, hval_run,
              Option.bind_some, hsim_run, Option.bind_some, V.runCfg_one]
            exact hstep_acc
          · obtain ⟨ct, hct, hnc⟩ := hrst_nr (t - (T_val + t_sim + 1)) (by dsimp only [L] at ht; omega)
            refine ⟨ct, ?_, hnc⟩
            rw [show t = (T_val + t_sim + 1) + (t - (T_val + t_sim + 1)) by omega,
              V.runCfg_add (T_val + t_sim + 1), V.runCfg_add (T_val + t_sim) 1,
              V.runCfg_add T_val t_sim, hval_run, Option.bind_some, hsim_run,
              Option.bind_some, V.runCfg_one, hstep_acc, Option.bind_some]
            exact hct
  have hrun_last : V.runCfg (L - 1) c₀ = some ⟨[], .resetRewind, .L :: cells₀.map .cell ++ [.R]⟩ := by
    rw [show L - 1 = (T_val + t_sim + 1) + T_rst by dsimp only [L]; omega,
      V.runCfg_add (T_val + t_sim + 1), V.runCfg_add (T_val + t_sim) 1,
      V.runCfg_add T_val t_sim, hval_run, Option.bind_some, hsim_run,
      Option.bind_some, V.runCfg_one, hstep_acc, Option.bind_some]
    exact hrst_run
  have hstrict_ck : ∀ t ≤ L - 1, ∀ ct, V.runCfg t c₀ = some ct →
      isStrictVal ct.state = true → clockTrueCount ct = 0 := by
    intro t ht
    induction t with
    | zero =>
      intro ct h hsv
      simp [FiniteTapeMachine.runCfg] at h; subst ct
      simp [c₀, isStrictVal] at hsv
    | succ t ih =>
      intro ct h hsv
      rw [V.runCfg_add t 1] at h
      cases hr : V.runCfg t c₀ with
      | none => rw [hr] at h; cases h
      | some cm =>
        rw [hr, Option.bind_some, V.runCfg_one] at h
        obtain ⟨hor, hck⟩ := hstep_strictVal h hsv
        rw [hck]
        rcases hor with hsv_m | hstart_m
        · exact ih (by omega) cm hr hsv_m
        · cases t with
          | zero => simp [FiniteTapeMachine.runCfg] at hr; subst cm; exact hc₀_ck
          | succ t' =>
            exfalso
            rw [V.runCfg_add t' 1] at hr
            cases hr' : V.runCfg t' c₀ with
            | none => rw [hr'] at hr; cases hr
            | some cprev =>
              rw [hr', Option.bind_some, V.runCfg_one] at hr
              obtain ⟨cprev', hcprev', hnc⟩ := hrun_not_close t' (by omega)
              rw [hr', Option.some.injEq] at hcprev'; subst cprev'
              rcases cprev with ⟨up, qp, _ | ⟨βp, vp⟩⟩
              · simp [FiniteTapeMachine.stepCfg] at hr
              · rw [clockedVerifier_stepCfg_cons] at hr
                cases hs : clockedStep M qp βp with
                | none => rw [hs] at hr; cases hr
                | some val =>
                  rcases val with ⟨q₁, β₁, d₁⟩
                  rw [hs] at hr
                  have hq₁ : q₁ = .start := by
                    cases d₁ with
                    | right | stay =>
                      simp only [Option.some.injEq] at hr; rw [← hr] at hstart_m
                      dsimp only at hstart_m; exact hstart_m
                    | left =>
                      by_cases hup : up = []
                      · simp [hup] at hr
                      · simp only [hup, ↓reduceDIte, Option.some.injEq] at hr; rw [← hr] at hstart_m
                        dsimp only at hstart_m; exact hstart_m
                  subst hq₁
                  obtain ⟨rfl, rfl, _, _⟩ := clockedStep_to_start M hs
                  exact hnc ⟨rfl, rfl⟩
  have hrun_all : ∀ t ≤ L - 1, ∃ ct, V.runCfg t c₀ = some ct ∧
      ct.tape.length = N + 2 ∧
      (ct.state = .valRewind → clockTrueCount ct = 0) ∧
      (t < L - 1 → ¬ (ct.state = .resetRewind ∧ ct.right.head? = some .L)) := by
    intro t ht
    by_cases hlt : t < L - 1
    · obtain ⟨ct, hct, hnc⟩ := hrun_not_close t hlt
      refine ⟨ct, hct, hrun_tape t ct hct, ?_, fun _ => hnc⟩
      intro hv
      exact hstrict_ck t ht ct hct (by simp [isStrictVal, hv])
    · have heq : t = L - 1 := by omega
      subst heq
      refine ⟨_, hrun_last, hrun_tape (L - 1) _ hrun_last, fun h => absurd h (by simp),
        fun h => absurd h (Nat.lt_irrefl _)⟩
  let cs : List (FTMCfg (ClockAlph Digit M.Γ) (ClockState M.State)) :=
    List.ofFn fun i : Fin L => (V.runCfg i.1 c₀).get
      (Option.isSome_iff_exists.mpr (let ⟨ct, h, _⟩ := hrun_all i.1 (by omega); ⟨ct, h⟩))
  have hcs_len : cs.length = L := List.length_ofFn
  have hcs_get : ∀ i (hi : i < L), V.runCfg i c₀ = some (cs[i]'(by rw [hcs_len]; exact hi)) := by
    intro i hi
    have hspec : cs[i]'(by rw [hcs_len]; exact hi) =
        (V.runCfg i c₀).get
          (Option.isSome_iff_exists.mpr (let ⟨ct, h, _⟩ := hrun_all i (by omega); ⟨ct, h⟩)) := by
      dsimp only [cs]; exact List.getElem_ofFn _
    rw [hspec]
    exact (Option.some_get _).symm
  have hcs_step : ∀ j (hj : j + 1 < L),
      V.stepCfg (cs[j]'(by rw [hcs_len]; omega)) = some (cs[j + 1]'(by rw [hcs_len]; exact hj)) := by
    intro j hj
    have h1 := hcs_get j (by omega)
    have h2 := hcs_get (j + 1) hj
    rw [V.runCfg_add j 1, h1, Option.bind_some, V.runCfg_one] at h2
    exact h2
  have hcs_ne : cs ≠ [] := List.ne_nil_of_length_pos (by rw [hcs_len]; exact hL_pos)
  have hstep_close : V.stepCfg ⟨[], .resetRewind, .L :: cells₀.map .cell ++ [.R]⟩ = some c₀ := by
    simp [V, clockedVerifier, FiniteTapeMachine.stepCfg, clockedStep, c₀]
  have hw_close : V.cfgWeight ⟨[], .resetRewind, .L :: cells₀.map .cell ++ [.R]⟩ = closeWeight := by
    simp [V, clockedVerifier, FiniteTapeMachine.cfgWeight, clockedWeight]
  have hcs_cyc : V.IsCycle cs := by
    refine ⟨hcs_ne, List.forall_iff_forall_mem.mpr fun p hp => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
    rw [List.length_zip, List.length_append, List.length_tail, List.length_singleton, hcs_len] at hi
    rw [List.getElem_zip]
    have hiL : i < L := by omega
    by_cases hlt1 : i + 1 < L
    · rw [List.getElem_append_left (by rw [List.length_tail, hcs_len]; omega), List.getElem_tail]
      exact hcs_step i hlt1
    · have hi_last : i = L - 1 := by omega
      rw [List.getElem_append_right (by rw [List.length_tail, hcs_len]; omega)]
      have hidx : i - cs.tail.length = 0 := by rw [List.length_tail, hcs_len]; omega
      simp only [hidx, List.getElem_singleton, List.head_eq_getElem]
      have hci : cs[i]'(by rw [hcs_len]; exact hiL) =
          ⟨[], .resetRewind, .L :: cells₀.map .cell ++ [.R]⟩ := by
        have h1 := hcs_get (L - 1) (by omega)
        rw [hrun_last, Option.some.injEq] at h1
        have hidx_eq : cs[i]'(by rw [hcs_len]; exact hiL) = cs[L - 1]'(by rw [hcs_len]; omega) := by
          congr 1
        rw [hidx_eq, ← h1]
      have hc0_get : cs[0]'(by rw [hcs_len]; exact hL_pos) = c₀ := by
        have h1 := hcs_get 0 hL_pos
        simp [FiniteTapeMachine.runCfg] at h1
        exact h1.symm
      rw [hci, hc0_get]
      exact hstep_close
  have hL_eq : L = T_val + t_sim + 1 + T_rst + 1 := rfl
  have hrank_mono : ∀ a d (hle : a + d ≤ L - 1) (_hd : 0 < d),
      lex4Lt (clockRank N (cs[a]'(by rw [hcs_len]; exact lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ _) hle) (Nat.sub_lt hL_pos Nat.one_pos))))
        (clockRank N (cs[a + d]'(by rw [hcs_len]; exact lt_of_le_of_lt hle (Nat.sub_lt hL_pos Nat.one_pos)))) := by
    intro a d hle hd
    induction d with
    | zero => omega
    | succ d ih =>
      have ha_step : V.stepCfg (cs[a + d]'(by rw [hcs_len]; omega)) =
          some (cs[a + (d + 1)]'(by rw [hcs_len]; omega)) := by
        simpa [Nat.add_assoc] using hcs_step (a + d) (by omega)
      obtain ⟨ct, hct, hlen_t, hval_t, hnc_t⟩ := hrun_all (a + d) (by omega)
      rw [hcs_get (a + d) (by omega), Option.some.injEq] at hct
      rw [← hct] at hlen_t hval_t hnc_t
      have hlt_last := clockRank_lt_of_stepCfg M idxWeight h_idx_inv closeWeight h_close_inv N
        ha_step hlen_t hval_t (hnc_t (by omega))
      cases d with
      | zero => simpa using hlt_last
      | succ d => exact lex4Lt_trans (ih (by omega) (by omega)) hlt_last
  have hcs_nodup : cs.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro ⟨i, hi⟩ ⟨j, hj⟩ hij
    dsimp only at hij
    by_contra hne
    have hne' : i ≠ j := fun h => hne (Fin.ext h)
    rcases lt_or_gt_of_ne hne' with hlt | hgt
    · have := hrank_mono i (j - i) (by rw [hcs_len] at hj; omega) (by omega)
      simp only [show i + (j - i) = j by omega] at this
      rw [hij] at this
      exact lex4Lt_ne this rfl
    · have := hrank_mono j (i - j) (by rw [hcs_len] at hi; omega) (by omega)
      simp only [show j + (i - j) = i by omega] at this
      rw [hij] at this
      exact lex4Lt_ne this rfl
  have hc0_mem : c₀ ∈ cs := by
    have h1 := hcs_get 0 hL_pos
    simp [FiniteTapeMachine.runCfg] at h1
    rw [h1]
    exact List.getElem_mem (by rw [hcs_len]; exact hL_pos)
  -- Right endpoint config at `T_val + t_sim + 1 + cells_T.length` has `right = [.R]`
  have hscan_rst_end : ∃ u_r st_r,
      V.runCfg cells_T.length ⟨[.L], .resetScan true, cells_T.map .cell ++ [.R]⟩ =
        some ⟨u_r, st_r, [.R]⟩ := by
    have haux : ∀ m ≤ cells_T.length, ∃ u_m,
        V.runCfg m ⟨[.L], .resetScan true, cells_T.map .cell ++ [.R]⟩ =
          some ⟨u_m, .resetScan (decide (m = 0)), (cells_T.drop m).map .cell ++ [.R]⟩ := by
      intro m hm
      induction m with
      | zero => exact ⟨[.L], rfl⟩
      | succ m ih =>
        obtain ⟨u_m, ih_r⟩ := ih (by omega)
        have hmlt : m < cells_T.length := by omega
        have hst : V.stepCfg ⟨u_m, .resetScan (decide (m = 0)), (cells_T.drop m).map .cell ++ [.R]⟩ =
            some ⟨u_m ++ [.cell ⟨(cells_T[m]'hmlt).label, (cells_T[m]'hmlt).label.initWork M,
              decide (m = 0), false⟩], .resetScan false,
              (cells_T.drop (m + 1)).map .cell ++ [.R]⟩ := by
          rw [List.drop_eq_getElem_cons hmlt, List.map_cons, List.cons_append]
          dsimp only [V]; rw [clockedVerifier_stepCfg_cons]
          simp only [clockedStep]
        refine ⟨u_m ++ [.cell ⟨(cells_T[m]'hmlt).label, (cells_T[m]'hmlt).label.initWork M,
            decide (m = 0), false⟩], ?_⟩
        rw [V.runCfg_add m 1, ih_r, Option.bind_some, V.runCfg_one]
        simpa [Nat.add_eq_zero_iff] using hst
    obtain ⟨u_r, hu_r⟩ := haux cells_T.length le_rfl
    refine ⟨u_r, .resetScan (decide (cells_T.length = 0)), ?_⟩
    simpa using hu_r
  obtain ⟨u_r, st_r, hscan_r⟩ := hscan_rst_end
  have hc_R_mem : (⟨u_r, st_r, [.R]⟩ : FTMCfg (ClockAlph Digit M.Γ) (ClockState M.State)) ∈ cs := by
    let idx_R := T_val + t_sim + 1 + cells_T.length
    have hidx_R : idx_R < L := by dsimp only [idx_R, L, T_rst]; omega
    have hrun_R : V.runCfg idx_R c₀ = some ⟨u_r, st_r, [.R]⟩ := by
      dsimp only [idx_R]
      rw [V.runCfg_add (T_val + t_sim + 1), V.runCfg_add (T_val + t_sim) 1,
        V.runCfg_add T_val t_sim, hval_run, Option.bind_some, hsim_run,
        Option.bind_some, V.runCfg_one, hstep_acc, Option.bind_some]
      exact hscan_r
    have hcs_R := hcs_get idx_R hidx_R
    rw [hrun_R, Option.some.injEq] at hcs_R
    rw [hcs_R]
    exact List.getElem_mem (by rw [hcs_len]; exact hidx_R)
  have hcs_core : V.IsCoreCycle cs :=
    ⟨⟨hcs_cyc, hcs_nodup⟩, ⟨c₀, hc0_mem, rfl⟩, ⟨⟨u_r, st_r, [.R]⟩, hc_R_mem, rfl⟩⟩
  have hhead_len : ∀ h : cs ≠ [], (cs.head h).right.length =
      (w_e.length + n + 4 + (T + 1)) + k := by
    intro h
    have hcs0 : cs.head h = c₀ := by
      rw [List.head_eq_getElem]
      have h1 := hcs_get 0 hL_pos
      simp [FiniteTapeMachine.runCfg] at h1
      exact h1.symm
    rw [hcs0]
    simp [c₀, hcells₀_len, p]
    omega
  have hprod_eq : V.cycleProduct cs = clockedHornerProd idxWeight closeWeight w_e := by
    have htake_prod : ∀ m ≤ L,
        (cs.take m).foldl (fun acc c => V.cfgWeight c * acc) 1 = runCfgProd V m c₀ 1 := by
      intro m hm
      induction m with
      | zero => simp [runCfgProd]
      | succ m ih =>
        have htake : cs.take (m + 1) = cs.take m ++ [cs[m]'(by rw [hcs_len]; omega)] :=
          list_take_add_one_eq_append (by rw [hcs_len]; omega)
        rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega)]
        have hrun_m := hcs_get m (by omega)
        rw [runCfgProd_add V m 1 c₀ _ hrun_m, runCfgProd_one]
    have hprod_L : V.cycleProduct cs = runCfgProd V L c₀ 1 := by
      have h := htake_prod L le_rfl
      rw [List.take_of_length_le (by rw [hcs_len])] at h
      exact h
    rw [hprod_L]
    dsimp only [L]
    simp only [List.nil_append] at hrst_prod
    rw [runCfgProd_add V (T_val + t_sim + 1 + T_rst) 1 c₀ _ hrun_last, runCfgProd_one, hw_close,
      runCfgProd_add V (T_val + t_sim + 1) T_rst c₀ _ (by
        rw [V.runCfg_add (T_val + t_sim) 1, V.runCfg_add T_val t_sim, hval_run,
          Option.bind_some, hsim_run, Option.bind_some, V.runCfg_one]
        exact hstep_acc),
      hrst_prod,
      runCfgProd_add V (T_val + t_sim) 1 c₀ _ (by
        rw [V.runCfg_add T_val t_sim, hval_run, Option.bind_some]; exact hsim_run),
      runCfgProd_one, hw_acc, one_mul,
      runCfgProd_add V T_val t_sim c₀ _ hval_run, hsim_prod, hval_prod]
    rfl
  exact ⟨cs, hcs_core, hhead_len, hprod_eq⟩

theorem clockedVerifier_isFree_iff {Digit : Type} [Fintype Digit] [DecidableEq Digit]
    (M : OneSidedTM (Option Digit)) {K : Type*} [Field K] {r : ℕ} (hr : 0 < r)
    (idxWeight : Digit → Matrix (Fin r) (Fin r) K) (h_idx_inv : ∀ d, IsUnit (idxWeight d).det)
    (closeWeight : Matrix (Fin r) (Fin r) K) (h_close_inv : IsUnit closeWeight.det) :
    IsFreeAlgSubalgebra.{_, _, 0}
        (clockedVerifier M idxWeight h_idx_inv closeWeight h_close_inv).toWRS.subalgebra ↔
      ∀ (w_e : List Digit) (n : ℕ),
        M.Accepts (clockInputWord w_e n) →
          (1 - clockedHornerProd idxWeight closeWeight w_e).det ≠ 0 := by
  let V := clockedVerifier M idxWeight h_idx_inv closeWeight h_close_inv
  rw [weighted_rewrite_criterion hr V.toWRS
    (clockedVerifier_outdegLeOne M idxWeight h_idx_inv closeWeight h_close_inv)
    (clockedVerifier_oneCellAcyclic M idxWeight h_idx_inv closeWeight h_close_inv)]
  constructor
  · intro hfree w_e n hM hdet0
    obtain ⟨base, hcyc⟩ := clockedVerifier_cycle_complete M idxWeight h_idx_inv closeWeight h_close_inv hM
    obtain ⟨cs, hcore, _, hprod⟩ := hcyc 0
    have hedges : V.toWRS.IsSimpleCycle (V.expandCycle cs) :=
      V.expandCycle_isSimpleCycle hcore.1
    have hres := hfree (V.expandCycle cs) hedges
    rw [V.expandCycle_cycleProduct hcore.1.1, hprod] at hres
    exact hres hdet0
  · intro hcond edges hedges
    have hcs : V.IsSimpleCycle (V.contractCycle edges) := FTM_toWRS_contract_isSimpleCycle V hedges
    obtain ⟨w_e, n, hM, hdet_iff⟩ :=
      clockedVerifier_cycle_sound M idxWeight h_idx_inv closeWeight h_close_inv hcs
    rw [FTM_toWRS_contract_cycleProduct V edges]
    intro h0
    exact hcond w_e n hM (hdet_iff.mp h0)

theorem clockedVerifier_not_fp_of_witness {Digit : Type} [Fintype Digit] [DecidableEq Digit]
    (M : OneSidedTM (Option Digit)) {K : Type*} [Field K] {r : ℕ} (hr : 0 < r)
    (idxWeight : Digit → Matrix (Fin r) (Fin r) K) (h_idx_inv : ∀ d, IsUnit (idxWeight d).det)
    (closeWeight : Matrix (Fin r) (Fin r) K) (h_close_inv : IsUnit closeWeight.det)
    {w_e : List Digit} {n : ℕ} (hM : M.Accepts (clockInputWord w_e n))
    (hdet0 : (1 - clockedHornerProd idxWeight closeWeight w_e).det = 0) :
    ¬ IsFinitelyPresentedAlg K
      (clockedVerifier M idxWeight h_idx_inv closeWeight h_close_inv).toWRS.subalgebra := by
  let V := clockedVerifier M idxWeight h_idx_inv closeWeight h_close_inv
  rw [weighted_fp_iff_finite_nonzero_cycles hr V.toWRS
    (clockedVerifier_outdegLeOne M idxWeight h_idx_inv closeWeight h_close_inv)]
  obtain ⟨base, hcyc⟩ := clockedVerifier_cycle_complete M idxWeight h_idx_inv closeWeight h_close_inv hM
  choose cs_fn hcore_fn hlen_fn hprod_fn using hcyc
  let edges_fn : ℕ → List (List (ClockAlph Digit M.Γ) × FTMRuleIdx V × List (ClockAlph Digit M.Γ)) :=
    fun k => V.expandCycle (cs_fn k)
  intro hfin
  have hinf : Set.Infinite { c : List (List (ClockAlph Digit M.Γ) × FTMRuleIdx V × List (ClockAlph Digit M.Γ)) |
      V.toWRS.IsCoreCycle c ∧ (1 - V.toWRS.cycleProduct (c.map fun e => e.2.1)).det = 0 } := by
    refine Set.infinite_of_injective_forall_mem (f := edges_fn) ?_ ?_
    · intro k₁ k₂ heq
      have hcon : cs_fn k₁ = cs_fn k₂ := by
        have h1 := V.contractCycle_expandCycle (hcore_fn k₁).1.1
        have h2 := V.contractCycle_expandCycle (hcore_fn k₂).1.1
        dsimp only [edges_fn] at heq
        rw [← h1, ← h2, heq]
      have hl1 := hlen_fn k₁ (hcore_fn k₁).1.1.1
      have hl2 := hlen_fn k₂ (hcore_fn k₂).1.1.1
      have hhead_eq : (cs_fn k₁).head (hcore_fn k₁).1.1.1 =
          (cs_fn k₂).head (hcore_fn k₂).1.1.1 := by congr 1
      rw [hhead_eq, hl2] at hl1
      omega
    · intro k
      refine ⟨V.expandCycle_isCoreCycle (hcore_fn k), ?_⟩
      rw [V.expandCycle_cycleProduct (hcore_fn k).1.1, hprod_fn k]
      exact hdet0
  exact hinf hfin

end ClockedCycleProof

end ClockedVerifier

end DecidingAbstractFreenessFull

