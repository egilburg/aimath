module

public import Mathlib.Tactic
public import SharpCubicCodeCompletion.UnarySolver
public import SharpCubicCodeCompletion.TransportOrder
public import ComplexityFMCInclusion.TM2Algorithms

/-!
# Polynomial-Time Variable-Alphabet Cap-2 Decision and Reconstruction (`thm:complexity` Part 1)

This module formalizes Part 1 of Theorem `thm:complexity` (`SharpCubicCodeCompletion`):
1. `VarAlphaCap2FMCInclusion`: the decision language of variable-alphabet instances
   `encodeVarCodeInst A_size D` admitting a cap-2 finite maximal code completion over `Fin A_size`.
2. Purely compositional `ComplexityFMCInclusion.IsPolyTimeFn` implementations of:
   - `guardedWhile`, `listFirstSomeWithEnv`, `listFoldMaxNat`, `listFoldMinNat`,
   - `unarySub`, `unaryDivMod`, and bounded small-`ℕ` arithmetic,
   - `tm2WordRuns0`, `tm2FinHeightBound0`, `tm2AllIntervalFactsTable`,
   - `tm2ExtendResidues`, `tm2ExtendComplement`, `tm2SolveUnaryRowTrue`,
   - `tm2SolveUnaryCap2Fixed`, `tm2SolveUnaryCap2AtOrder`,
   - `tm2Cap2Reconstruct` and `tm2Cap2Decide`.
3. `cap2_reconstruct_polyTime`, `cap2_decide_polyTime`, `cap2_inP`, and `cap2_reconstruct_sound`.
-/

set_option autoImplicit false

@[expose] public section

namespace SharpCubicCodeCompletion

open ComplexityFMCInclusion

/-! ## Section 1: `VarAlphaCap2FMCInclusion` and Input Encoding Lemmas -/

section LanguageDefs

/-- Variable-alphabet cap-2 finite maximal code inclusion language. -/
def VarAlphaCap2FMCInclusion : Set (List Bool) :=
  {x | ∃ (A_size : ℕ) (D : List (List ℕ)),
    (∀ w ∈ D, ∀ c ∈ w, c < A_size) ∧
    x = encodeVarCodeInst A_size D ∧
    if h0 : A_size = 0 then D = []
    else HasCapCompletion (⟨0, Nat.pos_of_ne_zero h0⟩ : Fin A_size) 2
      (natWordListToFinSet A_size D)}

lemma encodeVarCodeInst_injective {A₁ A₂ : ℕ} {D₁ D₂ : List (List ℕ)}
    (h : encodeVarCodeInst A₁ D₁ = encodeVarCodeInst A₂ D₂) :
    A₁ = A₂ ∧ D₁ = D₂ := by
  unfold encodeVarCodeInst at h
  obtain ⟨hA, hD⟩ := encodePair_injective h
  have hA_eq : A₁ = A₂ := by
    have hl := congrArg List.length hA
    simpa using hl
  have hD_list := encodeList_injective hD
  have hD_eq : D₁ = D₂ := List.map_injective_iff.mpr encodeNatWord_inj hD_list
  exact ⟨hA_eq, hD_eq⟩

lemma varAlphaCap2_mem_iff_of_valid {A_size : ℕ} {D : List (List ℕ)}
    (hD : ∀ w ∈ D, ∀ c ∈ w, c < A_size) :
    encodeVarCodeInst A_size D ∈ VarAlphaCap2FMCInclusion ↔
      if h0 : A_size = 0 then D = []
      else HasCapCompletion (⟨0, Nat.pos_of_ne_zero h0⟩ : Fin A_size) 2
        (natWordListToFinSet A_size D) := by
  constructor
  · rintro ⟨A', D', _, heq, hmem⟩
    obtain ⟨rfl, rfl⟩ := encodeVarCodeInst_injective heq
    exact hmem
  · intro hmem
    exact ⟨A_size, D, hD, rfl, hmem⟩

lemma varAlphaCap2_mem_implies_valid {x : List Bool} (hx : x ∈ VarAlphaCap2FMCInclusion) :
    isValidVarCodeInst x = true := by
  rcases hx with ⟨A_size, D, hD, rfl, _⟩
  exact (isValidVarCodeInst_iff _).mpr ⟨A_size, D, hD, rfl⟩

lemma encodeNatWord_length_ge (w : List ℕ) : w.length ≤ (encodeNatWord w).length := by
  unfold encodeNatWord
  rw [encodeList_length]
  induction w with
  | nil => simp
  | cons c cs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

lemma encodeVarCodeInst_bounds {A_size : ℕ} {D : List (List ℕ)} :
    A_size ≤ (encodeVarCodeInst A_size D).length ∧
    D.length ≤ (encodeVarCodeInst A_size D).length ∧
    (∀ w ∈ D, w.length ≤ (encodeVarCodeInst A_size D).length) ∧
    finHeightBound 0 D ≤ (encodeVarCodeInst A_size D).length + 1 := by
  have hD_len : D.length ≤ ((D.map encodeNatWord).map (fun b => 2 * b.length + 2)).sum := by
    induction D with
    | nil => simp
    | cons w ws ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      omega
  have hx : (encodeVarCodeInst A_size D).length =
      2 * A_size + 1 + ((D.map encodeNatWord).map (fun b => 2 * b.length + 2)).sum := by
    simp [encodeVarCodeInst, encodePair_length, encodeList_length]
  have hw_len : ∀ w ∈ D, w.length ≤ (encodeVarCodeInst A_size D).length := by
    intro w hw
    have hsum : 2 * (encodeNatWord w).length + 2 ≤
        ((D.map encodeNatWord).map (fun b => 2 * b.length + 2)).sum := by
      have hmem : 2 * (encodeNatWord w).length + 2 ∈
          (D.map encodeNatWord).map (fun b => 2 * b.length + 2) :=
        List.mem_map.mpr ⟨encodeNatWord w, List.mem_map.mpr ⟨w, hw, rfl⟩, rfl⟩
      exact List.le_sum_of_mem hmem
    have h1 := encodeNatWord_length_ge w
    omega
  have hH : finHeightBound 0 D ≤ (encodeVarCodeInst A_size D).length + 1 := by
    have hfold : ∀ (L : List (List ℕ)) (init : ℕ),
        init ≤ (encodeVarCodeInst A_size D).length + 1 →
        (∀ w ∈ L, w.length ≤ (encodeVarCodeInst A_size D).length) →
        L.foldl (fun acc w => max acc (maxARun 0 w)) init ≤
          (encodeVarCodeInst A_size D).length + 1 := by
      intro L
      induction L with
      | nil => intro init hinit _; exact hinit
      | cons w ws ih =>
        intro init hinit hL
        simp only [List.foldl_cons]
        apply ih
        · have hm := maxARun_le_length 0 w
          have hw := hL w (by simp)
          exact max_le hinit (by omega)
        · intro u hu; exact hL u (by simp [hu])
    exact hfold D 1 (by omega) hw_len
  refine ⟨by omega, by omega, hw_len, hH⟩

end LanguageDefs

/-! ## Section 2: General `TM2` Combinators (`guardedWhile`, `firstSome`, Fold, Unary Arith) -/

section GeneralCombinators

/-- Fuel-bounded while loop in pure Lean. -/
def whileFuel {α : Type*} (cond : α → Bool) (step : α → α) : ℕ → α → α
  | 0, a => a
  | m + 1, a => if cond a then whileFuel cond step m (step a) else a

def gwCond (maxLenPoly : Polynomial ℕ) (cond : List Bool → Bool) (s : List Bool) : Bool :=
  !(pairFst s).isEmpty && cond (pairFst (pairSnd s)) &&
    decide ((pairFst (pairSnd s)).length ≤ maxLenPoly.eval (pairSnd (pairSnd s)).length)

def gwStep (step : List Bool → List Bool) (s : List Bool) : List Bool :=
  encodePair (pairFst s).tail (encodePair (step (pairFst (pairSnd s))) (pairSnd (pairSnd s)))

/-- Length-guarded bounded loop combinator: iterates `step` while `cond` holds, up to
    `(fuelFn x).length` steps, halting immediately if the state length exceeds `maxLenPoly.eval x.length`. -/
noncomputable def guardedWhile (init fuelFn step : List Bool → List Bool)
    (cond : List Bool → Bool) (maxLenPoly : Polynomial ℕ) (x : List Bool) : List Bool :=
  pairFst (pairSnd (boundedLoopFn (gwCond maxLenPoly cond) (gwStep step) Polynomial.X
    (encodePair (fuelFn x) (encodePair (init x) x))))

private theorem gw_loop_term (maxLenPoly : Polynomial ℕ) (cond : List Bool → Bool)
    (step : List Bool → List Bool) :
    ∀ (k : ℕ) (s : List Bool), (pairFst s).length ≤ k →
      gwCond maxLenPoly cond (boundedLoopAux (gwCond maxLenPoly cond) (gwStep step) k s) = false
  | k, s, hk => by
    by_cases hc : gwCond maxLenPoly cond s = true
    · have hne : (pairFst s).length ≠ 0 := by
        intro h0
        have hnil : pairFst s = [] := List.length_eq_zero_iff.mp h0
        simp [gwCond, hnil] at hc
      rcases Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0) with ⟨k', rfl⟩
      rw [boundedLoopAux, hc]; simp only [↓reduceIte]
      apply gw_loop_term maxLenPoly cond step k' (gwStep step s)
      simp only [gwStep, pairFst_encodePair, List.length_tail]
      omega
    · have hcf := Bool.eq_false_iff.mpr hc
      rw [boundedLoopAux_of_false hcf]
      exact hcf

private theorem gw_loop_len (maxLenPoly : Polynomial ℕ) (cond : List Bool → Bool)
    {step : List Bool → List Bool} (Mstep : PolyTimeTM step) :
    ∀ (k : ℕ) (s : List Bool),
      (boundedLoopAux (gwCond maxLenPoly cond) (gwStep step) k s).length ≤
        max s.length (2 * (pairFst s).length + 1 +
          (2 * max (pairFst (pairSnd s)).length
              ((Mstep.lenPoly.comp maxLenPoly).eval (pairSnd (pairSnd s)).length) + 1 +
            (pairSnd (pairSnd s)).length))
  | 0, s => by simp [boundedLoopAux]
  | k + 1, s => by
    by_cases hc : gwCond maxLenPoly cond s = true
    · simp only [boundedLoopAux, hc, ↓reduceIte]
      have hc' := hc
      simp only [gwCond, Bool.and_eq_true, decide_eq_true_eq] at hc'
      let s₁ := gwStep step s
      have ih := gw_loop_len maxLenPoly cond Mstep k s₁
      have hrem : (pairFst s₁).length ≤ (pairFst s).length := by
        dsimp [s₁, gwStep]; simp only [pairFst_encodePair, List.length_tail]; omega
      have horig : (pairSnd (pairSnd s₁)).length = (pairSnd (pairSnd s)).length := by
        dsimp [s₁, gwStep]; simp only [pairSnd_encodePair]
      have hstep_st : (pairFst (pairSnd s₁)).length ≤
          (Mstep.lenPoly.comp maxLenPoly).eval (pairSnd (pairSnd s)).length := by
        dsimp [s₁, gwStep]; simp only [pairSnd_encodePair, pairFst_encodePair]
        rw [Polynomial.eval_comp]
        exact le_trans (Mstep.output_length_bound _) (poly_eval_mono Mstep.lenPoly hc'.2)
      have hs₁_len : s₁.length ≤ 2 * (pairFst s).length + 1 +
          (2 * max (pairFst (pairSnd s)).length
              ((Mstep.lenPoly.comp maxLenPoly).eval (pairSnd (pairSnd s)).length) + 1 +
            (pairSnd (pairSnd s)).length) := by
        dsimp [s₁, gwStep]; rw [encodePair_length, encodePair_length]
        have hst' := hstep_st
        dsimp [s₁, gwStep] at hst'
        simp only [pairSnd_encodePair, pairFst_encodePair] at hst'
        simp only [List.length_tail]
        omega
      rw [horig] at ih
      change (boundedLoopAux (gwCond maxLenPoly cond) (gwStep step) k s₁).length ≤ _
      omega
    · have hcf := Bool.eq_false_iff.mpr hc
      rw [boundedLoopAux_of_false hcf]
      exact le_max_left _ _

theorem IsPolyTimeFn.guardedWhile {init fuelFn step : List Bool → List Bool}
    {cond : List Bool → Bool} (maxLenPoly : Polynomial ℕ)
    (hinit : IsPolyTimeFn init) (hfuel : IsPolyTimeFn fuelFn)
    (hstep : IsPolyTimeFn step) (hcond : IsPolyTimeFn (fun s => [cond s])) :
    IsPolyTimeFn (guardedWhile init fuelFn step cond maxLenPoly) := by
  rcases hstep with ⟨Mstep⟩
  have hCondFn : IsPolyTimeFn (fun s => [gwCond maxLenPoly cond s]) := by
    have hLen := IsPolyTimeFn.lenLe (IsPolyTimeFn.snd.comp IsPolyTimeFn.fst)
      ((IsPolyTimeFn.snd.comp IsPolyTimeFn.snd).comp (isPolyTimeFn_unaryPoly maxLenPoly))
    have hLen' : IsPolyTimeFn (fun s => [decide ((pairFst (pairSnd s)).length ≤
        maxLenPoly.eval (pairSnd (pairSnd s)).length)]) := by
      convert hLen using 3
      simp [List.length_replicate]
    have hC := (IsPolyTimeFn.snd.comp IsPolyTimeFn.fst).comp hcond
    have hAll := IsPolyTimeFn.boolAnd
      (IsPolyTimeFn.boolAnd (IsPolyTimeFn.boolNot IsPolyTimeFn.fst.isEmpty) hC) hLen'
    convert hAll using 2
    simp [gwCond]
  have hStepFn : IsPolyTimeFn (gwStep step) :=
    (IsPolyTimeFn.fst.tail).pair
      (((IsPolyTimeFn.snd.comp IsPolyTimeFn.fst).comp ⟨Mstep⟩).pair
        (IsPolyTimeFn.snd.comp IsPolyTimeFn.snd))
  let loopSizePoly : Polynomial ℕ :=
    2 * Polynomial.X + 1 + (2 * (Polynomial.X + Mstep.lenPoly.comp maxLenPoly) + 1 + Polynomial.X)
  have hLoop : IsPolyTimeFn (boundedLoopFn (gwCond maxLenPoly cond) (gwStep step) Polynomial.X) := by
    refine IsPolyTimeFn.boundedLoop hCondFn hStepFn Polynomial.X loopSizePoly ?_ ?_
    · intro s
      simpa [Polynomial.eval_X] using gw_loop_term maxLenPoly cond step s.length s (pairFst_length_le s)
    · intro s k _
      have hb := gw_loop_len maxLenPoly cond Mstep k s
      have h1 : (pairFst s).length ≤ s.length := pairFst_length_le s
      have h2 : (pairFst (pairSnd s)).length ≤ s.length :=
        le_trans (pairFst_length_le _) (pairSnd_length_le s)
      have h3 : (pairSnd (pairSnd s)).length ≤ s.length :=
        le_trans (pairSnd_length_le _) (pairSnd_length_le s)
      have h4 : (Mstep.lenPoly.comp maxLenPoly).eval (pairSnd (pairSnd s)).length ≤
          (Mstep.lenPoly.comp maxLenPoly).eval s.length :=
        poly_eval_mono (Mstep.lenPoly.comp maxLenPoly) h3
      dsimp only [loopSizePoly]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X,
        Polynomial.eval_one]
      omega
  have hInitPair : IsPolyTimeFn (fun x => encodePair (fuelFn x) (encodePair (init x) x)) :=
    hfuel.pair (hinit.pair IsPolyTimeFn.id)
  have hOut : IsPolyTimeFn (fun s => pairFst (pairSnd s)) :=
    IsPolyTimeFn.snd.comp IsPolyTimeFn.fst
  exact (hInitPair.comp hLoop).comp hOut

theorem gw_loop_eq_whileFuel {α : Type*} (maxLenPoly : Polynomial ℕ)
    (cond : List Bool → Bool) (step : List Bool → List Bool)
    (enc : α → List Bool) (cond₀ : α → Bool) (step₀ : α → α) (Inv : α → Prop)
    (orig : List Bool)
    (hcond : ∀ a, Inv a → cond (enc a) = cond₀ a)
    (hstep : ∀ a, Inv a → cond₀ a = true → step (enc a) = enc (step₀ a))
    (hinv_step : ∀ a, Inv a → cond₀ a = true → Inv (step₀ a))
    (hbound : ∀ a, Inv a → cond₀ a = true → (enc a).length ≤ maxLenPoly.eval orig.length) :
    ∀ (m k : ℕ) (a : α), Inv a → m ≤ k →
      pairFst (pairSnd (boundedLoopAux (gwCond maxLenPoly cond) (gwStep step) k
        (encodePair (List.replicate m true) (encodePair (enc a) orig)))) =
      enc (whileFuel cond₀ step₀ m a)
  | 0, k, a, _, _ => by
    have hc : gwCond maxLenPoly cond
        (encodePair (List.replicate 0 true) (encodePair (enc a) orig)) = false := by
      simp [gwCond]
    rw [boundedLoopAux_of_false hc]
    simp [whileFuel]
  | m + 1, k, a, ha, hk => by
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0) with ⟨k', rfl⟩
    by_cases hca : cond₀ a = true
    · have hc : gwCond maxLenPoly cond
          (encodePair (List.replicate (m + 1) true) (encodePair (enc a) orig)) = true := by
        simp [gwCond, List.replicate_succ, hcond a ha, hca, hbound a ha hca]
      rw [boundedLoopAux, hc]
      simp only [↓reduceIte, gwStep, pairFst_encodePair, pairSnd_encodePair,
        List.replicate_succ, List.tail_cons, hstep a ha hca]
      rw [gw_loop_eq_whileFuel maxLenPoly cond step enc cond₀ step₀ Inv orig hcond hstep hinv_step
        hbound m k' (step₀ a) (hinv_step a ha hca) (by omega)]
      simp [whileFuel, hca]
    · have hcaf : cond₀ a = false := Bool.eq_false_iff.mpr hca
      have hc : gwCond maxLenPoly cond
          (encodePair (List.replicate (m + 1) true) (encodePair (enc a) orig)) = false := by
        simp [gwCond, List.replicate_succ, hcond a ha, hcaf]
      rw [boundedLoopAux_of_false hc]
      simp [whileFuel, hcaf]

theorem guardedWhile_eq_whileFuel {α : Type*}
    {init fuelFn step : List Bool → List Bool} {cond : List Bool → Bool}
    (maxLenPoly : Polynomial ℕ)
    (enc : α → List Bool) (cond₀ : α → Bool) (step₀ : α → α) (Inv : α → Prop)
    (x : List Bool) (a₀ : α) (F : ℕ)
    (hinit : init x = enc a₀) (hfuel : fuelFn x = List.replicate F true)
    (ha₀ : Inv a₀)
    (hcond : ∀ a, Inv a → cond (enc a) = cond₀ a)
    (hstep : ∀ a, Inv a → cond₀ a = true → step (enc a) = enc (step₀ a))
    (hinv_step : ∀ a, Inv a → cond₀ a = true → Inv (step₀ a))
    (hbound : ∀ a, Inv a → cond₀ a = true → (enc a).length ≤ maxLenPoly.eval x.length) :
    guardedWhile init fuelFn step cond maxLenPoly x = enc (whileFuel cond₀ step₀ F a₀) := by
  unfold guardedWhile boundedLoopFn
  rw [hinit, hfuel]
  simp only [Polynomial.eval_X]
  have hle : F ≤ (encodePair (List.replicate F true) (encodePair (enc a₀) x)).length := by
    simp [encodePair_length]; omega
  exact gw_loop_eq_whileFuel maxLenPoly cond step enc cond₀ step₀ Inv x hcond hstep hinv_step
    hbound F _ a₀ ha₀ hle

/-! ### `listFirstSomeWithEnv` -/

def firstSomeCond (s : List Bool) : Bool :=
  !(pairFst s).isEmpty && (pairFst (pairFst (pairSnd s)) != [true])

def firstSomeStep (f : List Bool → List Bool) (s : List Bool) : List Bool :=
  let cur := pairFst s
  let acc := pairFst (pairSnd s)
  let env := pairSnd (pairSnd s)
  let res := f (encodePair env (listHead cur))
  let acc' := if pairFst res == [true] then res else acc
  encodePair (listTail cur) (encodePair acc' env)

/-- Return the first result `res = f (encodePair env x)` with `pairFst res == [true]`
    over `x ∈ L`, or `encodePair [false] []` if none exists. -/
noncomputable def listFirstSomeWithEnv (f : List Bool → List Bool) (z : List Bool) : List Bool :=
  pairFst (pairSnd (boundedLoopFn firstSomeCond (firstSomeStep f) Polynomial.X
    (encodePair (pairSnd z) (encodePair (encodePair [false] []) (pairFst z)))))

private theorem firstSome_loop_term (f : List Bool → List Bool) :
    ∀ (k : ℕ) (s : List Bool), (pairFst s).length ≤ k →
      firstSomeCond (boundedLoopAux firstSomeCond (firstSomeStep f) k s) = false
  | k, s, hk => by
    by_cases hc : firstSomeCond s = true
    · have hne : pairFst s ≠ [] := by intro h0; simp [firstSomeCond, h0] at hc
      rcases Nat.exists_eq_succ_of_ne_zero (by
        have := List.length_pos_of_ne_nil hne; omega : k ≠ 0) with ⟨k', rfl⟩
      rw [boundedLoopAux, hc]; simp only [↓reduceIte]
      apply firstSome_loop_term f k' (firstSomeStep f s)
      simp only [firstSomeStep, pairFst_encodePair]
      have hlt := listTail_length_lt hne
      omega
    · have hcf := Bool.eq_false_iff.mpr hc
      rw [boundedLoopAux_of_false hcf]; exact hcf

private theorem firstSome_loop_len {f : List Bool → List Bool} (Mf : PolyTimeTM f) :
    ∀ (k : ℕ) (s : List Bool),
      (boundedLoopAux firstSomeCond (firstSomeStep f) k s).length ≤
        max s.length (2 * (pairFst s).length + 1 +
          (2 * max (pairFst (pairSnd s)).length
              (Mf.lenPoly.eval (2 * (pairSnd (pairSnd s)).length + 1 + (pairFst s).length)) + 1 +
            (pairSnd (pairSnd s)).length))
  | 0, s => by simp [boundedLoopAux]
  | k + 1, s => by
    by_cases hc : firstSomeCond s = true
    · have hne : pairFst s ≠ [] := by intro h0; simp [firstSomeCond, h0] at hc
      rw [boundedLoopAux, hc]; simp only [↓reduceIte]
      let cur := pairFst s
      let acc := pairFst (pairSnd s)
      let env := pairSnd (pairSnd s)
      let res := f (encodePair env (listHead cur))
      have hhead : (listHead cur).length ≤ cur.length := (listHead_length_lt hne).le
      have hres_len : res.length ≤ Mf.lenPoly.eval (2 * env.length + 1 + cur.length) := by
        have hb := Mf.output_length_bound (encodePair env (listHead cur))
        rw [encodePair_length] at hb
        exact le_trans hb (poly_eval_mono Mf.lenPoly (by omega))
      by_cases hfound : (pairFst res == [true]) = true
      · have hres_eq : pairFst res = [true] := by simpa using hfound
        have hs1_eq : firstSomeStep f s = encodePair (listTail cur) (encodePair res env) := by
          simp [firstSomeStep, cur, env, res, hfound]
        have hterm : firstSomeCond (firstSomeStep f s) = false := by
          simp [hs1_eq, firstSomeCond, hres_eq]
        change (boundedLoopAux firstSomeCond (firstSomeStep f) k (firstSomeStep f s)).length ≤ _
        rw [boundedLoopAux_of_false hterm, hs1_eq, encodePair_length, encodePair_length]
        have htail := (listTail_length_lt hne).le
        dsimp only [cur, env, res] at htail hres_len ⊢
        omega
      · have hs1_eq : firstSomeStep f s = encodePair (listTail cur) (encodePair acc env) := by
          simp [firstSomeStep, cur, acc, env, res, hfound]
        have htail : (listTail cur).length ≤ cur.length := (listTail_length_lt hne).le
        have hmono : Mf.lenPoly.eval (2 * env.length + 1 + (listTail cur).length) ≤
            Mf.lenPoly.eval (2 * env.length + 1 + cur.length) :=
          poly_eval_mono Mf.lenPoly (by omega)
        have hmax_le :
            max acc.length (Mf.lenPoly.eval (2 * env.length + 1 + (listTail cur).length)) ≤
              max acc.length (Mf.lenPoly.eval (2 * env.length + 1 + cur.length)) :=
          max_le (le_max_left _ _) (le_trans hmono (le_max_right _ _))
        have ih := firstSome_loop_len Mf k (firstSomeStep f s)
        rw [hs1_eq] at ih
        simp only [pairFst_encodePair, pairSnd_encodePair] at ih
        have hs1_len : (encodePair (listTail cur) (encodePair acc env)).length ≤
            2 * cur.length + 1 +
              (2 * max acc.length (Mf.lenPoly.eval (2 * env.length + 1 + cur.length)) + 1 +
                env.length) := by
          rw [encodePair_length, encodePair_length]
          omega
        change (boundedLoopAux firstSomeCond (firstSomeStep f) k (firstSomeStep f s)).length ≤ _
        rw [hs1_eq]
        dsimp only [cur, acc, env] at ih hs1_len hmax_le htail ⊢
        omega
    · have hcf := Bool.eq_false_iff.mpr hc
      rw [boundedLoopAux_of_false hcf]; exact le_max_left _ _

theorem IsPolyTimeFn.listFirstSomeWithEnv {f : List Bool → List Bool} (hf : IsPolyTimeFn f) :
    IsPolyTimeFn (listFirstSomeWithEnv f) := by
  rcases hf with ⟨Mf⟩
  have hCond : IsPolyTimeFn (fun s => [firstSomeCond s]) := by
    have h1 := IsPolyTimeFn.boolNot IsPolyTimeFn.fst.isEmpty
    have h2 := IsPolyTimeFn.boolNot
      ((IsPolyTimeFn.snd.comp IsPolyTimeFn.fst).comp IsPolyTimeFn.fst |>.eq (IsPolyTimeFn.const [true]))
    have hAll := IsPolyTimeFn.boolAnd h1 h2
    convert hAll using 2
    simp [firstSomeCond, bne]
  have hStep : IsPolyTimeFn (firstSomeStep f) := by
    have hcur := IsPolyTimeFn.fst
    have hacc := IsPolyTimeFn.snd.comp IsPolyTimeFn.fst
    have henv := IsPolyTimeFn.snd.comp IsPolyTimeFn.snd
    have hres := (henv.pair hcur.listHead).comp ⟨Mf⟩
    have hacc' := IsPolyTimeFn.ite (hres.comp IsPolyTimeFn.fst |>.eq (IsPolyTimeFn.const [true])) hres hacc
    exact hcur.listTail.pair (hacc'.pair henv)
  let sizePoly : Polynomial ℕ :=
    2 * Polynomial.X + 1 +
      (2 * (Polynomial.X + Mf.lenPoly.comp (3 * Polynomial.X + 1)) + 1 + Polynomial.X)
  have hLoop : IsPolyTimeFn (boundedLoopFn firstSomeCond (firstSomeStep f) Polynomial.X) := by
    refine IsPolyTimeFn.boundedLoop hCond hStep Polynomial.X sizePoly ?_ ?_
    · intro s
      simpa [Polynomial.eval_X] using firstSome_loop_term f s.length s (pairFst_length_le s)
    · intro s k _
      have hb := firstSome_loop_len Mf k s
      have h1 : (pairFst s).length ≤ s.length := pairFst_length_le s
      have h2 : (pairFst (pairSnd s)).length ≤ s.length :=
        le_trans (pairFst_length_le _) (pairSnd_length_le s)
      have h3 : (pairSnd (pairSnd s)).length ≤ s.length :=
        le_trans (pairSnd_length_le _) (pairSnd_length_le s)
      have h4 : Mf.lenPoly.eval (2 * (pairSnd (pairSnd s)).length + 1 + (pairFst s).length) ≤
          (Mf.lenPoly.comp (3 * Polynomial.X + 1)).eval s.length := by
        rw [Polynomial.eval_comp]
        refine poly_eval_mono Mf.lenPoly ?_
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
          Polynomial.eval_X, Polynomial.eval_one]
        omega
      dsimp only [sizePoly]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
        Polynomial.eval_X, Polynomial.eval_one]
      omega
  have hInit : IsPolyTimeFn (fun z => encodePair (pairSnd z) (encodePair (encodePair [false] []) (pairFst z))) :=
    IsPolyTimeFn.snd.pair ((IsPolyTimeFn.const (encodePair [false] [])).pair IsPolyTimeFn.fst)
  exact (hInit.comp hLoop).comp (IsPolyTimeFn.snd.comp IsPolyTimeFn.fst)

private theorem firstSome_loop_encodeList (f : List Bool → List Bool) (env : List Bool)
    (L : List (List Bool)) :
    ∀ (k : ℕ), (encodeList L).length ≤ k →
      pairFst (pairSnd (boundedLoopAux firstSomeCond (firstSomeStep f) k
        (encodePair (encodeList L) (encodePair (encodePair [false] []) env)))) =
      match L.find? (fun x => pairFst (f (encodePair env x)) == [true]) with
      | some x => f (encodePair env x)
      | none => encodePair [false] [] := by
  induction L with
  | nil =>
    intro k _
    rw [encodeList_nil, boundedLoopAux_of_false (by simp [firstSomeCond])]
    simp
  | cons x xs ih =>
    intro k hk
    rcases Nat.exists_eq_succ_of_ne_zero (by simp at hk; omega : k ≠ 0) with ⟨k', rfl⟩
    have hc : firstSomeCond (encodePair (encodeList (x :: xs))
        (encodePair (encodePair [false] []) env)) = true := by
      simp [firstSomeCond]
    rw [boundedLoopAux, hc]; simp only [↓reduceIte, firstSomeStep, pairFst_encodePair,
      pairSnd_encodePair, listTail_encodeList_cons, listHead_encodeList_cons]
    by_cases hfx : (pairFst (f (encodePair env x)) == [true]) = true
    · have hres_eq : pairFst (f (encodePair env x)) = [true] := by simpa using hfx
      rw [ite_eq_left hfx]
      have hterm : firstSomeCond (encodePair (encodeList xs)
          (encodePair (f (encodePair env x)) env)) = false := by
        simp [firstSomeCond, hres_eq]
      rw [boundedLoopAux_of_false hterm]
      simp [hfx]
    · rw [ite_eq_right hfx]
      have hk' : (encodeList xs).length ≤ k' := by
        simp only [encodeList_cons, List.length_cons, encodePair_length] at hk; omega
      rw [ih k' hk']
      simp [hfx]

theorem listFirstSomeWithEnv_encodeList (f : List Bool → List Bool) (env : List Bool)
    (L : List (List Bool)) :
    listFirstSomeWithEnv f (encodePair env (encodeList L)) =
      match L.find? (fun x => pairFst (f (encodePair env x)) == [true]) with
      | some x => f (encodePair env x)
      | none => encodePair [false] [] := by
  dsimp [listFirstSomeWithEnv, boundedLoopFn]
  simp only [pairFst_encodePair, pairSnd_encodePair, Polynomial.eval_X]
  have hle : (encodeList L).length ≤
      (encodePair (encodeList L) (encodePair (encodePair [false] []) env)).length := by
    simp [encodePair_length]; omega
  exact firstSome_loop_encodeList f env L _ hle

/-! ### `listFoldMaxNat` and `listFoldMinNat` -/

def foldExtrCond (s : List Bool) : Bool := !(pairFst s).isEmpty

noncomputable def foldMaxStep (s : List Bool) : List Bool :=
  encodePair (listTail (pairFst s)) (natMax (pairSnd s) (listHead (pairFst s)))

noncomputable def foldMinStep (s : List Bool) : List Bool :=
  let cur := pairFst s
  let acc := pairSnd s
  let hd := listHead cur
  encodePair (listTail cur) (if decide (bitsToNat hd ≤ bitsToNat acc) then hd else acc)

/-- Fold `max` over an encoded list of `natToBits`, starting from `init`. -/
noncomputable def listFoldMaxNat (z init : List Bool) : List Bool :=
  pairSnd (boundedLoopFn foldExtrCond foldMaxStep Polynomial.X (encodePair z init))

/-- Fold `min` over an encoded list of `natToBits`, starting from `init`. -/
noncomputable def listFoldMinNat (z init : List Bool) : List Bool :=
  pairSnd (boundedLoopFn foldExtrCond foldMinStep Polynomial.X (encodePair z init))

private theorem foldMax_loop_term :
    ∀ (k : ℕ) (s : List Bool), (pairFst s).length ≤ k →
      foldExtrCond (boundedLoopAux foldExtrCond foldMaxStep k s) = false
  | k, s, hk => by
    by_cases hc : foldExtrCond s = true
    · have hne : pairFst s ≠ [] := by intro h0; simp [foldExtrCond, h0] at hc
      rcases Nat.exists_eq_succ_of_ne_zero (by
        have := List.length_pos_of_ne_nil hne; omega : k ≠ 0) with ⟨k', rfl⟩
      rw [boundedLoopAux, hc]; simp only [↓reduceIte]
      apply foldMax_loop_term k'
      simp only [foldMaxStep, pairFst_encodePair]
      have := listTail_length_lt hne; omega
    · have hcf := Bool.eq_false_iff.mpr hc
      rw [boundedLoopAux_of_false hcf]; exact hcf

private theorem foldMax_loop_len :
    ∀ (k : ℕ) (s : List Bool),
      (boundedLoopAux foldExtrCond foldMaxStep k s).length ≤
        max s.length (2 * (pairFst s).length + 1 + max (pairSnd s).length (pairFst s).length)
  | 0, s => by simp [boundedLoopAux]
  | k + 1, s => by
    by_cases hc : foldExtrCond s = true
    · have hne : pairFst s ≠ [] := by intro h0; simp [foldExtrCond, h0] at hc
      rw [boundedLoopAux, hc]; simp only [↓reduceIte]
      let s₁ := foldMaxStep s
      have ih := foldMax_loop_len k s₁
      have h1 : (pairFst s₁).length ≤ (pairFst s).length := by
        dsimp [s₁, foldMaxStep]; simp only [pairFst_encodePair]; exact (listTail_length_lt hne).le
      have hhead : (listHead (pairFst s)).length ≤ (pairFst s).length :=
        (listHead_length_lt hne).le
      have h2 : (pairSnd s₁).length ≤ max (pairSnd s).length (pairFst s).length := by
        dsimp [s₁, foldMaxStep, natMax]; simp only [pairSnd_encodePair]
        split_ifs <;> omega
      have hs₁_len : s₁.length ≤ 2 * (pairFst s).length + 1 + max (pairSnd s).length (pairFst s).length := by
        dsimp [s₁, foldMaxStep]; rw [encodePair_length]
        dsimp [s₁, foldMaxStep] at h1 h2; simp only [pairFst_encodePair, pairSnd_encodePair] at h1 h2
        omega
      change (boundedLoopAux foldExtrCond foldMaxStep k s₁).length ≤ _
      omega
    · rw [boundedLoopAux_of_false (Bool.eq_false_iff.mpr hc)]; exact le_max_left _ _

private theorem foldMin_loop_term :
    ∀ (k : ℕ) (s : List Bool), (pairFst s).length ≤ k →
      foldExtrCond (boundedLoopAux foldExtrCond foldMinStep k s) = false
  | k, s, hk => by
    by_cases hc : foldExtrCond s = true
    · have hne : pairFst s ≠ [] := by intro h0; simp [foldExtrCond, h0] at hc
      rcases Nat.exists_eq_succ_of_ne_zero (by
        have := List.length_pos_of_ne_nil hne; omega : k ≠ 0) with ⟨k', rfl⟩
      rw [boundedLoopAux, hc]; simp only [↓reduceIte]
      apply foldMin_loop_term k'
      simp only [foldMinStep, pairFst_encodePair]
      have := listTail_length_lt hne; omega
    · have hcf := Bool.eq_false_iff.mpr hc
      rw [boundedLoopAux_of_false hcf]; exact hcf

private theorem foldMin_loop_len :
    ∀ (k : ℕ) (s : List Bool),
      (boundedLoopAux foldExtrCond foldMinStep k s).length ≤
        max s.length (2 * (pairFst s).length + 1 + max (pairSnd s).length (pairFst s).length)
  | 0, s => by simp [boundedLoopAux]
  | k + 1, s => by
    by_cases hc : foldExtrCond s = true
    · have hne : pairFst s ≠ [] := by intro h0; simp [foldExtrCond, h0] at hc
      rw [boundedLoopAux, hc]; simp only [↓reduceIte]
      let s₁ := foldMinStep s
      have ih := foldMin_loop_len k s₁
      have h1 : (pairFst s₁).length ≤ (pairFst s).length := by
        dsimp [s₁, foldMinStep]; simp only [pairFst_encodePair]; exact (listTail_length_lt hne).le
      have hhead : (listHead (pairFst s)).length ≤ (pairFst s).length :=
        (listHead_length_lt hne).le
      have h2 : (pairSnd s₁).length ≤ max (pairSnd s).length (pairFst s).length := by
        dsimp [s₁, foldMinStep]; simp only [pairSnd_encodePair]
        split_ifs <;> omega
      have hs₁_len : s₁.length ≤ 2 * (pairFst s).length + 1 + max (pairSnd s).length (pairFst s).length := by
        dsimp [s₁, foldMinStep]; rw [encodePair_length]
        dsimp [s₁, foldMinStep] at h1 h2; simp only [pairFst_encodePair, pairSnd_encodePair] at h1 h2
        omega
      change (boundedLoopAux foldExtrCond foldMinStep k s₁).length ≤ _
      omega
    · rw [boundedLoopAux_of_false (Bool.eq_false_iff.mpr hc)]; exact le_max_left _ _

theorem IsPolyTimeFn.listFoldMaxNat {fz fi : List Bool → List Bool}
    (hfz : IsPolyTimeFn fz) (hfi : IsPolyTimeFn fi) :
    IsPolyTimeFn (fun x => listFoldMaxNat (fz x) (fi x)) := by
  have hCond : IsPolyTimeFn (fun s => [foldExtrCond s]) :=
    IsPolyTimeFn.boolNot IsPolyTimeFn.fst.isEmpty
  have hStep : IsPolyTimeFn foldMaxStep :=
    IsPolyTimeFn.fst.listTail.pair (IsPolyTimeFn.snd.natMax IsPolyTimeFn.fst.listHead)
  have hLoop := IsPolyTimeFn.boundedLoop hCond hStep Polynomial.X (3 * Polynomial.X + 1)
    (fun s => by simpa [Polynomial.eval_X] using foldMax_loop_term s.length s (pairFst_length_le s))
    (fun s k _ => by
      have hb := foldMax_loop_len k s
      have h1 := pairFst_length_le s
      have h2 := pairSnd_length_le s
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
        Polynomial.eval_X, Polynomial.eval_one]
      omega)
  exact ((hfz.pair hfi).comp hLoop).comp IsPolyTimeFn.snd

theorem IsPolyTimeFn.listFoldMinNat {fz fi : List Bool → List Bool}
    (hfz : IsPolyTimeFn fz) (hfi : IsPolyTimeFn fi) :
    IsPolyTimeFn (fun x => listFoldMinNat (fz x) (fi x)) := by
  have hCond : IsPolyTimeFn (fun s => [foldExtrCond s]) :=
    IsPolyTimeFn.boolNot IsPolyTimeFn.fst.isEmpty
  have hStep : IsPolyTimeFn foldMinStep := by
    have hhd := IsPolyTimeFn.fst.listHead
    exact IsPolyTimeFn.fst.listTail.pair (IsPolyTimeFn.ite (hhd.natLe IsPolyTimeFn.snd) hhd IsPolyTimeFn.snd)
  have hLoop := IsPolyTimeFn.boundedLoop hCond hStep Polynomial.X (3 * Polynomial.X + 1)
    (fun s => by simpa [Polynomial.eval_X] using foldMin_loop_term s.length s (pairFst_length_le s))
    (fun s k _ => by
      have hb := foldMin_loop_len k s
      have h1 := pairFst_length_le s
      have h2 := pairSnd_length_le s
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
        Polynomial.eval_X, Polynomial.eval_one]
      omega)
  exact ((hfz.pair hfi).comp hLoop).comp IsPolyTimeFn.snd

private theorem foldMax_loop_eq :
    ∀ (L : List ℕ) (acc k : ℕ), (encodeNatWord L).length ≤ k →
      pairSnd (boundedLoopAux foldExtrCond foldMaxStep k
        (encodePair (encodeNatWord L) (natToBits acc))) = natToBits (L.foldl max acc)
  | [], acc, _, _ => by
    rw [encodeNatWord_nil, boundedLoopAux_of_false (by simp [foldExtrCond])]
    simp
  | x :: xs, acc, k, hk => by
    rcases Nat.exists_eq_succ_of_ne_zero (by
      simp only [encodeNatWord, List.map_cons, encodeList_cons, List.length_cons] at hk; omega : k ≠ 0) with ⟨k', rfl⟩
    have hc : foldExtrCond (encodePair (encodeNatWord (x :: xs)) (natToBits acc)) = true := by
      simp [foldExtrCond, encodeNatWord]
    rw [boundedLoopAux, hc]; simp only [↓reduceIte, foldMaxStep, pairFst_encodePair,
      pairSnd_encodePair, encodeNatWord, List.map_cons, listTail_encodeList_cons,
      listHead_encodeList_cons]
    have hmax : natMax (natToBits acc) (natToBits x) = natToBits (max acc x) := by
      dsimp [natMax]
      simp only [bitsToNat_natToBits]
      split_ifs with h
      · have h' := of_decide_eq_true h; rw [max_eq_right h']
      · have h' : x ≤ acc := by have := mt decide_eq_true h; omega
        rw [max_eq_left h']
    rw [hmax]
    have hk' : (encodeNatWord xs).length ≤ k' := by
      simp only [encodeNatWord, List.map_cons, encodeList_cons, List.length_cons,
        encodePair_length] at hk ⊢
      omega
    simpa [encodeNatWord, List.foldl_cons] using foldMax_loop_eq xs (max acc x) k' hk'

@[simp]
theorem listFoldMaxNat_encodeNatWord (L : List ℕ) (init : ℕ) :
    listFoldMaxNat (encodeNatWord L) (natToBits init) = natToBits (L.foldl max init) := by
  dsimp [listFoldMaxNat, boundedLoopFn]
  simp only [Polynomial.eval_X]
  have hle : (encodeNatWord L).length ≤ (encodePair (encodeNatWord L) (natToBits init)).length := by
    simp [encodePair_length]; omega
  exact foldMax_loop_eq L init _ hle

private theorem foldMin_loop_eq :
    ∀ (L : List ℕ) (acc k : ℕ), (encodeNatWord L).length ≤ k →
      pairSnd (boundedLoopAux foldExtrCond foldMinStep k
        (encodePair (encodeNatWord L) (natToBits acc))) = natToBits (L.foldl min acc)
  | [], acc, _, _ => by
    rw [encodeNatWord_nil, boundedLoopAux_of_false (by simp [foldExtrCond])]
    simp
  | x :: xs, acc, k, hk => by
    rcases Nat.exists_eq_succ_of_ne_zero (by
      simp only [encodeNatWord, List.map_cons, encodeList_cons, List.length_cons] at hk; omega : k ≠ 0) with ⟨k', rfl⟩
    have hc : foldExtrCond (encodePair (encodeNatWord (x :: xs)) (natToBits acc)) = true := by
      simp [foldExtrCond, encodeNatWord]
    rw [boundedLoopAux, hc]; simp only [↓reduceIte, foldMinStep, pairFst_encodePair,
      pairSnd_encodePair, encodeNatWord, List.map_cons, listTail_encodeList_cons,
      listHead_encodeList_cons, bitsToNat_natToBits]
    have hmin : (if decide (x ≤ acc) then natToBits x else natToBits acc) =
        natToBits (min acc x) := by
      split_ifs with h
      · have h' := of_decide_eq_true h; rw [min_eq_right h']
      · have h' : acc ≤ x := by have := mt decide_eq_true h; omega
        rw [min_eq_left h']
    rw [hmin]
    have hk' : (encodeNatWord xs).length ≤ k' := by
      simp only [encodeNatWord, List.map_cons, encodeList_cons, List.length_cons,
        encodePair_length] at hk ⊢
      omega
    simpa [encodeNatWord, List.foldl_cons] using foldMin_loop_eq xs (min acc x) k' hk'

@[simp]
theorem listFoldMinNat_encodeNatWord (L : List ℕ) (init : ℕ) :
    listFoldMinNat (encodeNatWord L) (natToBits init) = natToBits (L.foldl min init) := by
  dsimp [listFoldMinNat, boundedLoopFn]
  simp only [Polynomial.eval_X]
  have hle : (encodeNatWord L).length ≤ (encodePair (encodeNatWord L) (natToBits init)).length := by
    simp [encodePair_length]; omega
  exact foldMin_loop_eq L init _ hle

/-! ### Unary Subtraction, Division, Modulo, and Bounded Binary Arithmetic -/

def uSubCond (s : List Bool) : Bool :=
  !(pairFst s).isEmpty && !(pairSnd s).isEmpty

def uSubStep (s : List Bool) : List Bool :=
  encodePair (pairFst s).tail (pairSnd s).tail

/-- Drop `(b.length)` elements from `u`: `unarySub (replicate b true) (replicate a true) = replicate (a - b) true`. -/
noncomputable def unarySub (b u : List Bool) : List Bool :=
  pairSnd (boundedLoopFn uSubCond uSubStep Polynomial.X (encodePair b u))

private lemma uSub_term :
    ∀ (k : ℕ) (s : List Bool), (pairFst s).length ≤ k →
      uSubCond (boundedLoopAux uSubCond uSubStep k s) = false
  | k, s, hk => by
    by_cases hc : uSubCond s = true
    · have hne : pairFst s ≠ [] := by intro h0; simp [uSubCond, h0] at hc
      rcases Nat.exists_eq_succ_of_ne_zero (by have := List.length_pos_of_ne_nil hne; omega : k ≠ 0) with ⟨k', rfl⟩
      rw [boundedLoopAux, hc]; simp only [↓reduceIte]
      apply uSub_term k'
      simp only [uSubStep, pairFst_encodePair, List.length_tail]
      have := List.length_pos_of_ne_nil hne; omega
    · have hcf := Bool.eq_false_iff.mpr hc
      rw [boundedLoopAux_of_false hcf]; exact hcf

private lemma uSub_len :
    ∀ (k : ℕ) (s : List Bool),
      (boundedLoopAux uSubCond uSubStep k s).length ≤
        max s.length (2 * (pairFst s).length + 1 + (pairSnd s).length)
  | 0, s => by simp [boundedLoopAux]
  | k + 1, s => by
    by_cases hc : uSubCond s = true
    · rw [boundedLoopAux, hc]; simp only [↓reduceIte]
      have ih := uSub_len k (uSubStep s)
      have h1 : (pairFst (uSubStep s)).length ≤ (pairFst s).length := by simp [uSubStep]
      have h2 : (pairSnd (uSubStep s)).length ≤ (pairSnd s).length := by simp [uSubStep]
      have hlen : (uSubStep s).length ≤ 2 * (pairFst s).length + 1 + (pairSnd s).length := by
        simp only [uSubStep, encodePair_length]; simp; omega
      omega
    · rw [boundedLoopAux_of_false (Bool.eq_false_iff.mpr hc)]; exact le_max_left _ _

theorem IsPolyTimeFn.unarySub {fb fu : List Bool → List Bool}
    (hb : IsPolyTimeFn fb) (hu : IsPolyTimeFn fu) :
    IsPolyTimeFn (fun x => unarySub (fb x) (fu x)) := by
  have hCond : IsPolyTimeFn (fun s => [uSubCond s]) :=
    IsPolyTimeFn.boolAnd (IsPolyTimeFn.boolNot IsPolyTimeFn.fst.isEmpty)
      (IsPolyTimeFn.boolNot IsPolyTimeFn.snd.isEmpty)
  have hStep : IsPolyTimeFn uSubStep := IsPolyTimeFn.fst.tail.pair IsPolyTimeFn.snd.tail
  have hLoop := IsPolyTimeFn.boundedLoop hCond hStep Polynomial.X (3 * Polynomial.X + 1)
    (fun s => by simpa [Polynomial.eval_X] using uSub_term s.length s (pairFst_length_le s))
    (fun s k _ => by
      have hlen := uSub_len k s
      have h1 := pairFst_length_le s
      have h2 := pairSnd_length_le s
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
        Polynomial.eval_X, Polynomial.eval_one]
      omega)
  exact ((hb.pair hu).comp hLoop).comp IsPolyTimeFn.snd

private lemma uSub_loop_length_general :
    ∀ (b u : List Bool) (k : ℕ), b.length ≤ k →
      (pairSnd (boundedLoopAux uSubCond uSubStep k (encodePair b u))).length =
        u.length - b.length
  | [], u, _, _ => by
    rw [boundedLoopAux_of_false (by simp [uSubCond])]
    simp
  | _ :: _, [], _, _ => by
    rw [boundedLoopAux_of_false (by simp [uSubCond])]
    simp
  | b0 :: bs, u0 :: us, k, hk => by
    rcases Nat.exists_eq_succ_of_ne_zero (by simp at hk; omega : k ≠ 0) with ⟨k', rfl⟩
    have hc : uSubCond (encodePair (b0 :: bs) (u0 :: us)) = true := by simp [uSubCond]
    rw [boundedLoopAux, hc]; simp only [↓reduceIte, uSubStep, pairFst_encodePair,
      pairSnd_encodePair, List.tail_cons]
    simpa [List.length_cons] using uSub_loop_length_general bs us k' (by simp at hk; omega)

private lemma unarySub_length (b u : List Bool) :
    (unarySub b u).length = u.length - b.length := by
  dsimp [unarySub, boundedLoopFn]
  simp only [Polynomial.eval_X]
  have hle : b.length ≤ (encodePair b u).length := by simp [encodePair_length]; omega
  exact uSub_loop_length_general b u _ hle

private lemma uSub_loop_replicate :
    ∀ (b : List Bool) (a k : ℕ), b.length ≤ k →
      pairSnd (boundedLoopAux uSubCond uSubStep k (encodePair b (List.replicate a true))) =
        List.replicate (a - b.length) true
  | [], a, _, _ => by
    rw [boundedLoopAux_of_false (by simp [uSubCond])]; simp
  | _ :: _, 0, _, _ => by
    rw [List.replicate_zero, boundedLoopAux_of_false (by simp [uSubCond])]; simp
  | b0 :: bs, a + 1, k, hk => by
    rcases Nat.exists_eq_succ_of_ne_zero (by simp at hk; omega : k ≠ 0) with ⟨k', rfl⟩
    have hc : uSubCond (encodePair (b0 :: bs) (List.replicate (a + 1) true)) = true := by
      simp [uSubCond]
    rw [boundedLoopAux, hc]; simp only [↓reduceIte, uSubStep, pairFst_encodePair,
      pairSnd_encodePair, List.tail_cons, List.replicate_succ]
    rw [uSub_loop_replicate bs a k' (by simp at hk; omega)]
    simp

@[simp]
theorem unarySub_replicate (b a : ℕ) :
    unarySub (List.replicate b true) (List.replicate a true) = List.replicate (a - b) true := by
  dsimp [unarySub, boundedLoopFn]
  simp only [Polynomial.eval_X]
  have hle : (List.replicate b true).length ≤
      (encodePair (List.replicate b true) (List.replicate a true)).length := by
    simp [encodePair_length]; omega
  simpa using uSub_loop_replicate (List.replicate b true) a _ hle

def uDivModCond (s : List Bool) : Bool :=
  !(pairFst (pairSnd s)).isEmpty && decide ((pairFst (pairSnd s)).length ≤ (pairFst s).length)

noncomputable def uDivModStep (s : List Bool) : List Bool :=
  let cur := pairFst s
  let uB := pairFst (pairSnd s)
  let qBits := pairSnd (pairSnd s)
  encodePair (unarySub uB cur) (encodePair uB (natToBits (bitsToNat qBits + 1)))

/-- Unary division-modulo on `(uA, uB)`: returns `encodePair remUnary qBits`. -/
noncomputable def unaryDivMod (uA uB : List Bool) : List Bool :=
  boundedLoopFn uDivModCond uDivModStep Polynomial.X (encodePair uA (encodePair uB []))

private lemma uDivMod_term :
    ∀ (k : ℕ) (s : List Bool), (pairFst s).length ≤ k →
      uDivModCond (boundedLoopAux uDivModCond uDivModStep k s) = false
  | k, s, hk => by
    by_cases hc : uDivModCond s = true
    · have hc' := hc
      simp only [uDivModCond, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
        decide_eq_true_eq] at hc'
      have hBpos : 1 ≤ (pairFst (pairSnd s)).length := List.length_pos_of_ne_nil hc'.1
      rcases Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0) with ⟨k', rfl⟩
      rw [boundedLoopAux, hc]; simp only [↓reduceIte]
      apply uDivMod_term k'
      simp only [uDivModStep, pairFst_encodePair, unarySub_length]
      omega
    · have hcf := Bool.eq_false_iff.mpr hc
      rw [boundedLoopAux_of_false hcf]; exact hcf

private lemma uDivMod_len :
    ∀ (k : ℕ) (s : List Bool),
      (boundedLoopAux uDivModCond uDivModStep k s).length ≤
        max s.length (2 * (pairFst s).length + 1 +
          (2 * (pairFst (pairSnd s)).length + 1 + ((pairSnd (pairSnd s)).length + k)))
  | 0, s => by simp [boundedLoopAux]
  | k + 1, s => by
    by_cases hc : uDivModCond s = true
    · rw [boundedLoopAux, hc]; simp only [↓reduceIte]
      let s₁ := uDivModStep s
      have ih := uDivMod_len k s₁
      have h1 : (pairFst s₁).length ≤ (pairFst s).length := by
        dsimp [s₁, uDivModStep]; simp only [pairFst_encodePair, unarySub_length]; omega
      have h2 : (pairFst (pairSnd s₁)).length = (pairFst (pairSnd s)).length := by
        dsimp [s₁, uDivModStep]; simp only [pairSnd_encodePair, pairFst_encodePair]
      have h3 : (pairSnd (pairSnd s₁)).length ≤ (pairSnd (pairSnd s)).length + 1 := by
        dsimp [s₁, uDivModStep]; simp only [pairSnd_encodePair]
        have := bitsToNat_lt_two_pow (pairSnd (pairSnd s))
        apply natToBits_length_le
        rw [pow_succ']
        have hpow : 1 ≤ 2 ^ (pairSnd (pairSnd s)).length := Nat.one_le_pow _ 2 (by omega)
        omega
      have hs₁_len : s₁.length ≤ 2 * (pairFst s).length + 1 +
          (2 * (pairFst (pairSnd s)).length + 1 + ((pairSnd (pairSnd s)).length + (k + 1))) := by
        dsimp [s₁, uDivModStep]; rw [encodePair_length, encodePair_length]
        dsimp [s₁, uDivModStep] at h1 h3
        simp only [pairFst_encodePair, pairSnd_encodePair] at h1 h3
        omega
      rw [h2] at ih
      change (boundedLoopAux uDivModCond uDivModStep k s₁).length ≤ _
      omega
    · rw [boundedLoopAux_of_false (Bool.eq_false_iff.mpr hc)]; exact le_max_left _ _

theorem IsPolyTimeFn.unaryDivMod {fa fb : List Bool → List Bool}
    (ha : IsPolyTimeFn fa) (hb : IsPolyTimeFn fb) :
    IsPolyTimeFn (fun x => unaryDivMod (fa x) (fb x)) := by
  have hCond : IsPolyTimeFn (fun s => [uDivModCond s]) := by
    have h1 := IsPolyTimeFn.boolNot (IsPolyTimeFn.snd.comp IsPolyTimeFn.fst).isEmpty
    have h2 := IsPolyTimeFn.lenLe (IsPolyTimeFn.snd.comp IsPolyTimeFn.fst) IsPolyTimeFn.fst
    exact IsPolyTimeFn.boolAnd h1 h2
  have hStep : IsPolyTimeFn uDivModStep := by
    have hcur := IsPolyTimeFn.fst
    have huB := IsPolyTimeFn.snd.comp IsPolyTimeFn.fst
    have hq := IsPolyTimeFn.snd.comp IsPolyTimeFn.snd
    have hq1 : IsPolyTimeFn (fun s => natToBits (bitsToNat (pairSnd (pairSnd s)) + 1)) := by
      have h := hq.natAdd (IsPolyTimeFn.const [true])
      convert h using 3; simp [bitsToNat]
    exact (IsPolyTimeFn.unarySub huB hcur).pair (huB.pair hq1)
  have hLoop := IsPolyTimeFn.boundedLoop hCond hStep Polynomial.X (6 * Polynomial.X + 2)
    (fun s => by simpa [Polynomial.eval_X] using uDivMod_term s.length s (pairFst_length_le s))
    (fun s k hk => by
      simp only [Polynomial.eval_X] at hk
      have hb' := uDivMod_len k s
      have h1 := pairFst_length_le s
      have h2 := le_trans (pairFst_length_le _) (pairSnd_length_le s)
      have h3 := le_trans (pairSnd_length_le _) (pairSnd_length_le s)
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
        Polynomial.eval_X]
      omega)
  exact (ha.pair (hb.pair (IsPolyTimeFn.const []))).comp hLoop

private lemma uDivMod_loop_spec :
    ∀ (a b q k : ℕ), 1 ≤ b → a ≤ k →
      let res := boundedLoopAux uDivModCond uDivModStep k
        (encodePair (List.replicate a true) (encodePair (List.replicate b true) (natToBits q)))
      pairFst res = List.replicate (a % b) true ∧
      pairSnd (pairSnd res) = natToBits (q + a / b)
  | a, b, q, k, hb, ha => by
    induction a using Nat.strong_induction_on generalizing q k with
    | ind a ih =>
      by_cases hlt : a < b
      · have hc : uDivModCond (encodePair (List.replicate a true)
            (encodePair (List.replicate b true) (natToBits q))) = false := by
          simp [uDivModCond]
          omega
        rw [boundedLoopAux_of_false hc]
        simp only [pairFst_encodePair, pairSnd_encodePair, Nat.mod_eq_of_lt hlt,
          Nat.div_eq_of_lt hlt, add_zero, true_and]
      · have hge : b ≤ a := by omega
        rcases Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0) with ⟨k', rfl⟩
        have hc : uDivModCond (encodePair (List.replicate a true)
            (encodePair (List.replicate b true) (natToBits q))) = true := by
          simp [uDivModCond]
          omega
        rw [boundedLoopAux, hc]
        simp only [↓reduceIte, uDivModStep, pairFst_encodePair, pairSnd_encodePair,
          unarySub_replicate, bitsToNat_natToBits]
        have hrec := ih (a - b) (by omega) (q + 1) k' (by omega)
        refine ⟨?_, ?_⟩
        · rw [hrec.1]
          congr 1
          exact (Nat.mod_eq_sub_mod hge).symm
        · rw [hrec.2]
          congr 1
          rw [Nat.div_eq_sub_div hb hge]
          omega

/-- Bounded natural subtraction `natSubWithBound uBound aBits bBits = natToBits (a - b)` when `a, b ≤ uBound.length`. -/
noncomputable def natSubWithBound (uBound aBits bBits : List Bool) : List Bool :=
  unaryToNat (unarySub (natToUnaryBounded (encodePair uBound bBits))
    (natToUnaryBounded (encodePair uBound aBits)))

/-- Bounded natural division `natDivWithBound uBound aBits bBits = natToBits (a / b)` when `a, b ≤ uBound.length` and `b ≥ 1`. -/
noncomputable def natDivWithBound (uBound aBits bBits : List Bool) : List Bool :=
  pairSnd (pairSnd (unaryDivMod (natToUnaryBounded (encodePair uBound aBits))
    (natToUnaryBounded (encodePair uBound bBits))))

/-- Bounded natural modulo `natModWithBound uBound aBits bBits = natToBits (a % b)` when `a, b ≤ uBound.length` and `b ≥ 1`. -/
noncomputable def natModWithBound (uBound aBits bBits : List Bool) : List Bool :=
  unaryToNat (pairFst (unaryDivMod (natToUnaryBounded (encodePair uBound aBits))
    (natToUnaryBounded (encodePair uBound bBits))))

theorem IsPolyTimeFn.natSubWithBound {fu fa fb : List Bool → List Bool}
    (hu : IsPolyTimeFn fu) (ha : IsPolyTimeFn fa) (hb : IsPolyTimeFn fb) :
    IsPolyTimeFn (fun x => natSubWithBound (fu x) (fa x) (fb x)) :=
  (IsPolyTimeFn.unarySub (hu.natToUnaryBounded hb) (hu.natToUnaryBounded ha)).unaryToNat

theorem IsPolyTimeFn.natDivWithBound {fu fa fb : List Bool → List Bool}
    (hu : IsPolyTimeFn fu) (ha : IsPolyTimeFn fa) (hb : IsPolyTimeFn fb) :
    IsPolyTimeFn (fun x => natDivWithBound (fu x) (fa x) (fb x)) :=
  ((IsPolyTimeFn.unaryDivMod (hu.natToUnaryBounded ha) (hu.natToUnaryBounded hb)).comp
    IsPolyTimeFn.snd).comp IsPolyTimeFn.snd

theorem IsPolyTimeFn.natModWithBound {fu fa fb : List Bool → List Bool}
    (hu : IsPolyTimeFn fu) (ha : IsPolyTimeFn fa) (hb : IsPolyTimeFn fb) :
    IsPolyTimeFn (fun x => natModWithBound (fu x) (fa x) (fb x)) :=
  ((IsPolyTimeFn.unaryDivMod (hu.natToUnaryBounded ha) (hu.natToUnaryBounded hb)).comp
    IsPolyTimeFn.fst).unaryToNat

theorem natSubWithBound_eq {uBound : List Bool} {a b : ℕ}
    (ha : a ≤ uBound.length) (hb : b ≤ uBound.length) :
    natSubWithBound uBound (natToBits a) (natToBits b) = natToBits (a - b) := by
  simp [natSubWithBound, bitsToNat_natToBits, min_eq_right ha, min_eq_right hb]

theorem natDivWithBound_eq {uBound : List Bool} {a b : ℕ}
    (ha : a ≤ uBound.length) (hb : b ≤ uBound.length) (hb1 : 1 ≤ b) :
    natDivWithBound uBound (natToBits a) (natToBits b) = natToBits (a / b) := by
  dsimp [natDivWithBound, unaryDivMod, boundedLoopFn]
  simp only [natToUnaryBounded_encodePair, bitsToNat_natToBits, min_eq_right ha, min_eq_right hb,
    Polynomial.eval_X]
  have h0 : ([] : List Bool) = natToBits 0 := by simp [natToBits]
  rw [h0]
  have hle : a ≤ (encodePair (List.replicate a true) (encodePair (List.replicate b true) (natToBits 0))).length := by
    simp [encodePair_length]; omega
  rw [(uDivMod_loop_spec a b 0 _ hb1 hle).2]
  simp

theorem natModWithBound_eq {uBound : List Bool} {a b : ℕ}
    (ha : a ≤ uBound.length) (hb : b ≤ uBound.length) (hb1 : 1 ≤ b) :
    natModWithBound uBound (natToBits a) (natToBits b) = natToBits (a % b) := by
  dsimp [natModWithBound, unaryDivMod, boundedLoopFn]
  simp only [natToUnaryBounded_encodePair, bitsToNat_natToBits, min_eq_right ha, min_eq_right hb,
    Polynomial.eval_X]
  have h0 : ([] : List Bool) = natToBits 0 := by simp [natToBits]
  rw [h0]
  have hle : a ≤ (encodePair (List.replicate a true) (encodePair (List.replicate b true) (natToBits 0))).length := by
    simp [encodePair_length]; omega
  rw [(uDivMod_loop_spec a b 0 _ hb1 hle).1]
  simp

/-- Produce `encodeNatWord (List.replicate k 0)` from unary `u = List.replicate k true`. -/
noncomputable def unaryReplicate0 (u : List Bool) : List Bool :=
  listMap (fun _ => []) (natRange u)

theorem IsPolyTimeFn.unaryReplicate0 {f : List Bool → List Bool} (hf : IsPolyTimeFn f) :
    IsPolyTimeFn (fun x => unaryReplicate0 (f x)) :=
  hf.natRange.comp (IsPolyTimeFn.listMap (IsPolyTimeFn.const []))

@[simp]
theorem unaryReplicate0_replicate (k : ℕ) :
    unaryReplicate0 (List.replicate k true) = encodeNatWord (List.replicate k 0) := by
  simp only [unaryReplicate0, natRange_replicate, listMap_encodeList, List.map_map, encodeNatWord]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    simp [natToBits]

end GeneralCombinators

/-! ## Section 3: `wordRuns`, `finHeightBound`, and `allIntervalFactsList` in TM2 -/

section WordRunsAndFacts

def wordRuns0Cond (s : List Bool) : Bool := !(pairFst s).isEmpty

noncomputable def wordRuns0Step (s : List Bool) : List Bool :=
  let rem := pairFst s
  let st := pairSnd s
  let cur := pairFst st
  let rsRev := pairFst (pairSnd st)
  let bsRev := pairSnd (pairSnd st)
  let c := listHead rem
  let rem' := listTail rem
  if c.isEmpty then
    encodePair rem' (encodePair (natToBits (bitsToNat cur + 1)) (encodePair rsRev bsRev))
  else
    encodePair rem' (encodePair [] (encodePair (listCons cur rsRev) (listCons c bsRev)))

/-- Compute `encodePair (encodeNatWord (wordRuns 0 w).1) (encodeNatWord (wordRuns 0 w).2)`
    from `encodeNatWord w`. -/
noncomputable def tm2WordRuns0 (wb : List Bool) : List Bool :=
  let res := pairSnd (boundedLoopFn wordRuns0Cond wordRuns0Step Polynomial.X
    (encodePair wb (encodePair [] (encodePair [] []))))
  let cur := pairFst res
  let rsRev := pairFst (pairSnd res)
  let bsRev := pairSnd (pairSnd res)
  encodePair (listReverse (listCons cur rsRev)) (listReverse bsRev)

private lemma wordRuns0_loop_term :
    ∀ (k : ℕ) (s : List Bool), (pairFst s).length ≤ k →
      wordRuns0Cond (boundedLoopAux wordRuns0Cond wordRuns0Step k s) = false
  | k, s, hk => by
    by_cases hc : wordRuns0Cond s = true
    · have hne : pairFst s ≠ [] := by intro h0; simp [wordRuns0Cond, h0] at hc
      rcases Nat.exists_eq_succ_of_ne_zero (by
        have := List.length_pos_of_ne_nil hne; omega : k ≠ 0) with ⟨k', rfl⟩
      rw [boundedLoopAux, hc]; simp only [↓reduceIte]
      apply wordRuns0_loop_term k'
      simp only [wordRuns0Step]
      split_ifs <;> simp only [pairFst_encodePair] <;> have hlt := listTail_length_lt hne <;> omega
    · have hcf := Bool.eq_false_iff.mpr hc
      rw [boundedLoopAux_of_false hcf]; exact hcf

private lemma wordRuns0_loop_len :
    ∀ (k : ℕ) (s : List Bool),
      let rem := pairFst s
      let cur := pairFst (pairSnd s)
      let rsRev := pairFst (pairSnd (pairSnd s))
      let bsRev := pairSnd (pairSnd (pairSnd s))
      (boundedLoopAux wordRuns0Cond wordRuns0Step k s).length ≤
        max s.length (2 * rem.length + 1 +
          (2 * (cur.length + k) + 1 +
            (2 * (rsRev.length + k * (2 * (cur.length + k) + 2)) + 1 +
              (bsRev.length + k * (2 * rem.length + 2)))))
  | 0, s => by simp [boundedLoopAux]
  | k + 1, s => by
    by_cases hc : wordRuns0Cond s = true
    · have hne : pairFst s ≠ [] := by intro h0; simp [wordRuns0Cond, h0] at hc
      rw [boundedLoopAux, hc]; simp only [↓reduceIte]
      let rem := pairFst s
      let cur := pairFst (pairSnd s)
      let rsRev := pairFst (pairSnd (pairSnd s))
      let bsRev := pairSnd (pairSnd (pairSnd s))
      let s₁ := wordRuns0Step s
      have ih := wordRuns0_loop_len k s₁
      have hrem : (pairFst s₁).length ≤ rem.length := by
        dsimp [s₁, wordRuns0Step]
        split_ifs <;> simp only [pairFst_encodePair] <;> exact (listTail_length_lt hne).le
      have hhead : (listHead (pairFst s)).length ≤ (pairFst s).length := (listHead_length_lt hne).le
      have hcur_inc : (pairFst (pairSnd s₁)).length ≤ cur.length + 1 := by
        dsimp [s₁, wordRuns0Step, cur]
        split_ifs
        · simp only [pairSnd_encodePair, pairFst_encodePair]
          apply natToBits_length_le
          have := bitsToNat_lt_two_pow (pairFst (pairSnd s))
          rw [pow_succ']
          have hpow : 1 ≤ 2 ^ (pairFst (pairSnd s)).length := Nat.one_le_pow _ 2 (by omega)
          omega
        · simp only [pairSnd_encodePair, pairFst_encodePair, List.length_nil]
          omega
      have hrs : (pairFst (pairSnd (pairSnd s₁))).length ≤ rsRev.length + (2 * cur.length + 2) := by
        dsimp [s₁, wordRuns0Step, rem, cur, rsRev, bsRev]
        split_ifs <;> simp [listCons, encodePair_length]; omega
      have hbs : (pairSnd (pairSnd (pairSnd s₁))).length ≤ bsRev.length + (2 * rem.length + 2) := by
        dsimp [s₁, wordRuns0Step, rem, cur, rsRev, bsRev]
        split_ifs <;> simp [listCons, encodePair_length]; omega
      have hcur_k : (pairFst (pairSnd s₁)).length + k ≤ cur.length + (k + 1) := by omega
      have hmul_rs : k * (2 * ((pairFst (pairSnd s₁)).length + k) + 2) ≤
          k * (2 * (cur.length + (k + 1)) + 2) := Nat.mul_le_mul_left k (by omega)
      have hmul_bs : k * (2 * (pairFst s₁).length + 2) ≤ k * (2 * rem.length + 2) :=
        Nat.mul_le_mul_left k (by omega)
      have h_rs_add : (pairFst (pairSnd (pairSnd s₁))).length +
            k * (2 * ((pairFst (pairSnd s₁)).length + k) + 2) ≤
          rsRev.length + (k + 1) * (2 * (cur.length + (k + 1)) + 2) := by
        have h1 : 2 * cur.length + 2 ≤ 2 * (cur.length + (k + 1)) + 2 := by omega
        nlinarith
      have h_bs_add : (pairSnd (pairSnd (pairSnd s₁))).length +
            k * (2 * (pairFst s₁).length + 2) ≤
          bsRev.length + (k + 1) * (2 * rem.length + 2) := by
        nlinarith
      have hrs_k : (pairFst (pairSnd (pairSnd s₁))).length ≤
          rsRev.length + (k + 1) * (2 * (cur.length + (k + 1)) + 2) := by
        have h1 : 2 * cur.length + 2 ≤ (k + 1) * (2 * (cur.length + (k + 1)) + 2) := by nlinarith
        omega
      have hbs_k : (pairSnd (pairSnd (pairSnd s₁))).length ≤
          bsRev.length + (k + 1) * (2 * rem.length + 2) := by
        have h1 : 2 * rem.length + 2 ≤ (k + 1) * (2 * rem.length + 2) := by nlinarith
        omega
      have hs₁_parts : s₁.length = 2 * (pairFst s₁).length + 1 +
          (2 * (pairFst (pairSnd s₁)).length + 1 +
            (2 * (pairFst (pairSnd (pairSnd s₁))).length + 1 +
              (pairSnd (pairSnd (pairSnd s₁))).length)) := by
        dsimp [s₁, wordRuns0Step]
        split_ifs <;> simp [encodePair_length]
      have hs₁_len : s₁.length ≤ 2 * rem.length + 1 +
          (2 * (cur.length + (k + 1)) + 1 +
            (2 * (rsRev.length + (k + 1) * (2 * (cur.length + (k + 1)) + 2)) + 1 +
              (bsRev.length + (k + 1) * (2 * rem.length + 2)))) := by
        omega
      change (boundedLoopAux wordRuns0Cond wordRuns0Step k s₁).length ≤ _
      dsimp only [rem, cur, rsRev, bsRev, s₁] at *
      omega
    · rw [boundedLoopAux_of_false (Bool.eq_false_iff.mpr hc)]; exact le_max_left _ _

theorem isPolyTimeFn_tm2WordRuns0 : IsPolyTimeFn tm2WordRuns0 := by
  have hCond : IsPolyTimeFn (fun s => [wordRuns0Cond s]) :=
    IsPolyTimeFn.boolNot IsPolyTimeFn.fst.isEmpty
  have hStep : IsPolyTimeFn wordRuns0Step := by
    have hrem := IsPolyTimeFn.fst
    have hcur := IsPolyTimeFn.snd.comp IsPolyTimeFn.fst
    have hrs := (IsPolyTimeFn.snd.comp IsPolyTimeFn.snd).comp IsPolyTimeFn.fst
    have hbs := (IsPolyTimeFn.snd.comp IsPolyTimeFn.snd).comp IsPolyTimeFn.snd
    have hc := hrem.listHead
    have hrem' := hrem.listTail
    have hcur1 : IsPolyTimeFn (fun s => natToBits (bitsToNat (pairFst (pairSnd s)) + 1)) := by
      have h := hcur.natAdd (IsPolyTimeFn.const [true])
      convert h using 3; simp [bitsToNat]
    have hZero := hrem'.pair (hcur1.pair (hrs.pair hbs))
    have hNon := hrem'.pair ((IsPolyTimeFn.const []).pair ((hcur.listCons hrs).pair (hc.listCons hbs)))
    exact IsPolyTimeFn.ite hc.isEmpty hZero hNon
  let sizePoly : Polynomial ℕ :=
    2 * Polynomial.X + 1 +
      (2 * (2 * Polynomial.X) + 1 +
        (2 * (Polynomial.X + Polynomial.X * (4 * Polynomial.X + 2)) + 1 +
          (Polynomial.X + Polynomial.X * (2 * Polynomial.X + 2))))
  have hLoop := IsPolyTimeFn.boundedLoop hCond hStep Polynomial.X sizePoly
    (fun s => by simpa [Polynomial.eval_X] using wordRuns0_loop_term s.length s (pairFst_length_le s))
    (fun s k hk => by
      simp only [Polynomial.eval_X] at hk
      have hb := wordRuns0_loop_len k s
      have h1 := pairFst_length_le s
      have h2 := le_trans (pairFst_length_le _) (pairSnd_length_le s)
      have h3 := le_trans (pairFst_length_le _) (le_trans (pairSnd_length_le _) (pairSnd_length_le s))
      have h4 := le_trans (pairSnd_length_le _) (le_trans (pairSnd_length_le _) (pairSnd_length_le s))
      have hmul1 : k * (2 * ((pairFst (pairSnd s)).length + k) + 2) ≤
          s.length * (4 * s.length + 2) :=
        Nat.mul_le_mul hk (by omega)
      have hmul2 : k * (2 * (pairFst s).length + 2) ≤ s.length * (2 * s.length + 2) :=
        Nat.mul_le_mul hk (by omega)
      dsimp only [sizePoly]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
        Polynomial.eval_one, Polynomial.eval_X]
      omega)
  have hInit : IsPolyTimeFn (fun wb => encodePair wb (encodePair [] (encodePair [] []))) :=
    IsPolyTimeFn.id.pair (IsPolyTimeFn.const (encodePair [] (encodePair [] [])))
  have hRes := (hInit.comp hLoop).comp IsPolyTimeFn.snd
  have hOut1 := (hRes.comp IsPolyTimeFn.fst).listCons
    ((hRes.comp IsPolyTimeFn.snd).comp IsPolyTimeFn.fst) |>.listReverse
  have hOut2 := ((hRes.comp IsPolyTimeFn.snd).comp IsPolyTimeFn.snd).listReverse
  exact hOut1.pair hOut2

theorem IsPolyTimeFn.tm2WordRuns0 {f : List Bool → List Bool} (hf : IsPolyTimeFn f) :
    IsPolyTimeFn (fun x => tm2WordRuns0 (f x)) :=
  hf.comp isPolyTimeFn_tm2WordRuns0

private lemma wordRuns0_loop_spec :
    ∀ (w : List ℕ) (cur : ℕ) (rsRev bsRev : List ℕ) (k : ℕ),
      (encodeNatWord w).length ≤ k →
      let res := pairSnd (boundedLoopAux wordRuns0Cond wordRuns0Step k
        (encodePair (encodeNatWord w) (encodePair (natToBits cur)
          (encodePair (encodeNatWord rsRev) (encodeNatWord bsRev)))))
      listCons (pairFst res) (pairFst (pairSnd res)) =
        encodeNatWord ((wordRunsAux 0 cur w).1.reverse ++ rsRev) ∧
      pairSnd (pairSnd res) =
        encodeNatWord ((wordRunsAux 0 cur w).2.reverse ++ bsRev)
  | [], cur, rsRev, bsRev, _, _ => by
    rw [encodeNatWord_nil, boundedLoopAux_of_false (by simp [wordRuns0Cond])]
    simp [wordRunsAux, encodeNatWord]
  | c :: ws, cur, rsRev, bsRev, k, hk => by
    rcases Nat.exists_eq_succ_of_ne_zero (by
      simp only [encodeNatWord, List.map_cons, encodeList_cons, List.length_cons] at hk
      omega : k ≠ 0) with ⟨k', rfl⟩
    have hc : wordRuns0Cond (encodePair (encodeNatWord (c :: ws))
        (encodePair (natToBits cur) (encodePair (encodeNatWord rsRev) (encodeNatWord bsRev)))) = true := by
      simp [wordRuns0Cond, encodeNatWord]
    rw [boundedLoopAux, hc]; simp only [↓reduceIte, wordRuns0Step, pairFst_encodePair,
      pairSnd_encodePair, encodeNatWord, List.map_cons, listHead_encodeList_cons,
      listTail_encodeList_cons]
    have hk' : (encodeNatWord ws).length ≤ k' := by
      simp only [encodeNatWord, List.map_cons, encodeList_cons, List.length_cons,
        encodePair_length] at hk ⊢
      omega
    by_cases hc0 : c = 0
    · subst hc0
      have hce : (natToBits 0).isEmpty = true := by simp [natToBits]
      rw [ite_eq_left hce, bitsToNat_natToBits]
      simpa [wordRunsAux, encodeNatWord] using wordRuns0_loop_spec ws (cur + 1) rsRev bsRev k' hk'
    · have hce : (natToBits c).isEmpty = false := by
        rw [Bool.eq_false_iff]; intro h0
        rw [List.isEmpty_iff] at h0
        have := congrArg bitsToNat h0
        rw [bitsToNat_natToBits] at this
        exact hc0 this
      rw [ite_eq_right (by simp [hce])]
      have h0 : ([] : List Bool) = natToBits 0 := by simp [natToBits]
      rw [h0]
      have ih := wordRuns0_loop_spec ws 0 (cur :: rsRev) (c :: bsRev) k' hk'
      simp only [wordRunsAux, hc0, ↓reduceIte, List.reverse_cons, List.append_assoc,
        List.cons_append, List.nil_append]
      simpa [encodeNatWord, listCons_encodeList] using ih

@[simp]
theorem tm2WordRuns0_encodeNatWord (w : List ℕ) :
    tm2WordRuns0 (encodeNatWord w) =
      encodePair (encodeNatWord (wordRuns 0 w).1) (encodeNatWord (wordRuns 0 w).2) := by
  dsimp [tm2WordRuns0, boundedLoopFn]
  simp only [Polynomial.eval_X]
  have hle : (encodeNatWord w).length ≤
      (encodePair (encodeNatWord w) (encodePair [] (encodePair [] []))).length := by
    simp [encodePair_length]; omega
  obtain ⟨h1, h2⟩ := wordRuns0_loop_spec w 0 [] [] _ hle
  have h0 : natToBits 0 = [] := by simp [natToBits]
  have hn0 : encodeNatWord [] = [] := rfl
  simp only [h0, hn0] at h1 h2
  rw [h1, h2]
  simp only [wordRuns, encodeNatWord, List.append_nil, listReverse_encodeList, List.map_reverse,
    List.reverse_reverse]

/-- Compute `natToBits (maxARun 0 w)` from `encodeNatWord w`. -/
noncomputable def tm2MaxARun0 (wb : List Bool) : List Bool :=
  listFoldMaxNat (pairFst (tm2WordRuns0 wb)) []

theorem IsPolyTimeFn.tm2MaxARun0 {f : List Bool → List Bool} (hf : IsPolyTimeFn f) :
    IsPolyTimeFn (fun x => tm2MaxARun0 (f x)) :=
  IsPolyTimeFn.listFoldMaxNat ((IsPolyTimeFn.tm2WordRuns0 hf).comp IsPolyTimeFn.fst) (IsPolyTimeFn.const [])

@[simp]
theorem tm2MaxARun0_encodeNatWord (w : List ℕ) :
    tm2MaxARun0 (encodeNatWord w) = natToBits (maxARun 0 w) := by
  have h0 : ([] : List Bool) = natToBits 0 := by simp [natToBits]
  rw [tm2MaxARun0, tm2WordRuns0_encodeNatWord, pairFst_encodePair, h0,
    listFoldMaxNat_encodeNatWord, ← maxARun_eq_wordRuns_foldl]

/-- Compute `natToBits (finHeightBound 0 D)` from `encodeList (D.map encodeNatWord)`. -/
noncomputable def tm2FinHeightBound0 (D_bits : List Bool) : List Bool :=
  listFoldMaxNat (listMap tm2MaxARun0 D_bits) [true]

theorem IsPolyTimeFn.tm2FinHeightBound0 {f : List Bool → List Bool} (hf : IsPolyTimeFn f) :
    IsPolyTimeFn (fun x => tm2FinHeightBound0 (f x)) :=
  IsPolyTimeFn.listFoldMaxNat
    (hf.comp (IsPolyTimeFn.listMap (IsPolyTimeFn.tm2MaxARun0 IsPolyTimeFn.id)))
    (IsPolyTimeFn.const [true])

@[simp]
theorem tm2FinHeightBound0_encodeList (D : List (List ℕ)) :
    tm2FinHeightBound0 (encodeList (D.map encodeNatWord)) = natToBits (finHeightBound 0 D) := by
  have h1 : ([true] : List Bool) = natToBits 1 := by simp [natToBits]
  dsimp [tm2FinHeightBound0]
  rw [listMap_encodeList, List.map_map]
  have hm : (D.map (tm2MaxARun0 ∘ encodeNatWord)) = (D.map (maxARun 0)).map natToBits := by
    simp [List.map_map, Function.comp_def]
  rw [hm, ← encodeNatWord, h1, listFoldMaxNat_encodeNatWord]
  unfold finHeightBound
  rw [List.foldl_map]

/-! ### `tm2AllIntervalFactsTable` -/

/-- Canonical bit-encoding of a pair of `List ℕ` (`(P₀, Q₀)`). -/
def encodeFact (p : List ℕ × List ℕ) : List Bool :=
  encodePair (encodeNatWord p.1) (encodeNatWord p.2)

/-- Canonical bit-encoding of a list of interval factorizations. -/
def encodeFactList (L : List (List ℕ × List ℕ)) : List Bool :=
  encodeList (L.map encodeFact)

noncomputable def tm2StepLeftList (z : List Bool) : List Bool :=
  let uBound := pairFst (pairFst z)
  let rBits := pairSnd (pairFst z)
  let pBits := pairSnd z
  let P₀ := pairFst pBits
  let Q₀ := pairSnd pBits
  let uR := natToUnaryBounded (encodePair uBound rBits)
  let fstPart := listFlatMapWithEnv (fun q =>
    let sBits := pairSnd q
    let P0_ := pairFst (pairFst q)
    let r_ := pairSnd (pairFst q)
    listMapWithEnv (fun q2 =>
      let s_ := pairFst (pairFst q2)
      let r__ := pairSnd (pairFst q2)
      let i_ := pairSnd q2
      natAdd s_ (natMul r__ i_)) (encodePair (encodePair sBits r_) P0_))
    (encodePair (encodePair P₀ rBits) (natRange uR))
  let sndPart := listMapWithEnv (fun q => natMul (pairFst q) (pairSnd q)) (encodePair rBits Q₀)
  encodePair fstPart sndPart

noncomputable def tm2StepRightList (z : List Bool) : List Bool :=
  let uBound := pairFst (pairFst z)
  let rBits := pairSnd (pairFst z)
  let pBits := pairSnd z
  let P₀ := pairFst pBits
  let Q₀ := pairSnd pBits
  let uR := natToUnaryBounded (encodePair uBound rBits)
  let fstPart := listMapWithEnv (fun q => natMul (pairFst q) (pairSnd q)) (encodePair rBits P₀)
  let sndPart := listFlatMapWithEnv (fun q =>
    let sBits := pairSnd q
    let Q0_ := pairFst (pairFst q)
    let r_ := pairSnd (pairFst q)
    listMapWithEnv (fun q2 =>
      let s_ := pairFst (pairFst q2)
      let r__ := pairSnd (pairFst q2)
      let j_ := pairSnd q2
      natAdd s_ (natMul r__ j_)) (encodePair (encodePair sBits r_) Q0_))
    (encodePair (encodePair Q₀ rBits) (natRange uR))
  encodePair fstPart sndPart

private lemma isPolyTimeFn_tm2StepLeftList : IsPolyTimeFn tm2StepLeftList := by
  have huB := IsPolyTimeFn.fst.comp IsPolyTimeFn.fst
  have hr := IsPolyTimeFn.fst.comp IsPolyTimeFn.snd
  have hp := IsPolyTimeFn.snd
  have hP0 := hp.comp IsPolyTimeFn.fst
  have hQ0 := hp.comp IsPolyTimeFn.snd
  have huR := huB.natToUnaryBounded hr
  have hInner : IsPolyTimeFn (fun q2 =>
      natAdd (pairFst (pairFst q2)) (natMul (pairSnd (pairFst q2)) (pairSnd q2))) := by
    have h := (IsPolyTimeFn.fst.comp IsPolyTimeFn.fst).natAdd
      ((IsPolyTimeFn.fst.comp IsPolyTimeFn.snd).natMul IsPolyTimeFn.snd)
    convert h using 2
    simp [natAdd, natMul]
  have hOuter : IsPolyTimeFn (fun q =>
      listMapWithEnv (fun q2 => natAdd (pairFst (pairFst q2)) (natMul (pairSnd (pairFst q2)) (pairSnd q2)))
        (encodePair (encodePair (pairSnd q) (pairSnd (pairFst q))) (pairFst (pairFst q)))) :=
    ((IsPolyTimeFn.snd.pair (IsPolyTimeFn.fst.comp IsPolyTimeFn.snd)).pair
      (IsPolyTimeFn.fst.comp IsPolyTimeFn.fst)).comp (IsPolyTimeFn.listMapWithEnv hInner)
  have hFst := ((hP0.pair hr).pair huR.natRange).comp (IsPolyTimeFn.listFlatMapWithEnv hOuter)
  have hSndMul : IsPolyTimeFn (fun q => natMul (pairFst q) (pairSnd q)) := by
    have h := IsPolyTimeFn.fst.natMul IsPolyTimeFn.snd
    convert h using 2
    simp [natMul]
  have hSnd := (hr.pair hQ0).comp (IsPolyTimeFn.listMapWithEnv hSndMul)
  exact hFst.pair hSnd

private lemma isPolyTimeFn_tm2StepRightList : IsPolyTimeFn tm2StepRightList := by
  have huB := IsPolyTimeFn.fst.comp IsPolyTimeFn.fst
  have hr := IsPolyTimeFn.fst.comp IsPolyTimeFn.snd
  have hp := IsPolyTimeFn.snd
  have hP0 := hp.comp IsPolyTimeFn.fst
  have hQ0 := hp.comp IsPolyTimeFn.snd
  have huR := huB.natToUnaryBounded hr
  have hInner : IsPolyTimeFn (fun q2 =>
      natAdd (pairFst (pairFst q2)) (natMul (pairSnd (pairFst q2)) (pairSnd q2))) := by
    have h := (IsPolyTimeFn.fst.comp IsPolyTimeFn.fst).natAdd
      ((IsPolyTimeFn.fst.comp IsPolyTimeFn.snd).natMul IsPolyTimeFn.snd)
    convert h using 2
    simp [natAdd, natMul]
  have hOuter : IsPolyTimeFn (fun q =>
      listMapWithEnv (fun q2 => natAdd (pairFst (pairFst q2)) (natMul (pairSnd (pairFst q2)) (pairSnd q2)))
        (encodePair (encodePair (pairSnd q) (pairSnd (pairFst q))) (pairFst (pairFst q)))) :=
    ((IsPolyTimeFn.snd.pair (IsPolyTimeFn.fst.comp IsPolyTimeFn.snd)).pair
      (IsPolyTimeFn.fst.comp IsPolyTimeFn.fst)).comp (IsPolyTimeFn.listMapWithEnv hInner)
  have hFstMul : IsPolyTimeFn (fun q => natMul (pairFst q) (pairSnd q)) := by
    have h := IsPolyTimeFn.fst.natMul IsPolyTimeFn.snd
    convert h using 2
    simp [natMul]
  have hFst := (hr.pair hP0).comp (IsPolyTimeFn.listMapWithEnv hFstMul)
  have hSnd := ((hQ0.pair hr).pair huR.natRange).comp (IsPolyTimeFn.listFlatMapWithEnv hOuter)
  exact hFst.pair hSnd

private lemma listFlatMap_eq_helper {f : List Bool → List Bool} {g : List Bool → List (List Bool)}
    (env : List Bool) (L : List (List Bool))
    (h : ∀ x ∈ L, f (encodePair env x) = encodeList (g (encodePair env x))) :
    listFlatMapWithEnv f (encodePair env (encodeList L)) =
      encodeList (L.flatMap (fun x => g (encodePair env x))) := by
  simp only [listFlatMapWithEnv, listMapWithEnv_encodeList]
  have hm : List.map (fun x => f (encodePair env x)) L =
      List.map encodeList (List.map (fun x => g (encodePair env x)) L) := by
    rw [List.map_map]
    exact List.map_congr_left fun x hx => h x hx
  rw [hm, listFlatten_encodeList]
  rfl

private lemma tm2StepLeftList_eq {uBound : List Bool} {r : ℕ} (hr : r ≤ uBound.length)
    (p : List ℕ × List ℕ) :
    tm2StepLeftList (encodePair (encodePair uBound (natToBits r)) (encodeFact p)) =
      encodeFact (stepLeftList r p) := by
  dsimp [tm2StepLeftList, encodeFact, stepLeftList, encodeNatWord]
  simp only [pairFst_encodePair, pairSnd_encodePair, natToUnaryBounded_encodePair,
    bitsToNat_natToBits, min_eq_right hr, natRange_replicate]
  congr 1
  · let env := encodePair (encodeList (p.1.map natToBits)) (natToBits r)
    let f_step : List Bool → List Bool := fun q =>
      listMapWithEnv (fun q2 =>
        natToBits (bitsToNat (pairFst (pairFst q2)) + bitsToNat (pairSnd (pairFst q2)) * bitsToNat (pairSnd q2)))
        (encodePair (encodePair (pairSnd q) (pairSnd (pairFst q))) (pairFst (pairFst q)))
    let g : List Bool → List (List Bool) := fun q =>
      let s := bitsToNat (pairSnd q)
      (p.1.map (fun i => s + r * i)).map natToBits
    have hg : ∀ x ∈ (List.range r).map natToBits,
        f_step (encodePair env x) = encodeList (g (encodePair env x)) := by
      intro x hx
      rcases List.mem_map.mp hx with ⟨s, _, rfl⟩
      dsimp only [f_step, env, g]
      simp only [pairFst_encodePair, pairSnd_encodePair]
      rw [listMapWithEnv_encodeList, List.map_map, List.map_map]
      congr 1
      refine List.map_congr_left fun i _ => ?_
      simp [bitsToNat_natToBits]
    change listFlatMapWithEnv f_step (encodePair env (encodeList ((List.range r).map natToBits))) = _
    rw [listFlatMap_eq_helper (f := f_step) (g := g) env ((List.range r).map natToBits) hg]
    congr 1
    rw [List.flatMap_map, List.map_flatMap]
    refine List.flatMap_congr fun s _ => ?_
    simp [g, env, bitsToNat_natToBits]
  · simp [listMapWithEnv_encodeList, List.map_map, Function.comp_def, bitsToNat_natToBits]

private lemma tm2StepRightList_eq {uBound : List Bool} {r : ℕ} (hr : r ≤ uBound.length)
    (p : List ℕ × List ℕ) :
    tm2StepRightList (encodePair (encodePair uBound (natToBits r)) (encodeFact p)) =
      encodeFact (stepRightList r p) := by
  dsimp [tm2StepRightList, encodeFact, stepRightList, encodeNatWord]
  simp only [pairFst_encodePair, pairSnd_encodePair, natToUnaryBounded_encodePair,
    bitsToNat_natToBits, min_eq_right hr, natRange_replicate]
  congr 1
  · simp [listMapWithEnv_encodeList, List.map_map, Function.comp_def, bitsToNat_natToBits]
  · let env := encodePair (encodeList (p.2.map natToBits)) (natToBits r)
    let f_step : List Bool → List Bool := fun q =>
      listMapWithEnv (fun q2 =>
        natToBits (bitsToNat (pairFst (pairFst q2)) + bitsToNat (pairSnd (pairFst q2)) * bitsToNat (pairSnd q2)))
        (encodePair (encodePair (pairSnd q) (pairSnd (pairFst q))) (pairFst (pairFst q)))
    let g : List Bool → List (List Bool) := fun q =>
      let s := bitsToNat (pairSnd q)
      (p.2.map (fun i => s + r * i)).map natToBits
    have hg : ∀ x ∈ (List.range r).map natToBits,
        f_step (encodePair env x) = encodeList (g (encodePair env x)) := by
      intro x hx
      rcases List.mem_map.mp hx with ⟨s, _, rfl⟩
      dsimp only [f_step, env, g]
      simp only [pairFst_encodePair, pairSnd_encodePair]
      rw [listMapWithEnv_encodeList, List.map_map, List.map_map]
      congr 1
      refine List.map_congr_left fun i _ => ?_
      simp [bitsToNat_natToBits]
    change listFlatMapWithEnv f_step (encodePair env (encodeList ((List.range r).map natToBits))) = _
    rw [listFlatMap_eq_helper (f := f_step) (g := g) env ((List.range r).map natToBits) hg]
    congr 1
    rw [List.flatMap_map, List.map_flatMap]
    refine List.flatMap_congr fun s _ => ?_
    simp [g, env, bitsToNat_natToBits]

noncomputable def tm2AllFactsSubTerm (q : List Bool) : List Bool :=
  let env := pairFst q
  let rBits := pairSnd q
  let uBound := pairFst env
  let mBits := pairFst (pairSnd env)
  let table := pairSnd (pairSnd env)
  if decide (2 ≤ bitsToNat rBits) && !(decide (bitsToNat mBits ≤ bitsToNat rBits)) &&
      (natModWithBound uBound mBits rBits).isEmpty then
    let subList := listGetNat table (natDivWithBound uBound mBits rBits)
    let lefts := listMapWithEnv tm2StepLeftList (encodePair (encodePair uBound rBits) subList)
    let rights := listMapWithEnv tm2StepRightList (encodePair (encodePair uBound rBits) subList)
    listAppend lefts rights
  else []

private lemma isPolyTimeFn_tm2AllFactsSubTerm : IsPolyTimeFn tm2AllFactsSubTerm := by
  have henv := IsPolyTimeFn.fst
  have hr := IsPolyTimeFn.snd
  have huB := henv.comp IsPolyTimeFn.fst
  have hmB := (henv.comp IsPolyTimeFn.snd).comp IsPolyTimeFn.fst
  have htbl := (henv.comp IsPolyTimeFn.snd).comp IsPolyTimeFn.snd
  have hge2 : IsPolyTimeFn (fun q => [decide (2 ≤ bitsToNat (pairSnd q))]) := by
    have h := (IsPolyTimeFn.const [false, true]).natLe hr
    convert h using 3; simp [bitsToNat]
  have hltm : IsPolyTimeFn (fun q => [!(decide (bitsToNat (pairFst (pairSnd (pairFst q))) ≤ bitsToNat (pairSnd q)))]) :=
    IsPolyTimeFn.boolNot (hmB.natLe hr)
  have hdvd : IsPolyTimeFn (fun q => [(natModWithBound (pairFst (pairFst q))
      (pairFst (pairSnd (pairFst q))) (pairSnd q)).isEmpty]) :=
    (IsPolyTimeFn.natModWithBound huB hmB hr).isEmpty
  have hcond := IsPolyTimeFn.boolAnd (IsPolyTimeFn.boolAnd hge2 hltm) hdvd
  have hsubL := htbl.listGetNat (IsPolyTimeFn.natDivWithBound huB hmB hr)
  have hleft := ((huB.pair hr).pair hsubL).comp (IsPolyTimeFn.listMapWithEnv isPolyTimeFn_tm2StepLeftList)
  have hright := ((huB.pair hr).pair hsubL).comp (IsPolyTimeFn.listMapWithEnv isPolyTimeFn_tm2StepRightList)
  exact IsPolyTimeFn.ite hcond (hleft.listAppend hright) (IsPolyTimeFn.const [])

noncomputable def tm2AllFactsStep (st : List Bool) : List Bool :=
  let uBound := pairFst st
  let uN := pairFst (pairSnd st)
  let mUnary := pairFst (pairSnd (pairSnd st))
  let table := pairSnd (pairSnd (pairSnd st))
  let mBits := unaryToNat mUnary
  let row :=
    if mUnary.isEmpty then []
    else if mUnary.tail.isEmpty then encodeList [encodePair (encodeList [[]]) (encodeList [[]])]
    else
      let rangeM := natRange mUnary
      let zeroSing := encodeList [[]]
      let triv := encodeList [encodePair zeroSing rangeM, encodePair rangeM zeroSing]
      let sub := listFlatMapWithEnv tm2AllFactsSubTerm
        (encodePair (encodePair uBound (encodePair mBits table)) rangeM)
      listAppend triv sub
  encodePair uBound (encodePair uN (encodePair (true :: mUnary) (listAppend table (encodeList [row]))))

def tm2AllFactsCond (st : List Bool) : Bool :=
  decide ((pairFst (pairSnd (pairSnd st))).length ≤ (pairFst (pairSnd st)).length)

/-- Build `encodeList ((List.range (N + 1)).map (fun m => encodeFactList (allIntervalFactsList m)))`
    from `encodePair uBound (List.replicate N true)`. -/
noncomputable def tm2AllIntervalFactsTable (z : List Bool) : List Bool :=
  pairSnd (pairSnd (pairSnd (guardedWhile
    (fun z => encodePair (pairFst z) (encodePair (pairSnd z) (encodePair [] [])))
    (fun z => true :: pairSnd z)
    tm2AllFactsStep tm2AllFactsCond (1000 * (Polynomial.X + 2) ^ 7) z)))

private lemma isPolyTimeFn_tm2AllFactsStep : IsPolyTimeFn tm2AllFactsStep := by
  have huB := IsPolyTimeFn.fst
  have huN := IsPolyTimeFn.snd.comp IsPolyTimeFn.fst
  have hmU := (IsPolyTimeFn.snd.comp IsPolyTimeFn.snd).comp IsPolyTimeFn.fst
  have htbl := (IsPolyTimeFn.snd.comp IsPolyTimeFn.snd).comp IsPolyTimeFn.snd
  have hmBits := hmU.unaryToNat
  have hrangeM := hmU.natRange
  have hzero := IsPolyTimeFn.const (encodeList [[]])
  have htriv := ((hzero.pair hrangeM).listCons ((hrangeM.pair hzero).listCons (IsPolyTimeFn.const [])))
  have hsub := ((huB.pair (hmBits.pair htbl)).pair hrangeM).comp
    (IsPolyTimeFn.listFlatMapWithEnv isPolyTimeFn_tm2AllFactsSubTerm)
  have hrow := IsPolyTimeFn.ite hmU.isEmpty (IsPolyTimeFn.const [])
    (IsPolyTimeFn.ite hmU.tail.isEmpty
      (IsPolyTimeFn.const (encodeList [encodePair (encodeList [[]]) (encodeList [[]])]))
      (htriv.listAppend hsub))
  have hnewTbl := htbl.listAppend (hrow.listCons (IsPolyTimeFn.const []))
  have hStep' := huB.pair (huN.pair ((hmU.cons true).pair hnewTbl))
  convert hStep' using 2
  simp [tm2AllFactsStep, listCons]

theorem isPolyTimeFn_tm2AllIntervalFactsTable : IsPolyTimeFn tm2AllIntervalFactsTable := by
  have hInit : IsPolyTimeFn (fun z => encodePair (pairFst z) (encodePair (pairSnd z) (encodePair [] []))) :=
    IsPolyTimeFn.fst.pair (IsPolyTimeFn.snd.pair (IsPolyTimeFn.const (encodePair [] [])))
  have hFuel : IsPolyTimeFn (fun z => true :: pairSnd z) := IsPolyTimeFn.snd.cons true
  have hCond : IsPolyTimeFn (fun st => [tm2AllFactsCond st]) := by
    have h := IsPolyTimeFn.lenLe
      ((IsPolyTimeFn.snd.comp IsPolyTimeFn.snd).comp IsPolyTimeFn.fst)
      (IsPolyTimeFn.snd.comp IsPolyTimeFn.fst)
    convert h using 2
    simp [tm2AllFactsCond]
  have hGW := IsPolyTimeFn.guardedWhile (1000 * (Polynomial.X + 2) ^ 7)
    hInit hFuel isPolyTimeFn_tm2AllFactsStep hCond
  exact ((hGW.comp IsPolyTimeFn.snd).comp IsPolyTimeFn.snd).comp IsPolyTimeFn.snd

private lemma allIntervalFactsList_elem_bounds {m : ℕ} (hm : 1 ≤ m) {I J : List ℕ}
    (hmem : (I, J) ∈ allIntervalFactsList m) :
    (∀ i ∈ I, i < m) ∧ (∀ j ∈ J, j < m) ∧ I.length ≤ m ∧ J.length ≤ m := by
  obtain ⟨hInd, hJnd, hIJ⟩ := mem_allIntervalFactsList_sound hm hmem
  have hIlt : ∀ i ∈ I, i < m := fun i hi => hIJ.lt_of_mem_left hm (List.mem_toFinset.mpr hi)
  have hJlt : ∀ j ∈ J, j < m := fun j hj => hIJ.lt_of_mem_right hm (List.mem_toFinset.mpr hj)
  have hIsub : I.toFinset ⊆ Finset.range m := fun i hi => Finset.mem_range.mpr (hIlt i (List.mem_toFinset.mp hi))
  have hJsub : J.toFinset ⊆ Finset.range m := fun j hj => Finset.mem_range.mpr (hJlt j (List.mem_toFinset.mp hj))
  have hIlen : I.length ≤ m := by
    rw [← List.toFinset_card_of_nodup hInd]
    simpa using Finset.card_le_card hIsub
  have hJlen : J.length ≤ m := by
    rw [← List.toFinset_card_of_nodup hJnd]
    simpa using Finset.card_le_card hJsub
  exact ⟨hIlt, hJlt, hIlen, hJlen⟩

private lemma encodeFactList_allIntervalFacts_length_le (m N : ℕ) (hmN : m ≤ N) :
    (encodeFactList (allIntervalFactsList m)).length ≤ 30 * (N + 1) ^ 5 := by
  rcases m with _ | m'
  · simp [allIntervalFactsList, encodeFactList]
  · set m := m' + 1
    have hm1 : 1 ≤ m := by omega
    have hcard : (allIntervalFactsList m).length ≤ m ^ 3 := allIntervalFactsList_length_le m
    have helem : ∀ p ∈ allIntervalFactsList m, (encodeFact p).length ≤ 3 * m * (2 * m + 2) + 1 := by
      rintro ⟨I, J⟩ hp
      obtain ⟨hIlt, hJlt, hIlen, hJlen⟩ := allIntervalFactsList_elem_bounds hm1 hp
      have hword : ∀ (L : List ℕ), (∀ x ∈ L, x < m) → L.length ≤ m →
          (encodeNatWord L).length ≤ m * (2 * m + 2) := by
        intro L hlt hlen
        unfold encodeNatWord
        rw [encodeList_length]
        have hsum : ((L.map natToBits).map (fun x => 2 * x.length + 2)).sum ≤ L.length * (2 * m + 2) := by
          clear hlen
          induction L with
          | nil => simp
          | cons a as ih =>
            simp only [List.map_cons, List.sum_cons, List.length_cons]
            have ha_lt : a < 2 ^ m := lt_of_lt_of_le (hlt a (by simp)) (Nat.lt_pow_self (by decide : 1 < 2)).le
            have ha_len : (natToBits a).length ≤ m := natToBits_length_le m a ha_lt
            have ih' := ih (fun x hx => hlt x (by simp [hx]))
            nlinarith
        exact le_trans hsum (Nat.mul_le_mul_right _ hlen)
      have hI := hword I hIlt hIlen
      have hJ := hword J hJlt hJlen
      dsimp [encodeFact]
      rw [encodePair_length]
      nlinarith
    unfold encodeFactList
    rw [encodeList_length]
    have hsum : (((allIntervalFactsList m).map encodeFact).map (fun x => 2 * x.length + 2)).sum ≤
        (allIntervalFactsList m).length * (2 * (3 * m * (2 * m + 2) + 1) + 2) := by
      have hmap : ∀ L : List (List ℕ × List ℕ), (∀ p ∈ L, (encodeFact p).length ≤ 3 * m * (2 * m + 2) + 1) →
          ((L.map encodeFact).map (fun x => 2 * x.length + 2)).sum ≤
            L.length * (2 * (3 * m * (2 * m + 2) + 1) + 2) := by
        intro L hL
        induction L with
        | nil => simp
        | cons p ps ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons]
          have hp := hL p (by simp)
          have ih' := ih (fun q hq => hL q (by simp [hq]))
          nlinarith
      exact hmap (allIntervalFactsList m) helem
    have hm_le : m ≤ N + 1 := by omega
    have h1 : 2 * (3 * m * (2 * m + 2) + 1) + 2 ≤ 30 * (N + 1) ^ 2 := by nlinarith
    have h2 : (allIntervalFactsList m).length ≤ (N + 1) ^ 3 :=
      le_trans hcard (Nat.pow_le_pow_left hm_le 3)
    calc
      (((allIntervalFactsList m).map encodeFact).map (fun x => 2 * x.length + 2)).sum
        ≤ (allIntervalFactsList m).length * (2 * (3 * m * (2 * m + 2) + 1) + 2) := hsum
      _ ≤ (N + 1) ^ 3 * (30 * (N + 1) ^ 2) := Nat.mul_le_mul h2 h1
      _ = 30 * (N + 1) ^ 5 := by ring

private lemma tm2AllFactsSubTerm_eq (uBound : List Bool) {m : ℕ} (hm2 : 2 ≤ m)
    (hmB : m ≤ uBound.length) {r : ℕ} (hr_lt : r < m) :
    tm2AllFactsSubTerm (encodePair (encodePair uBound (encodePair (natToBits m)
      (encodeList ((List.range m).map (fun k => encodeFactList (allIntervalFactsList k)))))) (natToBits r)) =
      encodeFactList (if 2 ≤ r ∧ r < m ∧ m % r = 0 then
        let subList := allIntervalFactsList (m / r)
        subList.map (stepLeftList r) ++ subList.map (stepRightList r)
      else []) := by
  dsimp [tm2AllFactsSubTerm]
  simp only [pairFst_encodePair, pairSnd_encodePair, bitsToNat_natToBits]
  by_cases hr2 : 2 ≤ r
  · have hrB : r ≤ uBound.length := by omega
    have hmod := natModWithBound_eq hmB hrB (by omega)
    have hmod_empty : (natModWithBound uBound (natToBits m) (natToBits r)).isEmpty = decide (m % r = 0) := by
      rw [hmod]
      cases hm0 : m % r with
      | zero => simp [natToBits]
      | succ k =>
        have hne : natToBits (k + 1) ≠ [] := by
          intro h0
          have := congrArg bitsToNat h0
          rw [bitsToNat_natToBits] at this
          simp [bitsToNat] at this
        simp [hne]
    rw [hmod_empty]
    by_cases hdiv0 : m % r = 0
    · have hcond : (decide (2 ≤ r) && !decide (m ≤ r) && decide (m % r = 0)) = true := by
        simp [hr2, show ¬(m ≤ r) by omega, hdiv0]
      rw [ite_eq_left hcond, ite_eq_left ⟨hr2, hr_lt, hdiv0⟩]
      have hdiv_eq := natDivWithBound_eq hmB hrB (by omega)
      have hdiv_lt : m / r < m := Nat.div_lt_self (by omega) hr2
      rw [hdiv_eq, listGetNat_encodeList _ (by simp [hdiv_lt])]
      simp only [List.getElem_map, List.getElem_range]
      have hL : listMapWithEnv tm2StepLeftList
          (encodePair (encodePair uBound (natToBits r)) (encodeFactList (allIntervalFactsList (m / r)))) =
          encodeFactList ((allIntervalFactsList (m / r)).map (stepLeftList r)) := by
        dsimp [encodeFactList]
        rw [listMapWithEnv_encodeList, List.map_map, List.map_map]
        congr 1
        refine List.map_congr_left fun p _ => ?_
        exact tm2StepLeftList_eq hrB p
      have hR : listMapWithEnv tm2StepRightList
          (encodePair (encodePair uBound (natToBits r)) (encodeFactList (allIntervalFactsList (m / r)))) =
          encodeFactList ((allIntervalFactsList (m / r)).map (stepRightList r)) := by
        dsimp [encodeFactList]
        rw [listMapWithEnv_encodeList, List.map_map, List.map_map]
        congr 1
        refine List.map_congr_left fun p _ => ?_
        exact tm2StepRightList_eq hrB p
      rw [hL, hR]
      simp [encodeFactList]
    · have hcond : (decide (2 ≤ r) && !decide (m ≤ r) && decide (m % r = 0)) = false := by
        simp [hdiv0]
      rw [ite_eq_right (by simp [hcond]), ite_eq_right (by simp [hdiv0])]
      simp [encodeFactList]
  · have hcond : (decide (2 ≤ r) && !decide (m ≤ r) &&
        (natModWithBound uBound (natToBits m) (natToBits r)).isEmpty) = false := by
      simp [hr2]
    rw [ite_eq_right (by simp [hcond]), ite_eq_right (by simp [hr2])]
    simp [encodeFactList]

theorem tm2AllIntervalFactsTable_eq (uBound : List Bool) (N : ℕ)
    (hBN : N ≤ uBound.length) :
    tm2AllIntervalFactsTable (encodePair uBound (List.replicate N true)) =
      encodeList ((List.range (N + 1)).map (fun m => encodeFactList (allIntervalFactsList m))) := by
  let z := encodePair uBound (List.replicate N true)
  let Inv : ℕ → Prop := fun m => m ≤ N + 1
  let enc : ℕ → List Bool := fun m =>
    encodePair uBound (encodePair (List.replicate N true)
      (encodePair (List.replicate m true)
        (encodeList ((List.range m).map (fun k => encodeFactList (allIntervalFactsList k))))))
  let cond₀ : ℕ → Bool := fun m => decide (m ≤ N)
  let step₀ : ℕ → ℕ := fun m => m + 1
  have hcond : ∀ m, Inv m → tm2AllFactsCond (enc m) = cond₀ m := fun m _ => by
    simp [tm2AllFactsCond, enc, cond₀]
  have hstep : ∀ m, Inv m → cond₀ m = true → tm2AllFactsStep (enc m) = enc (step₀ m) := by
    intro m _ hmN
    simp only [cond₀, decide_eq_true_eq] at hmN
    dsimp [tm2AllFactsStep, enc]
    simp only [pairFst_encodePair, pairSnd_encodePair, unaryToNat_replicate]
    have hrow :
        (if (List.replicate m true).isEmpty then ([] : List Bool)
         else if (List.replicate m true).tail.isEmpty then
           encodeList [encodePair (encodeList [[]]) (encodeList [[]])]
         else
           let rangeM := natRange (List.replicate m true);
           let zeroSing := encodeList [[]];
           let triv := encodeList [encodePair zeroSing rangeM, encodePair rangeM zeroSing];
           let sub := listFlatMapWithEnv tm2AllFactsSubTerm
             (encodePair (encodePair uBound (encodePair (natToBits m)
               (encodeList ((List.range m).map (fun k => encodeFactList (allIntervalFactsList k))))))
               rangeM);
           listAppend triv sub) =
        encodeFactList (allIntervalFactsList m) := by
      rcases m with _ | _ | m'
      · simp [allIntervalFactsList, encodeFactList]
      · simp [allIntervalFactsList, encodeFactList, encodeFact, encodeNatWord, natToBits]
      · have hrep1 : (List.replicate (m' + 2) true).isEmpty = false := by simp
        set m := m' + 2
        have hm_b : m ≤ uBound.length := by omega
        rw [ite_eq_right (by simp [hrep1]), ite_eq_right (by simp [m]), natRange_replicate]
        have htriv : encodeList [encodePair (encodeList [[]]) (encodeList ((List.range m).map natToBits)),
            encodePair (encodeList ((List.range m).map natToBits)) (encodeList [[]])] =
            encodeFactList [([0], List.range m), (List.range m, [0])] := by
          simp [encodeFactList, encodeFact, encodeNatWord, natToBits]
        dsimp only
        rw [htriv]
        let env := encodePair uBound (encodePair (natToBits m)
          (encodeList ((List.range m).map (fun k => encodeFactList (allIntervalFactsList k)))))
        let f_sub : List Bool → List (List Bool) := fun q =>
          let r := bitsToNat (pairSnd q)
          if 2 ≤ r ∧ r < m ∧ m % r = 0 then
            let subList := allIntervalFactsList (m / r)
            (subList.map (stepLeftList r) ++ subList.map (stepRightList r)).map encodeFact
          else []
        have hfm : listFlatMapWithEnv tm2AllFactsSubTerm (encodePair env (encodeList ((List.range m).map natToBits))) =
            encodeFactList ((List.range m).flatMap fun r =>
              if 2 ≤ r ∧ r < m ∧ m % r = 0 then
                let subList := allIntervalFactsList (m / r)
                subList.map (stepLeftList r) ++ subList.map (stepRightList r)
              else []) := by
          have hcongr : ∀ r ∈ List.range m,
              tm2AllFactsSubTerm (encodePair env (natToBits r)) =
                encodeList (f_sub (encodePair env (natToBits r))) := by
            intro r hr
            rw [List.mem_range] at hr
            have hsub := tm2AllFactsSubTerm_eq uBound (by omega) hm_b hr
            rw [hsub]
            dsimp [f_sub, encodeFactList]
            simp only [pairSnd_encodePair, bitsToNat_natToBits]
            split_ifs <;> simp
          have hlfm := listFlatMap_eq_helper (f := tm2AllFactsSubTerm) (g := f_sub) env
            ((List.range m).map natToBits) (fun x hx => by
              rcases List.mem_map.mp hx with ⟨r, hr, rfl⟩
              exact hcongr r hr)
          rw [hlfm]
          dsimp [encodeFactList]
          congr 1
          rw [List.flatMap_map, List.map_flatMap]
          refine List.flatMap_congr fun r _ => ?_
          dsimp [f_sub]
          simp only [pairSnd_encodePair, bitsToNat_natToBits]
          split_ifs <;> simp
        rw [hfm]
        simp only [listAppend_encodeList, encodeFactList, ← List.map_append]
        have hm_def : allIntervalFactsList m =
            [([0], List.range m), (List.range m, [0])] ++
              (List.range m).flatMap (fun r =>
                if 2 ≤ r ∧ r < m ∧ m % r = 0 then
                  (allIntervalFactsList (m / r)).map (stepLeftList r) ++
                    (allIntervalFactsList (m / r)).map (stepRightList r)
                else []) := by
          change allIntervalFactsList (m' + 2) = _
          rw [allIntervalFactsList]
        rw [hm_def]
    erw [hrow]
    simp [step₀, List.range_succ, encodeList_append]
    rfl
  have hinv_step : ∀ m, Inv m → cond₀ m = true → Inv (step₀ m) := by
    intro m _ hm
    simp only [cond₀, decide_eq_true_eq] at hm
    dsimp [Inv, step₀]
    omega
  have hbound : ∀ m, Inv m → cond₀ m = true →
      (enc m).length ≤ (1000 * (Polynomial.X + 2) ^ 7).eval z.length := by
    intro m _ hm
    simp only [cond₀, decide_eq_true_eq] at hm
    have hz_uB : uBound.length ≤ z.length := by simp [z, encodePair_length]; omega
    have hz_N : N ≤ z.length := by simp [z, encodePair_length]
    have htbl_len : (encodeList ((List.range m).map
        (fun k => encodeFactList (allIntervalFactsList k)))).length ≤ 62 * (N + 1) ^ 6 := by
      rw [encodeList_length]
      have hsum : (((List.range m).map (fun k => encodeFactList (allIntervalFactsList k))).map
          (fun b => 2 * b.length + 2)).sum ≤ m * (60 * (N + 1) ^ 5 + 2) := by
        have hlist : ∀ L : List ℕ, (∀ k ∈ L, k ≤ N) →
            ((L.map (fun k => encodeFactList (allIntervalFactsList k))).map
              (fun b => 2 * b.length + 2)).sum ≤ L.length * (60 * (N + 1) ^ 5 + 2) := by
          intro L hL
          induction L with
          | nil => simp
          | cons k ks ih =>
            simp only [List.map_cons, List.sum_cons, List.length_cons]
            have hk := encodeFactList_allIntervalFacts_length_le k N (hL k (by simp))
            have hk2 : 2 * (encodeFactList (allIntervalFactsList k)).length + 2 ≤
                60 * (N + 1) ^ 5 + 2 := by omega
            have ih' := ih (fun k' hk' => hL k' (by simp [hk']))
            nlinarith
        simpa [List.length_range] using hlist (List.range m) (fun k hk => by
          rw [List.mem_range] at hk; omega)
      have hm_le : m ≤ N + 1 := by omega
      have hmul : m * (60 * (N + 1) ^ 5 + 2) ≤ (N + 1) * (60 * (N + 1) ^ 5 + 2) :=
        Nat.mul_le_mul_right _ hm_le
      have hpow : (N + 1) * (60 * (N + 1) ^ 5 + 2) ≤ 62 * (N + 1) ^ 6 := by
        have h1 : (1 : ℕ) ≤ (N + 1) ^ 5 := Nat.one_le_pow _ _ (by omega)
        nlinarith
      omega
    have henc_len : (enc m).length ≤ 2 * uBound.length + 1 + (2 * N + 1 + (2 * m + 1 + 62 * (N + 1) ^ 6)) := by
      dsimp [enc]
      simp only [encodePair_length, List.length_replicate]
      omega
    have hpoly : (1000 * (Polynomial.X + 2) ^ 7).eval z.length = 1000 * (z.length + 2) ^ 7 := by
      simp
    rw [hpoly]
    have hpow6 : (N + 1) ^ 6 ≤ (z.length + 2) ^ 7 := by
      have h1 : (N + 1) ^ 6 ≤ (z.length + 2) ^ 6 := Nat.pow_le_pow_left (by omega) 6
      have h2 : (z.length + 2) ^ 6 ≤ (z.length + 2) ^ 7 :=
        Nat.pow_le_pow_right (by omega) (by omega)
      exact le_trans h1 h2
    have hpow1 : z.length ≤ (z.length + 2) ^ 7 := by
      have h1 : z.length + 2 ≤ (z.length + 2) ^ 7 := Nat.le_self_pow (by omega) _
      omega
    have hpow_one : 1 ≤ (z.length + 2) ^ 7 := Nat.one_le_pow _ _ (by omega)
    nlinarith
  have hgw := guardedWhile_eq_whileFuel
    (init := fun z => encodePair (pairFst z) (encodePair (pairSnd z) (encodePair [] [])))
    (fuelFn := fun z => true :: pairSnd z)
    (step := tm2AllFactsStep) (cond := tm2AllFactsCond)
    (1000 * (Polynomial.X + 2) ^ 7) enc cond₀ step₀ Inv z 0 (N + 1)
    (by simp [enc, z]) (by simp [z, List.replicate_succ]) (by simp [Inv]) hcond hstep hinv_step hbound
  have hwf : ∀ (k m : ℕ), m + k = N + 1 → whileFuel cond₀ step₀ k m = N + 1 := by
    intro k
    induction k with
    | zero => intro m hm; dsimp [whileFuel]; omega
    | succ k ih =>
      intro m hm
      dsimp [whileFuel, cond₀, step₀]
      rw [ite_eq_left (by simp; omega)]
      exact ih (m + 1) (by omega)
  dsimp [tm2AllIntervalFactsTable]
  change pairSnd (pairSnd (pairSnd (guardedWhile _ _ _ _ _ z))) = _
  rw [hgw, hwf (N + 1) 0 (by omega)]
  simp [enc]

end WordRunsAndFacts

section ExtendResiduesAndComplement

/-! ### Equality, exact `List.dedup`, and stack machine for `extendResidues` -/

def tm2NatEq (a b : List Bool) : Bool :=
  decide (bitsToNat a ≤ bitsToNat b) && decide (bitsToNat b ≤ bitsToNat a)

private lemma tm2NatEq_iff (a b : List Bool) :
    tm2NatEq a b = decide (bitsToNat a = bitsToNat b) := by
  simp only [tm2NatEq]
  by_cases h : bitsToNat a = bitsToNat b
  · simp [h]
  · simp [h]; omega

private lemma IsPolyTimeFn.tm2NatEq {f g : List Bool → List Bool}
    (hf : IsPolyTimeFn f) (hg : IsPolyTimeFn g) :
    IsPolyTimeFn (fun x => [tm2NatEq (f x) (g x)]) :=
  IsPolyTimeFn.boolAnd (hf.natLe hg) (hg.natLe hf)

def exactDedupCond (s : List Bool) : Bool :=
  !(pairFst s).isEmpty

noncomputable def exactDedupStep (s : List Bool) : List Bool :=
  let cur := pairFst s
  let acc := pairSnd s
  let h := listHead cur
  let acc' := if listMem h acc then acc else listCons h acc
  encodePair (listTail cur) acc'

noncomputable def tm2ExactDedup (z : List Bool) : List Bool :=
  pairSnd (boundedLoopFn exactDedupCond exactDedupStep Polynomial.X (encodePair (listReverse z) []))

def exactDedupAux : List (List Bool) → List (List Bool) → List (List Bool)
  | [], acc => acc
  | x :: xs, acc => if x ∈ acc then exactDedupAux xs acc else exactDedupAux xs (x :: acc)

private lemma exactDedupAux_append (A B acc : List (List Bool)) :
    exactDedupAux (A ++ B) acc = exactDedupAux B (exactDedupAux A acc) := by
  induction A generalizing acc with
  | nil => rfl
  | cons a as ih =>
    dsimp [exactDedupAux]
    split_ifs <;> exact ih _

private lemma exactDedupAux_reverse_eq (L : List (List Bool)) :
    exactDedupAux L.reverse [] = L.dedup := by
  induction L with
  | nil => rfl
  | cons a as ih =>
    rw [List.reverse_cons, exactDedupAux_append, ih]
    dsimp [exactDedupAux]
    by_cases h : a ∈ as
    · have h1 : a ∈ as.dedup := List.mem_dedup.mpr h
      rw [ite_eq_left h1, List.dedup_cons_of_mem h]
    · have h1 : a ∉ as.dedup := by simpa [List.mem_dedup] using h
      rw [ite_eq_right h1, List.dedup_cons_of_notMem h]

private lemma exactDedup_loop_term :
    ∀ (k : ℕ) (s : List Bool), (pairFst s).length ≤ k →
      exactDedupCond (boundedLoopAux exactDedupCond exactDedupStep k s) = false
  | k, s, hk => by
    by_cases hc : exactDedupCond s = true
    · have hne : pairFst s ≠ [] := by intro h0; simp [exactDedupCond, h0] at hc
      rcases Nat.exists_eq_succ_of_ne_zero (by
        have := List.length_pos_of_ne_nil hne; omega : k ≠ 0) with ⟨k', rfl⟩
      rw [boundedLoopAux, hc]; simp only [↓reduceIte]
      apply exactDedup_loop_term k'
      simp only [exactDedupStep, pairFst_encodePair]
      have := listTail_length_lt hne
      omega
    · have hcf := Bool.eq_false_iff.mpr hc
      rw [boundedLoopAux_of_false hcf]; exact hcf

private lemma exactDedup_loop_len :
    ∀ (k : ℕ) (s : List Bool),
      (boundedLoopAux exactDedupCond exactDedupStep k s).length ≤
        max s.length (2 * (pairFst s).length + 1 +
          ((pairSnd s).length + k * (2 * (pairFst s).length + 2)))
  | 0, s => by simp [boundedLoopAux]
  | k + 1, s => by
    by_cases hc : exactDedupCond s = true
    · have hne : pairFst s ≠ [] := by intro h0; simp [exactDedupCond, h0] at hc
      rw [boundedLoopAux, hc]; simp only [↓reduceIte]
      let cur := pairFst s
      let acc := pairSnd s
      let s₁ := exactDedupStep s
      have ih := exactDedup_loop_len k s₁
      have hcur : (pairFst s₁).length ≤ cur.length := by
        dsimp [s₁, exactDedupStep, cur]
        rw [pairFst_encodePair]
        exact (listTail_length_lt hne).le
      have hhead : (listHead (pairFst s)).length ≤ (pairFst s).length := (listHead_length_lt hne).le
      have hacc : (pairSnd s₁).length ≤ acc.length + (2 * cur.length + 2) := by
        dsimp [s₁, exactDedupStep, cur, acc]
        rw [pairSnd_encodePair]
        split_ifs <;> simp [listCons, encodePair_length]; omega
      have hmul : k * (2 * (pairFst s₁).length + 2) ≤ k * (2 * cur.length + 2) :=
        Nat.mul_le_mul_left k (by omega)
      have hadd : (pairSnd s₁).length + k * (2 * (pairFst s₁).length + 2) ≤
          acc.length + (k + 1) * (2 * cur.length + 2) := by
        nlinarith
      have hs₁_parts : s₁.length = 2 * (pairFst s₁).length + 1 + (pairSnd s₁).length := by
        dsimp [s₁, exactDedupStep]
        rw [encodePair_length, pairFst_encodePair, pairSnd_encodePair]
      have hacc_k : (pairSnd s₁).length ≤ acc.length + (k + 1) * (2 * cur.length + 2) := by
        have hk1 : 2 * cur.length + 2 ≤ (k + 1) * (2 * cur.length + 2) := by nlinarith
        omega
      change (boundedLoopAux exactDedupCond exactDedupStep k s₁).length ≤ _
      dsimp only [cur, acc, s₁] at *
      omega
    · rw [boundedLoopAux_of_false (Bool.eq_false_iff.mpr hc)]; exact le_max_left _ _

lemma isPolyTimeFn_tm2ExactDedup : IsPolyTimeFn tm2ExactDedup := by
  have hCond : IsPolyTimeFn (fun s => [exactDedupCond s]) :=
    IsPolyTimeFn.boolNot IsPolyTimeFn.fst.isEmpty
  have hStep : IsPolyTimeFn exactDedupStep := by
    have hcur := IsPolyTimeFn.fst
    have hacc := IsPolyTimeFn.snd
    have hh := hcur.listHead
    exact hcur.listTail.pair (IsPolyTimeFn.ite (hh.listMem hacc) hacc (hh.listCons hacc))
  let sizePoly : Polynomial ℕ :=
    2 * Polynomial.X + 1 + (Polynomial.X + Polynomial.X * (2 * Polynomial.X + 2))
  have hLoop := IsPolyTimeFn.boundedLoop hCond hStep Polynomial.X sizePoly
    (fun s => by simpa [Polynomial.eval_X] using exactDedup_loop_term s.length s (pairFst_length_le s))
    (fun s k hk => by
      simp only [Polynomial.eval_X] at hk
      have hb := exactDedup_loop_len k s
      have h1 := pairFst_length_le s
      have h2 := pairSnd_length_le s
      have hmul : k * (2 * (pairFst s).length + 2) ≤ s.length * (2 * s.length + 2) :=
        Nat.mul_le_mul hk (by omega)
      dsimp only [sizePoly]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
        Polynomial.eval_one, Polynomial.eval_X]
      omega)
  exact ((IsPolyTimeFn.id.listReverse.pair (IsPolyTimeFn.const [])).comp hLoop).comp IsPolyTimeFn.snd

lemma IsPolyTimeFn.tm2ExactDedup {f : List Bool → List Bool} (hf : IsPolyTimeFn f) :
    IsPolyTimeFn (fun x => tm2ExactDedup (f x)) :=
  hf.comp isPolyTimeFn_tm2ExactDedup

private lemma exactDedup_loop_encodeList (L₁ L₂ : List (List Bool)) :
    ∀ (k : ℕ), (encodeList L₁).length ≤ k →
      pairSnd (boundedLoopAux exactDedupCond exactDedupStep k (encodePair (encodeList L₁) (encodeList L₂))) =
        encodeList (exactDedupAux L₁ L₂) := by
  induction L₁ generalizing L₂ with
  | nil =>
    intro k _
    rw [encodeList_nil, boundedLoopAux_of_false (by simp [exactDedupCond])]
    simp [exactDedupAux]
  | cons x xs ih =>
    intro k hk
    rcases Nat.exists_eq_succ_of_ne_zero (by simp at hk; omega : k ≠ 0) with ⟨k', rfl⟩
    have hc : exactDedupCond (encodePair (encodeList (x :: xs)) (encodeList L₂)) = true := by
      simp [exactDedupCond]
    rw [boundedLoopAux, hc]
    simp only [↓reduceIte, exactDedupStep, pairFst_encodePair, pairSnd_encodePair,
      listTail_encodeList_cons, listHead_encodeList_cons, listMem_encodeList]
    have hk' : (encodeList xs).length ≤ k' := by
      simp only [encodeList_cons, List.length_cons, encodePair_length] at hk; omega
    dsimp [exactDedupAux]
    by_cases hmem : x ∈ L₂
    · simp only [decide_eq_true_eq, hmem, ↓reduceIte]
      exact ih L₂ k' hk'
    · simp only [decide_eq_true_eq, hmem, ↓reduceIte]
      simpa [listCons_encodeList] using ih (x :: L₂) k' hk'

@[simp]
lemma tm2ExactDedup_encodeList (L : List (List Bool)) :
    tm2ExactDedup (encodeList L) = encodeList L.dedup := by
  dsimp [tm2ExactDedup, boundedLoopFn]
  rw [listReverse_encodeList]
  have hle : (encodeList L.reverse).length ≤ (encodePair (encodeList L.reverse) []).length := by
    simp only [encodePair_length, List.length_nil]; omega
  simp only [Polynomial.eval_X]
  have hr := exactDedup_loop_encodeList L.reverse [] _ hle
  simp only [encodeList_nil] at hr
  rw [hr, exactDedupAux_reverse_eq]

private lemma dedup_map_natToBits (L : List ℕ) :
    (L.map natToBits).dedup = L.dedup.map natToBits := by
  induction L with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons]
    by_cases h : a ∈ as
    · have hm : natToBits a ∈ as.map natToBits := List.mem_map_of_mem h
      rw [List.dedup_cons_of_mem hm, List.dedup_cons_of_mem h, ih]
    · have hm : natToBits a ∉ as.map natToBits := by
        intro hmem
        rcases List.mem_map.mp hmem with ⟨b, hb, heq⟩
        have hab : b = a := by simpa [bitsToNat_natToBits] using congrArg bitsToNat heq
        exact h (hab ▸ hb)
      rw [List.dedup_cons_of_notMem hm, List.dedup_cons_of_notMem h, List.map_cons, ih]

@[simp]
lemma tm2ExactDedup_encodeNatWord (L : List ℕ) :
    tm2ExactDedup (encodeNatWord L) = encodeNatWord L.dedup := by
  unfold encodeNatWord
  rw [tm2ExactDedup_encodeList, dedup_map_natToBits]

/-! ### Stack machine for `extendResiduesFuel` -/

inductive ExtFrame where
  | eval (fuel n : ℕ) (P₀ Q₀ pins : List ℕ)
  | mapMul (r s₀ : ℕ)
  | sliceLoop (fuel m r rem : ℕ) (P₀ Q₀ pins : List ℕ)
  | sliceCombine (r s : ℕ)
  deriving DecidableEq

def extStep :
    List ExtFrame × List (Option (List ℕ)) → List ExtFrame × List (Option (List ℕ))
  | ([], vs) => ([], vs)
  | (ExtFrame.mapMul r s₀ :: rest, v :: vs) =>
      (rest, v.map (List.map (fun k => s₀ + r * k)) :: vs)
  | (ExtFrame.mapMul _ _ :: rest, []) => (rest, [])
  | (ExtFrame.sliceCombine r s :: rest, v :: acc :: vs) =>
      let v' := match v, acc with
        | some Rs, some rs => some (Rs.map (fun k => s + r * k) ++ rs)
        | _, _ => none
      (rest, v' :: vs)
  | (ExtFrame.sliceCombine _ _ :: rest, vs) => (rest, vs)
  | (ExtFrame.sliceLoop fuel m r rem P₀ Q₀ pins :: rest, vs) =>
      match rem with
      | 0 => (rest, vs)
      | s + 1 =>
          let slicePins := (pins.filter (fun p => p % r == s)).map (· / r)
          (ExtFrame.eval fuel m P₀ Q₀ slicePins ::
            ExtFrame.sliceCombine r s ::
            ExtFrame.sliceLoop fuel m r s P₀ Q₀ pins :: rest, vs)
  | (ExtFrame.eval fuel n P₀ Q₀ pins :: rest, vs) =>
      match fuel with
      | 0 => (rest, none :: vs)
      | fuel' + 1 =>
          if n = 0 then (rest, none :: vs)
          else if n = 1 then (rest, some [0] :: vs)
          else if P₀.all (· == 0) then (rest, some (List.range n) :: vs)
          else if Q₀.all (· == 0) then
            let d := pins.dedup
            if d.length ≤ 1 then (rest, some (if d.isEmpty then [0] else d) :: vs)
            else (rest, none :: vs)
          else if 1 ∈ P₀ then
            let r := (Q₀.filter (· != 0)).foldl min n
            if 2 ≤ r ∧ r < n ∧ n % r = 0 then
              let P₀' := (P₀.filter (fun i => i % r == 0)).map (· / r)
              let Q₀' := Q₀.map (· / r)
              match pins with
              | [] =>
                  (ExtFrame.eval fuel' (n / r) P₀' Q₀' [] ::
                    ExtFrame.mapMul r 0 :: rest, vs)
              | p₀ :: _ =>
                  let s₀ := p₀ % r
                  if pins.all (fun p => p % r == s₀) then
                    (ExtFrame.eval fuel' (n / r) P₀' Q₀' ((pins.map (· / r)).dedup) ::
                      ExtFrame.mapMul r s₀ :: rest, vs)
                  else (rest, none :: vs)
            else (rest, none :: vs)
          else
            let r := (P₀.filter (· != 0)).foldl min n
            if 2 ≤ r ∧ r < n ∧ n % r = 0 then
              let P₀' := P₀.map (· / r)
              let Q₀' := (Q₀.filter (fun j => j % r == 0)).map (· / r)
              (ExtFrame.sliceLoop fuel' (n / r) r r P₀' Q₀' pins :: rest, some [] :: vs)
            else (rest, none :: vs)

def encodeOptNatList : Option (List ℕ) → List Bool
  | none => encodePair [] []
  | some L => encodePair [true] (encodeNatWord L)

def encodeExtFrame : ExtFrame → List Bool
  | ExtFrame.eval fuel n P₀ Q₀ pins =>
      encodePair [] (encodePair (natToBits fuel) (encodePair (natToBits n)
        (encodePair (encodeNatWord P₀) (encodePair (encodeNatWord Q₀) (encodeNatWord pins)))))
  | ExtFrame.mapMul r s₀ =>
      encodePair [true] (encodePair (natToBits r) (natToBits s₀))
  | ExtFrame.sliceLoop fuel m r rem P₀ Q₀ pins =>
      encodePair [false, true] (encodePair (natToBits fuel) (encodePair (natToBits m)
        (encodePair (natToBits r) (encodePair (natToBits rem)
          (encodePair (encodeNatWord P₀) (encodePair (encodeNatWord Q₀) (encodeNatWord pins)))))))
  | ExtFrame.sliceCombine r s =>
      encodePair [true, true] (encodePair (natToBits r) (natToBits s))

def encodeExtState (uBound : List Bool)
    (st : List ExtFrame × List (Option (List ℕ))) : List Bool :=
  encodePair uBound (encodePair (encodeList (st.1.map encodeExtFrame))
    (encodeList (st.2.map encodeOptNatList)))

def combineSlicesOpt : Option (List ℕ) → Option (List ℕ) → Option (List ℕ)
  | some xs, some ys => some (xs ++ ys)
  | _, _ => none

@[simp] private lemma combineSlicesOpt_none_left (b : Option (List ℕ)) :
    combineSlicesOpt none b = none := rfl

@[simp] private lemma combineSlicesOpt_none_right (a : Option (List ℕ)) :
    combineSlicesOpt a none = none := by cases a <;> rfl

@[simp] private lemma combineSlicesOpt_some (xs ys : List ℕ) :
    combineSlicesOpt (some xs) (some ys) = some (xs ++ ys) := rfl

@[simp] private lemma combineSlicesOpt_some_nil (a : Option (List ℕ)) :
    combineSlicesOpt a (some []) = a := by cases a <;> simp

private lemma extendSlices_append (r : ℕ) (pins : List ℕ) (f : List ℕ → Option (List ℕ))
    (L₁ L₂ : List ℕ) :
    extendSlices r pins f (L₁ ++ L₂) =
      combineSlicesOpt (extendSlices r pins f L₁) (extendSlices r pins f L₂) := by
  induction L₁ with
  | nil =>
    simp only [List.nil_append, extendSlices]
    cases extendSlices r pins f L₂ <;> simp [combineSlicesOpt]
  | cons s ss ih =>
    rw [List.cons_append, extendSlices, extendSlices, ih]
    cases f ((pins.filter (fun p => p % r == s)).map (· / r)) <;>
      cases extendSlices r pins f ss <;>
      cases extendSlices r pins f L₂ <;>
      simp [combineSlicesOpt, List.append_assoc]

private lemma extendSlices_bounds {r m : ℕ} (hr : 1 ≤ r) (pins : List ℕ)
    (f : List ℕ → Option (List ℕ))
    (hf : ∀ s < r, ∀ Rs, f ((pins.filter (fun p => p % r == s)).map (· / r)) = some Rs →
      Rs.length ≤ m ∧ ∀ k ∈ Rs, k < m) :
    ∀ (L : List ℕ) (R : List ℕ), (∀ s ∈ L, s < r) →
      extendSlices r pins f L = some R →
      R.length ≤ L.length * m ∧ ∀ y ∈ R, y < r * m
  | [], R, _, hR => by
    simp [extendSlices] at hR
    subst hR
    simp
  | s :: ss, R, hL, hR => by
    rw [extendSlices] at hR
    cases hf0 : f ((pins.filter (fun p => p % r == s)).map (· / r)) with
    | none => simp [hf0] at hR
    | some Rs =>
      cases hss : extendSlices r pins f ss with
      | none => simp [hf0, hss] at hR
      | some rest =>
        simp only [hf0, hss] at hR
        injection hR with hReq
        subst hReq
        have hs : s < r := hL s (by simp)
        obtain ⟨hRs_len, hRs_lt⟩ := hf s hs Rs hf0
        obtain ⟨hss_len, hss_lt⟩ := extendSlices_bounds hr pins f hf ss rest
          (fun x hx => hL x (by simp [hx])) hss
        constructor
        · simp only [List.length_append, List.length_map, List.length_cons, Nat.add_one_mul]
          omega
        · intro y hy
          simp only [List.mem_append, List.mem_map] at hy
          rcases hy with ⟨k, hk, rfl⟩ | hy
          · have hklt := hRs_lt k hk
            nlinarith
          · exact hss_lt y hy

private lemma extendResiduesFuel_bounds :
    ∀ (fuel n : ℕ) (P₀ Q₀ pins R : List ℕ),
      1 ≤ n → (∀ p ∈ pins, p < n) →
      extendResiduesFuel fuel n P₀ Q₀ pins = some R →
      R.length ≤ n ∧ ∀ y ∈ R, y < n
  | 0, _, _, _, _, _, _, _, h => by simp [extendResiduesFuel] at h
  | fuel + 1, n, P₀, Q₀, pins, R, hn, hpins, h => by
    unfold extendResiduesFuel at h
    dsimp only at h
    have hn0 : n ≠ 0 := by omega
    rw [ite_eq_right hn0] at h
    by_cases hn1 : n = 1
    · rw [ite_eq_left hn1] at h
      injection h with hR; subst hR; subst hn1; simp
    rw [ite_eq_right hn1] at h
    by_cases hP0 : (P₀.all (· == 0)) = true
    · rw [ite_eq_left hP0] at h
      injection h with hR; subst hR
      simp only [List.length_range, List.mem_range]
      exact ⟨le_rfl, fun _ hy => hy⟩
    rw [ite_eq_right hP0] at h
    by_cases hQ0 : (Q₀.all (· == 0)) = true
    · rw [ite_eq_left hQ0] at h
      set d := pins.dedup
      by_cases hd : d.length ≤ 1
      · simp only [d, hd, ↓reduceIte, Option.some.injEq] at h
        subst h
        by_cases hde : d.isEmpty = true
        · rw [ite_eq_left hde]; exact ⟨by simpa using hn, fun y hy => by simp at hy; omega⟩
        · rw [ite_eq_right hde]; refine ⟨le_trans hd hn, fun y hy => hpins y ?_⟩
          exact List.mem_dedup.mp hy
      · simp [d, hd] at h
    rw [ite_eq_right hQ0] at h
    by_cases h1P : 1 ∈ P₀
    · rw [ite_eq_left h1P] at h
      set r := (Q₀.filter (· != 0)).foldl min n
      by_cases hr_cond : 2 ≤ r ∧ r < n ∧ n % r = 0
      · have ⟨hr2, hr_lt, hmod⟩ := hr_cond
        have hmr : r * (n / r) = n := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod)
        have hnr1 : 1 ≤ n / r := by
          rcases Nat.eq_zero_or_pos (n / r) with h0 | hpos
          · rw [h0, mul_zero] at hmr; omega
          · exact hpos
        simp [r, hr_cond] at h
        cases hpins_c : pins with
        | nil =>
          simp [hpins_c] at h
          rcases h with ⟨Rs, hrec, rfl⟩
          obtain ⟨hlen, hlt⟩ := extendResiduesFuel_bounds fuel (n / r) _ _ [] Rs hnr1
            (fun _ hp => by simp at hp) hrec
          refine ⟨le_trans (by simp; exact hlen) (Nat.div_le_self _ _), fun y hy => ?_⟩
          rcases List.mem_map.mp hy with ⟨k, hk, rfl⟩
          have hklt := hlt k hk
          have hmul : r * (k + 1) ≤ r * (n / r) := Nat.mul_le_mul_left r hklt
          rw [Nat.mul_add, Nat.mul_one, hmr] at hmul
          dsimp only [r] at *
          omega
        | cons p₀ ps =>
          simp [hpins_c] at h
          rcases h with ⟨_, Rs, hrec, rfl⟩
          have hpins' : ∀ q ∈ (((p₀ :: ps).map (· / r)).dedup), q < n / r := by
            intro q hq
            rw [List.mem_dedup, List.mem_map] at hq
            rcases hq with ⟨p, hp, rfl⟩
            have hp_lt : p < r * (n / r) := by rw [hmr]; exact hpins p (hpins_c ▸ hp)
            exact Nat.div_lt_of_lt_mul hp_lt
          obtain ⟨hlen, hlt⟩ := extendResiduesFuel_bounds fuel (n / r) _ _ _ Rs hnr1 hpins' hrec
          refine ⟨le_trans (by simp; exact hlen) (Nat.div_le_self _ _), fun y hy => ?_⟩
          rcases List.mem_map.mp hy with ⟨k, hk, rfl⟩
          have hklt := hlt k hk
          have hs0 : p₀ % r < r := Nat.mod_lt p₀ (by omega)
          have hmul : r * (k + 1) ≤ r * (n / r) := Nat.mul_le_mul_left r hklt
          rw [Nat.mul_add, Nat.mul_one, hmr] at hmul
          dsimp only [r] at *
          omega
      · simp [r, hr_cond] at h
    rw [ite_eq_right h1P] at h
    · set r := (P₀.filter (· != 0)).foldl min n
      by_cases hr_cond : 2 ≤ r ∧ r < n ∧ n % r = 0
      · have ⟨hr2, hr_lt, hmod⟩ := hr_cond
        have hmr : r * (n / r) = n := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod)
        have hnr1 : 1 ≤ n / r := by
          rcases Nat.eq_zero_or_pos (n / r) with h0 | hpos
          · rw [h0, mul_zero] at hmr; omega
          · exact hpos
        simp [r, hr_cond] at h
        have hslice := extendSlices_bounds (r := r) (m := n / r) (by omega) pins
          (extendResiduesFuel fuel (n / r) (P₀.map (· / r)) ((Q₀.filter (fun j => j % r == 0)).map (· / r)))
          (fun s _ Rs hRs => by
            refine extendResiduesFuel_bounds fuel (n / r) _ _ _ Rs hnr1 (fun q hq => ?_) hRs
            rw [List.mem_map] at hq
            rcases hq with ⟨p, hp, rfl⟩
            rw [List.mem_filter] at hp
            have hp_lt : p < r * (n / r) := by rw [hmr]; exact hpins p hp.1
            exact Nat.div_lt_of_lt_mul hp_lt)
          (List.range r) R (fun s hs => List.mem_range.mp hs) h
        simpa [List.length_range, hmr] using hslice
      · simp [r, hr_cond] at h

def ExtFrameOk (N P_len Q_len K_len : ℕ) : ExtFrame → Prop
  | ExtFrame.eval fuel m P₀ Q₀ pins =>
      fuel ≤ N ∧ 1 ≤ m ∧ m ≤ N ∧ P₀.length ≤ P_len ∧ Q₀.length ≤ Q_len ∧ pins.length ≤ K_len ∧
      (∀ x ∈ P₀, x ≤ N) ∧ (∀ x ∈ Q₀, x ≤ N) ∧ (∀ x ∈ pins, x < m)
  | ExtFrame.mapMul r s₀ => r ≤ N ∧ s₀ ≤ N
  | ExtFrame.sliceLoop fuel m r rem P₀ Q₀ pins =>
      fuel ≤ N ∧ 1 ≤ m ∧ m ≤ N ∧ 2 ≤ r ∧ r ≤ N ∧ rem ≤ r ∧ m * r ≤ N ∧
      P₀.length ≤ P_len ∧ Q₀.length ≤ Q_len ∧ pins.length ≤ K_len ∧
      (∀ x ∈ P₀, x ≤ N) ∧ (∀ x ∈ Q₀, x ≤ N) ∧ (∀ x ∈ pins, x < r * m)
  | ExtFrame.sliceCombine r s => r ≤ N ∧ s ≤ N

def ExtValOk (N : ℕ) : Option (List ℕ) → Prop
  | none => True
  | some L => L.length ≤ N ∧ ∀ x ∈ L, x < N

private lemma foldl_min_le_init (L : List ℕ) (init : ℕ) : L.foldl min init ≤ init := by
  induction L generalizing init with
  | nil => exact le_rfl
  | cons a as ih => exact le_trans (ih (min init a)) (min_le_left _ _)

private lemma foldl_min_le_of_mem {L : List ℕ} {x init : ℕ} (hx : x ∈ L) :
    L.foldl min init ≤ x := by
  induction L generalizing init with
  | nil => simp at hx
  | cons a as ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · exact le_trans (foldl_min_le_init as (min init x)) (min_le_right _ _)
    · exact ih hx

private lemma match_extendSlices_succ (a b c : Option (List ℕ)) :
    combineSlicesOpt a (combineSlicesOpt b c) = combineSlicesOpt (combineSlicesOpt a b) c := by
  cases a <;> cases b <;> cases c <;> simp [List.append_assoc]

private lemma acc'_match_eq (evRes acc : Option (List ℕ)) (f : ℕ → ℕ) :
    (match evRes, acc with
     | some Rs, some rs => some (Rs.map f ++ rs)
     | _, _ => none) =
    combineSlicesOpt (evRes.map (List.map f)) acc := by
  cases evRes <;> cases acc <;> simp

private lemma extStep_run :
    ∀ (m : ℕ) (fuel : ℕ) (P₀ Q₀ pins : List ℕ) (rest : List ExtFrame)
      (vs : List (Option (List ℕ))) (N P_len Q_len K_len : ℕ),
      ExtFrameOk N P_len Q_len K_len (ExtFrame.eval fuel m P₀ Q₀ pins) →
      (∀ f ∈ rest, ExtFrameOk N P_len Q_len K_len f) →
      (∀ v ∈ vs, ExtValOk N v) →
      ∃ steps ≤ 16 * m - 6,
        extStep^[steps] (ExtFrame.eval fuel m P₀ Q₀ pins :: rest, vs) =
          (rest, extendResiduesFuel fuel m P₀ Q₀ pins :: vs) ∧
        ExtValOk N (extendResiduesFuel fuel m P₀ Q₀ pins) ∧
        (∀ t ≤ steps, let st := extStep^[t] (ExtFrame.eval fuel m P₀ Q₀ pins :: rest, vs);
          st.1.length ≤ 3 * m + rest.length ∧ st.2.length ≤ 2 * m + vs.length ∧
          (∀ f ∈ st.1, ExtFrameOk N P_len Q_len K_len f) ∧ (∀ v ∈ st.2, ExtValOk N v)) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro fuel P₀ Q₀ pins rest vs N P_len Q_len K_len hfr hrest hvs
    rcases hfr with ⟨hfuelN, hm1, hmN, hPlen, hQlen, hpinsLen, hPB, hQB, hpinsLt⟩
    have htriv_t0 : ∀ (res : Option (List ℕ)),
        extendResiduesFuel fuel m P₀ Q₀ pins = res →
        ExtValOk N res →
        extStep (ExtFrame.eval fuel m P₀ Q₀ pins :: rest, vs) = (rest, res :: vs) →
        ∃ steps ≤ 16 * m - 6,
          extStep^[steps] (ExtFrame.eval fuel m P₀ Q₀ pins :: rest, vs) =
            (rest, extendResiduesFuel fuel m P₀ Q₀ pins :: vs) ∧
          ExtValOk N (extendResiduesFuel fuel m P₀ Q₀ pins) ∧
          (∀ t ≤ steps, let st := extStep^[t] (ExtFrame.eval fuel m P₀ Q₀ pins :: rest, vs);
            st.1.length ≤ 3 * m + rest.length ∧ st.2.length ≤ 2 * m + vs.length ∧
            (∀ f ∈ st.1, ExtFrameOk N P_len Q_len K_len f) ∧ (∀ v ∈ st.2, ExtValOk N v)) := by
      intro res heq hres hstep1
      rw [heq]
      refine ⟨1, by omega, by simpa using hstep1, hres, fun t ht => ?_⟩
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ht with rfl | rfl
      · refine ⟨by simp; omega, by simp, ?_, hvs⟩
        intro f hf
        rcases List.mem_cons.mp hf with rfl | hf
        · exact ⟨hfuelN, hm1, hmN, hPlen, hQlen, hpinsLen, hPB, hQB, hpinsLt⟩
        · exact hrest f hf
      · simp only [Function.iterate_one, hstep1]
        refine ⟨by simp, by simp; omega, hrest, ?_⟩
        intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact hres
        · exact hvs v hv
    rcases fuel with _ | fuel'
    · exact htriv_t0 none rfl trivial (by simp [extStep])
    · have hm0 : m ≠ 0 := by omega
      by_cases hm_eq1 : m = 1
      · subst hm_eq1
        exact htriv_t0 (some [0]) (by simp [extendResiduesFuel])
          ⟨hmN, fun x hx => by simp at hx; omega⟩ (by simp [extStep])
      · by_cases hP0all : P₀.all (· == 0)
        · have hres_ok : ExtValOk N (some (List.range m)) :=
            ⟨by simp; exact hmN, fun x hx => lt_of_lt_of_le (List.mem_range.mp hx) hmN⟩
          exact htriv_t0 (some (List.range m))
            (by simp [extendResiduesFuel, hm0, hm_eq1, hP0all]) hres_ok
            (by simp [extStep, hm0, hm_eq1, hP0all])
        · by_cases hQ0all : Q₀.all (· == 0)
          · have hded_ok : ExtValOk N (if pins.dedup.length ≤ 1 then
                some (if pins.dedup.isEmpty then [0] else pins.dedup) else none) := by
              split_ifs with h1 h2
              · dsimp [ExtValOk]; exact ⟨by omega, fun x hx => by simp at hx; omega⟩
              · dsimp [ExtValOk]; exact ⟨by omega, fun x hx => lt_of_lt_of_le (hpinsLt x (List.mem_dedup.mp hx)) hmN⟩
              · trivial
            refine htriv_t0 _ (by simp [extendResiduesFuel, hm0, hm_eq1, hP0all, hQ0all]) hded_ok ?_
            simp [extStep, hm0, hm_eq1, hP0all, hQ0all]
            split_ifs <;> rfl
          · by_cases h1P : 1 ∈ P₀
            · set r := (Q₀.filter (· != 0)).foldl min m
              by_cases hrc : 2 ≤ r ∧ r < m ∧ m % r = 0
              · have ⟨hr2, hr_lt, hmod⟩ := hrc
                have hmr : r * (m / r) = m := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod)
                set m' := m / r
                have hm'_pos : 1 ≤ m' := by
                  rcases Nat.eq_zero_or_pos m' with h0 | hpos
                  · rw [h0, mul_zero] at hmr; omega
                  · exact hpos
                have hm'_lt : m' < m := Nat.div_lt_self (by omega) (by omega)
                have hm4 : 4 ≤ m := by
                  have hm'2 : 2 ≤ m' := by
                    by_contra hlt
                    have : m' = 1 := by omega
                    rw [this, mul_one] at hmr; omega
                  rw [← hmr]; exact Nat.mul_le_mul hr2 hm'2
                have hm'_half : 2 * m' ≤ m := by rw [← hmr]; exact Nat.mul_le_mul_right m' hr2
                set P₀' := (P₀.filter (fun i => i % r == 0)).map (· / r)
                set Q₀' := Q₀.map (· / r)
                have hP₀'len : P₀'.length ≤ P_len :=
                  le_trans (by simp [P₀']; exact List.length_filter_le _ _) hPlen
                have hQ₀'len : Q₀'.length ≤ Q_len := by simp [Q₀']; exact hQlen
                have hP₀'B : ∀ x ∈ P₀', x ≤ N := fun x hx => by
                  rcases List.mem_map.mp hx with ⟨a, ha, rfl⟩
                  rw [List.mem_filter] at ha
                  exact le_trans (Nat.div_le_self _ _) (hPB a ha.1)
                have hQ₀'B : ∀ x ∈ Q₀', x ≤ N := fun x hx => by
                  rcases List.mem_map.mp hx with ⟨a, ha, rfl⟩
                  exact le_trans (Nat.div_le_self _ _) (hQB a ha)
                have hsub_run : ∀ (s₀ : ℕ) (pins' : List ℕ),
                    s₀ < r → pins'.length ≤ K_len → (∀ q ∈ pins', q < m') →
                    extStep (ExtFrame.eval (fuel' + 1) m P₀ Q₀ pins :: rest, vs) =
                      (ExtFrame.eval fuel' m' P₀' Q₀' pins' :: ExtFrame.mapMul r s₀ :: rest, vs) →
                    ∃ steps ≤ 16 * m - 6,
                      extStep^[steps] (ExtFrame.eval (fuel' + 1) m P₀ Q₀ pins :: rest, vs) =
                        (rest, (extendResiduesFuel fuel' m' P₀' Q₀' pins').map
                          (List.map (fun k => s₀ + r * k)) :: vs) ∧
                      ExtValOk N ((extendResiduesFuel fuel' m' P₀' Q₀' pins').map
                        (List.map (fun k => s₀ + r * k))) ∧
                      (∀ t ≤ steps, let st := extStep^[t] (ExtFrame.eval (fuel' + 1) m P₀ Q₀ pins :: rest, vs);
                        st.1.length ≤ 3 * m + rest.length ∧ st.2.length ≤ 2 * m + vs.length ∧
                        (∀ f ∈ st.1, ExtFrameOk N P_len Q_len K_len f) ∧ (∀ v ∈ st.2, ExtValOk N v)) := by
                  intro s₀ pins' hs₀ hpins'Len hpins'Lt hstep1
                  have hfr' : ExtFrameOk N P_len Q_len K_len (ExtFrame.eval fuel' m' P₀' Q₀' pins') :=
                    ⟨by omega, hm'_pos, by omega, hP₀'len, hQ₀'len, hpins'Len, hP₀'B, hQ₀'B, hpins'Lt⟩
                  have hmap_ok : ExtFrameOk N P_len Q_len K_len (ExtFrame.mapMul r s₀) :=
                    ⟨by omega, by omega⟩
                  have hrest' : ∀ f ∈ ExtFrame.mapMul r s₀ :: rest, ExtFrameOk N P_len Q_len K_len f := by
                    intro f hf
                    rcases List.mem_cons.mp hf with rfl | hf
                    · exact hmap_ok
                    · exact hrest f hf
                  obtain ⟨steps₁, hsteps₁_le, hrun₁, _, hinv₁⟩ :=
                    ih m' hm'_lt fuel' P₀' Q₀' pins' (ExtFrame.mapMul r s₀ :: rest) vs N P_len Q_len K_len
                      hfr' hrest' hvs
                  set out := (extendResiduesFuel fuel' m' P₀' Q₀' pins').map
                    (List.map (fun k => s₀ + r * k))
                  have hout_ok : ExtValOk N out := by
                    cases hrec : extendResiduesFuel fuel' m' P₀' Q₀' pins' with
                    | none => simp [out, hrec, ExtValOk]
                    | some Rs =>
                      simp only [out, hrec, Option.map_some, ExtValOk, List.length_map]
                      obtain ⟨hRlen, hRlt⟩ := extendResiduesFuel_bounds fuel' m' P₀' Q₀' pins' Rs
                        hm'_pos hpins'Lt hrec
                      refine ⟨by omega, fun y hy => ?_⟩
                      rcases List.mem_map.mp hy with ⟨k, hk, rfl⟩
                      have hklt := hRlt k hk
                      have hmul : r * (k + 1) ≤ r * m' := Nat.mul_le_mul_left r hklt
                      rw [Nat.mul_add, Nat.mul_one, hmr] at hmul
                      omega
                  refine ⟨1 + steps₁ + 1, by omega, ?_, hout_ok, fun t ht => ?_⟩
                  · rw [add_assoc, Function.iterate_add_apply, Function.iterate_one]
                    rw [Function.iterate_add_apply, Function.iterate_one, hstep1, hrun₁]
                    simp [extStep, out]
                  · rcases Nat.eq_zero_or_pos t with rfl | ht1
                    · refine ⟨by simp; omega, by simp, ?_, hvs⟩
                      intro f hf
                      rcases List.mem_cons.mp hf with rfl | hf
                      · exact ⟨hfuelN, hm1, hmN, hPlen, hQlen, hpinsLen, hPB, hQB, hpinsLt⟩
                      · exact hrest f hf
                    · by_cases ht_last : t = 1 + steps₁ + 1
                      · subst ht_last
                        have hdone : extStep^[1 + steps₁ + 1] (ExtFrame.eval (fuel' + 1) m P₀ Q₀ pins :: rest, vs) =
                            (rest, out :: vs) := by
                          rw [add_assoc, Function.iterate_add_apply, Function.iterate_one]
                          rw [Function.iterate_add_apply, Function.iterate_one, hstep1, hrun₁]
                          simp [extStep, out]
                        rw [hdone]
                        refine ⟨by simp, by simp; omega, hrest, fun v hv => ?_⟩
                        rcases List.mem_cons.mp hv with rfl | hv
                        · exact hout_ok
                        · exact hvs v hv
                      · have ht_mid : t - 1 ≤ steps₁ := by omega
                        have heq : extStep^[t] (ExtFrame.eval (fuel' + 1) m P₀ Q₀ pins :: rest, vs) =
                            extStep^[t - 1] (ExtFrame.eval fuel' m' P₀' Q₀' pins' ::
                              ExtFrame.mapMul r s₀ :: rest, vs) := by
                          have : t = (t - 1) + 1 := by omega
                          conv_lhs => rw [this, Function.iterate_add_apply, Function.iterate_one, hstep1]
                        rw [heq]
                        obtain ⟨h1, h2, h3, h4⟩ := hinv₁ (t - 1) ht_mid
                        simp only [List.length_cons] at h1
                        exact ⟨by omega, by omega, h3, h4⟩
                cases hpins_case : pins with
                | nil =>
                  have hstep1 : extStep (ExtFrame.eval (fuel' + 1) m P₀ Q₀ [] :: rest, vs) =
                      (ExtFrame.eval fuel' m' P₀' Q₀' [] :: ExtFrame.mapMul r 0 :: rest, vs) := by
                    simp [extStep, hm0, hm_eq1, hP0all, hQ0all, h1P, r, hrc, P₀', Q₀', m']
                  have hrun := hsub_run 0 [] (by omega) (by simp) (fun _ hp => by simp at hp)
                    (by simpa [hpins_case] using hstep1)
                  simpa [hpins_case, extendResiduesFuel, hm0, hm_eq1, hP0all, hQ0all, h1P, r, hrc, P₀', Q₀', m']
                    using hrun
                | cons p₀ ps =>
                  by_cases hall : (p₀ :: ps).all (fun p => p % r == p₀ % r)
                  · have hstep1 : extStep (ExtFrame.eval (fuel' + 1) m P₀ Q₀ (p₀ :: ps) :: rest, vs) =
                        (ExtFrame.eval fuel' m' P₀' Q₀' (((p₀ :: ps).map (· / r)).dedup) ::
                          ExtFrame.mapMul r (p₀ % r) :: rest, vs) := by
                      simp [extStep, hm0, hm_eq1, hP0all, hQ0all, h1P, r, hrc, hall, P₀', Q₀', m']
                    have hpins'Len : (((p₀ :: ps).map (· / r)).dedup).length ≤ K_len := by
                      refine le_trans (List.Sublist.length_le (List.dedup_sublist _)) ?_
                      simpa [hpins_case] using hpinsLen
                    have hpins'Lt : ∀ q ∈ (((p₀ :: ps).map (· / r)).dedup), q < m' := by
                      intro q hq
                      rw [List.mem_dedup, List.mem_map] at hq
                      rcases hq with ⟨p, hp, rfl⟩
                      have hp_lt : p < r * m' := by rw [hmr]; exact hpinsLt p (hpins_case ▸ hp)
                      exact Nat.div_lt_of_lt_mul hp_lt
                    have hrun := hsub_run (p₀ % r) (((p₀ :: ps).map (· / r)).dedup)
                      (Nat.mod_lt p₀ (by omega)) hpins'Len hpins'Lt
                      (by simpa [hpins_case] using hstep1)
                    simpa [hpins_case, extendResiduesFuel, hm0, hm_eq1, hP0all, hQ0all, h1P, r, hrc, hall, P₀', Q₀', m']
                      using hrun
                  · simpa [hpins_case] using htriv_t0 none
                      (by simp [extendResiduesFuel, hm0, hm_eq1, hP0all, hQ0all, h1P, r, hrc, hpins_case, hall])
                      trivial
                      (by simp [extStep, hm0, hm_eq1, hP0all, hQ0all, h1P, r, hrc, hpins_case, hall])
              · exact htriv_t0 none
                  (by simp [extendResiduesFuel, hm0, hm_eq1, hP0all, hQ0all, h1P, r, hrc])
                  trivial
                  (by simp [extStep, hm0, hm_eq1, hP0all, hQ0all, h1P, r, hrc])
            · set r := (P₀.filter (· != 0)).foldl min m
              by_cases hrc : 2 ≤ r ∧ r < m ∧ m % r = 0
              · have ⟨hr2, hr_lt, hmod⟩ := hrc
                have hmr : r * (m / r) = m := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod)
                set m' := m / r
                have hm'_pos : 1 ≤ m' := by
                  rcases Nat.eq_zero_or_pos m' with h0 | hpos
                  · rw [h0, mul_zero] at hmr; omega
                  · exact hpos
                have hm'_lt : m' < m := Nat.div_lt_self (by omega) (by omega)
                have hm4 : 4 ≤ m := by
                  have hm'2 : 2 ≤ m' := by
                    by_contra hlt
                    have : m' = 1 := by omega
                    rw [this, mul_one] at hmr; omega
                  rw [← hmr]; exact Nat.mul_le_mul hr2 hm'2
                set P₀' := P₀.map (· / r)
                set Q₀' := (Q₀.filter (fun j => j % r == 0)).map (· / r)
                have hP₀'len : P₀'.length ≤ P_len := by simp [P₀']; exact hPlen
                have hQ₀'len : Q₀'.length ≤ Q_len :=
                  le_trans (by simp [Q₀']; exact List.length_filter_le _ _) hQlen
                have hP₀'B : ∀ x ∈ P₀', x ≤ N := fun x hx => by
                  rcases List.mem_map.mp hx with ⟨a, ha, rfl⟩
                  exact le_trans (Nat.div_le_self _ _) (hPB a ha)
                have hQ₀'B : ∀ x ∈ Q₀', x ≤ N := fun x hx => by
                  rcases List.mem_map.mp hx with ⟨a, ha, rfl⟩
                  rw [List.mem_filter] at ha
                  exact le_trans (Nat.div_le_self _ _) (hQB a ha.1)
                have hpins_rm : ∀ x ∈ pins, x < r * m' := by rw [hmr]; exact hpinsLt
                have hslice_loop : ∀ (rem : ℕ) (acc : Option (List ℕ)),
                    rem ≤ r →
                    (∀ ys, acc = some ys → ys.length ≤ (r - rem) * m' ∧ ∀ y ∈ ys, y < m) →
                    ∃ steps ≤ 1 + rem * (16 * m' - 4),
                      extStep^[steps]
                        (ExtFrame.sliceLoop fuel' m' r rem P₀' Q₀' pins :: rest, acc :: vs) =
                        (rest,
                          combineSlicesOpt
                            (extendSlices r pins (extendResiduesFuel fuel' m' P₀' Q₀') (List.range rem))
                            acc :: vs) ∧
                      ExtValOk N
                        (combineSlicesOpt
                          (extendSlices r pins (extendResiduesFuel fuel' m' P₀' Q₀') (List.range rem))
                          acc) ∧
                      (∀ t ≤ steps,
                        let st := extStep^[t]
                          (ExtFrame.sliceLoop fuel' m' r rem P₀' Q₀' pins :: rest, acc :: vs)
                        st.1.length ≤ 3 * m' + 2 + rest.length ∧
                        st.2.length ≤ 2 * m' + 1 + vs.length ∧
                        (∀ f ∈ st.1, ExtFrameOk N P_len Q_len K_len f) ∧
                        (∀ v ∈ st.2, ExtValOk N v)) := by
                  intro rem
                  induction rem with
                  | zero =>
                    intro acc hrem hacc
                    have hacc_ok : ExtValOk N acc := by
                      cases acc with
                      | none => trivial
                      | some ys =>
                        obtain ⟨hyl, hylt⟩ := hacc ys rfl
                        refine ⟨le_trans hyl (le_trans ?_ hmN), fun y hy => lt_of_lt_of_le (hylt y hy) hmN⟩
                        rw [Nat.sub_zero, hmr]
                    refine ⟨1, by omega, ?_, ?_, fun t ht => ?_⟩
                    · simp [extStep, extendSlices]
                      cases acc <;> simp [combineSlicesOpt]
                    · simp [extendSlices]
                      cases acc with
                      | none => trivial
                      | some ys => exact hacc_ok
                    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ht with rfl | rfl
                      · refine ⟨by simp, by simp, ?_, ?_⟩
                        · intro f hf
                          rcases List.mem_cons.mp hf with rfl | hf
                          · exact ⟨by omega, hm'_pos, by omega, hr2, by omega, by omega, by rw [mul_comm, hmr]; exact hmN,
                              hP₀'len, hQ₀'len, hpinsLen, hP₀'B, hQ₀'B, hpins_rm⟩
                          · exact hrest f hf
                        · intro v hv
                          rcases List.mem_cons.mp hv with rfl | hv
                          · exact hacc_ok
                          · exact hvs v hv
                      · simp only [Function.iterate_one, extStep]
                        refine ⟨by simp, by simp, hrest, ?_⟩
                        intro v hv
                        rcases List.mem_cons.mp hv with rfl | hv
                        · exact hacc_ok
                        · exact hvs v hv
                  | succ s ihs =>
                    intro acc hrem hacc
                    set slicePins := (pins.filter (fun p => p % r == s)).map (· / r)
                    have hslicePins_len : slicePins.length ≤ K_len :=
                      le_trans (by simp [slicePins]; exact List.length_filter_le _ _) hpinsLen
                    have hslicePins_lt : ∀ q ∈ slicePins, q < m' := by
                      intro q hq
                      rw [List.mem_map] at hq
                      rcases hq with ⟨p, hp, rfl⟩
                      rw [List.mem_filter] at hp
                      exact Nat.div_lt_of_lt_mul (hpins_rm p hp.1)
                    have hacc_ok : ExtValOk N acc := by
                      cases acc with
                      | none => trivial
                      | some ys =>
                        obtain ⟨hyl, hylt⟩ := hacc ys rfl
                        refine ⟨le_trans hyl (le_trans (Nat.mul_le_mul_right m' (by omega : r - (s + 1) ≤ r))
                          (by rw [hmr]; exact hmN)), fun y hy => lt_of_lt_of_le (hylt y hy) hmN⟩
                    have hstep1 :
                        extStep (ExtFrame.sliceLoop fuel' m' r (s + 1) P₀' Q₀' pins :: rest, acc :: vs) =
                          (ExtFrame.eval fuel' m' P₀' Q₀' slicePins ::
                            ExtFrame.sliceCombine r s ::
                            ExtFrame.sliceLoop fuel' m' r s P₀' Q₀' pins :: rest, acc :: vs) := by
                      simp [extStep, slicePins]
                    have hfr_eval : ExtFrameOk N P_len Q_len K_len (ExtFrame.eval fuel' m' P₀' Q₀' slicePins) :=
                      ⟨by omega, hm'_pos, by omega, hP₀'len, hQ₀'len, hslicePins_len, hP₀'B, hQ₀'B, hslicePins_lt⟩
                    have hfr_comb : ExtFrameOk N P_len Q_len K_len (ExtFrame.sliceCombine r s) :=
                      ⟨by omega, by omega⟩
                    have hfr_loop : ExtFrameOk N P_len Q_len K_len (ExtFrame.sliceLoop fuel' m' r s P₀' Q₀' pins) :=
                      ⟨by omega, hm'_pos, by omega, hr2, by omega, by omega, by rw [mul_comm, hmr]; exact hmN,
                        hP₀'len, hQ₀'len, hpinsLen, hP₀'B, hQ₀'B, hpins_rm⟩
                    have hrest_sub : ∀ f ∈ ExtFrame.sliceCombine r s ::
                        ExtFrame.sliceLoop fuel' m' r s P₀' Q₀' pins :: rest,
                        ExtFrameOk N P_len Q_len K_len f := by
                      intro f hf
                      rcases List.mem_cons.mp hf with rfl | hf
                      · exact hfr_comb
                      · rcases List.mem_cons.mp hf with rfl | hf
                        · exact hfr_loop
                        · exact hrest f hf
                    have hvs_sub : ∀ v ∈ acc :: vs, ExtValOk N v := by
                      intro v hv
                      rcases List.mem_cons.mp hv with rfl | hv
                      · exact hacc_ok
                      · exact hvs v hv
                    obtain ⟨steps_ev, hsteps_ev_le, hrun_ev, hval_ev, hinv_ev⟩ :=
                      ih m' hm'_lt fuel' P₀' Q₀' slicePins
                        (ExtFrame.sliceCombine r s :: ExtFrame.sliceLoop fuel' m' r s P₀' Q₀' pins :: rest)
                        (acc :: vs) N P_len Q_len K_len hfr_eval hrest_sub hvs_sub
                    set evRes := extendResiduesFuel fuel' m' P₀' Q₀' slicePins
                    set acc' := match evRes, acc with
                      | some Rs, some rs => some (Rs.map (fun k => s + r * k) ++ rs)
                      | _, _ => none
                    have hcomb_step :
                        extStep (ExtFrame.sliceCombine r s :: ExtFrame.sliceLoop fuel' m' r s P₀' Q₀' pins :: rest,
                          evRes :: acc :: vs) =
                        (ExtFrame.sliceLoop fuel' m' r s P₀' Q₀' pins :: rest, acc' :: vs) := by
                      cases hev : evRes <;> cases hacc : acc <;> simp [extStep, acc', hev, hacc]
                    have hacc'_bound : ∀ ys, acc' = some ys →
                        ys.length ≤ (r - s) * m' ∧ ∀ y ∈ ys, y < m := by
                      intro ys hys
                      cases hev : evRes with
                      | none => simp [acc', hev] at hys
                      | some Rs =>
                        cases hacc_eq : acc with
                        | none => simp [acc', hev, hacc_eq] at hys
                        | some rs =>
                          simp only [acc', hev, hacc_eq] at hys
                          injection hys with hys_eq
                          subst hys_eq
                          obtain ⟨hRlen, hRlt⟩ := extendResiduesFuel_bounds fuel' m' P₀' Q₀' slicePins Rs
                            hm'_pos hslicePins_lt hev
                          obtain ⟨hrs_len, hrs_lt⟩ := hacc rs hacc_eq
                          have hrs_eq : (r - s) * m' = m' + (r - (s + 1)) * m' := by
                            have : r - s = 1 + (r - (s + 1)) := by omega
                            rw [this, Nat.add_mul, Nat.one_mul]
                          constructor
                          · simp only [List.length_append, List.length_map]
                            rw [hrs_eq]
                            omega
                          · intro y hy
                            rcases List.mem_append.mp hy with hy | hy
                            · rcases List.mem_map.mp hy with ⟨k, hk, rfl⟩
                              have hklt := hRlt k hk
                              have hmul : r * (k + 1) ≤ r * m' := Nat.mul_le_mul_left r hklt
                              rw [Nat.mul_add, Nat.mul_one] at hmul
                              rw [← hmr]; omega
                            · exact hrs_lt y hy
                    obtain ⟨steps_rem, hsteps_rem_le, hrun_rem, hval_rem, hinv_rem⟩ :=
                      ihs acc' (by omega) hacc'_bound
                    have hmerge_res :
                        combineSlicesOpt
                            (extendSlices r pins (extendResiduesFuel fuel' m' P₀' Q₀') (List.range s)) acc' =
                        combineSlicesOpt
                            (extendSlices r pins (extendResiduesFuel fuel' m' P₀' Q₀') (List.range (s + 1))) acc := by
                      rw [List.range_succ, extendSlices_append]
                      have h1slice : extendSlices r pins (extendResiduesFuel fuel' m' P₀' Q₀') [s] =
                          evRes.map (List.map (fun k => s + r * k)) := by
                        simp only [extendSlices, evRes, slicePins]
                        cases extendResiduesFuel fuel' m' P₀' Q₀'
                            ((pins.filter (fun p => p % r == s)).map (· / r)) <;> simp
                      have hacc'_eq : acc' = combineSlicesOpt (evRes.map (List.map (fun k => s + r * k))) acc :=
                        acc'_match_eq evRes acc (fun k => s + r * k)
                      rw [h1slice, hacc'_eq, match_extendSlices_succ]
                    have htot_le : steps_rem + (1 + (steps_ev + 1)) ≤ 1 + (s + 1) * (16 * m' - 4) := by
                      have h16 : 2 ≤ 16 * m' - 4 := by omega
                      have hmul : (s + 1) * (16 * m' - 4) = s * (16 * m' - 4) + (16 * m' - 4) := by
                        rw [Nat.add_one_mul]
                      omega
                    refine ⟨steps_rem + (1 + (steps_ev + 1)), htot_le, ?_, ?_, fun t ht => ?_⟩
                    · rw [Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_one]
                      rw [Function.iterate_add_apply, Function.iterate_one, hstep1, hrun_ev, hcomb_step,
                        hrun_rem, hmerge_res]
                    · rw [← hmerge_res]; exact hval_rem
                    · by_cases ht0 : t = 0
                      · subst ht0
                        refine ⟨by simp, by simp, ?_, ?_⟩
                        · intro f hf
                          rcases List.mem_cons.mp hf with rfl | hf
                          · exact ⟨by omega, hm'_pos, by omega, hr2, by omega, by omega, by rw [mul_comm, hmr]; exact hmN,
                              hP₀'len, hQ₀'len, hpinsLen, hP₀'B, hQ₀'B, hpins_rm⟩
                          · exact hrest f hf
                        · intro v hv
                          rcases List.mem_cons.mp hv with rfl | hv
                          · exact hacc_ok
                          · exact hvs v hv
                      · by_cases ht_ev : t ≤ 1 + steps_ev
                        · have ht' : t - 1 ≤ steps_ev := by omega
                          have heq : extStep^[t]
                              (ExtFrame.sliceLoop fuel' m' r (s + 1) P₀' Q₀' pins :: rest, acc :: vs) =
                              extStep^[t - 1]
                                (ExtFrame.eval fuel' m' P₀' Q₀' slicePins ::
                                  ExtFrame.sliceCombine r s ::
                                  ExtFrame.sliceLoop fuel' m' r s P₀' Q₀' pins :: rest, acc :: vs) := by
                            have ht1 : t = (t - 1) + 1 := by omega
                            nth_rw 1 [ht1]
                            rw [Function.iterate_add_apply, Function.iterate_one, hstep1]
                          rw [heq]
                          obtain ⟨h1, h2, h3, h4⟩ := hinv_ev (t - 1) ht'
                          simp only [List.length_cons] at h1 h2
                          exact ⟨by omega, by omega, h3, h4⟩
                        · have ht_rem : t - (1 + steps_ev + 1) ≤ steps_rem := by omega
                          have heq : extStep^[t]
                              (ExtFrame.sliceLoop fuel' m' r (s + 1) P₀' Q₀' pins :: rest, acc :: vs) =
                              extStep^[t - (1 + steps_ev + 1)]
                                (ExtFrame.sliceLoop fuel' m' r s P₀' Q₀' pins :: rest, acc' :: vs) := by
                            have htdecomp : t = (t - (1 + steps_ev + 1)) + (1 + (steps_ev + 1)) := by omega
                            nth_rw 1 [htdecomp]
                            rw [Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_one,
                              Function.iterate_add_apply, Function.iterate_one, hstep1, hrun_ev, hcomb_step]
                          rw [heq]
                          exact hinv_rem (t - (1 + steps_ev + 1)) ht_rem
                have hstep1 :
                    extStep (ExtFrame.eval (fuel' + 1) m P₀ Q₀ pins :: rest, vs) =
                      (ExtFrame.sliceLoop fuel' m' r r P₀' Q₀' pins :: rest, some [] :: vs) := by
                  simp [extStep, hm0, hm_eq1, hP0all, hQ0all, h1P, r, hrc, P₀', Q₀', m']
                obtain ⟨steps_sl, hsteps_sl_le, hrun_sl, hval_sl, hinv_sl⟩ :=
                  hslice_loop r (some []) le_rfl (fun ys hys => by
                    injection hys with hys0; subst hys0; simp)
                have heval_eq : extendResiduesFuel (fuel' + 1) m P₀ Q₀ pins =
                    combineSlicesOpt
                      (extendSlices r pins (extendResiduesFuel fuel' m' P₀' Q₀') (List.range r)) (some []) := by
                  simp [extendResiduesFuel, hm0, hm_eq1, hP0all, hQ0all, h1P, r, hrc, P₀', Q₀', m']
                have htot_le : steps_sl + 1 ≤ 16 * m - 6 := by
                  have hmul_eq : r * (16 * m' - 4) = 16 * m - 4 * r := by
                    have h4 : 4 ≤ 16 * m' := by omega
                    rw [Nat.mul_sub_left_distrib, Nat.mul_left_comm r 16 m', hmr, Nat.mul_comm r 4]
                  omega
                refine ⟨steps_sl + 1, htot_le, ?_, ?_, fun t ht => ?_⟩
                · rw [Function.iterate_add_apply, Function.iterate_one, hstep1, hrun_sl, heval_eq]
                · rw [heval_eq]; exact hval_sl
                · rcases Nat.eq_zero_or_pos t with rfl | ht1
                  · refine ⟨by simp; omega, by simp, ?_, hvs⟩
                    intro f hf
                    rcases List.mem_cons.mp hf with rfl | hf
                    · exact ⟨hfuelN, hm1, hmN, hPlen, hQlen, hpinsLen, hPB, hQB, hpinsLt⟩
                    · exact hrest f hf
                  · have ht' : t - 1 ≤ steps_sl := by omega
                    have heq : extStep^[t] (ExtFrame.eval (fuel' + 1) m P₀ Q₀ pins :: rest, vs) =
                        extStep^[t - 1]
                          (ExtFrame.sliceLoop fuel' m' r r P₀' Q₀' pins :: rest, some [] :: vs) := by
                      have ht_eq : t = (t - 1) + 1 := by omega
                      nth_rw 1 [ht_eq]
                      rw [Function.iterate_add_apply, Function.iterate_one, hstep1]
                    rw [heq]
                    obtain ⟨h1, h2, h3, h4⟩ := hinv_sl (t - 1) ht'
                    have hm'_half : 2 * m' ≤ m := by rw [← hmr]; exact Nat.mul_le_mul_right m' hr2
                    exact ⟨by omega, by omega, h3, h4⟩
              · exact htriv_t0 none
                  (by simp [extendResiduesFuel, hm0, hm_eq1, hP0all, hQ0all, h1P, r, hrc])
                  trivial
                  (by simp [extStep, hm0, hm_eq1, hP0all, hQ0all, h1P, r, hrc])

/-! ### Polynomial-time TM2 `extendResidues` and `extendComplement` -/

noncomputable def tm2ExtStepMapMul (q : List Bool) : List Bool :=
  let uBound := pairFst q
  let head := pairFst (pairSnd q)
  let rest := pairFst (pairSnd (pairSnd q))
  let vs := pairSnd (pairSnd (pairSnd q))
  let rBits := pairFst (pairSnd head)
  let s0Bits := pairSnd (pairSnd head)
  let v := listHead vs
  let vs' := listTail vs
  let v' :=
    if tm2NatEq (pairFst v) [true] then
      let mapped := listMapWithEnv
        (fun p => natAdd (pairFst (pairFst p)) (natMul (pairSnd (pairFst p)) (pairSnd p)))
        (encodePair (encodePair s0Bits rBits) (pairSnd v))
      encodePair [true] mapped
    else encodePair [] []
  encodePair uBound (encodePair rest (listCons v' vs'))

private lemma isPolyTimeFn_tm2ExtStepMapMul : IsPolyTimeFn tm2ExtStepMapMul := by
  have huB := IsPolyTimeFn.fst
  have hhead := IsPolyTimeFn.snd.comp IsPolyTimeFn.fst
  have hrest := (IsPolyTimeFn.snd.comp IsPolyTimeFn.snd).comp IsPolyTimeFn.fst
  have hvs := (IsPolyTimeFn.snd.comp IsPolyTimeFn.snd).comp IsPolyTimeFn.snd
  have hr := (hhead.comp IsPolyTimeFn.snd).comp IsPolyTimeFn.fst
  have hs0 := (hhead.comp IsPolyTimeFn.snd).comp IsPolyTimeFn.snd
  have hv := hvs.listHead
  have hvs' := hvs.listTail
  have hmulAdd : IsPolyTimeFn (fun p =>
      natAdd (pairFst (pairFst p)) (natMul (pairSnd (pairFst p)) (pairSnd p))) := by
    have h := (IsPolyTimeFn.fst.comp IsPolyTimeFn.fst).natAdd
      ((IsPolyTimeFn.fst.comp IsPolyTimeFn.snd).natMul IsPolyTimeFn.snd)
    convert h using 2; simp [natAdd, natMul]
  have hmap := ((hs0.pair hr).pair (hv.comp IsPolyTimeFn.snd)).comp (IsPolyTimeFn.listMapWithEnv hmulAdd)
  have hv' := IsPolyTimeFn.ite
    (IsPolyTimeFn.tm2NatEq (hv.comp IsPolyTimeFn.fst) (IsPolyTimeFn.const [true]))
    ((IsPolyTimeFn.const [true]).pair hmap)
    (IsPolyTimeFn.const (encodePair [] []))
  exact huB.pair (hrest.pair (hv'.listCons hvs'))

noncomputable def tm2ExtStepSliceCombine (q : List Bool) : List Bool :=
  let uBound := pairFst q
  let head := pairFst (pairSnd q)
  let rest := pairFst (pairSnd (pairSnd q))
  let vs := pairSnd (pairSnd (pairSnd q))
  let rBits := pairFst (pairSnd head)
  let sBits := pairSnd (pairSnd head)
  let v := listHead vs
  let acc := listHead (listTail vs)
  let vs'' := listTail (listTail vs)
  let v' :=
    if tm2NatEq (pairFst v) [true] && tm2NatEq (pairFst acc) [true] then
      let mapped := listMapWithEnv
        (fun p => natAdd (pairFst (pairFst p)) (natMul (pairSnd (pairFst p)) (pairSnd p)))
        (encodePair (encodePair sBits rBits) (pairSnd v))
      encodePair [true] (listAppend mapped (pairSnd acc))
    else encodePair [] []
  encodePair uBound (encodePair rest (listCons v' vs''))

private lemma isPolyTimeFn_tm2ExtStepSliceCombine : IsPolyTimeFn tm2ExtStepSliceCombine := by
  have huB := IsPolyTimeFn.fst
  have hhead := IsPolyTimeFn.snd.comp IsPolyTimeFn.fst
  have hrest := (IsPolyTimeFn.snd.comp IsPolyTimeFn.snd).comp IsPolyTimeFn.fst
  have hvs := (IsPolyTimeFn.snd.comp IsPolyTimeFn.snd).comp IsPolyTimeFn.snd
  have hr := (hhead.comp IsPolyTimeFn.snd).comp IsPolyTimeFn.fst
  have hs := (hhead.comp IsPolyTimeFn.snd).comp IsPolyTimeFn.snd
  have hv := hvs.listHead
  have hacc := hvs.listTail.listHead
  have hvs'' := hvs.listTail.listTail
  have hmulAdd : IsPolyTimeFn (fun p =>
      natAdd (pairFst (pairFst p)) (natMul (pairSnd (pairFst p)) (pairSnd p))) := by
    have h := (IsPolyTimeFn.fst.comp IsPolyTimeFn.fst).natAdd
      ((IsPolyTimeFn.fst.comp IsPolyTimeFn.snd).natMul IsPolyTimeFn.snd)
    convert h using 2; simp [natAdd, natMul]
  have hmap := ((hs.pair hr).pair (hv.comp IsPolyTimeFn.snd)).comp (IsPolyTimeFn.listMapWithEnv hmulAdd)
  have hcond := IsPolyTimeFn.boolAnd
    (IsPolyTimeFn.tm2NatEq (hv.comp IsPolyTimeFn.fst) (IsPolyTimeFn.const [true]))
    (IsPolyTimeFn.tm2NatEq (hacc.comp IsPolyTimeFn.fst) (IsPolyTimeFn.const [true]))
  have hv' := IsPolyTimeFn.ite hcond
    ((IsPolyTimeFn.const [true]).pair (hmap.listAppend (hacc.comp IsPolyTimeFn.snd)))
    (IsPolyTimeFn.const (encodePair [] []))
  exact huB.pair (hrest.pair (hv'.listCons hvs''))

noncomputable def tm2ExtStepSliceLoop (q : List Bool) : List Bool :=
  let uBound := pairFst q
  let head := pairFst (pairSnd q)
  let rest := pairFst (pairSnd (pairSnd q))
  let vs := pairSnd (pairSnd (pairSnd q))
  let pay := pairSnd head
  let fuelBits := pairFst pay
  let mBits := pairFst (pairSnd pay)
  let rBits := pairFst (pairSnd (pairSnd pay))
  let remBits := pairFst (pairSnd (pairSnd (pairSnd pay)))
  let P0Bits := pairFst (pairSnd (pairSnd (pairSnd (pairSnd pay))))
  let Q0Bits := pairFst (pairSnd (pairSnd (pairSnd (pairSnd (pairSnd pay)))))
  let pinsBits := pairSnd (pairSnd (pairSnd (pairSnd (pairSnd (pairSnd pay)))))
  if remBits.isEmpty then
    encodePair uBound (encodePair rest vs)
  else
    let sBits := natSubWithBound uBound remBits [true]
    let filtEnv := encodePair (encodePair uBound rBits) sBits
    let filtered := listFilterWithEnv
      (fun p => tm2NatEq (natModWithBound (pairFst (pairFst (pairFst p))) (pairSnd p)
        (pairSnd (pairFst (pairFst p)))) (pairSnd (pairFst p)))
      (encodePair filtEnv pinsBits)
    let slicePins := listMapWithEnv
      (fun p => natDivWithBound (pairFst (pairFst p)) (pairSnd p) (pairSnd (pairFst p)))
      (encodePair (encodePair uBound rBits) filtered)
    let fEval := encodePair [] (encodePair fuelBits (encodePair mBits
      (encodePair P0Bits (encodePair Q0Bits slicePins))))
    let fComb := encodePair [true, true] (encodePair rBits sBits)
    let fNext := encodePair [false, true] (encodePair fuelBits (encodePair mBits
      (encodePair rBits (encodePair sBits (encodePair P0Bits (encodePair Q0Bits pinsBits))))))
    encodePair uBound (encodePair (listCons fEval (listCons fComb (listCons fNext rest))) vs)

private lemma isPolyTimeFn_tm2ExtStepSliceLoop : IsPolyTimeFn tm2ExtStepSliceLoop := by
  have huB := IsPolyTimeFn.fst
  have hpay := (IsPolyTimeFn.snd.comp IsPolyTimeFn.fst).comp IsPolyTimeFn.snd
  have hrest := (IsPolyTimeFn.snd.comp IsPolyTimeFn.snd).comp IsPolyTimeFn.fst
  have hvs := (IsPolyTimeFn.snd.comp IsPolyTimeFn.snd).comp IsPolyTimeFn.snd
  have hfuel := hpay.comp IsPolyTimeFn.fst
  have hm := (hpay.comp IsPolyTimeFn.snd).comp IsPolyTimeFn.fst
  have hr := ((hpay.comp IsPolyTimeFn.snd).comp IsPolyTimeFn.snd).comp IsPolyTimeFn.fst
  have hrem := (((hpay.comp IsPolyTimeFn.snd).comp IsPolyTimeFn.snd).comp IsPolyTimeFn.snd).comp IsPolyTimeFn.fst
  have hP0 := ((((hpay.comp IsPolyTimeFn.snd).comp IsPolyTimeFn.snd).comp IsPolyTimeFn.snd).comp IsPolyTimeFn.snd).comp IsPolyTimeFn.fst
  have hQ0 := (((((hpay.comp IsPolyTimeFn.snd).comp IsPolyTimeFn.snd).comp IsPolyTimeFn.snd).comp IsPolyTimeFn.snd).comp IsPolyTimeFn.snd).comp IsPolyTimeFn.fst
  have hpins := (((((hpay.comp IsPolyTimeFn.snd).comp IsPolyTimeFn.snd).comp IsPolyTimeFn.snd).comp IsPolyTimeFn.snd).comp IsPolyTimeFn.snd).comp IsPolyTimeFn.snd
  have hs := IsPolyTimeFn.natSubWithBound huB hrem (IsPolyTimeFn.const [true])
  have hFiltPred : IsPolyTimeFn (fun p =>
      [tm2NatEq (natModWithBound (pairFst (pairFst (pairFst p))) (pairSnd p)
        (pairSnd (pairFst (pairFst p)))) (pairSnd (pairFst p))]) :=
    IsPolyTimeFn.tm2NatEq
      (IsPolyTimeFn.natModWithBound
        ((IsPolyTimeFn.fst.comp IsPolyTimeFn.fst).comp IsPolyTimeFn.fst)
        IsPolyTimeFn.snd
        ((IsPolyTimeFn.fst.comp IsPolyTimeFn.fst).comp IsPolyTimeFn.snd))
      (IsPolyTimeFn.fst.comp IsPolyTimeFn.snd)
  have hDivMap : IsPolyTimeFn (fun p =>
      natDivWithBound (pairFst (pairFst p)) (pairSnd p) (pairSnd (pairFst p))) :=
    IsPolyTimeFn.natDivWithBound (IsPolyTimeFn.fst.comp IsPolyTimeFn.fst)
      IsPolyTimeFn.snd (IsPolyTimeFn.fst.comp IsPolyTimeFn.snd)
  have hFiltered := (((huB.pair hr).pair hs).pair hpins).comp (IsPolyTimeFn.listFilterWithEnv hFiltPred)
  have hSlicePins := ((huB.pair hr).pair hFiltered).comp (IsPolyTimeFn.listMapWithEnv hDivMap)
  have hfEval := (IsPolyTimeFn.const []).pair (hfuel.pair (hm.pair (hP0.pair (hQ0.pair hSlicePins))))
  have hfComb := (IsPolyTimeFn.const [true, true]).pair (hr.pair hs)
  have hfNext := (IsPolyTimeFn.const [false, true]).pair
    (hfuel.pair (hm.pair (hr.pair (hs.pair (hP0.pair (hQ0.pair hpins))))))
  exact IsPolyTimeFn.ite hrem.isEmpty
    (huB.pair (hrest.pair hvs))
    (huB.pair ((hfEval.listCons (hfComb.listCons (hfNext.listCons hrest))).pair hvs))

noncomputable def tm2ExtEvalOneInP0 (q : List Bool) : List Bool :=
  let uBound := pairFst q
  let pay := pairFst (pairSnd q)
  let rest := pairFst (pairSnd (pairSnd q))
  let vs := pairSnd (pairSnd (pairSnd q))
  let fuelBits := pairFst pay
  let nBits := pairFst (pairSnd pay)
  let P0Bits := pairFst (pairSnd (pairSnd pay))
  let Q0Bits := pairFst (pairSnd (pairSnd (pairSnd pay)))
  let pinsBits := pairSnd (pairSnd (pairSnd (pairSnd pay)))
  let rBits := listFoldMinNat (listFilter (fun x => !x.isEmpty) Q0Bits) nBits
  let condR := decide (2 ≤ bitsToNat rBits) && !(decide (bitsToNat nBits ≤ bitsToNat rBits)) &&
    (natModWithBound uBound nBits rBits).isEmpty
  if !condR then
    encodePair uBound (encodePair rest (listCons (encodePair [] []) vs))
  else
    let fuel' := natSubWithBound uBound fuelBits [true]
    let mBits := natDivWithBound uBound nBits rBits
    let P0Filt := listFilterWithEnv
      (fun p => (natModWithBound (pairFst (pairFst p)) (pairSnd p) (pairSnd (pairFst p))).isEmpty)
      (encodePair (encodePair uBound rBits) P0Bits)
    let divMap := fun p => natDivWithBound (pairFst (pairFst p)) (pairSnd p) (pairSnd (pairFst p))
    let P0' := listMapWithEnv divMap (encodePair (encodePair uBound rBits) P0Filt)
    let Q0' := listMapWithEnv divMap (encodePair (encodePair uBound rBits) Q0Bits)
    if pinsBits.isEmpty then
      let fEval := encodePair [] (encodePair fuel' (encodePair mBits (encodePair P0' (encodePair Q0' []))))
      let fMul := encodePair [true] (encodePair rBits [])
      encodePair uBound (encodePair (listCons fEval (listCons fMul rest)) vs)
    else
      let s0Bits := natModWithBound uBound (listHead pinsBits) rBits
      let allOk := listAllWithEnv
        (fun p => tm2NatEq (natModWithBound (pairFst (pairFst (pairFst p))) (pairSnd p)
          (pairSnd (pairFst (pairFst p)))) (pairSnd (pairFst p)))
        (encodePair (encodePair (encodePair uBound rBits) s0Bits) pinsBits)
      if allOk then
        let pins' := tm2ExactDedup (listMapWithEnv divMap (encodePair (encodePair uBound rBits) pinsBits))
        let fEval := encodePair [] (encodePair fuel' (encodePair mBits (encodePair P0' (encodePair Q0' pins'))))
        let fMul := encodePair [true] (encodePair rBits s0Bits)
        encodePair uBound (encodePair (listCons fEval (listCons fMul rest)) vs)
      else
        encodePair uBound (encodePair rest (listCons (encodePair [] []) vs))

private lemma isPolyTimeFn_tm2ExtEvalOneInP0 : IsPolyTimeFn tm2ExtEvalOneInP0 := by
  have huB := IsPolyTimeFn.fst
  have hpay := IsPolyTimeFn.snd.comp IsPolyTimeFn.fst
  have hrest := (IsPolyTimeFn.snd.comp IsPolyTimeFn.snd).comp IsPolyTimeFn.fst
  have hvs := (IsPolyTimeFn.snd.comp IsPolyTimeFn.snd).comp IsPolyTimeFn.snd
  have hfuel := hpay.comp IsPolyTimeFn.fst
  have hn := (hpay.comp IsPolyTimeFn.snd).comp IsPolyTimeFn.fst
  have hP0 := ((hpay.comp IsPolyTimeFn.snd).comp IsPolyTimeFn.snd).comp IsPolyTimeFn.fst
  have hQ0 := (((hpay.comp IsPolyTimeFn.snd).comp IsPolyTimeFn.snd).comp IsPolyTimeFn.snd).comp IsPolyTimeFn.fst
  have hpins := (((hpay.comp IsPolyTimeFn.snd).comp IsPolyTimeFn.snd).comp IsPolyTimeFn.snd).comp IsPolyTimeFn.snd
  have hr := IsPolyTimeFn.listFoldMinNat
    (hQ0.comp (IsPolyTimeFn.listFilter (IsPolyTimeFn.boolNot IsPolyTimeFn.id.isEmpty))) hn
  have hge2 : IsPolyTimeFn (fun q => [decide (2 ≤ bitsToNat
      (listFoldMinNat (listFilter (fun x => !x.isEmpty) (pairFst (pairSnd (pairSnd (pairSnd (pairFst (pairSnd q)))))))
        (pairFst (pairSnd (pairFst (pairSnd q))))))]) := by
    have h := (IsPolyTimeFn.const [false, true]).natLe hr
    convert h using 3; simp [bitsToNat]
  have hlt : IsPolyTimeFn (fun q => [!(decide (bitsToNat (pairFst (pairSnd (pairFst (pairSnd q)))) ≤
      bitsToNat (listFoldMinNat (listFilter (fun x => !x.isEmpty)
        (pairFst (pairSnd (pairSnd (pairSnd (pairFst (pairSnd q)))))))
        (pairFst (pairSnd (pairFst (pairSnd q)))))))]) :=
    IsPolyTimeFn.boolNot (hn.natLe hr)
  have hdvd := (IsPolyTimeFn.natModWithBound huB hn hr).isEmpty
  have hcondR := IsPolyTimeFn.boolAnd (IsPolyTimeFn.boolAnd hge2 hlt) hdvd
  have hfuel' := IsPolyTimeFn.natSubWithBound huB hfuel (IsPolyTimeFn.const [true])
  have hm := IsPolyTimeFn.natDivWithBound huB hn hr
  have hDiv0Pred : IsPolyTimeFn (fun p =>
      [(natModWithBound (pairFst (pairFst p)) (pairSnd p) (pairSnd (pairFst p))).isEmpty]) :=
    (IsPolyTimeFn.natModWithBound (IsPolyTimeFn.fst.comp IsPolyTimeFn.fst)
      IsPolyTimeFn.snd (IsPolyTimeFn.fst.comp IsPolyTimeFn.snd)).isEmpty
  have hDivMap : IsPolyTimeFn (fun p =>
      natDivWithBound (pairFst (pairFst p)) (pairSnd p) (pairSnd (pairFst p))) :=
    IsPolyTimeFn.natDivWithBound (IsPolyTimeFn.fst.comp IsPolyTimeFn.fst)
      IsPolyTimeFn.snd (IsPolyTimeFn.fst.comp IsPolyTimeFn.snd)
  have hP0Filt := ((huB.pair hr).pair hP0).comp (IsPolyTimeFn.listFilterWithEnv hDiv0Pred)
  have hP0' := ((huB.pair hr).pair hP0Filt).comp (IsPolyTimeFn.listMapWithEnv hDivMap)
  have hQ0' := ((huB.pair hr).pair hQ0).comp (IsPolyTimeFn.listMapWithEnv hDivMap)
  have hNilBranch :=
    let fE := (IsPolyTimeFn.const []).pair (hfuel'.pair (hm.pair (hP0'.pair (hQ0'.pair (IsPolyTimeFn.const [])))))
    let fM := (IsPolyTimeFn.const [true]).pair (hr.pair (IsPolyTimeFn.const []))
    huB.pair ((fE.listCons (fM.listCons hrest)).pair hvs)
  have hs0 := IsPolyTimeFn.natModWithBound huB hpins.listHead hr
  have hAllPred : IsPolyTimeFn (fun p =>
      [tm2NatEq (natModWithBound (pairFst (pairFst (pairFst p))) (pairSnd p)
        (pairSnd (pairFst (pairFst p)))) (pairSnd (pairFst p))]) :=
    IsPolyTimeFn.tm2NatEq
      (IsPolyTimeFn.natModWithBound
        ((IsPolyTimeFn.fst.comp IsPolyTimeFn.fst).comp IsPolyTimeFn.fst)
        IsPolyTimeFn.snd
        ((IsPolyTimeFn.fst.comp IsPolyTimeFn.fst).comp IsPolyTimeFn.snd))
      (IsPolyTimeFn.fst.comp IsPolyTimeFn.snd)
  have hallOk := (((huB.pair hr).pair hs0).pair hpins).comp (IsPolyTimeFn.listAllWithEnv hAllPred)
  have hpins' := (((huB.pair hr).pair hpins).comp (IsPolyTimeFn.listMapWithEnv hDivMap)).comp
    isPolyTimeFn_tm2ExactDedup
  have hConsOk :=
    let fE := (IsPolyTimeFn.const []).pair (hfuel'.pair (hm.pair (hP0'.pair (hQ0'.pair hpins'))))
    let fM := (IsPolyTimeFn.const [true]).pair (hr.pair hs0)
    huB.pair ((fE.listCons (fM.listCons hrest)).pair hvs)
  have hNone := huB.pair (hrest.pair ((IsPolyTimeFn.const (encodePair [] [])).listCons hvs))
  exact IsPolyTimeFn.ite (IsPolyTimeFn.boolNot hcondR) hNone
    (IsPolyTimeFn.ite hpins.isEmpty hNilBranch (IsPolyTimeFn.ite hallOk hConsOk hNone))

noncomputable def tm2ExtEvalNotOneInP0 (q : List Bool) : List Bool :=
  let uBound := pairFst q
  let pay := pairFst (pairSnd q)
  let rest := pairFst (pairSnd (pairSnd q))
  let vs := pairSnd (pairSnd (pairSnd q))
  let fuelBits := pairFst pay
  let nBits := pairFst (pairSnd pay)
  let P0Bits := pairFst (pairSnd (pairSnd pay))
  let Q0Bits := pairFst (pairSnd (pairSnd (pairSnd pay)))
  let pinsBits := pairSnd (pairSnd (pairSnd (pairSnd pay)))
  let rBits := listFoldMinNat (listFilter (fun x => !x.isEmpty) P0Bits) nBits
  let condR := decide (2 ≤ bitsToNat rBits) && !(decide (bitsToNat nBits ≤ bitsToNat rBits)) &&
    (natModWithBound uBound nBits rBits).isEmpty
  if !condR then
    encodePair uBound (encodePair rest (listCons (encodePair [] []) vs))
  else
    let fuel' := natSubWithBound uBound fuelBits [true]
    let mBits := natDivWithBound uBound nBits rBits
    let divMap := fun p => natDivWithBound (pairFst (pairFst p)) (pairSnd p) (pairSnd (pairFst p))
    let P0' := listMapWithEnv divMap (encodePair (encodePair uBound rBits) P0Bits)
    let Q0Filt := listFilterWithEnv
      (fun p => (natModWithBound (pairFst (pairFst p)) (pairSnd p) (pairSnd (pairFst p))).isEmpty)
      (encodePair (encodePair uBound rBits) Q0Bits)
    let Q0' := listMapWithEnv divMap (encodePair (encodePair uBound rBits) Q0Filt)
    let fLoop := encodePair [false, true] (encodePair fuel' (encodePair mBits
      (encodePair rBits (encodePair rBits (encodePair P0' (encodePair Q0' pinsBits))))))
    encodePair uBound (encodePair (listCons fLoop rest) (listCons (encodePair [true] []) vs))

private lemma isPolyTimeFn_tm2ExtEvalNotOneInP0 : IsPolyTimeFn tm2ExtEvalNotOneInP0 := by
  have huB := IsPolyTimeFn.fst
  have hpay := IsPolyTimeFn.snd.comp IsPolyTimeFn.fst
  have hrest := (IsPolyTimeFn.snd.comp IsPolyTimeFn.snd).comp IsPolyTimeFn.fst
  have hvs := (IsPolyTimeFn.snd.comp IsPolyTimeFn.snd).comp IsPolyTimeFn.snd
  have hfuel := hpay.comp IsPolyTimeFn.fst
  have hn := (hpay.comp IsPolyTimeFn.snd).comp IsPolyTimeFn.fst
  have hP0 := ((hpay.comp IsPolyTimeFn.snd).comp IsPolyTimeFn.snd).comp IsPolyTimeFn.fst
  have hQ0 := (((hpay.comp IsPolyTimeFn.snd).comp IsPolyTimeFn.snd).comp IsPolyTimeFn.snd).comp IsPolyTimeFn.fst
  have hpins := (((hpay.comp IsPolyTimeFn.snd).comp IsPolyTimeFn.snd).comp IsPolyTimeFn.snd).comp IsPolyTimeFn.snd
  have hr := IsPolyTimeFn.listFoldMinNat
    (hP0.comp (IsPolyTimeFn.listFilter (IsPolyTimeFn.boolNot IsPolyTimeFn.id.isEmpty))) hn
  have hge2 : IsPolyTimeFn (fun q => [decide (2 ≤ bitsToNat
      (listFoldMinNat (listFilter (fun x => !x.isEmpty) (pairFst (pairSnd (pairSnd (pairFst (pairSnd q))))))
        (pairFst (pairSnd (pairFst (pairSnd q))))))]) := by
    have h := (IsPolyTimeFn.const [false, true]).natLe hr
    convert h using 3; simp [bitsToNat]
  have hlt : IsPolyTimeFn (fun q => [!(decide (bitsToNat (pairFst (pairSnd (pairFst (pairSnd q)))) ≤
      bitsToNat (listFoldMinNat (listFilter (fun x => !x.isEmpty)
        (pairFst (pairSnd (pairSnd (pairFst (pairSnd q))))))
        (pairFst (pairSnd (pairFst (pairSnd q)))))))]) :=
    IsPolyTimeFn.boolNot (hn.natLe hr)
  have hdvd := (IsPolyTimeFn.natModWithBound huB hn hr).isEmpty
  have hcondR := IsPolyTimeFn.boolAnd (IsPolyTimeFn.boolAnd hge2 hlt) hdvd
  have hfuel' := IsPolyTimeFn.natSubWithBound huB hfuel (IsPolyTimeFn.const [true])
  have hm := IsPolyTimeFn.natDivWithBound huB hn hr
  have hDiv0Pred : IsPolyTimeFn (fun p =>
      [(natModWithBound (pairFst (pairFst p)) (pairSnd p) (pairSnd (pairFst p))).isEmpty]) :=
    (IsPolyTimeFn.natModWithBound (IsPolyTimeFn.fst.comp IsPolyTimeFn.fst)
      IsPolyTimeFn.snd (IsPolyTimeFn.fst.comp IsPolyTimeFn.snd)).isEmpty
  have hDivMap : IsPolyTimeFn (fun p =>
      natDivWithBound (pairFst (pairFst p)) (pairSnd p) (pairSnd (pairFst p))) :=
    IsPolyTimeFn.natDivWithBound (IsPolyTimeFn.fst.comp IsPolyTimeFn.fst)
      IsPolyTimeFn.snd (IsPolyTimeFn.fst.comp IsPolyTimeFn.snd)
  have hP0' := ((huB.pair hr).pair hP0).comp (IsPolyTimeFn.listMapWithEnv hDivMap)
  have hQ0Filt := ((huB.pair hr).pair hQ0).comp (IsPolyTimeFn.listFilterWithEnv hDiv0Pred)
  have hQ0' := ((huB.pair hr).pair hQ0Filt).comp (IsPolyTimeFn.listMapWithEnv hDivMap)
  have hfLoop := (IsPolyTimeFn.const [false, true]).pair
    (hfuel'.pair (hm.pair (hr.pair (hr.pair (hP0'.pair (hQ0'.pair hpins))))))
  have hOk := huB.pair ((hfLoop.listCons hrest).pair ((IsPolyTimeFn.const (encodePair [true] [])).listCons hvs))
  have hNone := huB.pair (hrest.pair ((IsPolyTimeFn.const (encodePair [] [])).listCons hvs))
  exact IsPolyTimeFn.ite (IsPolyTimeFn.boolNot hcondR) hNone hOk

noncomputable def tm2ExtStepEval (q : List Bool) : List Bool :=
  let uBound := pairFst q
  let head := pairFst (pairSnd q)
  let rest := pairFst (pairSnd (pairSnd q))
  let vs := pairSnd (pairSnd (pairSnd q))
  let pay := pairSnd head
  let fuelBits := pairFst pay
  let nBits := pairFst (pairSnd pay)
  let P0Bits := pairFst (pairSnd (pairSnd pay))
  let Q0Bits := pairFst (pairSnd (pairSnd (pairSnd pay)))
  let pinsBits := pairSnd (pairSnd (pairSnd (pairSnd pay)))
  if fuelBits.isEmpty || nBits.isEmpty then
    encodePair uBound (encodePair rest (listCons (encodePair [] []) vs))
  else if tm2NatEq nBits [true] then
    encodePair uBound (encodePair rest (listCons (encodePair [true] (encodeList [[]])) vs))
  else if listAll (fun x => x.isEmpty) P0Bits then
    let rng := natRange (natToUnaryBounded (encodePair uBound nBits))
    encodePair uBound (encodePair rest (listCons (encodePair [true] rng) vs))
  else if listAll (fun x => x.isEmpty) Q0Bits then
    let d := tm2ExactDedup pinsBits
    let v' := if (listLength d).tail.isEmpty then
        encodePair [true] (if d.isEmpty then encodeList [[]] else d)
      else encodePair [] []
    encodePair uBound (encodePair rest (listCons v' vs))
  else if listMem [true] P0Bits then
    tm2ExtEvalOneInP0 (encodePair uBound (encodePair pay (encodePair rest vs)))
  else
    tm2ExtEvalNotOneInP0 (encodePair uBound (encodePair pay (encodePair rest vs)))

private lemma isPolyTimeFn_tm2ExtStepEval : IsPolyTimeFn tm2ExtStepEval := by
  have huB := IsPolyTimeFn.fst
  have hpay := (IsPolyTimeFn.snd.comp IsPolyTimeFn.fst).comp IsPolyTimeFn.snd
  have hrest := (IsPolyTimeFn.snd.comp IsPolyTimeFn.snd).comp IsPolyTimeFn.fst
  have hvs := (IsPolyTimeFn.snd.comp IsPolyTimeFn.snd).comp IsPolyTimeFn.snd
  have hfuel := hpay.comp IsPolyTimeFn.fst
  have hn := (hpay.comp IsPolyTimeFn.snd).comp IsPolyTimeFn.fst
  have hP0 := ((hpay.comp IsPolyTimeFn.snd).comp IsPolyTimeFn.snd).comp IsPolyTimeFn.fst
  have hQ0 := (((hpay.comp IsPolyTimeFn.snd).comp IsPolyTimeFn.snd).comp IsPolyTimeFn.snd).comp IsPolyTimeFn.fst
  have hpins := (((hpay.comp IsPolyTimeFn.snd).comp IsPolyTimeFn.snd).comp IsPolyTimeFn.snd).comp IsPolyTimeFn.snd
  have hNone := huB.pair (hrest.pair ((IsPolyTimeFn.const (encodePair [] [])).listCons hvs))
  have hOne := huB.pair (hrest.pair ((IsPolyTimeFn.const (encodePair [true] (encodeList [[]]))).listCons hvs))
  have hrng := (IsPolyTimeFn.natToUnaryBounded huB hn).natRange
  have hP0All := huB.pair (hrest.pair (((IsPolyTimeFn.const [true]).pair hrng).listCons hvs))
  have hd := hpins.comp isPolyTimeFn_tm2ExactDedup
  have hQ0V' : IsPolyTimeFn (fun q =>
      let d := tm2ExactDedup (pairSnd (pairSnd (pairSnd (pairSnd (pairSnd (pairFst (pairSnd q)))))))
      if (listLength d).tail.isEmpty then
        encodePair [true] (if d.isEmpty then encodeList [[]] else d)
      else encodePair [] []) :=
    IsPolyTimeFn.ite hd.listLength.tail.isEmpty
      ((IsPolyTimeFn.const [true]).pair (IsPolyTimeFn.ite hd.isEmpty (IsPolyTimeFn.const (encodeList [[]])) hd))
      (IsPolyTimeFn.const (encodePair [] []))
  have hQ0Branch := huB.pair (hrest.pair (hQ0V'.listCons hvs))
  have hsubArg := huB.pair (hpay.pair (hrest.pair hvs))
  have hOneP := hsubArg.comp isPolyTimeFn_tm2ExtEvalOneInP0
  have hNotOneP := hsubArg.comp isPolyTimeFn_tm2ExtEvalNotOneInP0
  exact IsPolyTimeFn.ite (IsPolyTimeFn.boolOr hfuel.isEmpty hn.isEmpty) hNone
    (IsPolyTimeFn.ite (IsPolyTimeFn.tm2NatEq hn (IsPolyTimeFn.const [true])) hOne
      (IsPolyTimeFn.ite (hP0.comp (IsPolyTimeFn.listAll IsPolyTimeFn.id.isEmpty)) hP0All
        (IsPolyTimeFn.ite (hQ0.comp (IsPolyTimeFn.listAll IsPolyTimeFn.id.isEmpty)) hQ0Branch
          (IsPolyTimeFn.ite ((IsPolyTimeFn.const [true]).listMem hP0) hOneP hNotOneP))))

noncomputable def tm2ExtStep (st : List Bool) : List Bool :=
  let uBound := pairFst st
  let frames := pairFst (pairSnd st)
  let vs := pairSnd (pairSnd st)
  if frames.isEmpty then st
  else
    let head := listHead frames
    let rest := listTail frames
    let tag := pairFst head
    let q := encodePair uBound (encodePair head (encodePair rest vs))
    if tag.isEmpty then tm2ExtStepEval q
    else if tm2NatEq tag [true] then tm2ExtStepMapMul q
    else if tm2NatEq tag [false, true] then tm2ExtStepSliceLoop q
    else tm2ExtStepSliceCombine q

def tm2ExtCond (st : List Bool) : Bool :=
  !(pairFst (pairSnd st)).isEmpty

private lemma isPolyTimeFn_tm2ExtStep : IsPolyTimeFn tm2ExtStep := by
  have huB := IsPolyTimeFn.fst
  have hframes := IsPolyTimeFn.snd.comp IsPolyTimeFn.fst
  have hvs := IsPolyTimeFn.snd.comp IsPolyTimeFn.snd
  have hhead := hframes.listHead
  have hrest := hframes.listTail
  have htag := hhead.comp IsPolyTimeFn.fst
  have hq := huB.pair (hhead.pair (hrest.pair hvs))
  exact IsPolyTimeFn.ite hframes.isEmpty IsPolyTimeFn.id
    (IsPolyTimeFn.ite htag.isEmpty (hq.comp isPolyTimeFn_tm2ExtStepEval)
      (IsPolyTimeFn.ite (IsPolyTimeFn.tm2NatEq htag (IsPolyTimeFn.const [true]))
        (hq.comp isPolyTimeFn_tm2ExtStepMapMul)
        (IsPolyTimeFn.ite (IsPolyTimeFn.tm2NatEq htag (IsPolyTimeFn.const [false, true]))
          (hq.comp isPolyTimeFn_tm2ExtStepSliceLoop)
          (hq.comp isPolyTimeFn_tm2ExtStepSliceCombine))))

/-- TM2 implementation of `extendResidues` on `encodePair uBound (encodePair nBits (encodePair P₀Bits (encodePair Q₀Bits pinsBits)))`. -/
noncomputable def tm2ExtendResidues (z : List Bool) : List Bool :=
  let initFn : List Bool → List Bool := fun w =>
    let uB := pairFst w
    let nB := pairFst (pairSnd w)
    let P0B := pairFst (pairSnd (pairSnd w))
    let Q0B := pairFst (pairSnd (pairSnd (pairSnd w)))
    let pinsB := pairSnd (pairSnd (pairSnd (pairSnd w)))
    let f0 := encodePair [] (encodePair nB (encodePair nB (encodePair P0B (encodePair Q0B pinsB))))
    encodePair uB (encodePair (encodeList [f0]) [])
  let fuelFn : List Bool → List Bool := fun w =>
    let uN := natToUnaryBounded (encodePair (pairFst w) (pairFst (pairSnd w)))
    let uN2 := listAppend uN uN
    let uN4 := listAppend uN2 uN2
    let uN8 := listAppend uN4 uN4
    let uN16 := listAppend uN8 uN8
    true :: uN16
  let resSt := guardedWhile initFn fuelFn tm2ExtStep tm2ExtCond (100000 * (Polynomial.X + 2) ^ 4) z
  listHead (pairSnd (pairSnd resSt))

theorem isPolyTimeFn_tm2ExtendResidues : IsPolyTimeFn tm2ExtendResidues := by
  have huB := IsPolyTimeFn.fst
  have hn := IsPolyTimeFn.snd.comp IsPolyTimeFn.fst
  have hP0 := (IsPolyTimeFn.snd.comp IsPolyTimeFn.snd).comp IsPolyTimeFn.fst
  have hQ0 := ((IsPolyTimeFn.snd.comp IsPolyTimeFn.snd).comp IsPolyTimeFn.snd).comp IsPolyTimeFn.fst
  have hpins := ((IsPolyTimeFn.snd.comp IsPolyTimeFn.snd).comp IsPolyTimeFn.snd).comp IsPolyTimeFn.snd
  have hf0 := (IsPolyTimeFn.const []).pair (hn.pair (hn.pair (hP0.pair (hQ0.pair hpins))))
  have hInit : IsPolyTimeFn (fun w =>
      let f0 := encodePair [] (encodePair (pairFst (pairSnd w)) (encodePair (pairFst (pairSnd w))
        (encodePair (pairFst (pairSnd (pairSnd w))) (encodePair (pairFst (pairSnd (pairSnd (pairSnd w))))
          (pairSnd (pairSnd (pairSnd (pairSnd w))))))))
      encodePair (pairFst w) (encodePair (encodeList [f0]) [])) :=
    huB.pair ((hf0.listCons (IsPolyTimeFn.const [])).pair (IsPolyTimeFn.const []))
  have huN := IsPolyTimeFn.natToUnaryBounded huB hn
  have huN2 := huN.listAppend huN
  have huN4 := huN2.listAppend huN2
  have huN8 := huN4.listAppend huN4
  have huN16 := huN8.listAppend huN8
  have hFuel := huN16.cons true
  have hCond : IsPolyTimeFn (fun st => [tm2ExtCond st]) :=
    IsPolyTimeFn.boolNot (IsPolyTimeFn.snd.comp IsPolyTimeFn.fst).isEmpty
  have hGW := IsPolyTimeFn.guardedWhile (100000 * (Polynomial.X + 2) ^ 4)
    hInit hFuel isPolyTimeFn_tm2ExtStep hCond
  exact ((hGW.comp IsPolyTimeFn.snd).comp IsPolyTimeFn.snd).listHead

private lemma natToBits_length_le_self (x : ℕ) : (natToBits x).length ≤ x := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    rcases x with _ | x'
    · simp [natToBits]
    · have hpos : 0 < x' + 1 := by omega
      rw [natToBits]
      simp only [List.length_cons]
      have hd : (x' + 1) / 2 ≤ x' := by omega
      have ih' := ih ((x' + 1) / 2) (by omega)
      omega

private lemma encodeNatWord_length_le_bound {L : List ℕ} {L_len N : ℕ}
    (hLen : L.length ≤ L_len) (hB : ∀ x ∈ L, x ≤ N) :
    (encodeNatWord L).length ≤ L_len * (2 * N + 2) := by
  unfold encodeNatWord
  rw [encodeList_length]
  have hsum : ((L.map natToBits).map (fun b => 2 * b.length + 2)).sum ≤ L.length * (2 * N + 2) := by
    clear hLen
    induction L with
    | nil => simp
    | cons a as ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have ha : (natToBits a).length ≤ N := le_trans (natToBits_length_le_self a) (hB a (by simp))
      have ih' := ih (fun x hx => hB x (by simp [hx]))
      nlinarith
  exact le_trans hsum (Nat.mul_le_mul_right _ hLen)

private lemma encodeExtFrame_length_le (N P_len Q_len K_len : ℕ)
    {f : ExtFrame} (hf : ExtFrameOk N P_len Q_len K_len f) :
    (encodeExtFrame f).length ≤ 60 * (N + P_len + Q_len + K_len + 2) ^ 2 := by
  set S := N + P_len + Q_len + K_len + 2
  have hS1 : 2 ≤ S := by omega
  have h1S : 1 ≤ S ^ 2 := Nat.one_le_pow _ _ (by omega)
  have hNS : N ≤ S := by omega
  have hNS2 : N ≤ S ^ 2 := le_trans hNS (by nlinarith)
  have hmul_le : ∀ (X : ℕ), X ≤ S → X * (2 * N + 2) ≤ 2 * S ^ 2 := fun X hX => by
    have h2 : 2 * N + 2 ≤ 2 * S := by omega
    have h3 := Nat.mul_le_mul hX h2
    have heq : S * (2 * S) = 2 * S ^ 2 := by ring
    omega
  cases f with
  | eval fuel m P₀ Q₀ pins =>
    rcases hf with ⟨hfuel, _, hm, hPl, hQl, hKl, hPB, hQB, hpinsLt⟩
    have hP := encodeNatWord_length_le_bound hPl hPB
    have hQ := encodeNatWord_length_le_bound hQl hQB
    have hK := encodeNatWord_length_le_bound hKl (fun x hx => le_trans (hpinsLt x hx).le hm)
    have hfl : (natToBits fuel).length ≤ N := le_trans (natToBits_length_le_self _) hfuel
    have hml : (natToBits m).length ≤ N := le_trans (natToBits_length_le_self _) hm
    dsimp [encodeExtFrame]
    simp only [encodePair_length, List.length_nil]
    have hP2 := hmul_le P_len (by omega)
    have hQ2 := hmul_le Q_len (by omega)
    have hK2 := hmul_le K_len (by omega)
    omega
  | mapMul r s₀ =>
    rcases hf with ⟨hr, hs0⟩
    have hrl : (natToBits r).length ≤ N := le_trans (natToBits_length_le_self _) hr
    have hsl : (natToBits s₀).length ≤ N := le_trans (natToBits_length_le_self _) hs0
    dsimp [encodeExtFrame]
    simp only [encodePair_length, List.length_cons, List.length_nil]
    omega
  | sliceLoop fuel m r rem P₀ Q₀ pins =>
    rcases hf with ⟨hfuel, _, hm, _, hr, hrem, hmr, hPl, hQl, hKl, hPB, hQB, hpinsLt⟩
    have hP := encodeNatWord_length_le_bound hPl hPB
    have hQ := encodeNatWord_length_le_bound hQl hQB
    have hrm_le : r * m ≤ N := (Nat.mul_comm r m) ▸ hmr
    have hK := encodeNatWord_length_le_bound hKl (fun x hx => le_trans (hpinsLt x hx).le hrm_le)
    have hfl : (natToBits fuel).length ≤ N := le_trans (natToBits_length_le_self _) hfuel
    have hml : (natToBits m).length ≤ N := le_trans (natToBits_length_le_self _) hm
    have hrl : (natToBits r).length ≤ N := le_trans (natToBits_length_le_self _) hr
    have hreml : (natToBits rem).length ≤ N := le_trans (natToBits_length_le_self _) (le_trans hrem hr)
    dsimp [encodeExtFrame]
    simp only [encodePair_length, List.length_cons, List.length_nil]
    have hP2 := hmul_le P_len (by omega)
    have hQ2 := hmul_le Q_len (by omega)
    have hK2 := hmul_le K_len (by omega)
    omega
  | sliceCombine r s =>
    rcases hf with ⟨hr, hs⟩
    have hrl : (natToBits r).length ≤ N := le_trans (natToBits_length_le_self _) hr
    have hsl : (natToBits s).length ≤ N := le_trans (natToBits_length_le_self _) hs
    dsimp [encodeExtFrame]
    simp only [encodePair_length, List.length_cons, List.length_nil]
    omega

private lemma encodeOptNatList_length_le (N : ℕ) {v : Option (List ℕ)} (hv : ExtValOk N v) :
    (encodeOptNatList v).length ≤ 10 * (N + 2) ^ 2 := by
  cases v with
  | none =>
    dsimp [encodeOptNatList]
    simp only [encodePair_length, List.length_nil]
    have : 1 ≤ (N + 2) ^ 2 := Nat.one_le_pow _ _ (by omega)
    nlinarith
  | some L =>
    rcases hv with ⟨hLen, hLt⟩
    have hW := encodeNatWord_length_le_bound hLen (fun x hx => (hLt x hx).le)
    dsimp [encodeOptNatList]
    simp only [encodePair_length, List.length_cons, List.length_nil]
    nlinarith

private lemma list_all_congr {α : Type*} {l : List α} {p q : α → Bool}
    (h : ∀ x ∈ l, p x = q x) : l.all p = l.all q := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.all_cons, h a (by simp), ih (fun x hx => h x (by simp [hx]))]

private lemma extFilterMod0_eq (uBound : List Bool) (r : ℕ) (L : List ℕ)
    (hr1 : 1 ≤ r) (hr : r ≤ uBound.length) (hL : ∀ x ∈ L, x ≤ uBound.length) :
    listFilterWithEnv
      (fun p => (natModWithBound (pairFst (pairFst p)) (pairSnd p) (pairSnd (pairFst p))).isEmpty)
      (encodePair (encodePair uBound (natToBits r)) (encodeNatWord L)) =
      encodeNatWord (L.filter (fun i => i % r == 0)) := by
  unfold encodeNatWord
  rw [listFilterWithEnv_encodeList]
  congr 1
  induction L with
  | nil => simp
  | cons i is ihi =>
    have hi_le : i ≤ uBound.length := hL i (by simp)
    have hmi := natModWithBound_eq hi_le hr hr1
    have hhead : (natModWithBound (pairFst (pairFst (encodePair (encodePair uBound (natToBits r)) (natToBits i))))
        (pairSnd (encodePair (encodePair uBound (natToBits r)) (natToBits i)))
        (pairSnd (pairFst (encodePair (encodePair uBound (natToBits r)) (natToBits i))))).isEmpty =
        decide (i % r = 0) := by
      simp only [pairFst_encodePair, pairSnd_encodePair, hmi]
      by_cases hi0 : i % r = 0
      · have h0 : natToBits 0 = [] := by rw [natToBits]
        simp [hi0, h0]
      · have hne : (natToBits (i % r)).isEmpty = false := by
          cases hmod : i % r with
          | zero => exact absurd hmod hi0
          | succ k => rw [ComplexityFMCInclusion.natToBits.eq_def]; simp
        simp [hi0, hne]
    have ihi' := ihi (fun x hx => hL x (by simp [hx]))
    rw [List.map_cons, List.filter_cons, List.filter_cons, hhead]
    by_cases hi0 : i % r = 0
    · rw [ite_eq_left (by simp [hi0]), ite_eq_left (by simp [hi0]), List.map_cons, ihi']
    · rw [ite_eq_right (by simp [hi0]), ite_eq_right (by simp [hi0]), ihi']

private lemma extMapDiv_eq (uBound : List Bool) (r : ℕ) (L : List ℕ)
    (hr1 : 1 ≤ r) (hr : r ≤ uBound.length) (hL : ∀ x ∈ L, x ≤ uBound.length) :
    listMapWithEnv
      (fun p => natDivWithBound (pairFst (pairFst p)) (pairSnd p) (pairSnd (pairFst p)))
      (encodePair (encodePair uBound (natToBits r)) (encodeNatWord L)) =
      encodeNatWord (L.map (· / r)) := by
  unfold encodeNatWord
  rw [listMapWithEnv_encodeList, List.map_map, List.map_map]
  congr 1
  refine List.map_congr_left fun i hi => ?_
  simp only [pairFst_encodePair, pairSnd_encodePair, Function.comp_def]
  exact natDivWithBound_eq (hL i hi) hr hr1

private lemma extAllMod_eq (uBound : List Bool) (r s₀ : ℕ) (L : List ℕ)
    (hr1 : 1 ≤ r) (hr : r ≤ uBound.length) (hL : ∀ x ∈ L, x ≤ uBound.length) :
    listAllWithEnv
      (fun p => tm2NatEq (natModWithBound (pairFst (pairFst (pairFst p))) (pairSnd p)
        (pairSnd (pairFst (pairFst p)))) (pairSnd (pairFst p)))
      (encodePair (encodePair (encodePair uBound (natToBits r)) (natToBits s₀)) (encodeNatWord L)) =
      L.all (fun p => p % r == s₀) := by
  unfold encodeNatWord
  rw [listAllWithEnv_encodeList, List.all_map]
  refine list_all_congr fun p hp => ?_
  have hmp := natModWithBound_eq (hL p hp) hr hr1
  simp only [Function.comp_def, pairFst_encodePair, pairSnd_encodePair, hmp,
    tm2NatEq_iff, bitsToNat_natToBits]
  by_cases h : p % r = s₀ <;> simp [h]

private lemma filter_nonempty_natToBits (L : List ℕ) :
    List.filter (fun x => !x.isEmpty) (L.map natToBits) =
      (L.filter (· != 0)).map natToBits := by
  induction L with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.filter_cons]
    rcases a with _ | a'
    · have h0 : natToBits 0 = [] := by rw [ComplexityFMCInclusion.natToBits.eq_def]
      simp [h0, ih]
    · have hne : (natToBits (a' + 1)).isEmpty = false := by
        rw [ComplexityFMCInclusion.natToBits.eq_def]; simp
      simp [hne, ih]

private lemma tm2ExtStep_eq (uBound : List Bool) (N P_len Q_len K_len : ℕ)
    (hN : N = uBound.length)
    (fs : List ExtFrame) (vs : List (Option (List ℕ)))
    (hfs : ∀ f ∈ fs, ExtFrameOk N P_len Q_len K_len f)
    (hvs : ∀ v ∈ vs, ExtValOk N v)
    (hfs_ne : fs ≠ [])
    (hvs_ok : match fs.head hfs_ne with
      | ExtFrame.mapMul _ _ => 1 ≤ vs.length
      | ExtFrame.sliceCombine _ _ => 2 ≤ vs.length
      | _ => True) :
    tm2ExtStep (encodeExtState uBound (fs, vs)) =
      encodeExtState uBound (extStep (fs, vs)) := by
  cases fs with
  | nil => exact absurd rfl hfs_ne
  | cons hd rest =>
    dsimp only [List.head_cons] at hvs_ok
    have hhd : ExtFrameOk N P_len Q_len K_len hd := hfs hd (by simp)
    dsimp [tm2ExtStep, encodeExtState]
    simp only [pairFst_encodePair, pairSnd_encodePair]
    rw [List.map_cons, listHead_encodeList_cons, listTail_encodeList_cons]
    simp only [encodeList_cons, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    cases hd with
    | mapMul r s₀ =>
      cases vs with
      | nil => simp at hvs_ok
      | cons v vs' =>
        dsimp [encodeExtFrame]
        simp only [pairFst_encodePair, ↓reduceIte, tm2NatEq_iff, bitsToNat, decide_true]
        dsimp [tm2ExtStepMapMul, extStep]
        simp only [pairFst_encodePair, pairSnd_encodePair]
        rw [List.map_cons, listHead_encodeList_cons, listTail_encodeList_cons]
        cases v with
        | none =>
          simp [encodeOptNatList, tm2NatEq_iff, bitsToNat, listCons_encodeList]
        | some L =>
          simp only [encodeOptNatList, pairFst_encodePair, pairSnd_encodePair, tm2NatEq_iff,
            bitsToNat, decide_true, ↓reduceIte, encodeNatWord, listMapWithEnv_encodeList,
            List.map_map, Function.comp_def, bitsToNat_natToBits,
            Option.map_some, listCons_encodeList, List.map_cons]
    | sliceCombine r s =>
      rcases vs with _ | ⟨v, _ | ⟨acc, vs''⟩⟩ <;> try (simp at hvs_ok; done)
      dsimp [encodeExtFrame]
      simp only [pairFst_encodePair, ↓reduceIte, tm2NatEq_iff, bitsToNat]
      dsimp [tm2ExtStepSliceCombine, extStep]
      simp only [pairFst_encodePair, pairSnd_encodePair]
      rw [List.map_cons, List.map_cons, listHead_encodeList_cons, listTail_encodeList_cons,
        listHead_encodeList_cons, listTail_encodeList_cons]
      cases v with
      | none =>
        simp [encodeOptNatList, tm2NatEq_iff, bitsToNat, listCons_encodeList]
      | some Rs =>
        cases acc with
        | none =>
          simp [encodeOptNatList, tm2NatEq_iff, bitsToNat, listCons_encodeList]
        | some rs =>
          simp only [encodeOptNatList, pairFst_encodePair, pairSnd_encodePair, tm2NatEq_iff,
            bitsToNat, decide_true, Bool.and_self, ↓reduceIte, encodeNatWord,
            listMapWithEnv_encodeList, List.map_map, Function.comp_def, bitsToNat_natToBits,
            listAppend_encodeList, List.map_append, listCons_encodeList, List.map_cons]
    | sliceLoop fuel m r rem P₀ Q₀ pins =>
      rcases hhd with ⟨hfuel, hm1, hm, hr2, hr, hrem, hmr, _, _, _, hPB, hQB, hpins_rm⟩
      dsimp [encodeExtFrame]
      simp only [pairFst_encodePair, Bool.false_eq_true, ↓reduceIte, tm2NatEq_iff, bitsToNat]
      dsimp [tm2ExtStepSliceLoop]
      simp only [pairFst_encodePair, pairSnd_encodePair]
      cases rem with
      | zero =>
        have hnt0 : natToBits 0 = [] := by rw [ComplexityFMCInclusion.natToBits.eq_def]
        simp [extStep, hnt0]
      | succ s =>
        have hrem_ne : (natToBits (s + 1)).isEmpty = false := by
          rw [natToBits]; simp
        rw [ite_eq_right (by simp [hrem_ne])]
        have hnt1 : natToBits 1 = [true] := by rw [natToBits]; simp [natToBits]
        have hsub_eq : natSubWithBound uBound (natToBits (s + 1)) [true] = natToBits s := by
          have hs1_le : s + 1 ≤ uBound.length := by omega
          rw [← hnt1]
          exact natSubWithBound_eq (uBound := uBound) (a := s + 1) (b := 1) hs1_le (by omega)
        have hfilt_gen : ∀ (L : List ℕ), (∀ x ∈ L, x < r * m) →
            listFilterWithEnv
              (fun p => tm2NatEq (natModWithBound (pairFst (pairFst (pairFst p))) (pairSnd p)
                (pairSnd (pairFst (pairFst p)))) (pairSnd (pairFst p)))
              (encodePair (encodePair (encodePair uBound (natToBits r)) (natToBits s))
                (encodeNatWord L)) =
              encodeNatWord (L.filter (fun p => p % r == s)) := by
          intro L hL
          unfold encodeNatWord
          rw [listFilterWithEnv_encodeList]
          congr 1
          induction L with
          | nil => simp
          | cons p ps ihp =>
            have hp_le : p ≤ uBound.length := by
              have hp_lt := hL p (by simp)
              have : r * m ≤ N := by rw [mul_comm]; exact hmr
              omega
            have hr_le : r ≤ uBound.length := by omega
            have hr1 : 1 ≤ r := by omega
            have hmod : natModWithBound uBound (natToBits p) (natToBits r) = natToBits (p % r) :=
              natModWithBound_eq hp_le hr_le hr1
            have ih_eq := ihp (fun x hx => hL x (by simp [hx]))
            simp only [pairFst_encodePair, pairSnd_encodePair, tm2NatEq_iff, bitsToNat_natToBits] at ih_eq
            simp only [List.map_cons, List.filter_cons, pairFst_encodePair, pairSnd_encodePair,
              hmod, tm2NatEq_iff, bitsToNat_natToBits]
            by_cases hps : p % r = s <;> simp [hps, ih_eq]
        have hfilt_eq := hfilt_gen pins hpins_rm
        have hdiv_eq :
            listMapWithEnv
              (fun p => natDivWithBound (pairFst (pairFst p)) (pairSnd p) (pairSnd (pairFst p)))
              (encodePair (encodePair uBound (natToBits r))
                (encodeNatWord (pins.filter (fun p => p % r == s)))) =
              encodeNatWord ((pins.filter (fun p => p % r == s)).map (· / r)) := by
          unfold encodeNatWord
          rw [listMapWithEnv_encodeList, List.map_map, List.map_map]
          congr 1
          refine List.map_congr_left fun p hp => ?_
          rw [List.mem_filter] at hp
          have hp_le : p ≤ uBound.length := by
            have hp_lt := hpins_rm p hp.1
            have : r * m ≤ N := by rw [mul_comm]; exact hmr
            omega
          simp only [pairFst_encodePair, pairSnd_encodePair, Function.comp_def]
          exact natDivWithBound_eq hp_le (by omega) (by omega)
        rw [hsub_eq, hfilt_eq, hdiv_eq]
        dsimp [extStep, encodeExtFrame]
        rw [← encodeList_cons, listCons_encodeList, listCons_encodeList]
        simp [List.map_cons, encodeExtFrame]
    | eval fuel n P₀ Q₀ pins =>
      rcases hhd with ⟨hfuel, hm1, hm, _, _, _, hPB, hQB, hpinsLt⟩
      simp only [encodeExtFrame, tm2ExtStepEval, pairFst_encodePair, pairSnd_encodePair,
        List.isEmpty_nil, ↓reduceIte]
      cases fuel with
      | zero =>
        have hnt0 : natToBits 0 = [] := by rw [ComplexityFMCInclusion.natToBits.eq_def]
        simp [extStep, encodeOptNatList, listCons_encodeList, hnt0]
      | succ fuel' =>
        have hfn : (natToBits (fuel' + 1)).isEmpty = false := by rw [natToBits]; simp
        have hnn : (natToBits n).isEmpty = false := by
          cases hn : n with
          | zero => omega
          | succ k => rw [ComplexityFMCInclusion.natToBits.eq_def]; simp
        rw [ite_eq_right (by simp [hfn, hnn])]
        by_cases hn1 : n = 1
        · subst hn1
          simp [tm2NatEq_iff, bitsToNat, extStep, encodeOptNatList, encodeNatWord,
            natToBits, listCons_encodeList]
        · have hne1 : tm2NatEq (natToBits n) [true] = false := by
            simp [tm2NatEq_iff, bitsToNat, hn1]
          rw [ite_eq_right (by simp [hne1])]
          have hP0all_eq : listAll (fun x => x.isEmpty) (encodeNatWord P₀) = P₀.all (· == 0) := by
            unfold encodeNatWord
            rw [listAll_encodeList, List.all_map]
            refine list_all_congr fun x _ => ?_
            simp only [Function.comp_def]
            rcases x with _ | x'
            · have h0 : natToBits 0 = [] := by rw [ComplexityFMCInclusion.natToBits.eq_def]
              simp [h0]
            · rw [ComplexityFMCInclusion.natToBits.eq_def]; simp
          rw [hP0all_eq]
          by_cases hP0all : P₀.all (· == 0)
          · rw [ite_eq_left (by simp [hP0all])]
            have hnr : natRange (natToUnaryBounded (encodePair uBound (natToBits n))) =
                encodeNatWord (List.range n) := by
              rw [natToUnaryBounded_encodePair, bitsToNat_natToBits, min_eq_right (by omega),
                natRange_replicate]
              rfl
            rw [hnr]
            simp [extStep, Nat.ne_of_gt hm1, hn1, hP0all, encodeOptNatList, listCons_encodeList]
          · rw [ite_eq_right (by simp [hP0all])]
            have hQ0all_eq : listAll (fun x => x.isEmpty) (encodeNatWord Q₀) = Q₀.all (· == 0) := by
              unfold encodeNatWord
              rw [listAll_encodeList, List.all_map]
              refine list_all_congr fun x _ => ?_
              simp only [Function.comp_def]
              rcases x with _ | x'
              · have h0 : natToBits 0 = [] := by rw [ComplexityFMCInclusion.natToBits.eq_def]
                simp [h0]
              · rw [ComplexityFMCInclusion.natToBits.eq_def]; simp
            rw [hQ0all_eq]
            by_cases hQ0all : Q₀.all (· == 0)
            · rw [ite_eq_left (by simp [hQ0all])]
              rw [tm2ExactDedup_encodeNatWord]
              have hnt0 : natToBits 0 = [] := by rw [ComplexityFMCInclusion.natToBits.eq_def]
              have hnt1 : natToBits 1 = [true] := by
                rw [ComplexityFMCInclusion.natToBits.eq_def]
                simp [hnt0]
              have hlen_eq : (listLength (encodeNatWord pins.dedup)).tail.isEmpty =
                  decide (pins.dedup.length ≤ 1) := by
                unfold encodeNatWord
                rw [listLength_encodeList, List.length_map]
                rcases pins.dedup with _ | ⟨_, _ | ⟨_, ts⟩⟩
                · simp [hnt0]
                · simp [hnt1]
                · simp only [List.length_cons, Nat.reduceLeDiff, decide_false, List.isEmpty_eq_false_iff]
                  rw [ComplexityFMCInclusion.natToBits.eq_def]
                  simp only [List.tail_cons]
                  cases hd : (ts.length + 1 + 1) / 2 with
                  | zero => omega
                  | succ m => rw [ComplexityFMCInclusion.natToBits.eq_def]; simp
              rw [hlen_eq]
              have hemp : (encodeNatWord pins.dedup).isEmpty = pins.dedup.isEmpty := by
                unfold encodeNatWord
                cases pins.dedup <;> simp
              rw [hemp]
              simp only [extStep, Nat.ne_of_gt hm1, hn1, hP0all, hQ0all, ↓reduceIte]
              rcases hpd : pins.dedup with _ | ⟨a, _ | ⟨b, bs⟩⟩ <;>
                simp [encodeOptNatList, encodeNatWord, natToBits, listCons_encodeList]
            · rw [ite_eq_right (by simp [hQ0all])]
              have h1b : natToBits 1 = [true] := by
                have h0 : natToBits 0 = [] := by rw [ComplexityFMCInclusion.natToBits.eq_def]
                rw [ComplexityFMCInclusion.natToBits.eq_def]
                simp [h0]
              have h1P_eq : listMem [true] (encodeNatWord P₀) = decide (1 ∈ P₀) := by
                unfold encodeNatWord
                rw [listMem_encodeList, ← h1b]
                by_cases h : 1 ∈ P₀
                · simp [h, List.mem_map_of_mem]
                · simp only [h, decide_false]
                  rw [decide_eq_false_iff_not]
                  intro hm_mem
                  rcases List.mem_map.mp hm_mem with ⟨a, ha, heq⟩
                  have ha1 : a = 1 := by
                    simpa [bitsToNat_natToBits] using congrArg bitsToNat heq
                  exact h (ha1 ▸ ha)
              rw [h1P_eq]
              have hfuel_sub : natSubWithBound uBound (natToBits (fuel' + 1)) [true] =
                  natToBits fuel' := by
                rw [← h1b]
                exact natSubWithBound_eq (uBound := uBound) (a := fuel' + 1) (b := 1)
                  (by omega) (by omega)
              have hfold_pos : ∀ (L : List ℕ) (acc : ℕ), 1 ≤ acc →
                  1 ≤ (L.filter (· != 0)).foldl min acc := by
                intro L; induction L with
                | nil => intro acc h; exact h
                | cons a t ih =>
                  intro acc h
                  by_cases ha : a = 0
                  · simp [ha, ih acc h]
                  · simp only [List.filter_cons, bne_iff_ne, ne_eq, ha, not_false_eq_true]
                    exact ih _ (le_min h (Nat.pos_of_ne_zero ha))
              have hn_le_uB : n ≤ uBound.length := by omega
              have hPB_uB : ∀ x ∈ P₀, x ≤ uBound.length := fun x hx => by
                have := hPB x hx; omega
              have hQB_uB : ∀ x ∈ Q₀, x ≤ uBound.length := fun x hx => by
                have := hQB x hx; omega
              have hpins_uB : ∀ x ∈ pins, x ≤ uBound.length := fun x hx => by
                have := hpinsLt x hx; omega
              by_cases h1P : 1 ∈ P₀
              · rw [ite_eq_left (by simp [h1P])]
                dsimp [tm2ExtEvalOneInP0]
                simp only [pairFst_encodePair, pairSnd_encodePair]
                have hr_eq : listFoldMinNat (listFilter (fun x => !x.isEmpty) (encodeNatWord Q₀)) (natToBits n) =
                    natToBits ((Q₀.filter (· != 0)).foldl min n) := by
                  unfold encodeNatWord
                  rw [listFilter_encodeList, filter_nonempty_natToBits]
                  exact listFoldMinNat_encodeNatWord _ _
                rw [hr_eq]
                set r := (Q₀.filter (· != 0)).foldl min n
                have hr1 : 1 ≤ r := hfold_pos Q₀ n hm1
                have hr_le : r ≤ n := foldl_min_le_init _ _
                have hr_le_uB : r ≤ uBound.length := by omega
                have hmod_n : natModWithBound uBound (natToBits n) (natToBits r) = natToBits (n % r) :=
                  natModWithBound_eq hn_le_uB hr_le_uB hr1
                by_cases hrc : 2 ≤ r ∧ r < n ∧ n % r = 0
                · have ⟨hr2, hr_lt, hmod⟩ := hrc
                  have hnt0 : natToBits 0 = [] := by rw [ComplexityFMCInclusion.natToBits.eq_def]
                  rw [ite_eq_right (by rw [hmod_n, hmod, hnt0]; simp [hr2, hr_lt]), hfuel_sub,
                    natDivWithBound_eq hn_le_uB hr_le_uB hr1]
                  have hP0'_eq : listMapWithEnv
                      (fun p => natDivWithBound (pairFst (pairFst p)) (pairSnd p) (pairSnd (pairFst p)))
                      (encodePair (encodePair uBound (natToBits r))
                        (listFilterWithEnv
                          (fun p => (natModWithBound (pairFst (pairFst p)) (pairSnd p) (pairSnd (pairFst p))).isEmpty)
                          (encodePair (encodePair uBound (natToBits r)) (encodeNatWord P₀)))) =
                      encodeNatWord ((P₀.filter (fun i => i % r == 0)).map (· / r)) := by
                    rw [extFilterMod0_eq uBound r P₀ hr1 hr_le_uB hPB_uB]
                    exact extMapDiv_eq uBound r (P₀.filter (fun i => i % r == 0)) hr1 hr_le_uB
                      (fun x hx => hPB_uB x (List.mem_filter.mp hx).1)
                  have hQ0'_eq : listMapWithEnv
                      (fun p => natDivWithBound (pairFst (pairFst p)) (pairSnd p) (pairSnd (pairFst p)))
                      (encodePair (encodePair uBound (natToBits r)) (encodeNatWord Q₀)) =
                      encodeNatWord (Q₀.map (· / r)) :=
                    extMapDiv_eq uBound r Q₀ hr1 hr_le_uB hQB_uB
                  rw [hP0'_eq, hQ0'_eq]
                  cases pins with
                  | nil =>
                    simp [-encodeList_cons, encodeNatWord, extStep, Nat.ne_of_gt hm1, hn1, hP0all, hQ0all,
                      h1P, r, hrc, encodeExtFrame, listCons_encodeList, hnt0]
                  | cons p₀ ps =>
                    have hp₀_uB : p₀ ≤ uBound.length := hpins_uB p₀ (by simp)
                    have hs0_eq : natModWithBound uBound (listHead (encodeNatWord (p₀ :: ps))) (natToBits r) =
                        natToBits (p₀ % r) := by
                      simp only [encodeNatWord, List.map_cons, listHead_encodeList_cons]
                      exact natModWithBound_eq hp₀_uB hr_le_uB hr1
                    have hemp_pins : (encodeNatWord (p₀ :: ps)).isEmpty = false := by
                      simp [encodeNatWord]
                    rw [ite_eq_right (by simp [hemp_pins]), hs0_eq]
                    rw [extAllMod_eq uBound r (p₀ % r) (p₀ :: ps) hr1 hr_le_uB hpins_uB]
                    by_cases hall : (p₀ :: ps).all (fun p => p % r == p₀ % r)
                    · rw [ite_eq_left hall]
                      have hpins'_eq : tm2ExactDedup (listMapWithEnv
                          (fun p => natDivWithBound (pairFst (pairFst p)) (pairSnd p) (pairSnd (pairFst p)))
                          (encodePair (encodePair uBound (natToBits r)) (encodeNatWord (p₀ :: ps)))) =
                          encodeNatWord (((p₀ :: ps).map (· / r)).dedup) := by
                        rw [extMapDiv_eq uBound r (p₀ :: ps) hr1 hr_le_uB hpins_uB]
                        exact tm2ExactDedup_encodeNatWord _
                      rw [hpins'_eq]
                      simp [-encodeList_cons, extStep, Nat.ne_of_gt hm1, hn1, hP0all, hQ0all, h1P, r, hrc,
                        hall, encodeExtFrame, listCons_encodeList]
                    · have hall_f : (p₀ :: ps).all (fun p => p % r == p₀ % r) = false :=
                        Bool.eq_false_iff.mpr hall
                      rw [ite_eq_right (by simp [hall_f])]
                      simp [extStep, Nat.ne_of_gt hm1, hn1, hP0all, hQ0all, h1P, r, hrc, hall_f,
                        encodeOptNatList, listCons_encodeList]
                · rw [ite_eq_left (by
                    rw [hmod_n]
                    simp only [bitsToNat_natToBits, Bool.not_eq_true', Bool.and_eq_false_imp,
                      Bool.and_eq_true, decide_eq_true_eq, decide_eq_false_iff_not, not_le]
                    intro ⟨hr2, hr_lt⟩
                    have hne0 : n % r ≠ 0 := fun hz => hrc ⟨hr2, hr_lt, hz⟩
                    cases hm0 : n % r with
                    | zero => exact absurd hm0 hne0
                    | succ k => rw [ComplexityFMCInclusion.natToBits.eq_def]; simp)]
                  simp [extStep, Nat.ne_of_gt hm1, hn1, hP0all, hQ0all, h1P, r, hrc,
                    encodeOptNatList, listCons_encodeList]
              · rw [ite_eq_right (by simp [h1P])]
                dsimp [tm2ExtEvalNotOneInP0]
                simp only [pairFst_encodePair, pairSnd_encodePair]
                have hr_eq : listFoldMinNat (listFilter (fun x => !x.isEmpty) (encodeNatWord P₀)) (natToBits n) =
                    natToBits ((P₀.filter (· != 0)).foldl min n) := by
                  unfold encodeNatWord
                  rw [listFilter_encodeList, filter_nonempty_natToBits]
                  exact listFoldMinNat_encodeNatWord _ _
                rw [hr_eq]
                set r := (P₀.filter (· != 0)).foldl min n
                have hr1 : 1 ≤ r := hfold_pos P₀ n hm1
                have hr_le : r ≤ n := foldl_min_le_init _ _
                have hr_le_uB : r ≤ uBound.length := by omega
                have hmod_n : natModWithBound uBound (natToBits n) (natToBits r) = natToBits (n % r) :=
                  natModWithBound_eq hn_le_uB hr_le_uB hr1
                by_cases hrc : 2 ≤ r ∧ r < n ∧ n % r = 0
                · have ⟨hr2, hr_lt, hmod⟩ := hrc
                  have hnt0 : natToBits 0 = [] := by rw [ComplexityFMCInclusion.natToBits.eq_def]
                  rw [ite_eq_right (by rw [hmod_n, hmod, hnt0]; simp [hr2, hr_lt]), hfuel_sub,
                    natDivWithBound_eq hn_le_uB hr_le_uB hr1]
                  have hP0'_eq : listMapWithEnv
                      (fun p => natDivWithBound (pairFst (pairFst p)) (pairSnd p) (pairSnd (pairFst p)))
                      (encodePair (encodePair uBound (natToBits r)) (encodeNatWord P₀)) =
                      encodeNatWord (P₀.map (· / r)) :=
                    extMapDiv_eq uBound r P₀ hr1 hr_le_uB hPB_uB
                  have hQ0'_eq : listMapWithEnv
                      (fun p => natDivWithBound (pairFst (pairFst p)) (pairSnd p) (pairSnd (pairFst p)))
                      (encodePair (encodePair uBound (natToBits r))
                        (listFilterWithEnv
                          (fun p => (natModWithBound (pairFst (pairFst p)) (pairSnd p) (pairSnd (pairFst p))).isEmpty)
                          (encodePair (encodePair uBound (natToBits r)) (encodeNatWord Q₀)))) =
                      encodeNatWord ((Q₀.filter (fun j => j % r == 0)).map (· / r)) := by
                    rw [extFilterMod0_eq uBound r Q₀ hr1 hr_le_uB hQB_uB]
                    exact extMapDiv_eq uBound r (Q₀.filter (fun j => j % r == 0)) hr1 hr_le_uB
                      (fun x hx => hQB_uB x (List.mem_filter.mp hx).1)
                  rw [hP0'_eq, hQ0'_eq]
                  simp [-encodeList_cons, extStep, Nat.ne_of_gt hm1, hn1, hP0all, hQ0all, h1P, r, hrc,
                    encodeExtFrame, encodeOptNatList, listCons_encodeList]
                · rw [ite_eq_left (by
                    rw [hmod_n]
                    simp only [bitsToNat_natToBits, Bool.not_eq_true', Bool.and_eq_false_imp,
                      Bool.and_eq_true, decide_eq_true_eq, decide_eq_false_iff_not, not_le]
                    intro ⟨hr2, hr_lt⟩
                    have hne0 : n % r ≠ 0 := fun hz => hrc ⟨hr2, hr_lt, hz⟩
                    cases hm0 : n % r with
                    | zero => exact absurd hm0 hne0
                    | succ k => rw [ComplexityFMCInclusion.natToBits.eq_def]; simp)]
                  simp [extStep, Nat.ne_of_gt hm1, hn1, hP0all, hQ0all, h1P, r, hrc,
                    encodeOptNatList, listCons_encodeList]

def stackOut : List ExtFrame → ℕ → Option ℕ
  | [], k => some k
  | ExtFrame.eval _ _ _ _ _ :: rest, k => stackOut rest (k + 1)
  | ExtFrame.mapMul _ _ :: rest, k => if 1 ≤ k then stackOut rest k else none
  | ExtFrame.sliceCombine _ _ :: rest, k => if 2 ≤ k then stackOut rest (k - 1) else none
  | ExtFrame.sliceLoop _ _ _ _ _ _ _ :: rest, k => if 1 ≤ k then stackOut rest k else none

private lemma stackOut_extStep (st : List ExtFrame × List (Option (List ℕ))) {t : ℕ}
    (h : stackOut st.1 st.2.length = some t) :
    stackOut (extStep st).1 (extStep st).2.length = some t := by
  rcases st with ⟨fs, vs⟩
  cases fs with
  | nil => exact h
  | cons f rest =>
    dsimp only at h
    cases f with
    | mapMul r s₀ =>
      dsimp only [stackOut] at h
      split_ifs at h with h1
      · cases vs with
        | nil => simp at h1
        | cons v vs' => simpa [extStep, stackOut] using h
    | sliceCombine r s =>
      dsimp only [stackOut] at h
      split_ifs at h with h2
      · rcases vs with _ | ⟨v, _ | ⟨acc, vs'⟩⟩
        · simp at h2
        · simp at h2
        · simpa [extStep, stackOut] using h
    | sliceLoop fuel m r rem P₀ Q₀ pins =>
      dsimp only [stackOut] at h
      split_ifs at h with h1
      · cases rem with
        | zero => simpa [extStep] using h
        | succ s =>
          simp only [extStep, stackOut]
          have h2 : 2 ≤ vs.length + 1 := by omega
          simpa [h1, h2] using h
    | eval fuel n P₀ Q₀ pins =>
      dsimp only [stackOut] at h
      cases fuel with
      | zero => simpa [extStep, stackOut] using h
      | succ fuel' =>
        dsimp only [extStep]
        split_ifs <;> try (simpa [stackOut] using h)
        · cases pins with
          | nil =>
            dsimp only [stackOut]
            simp only [Nat.le_add_left, ↓reduceIte, h]
          | cons p₀ ps =>
            dsimp only
            split_ifs
            · dsimp only [stackOut]
              simp only [Nat.le_add_left, ↓reduceIte, h]
            · simpa [stackOut] using h

private lemma whileFuel_extStep_eq_iterate (steps F : ℕ)
    (st₀ : List ExtFrame × List (Option (List ℕ)))
    (hsteps : steps ≤ F) (hdone : (extStep^[steps] st₀).1 = []) :
    whileFuel (fun st => !st.1.isEmpty) extStep F st₀ = extStep^[steps] st₀ := by
  induction steps generalizing F st₀ with
  | zero =>
    simp only [Function.iterate_zero, id_eq] at hdone
    cases F <;> simp [whileFuel, hdone]
  | succ k ih =>
    rcases F with _ | F'
    · omega
    · by_cases hne : st₀.1.isEmpty
      · have h0 : st₀.1 = [] := List.isEmpty_iff.mp hne
        have hstep_nil : extStep st₀ = st₀ := by
          rcases st₀ with ⟨fs, vs⟩
          simp only at h0
          subst h0
          rfl
        have hfix : extStep^[k] st₀ = st₀ := Function.iterate_fixed hstep_nil k
        have h1 : extStep^[k + 1] st₀ = st₀ := by
          rw [Function.iterate_succ_apply', hfix, hstep_nil]
        rw [whileFuel, ite_eq_right (by simp [hne]), h1]
      · rw [whileFuel, ite_eq_left (by simp [hne])]
        rw [Function.iterate_succ_apply] at hdone
        have hres := ih F' (extStep st₀) (by omega) hdone
        rw [Function.iterate_succ_apply]
        exact hres

theorem tm2ExtendResidues_eq (uBound : List Bool) (n : ℕ) (P₀ Q₀ pins : List ℕ)
    (hn1 : 1 ≤ n) (hn : n ≤ uBound.length)
    (hPB : ∀ p ∈ P₀, p ≤ uBound.length)
    (hQB : ∀ q ∈ Q₀, q ≤ uBound.length)
    (hpins : ∀ k ∈ pins, k < n) :
    tm2ExtendResidues (encodePair uBound (encodePair (natToBits n)
      (encodePair (encodeNatWord P₀) (encodePair (encodeNatWord Q₀) (encodeNatWord pins))))) =
      encodeOptNatList (extendResidues n P₀ Q₀ pins) := by
  set z := encodePair uBound (encodePair (natToBits n)
    (encodePair (encodeNatWord P₀) (encodePair (encodeNatWord Q₀) (encodeNatWord pins))))
  set N := uBound.length
  set a₀ : List ExtFrame × List (Option (List ℕ)) := ([ExtFrame.eval n n P₀ Q₀ pins], [])
  have hfr₀ : ExtFrameOk N P₀.length Q₀.length pins.length (ExtFrame.eval n n P₀ Q₀ pins) :=
    ⟨hn, hn1, hn, le_rfl, le_rfl, le_rfl, hPB, hQB, hpins⟩
  obtain ⟨steps, hsteps_le, hrun, _, hinv⟩ :=
    extStep_run n n P₀ Q₀ pins [] [] N P₀.length Q₀.length pins.length
      hfr₀ (fun _ h => by simp at h) (fun _ h => by simp at h)
  let Inv : List ExtFrame × List (Option (List ℕ)) → Prop := fun st =>
    ∃ t ≤ steps, st = extStep^[t] a₀ ∧ stackOut st.1 st.2.length = some 1
  have ha₀ : Inv a₀ := ⟨0, Nat.zero_le _, rfl, by simp [a₀, stackOut]⟩
  have hcond : ∀ st, Inv st → tm2ExtCond (encodeExtState uBound st) = !st.1.isEmpty := by
    intro st _
    dsimp [tm2ExtCond, encodeExtState]
    simp only [pairFst_encodePair, pairSnd_encodePair]
    cases st.1 <;> simp
  have hstep : ∀ st, Inv st → (!st.1.isEmpty) = true →
      tm2ExtStep (encodeExtState uBound st) = encodeExtState uBound (extStep st) := by
    intro st ⟨t, ht, hst_eq, hstk⟩ hne
    have hfs_ne : st.1 ≠ [] := by simpa [List.isEmpty_eq_false_iff] using hne
    subst hst_eq
    obtain ⟨_, _, hfs_ok, hvs_ok⟩ := hinv t ht
    have hhead_helper : ∀ (fs : List ExtFrame) (vs' : List (Option (List ℕ))) (h : fs ≠ []),
        stackOut fs vs'.length = some 1 →
        match fs.head h with
        | ExtFrame.mapMul _ _ => 1 ≤ vs'.length
        | ExtFrame.sliceCombine _ _ => 2 ≤ vs'.length
        | _ => True := by
      intro fs vs' h hso
      cases fs with
      | nil => exact absurd rfl h
      | cons hd rest =>
        cases hd with
        | eval => trivial
        | mapMul =>
          dsimp only [List.head_cons, stackOut] at hso ⊢
          split_ifs at hso with hle
          exact hle
        | sliceLoop => trivial
        | sliceCombine =>
          dsimp only [List.head_cons, stackOut] at hso ⊢
          split_ifs at hso with hle
          exact hle
    have hhead_ok := hhead_helper (extStep^[t] a₀).1 (extStep^[t] a₀).2 hfs_ne hstk
    exact tm2ExtStep_eq uBound N P₀.length Q₀.length pins.length rfl _ _ hfs_ok hvs_ok hfs_ne hhead_ok
  have hinv_step : ∀ st, Inv st → (!st.1.isEmpty) = true → Inv (extStep st) := by
    intro st ⟨t, ht, hst_eq, hstk⟩ hne
    have ht_ne : t ≠ steps := by
      intro hts
      subst hts; subst hst_eq
      rw [hrun] at hne; simp at hne
    refine ⟨t + 1, by omega, ?_, ?_⟩
    · rw [hst_eq, Function.iterate_succ_apply']
    · exact stackOut_extStep _ hstk
  have hlen_list_ge : ∀ (L : List ℕ), L.length ≤ (encodeNatWord L).length := by
    intro L
    unfold encodeNatWord
    rw [encodeList_length]
    induction L with
    | nil => simp
    | cons a as ih => simp only [List.map_cons, List.sum_cons, List.length_cons]; omega
  have hNz : N ≤ z.length := by
    dsimp [z]; simp only [encodePair_length]; omega
  have hPz : P₀.length ≤ z.length := by
    have h1 := hlen_list_ge P₀
    dsimp [z]; simp only [encodePair_length]; omega
  have hQz : Q₀.length ≤ z.length := by
    have h1 := hlen_list_ge Q₀
    dsimp [z]; simp only [encodePair_length]; omega
  have hKz : pins.length ≤ z.length := by
    have h1 := hlen_list_ge pins
    dsimp [z]; simp only [encodePair_length]; omega
  have hbound : ∀ st, Inv st → (!st.1.isEmpty) = true →
      (encodeExtState uBound st).length ≤ (100000 * (Polynomial.X + 2) ^ 4).eval z.length := by
    intro st ⟨t, ht, hst_eq, _⟩ _
    subst hst_eq
    obtain ⟨h1len, h2len, hfs_ok, hvs_ok⟩ := hinv t ht
    simp only [List.length_nil, add_zero] at h1len h2len
    have hframe_le : ∀ f ∈ (extStep^[t] a₀).1,
        (encodeExtFrame f).length ≤ 60 * 16 * (z.length + 2) ^ 2 := by
      intro f hf
      have hfl := encodeExtFrame_length_le N P₀.length Q₀.length pins.length (hfs_ok f hf)
      have hsum_le_Z : N + P₀.length + Q₀.length + pins.length + 2 ≤ 4 * (z.length + 2) := by omega
      have hpow : (N + P₀.length + Q₀.length + pins.length + 2) ^ 2 ≤ (4 * (z.length + 2)) ^ 2 :=
        Nat.pow_le_pow_left hsum_le_Z 2
      have hring : (4 * (z.length + 2)) ^ 2 = 16 * (z.length + 2) ^ 2 := by ring
      rw [hring] at hpow
      exact le_trans hfl (by omega)
    have hval_le : ∀ v ∈ (extStep^[t] a₀).2,
        (encodeOptNatList v).length ≤ 10 * (z.length + 2) ^ 2 := by
      intro v hv
      have hvl := encodeOptNatList_length_le N (hvs_ok v hv)
      have hpow : (N + 2) ^ 2 ≤ (z.length + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      exact le_trans hvl (Nat.mul_le_mul_left 10 hpow)
    have hsum_le : ∀ {α : Type} (L : List α) (g : α → List Bool) (M : ℕ),
        (∀ a ∈ L, (g a).length ≤ M) →
        (encodeList (L.map g)).length ≤ L.length * (2 * M + 2) := by
      intro α L g M hM
      induction L with
      | nil => simp
      | cons a as ih =>
        simp only [List.map_cons, encodeList_cons, List.length_cons, encodePair_length]
        have ha : (g a).length ≤ M := hM a (by simp)
        have ihas := ih (fun x hx => hM x (by simp [hx]))
        have hmul : (as.length + 1) * (2 * M + 2) = as.length * (2 * M + 2) + (2 * M + 2) :=
          Nat.succ_mul _ _
        rw [hmul]
        omega
    have hL1_le : (encodeList ((extStep^[t] a₀).1.map encodeExtFrame)).length ≤
        (3 * (z.length + 2)) * (2 * (60 * 16 * (z.length + 2) ^ 2) + 2) := by
      have hraw := hsum_le (extStep^[t] a₀).1 encodeExtFrame (60 * 16 * (z.length + 2) ^ 2) hframe_le
      have hlen1 : (extStep^[t] a₀).1.length ≤ 3 * (z.length + 2) := by
        dsimp only [a₀]; omega
      exact le_trans hraw (Nat.mul_le_mul_right _ hlen1)
    have hL2_le : (encodeList ((extStep^[t] a₀).2.map encodeOptNatList)).length ≤
        (2 * (z.length + 2)) * (2 * (10 * (z.length + 2) ^ 2) + 2) := by
      have hraw := hsum_le (extStep^[t] a₀).2 encodeOptNatList (10 * (z.length + 2) ^ 2) hval_le
      have hlen2 : (extStep^[t] a₀).2.length ≤ 2 * (z.length + 2) := by
        dsimp only [a₀]; omega
      exact le_trans hraw (Nat.mul_le_mul_right _ hlen2)
    dsimp [encodeExtState]
    simp only [encodePair_length, Polynomial.eval_mul, Polynomial.eval_ofNat,
      Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X]
    set Z := z.length + 2
    have hZ2 : 2 ≤ Z := by omega
    have hZ_pow : Z ^ 2 ≤ Z ^ 3 := Nat.le_mul_of_pos_right _ (by omega)
    have hZ_pow3 : Z ^ 3 ≤ Z ^ 4 := Nat.le_mul_of_pos_right _ (by omega)
    have hZ_pow1 : Z ≤ Z ^ 4 := le_trans (by
      have : Z ≤ Z * Z := Nat.le_mul_of_pos_right _ (by omega)
      have : Z * Z = Z ^ 2 := by ring
      omega) (le_trans hZ_pow hZ_pow3)
    have hL1_simp : (3 * Z) * (2 * (60 * 16 * Z ^ 2) + 2) = 5760 * Z ^ 3 + 6 * Z := by ring
    have hL2_simp : (2 * Z) * (2 * (10 * Z ^ 2) + 2) = 40 * Z ^ 3 + 4 * Z := by ring
    rw [hL1_simp] at hL1_le
    rw [hL2_simp] at hL2_le
    omega
  have huN_eq : natToUnaryBounded (encodePair (pairFst z) (pairFst (pairSnd z))) =
      List.replicate n true := by
    dsimp [z]
    simp only [pairFst_encodePair, pairSnd_encodePair, natToUnaryBounded_encodePair,
      bitsToNat_natToBits]
    rw [min_eq_right hn]
  let initFn : List Bool → List Bool := fun w =>
    let uB := pairFst w
    let nB := pairFst (pairSnd w)
    let P0B := pairFst (pairSnd (pairSnd w))
    let Q0B := pairFst (pairSnd (pairSnd (pairSnd w)))
    let pinsB := pairSnd (pairSnd (pairSnd (pairSnd w)))
    let f0 := encodePair [] (encodePair nB (encodePair nB (encodePair P0B (encodePair Q0B pinsB))))
    encodePair uB (encodePair (encodeList [f0]) [])
  let fuelFn : List Bool → List Bool := fun w =>
    let uN := natToUnaryBounded (encodePair (pairFst w) (pairFst (pairSnd w)))
    let uN2 := listAppend uN uN
    let uN4 := listAppend uN2 uN2
    let uN8 := listAppend uN4 uN4
    let uN16 := listAppend uN8 uN8
    true :: uN16
  have hfuel_eq : fuelFn z = List.replicate (16 * n + 1) true := by
    have h1 : ∀ a b, List.replicate a true ++ List.replicate b true = List.replicate (a + b) true :=
      fun a b => (List.replicate_add ..).symm
    dsimp only [fuelFn]
    rw [huN_eq]
    simp only [listAppend, h1, ← List.replicate_succ]
    congr 1; omega
  have hinit_eq : initFn z = encodeExtState uBound a₀ := by
    dsimp [initFn, z, a₀, encodeExtState]
    simp only [pairFst_encodePair, pairSnd_encodePair, List.map_cons, List.map_nil,
      encodeList_cons, encodeList_nil]
    rfl
  have hgw := guardedWhile_eq_whileFuel
    (init := initFn) (fuelFn := fuelFn) (step := tm2ExtStep) (cond := tm2ExtCond)
    (100000 * (Polynomial.X + 2) ^ 4)
    (encodeExtState uBound) (fun st => !st.1.isEmpty) extStep Inv z a₀ (16 * n + 1)
    hinit_eq hfuel_eq ha₀ hcond hstep hinv_step hbound
  have hwf := whileFuel_extStep_eq_iterate steps (16 * n + 1) a₀ (by omega)
    (by rw [hrun])
  dsimp [tm2ExtendResidues]
  change listHead (pairSnd (pairSnd (guardedWhile initFn fuelFn tm2ExtStep tm2ExtCond
    (100000 * (Polynomial.X + 2) ^ 4) z))) = _
  rw [hgw, hwf, hrun]
  dsimp only [encodeExtState]
  simp only [pairSnd_encodePair, List.map_cons, List.map_nil,
    listHead_encodeList_cons, extendResidues]

/-! ### `liftAbove` and `extendComplement` -/

noncomputable def tm2LiftAbove (w : List Bool) : List Bool :=
  let uBound := pairFst w
  let nBits := pairFst (pairSnd w)
  let shiftMBits := pairFst (pairSnd (pairSnd w))
  let rBits := pairSnd (pairSnd (pairSnd w))
  if decide (bitsToNat shiftMBits ≤ bitsToNat rBits) then rBits
  else
    let diff := natSubWithBound uBound shiftMBits rBits
    let num := natSubWithBound uBound (natAdd diff nBits) [true]
    let q := natDivWithBound uBound num nBits
    natAdd rBits (natMul nBits q)

theorem isPolyTimeFn_tm2LiftAbove : IsPolyTimeFn tm2LiftAbove := by
  have huB := IsPolyTimeFn.fst
  have hn := IsPolyTimeFn.snd.comp IsPolyTimeFn.fst
  have hshiftM := (IsPolyTimeFn.snd.comp IsPolyTimeFn.snd).comp IsPolyTimeFn.fst
  have hr := (IsPolyTimeFn.snd.comp IsPolyTimeFn.snd).comp IsPolyTimeFn.snd
  have hdiff := IsPolyTimeFn.natSubWithBound huB hshiftM hr
  have hnum := IsPolyTimeFn.natSubWithBound huB (hdiff.natAdd hn) (IsPolyTimeFn.const [true])
  have hq := IsPolyTimeFn.natDivWithBound huB hnum hn
  exact IsPolyTimeFn.ite (hshiftM.natLe hr) hr (hr.natAdd (hn.natMul hq))

theorem tm2LiftAbove_eq (uBound : List Bool) (n shiftM r : ℕ)
    (hn1 : 1 ≤ n) (_hr : r < n) (hBound : shiftM + n ≤ uBound.length) :
    tm2LiftAbove (encodePair uBound (encodePair (natToBits n)
      (encodePair (natToBits shiftM) (natToBits r)))) =
      natToBits (liftAbove n shiftM r) := by
  dsimp [tm2LiftAbove, liftAbove]
  simp only [pairFst_encodePair, pairSnd_encodePair, bitsToNat_natToBits]
  by_cases h : shiftM ≤ r
  · simp [h]
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hlt : r < shiftM := by omega
    have hdiff : natSubWithBound uBound (natToBits shiftM) (natToBits r) =
        natToBits (shiftM - r) :=
      natSubWithBound_eq (uBound := uBound) (a := shiftM) (b := r) (by omega) (by omega)
    have h1b : ([true] : List Bool) = natToBits 1 := by simp [natToBits]
    have hnum : natSubWithBound uBound (natToBits (shiftM - r + n)) [true] =
        natToBits (shiftM - r + n - 1) := by
      rw [h1b]
      exact natSubWithBound_eq (uBound := uBound) (a := shiftM - r + n) (b := 1)
        (by omega) (by omega)
    have hq : natDivWithBound uBound (natToBits (shiftM - r + n - 1)) (natToBits n) =
        natToBits ((shiftM - r + n - 1) / n) :=
      natDivWithBound_eq (uBound := uBound) (a := shiftM - r + n - 1) (b := n)
        (by omega) (by omega) hn1
    rw [hdiff]
    simp only [bitsToNat_natToBits]
    rw [hnum, hq]
    simp [bitsToNat_natToBits]

noncomputable def tm2ExtendComplement (z : List Bool) : List Bool :=
  let uBound := pairFst z
  let nBits := pairFst (pairSnd z)
  let P0Bits := pairFst (pairSnd (pairSnd z))
  let Q0Bits := pairFst (pairSnd (pairSnd (pairSnd z)))
  let Y0Bits := pairFst (pairSnd (pairSnd (pairSnd (pairSnd z))))
  let shiftMBits := pairSnd (pairSnd (pairSnd (pairSnd (pairSnd z))))
  if nBits.isEmpty then encodePair [] []
  else
    let Y0' := tm2ExactDedup Y0Bits
    let distinctOk := listAllWithEnv
      (fun p =>
        let env := pairFst p
        let y1 := pairSnd p
        listAllWithEnv
          (fun q =>
            let env2 := pairFst q
            let uB := pairFst (pairFst env2)
            let nB := pairSnd (pairFst env2)
            let y1' := pairSnd env2
            let y2 := pairSnd q
            !tm2NatEq (natModWithBound uB y1' nB) (natModWithBound uB y2 nB) || tm2NatEq y1' y2)
          (encodePair (encodePair (pairFst env) y1) (pairSnd env)))
      (encodePair (encodePair (encodePair uBound nBits) Y0') Y0')
    if !distinctOk then encodePair [] []
    else
      let mods := tm2ExactDedup (listMapWithEnv
        (fun p => natModWithBound (pairFst (pairFst p)) (pairSnd p) (pairSnd (pairFst p)))
        (encodePair (encodePair uBound nBits) Y0'))
      let extRes := tm2ExtendResidues (encodePair uBound (encodePair nBits (encodePair P0Bits (encodePair Q0Bits mods))))
      if (pairFst extRes).isEmpty then encodePair [] []
      else
        let R := pairSnd extRes
        let mapped := listMapWithEnv
          (fun p =>
            let env := pairFst p
            let uB := pairFst env
            let nB := pairFst (pairSnd env)
            let shiftMB := pairFst (pairSnd (pairSnd env))
            let Y0'' := pairSnd (pairSnd (pairSnd env))
            let rB := pairSnd p
            let hits := listFilterWithEnv
              (fun q => tm2NatEq (natModWithBound (pairFst (pairFst (pairFst q))) (pairSnd q)
                (pairSnd (pairFst (pairFst q)))) (pairSnd (pairFst q)))
              (encodePair (encodePair (encodePair uB nB) rB) Y0'')
            if hits.isEmpty then tm2LiftAbove (encodePair uB (encodePair nB (encodePair shiftMB rB)))
            else listHead hits)
          (encodePair (encodePair uBound (encodePair nBits (encodePair shiftMBits Y0'))) R)
        encodePair [true] mapped

theorem isPolyTimeFn_tm2ExtendComplement : IsPolyTimeFn tm2ExtendComplement := by
  have huB := IsPolyTimeFn.fst
  have hn := IsPolyTimeFn.snd.comp IsPolyTimeFn.fst
  have hP0 := (IsPolyTimeFn.snd.comp IsPolyTimeFn.snd).comp IsPolyTimeFn.fst
  have hQ0 := ((IsPolyTimeFn.snd.comp IsPolyTimeFn.snd).comp IsPolyTimeFn.snd).comp IsPolyTimeFn.fst
  have hY0 := (((IsPolyTimeFn.snd.comp IsPolyTimeFn.snd).comp IsPolyTimeFn.snd).comp IsPolyTimeFn.snd).comp IsPolyTimeFn.fst
  have hshiftM := (((IsPolyTimeFn.snd.comp IsPolyTimeFn.snd).comp IsPolyTimeFn.snd).comp IsPolyTimeFn.snd).comp IsPolyTimeFn.snd
  have hY0' := hY0.comp isPolyTimeFn_tm2ExactDedup
  have hInnerAll : IsPolyTimeFn (fun q =>
      [!tm2NatEq (natModWithBound (pairFst (pairFst (pairFst q))) (pairSnd (pairFst q))
        (pairSnd (pairFst (pairFst q))))
        (natModWithBound (pairFst (pairFst (pairFst q))) (pairSnd q)
          (pairSnd (pairFst (pairFst q)))) ||
       tm2NatEq (pairSnd (pairFst q)) (pairSnd q)]) := by
    have quB := (IsPolyTimeFn.fst.comp IsPolyTimeFn.fst).comp IsPolyTimeFn.fst
    have qnB := (IsPolyTimeFn.fst.comp IsPolyTimeFn.fst).comp IsPolyTimeFn.snd
    have qy1 := IsPolyTimeFn.fst.comp IsPolyTimeFn.snd
    have qy2 := IsPolyTimeFn.snd
    have hm1 := IsPolyTimeFn.natModWithBound quB qy1 qnB
    have hm2 := IsPolyTimeFn.natModWithBound quB qy2 qnB
    exact IsPolyTimeFn.boolOr (IsPolyTimeFn.boolNot (IsPolyTimeFn.tm2NatEq hm1 hm2))
      (IsPolyTimeFn.tm2NatEq qy1 qy2)
  have hOuterPred : IsPolyTimeFn (fun p =>
      [listAllWithEnv
        (fun q =>
          !tm2NatEq (natModWithBound (pairFst (pairFst (pairFst q))) (pairSnd (pairFst q))
            (pairSnd (pairFst (pairFst q))))
            (natModWithBound (pairFst (pairFst (pairFst q))) (pairSnd q)
              (pairSnd (pairFst (pairFst q)))) ||
           tm2NatEq (pairSnd (pairFst q)) (pairSnd q))
        (encodePair (encodePair (pairFst (pairFst p)) (pairSnd p)) (pairSnd (pairFst p)))]) := by
    have pEnv := IsPolyTimeFn.fst
    have py1 := IsPolyTimeFn.snd
    have arg := ((pEnv.comp IsPolyTimeFn.fst).pair py1).pair (pEnv.comp IsPolyTimeFn.snd)
    exact arg.comp (IsPolyTimeFn.listAllWithEnv hInnerAll)
  have hDistinct := (((huB.pair hn).pair hY0').pair hY0').comp (IsPolyTimeFn.listAllWithEnv hOuterPred)
  have hModMap : IsPolyTimeFn (fun p =>
      natModWithBound (pairFst (pairFst p)) (pairSnd p) (pairSnd (pairFst p))) :=
    IsPolyTimeFn.natModWithBound (IsPolyTimeFn.fst.comp IsPolyTimeFn.fst)
      IsPolyTimeFn.snd (IsPolyTimeFn.fst.comp IsPolyTimeFn.snd)
  have hMods := (((huB.pair hn).pair hY0').comp (IsPolyTimeFn.listMapWithEnv hModMap)).comp
    isPolyTimeFn_tm2ExactDedup
  have hExt := (huB.pair (hn.pair (hP0.pair (hQ0.pair hMods)))).comp isPolyTimeFn_tm2ExtendResidues
  have hHitsPred : IsPolyTimeFn (fun q =>
      [tm2NatEq (natModWithBound (pairFst (pairFst (pairFst q))) (pairSnd q)
        (pairSnd (pairFst (pairFst q)))) (pairSnd (pairFst q))]) :=
    IsPolyTimeFn.tm2NatEq
      (IsPolyTimeFn.natModWithBound
        ((IsPolyTimeFn.fst.comp IsPolyTimeFn.fst).comp IsPolyTimeFn.fst)
        IsPolyTimeFn.snd
        ((IsPolyTimeFn.fst.comp IsPolyTimeFn.fst).comp IsPolyTimeFn.snd))
      (IsPolyTimeFn.fst.comp IsPolyTimeFn.snd)
  have hElemMap : IsPolyTimeFn (fun p =>
      let env := pairFst p
      let uB := pairFst env
      let nB := pairFst (pairSnd env)
      let shiftMB := pairFst (pairSnd (pairSnd env))
      let Y0'' := pairSnd (pairSnd (pairSnd env))
      let rB := pairSnd p
      let hits := listFilterWithEnv
        (fun q => tm2NatEq (natModWithBound (pairFst (pairFst (pairFst q))) (pairSnd q)
          (pairSnd (pairFst (pairFst q)))) (pairSnd (pairFst q)))
        (encodePair (encodePair (encodePair uB nB) rB) Y0'')
      if hits.isEmpty then tm2LiftAbove (encodePair uB (encodePair nB (encodePair shiftMB rB)))
      else listHead hits) := by
    have pEnv := IsPolyTimeFn.fst
    have puB := pEnv.comp IsPolyTimeFn.fst
    have pnB := (pEnv.comp IsPolyTimeFn.snd).comp IsPolyTimeFn.fst
    have pshift := ((pEnv.comp IsPolyTimeFn.snd).comp IsPolyTimeFn.snd).comp IsPolyTimeFn.fst
    have pY0 := ((pEnv.comp IsPolyTimeFn.snd).comp IsPolyTimeFn.snd).comp IsPolyTimeFn.snd
    have prB := IsPolyTimeFn.snd
    have hHits := (((puB.pair pnB).pair prB).pair pY0).comp (IsPolyTimeFn.listFilterWithEnv hHitsPred)
    have hLift := (puB.pair (pnB.pair (pshift.pair prB))).comp isPolyTimeFn_tm2LiftAbove
    exact IsPolyTimeFn.ite hHits.isEmpty hLift hHits.listHead
  have hMapped := ((huB.pair (hn.pair (hshiftM.pair hY0'))).pair (hExt.comp IsPolyTimeFn.snd)).comp
    (IsPolyTimeFn.listMapWithEnv hElemMap)
  have hNone := IsPolyTimeFn.const (encodePair [] [])
  exact IsPolyTimeFn.ite hn.isEmpty hNone
    (IsPolyTimeFn.ite (IsPolyTimeFn.boolNot hDistinct) hNone
      (IsPolyTimeFn.ite (hExt.comp IsPolyTimeFn.fst).isEmpty hNone
        ((IsPolyTimeFn.const [true]).pair hMapped)))

private lemma find?_eq_head?_filter {α : Type*} (p : α → Bool) (L : List α) :
    L.find? p = (L.filter p).head? := by
  induction L with
  | nil => rfl
  | cons a t ih =>
    rw [List.find?_cons, List.filter_cons]
    cases p a
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih
    · rfl

private lemma extFilterModEq_eq (uBound : List Bool) (m r : ℕ) (L : List ℕ)
    (hm1 : 1 ≤ m) (hm : m ≤ uBound.length) (hL : ∀ y ∈ L, y ≤ uBound.length) :
    listFilterWithEnv
      (fun q => tm2NatEq (natModWithBound (pairFst (pairFst (pairFst q))) (pairSnd q)
        (pairSnd (pairFst (pairFst q)))) (pairSnd (pairFst q)))
      (encodePair (encodePair (encodePair uBound (natToBits m)) (natToBits r))
        (encodeList (L.map natToBits))) =
      encodeList ((L.filter (fun y => y % m == r)).map natToBits) := by
  rw [listFilterWithEnv_encodeList]
  congr 1
  induction L with
  | nil => simp
  | cons y ys ihy =>
    have hy_le : y ≤ uBound.length := hL y (by simp)
    have hmy := natModWithBound_eq hy_le hm hm1
    have hhead : tm2NatEq (natModWithBound (pairFst (pairFst (pairFst (encodePair
        (encodePair (encodePair uBound (natToBits m)) (natToBits r)) (natToBits y)))))
        (pairSnd (encodePair (encodePair (encodePair uBound (natToBits m)) (natToBits r)) (natToBits y)))
        (pairSnd (pairFst (pairFst (encodePair
          (encodePair (encodePair uBound (natToBits m)) (natToBits r)) (natToBits y))))))
        (pairSnd (pairFst (encodePair
          (encodePair (encodePair uBound (natToBits m)) (natToBits r)) (natToBits y)))) =
        decide (y % m = r) := by
      simp only [pairFst_encodePair, pairSnd_encodePair, hmy, tm2NatEq_iff, bitsToNat_natToBits]
    have ihy' := ihy (fun a ha => hL a (by simp [ha]))
    rw [List.map_cons, List.filter_cons, List.filter_cons, hhead]
    by_cases hyr : y % m = r
    · rw [ite_eq_left (by simp [hyr]), ite_eq_left (by simp [hyr]), List.map_cons, ihy']
    · rw [ite_eq_right (by simp [hyr]), ite_eq_right (by simp [hyr]), ihy']

theorem tm2ExtendComplement_eq (uBound : List Bool) (n : ℕ) (P₀ Q₀ Y₀ : List ℕ) (shiftM : ℕ)
    (hn : n ≤ uBound.length)
    (hPB : ∀ p ∈ P₀, p ≤ uBound.length)
    (hQB : ∀ q ∈ Q₀, q ≤ uBound.length)
    (hYB : ∀ y ∈ Y₀, y ≤ uBound.length)
    (hBound : shiftM + n ≤ uBound.length) :
    tm2ExtendComplement (encodePair uBound (encodePair (natToBits n)
      (encodePair (encodeNatWord P₀) (encodePair (encodeNatWord Q₀)
        (encodePair (encodeNatWord Y₀) (natToBits shiftM)))))) =
      encodeOptNatList (extendComplement n P₀ Q₀ Y₀ shiftM) := by
  dsimp [tm2ExtendComplement, extendComplement]
  simp only [pairFst_encodePair, pairSnd_encodePair]
  cases n with
  | zero =>
    have h0 : natToBits 0 = [] := by rw [natToBits]
    simp [h0, encodeOptNatList]
  | succ n' =>
    set m := n' + 1
    have hm1 : 1 ≤ m := by omega
    have hm_ne : (natToBits m).isEmpty = false := by rw [natToBits]; simp
    rw [ite_eq_right (by simp [hm_ne]), tm2ExactDedup_encodeNatWord]
    set Y₀' := Y₀.dedup
    have hY'B : ∀ y ∈ Y₀', y ≤ uBound.length := fun y hy => hYB y (List.mem_dedup.mp hy)
    have hdist_eq : listAllWithEnv
        (fun p => listAllWithEnv
          (fun q =>
            !tm2NatEq (natModWithBound (pairFst (pairFst (pairFst q))) (pairSnd (pairFst q))
              (pairSnd (pairFst (pairFst q))))
              (natModWithBound (pairFst (pairFst (pairFst q))) (pairSnd q)
                (pairSnd (pairFst (pairFst q)))) ||
             tm2NatEq (pairSnd (pairFst q)) (pairSnd q))
          (encodePair (encodePair (pairFst (pairFst p)) (pairSnd p)) (pairSnd (pairFst p))))
        (encodePair (encodePair (encodePair uBound (natToBits m)) (encodeNatWord Y₀')) (encodeNatWord Y₀')) =
        Y₀'.all (fun y₁ => Y₀'.all (fun y₂ => (y₁ % m != y₂ % m) || (y₁ == y₂))) := by
      unfold encodeNatWord
      rw [listAllWithEnv_encodeList, List.all_map]
      refine list_all_congr fun y₁ hy₁ => ?_
      simp only [Function.comp_def, pairFst_encodePair, pairSnd_encodePair]
      rw [listAllWithEnv_encodeList, List.all_map]
      refine list_all_congr fun y₂ hy₂ => ?_
      have hm1_y := natModWithBound_eq (hY'B y₁ hy₁) hn hm1
      have hm2_y := natModWithBound_eq (hY'B y₂ hy₂) hn hm1
      simp only [Function.comp_def, pairFst_encodePair, pairSnd_encodePair, hm1_y, hm2_y,
        tm2NatEq_iff, bitsToNat_natToBits]
      by_cases h1 : y₁ % m = y₂ % m <;> by_cases h2 : y₁ = y₂ <;> simp [h1, h2]
    rw [hdist_eq]
    by_cases hdist : Y₀'.all (fun y₁ => Y₀'.all (fun y₂ => (y₁ % m != y₂ % m) || (y₁ == y₂)))
    · rw [ite_eq_right (by simp [hdist])]
      have hmods_eq : tm2ExactDedup (listMapWithEnv
          (fun p => natModWithBound (pairFst (pairFst p)) (pairSnd p) (pairSnd (pairFst p)))
          (encodePair (encodePair uBound (natToBits m)) (encodeNatWord Y₀'))) =
          encodeNatWord ((Y₀'.map (· % m)).dedup) := by
        have hmap : listMapWithEnv
            (fun p => natModWithBound (pairFst (pairFst p)) (pairSnd p) (pairSnd (pairFst p)))
            (encodePair (encodePair uBound (natToBits m)) (encodeNatWord Y₀')) =
            encodeNatWord (Y₀'.map (· % m)) := by
          unfold encodeNatWord
          rw [listMapWithEnv_encodeList, List.map_map, List.map_map]
          congr 1
          refine List.map_congr_left fun y hy => ?_
          simp only [Function.comp_def, pairFst_encodePair, pairSnd_encodePair]
          exact natModWithBound_eq (hY'B y hy) hn hm1
        rw [hmap, tm2ExactDedup_encodeNatWord]
      rw [hmods_eq]
      have hpins_lt : ∀ k ∈ (Y₀'.map (· % m)).dedup, k < m := by
        intro k hk
        rw [List.mem_dedup, List.mem_map] at hk
        rcases hk with ⟨y, _, rfl⟩
        exact Nat.mod_lt _ (by omega)
      rw [tm2ExtendResidues_eq uBound m P₀ Q₀ ((Y₀'.map (· % m)).dedup) hm1 hn hPB hQB hpins_lt]
      simp only [m, beq_iff_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        ↓reduceIte, hdist]
      cases hres : extendResidues m P₀ Q₀ ((Y₀'.map (· % m)).dedup) with
      | none => simp [encodeOptNatList]
      | some R =>
        simp only [encodeOptNatList, pairFst_encodePair, pairSnd_encodePair,
          List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, Option.map_some]
        have hR_lt : ∀ r ∈ R, r < m := by
          have h1 := extendResiduesFuel_bounds m m P₀ Q₀ ((Y₀'.map (· % m)).dedup) R hm1 hpins_lt
            (by simpa [extendResidues] using hres)
          exact h1.2
        congr 1
        unfold encodeNatWord
        rw [listMapWithEnv_encodeList, List.map_map, List.map_map]
        congr 1
        refine List.map_congr_left fun r hr => ?_
        have hr_lt : r < m := hR_lt r hr
        simp only [Function.comp_def, pairFst_encodePair, pairSnd_encodePair]
        rw [extFilterModEq_eq uBound m r Y₀' hm1 hn hY'B, find?_eq_head?_filter]
        cases hf : Y₀'.filter (fun y => y % m == r) with
        | nil =>
          simp only [List.map_nil, encodeList_nil, List.isEmpty_nil, ↓reduceIte, List.head?_nil]
          exact tm2LiftAbove_eq uBound m shiftM r hm1 hr_lt hBound
        | cons y ys =>
          simp only [List.map_cons, encodeList_cons, List.isEmpty_cons, Bool.false_eq_true,
            ↓reduceIte, List.head?_cons]
          rw [← encodeList_cons, listHead_encodeList_cons]
    · have hdist_f : Y₀'.all (fun y₁ => Y₀'.all (fun y₂ => (y₁ % m != y₂ % m) || (y₁ == y₂))) = false :=
        Bool.eq_false_iff.mpr hdist
      rw [ite_eq_left (by simp [hdist_f])]
      simp [encodeOptNatList, hdist_f, m]

end ExtendResiduesAndComplement

/-! ## Section 5: `TM2` Unary Cap-2 Solver (`computeRowP1`, `solveUnaryRow`, `solveUnaryCap2Fixed`, `solveUnaryCap2AtOrder`) -/

section UnarySolverTM2

private lemma liftAbove_lt_add {n shiftM r : ℕ} (_hn1 : 1 ≤ n) (hr : r < n) :
    liftAbove n shiftM r < shiftM + n := by
  by_cases h : shiftM ≤ r
  · simp only [liftAbove, h, ↓reduceIte]
    omega
  · simp only [liftAbove, h, ↓reduceIte]
    have h1 : ((shiftM - r + n - 1) / n) * n ≤ shiftM - r + n - 1 :=
      Nat.div_mul_le_self _ _
    have h2 : n * ((shiftM - r + n - 1) / n) ≤ shiftM - r + n - 1 :=
      Nat.mul_div_le _ _
    omega

private lemma extendComplement_mem_bound {n : ℕ} {P₀ Q₀ Y₀ : List ℕ} {shiftM B : ℕ} {Y : List ℕ}
    (hext : extendComplement n P₀ Q₀ Y₀ shiftM = some Y)
    (hY0 : ∀ y ∈ Y₀, y ≤ B) (hBound : shiftM + n ≤ B) :
    1 ≤ n ∧ ∀ y ∈ Y, y ≤ B := by
  cases n with
  | zero => simp [extendComplement] at hext
  | succ n' =>
    set m := n' + 1
    have hm1 : 1 ≤ m := by omega
    refine ⟨hm1, ?_⟩
    dsimp [extendComplement] at hext
    by_cases hdist : Y₀.dedup.all fun y₁ => Y₀.dedup.all fun y₂ => (y₁ % m != y₂ % m) || (y₁ == y₂)
    · rw [ite_eq_left hdist] at hext
      cases hres : extendResidues m P₀ Q₀ ((Y₀.dedup.map (· % m)).dedup) with
      | none => simp [hres] at hext
      | some R =>
        simp only [hres, Option.map_some, Option.some.injEq] at hext
        subst hext
        have hpins_lt : ∀ k ∈ (Y₀.dedup.map (· % m)).dedup, k < m := by
          intro k hk
          rw [List.mem_dedup, List.mem_map] at hk
          rcases hk with ⟨y, _, rfl⟩
          exact Nat.mod_lt _ (by omega)
        have hR_lt : ∀ r ∈ R, r < m :=
          (extendResiduesFuel_bounds m m P₀ Q₀ ((Y₀.dedup.map (· % m)).dedup) R hm1 hpins_lt
            (by simpa [extendResidues] using hres)).2
        intro y hy
        rw [List.mem_map] at hy
        rcases hy with ⟨r, hrR, rfl⟩
        cases hf : Y₀.dedup.find? (fun y => y % m == r) with
        | some y₀ =>
          have hy0 : y₀ ∈ Y₀ := List.mem_dedup.mp (List.mem_of_find?_eq_some hf)
          exact hY0 y₀ hy0
        | none =>
          exact le_of_lt (lt_of_lt_of_le (liftAbove_lt_add hm1 (hR_lt r hrR)) hBound)
    · rw [ite_eq_right hdist] at hext; simp at hext

/-! ### `tm2ListDrop`: drop `u.length` elements from an `encodeList` -/

noncomputable def tm2ListDrop (z : List Bool) : List Bool :=
  pairSnd (guardedWhile id pairFst
    (fun s => encodePair (pairFst s).tail (listTail (pairSnd s)))
    (fun s => !(pairFst s).isEmpty)
    (Polynomial.X + Polynomial.C 4) z)

theorem isPolyTimeFn_tm2ListDrop : IsPolyTimeFn tm2ListDrop := by
  have hstep : IsPolyTimeFn (fun s => encodePair (pairFst s).tail (listTail (pairSnd s))) :=
    IsPolyTimeFn.fst.tail.pair IsPolyTimeFn.snd.listTail
  have hcond : IsPolyTimeFn (fun s => [!(pairFst s).isEmpty]) :=
    IsPolyTimeFn.boolNot IsPolyTimeFn.fst.isEmpty
  exact (IsPolyTimeFn.guardedWhile (Polynomial.X + Polynomial.C 4)
    IsPolyTimeFn.id IsPolyTimeFn.fst hstep hcond).comp IsPolyTimeFn.snd

theorem tm2ListDrop_eq (k : ℕ) (L : List (List Bool)) :
    tm2ListDrop (encodePair (List.replicate k true) (encodeList L)) = encodeList (L.drop k) := by
  let z := encodePair (List.replicate k true) (encodeList L)
  let enc : ℕ × List (List Bool) → List Bool := fun st =>
    encodePair (List.replicate st.1 true) (encodeList st.2)
  let cond₀ : ℕ × List (List Bool) → Bool := fun st => decide (0 < st.1)
  let step₀ : ℕ × List (List Bool) → ℕ × List (List Bool) := fun st =>
    (st.1 - 1, st.2.tail)
  let Inv : ℕ × List (List Bool) → Prop := fun st =>
    st.1 ≤ k ∧ (encodeList st.2).length ≤ (encodeList L).length
  have hinit : id z = enc (k, L) := rfl
  have hfuel : pairFst z = List.replicate k true := pairFst_encodePair _ _
  have ha₀ : Inv (k, L) := ⟨le_rfl, le_rfl⟩
  have hcond : ∀ st, Inv st → (!(pairFst (enc st)).isEmpty) = cond₀ st := by
    intro ⟨m, xs⟩ _
    cases m <;> simp [enc, cond₀]
  have hstep : ∀ st, Inv st → cond₀ st = true →
      (fun s => encodePair (pairFst s).tail (listTail (pairSnd s))) (enc st) = enc (step₀ st) := by
    intro ⟨m, xs⟩ _ hm
    simp only [cond₀, decide_eq_true_eq] at hm
    rcases m with _ | m'
    · omega
    · simp only [enc, step₀, pairFst_encodePair, pairSnd_encodePair, List.replicate_succ,
        List.tail_cons, Nat.add_sub_cancel]
      cases xs with
      | nil => simp [listTail, pairSnd]; rfl
      | cons a as => rw [listTail_encodeList_cons]; rfl
  have hinv : ∀ st, Inv st → cond₀ st = true → Inv (step₀ st) := by
    intro ⟨m, xs⟩ ⟨hm1, hm2⟩ hpos
    simp only [cond₀, decide_eq_true_eq] at hpos
    dsimp only [step₀]
    dsimp only at hm2
    refine ⟨by omega, ?_⟩
    cases xs with
    | nil => simp at hm2 ⊢
    | cons a as =>
      simp only [List.tail_cons, encodeList_cons, List.length_cons, encodePair_length] at hm2 ⊢
      omega
  have hbound : ∀ st, Inv st → cond₀ st = true →
      (enc st).length ≤ (Polynomial.X + Polynomial.C 4).eval z.length := by
    intro ⟨m, xs⟩ ⟨hm1, hm2⟩ _
    dsimp only [enc, z]
    dsimp only at hm2
    simp only [encodePair_length, List.length_replicate, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_C]
    omega
  have hgw := guardedWhile_eq_whileFuel
    (init := id) (fuelFn := pairFst)
    (step := fun s => encodePair (pairFst s).tail (listTail (pairSnd s)))
    (cond := fun s => !(pairFst s).isEmpty)
    (Polynomial.X + Polynomial.C 4) enc cond₀ step₀ Inv
    z (k, L) k hinit hfuel ha₀ hcond hstep hinv hbound
  have hwf : ∀ m (xs : List (List Bool)),
      whileFuel cond₀ step₀ m (m, xs) = (0, xs.drop m) := by
    intro m; induction m with
    | zero => intro xs; simp [whileFuel]
    | succ m' ih =>
      intro xs
      cases xs with
      | nil => simp [whileFuel, cond₀, step₀, ih]
      | cons a as => simp [whileFuel, cond₀, step₀, ih]
  dsimp [tm2ListDrop]
  rw [hgw, hwf k L]
  simp [enc]

/-! ### `tm2ComputeRowP1` -/

noncomputable def tm2ComputeRowP1Inner (pp : List Bool) : List Bool :=
  let env2 := pairFst pp
  let uB2 := pairFst env2
  let nB2 := pairFst (pairSnd env2)
  let yB2 := pairSnd (pairSnd env2)
  let pB := pairSnd pp
  let sumB := natAdd yB2 pB
  let qB := natDivWithBound uB2 sumB nB2
  let remB := natModWithBound uB2 sumB nB2
  let tRange := natRange (natToUnaryBounded (encodePair uB2 qB))
  listMapWithEnv
    (fun pt =>
      let e3 := pairFst pt
      natAdd (pairFst e3) (natMul (pairSnd pt) (pairSnd e3)))
    (encodePair (encodePair remB nB2) tRange)

private lemma isPolyTimeFn_tm2ComputeRowP1Inner : IsPolyTimeFn tm2ComputeRowP1Inner := by
  have hInnerMap : IsPolyTimeFn (fun pt =>
      natAdd (pairFst (pairFst pt)) (natMul (pairSnd pt) (pairSnd (pairFst pt)))) :=
    (IsPolyTimeFn.fst.comp IsPolyTimeFn.fst).natAdd
      (IsPolyTimeFn.snd.natMul (IsPolyTimeFn.fst.comp IsPolyTimeFn.snd))
  have puB := IsPolyTimeFn.fst.comp IsPolyTimeFn.fst
  have pnB := (IsPolyTimeFn.fst.comp IsPolyTimeFn.snd).comp IsPolyTimeFn.fst
  have pyB := (IsPolyTimeFn.fst.comp IsPolyTimeFn.snd).comp IsPolyTimeFn.snd
  have ppB := IsPolyTimeFn.snd
  have psum := pyB.natAdd ppB
  have pq := IsPolyTimeFn.natDivWithBound puB psum pnB
  have prem := IsPolyTimeFn.natModWithBound puB psum pnB
  have ptRange := (IsPolyTimeFn.natToUnaryBounded puB pq).natRange
  exact ((prem.pair pnB).pair ptRange).comp (IsPolyTimeFn.listMapWithEnv hInnerMap)

noncomputable def tm2ComputeRowP1Outer (py : List Bool) : List Bool :=
  let env := pairFst py
  let uB1 := pairFst env
  let nB1 := pairFst (pairSnd env)
  let P0B1 := pairSnd (pairSnd env)
  let yB := pairSnd py
  listFlatMapWithEnv tm2ComputeRowP1Inner (encodePair (encodePair uB1 (encodePair nB1 yB)) P0B1)

private lemma isPolyTimeFn_tm2ComputeRowP1Outer : IsPolyTimeFn tm2ComputeRowP1Outer := by
  have quB := IsPolyTimeFn.fst.comp IsPolyTimeFn.fst
  have qnB := (IsPolyTimeFn.fst.comp IsPolyTimeFn.snd).comp IsPolyTimeFn.fst
  have qP0B := (IsPolyTimeFn.fst.comp IsPolyTimeFn.snd).comp IsPolyTimeFn.snd
  have qyB := IsPolyTimeFn.snd
  exact ((quB.pair (qnB.pair qyB)).pair qP0B).comp
    (IsPolyTimeFn.listFlatMapWithEnv isPolyTimeFn_tm2ComputeRowP1Inner)

/-- TM2 implementation of `computeRowP1 n P₀ Y` on
    `encodePair uBound (encodePair nBits (encodePair P₀Bits YBits))`. -/
noncomputable def tm2ComputeRowP1 (z : List Bool) : List Bool :=
  let uB := pairFst z
  let nB := pairFst (pairSnd z)
  let P0B := pairFst (pairSnd (pairSnd z))
  let YB := pairSnd (pairSnd (pairSnd z))
  tm2ExactDedup (listFlatMapWithEnv tm2ComputeRowP1Outer
    (encodePair (encodePair uB (encodePair nB P0B)) YB))

theorem isPolyTimeFn_tm2ComputeRowP1 : IsPolyTimeFn tm2ComputeRowP1 := by
  have huB := IsPolyTimeFn.fst
  have hnB := IsPolyTimeFn.snd.comp IsPolyTimeFn.fst
  have hP0B := (IsPolyTimeFn.snd.comp IsPolyTimeFn.snd).comp IsPolyTimeFn.fst
  have hYB := (IsPolyTimeFn.snd.comp IsPolyTimeFn.snd).comp IsPolyTimeFn.snd
  exact (((huB.pair (hnB.pair hP0B)).pair hYB).comp
    (IsPolyTimeFn.listFlatMapWithEnv isPolyTimeFn_tm2ComputeRowP1Outer)).comp
    isPolyTimeFn_tm2ExactDedup

theorem tm2ComputeRowP1_eq (uBound : List Bool) (n : ℕ) (P₀ Y : List ℕ)
    (hn1 : 1 ≤ n) (hn : n ≤ uBound.length)
    (hSumB : ∀ y ∈ Y, ∀ p ∈ P₀, y + p ≤ uBound.length) :
    tm2ComputeRowP1 (encodePair uBound (encodePair (natToBits n)
      (encodePair (encodeNatWord P₀) (encodeNatWord Y)))) =
      encodeNatWord (computeRowP1 n P₀ Y) := by
  dsimp [tm2ComputeRowP1, computeRowP1]
  simp only [pairFst_encodePair, pairSnd_encodePair]
  have hraw :
      listFlatMapWithEnv tm2ComputeRowP1Outer
        (encodePair (encodePair uBound (encodePair (natToBits n) (encodeNatWord P₀)))
          (encodeNatWord Y)) =
      encodeNatWord (Y.flatMap fun y => P₀.flatMap fun p =>
        (List.range ((y + p) / n)).map fun t => (y + p) % n + t * n) := by
    unfold encodeNatWord
    rw [listFlatMapWithEnv, listMapWithEnv_encodeList]
    have hY : List.map (fun y => tm2ComputeRowP1Outer (encodePair
        (encodePair uBound (encodePair (natToBits n) (encodeList (P₀.map natToBits)))) y))
        (Y.map natToBits) =
        (Y.map (fun y => (P₀.flatMap fun p =>
          (List.range ((y + p) / n)).map fun t => (y + p) % n + t * n).map natToBits)).map encodeList := by
      rw [List.map_map, List.map_map]
      refine List.map_congr_left fun y hy => ?_
      dsimp [tm2ComputeRowP1Outer]
      simp only [pairFst_encodePair, pairSnd_encodePair]
      rw [listFlatMapWithEnv, listMapWithEnv_encodeList]
      have hP : List.map (fun p => tm2ComputeRowP1Inner (encodePair
          (encodePair uBound (encodePair (natToBits n) (natToBits y))) p)) (P₀.map natToBits) =
          (P₀.map (fun p => ((List.range ((y + p) / n)).map
            fun t => (y + p) % n + t * n).map natToBits)).map encodeList := by
        rw [List.map_map, List.map_map]
        refine List.map_congr_left fun p hp => ?_
        dsimp [tm2ComputeRowP1Inner]
        have hsum := hSumB y hy p hp
        have hadd : natToBits (bitsToNat (natToBits y) + bitsToNat (natToBits p)) = natToBits (y + p) := by
          simp [bitsToNat_natToBits]
        have hdiv : natDivWithBound uBound (natToBits (y + p)) (natToBits n) = natToBits ((y + p) / n) :=
          natDivWithBound_eq hsum hn hn1
        have hmod : natModWithBound uBound (natToBits (y + p)) (natToBits n) = natToBits ((y + p) % n) :=
          natModWithBound_eq hsum hn hn1
        have hqle : (y + p) / n ≤ uBound.length := le_trans (Nat.div_le_self _ _) hsum
        have hrng : natRange (natToUnaryBounded (encodePair uBound (natToBits ((y + p) / n)))) =
            encodeList ((List.range ((y + p) / n)).map natToBits) := by
          rw [natToUnaryBounded_encodePair, bitsToNat_natToBits, min_eq_right hqle, natRange_replicate]
        simp only [pairFst_encodePair, pairSnd_encodePair]
        rw [hadd, hdiv, hmod, hrng, listMapWithEnv_encodeList, List.map_map, List.map_map]
        congr 1
        refine List.map_congr_left fun t _ => ?_
        simp [pairFst_encodePair, pairSnd_encodePair, bitsToNat_natToBits]
      rw [hP, listFlatten_encodeList]
      congr 1
      simp only [List.map_flatMap]
      rfl
    rw [hY, listFlatten_encodeList]
    congr 1
    simp only [List.map_flatMap]
    rfl
  rw [hraw, tm2ExactDedup_encodeNatWord]

/-! ### `tm2NoBlockedPairs` -/

noncomputable def tm2NoBlockedInner (pp : List Bool) : Bool :=
  let env3 := pairFst pp
  let uB3 := pairFst (pairFst env3)
  let nB3 := pairSnd (pairFst env3)
  let yB3 := pairFst (pairSnd env3)
  let kB3 := pairSnd (pairSnd env3)
  let pB := pairSnd pp
  let sumB := natAdd yB3 pB
  !tm2NatEq (natModWithBound uB3 sumB nB3) (natModWithBound uB3 kB3 nB3) ||
    !decide (bitsToNat sumB ≤ bitsToNat kB3)

private lemma isPolyTimeFn_tm2NoBlockedInner : IsPolyTimeFn (fun pp => [tm2NoBlockedInner pp]) := by
  have env3 := IsPolyTimeFn.fst
  have uB3 := (env3.comp IsPolyTimeFn.fst).comp IsPolyTimeFn.fst
  have nB3 := (env3.comp IsPolyTimeFn.fst).comp IsPolyTimeFn.snd
  have yB3 := (env3.comp IsPolyTimeFn.snd).comp IsPolyTimeFn.fst
  have kB3 := (env3.comp IsPolyTimeFn.snd).comp IsPolyTimeFn.snd
  have pB := IsPolyTimeFn.snd
  have sumB := yB3.natAdd pB
  exact IsPolyTimeFn.boolOr
    (IsPolyTimeFn.boolNot (IsPolyTimeFn.tm2NatEq
      (IsPolyTimeFn.natModWithBound uB3 sumB nB3) (IsPolyTimeFn.natModWithBound uB3 kB3 nB3)))
    (IsPolyTimeFn.boolNot (sumB.natLe kB3))

noncomputable def tm2NoBlockedMid (py : List Bool) : Bool :=
  let env2 := pairFst py
  let yB := pairSnd py
  listAllWithEnv tm2NoBlockedInner
    (encodePair (encodePair (pairFst env2) (encodePair yB (pairSnd (pairSnd env2))))
      (pairFst (pairSnd env2)))

private lemma isPolyTimeFn_tm2NoBlockedMid : IsPolyTimeFn (fun py => [tm2NoBlockedMid py]) := by
  have env2 := IsPolyTimeFn.fst
  have un2 := env2.comp IsPolyTimeFn.fst
  have P0k := env2.comp IsPolyTimeFn.snd
  have yB := IsPolyTimeFn.snd
  exact ((un2.pair (yB.pair (P0k.comp IsPolyTimeFn.snd))).pair (P0k.comp IsPolyTimeFn.fst)).comp
    (IsPolyTimeFn.listAllWithEnv isPolyTimeFn_tm2NoBlockedInner)

noncomputable def tm2NoBlockedOuter (pk : List Bool) : Bool :=
  let env1 := pairFst pk
  let kB := pairSnd pk
  listAllWithEnv tm2NoBlockedMid
    (encodePair (encodePair (pairFst env1) (encodePair (pairFst (pairSnd env1)) kB))
      (pairSnd (pairSnd env1)))

private lemma isPolyTimeFn_tm2NoBlockedOuter : IsPolyTimeFn (fun pk => [tm2NoBlockedOuter pk]) := by
  have env1 := IsPolyTimeFn.fst
  have un1 := env1.comp IsPolyTimeFn.fst
  have P0fY := env1.comp IsPolyTimeFn.snd
  have kB := IsPolyTimeFn.snd
  exact ((un1.pair ((P0fY.comp IsPolyTimeFn.fst).pair kB)).pair
    (P0fY.comp IsPolyTimeFn.snd)).comp (IsPolyTimeFn.listAllWithEnv isPolyTimeFn_tm2NoBlockedMid)

/-- TM2 implementation of `noBlockedPairs n P₀ fK fY` on
    `encodePair uBound (encodePair nBits (encodePair P₀Bits (encodePair fKBits fYBits)))`. -/
noncomputable def tm2NoBlockedPairs (z : List Bool) : Bool :=
  let uB := pairFst z
  let nB := pairFst (pairSnd z)
  let P0B := pairFst (pairSnd (pairSnd z))
  let fKB := pairFst (pairSnd (pairSnd (pairSnd z)))
  let fYB := pairSnd (pairSnd (pairSnd (pairSnd z)))
  listAllWithEnv tm2NoBlockedOuter
    (encodePair (encodePair (encodePair uB nB) (encodePair P0B fYB)) fKB)

theorem isPolyTimeFn_tm2NoBlockedPairs : IsPolyTimeFn (fun z => [tm2NoBlockedPairs z]) := by
  have huB := IsPolyTimeFn.fst
  have hnB := IsPolyTimeFn.snd.comp IsPolyTimeFn.fst
  have hP0B := (IsPolyTimeFn.snd.comp IsPolyTimeFn.snd).comp IsPolyTimeFn.fst
  have hfKB := ((IsPolyTimeFn.snd.comp IsPolyTimeFn.snd).comp IsPolyTimeFn.snd).comp IsPolyTimeFn.fst
  have hfYB := ((IsPolyTimeFn.snd.comp IsPolyTimeFn.snd).comp IsPolyTimeFn.snd).comp IsPolyTimeFn.snd
  exact (((huB.pair hnB).pair (hP0B.pair hfYB)).pair hfKB).comp
    (IsPolyTimeFn.listAllWithEnv isPolyTimeFn_tm2NoBlockedOuter)

theorem tm2NoBlockedPairs_eq (uBound : List Bool) (n : ℕ) (P₀ fK fY : List ℕ)
    (hn1 : 1 ≤ n) (hn : n ≤ uBound.length)
    (hKB : ∀ k ∈ fK, k ≤ uBound.length)
    (hSumB : ∀ y ∈ fY, ∀ p ∈ P₀, y + p ≤ uBound.length) :
    tm2NoBlockedPairs (encodePair uBound (encodePair (natToBits n)
      (encodePair (encodeNatWord P₀) (encodePair (encodeNatWord fK) (encodeNatWord fY))))) =
      noBlockedPairs n P₀ fK fY := by
  dsimp [tm2NoBlockedPairs, noBlockedPairs]
  simp only [pairFst_encodePair, pairSnd_encodePair]
  unfold encodeNatWord
  rw [listAllWithEnv_encodeList, List.all_map]
  refine list_all_congr fun k hk => ?_
  dsimp [tm2NoBlockedOuter]
  simp only [pairFst_encodePair, pairSnd_encodePair]
  rw [listAllWithEnv_encodeList, List.all_map]
  refine list_all_congr fun y hy => ?_
  dsimp [tm2NoBlockedMid]
  simp only [pairFst_encodePair, pairSnd_encodePair]
  rw [listAllWithEnv_encodeList, List.all_map]
  refine list_all_congr fun p hp => ?_
  dsimp [tm2NoBlockedInner]
  have hsum := hSumB y hy p hp
  have hk_le := hKB k hk
  have hadd : natToBits (bitsToNat (natToBits y) + bitsToNat (natToBits p)) = natToBits (y + p) := by
    simp [bitsToNat_natToBits]
  have hm1 := natModWithBound_eq hsum hn hn1
  have hm2 := natModWithBound_eq hk_le hn hn1
  simp only [pairFst_encodePair, pairSnd_encodePair]
  rw [hadd, hm1, hm2, tm2NatEq_iff]
  simp only [bitsToNat_natToBits]
  by_cases heq : (y + p) % n = k % n <;> by_cases hlt : k < y + p
  · simp [heq, hlt]
  · simp [heq, hlt]; omega
  · simp [heq, hlt]
  · simp [heq, hlt]

/-! ### `tm2SolveUnaryRowTrue` -/

def encodeOptRow : Option (List ℕ × List ℕ) → List Bool
  | none => encodePair [false] []
  | some (Y, P₁) => encodePair [true] (encodePair (encodeNatWord Y) (encodeNatWord P₁))

/-- TM2 implementation of `solveUnaryRow ⟨n, P₀, Q₀, true, fK, fY⟩` on
    `encodePair uBound (encodePair nBits (encodePair P₀Bits (encodePair Q₀Bits (encodePair fKBits fYBits))))`. -/
noncomputable def tm2SolveUnaryRowTrue (z : List Bool) : List Bool :=
  let uB := pairFst z
  let nB := pairFst (pairSnd z)
  let P0B := pairFst (pairSnd (pairSnd z))
  let Q0B := pairFst (pairSnd (pairSnd (pairSnd z)))
  let fKB := pairFst (pairSnd (pairSnd (pairSnd (pairSnd z))))
  let fYB := pairSnd (pairSnd (pairSnd (pairSnd (pairSnd z))))
  if nB.isEmpty then encodePair [false] []
  else if !tm2NoBlockedPairs (encodePair uB (encodePair nB (encodePair P0B (encodePair fKB fYB)))) then
    encodePair [false] []
  else
    let shiftMB := if fKB.isEmpty then [] else natAdd (listFoldMaxNat fKB []) [true]
    let ext := tm2ExtendComplement (encodePair uB (encodePair nB (encodePair P0B
      (encodePair Q0B (encodePair fYB shiftMB)))))
    if (pairFst ext).isEmpty then encodePair [false] []
    else
      let YB := pairSnd ext
      let P1B := tm2ComputeRowP1 (encodePair uB (encodePair nB (encodePair P0B YB)))
      encodePair [true] (encodePair YB P1B)

theorem isPolyTimeFn_tm2SolveUnaryRowTrue : IsPolyTimeFn tm2SolveUnaryRowTrue := by
  have huB := IsPolyTimeFn.fst
  have hnB := IsPolyTimeFn.snd.comp IsPolyTimeFn.fst
  have hP0B := (IsPolyTimeFn.snd.comp IsPolyTimeFn.snd).comp IsPolyTimeFn.fst
  have hQ0B := ((IsPolyTimeFn.snd.comp IsPolyTimeFn.snd).comp IsPolyTimeFn.snd).comp IsPolyTimeFn.fst
  have hfKB := (((IsPolyTimeFn.snd.comp IsPolyTimeFn.snd).comp IsPolyTimeFn.snd).comp
    IsPolyTimeFn.snd).comp IsPolyTimeFn.fst
  have hfYB := (((IsPolyTimeFn.snd.comp IsPolyTimeFn.snd).comp IsPolyTimeFn.snd).comp
    IsPolyTimeFn.snd).comp IsPolyTimeFn.snd
  have hNoBlk := (huB.pair (hnB.pair (hP0B.pair (hfKB.pair hfYB)))).comp isPolyTimeFn_tm2NoBlockedPairs
  have hShiftM : IsPolyTimeFn (fun z =>
      if (pairFst (pairSnd (pairSnd (pairSnd (pairSnd z))))).isEmpty then []
      else natAdd (listFoldMaxNat (pairFst (pairSnd (pairSnd (pairSnd (pairSnd z))))) []) [true]) :=
    IsPolyTimeFn.ite hfKB.isEmpty (IsPolyTimeFn.const [])
      ((IsPolyTimeFn.listFoldMaxNat hfKB (IsPolyTimeFn.const [])).natAdd (IsPolyTimeFn.const [true]))
  have hExt := (huB.pair (hnB.pair (hP0B.pair (hQ0B.pair (hfYB.pair hShiftM))))).comp
    isPolyTimeFn_tm2ExtendComplement
  have hP1 := (huB.pair (hnB.pair (hP0B.pair (hExt.comp IsPolyTimeFn.snd)))).comp
    isPolyTimeFn_tm2ComputeRowP1
  exact IsPolyTimeFn.ite hnB.isEmpty (IsPolyTimeFn.const (encodePair [false] []))
    (IsPolyTimeFn.ite (IsPolyTimeFn.boolNot hNoBlk) (IsPolyTimeFn.const (encodePair [false] []))
      (IsPolyTimeFn.ite (hExt.comp IsPolyTimeFn.fst).isEmpty
        (IsPolyTimeFn.const (encodePair [false] []))
        ((IsPolyTimeFn.const [true]).pair ((hExt.comp IsPolyTimeFn.snd).pair hP1))))

theorem tm2SolveUnaryRowTrue_eq (uBound : List Bool) (n : ℕ) (P₀ Q₀ fK fY : List ℕ)
    (hn1 : 1 ≤ n) (hn : n ≤ uBound.length)
    (hPB : ∀ p ∈ P₀, p ≤ n) (hQB : ∀ q ∈ Q₀, q ≤ n)
    (hKB : ∀ k ∈ fK, k ≤ uBound.length) (hYB : ∀ y ∈ fY, y ≤ uBound.length)
    (hSumFY : ∀ y ∈ fY, ∀ p ∈ P₀, y + p ≤ uBound.length)
    (hShiftSum : (if fK.isEmpty then 0 else fK.foldl max 0 + 1) + 2 * n ≤ uBound.length) :
    tm2SolveUnaryRowTrue (encodePair uBound (encodePair (natToBits n)
      (encodePair (encodeNatWord P₀) (encodePair (encodeNatWord Q₀)
        (encodePair (encodeNatWord fK) (encodeNatWord fY)))))) =
      encodeOptRow (solveUnaryRow ⟨n, P₀, Q₀, true, fK, fY⟩) := by
  dsimp [tm2SolveUnaryRowTrue, solveUnaryRow]
  simp only [pairFst_encodePair, pairSnd_encodePair]
  have hnn : (natToBits n).isEmpty = false := by
    cases hn_eq : n with
    | zero => omega
    | succ k => rw [ComplexityFMCInclusion.natToBits.eq_def]; simp
  have hn0 : (n == 0) = false := by simp [Nat.ne_of_gt hn1]
  simp only [hnn, hn0, Bool.false_eq_true, ↓reduceIte]
  have hnb := tm2NoBlockedPairs_eq uBound n P₀ fK fY hn1 hn hKB hSumFY
  rw [hnb]
  by_cases hblk : noBlockedPairs n P₀ fK fY
  · simp only [hblk, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hshift_eq :
        (if (encodeNatWord fK).isEmpty then []
         else natToBits (bitsToNat (listFoldMaxNat (encodeNatWord fK) []) + bitsToNat [true])) =
          natToBits (if fK.isEmpty then 0 else fK.foldl max 0 + 1) := by
      have hnt0 : natToBits 0 = [] := by rw [ComplexityFMCInclusion.natToBits.eq_def]
      have hnt1 : natToBits 1 = [true] := by
        rw [ComplexityFMCInclusion.natToBits.eq_def]; simp [hnt0]
      cases fK with
      | nil => simp [encodeNatWord, hnt0]
      | cons k ks =>
        have hne : (encodeNatWord (k :: ks)).isEmpty = false := by simp [encodeNatWord]
        rw [ite_eq_right (by simp [hne]), ← hnt0, listFoldMaxNat_encodeNatWord]
        rw [hnt0]; simp [bitsToNat]
    rw [hshift_eq]
    set shiftM := if fK.isEmpty then 0 else fK.foldl max 0 + 1
    have hPB' : ∀ p ∈ P₀, p ≤ uBound.length := fun p hp => le_trans (hPB p hp) hn
    have hQB' : ∀ q ∈ Q₀, q ≤ uBound.length := fun q hq => le_trans (hQB q hq) hn
    have hext := tm2ExtendComplement_eq uBound n P₀ Q₀ fY shiftM hn hPB' hQB' hYB (by omega)
    rw [hext]
    cases hres : extendComplement n P₀ Q₀ fY shiftM with
    | none => simp [encodeOptNatList, encodeOptRow]
    | some Y =>
      simp only [encodeOptNatList, pairFst_encodePair, pairSnd_encodePair, List.isEmpty_cons,
        Bool.false_eq_true, ↓reduceIte, Option.map_some, encodeOptRow]
      have hSumY : ∀ y ∈ Y, ∀ p ∈ P₀, y + p ≤ uBound.length := by
        intro y hy p hp
        have hy_le : y ≤ shiftM + n ∨ y ∈ fY := by
          clear hext hnb hshift_eq
          dsimp [extendComplement] at hres
          by_cases hdist : fY.dedup.all fun y₁ => fY.dedup.all fun y₂ => (y₁ % n != y₂ % n) || (y₁ == y₂)
          · rw [ite_eq_left hdist] at hres
            cases hr_eq : extendResidues n P₀ Q₀ ((fY.dedup.map (· % n)).dedup) with
            | none => rw [hr_eq] at hres; simp at hres
            | some R =>
              simp only [hn0, Bool.false_eq_true, ↓reduceIte, hr_eq, Option.map_some,
                Option.some.injEq] at hres
              subst hres
              rcases List.mem_map.mp hy with ⟨r, hrR, rfl⟩
              cases hf : fY.dedup.find? (fun y => y % n == r) with
              | some y₀ => exact Or.inr (List.mem_dedup.mp (List.mem_of_find?_eq_some hf))
              | none =>
                have hpins_lt : ∀ k ∈ (fY.dedup.map (· % n)).dedup, k < n := by
                  intro k hk
                  rw [List.mem_dedup, List.mem_map] at hk
                  rcases hk with ⟨y₁, _, rfl⟩
                  exact Nat.mod_lt _ (by omega)
                have hr_lt : r < n :=
                  (extendResiduesFuel_bounds n n P₀ Q₀ ((fY.dedup.map (· % n)).dedup) R hn1
                    hpins_lt (by simpa [extendResidues] using hr_eq)).2 r hrR
                exact Or.inl (le_of_lt (liftAbove_lt_add hn1 hr_lt))
          · rw [ite_eq_right hdist] at hres; simp at hres
        rcases hy_le with hy1 | hyf
        · have hp1 := hPB p hp; omega
        · exact hSumFY y hyf p hp
      rw [tm2ComputeRowP1_eq uBound n P₀ Y hn1 hn hSumY]
  · have hblk_f : noBlockedPairs n P₀ fK fY = false := Bool.eq_false_iff.mpr hblk
    simp [hblk_f, encodeOptRow]

/-! ### `tm2ExtractCap2Constraints` -/

def encodeOneMItem (t : ℕ × ℕ × ℕ) : List Bool :=
  encodePair (natToBits t.1) (encodePair (natToBits t.2.1) (natToBits t.2.2))

def encodeTwoMItem (t : ℕ × ℕ × ℕ × ℕ × ℕ) : List Bool :=
  encodePair (natToBits t.1) (encodePair (natToBits t.2.1)
    (encodePair (natToBits t.2.2.1) (encodePair (natToBits t.2.2.2.1) (natToBits t.2.2.2.2))))

noncomputable def tm2ExtractOneM (DBits : List Bool) : List Bool :=
  listFlatMap
    (fun wBits =>
      let wr := tm2WordRuns0 wBits
      let rs := pairFst wr
      let bs := pairSnd wr
      if !bs.isEmpty && (listTail bs).isEmpty &&
          !rs.isEmpty && !(listTail rs).isEmpty && (listTail (listTail rs)).isEmpty then
        encodeList [encodePair (listHead rs) (encodePair (listHead bs) (listHead (listTail rs)))]
      else [])
    DBits

noncomputable def tm2ExtractTwoM (DBits : List Bool) : List Bool :=
  listFlatMap
    (fun wBits =>
      let wr := tm2WordRuns0 wBits
      let rs := pairFst wr
      let bs := pairSnd wr
      if !bs.isEmpty && !(listTail bs).isEmpty && (listTail (listTail bs)).isEmpty &&
          !rs.isEmpty && !(listTail rs).isEmpty && !(listTail (listTail rs)).isEmpty &&
          (listTail (listTail (listTail rs))).isEmpty then
        encodeList [encodePair (listHead rs) (encodePair (listHead bs)
          (encodePair (listHead (listTail rs)) (encodePair (listHead (listTail bs))
            (listHead (listTail (listTail rs))))))]
      else [])
    DBits

theorem isPolyTimeFn_tm2ExtractOneM : IsPolyTimeFn tm2ExtractOneM := by
  refine IsPolyTimeFn.listFlatMap ?_
  have hwr := isPolyTimeFn_tm2WordRuns0
  have hrs := hwr.comp IsPolyTimeFn.fst
  have hbs := hwr.comp IsPolyTimeFn.snd
  have hcond := IsPolyTimeFn.boolAnd
    (IsPolyTimeFn.boolAnd
      (IsPolyTimeFn.boolAnd
        (IsPolyTimeFn.boolAnd (IsPolyTimeFn.boolNot hbs.isEmpty) hbs.listTail.isEmpty)
        (IsPolyTimeFn.boolNot hrs.isEmpty))
      (IsPolyTimeFn.boolNot hrs.listTail.isEmpty))
    hrs.listTail.listTail.isEmpty
  have hitem := hrs.listHead.pair (hbs.listHead.pair hrs.listTail.listHead)
  have hsing : IsPolyTimeFn (fun wBits =>
      let wr := tm2WordRuns0 wBits
      let rs := pairFst wr
      let bs := pairSnd wr
      encodeList [encodePair (listHead rs) (encodePair (listHead bs) (listHead (listTail rs)))]) := by
    convert (hitem.pair (IsPolyTimeFn.const [])).cons true using 2
    simp [encodeList]
  exact IsPolyTimeFn.ite hcond hsing (IsPolyTimeFn.const [])

theorem isPolyTimeFn_tm2ExtractTwoM : IsPolyTimeFn tm2ExtractTwoM := by
  refine IsPolyTimeFn.listFlatMap ?_
  have hwr := isPolyTimeFn_tm2WordRuns0
  have hrs := hwr.comp IsPolyTimeFn.fst
  have hbs := hwr.comp IsPolyTimeFn.snd
  have hcond := IsPolyTimeFn.boolAnd
    (IsPolyTimeFn.boolAnd
      (IsPolyTimeFn.boolAnd
        (IsPolyTimeFn.boolAnd
          (IsPolyTimeFn.boolAnd
            (IsPolyTimeFn.boolAnd (IsPolyTimeFn.boolNot hbs.isEmpty) (IsPolyTimeFn.boolNot hbs.listTail.isEmpty))
            hbs.listTail.listTail.isEmpty)
          (IsPolyTimeFn.boolNot hrs.isEmpty))
        (IsPolyTimeFn.boolNot hrs.listTail.isEmpty))
      (IsPolyTimeFn.boolNot hrs.listTail.listTail.isEmpty))
    hrs.listTail.listTail.listTail.isEmpty
  have hitem := hrs.listHead.pair (hbs.listHead.pair
    (hrs.listTail.listHead.pair (hbs.listTail.listHead.pair hrs.listTail.listTail.listHead)))
  have hsing : IsPolyTimeFn (fun wBits =>
      let wr := tm2WordRuns0 wBits
      let rs := pairFst wr
      let bs := pairSnd wr
      encodeList [encodePair (listHead rs) (encodePair (listHead bs)
        (encodePair (listHead (listTail rs)) (encodePair (listHead (listTail bs))
          (listHead (listTail (listTail rs))))))]) := by
    convert (hitem.pair (IsPolyTimeFn.const [])).cons true using 2
    simp [encodeList]
  exact IsPolyTimeFn.ite hcond hsing (IsPolyTimeFn.const [])

theorem tm2ExtractOneM_eq (D : List (List ℕ)) :
    tm2ExtractOneM (encodeList (D.map encodeNatWord)) =
      encodeList ((extractCap2Constraints D).1.map encodeOneMItem) := by
  dsimp [tm2ExtractOneM, extractCap2Constraints, listFlatMap]
  rw [listMap_encodeList]
  have hmap :
      List.map (fun wBits =>
        if (!(pairSnd (tm2WordRuns0 wBits)).isEmpty && (listTail (pairSnd (tm2WordRuns0 wBits))).isEmpty &&
            !(pairFst (tm2WordRuns0 wBits)).isEmpty && !(listTail (pairFst (tm2WordRuns0 wBits))).isEmpty &&
            (listTail (listTail (pairFst (tm2WordRuns0 wBits)))).isEmpty) = true then
          true :: encodePair (encodePair (listHead (pairFst (tm2WordRuns0 wBits)))
            (encodePair (listHead (pairSnd (tm2WordRuns0 wBits)))
              (listHead (listTail (pairFst (tm2WordRuns0 wBits)))))) []
        else []) (D.map encodeNatWord) =
      (D.map (fun w =>
        match wordRuns 0 w with
        | ([i, y], [β]) => [encodeOneMItem (i, β, y)]
        | _ => [])).map encodeList := by
    rw [List.map_map, List.map_map]
    refine List.map_congr_left fun w _ => ?_
    simp only [Function.comp_def, tm2WordRuns0_encodeNatWord, pairFst_encodePair, pairSnd_encodePair]
    rcases hwr : wordRuns 0 w with ⟨rs, bs⟩
    unfold encodeNatWord
    rcases bs with _ | ⟨β, _ | ⟨γ, bs'⟩⟩ <;>
      rcases rs with _ | ⟨i, _ | ⟨y, _ | ⟨z, rs'⟩⟩⟩ <;>
      (simp only [List.map_cons, List.map_nil, listTail_encodeList_cons,
        listHead_encodeList_cons, encodeOneMItem];
       simp [listTail, pairSnd])
  rw [hmap, listFlatten_encodeList]
  congr 1
  clear hmap
  induction D with
  | nil => simp
  | cons w ws ih =>
    simp only [List.map_cons, List.filterMap_cons, List.flatten_cons]
    cases hwr : wordRuns 0 w with
    | mk rs bs =>
      rcases bs with _ | ⟨β, _ | ⟨γ, bs'⟩⟩ <;>
        rcases rs with _ | ⟨i, _ | ⟨y, _ | ⟨z, rs'⟩⟩⟩ <;>
        simp [ih]

theorem tm2ExtractTwoM_eq (D : List (List ℕ)) :
    tm2ExtractTwoM (encodeList (D.map encodeNatWord)) =
      encodeList ((extractCap2Constraints D).2.map encodeTwoMItem) := by
  dsimp [tm2ExtractTwoM, extractCap2Constraints, listFlatMap]
  rw [listMap_encodeList]
  have hmap :
      List.map (fun wBits =>
        if (!(pairSnd (tm2WordRuns0 wBits)).isEmpty && !(listTail (pairSnd (tm2WordRuns0 wBits))).isEmpty &&
            (listTail (listTail (pairSnd (tm2WordRuns0 wBits)))).isEmpty &&
            !(pairFst (tm2WordRuns0 wBits)).isEmpty && !(listTail (pairFst (tm2WordRuns0 wBits))).isEmpty &&
            !(listTail (listTail (pairFst (tm2WordRuns0 wBits)))).isEmpty &&
            (listTail (listTail (listTail (pairFst (tm2WordRuns0 wBits))))).isEmpty) = true then
          true :: encodePair (encodePair (listHead (pairFst (tm2WordRuns0 wBits)))
            (encodePair (listHead (pairSnd (tm2WordRuns0 wBits)))
              (encodePair (listHead (listTail (pairFst (tm2WordRuns0 wBits))))
                (encodePair (listHead (listTail (pairSnd (tm2WordRuns0 wBits))))
                  (listHead (listTail (listTail (pairFst (tm2WordRuns0 wBits))))))))) []
        else []) (D.map encodeNatWord) =
      (D.map (fun w =>
        match wordRuns 0 w with
        | ([i, k, q], [β, γ]) => [encodeTwoMItem (i, β, k, γ, q)]
        | _ => [])).map encodeList := by
    rw [List.map_map, List.map_map]
    refine List.map_congr_left fun w _ => ?_
    simp only [Function.comp_def, tm2WordRuns0_encodeNatWord, pairFst_encodePair, pairSnd_encodePair]
    rcases hwr : wordRuns 0 w with ⟨rs, bs⟩
    unfold encodeNatWord
    rcases bs with _ | ⟨β, _ | ⟨γ, _ | ⟨δ, bs'⟩⟩⟩ <;>
      rcases rs with _ | ⟨i, _ | ⟨k, _ | ⟨q, _ | ⟨z, rs'⟩⟩⟩⟩ <;>
      (simp only [List.map_cons, List.map_nil, listTail_encodeList_cons,
        listHead_encodeList_cons, encodeTwoMItem];
       simp [listTail, pairSnd])
  rw [hmap, listFlatten_encodeList]
  congr 1
  clear hmap
  induction D with
  | nil => simp
  | cons w ws ih =>
    simp only [List.map_cons, List.filterMap_cons, List.flatten_cons]
    cases hwr : wordRuns 0 w with
    | mk rs bs =>
      rcases bs with _ | ⟨β, _ | ⟨γ, _ | ⟨δ, bs'⟩⟩⟩ <;>
        rcases rs with _ | ⟨i, _ | ⟨k, _ | ⟨q, _ | ⟨z, rs'⟩⟩⟩⟩ <;>
        simp [ih]

/-! ### `tm2SolveRowForPair` -/

/-- TM2 implementation of `solveRowForPair n P₀ Q₀ oneM twoM i β` on
    `encodePair uBound (encodePair nBits (encodePair P₀Bits (encodePair Q₀Bits
      (encodePair oneMBits (encodePair twoMBits (encodePair iBits βBits))))))`. -/
noncomputable def tm2SolveRowForPair (z : List Bool) : List Bool :=
  let uB := pairFst z
  let nB := pairFst (pairSnd z)
  let P0B := pairFst (pairSnd (pairSnd z))
  let Q0B := pairFst (pairSnd (pairSnd (pairSnd z)))
  let oneMB := pairFst (pairSnd (pairSnd (pairSnd (pairSnd z))))
  let twoMB := pairFst (pairSnd (pairSnd (pairSnd (pairSnd (pairSnd z)))))
  let pairIB := pairSnd (pairSnd (pairSnd (pairSnd (pairSnd (pairSnd z)))))
  let fK := listMap (fun t => pairFst (pairSnd (pairSnd t)))
    (listFilterWithEnv
      (fun pt =>
        let e := pairFst pt
        let t := pairSnd pt
        tm2NatEq (pairFst t) (pairFst e) && tm2NatEq (pairFst (pairSnd t)) (pairSnd e))
      (encodePair pairIB twoMB))
  let fY := listMap (fun t => pairSnd (pairSnd t))
    (listFilterWithEnv
      (fun pt =>
        let e := pairFst pt
        let t := pairSnd pt
        tm2NatEq (pairFst t) (pairFst e) && tm2NatEq (pairFst (pairSnd t)) (pairSnd e))
      (encodePair pairIB oneMB))
  if fY.isEmpty && fK.isEmpty then encodePair [true] (encodePair Q0B [])
  else tm2SolveUnaryRowTrue (encodePair uB (encodePair nB (encodePair P0B (encodePair Q0B (encodePair fK fY)))))

theorem isPolyTimeFn_tm2SolveRowForPair : IsPolyTimeFn tm2SolveRowForPair := by
  have huB := IsPolyTimeFn.fst
  have hnB := IsPolyTimeFn.snd.comp IsPolyTimeFn.fst
  have hP0B := (IsPolyTimeFn.snd.comp IsPolyTimeFn.snd).comp IsPolyTimeFn.fst
  have hQ0B := ((IsPolyTimeFn.snd.comp IsPolyTimeFn.snd).comp IsPolyTimeFn.snd).comp IsPolyTimeFn.fst
  have honeMB := (((IsPolyTimeFn.snd.comp IsPolyTimeFn.snd).comp IsPolyTimeFn.snd).comp
    IsPolyTimeFn.snd).comp IsPolyTimeFn.fst
  have htwoMB := ((((IsPolyTimeFn.snd.comp IsPolyTimeFn.snd).comp IsPolyTimeFn.snd).comp
    IsPolyTimeFn.snd).comp IsPolyTimeFn.snd).comp IsPolyTimeFn.fst
  have hpairIB := ((((IsPolyTimeFn.snd.comp IsPolyTimeFn.snd).comp IsPolyTimeFn.snd).comp
    IsPolyTimeFn.snd).comp IsPolyTimeFn.snd).comp IsPolyTimeFn.snd
  have hPred : IsPolyTimeFn (fun pt =>
      [tm2NatEq (pairFst (pairSnd pt)) (pairFst (pairFst pt)) &&
        tm2NatEq (pairFst (pairSnd (pairSnd pt))) (pairSnd (pairFst pt))]) :=
    IsPolyTimeFn.boolAnd
      (IsPolyTimeFn.tm2NatEq (IsPolyTimeFn.snd.comp IsPolyTimeFn.fst) (IsPolyTimeFn.fst.comp IsPolyTimeFn.fst))
      (IsPolyTimeFn.tm2NatEq ((IsPolyTimeFn.snd.comp IsPolyTimeFn.snd).comp IsPolyTimeFn.fst)
        (IsPolyTimeFn.fst.comp IsPolyTimeFn.snd))
  have hfK := ((hpairIB.pair htwoMB).comp (IsPolyTimeFn.listFilterWithEnv hPred)).comp
    (IsPolyTimeFn.listMap ((IsPolyTimeFn.snd.comp IsPolyTimeFn.snd).comp IsPolyTimeFn.fst))
  have hfY := ((hpairIB.pair honeMB).comp (IsPolyTimeFn.listFilterWithEnv hPred)).comp
    (IsPolyTimeFn.listMap (IsPolyTimeFn.snd.comp IsPolyTimeFn.snd))
  have hCond := IsPolyTimeFn.boolAnd hfY.isEmpty hfK.isEmpty
  have hBase := (IsPolyTimeFn.const [true]).pair (hQ0B.pair (IsPolyTimeFn.const []))
  have hRec := (huB.pair (hnB.pair (hP0B.pair (hQ0B.pair (hfK.pair hfY))))).comp
    isPolyTimeFn_tm2SolveUnaryRowTrue
  exact IsPolyTimeFn.ite hCond hBase hRec

private lemma filter_twoM_eq (twoM : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (i β : ℕ) :
    List.filter (fun pt =>
      tm2NatEq (pairFst pt) (natToBits i) &&
        tm2NatEq (pairFst (pairSnd pt)) (natToBits β))
      (twoM.map encodeTwoMItem) =
      (twoM.filter fun t => t.1 == i && t.2.1 == β).map encodeTwoMItem := by
  induction twoM with
  | nil => simp
  | cons t ts ih =>
    rw [List.map_cons, List.filter_cons, List.filter_cons]
    have hhead : (tm2NatEq (pairFst (encodeTwoMItem t)) (natToBits i) &&
        tm2NatEq (pairFst (pairSnd (encodeTwoMItem t))) (natToBits β)) =
        (t.1 == i && t.2.1 == β) := by
      simp only [encodeTwoMItem, pairFst_encodePair, pairSnd_encodePair,
        tm2NatEq_iff, bitsToNat_natToBits]
      by_cases h1 : t.1 = i <;> by_cases h2 : t.2.1 = β <;> simp [h1, h2]
    rw [hhead]
    cases (t.1 == i && t.2.1 == β)
    · simp only [Bool.false_eq_true, ↓reduceIte, ih]
    · simp only [↓reduceIte, List.map_cons, ih]

private lemma filter_oneM_eq (oneM : List (ℕ × ℕ × ℕ)) (i β : ℕ) :
    List.filter (fun pt =>
      tm2NatEq (pairFst pt) (natToBits i) &&
        tm2NatEq (pairFst (pairSnd pt)) (natToBits β))
      (oneM.map encodeOneMItem) =
      (oneM.filter fun t => t.1 == i && t.2.1 == β).map encodeOneMItem := by
  induction oneM with
  | nil => simp
  | cons t ts ih =>
    rw [List.map_cons, List.filter_cons, List.filter_cons]
    have hhead : (tm2NatEq (pairFst (encodeOneMItem t)) (natToBits i) &&
        tm2NatEq (pairFst (pairSnd (encodeOneMItem t))) (natToBits β)) =
        (t.1 == i && t.2.1 == β) := by
      simp only [encodeOneMItem, pairFst_encodePair, pairSnd_encodePair,
        tm2NatEq_iff, bitsToNat_natToBits]
      by_cases h1 : t.1 = i <;> by_cases h2 : t.2.1 = β <;> simp [h1, h2]
    rw [hhead]
    cases (t.1 == i && t.2.1 == β)
    · simp only [Bool.false_eq_true, ↓reduceIte, ih]
    · simp only [↓reduceIte, List.map_cons, ih]

theorem tm2SolveRowForPair_eq (uBound : List Bool) (n : ℕ) (P₀ Q₀ : List ℕ)
    (oneM : List (ℕ × ℕ × ℕ)) (twoM : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (i β : ℕ)
    (hn1 : 1 ≤ n) (hn : n ≤ uBound.length)
    (hPB : ∀ p ∈ P₀, p ≤ n) (hQB : ∀ q ∈ Q₀, q ≤ n)
    (h1M : ∀ t ∈ oneM, t.2.2 ≤ uBound.length ∧ (∀ p ∈ P₀, t.2.2 + p ≤ uBound.length))
    (h2M : ∀ t ∈ twoM, t.2.2.1 ≤ uBound.length)
    (hShiftSum : (if ((twoM.filter fun t => t.1 == i && t.2.1 == β).map (fun t => t.2.2.1)).isEmpty
        then 0 else ((twoM.filter fun t => t.1 == i && t.2.1 == β).map (fun t => t.2.2.1)).foldl max 0 + 1) +
        2 * n ≤ uBound.length) :
    tm2SolveRowForPair (encodePair uBound (encodePair (natToBits n)
      (encodePair (encodeNatWord P₀) (encodePair (encodeNatWord Q₀)
        (encodePair (encodeList (oneM.map encodeOneMItem))
          (encodePair (encodeList (twoM.map encodeTwoMItem))
            (encodePair (natToBits i) (natToBits β)))))))) =
      encodeOptRow (solveRowForPair n P₀ Q₀ oneM twoM i β) := by
  dsimp [tm2SolveRowForPair, solveRowForPair]
  simp only [pairFst_encodePair, pairSnd_encodePair]
  have hfK_eq :
      listMap (fun t => pairFst (pairSnd (pairSnd t)))
        (listFilterWithEnv
          (fun pt => tm2NatEq (pairFst (pairSnd pt)) (pairFst (pairFst pt)) &&
            tm2NatEq (pairFst (pairSnd (pairSnd pt))) (pairSnd (pairFst pt)))
          (encodePair (encodePair (natToBits i) (natToBits β)) (encodeList (twoM.map encodeTwoMItem)))) =
        encodeNatWord ((twoM.filter fun t => t.1 == i && t.2.1 == β).map fun t => t.2.2.1) := by
    rw [listFilterWithEnv_encodeList, listMap_encodeList]
    simp only [pairFst_encodePair, pairSnd_encodePair]
    rw [filter_twoM_eq, List.map_map]
    unfold encodeNatWord
    congr 1
    rw [List.map_map]
    refine List.map_congr_left fun t _ => ?_
    simp [encodeTwoMItem, pairFst_encodePair, pairSnd_encodePair]
  have hfY_eq :
      listMap (fun t => pairSnd (pairSnd t))
        (listFilterWithEnv
          (fun pt => tm2NatEq (pairFst (pairSnd pt)) (pairFst (pairFst pt)) &&
            tm2NatEq (pairFst (pairSnd (pairSnd pt))) (pairSnd (pairFst pt)))
          (encodePair (encodePair (natToBits i) (natToBits β)) (encodeList (oneM.map encodeOneMItem)))) =
        encodeNatWord ((oneM.filter fun t => t.1 == i && t.2.1 == β).map fun t => t.2.2) := by
    rw [listFilterWithEnv_encodeList, listMap_encodeList]
    simp only [pairFst_encodePair, pairSnd_encodePair]
    rw [filter_oneM_eq, List.map_map]
    unfold encodeNatWord
    congr 1
    rw [List.map_map]
    refine List.map_congr_left fun t _ => ?_
    simp [encodeOneMItem, pairSnd_encodePair]
  rw [hfK_eq, hfY_eq]
  set fK := (twoM.filter fun t => t.1 == i && t.2.1 == β).map fun t => t.2.2.1
  set fY := (oneM.filter fun t => t.1 == i && t.2.1 == β).map fun t => t.2.2
  have heK : (encodeNatWord fK).isEmpty = fK.isEmpty := by
    unfold encodeNatWord; cases fK <;> simp
  have heY : (encodeNatWord fY).isEmpty = fY.isEmpty := by
    unfold encodeNatWord; cases fY <;> simp
  rw [heK, heY]
  by_cases hboth : fY.isEmpty && fK.isEmpty
  · rw [ite_eq_left hboth, ite_eq_left hboth]
    simp [encodeOptRow, encodeNatWord]
  · rw [ite_eq_right hboth, ite_eq_right hboth]
    refine tm2SolveUnaryRowTrue_eq uBound n P₀ Q₀ fK fY hn1 hn hPB hQB ?_ ?_ ?_ hShiftSum
    · intro k hk
      rcases List.mem_map.mp hk with ⟨t, ht, rfl⟩
      exact h2M t (List.mem_filter.mp ht).1
    · intro y hy
      rcases List.mem_map.mp hy with ⟨t, ht, rfl⟩
      exact (h1M t (List.mem_filter.mp ht).1).1
    · intro y hy p hp
      rcases List.mem_map.mp hy with ⟨t, ht, rfl⟩
      exact (h1M t (List.mem_filter.mp ht).1).2 p hp

/-! ### `tm2SolveUnaryCap2Fixed` -/

def encodeOptCode : Option (List (List ℕ)) → List Bool
  | none => encodePair [false] []
  | some C => encodePair [true] (encodeList (C.map encodeNatWord))

noncomputable def tm2Cap2PairStep (pi : List Bool) : List Bool :=
  listMapWithEnv (fun p => encodePair (pairFst p) (pairSnd p)) (encodePair (pairSnd pi) (pairFst pi))

private lemma isPolyTimeFn_tm2Cap2PairStep : IsPolyTimeFn tm2Cap2PairStep :=
  (IsPolyTimeFn.snd.pair IsPolyTimeFn.fst).comp
    (IsPolyTimeFn.listMapWithEnv (IsPolyTimeFn.fst.pair IsPolyTimeFn.snd))

noncomputable def tm2Cap2SolveStep (pp : List Bool) : List Bool :=
  let env := pairFst pp
  let pIB := pairSnd pp
  let uB := pairFst env
  let nB := pairFst (pairSnd env)
  let P0B := pairFst (pairSnd (pairSnd env))
  let Q0B := pairFst (pairSnd (pairSnd (pairSnd env)))
  let oneMB := pairFst (pairSnd (pairSnd (pairSnd (pairSnd env))))
  let twoMB := pairSnd (pairSnd (pairSnd (pairSnd (pairSnd env))))
  let res := tm2SolveRowForPair (encodePair uB (encodePair nB (encodePair P0B
    (encodePair Q0B (encodePair oneMB (encodePair twoMB pIB))))))
  encodePair (pairFst res) (encodePair pIB (pairSnd res))

private lemma isPolyTimeFn_tm2Cap2SolveStep : IsPolyTimeFn tm2Cap2SolveStep := by
  have he := IsPolyTimeFn.fst
  have hp := IsPolyTimeFn.snd
  have hu := he.comp IsPolyTimeFn.fst
  have hn := (he.comp IsPolyTimeFn.snd).comp IsPolyTimeFn.fst
  have hP0 := ((he.comp IsPolyTimeFn.snd).comp IsPolyTimeFn.snd).comp IsPolyTimeFn.fst
  have hQ0 := (((he.comp IsPolyTimeFn.snd).comp IsPolyTimeFn.snd).comp IsPolyTimeFn.snd).comp
    IsPolyTimeFn.fst
  have h1M := ((((he.comp IsPolyTimeFn.snd).comp IsPolyTimeFn.snd).comp IsPolyTimeFn.snd).comp
    IsPolyTimeFn.snd).comp IsPolyTimeFn.fst
  have h2M := ((((he.comp IsPolyTimeFn.snd).comp IsPolyTimeFn.snd).comp IsPolyTimeFn.snd).comp
    IsPolyTimeFn.snd).comp IsPolyTimeFn.snd
  have hRes := (hu.pair (hn.pair (hP0.pair (hQ0.pair (h1M.pair (h2M.pair hp)))))).comp
    isPolyTimeFn_tm2SolveRowForPair
  exact (hRes.comp IsPolyTimeFn.fst).pair (hp.pair (hRes.comp IsPolyTimeFn.snd))

noncomputable def tm2Cap2BuildY (py : List Bool) : List Bool :=
  let e := pairFst py
  let uB2 := pairFst e
  let pref2 := pairSnd e
  let yWord := unaryReplicate0 (natToUnaryBounded (encodePair uB2 (pairSnd py)))
  listAppend pref2 yWord

private lemma isPolyTimeFn_tm2Cap2BuildY : IsPolyTimeFn tm2Cap2BuildY :=
  (IsPolyTimeFn.fst.comp IsPolyTimeFn.snd).listAppend
    (IsPolyTimeFn.unaryReplicate0 (IsPolyTimeFn.natToUnaryBounded
      (IsPolyTimeFn.fst.comp IsPolyTimeFn.fst) IsPolyTimeFn.snd))

noncomputable def tm2Cap2BuildC1Row (pr : List Bool) : List Bool :=
  let uB1 := pairFst pr
  let r := pairSnd pr
  let iB := pairFst (pairFst r)
  let betaB := pairSnd (pairFst r)
  let YB := pairFst (pairSnd r)
  let iWord := unaryReplicate0 (natToUnaryBounded (encodePair uB1 iB))
  let pref := listAppend iWord (listCons betaB [])
  listMapWithEnv tm2Cap2BuildY (encodePair (encodePair uB1 pref) YB)

private lemma isPolyTimeFn_tm2Cap2BuildC1Row : IsPolyTimeFn tm2Cap2BuildC1Row := by
  have pr_uB := IsPolyTimeFn.fst
  have pr_iB := (IsPolyTimeFn.snd.comp IsPolyTimeFn.fst).comp IsPolyTimeFn.fst
  have pr_betaB := (IsPolyTimeFn.snd.comp IsPolyTimeFn.fst).comp IsPolyTimeFn.snd
  have pr_YB := (IsPolyTimeFn.snd.comp IsPolyTimeFn.snd).comp IsPolyTimeFn.fst
  have pr_iWord := IsPolyTimeFn.unaryReplicate0 (IsPolyTimeFn.natToUnaryBounded pr_uB pr_iB)
  have pr_pref := pr_iWord.listAppend (pr_betaB.listCons (IsPolyTimeFn.const []))
  exact ((pr_uB.pair pr_pref).pair pr_YB).comp (IsPolyTimeFn.listMapWithEnv isPolyTimeFn_tm2Cap2BuildY)

noncomputable def tm2Cap2BuildC2G (pg : List Bool) : List Bool :=
  let env3 := pairFst pg
  let uB3 := pairFst env3
  let Q0B3 := pairFst (pairSnd env3)
  let prefK3 := pairSnd (pairSnd env3)
  let prefG := listAppend prefK3 (listCons (pairSnd pg) [])
  listMapWithEnv tm2Cap2BuildY (encodePair (encodePair uB3 prefG) Q0B3)

private lemma isPolyTimeFn_tm2Cap2BuildC2G : IsPolyTimeFn tm2Cap2BuildC2G := by
  have pg_uB := IsPolyTimeFn.fst.comp IsPolyTimeFn.fst
  have pg_Q0 := (IsPolyTimeFn.fst.comp IsPolyTimeFn.snd).comp IsPolyTimeFn.fst
  have pg_prefK := (IsPolyTimeFn.fst.comp IsPolyTimeFn.snd).comp IsPolyTimeFn.snd
  have pg_prefG := pg_prefK.listAppend (IsPolyTimeFn.snd.listCons (IsPolyTimeFn.const []))
  exact ((pg_uB.pair pg_prefG).pair pg_Q0).comp (IsPolyTimeFn.listMapWithEnv isPolyTimeFn_tm2Cap2BuildY)

noncomputable def tm2Cap2BuildC2K (pk : List Bool) : List Bool :=
  let env2 := pairFst pk
  let uB2 := pairFst env2
  let mks2 := pairFst (pairSnd env2)
  let Q0B2 := pairFst (pairSnd (pairSnd env2))
  let pref2 := pairSnd (pairSnd (pairSnd env2))
  let kWord := unaryReplicate0 (natToUnaryBounded (encodePair uB2 (pairSnd pk)))
  let prefK := listAppend pref2 kWord
  listFlatMapWithEnv tm2Cap2BuildC2G (encodePair (encodePair uB2 (encodePair Q0B2 prefK)) mks2)

private lemma isPolyTimeFn_tm2Cap2BuildC2K : IsPolyTimeFn tm2Cap2BuildC2K := by
  have pk_uB := IsPolyTimeFn.fst.comp IsPolyTimeFn.fst
  have pk_mks := (IsPolyTimeFn.fst.comp IsPolyTimeFn.snd).comp IsPolyTimeFn.fst
  have pk_Q0 := ((IsPolyTimeFn.fst.comp IsPolyTimeFn.snd).comp IsPolyTimeFn.snd).comp IsPolyTimeFn.fst
  have pk_pref := ((IsPolyTimeFn.fst.comp IsPolyTimeFn.snd).comp IsPolyTimeFn.snd).comp IsPolyTimeFn.snd
  have pk_kWord := IsPolyTimeFn.unaryReplicate0 (IsPolyTimeFn.natToUnaryBounded pk_uB IsPolyTimeFn.snd)
  have pk_prefK := pk_pref.listAppend pk_kWord
  exact ((pk_uB.pair (pk_Q0.pair pk_prefK)).pair pk_mks).comp
    (IsPolyTimeFn.listFlatMapWithEnv isPolyTimeFn_tm2Cap2BuildC2G)

noncomputable def tm2Cap2BuildC2Row (pr : List Bool) : List Bool :=
  let env := pairFst pr
  let uB1 := pairFst env
  let mks := pairFst (pairSnd env)
  let Q0B1 := pairSnd (pairSnd env)
  let r := pairSnd pr
  let iB := pairFst (pairFst r)
  let betaB := pairSnd (pairFst r)
  let P1B := pairSnd (pairSnd r)
  let iWord := unaryReplicate0 (natToUnaryBounded (encodePair uB1 iB))
  let pref := listAppend iWord (listCons betaB [])
  listFlatMapWithEnv tm2Cap2BuildC2K (encodePair (encodePair uB1 (encodePair mks (encodePair Q0B1 pref))) P1B)

private lemma isPolyTimeFn_tm2Cap2BuildC2Row : IsPolyTimeFn tm2Cap2BuildC2Row := by
  have pr_uB := IsPolyTimeFn.fst.comp IsPolyTimeFn.fst
  have pr_mks := (IsPolyTimeFn.fst.comp IsPolyTimeFn.snd).comp IsPolyTimeFn.fst
  have pr_Q0 := (IsPolyTimeFn.fst.comp IsPolyTimeFn.snd).comp IsPolyTimeFn.snd
  have pr_iB := (IsPolyTimeFn.snd.comp IsPolyTimeFn.fst).comp IsPolyTimeFn.fst
  have pr_betaB := (IsPolyTimeFn.snd.comp IsPolyTimeFn.fst).comp IsPolyTimeFn.snd
  have pr_P1B := (IsPolyTimeFn.snd.comp IsPolyTimeFn.snd).comp IsPolyTimeFn.snd
  have pr_iWord := IsPolyTimeFn.unaryReplicate0 (IsPolyTimeFn.natToUnaryBounded pr_uB pr_iB)
  have pr_pref := pr_iWord.listAppend (pr_betaB.listCons (IsPolyTimeFn.const []))
  exact ((pr_uB.pair (pr_mks.pair (pr_Q0.pair pr_pref))).pair pr_P1B).comp
    (IsPolyTimeFn.listFlatMapWithEnv isPolyTimeFn_tm2Cap2BuildC2K)

/-- TM2 implementation of `solveUnaryCap2Fixed A_size n P₀ Q₀ oneM twoM` on
    `encodePair uBound (encodePair AUnary (encodePair nBits (encodePair P₀Bits (encodePair Q₀Bits
      (encodePair oneMBits twoMBits)))))`. -/
noncomputable def tm2SolveUnaryCap2Fixed (z : List Bool) : List Bool :=
  let uB := pairFst z
  let AUnary := pairFst (pairSnd z)
  let nB := pairFst (pairSnd (pairSnd z))
  let P0B := pairFst (pairSnd (pairSnd (pairSnd z)))
  let Q0B := pairFst (pairSnd (pairSnd (pairSnd (pairSnd z))))
  let oneMB := pairFst (pairSnd (pairSnd (pairSnd (pairSnd (pairSnd z)))))
  let twoMB := pairSnd (pairSnd (pairSnd (pairSnd (pairSnd (pairSnd z)))))
  let ok1 := listAllWithEnv (fun pt => listMem (pairFst (pairSnd pt)) (pairFst pt))
    (encodePair P0B oneMB)
  let ok2 := listAllWithEnv
    (fun pt =>
      let env := pairFst pt
      let t := pairSnd pt
      listMem (pairFst t) (pairFst env) &&
        listMem (pairSnd (pairSnd (pairSnd (pairSnd t)))) (pairSnd env))
    (encodePair (encodePair P0B Q0B) twoMB)
  if !ok1 || !ok2 then encodePair [false] []
  else
    let markers := listTail (natRange AUnary)
    let pairs := listFlatMapWithEnv tm2Cap2PairStep (encodePair markers P0B)
    let solved := listMapWithEnv tm2Cap2SolveStep
      (encodePair (encodePair uB (encodePair nB (encodePair P0B (encodePair Q0B (encodePair oneMB twoMB)))))
        pairs)
    if !listAll (fun s => tm2NatEq (pairFst s) [true]) solved then encodePair [false] []
    else
      let rows := listMap pairSnd solved
      let nUnary := natToUnaryBounded (encodePair uB nB)
      let c0 := listCons (unaryReplicate0 nUnary) []
      let c1 := listFlatMapWithEnv tm2Cap2BuildC1Row (encodePair uB rows)
      let c2 := listFlatMapWithEnv tm2Cap2BuildC2Row (encodePair (encodePair uB (encodePair markers Q0B)) rows)
      encodePair [true] (listAppend c0 (listAppend c1 c2))

theorem isPolyTimeFn_tm2SolveUnaryCap2Fixed : IsPolyTimeFn tm2SolveUnaryCap2Fixed := by
  have huB := IsPolyTimeFn.fst
  have hAU := IsPolyTimeFn.snd.comp IsPolyTimeFn.fst
  have hnB := (IsPolyTimeFn.snd.comp IsPolyTimeFn.snd).comp IsPolyTimeFn.fst
  have hP0B := ((IsPolyTimeFn.snd.comp IsPolyTimeFn.snd).comp IsPolyTimeFn.snd).comp IsPolyTimeFn.fst
  have hQ0B := (((IsPolyTimeFn.snd.comp IsPolyTimeFn.snd).comp IsPolyTimeFn.snd).comp
    IsPolyTimeFn.snd).comp IsPolyTimeFn.fst
  have honeMB := ((((IsPolyTimeFn.snd.comp IsPolyTimeFn.snd).comp IsPolyTimeFn.snd).comp
    IsPolyTimeFn.snd).comp IsPolyTimeFn.snd).comp IsPolyTimeFn.fst
  have htwoMB := ((((IsPolyTimeFn.snd.comp IsPolyTimeFn.snd).comp IsPolyTimeFn.snd).comp
    IsPolyTimeFn.snd).comp IsPolyTimeFn.snd).comp IsPolyTimeFn.snd
  have hOk1 := (hP0B.pair honeMB).comp (IsPolyTimeFn.listAllWithEnv
    (IsPolyTimeFn.listMem (IsPolyTimeFn.snd.comp IsPolyTimeFn.fst) IsPolyTimeFn.fst))
  have hOk2 := ((hP0B.pair hQ0B).pair htwoMB).comp (IsPolyTimeFn.listAllWithEnv
    (IsPolyTimeFn.boolAnd
      (IsPolyTimeFn.listMem (IsPolyTimeFn.snd.comp IsPolyTimeFn.fst) (IsPolyTimeFn.fst.comp IsPolyTimeFn.fst))
      (IsPolyTimeFn.listMem
        ((((IsPolyTimeFn.snd.comp IsPolyTimeFn.snd).comp IsPolyTimeFn.snd).comp IsPolyTimeFn.snd).comp IsPolyTimeFn.snd)
        (IsPolyTimeFn.fst.comp IsPolyTimeFn.snd))))
  have hMarkers := hAU.natRange.listTail
  have hPairs := (hMarkers.pair hP0B).comp (IsPolyTimeFn.listFlatMapWithEnv isPolyTimeFn_tm2Cap2PairStep)
  have hSolved := ((huB.pair (hnB.pair (hP0B.pair (hQ0B.pair (honeMB.pair htwoMB))))).pair hPairs).comp
    (IsPolyTimeFn.listMapWithEnv isPolyTimeFn_tm2Cap2SolveStep)
  have hAllOk := hSolved.comp (IsPolyTimeFn.listAll (IsPolyTimeFn.tm2NatEq IsPolyTimeFn.fst (IsPolyTimeFn.const [true])))
  have hRows := hSolved.comp (IsPolyTimeFn.listMap IsPolyTimeFn.snd)
  have hc0 := (IsPolyTimeFn.unaryReplicate0 (IsPolyTimeFn.natToUnaryBounded huB hnB)).listCons (IsPolyTimeFn.const [])
  have hc1 := (huB.pair hRows).comp (IsPolyTimeFn.listFlatMapWithEnv isPolyTimeFn_tm2Cap2BuildC1Row)
  have hc2 := ((huB.pair (hMarkers.pair hQ0B)).pair hRows).comp (IsPolyTimeFn.listFlatMapWithEnv isPolyTimeFn_tm2Cap2BuildC2Row)
  exact IsPolyTimeFn.ite (IsPolyTimeFn.boolOr (IsPolyTimeFn.boolNot hOk1) (IsPolyTimeFn.boolNot hOk2))
    (IsPolyTimeFn.const (encodePair [false] []))
    (IsPolyTimeFn.ite (IsPolyTimeFn.boolNot hAllOk) (IsPolyTimeFn.const (encodePair [false] []))
      ((IsPolyTimeFn.const [true]).pair (hc0.listAppend (hc1.listAppend hc2))))

private lemma computeRowP1_mem_lt {n : ℕ} {P₀ Y : List ℕ} (hn1 : 1 ≤ n) {k : ℕ}
    (hk : k ∈ computeRowP1 n P₀ Y) : ∃ y ∈ Y, ∃ p ∈ P₀, k < y + p := by
  dsimp [computeRowP1] at hk
  rw [List.mem_dedup, List.mem_flatMap] at hk
  rcases hk with ⟨y, hy, hk⟩
  rw [List.mem_flatMap] at hk
  rcases hk with ⟨p, hp, hk⟩
  rw [List.mem_map] at hk
  rcases hk with ⟨t, ht, rfl⟩
  rw [List.mem_range] at ht
  refine ⟨y, hy, p, hp, ?_⟩
  have hdiv : t + 1 ≤ (y + p) / n := ht
  have hmul : (t + 1) * n ≤ ((y + p) / n) * n := Nat.mul_le_mul_right n hdiv
  have hdm := Nat.div_add_mod (y + p) n
  have hmod : (y + p) % n < n := Nat.mod_lt _ (by omega)
  have hmul' : n * ((y + p) / n) = ((y + p) / n) * n := mul_comm _ _
  have hexp : (t + 1) * n = t * n + n := Nat.succ_mul t n
  omega

private lemma solveRowForPair_mem_bounds {n : ℕ} {P₀ Q₀ : List ℕ}
    {oneM : List (ℕ × ℕ × ℕ)} {twoM : List (ℕ × ℕ × ℕ × ℕ × ℕ)} {i β B : ℕ}
    {Y P₁ : List ℕ}
    (hn1 : 1 ≤ n) (hn : n ≤ B)
    (hPB : ∀ p ∈ P₀, p ≤ n) (hQB : ∀ q ∈ Q₀, q ≤ n)
    (h1M : ∀ t ∈ oneM, t.2.2 + n ≤ B)
    (hShiftSum : (if ((twoM.filter fun t => t.1 == i && t.2.1 == β).map (fun t => t.2.2.1)).isEmpty
        then 0 else ((twoM.filter fun t => t.1 == i && t.2.1 == β).map (fun t => t.2.2.1)).foldl max 0 + 1) +
        2 * n ≤ B)
    (hsol : solveRowForPair n P₀ Q₀ oneM twoM i β = some (Y, P₁)) :
    (∀ y ∈ Y, y ≤ B) ∧ (∀ k ∈ P₁, k ≤ B) := by
  dsimp [solveRowForPair] at hsol
  set fK := (twoM.filter fun t => t.1 == i && t.2.1 == β).map fun t => t.2.2.1
  set fY := (oneM.filter fun t => t.1 == i && t.2.1 == β).map fun t => t.2.2
  by_cases hboth : fY.isEmpty && fK.isEmpty
  · rw [ite_eq_left hboth] at hsol
    simp only [Option.some.injEq, Prod.mk.injEq] at hsol
    rcases hsol with ⟨rfl, rfl⟩
    exact ⟨fun q hq => le_trans (hQB q hq) hn, fun k hk => by simp at hk⟩
  · rw [ite_eq_right hboth] at hsol
    dsimp [solveUnaryRow] at hsol
    have hn0 : (n == 0) = false := by simp [Nat.ne_of_gt hn1]
    simp only [hn0, Bool.false_eq_true, ↓reduceIte] at hsol
    by_cases hblk : noBlockedPairs n P₀ fK fY
    · rw [ite_eq_right (by simp [hblk])] at hsol
      cases hext : extendComplement n P₀ Q₀ fY (if fK.isEmpty then 0 else fK.foldl max 0 + 1) with
      | none => rw [hext] at hsol; simp at hsol
      | some Y' =>
        rw [hext] at hsol
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hsol
        rcases hsol with ⟨rfl, rfl⟩
        have hfYB : ∀ y ∈ fY, y + n ≤ B := by
          intro y hy
          rcases List.mem_map.mp hy with ⟨t, ht, rfl⟩
          exact h1M t (List.mem_filter.mp ht).1
        have hYB : ∀ y ∈ Y', y ≤ B :=
          (extendComplement_mem_bound hext (fun y hy => by have := hfYB y hy; omega) (by omega)).2
        have hY_sum : ∀ y ∈ Y', ∀ p ∈ P₀, y + p ≤ B := by
          intro y hy p hp
          have hy_le : y ≤ (if fK.isEmpty then 0 else fK.foldl max 0 + 1) + n ∨ y ∈ fY := by
            dsimp [extendComplement] at hext
            by_cases hdist : fY.dedup.all fun y₁ => fY.dedup.all fun y₂ => (y₁ % n != y₂ % n) || (y₁ == y₂)
            · rw [ite_eq_left hdist] at hext
              cases hres : extendResidues n P₀ Q₀ ((fY.dedup.map (· % n)).dedup) with
              | none => simp [hres] at hext
              | some R =>
                simp only [hn0, Bool.false_eq_true, ↓reduceIte, hres, Option.map_some,
                  Option.some.injEq] at hext
                subst hext
                rcases List.mem_map.mp hy with ⟨r, hrR, rfl⟩
                cases hf : fY.dedup.find? (fun y => y % n == r) with
                | some y₀ => exact Or.inr (List.mem_dedup.mp (List.mem_of_find?_eq_some hf))
                | none =>
                  have hpins_lt : ∀ k ∈ (fY.dedup.map (· % n)).dedup, k < n := by
                    intro k hk
                    rw [List.mem_dedup, List.mem_map] at hk
                    rcases hk with ⟨y₁, _, rfl⟩
                    exact Nat.mod_lt _ (by omega)
                  have hr_lt : r < n :=
                    (extendResiduesFuel_bounds n n P₀ Q₀ ((fY.dedup.map (· % n)).dedup) R hn1
                      hpins_lt (by simpa [extendResidues] using hres)).2 r hrR
                  exact Or.inl (le_of_lt (liftAbove_lt_add hn1 hr_lt))
            · rw [ite_eq_right hdist] at hext; simp at hext
          rcases hy_le with hy1 | hyf
          · have hp1 := hPB p hp; omega
          · have hp1 := hPB p hp; have := hfYB y hyf; omega
        refine ⟨hYB, fun k hk => ?_⟩
        obtain ⟨y, hy, p, hp, hlt⟩ := computeRowP1_mem_lt hn1 hk
        exact le_of_lt (lt_of_lt_of_le hlt (hY_sum y hy p hp))
    · rw [ite_eq_left (by simp [hblk])] at hsol; simp at hsol

theorem tm2SolveUnaryCap2Fixed_eq (uBound : List Bool) (A_size n : ℕ) (P₀ Q₀ : List ℕ)
    (oneM : List (ℕ × ℕ × ℕ)) (twoM : List (ℕ × ℕ × ℕ × ℕ × ℕ))
    (hn1 : 1 ≤ n) (hn : n ≤ uBound.length)
    (hPB : ∀ p ∈ P₀, p ≤ n) (hQB : ∀ q ∈ Q₀, q ≤ n)
    (h1M : ∀ t ∈ oneM, t.2.2 + n ≤ uBound.length)
    (h2M : ∀ t ∈ twoM, t.2.2.1 ≤ uBound.length)
    (hShiftAll : ∀ i β,
      (if ((twoM.filter fun t => t.1 == i && t.2.1 == β).map (fun t => t.2.2.1)).isEmpty
        then 0 else ((twoM.filter fun t => t.1 == i && t.2.1 == β).map (fun t => t.2.2.1)).foldl max 0 + 1) +
        2 * n ≤ uBound.length) :
    tm2SolveUnaryCap2Fixed (encodePair uBound (encodePair (List.replicate A_size true)
      (encodePair (natToBits n) (encodePair (encodeNatWord P₀) (encodePair (encodeNatWord Q₀)
        (encodePair (encodeList (oneM.map encodeOneMItem)) (encodeList (twoM.map encodeTwoMItem)))))))) =
      encodeOptCode (solveUnaryCap2Fixed A_size n P₀ Q₀ oneM twoM) := by
  dsimp [tm2SolveUnaryCap2Fixed, solveUnaryCap2Fixed]
  simp only [pairFst_encodePair, pairSnd_encodePair]
  have hok1_eq :
      listAllWithEnv (fun pt => listMem (pairFst (pairSnd pt)) (pairFst pt))
        (encodePair (encodeNatWord P₀) (encodeList (oneM.map encodeOneMItem))) =
        oneM.all (fun t => decide (t.1 ∈ P₀)) := by
    rw [listAllWithEnv_encodeList, List.all_map]
    refine list_all_congr fun t _ => ?_
    simp only [Function.comp_def, pairFst_encodePair, pairSnd_encodePair, encodeOneMItem]
    unfold encodeNatWord
    rw [listMem_encodeList]
    by_cases hmem : t.1 ∈ P₀
    · simp [hmem, List.mem_map_of_mem]
    · simp only [hmem, decide_false]
      rw [decide_eq_false_iff_not]
      intro hm
      rcases List.mem_map.mp hm with ⟨a, ha, heq⟩
      have ha_eq : a = t.1 := by simpa [bitsToNat_natToBits] using congrArg bitsToNat heq
      exact hmem (ha_eq ▸ ha)
  have hok2_eq :
      listAllWithEnv
        (fun pt => listMem (pairFst (pairSnd pt)) (pairFst (pairFst pt)) &&
          listMem (pairSnd (pairSnd (pairSnd (pairSnd (pairSnd pt))))) (pairSnd (pairFst pt)))
        (encodePair (encodePair (encodeNatWord P₀) (encodeNatWord Q₀))
          (encodeList (twoM.map encodeTwoMItem))) =
        twoM.all (fun t => decide (t.1 ∈ P₀) && decide (t.2.2.2.2 ∈ Q₀)) := by
    rw [listAllWithEnv_encodeList, List.all_map]
    refine list_all_congr fun t _ => ?_
    simp only [Function.comp_def, pairFst_encodePair, pairSnd_encodePair, encodeTwoMItem]
    unfold encodeNatWord
    rw [listMem_encodeList, listMem_encodeList]
    have h1 : decide (natToBits t.1 ∈ P₀.map natToBits) = decide (t.1 ∈ P₀) := by
      by_cases hmem : t.1 ∈ P₀
      · simp [hmem, List.mem_map_of_mem]
      · simp only [hmem, decide_false]
        rw [decide_eq_false_iff_not]
        intro hm; rcases List.mem_map.mp hm with ⟨a, ha, heq⟩
        exact hmem ((by simpa [bitsToNat_natToBits] using congrArg bitsToNat heq : a = t.1) ▸ ha)
    have h2 : decide (natToBits t.2.2.2.2 ∈ Q₀.map natToBits) = decide (t.2.2.2.2 ∈ Q₀) := by
      by_cases hmem : t.2.2.2.2 ∈ Q₀
      · simp [hmem, List.mem_map_of_mem]
      · simp only [hmem, decide_false]
        rw [decide_eq_false_iff_not]
        intro hm; rcases List.mem_map.mp hm with ⟨a, ha, heq⟩
        exact hmem ((by simpa [bitsToNat_natToBits] using congrArg bitsToNat heq : a = t.2.2.2.2) ▸ ha)
    rw [h1, h2]
  rw [hok1_eq, hok2_eq]
  by_cases hok1 : oneM.all (fun t => decide (t.1 ∈ P₀))
  · by_cases hok2 : twoM.all (fun t => decide (t.1 ∈ P₀) && decide (t.2.2.2.2 ∈ Q₀))
    · simp only [hok1, hok2, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      have hmarkers : listTail (natRange (List.replicate A_size true)) =
          encodeNatWord ((List.range A_size).drop 1) := by
        rw [natRange_replicate]
        cases A_size with
        | zero => simp [encodeNatWord, listTail, pairSnd]; rfl
        | succ m =>
          rw [List.range_succ_eq_map]
          simp only [encodeNatWord, List.map_cons, listTail_encodeList_cons,
            List.drop_succ_cons, List.drop_zero]
      rw [hmarkers]
      set markers := (List.range A_size).drop 1
      set pairs := P₀.flatMap fun i => markers.map fun β => (i, β)
      have hpairs_eq :
          listFlatMapWithEnv tm2Cap2PairStep
            (encodePair (encodeNatWord markers) (encodeNatWord P₀)) =
            encodeList (pairs.map fun p => encodePair (natToBits p.1) (natToBits p.2)) := by
        unfold encodeNatWord
        rw [listFlatMapWithEnv, listMapWithEnv_encodeList]
        have hP :
            List.map (fun iB => tm2Cap2PairStep (encodePair (encodeList (markers.map natToBits)) iB))
              (P₀.map natToBits) =
            (P₀.map (fun i => (markers.map fun β => (i, β)).map
              fun p => encodePair (natToBits p.1) (natToBits p.2))).map encodeList := by
          rw [List.map_map, List.map_map]
          refine List.map_congr_left fun i _ => ?_
          dsimp [tm2Cap2PairStep]
          simp only [pairFst_encodePair, pairSnd_encodePair]
          rw [listMapWithEnv_encodeList, List.map_map, List.map_map]
          congr 1
          refine List.map_congr_left fun β _ => ?_
          simp
        rw [hP, listFlatten_encodeList]
        congr 1
        simp only [pairs, List.map_flatMap]
        rfl
      rw [hpairs_eq]
      let fPair : ℕ × ℕ → Option (ℕ × ℕ × List ℕ × List ℕ) := fun p =>
        (solveRowForPair n P₀ Q₀ oneM twoM p.1 p.2).map fun r => (p.1, p.2, r.1, r.2)
      let encRow : ℕ × ℕ × List ℕ × List ℕ → List Bool := fun r =>
        encodePair (encodePair (natToBits r.1) (natToBits r.2.1))
          (encodePair (encodeNatWord r.2.2.1) (encodeNatWord r.2.2.2))
      let encPairRes : ℕ × ℕ → List Bool := fun p =>
        let r := solveRowForPair n P₀ Q₀ oneM twoM p.1 p.2
        encodePair (pairFst (encodeOptRow r))
          (encodePair (encodePair (natToBits p.1) (natToBits p.2)) (pairSnd (encodeOptRow r)))
      have hsolved_eq :
          listMapWithEnv tm2Cap2SolveStep
            (encodePair
              (encodePair uBound (encodePair (natToBits n) (encodePair (encodeNatWord P₀)
                (encodePair (encodeNatWord Q₀) (encodePair (encodeList (oneM.map encodeOneMItem))
                  (encodeList (twoM.map encodeTwoMItem)))))))
              (encodeList (pairs.map fun p => encodePair (natToBits p.1) (natToBits p.2)))) =
            encodeList (pairs.map encPairRes) := by
        rw [listMapWithEnv_encodeList, List.map_map]
        congr 1
        refine List.map_congr_left fun p _ => ?_
        dsimp [tm2Cap2SolveStep, encPairRes]
        simp only [pairFst_encodePair, pairSnd_encodePair]
        rw [tm2SolveRowForPair_eq uBound n P₀ Q₀ oneM twoM p.1 p.2 hn1 hn hPB hQB
          (fun t ht => ⟨by have := h1M t ht; omega, fun q hq => by have := h1M t ht; have := hPB q hq; omega⟩)
          h2M (hShiftAll p.1 p.2)]
      rw [hsolved_eq, listAll_encodeList, List.all_map]
      simp only [Function.comp_def]
      have hall_eq :
          (pairs.all (fun x => tm2NatEq (pairFst (encPairRes x)) [true])) =
            pairs.all (fun p => (solveRowForPair n P₀ Q₀ oneM twoM p.1 p.2).isSome) := by
        refine list_all_congr fun p _ => ?_
        dsimp [encPairRes]
        cases hsol : solveRowForPair n P₀ Q₀ oneM twoM p.1 p.2 with
        | none => simp [encodeOptRow, tm2NatEq_iff, bitsToNat]
        | some r => simp [encodeOptRow, tm2NatEq_iff, bitsToNat]
      simp only [hall_eq]
      by_cases hall : pairs.all (fun p => (solveRowForPair n P₀ Q₀ oneM twoM p.1 p.2).isSome)
      · rw [ite_eq_right (by simp [hall])]
        have hall_mem : ∀ p ∈ pairs, (fPair p).isSome := by
          rw [List.all_eq_true] at hall
          intro p hp
          have := hall p hp
          dsimp [fPair]
          cases hsol : solveRowForPair n P₀ Q₀ oneM twoM p.1 p.2 with
          | none => rw [hsol] at this; simp at this
          | some r => simp
        obtain ⟨rows, hrows⟩ := Option.isSome_iff_exists.mp (mapMOption_isSome_iff.mpr hall_mem)
        rw [hrows]
        have hrows_map :
            listMap pairSnd (encodeList (pairs.map encPairRes)) =
              encodeList (rows.map encRow) := by
          rw [listMap_encodeList, List.map_map]
          congr 1
          clear hmarkers hpairs_eq hsolved_eq hall_eq hall hall_mem
          generalize pairs = ps at hrows ⊢
          induction ps generalizing rows with
          | nil =>
            simp only [mapMOption, Option.some.injEq] at hrows
            subst hrows; simp
          | cons p ps ih =>
            rw [mapMOption.eq_2] at hrows
            cases hfp : fPair p with
            | none => rw [hfp] at hrows; simp at hrows
            | some r =>
              rw [hfp] at hrows
              cases hrest : mapMOption fPair ps with
              | none => rw [hrest] at hrows; simp at hrows
              | some rs =>
                rw [hrest] at hrows
                simp only [Option.some.injEq] at hrows
                subst hrows
                have hpr : pairSnd (encPairRes p) = encRow r := by
                  dsimp [fPair] at hfp
                  cases hsol : solveRowForPair n P₀ Q₀ oneM twoM p.1 p.2 with
                  | none => rw [hsol] at hfp; simp at hfp
                  | some v =>
                    rw [hsol] at hfp
                    simp only [Option.map_some, Option.some.injEq] at hfp
                    subst hfp
                    simp [encPairRes, encRow, hsol, encodeOptRow]
                simp only [List.map_cons, Function.comp_def, hpr]
                exact congrArg (encRow r :: ·) (ih rs hrest)
        rw [hrows_map]
        have hrows_bounds : ∀ r ∈ rows,
            r.1 ≤ uBound.length ∧ (∀ y ∈ r.2.2.1, y ≤ uBound.length) ∧
              (∀ k ∈ r.2.2.2, k ≤ uBound.length) := by
          intro r hr
          obtain ⟨⟨i, β⟩, hp_mem, hfp⟩ := mapMOption_mem_some hrows r hr
          have hi_mem : i ∈ P₀ := by
            simp only [pairs, List.mem_flatMap, List.mem_map] at hp_mem
            rcases hp_mem with ⟨i', hi', _, _, heq⟩
            cases heq; exact hi'
          dsimp [fPair] at hfp
          cases hsol : solveRowForPair n P₀ Q₀ oneM twoM i β with
          | none => rw [hsol] at hfp; simp at hfp
          | some v =>
            rw [hsol] at hfp
            simp only [Option.map_some, Option.some.injEq] at hfp
            subst hfp
            have hb := solveRowForPair_mem_bounds hn1 hn hPB hQB h1M (hShiftAll i β) hsol
            exact ⟨le_trans (hPB i hi_mem) hn, hb.1, hb.2⟩
        have hc0_eq :
            listCons (unaryReplicate0 (natToUnaryBounded (encodePair uBound (natToBits n)))) [] =
              encodeList ([List.replicate n 0].map encodeNatWord) := by
          rw [natToUnaryBounded_encodePair, bitsToNat_natToBits, min_eq_right hn,
            unaryReplicate0_replicate, ← encodeList_nil, listCons_encodeList]
          simp [encodeNatWord]
        have hc1_eq :
            listFlatMapWithEnv tm2Cap2BuildC1Row (encodePair uBound (encodeList (rows.map encRow))) =
              encodeList ((rows.flatMap fun (i, β, Y, _) =>
                Y.map fun y => List.replicate i 0 ++ [β] ++ List.replicate y 0).map encodeNatWord) := by
          rw [listFlatMapWithEnv, listMapWithEnv_encodeList]
          have hR :
              List.map (fun rB => tm2Cap2BuildC1Row (encodePair uBound rB)) (rows.map encRow) =
              (rows.map (fun (i, β, Y, _) => (Y.map fun y =>
                List.replicate i 0 ++ [β] ++ List.replicate y 0).map encodeNatWord)).map encodeList := by
            rw [List.map_map, List.map_map]
            refine List.map_congr_left fun r hr => ?_
            rcases r with ⟨i, β, Y, P₁⟩
            dsimp only
            obtain ⟨hi_le, hY_le, _⟩ := hrows_bounds (i, β, Y, P₁) hr
            dsimp only at hi_le
            dsimp [tm2Cap2BuildC1Row]
            simp only [encRow, pairFst_encodePair, pairSnd_encodePair]
            rw [natToUnaryBounded_encodePair, bitsToNat_natToBits, min_eq_right hi_le,
              unaryReplicate0_replicate, ← encodeList_nil, listCons_encodeList]
            unfold encodeNatWord
            have hsb : [natToBits β] = [β].map natToBits := rfl
            rw [listAppend_encodeList, hsb, ← List.map_append, listMapWithEnv_encodeList,
              List.map_map, List.map_map]
            congr 1
            refine List.map_congr_left fun y hy => ?_
            have hy_le := hY_le y hy
            dsimp [tm2Cap2BuildY]
            simp only [pairFst_encodePair, pairSnd_encodePair]
            rw [natToUnaryBounded_encodePair, bitsToNat_natToBits, min_eq_right hy_le,
              unaryReplicate0_replicate]
            unfold encodeNatWord
            rw [listAppend_encodeList, ← List.map_append]
          rw [hR, listFlatten_encodeList]
          congr 1
          simp only [List.map_flatMap]
          rfl
        have hc2_eq :
            listFlatMapWithEnv tm2Cap2BuildC2Row
              (encodePair (encodePair uBound (encodePair (encodeNatWord markers) (encodeNatWord Q₀)))
                (encodeList (rows.map encRow))) =
              encodeList ((rows.flatMap fun (i, β, _, P₁) =>
                P₁.flatMap fun k => markers.flatMap fun γ =>
                  Q₀.map fun q => List.replicate i 0 ++ [β] ++ List.replicate k 0 ++ [γ] ++ List.replicate q 0).map
                encodeNatWord) := by
          rw [listFlatMapWithEnv, listMapWithEnv_encodeList]
          have hR :
              List.map (fun rB => tm2Cap2BuildC2Row
                (encodePair (encodePair uBound (encodePair (encodeNatWord markers) (encodeNatWord Q₀))) rB))
                (rows.map encRow) =
              (rows.map (fun (i, β, _, P₁) => (P₁.flatMap fun k => markers.flatMap fun γ =>
                Q₀.map fun q => List.replicate i 0 ++ [β] ++ List.replicate k 0 ++ [γ] ++ List.replicate q 0).map
                encodeNatWord)).map encodeList := by
            rw [List.map_map, List.map_map]
            refine List.map_congr_left fun r hr => ?_
            rcases r with ⟨i, β, Y, P₁⟩
            dsimp only
            obtain ⟨hi_le, _, hP1_le⟩ := hrows_bounds (i, β, Y, P₁) hr
            dsimp only at hi_le
            dsimp [tm2Cap2BuildC2Row]
            simp only [encRow, pairFst_encodePair, pairSnd_encodePair]
            rw [natToUnaryBounded_encodePair, bitsToNat_natToBits, min_eq_right hi_le,
              unaryReplicate0_replicate, ← encodeList_nil, listCons_encodeList]
            unfold encodeNatWord
            have hsb : [natToBits β] = [β].map natToBits := rfl
            rw [listAppend_encodeList, hsb, ← List.map_append, listFlatMapWithEnv, listMapWithEnv_encodeList]
            have hK :
                List.map (fun kB => tm2Cap2BuildC2K (encodePair (encodePair uBound
                  (encodePair (encodeList (markers.map natToBits)) (encodePair (encodeList (Q₀.map natToBits))
                    (encodeList ((List.replicate i 0 ++ [β]).map natToBits))))) kB)) (P₁.map natToBits) =
                (P₁.map (fun k => (markers.flatMap fun γ =>
                  Q₀.map fun q => List.replicate i 0 ++ [β] ++ List.replicate k 0 ++ [γ] ++ List.replicate q 0).map
                  encodeNatWord)).map encodeList := by
              rw [List.map_map, List.map_map]
              refine List.map_congr_left fun k hk => ?_
              have hk_le := hP1_le k hk
              dsimp [tm2Cap2BuildC2K]
              simp only [pairFst_encodePair, pairSnd_encodePair]
              rw [natToUnaryBounded_encodePair, bitsToNat_natToBits, min_eq_right hk_le,
                unaryReplicate0_replicate]
              unfold encodeNatWord
              rw [listAppend_encodeList, ← List.map_append, listFlatMapWithEnv, listMapWithEnv_encodeList]
              have hG :
                  List.map (fun gB => tm2Cap2BuildC2G (encodePair (encodePair uBound
                    (encodePair (encodeList (Q₀.map natToBits))
                      (encodeList (((List.replicate i 0 ++ [β]) ++ List.replicate k 0).map natToBits)))) gB))
                    (markers.map natToBits) =
                  (markers.map (fun γ => (Q₀.map fun q =>
                    List.replicate i 0 ++ [β] ++ List.replicate k 0 ++ [γ] ++ List.replicate q 0).map
                    encodeNatWord)).map encodeList := by
                rw [List.map_map, List.map_map]
                refine List.map_congr_left fun γ _ => ?_
                dsimp [tm2Cap2BuildC2G]
                simp only [pairFst_encodePair, pairSnd_encodePair]
                have hsg : [natToBits γ] = [γ].map natToBits := rfl
                rw [← encodeList_nil, listCons_encodeList, listAppend_encodeList, hsg, ← List.map_append,
                  listMapWithEnv_encodeList, List.map_map, List.map_map]
                congr 1
                refine List.map_congr_left fun q hq => ?_
                have hq_le : q ≤ uBound.length := le_trans (hQB q hq) hn
                dsimp [tm2Cap2BuildY]
                simp only [pairFst_encodePair, pairSnd_encodePair]
                rw [natToUnaryBounded_encodePair, bitsToNat_natToBits, min_eq_right hq_le,
                  unaryReplicate0_replicate]
                unfold encodeNatWord
                rw [listAppend_encodeList, ← List.map_append]
              rw [hG, listFlatten_encodeList]
              congr 1
              simp only [List.map_flatMap]
              rfl
            rw [hK, listFlatten_encodeList]
            congr 1
            simp only [List.map_flatMap]
            rfl
          rw [hR, listFlatten_encodeList]
          congr 1
          simp only [List.map_flatMap]
          rfl
        rw [hc0_eq, hc1_eq, hc2_eq, listAppend_encodeList, listAppend_encodeList]
        simp [encodeOptCode, List.map_append, List.append_assoc]
      · have hall_f : pairs.all (fun p => (solveRowForPair n P₀ Q₀ oneM twoM p.1 p.2).isSome) = false :=
          Bool.eq_false_iff.mpr hall
        have hnone : mapMOption fPair pairs = none := by
          cases hmap : mapMOption fPair pairs with
          | none => rfl
          | some rs =>
            exfalso
            have his : (mapMOption fPair pairs).isSome := by simp [hmap]
            have hall_t := mapMOption_isSome_iff.mp his
            have hall' : pairs.all (fun p => (solveRowForPair n P₀ Q₀ oneM twoM p.1 p.2).isSome) = true := by
              rw [List.all_eq_true]
              intro p hp
              have := hall_t p hp
              dsimp [fPair] at this
              cases hsol : solveRowForPair n P₀ Q₀ oneM twoM p.1 p.2 <;> simp_all
            rw [hall_f] at hall'; simp at hall'
        rw [ite_eq_left (by simp [hall_f]), hnone]
        simp [encodeOptCode]
    · have h2f : twoM.all (fun t => decide (t.1 ∈ P₀) && decide (t.2.2.2.2 ∈ Q₀)) = false :=
        Bool.eq_false_iff.mpr hok2
      simp [hok1, h2f, encodeOptCode]
  · have h1f : oneM.all (fun t => decide (t.1 ∈ P₀)) = false := Bool.eq_false_iff.mpr hok1
    simp [h1f, encodeOptCode]

/-! ### `tm2SolveUnaryCap2AtOrder` -/

private lemma mem_extractOneM_iff {D : List (List ℕ)} {i β y : ℕ} :
    (i, β, y) ∈ (extractCap2Constraints D).1 ↔ ∃ w ∈ D, wordRuns 0 w = ([i, y], [β]) := by
  dsimp [extractCap2Constraints]
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨w, hw, h⟩
    cases hwr : wordRuns 0 w with
    | mk rs bs =>
      rw [hwr] at h
      rcases rs with _ | ⟨i', _ | ⟨y', _ | _⟩⟩ <;>
        rcases bs with _ | ⟨β', _ | _⟩ <;> simp at h
      rcases h with ⟨rfl, rfl, rfl⟩
      exact ⟨w, hw, hwr⟩
  · rintro ⟨w, hw, hwr⟩
    exact ⟨w, hw, by simp [hwr]⟩

private lemma mem_extractTwoM_iff {D : List (List ℕ)} {i β k γ q : ℕ} :
    (i, β, k, γ, q) ∈ (extractCap2Constraints D).2 ↔
      ∃ w ∈ D, wordRuns 0 w = ([i, k, q], [β, γ]) := by
  dsimp [extractCap2Constraints]
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨w, hw, h⟩
    cases hwr : wordRuns 0 w with
    | mk rs bs =>
      rw [hwr] at h
      rcases rs with _ | ⟨i', _ | ⟨k', _ | ⟨q', _ | _⟩⟩⟩ <;>
        rcases bs with _ | ⟨β', _ | ⟨γ', _ | _⟩⟩ <;> simp at h
      rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
      exact ⟨w, hw, hwr⟩
  · rintro ⟨w, hw, hwr⟩
    exact ⟨w, hw, by simp [hwr]⟩

noncomputable def tm2AtOrderStep (pf : List Bool) : List Bool :=
  let env := pairFst pf
  let pq := pairSnd pf
  tm2SolveUnaryCap2Fixed (encodePair (pairFst env) (encodePair (pairFst (pairSnd env))
    (encodePair (pairFst (pairSnd (pairSnd env))) (encodePair (pairFst pq)
      (encodePair (pairSnd pq) (pairSnd (pairSnd (pairSnd env))))))))

private lemma isPolyTimeFn_tm2AtOrderStep : IsPolyTimeFn tm2AtOrderStep := by
  have env := IsPolyTimeFn.fst
  have pq := IsPolyTimeFn.snd
  have euB := env.comp IsPolyTimeFn.fst
  have eAU := (env.comp IsPolyTimeFn.snd).comp IsPolyTimeFn.fst
  have enB := ((env.comp IsPolyTimeFn.snd).comp IsPolyTimeFn.snd).comp IsPolyTimeFn.fst
  have e12 := ((env.comp IsPolyTimeFn.snd).comp IsPolyTimeFn.snd).comp IsPolyTimeFn.snd
  exact (euB.pair (eAU.pair (enB.pair ((pq.comp IsPolyTimeFn.fst).pair ((pq.comp IsPolyTimeFn.snd).pair e12))))).comp
    isPolyTimeFn_tm2SolveUnaryCap2Fixed

/-- TM2 implementation of `solveUnaryCap2AtOrder A_size D n` given precomputed `factsList` for order `n`,
    on `encodePair uBound (encodePair AUnary (encodePair DBits (encodePair nBits factsBits)))`. -/
noncomputable def tm2SolveUnaryCap2AtOrder (z : List Bool) : List Bool :=
  let uB := pairFst z
  let AUnary := pairFst (pairSnd z)
  let DB := pairFst (pairSnd (pairSnd z))
  let nB := pairFst (pairSnd (pairSnd (pairSnd z)))
  let factsB := pairSnd (pairSnd (pairSnd (pairSnd z)))
  let pureOk := listAllWithEnv
    (fun pn =>
      !(pairSnd (tm2WordRuns0 (pairSnd pn))).isEmpty ||
        tm2NatEq (listLength (pairSnd pn)) (pairFst pn))
    (encodePair nB DB)
  if !pureOk then encodePair [false] []
  else
    let oneMB := tm2ExtractOneM DB
    let twoMB := tm2ExtractTwoM DB
    listFirstSomeWithEnv tm2AtOrderStep
      (encodePair (encodePair uB (encodePair AUnary (encodePair nB (encodePair oneMB twoMB)))) factsB)

theorem isPolyTimeFn_tm2SolveUnaryCap2AtOrder : IsPolyTimeFn tm2SolveUnaryCap2AtOrder := by
  have huB := IsPolyTimeFn.fst
  have hAU := IsPolyTimeFn.snd.comp IsPolyTimeFn.fst
  have hDB := (IsPolyTimeFn.snd.comp IsPolyTimeFn.snd).comp IsPolyTimeFn.fst
  have hnB := ((IsPolyTimeFn.snd.comp IsPolyTimeFn.snd).comp IsPolyTimeFn.snd).comp IsPolyTimeFn.fst
  have hFacts := ((IsPolyTimeFn.snd.comp IsPolyTimeFn.snd).comp IsPolyTimeFn.snd).comp IsPolyTimeFn.snd
  have hPurePred : IsPolyTimeFn (fun pn =>
      [!(pairSnd (tm2WordRuns0 (pairSnd pn))).isEmpty ||
        tm2NatEq (listLength (pairSnd pn)) (pairFst pn)]) :=
    IsPolyTimeFn.boolOr
      (IsPolyTimeFn.boolNot ((IsPolyTimeFn.snd.comp isPolyTimeFn_tm2WordRuns0).comp IsPolyTimeFn.snd).isEmpty)
      (IsPolyTimeFn.tm2NatEq IsPolyTimeFn.snd.listLength IsPolyTimeFn.fst)
  have hPure := (hnB.pair hDB).comp (IsPolyTimeFn.listAllWithEnv hPurePred)
  have hOneM := hDB.comp isPolyTimeFn_tm2ExtractOneM
  have hTwoM := hDB.comp isPolyTimeFn_tm2ExtractTwoM
  have hSearch := ((huB.pair (hAU.pair (hnB.pair (hOneM.pair hTwoM)))).pair hFacts).comp
    (IsPolyTimeFn.listFirstSomeWithEnv isPolyTimeFn_tm2AtOrderStep)
  exact IsPolyTimeFn.ite (IsPolyTimeFn.boolNot hPure) (IsPolyTimeFn.const (encodePair [false] [])) hSearch

private lemma length_buildWordFromRuns_local {A : Type*} (a : A) (rs : List ℕ) (bs : List A)
    (hlen : rs.length = bs.length + 1) :
    (buildWordFromRuns a rs bs).length = rs.sum + bs.length := by
  induction bs generalizing rs with
  | nil =>
    cases rs with
    | nil => simp at hlen
    | cons r rs' =>
      cases rs' with
      | nil => simp [buildWordFromRuns]
      | cons _ _ => simp at hlen
  | cons b bs' ih =>
    cases rs with
    | nil => simp at hlen
    | cons r rs' =>
      simp only [buildWordFromRuns, List.length_append, List.length_replicate,
        List.length_cons, List.sum_cons]
      have ih' := ih rs' (by simp only [List.length_cons] at hlen; omega)
      omega

private lemma wordRuns_sum_add_len (w : List ℕ) :
    (wordRuns 0 w).1.sum + (wordRuns 0 w).2.length = w.length := by
  have h1 := length_buildWordFromRuns_local 0 (wordRuns 0 w).1 (wordRuns 0 w).2 (wordRuns_length 0 w)
  rw [buildWordFromRuns_wordRuns] at h1
  exact h1.symm

theorem tm2SolveUnaryCap2AtOrder_eq (uBound : List Bool) (A_size : ℕ) (D : List (List ℕ)) (n : ℕ)
    (hn1 : 1 ≤ n) (h2n : 2 * n ≤ uBound.length)
    (hD_len : ∀ w ∈ D, w.length + n ≤ uBound.length)
    (hD_shift : ∀ w ∈ D, w.length + 1 + 2 * n ≤ uBound.length) :
    tm2SolveUnaryCap2AtOrder (encodePair uBound (encodePair (List.replicate A_size true)
      (encodePair (encodeList (D.map encodeNatWord))
        (encodePair (natToBits n) (encodeFactList (allIntervalFactsList n)))))) =
      encodeOptCode (solveUnaryCap2AtOrder A_size D n) := by
  have hn : n ≤ uBound.length := by omega
  dsimp [tm2SolveUnaryCap2AtOrder, solveUnaryCap2AtOrder]
  simp only [pairFst_encodePair, pairSnd_encodePair]
  have hpure_eq :
      listAllWithEnv
        (fun pn => !(pairSnd (tm2WordRuns0 (pairSnd pn))).isEmpty ||
          tm2NatEq (listLength (pairSnd pn)) (pairFst pn))
        (encodePair (natToBits n) (encodeList (D.map encodeNatWord))) =
        D.all (fun w => if nonACount 0 w == 0 then w.length == n else true) := by
    rw [listAllWithEnv_encodeList, List.all_map]
    refine list_all_congr fun w _ => ?_
    simp only [Function.comp_def, pairFst_encodePair, pairSnd_encodePair, tm2WordRuns0_encodeNatWord]
    have hlen : listLength (encodeNatWord w) = natToBits w.length := by
      unfold encodeNatWord; rw [listLength_encodeList, List.length_map]
    have hemp : (encodeNatWord (wordRuns 0 w).2).isEmpty = decide (nonACount 0 w = 0) := by
      rw [← wordRuns_snd_length 0 w]
      unfold encodeNatWord
      cases (wordRuns 0 w).2 <;> simp
    rw [hlen, hemp, tm2NatEq_iff, bitsToNat_natToBits]
    by_cases h0 : nonACount 0 w = 0 <;> by_cases hwl : w.length = n <;> simp [h0, hwl]
  rw [hpure_eq]
  cases hpure : D.all (fun w => if nonACount 0 w == 0 then w.length == n else true)
  · simp [encodeOptCode]
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [tm2ExtractOneM_eq, tm2ExtractTwoM_eq]
    set oneM := (extractCap2Constraints D).1
    set twoM := (extractCap2Constraints D).2
    have h1M_bound : ∀ t ∈ oneM, t.2.2 + n ≤ uBound.length := by
      rintro ⟨i, β, y⟩ ht
      obtain ⟨w, hwD, hwr⟩ := mem_extractOneM_iff.mp ht
      have hlen_wr := wordRuns_sum_add_len w
      rw [hwr] at hlen_wr
      simp only [List.sum_cons, List.sum_nil, add_zero, List.length_cons, List.length_nil] at hlen_wr
      have := hD_len w hwD
      dsimp only
      omega
    have h2M_bound : ∀ t ∈ twoM, t.2.2.1 ≤ uBound.length := by
      rintro ⟨i, β, k, γ, q⟩ ht
      obtain ⟨w, hwD, hwr⟩ := mem_extractTwoM_iff.mp ht
      have hlen_wr := wordRuns_sum_add_len w
      rw [hwr] at hlen_wr
      simp only [List.sum_cons, List.sum_nil, add_zero, List.length_cons, List.length_nil] at hlen_wr
      have := hD_len w hwD
      dsimp only
      omega
    have hShiftAll : ∀ i β,
        (if ((twoM.filter fun t => t.1 == i && t.2.1 == β).map (fun t => t.2.2.1)).isEmpty
          then 0 else ((twoM.filter fun t => t.1 == i && t.2.1 == β).map (fun t => t.2.2.1)).foldl max 0 + 1) +
          2 * n ≤ uBound.length := by
      intro i β
      set fK := (twoM.filter fun t => t.1 == i && t.2.1 == β).map (fun t => t.2.2.1)
      by_cases hfK : fK.isEmpty
      · rw [ite_eq_left hfK]; omega
      · rw [ite_eq_right hfK]
        have hmem_le : ∀ k ∈ fK, k + 1 + 2 * n ≤ uBound.length := by
          intro k hk
          rcases List.mem_map.mp hk with ⟨⟨i', β', k', γ', q'⟩, ht, rfl⟩
          obtain ⟨w, hwD, hwr⟩ := mem_extractTwoM_iff.mp (List.mem_filter.mp ht).1
          have hlen_wr := wordRuns_sum_add_len w
          rw [hwr] at hlen_wr
          simp only [List.sum_cons, List.sum_nil, add_zero, List.length_cons, List.length_nil] at hlen_wr
          have := hD_shift w hwD
          dsimp only
          omega
        cases hfK_eq : fK with
        | nil => simp [hfK_eq] at hfK
        | cons k₀ ks =>
          have hle_init : ∀ (L : List ℕ) (acc : ℕ),
              acc + 1 + 2 * n ≤ uBound.length →
              (∀ x ∈ L, x + 1 + 2 * n ≤ uBound.length) →
              L.foldl max acc + 1 + 2 * n ≤ uBound.length := by
            intro L; induction L with
            | nil => intro acc hacc _; exact hacc
            | cons a as iha =>
              intro acc hacc hL
              simp only [List.foldl_cons]
              apply iha
              · have ha := hL a (by simp); omega
              · intro x hx; exact hL x (by simp [hx])
          simp only [List.foldl_cons]
          have hk0 : k₀ + 1 + 2 * n ≤ uBound.length := hmem_le k₀ (by simp [hfK_eq])
          exact hle_init ks (max 0 k₀) (by omega) fun x hx => hmem_le x (by simp [hfK_eq, hx])
    dsimp [encodeFactList]
    rw [listFirstSomeWithEnv_encodeList]
    have hstep_eq : ∀ pq ∈ allIntervalFactsList n,
        tm2AtOrderStep (encodePair
          (encodePair uBound (encodePair (List.replicate A_size true) (encodePair (natToBits n)
            (encodePair (encodeList (oneM.map encodeOneMItem)) (encodeList (twoM.map encodeTwoMItem))))))
          (encodeFact pq)) =
        encodeOptCode (solveUnaryCap2Fixed A_size n pq.1 pq.2 oneM twoM) := by
      intro pq hpq
      obtain ⟨hIlt, hJlt, _, _⟩ := allIntervalFactsList_elem_bounds hn1 hpq
      dsimp [tm2AtOrderStep, encodeFact]
      simp only [pairFst_encodePair, pairSnd_encodePair]
      exact tm2SolveUnaryCap2Fixed_eq uBound A_size n pq.1 pq.2 oneM twoM hn1 hn
        (fun p hp => le_of_lt (hIlt p hp)) (fun q hq => le_of_lt (hJlt q hq))
        h1M_bound h2M_bound hShiftAll
    have hgen : ∀ (L : List (List ℕ × List ℕ)),
        (∀ pq ∈ L, pq ∈ allIntervalFactsList n) →
        List.find? (fun x =>
          pairFst (tm2AtOrderStep (encodePair
            (encodePair uBound (encodePair (List.replicate A_size true) (encodePair (natToBits n)
              (encodePair (encodeList (oneM.map encodeOneMItem)) (encodeList (twoM.map encodeTwoMItem)))))) x)) ==
          [true]) (L.map encodeFact) =
        (L.find? fun pq => (solveUnaryCap2Fixed A_size n pq.1 pq.2 oneM twoM).isSome).map encodeFact := by
      intro L hL
      induction L with
      | nil => simp
      | cons pq rest ih =>
        have hfx := hstep_eq pq (hL pq (by simp))
        simp only [List.map_cons, List.find?_cons]
        rw [hfx]
        cases hsol : solveUnaryCap2Fixed A_size n pq.1 pq.2 oneM twoM with
        | none =>
          rw [encodeOptCode, pairFst_encodePair]
          have hne : ([false] == [true]) = false := rfl
          rw [hne]
          simp only [Option.isSome_none]
          exact ih (fun x hx => hL x (by simp [hx]))
        | some C =>
          rw [encodeOptCode, pairFst_encodePair]
          have hte : ([true] == [true]) = true := rfl
          rw [hte]
          simp only [Option.isSome_some]
          rfl
    rw [hgen (allIntervalFactsList n) (fun _ hx => hx)]
    cases hf : (allIntervalFactsList n).find?
        (fun pq => (solveUnaryCap2Fixed A_size n pq.1 pq.2 oneM twoM).isSome) with
    | none =>
      have hfs : firstSome (fun pq => solveUnaryCap2Fixed A_size n pq.1 pq.2 oneM twoM)
          (allIntervalFactsList n) = none := by
        clear hgen
        generalize allIntervalFactsList n = L at hf ⊢
        induction L with
        | nil => rfl
        | cons pq rest ih =>
          simp only [List.find?_cons] at hf
          cases hsol : solveUnaryCap2Fixed A_size n pq.1 pq.2 oneM twoM with
          | none =>
            simp only [firstSome, hsol]
            rw [hsol] at hf
            simp only [Option.isSome_none] at hf
            exact ih hf
          | some C => rw [hsol] at hf; simp at hf
      simp [hfs, encodeOptCode]
    | some pq =>
      have hpq_mem : pq ∈ allIntervalFactsList n := List.mem_of_find?_eq_some hf
      have hsol_some : (solveUnaryCap2Fixed A_size n pq.1 pq.2 oneM twoM).isSome = true :=
        List.find?_some (p := fun (pq : List ℕ × List ℕ) =>
          (solveUnaryCap2Fixed A_size n pq.1 pq.2 oneM twoM).isSome) hf
      obtain ⟨C, hC⟩ := Option.isSome_iff_exists.mp hsol_some
      have hfs : firstSome (fun pq' => solveUnaryCap2Fixed A_size n pq'.1 pq'.2 oneM twoM)
          (allIntervalFactsList n) = some C := by
        clear hgen hpq_mem hsol_some
        generalize allIntervalFactsList n = L at hf ⊢
        induction L with
        | nil => simp at hf
        | cons x xs ih =>
          simp only [List.find?_cons] at hf
          cases hsol : solveUnaryCap2Fixed A_size n x.1 x.2 oneM twoM with
          | none =>
            rw [hsol] at hf
            simp only [Option.isSome_none] at hf
            simp only [firstSome, hsol]
            exact ih hf
          | some C' =>
            rw [hsol] at hf
            simp only [Option.isSome_some, Option.some.injEq] at hf
            subst hf
            rw [hC] at hsol
            simp only [Option.some.injEq] at hsol
            subst hsol
            simp [firstSome, hC]
      simp only [Option.map_some, hfs]
      rw [hstep_eq pq hpq_mem, hC]

end UnarySolverTM2

/-! ## Section 6: Main polynomial-time cap-2 decider and witness reconstructor -/

section MainCap2PolyTime

noncomputable def tm2WordCapGt2 (wB : List Bool) : Bool :=
  let bs := pairSnd (tm2WordRuns0 wB)
  !bs.isEmpty && !(listTail bs).isEmpty && !(listTail (listTail bs)).isEmpty

private lemma isPolyTimeFn_tm2WordCapGt2 : IsPolyTimeFn (fun wB => [tm2WordCapGt2 wB]) := by
  have hbs := isPolyTimeFn_tm2WordRuns0.comp IsPolyTimeFn.snd
  exact IsPolyTimeFn.boolAnd
    (IsPolyTimeFn.boolAnd (IsPolyTimeFn.boolNot hbs.isEmpty) (IsPolyTimeFn.boolNot hbs.listTail.isEmpty))
    (IsPolyTimeFn.boolNot hbs.listTail.listTail.isEmpty)

private lemma tm2WordCapGt2_encodeNatWord (w : List ℕ) :
    tm2WordCapGt2 (encodeNatWord w) = decide (2 < nonACount 0 w) := by
  dsimp [tm2WordCapGt2]
  rw [tm2WordRuns0_encodeNatWord, pairSnd_encodePair]
  have hlen := wordRuns_snd_length 0 w
  have he0 : ∀ (L : List (List Bool)), (encodeList L).isEmpty = L.isEmpty :=
    fun L => by cases L <;> simp
  unfold encodeNatWord
  rcases hwr : (wordRuns 0 w).2 with _ | ⟨b₁, _ | ⟨b₂, _ | ⟨b₃, bs⟩⟩⟩
  · rw [hwr] at hlen; simp only [List.length_nil] at hlen
    simp only [List.map_nil, he0, List.isEmpty_nil, Bool.not_true, Bool.false_and]
    simp [← hlen]
  · rw [hwr] at hlen; simp only [List.length_cons, List.length_nil] at hlen
    simp only [List.map_cons, List.map_nil, listTail_encodeList_cons, he0,
      List.isEmpty_cons, List.isEmpty_nil, Bool.not_true, Bool.not_false, Bool.and_false, Bool.false_and]
    simp [← hlen]
  · rw [hwr] at hlen; simp only [List.length_cons, List.length_nil] at hlen
    simp only [List.map_cons, List.map_nil, listTail_encodeList_cons, he0,
      List.isEmpty_cons, List.isEmpty_nil, Bool.not_true, Bool.not_false, Bool.and_false]
    simp [← hlen]
  · rw [hwr] at hlen; simp only [List.length_cons] at hlen
    simp only [List.map_cons, listTail_encodeList_cons, he0,
      List.isEmpty_cons, Bool.not_false, Bool.and_self]
    have hlt : 2 < nonACount 0 w := by omega
    simp [hlt]

noncomputable def tm2Cap2OrderFacts (zn : List Bool) : List Bool :=
  listGetNat (pairSnd (pairSnd (pairSnd (pairSnd (pairFst zn))))) (pairSnd zn)

private lemma isPolyTimeFn_tm2Cap2OrderFacts : IsPolyTimeFn tm2Cap2OrderFacts := by
  have henv := IsPolyTimeFn.fst
  have hnB := IsPolyTimeFn.snd
  have htable := (((henv.comp IsPolyTimeFn.snd).comp IsPolyTimeFn.snd).comp IsPolyTimeFn.snd).comp
    IsPolyTimeFn.snd
  have heq : tm2Cap2OrderFacts =
      (fun z => listGetNat (pairFst z) (pairSnd z)) ∘ fun x =>
        encodePair (pairSnd (pairSnd (pairSnd (pairSnd (pairFst x))))) (pairSnd x) := by
    funext x
    simp only [Function.comp_def, pairFst_encodePair, pairSnd_encodePair]
    rfl
  rw [heq]
  exact (htable.pair hnB).comp isPolyTimeFn_listGetNat

noncomputable def tm2Cap2OrderFwd (zn : List Bool) : List Bool :=
  let env := pairFst zn
  let nB := pairSnd zn
  let uB := pairFst env
  let AUnary := pairFst (pairSnd env)
  let DB := pairFst (pairSnd (pairSnd env))
  let factsB := tm2Cap2OrderFacts zn
  tm2SolveUnaryCap2AtOrder (encodePair uB (encodePair AUnary (encodePair DB (encodePair nB factsB))))

private lemma isPolyTimeFn_tm2Cap2OrderFwd : IsPolyTimeFn tm2Cap2OrderFwd := by
  have henv := IsPolyTimeFn.fst
  have hnB := IsPolyTimeFn.snd
  have huB := henv.comp IsPolyTimeFn.fst
  have hAU := (henv.comp IsPolyTimeFn.snd).comp IsPolyTimeFn.fst
  have hDB := ((henv.comp IsPolyTimeFn.snd).comp IsPolyTimeFn.snd).comp IsPolyTimeFn.fst
  have heq : tm2Cap2OrderFwd =
      tm2SolveUnaryCap2AtOrder ∘ fun x =>
        encodePair (pairFst (pairFst x))
          (encodePair (pairFst (pairSnd (pairFst x)))
            (encodePair (pairFst (pairSnd (pairSnd (pairFst x)))) (encodePair (pairSnd x) (tm2Cap2OrderFacts x)))) := rfl
  rw [heq]
  exact (huB.pair (hAU.pair (hDB.pair (hnB.pair isPolyTimeFn_tm2Cap2OrderFacts)))).comp
    isPolyTimeFn_tm2SolveUnaryCap2AtOrder

noncomputable def tm2Cap2OrderRev (zn : List Bool) : List Bool :=
  let env := pairFst zn
  let nB := pairSnd zn
  let uB := pairFst env
  let AUnary := pairFst (pairSnd env)
  let DrevB := pairFst (pairSnd (pairSnd (pairSnd env)))
  let factsB := tm2Cap2OrderFacts zn
  tm2SolveUnaryCap2AtOrder (encodePair uB (encodePair AUnary (encodePair DrevB (encodePair nB factsB))))

private lemma isPolyTimeFn_tm2Cap2OrderRev : IsPolyTimeFn tm2Cap2OrderRev := by
  have henv := IsPolyTimeFn.fst
  have hnB := IsPolyTimeFn.snd
  have huB := henv.comp IsPolyTimeFn.fst
  have hAU := (henv.comp IsPolyTimeFn.snd).comp IsPolyTimeFn.fst
  have hDrevB := (((henv.comp IsPolyTimeFn.snd).comp IsPolyTimeFn.snd).comp IsPolyTimeFn.snd).comp
    IsPolyTimeFn.fst
  have heq : tm2Cap2OrderRev =
      tm2SolveUnaryCap2AtOrder ∘ fun x =>
        encodePair (pairFst (pairFst x))
          (encodePair (pairFst (pairSnd (pairFst x)))
            (encodePair (pairFst (pairSnd (pairSnd (pairSnd (pairFst x)))))
              (encodePair (pairSnd x) (tm2Cap2OrderFacts x)))) := rfl
  rw [heq]
  exact (huB.pair (hAU.pair (hDrevB.pair (hnB.pair isPolyTimeFn_tm2Cap2OrderFacts)))).comp
    isPolyTimeFn_tm2SolveUnaryCap2AtOrder

noncomputable def tm2Cap2OrderStep (zn : List Bool) : List Bool :=
  let fwd := tm2Cap2OrderFwd zn
  if tm2NatEq (pairFst fwd) [true] then fwd
  else
    let rev := tm2Cap2OrderRev zn
    if tm2NatEq (pairFst rev) [true] then encodePair [true] (listMap listReverse (pairSnd rev))
    else encodePair [false] []

private lemma isPolyTimeFn_tm2Cap2OrderStep : IsPolyTimeFn tm2Cap2OrderStep := by
  have hfwd := isPolyTimeFn_tm2Cap2OrderFwd
  have hrev := isPolyTimeFn_tm2Cap2OrderRev
  have hrevOut := (IsPolyTimeFn.const [true]).pair
    ((hrev.comp IsPolyTimeFn.snd).comp (IsPolyTimeFn.listMap isPolyTimeFn_listReverse))
  have hElse := IsPolyTimeFn.ite
    (IsPolyTimeFn.tm2NatEq (hrev.comp IsPolyTimeFn.fst) (IsPolyTimeFn.const [true]))
    hrevOut (IsPolyTimeFn.const (encodePair [false] []))
  exact IsPolyTimeFn.ite
    (IsPolyTimeFn.tm2NatEq (hfwd.comp IsPolyTimeFn.fst) (IsPolyTimeFn.const [true]))
    hfwd hElse

noncomputable def tm2Cap2SolvePos (x : List Bool) : List Bool :=
  let AUnary := pairFst x
  let DB := pairSnd x
  if listAny (fun wB => wB.isEmpty) DB then encodePair [false] []
  else if listAny tm2WordCapGt2 DB then encodePair [false] []
  else
    let uB := List.replicate ((20 * Polynomial.X + Polynomial.C 40).eval x.length) true
    let hBits := tm2FinHeightBound0 DB
    let hUnary := natToUnaryBounded (encodePair uB hBits)
    let twoHUnary := hUnary ++ hUnary
    let table := tm2AllIntervalFactsTable (encodePair uB twoHUnary)
    let orders := listTail (natRange (true :: twoHUnary))
    let DrevB := listMap listReverse DB
    let env := encodePair uB (encodePair AUnary (encodePair DB (encodePair DrevB table)))
    let resOpt := listFirstSomeWithEnv tm2Cap2OrderStep (encodePair env orders)
    if tm2NatEq (pairFst resOpt) [true] then encodePair [true] (encodePair AUnary (pairSnd resOpt))
    else encodePair [false] []

private lemma isPolyTimeFn_tm2Cap2SolvePos : IsPolyTimeFn tm2Cap2SolvePos := by
  have hAU := IsPolyTimeFn.fst
  have hDB := IsPolyTimeFn.snd
  have hNil := hDB.comp (IsPolyTimeFn.listAny IsPolyTimeFn.id.isEmpty)
  have hCap := hDB.comp (IsPolyTimeFn.listAny isPolyTimeFn_tm2WordCapGt2)
  have huB := isPolyTimeFn_unaryPoly (20 * Polynomial.X + Polynomial.C 40)
  have hhBits := IsPolyTimeFn.tm2FinHeightBound0 hDB
  have hhUnary := IsPolyTimeFn.natToUnaryBounded huB hhBits
  have htwoH := hhUnary.append hhUnary
  have htable := (huB.pair htwoH).comp isPolyTimeFn_tm2AllIntervalFactsTable
  have horders := (htwoH.cons true).natRange.listTail
  have hDrevB := hDB.comp (IsPolyTimeFn.listMap isPolyTimeFn_listReverse)
  have henv := huB.pair (hAU.pair (hDB.pair (hDrevB.pair htable)))
  have hres := (henv.pair horders).comp (IsPolyTimeFn.listFirstSomeWithEnv isPolyTimeFn_tm2Cap2OrderStep)
  have hSucc := (IsPolyTimeFn.const [true]).pair (hAU.pair (hres.comp IsPolyTimeFn.snd))
  have hOut := IsPolyTimeFn.ite
    (IsPolyTimeFn.tm2NatEq (hres.comp IsPolyTimeFn.fst) (IsPolyTimeFn.const [true]))
    hSucc (IsPolyTimeFn.const (encodePair [false] []))
  exact IsPolyTimeFn.ite hNil (IsPolyTimeFn.const (encodePair [false] []))
    (IsPolyTimeFn.ite hCap (IsPolyTimeFn.const (encodePair [false] [])) hOut)

/-- Polynomial-time TM2 witness reconstructor for variable-alphabet cap-2 finite maximal code
    inclusion. Returns `encodePair [true] (encodeVarCodeInst A_size C)` on valid satisfiable
    instances and `encodePair [false] []` otherwise. -/
noncomputable def tm2Cap2Reconstruct (x : List Bool) : List Bool :=
  if !isValidVarCodeInst x then encodePair [false] []
  else if (pairFst x).isEmpty then
    if (pairSnd x).isEmpty then encodePair [true] x else encodePair [false] []
  else tm2Cap2SolvePos x

/-- Polynomial-time TM2 decision procedure for `VarAlphaCap2FMCInclusion`. -/
noncomputable def tm2Cap2Decide (x : List Bool) : Bool :=
  tm2NatEq (pairFst (tm2Cap2Reconstruct x)) [true]

theorem cap2_reconstruct_polyTime : IsPolyTimeFn tm2Cap2Reconstruct := by
  have hValid := isPolyTimeFn_isValidVarCodeInst
  have hA0 := IsPolyTimeFn.fst.isEmpty
  have hD0 := IsPolyTimeFn.snd.isEmpty
  have hZero := IsPolyTimeFn.ite hD0 ((IsPolyTimeFn.const [true]).pair IsPolyTimeFn.id)
    (IsPolyTimeFn.const (encodePair [false] []))
  exact IsPolyTimeFn.ite (IsPolyTimeFn.boolNot hValid) (IsPolyTimeFn.const (encodePair [false] []))
    (IsPolyTimeFn.ite hA0 hZero isPolyTimeFn_tm2Cap2SolvePos)

theorem cap2_decide_polyTime : IsPolyTimeFn (fun x => [tm2Cap2Decide x]) :=
  IsPolyTimeFn.tm2NatEq (cap2_reconstruct_polyTime.comp IsPolyTimeFn.fst) (IsPolyTimeFn.const [true])

private lemma listReverse_encodeNatWord (w : List ℕ) :
    listReverse (encodeNatWord w) = encodeNatWord w.reverse := by
  unfold encodeNatWord
  rw [listReverse_encodeList, List.map_reverse]

private lemma listMap_listReverse_encodeCode (C : List (List ℕ)) :
    listMap listReverse (encodeList (C.map encodeNatWord)) =
      encodeList ((C.map List.reverse).map encodeNatWord) := by
  rw [listMap_encodeList, List.map_map, List.map_map]
  congr 1
  refine List.map_congr_left fun w _ => ?_
  simp [listReverse_encodeNatWord]

private lemma list_any_congr {α : Type*} {p q : α → Bool} :
    ∀ {l : List α}, (∀ a ∈ l, p a = q a) → l.any p = l.any q
  | [], _ => rfl
  | a :: as, h => by
    simp only [List.any_cons]
    rw [h a (by simp), list_any_congr fun x hx => h x (by simp [hx])]

theorem tm2Cap2Reconstruct_eq (A_size : ℕ) (D : List (List ℕ))
    (hD : ∀ w ∈ D, ∀ c ∈ w, c < A_size) :
    tm2Cap2Reconstruct (encodeVarCodeInst A_size D) =
      match natSolveCap2 A_size D with
      | none => encodePair [false] []
      | some C => encodePair [true] (encodeVarCodeInst A_size C) := by
  set x := encodeVarCodeInst A_size D
  have hvalid : isValidVarCodeInst x = true :=
    (isValidVarCodeInst_iff x).mpr ⟨A_size, D, hD, rfl⟩
  dsimp [tm2Cap2Reconstruct, natSolveCap2]
  rw [ite_eq_right (by simp [hvalid])]
  have hx_fst : pairFst x = List.replicate A_size true := by
    simp [x, encodeVarCodeInst, pairFst_encodePair]
  have hx_snd : pairSnd x = encodeList (D.map encodeNatWord) := by
    simp [x, encodeVarCodeInst, pairSnd_encodePair]
  cases hA : A_size with
  | zero =>
    have hf0 : (pairFst x).isEmpty = true := by simp [hx_fst, hA]
    have hA0 : (0 == 0) = true := rfl
    rw [ite_eq_left hf0, ite_eq_left hA0]
    have hs0 : (pairSnd x).isEmpty = D.isEmpty := by
      rw [hx_snd]; cases D <;> simp
    rw [hs0]
    cases hDe : D.isEmpty
    · simp
    · have hDn : D = [] := List.isEmpty_iff.mp hDe
      simp [x, hA, hDn]
  | succ a' =>
    have hf_ne : (pairFst x).isEmpty = false := by simp [hx_fst, hA]
    have hA0 : (a' + 1 == 0) = false := rfl
    rw [ite_eq_right (by simp [hf_ne]), ite_eq_right (by simp [hA0])]
    dsimp [tm2Cap2SolvePos]
    rw [hx_fst, hx_snd]
    have hnil_eq : listAny (fun wB => wB.isEmpty) (encodeList (D.map encodeNatWord)) =
        D.any List.isEmpty := by
      rw [listAny_encodeList, List.any_map]
      refine list_any_congr fun w _ => ?_
      unfold encodeNatWord
      cases w <;> simp
    have hcap_eq : listAny tm2WordCapGt2 (encodeList (D.map encodeNatWord)) =
        D.any (fun w => 2 < nonACount 0 w) := by
      rw [listAny_encodeList, List.any_map]
      refine list_any_congr fun w _ => ?_
      simp [tm2WordCapGt2_encodeNatWord]
    have halpha : D.any (fun w => w.any (fun c => a' + 1 ≤ c)) = false := by
      rw [List.any_eq_false]
      intro w hw
      simp only [List.any_eq_true, not_exists, not_and, decide_eq_true_eq, not_le]
      simpa [hA] using hD w hw
    rw [hnil_eq, hcap_eq, halpha]
    by_cases hnil : D.any List.isEmpty
    · simp [hnil]
    · rw [ite_eq_right hnil, ite_eq_right hnil]
      by_cases hcap : D.any (fun w => 2 < nonACount 0 w)
      · simp [hcap]
      · rw [ite_eq_right hcap, ite_eq_right hcap]
        simp only [Bool.false_eq_true, ↓reduceIte]
        have ⟨_, _, hw_len, hH_le⟩ := encodeVarCodeInst_bounds (A_size := A_size) (D := D)
        have hlen_uB : (20 * Polynomial.X + Polynomial.C 40 : Polynomial ℕ).eval x.length =
            20 * x.length + 40 := by
          simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X]
        set uBound := List.replicate ((20 * Polynomial.X + Polynomial.C 40 : Polynomial ℕ).eval x.length) true
        have huB_len : uBound.length = 20 * x.length + 40 := by
          simp [uBound]
        set H := finHeightBound 0 D
        have hH_le' : H ≤ x.length + 1 := by simpa [H, x] using hH_le
        have hH_uB : H ≤ uBound.length := by omega
        have h2H_uB : 2 * H ≤ uBound.length := by omega
        have hhUnary : natToUnaryBounded (encodePair uBound (tm2FinHeightBound0 (encodeList (D.map encodeNatWord)))) =
            List.replicate H true := by
          rw [tm2FinHeightBound0_encodeList, natToUnaryBounded_encodePair, bitsToNat_natToBits,
            min_eq_right hH_uB]
        have htwoH : List.replicate H true ++ List.replicate H true = List.replicate (2 * H) true := by
          rw [← List.replicate_add]; congr 1; omega
        rw [hhUnary, htwoH]
        have htable : tm2AllIntervalFactsTable (encodePair uBound (List.replicate (2 * H) true)) =
            encodeList ((List.range (2 * H + 1)).map fun m => encodeFactList (allIntervalFactsList m)) :=
          tm2AllIntervalFactsTable_eq uBound (2 * H) h2H_uB
        have horders : listTail (natRange (true :: List.replicate (2 * H) true)) =
            encodeList (((List.range (2 * H + 1)).drop 1).map natToBits) := by
          have hrep' : (true :: List.replicate (2 * H) true) = List.replicate (2 * H + 1) true := by
            rw [List.replicate_succ]
          rw [hrep', natRange_replicate, List.range_succ_eq_map]
          simp only [List.map_cons, listTail_encodeList_cons, List.drop_succ_cons, List.drop_zero]
        have hDrev : listMap listReverse (encodeList (D.map encodeNatWord)) =
            encodeList ((D.map List.reverse).map encodeNatWord) :=
          listMap_listReverse_encodeCode D
        rw [htable, horders, hDrev, listFirstSomeWithEnv_encodeList]
        set Drev := D.map List.reverse
        set table := encodeList ((List.range (2 * H + 1)).map fun m => encodeFactList (allIntervalFactsList m))
        set env := encodePair uBound (encodePair (List.replicate A_size true)
          (encodePair (encodeList (D.map encodeNatWord))
            (encodePair (encodeList (Drev.map encodeNatWord)) table)))
        let fOrder : ℕ → Option (List (List ℕ)) := fun n =>
          match solveUnaryCap2AtOrder A_size D n with
          | some C => some C
          | none => (solveUnaryCap2AtOrder A_size Drev n).map (List.map List.reverse)
        have hstep_eq : ∀ n ∈ (List.range (2 * H + 1)).drop 1,
            tm2Cap2OrderStep (encodePair env (natToBits n)) = encodeOptCode (fOrder n) := by
          intro n hn_mem
          have hn_range : n ∈ List.range (2 * H + 1) := List.mem_of_mem_drop hn_mem
          have hn_lt : n < 2 * H + 1 := List.mem_range.mp hn_range
          have hn1 : 1 ≤ n := by
            by_contra hn0
            have h0 : n = 0 := by omega
            subst h0
            rw [List.range_succ_eq_map] at hn_mem
            simp only [List.drop_succ_cons, List.drop_zero, List.mem_map] at hn_mem
            rcases hn_mem with ⟨k, _, hk⟩
            omega
          have h2n : 2 * n ≤ uBound.length := by omega
          have hD_len : ∀ w ∈ D, w.length + n ≤ uBound.length := by
            intro w hw; have := hw_len w hw; change w.length ≤ x.length at this; omega
          have hD_shift : ∀ w ∈ D, w.length + 1 + 2 * n ≤ uBound.length := by
            intro w hw; have := hw_len w hw; change w.length ≤ x.length at this; omega
          have hDrev_len : ∀ w ∈ Drev, w.length + n ≤ uBound.length := by
            intro w hw
            rcases List.mem_map.mp hw with ⟨u, hu, rfl⟩
            have := hw_len u hu; change u.length ≤ x.length at this
            rw [List.length_reverse]; omega
          have hDrev_shift : ∀ w ∈ Drev, w.length + 1 + 2 * n ≤ uBound.length := by
            intro w hw
            rcases List.mem_map.mp hw with ⟨u, hu, rfl⟩
            have := hw_len u hu; change u.length ≤ x.length at this
            rw [List.length_reverse]; omega
          have hget : listGetNat table (natToBits n) = encodeFactList (allIntervalFactsList n) := by
            dsimp [table]
            have hlen_lt : n < ((List.range (2 * H + 1)).map
                fun m => encodeFactList (allIntervalFactsList m)).length := by
              simp [hn_lt]
            rw [listGetNat_encodeList _ hlen_lt]
            simp
          dsimp [tm2Cap2OrderStep, tm2Cap2OrderFwd, tm2Cap2OrderRev, tm2Cap2OrderFacts, env, fOrder]
          simp only [pairFst_encodePair, pairSnd_encodePair, hget]
          rw [tm2SolveUnaryCap2AtOrder_eq uBound A_size D n hn1 h2n hD_len hD_shift]
          cases hfwd : solveUnaryCap2AtOrder A_size D n with
          | some Cf =>
            rw [encodeOptCode, pairFst_encodePair, tm2NatEq_iff]
            simp [bitsToNat]
          | none =>
            rw [encodeOptCode, pairFst_encodePair, tm2NatEq_iff]
            have hne : decide (bitsToNat [false] = bitsToNat [true]) = false := rfl
            rw [hne]
            simp only [Bool.false_eq_true, ↓reduceIte]
            rw [tm2SolveUnaryCap2AtOrder_eq uBound A_size Drev n hn1 h2n hDrev_len hDrev_shift]
            cases hrev : solveUnaryCap2AtOrder A_size Drev n with
            | none =>
              rw [encodeOptCode, pairFst_encodePair, tm2NatEq_iff]
              rw [hne]
              simp [encodeOptCode]
            | some Crev =>
              rw [encodeOptCode, pairFst_encodePair, pairSnd_encodePair, tm2NatEq_iff]
              have hte : decide (bitsToNat [true] = bitsToNat [true]) = true := rfl
              rw [hte]
              simp only [↓reduceIte, Option.map_some, encodeOptCode]
              rw [listMap_listReverse_encodeCode]
        have hgen : ∀ (L : List ℕ), (∀ n ∈ L, n ∈ (List.range (2 * H + 1)).drop 1) →
            List.find? (fun nb => pairFst (tm2Cap2OrderStep (encodePair env nb)) == [true]) (L.map natToBits) =
              (L.find? fun n => (fOrder n).isSome).map natToBits := by
          intro L hL
          induction L with
          | nil => simp
          | cons n ns ih =>
            have hfx := hstep_eq n (hL n (by simp))
            simp only [List.map_cons, List.find?_cons]
            rw [hfx]
            cases hfo : fOrder n with
            | none =>
              rw [encodeOptCode, pairFst_encodePair]
              have hne : ([false] == [true]) = false := rfl
              rw [hne]
              simp only [Option.isSome_none]
              exact ih (fun m hm => hL m (by simp [hm]))
            | some C =>
              rw [encodeOptCode, pairFst_encodePair]
              have hte : ([true] == [true]) = true := rfl
              rw [hte]
              simp only [Option.isSome_some]
              rfl
        rw [hgen ((List.range (2 * H + 1)).drop 1) (fun _ hx => hx)]
        cases hf : ((List.range (2 * H + 1)).drop 1).find? (fun n => (fOrder n).isSome) with
        | none =>
          have hfs : firstSome fOrder ((List.range (2 * H + 1)).drop 1) = none := by
            generalize (List.range (2 * H + 1)).drop 1 = L at hf ⊢
            induction L with
            | nil => rfl
            | cons n ns ih =>
              simp only [List.find?_cons] at hf
              cases hfo : fOrder n with
              | none =>
                simp only [firstSome, hfo]
                rw [hfo] at hf
                simp only [Option.isSome_none] at hf
                exact ih hf
              | some C => rw [hfo] at hf; simp at hf
          dsimp only [fOrder] at hfs
          rw [← hA]
          erw [hfs]
          simp [tm2NatEq_iff, bitsToNat]
        | some n =>
          have hn_mem : n ∈ (List.range (2 * H + 1)).drop 1 := List.mem_of_find?_eq_some hf
          have hsome : (fOrder n).isSome = true :=
            List.find?_some (p := fun n : ℕ => (fOrder n).isSome) hf
          obtain ⟨C, hC⟩ := Option.isSome_iff_exists.mp hsome
          have hfs : firstSome fOrder ((List.range (2 * H + 1)).drop 1) = some C := by
            clear hgen hn_mem hsome
            generalize (List.range (2 * H + 1)).drop 1 = L at hf ⊢
            induction L with
            | nil => simp at hf
            | cons m ms ih =>
              simp only [List.find?_cons] at hf
              cases hfo : fOrder m with
              | none =>
                rw [hfo] at hf
                simp only [Option.isSome_none] at hf
                simp only [firstSome, hfo]
                exact ih hf
              | some C' =>
                rw [hfo] at hf
                simp only [Option.isSome_some, Option.some.injEq] at hf
                subst hf
                rw [hC] at hfo
                simp only [Option.some.injEq] at hfo
                subst hfo
                simp [firstSome, hC]
          dsimp only [fOrder] at hfs
          rw [← hA]
          erw [hfs]
          simp only [Option.map_some]
          rw [hstep_eq n hn_mem, hC, encodeOptCode, pairFst_encodePair, pairSnd_encodePair, tm2NatEq_iff]
          have hte : decide (bitsToNat [true] = bitsToNat [true]) = true := rfl
          rw [hte]
          simp [encodeVarCodeInst, hA]

theorem cap2_inP : ComplexityFMCInclusion.InP VarAlphaCap2FMCInclusion := by
  refine ⟨tm2Cap2Decide, cap2_decide_polyTime, ?_⟩
  intro x
  by_cases hv : isValidVarCodeInst x = true
  · obtain ⟨A_size, D, hD, rfl⟩ := (isValidVarCodeInst_iff x).mp hv
    rw [varAlphaCap2_mem_iff_of_valid hD]
    dsimp [tm2Cap2Decide]
    rw [tm2Cap2Reconstruct_eq A_size D hD]
    cases A_size with
    | zero =>
      simp only [natSolveCap2, beq_self_eq_true, ↓reduceIte]
      have hft : tm2NatEq [false] [true] = false := rfl
      have htt : tm2NatEq [true] [true] = true := rfl
      cases hDe : D.isEmpty
      · simp only [Bool.false_eq_true, ↓reduceIte, pairFst_encodePair, hft, false_iff]
        intro h0; subst h0; simp at hDe
      · simp only [↓reduceIte, pairFst_encodePair, htt, true_iff]
        exact List.isEmpty_iff.mp hDe
    | succ a' =>
      have hpos : 1 ≤ a' + 1 := by omega
      have hne0 : a' + 1 ≠ 0 := by omega
      simp only [dite_eq_right hne0]
      dsimp only [natWordListToFinSet]
      rw [show (⟨0, Nat.pos_of_ne_zero hne0⟩ : Fin (a' + 1)) = ⟨0, hpos⟩ from rfl]
      rw [← solveCap2_iff_hasCapCompletion (a' + 1) hpos D hD]
      have hft : tm2NatEq [false] [true] = false := rfl
      have htt : tm2NatEq [true] [true] = true := rfl
      cases hns : natSolveCap2 (a' + 1) D with
      | none => simp [hft]
      | some C => simp [htt]
  · have hv' : isValidVarCodeInst x = false := Bool.eq_false_iff.mpr hv
    constructor
    · intro hdec
      dsimp [tm2Cap2Decide, tm2Cap2Reconstruct] at hdec
      rw [ite_eq_left (by simp [hv'])] at hdec
      simp [tm2NatEq_iff, bitsToNat] at hdec
    · intro hx
      exact absurd (varAlphaCap2_mem_implies_valid hx) hv

theorem cap2_reconstruct_sound (A_size : ℕ) (hA : 1 ≤ A_size) (D : List (List ℕ))
    (hD : ∀ w ∈ D, ∀ c ∈ w, c < A_size) :
    let x := ComplexityFMCInclusion.encodeVarCodeInst A_size D
    (x ∈ VarAlphaCap2FMCInclusion ↔ ComplexityFMCInclusion.pairFst (tm2Cap2Reconstruct x) = [true]) ∧
    (x ∈ VarAlphaCap2FMCInclusion →
      ∃ C : List (List ℕ),
        ComplexityFMCInclusion.pairSnd (tm2Cap2Reconstruct x) =
          ComplexityFMCInclusion.encodeVarCodeInst A_size C ∧
        ({w : List (Fin A_size) | w.map Fin.val ∈ C}).Finite ∧
        BoundedCodeFactors.IsMaximalCode ({w : List (Fin A_size) | w.map Fin.val ∈ C}) ∧
        (∀ w ∈ D, w ∈ C) ∧
        (∀ w ∈ C, ∀ c ∈ w, c < A_size) ∧
        (∀ w ∈ C, nonACount (0 : ℕ) w ≤ 2) ∧
        ∃ n, 1 ≤ n ∧ n ≤ 2 * finHeightBound 0 D ∧ List.replicate n 0 ∈ C) := by
  intro x
  have hmem_iff : x ∈ VarAlphaCap2FMCInclusion ↔ (natSolveCap2 A_size D).isSome = true := by
    rw [varAlphaCap2_mem_iff_of_valid hD]
    have hne0 : A_size ≠ 0 := by omega
    rw [dite_eq_right hne0]
    dsimp only [natWordListToFinSet]
    rw [solveCap2_iff_hasCapCompletion A_size hA D hD]
  have hrec := tm2Cap2Reconstruct_eq A_size D hD
  constructor
  · rw [hmem_iff]
    cases hns : natSolveCap2 A_size D with
    | none => simp [x, hrec, hns]
    | some C => simp [x, hrec, hns]
  · intro hx
    have hsome : (natSolveCap2 A_size D).isSome = true := hmem_iff.mp hx
    obtain ⟨C, hC⟩ := Option.isSome_iff_exists.mp hsome
    refine ⟨C, ?_, solveCap2_sound A_size hA D C hD hC⟩
    change pairSnd (tm2Cap2Reconstruct (encodeVarCodeInst A_size D)) = encodeVarCodeInst A_size C
    rw [hrec, hC, pairSnd_encodePair]

end MainCap2PolyTime

end SharpCubicCodeCompletion



