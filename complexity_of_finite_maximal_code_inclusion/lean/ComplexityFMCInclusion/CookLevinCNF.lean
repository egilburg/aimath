import ComplexityFMCInclusion.CookLevinMicro

/-!
# Unconditional Cook–Levin Theorem for Mathlib's `Turing.FinTM2` (`ComplexityFMCInclusion`)

Part 2 of the unconditional, zero-axiom Cook–Levin theorem:

1. **Zero-Tseitin 3-CNF Encoding of `MicroTM` Execution (`cookLevinInst`)**:
   Encodes bounded `T'`-step accepting traces of `μ : MicroTM` on `encodePair x w`
   (`w.length ≤ W`) as a `ThreeSATInst` using only state and cell variables
   (zero Tseitin auxiliary variables) with four clause groups:
   `atMostOne`, initial (`t = 0`), deterministic transitions (`0 ≤ t < T'`),
   and acceptance (`t = T'`).
2. **Exact Trace Equivalence (`cookLevinInst_satisfiable_iff`)**:
   `(cookLevinInst μ p T'Poly x).Satisfiable` iff there exists a witness `w` with
   `w.length ≤ p.eval x.length` such that `μ` reaches `μ.haltState` with `μ.outTrueSym`
   at stack `μ.outIdx` position `0` in `T'Poly.eval x.length` micro-steps.
3. **Polynomial-Time Reduction (`cookLevin3SATMap`, `isPolyTimeFn_cookLevin3SATMap`)**:
   Explicit `IsPolyTimeFn` computation of `encodeThreeSAT (cookLevinInst μ p T'Poly x)`.
4. **Cook–Levin Theorem (`cook_levin_3sat`, `threeSAT_npHard`, `threeSAT_npComplete`)**.
-/

set_option autoImplicit false

namespace ComplexityFMCInclusion

/-! ## Section 1: Dimensions, Variables, and Clause Constructors -/

section CookLevinVars

/-- Tape/stack height bound `H` for `T'` steps on `encodePair x w` with `w.length ≤ W`. -/
def clHeight (n W T' : ℕ) : ℕ := 2 * n + 1 + W + T' + 2

/-- Number of Boolean variables per time step `t`. -/
def clStride (μ : MicroTM) (H : ℕ) : ℕ := μ.nState + μ.nStk * H * μ.nSym

/-- Total number of Boolean variables in the tableau. -/
def clNumVars (_ : MicroTM) (T' stride : ℕ) : ℕ := (T' + 1) * stride

theorem clHeight_ge_two (n W T' : ℕ) : 2 ≤ clHeight n W T' := by
  dsimp [clHeight]; omega

theorem clStride_pos (μ : MicroTM) (H : ℕ) : 0 < clStride μ H := by
  dsimp [clStride]
  have := μ.hnState
  omega

theorem clNumVars_pos (μ : MicroTM) (T' stride : ℕ) (hstride : 0 < stride) :
    0 < clNumVars μ T' stride := by
  dsimp [clNumVars]
  exact Nat.mul_pos (Nat.succ_pos T') hstride

/-- Clamped `Fin` constructor from `ℕ`. -/
def finClamp (N : ℕ) (hN : 0 < N) (m : ℕ) : Fin N :=
  if h : m < N then ⟨m, h⟩ else ⟨0, hN⟩

@[simp]
theorem finClamp_val_of_lt {N : ℕ} (hN : 0 < N) {m : ℕ} (hm : m < N) :
    (finClamp N hN m).val = m := by
  simp [finClamp, hm]

/-- Variable index (as `ℕ`) for machine state `q` at time `t`. -/
def stVarNat (stride t q : ℕ) : ℕ :=
  t * stride + q

/-- Variable index (as `ℕ`) for symbol `s` at stack `k`, depth `p`, time `t`. -/
def cellVarNat (μ : MicroTM) (H stride t k p s : ℕ) : ℕ :=
  t * stride + μ.nState + (k * H + p) * μ.nSym + s

theorem stVarNat_lt (μ : MicroTM) (H T' t q : ℕ)
    (ht : t ≤ T') (hq : q < μ.nState) :
    stVarNat (clStride μ H) t q < clNumVars μ T' (clStride μ H) := by
  dsimp [stVarNat, clNumVars, clStride]
  have h1 : t * (μ.nState + μ.nStk * H * μ.nSym) + q <
      (t + 1) * (μ.nState + μ.nStk * H * μ.nSym) := by
    rw [Nat.add_mul t 1 _, Nat.one_mul]
    omega
  have h2 : (t + 1) * (μ.nState + μ.nStk * H * μ.nSym) ≤
      (T' + 1) * (μ.nState + μ.nStk * H * μ.nSym) :=
    Nat.mul_le_mul_right _ (Nat.succ_le_succ ht)
  exact lt_of_lt_of_le h1 h2

theorem cellVarNat_lt (μ : MicroTM) (H T' t k p s : ℕ)
    (ht : t ≤ T') (hk : k < μ.nStk) (hp : p < H) (hs : s < μ.nSym) :
    cellVarNat μ H (clStride μ H) t k p s < clNumVars μ T' (clStride μ H) := by
  dsimp [cellVarNat, clNumVars, clStride]
  have hkp : k * H + p < μ.nStk * H := by
    have h1 : k * H + p < (k + 1) * H := by rw [Nat.add_mul k 1 H, Nat.one_mul]; omega
    have h2 : (k + 1) * H ≤ μ.nStk * H := Nat.mul_le_mul_right H hk
    exact lt_of_lt_of_le h1 h2
  have hkps : (k * H + p) * μ.nSym + s < μ.nStk * H * μ.nSym := by
    have h1 : (k * H + p) * μ.nSym + s < (k * H + p + 1) * μ.nSym := by
      rw [Nat.add_mul (k * H + p) 1 μ.nSym, Nat.one_mul]; omega
    have h2 : (k * H + p + 1) * μ.nSym ≤ μ.nStk * H * μ.nSym :=
      Nat.mul_le_mul_right μ.nSym hkp
    exact lt_of_lt_of_le h1 h2
  have hrow : t * (μ.nState + μ.nStk * H * μ.nSym) + μ.nState +
      (k * H + p) * μ.nSym + s <
      (t + 1) * (μ.nState + μ.nStk * H * μ.nSym) := by
    rw [Nat.add_mul t 1 _, Nat.one_mul]
    omega
  have hle : (t + 1) * (μ.nState + μ.nStk * H * μ.nSym) ≤
      (T' + 1) * (μ.nState + μ.nStk * H * μ.nSym) :=
    Nat.mul_le_mul_right _ (Nat.succ_le_succ ht)
  exact lt_of_lt_of_le hrow hle

/-- Variable `Fin` index for machine state `q` at time `t`. -/
def stVarFin (μ : MicroTM) (H T' t q : ℕ) : Fin (clNumVars μ T' (clStride μ H)) :=
  finClamp (clNumVars μ T' (clStride μ H)) (clNumVars_pos μ T' _ (clStride_pos μ H))
    (stVarNat (clStride μ H) t q)

/-- Variable `Fin` index for cell `(k, p)` holding symbol `s` at time `t`. -/
def cellVarFin (μ : MicroTM) (H T' t k p s : ℕ) : Fin (clNumVars μ T' (clStride μ H)) :=
  finClamp (clNumVars μ T' (clStride μ H)) (clNumVars_pos μ T' _ (clStride_pos μ H))
    (cellVarNat μ H (clStride μ H) t k p s)

@[simp]
theorem stVarFin_val (μ : MicroTM) (H T' t q : ℕ) (ht : t ≤ T') (hq : q < μ.nState) :
    (stVarFin μ H T' t q).val = stVarNat (clStride μ H) t q :=
  finClamp_val_of_lt _ (stVarNat_lt μ H T' t q ht hq)

@[simp]
theorem cellVarFin_val (μ : MicroTM) (H T' t k p s : ℕ)
    (ht : t ≤ T') (hk : k < μ.nStk) (hp : p < H) (hs : s < μ.nSym) :
    (cellVarFin μ H T' t k p s).val = cellVarNat μ H (clStride μ H) t k p s :=
  finClamp_val_of_lt _ (cellVarNat_lt μ H T' t k p s ht hk hp hs)

abbrev SATLit (N : ℕ) := Fin N × Bool
abbrev SATClause (N : ℕ) := SATLit N × SATLit N × SATLit N

def posLit {N : ℕ} (v : Fin N) : SATLit N := (v, true)
def negLit {N : ℕ} (v : Fin N) : SATLit N := (v, false)
def unit3 {N : ℕ} (v : Fin N) : SATClause N := (posLit v, posLit v, posLit v)
def imp3 {N : ℕ} (a b : Fin N) : SATClause N := (negLit a, posLit b, posLit b)
def imp2_3 {N : ℕ} (a b c : Fin N) : SATClause N := (negLit a, negLit b, posLit c)
def amo3 {N : ℕ} (a b : Fin N) : SATClause N := (negLit a, negLit b, negLit b)
def tri3 {N : ℕ} (a b c : Fin N) : SATClause N := (posLit a, posLit b, posLit c)

@[simp]
theorem evalLit_pos {N : ℕ} (val : Fin N → Bool) (v : Fin N) :
    evalLit val (posLit v) = val v := rfl

@[simp]
theorem evalLit_neg {N : ℕ} (val : Fin N → Bool) (v : Fin N) :
    evalLit val (negLit v) = !(val v) := rfl

def satClauseHolds {N : ℕ} (val : Fin N → Bool) (cl : SATClause N) : Prop :=
  evalLit val cl.1 = true ∨ evalLit val cl.2.1 = true ∨ evalLit val cl.2.2 = true

theorem satClauseHolds_unit3 {N : ℕ} (val : Fin N → Bool) (v : Fin N) :
    satClauseHolds val (unit3 v) ↔ val v = true := by
  simp [satClauseHolds, unit3]

theorem satClauseHolds_imp3 {N : ℕ} (val : Fin N → Bool) (a b : Fin N) :
    satClauseHolds val (imp3 a b) ↔ (val a = true → val b = true) := by
  simp only [satClauseHolds, imp3, evalLit_neg, evalLit_pos]
  cases val a <;> cases val b <;> simp

theorem satClauseHolds_imp2_3 {N : ℕ} (val : Fin N → Bool) (a b c : Fin N) :
    satClauseHolds val (imp2_3 a b c) ↔ (val a = true → val b = true → val c = true) := by
  simp only [satClauseHolds, imp2_3, evalLit_neg, evalLit_pos]
  cases val a <;> cases val b <;> cases val c <;> simp

theorem satClauseHolds_amo3 {N : ℕ} (val : Fin N → Bool) (a b : Fin N) :
    satClauseHolds val (amo3 a b) ↔ ¬(val a = true ∧ val b = true) := by
  simp only [satClauseHolds, amo3, evalLit_neg]
  cases val a <;> cases val b <;> simp

theorem satClauseHolds_tri3 {N : ℕ} (val : Fin N → Bool) (a b c : Fin N) :
    satClauseHolds val (tri3 a b c) ↔ (val a = true ∨ val b = true ∨ val c = true) := by
  simp [satClauseHolds, tri3]

end CookLevinVars

/-! ## Section 2: Constant `μ`-Tables and Clause Groups -/

section ClauseGroups

private def stateAmoPairs (μ : MicroTM) : List (ℕ × ℕ) :=
  (List.finRange μ.nState).flatMap fun a =>
    (List.finRange μ.nState).filterMap fun b =>
      if a.val < b.val then some (a.val, b.val) else none

private theorem mem_stateAmoPairs_iff (μ : MicroTM) (a b : ℕ) :
    (a, b) ∈ stateAmoPairs μ ↔ a < μ.nState ∧ b < μ.nState ∧ a < b := by
  simp only [stateAmoPairs, List.mem_flatMap, List.mem_filterMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨fa, fb, h⟩
    split_ifs at h with hlt
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨fa.isLt, fb.isLt, hlt⟩
  · rintro ⟨ha, hb, hab⟩
    refine ⟨⟨a, ha⟩, ⟨b, hb⟩, ?_⟩
    simp [hab]

private def cellAmoTriples (μ : MicroTM) : List (ℕ × ℕ × ℕ) :=
  (List.finRange μ.nStk).flatMap fun k =>
    (List.finRange μ.nSym).flatMap fun a =>
      (List.finRange μ.nSym).filterMap fun b =>
        if a.val < b.val then some (k.val, a.val, b.val) else none

private theorem mem_cellAmoTriples_iff (μ : MicroTM) (k a b : ℕ) :
    (k, a, b) ∈ cellAmoTriples μ ↔ k < μ.nStk ∧ a < μ.nSym ∧ b < μ.nSym ∧ a < b := by
  simp only [cellAmoTriples, List.mem_flatMap, List.mem_filterMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨fk, fa, fb, h⟩
    split_ifs at h with hlt
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    exact ⟨fk.isLt, fa.isLt, fb.isLt, hlt⟩
  · rintro ⟨hk, ha, hb, hab⟩
    refine ⟨⟨k, hk⟩, ⟨a, ha⟩, ⟨b, hb⟩, ?_⟩
    simp [hab]

private def otherStacksList (μ : MicroTM) : List ℕ :=
  (List.finRange μ.nStk).filterMap fun k =>
    if k ≠ μ.inIdx then some k.val else none

private theorem mem_otherStacksList_iff (μ : MicroTM) (k : ℕ) :
    k ∈ otherStacksList μ ↔ ∃ hk : k < μ.nStk, ⟨k, hk⟩ ≠ μ.inIdx := by
  simp only [otherStacksList, List.mem_filterMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨fk, h⟩
    split_ifs at h with hne
    simp only [Option.some.injEq] at h
    subst h
    exact ⟨fk.isLt, hne⟩
  · rintro ⟨hk, hne⟩
    refine ⟨⟨k, hk⟩, ?_⟩
    simp [hne]

private def noReadTransList (μ : MicroTM) : List (ℕ × ℕ) :=
  (List.finRange μ.nState).filterMap fun q =>
    match μ.readStk q with
    | none => some (q.val, (μ.nextStateNoRead q).val)
    | some _ => none

private theorem mem_noReadTransList_iff (μ : MicroTM) (q q' : ℕ) :
    (q, q') ∈ noReadTransList μ ↔
      ∃ hq : q < μ.nState, μ.readStk ⟨q, hq⟩ = none ∧ q' = (μ.nextStateNoRead ⟨q, hq⟩).val := by
  simp only [noReadTransList, List.mem_filterMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨fq, h⟩
    cases hr : μ.readStk fq with
    | none =>
      rw [hr] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨fq.isLt, hr, rfl⟩
    | some _ => simp [hr] at h
  · rintro ⟨hq, hr, rfl⟩
    exact ⟨⟨q, hq⟩, by simp [hr]⟩

private def readTransList (μ : MicroTM) : List (ℕ × ℕ × ℕ × ℕ) :=
  (List.finRange μ.nState).flatMap fun q =>
    match μ.readStk q with
    | none => []
    | some rk =>
      (List.finRange μ.nSym).map fun s =>
        (q.val, rk.val, s.val, (μ.nextStateRead q s).val)

private theorem mem_readTransList_iff (μ : MicroTM) (q rk s q' : ℕ) :
    (q, rk, s, q') ∈ readTransList μ ↔
      ∃ (hq : q < μ.nState) (hrk : rk < μ.nStk) (hs : s < μ.nSym),
        μ.readStk ⟨q, hq⟩ = some ⟨rk, hrk⟩ ∧
        q' = (μ.nextStateRead ⟨q, hq⟩ ⟨s, hs⟩).val := by
  simp only [readTransList, List.mem_flatMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨fq, h⟩
    cases hr : μ.readStk fq with
    | none => simp [hr] at h
    | some frk =>
      rw [hr] at h
      simp only [List.mem_map, List.mem_finRange, true_and, Prod.mk.injEq] at h
      rcases h with ⟨fs, rfl, rfl, rfl, rfl⟩
      exact ⟨fq.isLt, frk.isLt, fs.isLt, hr, rfl⟩
  · rintro ⟨hq, hrk, hs, hr, rfl⟩
    refine ⟨⟨q, hq⟩, ?_⟩
    rw [hr]
    simp only [List.mem_map, List.mem_finRange, true_and, Prod.mk.injEq]
    exact ⟨⟨s, hs⟩, by simp⟩

private def pushZeroList (μ : MicroTM) : List (ℕ × ℕ × ℕ) :=
  (List.finRange μ.nState).filterMap fun q =>
    match μ.stkOp q with
    | some (k, some s) => some (q.val, k.val, s.val)
    | _ => none

private theorem mem_pushZeroList_iff (μ : MicroTM) (q k s : ℕ) :
    (q, k, s) ∈ pushZeroList μ ↔
      ∃ (hq : q < μ.nState) (hk : k < μ.nStk) (hs : s < μ.nSym),
        μ.stkOp ⟨q, hq⟩ = some (⟨k, hk⟩, some ⟨s, hs⟩) := by
  simp only [pushZeroList, List.mem_filterMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨fq, h⟩
    cases ho : μ.stkOp fq with
    | none => simp [ho] at h
    | some op =>
      rcases op with ⟨fk, os⟩
      cases os with
      | none => simp [ho] at h
      | some fs =>
        rw [ho] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl⟩
        exact ⟨fq.isLt, fk.isLt, fs.isLt, ho⟩
  · rintro ⟨hq, hk, hs, ho⟩
    exact ⟨⟨q, hq⟩, by simp [ho]⟩

private def popTopList (μ : MicroTM) : List (ℕ × ℕ) :=
  (List.finRange μ.nState).filterMap fun q =>
    match μ.stkOp q with
    | some (k, none) => some (q.val, k.val)
    | _ => none

private theorem mem_popTopList_iff (μ : MicroTM) (q k : ℕ) :
    (q, k) ∈ popTopList μ ↔
      ∃ (hq : q < μ.nState) (hk : k < μ.nStk),
        μ.stkOp ⟨q, hq⟩ = some (⟨k, hk⟩, none) := by
  simp only [popTopList, List.mem_filterMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨fq, h⟩
    cases ho : μ.stkOp fq with
    | none => simp [ho] at h
    | some op =>
      rcases op with ⟨fk, os⟩
      cases os with
      | some _ => simp [ho] at h
      | none =>
        rw [ho] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        exact ⟨fq.isLt, fk.isLt, ho⟩
  · rintro ⟨hq, hk, ho⟩
    exact ⟨⟨q, hq⟩, by simp [ho]⟩

private def pushShiftList (μ : MicroTM) : List (ℕ × ℕ × ℕ) :=
  (List.finRange μ.nState).flatMap fun q =>
    match μ.stkOp q with
    | some (k, some _) => (List.finRange μ.nSym).map fun s => (q.val, k.val, s.val)
    | _ => []

private theorem mem_pushShiftList_iff (μ : MicroTM) (q k s : ℕ) :
    (q, k, s) ∈ pushShiftList μ ↔
      ∃ (hq : q < μ.nState) (hk : k < μ.nStk) (_ : s < μ.nSym) (s_new : Fin μ.nSym),
        μ.stkOp ⟨q, hq⟩ = some (⟨k, hk⟩, some s_new) := by
  simp only [pushShiftList, List.mem_flatMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨fq, h⟩
    cases ho : μ.stkOp fq with
    | none => simp [ho] at h
    | some op =>
      rcases op with ⟨fk, os⟩
      cases os with
      | none => simp [ho] at h
      | some fs_new =>
        rw [ho] at h
        simp only [List.mem_map, List.mem_finRange, true_and, Prod.mk.injEq] at h
        rcases h with ⟨fs, rfl, rfl, rfl⟩
        exact ⟨fq.isLt, fk.isLt, fs.isLt, fs_new, ho⟩
  · rintro ⟨hq, hk, hs, s_new, ho⟩
    refine ⟨⟨q, hq⟩, ?_⟩
    rw [ho]
    simp only [List.mem_map, List.mem_finRange, true_and, Prod.mk.injEq]
    exact ⟨⟨s, hs⟩, by simp⟩

private def popShiftList (μ : MicroTM) : List (ℕ × ℕ × ℕ) :=
  (List.finRange μ.nState).flatMap fun q =>
    match μ.stkOp q with
    | some (k, none) => (List.finRange μ.nSym).map fun s => (q.val, k.val, s.val)
    | _ => []

private theorem mem_popShiftList_iff (μ : MicroTM) (q k s : ℕ) :
    (q, k, s) ∈ popShiftList μ ↔
      ∃ (hq : q < μ.nState) (hk : k < μ.nStk) (_ : s < μ.nSym),
        μ.stkOp ⟨q, hq⟩ = some (⟨k, hk⟩, none) := by
  simp only [popShiftList, List.mem_flatMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨fq, h⟩
    cases ho : μ.stkOp fq with
    | none => simp [ho] at h
    | some op =>
      rcases op with ⟨fk, os⟩
      cases os with
      | some _ => simp [ho] at h
      | none =>
        rw [ho] at h
        simp only [List.mem_map, List.mem_finRange, true_and, Prod.mk.injEq] at h
        rcases h with ⟨fs, rfl, rfl, rfl⟩
        exact ⟨fq.isLt, fk.isLt, fs.isLt, ho⟩
  · rintro ⟨hq, hk, hs, ho⟩
    refine ⟨⟨q, hq⟩, ?_⟩
    rw [ho]
    simp only [List.mem_map, List.mem_finRange, true_and, Prod.mk.injEq]
    exact ⟨⟨s, hs⟩, by simp⟩

private def noopCellList (μ : MicroTM) : List (ℕ × ℕ × ℕ) :=
  (List.finRange μ.nState).flatMap fun q =>
    (List.finRange μ.nStk).flatMap fun k =>
      if (match μ.stkOp q with | none => true | some (k', _) => decide (k ≠ k')) then
        (List.finRange μ.nSym).map fun s => (q.val, k.val, s.val)
      else []

private theorem mem_noopCellList_iff (μ : MicroTM) (q k s : ℕ) :
    (q, k, s) ∈ noopCellList μ ↔
      ∃ (hq : q < μ.nState) (hk : k < μ.nStk) (_ : s < μ.nSym),
        (μ.stkOp ⟨q, hq⟩ = none ∨
          ∃ k' op, μ.stkOp ⟨q, hq⟩ = some (k', op) ∧ ⟨k, hk⟩ ≠ k') := by
  simp only [noopCellList, List.mem_flatMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨fq, fk, h⟩
    split_ifs at h with hcond
    · simp only [List.mem_map, List.mem_finRange, true_and, Prod.mk.injEq] at h
      rcases h with ⟨fs, rfl, rfl, rfl⟩
      refine ⟨fq.isLt, fk.isLt, fs.isLt, ?_⟩
      cases ho : μ.stkOp fq with
      | none => exact Or.inl rfl
      | some op =>
        rw [ho] at hcond
        simp only [decide_eq_true_eq] at hcond
        exact Or.inr ⟨op.1, op.2, rfl, hcond⟩
    · simp at h
  · rintro ⟨hq, hk, hs, hcond⟩
    refine ⟨⟨q, hq⟩, ⟨k, hk⟩, ?_⟩
    have hc : (match μ.stkOp ⟨q, hq⟩ with | none => true | some (k', _) => decide (⟨k, hk⟩ ≠ k')) = true := by
      rcases hcond with hnone | ⟨k', op, hsome, hne⟩
      · simp [hnone]
      · simp [hsome, hne]
    rw [if_pos hc]
    simp only [List.mem_map, List.mem_finRange, true_and, Prod.mk.injEq]
    exact ⟨⟨s, hs⟩, by simp⟩

/-! ### Explicit Clause Lists per Group -/

section
variable (μ : MicroTM) (W T' : ℕ) (x : List Bool)

private def amoStateClauses :
    List (SATClause (clNumVars μ T' (clStride μ (clHeight x.length W T')))) :=
  let H := clHeight x.length W T'
  (List.range (T' + 1)).flatMap fun t =>
    (stateAmoPairs μ).map fun p =>
      amo3 (stVarFin μ H T' t p.1) (stVarFin μ H T' t p.2)

private def amoCellClauses :
    List (SATClause (clNumVars μ T' (clStride μ (clHeight x.length W T')))) :=
  let H := clHeight x.length W T'
  (List.range (T' + 1)).flatMap fun t =>
    (List.range H).flatMap fun pos =>
      (cellAmoTriples μ).map fun p =>
        amo3 (cellVarFin μ H T' t p.1 pos p.2.1) (cellVarFin μ H T' t p.1 pos p.2.2)

private def initStateClauses :
    List (SATClause (clNumVars μ T' (clStride μ (clHeight x.length W T')))) :=
  let H := clHeight x.length W T'
  [unit3 (stVarFin μ H T' 0 μ.initState.val)]

private def initPrefixClauses :
    List (SATClause (clNumVars μ T' (clStride μ (clHeight x.length W T')))) :=
  let H := clHeight x.length W T'
  let pref := encodePair x []
  (List.range (2 * x.length + 1)).map fun pos =>
    let sym := if (pref[pos]?.getD false) then 2 else 1
    unit3 (cellVarFin μ H T' 0 μ.inIdx.val pos sym)

private def initWitnessClauses :
    List (SATClause (clNumVars μ T' (clStride μ (clHeight x.length W T')))) :=
  let H := clHeight x.length W T'
  (List.range W).map fun i =>
    let pos := 2 * x.length + 1 + i
    tri3
      (cellVarFin μ H T' 0 μ.inIdx.val pos 0)
      (cellVarFin μ H T' 0 μ.inIdx.val pos 1)
      (cellVarFin μ H T' 0 μ.inIdx.val pos 2)

private def initWitnessContigClauses :
    List (SATClause (clNumVars μ T' (clStride μ (clHeight x.length W T')))) :=
  let H := clHeight x.length W T'
  (List.range (W - 1)).map fun i =>
    let pos := 2 * x.length + 1 + i
    imp3
      (cellVarFin μ H T' 0 μ.inIdx.val pos 0)
      (cellVarFin μ H T' 0 μ.inIdx.val (pos + 1) 0)

private def initTailClauses :
    List (SATClause (clNumVars μ T' (clStride μ (clHeight x.length W T')))) :=
  let H := clHeight x.length W T'
  (List.range (T' + 2)).map fun d =>
    let pos := 2 * x.length + 1 + W + d
    unit3 (cellVarFin μ H T' 0 μ.inIdx.val pos 0)

private def initOtherStkClauses :
    List (SATClause (clNumVars μ T' (clStride μ (clHeight x.length W T')))) :=
  let H := clHeight x.length W T'
  (List.range H).flatMap fun pos =>
    (otherStacksList μ).map fun k =>
      unit3 (cellVarFin μ H T' 0 k pos 0)

private def transStateNoReadClauses :
    List (SATClause (clNumVars μ T' (clStride μ (clHeight x.length W T')))) :=
  let H := clHeight x.length W T'
  (List.range T').flatMap fun t =>
    (noReadTransList μ).map fun p =>
      imp3 (stVarFin μ H T' t p.1) (stVarFin μ H T' (t + 1) p.2)

private def transStateReadClauses :
    List (SATClause (clNumVars μ T' (clStride μ (clHeight x.length W T')))) :=
  let H := clHeight x.length W T'
  (List.range T').flatMap fun t =>
    (readTransList μ).map fun p =>
      imp2_3
        (stVarFin μ H T' t p.1)
        (cellVarFin μ H T' t p.2.1 0 p.2.2.1)
        (stVarFin μ H T' (t + 1) p.2.2.2)

private def transPushZeroClauses :
    List (SATClause (clNumVars μ T' (clStride μ (clHeight x.length W T')))) :=
  let H := clHeight x.length W T'
  (List.range T').flatMap fun t =>
    (pushZeroList μ).map fun p =>
      imp3 (stVarFin μ H T' t p.1) (cellVarFin μ H T' (t + 1) p.2.1 0 p.2.2)

private def transPopTopClauses :
    List (SATClause (clNumVars μ T' (clStride μ (clHeight x.length W T')))) :=
  let H := clHeight x.length W T'
  (List.range T').flatMap fun t =>
    (popTopList μ).map fun p =>
      imp3 (stVarFin μ H T' t p.1) (cellVarFin μ H T' (t + 1) p.2 (H - 1) 0)

private def transPushShiftClauses :
    List (SATClause (clNumVars μ T' (clStride μ (clHeight x.length W T')))) :=
  let H := clHeight x.length W T'
  (List.range T').flatMap fun t =>
    (List.range (H - 1)).flatMap fun pos =>
      (pushShiftList μ).map fun p =>
        imp2_3
          (stVarFin μ H T' t p.1)
          (cellVarFin μ H T' t p.2.1 pos p.2.2)
          (cellVarFin μ H T' (t + 1) p.2.1 (pos + 1) p.2.2)

private def transPopShiftClauses :
    List (SATClause (clNumVars μ T' (clStride μ (clHeight x.length W T')))) :=
  let H := clHeight x.length W T'
  (List.range T').flatMap fun t =>
    (List.range (H - 1)).flatMap fun pos =>
      (popShiftList μ).map fun p =>
        imp2_3
          (stVarFin μ H T' t p.1)
          (cellVarFin μ H T' t p.2.1 (pos + 1) p.2.2)
          (cellVarFin μ H T' (t + 1) p.2.1 pos p.2.2)

private def transNoopClauses :
    List (SATClause (clNumVars μ T' (clStride μ (clHeight x.length W T')))) :=
  let H := clHeight x.length W T'
  (List.range T').flatMap fun t =>
    (List.range H).flatMap fun pos =>
      (noopCellList μ).map fun p =>
        imp2_3
          (stVarFin μ H T' t p.1)
          (cellVarFin μ H T' t p.2.1 pos p.2.2)
          (cellVarFin μ H T' (t + 1) p.2.1 pos p.2.2)

private def acceptClauses :
    List (SATClause (clNumVars μ T' (clStride μ (clHeight x.length W T')))) :=
  let H := clHeight x.length W T'
  [ unit3 (stVarFin μ H T' T' μ.haltState.val),
    unit3 (cellVarFin μ H T' T' μ.outIdx.val 0 μ.outTrueSym.val) ]

end

/-- Core Cook–Levin 3-SAT instance for `μ` with witness bound `W`, time bound `T'`, and input `x`. -/
def cookLevinInstCore (μ : MicroTM) (W T' : ℕ) (x : List Bool) : ThreeSATInst where
  numVars := clNumVars μ T' (clStride μ (clHeight x.length W T'))
  clauses :=
    amoStateClauses μ W T' x ++
    amoCellClauses μ W T' x ++
    initStateClauses μ W T' x ++
    initPrefixClauses μ W T' x ++
    initWitnessClauses μ W T' x ++
    initWitnessContigClauses μ W T' x ++
    initTailClauses μ W T' x ++
    initOtherStkClauses μ W T' x ++
    transStateNoReadClauses μ W T' x ++
    transStateReadClauses μ W T' x ++
    transPushZeroClauses μ W T' x ++
    transPopTopClauses μ W T' x ++
    transPushShiftClauses μ W T' x ++
    transPopShiftClauses μ W T' x ++
    transNoopClauses μ W T' x ++
    acceptClauses μ W T' x

private theorem cookLevinInstCore_clauses (μ : MicroTM) (W T' : ℕ) (x : List Bool) :
    (cookLevinInstCore μ W T' x).clauses =
      amoStateClauses μ W T' x ++
      amoCellClauses μ W T' x ++
      initStateClauses μ W T' x ++
      initPrefixClauses μ W T' x ++
      initWitnessClauses μ W T' x ++
      initWitnessContigClauses μ W T' x ++
      initTailClauses μ W T' x ++
      initOtherStkClauses μ W T' x ++
      transStateNoReadClauses μ W T' x ++
      transStateReadClauses μ W T' x ++
      transPushZeroClauses μ W T' x ++
      transPopTopClauses μ W T' x ++
      transPushShiftClauses μ W T' x ++
      transPopShiftClauses μ W T' x ++
      transNoopClauses μ W T' x ++
      acceptClauses μ W T' x := rfl

/-- Polynomial-parameterized Cook–Levin 3-SAT instance for `μ`, `p`, `T'Poly` on `x`. -/
def cookLevinInst (μ : MicroTM) (p T'Poly : Polynomial ℕ) (x : List Bool) : ThreeSATInst :=
  cookLevinInstCore μ (p.eval x.length) (T'Poly.eval x.length) x

end ClauseGroups

/-! ## Section 3: Exact Trace Equivalence (`cookLevinInst_satisfiable_iff`) -/

section TraceEquivalence

private theorem encodePair_eq_prefix_append (x w : List Bool) :
    encodePair x w = encodePair x [] ++ w := by
  simp [encodePair, List.append_assoc]

private def decodeValOfTrace (μ : MicroTM) (W T' : ℕ) (x : List Bool)
    (cfg : ℕ → MicroCfg μ)
    (v : Fin (clNumVars μ T' (clStride μ (clHeight x.length W T')))) : Bool :=
  let H := clHeight x.length W T'
  let stride := clStride μ H
  let t := v.val / stride
  let r := v.val % stride
  if r < μ.nState then
    decide ((cfg t).state.val = r)
  else
    let r' := r - μ.nState
    let kp := r' / μ.nSym
    let s := r' % μ.nSym
    let k := kp / H
    let p := kp % H
    if hk : k < μ.nStk then
      decide ((μ.cellOf (cfg t) ⟨k, hk⟩ p).val = s)
    else
      false

private theorem decodeValOfTrace_stVarFin (μ : MicroTM) (W T' : ℕ) (x : List Bool)
    (cfg : ℕ → MicroCfg μ) (t : ℕ) (ht : t ≤ T') (q : Fin μ.nState) :
    decodeValOfTrace μ W T' x cfg (stVarFin μ (clHeight x.length W T') T' t q.val) =
      decide ((cfg t).state = q) := by
  have hlt : q.val < clStride μ (clHeight x.length W T') := by
    dsimp [clStride]; have := q.isLt; omega
  have hdiv : (t * clStride μ (clHeight x.length W T') + q.val) /
      clStride μ (clHeight x.length W T') = t := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (clStride_pos μ (clHeight x.length W T')),
      Nat.div_eq_of_lt hlt, Nat.zero_add]
  have hmod : (t * clStride μ (clHeight x.length W T') + q.val) %
      clStride μ (clHeight x.length W T') = q.val := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
  simp only [decodeValOfTrace, stVarFin_val μ (clHeight x.length W T') T' t q.val ht q.isLt,
    stVarNat, hdiv, hmod, if_pos q.isLt, Fin.ext_iff]

private theorem decodeValOfTrace_cellVarFin (μ : MicroTM) (W T' : ℕ) (x : List Bool)
    (cfg : ℕ → MicroCfg μ) (t : ℕ) (ht : t ≤ T')
    (k : Fin μ.nStk) (p : ℕ) (hp : p < clHeight x.length W T') (s : Fin μ.nSym) :
    decodeValOfTrace μ W T' x cfg
        (cellVarFin μ (clHeight x.length W T') T' t k.val p s.val) =
      decide (μ.cellOf (cfg t) k p = s) := by
  have hH_pos : 0 < clHeight x.length W T' := by
    have := clHeight_ge_two x.length W T'; omega
  have hs_pos : 0 < μ.nSym := by have := μ.hnSym; omega
  have hkp : k.val * clHeight x.length W T' + p < μ.nStk * clHeight x.length W T' := by
    have h1 : k.val * clHeight x.length W T' + p < (k.val + 1) * clHeight x.length W T' := by
      rw [Nat.add_mul k.val 1 _, Nat.one_mul]; omega
    exact lt_of_lt_of_le h1 (Nat.mul_le_mul_right _ k.isLt)
  have hkps : (k.val * clHeight x.length W T' + p) * μ.nSym + s.val <
      μ.nStk * clHeight x.length W T' * μ.nSym := by
    have h1 : (k.val * clHeight x.length W T' + p) * μ.nSym + s.val <
        (k.val * clHeight x.length W T' + p + 1) * μ.nSym := by
      rw [Nat.add_mul (k.val * clHeight x.length W T' + p) 1 μ.nSym, Nat.one_mul]; omega
    exact lt_of_lt_of_le h1 (Nat.mul_le_mul_right μ.nSym hkp)
  have hr_lt : μ.nState + ((k.val * clHeight x.length W T' + p) * μ.nSym + s.val) <
      clStride μ (clHeight x.length W T') := by
    dsimp [clStride]; omega
  have hsum : cellVarNat μ (clHeight x.length W T') (clStride μ (clHeight x.length W T'))
        t k.val p s.val =
      t * clStride μ (clHeight x.length W T') +
        (μ.nState + ((k.val * clHeight x.length W T' + p) * μ.nSym + s.val)) := by
    dsimp [cellVarNat]; omega
  have hdiv : cellVarNat μ (clHeight x.length W T') (clStride μ (clHeight x.length W T'))
        t k.val p s.val / clStride μ (clHeight x.length W T') = t := by
    rw [hsum, Nat.add_comm, Nat.add_mul_div_right _ _ (clStride_pos μ _),
      Nat.div_eq_of_lt hr_lt, Nat.zero_add]
  have hmod : cellVarNat μ (clHeight x.length W T') (clStride μ (clHeight x.length W T'))
        t k.val p s.val % clStride μ (clHeight x.length W T') =
      μ.nState + ((k.val * clHeight x.length W T' + p) * μ.nSym + s.val) := by
    rw [hsum, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr_lt]
  have hr_ge : ¬ (μ.nState + ((k.val * clHeight x.length W T' + p) * μ.nSym + s.val) <
      μ.nState) := by omega
  have hsub : μ.nState + ((k.val * clHeight x.length W T' + p) * μ.nSym + s.val) - μ.nState =
      (k.val * clHeight x.length W T' + p) * μ.nSym + s.val := by omega
  have hdiv_sym : ((k.val * clHeight x.length W T' + p) * μ.nSym + s.val) / μ.nSym =
      k.val * clHeight x.length W T' + p := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hs_pos, Nat.div_eq_of_lt s.isLt, Nat.zero_add]
  have hmod_sym : ((k.val * clHeight x.length W T' + p) * μ.nSym + s.val) % μ.nSym = s.val := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt s.isLt]
  have hdiv_H : (k.val * clHeight x.length W T' + p) / clHeight x.length W T' = k.val := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hH_pos, Nat.div_eq_of_lt hp, Nat.zero_add]
  have hmod_H : (k.val * clHeight x.length W T' + p) % clHeight x.length W T' = p := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hp]
  simp only [decodeValOfTrace,
    cellVarFin_val μ (clHeight x.length W T') T' t k.val p s.val ht k.isLt hp s.isLt,
    hdiv, hmod, if_neg hr_ge, hsub, hdiv_sym, hmod_sym, hdiv_H, hmod_H, dif_pos k.isLt,
    Fin.ext_iff]

private theorem mem_cookLevinInstCore_clauses (μ : MicroTM) (W T' : ℕ) (x : List Bool)
    {cl : SATClause (clNumVars μ T' (clStride μ (clHeight x.length W T')))}
    (hcl : cl ∈ (cookLevinInstCore μ W T' x).clauses) :
    (cl ∈ amoStateClauses μ W T' x ∨ cl ∈ amoCellClauses μ W T' x) ∨
    (cl ∈ initStateClauses μ W T' x ∨ cl ∈ initPrefixClauses μ W T' x ∨
     cl ∈ initWitnessClauses μ W T' x ∨ cl ∈ initWitnessContigClauses μ W T' x ∨
     cl ∈ initTailClauses μ W T' x ∨ cl ∈ initOtherStkClauses μ W T' x) ∨
    (cl ∈ transStateNoReadClauses μ W T' x ∨ cl ∈ transStateReadClauses μ W T' x ∨
     cl ∈ transPushZeroClauses μ W T' x ∨ cl ∈ transPopTopClauses μ W T' x ∨
     cl ∈ transPushShiftClauses μ W T' x ∨ cl ∈ transPopShiftClauses μ W T' x ∨
     cl ∈ transNoopClauses μ W T' x) ∨
    cl ∈ acceptClauses μ W T' x := by
  rw [cookLevinInstCore_clauses] at hcl
  rcases List.mem_append.mp hcl with hcl | h16
  · rcases List.mem_append.mp hcl with hcl | h15
    · rcases List.mem_append.mp hcl with hcl | h14
      · rcases List.mem_append.mp hcl with hcl | h13
        · rcases List.mem_append.mp hcl with hcl | h12
          · rcases List.mem_append.mp hcl with hcl | h11
            · rcases List.mem_append.mp hcl with hcl | h10
              · rcases List.mem_append.mp hcl with hcl | h9
                · rcases List.mem_append.mp hcl with hcl | h8
                  · rcases List.mem_append.mp hcl with hcl | h7
                    · rcases List.mem_append.mp hcl with hcl | h6
                      · rcases List.mem_append.mp hcl with hcl | h5
                        · rcases List.mem_append.mp hcl with hcl | h4
                          · rcases List.mem_append.mp hcl with hcl | h3
                            · rcases List.mem_append.mp hcl with h1 | h2
                              · exact Or.inl (Or.inl h1)
                              · exact Or.inl (Or.inr h2)
                            · exact Or.inr (Or.inl (Or.inl h3))
                          · exact Or.inr (Or.inl (Or.inr (Or.inl h4)))
                        · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inl h5))))
                      · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl h6)))))
                    · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h7))))))
                  · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h8))))))
                · exact Or.inr (Or.inr (Or.inl (Or.inl h9)))
              · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inl h10))))
            · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl h11)))))
          · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl h12))))))
        · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h13)))))))
      · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h14))))))))
    · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h15))))))))
  · exact Or.inr (Or.inr (Or.inr h16))

private theorem forward_amo (μ : MicroTM) (W T' : ℕ) (x : List Bool)
    (cfg : ℕ → MicroCfg μ)
    {cl : SATClause (clNumVars μ T' (clStride μ (clHeight x.length W T')))}
    (hcl : cl ∈ amoStateClauses μ W T' x ∨ cl ∈ amoCellClauses μ W T' x) :
    satClauseHolds (decodeValOfTrace μ W T' x cfg) cl := by
  let H := clHeight x.length W T'
  have hst : ∀ {t : ℕ} (ht : t ≤ T') (q : Fin μ.nState),
      decodeValOfTrace μ W T' x cfg (stVarFin μ H T' t q.val) = decide ((cfg t).state = q) :=
    fun ht q => decodeValOfTrace_stVarFin μ W T' x cfg _ ht q
  have hcell : ∀ {t : ℕ} (ht : t ≤ T') (k : Fin μ.nStk) (p : ℕ) (hp : p < H) (s : Fin μ.nSym),
      decodeValOfTrace μ W T' x cfg (cellVarFin μ H T' t k.val p s.val) = decide (μ.cellOf (cfg t) k p = s) :=
    fun ht k p hp s => decodeValOfTrace_cellVarFin μ W T' x cfg _ ht k p hp s
  rcases hcl with hcl | hcl
  · simp only [amoStateClauses, List.mem_flatMap, List.mem_range, List.mem_map] at hcl
    rcases hcl with ⟨t, ht, ⟨a, b⟩, hab, rfl⟩
    rw [mem_stateAmoPairs_iff] at hab
    rcases hab with ⟨ha, hb, hlt⟩
    rw [satClauseHolds_amo3, hst (by omega) ⟨a, ha⟩, hst (by omega) ⟨b, hb⟩]
    simp only [decide_eq_true_eq, not_and]
    intro h1 h2
    have h4 : a = b := congrArg Fin.val (h1.symm.trans h2)
    omega
  · simp only [amoCellClauses, List.mem_flatMap, List.mem_range, List.mem_map] at hcl
    rcases hcl with ⟨t, ht, pos, hpos, ⟨k, a, b⟩, hkab, rfl⟩
    rw [mem_cellAmoTriples_iff] at hkab
    rcases hkab with ⟨hk, ha, hb, hlt⟩
    rw [satClauseHolds_amo3, hcell (by omega) ⟨k, hk⟩ pos hpos ⟨a, ha⟩,
      hcell (by omega) ⟨k, hk⟩ pos hpos ⟨b, hb⟩]
    simp only [decide_eq_true_eq, not_and]
    intro h1 h2
    have h4 : a = b := congrArg Fin.val (h1.symm.trans h2)
    omega

private theorem forward_init (μ : MicroTM) (W T' : ℕ) (x w : List Bool) (hw : w.length ≤ W)
    (cfg : ℕ → MicroCfg μ) (hcfg0 : cfg 0 = μ.init (encodePair x w))
    {cl : SATClause (clNumVars μ T' (clStride μ (clHeight x.length W T')))}
    (hcl : cl ∈ initStateClauses μ W T' x ∨ cl ∈ initPrefixClauses μ W T' x ∨
     cl ∈ initWitnessClauses μ W T' x ∨ cl ∈ initWitnessContigClauses μ W T' x ∨
     cl ∈ initTailClauses μ W T' x ∨ cl ∈ initOtherStkClauses μ W T' x) :
    satClauseHolds (decodeValOfTrace μ W T' x cfg) cl := by
  let H := clHeight x.length W T'
  have hst : ∀ {t : ℕ} (ht : t ≤ T') (q : Fin μ.nState),
      decodeValOfTrace μ W T' x cfg (stVarFin μ H T' t q.val) = decide ((cfg t).state = q) :=
    fun ht q => decodeValOfTrace_stVarFin μ W T' x cfg _ ht q
  have hcell : ∀ {t : ℕ} (ht : t ≤ T') (k : Fin μ.nStk) (p : ℕ) (hp : p < H) (s : Fin μ.nSym),
      decodeValOfTrace μ W T' x cfg (cellVarFin μ H T' t k.val p s.val) = decide (μ.cellOf (cfg t) k p = s) :=
    fun ht k p hp s => decodeValOfTrace_cellVarFin μ W T' x cfg _ ht k p hp s
  rcases hcl with hcl | hcl | hcl | hcl | hcl | hcl
  · simp only [initStateClauses, List.mem_singleton] at hcl
    subst hcl
    rw [satClauseHolds_unit3, hst (Nat.zero_le T') μ.initState]
    simp [hcfg0, MicroTM.init]
  · simp only [initPrefixClauses, List.mem_map, List.mem_range] at hcl
    rcases hcl with ⟨pos, hpos, rfl⟩
    have hposH : pos < H := by dsimp [H, clHeight]; omega
    have hsym_lt : (if (encodePair x [])[pos]?.getD false then 2 else 1) < μ.nSym := by
      have := μ.hnSym; split_ifs <;> omega
    rw [satClauseHolds_unit3, hcell (Nat.zero_le T') μ.inIdx pos hposH ⟨_, hsym_lt⟩]
    simp only [decide_eq_true_eq]
    have hget : (encodePair x w)[pos]? = (encodePair x [])[pos]? := by
      rw [encodePair_eq_prefix_append]
      exact List.getElem?_append_left (by simpa using hpos)
    have hlen : pos < (encodePair x []).length := by
      simp only [encodePair_length]
      exact hpos
    rw [hcfg0, μ.cellOf_init_inIdx, hget, Fin.ext_iff]
    dsimp only
    rw [List.getElem?_eq_getElem hlen]
    cases (encodePair x [])[pos] <;> simp
  · simp only [initWitnessClauses, List.mem_map, List.mem_range] at hcl
    rcases hcl with ⟨i, hi, rfl⟩
    have hposH : 2 * x.length + 1 + i < H := by dsimp [H, clHeight]; omega
    have hnSym := μ.hnSym
    rw [satClauseHolds_tri3,
      hcell (Nat.zero_le T') μ.inIdx (2 * x.length + 1 + i) hposH ⟨0, by omega⟩,
      hcell (Nat.zero_le T') μ.inIdx (2 * x.length + 1 + i) hposH ⟨1, by omega⟩,
      hcell (Nat.zero_le T') μ.inIdx (2 * x.length + 1 + i) hposH ⟨2, by omega⟩]
    simp only [decide_eq_true_eq]
    rw [hcfg0, μ.cellOf_init_inIdx]
    cases (encodePair x w)[2 * x.length + 1 + i]? with
    | none => left; rfl
    | some b => cases b <;> simp
  · simp only [initWitnessContigClauses, List.mem_map, List.mem_range] at hcl
    rcases hcl with ⟨i, hi, rfl⟩
    have hposH : 2 * x.length + 1 + i < H := by dsimp [H, clHeight]; omega
    have hpos1H : 2 * x.length + 1 + i + 1 < H := by dsimp [H, clHeight]; omega
    have hnSym := μ.hnSym
    rw [satClauseHolds_imp3,
      hcell (Nat.zero_le T') μ.inIdx (2 * x.length + 1 + i) hposH ⟨0, by omega⟩,
      hcell (Nat.zero_le T') μ.inIdx (2 * x.length + 1 + i + 1) hpos1H ⟨0, by omega⟩]
    simp only [decide_eq_true_eq]
    intro h0
    rw [hcfg0] at h0 ⊢
    have hle : ((μ.init (encodePair x w)).stk μ.inIdx).length ≤ 2 * x.length + 1 + i :=
      (μ.cellOf_eq_zero_iff _ _ _ (fun s hs => μ.init_nonzero _ _ s hs)).mp h0
    have hle1 : ((μ.init (encodePair x w)).stk μ.inIdx).length ≤ 2 * x.length + 1 + i + 1 := by omega
    exact (μ.cellOf_eq_zero_iff _ _ _ (fun s hs => μ.init_nonzero _ _ s hs)).mpr hle1
  · simp only [initTailClauses, List.mem_map, List.mem_range] at hcl
    rcases hcl with ⟨d, hd, rfl⟩
    have hposH : 2 * x.length + 1 + W + d < H := by dsimp [H, clHeight]; omega
    have hnSym := μ.hnSym
    rw [satClauseHolds_unit3, hcell (Nat.zero_le T') μ.inIdx (2 * x.length + 1 + W + d) hposH ⟨0, by omega⟩]
    simp only [decide_eq_true_eq]
    rw [hcfg0]
    have hle : ((μ.init (encodePair x w)).stk μ.inIdx).length ≤ 2 * x.length + 1 + W + d := by
      dsimp [MicroTM.init]; simp only [↓reduceIte, List.length_map, encodePair_length]; omega
    exact (μ.cellOf_eq_zero_iff _ _ _ (fun s hs => μ.init_nonzero _ _ s hs)).mpr hle
  · simp only [initOtherStkClauses, List.mem_flatMap, List.mem_range, List.mem_map] at hcl
    rcases hcl with ⟨pos, hpos, k, hk, rfl⟩
    rw [mem_otherStacksList_iff] at hk
    rcases hk with ⟨hk_lt, hkne⟩
    have hnSym := μ.hnSym
    rw [satClauseHolds_unit3, hcell (Nat.zero_le T') ⟨k, hk_lt⟩ pos hpos ⟨0, by omega⟩]
    simp only [decide_eq_true_eq]
    rw [hcfg0, μ.cellOf_init_of_ne (encodePair x w) hkne pos]

private theorem forward_trans (μ : MicroTM) (W T' : ℕ) (x : List Bool)
    (cfg : ℕ → MicroCfg μ)
    (hcfg_succ : ∀ t, cfg (t + 1) = μ.step (cfg t))
    (hlen_bound : ∀ {t : ℕ}, t ≤ T' → ∀ k : Fin μ.nStk,
      ((cfg t).stk k).length ≤ clHeight x.length W T' - 2)
    (hnz : ∀ t (k : Fin μ.nStk) s, s ∈ (cfg t).stk k → s.val ≠ 0)
    {cl : SATClause (clNumVars μ T' (clStride μ (clHeight x.length W T')))}
    (hcl : cl ∈ transStateNoReadClauses μ W T' x ∨ cl ∈ transStateReadClauses μ W T' x ∨
     cl ∈ transPushZeroClauses μ W T' x ∨ cl ∈ transPopTopClauses μ W T' x ∨
     cl ∈ transPushShiftClauses μ W T' x ∨ cl ∈ transPopShiftClauses μ W T' x ∨
     cl ∈ transNoopClauses μ W T' x) :
    satClauseHolds (decodeValOfTrace μ W T' x cfg) cl := by
  let H := clHeight x.length W T'
  have hst : ∀ {t : ℕ} (ht : t ≤ T') (q : Fin μ.nState),
      decodeValOfTrace μ W T' x cfg (stVarFin μ H T' t q.val) = decide ((cfg t).state = q) :=
    fun ht q => decodeValOfTrace_stVarFin μ W T' x cfg _ ht q
  have hcell : ∀ {t : ℕ} (ht : t ≤ T') (k : Fin μ.nStk) (p : ℕ) (hp : p < H) (s : Fin μ.nSym),
      decodeValOfTrace μ W T' x cfg (cellVarFin μ H T' t k.val p s.val) = decide (μ.cellOf (cfg t) k p = s) :=
    fun ht k p hp s => decodeValOfTrace_cellVarFin μ W T' x cfg _ ht k p hp s
  rcases hcl with hcl | hcl | hcl | hcl | hcl | hcl | hcl
  · simp only [transStateNoReadClauses, List.mem_flatMap, List.mem_range, List.mem_map] at hcl
    rcases hcl with ⟨t, ht, ⟨q, q'⟩, hqq', rfl⟩
    rw [mem_noReadTransList_iff] at hqq'
    rcases hqq' with ⟨hq, hread, rfl⟩
    rw [satClauseHolds_imp3, hst (by omega) ⟨q, hq⟩, hst (by omega) (μ.nextStateNoRead ⟨q, hq⟩)]
    simp only [decide_eq_true_eq]
    intro hst_t
    rw [hcfg_succ]
    dsimp [MicroTM.step]
    rw [hst_t, hread]
  · simp only [transStateReadClauses, List.mem_flatMap, List.mem_range, List.mem_map] at hcl
    rcases hcl with ⟨t, ht, ⟨q, rk, s, q'⟩, hmem, rfl⟩
    rw [mem_readTransList_iff] at hmem
    rcases hmem with ⟨hq, hrk, hs, hread, rfl⟩
    have h0H : 0 < H := by dsimp [H, clHeight]; omega
    rw [satClauseHolds_imp2_3, hst (by omega) ⟨q, hq⟩,
      hcell (by omega) ⟨rk, hrk⟩ 0 h0H ⟨s, hs⟩,
      hst (by omega) (μ.nextStateRead ⟨q, hq⟩ ⟨s, hs⟩)]
    simp only [decide_eq_true_eq]
    intro hst_t hcell_t
    rw [hcfg_succ]
    dsimp [MicroTM.step]
    rw [hst_t, hread]
    dsimp only
    rw [hcell_t]
  · simp only [transPushZeroClauses, List.mem_flatMap, List.mem_range, List.mem_map] at hcl
    rcases hcl with ⟨t, ht, ⟨q, k, s⟩, hmem, rfl⟩
    rw [mem_pushZeroList_iff] at hmem
    rcases hmem with ⟨hq, hk, hs, hop⟩
    have h0H : 0 < H := by dsimp [H, clHeight]; omega
    rw [satClauseHolds_imp3, hst (by omega) ⟨q, hq⟩,
      hcell (by omega) ⟨k, hk⟩ 0 h0H ⟨s, hs⟩]
    simp only [decide_eq_true_eq]
    intro hst_t
    rw [hcfg_succ]
    exact μ.cellOf_step_push_zero (cfg t) ⟨k, hk⟩ ⟨s, hs⟩ (by rw [hst_t]; exact hop)
  · simp only [transPopTopClauses, List.mem_flatMap, List.mem_range, List.mem_map] at hcl
    rcases hcl with ⟨t, ht, ⟨q, k⟩, hmem, rfl⟩
    rw [mem_popTopList_iff] at hmem
    rcases hmem with ⟨hq, hk, hop⟩
    have htopH : H - 1 < H := by dsimp [H, clHeight]; omega
    have hnSym := μ.hnSym
    rw [satClauseHolds_imp3, hst (by omega) ⟨q, hq⟩,
      hcell (by omega) ⟨k, hk⟩ (H - 1) htopH ⟨0, by omega⟩]
    simp only [decide_eq_true_eq]
    intro _
    have hlen := hlen_bound (by omega : t + 1 ≤ T') ⟨k, hk⟩
    exact (μ.cellOf_eq_zero_iff (cfg (t + 1)) ⟨k, hk⟩ (H - 1) (hnz (t + 1) ⟨k, hk⟩)).mpr (by omega)
  · simp only [transPushShiftClauses, List.mem_flatMap, List.mem_range, List.mem_map] at hcl
    rcases hcl with ⟨t, ht, pos, hpos, ⟨q, k, s⟩, hmem, rfl⟩
    rw [mem_pushShiftList_iff] at hmem
    rcases hmem with ⟨hq, hk, hs, s_new, hop⟩
    have hposH : pos < H := by omega
    have hpos1H : pos + 1 < H := by omega
    rw [satClauseHolds_imp2_3, hst (by omega) ⟨q, hq⟩,
      hcell (by omega) ⟨k, hk⟩ pos hposH ⟨s, hs⟩,
      hcell (by omega) ⟨k, hk⟩ (pos + 1) hpos1H ⟨s, hs⟩]
    simp only [decide_eq_true_eq]
    intro hst_t hcell_t
    rw [hcfg_succ,
      μ.cellOf_step_push_succ (cfg t) ⟨k, hk⟩ s_new pos (by rw [hst_t]; exact hop)]
    exact hcell_t
  · simp only [transPopShiftClauses, List.mem_flatMap, List.mem_range, List.mem_map] at hcl
    rcases hcl with ⟨t, ht, pos, hpos, ⟨q, k, s⟩, hmem, rfl⟩
    rw [mem_popShiftList_iff] at hmem
    rcases hmem with ⟨hq, hk, hs, hop⟩
    have hposH : pos < H := by omega
    have hpos1H : pos + 1 < H := by omega
    rw [satClauseHolds_imp2_3, hst (by omega) ⟨q, hq⟩,
      hcell (by omega) ⟨k, hk⟩ (pos + 1) hpos1H ⟨s, hs⟩,
      hcell (by omega) ⟨k, hk⟩ pos hposH ⟨s, hs⟩]
    simp only [decide_eq_true_eq]
    intro hst_t hcell_t
    rw [hcfg_succ, μ.cellOf_step_pop (cfg t) ⟨k, hk⟩ pos (by rw [hst_t]; exact hop)]
    exact hcell_t
  · simp only [transNoopClauses, List.mem_flatMap, List.mem_range, List.mem_map] at hcl
    rcases hcl with ⟨t, ht, pos, hpos, ⟨q, k, s⟩, hmem, rfl⟩
    rw [mem_noopCellList_iff] at hmem
    rcases hmem with ⟨hq, hk, hs, hcond⟩
    rw [satClauseHolds_imp2_3, hst (by omega) ⟨q, hq⟩,
      hcell (by omega) ⟨k, hk⟩ pos hpos ⟨s, hs⟩,
      hcell (by omega) ⟨k, hk⟩ pos hpos ⟨s, hs⟩]
    simp only [decide_eq_true_eq]
    intro hst_t hcell_t
    rw [hcfg_succ]
    rcases hcond with hnone | ⟨k', op, hsome, hne⟩
    · rw [μ.cellOf_step_noop (cfg t) ⟨k, hk⟩ pos (by rw [hst_t]; exact hnone)]
      exact hcell_t
    · rw [μ.cellOf_step_of_ne (cfg t) pos op (by rw [hst_t]; exact hsome) hne]
      exact hcell_t

private theorem forward_accept (μ : MicroTM) (W T' : ℕ) (x : List Bool)
    (cfg : ℕ → MicroCfg μ)
    (hhalt : (cfg T').state = μ.haltState)
    (hout : μ.cellOf (cfg T') μ.outIdx 0 = μ.outTrueSym)
    {cl : SATClause (clNumVars μ T' (clStride μ (clHeight x.length W T')))}
    (hcl : cl ∈ acceptClauses μ W T' x) :
    satClauseHolds (decodeValOfTrace μ W T' x cfg) cl := by
  let H := clHeight x.length W T'
  have hst : ∀ {t : ℕ} (ht : t ≤ T') (q : Fin μ.nState),
      decodeValOfTrace μ W T' x cfg (stVarFin μ H T' t q.val) = decide ((cfg t).state = q) :=
    fun ht q => decodeValOfTrace_stVarFin μ W T' x cfg _ ht q
  have hcell : ∀ {t : ℕ} (ht : t ≤ T') (k : Fin μ.nStk) (p : ℕ) (hp : p < H) (s : Fin μ.nSym),
      decodeValOfTrace μ W T' x cfg (cellVarFin μ H T' t k.val p s.val) = decide (μ.cellOf (cfg t) k p = s) :=
    fun ht k p hp s => decodeValOfTrace_cellVarFin μ W T' x cfg _ ht k p hp s
  simp only [acceptClauses, List.mem_cons, List.not_mem_nil, or_false] at hcl
  rcases hcl with rfl | rfl
  · rw [satClauseHolds_unit3, hst le_rfl μ.haltState]
    simp [hhalt]
  · have h0H : 0 < H := by dsimp [H, clHeight]; omega
    rw [satClauseHolds_unit3, hcell le_rfl μ.outIdx 0 h0H μ.outTrueSym]
    simp [hout]

private theorem cookLevinInstCore_forward (μ : MicroTM) (W T' : ℕ) (x : List Bool)
    (w : List Bool) (hw : w.length ≤ W)
    (hhalt : (μ.step^[T'] (μ.init (encodePair x w))).state = μ.haltState)
    (hout : μ.cellOf (μ.step^[T'] (μ.init (encodePair x w))) μ.outIdx 0 = μ.outTrueSym) :
    (cookLevinInstCore μ W T' x).Satisfiable := by
  let cfg : ℕ → MicroCfg μ := fun t => μ.step^[t] (μ.init (encodePair x w))
  have hcfg_succ : ∀ t, cfg (t + 1) = μ.step (cfg t) := fun t =>
    Function.iterate_succ_apply' _ _ _
  have hlen_bound : ∀ {t : ℕ}, t ≤ T' → ∀ k : Fin μ.nStk,
      ((cfg t).stk k).length ≤ clHeight x.length W T' - 2 := by
    intro t ht k
    have h1 : ((cfg t).stk k).length ≤ ((μ.init (encodePair x w)).stk k).length + t :=
      μ.iterate_step_stk_length_le (μ.init (encodePair x w)) k t
    have h0 : ((μ.init (encodePair x w)).stk k).length ≤ 2 * x.length + 1 + W := by
      dsimp [MicroTM.init]
      split_ifs
      · simp only [List.length_map, encodePair_length]; omega
      · simp
    have hH : clHeight x.length W T' = 2 * x.length + 1 + W + T' + 2 := rfl
    omega
  have hnz : ∀ t (k : Fin μ.nStk) s, s ∈ (cfg t).stk k → s.val ≠ 0 :=
    fun t k s hs => μ.iterate_step_nonzero (encodePair x w) t k s hs
  have hmain : ∀ cl : SATClause (clNumVars μ T' (clStride μ (clHeight x.length W T'))),
      cl ∈ (cookLevinInstCore μ W T' x).clauses →
        satClauseHolds (decodeValOfTrace μ W T' x cfg) cl := by
    intro cl hcl
    rcases mem_cookLevinInstCore_clauses μ W T' x hcl with h | h | h | h
    · exact forward_amo μ W T' x cfg h
    · exact forward_init μ W T' x w hw cfg rfl h
    · exact forward_trans μ W T' x cfg hcfg_succ hlen_bound hnz h
    · exact forward_accept μ W T' x cfg hhalt hout h
  exact ⟨decodeValOfTrace μ W T' x cfg, fun cl hcl => hmain cl hcl⟩

private def extractWitness (μ : MicroTM) (W T' : ℕ) (x : List Bool)
    (val : Fin (clNumVars μ T' (clStride μ (clHeight x.length W T'))) → Bool) :
    ℕ → List Bool
  | i =>
    if _ : i < W then
      let H := clHeight x.length W T'
      let pos := 2 * x.length + 1 + i
      if val (cellVarFin μ H T' 0 μ.inIdx.val pos 1) then
        false :: extractWitness μ W T' x val (i + 1)
      else if val (cellVarFin μ H T' 0 μ.inIdx.val pos 2) then
        true :: extractWitness μ W T' x val (i + 1)
      else
        []
    else
      []
termination_by i => W - i

private theorem extractWitness_length_le (μ : MicroTM) (W T' : ℕ) (x : List Bool)
    (val : Fin (clNumVars μ T' (clStride μ (clHeight x.length W T'))) → Bool) (i : ℕ) :
    (extractWitness μ W T' x val i).length ≤ W - i := by
  rw [extractWitness]
  by_cases hi : i < W
  · rw [dif_pos hi]
    have ih := extractWitness_length_le μ W T' x val (i + 1)
    by_cases h1 : val (cellVarFin μ (clHeight x.length W T') T' 0 μ.inIdx.val (2 * x.length + 1 + i) 1) = true
    · rw [if_pos h1]; simp only [List.length_cons]; omega
    · rw [if_neg h1]
      by_cases h2 : val (cellVarFin μ (clHeight x.length W T') T' 0 μ.inIdx.val (2 * x.length + 1 + i) 2) = true
      · rw [if_pos h2]; simp only [List.length_cons]; omega
      · rw [if_neg h2]; simp
  · rw [dif_neg hi]; simp
termination_by W - i

private theorem extractWitness_getElem? (μ : MicroTM) (W T' : ℕ) (x : List Bool)
    (val : Fin (clNumVars μ T' (clStride μ (clHeight x.length W T'))) → Bool)
    (hw_tri : ∀ i < W,
      val (cellVarFin μ (clHeight x.length W T') T' 0 μ.inIdx.val (2 * x.length + 1 + i) 0) = true ∨
      val (cellVarFin μ (clHeight x.length W T') T' 0 μ.inIdx.val (2 * x.length + 1 + i) 1) = true ∨
      val (cellVarFin μ (clHeight x.length W T') T' 0 μ.inIdx.val (2 * x.length + 1 + i) 2) = true)
    (hw_amo : ∀ i < W, ∀ a b : Fin μ.nSym, a ≠ b →
      ¬(val (cellVarFin μ (clHeight x.length W T') T' 0 μ.inIdx.val (2 * x.length + 1 + i) a.val) = true ∧
        val (cellVarFin μ (clHeight x.length W T') T' 0 μ.inIdx.val (2 * x.length + 1 + i) b.val) = true))
    (hw_contig : ∀ i, i + 1 < W →
      val (cellVarFin μ (clHeight x.length W T') T' 0 μ.inIdx.val (2 * x.length + 1 + i) 0) = true →
      val (cellVarFin μ (clHeight x.length W T') T' 0 μ.inIdx.val (2 * x.length + 1 + i + 1) 0) = true) :
    ∀ (i j : ℕ), i + j < W →
      (extractWitness μ W T' x val i)[j]? =
        if val (cellVarFin μ (clHeight x.length W T') T' 0 μ.inIdx.val (2 * x.length + 1 + (i + j)) 1) then
          some false
        else if val (cellVarFin μ (clHeight x.length W T') T' 0 μ.inIdx.val (2 * x.length + 1 + (i + j)) 2) then
          some true
        else
          none := by
  intro i j
  induction j generalizing i with
  | zero =>
    intro hij
    rw [extractWitness, dif_pos (by omega)]
    simp only [Nat.add_zero]
    by_cases h1 : val (cellVarFin μ (clHeight x.length W T') T' 0 μ.inIdx.val (2 * x.length + 1 + i) 1) = true
    · simp [h1]
    · by_cases h2 : val (cellVarFin μ (clHeight x.length W T') T' 0 μ.inIdx.val (2 * x.length + 1 + i) 2) = true
      · simp [h1, h2]
      · simp [h1, h2]
  | succ j ih =>
    intro hij
    have hi : i < W := by omega
    rw [extractWitness, dif_pos hi]
    by_cases h1 : val (cellVarFin μ (clHeight x.length W T') T' 0 μ.inIdx.val (2 * x.length + 1 + i) 1) = true
    · rw [if_pos h1, List.getElem?_cons_succ, ih (i + 1) (by omega)]
      simp only [Nat.add_assoc, Nat.add_comm 1 j]
    · rw [if_neg h1]
      by_cases h2 : val (cellVarFin μ (clHeight x.length W T') T' 0 μ.inIdx.val (2 * x.length + 1 + i) 2) = true
      · rw [if_pos h2, List.getElem?_cons_succ, ih (i + 1) (by omega)]
        simp only [Nat.add_assoc, Nat.add_comm 1 j]
      · rw [if_neg h2, List.getElem?_nil]
        have h0_i : val (cellVarFin μ (clHeight x.length W T') T' 0 μ.inIdx.val (2 * x.length + 1 + i) 0) = true := by
          rcases hw_tri i hi with h0 | h1' | h2'
          · exact h0
          · exact False.elim (h1 h1')
          · exact False.elim (h2 h2')
        have h0_all : ∀ d, i + d < W →
            val (cellVarFin μ (clHeight x.length W T') T' 0 μ.inIdx.val (2 * x.length + 1 + (i + d)) 0) = true := by
          intro d hd
          induction d with
          | zero => simpa using h0_i
          | succ d' ihd =>
            have hprev := ihd (by omega)
            have hstep := hw_contig (i + d') (by omega) hprev
            simpa [Nat.add_assoc] using hstep
        have h0_ij := h0_all (j + 1) hij
        have hnSym := μ.hnSym
        have h1_false : val (cellVarFin μ (clHeight x.length W T') T' 0 μ.inIdx.val (2 * x.length + 1 + (i + (j + 1))) 1) = false := by
          by_contra hc
          exact hw_amo (i + (j + 1)) hij ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp)
            ⟨h0_ij, Bool.eq_true_of_not_eq_false hc⟩
        have h2_false : val (cellVarFin μ (clHeight x.length W T') T' 0 μ.inIdx.val (2 * x.length + 1 + (i + (j + 1))) 2) = false := by
          by_contra hc
          exact hw_amo (i + (j + 1)) hij ⟨0, by omega⟩ ⟨2, by omega⟩ (by simp)
            ⟨h0_ij, Bool.eq_true_of_not_eq_false hc⟩
        simp [h1_false, h2_false]

private theorem cookLevinInstCore_backward (μ : MicroTM) (W T' : ℕ) (x : List Bool)
    (hsat : (cookLevinInstCore μ W T' x).Satisfiable) :
    ∃ w : List Bool, w.length ≤ W ∧
      (μ.step^[T'] (μ.init (encodePair x w))).state = μ.haltState ∧
      μ.cellOf (μ.step^[T'] (μ.init (encodePair x w))) μ.outIdx 0 = μ.outTrueSym := by
  rcases hsat with ⟨val, hsat_val⟩
  let H := clHeight x.length W T'
  have hmem_clause : ∀ {cl}, cl ∈ (cookLevinInstCore μ W T' x).clauses → satClauseHolds val cl :=
    fun h => hsat_val _ h
  -- State at-most-one
  have hamo_st : ∀ t ≤ T', ∀ a b : Fin μ.nState, a ≠ b →
      ¬(val (stVarFin μ H T' t a.val) = true ∧ val (stVarFin μ H T' t b.val) = true) := by
    intro t ht a b hab ⟨ha, hb⟩
    have hlt_or : a.val < b.val ∨ b.val < a.val := by
      rcases Nat.lt_trichotomy a.val b.val with h | h | h
      · exact Or.inl h
      · exact False.elim (hab (Fin.ext h))
      · exact Or.inr h
    rcases hlt_or with hlt | hlt
    · have hmem : amo3 (stVarFin μ H T' t a.val) (stVarFin μ H T' t b.val) ∈
          (cookLevinInstCore μ W T' x).clauses := by
        unfold cookLevinInstCore
        iterate 15 apply List.mem_append_left
        simp only [amoStateClauses, List.mem_flatMap, List.mem_range, List.mem_map]
        exact ⟨t, by omega, (a.val, b.val), (mem_stateAmoPairs_iff μ a.val b.val).mpr ⟨a.isLt, b.isLt, hlt⟩, rfl⟩
      exact (satClauseHolds_amo3 val _ _).mp (hmem_clause hmem) ⟨ha, hb⟩
    · have hmem : amo3 (stVarFin μ H T' t b.val) (stVarFin μ H T' t a.val) ∈
          (cookLevinInstCore μ W T' x).clauses := by
        unfold cookLevinInstCore
        iterate 15 apply List.mem_append_left
        simp only [amoStateClauses, List.mem_flatMap, List.mem_range, List.mem_map]
        exact ⟨t, by omega, (b.val, a.val), (mem_stateAmoPairs_iff μ b.val a.val).mpr ⟨b.isLt, a.isLt, hlt⟩, rfl⟩
      exact (satClauseHolds_amo3 val _ _).mp (hmem_clause hmem) ⟨hb, ha⟩
  -- Cell at-most-one
  have hamo_cell : ∀ t ≤ T', ∀ k : Fin μ.nStk, ∀ pos < H, ∀ a b : Fin μ.nSym, a ≠ b →
      ¬(val (cellVarFin μ H T' t k.val pos a.val) = true ∧
        val (cellVarFin μ H T' t k.val pos b.val) = true) := by
    intro t ht k pos hpos a b hab ⟨ha, hb⟩
    have hlt_or : a.val < b.val ∨ b.val < a.val := by
      rcases Nat.lt_trichotomy a.val b.val with h | h | h
      · exact Or.inl h
      · exact False.elim (hab (Fin.ext h))
      · exact Or.inr h
    rcases hlt_or with hlt | hlt
    · have hmem : amo3 (cellVarFin μ H T' t k.val pos a.val)
          (cellVarFin μ H T' t k.val pos b.val) ∈ (cookLevinInstCore μ W T' x).clauses := by
        unfold cookLevinInstCore
        iterate 14 apply List.mem_append_left
        apply List.mem_append_right
        simp only [amoCellClauses, List.mem_flatMap, List.mem_range, List.mem_map]
        exact ⟨t, by omega, pos, hpos, (k.val, a.val, b.val),
          (mem_cellAmoTriples_iff μ k.val a.val b.val).mpr ⟨k.isLt, a.isLt, b.isLt, hlt⟩, rfl⟩
      exact (satClauseHolds_amo3 val _ _).mp (hmem_clause hmem) ⟨ha, hb⟩
    · have hmem : amo3 (cellVarFin μ H T' t k.val pos b.val)
          (cellVarFin μ H T' t k.val pos a.val) ∈ (cookLevinInstCore μ W T' x).clauses := by
        unfold cookLevinInstCore
        iterate 14 apply List.mem_append_left
        apply List.mem_append_right
        simp only [amoCellClauses, List.mem_flatMap, List.mem_range, List.mem_map]
        exact ⟨t, by omega, pos, hpos, (k.val, b.val, a.val),
          (mem_cellAmoTriples_iff μ k.val b.val a.val).mpr ⟨k.isLt, b.isLt, a.isLt, hlt⟩, rfl⟩
      exact (satClauseHolds_amo3 val _ _).mp (hmem_clause hmem) ⟨hb, ha⟩
  -- Witness clauses at t = 0
  have hw_tri : ∀ i < W,
      val (cellVarFin μ H T' 0 μ.inIdx.val (2 * x.length + 1 + i) 0) = true ∨
      val (cellVarFin μ H T' 0 μ.inIdx.val (2 * x.length + 1 + i) 1) = true ∨
      val (cellVarFin μ H T' 0 μ.inIdx.val (2 * x.length + 1 + i) 2) = true := by
    intro i hi
    have hmem : tri3
        (cellVarFin μ H T' 0 μ.inIdx.val (2 * x.length + 1 + i) 0)
        (cellVarFin μ H T' 0 μ.inIdx.val (2 * x.length + 1 + i) 1)
        (cellVarFin μ H T' 0 μ.inIdx.val (2 * x.length + 1 + i) 2) ∈
        (cookLevinInstCore μ W T' x).clauses := by
      unfold cookLevinInstCore
      iterate 11 apply List.mem_append_left
      apply List.mem_append_right
      simp only [initWitnessClauses, List.mem_map, List.mem_range]
      exact ⟨i, hi, rfl⟩
    exact (satClauseHolds_tri3 val _ _ _).mp (hmem_clause hmem)
  have hw_contig : ∀ i, i + 1 < W →
      val (cellVarFin μ H T' 0 μ.inIdx.val (2 * x.length + 1 + i) 0) = true →
      val (cellVarFin μ H T' 0 μ.inIdx.val (2 * x.length + 1 + i + 1) 0) = true := by
    intro i hi
    have hmem : imp3
        (cellVarFin μ H T' 0 μ.inIdx.val (2 * x.length + 1 + i) 0)
        (cellVarFin μ H T' 0 μ.inIdx.val (2 * x.length + 1 + i + 1) 0) ∈
        (cookLevinInstCore μ W T' x).clauses := by
      unfold cookLevinInstCore
      iterate 10 apply List.mem_append_left
      apply List.mem_append_right
      simp only [initWitnessContigClauses, List.mem_map, List.mem_range]
      exact ⟨i, by omega, rfl⟩
    exact (satClauseHolds_imp3 val _ _).mp (hmem_clause hmem)
  let w := extractWitness μ W T' x val 0
  have hw_len : w.length ≤ W := by
    simpa [w] using extractWitness_length_le μ W T' x val 0
  let cfg : ℕ → MicroCfg μ := fun t => μ.step^[t] (μ.init (encodePair x w))
  have hcfg_succ : ∀ t, cfg (t + 1) = μ.step (cfg t) := fun t =>
    Function.iterate_succ_apply' _ _ _
  have hcfg0_st : val (stVarFin μ H T' 0 μ.initState.val) = true := by
    have hmem : unit3 (stVarFin μ H T' 0 μ.initState.val) ∈
        (cookLevinInstCore μ W T' x).clauses := by
      unfold cookLevinInstCore
      iterate 13 apply List.mem_append_left
      apply List.mem_append_right
      dsimp only [H]
      simp [initStateClauses]
    exact (satClauseHolds_unit3 val _).mp (hmem_clause hmem)
  have hcfg0_cell : ∀ (k : Fin μ.nStk) (pos : ℕ), pos < H →
      val (cellVarFin μ H T' 0 k.val pos (μ.cellOf (cfg 0) k pos).val) = true := by
    intro k pos hpos
    have hcfg0 : cfg 0 = μ.init (encodePair x w) := rfl
    by_cases hk : k = μ.inIdx
    · subst hk
      rw [hcfg0, μ.cellOf_init_inIdx]
      by_cases h1 : pos < 2 * x.length + 1
      · have hmem : unit3 (cellVarFin μ H T' 0 μ.inIdx.val pos
            (if (encodePair x [])[pos]?.getD false then 2 else 1)) ∈
            (cookLevinInstCore μ W T' x).clauses := by
          unfold cookLevinInstCore
          iterate 12 apply List.mem_append_left
          apply List.mem_append_right
          simp only [initPrefixClauses, List.mem_map, List.mem_range]
          exact ⟨pos, h1, rfl⟩
        have hval := (satClauseHolds_unit3 val _).mp (hmem_clause hmem)
        have hget : (encodePair x w)[pos]? = (encodePair x [])[pos]? := by
          rw [encodePair_eq_prefix_append]
          exact List.getElem?_append_left (by simpa using h1)
        have hsome : ∃ b, (encodePair x [])[pos]? = some b :=
          ⟨_, List.getElem?_eq_some_iff.mpr ⟨by simpa using h1, rfl⟩⟩
        rcases hsome with ⟨b, hb⟩
        rw [hget, hb]
        cases b <;> simpa [hb] using hval
      · by_cases h2 : pos < 2 * x.length + 1 + W
        · let i := pos - (2 * x.length + 1)
          have hi : i < W := by omega
          have hpos_eq : pos = 2 * x.length + 1 + i := by omega
          have hget_w : (encodePair x w)[pos]? = w[i]? := by
            rw [encodePair_eq_prefix_append]
            have hge : (encodePair x []).length ≤ pos := by simp; omega
            rw [List.getElem?_append_right hge]
            simp [i]
          have hw_i := extractWitness_getElem? μ W T' x val hw_tri
            (fun j hj a b hab => hamo_cell 0 (Nat.zero_le T') μ.inIdx (2 * x.length + 1 + j)
              (by dsimp [H, clHeight]; omega) a b hab) hw_contig 0 i (by omega)
          simp only [Nat.zero_add] at hw_i
          rw [hget_w, hw_i]
          rcases hw_tri i hi with h0 | h1' | h2'
          · have hnSym := μ.hnSym
            have hf1 : val (cellVarFin μ (clHeight x.length W T') T' 0 μ.inIdx.val (2 * x.length + 1 + i) 1) = false := by
              by_contra hc
              exact hamo_cell 0 (Nat.zero_le T') μ.inIdx (2 * x.length + 1 + i)
                (by dsimp [H, clHeight]; omega) ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp)
                ⟨h0, Bool.eq_true_of_not_eq_false hc⟩
            have hf2 : val (cellVarFin μ (clHeight x.length W T') T' 0 μ.inIdx.val (2 * x.length + 1 + i) 2) = false := by
              by_contra hc
              exact hamo_cell 0 (Nat.zero_le T') μ.inIdx (2 * x.length + 1 + i)
                (by dsimp [H, clHeight]; omega) ⟨0, by omega⟩ ⟨2, by omega⟩ (by simp)
                ⟨h0, Bool.eq_true_of_not_eq_false hc⟩
            simp only [hf1, Bool.false_eq_true, ↓reduceIte, hf2]
            simpa [← hpos_eq] using h0
          · have h1'' : val (cellVarFin μ (clHeight x.length W T') T' 0 μ.inIdx.val (2 * x.length + 1 + i) 1) = true := h1'
            simp only [h1'', ↓reduceIte]
            simpa [← hpos_eq] using h1'
          · have hnSym := μ.hnSym
            have hf1 : val (cellVarFin μ (clHeight x.length W T') T' 0 μ.inIdx.val (2 * x.length + 1 + i) 1) = false := by
              by_contra hc
              exact hamo_cell 0 (Nat.zero_le T') μ.inIdx (2 * x.length + 1 + i)
                (by dsimp [H, clHeight]; omega) ⟨2, by omega⟩ ⟨1, by omega⟩ (by simp)
                ⟨h2', Bool.eq_true_of_not_eq_false hc⟩
            have h2'' : val (cellVarFin μ (clHeight x.length W T') T' 0 μ.inIdx.val (2 * x.length + 1 + i) 2) = true := h2'
            simp only [hf1, Bool.false_eq_true, ↓reduceIte, h2'']
            simpa [← hpos_eq] using h2'
        · let d := pos - (2 * x.length + 1 + W)
          have hd : d < T' + 2 := by dsimp [H, clHeight] at hpos; omega
          have hpos_eq : pos = 2 * x.length + 1 + W + d := by omega
          have hnone : (encodePair x w)[pos]? = none := by
            apply List.getElem?_eq_none
            simp only [encodePair_length]
            omega
          rw [hnone]
          have hmem : unit3 (cellVarFin μ H T' 0 μ.inIdx.val (2 * x.length + 1 + W + d) 0) ∈
              (cookLevinInstCore μ W T' x).clauses := by
            unfold cookLevinInstCore
            iterate 9 apply List.mem_append_left
            apply List.mem_append_right
            simp only [initTailClauses, List.mem_map, List.mem_range]
            exact ⟨d, hd, rfl⟩
          have hval := (satClauseHolds_unit3 val _).mp (hmem_clause hmem)
          simpa [← hpos_eq] using hval
    · rw [hcfg0, μ.cellOf_init_of_ne (encodePair x w) hk pos]
      have hmem : unit3 (cellVarFin μ H T' 0 k.val pos 0) ∈
          (cookLevinInstCore μ W T' x).clauses := by
        unfold cookLevinInstCore
        iterate 8 apply List.mem_append_left
        apply List.mem_append_right
        simp only [initOtherStkClauses, List.mem_flatMap, List.mem_range, List.mem_map]
        exact ⟨pos, hpos, k.val, (mem_otherStacksList_iff μ k.val).mpr ⟨k.isLt, hk⟩, rfl⟩
      exact (satClauseHolds_unit3 val _).mp (hmem_clause hmem)
  -- Main induction t = 0 .. T'
  have htrace : ∀ t ≤ T',
      val (stVarFin μ H T' t (cfg t).state.val) = true ∧
      ∀ (k : Fin μ.nStk) (pos : ℕ), pos < H →
        val (cellVarFin μ H T' t k.val pos (μ.cellOf (cfg t) k pos).val) = true := by
    intro t
    induction t with
    | zero =>
      intro _
      exact ⟨by simpa [cfg, MicroTM.init] using hcfg0_st, hcfg0_cell⟩
    | succ t ih =>
      intro ht
      have ht_le : t ≤ T' := by omega
      have ht_lt : t < T' := by omega
      obtain ⟨ih_st, ih_cell⟩ := ih ht_le
      set q₀ := (cfg t).state
      refine ⟨?_, ?_⟩
      · -- State transition
        cases hread : μ.readStk q₀ with
        | none =>
          have hmem : imp3 (stVarFin μ H T' t q₀.val)
              (stVarFin μ H T' (t + 1) (μ.nextStateNoRead q₀).val) ∈
              (cookLevinInstCore μ W T' x).clauses := by
            unfold cookLevinInstCore
            iterate 7 apply List.mem_append_left
            apply List.mem_append_right
            simp only [transStateNoReadClauses, List.mem_flatMap, List.mem_range, List.mem_map]
            exact ⟨t, ht_lt, (q₀.val, (μ.nextStateNoRead q₀).val),
              (mem_noReadTransList_iff μ _ _).mpr ⟨q₀.isLt, hread, rfl⟩, rfl⟩
          have himp := (satClauseHolds_imp3 val _ _).mp (hmem_clause hmem) ih_st
          have hst_next : (cfg (t + 1)).state = μ.nextStateNoRead q₀ := by
            rw [hcfg_succ]; dsimp [MicroTM.step, q₀]; rw [hread]
          rw [hst_next]
          exact himp
        | some rk =>
          set s₀ := μ.cellOf (cfg t) rk 0
          have h0H : 0 < H := by dsimp [H, clHeight]; omega
          have hmem : imp2_3 (stVarFin μ H T' t q₀.val)
              (cellVarFin μ H T' t rk.val 0 s₀.val)
              (stVarFin μ H T' (t + 1) (μ.nextStateRead q₀ s₀).val) ∈
              (cookLevinInstCore μ W T' x).clauses := by
            unfold cookLevinInstCore
            iterate 6 apply List.mem_append_left
            apply List.mem_append_right
            simp only [transStateReadClauses, List.mem_flatMap, List.mem_range, List.mem_map]
            exact ⟨t, ht_lt, (q₀.val, rk.val, s₀.val, (μ.nextStateRead q₀ s₀).val),
              (mem_readTransList_iff μ _ _ _ _).mpr ⟨q₀.isLt, rk.isLt, s₀.isLt, hread, rfl⟩, rfl⟩
          have himp := (satClauseHolds_imp2_3 val _ _ _).mp (hmem_clause hmem) ih_st (ih_cell rk 0 h0H)
          have hst_next : (cfg (t + 1)).state = μ.nextStateRead q₀ s₀ := by
            rw [hcfg_succ]; dsimp [MicroTM.step, q₀, s₀]; rw [hread]
          rw [hst_next]
          exact himp
      · -- Cell transition
        intro k pos hpos
        cases hop : μ.stkOp q₀ with
        | none =>
          set s₀ := μ.cellOf (cfg t) k pos
          have hmem : imp2_3 (stVarFin μ H T' t q₀.val)
              (cellVarFin μ H T' t k.val pos s₀.val)
              (cellVarFin μ H T' (t + 1) k.val pos s₀.val) ∈
              (cookLevinInstCore μ W T' x).clauses := by
            unfold cookLevinInstCore
            apply List.mem_append_left
            apply List.mem_append_right
            simp only [transNoopClauses, List.mem_flatMap, List.mem_range, List.mem_map]
            exact ⟨t, ht_lt, pos, hpos, (q₀.val, k.val, s₀.val),
              (mem_noopCellList_iff μ _ _ _).mpr ⟨q₀.isLt, k.isLt, s₀.isLt, Or.inl hop⟩, rfl⟩
          have himp := (satClauseHolds_imp2_3 val _ _ _).mp (hmem_clause hmem) ih_st (ih_cell k pos hpos)
          have hcell_next : μ.cellOf (cfg (t + 1)) k pos = s₀ := by
            rw [hcfg_succ]; exact μ.cellOf_step_noop (cfg t) k pos hop
          rw [hcell_next]
          exact himp
        | some op =>
          rcases op with ⟨k', os⟩
          by_cases hk : k = k'
          · subst hk
            cases os with
            | some s_new =>
              cases pos with
              | zero =>
                have hmem : imp3 (stVarFin μ H T' t q₀.val)
                    (cellVarFin μ H T' (t + 1) k.val 0 s_new.val) ∈
                    (cookLevinInstCore μ W T' x).clauses := by
                  unfold cookLevinInstCore
                  iterate 5 apply List.mem_append_left
                  apply List.mem_append_right
                  simp only [transPushZeroClauses, List.mem_flatMap, List.mem_range, List.mem_map]
                  exact ⟨t, ht_lt, (q₀.val, k.val, s_new.val),
                    (mem_pushZeroList_iff μ _ _ _).mpr ⟨q₀.isLt, k.isLt, s_new.isLt, hop⟩, rfl⟩
                have himp := (satClauseHolds_imp3 val _ _).mp (hmem_clause hmem) ih_st
                have hcell_next : μ.cellOf (cfg (t + 1)) k 0 = s_new := by
                  rw [hcfg_succ]; exact μ.cellOf_step_push_zero (cfg t) k s_new hop
                rw [hcell_next]
                exact himp
              | succ pos' =>
                set s₀ := μ.cellOf (cfg t) k pos'
                have hmem : imp2_3 (stVarFin μ H T' t q₀.val)
                    (cellVarFin μ H T' t k.val pos' s₀.val)
                    (cellVarFin μ H T' (t + 1) k.val (pos' + 1) s₀.val) ∈
                    (cookLevinInstCore μ W T' x).clauses := by
                  unfold cookLevinInstCore
                  iterate 3 apply List.mem_append_left
                  apply List.mem_append_right
                  simp only [transPushShiftClauses, List.mem_flatMap, List.mem_range, List.mem_map]
                  exact ⟨t, ht_lt, pos', by omega, (q₀.val, k.val, s₀.val),
                    (mem_pushShiftList_iff μ _ _ _).mpr ⟨q₀.isLt, k.isLt, s₀.isLt, s_new, hop⟩, rfl⟩
                have himp := (satClauseHolds_imp2_3 val _ _ _).mp
                  (hmem_clause hmem) ih_st (ih_cell k pos' (by omega))
                have hcell_next : μ.cellOf (cfg (t + 1)) k (pos' + 1) = s₀ := by
                  rw [hcfg_succ]; exact μ.cellOf_step_push_succ (cfg t) k s_new pos' hop
                rw [hcell_next]
                exact himp
            | none =>
              by_cases htop : pos < H - 1
              · set s₀ := μ.cellOf (cfg t) k (pos + 1)
                have hmem : imp2_3 (stVarFin μ H T' t q₀.val)
                    (cellVarFin μ H T' t k.val (pos + 1) s₀.val)
                    (cellVarFin μ H T' (t + 1) k.val pos s₀.val) ∈
                    (cookLevinInstCore μ W T' x).clauses := by
                  unfold cookLevinInstCore
                  iterate 2 apply List.mem_append_left
                  apply List.mem_append_right
                  simp only [transPopShiftClauses, List.mem_flatMap, List.mem_range, List.mem_map]
                  exact ⟨t, ht_lt, pos, htop, (q₀.val, k.val, s₀.val),
                    (mem_popShiftList_iff μ _ _ _).mpr ⟨q₀.isLt, k.isLt, s₀.isLt, hop⟩, rfl⟩
                have himp := (satClauseHolds_imp2_3 val _ _ _).mp
                  (hmem_clause hmem) ih_st (ih_cell k (pos + 1) (by omega))
                have hcell_next : μ.cellOf (cfg (t + 1)) k pos = s₀ := by
                  rw [hcfg_succ]; exact μ.cellOf_step_pop (cfg t) k pos hop
                rw [hcell_next]
                exact himp
              · have hpos_eq : pos = H - 1 := by omega
                subst hpos_eq
                have hmem : imp3 (stVarFin μ H T' t q₀.val)
                    (cellVarFin μ H T' (t + 1) k.val (H - 1) 0) ∈
                    (cookLevinInstCore μ W T' x).clauses := by
                  unfold cookLevinInstCore
                  iterate 4 apply List.mem_append_left
                  apply List.mem_append_right
                  simp only [transPopTopClauses, List.mem_flatMap, List.mem_range, List.mem_map]
                  exact ⟨t, ht_lt, (q₀.val, k.val),
                    (mem_popTopList_iff μ _ _).mpr ⟨q₀.isLt, k.isLt, hop⟩, rfl⟩
                have himp := (satClauseHolds_imp3 val _ _).mp (hmem_clause hmem) ih_st
                have hlen : ((cfg (t + 1)).stk k).length ≤ H - 2 := by
                  have h1 : ((cfg (t + 1)).stk k).length ≤
                      ((μ.init (encodePair x w)).stk k).length + (t + 1) :=
                    μ.iterate_step_stk_length_le (μ.init (encodePair x w)) k (t + 1)
                  have h0 : ((μ.init (encodePair x w)).stk k).length ≤ 2 * x.length + 1 + W := by
                    dsimp [MicroTM.init]
                    split_ifs
                    · simp only [List.length_map, encodePair_length]; omega
                    · simp
                  have hH : H = 2 * x.length + 1 + W + T' + 2 := rfl
                  omega
                have hnz : ∀ s, s ∈ (cfg (t + 1)).stk k → s.val ≠ 0 :=
                  fun s hs => μ.iterate_step_nonzero (encodePair x w) (t + 1) k s hs
                have hzero : μ.cellOf (cfg (t + 1)) k (H - 1) = ⟨0, by have := μ.hnSym; omega⟩ :=
                  (μ.cellOf_eq_zero_iff (cfg (t + 1)) k (H - 1) hnz).mpr (by omega)
                rw [hzero]
                exact himp
          · set s₀ := μ.cellOf (cfg t) k pos
            have hmem : imp2_3 (stVarFin μ H T' t q₀.val)
                (cellVarFin μ H T' t k.val pos s₀.val)
                (cellVarFin μ H T' (t + 1) k.val pos s₀.val) ∈
                (cookLevinInstCore μ W T' x).clauses := by
              unfold cookLevinInstCore
              apply List.mem_append_left
              apply List.mem_append_right
              simp only [transNoopClauses, List.mem_flatMap, List.mem_range, List.mem_map]
              exact ⟨t, ht_lt, pos, hpos, (q₀.val, k.val, s₀.val),
                (mem_noopCellList_iff μ _ _ _).mpr ⟨q₀.isLt, k.isLt, s₀.isLt, Or.inr ⟨k', os, hop, hk⟩⟩, rfl⟩
            have himp := (satClauseHolds_imp2_3 val _ _ _).mp (hmem_clause hmem) ih_st (ih_cell k pos hpos)
            have hcell_next : μ.cellOf (cfg (t + 1)) k pos = s₀ := by
              rw [hcfg_succ]; exact μ.cellOf_step_of_ne (cfg t) pos os hop hk
            rw [hcell_next]
            exact himp
  -- Acceptance at t = T'
  obtain ⟨hT'_st, hT'_cell⟩ := htrace T' le_rfl
  have hacc1 : val (stVarFin μ H T' T' μ.haltState.val) = true := by
    have hmem : unit3 (stVarFin μ H T' T' μ.haltState.val) ∈
        (cookLevinInstCore μ W T' x).clauses := by
      unfold cookLevinInstCore
      apply List.mem_append_right
      dsimp only [H]
      simp [acceptClauses]
    exact (satClauseHolds_unit3 val _).mp (hmem_clause hmem)
  have hacc2 : val (cellVarFin μ H T' T' μ.outIdx.val 0 μ.outTrueSym.val) = true := by
    have hmem : unit3 (cellVarFin μ H T' T' μ.outIdx.val 0 μ.outTrueSym.val) ∈
        (cookLevinInstCore μ W T' x).clauses := by
      unfold cookLevinInstCore
      apply List.mem_append_right
      dsimp only [H]
      simp [acceptClauses]
    exact (satClauseHolds_unit3 val _).mp (hmem_clause hmem)
  have h0H : 0 < H := by dsimp [H, clHeight]; omega
  refine ⟨w, hw_len, ?_, ?_⟩
  · by_contra hne
    exact hamo_st T' le_rfl (cfg T').state μ.haltState hne ⟨hT'_st, hacc1⟩
  · by_contra hne
    exact hamo_cell T' le_rfl μ.outIdx 0 h0H (μ.cellOf (cfg T') μ.outIdx 0) μ.outTrueSym hne
      ⟨hT'_cell μ.outIdx 0 h0H, hacc2⟩

theorem cookLevinInst_satisfiable_iff (μ : MicroTM) (p T'Poly : Polynomial ℕ) (x : List Bool) :
    (cookLevinInst μ p T'Poly x).Satisfiable ↔
      ∃ w : List Bool, w.length ≤ p.eval x.length ∧
        (μ.step^[T'Poly.eval x.length] (μ.init (encodePair x w))).state = μ.haltState ∧
        μ.cellOf (μ.step^[T'Poly.eval x.length] (μ.init (encodePair x w))) μ.outIdx 0 =
          μ.outTrueSym := by
  constructor
  · exact cookLevinInstCore_backward μ (p.eval x.length) (T'Poly.eval x.length) x
  · rintro ⟨w, hw, hhalt, hout⟩
    exact cookLevinInstCore_forward μ (p.eval x.length) (T'Poly.eval x.length) x w hw hhalt hout

end TraceEquivalence

/-! ## Section 4: Polynomial-Time `IsPolyTimeFn` Computation of `encodeThreeSAT (cookLevinInst ...)` -/

section PolyTimeBuilder

/-! ### Helper 1: `rawBitsToEncList` -/

private def rawBitsCond (s : List Bool) : Bool := !(pairFst s).isEmpty

private def rawBitsStep (s : List Bool) : List Bool :=
  encodePair (pairFst s).tail (listCons [(pairFst s).headD false] (pairSnd s))

private theorem rawBits_loop_term :
    ∀ (k : ℕ) (s : List Bool), (pairFst s).length ≤ k →
      rawBitsCond (boundedLoopAux rawBitsCond rawBitsStep k s) = false
  | k, s, hk => by
    by_cases hc : rawBitsCond s = true
    · have hne : pairFst s ≠ [] := by intro h0; simp [rawBitsCond, h0] at hc
      rcases Nat.exists_eq_succ_of_ne_zero (by
        have := List.length_pos_of_ne_nil hne; omega : k ≠ 0) with ⟨k', rfl⟩
      rw [boundedLoopAux, hc]
      simp only [↓reduceIte]
      apply rawBits_loop_term k' (rawBitsStep s)
      simp only [rawBitsStep, pairFst_encodePair, List.length_tail]
      have := List.length_pos_of_ne_nil hne; omega
    · have hcf := Bool.eq_false_iff.mpr hc
      rw [boundedLoopAux_of_false hcf]
      exact hcf

private theorem rawBits_loop_len :
    ∀ (k : ℕ) (s : List Bool),
      (boundedLoopAux rawBitsCond rawBitsStep k s).length ≤
        max s.length (2 * (pairFst s).length + 1 + (4 * (pairFst s).length + (pairSnd s).length))
  | 0, s => by simp [boundedLoopAux]
  | k + 1, s => by
    by_cases hc : rawBitsCond s = true
    · have hne : pairFst s ≠ [] := by intro h0; simp [rawBitsCond, h0] at hc
      have hpos : 0 < (pairFst s).length := List.length_pos_of_ne_nil hne
      rw [boundedLoopAux, hc]
      simp only [↓reduceIte]
      have ih := rawBits_loop_len k (rawBitsStep s)
      have hfst : (pairFst (rawBitsStep s)).length = (pairFst s).length - 1 := by
        simp [rawBitsStep]
      have hsnd : (pairSnd (rawBitsStep s)).length = (pairSnd s).length + 4 := by
        simp [rawBitsStep, listCons, encodePair_length]
        omega
      have hstep_len : (rawBitsStep s).length =
          2 * ((pairFst s).length - 1) + 1 + ((pairSnd s).length + 4) := by
        dsimp [rawBitsStep]
        rw [encodePair_length, List.length_tail]
        simp [listCons, encodePair_length]
        omega
      rw [hfst, hsnd] at ih
      omega
    · simp [boundedLoopAux, Bool.eq_false_iff.mpr hc]

private theorem rawBits_loop_spec :
    ∀ (y : List Bool) (acc : List (List Bool)) (k : ℕ), y.length ≤ k →
      pairSnd (boundedLoopAux rawBitsCond rawBitsStep k (encodePair y (encodeList acc))) =
        encodeList (y.reverse.map (fun b => [b]) ++ acc)
  | [], acc, k, _ => by
    rw [boundedLoopAux_of_false (by simp [rawBitsCond])]
    simp
  | b :: bs, acc, k, hk => by
    rcases Nat.exists_eq_succ_of_ne_zero (by simp at hk; omega : k ≠ 0) with ⟨k', rfl⟩
    have hc : rawBitsCond (encodePair (b :: bs) (encodeList acc)) = true := by simp [rawBitsCond]
    rw [boundedLoopAux, hc]
    simp only [↓reduceIte, rawBitsStep, pairFst_encodePair, pairSnd_encodePair,
      List.tail_cons, List.headD_cons, listCons_encodeList]
    have hk' : bs.length ≤ k' := by simp at hk; omega
    rw [rawBits_loop_spec bs ([b] :: acc) k' hk']
    simp

/-- Converts raw `y : List Bool` to `encodeList (y.map fun b => [b])` in polynomial time. -/
noncomputable def rawBitsToEncList (y : List Bool) : List Bool :=
  listReverse (pairSnd (boundedLoopFn rawBitsCond rawBitsStep Polynomial.X (encodePair y [])))

theorem rawBitsToEncList_eq (y : List Bool) :
    rawBitsToEncList y = encodeList (y.map fun b => [b]) := by
  dsimp [rawBitsToEncList, boundedLoopFn]
  have hle : y.length ≤ (encodePair y []).length := by simp [encodePair_length]; omega
  simp only [Polynomial.eval_X]
  have hr := rawBits_loop_spec y [] _ hle
  simp only [encodeList_nil, List.append_nil] at hr
  rw [hr, listReverse_encodeList, ← List.map_reverse, List.reverse_reverse]

theorem isPolyTimeFn_rawBitsToEncList : IsPolyTimeFn rawBitsToEncList := by
  have hCond : IsPolyTimeFn (fun s => [rawBitsCond s]) :=
    IsPolyTimeFn.boolNot IsPolyTimeFn.fst.isEmpty
  have hStep : IsPolyTimeFn rawBitsStep :=
    IsPolyTimeFn.fst.tail.pair ((IsPolyTimeFn.fst.headD false).listCons IsPolyTimeFn.snd)
  have hLoop : IsPolyTimeFn (boundedLoopFn rawBitsCond rawBitsStep Polynomial.X) := by
    refine IsPolyTimeFn.boundedLoop hCond hStep Polynomial.X (7 * Polynomial.X + 1) ?_ ?_
    · intro s
      simpa [Polynomial.eval_X] using rawBits_loop_term s.length s (pairFst_length_le s)
    · intro s k _
      have hb := rawBits_loop_len k s
      have h1 := pairFst_length_le s
      have h2 := pairSnd_length_le s
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
        Polynomial.eval_X, Polynomial.eval_one]
      omega
  exact ((IsPolyTimeFn.id.pair (IsPolyTimeFn.const [])).comp hLoop).comp
    IsPolyTimeFn.snd.listReverse

theorem IsPolyTimeFn.rawBitsToEncList {f : List Bool → List Bool} (hf : IsPolyTimeFn f) :
    IsPolyTimeFn (fun x => ComplexityFMCInclusion.rawBitsToEncList (f x)) :=
  hf.comp isPolyTimeFn_rawBitsToEncList

/-! ### Helper 2: Projection and `encodeList` congruence helpers -/

private theorem IsPolyTimeFn.pairFst_of {f : List Bool → List Bool} (hf : IsPolyTimeFn f) :
    IsPolyTimeFn (fun x => pairFst (f x)) :=
  hf.comp IsPolyTimeFn.fst

private theorem IsPolyTimeFn.pairSnd_of {f : List Bool → List Bool} (hf : IsPolyTimeFn f) :
    IsPolyTimeFn (fun x => pairSnd (f x)) :=
  hf.comp IsPolyTimeFn.snd

private theorem list_flatMap_congr_left {α β : Type*} {L : List α} {f g : α → List β}
    (h : ∀ a ∈ L, f a = g a) : L.flatMap f = L.flatMap g := by
  induction L with
  | nil => rfl
  | cons a as ih =>
    simp only [List.flatMap_cons]
    rw [h a (by simp), ih (fun b hb => h b (by simp [hb]))]

private theorem listMapWithEnv_encodeList_congr (g : List Bool → List Bool)
    (h : List Bool → List Bool) (env : List Bool) (L : List (List Bool))
    (hcongr : ∀ x ∈ L, g (encodePair env x) = h x) :
    listMapWithEnv g (encodePair env (encodeList L)) = encodeList (L.map h) := by
  rw [listMapWithEnv_encodeList]
  exact congrArg encodeList (List.map_congr_left hcongr)

private theorem listFlatMapWithEnv_encodeList_congr (g : List Bool → List Bool)
    (h : List Bool → List (List Bool)) (env : List Bool) (L : List (List Bool))
    (hcongr : ∀ x ∈ L, g (encodePair env x) = encodeList (h x)) :
    listFlatMapWithEnv g (encodePair env (encodeList L)) = encodeList (L.flatMap h) := by
  dsimp [listFlatMapWithEnv]
  rw [listMapWithEnv_encodeList]
  have hm : L.map (fun x => g (encodePair env x)) = L.map (fun x => encodeList (h x)) :=
    List.map_congr_left hcongr
  have hm2 : L.map (fun x => encodeList (h x)) = (L.map h).map encodeList := by
    simp [List.map_map, Function.comp_def]
  rw [hm, hm2, listFlatten_encodeList]
  rfl

/-! ### Helper 3: Bit-encoded clause and variable primitives -/

private def encLitBits (vBits : List Bool) (b : Bool) : List Bool :=
  encodePair vBits [b]

private def encClauseBits (l1 l2 l3 : List Bool) : List Bool :=
  encodePair l1 (encodePair l2 l3)

private def encUnitBits (vBits : List Bool) : List Bool :=
  let l := encLitBits vBits true
  encClauseBits l l l

private def encImpBits (v1Bits v2Bits : List Bool) : List Bool :=
  encClauseBits (encLitBits v1Bits false) (encLitBits v2Bits true) (encLitBits v2Bits true)

private def encImp2Bits (v1Bits v2Bits v3Bits : List Bool) : List Bool :=
  encClauseBits (encLitBits v1Bits false) (encLitBits v2Bits false) (encLitBits v3Bits true)

private def encAmoBits (v1Bits v2Bits : List Bool) : List Bool :=
  encClauseBits (encLitBits v1Bits false) (encLitBits v2Bits false) (encLitBits v2Bits false)

private def encTriBits (v1Bits v2Bits v3Bits : List Bool) : List Bool :=
  encClauseBits (encLitBits v1Bits true) (encLitBits v2Bits true) (encLitBits v3Bits true)

private theorem IsPolyTimeFn.encUnitBits {f : List Bool → List Bool} (hf : IsPolyTimeFn f) :
    IsPolyTimeFn (fun x => ComplexityFMCInclusion.encUnitBits (f x)) := by
  have hl := hf.pair (IsPolyTimeFn.const [true])
  exact hl.pair (hl.pair hl)

private theorem IsPolyTimeFn.encImpBits {f₁ f₂ : List Bool → List Bool}
    (h1 : IsPolyTimeFn f₁) (h2 : IsPolyTimeFn f₂) :
    IsPolyTimeFn (fun x => ComplexityFMCInclusion.encImpBits (f₁ x) (f₂ x)) :=
  (h1.pair (IsPolyTimeFn.const [false])).pair
    ((h2.pair (IsPolyTimeFn.const [true])).pair (h2.pair (IsPolyTimeFn.const [true])))

private theorem IsPolyTimeFn.encImp2Bits {f₁ f₂ f₃ : List Bool → List Bool}
    (h1 : IsPolyTimeFn f₁) (h2 : IsPolyTimeFn f₂) (h3 : IsPolyTimeFn f₃) :
    IsPolyTimeFn (fun x => ComplexityFMCInclusion.encImp2Bits (f₁ x) (f₂ x) (f₃ x)) :=
  (h1.pair (IsPolyTimeFn.const [false])).pair
    ((h2.pair (IsPolyTimeFn.const [false])).pair (h3.pair (IsPolyTimeFn.const [true])))

private theorem IsPolyTimeFn.encAmoBits {f₁ f₂ : List Bool → List Bool}
    (h1 : IsPolyTimeFn f₁) (h2 : IsPolyTimeFn f₂) :
    IsPolyTimeFn (fun x => ComplexityFMCInclusion.encAmoBits (f₁ x) (f₂ x)) :=
  (h1.pair (IsPolyTimeFn.const [false])).pair
    ((h2.pair (IsPolyTimeFn.const [false])).pair (h2.pair (IsPolyTimeFn.const [false])))

private theorem IsPolyTimeFn.encTriBits {f₁ f₂ f₃ : List Bool → List Bool}
    (h1 : IsPolyTimeFn f₁) (h2 : IsPolyTimeFn f₂) (h3 : IsPolyTimeFn f₃) :
    IsPolyTimeFn (fun x => ComplexityFMCInclusion.encTriBits (f₁ x) (f₂ x) (f₃ x)) :=
  (h1.pair (IsPolyTimeFn.const [true])).pair
    ((h2.pair (IsPolyTimeFn.const [true])).pair (h3.pair (IsPolyTimeFn.const [true])))

private noncomputable def stVarBits (bStride bT bQ : List Bool) : List Bool :=
  natAdd (natMul bT bStride) bQ

private theorem IsPolyTimeFn.stVarBits {fS fT fQ : List Bool → List Bool}
    (hS : IsPolyTimeFn fS) (hT : IsPolyTimeFn fT) (hQ : IsPolyTimeFn fQ) :
    IsPolyTimeFn (fun x => ComplexityFMCInclusion.stVarBits (fS x) (fT x) (fQ x)) :=
  (hT.natMul hS).natAdd hQ

private theorem stVarBits_natToBits (stride t q : ℕ) :
    stVarBits (natToBits stride) (natToBits t) (natToBits q) =
      natToBits (stVarNat stride t q) := by
  simp [stVarBits, stVarNat, natAdd, natMul, bitsToNat_natToBits]

private noncomputable def cellVarBits (μ : MicroTM) (bStride bH bT bK bP bS : List Bool) :
    List Bool :=
  natAdd
    (natAdd (natAdd (natMul bT bStride) (natToBits μ.nState))
      (natMul (natAdd (natMul bK bH) bP) (natToBits μ.nSym)))
    bS

private theorem IsPolyTimeFn.cellVarBits (μ : MicroTM)
    {fStride fH fT fK fP fS : List Bool → List Bool}
    (hStride : IsPolyTimeFn fStride) (hH : IsPolyTimeFn fH) (hT : IsPolyTimeFn fT)
    (hK : IsPolyTimeFn fK) (hP : IsPolyTimeFn fP) (hS : IsPolyTimeFn fS) :
    IsPolyTimeFn (fun x => ComplexityFMCInclusion.cellVarBits μ
      (fStride x) (fH x) (fT x) (fK x) (fP x) (fS x)) :=
  (((hT.natMul hStride).natAdd (IsPolyTimeFn.const (natToBits μ.nState))).natAdd
    (((hK.natMul hH).natAdd hP).natMul (IsPolyTimeFn.const (natToBits μ.nSym)))).natAdd hS

private theorem cellVarBits_natToBits (μ : MicroTM) (H stride t k p s : ℕ) :
    cellVarBits μ (natToBits stride) (natToBits H) (natToBits t)
        (natToBits k) (natToBits p) (natToBits s) =
      natToBits (cellVarNat μ H stride t k p s) := by
  simp [cellVarBits, cellVarNat, natAdd, natMul, bitsToNat_natToBits]

private def encodeSATClause {N : ℕ} (cl : SATClause N) : List Bool :=
  encodeNAEClauseBits ((cl.1.1.val, cl.1.2), (cl.2.1.1.val, cl.2.1.2), (cl.2.2.1.val, cl.2.2.2))

private theorem encodeThreeSAT_eq (Φ : ThreeSATInst) :
    encodeThreeSAT Φ =
      encodePair (List.replicate Φ.numVars true) (encodeList (Φ.clauses.map encodeSATClause)) :=
  rfl

/-! ### Helper 4: Clause group builders (each isolated for fast elaboration) -/

-- Group 1a: amoStateMap
private noncomputable def amoStateStep (μ : MicroTM) (q : List Bool) : List Bool :=
  let pairsBits := encodeList ((stateAmoPairs μ).map fun p => encodePair (natToBits p.1) (natToBits p.2))
  listMapWithEnv
    (fun r =>
      encAmoBits
        (stVarBits (pairFst (pairFst r)) (pairSnd (pairFst r)) (pairFst (pairSnd r)))
        (stVarBits (pairFst (pairFst r)) (pairSnd (pairFst r)) (pairSnd (pairSnd r))))
    (encodePair (encodePair (pairFst q) (pairSnd q)) pairsBits)

private theorem isPolyTimeFn_amoStateStep (μ : MicroTM) : IsPolyTimeFn (amoStateStep μ) := by
  let pairsBits := encodeList ((stateAmoPairs μ).map fun p => encodePair (natToBits p.1) (natToBits p.2))
  have hS := IsPolyTimeFn.id.pairFst_of.pairFst_of
  have hT := IsPolyTimeFn.id.pairFst_of.pairSnd_of
  have hA := IsPolyTimeFn.id.pairSnd_of.pairFst_of
  have hB := IsPolyTimeFn.id.pairSnd_of.pairSnd_of
  have hbody := (IsPolyTimeFn.stVarBits hS hT hA).encAmoBits (IsPolyTimeFn.stVarBits hS hT hB)
  exact ((IsPolyTimeFn.fst.pair IsPolyTimeFn.snd).pair (IsPolyTimeFn.const pairsBits)).comp
    (IsPolyTimeFn.listMapWithEnv hbody)

private noncomputable def amoStateMap (μ : MicroTM) (bStride rT'Plus1 : List Bool) : List Bool :=
  listFlatMapWithEnv (amoStateStep μ) (encodePair bStride rT'Plus1)

private theorem isPolyTimeFn_amoStateMap (μ : MicroTM) {fS fR : List Bool → List Bool}
    (hS : IsPolyTimeFn fS) (hR : IsPolyTimeFn fR) :
    IsPolyTimeFn (fun x => amoStateMap μ (fS x) (fR x)) :=
  (hS.pair hR).comp (IsPolyTimeFn.listFlatMapWithEnv (isPolyTimeFn_amoStateStep μ))

private theorem amoStateMap_eq (μ : MicroTM) (W T' : ℕ) (x : List Bool) :
    amoStateMap μ (natToBits (clStride μ (clHeight x.length W T')))
        (encodeList ((List.range (T' + 1)).map natToBits)) =
      encodeList ((amoStateClauses μ W T' x).map encodeSATClause) := by
  let H := clHeight x.length W T'
  let stride := clStride μ H
  dsimp [amoStateMap]
  rw [listFlatMapWithEnv_encodeList_congr _ (fun bt =>
    (stateAmoPairs μ).map fun p =>
      encodeNAEClauseBits
        ((stVarNat stride (bitsToNat bt) p.1, false),
         (stVarNat stride (bitsToNat bt) p.2, false),
         (stVarNat stride (bitsToNat bt) p.2, false)))]
  · simp only [amoStateClauses, List.map_flatMap, List.flatMap_map, List.map_map, Function.comp_def]
    congr 1
    apply list_flatMap_congr_left
    intro t ht
    rw [List.mem_range] at ht
    apply List.map_congr_left
    intro p hp
    rw [mem_stateAmoPairs_iff] at hp
    simp only [encodeSATClause, amo3, negLit, encodeNAEClauseBits, encodeNAELitBits, bitsToNat_natToBits]
    rw [stVarFin_val μ (clHeight x.length W T') T' t p.1 (by omega) hp.1,
      stVarFin_val μ (clHeight x.length W T') T' t p.2 (by omega) hp.2.1]
  · intro bt hbt
    simp only [List.mem_map, List.mem_range] at hbt
    rcases hbt with ⟨t, _, rfl⟩
    dsimp [amoStateStep]
    rw [pairFst_encodePair, pairSnd_encodePair]
    rw [listMapWithEnv_encodeList_congr _ (fun pb =>
      encodeNAEClauseBits
        ((stVarNat stride t (bitsToNat (pairFst pb)), false),
         (stVarNat stride t (bitsToNat (pairSnd pb)), false),
         (stVarNat stride t (bitsToNat (pairSnd pb)), false)))]
    · simp only [List.map_map, Function.comp_def]
      congr 1
      apply List.map_congr_left
      intro p _
      simp [bitsToNat_natToBits]
    · intro pb hpb
      simp only [List.mem_map] at hpb
      rcases hpb with ⟨p, _, rfl⟩
      simp only [pairFst_encodePair, pairSnd_encodePair, stVarBits_natToBits,
        encAmoBits, encClauseBits, encLitBits, encodeNAEClauseBits, encodeNAELitBits,
        bitsToNat_natToBits]
      rfl

-- Group 1b: amoCellMap
private noncomputable def amoCellInner (μ : MicroTM) (q : List Bool) : List Bool :=
  let triplesBits := encodeList ((cellAmoTriples μ).map fun p =>
    encodePair (natToBits p.1) (encodePair (natToBits p.2.1) (natToBits p.2.2)))
  listMapWithEnv
    (fun r =>
      encAmoBits
        (cellVarBits μ
          (pairFst (pairFst r))
          (pairFst (pairSnd (pairFst r)))
          (pairFst (pairSnd (pairSnd (pairFst r))))
          (pairFst (pairSnd r))
          (pairSnd (pairSnd (pairSnd (pairFst r))))
          (pairFst (pairSnd (pairSnd r))))
        (cellVarBits μ
          (pairFst (pairFst r))
          (pairFst (pairSnd (pairFst r)))
          (pairFst (pairSnd (pairSnd (pairFst r))))
          (pairFst (pairSnd r))
          (pairSnd (pairSnd (pairSnd (pairFst r))))
          (pairSnd (pairSnd (pairSnd r)))))
    (encodePair
      (encodePair (pairFst (pairFst q))
        (encodePair (pairFst (pairSnd (pairFst q)))
          (encodePair (pairSnd (pairSnd (pairFst q))) (pairSnd q))))
      triplesBits)

private theorem isPolyTimeFn_amoCellInner (μ : MicroTM) : IsPolyTimeFn (amoCellInner μ) := by
  let triplesBits := encodeList ((cellAmoTriples μ).map fun p =>
    encodePair (natToBits p.1) (encodePair (natToBits p.2.1) (natToBits p.2.2)))
  have hS := IsPolyTimeFn.id.pairFst_of.pairFst_of
  have hH := IsPolyTimeFn.id.pairFst_of.pairSnd_of.pairFst_of
  have hT := IsPolyTimeFn.id.pairFst_of.pairSnd_of.pairSnd_of.pairFst_of
  have hP := IsPolyTimeFn.id.pairFst_of.pairSnd_of.pairSnd_of.pairSnd_of
  have hK := IsPolyTimeFn.id.pairSnd_of.pairFst_of
  have hA := IsPolyTimeFn.id.pairSnd_of.pairSnd_of.pairFst_of
  have hB := IsPolyTimeFn.id.pairSnd_of.pairSnd_of.pairSnd_of
  have hbody := (IsPolyTimeFn.cellVarBits μ hS hH hT hK hP hA).encAmoBits
    (IsPolyTimeFn.cellVarBits μ hS hH hT hK hP hB)
  have henv := (IsPolyTimeFn.id.pairFst_of.pairFst_of).pair
    ((IsPolyTimeFn.id.pairFst_of.pairSnd_of.pairFst_of).pair
      ((IsPolyTimeFn.id.pairFst_of.pairSnd_of.pairSnd_of).pair IsPolyTimeFn.id.pairSnd_of))
  exact (henv.pair (IsPolyTimeFn.const triplesBits)).comp (IsPolyTimeFn.listMapWithEnv hbody)

private noncomputable def amoCellOuter (μ : MicroTM) (q : List Bool) : List Bool :=
  listFlatMapWithEnv (amoCellInner μ)
    (encodePair
      (encodePair (pairFst (pairFst q))
        (encodePair (pairFst (pairSnd (pairFst q))) (pairSnd q)))
      (pairSnd (pairSnd (pairFst q))))

private theorem isPolyTimeFn_amoCellOuter (μ : MicroTM) : IsPolyTimeFn (amoCellOuter μ) := by
  have henv := ((IsPolyTimeFn.id.pairFst_of.pairFst_of).pair
    ((IsPolyTimeFn.id.pairFst_of.pairSnd_of.pairFst_of).pair IsPolyTimeFn.id.pairSnd_of)).pair
    (IsPolyTimeFn.id.pairFst_of.pairSnd_of.pairSnd_of)
  exact henv.comp (IsPolyTimeFn.listFlatMapWithEnv (isPolyTimeFn_amoCellInner μ))

private noncomputable def amoCellMap (μ : MicroTM) (bStride bH rH rT'Plus1 : List Bool) : List Bool :=
  listFlatMapWithEnv (amoCellOuter μ) (encodePair (encodePair bStride (encodePair bH rH)) rT'Plus1)

private theorem isPolyTimeFn_amoCellMap (μ : MicroTM) {fS fH frH frT : List Bool → List Bool}
    (hS : IsPolyTimeFn fS) (hH : IsPolyTimeFn fH) (hrH : IsPolyTimeFn frH) (hrT : IsPolyTimeFn frT) :
    IsPolyTimeFn (fun x => amoCellMap μ (fS x) (fH x) (frH x) (frT x)) :=
  ((hS.pair (hH.pair hrH)).pair hrT).comp (IsPolyTimeFn.listFlatMapWithEnv (isPolyTimeFn_amoCellOuter μ))

private theorem amoCellMap_eq (μ : MicroTM) (W T' : ℕ) (x : List Bool) :
    amoCellMap μ (natToBits (clStride μ (clHeight x.length W T')))
        (natToBits (clHeight x.length W T'))
        (encodeList ((List.range (clHeight x.length W T')).map natToBits))
        (encodeList ((List.range (T' + 1)).map natToBits)) =
      encodeList ((amoCellClauses μ W T' x).map encodeSATClause) := by
  let H := clHeight x.length W T'
  let stride := clStride μ H
  dsimp [amoCellMap]
  rw [listFlatMapWithEnv_encodeList_congr _ (fun bt =>
    (List.range H).flatMap fun pos =>
      (cellAmoTriples μ).map fun p =>
        encodeNAEClauseBits
          ((cellVarNat μ H stride (bitsToNat bt) p.1 pos p.2.1, false),
           (cellVarNat μ H stride (bitsToNat bt) p.1 pos p.2.2, false),
           (cellVarNat μ H stride (bitsToNat bt) p.1 pos p.2.2, false)))]
  · simp only [amoCellClauses, List.map_flatMap, List.flatMap_map, List.map_map, Function.comp_def]
    congr 1
    apply list_flatMap_congr_left
    intro t ht
    rw [List.mem_range] at ht
    dsimp only [H]
    apply list_flatMap_congr_left
    intro pos hpos
    rw [List.mem_range] at hpos
    apply List.map_congr_left
    intro p hp
    rw [mem_cellAmoTriples_iff] at hp
    simp only [encodeSATClause, amo3, negLit, encodeNAEClauseBits, encodeNAELitBits, bitsToNat_natToBits]
    rw [cellVarFin_val μ (clHeight x.length W T') T' t p.1 pos p.2.1 (by omega) hp.1 hpos hp.2.1,
      cellVarFin_val μ (clHeight x.length W T') T' t p.1 pos p.2.2 (by omega) hp.1 hpos hp.2.2.1]
  · intro bt hbt
    simp only [List.mem_map, List.mem_range] at hbt
    rcases hbt with ⟨t, _, rfl⟩
    dsimp [amoCellOuter]
    simp only [pairFst_encodePair, pairSnd_encodePair]
    rw [listFlatMapWithEnv_encodeList_congr _ (fun bp =>
      (cellAmoTriples μ).map fun p =>
        encodeNAEClauseBits
          ((cellVarNat μ H stride t p.1 (bitsToNat bp) p.2.1, false),
           (cellVarNat μ H stride t p.1 (bitsToNat bp) p.2.2, false),
           (cellVarNat μ H stride t p.1 (bitsToNat bp) p.2.2, false)))]
    · simp only [List.flatMap_map, bitsToNat_natToBits]; rfl
    · intro bp hbp
      simp only [List.mem_map, List.mem_range] at hbp
      rcases hbp with ⟨pos, _, rfl⟩
      dsimp [amoCellInner]
      simp only [pairFst_encodePair, pairSnd_encodePair]
      rw [listMapWithEnv_encodeList_congr _ (fun pk =>
        encodeNAEClauseBits
          ((cellVarNat μ H stride t (bitsToNat (pairFst pk)) pos (bitsToNat (pairFst (pairSnd pk))), false),
           (cellVarNat μ H stride t (bitsToNat (pairFst pk)) pos (bitsToNat (pairSnd (pairSnd pk))), false),
           (cellVarNat μ H stride t (bitsToNat (pairFst pk)) pos (bitsToNat (pairSnd (pairSnd pk))), false)))]
      · simp only [List.map_map, Function.comp_def]
        congr 1
        apply List.map_congr_left
        intro p _
        simp [bitsToNat_natToBits]
      · intro pk hpk
        simp only [List.mem_map] at hpk
        rcases hpk with ⟨p, _, rfl⟩
        simp only [pairFst_encodePair, pairSnd_encodePair, cellVarBits_natToBits,
          encAmoBits, encClauseBits, encLitBits, encodeNAEClauseBits, encodeNAELitBits,
          bitsToNat_natToBits]
        rfl

-- Group 2a: initStateMap
private noncomputable def initStateMap (μ : MicroTM) : List Bool :=
  encodeList [encUnitBits (natToBits μ.initState.val)]

private theorem initStateMap_eq (μ : MicroTM) (W T' : ℕ) (x : List Bool) :
    initStateMap μ = encodeList ((initStateClauses μ W T' x).map encodeSATClause) := by
  simp [initStateMap, initStateClauses, encodeSATClause, unit3, posLit,
    encodeNAEClauseBits, encodeNAELitBits, encUnitBits, encClauseBits, encLitBits, stVarNat]

-- Group 2b: initPrefixMap
private noncomputable def initPrefixMap (μ : MicroTM) (bStride bH rTwoNPlus1 x : List Bool) : List Bool :=
  let encPref := rawBitsToEncList (encodePair x [])
  listMapWithEnv
    (fun q =>
      encUnitBits
        (cellVarBits μ
          (pairFst (pairFst (pairFst q)))
          (pairSnd (pairFst (pairFst q)))
          (natToBits 0)
          (natToBits μ.inIdx.val)
          (pairSnd q)
          (if (listGetNat (pairSnd (pairFst q)) (pairSnd q)).headD false then
            natToBits 2 else natToBits 1)))
    (encodePair (encodePair (encodePair bStride bH) encPref) rTwoNPlus1)

private theorem isPolyTimeFn_initPrefixMap (μ : MicroTM) {fS fH fr2n : List Bool → List Bool}
    (hS : IsPolyTimeFn fS) (hH : IsPolyTimeFn fH) (hr2n : IsPolyTimeFn fr2n) :
    IsPolyTimeFn (fun x => initPrefixMap μ (fS x) (fH x) (fr2n x) x) := by
  have henv : IsPolyTimeFn (fun x =>
      encodePair (encodePair (encodePair (fS x) (fH x)) (rawBitsToEncList (encodePair x []))) (fr2n x)) :=
    ((hS.pair hH).pair (IsPolyTimeFn.id.pair (IsPolyTimeFn.const [])).rawBitsToEncList).pair hr2n
  have hS' := IsPolyTimeFn.id.pairFst_of.pairFst_of.pairFst_of
  have hH' := IsPolyTimeFn.id.pairFst_of.pairFst_of.pairSnd_of
  have hpref := IsPolyTimeFn.id.pairFst_of.pairSnd_of
  have hpos := IsPolyTimeFn.id.pairSnd_of
  have hsym := IsPolyTimeFn.ite ((hpref.listGetNat hpos).headD false)
    (IsPolyTimeFn.const (natToBits 2)) (IsPolyTimeFn.const (natToBits 1))
  have hbody := (IsPolyTimeFn.cellVarBits μ hS' hH' (IsPolyTimeFn.const (natToBits 0))
    (IsPolyTimeFn.const (natToBits μ.inIdx.val)) hpos hsym).encUnitBits
  exact henv.comp (IsPolyTimeFn.listMapWithEnv hbody)

private theorem initPrefixMap_eq (μ : MicroTM) (W T' : ℕ) (x : List Bool) :
    initPrefixMap μ (natToBits (clStride μ (clHeight x.length W T')))
        (natToBits (clHeight x.length W T'))
        (encodeList ((List.range (2 * x.length + 1)).map natToBits)) x =
      encodeList ((initPrefixClauses μ W T' x).map encodeSATClause) := by
  let H := clHeight x.length W T'
  let stride := clStride μ H
  dsimp [initPrefixMap]
  rw [rawBitsToEncList_eq]
  rw [listMapWithEnv_encodeList_congr _ (fun bPos =>
    let sym := if (encodePair x [])[bitsToNat bPos]?.getD false then 2 else 1
    encodeNAEClauseBits
      ((cellVarNat μ H stride 0 μ.inIdx.val (bitsToNat bPos) sym, true),
       (cellVarNat μ H stride 0 μ.inIdx.val (bitsToNat bPos) sym, true),
       (cellVarNat μ H stride 0 μ.inIdx.val (bitsToNat bPos) sym, true)))]
  · simp only [initPrefixClauses, List.map_map, Function.comp_def]
    congr 1
    apply List.map_congr_left
    intro pos hpos
    rw [List.mem_range] at hpos
    have hposH : pos < H := by dsimp [H, clHeight]; omega
    have hsym_lt : (if (encodePair x [])[pos]?.getD false then 2 else 1) < μ.nSym := by
      have := μ.hnSym; split_ifs <;> omega
    simp only [encodeSATClause, unit3, posLit, encodeNAEClauseBits, encodeNAELitBits, bitsToNat_natToBits]
    rw [cellVarFin_val μ (clHeight x.length W T') T' 0 μ.inIdx.val pos _
      (Nat.zero_le T') μ.inIdx.isLt hposH hsym_lt]
  · intro bPos hbPos
    simp only [List.mem_map, List.mem_range] at hbPos
    rcases hbPos with ⟨pos, hpos, rfl⟩
    simp only [pairFst_encodePair, pairSnd_encodePair, bitsToNat_natToBits]
    have hlen : pos < ((encodePair x []).map fun b => [b]).length := by
      simp only [List.length_map, encodePair_length, List.length_nil]
      omega
    rw [listGetNat_encodeList _ hlen]
    have hget : ((encodePair x []).map fun b => [b])[pos]'hlen =
        [(encodePair x [])[pos]'(by simp; omega)] := by simp
    rw [hget]
    have hget_opt : (encodePair x [])[pos]?.getD false = (encodePair x [])[pos]'(by simp; omega) := by
      simp [List.getElem?_eq_getElem (by simp; omega : pos < (encodePair x []).length)]
    rw [List.headD_cons, hget_opt]
    cases (encodePair x [])[pos]'(by simp; omega)
    · simp only [Bool.false_eq_true, ↓reduceIte, cellVarBits_natToBits, encUnitBits, encClauseBits,
        encLitBits, encodeNAEClauseBits, encodeNAELitBits]
      rfl
    · simp only [↓reduceIte, cellVarBits_natToBits, encUnitBits, encClauseBits, encLitBits,
        encodeNAEClauseBits, encodeNAELitBits]
      rfl

-- Group 2c: initWitnessMap
private noncomputable def initWitnessMap (μ : MicroTM) (bStride bH bTwoNPlus1 rW : List Bool) :
    List Bool :=
  listMapWithEnv
    (fun q =>
      encTriBits
        (cellVarBits μ (pairFst (pairFst q)) (pairFst (pairSnd (pairFst q)))
          (natToBits 0) (natToBits μ.inIdx.val)
          (natAdd (pairSnd (pairSnd (pairFst q))) (pairSnd q)) (natToBits 0))
        (cellVarBits μ (pairFst (pairFst q)) (pairFst (pairSnd (pairFst q)))
          (natToBits 0) (natToBits μ.inIdx.val)
          (natAdd (pairSnd (pairSnd (pairFst q))) (pairSnd q)) (natToBits 1))
        (cellVarBits μ (pairFst (pairFst q)) (pairFst (pairSnd (pairFst q)))
          (natToBits 0) (natToBits μ.inIdx.val)
          (natAdd (pairSnd (pairSnd (pairFst q))) (pairSnd q)) (natToBits 2)))
    (encodePair (encodePair bStride (encodePair bH bTwoNPlus1)) rW)

private theorem isPolyTimeFn_initWitnessMap (μ : MicroTM) {fS fH fBase frW : List Bool → List Bool}
    (hS : IsPolyTimeFn fS) (hH : IsPolyTimeFn fH) (hBase : IsPolyTimeFn fBase) (hrW : IsPolyTimeFn frW) :
    IsPolyTimeFn (fun x => initWitnessMap μ (fS x) (fH x) (fBase x) (frW x)) := by
  have henv := (hS.pair (hH.pair hBase)).pair hrW
  have hS' := IsPolyTimeFn.id.pairFst_of.pairFst_of
  have hH' := IsPolyTimeFn.id.pairFst_of.pairSnd_of.pairFst_of
  have hBase' := IsPolyTimeFn.id.pairFst_of.pairSnd_of.pairSnd_of
  have hpos := hBase'.natAdd IsPolyTimeFn.id.pairSnd_of
  have hc0 := IsPolyTimeFn.cellVarBits μ hS' hH' (IsPolyTimeFn.const (natToBits 0))
    (IsPolyTimeFn.const (natToBits μ.inIdx.val)) hpos (IsPolyTimeFn.const (natToBits 0))
  have hc1 := IsPolyTimeFn.cellVarBits μ hS' hH' (IsPolyTimeFn.const (natToBits 0))
    (IsPolyTimeFn.const (natToBits μ.inIdx.val)) hpos (IsPolyTimeFn.const (natToBits 1))
  have hc2 := IsPolyTimeFn.cellVarBits μ hS' hH' (IsPolyTimeFn.const (natToBits 0))
    (IsPolyTimeFn.const (natToBits μ.inIdx.val)) hpos (IsPolyTimeFn.const (natToBits 2))
  exact henv.comp (IsPolyTimeFn.listMapWithEnv (hc0.encTriBits hc1 hc2))

private theorem initWitnessMap_eq (μ : MicroTM) (W T' : ℕ) (x : List Bool) :
    initWitnessMap μ (natToBits (clStride μ (clHeight x.length W T')))
        (natToBits (clHeight x.length W T'))
        (natToBits (2 * x.length + 1))
        (encodeList ((List.range W).map natToBits)) =
      encodeList ((initWitnessClauses μ W T' x).map encodeSATClause) := by
  let H := clHeight x.length W T'
  let stride := clStride μ H
  dsimp [initWitnessMap]
  rw [listMapWithEnv_encodeList_congr _ (fun bI =>
    let pos := 2 * x.length + 1 + bitsToNat bI
    encodeNAEClauseBits
      ((cellVarNat μ H stride 0 μ.inIdx.val pos 0, true),
       (cellVarNat μ H stride 0 μ.inIdx.val pos 1, true),
       (cellVarNat μ H stride 0 μ.inIdx.val pos 2, true)))]
  · simp only [initWitnessClauses, List.map_map, Function.comp_def]
    congr 1
    apply List.map_congr_left
    intro i hi
    rw [List.mem_range] at hi
    have hposH : 2 * x.length + 1 + i < H := by dsimp [H, clHeight]; omega
    have hnSym := μ.hnSym
    simp only [encodeSATClause, tri3, posLit, encodeNAEClauseBits, encodeNAELitBits, bitsToNat_natToBits]
    rw [cellVarFin_val μ (clHeight x.length W T') T' 0 μ.inIdx.val _ 0 (Nat.zero_le T') μ.inIdx.isLt hposH (by omega),
      cellVarFin_val μ (clHeight x.length W T') T' 0 μ.inIdx.val _ 1 (Nat.zero_le T') μ.inIdx.isLt hposH (by omega),
      cellVarFin_val μ (clHeight x.length W T') T' 0 μ.inIdx.val _ 2 (Nat.zero_le T') μ.inIdx.isLt hposH (by omega)]
  · intro bI hbI
    simp only [List.mem_map, List.mem_range] at hbI
    rcases hbI with ⟨i, _, rfl⟩
    simp only [pairFst_encodePair, pairSnd_encodePair, bitsToNat_natToBits,
      cellVarBits_natToBits, encTriBits, encClauseBits, encLitBits,
      encodeNAEClauseBits, encodeNAELitBits]
    rfl

-- Group 2d: initWitnessContigMap
private noncomputable def initWitnessContigMap (μ : MicroTM) (bStride bH bTwoNPlus1 rWMinus1 : List Bool) :
    List Bool :=
  listMapWithEnv
    (fun q =>
      encImpBits
        (cellVarBits μ (pairFst (pairFst q)) (pairFst (pairSnd (pairFst q)))
          (natToBits 0) (natToBits μ.inIdx.val)
          (natAdd (pairSnd (pairSnd (pairFst q))) (pairSnd q)) (natToBits 0))
        (cellVarBits μ (pairFst (pairFst q)) (pairFst (pairSnd (pairFst q)))
          (natToBits 0) (natToBits μ.inIdx.val)
          (natAdd (natAdd (pairSnd (pairSnd (pairFst q))) (pairSnd q)) (natToBits 1)) (natToBits 0)))
    (encodePair (encodePair bStride (encodePair bH bTwoNPlus1)) rWMinus1)

private theorem isPolyTimeFn_initWitnessContigMap (μ : MicroTM) {fS fH fBase frW1 : List Bool → List Bool}
    (hS : IsPolyTimeFn fS) (hH : IsPolyTimeFn fH) (hBase : IsPolyTimeFn fBase) (hrW1 : IsPolyTimeFn frW1) :
    IsPolyTimeFn (fun x => initWitnessContigMap μ (fS x) (fH x) (fBase x) (frW1 x)) := by
  have henv := (hS.pair (hH.pair hBase)).pair hrW1
  have hS' := IsPolyTimeFn.id.pairFst_of.pairFst_of
  have hH' := IsPolyTimeFn.id.pairFst_of.pairSnd_of.pairFst_of
  have hBase' := IsPolyTimeFn.id.pairFst_of.pairSnd_of.pairSnd_of
  have hpos := hBase'.natAdd IsPolyTimeFn.id.pairSnd_of
  have hpos1 := hpos.natAdd (IsPolyTimeFn.const (natToBits 1))
  have hc0 := IsPolyTimeFn.cellVarBits μ hS' hH' (IsPolyTimeFn.const (natToBits 0))
    (IsPolyTimeFn.const (natToBits μ.inIdx.val)) hpos (IsPolyTimeFn.const (natToBits 0))
  have hc1 := IsPolyTimeFn.cellVarBits μ hS' hH' (IsPolyTimeFn.const (natToBits 0))
    (IsPolyTimeFn.const (natToBits μ.inIdx.val)) hpos1 (IsPolyTimeFn.const (natToBits 0))
  exact henv.comp (IsPolyTimeFn.listMapWithEnv (hc0.encImpBits hc1))

private theorem initWitnessContigMap_eq (μ : MicroTM) (W T' : ℕ) (x : List Bool) :
    initWitnessContigMap μ (natToBits (clStride μ (clHeight x.length W T')))
        (natToBits (clHeight x.length W T'))
        (natToBits (2 * x.length + 1))
        (encodeList ((List.range (W - 1)).map natToBits)) =
      encodeList ((initWitnessContigClauses μ W T' x).map encodeSATClause) := by
  let H := clHeight x.length W T'
  let stride := clStride μ H
  dsimp [initWitnessContigMap]
  rw [listMapWithEnv_encodeList_congr _ (fun bI =>
    let pos := 2 * x.length + 1 + bitsToNat bI
    encodeNAEClauseBits
      ((cellVarNat μ H stride 0 μ.inIdx.val pos 0, false),
       (cellVarNat μ H stride 0 μ.inIdx.val (pos + 1) 0, true),
       (cellVarNat μ H stride 0 μ.inIdx.val (pos + 1) 0, true)))]
  · simp only [initWitnessContigClauses, List.map_map, Function.comp_def]
    congr 1
    apply List.map_congr_left
    intro i hi
    rw [List.mem_range] at hi
    have hposH : 2 * x.length + 1 + i < H := by dsimp [H, clHeight]; omega
    have hpos1H : 2 * x.length + 1 + i + 1 < H := by dsimp [H, clHeight]; omega
    have hnSym := μ.hnSym
    simp only [encodeSATClause, imp3, negLit, posLit, encodeNAEClauseBits, encodeNAELitBits, bitsToNat_natToBits]
    rw [cellVarFin_val μ (clHeight x.length W T') T' 0 μ.inIdx.val _ 0 (Nat.zero_le T') μ.inIdx.isLt hposH (by omega),
      cellVarFin_val μ (clHeight x.length W T') T' 0 μ.inIdx.val _ 0 (Nat.zero_le T') μ.inIdx.isLt hpos1H (by omega)]
  · intro bI hbI
    simp only [List.mem_map, List.mem_range] at hbI
    rcases hbI with ⟨i, _, rfl⟩
    simp only [pairFst_encodePair, pairSnd_encodePair, bitsToNat_natToBits,
      cellVarBits_natToBits, encImpBits, encClauseBits, encLitBits,
      encodeNAEClauseBits, encodeNAELitBits]
    rfl

-- Group 2e: initTailMap
private noncomputable def initTailMap (μ : MicroTM) (bStride bH bBase rT'Plus2 : List Bool) :
    List Bool :=
  listMapWithEnv
    (fun q =>
      encUnitBits
        (cellVarBits μ (pairFst (pairFst q)) (pairFst (pairSnd (pairFst q)))
          (natToBits 0) (natToBits μ.inIdx.val)
          (natAdd (pairSnd (pairSnd (pairFst q))) (pairSnd q)) (natToBits 0)))
    (encodePair (encodePair bStride (encodePair bH bBase)) rT'Plus2)

private theorem isPolyTimeFn_initTailMap (μ : MicroTM) {fS fH fBase frT2 : List Bool → List Bool}
    (hS : IsPolyTimeFn fS) (hH : IsPolyTimeFn fH) (hBase : IsPolyTimeFn fBase) (hrT2 : IsPolyTimeFn frT2) :
    IsPolyTimeFn (fun x => initTailMap μ (fS x) (fH x) (fBase x) (frT2 x)) := by
  have henv := (hS.pair (hH.pair hBase)).pair hrT2
  have hS' := IsPolyTimeFn.id.pairFst_of.pairFst_of
  have hH' := IsPolyTimeFn.id.pairFst_of.pairSnd_of.pairFst_of
  have hBase' := IsPolyTimeFn.id.pairFst_of.pairSnd_of.pairSnd_of
  have hpos := hBase'.natAdd IsPolyTimeFn.id.pairSnd_of
  have hc0 := IsPolyTimeFn.cellVarBits μ hS' hH' (IsPolyTimeFn.const (natToBits 0))
    (IsPolyTimeFn.const (natToBits μ.inIdx.val)) hpos (IsPolyTimeFn.const (natToBits 0))
  exact henv.comp (IsPolyTimeFn.listMapWithEnv hc0.encUnitBits)

private theorem initTailMap_eq (μ : MicroTM) (W T' : ℕ) (x : List Bool) :
    initTailMap μ (natToBits (clStride μ (clHeight x.length W T')))
        (natToBits (clHeight x.length W T'))
        (natToBits (2 * x.length + 1 + W))
        (encodeList ((List.range (T' + 2)).map natToBits)) =
      encodeList ((initTailClauses μ W T' x).map encodeSATClause) := by
  let H := clHeight x.length W T'
  let stride := clStride μ H
  dsimp [initTailMap]
  rw [listMapWithEnv_encodeList_congr _ (fun bD =>
    let pos := 2 * x.length + 1 + W + bitsToNat bD
    encodeNAEClauseBits
      ((cellVarNat μ H stride 0 μ.inIdx.val pos 0, true),
       (cellVarNat μ H stride 0 μ.inIdx.val pos 0, true),
       (cellVarNat μ H stride 0 μ.inIdx.val pos 0, true)))]
  · simp only [initTailClauses, List.map_map, Function.comp_def]
    congr 1
    apply List.map_congr_left
    intro d hd
    rw [List.mem_range] at hd
    have hposH : 2 * x.length + 1 + W + d < H := by dsimp [H, clHeight]; omega
    have hnSym := μ.hnSym
    simp only [encodeSATClause, unit3, posLit, encodeNAEClauseBits, encodeNAELitBits, bitsToNat_natToBits]
    rw [cellVarFin_val μ (clHeight x.length W T') T' 0 μ.inIdx.val _ 0 (Nat.zero_le T') μ.inIdx.isLt hposH (by omega)]
  · intro bD hbD
    simp only [List.mem_map, List.mem_range] at hbD
    rcases hbD with ⟨d, _, rfl⟩
    simp only [pairFst_encodePair, pairSnd_encodePair, bitsToNat_natToBits,
      cellVarBits_natToBits, encUnitBits, encClauseBits, encLitBits,
      encodeNAEClauseBits, encodeNAELitBits]
    rfl

-- Group 2f: initOtherStkMap
private noncomputable def initOtherStkInner (μ : MicroTM) (q : List Bool) : List Bool :=
  let stksBits := encodeList ((otherStacksList μ).map natToBits)
  listMapWithEnv
    (fun r =>
      encUnitBits
        (cellVarBits μ
          (pairFst (pairFst r))
          (pairFst (pairSnd (pairFst r)))
          (natToBits 0)
          (pairSnd r)
          (pairSnd (pairSnd (pairFst r)))
          (natToBits 0)))
    (encodePair
      (encodePair (pairFst (pairFst q)) (encodePair (pairSnd (pairFst q)) (pairSnd q)))
      stksBits)

private theorem isPolyTimeFn_initOtherStkInner (μ : MicroTM) : IsPolyTimeFn (initOtherStkInner μ) := by
  let stksBits := encodeList ((otherStacksList μ).map natToBits)
  have hS := IsPolyTimeFn.id.pairFst_of.pairFst_of
  have hH := IsPolyTimeFn.id.pairFst_of.pairSnd_of.pairFst_of
  have hP := IsPolyTimeFn.id.pairFst_of.pairSnd_of.pairSnd_of
  have hbody := (IsPolyTimeFn.cellVarBits μ hS hH (IsPolyTimeFn.const (natToBits 0))
    IsPolyTimeFn.id.pairSnd_of hP (IsPolyTimeFn.const (natToBits 0))).encUnitBits
  have henv := (IsPolyTimeFn.id.pairFst_of.pairFst_of).pair
    ((IsPolyTimeFn.id.pairFst_of.pairSnd_of).pair IsPolyTimeFn.id.pairSnd_of)
  exact (henv.pair (IsPolyTimeFn.const stksBits)).comp (IsPolyTimeFn.listMapWithEnv hbody)

private noncomputable def initOtherStkMap (μ : MicroTM) (bStride bH rH : List Bool) : List Bool :=
  listFlatMapWithEnv (initOtherStkInner μ) (encodePair (encodePair bStride bH) rH)

private theorem isPolyTimeFn_initOtherStkMap (μ : MicroTM) {fS fH frH : List Bool → List Bool}
    (hS : IsPolyTimeFn fS) (hH : IsPolyTimeFn fH) (hrH : IsPolyTimeFn frH) :
    IsPolyTimeFn (fun x => initOtherStkMap μ (fS x) (fH x) (frH x)) :=
  ((hS.pair hH).pair hrH).comp (IsPolyTimeFn.listFlatMapWithEnv (isPolyTimeFn_initOtherStkInner μ))

private theorem initOtherStkMap_eq (μ : MicroTM) (W T' : ℕ) (x : List Bool) :
    initOtherStkMap μ (natToBits (clStride μ (clHeight x.length W T')))
        (natToBits (clHeight x.length W T'))
        (encodeList ((List.range (clHeight x.length W T')).map natToBits)) =
      encodeList ((initOtherStkClauses μ W T' x).map encodeSATClause) := by
  let H := clHeight x.length W T'
  let stride := clStride μ H
  dsimp [initOtherStkMap]
  rw [listFlatMapWithEnv_encodeList_congr _ (fun bPos =>
    (otherStacksList μ).map fun k =>
      encodeNAEClauseBits
        ((cellVarNat μ H stride 0 k (bitsToNat bPos) 0, true),
         (cellVarNat μ H stride 0 k (bitsToNat bPos) 0, true),
         (cellVarNat μ H stride 0 k (bitsToNat bPos) 0, true)))]
  · simp only [initOtherStkClauses, List.map_flatMap, List.flatMap_map, List.map_map, Function.comp_def]
    congr 1
    dsimp only [H]
    apply list_flatMap_congr_left
    intro pos hpos
    rw [List.mem_range] at hpos
    apply List.map_congr_left
    intro k hk
    rw [mem_otherStacksList_iff] at hk
    have hnSym := μ.hnSym
    simp only [encodeSATClause, unit3, posLit, encodeNAEClauseBits, encodeNAELitBits, bitsToNat_natToBits]
    rw [cellVarFin_val μ (clHeight x.length W T') T' 0 k pos 0 (Nat.zero_le T') hk.1 hpos (by omega)]
  · intro bPos hbPos
    simp only [List.mem_map, List.mem_range] at hbPos
    rcases hbPos with ⟨pos, _, rfl⟩
    dsimp [initOtherStkInner]
    simp only [pairFst_encodePair, pairSnd_encodePair]
    rw [listMapWithEnv_encodeList_congr _ (fun bK =>
      encodeNAEClauseBits
        ((cellVarNat μ H stride 0 (bitsToNat bK) pos 0, true),
         (cellVarNat μ H stride 0 (bitsToNat bK) pos 0, true),
         (cellVarNat μ H stride 0 (bitsToNat bK) pos 0, true)))]
    · simp only [List.map_map, Function.comp_def]
      congr 1
      apply List.map_congr_left
      intro k _
      simp [bitsToNat_natToBits]
    · intro bK hbK
      simp only [List.mem_map] at hbK
      rcases hbK with ⟨k, _, rfl⟩
      simp only [pairFst_encodePair, pairSnd_encodePair, cellVarBits_natToBits,
        encUnitBits, encClauseBits, encLitBits, encodeNAEClauseBits, encodeNAELitBits,
        bitsToNat_natToBits]
      rfl

-- Group 3a: transStateNoReadMap
private noncomputable def transStateNoReadStep (μ : MicroTM) (q : List Bool) : List Bool :=
  let tbl := encodeList ((noReadTransList μ).map fun p => encodePair (natToBits p.1) (natToBits p.2))
  listMapWithEnv
    (fun r =>
      encImpBits
        (stVarBits (pairFst (pairFst r)) (pairSnd (pairFst r)) (pairFst (pairSnd r)))
        (stVarBits (pairFst (pairFst r)) (natAdd (pairSnd (pairFst r)) (natToBits 1)) (pairSnd (pairSnd r))))
    (encodePair (encodePair (pairFst q) (pairSnd q)) tbl)

private theorem isPolyTimeFn_transStateNoReadStep (μ : MicroTM) :
    IsPolyTimeFn (transStateNoReadStep μ) := by
  let tbl := encodeList ((noReadTransList μ).map fun p => encodePair (natToBits p.1) (natToBits p.2))
  have hS := IsPolyTimeFn.id.pairFst_of.pairFst_of
  have hT := IsPolyTimeFn.id.pairFst_of.pairSnd_of
  have hT1 := hT.natAdd (IsPolyTimeFn.const (natToBits 1))
  have hbody := (IsPolyTimeFn.stVarBits hS hT IsPolyTimeFn.id.pairSnd_of.pairFst_of).encImpBits
    (IsPolyTimeFn.stVarBits hS hT1 IsPolyTimeFn.id.pairSnd_of.pairSnd_of)
  exact ((IsPolyTimeFn.fst.pair IsPolyTimeFn.snd).pair (IsPolyTimeFn.const tbl)).comp
    (IsPolyTimeFn.listMapWithEnv hbody)

private noncomputable def transStateNoReadMap (μ : MicroTM) (bStride rT' : List Bool) : List Bool :=
  listFlatMapWithEnv (transStateNoReadStep μ) (encodePair bStride rT')

private theorem isPolyTimeFn_transStateNoReadMap (μ : MicroTM) {fS frT : List Bool → List Bool}
    (hS : IsPolyTimeFn fS) (hrT : IsPolyTimeFn frT) :
    IsPolyTimeFn (fun x => transStateNoReadMap μ (fS x) (frT x)) :=
  (hS.pair hrT).comp (IsPolyTimeFn.listFlatMapWithEnv (isPolyTimeFn_transStateNoReadStep μ))

private theorem transStateNoReadMap_eq (μ : MicroTM) (W T' : ℕ) (x : List Bool) :
    transStateNoReadMap μ (natToBits (clStride μ (clHeight x.length W T')))
        (encodeList ((List.range T').map natToBits)) =
      encodeList ((transStateNoReadClauses μ W T' x).map encodeSATClause) := by
  let H := clHeight x.length W T'
  let stride := clStride μ H
  dsimp [transStateNoReadMap]
  rw [listFlatMapWithEnv_encodeList_congr _ (fun bt =>
    (noReadTransList μ).map fun p =>
      encodeNAEClauseBits
        ((stVarNat stride (bitsToNat bt) p.1, false),
         (stVarNat stride (bitsToNat bt + 1) p.2, true),
         (stVarNat stride (bitsToNat bt + 1) p.2, true)))]
  · simp only [transStateNoReadClauses, List.map_flatMap, List.flatMap_map, List.map_map, Function.comp_def]
    congr 1
    apply list_flatMap_congr_left
    intro t ht
    rw [List.mem_range] at ht
    apply List.map_congr_left
    intro p hp
    rw [mem_noReadTransList_iff] at hp
    rcases hp with ⟨hq, _, hp2⟩
    simp only [encodeSATClause, imp3, negLit, posLit, encodeNAEClauseBits, encodeNAELitBits, bitsToNat_natToBits]
    rw [stVarFin_val μ (clHeight x.length W T') T' t p.1 (by omega) hq,
      stVarFin_val μ (clHeight x.length W T') T' (t + 1) p.2 (by omega)
        (by rw [hp2]; exact (μ.nextStateNoRead ⟨p.1, hq⟩).isLt)]
  · intro bt hbt
    simp only [List.mem_map, List.mem_range] at hbt
    rcases hbt with ⟨t, _, rfl⟩
    dsimp [transStateNoReadStep]
    simp only [pairFst_encodePair, pairSnd_encodePair]
    rw [listMapWithEnv_encodeList_congr _ (fun bp =>
      encodeNAEClauseBits
        ((stVarNat stride t (bitsToNat (pairFst bp)), false),
         (stVarNat stride (t + 1) (bitsToNat (pairSnd bp)), true),
         (stVarNat stride (t + 1) (bitsToNat (pairSnd bp)), true)))]
    · simp only [List.map_map, Function.comp_def]
      congr 1
      apply List.map_congr_left
      intro p _
      simp [bitsToNat_natToBits]
    · intro bp hbp
      simp only [List.mem_map] at hbp
      rcases hbp with ⟨p, _, rfl⟩
      simp only [pairFst_encodePair, pairSnd_encodePair, bitsToNat_natToBits,
        stVarBits_natToBits, encImpBits, encClauseBits, encLitBits,
        encodeNAEClauseBits, encodeNAELitBits]
      rfl

-- Group 3b: transStateReadMap
private noncomputable def transStateReadStep (μ : MicroTM) (q : List Bool) : List Bool :=
  let tbl := encodeList ((readTransList μ).map fun p =>
    encodePair (natToBits p.1) (encodePair (natToBits p.2.1) (encodePair (natToBits p.2.2.1) (natToBits p.2.2.2))))
  listMapWithEnv
    (fun r =>
      encImp2Bits
        (stVarBits
          (pairFst (pairFst r))
          (pairSnd (pairSnd (pairFst r)))
          (pairFst (pairSnd r)))
        (cellVarBits μ
          (pairFst (pairFst r))
          (pairFst (pairSnd (pairFst r)))
          (pairSnd (pairSnd (pairFst r)))
          (pairFst (pairSnd (pairSnd r)))
          (natToBits 0)
          (pairFst (pairSnd (pairSnd (pairSnd r)))))
        (stVarBits
          (pairFst (pairFst r))
          (natAdd (pairSnd (pairSnd (pairFst r))) (natToBits 1))
          (pairSnd (pairSnd (pairSnd (pairSnd r))))))
    (encodePair
      (encodePair (pairFst (pairFst q)) (encodePair (pairSnd (pairFst q)) (pairSnd q)))
      tbl)

private theorem isPolyTimeFn_transStateReadStep (μ : MicroTM) :
    IsPolyTimeFn (transStateReadStep μ) := by
  let tbl := encodeList ((readTransList μ).map fun p =>
    encodePair (natToBits p.1) (encodePair (natToBits p.2.1) (encodePair (natToBits p.2.2.1) (natToBits p.2.2.2))))
  have hS := IsPolyTimeFn.id.pairFst_of.pairFst_of
  have hH := IsPolyTimeFn.id.pairFst_of.pairSnd_of.pairFst_of
  have hT := IsPolyTimeFn.id.pairFst_of.pairSnd_of.pairSnd_of
  have hT1 := hT.natAdd (IsPolyTimeFn.const (natToBits 1))
  have hQ := IsPolyTimeFn.id.pairSnd_of.pairFst_of
  have hRk := IsPolyTimeFn.id.pairSnd_of.pairSnd_of.pairFst_of
  have hSym := IsPolyTimeFn.id.pairSnd_of.pairSnd_of.pairSnd_of.pairFst_of
  have hQ' := IsPolyTimeFn.id.pairSnd_of.pairSnd_of.pairSnd_of.pairSnd_of
  have hbody := (IsPolyTimeFn.stVarBits hS hT hQ).encImp2Bits
    (IsPolyTimeFn.cellVarBits μ hS hH hT hRk (IsPolyTimeFn.const (natToBits 0)) hSym)
    (IsPolyTimeFn.stVarBits hS hT1 hQ')
  have henv := (IsPolyTimeFn.id.pairFst_of.pairFst_of).pair
    ((IsPolyTimeFn.id.pairFst_of.pairSnd_of).pair IsPolyTimeFn.id.pairSnd_of)
  exact (henv.pair (IsPolyTimeFn.const tbl)).comp (IsPolyTimeFn.listMapWithEnv hbody)

private noncomputable def transStateReadMap (μ : MicroTM) (bStride bH rT' : List Bool) : List Bool :=
  listFlatMapWithEnv (transStateReadStep μ) (encodePair (encodePair bStride bH) rT')

private theorem isPolyTimeFn_transStateReadMap (μ : MicroTM) {fS fH frT : List Bool → List Bool}
    (hS : IsPolyTimeFn fS) (hH : IsPolyTimeFn fH) (hrT : IsPolyTimeFn frT) :
    IsPolyTimeFn (fun x => transStateReadMap μ (fS x) (fH x) (frT x)) :=
  ((hS.pair hH).pair hrT).comp (IsPolyTimeFn.listFlatMapWithEnv (isPolyTimeFn_transStateReadStep μ))

private theorem transStateReadMap_eq (μ : MicroTM) (W T' : ℕ) (x : List Bool) :
    transStateReadMap μ (natToBits (clStride μ (clHeight x.length W T')))
        (natToBits (clHeight x.length W T'))
        (encodeList ((List.range T').map natToBits)) =
      encodeList ((transStateReadClauses μ W T' x).map encodeSATClause) := by
  let H := clHeight x.length W T'
  let stride := clStride μ H
  have h0H : 0 < H := by dsimp [H, clHeight]; omega
  dsimp [transStateReadMap]
  rw [listFlatMapWithEnv_encodeList_congr _ (fun bt =>
    (readTransList μ).map fun p =>
      encodeNAEClauseBits
        ((stVarNat stride (bitsToNat bt) p.1, false),
         (cellVarNat μ H stride (bitsToNat bt) p.2.1 0 p.2.2.1, false),
         (stVarNat stride (bitsToNat bt + 1) p.2.2.2, true)))]
  · simp only [transStateReadClauses, List.map_flatMap, List.flatMap_map, List.map_map, Function.comp_def]
    congr 1
    apply list_flatMap_congr_left
    intro t ht
    rw [List.mem_range] at ht
    apply List.map_congr_left
    intro p hp
    rw [mem_readTransList_iff] at hp
    rcases hp with ⟨hq, hrk, hs, _, hp2⟩
    simp only [encodeSATClause, imp2_3, negLit, posLit, encodeNAEClauseBits, encodeNAELitBits, bitsToNat_natToBits]
    rw [stVarFin_val μ (clHeight x.length W T') T' t p.1 (by omega) hq,
      cellVarFin_val μ (clHeight x.length W T') T' t p.2.1 0 p.2.2.1 (by omega) hrk h0H hs,
      stVarFin_val μ (clHeight x.length W T') T' (t + 1) p.2.2.2 (by omega)
        (by rw [hp2]; exact (μ.nextStateRead ⟨p.1, hq⟩ ⟨p.2.2.1, hs⟩).isLt)]
  · intro bt hbt
    simp only [List.mem_map, List.mem_range] at hbt
    rcases hbt with ⟨t, _, rfl⟩
    dsimp [transStateReadStep]
    simp only [pairFst_encodePair, pairSnd_encodePair]
    rw [listMapWithEnv_encodeList_congr _ (fun bp =>
      encodeNAEClauseBits
        ((stVarNat stride t (bitsToNat (pairFst bp)), false),
         (cellVarNat μ H stride t (bitsToNat (pairFst (pairSnd bp))) 0
           (bitsToNat (pairFst (pairSnd (pairSnd bp)))), false),
         (stVarNat stride (t + 1) (bitsToNat (pairSnd (pairSnd (pairSnd bp)))), true)))]
    · simp only [List.map_map, Function.comp_def]
      congr 1
      apply List.map_congr_left
      intro p _
      simp [bitsToNat_natToBits]
    · intro bp hbp
      simp only [List.mem_map] at hbp
      rcases hbp with ⟨p, _, rfl⟩
      simp only [pairFst_encodePair, pairSnd_encodePair, bitsToNat_natToBits,
        stVarBits_natToBits, cellVarBits_natToBits, encImp2Bits, encClauseBits, encLitBits,
        encodeNAEClauseBits, encodeNAELitBits]
      rfl

-- Group 3c: transPushZeroMap
private noncomputable def transPushZeroStep (μ : MicroTM) (q : List Bool) : List Bool :=
  let tbl := encodeList ((pushZeroList μ).map fun p =>
    encodePair (natToBits p.1) (encodePair (natToBits p.2.1) (natToBits p.2.2)))
  listMapWithEnv
    (fun r =>
      encImpBits
        (stVarBits (pairFst (pairFst r)) (pairSnd (pairSnd (pairFst r))) (pairFst (pairSnd r)))
        (cellVarBits μ
          (pairFst (pairFst r))
          (pairFst (pairSnd (pairFst r)))
          (natAdd (pairSnd (pairSnd (pairFst r))) (natToBits 1))
          (pairFst (pairSnd (pairSnd r)))
          (natToBits 0)
          (pairSnd (pairSnd (pairSnd r)))))
    (encodePair
      (encodePair (pairFst (pairFst q)) (encodePair (pairSnd (pairFst q)) (pairSnd q)))
      tbl)

private theorem isPolyTimeFn_transPushZeroStep (μ : MicroTM) :
    IsPolyTimeFn (transPushZeroStep μ) := by
  let tbl := encodeList ((pushZeroList μ).map fun p =>
    encodePair (natToBits p.1) (encodePair (natToBits p.2.1) (natToBits p.2.2)))
  have hS := IsPolyTimeFn.id.pairFst_of.pairFst_of
  have hH := IsPolyTimeFn.id.pairFst_of.pairSnd_of.pairFst_of
  have hT := IsPolyTimeFn.id.pairFst_of.pairSnd_of.pairSnd_of
  have hT1 := hT.natAdd (IsPolyTimeFn.const (natToBits 1))
  have hQ := IsPolyTimeFn.id.pairSnd_of.pairFst_of
  have hK := IsPolyTimeFn.id.pairSnd_of.pairSnd_of.pairFst_of
  have hSym := IsPolyTimeFn.id.pairSnd_of.pairSnd_of.pairSnd_of
  have hbody := (IsPolyTimeFn.stVarBits hS hT hQ).encImpBits
    (IsPolyTimeFn.cellVarBits μ hS hH hT1 hK (IsPolyTimeFn.const (natToBits 0)) hSym)
  have henv := (IsPolyTimeFn.id.pairFst_of.pairFst_of).pair
    ((IsPolyTimeFn.id.pairFst_of.pairSnd_of).pair IsPolyTimeFn.id.pairSnd_of)
  exact (henv.pair (IsPolyTimeFn.const tbl)).comp (IsPolyTimeFn.listMapWithEnv hbody)

private noncomputable def transPushZeroMap (μ : MicroTM) (bStride bH rT' : List Bool) : List Bool :=
  listFlatMapWithEnv (transPushZeroStep μ) (encodePair (encodePair bStride bH) rT')

private theorem isPolyTimeFn_transPushZeroMap (μ : MicroTM) {fS fH frT : List Bool → List Bool}
    (hS : IsPolyTimeFn fS) (hH : IsPolyTimeFn fH) (hrT : IsPolyTimeFn frT) :
    IsPolyTimeFn (fun x => transPushZeroMap μ (fS x) (fH x) (frT x)) :=
  ((hS.pair hH).pair hrT).comp (IsPolyTimeFn.listFlatMapWithEnv (isPolyTimeFn_transPushZeroStep μ))

private theorem transPushZeroMap_eq (μ : MicroTM) (W T' : ℕ) (x : List Bool) :
    transPushZeroMap μ (natToBits (clStride μ (clHeight x.length W T')))
        (natToBits (clHeight x.length W T'))
        (encodeList ((List.range T').map natToBits)) =
      encodeList ((transPushZeroClauses μ W T' x).map encodeSATClause) := by
  let H := clHeight x.length W T'
  let stride := clStride μ H
  have h0H : 0 < H := by dsimp [H, clHeight]; omega
  dsimp [transPushZeroMap]
  rw [listFlatMapWithEnv_encodeList_congr _ (fun bt =>
    (pushZeroList μ).map fun p =>
      encodeNAEClauseBits
        ((stVarNat stride (bitsToNat bt) p.1, false),
         (cellVarNat μ H stride (bitsToNat bt + 1) p.2.1 0 p.2.2, true),
         (cellVarNat μ H stride (bitsToNat bt + 1) p.2.1 0 p.2.2, true)))]
  · simp only [transPushZeroClauses, List.map_flatMap, List.flatMap_map, List.map_map, Function.comp_def]
    congr 1
    apply list_flatMap_congr_left
    intro t ht
    rw [List.mem_range] at ht
    apply List.map_congr_left
    intro p hp
    rw [mem_pushZeroList_iff] at hp
    rcases hp with ⟨hq, hk, hs, _⟩
    simp only [encodeSATClause, imp3, negLit, posLit, encodeNAEClauseBits, encodeNAELitBits, bitsToNat_natToBits]
    rw [stVarFin_val μ (clHeight x.length W T') T' t p.1 (by omega) hq,
      cellVarFin_val μ (clHeight x.length W T') T' (t + 1) p.2.1 0 p.2.2 (by omega) hk h0H hs]
  · intro bt hbt
    simp only [List.mem_map, List.mem_range] at hbt
    rcases hbt with ⟨t, _, rfl⟩
    dsimp [transPushZeroStep]
    simp only [pairFst_encodePair, pairSnd_encodePair]
    rw [listMapWithEnv_encodeList_congr _ (fun bp =>
      encodeNAEClauseBits
        ((stVarNat stride t (bitsToNat (pairFst bp)), false),
         (cellVarNat μ H stride (t + 1) (bitsToNat (pairFst (pairSnd bp))) 0
           (bitsToNat (pairSnd (pairSnd bp))), true),
         (cellVarNat μ H stride (t + 1) (bitsToNat (pairFst (pairSnd bp))) 0
           (bitsToNat (pairSnd (pairSnd bp))), true)))]
    · simp only [List.map_map, Function.comp_def]
      congr 1
      apply List.map_congr_left
      intro p _
      simp [bitsToNat_natToBits]
    · intro bp hbp
      simp only [List.mem_map] at hbp
      rcases hbp with ⟨p, _, rfl⟩
      simp only [pairFst_encodePair, pairSnd_encodePair, bitsToNat_natToBits,
        stVarBits_natToBits, cellVarBits_natToBits, encImpBits, encClauseBits, encLitBits,
        encodeNAEClauseBits, encodeNAELitBits]
      rfl

-- Group 3d: transPopTopMap
private noncomputable def transPopTopStep (μ : MicroTM) (q : List Bool) : List Bool :=
  let tbl := encodeList ((popTopList μ).map fun p => encodePair (natToBits p.1) (natToBits p.2))
  listMapWithEnv
    (fun r =>
      encImpBits
        (stVarBits
          (pairFst (pairFst r))
          (pairSnd (pairSnd (pairSnd (pairFst r))))
          (pairFst (pairSnd r)))
        (cellVarBits μ
          (pairFst (pairFst r))
          (pairFst (pairSnd (pairFst r)))
          (natAdd (pairSnd (pairSnd (pairSnd (pairFst r)))) (natToBits 1))
          (pairSnd (pairSnd r))
          (pairFst (pairSnd (pairSnd (pairFst r))))
          (natToBits 0)))
    (encodePair
      (encodePair (pairFst (pairFst q))
        (encodePair (pairFst (pairSnd (pairFst q)))
          (encodePair (pairSnd (pairSnd (pairFst q))) (pairSnd q))))
      tbl)

private theorem isPolyTimeFn_transPopTopStep (μ : MicroTM) :
    IsPolyTimeFn (transPopTopStep μ) := by
  let tbl := encodeList ((popTopList μ).map fun p => encodePair (natToBits p.1) (natToBits p.2))
  have hS := IsPolyTimeFn.id.pairFst_of.pairFst_of
  have hH := IsPolyTimeFn.id.pairFst_of.pairSnd_of.pairFst_of
  have hHm1 := IsPolyTimeFn.id.pairFst_of.pairSnd_of.pairSnd_of.pairFst_of
  have hT := IsPolyTimeFn.id.pairFst_of.pairSnd_of.pairSnd_of.pairSnd_of
  have hT1 := hT.natAdd (IsPolyTimeFn.const (natToBits 1))
  have hQ := IsPolyTimeFn.id.pairSnd_of.pairFst_of
  have hK := IsPolyTimeFn.id.pairSnd_of.pairSnd_of
  have hbody := (IsPolyTimeFn.stVarBits hS hT hQ).encImpBits
    (IsPolyTimeFn.cellVarBits μ hS hH hT1 hK hHm1 (IsPolyTimeFn.const (natToBits 0)))
  have henv := (IsPolyTimeFn.id.pairFst_of.pairFst_of).pair
    ((IsPolyTimeFn.id.pairFst_of.pairSnd_of.pairFst_of).pair
      ((IsPolyTimeFn.id.pairFst_of.pairSnd_of.pairSnd_of).pair IsPolyTimeFn.id.pairSnd_of))
  exact (henv.pair (IsPolyTimeFn.const tbl)).comp (IsPolyTimeFn.listMapWithEnv hbody)

private noncomputable def transPopTopMap (μ : MicroTM) (bStride bH bHMinus1 rT' : List Bool) :
    List Bool :=
  listFlatMapWithEnv (transPopTopStep μ) (encodePair (encodePair bStride (encodePair bH bHMinus1)) rT')

private theorem isPolyTimeFn_transPopTopMap (μ : MicroTM) {fS fH fHm1 frT : List Bool → List Bool}
    (hS : IsPolyTimeFn fS) (hH : IsPolyTimeFn fH) (hHm1 : IsPolyTimeFn fHm1) (hrT : IsPolyTimeFn frT) :
    IsPolyTimeFn (fun x => transPopTopMap μ (fS x) (fH x) (fHm1 x) (frT x)) :=
  ((hS.pair (hH.pair hHm1)).pair hrT).comp
    (IsPolyTimeFn.listFlatMapWithEnv (isPolyTimeFn_transPopTopStep μ))

private theorem transPopTopMap_eq (μ : MicroTM) (W T' : ℕ) (x : List Bool) :
    transPopTopMap μ (natToBits (clStride μ (clHeight x.length W T')))
        (natToBits (clHeight x.length W T'))
        (natToBits (clHeight x.length W T' - 1))
        (encodeList ((List.range T').map natToBits)) =
      encodeList ((transPopTopClauses μ W T' x).map encodeSATClause) := by
  let H := clHeight x.length W T'
  let stride := clStride μ H
  have htopH : H - 1 < H := by dsimp [H, clHeight]; omega
  have hnSym := μ.hnSym
  dsimp [transPopTopMap]
  rw [listFlatMapWithEnv_encodeList_congr _ (fun bt =>
    (popTopList μ).map fun p =>
      encodeNAEClauseBits
        ((stVarNat stride (bitsToNat bt) p.1, false),
         (cellVarNat μ H stride (bitsToNat bt + 1) p.2 (H - 1) 0, true),
         (cellVarNat μ H stride (bitsToNat bt + 1) p.2 (H - 1) 0, true)))]
  · simp only [transPopTopClauses, List.map_flatMap, List.flatMap_map, List.map_map, Function.comp_def]
    congr 1
    apply list_flatMap_congr_left
    intro t ht
    rw [List.mem_range] at ht
    apply List.map_congr_left
    intro p hp
    rw [mem_popTopList_iff] at hp
    rcases hp with ⟨hq, hk, _⟩
    simp only [encodeSATClause, imp3, negLit, posLit, encodeNAEClauseBits, encodeNAELitBits, bitsToNat_natToBits]
    rw [stVarFin_val μ (clHeight x.length W T') T' t p.1 (by omega) hq,
      cellVarFin_val μ (clHeight x.length W T') T' (t + 1) p.2 (clHeight x.length W T' - 1) 0
        (by omega) hk htopH (by omega)]
  · intro bt hbt
    simp only [List.mem_map, List.mem_range] at hbt
    rcases hbt with ⟨t, _, rfl⟩
    dsimp [transPopTopStep]
    simp only [pairFst_encodePair, pairSnd_encodePair]
    rw [listMapWithEnv_encodeList_congr _ (fun bp =>
      encodeNAEClauseBits
        ((stVarNat stride t (bitsToNat (pairFst bp)), false),
         (cellVarNat μ H stride (t + 1) (bitsToNat (pairSnd bp)) (H - 1) 0, true),
         (cellVarNat μ H stride (t + 1) (bitsToNat (pairSnd bp)) (H - 1) 0, true)))]
    · simp only [List.map_map, Function.comp_def]
      congr 1
      apply List.map_congr_left
      intro p _
      simp [bitsToNat_natToBits]
    · intro bp hbp
      simp only [List.mem_map] at hbp
      rcases hbp with ⟨p, _, rfl⟩
      simp only [pairFst_encodePair, pairSnd_encodePair, bitsToNat_natToBits,
        stVarBits_natToBits, cellVarBits_natToBits, encImpBits, encClauseBits, encLitBits,
        encodeNAEClauseBits, encodeNAELitBits]
      rfl

-- Group 3e: transPushShiftMap
private noncomputable def transPushShiftInner (μ : MicroTM) (q : List Bool) : List Bool :=
  let tbl := encodeList ((pushShiftList μ).map fun p =>
    encodePair (natToBits p.1) (encodePair (natToBits p.2.1) (natToBits p.2.2)))
  listMapWithEnv
    (fun r =>
      encImp2Bits
        (stVarBits
          (pairFst (pairFst r))
          (pairFst (pairSnd (pairSnd (pairFst r))))
          (pairFst (pairSnd r)))
        (cellVarBits μ
          (pairFst (pairFst r))
          (pairFst (pairSnd (pairFst r)))
          (pairFst (pairSnd (pairSnd (pairFst r))))
          (pairFst (pairSnd (pairSnd r)))
          (pairSnd (pairSnd (pairSnd (pairFst r))))
          (pairSnd (pairSnd (pairSnd r))))
        (cellVarBits μ
          (pairFst (pairFst r))
          (pairFst (pairSnd (pairFst r)))
          (natAdd (pairFst (pairSnd (pairSnd (pairFst r)))) (natToBits 1))
          (pairFst (pairSnd (pairSnd r)))
          (natAdd (pairSnd (pairSnd (pairSnd (pairFst r)))) (natToBits 1))
          (pairSnd (pairSnd (pairSnd r)))))
    (encodePair
      (encodePair (pairFst (pairFst q))
        (encodePair (pairFst (pairSnd (pairFst q)))
          (encodePair (pairSnd (pairSnd (pairFst q))) (pairSnd q))))
      tbl)

private theorem isPolyTimeFn_transPushShiftInner (μ : MicroTM) :
    IsPolyTimeFn (transPushShiftInner μ) := by
  let tbl := encodeList ((pushShiftList μ).map fun p =>
    encodePair (natToBits p.1) (encodePair (natToBits p.2.1) (natToBits p.2.2)))
  have hS := IsPolyTimeFn.id.pairFst_of.pairFst_of
  have hH := IsPolyTimeFn.id.pairFst_of.pairSnd_of.pairFst_of
  have hT := IsPolyTimeFn.id.pairFst_of.pairSnd_of.pairSnd_of.pairFst_of
  have hP := IsPolyTimeFn.id.pairFst_of.pairSnd_of.pairSnd_of.pairSnd_of
  have hT1 := hT.natAdd (IsPolyTimeFn.const (natToBits 1))
  have hP1 := hP.natAdd (IsPolyTimeFn.const (natToBits 1))
  have hQ := IsPolyTimeFn.id.pairSnd_of.pairFst_of
  have hK := IsPolyTimeFn.id.pairSnd_of.pairSnd_of.pairFst_of
  have hSym := IsPolyTimeFn.id.pairSnd_of.pairSnd_of.pairSnd_of
  have hbody := (IsPolyTimeFn.stVarBits hS hT hQ).encImp2Bits
    (IsPolyTimeFn.cellVarBits μ hS hH hT hK hP hSym)
    (IsPolyTimeFn.cellVarBits μ hS hH hT1 hK hP1 hSym)
  have henv := (IsPolyTimeFn.id.pairFst_of.pairFst_of).pair
    ((IsPolyTimeFn.id.pairFst_of.pairSnd_of.pairFst_of).pair
      ((IsPolyTimeFn.id.pairFst_of.pairSnd_of.pairSnd_of).pair IsPolyTimeFn.id.pairSnd_of))
  exact (henv.pair (IsPolyTimeFn.const tbl)).comp (IsPolyTimeFn.listMapWithEnv hbody)

private noncomputable def transPushShiftOuter (μ : MicroTM) (q : List Bool) : List Bool :=
  listFlatMapWithEnv (transPushShiftInner μ)
    (encodePair
      (encodePair (pairFst (pairFst q)) (encodePair (pairFst (pairSnd (pairFst q))) (pairSnd q)))
      (pairSnd (pairSnd (pairFst q))))

private theorem isPolyTimeFn_transPushShiftOuter (μ : MicroTM) :
    IsPolyTimeFn (transPushShiftOuter μ) := by
  have henv := ((IsPolyTimeFn.id.pairFst_of.pairFst_of).pair
    ((IsPolyTimeFn.id.pairFst_of.pairSnd_of.pairFst_of).pair IsPolyTimeFn.id.pairSnd_of)).pair
    (IsPolyTimeFn.id.pairFst_of.pairSnd_of.pairSnd_of)
  exact henv.comp (IsPolyTimeFn.listFlatMapWithEnv (isPolyTimeFn_transPushShiftInner μ))

private noncomputable def transPushShiftMap (μ : MicroTM) (bStride bH rHMinus1 rT' : List Bool) :
    List Bool :=
  listFlatMapWithEnv (transPushShiftOuter μ) (encodePair (encodePair bStride (encodePair bH rHMinus1)) rT')

private theorem isPolyTimeFn_transPushShiftMap (μ : MicroTM) {fS fH frHm1 frT : List Bool → List Bool}
    (hS : IsPolyTimeFn fS) (hH : IsPolyTimeFn fH) (hrHm1 : IsPolyTimeFn frHm1) (hrT : IsPolyTimeFn frT) :
    IsPolyTimeFn (fun x => transPushShiftMap μ (fS x) (fH x) (frHm1 x) (frT x)) :=
  ((hS.pair (hH.pair hrHm1)).pair hrT).comp
    (IsPolyTimeFn.listFlatMapWithEnv (isPolyTimeFn_transPushShiftOuter μ))

private theorem transPushShiftMap_eq (μ : MicroTM) (W T' : ℕ) (x : List Bool) :
    transPushShiftMap μ (natToBits (clStride μ (clHeight x.length W T')))
        (natToBits (clHeight x.length W T'))
        (encodeList ((List.range (clHeight x.length W T' - 1)).map natToBits))
        (encodeList ((List.range T').map natToBits)) =
      encodeList ((transPushShiftClauses μ W T' x).map encodeSATClause) := by
  let H := clHeight x.length W T'
  let stride := clStride μ H
  dsimp [transPushShiftMap]
  rw [listFlatMapWithEnv_encodeList_congr _ (fun bt =>
    (List.range (H - 1)).flatMap fun pos =>
      (pushShiftList μ).map fun p =>
        encodeNAEClauseBits
          ((stVarNat stride (bitsToNat bt) p.1, false),
           (cellVarNat μ H stride (bitsToNat bt) p.2.1 pos p.2.2, false),
           (cellVarNat μ H stride (bitsToNat bt + 1) p.2.1 (pos + 1) p.2.2, true)))]
  · simp only [transPushShiftClauses, List.map_flatMap, List.flatMap_map, List.map_map, Function.comp_def]
    congr 1
    apply list_flatMap_congr_left
    intro t ht
    rw [List.mem_range] at ht
    dsimp only [H]
    apply list_flatMap_congr_left
    intro pos hpos
    rw [List.mem_range] at hpos
    apply List.map_congr_left
    intro p hp
    rw [mem_pushShiftList_iff] at hp
    rcases hp with ⟨hq, hk, hs, _, _⟩
    simp only [encodeSATClause, imp2_3, negLit, posLit, encodeNAEClauseBits, encodeNAELitBits, bitsToNat_natToBits]
    rw [stVarFin_val μ (clHeight x.length W T') T' t p.1 (by omega) hq,
      cellVarFin_val μ (clHeight x.length W T') T' t p.2.1 pos p.2.2 (by omega) hk (by omega) hs,
      cellVarFin_val μ (clHeight x.length W T') T' (t + 1) p.2.1 (pos + 1) p.2.2 (by omega) hk (by omega) hs]
  · intro bt hbt
    simp only [List.mem_map, List.mem_range] at hbt
    rcases hbt with ⟨t, _, rfl⟩
    dsimp [transPushShiftOuter]
    simp only [pairFst_encodePair, pairSnd_encodePair]
    rw [listFlatMapWithEnv_encodeList_congr _ (fun bp =>
      (pushShiftList μ).map fun p =>
        encodeNAEClauseBits
          ((stVarNat stride t p.1, false),
           (cellVarNat μ H stride t p.2.1 (bitsToNat bp) p.2.2, false),
           (cellVarNat μ H stride (t + 1) p.2.1 (bitsToNat bp + 1) p.2.2, true)))]
    · simp only [List.flatMap_map, bitsToNat_natToBits]; rfl
    · intro bp hbp
      simp only [List.mem_map, List.mem_range] at hbp
      rcases hbp with ⟨pos, _, rfl⟩
      dsimp [transPushShiftInner]
      simp only [pairFst_encodePair, pairSnd_encodePair]
      rw [listMapWithEnv_encodeList_congr _ (fun pk =>
        encodeNAEClauseBits
          ((stVarNat stride t (bitsToNat (pairFst pk)), false),
           (cellVarNat μ H stride t (bitsToNat (pairFst (pairSnd pk))) pos
             (bitsToNat (pairSnd (pairSnd pk))), false),
           (cellVarNat μ H stride (t + 1) (bitsToNat (pairFst (pairSnd pk))) (pos + 1)
             (bitsToNat (pairSnd (pairSnd pk))), true)))]
      · simp only [List.map_map, Function.comp_def]
        congr 1
        apply List.map_congr_left
        intro p _
        simp [bitsToNat_natToBits]
      · intro pk hpk
        simp only [List.mem_map] at hpk
        rcases hpk with ⟨p, _, rfl⟩
        simp only [pairFst_encodePair, pairSnd_encodePair, bitsToNat_natToBits,
          stVarBits_natToBits, cellVarBits_natToBits, encImp2Bits, encClauseBits, encLitBits,
          encodeNAEClauseBits, encodeNAELitBits]
        rfl

-- Group 3f: transPopShiftMap
private noncomputable def transPopShiftInner (μ : MicroTM) (q : List Bool) : List Bool :=
  let tbl := encodeList ((popShiftList μ).map fun p =>
    encodePair (natToBits p.1) (encodePair (natToBits p.2.1) (natToBits p.2.2)))
  listMapWithEnv
    (fun r =>
      encImp2Bits
        (stVarBits
          (pairFst (pairFst r))
          (pairFst (pairSnd (pairSnd (pairFst r))))
          (pairFst (pairSnd r)))
        (cellVarBits μ
          (pairFst (pairFst r))
          (pairFst (pairSnd (pairFst r)))
          (pairFst (pairSnd (pairSnd (pairFst r))))
          (pairFst (pairSnd (pairSnd r)))
          (natAdd (pairSnd (pairSnd (pairSnd (pairFst r)))) (natToBits 1))
          (pairSnd (pairSnd (pairSnd r))))
        (cellVarBits μ
          (pairFst (pairFst r))
          (pairFst (pairSnd (pairFst r)))
          (natAdd (pairFst (pairSnd (pairSnd (pairFst r)))) (natToBits 1))
          (pairFst (pairSnd (pairSnd r)))
          (pairSnd (pairSnd (pairSnd (pairFst r))))
          (pairSnd (pairSnd (pairSnd r)))))
    (encodePair
      (encodePair (pairFst (pairFst q))
        (encodePair (pairFst (pairSnd (pairFst q)))
          (encodePair (pairSnd (pairSnd (pairFst q))) (pairSnd q))))
      tbl)

private theorem isPolyTimeFn_transPopShiftInner (μ : MicroTM) :
    IsPolyTimeFn (transPopShiftInner μ) := by
  let tbl := encodeList ((popShiftList μ).map fun p =>
    encodePair (natToBits p.1) (encodePair (natToBits p.2.1) (natToBits p.2.2)))
  have hS := IsPolyTimeFn.id.pairFst_of.pairFst_of
  have hH := IsPolyTimeFn.id.pairFst_of.pairSnd_of.pairFst_of
  have hT := IsPolyTimeFn.id.pairFst_of.pairSnd_of.pairSnd_of.pairFst_of
  have hP := IsPolyTimeFn.id.pairFst_of.pairSnd_of.pairSnd_of.pairSnd_of
  have hT1 := hT.natAdd (IsPolyTimeFn.const (natToBits 1))
  have hP1 := hP.natAdd (IsPolyTimeFn.const (natToBits 1))
  have hQ := IsPolyTimeFn.id.pairSnd_of.pairFst_of
  have hK := IsPolyTimeFn.id.pairSnd_of.pairSnd_of.pairFst_of
  have hSym := IsPolyTimeFn.id.pairSnd_of.pairSnd_of.pairSnd_of
  have hbody := (IsPolyTimeFn.stVarBits hS hT hQ).encImp2Bits
    (IsPolyTimeFn.cellVarBits μ hS hH hT hK hP1 hSym)
    (IsPolyTimeFn.cellVarBits μ hS hH hT1 hK hP hSym)
  have henv := (IsPolyTimeFn.id.pairFst_of.pairFst_of).pair
    ((IsPolyTimeFn.id.pairFst_of.pairSnd_of.pairFst_of).pair
      ((IsPolyTimeFn.id.pairFst_of.pairSnd_of.pairSnd_of).pair IsPolyTimeFn.id.pairSnd_of))
  exact (henv.pair (IsPolyTimeFn.const tbl)).comp (IsPolyTimeFn.listMapWithEnv hbody)

private noncomputable def transPopShiftOuter (μ : MicroTM) (q : List Bool) : List Bool :=
  listFlatMapWithEnv (transPopShiftInner μ)
    (encodePair
      (encodePair (pairFst (pairFst q)) (encodePair (pairFst (pairSnd (pairFst q))) (pairSnd q)))
      (pairSnd (pairSnd (pairFst q))))

private theorem isPolyTimeFn_transPopShiftOuter (μ : MicroTM) :
    IsPolyTimeFn (transPopShiftOuter μ) := by
  have henv := ((IsPolyTimeFn.id.pairFst_of.pairFst_of).pair
    ((IsPolyTimeFn.id.pairFst_of.pairSnd_of.pairFst_of).pair IsPolyTimeFn.id.pairSnd_of)).pair
    (IsPolyTimeFn.id.pairFst_of.pairSnd_of.pairSnd_of)
  exact henv.comp (IsPolyTimeFn.listFlatMapWithEnv (isPolyTimeFn_transPopShiftInner μ))

private noncomputable def transPopShiftMap (μ : MicroTM) (bStride bH rHMinus1 rT' : List Bool) :
    List Bool :=
  listFlatMapWithEnv (transPopShiftOuter μ) (encodePair (encodePair bStride (encodePair bH rHMinus1)) rT')

private theorem isPolyTimeFn_transPopShiftMap (μ : MicroTM) {fS fH frHm1 frT : List Bool → List Bool}
    (hS : IsPolyTimeFn fS) (hH : IsPolyTimeFn fH) (hrHm1 : IsPolyTimeFn frHm1) (hrT : IsPolyTimeFn frT) :
    IsPolyTimeFn (fun x => transPopShiftMap μ (fS x) (fH x) (frHm1 x) (frT x)) :=
  ((hS.pair (hH.pair hrHm1)).pair hrT).comp
    (IsPolyTimeFn.listFlatMapWithEnv (isPolyTimeFn_transPopShiftOuter μ))

private theorem transPopShiftMap_eq (μ : MicroTM) (W T' : ℕ) (x : List Bool) :
    transPopShiftMap μ (natToBits (clStride μ (clHeight x.length W T')))
        (natToBits (clHeight x.length W T'))
        (encodeList ((List.range (clHeight x.length W T' - 1)).map natToBits))
        (encodeList ((List.range T').map natToBits)) =
      encodeList ((transPopShiftClauses μ W T' x).map encodeSATClause) := by
  let H := clHeight x.length W T'
  let stride := clStride μ H
  dsimp [transPopShiftMap]
  rw [listFlatMapWithEnv_encodeList_congr _ (fun bt =>
    (List.range (H - 1)).flatMap fun pos =>
      (popShiftList μ).map fun p =>
        encodeNAEClauseBits
          ((stVarNat stride (bitsToNat bt) p.1, false),
           (cellVarNat μ H stride (bitsToNat bt) p.2.1 (pos + 1) p.2.2, false),
           (cellVarNat μ H stride (bitsToNat bt + 1) p.2.1 pos p.2.2, true)))]
  · simp only [transPopShiftClauses, List.map_flatMap, List.flatMap_map, List.map_map, Function.comp_def]
    congr 1
    apply list_flatMap_congr_left
    intro t ht
    rw [List.mem_range] at ht
    dsimp only [H]
    apply list_flatMap_congr_left
    intro pos hpos
    rw [List.mem_range] at hpos
    apply List.map_congr_left
    intro p hp
    rw [mem_popShiftList_iff] at hp
    rcases hp with ⟨hq, hk, hs, _⟩
    simp only [encodeSATClause, imp2_3, negLit, posLit, encodeNAEClauseBits, encodeNAELitBits, bitsToNat_natToBits]
    rw [stVarFin_val μ (clHeight x.length W T') T' t p.1 (by omega) hq,
      cellVarFin_val μ (clHeight x.length W T') T' t p.2.1 (pos + 1) p.2.2 (by omega) hk (by omega) hs,
      cellVarFin_val μ (clHeight x.length W T') T' (t + 1) p.2.1 pos p.2.2 (by omega) hk (by omega) hs]
  · intro bt hbt
    simp only [List.mem_map, List.mem_range] at hbt
    rcases hbt with ⟨t, _, rfl⟩
    dsimp [transPopShiftOuter]
    simp only [pairFst_encodePair, pairSnd_encodePair]
    rw [listFlatMapWithEnv_encodeList_congr _ (fun bp =>
      (popShiftList μ).map fun p =>
        encodeNAEClauseBits
          ((stVarNat stride t p.1, false),
           (cellVarNat μ H stride t p.2.1 (bitsToNat bp + 1) p.2.2, false),
           (cellVarNat μ H stride (t + 1) p.2.1 (bitsToNat bp) p.2.2, true)))]
    · simp only [List.flatMap_map, bitsToNat_natToBits]; rfl
    · intro bp hbp
      simp only [List.mem_map, List.mem_range] at hbp
      rcases hbp with ⟨pos, _, rfl⟩
      dsimp [transPopShiftInner]
      simp only [pairFst_encodePair, pairSnd_encodePair]
      rw [listMapWithEnv_encodeList_congr _ (fun pk =>
        encodeNAEClauseBits
          ((stVarNat stride t (bitsToNat (pairFst pk)), false),
           (cellVarNat μ H stride t (bitsToNat (pairFst (pairSnd pk))) (pos + 1)
             (bitsToNat (pairSnd (pairSnd pk))), false),
           (cellVarNat μ H stride (t + 1) (bitsToNat (pairFst (pairSnd pk))) pos
             (bitsToNat (pairSnd (pairSnd pk))), true)))]
      · simp only [List.map_map, Function.comp_def]
        congr 1
        apply List.map_congr_left
        intro p _
        simp [bitsToNat_natToBits]
      · intro pk hpk
        simp only [List.mem_map] at hpk
        rcases hpk with ⟨p, _, rfl⟩
        simp only [pairFst_encodePair, pairSnd_encodePair, bitsToNat_natToBits,
          stVarBits_natToBits, cellVarBits_natToBits, encImp2Bits, encClauseBits, encLitBits,
          encodeNAEClauseBits, encodeNAELitBits]
        rfl

-- Group 3g: transNoopMap
private noncomputable def transNoopInner (μ : MicroTM) (q : List Bool) : List Bool :=
  let tbl := encodeList ((noopCellList μ).map fun p =>
    encodePair (natToBits p.1) (encodePair (natToBits p.2.1) (natToBits p.2.2)))
  listMapWithEnv
    (fun r =>
      encImp2Bits
        (stVarBits
          (pairFst (pairFst r))
          (pairFst (pairSnd (pairSnd (pairFst r))))
          (pairFst (pairSnd r)))
        (cellVarBits μ
          (pairFst (pairFst r))
          (pairFst (pairSnd (pairFst r)))
          (pairFst (pairSnd (pairSnd (pairFst r))))
          (pairFst (pairSnd (pairSnd r)))
          (pairSnd (pairSnd (pairSnd (pairFst r))))
          (pairSnd (pairSnd (pairSnd r))))
        (cellVarBits μ
          (pairFst (pairFst r))
          (pairFst (pairSnd (pairFst r)))
          (natAdd (pairFst (pairSnd (pairSnd (pairFst r)))) (natToBits 1))
          (pairFst (pairSnd (pairSnd r)))
          (pairSnd (pairSnd (pairSnd (pairFst r))))
          (pairSnd (pairSnd (pairSnd r)))))
    (encodePair
      (encodePair (pairFst (pairFst q))
        (encodePair (pairFst (pairSnd (pairFst q)))
          (encodePair (pairSnd (pairSnd (pairFst q))) (pairSnd q))))
      tbl)

private theorem isPolyTimeFn_transNoopInner (μ : MicroTM) :
    IsPolyTimeFn (transNoopInner μ) := by
  let tbl := encodeList ((noopCellList μ).map fun p =>
    encodePair (natToBits p.1) (encodePair (natToBits p.2.1) (natToBits p.2.2)))
  have hS := IsPolyTimeFn.id.pairFst_of.pairFst_of
  have hH := IsPolyTimeFn.id.pairFst_of.pairSnd_of.pairFst_of
  have hT := IsPolyTimeFn.id.pairFst_of.pairSnd_of.pairSnd_of.pairFst_of
  have hP := IsPolyTimeFn.id.pairFst_of.pairSnd_of.pairSnd_of.pairSnd_of
  have hT1 := hT.natAdd (IsPolyTimeFn.const (natToBits 1))
  have hQ := IsPolyTimeFn.id.pairSnd_of.pairFst_of
  have hK := IsPolyTimeFn.id.pairSnd_of.pairSnd_of.pairFst_of
  have hSym := IsPolyTimeFn.id.pairSnd_of.pairSnd_of.pairSnd_of
  have hbody := (IsPolyTimeFn.stVarBits hS hT hQ).encImp2Bits
    (IsPolyTimeFn.cellVarBits μ hS hH hT hK hP hSym)
    (IsPolyTimeFn.cellVarBits μ hS hH hT1 hK hP hSym)
  have henv := (IsPolyTimeFn.id.pairFst_of.pairFst_of).pair
    ((IsPolyTimeFn.id.pairFst_of.pairSnd_of.pairFst_of).pair
      ((IsPolyTimeFn.id.pairFst_of.pairSnd_of.pairSnd_of).pair IsPolyTimeFn.id.pairSnd_of))
  exact (henv.pair (IsPolyTimeFn.const tbl)).comp (IsPolyTimeFn.listMapWithEnv hbody)

private noncomputable def transNoopOuter (μ : MicroTM) (q : List Bool) : List Bool :=
  listFlatMapWithEnv (transNoopInner μ)
    (encodePair
      (encodePair (pairFst (pairFst q)) (encodePair (pairFst (pairSnd (pairFst q))) (pairSnd q)))
      (pairSnd (pairSnd (pairFst q))))

private theorem isPolyTimeFn_transNoopOuter (μ : MicroTM) :
    IsPolyTimeFn (transNoopOuter μ) := by
  have henv := ((IsPolyTimeFn.id.pairFst_of.pairFst_of).pair
    ((IsPolyTimeFn.id.pairFst_of.pairSnd_of.pairFst_of).pair IsPolyTimeFn.id.pairSnd_of)).pair
    (IsPolyTimeFn.id.pairFst_of.pairSnd_of.pairSnd_of)
  exact henv.comp (IsPolyTimeFn.listFlatMapWithEnv (isPolyTimeFn_transNoopInner μ))

private noncomputable def transNoopMap (μ : MicroTM) (bStride bH rH rT' : List Bool) : List Bool :=
  listFlatMapWithEnv (transNoopOuter μ) (encodePair (encodePair bStride (encodePair bH rH)) rT')

private theorem isPolyTimeFn_transNoopMap (μ : MicroTM) {fS fH frH frT : List Bool → List Bool}
    (hS : IsPolyTimeFn fS) (hH : IsPolyTimeFn fH) (hrH : IsPolyTimeFn frH) (hrT : IsPolyTimeFn frT) :
    IsPolyTimeFn (fun x => transNoopMap μ (fS x) (fH x) (frH x) (frT x)) :=
  ((hS.pair (hH.pair hrH)).pair hrT).comp
    (IsPolyTimeFn.listFlatMapWithEnv (isPolyTimeFn_transNoopOuter μ))

private theorem transNoopMap_eq (μ : MicroTM) (W T' : ℕ) (x : List Bool) :
    transNoopMap μ (natToBits (clStride μ (clHeight x.length W T')))
        (natToBits (clHeight x.length W T'))
        (encodeList ((List.range (clHeight x.length W T')).map natToBits))
        (encodeList ((List.range T').map natToBits)) =
      encodeList ((transNoopClauses μ W T' x).map encodeSATClause) := by
  let H := clHeight x.length W T'
  let stride := clStride μ H
  dsimp [transNoopMap]
  rw [listFlatMapWithEnv_encodeList_congr _ (fun bt =>
    (List.range H).flatMap fun pos =>
      (noopCellList μ).map fun p =>
        encodeNAEClauseBits
          ((stVarNat stride (bitsToNat bt) p.1, false),
           (cellVarNat μ H stride (bitsToNat bt) p.2.1 pos p.2.2, false),
           (cellVarNat μ H stride (bitsToNat bt + 1) p.2.1 pos p.2.2, true)))]
  · simp only [transNoopClauses, List.map_flatMap, List.flatMap_map, List.map_map, Function.comp_def]
    congr 1
    apply list_flatMap_congr_left
    intro t ht
    rw [List.mem_range] at ht
    dsimp only [H]
    apply list_flatMap_congr_left
    intro pos hpos
    rw [List.mem_range] at hpos
    apply List.map_congr_left
    intro p hp
    rw [mem_noopCellList_iff] at hp
    rcases hp with ⟨hq, hk, hs, _⟩
    simp only [encodeSATClause, imp2_3, negLit, posLit, encodeNAEClauseBits, encodeNAELitBits, bitsToNat_natToBits]
    rw [stVarFin_val μ (clHeight x.length W T') T' t p.1 (by omega) hq,
      cellVarFin_val μ (clHeight x.length W T') T' t p.2.1 pos p.2.2 (by omega) hk hpos hs,
      cellVarFin_val μ (clHeight x.length W T') T' (t + 1) p.2.1 pos p.2.2 (by omega) hk hpos hs]
  · intro bt hbt
    simp only [List.mem_map, List.mem_range] at hbt
    rcases hbt with ⟨t, _, rfl⟩
    dsimp [transNoopOuter]
    simp only [pairFst_encodePair, pairSnd_encodePair]
    rw [listFlatMapWithEnv_encodeList_congr _ (fun bp =>
      (noopCellList μ).map fun p =>
        encodeNAEClauseBits
          ((stVarNat stride t p.1, false),
           (cellVarNat μ H stride t p.2.1 (bitsToNat bp) p.2.2, false),
           (cellVarNat μ H stride (t + 1) p.2.1 (bitsToNat bp) p.2.2, true)))]
    · simp only [List.flatMap_map, bitsToNat_natToBits]; rfl
    · intro bp hbp
      simp only [List.mem_map, List.mem_range] at hbp
      rcases hbp with ⟨pos, _, rfl⟩
      dsimp [transNoopInner]
      simp only [pairFst_encodePair, pairSnd_encodePair]
      rw [listMapWithEnv_encodeList_congr _ (fun pk =>
        encodeNAEClauseBits
          ((stVarNat stride t (bitsToNat (pairFst pk)), false),
           (cellVarNat μ H stride t (bitsToNat (pairFst (pairSnd pk))) pos
             (bitsToNat (pairSnd (pairSnd pk))), false),
           (cellVarNat μ H stride (t + 1) (bitsToNat (pairFst (pairSnd pk))) pos
             (bitsToNat (pairSnd (pairSnd pk))), true)))]
      · simp only [List.map_map, Function.comp_def]
        congr 1
        apply List.map_congr_left
        intro p _
        simp [bitsToNat_natToBits]
      · intro pk hpk
        simp only [List.mem_map] at hpk
        rcases hpk with ⟨p, _, rfl⟩
        simp only [pairFst_encodePair, pairSnd_encodePair, bitsToNat_natToBits,
          stVarBits_natToBits, cellVarBits_natToBits, encImp2Bits, encClauseBits, encLitBits,
          encodeNAEClauseBits, encodeNAELitBits]
        rfl

-- Group 4: acceptMap
private noncomputable def acceptMap (μ : MicroTM) (bStride bH bT' : List Bool) : List Bool :=
  listCons
    (encUnitBits (stVarBits bStride bT' (natToBits μ.haltState.val)))
    (listCons
      (encUnitBits (cellVarBits μ bStride bH bT' (natToBits μ.outIdx.val)
        (natToBits 0) (natToBits μ.outTrueSym.val)))
      listNil)

private theorem isPolyTimeFn_acceptMap (μ : MicroTM) {fS fH fT : List Bool → List Bool}
    (hS : IsPolyTimeFn fS) (hH : IsPolyTimeFn fH) (hT : IsPolyTimeFn fT) :
    IsPolyTimeFn (fun x => acceptMap μ (fS x) (fH x) (fT x)) :=
  (IsPolyTimeFn.stVarBits hS hT (IsPolyTimeFn.const (natToBits μ.haltState.val))).encUnitBits.listCons
    ((IsPolyTimeFn.cellVarBits μ hS hH hT (IsPolyTimeFn.const (natToBits μ.outIdx.val))
      (IsPolyTimeFn.const (natToBits 0)) (IsPolyTimeFn.const (natToBits μ.outTrueSym.val))).encUnitBits.listCons
      isPolyTimeFn_listNil)

private theorem acceptMap_eq (μ : MicroTM) (W T' : ℕ) (x : List Bool) :
    acceptMap μ (natToBits (clStride μ (clHeight x.length W T')))
        (natToBits (clHeight x.length W T')) (natToBits T') =
      encodeList ((acceptClauses μ W T' x).map encodeSATClause) := by
  let H := clHeight x.length W T'
  have h0H : 0 < H := by dsimp [H, clHeight]; omega
  dsimp [acceptMap]
  rw [show listNil = encodeList [] from rfl, listCons_encodeList, listCons_encodeList]
  simp only [acceptClauses, List.map_cons, List.map_nil,
    encodeSATClause, unit3, posLit, encodeNAEClauseBits, encodeNAELitBits,
    stVarBits_natToBits, cellVarBits_natToBits, encUnitBits, encClauseBits, encLitBits]
  rw [stVarFin_val μ (clHeight x.length W T') T' T' μ.haltState.val le_rfl μ.haltState.isLt,
    cellVarFin_val μ (clHeight x.length W T') T' T' μ.outIdx.val 0 μ.outTrueSym.val
      le_rfl μ.outIdx.isLt h0H μ.outTrueSym.isLt]

/-! ### Putting `cookLevin3SATMap` Together -/

private noncomputable def clHeightPoly (p T'Poly : Polynomial ℕ) : Polynomial ℕ :=
  2 * Polynomial.X + 1 + p + T'Poly + 2

private theorem clHeightPoly_eval (p T'Poly : Polynomial ℕ) (n : ℕ) :
    (clHeightPoly p T'Poly).eval n = clHeight n (p.eval n) (T'Poly.eval n) := by
  simp [clHeightPoly, clHeight]

private noncomputable def clHeightMinus1Poly (p T'Poly : Polynomial ℕ) : Polynomial ℕ :=
  2 * Polynomial.X + 1 + p + T'Poly + 1

private theorem clHeightMinus1Poly_eval (p T'Poly : Polynomial ℕ) (n : ℕ) :
    (clHeightMinus1Poly p T'Poly).eval n = clHeight n (p.eval n) (T'Poly.eval n) - 1 := by
  simp [clHeightMinus1Poly, clHeight]

private noncomputable def clStridePoly (μ : MicroTM) (p T'Poly : Polynomial ℕ) : Polynomial ℕ :=
  Polynomial.C μ.nState + Polynomial.C (μ.nStk * μ.nSym) * clHeightPoly p T'Poly

private theorem clStridePoly_eval (μ : MicroTM) (p T'Poly : Polynomial ℕ) (n : ℕ) :
    (clStridePoly μ p T'Poly).eval n = clStride μ (clHeight n (p.eval n) (T'Poly.eval n)) := by
  simp [clStridePoly, clStride, clHeightPoly_eval]
  ring

private noncomputable def clNumVarsPoly (μ : MicroTM) (p T'Poly : Polynomial ℕ) : Polynomial ℕ :=
  (T'Poly + 1) * clStridePoly μ p T'Poly

private theorem clNumVarsPoly_eval (μ : MicroTM) (p T'Poly : Polynomial ℕ) (n : ℕ) :
    (clNumVarsPoly μ p T'Poly).eval n =
      clNumVars μ (T'Poly.eval n) (clStride μ (clHeight n (p.eval n) (T'Poly.eval n))) := by
  simp [clNumVarsPoly, clNumVars, clStridePoly_eval]

/-- Explicit polynomial-time Cook–Levin reduction map from `List Bool` to `encodeThreeSAT`. -/
noncomputable def cookLevin3SATMap (μ : MicroTM) (p T'Poly : Polynomial ℕ) (x : List Bool) :
    List Bool :=
  let uW := List.replicate (p.eval x.length) true
  let uT' := List.replicate (T'Poly.eval x.length) true
  let uT'Plus1 := List.replicate ((T'Poly + 1).eval x.length) true
  let uT'Plus2 := List.replicate ((T'Poly + 2).eval x.length) true
  let uTwoNPlus1 := List.replicate ((2 * Polynomial.X + 1).eval x.length) true
  let uTwoNPlus1PlusW := List.replicate ((2 * Polynomial.X + 1 + p).eval x.length) true
  let uH := List.replicate ((clHeightPoly p T'Poly).eval x.length) true
  let uHMinus1 := List.replicate ((clHeightMinus1Poly p T'Poly).eval x.length) true
  let uVars := List.replicate ((clNumVarsPoly μ p T'Poly).eval x.length) true
  let bTwoNPlus1 := unaryToNat uTwoNPlus1
  let bTwoNPlus1PlusW := unaryToNat uTwoNPlus1PlusW
  let bT' := unaryToNat uT'
  let bH := unaryToNat uH
  let bHMinus1 := unaryToNat uHMinus1
  let bStride := natAdd (natToBits μ.nState) (natMul (natToBits (μ.nStk * μ.nSym)) bH)
  let rT' := natRangeUnary uT'
  let rT'Plus1 := natRangeUnary uT'Plus1
  let rT'Plus2 := natRangeUnary uT'Plus2
  let rW := natRangeUnary uW
  let rWMinus1 := natRangeUnary uW.tail
  let rTwoNPlus1 := natRangeUnary uTwoNPlus1
  let rH := natRangeUnary uH
  let rHMinus1 := natRangeUnary uHMinus1
  let c1 := listAppend (amoStateMap μ bStride rT'Plus1) (amoCellMap μ bStride bH rH rT'Plus1)
  let c2a := listAppend (initStateMap μ) (initPrefixMap μ bStride bH rTwoNPlus1 x)
  let c2b := listAppend (initWitnessMap μ bStride bH bTwoNPlus1 rW)
    (initWitnessContigMap μ bStride bH bTwoNPlus1 rWMinus1)
  let c2c := listAppend (initTailMap μ bStride bH bTwoNPlus1PlusW rT'Plus2)
    (initOtherStkMap μ bStride bH rH)
  let c3a := listAppend (transStateNoReadMap μ bStride rT') (transStateReadMap μ bStride bH rT')
  let c3b := listAppend (transPushZeroMap μ bStride bH rT') (transPopTopMap μ bStride bH bHMinus1 rT')
  let c3c := listAppend (transPushShiftMap μ bStride bH rHMinus1 rT')
    (listAppend (transPopShiftMap μ bStride bH rHMinus1 rT') (transNoopMap μ bStride bH rH rT'))
  let c4 := acceptMap μ bStride bH bT'
  let clauses := listAppend c1 (listAppend c2a (listAppend c2b (listAppend c2c
    (listAppend c3a (listAppend c3b (listAppend c3c c4))))))
  encodePair uVars clauses

theorem cookLevin3SATMap_eq (μ : MicroTM) (p T'Poly : Polynomial ℕ) (x : List Bool) :
    cookLevin3SATMap μ p T'Poly x = encodeThreeSAT (cookLevinInst μ p T'Poly x) := by
  let W := p.eval x.length
  let T' := T'Poly.eval x.length
  let H := clHeight x.length W T'
  let stride := clStride μ H
  dsimp [cookLevin3SATMap]
  have hbH : unaryToNat (List.replicate ((clHeightPoly p T'Poly).eval x.length) true) = natToBits H := by
    rw [clHeightPoly_eval, unaryToNat_replicate]
  have hbHm1 : unaryToNat (List.replicate ((clHeightMinus1Poly p T'Poly).eval x.length) true) =
      natToBits (H - 1) := by
    rw [clHeightMinus1Poly_eval, unaryToNat_replicate]
  have hbT' : unaryToNat (List.replicate (T'Poly.eval x.length) true) = natToBits T' := by
    rw [unaryToNat_replicate]
  have hb2n1 : unaryToNat (List.replicate ((2 * Polynomial.X + 1).eval x.length) true) =
      natToBits (2 * x.length + 1) := by
    simp [unaryToNat_replicate]
  have hb2n1w : unaryToNat (List.replicate ((2 * Polynomial.X + 1 + p).eval x.length) true) =
      natToBits (2 * x.length + 1 + W) := by
    simp [unaryToNat_replicate, W]
  have hbS : natToBits (bitsToNat (natToBits μ.nState) +
      bitsToNat (natToBits (bitsToNat (natToBits (μ.nStk * μ.nSym)) * bitsToNat (natToBits H)))) =
      natToBits stride := by
    simp only [bitsToNat_natToBits, stride, clStride]
    congr 1; ring
  have hrW1 : natRangeUnary (List.replicate (p.eval x.length) true).tail =
      encodeList ((List.range (W - 1)).map natToBits) := by
    have htail : (List.replicate W true).tail = List.replicate (W - 1) true := by
      cases W with
      | zero => rfl
      | succ k => simp
    change natRangeUnary (List.replicate W true).tail = _
    rw [htail, natRangeUnary_replicate]
  have hu2n1 : (2 * Polynomial.X + 1).eval x.length = 2 * x.length + 1 := by simp
  have huT1 : (T'Poly + 1).eval x.length = T' + 1 := by simp [T']
  have huT2 : (T'Poly + 2).eval x.length = T' + 2 := by simp [T']
  rw [hbH, hbHm1, hbT', hb2n1, hb2n1w, hbS, hrW1]
  rw [clHeightPoly_eval, clHeightMinus1Poly_eval, hu2n1, huT1, huT2, clNumVarsPoly_eval]
  simp only [natRangeUnary_replicate]
  rw [amoStateMap_eq, amoCellMap_eq, initStateMap_eq μ W T' x, initPrefixMap_eq,
    initWitnessMap_eq, initWitnessContigMap_eq, initTailMap_eq, initOtherStkMap_eq,
    transStateNoReadMap_eq, transStateReadMap_eq, transPushZeroMap_eq, transPopTopMap_eq,
    transPushShiftMap_eq, transPopShiftMap_eq, transNoopMap_eq, acceptMap_eq]
  simp only [listAppend_encodeList]
  rw [encodeThreeSAT_eq]
  dsimp [cookLevinInst, cookLevinInstCore]
  simp only [List.map_append, List.append_assoc]
  rfl

theorem isPolyTimeFn_cookLevin3SATMap (μ : MicroTM) (p T'Poly : Polynomial ℕ) :
    IsPolyTimeFn (cookLevin3SATMap μ p T'Poly) := by
  have huW := isPolyTimeFn_unaryPoly p
  have huT' := isPolyTimeFn_unaryPoly T'Poly
  have huT'1 := isPolyTimeFn_unaryPoly (T'Poly + 1)
  have huT'2 := isPolyTimeFn_unaryPoly (T'Poly + 2)
  have hu2n1 := isPolyTimeFn_unaryPoly (2 * Polynomial.X + 1)
  have hu2n1w := isPolyTimeFn_unaryPoly (2 * Polynomial.X + 1 + p)
  have huH := isPolyTimeFn_unaryPoly (clHeightPoly p T'Poly)
  have huHm1 := isPolyTimeFn_unaryPoly (clHeightMinus1Poly p T'Poly)
  have huVars := isPolyTimeFn_unaryPoly (clNumVarsPoly μ p T'Poly)
  have hb2n1 := hu2n1.unaryToNat
  have hb2n1w := hu2n1w.unaryToNat
  have hbT' := huT'.unaryToNat
  have hbH := huH.unaryToNat
  have hbHm1 := huHm1.unaryToNat
  have hbS : IsPolyTimeFn (fun x =>
      natAdd (natToBits μ.nState) (natMul (natToBits (μ.nStk * μ.nSym)) (unaryToNat (List.replicate ((clHeightPoly p T'Poly).eval x.length) true)))) :=
    (IsPolyTimeFn.const (natToBits μ.nState)).natAdd
      ((IsPolyTimeFn.const (natToBits (μ.nStk * μ.nSym))).natMul hbH)
  have hrT' := huT'.natRangeUnary
  have hrT'1 := huT'1.natRangeUnary
  have hrT'2 := huT'2.natRangeUnary
  have hrW := huW.natRangeUnary
  have hrW1 := huW.tail.natRangeUnary
  have hr2n1 := hu2n1.natRangeUnary
  have hrH := huH.natRangeUnary
  have hrHm1 := huHm1.natRangeUnary
  have hc1 := (isPolyTimeFn_amoStateMap μ hbS hrT'1).listAppend
    (isPolyTimeFn_amoCellMap μ hbS hbH hrH hrT'1)
  have hc2a := (IsPolyTimeFn.const (initStateMap μ)).listAppend
    (isPolyTimeFn_initPrefixMap μ hbS hbH hr2n1)
  have hc2b := (isPolyTimeFn_initWitnessMap μ hbS hbH hb2n1 hrW).listAppend
    (isPolyTimeFn_initWitnessContigMap μ hbS hbH hb2n1 hrW1)
  have hc2c := (isPolyTimeFn_initTailMap μ hbS hbH hb2n1w hrT'2).listAppend
    (isPolyTimeFn_initOtherStkMap μ hbS hbH hrH)
  have hc3a := (isPolyTimeFn_transStateNoReadMap μ hbS hrT').listAppend
    (isPolyTimeFn_transStateReadMap μ hbS hbH hrT')
  have hc3b := (isPolyTimeFn_transPushZeroMap μ hbS hbH hrT').listAppend
    (isPolyTimeFn_transPopTopMap μ hbS hbH hbHm1 hrT')
  have hc3c := (isPolyTimeFn_transPushShiftMap μ hbS hbH hrHm1 hrT').listAppend
    ((isPolyTimeFn_transPopShiftMap μ hbS hbH hrHm1 hrT').listAppend
      (isPolyTimeFn_transNoopMap μ hbS hbH hrH hrT'))
  have hc4 := isPolyTimeFn_acceptMap μ hbS hbH hbT'
  have hclauses := hc1.listAppend (hc2a.listAppend (hc2b.listAppend (hc2c.listAppend
    (hc3a.listAppend (hc3b.listAppend (hc3c.listAppend hc4))))))
  exact huVars.pair hclauses

end PolyTimeBuilder

/-! ## Section 5: Unconditional Cook–Levin Theorem (`cook_levin_3sat`, `threeSAT_npHard`, `threeSAT_npComplete`) -/

section MainTheorems

/-- Unconditional Cook–Levin Theorem: every language `L' ∈ NP` reduces in polynomial time
to `ThreeSATLanguage`. -/
theorem cook_levin_3sat : ∀ L' : Set (List Bool), InNP L' → PolyManyOneReducible L' ThreeSATLanguage := by
  rintro L' ⟨V, p, ⟨M⟩, hV_iff⟩
  let μ := compileFinTM2 M
  let T'Poly : Polynomial ℕ :=
    Polynomial.C (compileMacroBound M) * (M.time.comp (2 * Polynomial.X + 1 + p)) + 1
  refine ⟨cookLevin3SATMap μ p T'Poly, isPolyTimeFn_cookLevin3SATMap μ p T'Poly, fun x => ?_⟩
  have hbound : ∀ w : List Bool, w.length ≤ p.eval x.length →
      compileMacroBound M * M.time.eval (encodePair x w).length + 1 ≤ T'Poly.eval x.length := by
    intro w hw
    have hlen : (encodePair x w).length ≤ (2 * Polynomial.X + 1 + p).eval x.length := by
      simp only [encodePair_length, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_ofNat, Polynomial.eval_X, Polynomial.eval_one]
      omega
    have htime := poly_eval_mono M.time hlen
    dsimp [T'Poly]
    rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_comp, Polynomial.eval_one]
    exact Nat.succ_le_succ (Nat.mul_le_mul_left _ htime)
  rw [cookLevin3SATMap_eq, hV_iff]
  constructor
  · rintro ⟨w, hw, hVw⟩
    have hsim := (compileFinTM2_simulates M (encodePair x w) (T'Poly.eval x.length) (hbound w hw))
    refine ⟨cookLevinInst μ p T'Poly x, rfl, ?_⟩
    exact (cookLevinInst_satisfiable_iff μ p T'Poly x).mpr
      ⟨w, hw, hsim.1, hsim.2.mpr hVw⟩
  · rintro ⟨Φ, hΦ_eq, hΦ_sat⟩
    have hinst : cookLevinInst μ p T'Poly x = Φ := encodeThreeSAT_injective hΦ_eq
    rw [← hinst] at hΦ_sat
    obtain ⟨w, hw, hhalt, hout⟩ := (cookLevinInst_satisfiable_iff μ p T'Poly x).mp hΦ_sat
    have hsim := (compileFinTM2_simulates M (encodePair x w) (T'Poly.eval x.length) (hbound w hw))
    exact ⟨w, hw, hsim.2.mp hout⟩

/-- `ThreeSATLanguage` is NP-hard (every `L' ∈ NP` has `PolyManyOneReducible L' ThreeSATLanguage`). -/
theorem threeSAT_npHard : NPHard ThreeSATLanguage :=
  cook_levin_3sat

/-- `ThreeSATLanguage` is NP-complete (`ThreeSATLanguage ∈ NP` and `NPHard ThreeSATLanguage`). -/
theorem threeSAT_npComplete : NPComplete ThreeSATLanguage :=
  ⟨threeSAT_inNP, threeSAT_npHard⟩

end MainTheorems

end ComplexityFMCInclusion
