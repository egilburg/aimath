import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Kernel-Verified 40-Bit-Lane Packed `Nat` SIMD Dual LP Verifier (`ShorAndStrongTriangle`)

This module provides a 100% kernel-verified (`decide +kernel`, zero `native_decide`, zero
`sorry`, zero `axiom`) 40-bit-lane packed `Nat` SIMD verifier for the dual rectangle-packing
LP certificates used in Theorem 6 (`ORDERS_BELOW_72`, `EARLY_72`, `EXCESS_72_COMPACT`,
`TRIANGLE_CERTIFICATES`, `ADDITIONAL_GRAPH_CERTIFICATES`), together with full mathematical
soundness proofs:

1. **Packed 40-bit-lane SIMD primitives (`laneVal`, `packBoard`, `guardMask`, `onesMask`)**:
   Each cell `idx = i * n + j < N` (`N = n * n`) occupies bits `[40 * idx, 40 * idx + 39]`,
   with bit `39` acting as an unsigned borrow-guard / sign bit (`2^39 ≈ 5.5 × 10^11`).
   Exact arithmetic (`laneVal_add_of_no_carry`, `laneVal_sub_of_le`) and single-operation
   all-lane guard checking (`laneVal_guard_check`) are proved from `packBoard`.
2. **Rectangle update via single `Nat.mul` (`rowMask`, `colMask`, `rectMask`)**:
   Multiplying `rowMask n rows * colMask cols` sets lane `r * n + c` to `1` iff
   `r ∈ rows ∧ c ∈ cols` and `0` elsewhere (`laneVal_rectMask`, `laneVal_scale_rectMask`).
3. **Abstract LP Dual Bound (`abstract_lp_dual_bound`, `abstract_lp_dual_allowed`)**:
   For any table `T` hitting every rectangle `C[c] × S[s]` in exactly 1 cell, summing
   dual loads over `T` equals `totalWeight`, giving both cardinality upper bounds
   `|T ∩ short_k| < bound` and RUP allowed-cell pruning (`surplus > gap → p ∉ T`).
4. **Computable Trace Verifiers & Soundness**:
   - `checkDualBoundSIMD` / `checkDualBoundSIMD_sound`
   - `checkDualAllowedSIMD` / `checkDualAllowedSIMD_sound`
   - `checkExcessTraceSIMD` / `checkExcessTraceSIMD_sound` + `excess_ge_seventy_trivial`
-/

set_option autoImplicit false

namespace ShorAndStrongTriangle

section SimdLanes

/-- Number of bits per packed cell lane. -/
def LANE_BITS : ℕ := 40
/-- Base `2^40` of each lane. -/
def LANE_BASE : ℕ := 2 ^ 40
/-- Sign/guard bit `2^39` of each lane. -/
def LANE_SIGN : ℕ := 2 ^ 39
/-- Low 40-bit mask `2^40 - 1`. -/
def LANE_MASK : ℕ := 2 ^ 40 - 1

/-- Extract the 40-bit unsigned value stored in lane `idx` of `x`. -/
def laneVal (x idx : ℕ) : ℕ :=
  (x >>> (40 * idx)) &&& LANE_MASK

/-- Pack a lane function `f : ℕ → ℕ` over `0 ≤ idx < N` into a single `Nat`. -/
def packBoard (N : ℕ) (f : ℕ → ℕ) : ℕ :=
  ∑ idx ∈ Finset.range N, f idx * 2 ^ (40 * idx)

/-- Bitmask with `1` at bit `0` of every lane `0 ≤ idx < N`, computed in O(1) `Nat` ops. -/
def onesMask (N : ℕ) : ℕ :=
  ((1 <<< (40 * N)) - 1) / LANE_MASK

/-- Bitmask with bit `39` set in every lane `0 ≤ idx < N`, computed in O(1) `Nat` ops. -/
def guardMask (N : ℕ) : ℕ :=
  onesMask N <<< 39

private theorem mul_add_lt_mul {r c n : ℕ} (hr : r < n) (hc : c < n) :
    r * n + c < n * n := by
  have h1 : r * n + c < r * n + n := Nat.add_lt_add_left hc (r * n)
  have h2 : r * n + n = (r + 1) * n := (Nat.succ_mul r n).symm
  have h3 : (r + 1) * n ≤ n * n := Nat.mul_le_mul_right n hr
  omega

private theorem mul_add_div_self' {r c n : ℕ} (hc : c < n) :
    (r * n + c) / n = r := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le c) hc
  rw [Nat.mul_comm r n, Nat.mul_add_div hn, Nat.div_eq_of_lt hc, Nat.add_zero]

private theorem mul_add_mod_self' {r c n : ℕ} (hc : c < n) :
    (r * n + c) % n = c := by
  rw [Nat.mul_comm r n, Nat.mul_add_mod, Nat.mod_eq_of_lt hc]

theorem laneVal_eq_div_mod (x idx : ℕ) :
    laneVal x idx = (x / 2 ^ (40 * idx)) % 2 ^ 40 := by
  rw [laneVal, LANE_MASK, Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod]

theorem laneVal_lt (x idx : ℕ) : laneVal x idx < 2 ^ 40 := by
  rw [laneVal_eq_div_mod]
  exact Nat.mod_lt _ (by decide)

theorem packBoard_lt {N : ℕ} {f : ℕ → ℕ} (hf : ∀ idx < N, f idx < 2 ^ 40) :
    packBoard N f < 2 ^ (40 * N) := by
  induction N with
  | zero => simp [packBoard]
  | succ N ih =>
    have hN : packBoard N f < 2 ^ (40 * N) := ih (fun idx h => hf idx (Nat.lt_succ_of_lt h))
    have hfN : f N ≤ 2 ^ 40 - 1 := Nat.le_pred_of_lt (hf N (Nat.lt_succ_self N))
    rw [packBoard, Finset.sum_range_succ]
    change packBoard N f + f N * 2 ^ (40 * N) < 2 ^ (40 * (N + 1))
    calc
      packBoard N f + f N * 2 ^ (40 * N)
          < 2 ^ (40 * N) + (2 ^ 40 - 1) * 2 ^ (40 * N) := by
            have := Nat.mul_le_mul_right (2 ^ (40 * N)) hfN
            omega
      _ = 2 ^ 40 * 2 ^ (40 * N) := by
            have hsub : 1 + (2 ^ 40 - 1) = 2 ^ 40 := by omega
            calc
              2 ^ (40 * N) + (2 ^ 40 - 1) * 2 ^ (40 * N)
                  = 1 * 2 ^ (40 * N) + (2 ^ 40 - 1) * 2 ^ (40 * N) := by rw [Nat.one_mul]
              _ = (1 + (2 ^ 40 - 1)) * 2 ^ (40 * N) := (Nat.add_mul 1 (2 ^ 40 - 1) _).symm
              _ = 2 ^ 40 * 2 ^ (40 * N) := by rw [hsub]
      _ = 2 ^ (40 * (N + 1)) := by rw [← Nat.pow_add, Nat.mul_add, Nat.mul_one, Nat.add_comm]

theorem laneVal_zero_lane (x : ℕ) : laneVal x 0 = x % 2 ^ 40 := by
  simp [laneVal_eq_div_mod]

theorem laneVal_succ_lane (x idx : ℕ) :
    laneVal x (idx + 1) = laneVal (x / 2 ^ 40) idx := by
  have hpow : 2 ^ (40 * (idx + 1)) = 2 ^ 40 * 2 ^ (40 * idx) := by
    rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_comm (2 ^ 40)]
  rw [laneVal_eq_div_mod, laneVal_eq_div_mod, Nat.div_div_eq_div_mul, hpow]

theorem packBoard_succ_shift (N : ℕ) (f : ℕ → ℕ) :
    packBoard (N + 1) f = f 0 + 2 ^ 40 * packBoard N (fun idx => f (idx + 1)) := by
  rw [packBoard, Finset.sum_range_succ', Nat.mul_zero, Nat.pow_zero, Nat.mul_one, Nat.add_comm]
  congr 1
  rw [packBoard, Finset.mul_sum]
  refine Finset.sum_congr rfl fun idx _ => ?_
  have hpow : 2 ^ (40 * (idx + 1)) = 2 ^ 40 * 2 ^ (40 * idx) := by
    rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_comm (2 ^ 40)]
  rw [hpow, Nat.mul_left_comm]

theorem laneVal_packBoard {N : ℕ} {f : ℕ → ℕ} (hf : ∀ idx < N, f idx < 2 ^ 40)
    {idx : ℕ} (hidx : idx < N) :
    laneVal (packBoard N f) idx = f idx := by
  induction N generalizing idx f with
  | zero => omega
  | succ N ih =>
    rw [packBoard_succ_shift]
    have h0 : f 0 < 2 ^ 40 := hf 0 (Nat.zero_lt_succ N)
    have hrest : ∀ j < N, f (j + 1) < 2 ^ 40 := fun j hj => hf (j + 1) (Nat.succ_lt_succ hj)
    cases idx with
    | zero =>
      rw [laneVal_zero_lane, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0]
    | succ idx =>
      rw [laneVal_succ_lane, Nat.add_mul_div_left _ _ (by decide : 0 < 2 ^ 40),
        Nat.div_eq_of_lt h0, Nat.zero_add]
      exact ih hrest (Nat.lt_of_succ_lt_succ hidx)

theorem laneVal_packBoard_ge {N : ℕ} {f : ℕ → ℕ} (hf : ∀ idx < N, f idx < 2 ^ 40)
    {idx : ℕ} (hidx : N ≤ idx) :
    laneVal (packBoard N f) idx = 0 := by
  rw [laneVal_eq_div_mod, Nat.div_eq_of_lt]
  · simp
  · calc
      packBoard N f < 2 ^ (40 * N) := packBoard_lt hf
      _ ≤ 2 ^ (40 * idx) := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 40 hidx)

theorem eq_packBoard_of_lt {N x : ℕ} (hx : x < 2 ^ (40 * N)) :
    x = packBoard N (laneVal x) := by
  induction N generalizing x with
  | zero =>
    simp only [Nat.mul_zero, Nat.pow_zero] at hx
    have : x = 0 := Nat.lt_one_iff.mp hx
    simp [this, packBoard]
  | succ N ih =>
    rw [packBoard_succ_shift, laneVal_zero_lane]
    have hdiv_lt : x / 2 ^ 40 < 2 ^ (40 * N) := by
      rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 40)]
      calc
        x < 2 ^ (40 * (N + 1)) := hx
        _ = 2 ^ (40 * N) * 2 ^ 40 := by rw [← Nat.pow_add, Nat.mul_add, Nat.mul_one]
    have hih := ih hdiv_lt
    have hfun : (fun idx => laneVal x (idx + 1)) = laneVal (x / 2 ^ 40) := by
      funext idx
      exact laneVal_succ_lane x idx
    rw [hfun, ← hih, Nat.mod_add_div]

theorem packBoard_add (N : ℕ) (f g : ℕ → ℕ) :
    packBoard N f + packBoard N g = packBoard N (fun idx => f idx + g idx) := by
  simp only [packBoard, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun idx _ => ?_
  rw [Nat.add_mul]

theorem packBoard_mul (N c : ℕ) (f : ℕ → ℕ) :
    c * packBoard N f = packBoard N (fun idx => c * f idx) := by
  simp only [packBoard, Finset.mul_sum]
  refine Finset.sum_congr rfl fun idx _ => ?_
  rw [Nat.mul_assoc]

theorem laneVal_add_of_no_carry {N a b : ℕ}
    (ha : a < 2 ^ (40 * N)) (hb : b < 2 ^ (40 * N))
    (hnc : ∀ idx < N, laneVal a idx + laneVal b idx < 2 ^ 40) :
    a + b < 2 ^ (40 * N) ∧ ∀ idx < N, laneVal (a + b) idx = laneVal a idx + laneVal b idx := by
  have heq : a + b = packBoard N (fun idx => laneVal a idx + laneVal b idx) := by
    conv_lhs => rw [eq_packBoard_of_lt ha, eq_packBoard_of_lt hb]
    exact packBoard_add N (laneVal a) (laneVal b)
  rw [heq]
  exact ⟨packBoard_lt hnc, fun idx hidx => laneVal_packBoard hnc hidx⟩

theorem laneVal_sub_of_le {N a b : ℕ}
    (ha : a < 2 ^ (40 * N)) (hb : b < 2 ^ (40 * N))
    (hle : ∀ idx < N, laneVal b idx ≤ laneVal a idx) :
    a - b < 2 ^ (40 * N) ∧ ∀ idx < N, laneVal (a - b) idx = laneVal a idx - laneVal b idx := by
  let diffFn : ℕ → ℕ := fun idx => laneVal a idx - laneVal b idx
  have hdiff_lt : ∀ idx < N, diffFn idx < 2 ^ 40 := fun idx _ => by
    have := laneVal_lt a idx
    dsimp [diffFn]
    omega
  have hsum : b + packBoard N diffFn = a := by
    conv_lhs => rw [eq_packBoard_of_lt hb]
    rw [packBoard_add]
    have hcongr : packBoard N (fun idx => laneVal b idx + diffFn idx) = packBoard N (laneVal a) := by
      refine Finset.sum_congr rfl fun idx hidx => ?_
      rw [Finset.mem_range] at hidx
      have hle' := hle idx hidx
      dsimp [diffFn]
      rw [Nat.add_sub_of_le hle']
    rw [hcongr, ← eq_packBoard_of_lt ha]
  have heq : a - b = packBoard N diffFn := by omega
  rw [heq]
  exact ⟨packBoard_lt hdiff_lt, fun idx hidx => laneVal_packBoard hdiff_lt hidx⟩

theorem onesMask_eq_packBoard (N : ℕ) :
    onesMask N = packBoard N (fun _ => 1) := by
  have hmul : packBoard N (fun _ => 1) * LANE_MASK = 2 ^ (40 * N) - 1 := by
    induction N with
    | zero => simp [packBoard]
    | succ N ih =>
      rw [packBoard, Finset.sum_range_succ, Nat.one_mul, ← packBoard, Nat.add_mul, ih]
      have hpow : 1 ≤ 2 ^ (40 * N) := Nat.one_le_two_pow
      have hpow_mul : 2 ^ (40 * N) * 2 ^ 40 = 2 ^ (40 * (N + 1)) := by
        rw [← Nat.pow_add, Nat.mul_add, Nat.mul_one]
      have hexp : 2 ^ (40 * N) * LANE_MASK = 2 ^ (40 * (N + 1)) - 2 ^ (40 * N) := by
        rw [LANE_MASK, Nat.mul_sub_left_distrib, Nat.mul_one, hpow_mul]
      rw [hexp]
      have hle2 : 2 ^ (40 * N) ≤ 2 ^ (40 * (N + 1)) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      omega
  have hpos : 0 < LANE_MASK := by decide
  rw [onesMask, Nat.shiftLeft_eq, Nat.one_mul, ← hmul, Nat.mul_div_cancel _ hpos]

theorem guardMask_eq_packBoard (N : ℕ) :
    guardMask N = packBoard N (fun _ => 2 ^ 39) := by
  have h0 : guardMask N = onesMask N * 2 ^ 39 := Nat.shiftLeft_eq (onesMask N) 39
  rw [h0, onesMask_eq_packBoard]
  simp only [packBoard, Finset.sum_mul, Nat.one_mul]
  refine Finset.sum_congr rfl fun idx _ => ?_
  rw [Nat.mul_comm]

theorem guardMask_lt (N : ℕ) : guardMask N < 2 ^ (40 * N) := by
  rw [guardMask_eq_packBoard]
  exact packBoard_lt (fun _ _ => by decide)

theorem laneVal_guardMask {N idx : ℕ} (hidx : idx < N) :
    laneVal (guardMask N) idx = 2 ^ 39 := by
  rw [guardMask_eq_packBoard]
  exact laneVal_packBoard (fun _ _ => by decide) hidx

private theorem testBit_39_iff_le {k : ℕ} (hk : k < 2 ^ 40) :
    k.testBit 39 = true ↔ 2 ^ 39 ≤ k := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have hdiv_lt : k / 2 ^ 39 < 2 := by
    rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 39)]
    simpa [show 2 ^ 39 * 2 = 2 ^ 40 by decide] using hk
  have hmod : (k / 2 ^ 39) % 2 = k / 2 ^ 39 := Nat.mod_eq_of_lt hdiv_lt
  rw [hmod]
  constructor
  · intro h
    have h1 : k / 2 ^ 39 = 1 := by simpa using h
    have := Nat.div_mul_le_self k (2 ^ 39)
    rw [h1, Nat.one_mul] at this
    exact this
  · intro hge
    have h1 : 1 ≤ k / 2 ^ 39 := Nat.div_pos hge (by decide)
    have hdiv_eq : k / 2 ^ 39 = 1 := by omega
    rw [hdiv_eq]
    decide

private theorem testBit_laneVal_39 (x idx : ℕ) :
    (laneVal x idx).testBit 39 = x.testBit (40 * idx + 39) := by
  rw [laneVal, LANE_MASK, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one]
  simp

theorem laneVal_lt_sign_of_and_guardMask_eq_zero {N a : ℕ}
    (hguard : a &&& guardMask N = 0) :
    ∀ idx < N, laneVal a idx < 2 ^ 39 := by
  intro idx hidx
  by_contra hge
  push Not at hge
  have htb_a : a.testBit (40 * idx + 39) = true := by
    rw [← testBit_laneVal_39]
    exact (testBit_39_iff_le (laneVal_lt a idx)).mpr hge
  have htb_g : (guardMask N).testBit (40 * idx + 39) = true := by
    rw [← testBit_laneVal_39, laneVal_guardMask hidx]
    exact (testBit_39_iff_le (by decide)).mpr (le_refl _)
  have htb_and : (a &&& guardMask N).testBit (40 * idx + 39) = true := by
    rw [Nat.testBit_and, htb_a, htb_g]; rfl
  rw [hguard, Nat.zero_testBit] at htb_and
  cases htb_and

theorem laneVal_guard_check {N a b : ℕ}
    (ha : a < 2 ^ (40 * N)) (hb : b < 2 ^ (40 * N))
    (ha_lt : ∀ idx < N, laneVal a idx < 2 ^ 39)
    (hb_lt : ∀ idx < N, laneVal b idx < 2 ^ 39)
    (hcheck : ((a + guardMask N) - b) &&& guardMask N = guardMask N) :
    ∀ idx < N, laneVal b idx ≤ laneVal a idx := by
  have hadd_nc : ∀ idx < N, laneVal a idx + laneVal (guardMask N) idx < 2 ^ 40 := by
    intro idx hidx
    rw [laneVal_guardMask hidx]
    have := ha_lt idx hidx
    omega
  obtain ⟨hadd_lt, hadd_lane⟩ := laneVal_add_of_no_carry ha (guardMask_lt N) hadd_nc
  have hsub_le : ∀ idx < N, laneVal b idx ≤ laneVal (a + guardMask N) idx := by
    intro idx hidx
    rw [hadd_lane idx hidx, laneVal_guardMask hidx]
    have := hb_lt idx hidx
    omega
  obtain ⟨_, hsub_lane⟩ := laneVal_sub_of_le hadd_lt hb hsub_le
  intro idx hidx
  have htb_g : (guardMask N).testBit (40 * idx + 39) = true := by
    rw [← testBit_laneVal_39, laneVal_guardMask hidx]
    exact (testBit_39_iff_le (by decide)).mpr (le_refl _)
  have htb_sub : (((a + guardMask N) - b) &&& guardMask N).testBit (40 * idx + 39) = true := by
    rw [hcheck, htb_g]
  rw [Nat.testBit_and, Bool.and_eq_true] at htb_sub
  have htb_diff : ((a + guardMask N) - b).testBit (40 * idx + 39) = true := htb_sub.1
  rw [← testBit_laneVal_39, testBit_39_iff_le (laneVal_lt _ idx)] at htb_diff
  rw [hsub_lane idx hidx, hadd_lane idx hidx, laneVal_guardMask hidx] at htb_diff
  have hbt := hb_lt idx hidx
  omega

theorem laneVal_guard_check' {N a b : ℕ}
    (ha : a < 2 ^ (40 * N)) (hb : b < 2 ^ (40 * N))
    (hga : a &&& guardMask N = 0) (hgb : b &&& guardMask N = 0)
    (hcheck : ((a + guardMask N) - b) &&& guardMask N = guardMask N) :
    ∀ idx < N, laneVal b idx ≤ laneVal a idx :=
  laneVal_guard_check ha hb
    (laneVal_lt_sign_of_and_guardMask_eq_zero hga)
    (laneVal_lt_sign_of_and_guardMask_eq_zero hgb)
    hcheck

end SimdLanes

section RectMasksAndPacking

/-- Bitmask setting lane `r * n` (`bit 40 * n * r`) for each `r ∈ rows`. -/
def rowMask (n : ℕ) (rows : List ℕ) : ℕ :=
  rows.foldl (fun acc r => acc + (1 <<< (40 * n * r))) 0

/-- Bitmask setting lane `c` (`bit 40 * c`) for each `c ∈ cols`. -/
def colMask (cols : List ℕ) : ℕ :=
  cols.foldl (fun acc c => acc + (1 <<< (40 * c))) 0

/-- Rectangle mask `rowMask n rows * colMask cols`. -/
def rectMask (n : ℕ) (rows cols : List ℕ) : ℕ :=
  rowMask n rows * colMask cols

private theorem foldl_add_eq (α : Type*) (f : α → ℕ) (l : List α) (init : ℕ) :
    l.foldl (fun acc x => acc + f x) init = init + (l.map f).sum := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih, Nat.add_assoc]

theorem rowMask_eq_sum (n : ℕ) (rows : List ℕ) :
    rowMask n rows = (rows.map (fun r => 2 ^ (40 * n * r))).sum := by
  unfold rowMask
  rw [foldl_add_eq, Nat.zero_add]
  simp [Nat.shiftLeft_eq]

theorem colMask_eq_sum (cols : List ℕ) :
    colMask cols = (cols.map (fun c => 2 ^ (40 * c))).sum := by
  unfold colMask
  rw [foldl_add_eq, Nat.zero_add]
  simp [Nat.shiftLeft_eq]

theorem sum_range_mul (m n : ℕ) (f : ℕ → ℕ) :
    ∑ idx ∈ Finset.range (m * n), f idx =
      ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range n, f (i * n + j) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

theorem list_sum_nodup_eq_filter {α : Type*} [DecidableEq α] (l : List α) (hl : l.Nodup)
    (U : Finset α) (hsub : ∀ x ∈ l, x ∈ U) (f : α → ℕ) :
    (l.map f).sum = ∑ x ∈ U, if x ∈ l then f x else 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rcases List.nodup_cons.mp hl with ⟨ha_not, hl'⟩
    have hsub' : ∀ x ∈ l, x ∈ U := fun x hx => hsub x (List.mem_cons_of_mem a hx)
    have haU : a ∈ U := hsub a List.mem_cons_self
    rw [List.map_cons, List.sum_cons, ih hl' hsub']
    have hsplit : (∑ x ∈ U, if x ∈ a :: l then f x else 0) =
        f a + ∑ x ∈ U.erase a, if x ∈ l then f x else 0 := by
      rw [← Finset.add_sum_erase U (fun x => if x ∈ a :: l then f x else 0) haU]
      simp only [List.mem_cons_self, ↓reduceIte]
      congr 1
      refine Finset.sum_congr rfl fun x hx => ?_
      have hne : x ≠ a := (Finset.mem_erase.mp hx).1
      simp [List.mem_cons, hne]
    have herase : (∑ x ∈ U, if x ∈ l then f x else 0) =
        ∑ x ∈ U.erase a, if x ∈ l then f x else 0 := by
      rw [← Finset.add_sum_erase U (fun x => if x ∈ l then f x else 0) haU]
      simp [ha_not]
    rw [hsplit, herase]

theorem rectMask_eq_packBoard {n : ℕ} {rows cols : List ℕ}
    (hrows_nodup : rows.Nodup) (hrows_lt : ∀ r ∈ rows, r < n)
    (hcols_nodup : cols.Nodup) (hcols_lt : ∀ c ∈ cols, c < n) :
    rectMask n rows cols =
      packBoard (n * n) (fun idx => if idx / n ∈ rows ∧ idx % n ∈ cols then 1 else 0) := by
  have hrow : rowMask n rows = ∑ r ∈ Finset.range n, if r ∈ rows then 2 ^ (40 * n * r) else 0 := by
    rw [rowMask_eq_sum]
    exact list_sum_nodup_eq_filter rows hrows_nodup (Finset.range n)
      (fun r hr => Finset.mem_range.mpr (hrows_lt r hr)) _
  have hcol : colMask cols = ∑ c ∈ Finset.range n, if c ∈ cols then 2 ^ (40 * c) else 0 := by
    rw [colMask_eq_sum]
    exact list_sum_nodup_eq_filter cols hcols_nodup (Finset.range n)
      (fun c hc => Finset.mem_range.mpr (hcols_lt c hc)) _
  rw [rectMask, hrow, hcol, Finset.sum_mul]
  symm
  rw [packBoard, sum_range_mul]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c hc => ?_
  rw [Finset.mem_range] at hc
  rw [mul_add_div_self' hc, mul_add_mod_self' hc]
  by_cases h1 : r ∈ rows <;> by_cases h2 : c ∈ cols <;> simp [h1, h2]
  rw [← Nat.pow_add]
  congr 1
  ring

theorem mul_rectMask_eq_packBoard {n v : ℕ} {rows cols : List ℕ}
    (hrows_nodup : rows.Nodup) (hrows_lt : ∀ r ∈ rows, r < n)
    (hcols_nodup : cols.Nodup) (hcols_lt : ∀ c ∈ cols, c < n) :
    v * rectMask n rows cols =
      packBoard (n * n) (fun idx => if idx / n ∈ rows ∧ idx % n ∈ cols then v else 0) := by
  rw [rectMask_eq_packBoard hrows_nodup hrows_lt hcols_nodup hcols_lt, packBoard_mul]
  refine Finset.sum_congr rfl fun idx _ => ?_
  dsimp only
  split_ifs <;> simp

theorem laneVal_scale_rectMask {n v : ℕ} {rows cols : List ℕ}
    (hv : v < 2 ^ 40)
    (hrows_nodup : rows.Nodup) (hrows_lt : ∀ r ∈ rows, r < n)
    (hcols_nodup : cols.Nodup) (hcols_lt : ∀ c ∈ cols, c < n)
    {r c : ℕ} (hr : r < n) (hc : c < n) :
    laneVal (v * rectMask n rows cols) (r * n + c) =
      if r ∈ rows ∧ c ∈ cols then v else 0 := by
  rw [mul_rectMask_eq_packBoard hrows_nodup hrows_lt hcols_nodup hcols_lt]
  have hidx_lt : r * n + c < n * n := mul_add_lt_mul hr hc
  have hlt : ∀ idx < n * n, (if idx / n ∈ rows ∧ idx % n ∈ cols then v else 0) < 2 ^ 40 :=
    fun _ _ => by split_ifs <;> omega
  rw [laneVal_packBoard hlt hidx_lt, mul_add_div_self' hc, mul_add_mod_self' hc]

theorem laneVal_rectMask {n : ℕ} {rows cols : List ℕ}
    (hrows_nodup : rows.Nodup) (hrows_lt : ∀ r ∈ rows, r < n)
    (hcols_nodup : cols.Nodup) (hcols_lt : ∀ c ∈ cols, c < n)
    {r c : ℕ} (hr : r < n) (hc : c < n) :
    laneVal (rectMask n rows cols) (r * n + c) =
      if r ∈ rows ∧ c ∈ cols then 1 else 0 := by
  simpa using laneVal_scale_rectMask (v := 1) (by decide)
    hrows_nodup hrows_lt hcols_nodup hcols_lt hr hc

/-- Fast O(n) packing of objective weights `if i + j + 1 ≤ k then scale else 0`. -/
def packObjective (n k scale : ℕ) : ℕ :=
  (List.range n).foldl (fun acc i =>
    let len := min n (k - i)
    if len == 0 then acc else acc + ((scale * onesMask len) <<< (40 * n * i))) 0

theorem packObjective_eq_packBoard (n k scale : ℕ) :
    packObjective n k scale =
      packBoard (n * n) (fun idx => if idx / n + idx % n + 1 ≤ k then scale else 0) := by
  unfold packObjective
  have hfold : (List.range n).foldl (fun acc i =>
      let len := min n (k - i)
      if len == 0 then acc else acc + ((scale * onesMask len) <<< (40 * n * i))) 0 =
      (List.range n).foldl (fun acc i =>
        acc + (scale * onesMask (min n (k - i))) * 2 ^ (40 * n * i)) 0 := by
    congr 1
    funext acc i
    dsimp only
    split_ifs with h
    · have : min n (k - i) = 0 := by simpa using h
      simp [this, onesMask]
    · simp [Nat.shiftLeft_eq]
  rw [hfold, foldl_add_eq, Nat.zero_add]
  have hlist : ((List.range n).map (fun i =>
      (scale * onesMask (min n (k - i))) * 2 ^ (40 * n * i))).sum =
      ∑ i ∈ Finset.range n, (scale * onesMask (min n (k - i))) * 2 ^ (40 * n * i) := by
    rw [list_sum_nodup_eq_filter (List.range n) List.nodup_range (Finset.range n)
      (fun x hx => Finset.mem_range.mpr (List.mem_range.mp hx))]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp [List.mem_range.mpr (Finset.mem_range.mp hi)]
  rw [hlist]
  symm
  rw [packBoard, sum_range_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [onesMask_eq_packBoard, packBoard_mul, packBoard, Finset.sum_mul]
  have hsub_sum :
      ∑ j ∈ Finset.range (min n (k - i)), (scale * 1 * 2 ^ (40 * j)) * 2 ^ (40 * n * i) =
      ∑ j ∈ Finset.range n,
        (if j < min n (k - i) then scale * 2 ^ (40 * (i * n + j)) else 0) := by
    have hsplit : ∑ j ∈ Finset.range n,
        (if j < min n (k - i) then scale * 2 ^ (40 * (i * n + j)) else 0) =
        ∑ j ∈ (Finset.range n).filter (· < min n (k - i)), scale * 2 ^ (40 * (i * n + j)) := by
      rw [Finset.sum_filter]
    rw [hsplit]
    have hfilt : (Finset.range n).filter (· < min n (k - i)) = Finset.range (min n (k - i)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [hfilt]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Nat.mul_one, Nat.mul_assoc, ← Nat.pow_add]
    congr 2
    ring
  rw [hsub_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  rw [mul_add_div_self' hj, mul_add_mod_self' hj]
  have hiff : j < min n (k - i) ↔ i + j + 1 ≤ k := by omega
  by_cases h : i + j + 1 ≤ k
  · have h' : j < min n (k - i) := hiff.mpr h
    simp [h, h']
  · have h' : ¬ j < min n (k - i) := fun hc => h (hiff.mp hc)
    simp [h, h']

/-- Pack `1` into each lane `p.1 * n + p.2` for `p ∈ allowed`. -/
def packAllowedSum (n : ℕ) (allowed : List (ℕ × ℕ)) : ℕ :=
  allowed.foldl (fun acc p => acc + (1 <<< (40 * (p.1 * n + p.2)))) 0

theorem packAllowedSum_eq_packBoard {n : ℕ} {allowed : List (ℕ × ℕ)}
    (h_nodup : allowed.Nodup) (h_bounds : ∀ p ∈ allowed, p.1 < n ∧ p.2 < n) :
    packAllowedSum n allowed =
      packBoard (n * n) (fun idx => if (idx / n, idx % n) ∈ allowed then 1 else 0) := by
  unfold packAllowedSum
  rw [foldl_add_eq, Nat.zero_add]
  simp only [Nat.shiftLeft_eq, Nat.one_mul]
  have hprod_mem : ∀ p ∈ allowed, p ∈ Finset.range n ×ˢ Finset.range n := by
    intro p hp
    have ⟨h1, h2⟩ := h_bounds p hp
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr h1, Finset.mem_range.mpr h2⟩
  rw [list_sum_nodup_eq_filter allowed h_nodup (Finset.range n ×ˢ Finset.range n) hprod_mem]
  symm
  rw [packBoard, sum_range_mul, ← Finset.sum_product']
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
  have hpair : ((p.1 * n + p.2) / n, (p.1 * n + p.2) % n) = p := by
    ext <;> simp [mul_add_div_self' hp.2, mul_add_mod_self' hp.2]
  rw [hpair]
  split_ifs <;> simp

theorem packNonAllowedReq_eq_packBoard {n k scale gap : ℕ} {allowed : List (ℕ × ℕ)}
    (h_nodup : allowed.Nodup) (h_bounds : ∀ p ∈ allowed, p.1 < n ∧ p.2 < n) :
    packObjective n k scale + (gap + 1) * (onesMask (n * n) - packAllowedSum n allowed) =
      packBoard (n * n) (fun idx =>
        (if idx / n + idx % n + 1 ≤ k then scale else 0) +
        (if (idx / n, idx % n) ∈ allowed then 0 else gap + 1)) := by
  have hones := onesMask_eq_packBoard (n * n)
  have hall := packAllowedSum_eq_packBoard h_nodup h_bounds
  have hall_bnd : ∀ idx < n * n,
      (if (idx / n, idx % n) ∈ allowed then 1 else 0) < 2 ^ 40 := fun _ _ => by
    have h0 : (0 : ℕ) < 2 ^ 40 := by decide
    have h1 : (1 : ℕ) < 2 ^ 40 := by decide
    split_ifs <;> assumption
  have hones_lt : onesMask (n * n) < 2 ^ (40 * (n * n)) := by
    rw [hones]
    exact packBoard_lt (fun _ _ => by decide)
  have hall_lt : packAllowedSum n allowed < 2 ^ (40 * (n * n)) := by
    rw [hall]
    exact packBoard_lt hall_bnd
  have hle : ∀ idx < n * n,
      laneVal (packAllowedSum n allowed) idx ≤ laneVal (onesMask (n * n)) idx := by
    intro idx hidx
    rw [hones, hall,
      laneVal_packBoard (f := fun _ => 1) (fun _ _ => by decide) hidx,
      laneVal_packBoard (f := fun idx => if (idx / n, idx % n) ∈ allowed then 1 else 0) hall_bnd hidx]
    split_ifs <;> decide
  have hsub_eq : onesMask (n * n) - packAllowedSum n allowed =
      packBoard (n * n) (fun idx => if (idx / n, idx % n) ∈ allowed then 0 else 1) := by
    rw [eq_packBoard_of_lt (laneVal_sub_of_le hones_lt hall_lt hle).1]
    refine Finset.sum_congr rfl fun idx hidx => ?_
    rw [Finset.mem_range] at hidx
    rw [(laneVal_sub_of_le hones_lt hall_lt hle).2 idx hidx]
    rw [hones, hall,
      laneVal_packBoard (f := fun _ => 1) (fun _ _ => by decide) hidx,
      laneVal_packBoard (f := fun idx => if (idx / n, idx % n) ∈ allowed then 1 else 0) hall_bnd hidx]
    dsimp only
    split_ifs <;> simp
  rw [packObjective_eq_packBoard, hsub_eq, packBoard_mul, packBoard_add]
  refine Finset.sum_congr rfl fun idx _ => ?_
  dsimp only
  split_ifs <;> simp

end RectMasksAndPacking

section AbstractLPDual

/-- A cell table `T` is valid for clique family `C` and selector family `S`
    if all cells lie in `{0..n-1} × {0..n-1}` and every rectangle `C[c] × S[s]`
    intersects `T` in exactly one cell. -/
def ValidTableFor (n : ℕ) (C S : List (List ℕ)) (T : Finset (ℕ × ℕ)) : Prop :=
  (∀ p ∈ T, p.1 < n ∧ p.2 < n) ∧
  ∀ c < C.length, ∀ s < S.length,
    (T.filter (fun p => p.1 ∈ C[c]?.getD [] ∧ p.2 ∈ S[s]?.getD [])).card = 1

/-- Cells `(i, j) ∈ T` of bayonet length at most `k` (`i + j + 1 ≤ k`). -/
def shortCells (k : ℕ) (T : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  T.filter (fun p => p.1 + p.2 + 1 ≤ k)

theorem shortCells_zero (T : Finset (ℕ × ℕ)) : (shortCells 0 T).card = 0 := by
  simp [shortCells]

theorem shortCells_mono {m k : ℕ} (hmk : m ≤ k) (T : Finset (ℕ × ℕ)) :
    (shortCells m T).card ≤ (shortCells k T).card := by
  refine Finset.card_le_card fun p hp => ?_
  simp only [shortCells, Finset.mem_filter] at hp ⊢
  exact ⟨hp.1, le_trans hp.2 hmk⟩

theorem shortCells_le_card_add_two {m : ℕ} {T : Finset (ℕ × ℕ)} (hcard : T.card ≤ m + 2) :
    (shortCells m T).card ≤ m + 2 :=
  le_trans (Finset.card_filter_le _ _) hcard

/-- Fundamental LP dual identity: for any table `T` hitting every rectangle in 1 cell,
    the sum of dual loads over `T` equals the total rectangle weight. -/
theorem abstract_lp_dual_identity
    {n : ℕ} {C S : List (List ℕ)} {T : Finset (ℕ × ℕ)}
    (hT : ValidTableFor n C S T) (w : ℕ → ℕ → ℤ) :
    (∑ p ∈ T, ∑ c ∈ Finset.range C.length, ∑ s ∈ Finset.range S.length,
      if p.1 ∈ C[c]?.getD [] ∧ p.2 ∈ S[s]?.getD [] then w c s else 0) =
    ∑ c ∈ Finset.range C.length, ∑ s ∈ Finset.range S.length, w c s := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c hc => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [Finset.mem_range] at hc hs
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul, hT.2 c hc s hs, Nat.cast_one, one_mul]

/-- Fundamental LP dual cardinality bound: if `surplus(p) ≥ 0` on all cells of `{0..n-1}^2`
    and `totalWeight < scale * bound`, then `|T ∩ short_k| < bound`. -/
theorem abstract_lp_dual_bound
    {n k scale bound : ℕ}
    {C S : List (List ℕ)} {T : Finset (ℕ × ℕ)}
    (hT : ValidTableFor n C S T)
    (w : ℕ → ℕ → ℤ)
    (hsurplus : ∀ p : ℕ × ℕ, p.1 < n → p.2 < n →
      (if p.1 + p.2 + 1 ≤ k then (scale : ℤ) else 0) ≤
        ∑ c ∈ Finset.range C.length, ∑ s ∈ Finset.range S.length,
          if p.1 ∈ C[c]?.getD [] ∧ p.2 ∈ S[s]?.getD [] then w c s else 0)
    (htotal : ∑ c ∈ Finset.range C.length, ∑ s ∈ Finset.range S.length, w c s <
      (scale : ℤ) * (bound : ℤ)) :
    (shortCells k T).card < bound := by
  let load : ℕ × ℕ → ℤ := fun p =>
    ∑ c ∈ Finset.range C.length, ∑ s ∈ Finset.range S.length,
      if p.1 ∈ C[c]?.getD [] ∧ p.2 ∈ S[s]?.getD [] then w c s else 0
  let obj : ℕ × ℕ → ℤ := fun p => if p.1 + p.2 + 1 ≤ k then (scale : ℤ) else 0
  have hsum_le : ∑ p ∈ T, obj p ≤ ∑ p ∈ T, load p := by
    refine Finset.sum_le_sum fun p hp => ?_
    exact hsurplus p (hT.1 p hp).1 (hT.1 p hp).2
  have hobj_eq : ∑ p ∈ T, obj p = (scale : ℤ) * ((shortCells k T).card : ℤ) := by
    simp only [obj, shortCells, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hload_eq : ∑ p ∈ T, load p =
      ∑ c ∈ Finset.range C.length, ∑ s ∈ Finset.range S.length, w c s :=
    abstract_lp_dual_identity hT w
  have hmul_lt : (scale : ℤ) * ((shortCells k T).card : ℤ) < (scale : ℤ) * (bound : ℤ) :=
    lt_of_le_of_lt (hobj_eq ▸ hload_eq ▸ hsum_le) htotal
  have hcard_lt : ((shortCells k T).card : ℤ) < (bound : ℤ) := by
    nlinarith
  exact Int.ofNat_lt.mp hcard_lt

/-- Fundamental LP dual allowed-cell pruning: if `surplus(p) ≥ 0` on all cells,
    `surplus(p) > totalWeight - scale * targetCount` outside `allowed`, and `|T ∩ short_k| ≥ targetCount`,
    then every cell of `T` must belong to `allowed`. -/
theorem abstract_lp_dual_allowed
    {n k scale targetCount : ℕ}
    {C S : List (List ℕ)} {T : Finset (ℕ × ℕ)}
    (hT : ValidTableFor n C S T)
    (w : ℕ → ℕ → ℤ)
    (allowed : List (ℕ × ℕ))
    (hsurplus_nonneg : ∀ p : ℕ × ℕ, p.1 < n → p.2 < n →
      (if p.1 + p.2 + 1 ≤ k then (scale : ℤ) else 0) ≤
        ∑ c ∈ Finset.range C.length, ∑ s ∈ Finset.range S.length,
          if p.1 ∈ C[c]?.getD [] ∧ p.2 ∈ S[s]?.getD [] then w c s else 0)
    (hsurplus_prune : ∀ p : ℕ × ℕ, p.1 < n → p.2 < n → p ∉ allowed →
      (∑ c ∈ Finset.range C.length, ∑ s ∈ Finset.range S.length, w c s) -
          (scale : ℤ) * (targetCount : ℤ) + 1 ≤
        (∑ c ∈ Finset.range C.length, ∑ s ∈ Finset.range S.length,
          if p.1 ∈ C[c]?.getD [] ∧ p.2 ∈ S[s]?.getD [] then w c s else 0) -
          (if p.1 + p.2 + 1 ≤ k then (scale : ℤ) else 0))
    (htarget : targetCount ≤ (shortCells k T).card) :
    ∀ p ∈ T, p ∈ allowed := by
  let load : ℕ × ℕ → ℤ := fun p =>
    ∑ c ∈ Finset.range C.length, ∑ s ∈ Finset.range S.length,
      if p.1 ∈ C[c]?.getD [] ∧ p.2 ∈ S[s]?.getD [] then w c s else 0
  let obj : ℕ × ℕ → ℤ := fun p => if p.1 + p.2 + 1 ≤ k then (scale : ℤ) else 0
  let surplus : ℕ × ℕ → ℤ := fun p => load p - obj p
  intro q hq
  by_contra hq_not
  have hsurp_nonneg : ∀ p ∈ T, 0 ≤ surplus p := fun p hp => by
    have := hsurplus_nonneg p (hT.1 p hp).1 (hT.1 p hp).2
    dsimp [surplus, load, obj]
    linarith
  have hq_le_sum : surplus q ≤ ∑ p ∈ T, surplus p :=
    Finset.single_le_sum hsurp_nonneg hq
  have hsum_split : ∑ p ∈ T, obj p + ∑ p ∈ T, surplus p = ∑ p ∈ T, load p := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => by dsimp [surplus]; ring
  have hload_eq : ∑ p ∈ T, load p =
      ∑ c ∈ Finset.range C.length, ∑ s ∈ Finset.range S.length, w c s :=
    abstract_lp_dual_identity hT w
  have hobj_eq : ∑ p ∈ T, obj p = (scale : ℤ) * ((shortCells k T).card : ℤ) := by
    simp only [obj, shortCells, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hobj_ge : (scale : ℤ) * (targetCount : ℤ) ≤ ∑ p ∈ T, obj p := by
    rw [hobj_eq]
    have ht : (targetCount : ℤ) ≤ ((shortCells k T).card : ℤ) := Int.ofNat_le.mpr htarget
    exact mul_le_mul_of_nonneg_left ht (Int.natCast_nonneg scale)
  have hq_prune := hsurplus_prune q (hT.1 q hq).1 (hT.1 q hq).2 hq_not
  dsimp [surplus, load, obj] at hq_le_sum hsum_split hq_prune
  linarith

end AbstractLPDual

section TraceAndVerifiers

/-- A signed rectangle-weight update `(cIdx, sIdx, ±mag)`. -/
structure DualDelta where
  cIdx : ℕ
  sIdx : ℕ
  pos : Bool
  mag : ℕ
  deriving DecidableEq, Repr

/-- Running SIMD state for incremental dual certificate replay. -/
structure DualState where
  posBoard : ℕ
  negBoard : ℕ
  totalPos : ℕ
  totalNeg : ℕ
  deriving DecidableEq, Repr

/-- One interval step `[a, b]` certified at threshold `k` in `EXCESS_72_COMPACT`. -/
structure ExcessStep where
  a : ℕ
  b : ℕ
  k : ℕ
  deltas : List DualDelta
  deriving DecidableEq, Repr

/-- Check that a list of indices lies in `{0..n-1}` and has no duplicates. -/
def validIndexList (n : ℕ) (l : List ℕ) : Bool :=
  l.all (· < n) && decide l.Nodup

/-- Check that every clique and selector list is nodup and bounded by `n`. -/
def validFamilies (n : ℕ) (C S : List (List ℕ)) : Bool :=
  C.all (validIndexList n) && S.all (validIndexList n)

theorem validIndexList_spec {n : ℕ} {l : List ℕ} (h : validIndexList n l = true) :
    l.Nodup ∧ ∀ x ∈ l, x < n := by
  simp only [validIndexList, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact ⟨h.2, fun x hx => by simpa using h.1 x hx⟩

theorem validFamilies_spec {n : ℕ} {C S : List (List ℕ)} (h : validFamilies n C S = true) :
    (∀ c ∈ C, c.Nodup ∧ ∀ r ∈ c, r < n) ∧
    (∀ s ∈ S, s.Nodup ∧ ∀ c ∈ s, c < n) := by
  simp only [validFamilies, Bool.and_eq_true, List.all_eq_true] at h
  exact ⟨fun c hc => validIndexList_spec (h.1 c hc),
         fun s hs => validIndexList_spec (h.2 s hs)⟩

/-- Replay a list of rectangle deltas onto `st`, checking rectangle indices are in bounds. -/
def stepDeltas (rowMasks colMasks : List ℕ) (st : DualState) : List DualDelta → Option DualState
  | [] => some st
  | d :: ds =>
    match rowMasks[d.cIdx]?, colMasks[d.sIdx]? with
    | some rm, some cm =>
      let rect := if d.mag == 0 then 0 else d.mag * (rm * cm)
      let st' : DualState :=
        if d.pos then
          { st with posBoard := st.posBoard + rect, totalPos := st.totalPos + d.mag }
        else
          { st with negBoard := st.negBoard + rect, totalNeg := st.totalNeg + d.mag }
      stepDeltas rowMasks colMasks st' ds
    | _, _ => none

/-- Total positive weight assigned to `(c, s)` by `ds`. -/
def weightPos : List DualDelta → ℕ → ℕ → ℕ
  | [], _, _ => 0
  | d :: ds, c, s =>
    (if d.cIdx = c ∧ d.sIdx = s ∧ d.pos = true then d.mag else 0) + weightPos ds c s

/-- Total negative weight assigned to `(c, s)` by `ds`. -/
def weightNeg : List DualDelta → ℕ → ℕ → ℕ
  | [], _, _ => 0
  | d :: ds, c, s =>
    (if d.cIdx = c ∧ d.sIdx = s ∧ d.pos = false then d.mag else 0) + weightNeg ds c s

/-- Net integer weight `(weightPos - weightNeg) : ℤ` assigned to `(c, s)` by `ds`. -/
def netWeight (ds : List DualDelta) (c s : ℕ) : ℤ :=
  (weightPos ds c s : ℤ) - (weightNeg ds c s : ℤ)

/-- Total positive cell load on cell `idx` from `ds`. -/
def loadPos (C S : List (List ℕ)) (ds : List DualDelta) (n idx : ℕ) : ℕ :=
  ∑ c ∈ Finset.range C.length, ∑ s ∈ Finset.range S.length,
    if idx / n ∈ C[c]?.getD [] ∧ idx % n ∈ S[s]?.getD [] then weightPos ds c s else 0

/-- Total negative cell load on cell `idx` from `ds`. -/
def loadNeg (C S : List (List ℕ)) (ds : List DualDelta) (n idx : ℕ) : ℕ :=
  ∑ c ∈ Finset.range C.length, ∑ s ∈ Finset.range S.length,
    if idx / n ∈ C[c]?.getD [] ∧ idx % n ∈ S[s]?.getD [] then weightNeg ds c s else 0

theorem weightPos_append (ds₁ ds₂ : List DualDelta) (c s : ℕ) :
    weightPos (ds₁ ++ ds₂) c s = weightPos ds₁ c s + weightPos ds₂ c s := by
  induction ds₁ with
  | nil => simp [weightPos]
  | cons d ds₁ ih =>
    simp only [List.cons_append, weightPos, ih, Nat.add_assoc]

theorem weightNeg_append (ds₁ ds₂ : List DualDelta) (c s : ℕ) :
    weightNeg (ds₁ ++ ds₂) c s = weightNeg ds₁ c s + weightNeg ds₂ c s := by
  induction ds₁ with
  | nil => simp [weightNeg]
  | cons d ds₁ ih =>
    simp only [List.cons_append, weightNeg, ih, Nat.add_assoc]

theorem loadPos_le_sum {C S : List (List ℕ)} {ds : List DualDelta} {n idx : ℕ} :
    loadPos C S ds n idx ≤
      ∑ c ∈ Finset.range C.length, ∑ s ∈ Finset.range S.length, weightPos ds c s := by
  refine Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun s _ => ?_
  split_ifs <;> omega

theorem loadNeg_le_sum {C S : List (List ℕ)} {ds : List DualDelta} {n idx : ℕ} :
    loadNeg C S ds n idx ≤
      ∑ c ∈ Finset.range C.length, ∑ s ∈ Finset.range S.length, weightNeg ds c s := by
  refine Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun s _ => ?_
  split_ifs <;> omega

theorem net_load_eq_sub {C S : List (List ℕ)} {ds : List DualDelta} {n : ℕ}
    {p : ℕ × ℕ} (hp2 : p.2 < n) :
    (∑ c ∈ Finset.range C.length, ∑ s ∈ Finset.range S.length,
      if p.1 ∈ C[c]?.getD [] ∧ p.2 ∈ S[s]?.getD [] then netWeight ds c s else 0) =
    (loadPos C S ds n (p.1 * n + p.2) : ℤ) - (loadNeg C S ds n (p.1 * n + p.2) : ℤ) := by
  simp only [loadPos, loadNeg, mul_add_div_self' hp2, mul_add_mod_self' hp2, Nat.cast_sum]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  split_ifs <;> simp [netWeight]

theorem stepDeltas_append (rowMasks colMasks : List ℕ) (st : DualState)
    (ds₁ ds₂ : List DualDelta) :
    stepDeltas rowMasks colMasks st (ds₁ ++ ds₂) =
      (stepDeltas rowMasks colMasks st ds₁).bind (fun st' =>
        stepDeltas rowMasks colMasks st' ds₂) := by
  induction ds₁ generalizing st with
  | nil => simp [stepDeltas]
  | cons d ds₁ ih =>
    simp only [List.cons_append, stepDeltas]
    cases rowMasks[d.cIdx]? with
    | none => simp
    | some rm =>
      cases colMasks[d.sIdx]? with
      | none => simp
      | some cm => exact ih _

private theorem stepDeltas_cons_spec
    {n : ℕ} {C S : List (List ℕ)} (hfam : validFamilies n C S = true)
    (d : DualDelta) (hd_c : d.cIdx < C.length) (hd_s : d.sIdx < S.length) :
    d.mag * (rowMask n (C[d.cIdx]?.getD []) * colMask (S[d.sIdx]?.getD [])) =
      packBoard (n * n) (fun idx =>
        if idx / n ∈ C[d.cIdx]?.getD [] ∧ idx % n ∈ S[d.sIdx]?.getD [] then d.mag else 0) := by
  have ⟨hC, hS⟩ := validFamilies_spec hfam
  have hCmem : C[d.cIdx]?.getD [] ∈ C := by
    have hget : C[d.cIdx]? = some (C[d.cIdx]'hd_c) := List.getElem?_eq_getElem hd_c
    rw [hget, Option.getD_some]
    exact List.getElem_mem hd_c
  have hSmem : S[d.sIdx]?.getD [] ∈ S := by
    have hget : S[d.sIdx]? = some (S[d.sIdx]'hd_s) := List.getElem?_eq_getElem hd_s
    rw [hget, Option.getD_some]
    exact List.getElem_mem hd_s
  have ⟨hCn, hCb⟩ := hC _ hCmem
  have ⟨hSn, hSb⟩ := hS _ hSmem
  exact mul_rectMask_eq_packBoard hCn hCb hSn hSb

/-- Invariant linking `stepDeltas` on `(rowMask, colMask)` to `packBoard` of `loadPos` and `loadNeg`. -/
theorem stepDeltas_spec
    {n : ℕ} {C S : List (List ℕ)} (hfam : validFamilies n C S = true)
    (init st : DualState) (ds : List DualDelta)
    (hstep : stepDeltas (C.map (rowMask n)) (S.map colMask) init ds = some st) :
    st.posBoard = init.posBoard + packBoard (n * n) (loadPos C S ds n) ∧
    st.negBoard = init.negBoard + packBoard (n * n) (loadNeg C S ds n) ∧
    st.totalPos = init.totalPos +
      ∑ c ∈ Finset.range C.length, ∑ s ∈ Finset.range S.length, weightPos ds c s ∧
    st.totalNeg = init.totalNeg +
      ∑ c ∈ Finset.range C.length, ∑ s ∈ Finset.range S.length, weightNeg ds c s := by
  induction ds generalizing init with
  | nil =>
    simp only [stepDeltas, Option.some.injEq] at hstep
    subst hstep
    simp [loadPos, loadNeg, weightPos, weightNeg, packBoard]
  | cons d ds ih =>
    simp only [stepDeltas] at hstep
    cases hrm : (C.map (rowMask n))[d.cIdx]? with
    | none => simp [hrm] at hstep
    | some rm =>
      cases hcm : (S.map colMask)[d.sIdx]? with
      | none => simp [hrm, hcm] at hstep
      | some cm =>
        simp only [hrm, hcm] at hstep
        rcases List.getElem?_eq_some_iff.mp hrm with ⟨hd_c_map, hrm_val⟩
        rcases List.getElem?_eq_some_iff.mp hcm with ⟨hd_s_map, hcm_val⟩
        have hd_c : d.cIdx < C.length := by simpa using hd_c_map
        have hd_s : d.sIdx < S.length := by simpa using hd_s_map
        have hrm_eq : rm = rowMask n (C[d.cIdx]?.getD []) := by
          rw [← hrm_val, List.getElem_map, List.getElem?_eq_getElem hd_c, Option.getD_some]
        have hcm_eq : cm = colMask (S[d.sIdx]?.getD []) := by
          rw [← hcm_val, List.getElem_map, List.getElem?_eq_getElem hd_s, Option.getD_some]
        have hrect_val : (if d.mag == 0 then 0 else d.mag * (rm * cm)) =
            d.mag * (rowMask n (C[d.cIdx]?.getD []) * colMask (S[d.sIdx]?.getD [])) := by
          rw [hrm_eq, hcm_eq]
          split_ifs with h0
          · have : d.mag = 0 := by simpa using h0
            simp [this]
          · rfl
        have hrect_pb := stepDeltas_cons_spec hfam d hd_c hd_s
        have hsingle_sum_pos :
            (∑ c ∈ Finset.range C.length, ∑ s ∈ Finset.range S.length,
              if d.cIdx = c ∧ d.sIdx = s ∧ d.pos = true then d.mag else 0) =
            if d.pos = true then d.mag else 0 := by
          have hc_mem : d.cIdx ∈ Finset.range C.length := Finset.mem_range.mpr hd_c
          have hs_mem : d.sIdx ∈ Finset.range S.length := Finset.mem_range.mpr hd_s
          rw [Finset.sum_eq_single d.cIdx]
          · rw [Finset.sum_eq_single d.sIdx]
            · simp
            · intro s _ hs; simp [hs.symm]
            · intro hs; exact absurd hs_mem hs
          · intro c _ hc; simp [hc.symm]
          · intro hc; exact absurd hc_mem hc
        have hsingle_sum_neg :
            (∑ c ∈ Finset.range C.length, ∑ s ∈ Finset.range S.length,
              if d.cIdx = c ∧ d.sIdx = s ∧ d.pos = false then d.mag else 0) =
            if d.pos = false then d.mag else 0 := by
          have hc_mem : d.cIdx ∈ Finset.range C.length := Finset.mem_range.mpr hd_c
          have hs_mem : d.sIdx ∈ Finset.range S.length := Finset.mem_range.mpr hd_s
          rw [Finset.sum_eq_single d.cIdx]
          · rw [Finset.sum_eq_single d.sIdx]
            · simp
            · intro s _ hs; simp [hs.symm]
            · intro hs; exact absurd hs_mem hs
          · intro c _ hc; simp [hc.symm]
          · intro hc; exact absurd hc_mem hc
        have hload_pos_split :
            packBoard (n * n) (loadPos C S (d :: ds) n) =
              (if d.pos = true then packBoard (n * n) (fun idx =>
                if idx / n ∈ C[d.cIdx]?.getD [] ∧ idx % n ∈ S[d.sIdx]?.getD [] then d.mag else 0)
               else 0) +
              packBoard (n * n) (loadPos C S ds n) := by
          have hload_fn : ∀ idx, loadPos C S (d :: ds) n idx =
              (if d.pos = true then
                (if idx / n ∈ C[d.cIdx]?.getD [] ∧ idx % n ∈ S[d.sIdx]?.getD [] then d.mag else 0)
               else 0) + loadPos C S ds n idx := by
            intro idx
            simp only [loadPos, weightPos]
            have hadd : ∀ c s,
                (if idx / n ∈ C[c]?.getD [] ∧ idx % n ∈ S[s]?.getD [] then
                  (if d.cIdx = c ∧ d.sIdx = s ∧ d.pos = true then d.mag else 0) + weightPos ds c s
                else 0) =
                (if idx / n ∈ C[c]?.getD [] ∧ idx % n ∈ S[s]?.getD [] then
                  if d.cIdx = c ∧ d.sIdx = s ∧ d.pos = true then d.mag else 0 else 0) +
                (if idx / n ∈ C[c]?.getD [] ∧ idx % n ∈ S[s]?.getD [] then
                  weightPos ds c s else 0) := by
              intro c s; split_ifs <;> simp
            simp only [hadd, Finset.sum_add_distrib]
            congr 1
            rw [Finset.sum_eq_single d.cIdx]
            · rw [Finset.sum_eq_single d.sIdx]
              · by_cases hp : d.pos = true <;> by_cases hcov :
                    idx / n ∈ C[d.cIdx]?.getD [] ∧ idx % n ∈ S[d.sIdx]?.getD [] <;>
                  simp [hp, hcov]
              · intro s _ hs; simp [hs.symm]
              · intro hs; exact absurd (Finset.mem_range.mpr hd_s) hs
            · intro c _ hc; simp [hc.symm]
            · intro hc; exact absurd (Finset.mem_range.mpr hd_c) hc
          simp only [packBoard, hload_fn, Nat.add_mul, Finset.sum_add_distrib]
          congr 1
          by_cases hp : d.pos = true <;> simp [hp]
        have hload_neg_split :
            packBoard (n * n) (loadNeg C S (d :: ds) n) =
              (if d.pos = false then packBoard (n * n) (fun idx =>
                if idx / n ∈ C[d.cIdx]?.getD [] ∧ idx % n ∈ S[d.sIdx]?.getD [] then d.mag else 0)
               else 0) +
              packBoard (n * n) (loadNeg C S ds n) := by
          have hload_fn : ∀ idx, loadNeg C S (d :: ds) n idx =
              (if d.pos = false then
                (if idx / n ∈ C[d.cIdx]?.getD [] ∧ idx % n ∈ S[d.sIdx]?.getD [] then d.mag else 0)
               else 0) + loadNeg C S ds n idx := by
            intro idx
            simp only [loadNeg, weightNeg]
            have hadd : ∀ c s,
                (if idx / n ∈ C[c]?.getD [] ∧ idx % n ∈ S[s]?.getD [] then
                  (if d.cIdx = c ∧ d.sIdx = s ∧ d.pos = false then d.mag else 0) + weightNeg ds c s
                else 0) =
                (if idx / n ∈ C[c]?.getD [] ∧ idx % n ∈ S[s]?.getD [] then
                  if d.cIdx = c ∧ d.sIdx = s ∧ d.pos = false then d.mag else 0 else 0) +
                (if idx / n ∈ C[c]?.getD [] ∧ idx % n ∈ S[s]?.getD [] then
                  weightNeg ds c s else 0) := by
              intro c s; split_ifs <;> simp
            simp only [hadd, Finset.sum_add_distrib]
            congr 1
            rw [Finset.sum_eq_single d.cIdx]
            · rw [Finset.sum_eq_single d.sIdx]
              · by_cases hp : d.pos = false <;> by_cases hcov :
                    idx / n ∈ C[d.cIdx]?.getD [] ∧ idx % n ∈ S[d.sIdx]?.getD [] <;>
                  simp [hp, hcov]
              · intro s _ hs; simp [hs.symm]
              · intro hs; exact absurd (Finset.mem_range.mpr hd_s) hs
            · intro c _ hc; simp [hc.symm]
            · intro hc; exact absurd (Finset.mem_range.mpr hd_c) hc
          simp only [packBoard, hload_fn, Nat.add_mul, Finset.sum_add_distrib]
          congr 1
          by_cases hp : d.pos = false <;> simp [hp]
        have hsum_pos_split :
            (∑ c ∈ Finset.range C.length, ∑ s ∈ Finset.range S.length, weightPos (d :: ds) c s) =
            (if d.pos = true then d.mag else 0) +
            ∑ c ∈ Finset.range C.length, ∑ s ∈ Finset.range S.length, weightPos ds c s := by
          simp only [weightPos, Finset.sum_add_distrib, hsingle_sum_pos]
        have hsum_neg_split :
            (∑ c ∈ Finset.range C.length, ∑ s ∈ Finset.range S.length, weightNeg (d :: ds) c s) =
            (if d.pos = false then d.mag else 0) +
            ∑ c ∈ Finset.range C.length, ∑ s ∈ Finset.range S.length, weightNeg ds c s := by
          simp only [weightNeg, Finset.sum_add_distrib, hsingle_sum_neg]
        cases hd_pos : d.pos
        · simp only [hd_pos, Bool.false_eq_true, ↓reduceIte] at hstep hload_pos_split hload_neg_split hsum_pos_split hsum_neg_split
          obtain ⟨ih1, ih2, ih3, ih4⟩ := ih _ hstep
          refine ⟨?_, ?_, ?_, ?_⟩
          · rw [ih1, hload_pos_split, Nat.zero_add]
          · rw [ih2, hload_neg_split, hrect_val, hrect_pb]; ring
          · rw [ih3, hsum_pos_split, Nat.zero_add]
          · rw [ih4, hsum_neg_split]; ring
        · simp only [hd_pos, Bool.true_eq_false, ↓reduceIte] at hstep hload_pos_split hload_neg_split hsum_pos_split hsum_neg_split
          obtain ⟨ih1, ih2, ih3, ih4⟩ := ih _ hstep
          dsimp only at ih1 ih2 ih3 ih4
          refine ⟨?_, ?_, ?_, ?_⟩
          · rw [ih1, hload_pos_split, hrect_val, hrect_pb]; ring
          · rw [ih2, hload_neg_split, Nat.zero_add]
          · rw [ih3, hsum_pos_split]; ring
          · rw [ih4, hsum_neg_split, Nat.zero_add]

/-- Core SIMD guard-mask nonnegativity check on `posBoard` vs `negBoard + reqBoard`. -/
def checkStateSurplusSIMD
    (gMask : ℕ) (st : DualState) (reqBoard maxReq : ℕ) : Bool :=
  (st.totalPos < LANE_BASE) &&
  (st.totalNeg + maxReq < LANE_BASE) &&
  ((st.posBoard &&& gMask) == 0) &&
  (((st.negBoard + reqBoard) &&& gMask) == 0) &&
  ((((st.posBoard + gMask) - (st.negBoard + reqBoard)) &&& gMask) == gMask)

theorem checkStateSurplusSIMD_sound
    {n : ℕ} {C S : List (List ℕ)} (hfam : validFamilies n C S = true)
    {ds : List DualDelta} {st : DualState}
    (hstep : stepDeltas (C.map (rowMask n)) (S.map colMask) ⟨0, 0, 0, 0⟩ ds = some st)
    {req : ℕ → ℕ} {reqBoard maxReq : ℕ}
    (hreq_eq : reqBoard = packBoard (n * n) req)
    (hreq_le : ∀ idx < n * n, req idx ≤ maxReq)
    (hcheck : checkStateSurplusSIMD (guardMask (n * n)) st reqBoard maxReq = true) :
    ∀ idx < n * n, loadNeg C S ds n idx + req idx ≤ loadPos C S ds n idx := by
  obtain ⟨hpos_eq, hneg_eq, htp_eq, htn_eq⟩ := stepDeltas_spec hfam _ _ ds hstep
  dsimp only at hpos_eq hneg_eq htp_eq htn_eq
  simp only [Nat.zero_add] at hpos_eq hneg_eq htp_eq htn_eq
  simp only [checkStateSurplusSIMD, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcheck
  rcases hcheck with ⟨⟨⟨⟨htp_lt, htn_lt⟩, hga⟩, hgb⟩, hguard⟩
  rw [LANE_BASE] at htp_lt htn_lt
  have hloadPos_lt : ∀ idx < n * n, loadPos C S ds n idx < 2 ^ 40 := fun idx _ =>
    lt_of_le_of_lt loadPos_le_sum (htp_eq ▸ htp_lt)
  have hloadNegReq_lt : ∀ idx < n * n, loadNeg C S ds n idx + req idx < 2 ^ 40 := fun idx hidx => by
    have h1 := loadNeg_le_sum (C := C) (S := S) (ds := ds) (n := n) (idx := idx)
    have h2 := hreq_le idx hidx
    rw [htn_eq] at htn_lt
    exact lt_of_le_of_lt (Nat.add_le_add h1 h2) htn_lt
  have hpos_lt : st.posBoard < 2 ^ (40 * (n * n)) := by
    rw [hpos_eq]; exact packBoard_lt hloadPos_lt
  have hnegReq_eq : st.negBoard + reqBoard =
      packBoard (n * n) (fun idx => loadNeg C S ds n idx + req idx) := by
    rw [hneg_eq, hreq_eq, packBoard_add]
  have hnegReq_lt : st.negBoard + reqBoard < 2 ^ (40 * (n * n)) := by
    rw [hnegReq_eq]; exact packBoard_lt hloadNegReq_lt
  have hlane := laneVal_guard_check' hpos_lt hnegReq_lt hga hgb hguard
  intro idx hidx
  have h1 := hlane idx hidx
  rw [hpos_eq, hnegReq_eq,
    laneVal_packBoard hloadPos_lt hidx,
    laneVal_packBoard hloadNegReq_lt hidx] at h1
  exact h1

/-- Kernel-checkable SIMD verifier proving `|T ∩ short_k| < bound` for all valid `T`. -/
def checkDualBoundSIMD
    (n k scale bound : ℕ)
    (cliques selectors : List (List ℕ))
    (deltas : List DualDelta) : Bool :=
  (0 < scale) &&
  validFamilies n cliques selectors &&
  match stepDeltas (cliques.map (rowMask n)) (selectors.map colMask) ⟨0, 0, 0, 0⟩ deltas with
  | none => false
  | some st =>
    let gMask := guardMask (n * n)
    let objBoard := packObjective n k scale
    checkStateSurplusSIMD gMask st objBoard scale &&
    (st.totalPos < st.totalNeg + scale * bound)

theorem checkDualBoundSIMD_sound
    {n k scale bound : ℕ}
    {cliques selectors : List (List ℕ)}
    {deltas : List DualDelta}
    (hcheck : checkDualBoundSIMD n k scale bound cliques selectors deltas = true)
    {T : Finset (ℕ × ℕ)} (hT : ValidTableFor n cliques selectors T) :
    (shortCells k T).card < bound := by
  unfold checkDualBoundSIMD at hcheck
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcheck
  rcases hcheck with ⟨⟨_, hfam⟩, hmatch⟩
  cases hstep : stepDeltas (cliques.map (rowMask n)) (selectors.map colMask) ⟨0, 0, 0, 0⟩ deltas with
  | none => simp [hstep] at hmatch
  | some st =>
    simp only [hstep, Bool.and_eq_true, decide_eq_true_eq] at hmatch
    rcases hmatch with ⟨hsurp_check, htotal_nat⟩
    have hsurp := checkStateSurplusSIMD_sound hfam hstep (packObjective_eq_packBoard n k scale)
      (fun idx _ => by split_ifs <;> omega) hsurp_check
    obtain ⟨_, _, htp_eq, htn_eq⟩ := stepDeltas_spec hfam _ _ deltas hstep
    dsimp only at htp_eq htn_eq
    simp only [Nat.zero_add] at htp_eq htn_eq
    refine abstract_lp_dual_bound (scale := scale) hT (netWeight deltas) ?_ ?_
    · intro p hp1 hp2
      have hidx_lt : p.1 * n + p.2 < n * n := mul_add_lt_mul hp1 hp2
      have hlane := hsurp (p.1 * n + p.2) hidx_lt
      rw [mul_add_div_self' hp2, mul_add_mod_self' hp2] at hlane
      rw [net_load_eq_sub hp2]
      split_ifs at hlane ⊢ <;> omega
    · have hsum_w :
          (∑ c ∈ Finset.range cliques.length, ∑ s ∈ Finset.range selectors.length,
            netWeight deltas c s) =
          (st.totalPos : ℤ) - (st.totalNeg : ℤ) := by
        simp only [netWeight, Finset.sum_sub_distrib, Nat.cast_sum, htp_eq, htn_eq]
      rw [hsum_w]
      omega

/-- Kernel-checkable SIMD verifier proving RUP cell pruning:
    if `|T ∩ short_k| ≥ targetCount`, then every cell in `T` lies in `allowed`. -/
def checkDualAllowedSIMD
    (n k scale targetCount : ℕ)
    (cliques selectors : List (List ℕ))
    (deltas : List DualDelta)
    (allowed : List (ℕ × ℕ)) : Bool :=
  (0 < scale) &&
  validFamilies n cliques selectors &&
  allowed.all (fun p => p.1 < n && p.2 < n) &&
  decide allowed.Nodup &&
  match stepDeltas (cliques.map (rowMask n)) (selectors.map colMask) ⟨0, 0, 0, 0⟩ deltas with
  | none => false
  | some st =>
    (st.totalNeg + scale * targetCount ≤ st.totalPos) &&
    let gap := st.totalPos - (st.totalNeg + scale * targetCount)
    let gMask := guardMask (n * n)
    let oMask := onesMask (n * n)
    let objBoard := packObjective n k scale
    let allowedSum := packAllowedSum n allowed
    let reqBoard := objBoard + (gap + 1) * (oMask - allowedSum)
    checkStateSurplusSIMD gMask st reqBoard (scale + gap + 1)

theorem checkDualAllowedSIMD_sound
    {n k scale targetCount : ℕ}
    {cliques selectors : List (List ℕ)}
    {deltas : List DualDelta}
    {allowed : List (ℕ × ℕ)}
    (hcheck : checkDualAllowedSIMD n k scale targetCount cliques selectors deltas allowed = true)
    {T : Finset (ℕ × ℕ)} (hT : ValidTableFor n cliques selectors T)
    (htarget : targetCount ≤ (shortCells k T).card) :
    ∀ p ∈ T, p ∈ allowed := by
  unfold checkDualAllowedSIMD at hcheck
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hcheck
  rcases hcheck with ⟨⟨⟨⟨_, hfam⟩, hall_b⟩, hall_nd⟩, hmatch⟩
  have hall_bounds : ∀ p ∈ allowed, p.1 < n ∧ p.2 < n := fun p hp => by
    have := hall_b p hp
    simpa [Bool.and_eq_true] using this
  cases hstep : stepDeltas (cliques.map (rowMask n)) (selectors.map colMask) ⟨0, 0, 0, 0⟩ deltas with
  | none => simp [hstep] at hmatch
  | some st =>
    simp only [hstep, Bool.and_eq_true, decide_eq_true_eq] at hmatch
    rcases hmatch with ⟨hge, hsurp_check⟩
    let gap := st.totalPos - (st.totalNeg + scale * targetCount)
    have hreq_eq := packNonAllowedReq_eq_packBoard (n := n) (k := k) (scale := scale)
      (gap := gap) hall_nd hall_bounds
    have hsurp := checkStateSurplusSIMD_sound hfam hstep hreq_eq
      (fun idx _ => by split_ifs <;> omega) hsurp_check
    obtain ⟨_, _, htp_eq, htn_eq⟩ := stepDeltas_spec hfam _ _ deltas hstep
    dsimp only at htp_eq htn_eq
    simp only [Nat.zero_add] at htp_eq htn_eq
    have hsum_w :
        (∑ c ∈ Finset.range cliques.length, ∑ s ∈ Finset.range selectors.length,
          netWeight deltas c s) =
        (st.totalPos : ℤ) - (st.totalNeg : ℤ) := by
      simp only [netWeight, Finset.sum_sub_distrib, Nat.cast_sum, htp_eq, htn_eq]
    refine abstract_lp_dual_allowed (scale := scale) hT (netWeight deltas) allowed ?_ ?_ htarget
    · intro p hp1 hp2
      have hidx_lt : p.1 * n + p.2 < n * n := mul_add_lt_mul hp1 hp2
      have hlane := hsurp (p.1 * n + p.2) hidx_lt
      rw [mul_add_div_self' hp2, mul_add_mod_self' hp2] at hlane
      rw [net_load_eq_sub hp2]
      split_ifs at hlane ⊢ <;> omega
    · intro p hp1 hp2 hp_not
      have hidx_lt : p.1 * n + p.2 < n * n := mul_add_lt_mul hp1 hp2
      have hlane := hsurp (p.1 * n + p.2) hidx_lt
      rw [mul_add_div_self' hp2, mul_add_mod_self' hp2] at hlane
      have hp_not' : ¬ (p.1, p.2) ∈ allowed := by simpa using hp_not
      simp only [hp_not', ↓reduceIte] at hlane
      rw [hsum_w, net_load_eq_sub hp2]
      dsimp [gap] at hlane
      split_ifs at hlane ⊢ <;> omega

/-- Helper loop for `EXCESS_72_COMPACT` incremental trace verification. -/
def checkExcessStepsAux
    (n scale : ℕ) (rowMasks colMasks : List ℕ) (gMask : ℕ)
    (endPos : ℕ) (st : DualState) : List ExcessStep → Option ℕ
  | [] => some endPos
  | step :: rest =>
    if (step.a == endPos + 1) && (step.a ≤ step.b) && (step.b ≤ step.k) then
      match stepDeltas rowMasks colMasks st step.deltas with
      | none => none
      | some st' =>
        let objBoard := packObjective n step.k scale
        if checkStateSurplusSIMD gMask st' objBoard scale &&
           (st'.totalPos < st'.totalNeg + scale * (step.a + 3)) then
          checkExcessStepsAux n scale rowMasks colMasks gMask step.b st' rest
        else
          none
    else
      none

/-- Kernel-checkable SIMD verifier for `EXCESS_72_COMPACT` interval traces `[a, b]`
    certifying `|T ∩ short_m| ≤ m + 2` for every `1 ≤ m ≤ targetEnd`. -/
def checkExcessTraceSIMD
    (n scale targetEnd : ℕ)
    (cliques selectors : List (List ℕ))
    (steps : List ExcessStep) : Bool :=
  (0 < scale) &&
  validFamilies n cliques selectors &&
  (checkExcessStepsAux n scale (cliques.map (rowMask n)) (selectors.map colMask)
    (guardMask (n * n)) 0 ⟨0, 0, 0, 0⟩ steps == some targetEnd)

private theorem checkExcessStepsAux_sound
    {n scale : ℕ}
    {cliques selectors : List (List ℕ)} (hfam : validFamilies n cliques selectors = true)
    {T : Finset (ℕ × ℕ)} (hT : ValidTableFor n cliques selectors T)
    (prefixDs : List DualDelta) (endPos : ℕ) (st : DualState)
    (hpref : stepDeltas (cliques.map (rowMask n)) (selectors.map colMask)
      ⟨0, 0, 0, 0⟩ prefixDs = some st)
    (steps : List ExcessStep) (targetEnd : ℕ)
    (haux : checkExcessStepsAux n scale (cliques.map (rowMask n)) (selectors.map colMask)
      (guardMask (n * n)) endPos st steps = some targetEnd) :
    endPos ≤ targetEnd ∧
    ∀ m, endPos < m → m ≤ targetEnd → (shortCells m T).card ≤ m + 2 := by
  induction steps generalizing prefixDs endPos st with
  | nil =>
    simp only [checkExcessStepsAux, Option.some.injEq] at haux
    subst haux
    exact ⟨le_refl _, fun m hm1 hm2 => by omega⟩
  | cons step rest ih =>
    simp only [checkExcessStepsAux] at haux
    split_ifs at haux with hcond
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
    rcases hcond with ⟨⟨ha_eq, hab⟩, hbk⟩
    cases hstep : stepDeltas (cliques.map (rowMask n)) (selectors.map colMask) st step.deltas with
    | none => simp [hstep] at haux
    | some st' =>
      simp only [hstep] at haux
      split_ifs at haux with hcheck
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcheck
      rcases hcheck with ⟨hsurp_check, htotal_nat⟩
      have hcomb : stepDeltas (cliques.map (rowMask n)) (selectors.map colMask)
          ⟨0, 0, 0, 0⟩ (prefixDs ++ step.deltas) = some st' := by
        rw [stepDeltas_append, hpref, Option.bind_some, hstep]
      have hsurp := checkStateSurplusSIMD_sound hfam hcomb
        (packObjective_eq_packBoard n step.k scale)
        (fun idx _ => by split_ifs <;> omega) hsurp_check
      obtain ⟨_, _, htp_eq, htn_eq⟩ := stepDeltas_spec hfam _ _ (prefixDs ++ step.deltas) hcomb
      dsimp only at htp_eq htn_eq
      simp only [Nat.zero_add] at htp_eq htn_eq
      have hbound_k : (shortCells step.k T).card < step.a + 3 := by
        refine abstract_lp_dual_bound (scale := scale) hT (netWeight (prefixDs ++ step.deltas)) ?_ ?_
        · intro p hp1 hp2
          have hidx_lt : p.1 * n + p.2 < n * n := mul_add_lt_mul hp1 hp2
          have hlane := hsurp (p.1 * n + p.2) hidx_lt
          rw [mul_add_div_self' hp2, mul_add_mod_self' hp2] at hlane
          rw [net_load_eq_sub hp2]
          split_ifs at hlane ⊢ <;> omega
        · have hsum_w :
              (∑ c ∈ Finset.range cliques.length, ∑ s ∈ Finset.range selectors.length,
                netWeight (prefixDs ++ step.deltas) c s) =
              (st'.totalPos : ℤ) - (st'.totalNeg : ℤ) := by
            simp only [netWeight, Finset.sum_sub_distrib, Nat.cast_sum, htp_eq, htn_eq]
          rw [hsum_w]
          omega
      obtain ⟨hrest_le, hrest⟩ := ih (prefixDs ++ step.deltas) step.b st' hcomb haux
      refine ⟨by omega, fun m hm1 hm2 => ?_⟩
      by_cases hmb : m ≤ step.b
      · have hmk : m ≤ step.k := le_trans hmb hbk
        have hm_lt : (shortCells m T).card < step.a + 3 :=
          lt_of_le_of_lt (shortCells_mono hmk T) hbound_k
        omega
      · exact hrest m (by omega) hm2

theorem checkExcessTraceSIMD_sound
    {n scale targetEnd : ℕ}
    {cliques selectors : List (List ℕ)}
    {steps : List ExcessStep}
    (hcheck : checkExcessTraceSIMD n scale targetEnd cliques selectors steps = true)
    {T : Finset (ℕ × ℕ)} (hT : ValidTableFor n cliques selectors T) :
    ∀ m, 1 ≤ m → m ≤ targetEnd → (shortCells m T).card ≤ m + 2 := by
  unfold checkExcessTraceSIMD at hcheck
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcheck
  rcases hcheck with ⟨⟨_, hfam⟩, haux⟩
  have hinit : stepDeltas (cliques.map (rowMask n)) (selectors.map colMask)
      ⟨0, 0, 0, 0⟩ [] = some ⟨0, 0, 0, 0⟩ := rfl
  exact (checkExcessStepsAux_sound hfam hT [] 0 ⟨0, 0, 0, 0⟩ hinit steps targetEnd haux).2

/-- Combining an interval trace up to `69` with `T.card = 72` covers all `m : ℕ`
    (since `m ≥ 70` satisfies `|T ∩ short_m| ≤ 72 ≤ m + 2` trivially). -/
theorem excess_ge_seventy_trivial
    {T : Finset (ℕ × ℕ)} (hcard : T.card = 72)
    (hbelow : ∀ m, 1 ≤ m → m ≤ 69 → (shortCells m T).card ≤ m + 2) :
    ∀ m : ℕ, (shortCells m T).card ≤ m + 2 := by
  intro m
  by_cases hm0 : m = 0
  · subst hm0; simp [shortCells_zero]
  · by_cases hm69 : m ≤ 69
    · exact hbelow m (Nat.pos_of_ne_zero hm0) hm69
    · exact shortCells_le_card_add_two (by omega)

end TraceAndVerifiers

section SmokeTests

private def smokeC : List (List ℕ) := [[0, 2], [1, 3]]
private def smokeS : List (List ℕ) := [[0, 1], [1, 2], [2, 3], [0, 3]]

private def smokeDeltas : List DualDelta :=
  [ ⟨0, 0, true, 1000⟩
  , ⟨0, 1, true, 500⟩
  , ⟨0, 3, true, 500⟩
  , ⟨0, 2, false, 500⟩
  , ⟨1, 0, true, 1000⟩ ]

private def smokeAllowed : List (ℕ × ℕ) :=
  [(0, 0), (0, 1), (0, 2), (0, 3),
   (1, 0), (1, 2), (1, 3),
   (2, 2), (2, 3),
   (3, 2), (3, 3)]

private def smokeSteps : List ExcessStep :=
  [ ⟨1, 1, 1, [⟨0, 0, true, 1000⟩]⟩
  , ⟨2, 2, 2, [⟨1, 0, true, 1000⟩]⟩ ]

example : checkDualBoundSIMD 4 2 1000 3 smokeC smokeS smokeDeltas = true := by
  decide +kernel

example : checkDualAllowedSIMD 4 2 1000 2 smokeC smokeS smokeDeltas smokeAllowed = true := by
  decide +kernel

example : checkExcessTraceSIMD 4 1000 2 smokeC smokeS smokeSteps = true := by
  decide +kernel

end SmokeTests

#print axioms ShorAndStrongTriangle.checkDualBoundSIMD_sound
#print axioms ShorAndStrongTriangle.checkDualAllowedSIMD_sound
#print axioms ShorAndStrongTriangle.checkExcessTraceSIMD_sound
#print axioms ShorAndStrongTriangle.excess_ge_seventy_trivial

end ShorAndStrongTriangle
