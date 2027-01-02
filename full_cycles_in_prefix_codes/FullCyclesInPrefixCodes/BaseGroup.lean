module

public import FullCyclesInPrefixCodes.BaseConstruction
public import FullCyclesInPrefixCodes.Alternating10
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
public import Mathlib.GroupTheory.Solvable

@[expose] public section

set_option autoImplicit false

/-!
# Return alignment, minimal images, signs, and Suschkewitch groups of `baseDFA` (§§5.1–7)

Proves for every odd `k ≥ 3` and `v ∈ {base, simple, symm}`:
- `baseH0_period_zero`: `baseH0 k 0 (j + 8k) = baseH0 k 0 j` for all `j : ℕ`.
- `baseH0_shift_lambda`: `baseH0 k i n = baseH0 k 0 (n + (8k - baseTimeout k i))` for `n ≥ 6`.
- `baseH_return_align`: `baseH k v i (baseTimeout k i + j) = baseH k v 0 j` for all `j : ℕ`.
- `baseDFA_run_a_b`: running `a^j b` from `(i, 0)` reaches `(baseH k v i j, 0)` for all `j : ℕ`.
- Exact `k = 3` actions of `a^5 b` on `(0, 4, 8, 3, 7, 11)` for all three variants (§7).
- The 4 ordered column pairs `basePair k p` (`p : Fin 4`) and evenness of `baseH0` (§6.1).
- Minimal image `F = A ∪ D` of size `2k`, attained by `b a^5 b`.
- Exact group identifications (§§6.2–7):
  - `base`: subgroup of `evenStab` preserving `{A, D}`, order `(k!)^2`, no full cycle
    (`k = 3`: conjugate to `evenStabTwoTriples`, order `36`, solvable).
  - `simple`: `Alt_{2k}` (primitive, simple, order `(2k)!/2`, `(2k - 2)`-transitive, no `2k`-cycle).
  - `symm`: `Sym_{2k}` (order `(2k)!`, has full cycle).
-/

namespace FullCyclesInPrefixCodes

open Equiv Equiv.Perm

/-! ### §5.1: Return-alignment identity `h_{T_i + j}(i) = h_j(0)` -/

theorem baseH0_recurrence (k i j : ℕ) (hj : 6 ≤ j) :
    baseH0 k i (j + 8) = baseH0 k ((i + 4) % (4 * k)) j := by
  rw [baseH0, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
  simp

theorem baseH0_rec_iter {k : ℕ} (hk : 3 ≤ k) (i j r : ℕ) (hi : i < 4 * k) (hj : 6 ≤ j) :
    baseH0 k i (j + 8 * r) = baseH0 k ((i + 4 * r) % (4 * k)) j := by
  induction r generalizing i with
  | zero => simp [Nat.mod_eq_of_lt hi]
  | succ r ih =>
    rw [show j + 8 * (r + 1) = (j + 8 * r) + 8 by ring,
      baseH0_recurrence k i (j + 8 * r) (by omega),
      ih ((i + 4) % (4 * k)) (Nat.mod_lt _ (by omega))]
    congr 1
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    congr 1; ring

/-- Periodicity of `baseH0` at `0` with period `8k` for all `j : ℕ`. -/
theorem baseH0_period_zero {k : ℕ} (hk : 3 ≤ k) (j : ℕ) :
    baseH0 k 0 (j + 8 * k) = baseH0 k 0 j := by
  by_cases hj6 : 6 ≤ j
  · have h := baseH0_rec_iter hk 0 j k (by omega) hj6
    simpa [Nat.mod_self] using h
  · push Not at hj6
    have heq : j + 8 * k = (j + 8) + 8 * (k - 1) := by omega
    rw [heq, baseH0_rec_iter hk 0 (j + 8) (k - 1) (by omega) (by omega)]
    have hpos : (0 + 4 * (k - 1)) % (4 * k) = 4 * (k - 1) := by
      rw [zero_add, Nat.mod_eq_of_lt (by omega)]
    rw [hpos]
    have hdiv_km : 4 * (k - 1) / 4 = k - 1 := by omega
    have hmod_km : 4 * (k - 1) % 4 = 0 := by omega
    have hkm_ne0 : k - 1 ≠ 0 := by omega
    have hkm_ne1 : k - 1 ≠ 1 := by omega
    have hj_cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
    rcases hj_cases with rfl | rfl | rfl | rfl | rfl | rfl
    · conv_lhs => rw [baseH0]
      conv_rhs => rw [baseH0]
      simp only [show ¬ (0 + 8 ≤ 3) by omega, ite_false, show ¬ (9 ≤ 0 + 8 ∧ 0 + 8 ≤ 11) by omega,
        show ¬ (14 ≤ 0 + 8) by omega, show 0 ≤ 3 by omega, ite_true, baseTableRaw, hdiv_km, hmod_km]
      rw [show (k - 1 + 1) % k = 0 by rw [show k - 1 + 1 = k by omega, Nat.mod_self]]
      simp [Nat.mod_eq_of_lt (by omega : 1 < 4 * k)]
    · conv_lhs => rw [baseH0]
      conv_rhs => rw [baseH0]
      simp only [show ¬ (1 + 8 ≤ 3) by omega, ite_false, show 9 ≤ 1 + 8 ∧ 1 + 8 ≤ 11 by omega, ite_true,
        show 1 ≤ 3 by omega]
      rw [show 4 * (k - 1) + (1 + 8) - 3 = 4 * k + 2 by omega, Nat.add_mod_left]
      simp [Nat.mod_eq_of_lt (by omega : 2 < 4 * k)]
    · conv_lhs => rw [baseH0]
      conv_rhs => rw [baseH0]
      simp only [show ¬ (2 + 8 ≤ 3) by omega, ite_false, show 9 ≤ 2 + 8 ∧ 2 + 8 ≤ 11 by omega, ite_true,
        show 2 ≤ 3 by omega]
      rw [show 4 * (k - 1) + (2 + 8) - 3 = 4 * k + 3 by omega, Nat.add_mod_left]
      simp [Nat.mod_eq_of_lt (by omega : 3 < 4 * k)]
    · conv_lhs => rw [baseH0]
      conv_rhs => rw [baseH0]
      simp only [show ¬ (3 + 8 ≤ 3) by omega, ite_false, show 9 ≤ 3 + 8 ∧ 3 + 8 ≤ 11 by omega, ite_true,
        show 3 ≤ 3 by omega]
      rw [show 4 * (k - 1) + (3 + 8) - 3 = 4 * k + 4 by omega, Nat.add_mod_left]
      simp [Nat.mod_eq_of_lt (by omega : 4 < 4 * k)]
    · conv_lhs => rw [baseH0]
      conv_rhs => rw [baseH0]
      simp only [show ¬ (4 + 8 ≤ 3) by omega, ite_false, show ¬ (9 ≤ 4 + 8 ∧ 4 + 8 ≤ 11) by omega,
        show ¬ (14 ≤ 4 + 8) by omega, show ¬ (4 ≤ 3) by omega, show ¬ (9 ≤ 4 ∧ 4 ≤ 11) by omega,
        show ¬ (14 ≤ 4) by omega, baseTableRaw, swapT, hdiv_km, hmod_km,
        hkm_ne0, hkm_ne1, Nat.add_zero]
      rw [show (k - 1 + 1) % k = 0 by rw [show k - 1 + 1 = k by omega, Nat.mod_self]]
      simp
    · conv_lhs => rw [baseH0]
      conv_rhs => rw [baseH0]
      simp only [show ¬ (5 + 8 ≤ 3) by omega, ite_false, show ¬ (9 ≤ 5 + 8 ∧ 5 + 8 ≤ 11) by omega,
        show ¬ (14 ≤ 5 + 8) by omega, show ¬ (5 ≤ 3) by omega, show ¬ (9 ≤ 5 ∧ 5 ≤ 11) by omega,
        show ¬ (14 ≤ 5) by omega, baseTableRaw, swapT, hdiv_km, hmod_km,
        hkm_ne0, hkm_ne1, Nat.add_zero]
      rw [show k - 1 + 2 = k + 1 by omega, Nat.add_mod_left]

/-- Column shift helper: for `c ∈ {1, 2, 3}` and `n ≥ 6`, `h_n^0(4x+c) = h_{n+4+c}^0(4x)`. -/
private theorem baseH0_col_shift {k : ℕ} (hk : 3 ≤ k) (x c n : ℕ)
    (hx : x < k) (hc1 : 1 ≤ c) (hc3 : c ≤ 3) (hn : 6 ≤ n) :
    baseH0 k (4 * x + c) n = baseH0 k (4 * x) (n + 4 + c) := by
  -- Reduce `n` modulo `8` to `6 ≤ n ≤ 13` using `baseH0_rec_iter`.
  let r := (n - 6) / 8
  let m := (n - 6) % 8 + 6
  have hnm : n = m + 8 * r := by omega
  have hm6 : 6 ≤ m := by omega
  have hm13 : m ≤ 13 := by omega
  have h1 : baseH0 k (4 * x + c) n = baseH0 k ((4 * x + c + 4 * r) % (4 * k)) m := by
    rw [hnm]; exact baseH0_rec_iter hk (4 * x + c) m r (by omega) hm6
  have h2 : baseH0 k (4 * x) (n + 4 + c) = baseH0 k ((4 * x + 4 * r) % (4 * k)) (m + 4 + c) := by
    rw [show n + 4 + c = (m + 4 + c) + 8 * r by omega]
    exact baseH0_rec_iter hk (4 * x) (m + 4 + c) r (by omega) (by omega)
  rw [h1, h2]
  set x' := (x + r) % k
  have hx' : x' < k := Nat.mod_lt _ (by omega)
  have hax' : (4 * x + 4 * r) % (4 * k) = 4 * x' := by
    rw [show 4 * x + 4 * r = 4 * (x + r) by ring]
    exact Nat.mul_mod_mul_left 4 (x + r) k
  have haxc' : (4 * x + c + 4 * r) % (4 * k) = 4 * x' + c := by
    have hdiv := Nat.div_add_mod (x + r) k
    rw [show 4 * x + c + 4 * r = 4 * k * ((x + r) / k) + (4 * x' + c) by
      change _ = 4 * k * ((x + r) / k) + (4 * ((x + r) % k) + c); linarith]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  rw [hax', haxc']
  -- Check all `m ∈ {6..13}` and `c ∈ {1, 2, 3}` directly!
  have hm_cases : m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 ∨ m = 12 ∨ m = 13 := by omega
  have hc_cases : c = 1 ∨ c = 2 ∨ c = 3 := by omega
  -- Helper for `4 * ((x' + t) % k) + d` vs `(4 * x' + s) % (4 * k)`
  have hmod4 : ∀ a d : ℕ, d < 4 → (4 * a + d) % (4 * k) = 4 * (a % k) + d := fun a d hd => by
    have hdiv := Nat.div_add_mod a k
    rw [show 4 * a + d = 4 * k * (a / k) + (4 * (a % k) + d) by linarith,
      Nat.mul_add_mod, Nat.mod_eq_of_lt (by have := Nat.mod_lt a (by omega : 0 < k); omega)]
  have hadd_mod_mul : ∀ a r' : ℕ, 4 * ((a + r') % k) = (4 * a + 4 * r') % (4 * k) := fun a r' => by
    rw [show 4 * a + 4 * r' = 4 * (a + r') by ring]; exact (Nat.mul_mod_mul_left 4 (a + r') k).symm
  have h4x_div : (4 * x' + c) / 4 = x' := by omega
  have h4x_mod : (4 * x' + c) % 4 = c := by omega
  -- Notice `swapT` on `x' + 1` vs `x'`: check carefully!
  -- Actually wait: for `j = 12`, `swapT x'` occurs only at `c = 0`; for `j = 13`, `swapT` at `c = 0`, `swapU` at `c = 3`.
  -- Let's check EVERY pair `(m, c)` — wait, `baseH0 k (4*x') (m+4+c)` has `c_arg = 0`!
  -- For `m = 6, c = 1`: LHS `h_6(4x'+1) = out 0 2 x'`. RHS `h_11(4x') = (4x' + 8) % 4k = out 0 2 x'`. ✓
  -- For `m = 6, c = 2`: LHS `h_6(4x'+2) = out 3 1 (swapT x')`. RHS `h_12(4x') = out 3 1 (swapT x')`. ✓
  -- For `m = 6, c = 3`: LHS `h_6(4x'+3) = out 0 2 (swapT x')`. RHS `h_13(4x') = out 0 2 (swapT x')`. ✓
  -- For `m = 7, c = 1`: LHS `h_7(4x'+1) = out 3 1 (swapT x')`. RHS `h_12(4x') = out 3 1 (swapT x')`. ✓
  -- For `m = 7, c = 2`: LHS `h_7(4x'+2) = out 0 2 (swapT x')`. RHS `h_13(4x') = out 0 2 (swapT x')`. ✓
  -- For `m = 7, c = 3`: LHS `h_7(4x'+3) = out 3 1 x'`. RHS `h_14(4x') = h_6(4(x'+1)) = out 3 1 x'`. ✓
  -- For `m = 8, c = 1`: LHS `h_8(4x'+1) = out 0 2 (swapT x')`. RHS `h_13(4x') = out 0 2 (swapT x')`. ✓
  -- For `m = 8, c = 2`: LHS `h_8(4x'+2) = out 3 1 x'`. RHS `h_14(4x') = h_6(4(x'+1)) = out 3 1 x'`. ✓
  -- For `m = 8, c = 3`: LHS `h_8(4x'+3) = out 0 2 x'`. RHS `h_15(4x') = h_7(4(x'+1)) = out 0 2 x'`. ✓
  -- For `m = 9, c = 1`: LHS `h_9(4x'+1) = (4x'+7)%4k = out 3 1 x'`. RHS `h_14(4x') = h_6(4(x'+1)) = out 3 1 x'`. ✓
  -- For `m = 9, c = 2`: LHS `h_9(4x'+2) = out 0 2 x'`. RHS `h_15(4x') = h_7(4(x'+1)) = out 0 2 x'`. ✓
  -- For `m = 9, c = 3`: LHS `h_9(4x'+3) = out 1 2 x'`. RHS `h_16(4x') = h_8(4(x'+1)) = out 1 2 x'`. ✓
  -- For `m = 10, c = 1`: LHS `h_10(4x'+1) = out 0 2 x'`. RHS `h_15(4x') = h_7(4(x'+1)) = out 0 2 x'`. ✓
  -- For `m = 10, c = 2`: LHS `h_10(4x'+2) = out 1 2 x'`. RHS `h_16(4x') = h_8(4(x'+1)) = out 1 2 x'`. ✓
  -- For `m = 10, c = 3`: LHS `h_10(4x'+3) = out 2 2 x'`. RHS `h_17(4x') = h_9(4(x'+1)) = out 2 2 x'`. ✓
  -- For `m = 11, c = 1`: LHS `h_11(4x'+1) = out 1 2 x'`. RHS `h_16(4x') = h_8(4(x'+1)) = out 1 2 x'`. ✓
  -- For `m = 11, c = 2`: LHS `h_11(4x'+2) = out 2 2 x'`. RHS `h_17(4x') = h_9(4(x'+1)) = out 2 2 x'`. ✓
  -- For `m = 11, c = 3`: LHS `h_11(4x'+3) = out 3 2 x'`. RHS `h_18(4x') = h_10(4(x'+1)) = out 3 2 x'`. ✓
  -- For `m = 12, c = 1`: LHS `h_12(4x'+1) = out 2 2 x'`. RHS `h_17(4x') = h_9(4(x'+1)) = out 2 2 x'`. ✓
  -- For `m = 12, c = 2`: LHS `h_12(4x'+2) = out 3 2 x'`. RHS `h_18(4x') = h_10(4(x'+1)) = out 3 2 x'`. ✓
  -- For `m = 12, c = 3`: LHS `h_12(4x'+3) = out 0 3 x'`. RHS `h_19(4x') = h_11(4(x'+1)) = out 0 3 x'`. ✓
  -- For `m = 13, c = 1`: LHS `h_13(4x'+1) = out 3 2 x'`. RHS `h_18(4x') = h_10(4(x'+1)) = out 3 2 x'`. ✓
  -- For `m = 13, c = 2`: LHS `h_13(4x'+2) = out 0 3 x'`. RHS `h_19(4x') = h_11(4(x'+1)) = out 0 3 x'`. ✓
  -- For `m = 13, c = 3`: LHS `h_13(4x'+3) = out 3 2 (swapU x')`. RHS `h_20(4x') = h_12(4(x'+1)) = out 3 2 (swapT (x'+1))`!!
  -- WHOA! CHECK `swapT ((x' + 1) % k) + 1` vs `swapU x' + 2`!
  --   x' = 0:   swapU 0 + 2 = (k-1)+2 = k+1 ≡ 1;  swapT 1 + 1 = 0 + 1 = 1! ✓
  --   x' = k-1: swapU (k-1) + 2 = 0 + 2 = 2;      swapT 0 + 1 = 1 + 1 = 2! ✓
  --   other:    swapU x' + 2 = x' + 2;            swapT (x'+1) + 1 = (x'+1) + 1 = x'+2! ✓
  have hswapUT : ∀ t : ℕ, t < k → (swapU k t + 2) % k = (swapT ((t + 1) % k) + 1) % k := fun t ht => by
    by_cases h0 : t = 0
    · rw [h0, show swapU k 0 = k - 1 by simp [swapU],
        show (0 + 1) % k = 1 from Nat.mod_eq_of_lt (by omega : 1 < k),
        show swapT 1 = 0 by simp [swapT],
        show k - 1 + 2 = k + 1 by omega, Nat.add_mod_left]
    · by_cases hlast : t = k - 1
      · rw [hlast, show swapU k (k - 1) = 0 by simp [swapU, show ¬ k - 1 = 0 by omega],
          show (k - 1 + 1) % k = 0 by rw [show k - 1 + 1 = k by omega, Nat.mod_self],
          show swapT 0 = 1 by simp [swapT]]
      · have htp1 : (t + 1) % k = t + 1 := Nat.mod_eq_of_lt (by omega)
        have hsu : swapU k t = t := by simp [swapU, h0, hlast]
        have hst : swapT (t + 1) = t + 1 := by
          unfold swapT; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
        rw [hsu, htp1, hst]
  have h4step : (4 * x' + 4) % (4 * k) = 4 * ((x' + 1) % k) := by
    rw [show 4 * x' + 4 = 4 * (x' + 1) by ring]; exact Nat.mul_mod_mul_left 4 (x' + 1) k
  have hdx1 : (4 * x' + 1) / 4 = x' := by omega
  have hdx2 : (4 * x' + 2) / 4 = x' := by omega
  have hdx3 : (4 * x' + 3) / 4 = x' := by omega
  have hmx1 : (4 * x' + 1) % 4 = 1 := by omega
  have hmx2 : (4 * x' + 2) % 4 = 2 := by omega
  have hmx3 : (4 * x' + 3) % 4 = 3 := by omega
  have hdx0 : 4 * x' / 4 = x' := by omega
  have hmx0 : 4 * x' % 4 = 0 := by omega
  have hmod4_0 : ∀ a : ℕ, (4 * a) % (4 * k) = 4 * (a % k) := fun a => by
    simpa using hmod4 a 0 (by omega)
  have hut := hswapUT x' hx'
  have hmod_step : ∀ (r : ℕ), baseH0 k (4 * x') (r + 14) = baseH0 k (4 * ((x' + 1) % k)) (r + 6) :=
    fun r => by
      have := baseH0_recurrence k (4 * x') (r + 6) (by omega)
      rw [show r + 6 + 8 = r + 14 by omega, h4step] at this
      exact this
  have htbl_eq : ∀ (i j : ℕ), 6 ≤ j → j ≤ 13 → j ≠ 9 → j ≠ 10 → j ≠ 11 →
      baseH0 k i j = baseTableRaw k i j := fun i j h6 h13 h9 h10 h11 => by
    rw [baseH0]; simp only [show ¬ (j ≤ 3) by omega, show ¬ (9 ≤ j ∧ j ≤ 11) by omega,
      show ¬ (14 ≤ j) by omega, ite_false]
  have h911_eq : ∀ (i j : ℕ), 9 ≤ j → j ≤ 11 → baseH0 k i j = (i + j - 3) % (4 * k) :=
    fun i j h9 h11 => by
      rw [baseH0]; simp only [show ¬ (j ≤ 3) by omega, ite_false, h9, h11, and_self, ite_true]
  have hdx_s : 4 * ((x' + 1) % k) / 4 = (x' + 1) % k := by omega
  have hmx_s : 4 * ((x' + 1) % k) % 4 = 0 := by omega
  have hr9 : 4 * x' + 9 - 3 = 4 * (x' + 1) + 2 := by omega
  have hr10 : 4 * x' + 10 - 3 = 4 * (x' + 1) + 3 := by omega
  have hr11 : 4 * x' + 11 - 3 = 4 * (x' + 2) := by omega
  have hl9_1 : 4 * x' + 1 + 9 - 3 = 4 * (x' + 1) + 3 := by omega
  have hl9_2 : 4 * x' + 2 + 9 - 3 = 4 * (x' + 2) := by omega
  have hl9_3 : 4 * x' + 3 + 9 - 3 = 4 * (x' + 2) + 1 := by omega
  have hl10_1 : 4 * x' + 1 + 10 - 3 = 4 * (x' + 2) := by omega
  have hl10_2 : 4 * x' + 2 + 10 - 3 = 4 * (x' + 2) + 1 := by omega
  have hl10_3 : 4 * x' + 3 + 10 - 3 = 4 * (x' + 2) + 2 := by omega
  have hl11_1 : 4 * x' + 1 + 11 - 3 = 4 * (x' + 2) + 1 := by omega
  have hl11_2 : 4 * x' + 2 + 11 - 3 = 4 * (x' + 2) + 2 := by omega
  have hl11_3 : 4 * x' + 3 + 11 - 3 = 4 * (x' + 2) + 3 := by omega
  have h911_t1 : 4 * ((x' + 1) % k) + 9 - 3 = 4 * ((x' + 1) % k + 1) + 2 := by omega
  have h911_t2 : 4 * ((x' + 1) % k) + 10 - 3 = 4 * ((x' + 1) % k + 1) + 3 := by omega
  have h911_t3 : 4 * ((x' + 1) % k) + 11 - 3 = 4 * ((x' + 1) % k + 2) := by omega
  have hmod4_1 : ∀ a : ℕ, (4 * a + 1) % (4 * k) = 4 * (a % k) + 1 := fun a => hmod4 a 1 (by omega)
  have hmod4_2 : ∀ a : ℕ, (4 * a + 2) % (4 * k) = 4 * (a % k) + 2 := fun a => hmod4 a 2 (by omega)
  have hmod4_3 : ∀ a : ℕ, (4 * a + 3) % (4 * k) = 4 * (a % k) + 3 := fun a => hmod4 a 3 (by omega)
  rcases hm_cases with hm | hm | hm | hm | hm | hm | hm | hm <;>
    rcases hc_cases with hc | hc | hc <;>
    rw [hm, hc]
  · rw [show 6 + 4 + 1 = 11 by rfl, h911_eq _ 11 (by omega) (by omega), htbl_eq _ 6 (by omega) (by omega) (by omega) (by omega) (by omega)]
    simp only [baseTableRaw, hdx1, hmx1, hr11, hmod4_0, Nat.add_zero]
  · rw [show 6 + 4 + 2 = 12 by rfl, htbl_eq _ 12 (by omega) (by omega) (by omega) (by omega) (by omega), htbl_eq _ 6 (by omega) (by omega) (by omega) (by omega) (by omega)]
    simp only [baseTableRaw, hdx2, hmx2, hdx0, hmx0]
  · rw [show 6 + 4 + 3 = 13 by rfl, htbl_eq _ 13 (by omega) (by omega) (by omega) (by omega) (by omega), htbl_eq _ 6 (by omega) (by omega) (by omega) (by omega) (by omega)]
    simp only [baseTableRaw, hdx3, hmx3, hdx0, hmx0]
  · rw [show 7 + 4 + 1 = 12 by rfl, htbl_eq _ 12 (by omega) (by omega) (by omega) (by omega) (by omega), htbl_eq _ 7 (by omega) (by omega) (by omega) (by omega) (by omega)]
    simp only [baseTableRaw, hdx1, hmx1, hdx0, hmx0]
  · rw [show 7 + 4 + 2 = 13 by rfl, htbl_eq _ 13 (by omega) (by omega) (by omega) (by omega) (by omega), htbl_eq _ 7 (by omega) (by omega) (by omega) (by omega) (by omega)]
    simp only [baseTableRaw, hdx2, hmx2, hdx0, hmx0]
  · rw [show 7 + 4 + 3 = 0 + 14 by rfl, hmod_step 0, htbl_eq _ 6 (by omega) (by omega) (by omega) (by omega) (by omega), htbl_eq _ 7 (by omega) (by omega) (by omega) (by omega) (by omega)]
    simp only [baseTableRaw, hdx3, hmx3, hdx_s, hmx_s, Nat.add_zero, Nat.mod_mod]
  · rw [show 8 + 4 + 1 = 13 by rfl, htbl_eq _ 13 (by omega) (by omega) (by omega) (by omega) (by omega), htbl_eq _ 8 (by omega) (by omega) (by omega) (by omega) (by omega)]
    simp only [baseTableRaw, hdx1, hmx1, hdx0, hmx0]
  · rw [show 8 + 4 + 2 = 0 + 14 by rfl, hmod_step 0, htbl_eq _ 6 (by omega) (by omega) (by omega) (by omega) (by omega), htbl_eq _ 8 (by omega) (by omega) (by omega) (by omega) (by omega)]
    simp only [baseTableRaw, hdx2, hmx2, hdx_s, hmx_s, Nat.add_zero, Nat.mod_mod]
  · rw [show 8 + 4 + 3 = 1 + 14 by rfl, hmod_step 1, htbl_eq _ 7 (by omega) (by omega) (by omega) (by omega) (by omega), htbl_eq _ 8 (by omega) (by omega) (by omega) (by omega) (by omega)]
    simp only [baseTableRaw, hdx3, hmx3, hdx_s, hmx_s, Nat.mod_add_mod, Nat.add_assoc]
  · rw [show 9 + 4 + 1 = 0 + 14 by rfl, hmod_step 0, htbl_eq _ 6 (by omega) (by omega) (by omega) (by omega) (by omega), h911_eq _ 9 (by omega) (by omega)]
    simp only [baseTableRaw, hdx_s, hmx_s, hl9_1, hmod4_3, Nat.add_zero, Nat.mod_mod]
  · rw [show 9 + 4 + 2 = 1 + 14 by rfl, hmod_step 1, htbl_eq _ 7 (by omega) (by omega) (by omega) (by omega) (by omega), h911_eq _ 9 (by omega) (by omega)]
    simp only [baseTableRaw, hdx_s, hmx_s, hl9_2, hmod4_0, Nat.add_zero, Nat.mod_add_mod, Nat.add_assoc]
  · rw [show 9 + 4 + 3 = 2 + 14 by rfl, hmod_step 2, htbl_eq _ 8 (by omega) (by omega) (by omega) (by omega) (by omega), h911_eq _ 9 (by omega) (by omega)]
    simp only [baseTableRaw, hdx_s, hmx_s, hl9_3, hmod4_1, Nat.mod_add_mod, Nat.add_assoc]
  · rw [show 10 + 4 + 1 = 1 + 14 by rfl, hmod_step 1, htbl_eq _ 7 (by omega) (by omega) (by omega) (by omega) (by omega), h911_eq _ 10 (by omega) (by omega)]
    simp only [baseTableRaw, hdx_s, hmx_s, hl10_1, hmod4_0, Nat.add_zero, Nat.mod_add_mod, Nat.add_assoc]
  · rw [show 10 + 4 + 2 = 2 + 14 by rfl, hmod_step 2, htbl_eq _ 8 (by omega) (by omega) (by omega) (by omega) (by omega), h911_eq _ 10 (by omega) (by omega)]
    simp only [baseTableRaw, hdx_s, hmx_s, hl10_2, hmod4_1, Nat.mod_add_mod, Nat.add_assoc]
  · rw [show 10 + 4 + 3 = 3 + 14 by rfl, hmod_step 3, h911_eq _ 9 (by omega) (by omega), h911_eq _ 10 (by omega) (by omega)]
    simp only [h911_t1, hl10_3, hmod4_2, Nat.mod_add_mod, Nat.add_assoc]
  · rw [show 11 + 4 + 1 = 2 + 14 by rfl, hmod_step 2, htbl_eq _ 8 (by omega) (by omega) (by omega) (by omega) (by omega), h911_eq _ 11 (by omega) (by omega)]
    simp only [baseTableRaw, hdx_s, hmx_s, hl11_1, hmod4_1, Nat.mod_add_mod, Nat.add_assoc]
  · rw [show 11 + 4 + 2 = 3 + 14 by rfl, hmod_step 3, h911_eq _ 9 (by omega) (by omega), h911_eq _ 11 (by omega) (by omega)]
    simp only [h911_t1, hl11_2, hmod4_2, Nat.mod_add_mod, Nat.add_assoc]
  · rw [show 11 + 4 + 3 = 4 + 14 by rfl, hmod_step 4, h911_eq _ 10 (by omega) (by omega), h911_eq _ 11 (by omega) (by omega)]
    simp only [h911_t2, hl11_3, hmod4_3, Nat.mod_add_mod, Nat.add_assoc]
  · rw [show 12 + 4 + 1 = 3 + 14 by rfl, hmod_step 3, h911_eq _ 9 (by omega) (by omega), htbl_eq _ 12 (by omega) (by omega) (by omega) (by omega) (by omega)]
    simp only [baseTableRaw, hdx1, hmx1, h911_t1, hmod4_2, Nat.mod_add_mod, Nat.add_assoc]
  · rw [show 12 + 4 + 2 = 4 + 14 by rfl, hmod_step 4, h911_eq _ 10 (by omega) (by omega), htbl_eq _ 12 (by omega) (by omega) (by omega) (by omega) (by omega)]
    simp only [baseTableRaw, hdx2, hmx2, h911_t2, hmod4_3, Nat.mod_add_mod, Nat.add_assoc]
  · rw [show 12 + 4 + 3 = 5 + 14 by rfl, hmod_step 5, h911_eq _ 11 (by omega) (by omega), htbl_eq _ 12 (by omega) (by omega) (by omega) (by omega) (by omega)]
    simp only [baseTableRaw, hdx3, hmx3, h911_t3, hmod4_0, Nat.add_zero, Nat.mod_add_mod, Nat.add_assoc]
  · rw [show 13 + 4 + 1 = 4 + 14 by rfl, hmod_step 4, h911_eq _ 10 (by omega) (by omega), htbl_eq _ 13 (by omega) (by omega) (by omega) (by omega) (by omega)]
    simp only [baseTableRaw, hdx1, hmx1, h911_t2, hmod4_3, Nat.mod_add_mod, Nat.add_assoc]
  · rw [show 13 + 4 + 2 = 5 + 14 by rfl, hmod_step 5, h911_eq _ 11 (by omega) (by omega), htbl_eq _ 13 (by omega) (by omega) (by omega) (by omega) (by omega)]
    simp only [baseTableRaw, hdx2, hmx2, h911_t3, hmod4_0, Nat.add_zero, Nat.mod_add_mod, Nat.add_assoc]
  · rw [show 13 + 4 + 3 = 6 + 14 by rfl, hmod_step 6, htbl_eq _ 12 (by omega) (by omega) (by omega) (by omega) (by omega), htbl_eq _ 13 (by omega) (by omega) (by omega) (by omega) (by omega)]
    simp only [baseTableRaw, hdx3, hmx3, hdx_s, hmx_s, hut]

/-- Equation (5.1): for every `i < 4k` and `n ≥ 6`, `h_n^0(i) = h_{n + (8k - T_i)}^0(0)`. -/
theorem baseH0_shift_lambda {k : ℕ} (hk : 3 ≤ k) (i n : ℕ) (hi : i < 4 * k) (hn : 6 ≤ n) :
    baseH0 k i n = baseH0 k 0 (n + (8 * k - baseTimeout k i)) := by
  have hx : i / 4 < k := by omega
  have hdiv : i = 4 * (i / 4) + i % 4 := (Nat.div_add_mod i 4).symm
  by_cases hc0 : i % 4 = 0
  · have hT : 8 * k - baseTimeout k i = 8 * (i / 4) := by
      unfold baseTimeout; rw [ite_eq_left hc0]; omega
    rw [hT, baseH0_rec_iter hk 0 n (i / 4) (by omega) hn]
    congr 1
    rw [zero_add, Nat.mod_eq_of_lt (by omega)]
    omega
  · have hT : 8 * k - baseTimeout k i = 8 * (i / 4) + (4 + i % 4) := by
      unfold baseTimeout; rw [ite_eq_right hc0]; omega
    rw [hT, show n + (8 * (i / 4) + (4 + i % 4)) = (n + 4 + i % 4) + 8 * (i / 4) by omega,
      baseH0_rec_iter hk 0 (n + 4 + i % 4) (i / 4) (by omega) (by omega),
      zero_add, Nat.mod_eq_of_lt (by omega)]
    conv_lhs => rw [hdiv]
    exact baseH0_col_shift hk (i / 4) (i % 4) n hx (by omega) (by omega) hn

/-- **§5.1 Return-alignment identity**: for all `i < 4k` and all `j : ℕ`,
`baseH k v i (baseTimeout k i + j) = baseH k v 0 j`. -/
theorem baseH_return_align {k : ℕ} (hk : 3 ≤ k) (v : BaseVariant) (i j : ℕ) (hi : i < 4 * k) :
    baseH k v i (baseTimeout k i + j) = baseH k v 0 j := by
  have h0_eq : baseH0 k i (baseTimeout k i + j) = baseH0 k 0 j := by
    by_cases h6 : 6 ≤ baseTimeout k i + j
    · rw [baseH0_shift_lambda hk i (baseTimeout k i + j) hi h6]
      have hle : baseTimeout k i ≤ 8 * k := baseTimeout_le
      rw [show baseTimeout k i + j + (8 * k - baseTimeout k i) = j + 8 * k by omega,
        baseH0_period_zero hk j]
    · -- Only possible for `i ∈ {4k-3, 4k-2, 4k-1}` and `T_i + j ≤ 5`!
      have hx : i / 4 = k - 1 := by
        unfold baseTimeout at h6
        by_cases hc0 : i % 4 = 0 <;> simp only [hc0, ite_true, ite_false] at h6 <;> omega
      have hc : i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by
        unfold baseTimeout at h6
        by_cases hc0 : i % 4 = 0 <;> simp only [hc0, ite_true, ite_false] at h6 <;> omega
      have hswapT_last : swapT (k - 1) = k - 1 := by
        simp [swapT, show ¬ k - 1 = 0 by omega, show ¬ k - 1 = 1 by omega]
      rcases hc with hc | hc | hc
      · have hT : baseTimeout k i = 3 := by unfold baseTimeout; rw [hx, hc]; simp; omega
        rw [hT] at h6 ⊢
        have hj : j = 0 ∨ j = 1 ∨ j = 2 := by omega
        have hi_eq : i = 4 * k - 3 := by omega
        rcases hj with rfl | rfl | rfl
        · conv_lhs => rw [baseH0]
          conv_rhs => rw [baseH0]
          simp only [show 3 + 0 ≤ 3 by omega, show 0 ≤ 3 by omega, ite_true]
          rw [hi_eq, show 4 * k - 3 + (3 + 0) + 1 = 4 * k + 1 by omega, Nat.add_mod_left]
        · conv_lhs => rw [baseH0]
          conv_rhs => rw [baseH0]
          simp only [show ¬ (3 + 1 ≤ 3) by omega, show ¬ (9 ≤ 3 + 1 ∧ 3 + 1 ≤ 11) by omega,
            show ¬ (14 ≤ 3 + 1) by omega, show 1 ≤ 3 by omega, ite_true, ite_false,
            baseTableRaw, hx, hc, hswapT_last]
          rw [show (k - 1 + 1) % k = 0 by rw [show k - 1 + 1 = k by omega, Nat.mod_self]]
          simp [Nat.mod_eq_of_lt (by omega : 2 < 4 * k)]
        · conv_lhs => rw [baseH0]
          conv_rhs => rw [baseH0]
          simp only [show ¬ (3 + 2 ≤ 3) by omega, show ¬ (9 ≤ 3 + 2 ∧ 3 + 2 ≤ 11) by omega,
            show ¬ (14 ≤ 3 + 2) by omega, show 2 ≤ 3 by omega, ite_true, ite_false,
            baseTableRaw, hx, hc, hswapT_last]
          rw [show (k - 1 + 1) % k = 0 by rw [show k - 1 + 1 = k by omega, Nat.mod_self]]
          simp [Nat.mod_eq_of_lt (by omega : 3 < 4 * k)]
      · have hT : baseTimeout k i = 2 := by unfold baseTimeout; rw [hx, hc]; simp; omega
        rw [hT] at h6 ⊢
        have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
        have hi_eq : i = 4 * k - 2 := by omega
        rcases hj with rfl | rfl | rfl | rfl
        · conv_lhs => rw [baseH0]
          conv_rhs => rw [baseH0]
          simp only [show 2 + 0 ≤ 3 by omega, show 0 ≤ 3 by omega, ite_true]
          rw [hi_eq, show 4 * k - 2 + (2 + 0) + 1 = 4 * k + 1 by omega, Nat.add_mod_left]
        · conv_lhs => rw [baseH0]
          conv_rhs => rw [baseH0]
          simp only [show 2 + 1 ≤ 3 by omega, show 1 ≤ 3 by omega, ite_true]
          rw [hi_eq, show 4 * k - 2 + (2 + 1) + 1 = 4 * k + 2 by omega, Nat.add_mod_left]
        · conv_lhs => rw [baseH0]
          conv_rhs => rw [baseH0]
          simp only [show ¬ (2 + 2 ≤ 3) by omega, show ¬ (9 ≤ 2 + 2 ∧ 2 + 2 ≤ 11) by omega,
            show ¬ (14 ≤ 2 + 2) by omega, show 2 ≤ 3 by omega, ite_true, ite_false,
            baseTableRaw, hx, hc, hswapT_last]
          rw [show (k - 1 + 1) % k = 0 by rw [show k - 1 + 1 = k by omega, Nat.mod_self]]
          simp [Nat.mod_eq_of_lt (by omega : 3 < 4 * k)]
        · conv_lhs => rw [baseH0]
          conv_rhs => rw [baseH0]
          simp only [show ¬ (2 + 3 ≤ 3) by omega, show ¬ (9 ≤ 2 + 3 ∧ 2 + 3 ≤ 11) by omega,
            show ¬ (14 ≤ 2 + 3) by omega, show 3 ≤ 3 by omega, ite_true, ite_false,
            baseTableRaw, hx, hc, hswapT_last]
          rw [show (k - 1 + 2) % k = 1 by rw [show k - 1 + 2 = k + 1 by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]]
          simp [Nat.mod_eq_of_lt (by omega : 4 < 4 * k)]
      · have hT : baseTimeout k i = 1 := by unfold baseTimeout; rw [hx, hc]; simp; omega
        rw [hT] at h6 ⊢
        have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
        have hi_eq : i = 4 * k - 1 := by omega
        rcases hj with rfl | rfl | rfl | rfl | rfl
        · conv_lhs => rw [baseH0]
          conv_rhs => rw [baseH0]
          simp only [show 1 + 0 ≤ 3 by omega, show 0 ≤ 3 by omega, ite_true]
          rw [hi_eq, show 4 * k - 1 + (1 + 0) + 1 = 4 * k + 1 by omega, Nat.add_mod_left]
        · conv_lhs => rw [baseH0]
          conv_rhs => rw [baseH0]
          simp only [show 1 + 1 ≤ 3 by omega, show 1 ≤ 3 by omega, ite_true]
          rw [hi_eq, show 4 * k - 1 + (1 + 1) + 1 = 4 * k + 2 by omega, Nat.add_mod_left]
        · conv_lhs => rw [baseH0]
          conv_rhs => rw [baseH0]
          simp only [show 1 + 2 ≤ 3 by omega, show 2 ≤ 3 by omega, ite_true]
          rw [hi_eq, show 4 * k - 1 + (1 + 2) + 1 = 4 * k + 3 by omega, Nat.add_mod_left]
        · conv_lhs => rw [baseH0]
          conv_rhs => rw [baseH0]
          simp only [show ¬ (1 + 3 ≤ 3) by omega, show ¬ (9 ≤ 1 + 3 ∧ 1 + 3 ≤ 11) by omega,
            show ¬ (14 ≤ 1 + 3) by omega, show 3 ≤ 3 by omega, ite_true, ite_false,
            baseTableRaw, hx, hc, hswapT_last]
          rw [show (k - 1 + 2) % k = 1 by rw [show k - 1 + 2 = k + 1 by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]]
          simp [Nat.mod_eq_of_lt (by omega : 4 < 4 * k)]
        · conv_lhs => rw [baseH0]
          conv_rhs => rw [baseH0]
          simp only [show ¬ (1 + 4 ≤ 3) by omega, show ¬ (9 ≤ 1 + 4 ∧ 1 + 4 ≤ 11) by omega,
            show ¬ (14 ≤ 1 + 4) by omega, show ¬ (4 ≤ 3) by omega, show ¬ (9 ≤ 4 ∧ 4 ≤ 11) by omega,
            show ¬ (14 ≤ 4) by omega, ite_false, baseTableRaw, hx, hc]
          rw [show (k - 1 + 1) % k = 0 by rw [show k - 1 + 1 = k by omega, Nat.mod_self]]
          simp
  have hrho_lhs : baseH k v i (baseTimeout k i + j) = baseH0 k i (baseTimeout k i + j) := by
    by_cases h5 : baseTimeout k i + j = 5
    · rw [h5, baseH, ite_eq_left rfl]
      have hx : i / 4 = k - 1 := by
        unfold baseTimeout at h5
        by_cases hc0 : i % 4 = 0 <;> simp only [hc0, ite_true, ite_false] at h5 <;> omega
      have hc : i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by
        unfold baseTimeout at h5
        by_cases hc0 : i % 4 = 0 <;> simp only [hc0, ite_true, ite_false] at h5 <;> omega
      have hswapT_last : swapT (k - 1) = k - 1 := by
        simp [swapT, show ¬ k - 1 = 0 by omega, show ¬ k - 1 = 1 by omega]
      have hval : baseH0 k i 5 = 3 ∨ baseH0 k i 5 = 4 := by
        rw [baseH0]
        simp only [show ¬ (5 ≤ 3) by omega, show ¬ (9 ≤ 5 ∧ 5 ≤ 11) by omega,
          show ¬ (14 ≤ 5) by omega, ite_false, baseTableRaw, hx]
        rcases hc with hc | hc | hc
        · left; simp only [hc, hswapT_last]
          rw [show (k - 1 + 1) % k = 0 by rw [show k - 1 + 1 = k by omega, Nat.mod_self]]
        · right; simp only [hc, hswapT_last]
          rw [show (k - 1 + 2) % k = 1 by rw [show k - 1 + 2 = k + 1 by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]]
        · left; simp only [hc]
          rw [show (k - 1 + 1) % k = 0 by rw [show k - 1 + 1 = k by omega, Nat.mod_self]]
      rcases hval with h | h <;> rw [h] <;> exact baseRho_of_ne v (by omega) (by omega) (by omega)
    · exact baseH_eq_baseH0_of_ne_five k v i _ h5
  have hrho_rhs : baseH k v 0 j = baseH0 k 0 j := by
    by_cases h5 : j = 5
    · rw [h5, baseH, ite_eq_left rfl]
      have hval : baseH0 k 0 5 = 4 := by
        rw [baseH0]
        simp only [show ¬ (5 ≤ 3) by omega, show ¬ (9 ≤ 5 ∧ 5 ≤ 11) by omega,
          show ¬ (14 ≤ 5) by omega, ite_false, baseTableRaw]
        simp [Nat.mod_eq_of_lt (by omega : 1 < k)]
      rw [hval]; exact baseRho_of_ne v (by omega) (by omega) (by omega)
    · exact baseH_eq_baseH0_of_ne_five k v 0 j h5
  rw [hrho_lhs, hrho_rhs, h0_eq]

/-- Running `a^j b` from state `(i, 0)` reaches `(baseH k v i j, 0)` for ALL `j : ℕ`. -/
theorem baseDFA_run_a_b {k : ℕ} (hk : 3 ≤ k) (v : BaseVariant) (i j : ℕ) (hi : i < 4 * k) :
    (baseDFA hk v).run ⟨i, hi, 0, baseTimeout_pos hi⟩ (List.replicate j 0 ++ [1]) =
    ⟨baseH k v i j, baseH_lt hk v i j, 0, baseTimeout_pos (baseH_lt hk v i j)⟩ := by
  have hrun_a : ∀ (s : BaseState k) (r : ℕ),
      (baseDFA hk v).run s (List.replicate r 0) =
      if h : s.j + r < baseTimeout k s.i then
        ⟨s.i, s.hi, s.j + r, h⟩
      else
        (baseDFA hk v).run (baseRoot hk) (List.replicate (r - (baseTimeout k s.i - s.j)) 0) := by
    intro s r
    induction r generalizing s with
    | zero =>
      simp only [List.replicate_zero, CompleteDFA.run, Nat.add_zero, s.hj, dite_true]
    | succ r ih =>
      rw [List.replicate_succ, CompleteDFA.run]
      have hstep0 : (baseDFA hk v).step s 0 =
          if h : s.j + 1 < baseTimeout k s.i then ⟨s.i, s.hi, s.j + 1, h⟩ else baseRoot hk := rfl
      rw [hstep0]
      by_cases hs1 : s.j + 1 < baseTimeout k s.i
      · rw [dite_eq_left hs1, ih ⟨s.i, s.hi, s.j + 1, hs1⟩]
        by_cases htot : s.j + (r + 1) < baseTimeout k s.i
        · rw [dite_eq_left (by dsimp; omega), dite_eq_left htot]
          exact BaseState.ext rfl (by dsimp; omega)
        · rw [dite_eq_right (by dsimp; omega), dite_eq_right htot]
          congr 2; dsimp; omega
      · rw [dite_eq_right hs1, dite_eq_right (by omega)]
        have hsj : s.j + 1 = baseTimeout k s.i := by have := s.hj; omega
        congr 2; omega
  induction j using Nat.strong_induction_on generalizing i hi with
  | ind j ih =>
    rw [CompleteDFA.run_append, hrun_a ⟨i, hi, 0, baseTimeout_pos hi⟩ j]
    by_cases hlt : 0 + j < baseTimeout k i
    · rw [dite_eq_left hlt]
      simp [CompleteDFA.run, baseDFA]
    · rw [dite_eq_right hlt]
      have hTpos : 0 < baseTimeout k i := baseTimeout_pos hi
      have hsub : j - baseTimeout k i < j := by omega
      have hrec := ih (j - baseTimeout k i) hsub 0 (by omega)
      have hstep : (baseDFA hk v).run ((baseDFA hk v).run (baseRoot hk) (List.replicate (j - (baseTimeout k i - 0)) 0)) [1] =
          (baseDFA hk v).run (baseRoot hk) (List.replicate (j - baseTimeout k i) 0 ++ [1]) := by
        rw [Nat.sub_zero, CompleteDFA.run_append]
      rw [hstep]
      have halign := baseH_return_align hk v i (j - baseTimeout k i) hi
      rw [show baseTimeout k i + (j - baseTimeout k i) = j by omega] at halign
      change (baseDFA hk v).run ⟨0, by omega, 0, baseTimeout_pos (by omega)⟩
        (List.replicate (j - baseTimeout k i) 0 ++ [1]) = _
      rw [hrec]
      exact BaseState.ext halign.symm rfl

/-! ### Exact `k = 3` action of `a^5 b` (§7) -/

theorem base_k3_a5b_actions :
    ([0, 4, 8, 3, 7, 11].map (fun i => baseH 3 .base i 5) = [4, 8, 0, 7, 11, 3]) ∧
    ([0, 4, 8, 3, 7, 11].map (fun i => baseH 3 .simple i 5) = [4, 7, 0, 11, 8, 3]) ∧
    ([0, 4, 8, 3, 7, 11].map (fun i => baseH 3 .symm i 5) = [4, 7, 0, 8, 11, 3]) := by
  have h0 : ∀ i : ℕ, baseH0 3 i 5 = baseTableRaw 3 i 5 := fun i => by rw [baseH0]; simp
  simp [baseH, h0, baseTableRaw, swapT, baseRho]

/-! ### §6.1: Minimal image `F = A ∪ D` and the 4 ordered column pairs -/

/-- The 4 ordered column pairs:
`0 ↦ (A, D)`, `1 ↦ (B, A)`, `2 ↦ (C, B)`, `3 ↦ (D, C)`. -/
def basePairVal (k : ℕ) (p : Fin 4) (t : Fin (2 * k)) : ℕ :=
  let c1 : ℕ := p.val
  let c2 : ℕ := (p.val + 3) % 4
  if t.val < k then 4 * t.val + c1 else 4 * (t.val - k) + c2

theorem basePairVal_lt {k : ℕ} (p : Fin 4) (t : Fin (2 * k)) : basePairVal k p t < 4 * k := by
  unfold basePairVal
  dsimp only
  split_ifs <;> have := t.isLt <;> have := p.isLt <;> omega

theorem basePairVal_injective {k : ℕ} (p : Fin 4) : Function.Injective (basePairVal k p) := by
  intro a b hab
  unfold basePairVal at hab
  dsimp only at hab
  split_ifs at hab <;> apply Fin.ext <;> have := p.isLt <;> have := a.isLt <;> have := b.isLt <;> omega

/-- State set corresponding to pair `p` in row `j = 0`. -/
def basePairSet {k : ℕ} (_hk : 3 ≤ k) (p : Fin 4) : Finset (BaseState k) :=
  Finset.univ.image fun t : Fin (2 * k) =>
    ⟨basePairVal k p t, basePairVal_lt p t, 0, baseTimeout_pos (basePairVal_lt p t)⟩

theorem basePairSet_card {k : ℕ} (hk : 3 ≤ k) (p : Fin 4) : (basePairSet hk p).card = 2 * k := by
  unfold basePairSet
  rw [Finset.card_image_of_injective _ (fun a b h => basePairVal_injective p (congrArg BaseState.i h))]
  simp

/-- The minimal image `F = A ∪ D` (pair `p = 0`). -/
def baseF {k : ℕ} (hk : 3 ≤ k) : Finset (BaseState k) := basePairSet hk 0

/-- For every `i < 4k`, `baseH k v i 5 ∈ A ∪ D`. -/
theorem baseH_five_mem_F {k : ℕ} (_hk : 3 ≤ k) (v : BaseVariant) (i : ℕ) (_hi : i < 4 * k) :
    baseH k v i 5 % 4 = 0 ∨ baseH k v i 5 % 4 = 3 := by
  have h0 : baseH0 k i 5 % 4 = 0 ∨ baseH0 k i 5 % 4 = 3 := by
    rw [baseH0]
    simp only [show ¬ (5 ≤ 3) by omega, ite_false, show ¬ (9 ≤ 5 ∧ 5 ≤ 11) by omega,
      show ¬ (14 ≤ 5) by omega, baseTableRaw]
    have hc : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
    rcases hc with hc | hc | hc | hc <;> simp only [hc] <;> omega
  rw [baseH, ite_eq_left rfl]
  cases v with
  | base => exact h0
  | simple =>
    dsimp [baseRho]; split_ifs <;> omega
  | symm =>
    dsimp [baseRho]; split_ifs <;> omega

/-- Every row-0 element `i` in `F` has `i % 4 = 0` or `i % 4 = 3`, and conversely. -/
theorem mem_baseF_iff {k : ℕ} (hk : 3 ≤ k) (s : BaseState k) :
    s ∈ baseF hk ↔ s.j = 0 ∧ (s.i % 4 = 0 ∨ s.i % 4 = 3) := by
  constructor
  · intro hs
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hs
    refine ⟨rfl, ?_⟩
    dsimp [basePairVal]
    split_ifs <;> omega
  · rintro ⟨hj, hc⟩
    refine Finset.mem_image.mpr ?_
    rcases hc with hc | hc
    · refine ⟨⟨s.i / 4, by have := s.hi; omega⟩, Finset.mem_univ _, BaseState.ext ?_ hj.symm⟩
      dsimp [basePairVal]; rw [ite_eq_left (by have := s.hi; omega)]; omega
    · refine ⟨⟨k + s.i / 4, by have := s.hi; omega⟩, Finset.mem_univ _, BaseState.ext ?_ hj.symm⟩
      dsimp [basePairVal]; rw [ite_eq_right (by omega)]; omega

/-- Surjectivity of `baseH k v · 5` onto `F = A ∪ D` (witnessed by `F` itself: `h_5(F) = F`). -/
theorem baseDFA_image_b_a5_b {k : ℕ} (hk : 3 ≤ k) (v : BaseVariant) :
    dfaImage (baseDFA hk v) Finset.univ [1, 0, 0, 0, 0, 0, 1] = baseF hk := by
  ext s
  constructor
  · intro hs
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hs
    have hstep1 : (baseDFA hk v).step q 1 = ⟨baseH k v q.i q.j, baseH_lt hk v q.i q.j, 0,
        baseTimeout_pos (baseH_lt hk v q.i q.j)⟩ := rfl
    have hrun := baseDFA_run_a_b hk v (baseH k v q.i q.j) 5 (baseH_lt hk v q.i q.j)
    rw [show ([1, 0, 0, 0, 0, 0, 1] : List (Fin 2)) = [1] ++ (List.replicate 5 0 ++ [1]) from rfl,
      CompleteDFA.run_append, show (baseDFA hk v).run q [1] = (baseDFA hk v).step q 1 from rfl,
      hstep1, hrun]
    exact (mem_baseF_iff hk _).mpr ⟨rfl, baseH_five_mem_F hk v _ (baseH_lt hk v q.i q.j)⟩
  · intro hs
    obtain ⟨hj, hc⟩ := (mem_baseF_iff hk s).mp hs
    let preRho : ℕ :=
      match v with
      | .base => s.i
      | .simple => if s.i = 7 then 8 else if s.i = 8 then 11 else if s.i = 11 then 7 else s.i
      | .symm => if s.i = 7 then 8 else if s.i = 8 then 7 else s.i
    have hpre_rho : baseRho v preRho = s.i := by
      cases v with
      | base => rfl
      | simple => dsimp [preRho, baseRho]; split_ifs <;> omega
      | symm => dsimp [preRho, baseRho]; split_ifs <;> omega
    have hpre_c : preRho % 4 = 0 ∨ preRho % 4 = 3 := by
      cases v with
      | base => exact hc
      | simple => dsimp [preRho]; split_ifs <;> omega
      | symm => dsimp [preRho]; split_ifs <;> omega
    have hpre_lt : preRho < 4 * k := by
      have := s.hi
      cases v with
      | base => exact this
      | simple => dsimp [preRho]; split_ifs <;> omega
      | symm => dsimp [preRho]; split_ifs <;> omega
    let x := preRho / 4
    let x0 := (x + k - 1) % k
    let p_i := 4 * x0 + preRho % 4
    have hx0_lt : x0 < k := Nat.mod_lt _ (by omega)
    have hp_lt : p_i < 4 * k := by
      dsimp [p_i]
      rcases hpre_c with h0 | h3 <;> omega
    have hp_h5 : baseH k v p_i 5 = s.i := by
      rw [baseH, ite_eq_left rfl, baseH0]
      simp only [show ¬ (5 ≤ 3) by omega, ite_false, show ¬ (9 ≤ 5 ∧ 5 ≤ 11) by omega,
        show ¬ (14 ≤ 5) by omega, baseTableRaw]
      have hdiv : p_i / 4 = x0 := by dsimp [p_i]; rcases hpre_c with h0 | h3 <;> omega
      have hmod : p_i % 4 = preRho % 4 := by dsimp [p_i]; rcases hpre_c with h0 | h3 <;> omega
      have hx0_1 : (x0 + 1) % k = x := by
        dsimp [x0]
        rw [Nat.mod_add_mod, show x + k - 1 + 1 = x + k by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega : x < k)]
      rcases hpre_c with h0 | h3
      · simp only [hdiv, hmod, h0, hx0_1]
        have : 4 * x + 0 = preRho := by omega
        rw [this, hpre_rho]
      · simp only [hdiv, hmod, h3, hx0_1]
        have : 4 * x + 3 = preRho := by omega
        rw [this, hpre_rho]
    let q_i := (p_i + 4 * k - 1) % (4 * k)
    have hq_lt : q_i < 4 * k := Nat.mod_lt _ (by omega)
    have hq_h0 : baseH k v q_i 0 = p_i := by
      rw [baseH_eq_baseH0_of_ne_five _ _ _ _ (by omega), baseH0, ite_eq_left (by omega)]
      dsimp [q_i]
      rw [Nat.add_zero, Nat.mod_add_mod, show p_i + 4 * k - 1 + 1 = p_i + 4 * k by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hp_lt]
    refine Finset.mem_image.mpr ⟨⟨q_i, hq_lt, 0, baseTimeout_pos hq_lt⟩, Finset.mem_univ _, ?_⟩
    rw [show ([1, 0, 0, 0, 0, 0, 1] : List (Fin 2)) = [1] ++ (List.replicate 5 0 ++ [1]) from rfl,
      CompleteDFA.run_append, show (baseDFA hk v).run ⟨q_i, hq_lt, 0, baseTimeout_pos hq_lt⟩ [1] =
        (baseDFA hk v).step ⟨q_i, hq_lt, 0, baseTimeout_pos hq_lt⟩ 1 from rfl]
    have hstep1 : (baseDFA hk v).step ⟨q_i, hq_lt, 0, baseTimeout_pos hq_lt⟩ 1 =
        ⟨p_i, hp_lt, 0, baseTimeout_pos hp_lt⟩ := BaseState.ext hq_h0 rfl
    rw [hstep1, baseDFA_run_a_b hk v p_i 5 hp_lt]
    exact BaseState.ext hp_h5 hj.symm

/-! ### §6.1–6.2: Block-preserving permutations, evenness, and minimal image `F` -/

/-- Direct `Fin k` cyclic shift `x ↦ (x + r) % k`. -/
def shiftPerm (k r : ℕ) (hk : 0 < k) : Perm (Fin k) where
  toFun x := ⟨(x.val + r) % k, Nat.mod_lt _ hk⟩
  invFun x := ⟨(x.val + (k - r % k)) % k, Nat.mod_lt _ hk⟩
  left_inv x := by
    apply Fin.ext; dsimp
    have hdiv := Nat.div_add_mod r k
    have hmod := Nat.mod_lt r hk
    have heq : x.val + r + (k - r % k) = x.val + (r / k + 1) * k := by
      have hk_mul : k * (r / k) = r / k * k := Nat.mul_comm k (r / k)
      rw [Nat.add_mul, Nat.one_mul]; omega
    rw [Nat.mod_add_mod, heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt x.isLt]
  right_inv x := by
    apply Fin.ext; dsimp
    have hdiv := Nat.div_add_mod r k
    have hmod := Nat.mod_lt r hk
    have heq : x.val + (k - r % k) + r = x.val + (r / k + 1) * k := by
      have hk_mul : k * (r / k) = r / k * k := Nat.mul_comm k (r / k)
      rw [Nat.add_mul, Nat.one_mul]; omega
    rw [Nat.mod_add_mod, heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt x.isLt]

theorem sign_shiftPerm_one {k : ℕ} (hk : Odd k) :
    Perm.sign (shiftPerm k 1 (by rcases hk with ⟨t, rfl⟩; omega)) = 1 := by
  have hkpos : 0 < k := by rcases hk with ⟨t, rfl⟩; omega
  have heq : shiftPerm k 1 hkpos = finRotate k := by
    rcases hk with ⟨t, rfl⟩
    ext x
    change (x.val + 1) % (2 * t + 1) = (finRotate (2 * t + 1) x).val
    by_cases hlast : x.val = 2 * t
    · have hx : x = Fin.last (2 * t) := Fin.ext hlast
      rw [hx, finRotate_last]; simp
    · have hlt : x.val + 1 < 2 * t + 1 := by have := x.isLt; omega
      have hne : x ≠ Fin.last (2 * t) := fun h => hlast (congrArg Fin.val h)
      rw [coe_finRotate_of_ne_last hne, Nat.mod_eq_of_lt hlt]
  rw [heq, sign_finRotate]
  rcases hk with ⟨t, rfl⟩
  simp [pow_mul]

theorem sign_shiftPerm {k : ℕ} (hk : Odd k) (r : ℕ) :
    Perm.sign (shiftPerm k r (by rcases hk with ⟨t, rfl⟩; omega)) = 1 := by
  have hkpos : 0 < k := by rcases hk with ⟨t, rfl⟩; omega
  have hpow : shiftPerm k r hkpos = (shiftPerm k 1 hkpos) ^ r := by
    induction r with
    | zero =>
      ext x; change (x.val + 0) % k = x.val; simp [Nat.mod_eq_of_lt x.isLt]
    | succ r ih =>
      rw [pow_succ']
      ext x
      rw [Perm.mul_apply, ← ih]
      change (x.val + (r + 1)) % k = ((x.val + r) % k + 1) % k
      rw [Nat.mod_add_mod, Nat.add_assoc]
  rw [hpow, map_pow, sign_shiftPerm_one hk, one_pow]

/-- `swapT` as a permutation of `Fin k` (`k ≥ 3`). -/
def swapTPerm (k : ℕ) (hk : 3 ≤ k) : Perm (Fin k) :=
  Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩

theorem swapTPerm_val {k : ℕ} (hk : 3 ≤ k) (x : Fin k) :
    (swapTPerm k hk x).val = swapT x.val := by
  unfold swapTPerm swapT
  by_cases h0 : x.val = 0
  · have hx : x = ⟨0, by omega⟩ := Fin.ext h0
    rw [hx]; simp
  · by_cases h1 : x.val = 1
    · have hx : x = ⟨1, by omega⟩ := Fin.ext h1
      rw [hx]; simp
    · rw [Equiv.swap_apply_of_ne_of_ne (fun h => h0 (congrArg Fin.val h))
        (fun h => h1 (congrArg Fin.val h))]
      simp [h0, h1]

theorem sign_swapTPerm {k : ℕ} (hk : 3 ≤ k) : Perm.sign (swapTPerm k hk) = -1 :=
  Perm.sign_swap (by intro h; have := congrArg Fin.val h; norm_num at this)

/-- `swapU` as a permutation of `Fin k` (`k ≥ 3`). -/
def swapUPerm (k : ℕ) (hk : 3 ≤ k) : Perm (Fin k) :=
  Equiv.swap ⟨0, by omega⟩ ⟨k - 1, by omega⟩

theorem swapUPerm_val {k : ℕ} (hk : 3 ≤ k) (x : Fin k) :
    (swapUPerm k hk x).val = swapU k x.val := by
  unfold swapUPerm swapU
  by_cases h0 : x.val = 0
  · have hx : x = ⟨0, by omega⟩ := Fin.ext h0
    rw [hx]; simp
  · by_cases h1 : x.val = k - 1
    · have hx : x = ⟨k - 1, by omega⟩ := Fin.ext h1
      rw [hx]; simp [show ¬ (k - 1 = 0) by omega]
    · rw [Equiv.swap_apply_of_ne_of_ne (fun h => h0 (congrArg Fin.val h))
        (fun h => h1 (congrArg Fin.val h))]
      simp [h0, h1]

theorem sign_swapUPerm {k : ℕ} (hk : 3 ≤ k) : Perm.sign (swapUPerm k hk) = -1 :=
  Perm.sign_swap (by intro h; have := congrArg Fin.val h; dsimp at this; omega)

/-- Block-preserving permutation `(f, g)` on `Fin (2 * k)` (`t < k ↦ f t`, `t ≥ k ↦ k + g (t - k)`). -/
def blockSamePerm {k : ℕ} (f g : Perm (Fin k)) : Perm (Fin (2 * k)) where
  toFun t :=
    if h : t.val < k then ⟨(f ⟨t.val, h⟩).val, by have := (f ⟨t.val, h⟩).isLt; omega⟩
    else ⟨k + (g ⟨t.val - k, by have := t.isLt; omega⟩).val, by
      have := (g ⟨t.val - k, by have := t.isLt; omega⟩).isLt; omega⟩
  invFun t :=
    if h : t.val < k then ⟨(f⁻¹ ⟨t.val, h⟩).val, by have := (f⁻¹ ⟨t.val, h⟩).isLt; omega⟩
    else ⟨k + (g⁻¹ ⟨t.val - k, by have := t.isLt; omega⟩).val, by
      have := (g⁻¹ ⟨t.val - k, by have := t.isLt; omega⟩).isLt; omega⟩
  left_inv t := by
    apply Fin.ext
    by_cases h : t.val < k
    · simp [h]
    · simp only [h, ↓reduceDIte,
        show ¬ (k + (g ⟨t.val - k, by have := t.isLt; omega⟩).val < k) by omega,
        Nat.add_sub_cancel_left]
      have hinv := congrArg Fin.val (g.symm_apply_apply ⟨t.val - k, by have := t.isLt; omega⟩)
      change (g⁻¹ (g ⟨t.val - k, by have := t.isLt; omega⟩)).val = t.val - k at hinv
      rw [hinv]; omega
  right_inv t := by
    apply Fin.ext
    by_cases h : t.val < k
    · simp [h]
    · simp only [h, ↓reduceDIte,
        show ¬ (k + (g⁻¹ ⟨t.val - k, by have := t.isLt; omega⟩).val < k) by omega,
        Nat.add_sub_cancel_left]
      have hinv := congrArg Fin.val (g.apply_symm_apply ⟨t.val - k, by have := t.isLt; omega⟩)
      change (g (g⁻¹ ⟨t.val - k, by have := t.isLt; omega⟩)).val = t.val - k at hinv
      rw [hinv]; omega

theorem blockSamePerm_apply_lt {k : ℕ} (f g : Perm (Fin k)) {t : Fin (2 * k)} (h : t.val < k) :
    (blockSamePerm f g t).val = (f ⟨t.val, h⟩).val := by
  simp [blockSamePerm, h]

theorem blockSamePerm_apply_ge {k : ℕ} (f g : Perm (Fin k)) {t : Fin (2 * k)} (h : k ≤ t.val) :
    (blockSamePerm f g t).val = k + (g ⟨t.val - k, by have := t.isLt; omega⟩).val := by
  simp [blockSamePerm, show ¬ (t.val < k) by omega]

/-- The block-swap involution on `Fin (2 * k)`: `t < k ↦ t + k`, `t ≥ k ↦ t - k`. -/
def blockSwapPerm (k : ℕ) : Perm (Fin (2 * k)) where
  toFun t := if h : t.val < k then ⟨t.val + k, by have := t.isLt; omega⟩ else ⟨t.val - k, by have := t.isLt; omega⟩
  invFun t := if h : t.val < k then ⟨t.val + k, by have := t.isLt; omega⟩ else ⟨t.val - k, by have := t.isLt; omega⟩
  left_inv t := by
    apply Fin.ext
    by_cases h : t.val < k
    · simp only [h, dite_true, show ¬ (t.val + k < k) by omega, dite_false]; omega
    · simp only [h, dite_false, show t.val - k < k by have := t.isLt; omega, dite_true]; omega
  right_inv t := by
    apply Fin.ext
    by_cases h : t.val < k
    · simp only [h, dite_true, show ¬ (t.val + k < k) by omega, dite_false]; omega
    · simp only [h, dite_false, show t.val - k < k by have := t.isLt; omega, dite_true]; omega

theorem blockSwapPerm_apply_lt {k : ℕ} {t : Fin (2 * k)} (h : t.val < k) :
    (blockSwapPerm k t).val = t.val + k := by
  simp [blockSwapPerm, h]

theorem blockSwapPerm_apply_ge {k : ℕ} {t : Fin (2 * k)} (h : k ≤ t.val) :
    (blockSwapPerm k t).val = t.val - k := by
  simp [blockSwapPerm, show ¬ (t.val < k) by omega]

theorem sign_blockSwapPerm (k : ℕ) : Perm.sign (blockSwapPerm k) = (-1 : ℤˣ) ^ k := by
  let sw (i : ℕ) : Perm (Fin (2 * k)) :=
    if h : i < k then Equiv.swap ⟨i, by omega⟩ ⟨i + k, by omega⟩ else 1
  have hsw_apply : ∀ (i : ℕ) (t : Fin (2 * k)),
      sw i t = if h : i < k then
        (if t.val = i then ⟨i + k, by omega⟩ else if t.val = i + k then ⟨i, by omega⟩ else t)
      else t := fun i t => by
    unfold sw
    split_ifs with h h1 h2
    · have ht : t = ⟨i, by omega⟩ := Fin.ext h1; rw [ht]; simp
    · have ht : t = ⟨i + k, by omega⟩ := Fin.ext h2; rw [ht]; simp
    · exact Equiv.swap_apply_of_ne_of_ne (fun he => h1 (congrArg Fin.val he))
        (fun he => h2 (congrArg Fin.val he))
    · rfl
  have hfold_eq : ∀ r : ℕ, (hr : r ≤ k) →
      let p := (List.range r).foldl (fun acc i => acc * sw i) 1
      (∀ t : Fin (2 * k), p t =
        if h : t.val < r then ⟨t.val + k, by omega⟩
        else if h2 : k ≤ t.val ∧ t.val < k + r then ⟨t.val - k, by have := t.isLt; omega⟩
        else t) ∧
      Perm.sign p = (-1 : ℤˣ) ^ r := by
    intro r hr
    induction r with
    | zero =>
      refine ⟨fun t => by simp, by simp⟩
    | succ r ih =>
      obtain ⟨hact, hsign⟩ := ih (by omega)
      have hlist : (List.range (r + 1)).foldl (fun acc i => acc * sw i) 1 =
          ((List.range r).foldl (fun acc i => acc * sw i) 1) * sw r := by
        rw [List.range_succ, List.foldl_append]; rfl
      refine ⟨fun t => ?_, ?_⟩
      · rw [hlist, Perm.mul_apply, hsw_apply r t, dite_eq_left (by omega : r < k)]
        apply Fin.ext
        by_cases ht1 : t.val = r
        · rw [ite_eq_left ht1, hact]; dsimp
          rw [dite_eq_right (by omega), dite_eq_right (by omega),
            dite_eq_left (by omega : t.val < r + 1)]
          dsimp; omega
        · rw [ite_eq_right ht1]
          by_cases ht2 : t.val = r + k
          · rw [ite_eq_left ht2, hact]; dsimp
            rw [dite_eq_right (by omega), dite_eq_right (by omega),
              dite_eq_right (by omega), dite_eq_left (by omega : k ≤ t.val ∧ t.val < k + (r + 1))]
            dsimp; omega
          · rw [ite_eq_right ht2, hact]
            by_cases h1 : t.val < r
            · rw [dite_eq_left h1, dite_eq_left (by omega : t.val < r + 1)]
            · rw [dite_eq_right h1, dite_eq_right (by omega : ¬ t.val < r + 1)]
              by_cases h2 : k ≤ t.val ∧ t.val < k + r
              · rw [dite_eq_left h2, dite_eq_left (by omega : k ≤ t.val ∧ t.val < k + (r + 1))]
              · rw [dite_eq_right h2, dite_eq_right (by omega : ¬ (k ≤ t.val ∧ t.val < k + (r + 1)))]
      · rw [hlist, map_mul, hsign, pow_succ]
        congr 1
        dsimp [sw]
        rw [dite_eq_left (by omega : r < k)]
        exact Perm.sign_swap (fun he => by have := congrArg Fin.val he; dsimp at this; omega)
  have hfull := hfold_eq k le_rfl
  have heq : (List.range k).foldl (fun acc i => acc * sw i) 1 = blockSwapPerm k := by
    ext t
    have hv := congrArg Fin.val (hfull.1 t)
    rw [hv]
    by_cases ht : t.val < k
    · rw [dite_eq_left ht, blockSwapPerm_apply_lt ht]
    · rw [dite_eq_right ht, dite_eq_left ⟨by omega, by have := t.isLt; omega⟩,
        blockSwapPerm_apply_ge (by omega)]
  rw [← heq, hfull.2]

theorem sign_blockSamePerm_left {k : ℕ} (f : Perm (Fin k)) :
    Perm.sign (blockSamePerm f 1) = Perm.sign f := by
  let ι : Fin k ↪ Fin (2 * k) :=
    ⟨fun x => ⟨x.val, by omega⟩, fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h)⟩
  let φ : Perm (Fin k) →* Perm (Fin (2 * k)) :=
    { toFun := fun p => blockSamePerm p 1
      map_one' := by
        ext t
        by_cases h : t.val < k
        · rw [blockSamePerm_apply_lt _ _ h]; rfl
        · rw [blockSamePerm_apply_ge _ _ (by omega)]; dsimp; omega
      map_mul' := fun p q => by
        ext t; rw [Perm.mul_apply]
        by_cases h : t.val < k
        · rw [blockSamePerm_apply_lt _ _ h,
            blockSamePerm_apply_lt _ _ (show (blockSamePerm q 1 t).val < k by
              rw [blockSamePerm_apply_lt _ _ h]; exact (q ⟨t.val, h⟩).isLt)]
          have hfin : (⟨(blockSamePerm q 1 t).val, by
              rw [blockSamePerm_apply_lt _ _ h]; exact (q ⟨t.val, h⟩).isLt⟩ : Fin k) = q ⟨t.val, h⟩ :=
            Fin.ext (blockSamePerm_apply_lt q 1 h)
          rw [hfin]; rfl
        · have hge : k ≤ (blockSamePerm q 1 t).val := by
            rw [blockSamePerm_apply_ge _ _ (by omega)]; omega
          rw [blockSamePerm_apply_ge _ _ (by omega), blockSamePerm_apply_ge _ _ hge]
          dsimp
          rw [blockSamePerm_apply_ge _ _ (by omega)]; dsimp; omega }
  have hswap : ∀ a b : Fin k, a ≠ b → Perm.sign (φ (Equiv.swap a b)) = -1 := fun a b hab => by
    have : φ (Equiv.swap a b) = Equiv.swap (ι a) (ι b) := by
      ext t
      by_cases h : t.val < k
      · change (blockSamePerm (Equiv.swap a b) 1 t).val = _
        rw [blockSamePerm_apply_lt _ _ h]
        by_cases ha : t.val = a.val
        · have ht : (⟨t.val, h⟩ : Fin k) = a := Fin.ext ha
          have ht' : t = ι a := Fin.ext ha
          rw [ht, ht']; simp; rfl
        · by_cases hb : t.val = b.val
          · have ht : (⟨t.val, h⟩ : Fin k) = b := Fin.ext hb
            have ht' : t = ι b := Fin.ext hb
            rw [ht, ht']; simp; rfl
          · rw [Equiv.swap_apply_of_ne_of_ne (fun he => ha (congrArg Fin.val he))
                (fun he => hb (congrArg Fin.val he)),
              Equiv.swap_apply_of_ne_of_ne (fun he => ha (congrArg Fin.val he))
                (fun he => hb (congrArg Fin.val he))]
      · change (blockSamePerm (Equiv.swap a b) 1 t).val = _
        rw [blockSamePerm_apply_ge _ _ (by omega)]
        have hnea : t ≠ ι a := fun he => by
          have hv : t.val = a.val := congrArg Fin.val he; have := a.isLt; omega
        have hneb : t ≠ ι b := fun he => by
          have hv : t.val = b.val := congrArg Fin.val he; have := b.isLt; omega
        rw [Equiv.swap_apply_of_ne_of_ne hnea hneb]
        dsimp; omega
    rw [this]; exact Perm.sign_swap (fun he => hab (ι.injective he))
  have hhom : ∀ p : Perm (Fin k), Perm.sign (φ p) = Perm.sign p := by
    intro p
    induction p using Equiv.Perm.swap_induction_on with
    | one => simp [map_one]
    | swap_mul q a b hab ih =>
      rw [map_mul, map_mul, map_mul, ih, hswap a b hab, Perm.sign_swap hab]
  exact hhom f

theorem sign_blockSamePerm {k : ℕ} (f g : Perm (Fin k)) :
    Perm.sign (blockSamePerm f g) = Perm.sign f * Perm.sign g := by
  have hdecomp : blockSamePerm f g =
      blockSamePerm f 1 * (blockSwapPerm k * blockSamePerm g 1 * blockSwapPerm k) := by
    ext t
    rw [Perm.mul_apply, Perm.mul_apply, Perm.mul_apply]
    by_cases h : t.val < k
    · have hs1 : (blockSwapPerm k t).val = t.val + k := blockSwapPerm_apply_lt h
      have hs2 : (blockSamePerm g 1 (blockSwapPerm k t)).val = t.val + k := by
        rw [blockSamePerm_apply_ge g 1 (by omega)]; dsimp; omega
      have hs3 : (blockSwapPerm k (blockSamePerm g 1 (blockSwapPerm k t))).val = t.val := by
        rw [blockSwapPerm_apply_ge (by omega), hs2]; omega
      rw [blockSamePerm_apply_lt f g h, blockSamePerm_apply_lt f 1 (by omega)]
      congr 2; exact Fin.ext hs3.symm
    · have hs1 : (blockSwapPerm k t).val = t.val - k := blockSwapPerm_apply_ge (by omega)
      have hsub : t.val - k < k := by have := t.isLt; omega
      have hs2 : (blockSamePerm g 1 (blockSwapPerm k t)).val = (g ⟨t.val - k, hsub⟩).val := by
        rw [blockSamePerm_apply_lt g 1 (by omega)]
        congr 2; exact Fin.ext hs1
      have hs3 : (blockSwapPerm k (blockSamePerm g 1 (blockSwapPerm k t))).val =
          (g ⟨t.val - k, hsub⟩).val + k := by
        rw [blockSwapPerm_apply_lt (by rw [hs2]; exact (g _).isLt), hs2]
      rw [blockSamePerm_apply_ge f g (by omega), blockSamePerm_apply_ge f 1 (by omega)]
      dsimp; omega
  rw [hdecomp, map_mul, map_mul, map_mul, sign_blockSamePerm_left f, sign_blockSamePerm_left g,
    sign_blockSwapPerm]
  have hsq : (-1 : ℤˣ) ^ k * (-1 : ℤˣ) ^ k = 1 := by
    rw [← mul_pow]; norm_num
  have hcomm : Perm.sign f * ((-1 : ℤˣ) ^ k * Perm.sign g * (-1 : ℤˣ) ^ k) =
      Perm.sign f * Perm.sign g * ((-1 : ℤˣ) ^ k * (-1 : ℤˣ) ^ k) := by ac_rfl
  rw [hcomm, hsq, mul_one]

/-- Block-swapping permutation `(f, g)` on `Fin (2 * k)`:
`t < k ↦ k + f t`, `t ≥ k ↦ g (t - k)`. -/
def blockCrossPerm {k : ℕ} (f g : Perm (Fin k)) : Perm (Fin (2 * k)) :=
  blockSwapPerm k * blockSamePerm f g

theorem blockCrossPerm_apply_lt {k : ℕ} (f g : Perm (Fin k)) {t : Fin (2 * k)} (h : t.val < k) :
    (blockCrossPerm f g t).val = k + (f ⟨t.val, h⟩).val := by
  change (blockSwapPerm k (blockSamePerm f g t)).val = _
  rw [blockSwapPerm_apply_lt (by rw [blockSamePerm_apply_lt _ _ h]; exact (f _).isLt),
    blockSamePerm_apply_lt _ _ h]; omega

theorem blockCrossPerm_apply_ge {k : ℕ} (f g : Perm (Fin k)) {t : Fin (2 * k)} (h : k ≤ t.val) :
    (blockCrossPerm f g t).val = (g ⟨t.val - k, by have := t.isLt; omega⟩).val := by
  change (blockSwapPerm k (blockSamePerm f g t)).val = _
  rw [blockSwapPerm_apply_ge (by rw [blockSamePerm_apply_ge _ _ h]; omega),
    blockSamePerm_apply_ge _ _ h]; omega

theorem sign_blockCrossPerm {k : ℕ} (hk : Odd k) (f g : Perm (Fin k)) :
    Perm.sign (blockCrossPerm f g) = -(Perm.sign f * Perm.sign g) := by
  unfold blockCrossPerm
  rw [map_mul, sign_blockSwapPerm, sign_blockSamePerm]
  rcases hk with ⟨t, rfl⟩
  simp [pow_add, pow_mul]

/-- A permutation `σ` of `Fin (2 * k)` is *even block-preserving* if it preserves the
2-block partition `{0..k-1}, {k..2k-1}` and has `sign σ = 1`. -/
def IsEvenBlockPerm (k : ℕ) (σ : Perm (Fin (2 * k))) : Prop :=
  Perm.sign σ = 1 ∧
  ((∀ t : Fin (2 * k), (σ t).val < k ↔ t.val < k) ∨
   (∀ t : Fin (2 * k), (σ t).val < k ↔ ¬ t.val < k))

theorem isEvenBlockPerm_one (k : ℕ) : IsEvenBlockPerm k 1 :=
  ⟨map_one _, Or.inl fun _ => Iff.rfl⟩

theorem isEvenBlockPerm_mul {k : ℕ} {a b : Perm (Fin (2 * k))}
    (ha : IsEvenBlockPerm k a) (hb : IsEvenBlockPerm k b) :
    IsEvenBlockPerm k (a * b) := by
  refine ⟨by rw [map_mul, ha.1, hb.1, mul_one], ?_⟩
  rcases ha.2 with h1 | h1 <;> rcases hb.2 with h2 | h2
  · left; intro t; simp [h1, h2]
  · right; intro t; simp [h1, h2]
  · right; intro t; simp [h1, h2]
  · left; intro t; simp [h1, h2]

theorem isEvenBlockPerm_inv {k : ℕ} {a : Perm (Fin (2 * k))}
    (ha : IsEvenBlockPerm k a) : IsEvenBlockPerm k a⁻¹ := by
  refine ⟨by rw [map_inv, ha.1, inv_one], ?_⟩
  rcases ha.2 with h1 | h1
  · left; intro t; simpa using (h1 (a⁻¹ t)).symm
  · right; intro t
    have := h1 (a⁻¹ t)
    rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at this
    exact (not_iff_comm.mp this.symm).symm

/-- Every `baseH0 k · j` maps every ordered column pair `basePairVal k p` bijectively to
some `basePairVal k p'` via an **even block-preserving permutation** (for odd `k ≥ 3`)! -/
theorem baseH0_pair_even_block {k : ℕ} (hk : 3 ≤ k) (hodd : Odd k) (p : Fin 4) (j : ℕ) :
    ∃ (p' : Fin 4) (σ : Perm (Fin (2 * k))),
      IsEvenBlockPerm k σ ∧
      ∀ t : Fin (2 * k), baseH0 k (basePairVal k p t) j = basePairVal k p' (σ t) := by
  have hkpos : 0 < k := by omega
  let sh := fun r : ℕ => shiftPerm k r hkpos
  let sT := swapTPerm k hk
  let sU := swapUPerm k hk
  have hsh_sign : ∀ r, Perm.sign (sh r) = 1 := fun r => sign_shiftPerm hodd r
  have hsT_sign : Perm.sign sT = -1 := sign_swapTPerm hk
  have hsU_sign : Perm.sign sU = -1 := sign_swapUPerm hk
  have hpair_lt : ∀ (q : Fin 4) (t : Fin (2 * k)), t.val < k →
      basePairVal k q t = 4 * t.val + q.val := fun q t ht => by
    unfold basePairVal; dsimp only; rw [ite_eq_left ht]
  have hpair_ge : ∀ (q : Fin 4) (t : Fin (2 * k)), k ≤ t.val →
      basePairVal k q t = 4 * (t.val - k) + (q.val + 3) % 4 := fun q t ht => by
    unfold basePairVal; dsimp only; rw [ite_eq_right (by omega)]
  have hsame_blk : ∀ (f g : Perm (Fin k)),
      ∀ t : Fin (2 * k), (blockSamePerm f g t).val < k ↔ t.val < k := fun f g t => by
    by_cases h : t.val < k
    · rw [blockSamePerm_apply_lt f g h]; simp [h, (f ⟨t.val, h⟩).isLt]
    · rw [blockSamePerm_apply_ge f g (by omega)]; simp [h]
  have hcross_blk : ∀ (f g : Perm (Fin k)),
      ∀ t : Fin (2 * k), (blockCrossPerm f g t).val < k ↔ ¬ t.val < k := fun f g t => by
    by_cases h : t.val < k
    · rw [blockCrossPerm_apply_lt f g h]; simp [h]
    · rw [blockCrossPerm_apply_ge f g (by omega)]; simp [h, (g _).isLt]
  induction j using Nat.strong_induction_on generalizing p with
  | ind j ih =>
    have hmk_same : ∀ (p' : Fin 4) (f g : Perm (Fin k)),
        Perm.sign f * Perm.sign g = 1 →
        (∀ t : Fin (2 * k), baseH0 k (basePairVal k p t) j = basePairVal k p' (blockSamePerm f g t)) →
        ∃ (p'' : Fin 4) (σ : Perm (Fin (2 * k))), IsEvenBlockPerm k σ ∧
          ∀ t : Fin (2 * k), baseH0 k (basePairVal k p t) j = basePairVal k p'' (σ t) :=
      fun p' f g hs hact => ⟨p', blockSamePerm f g,
        ⟨by rw [sign_blockSamePerm, hs], Or.inl (hsame_blk f g)⟩, hact⟩
    have hmk_cross : ∀ (p' : Fin 4) (f g : Perm (Fin k)),
        Perm.sign f * Perm.sign g = -1 →
        (∀ t : Fin (2 * k), baseH0 k (basePairVal k p t) j = basePairVal k p' (blockCrossPerm f g t)) →
        ∃ (p'' : Fin 4) (σ : Perm (Fin (2 * k))), IsEvenBlockPerm k σ ∧
          ∀ t : Fin (2 * k), baseH0 k (basePairVal k p t) j = basePairVal k p'' (σ t) :=
      fun p' f g hs hact => ⟨p', blockCrossPerm f g,
        ⟨by rw [sign_blockCrossPerm hodd, hs]; simp, Or.inr (hcross_blk f g)⟩, hact⟩
    by_cases h14 : 14 ≤ j
    · obtain ⟨p', σ, hσ, hact⟩ := ih (j - 8) (by omega) p
      refine ⟨p', σ * blockSamePerm (sh 1) (sh 1),
        isEvenBlockPerm_mul hσ ⟨by rw [sign_blockSamePerm, hsh_sign 1, mul_one], Or.inl (hsame_blk _ _)⟩,
        fun t => ?_⟩
      rw [show j = (j - 8) + 8 by omega, baseH0_recurrence k _ (j - 8) (by omega)]
      have hshift4 : (basePairVal k p t + 4) % (4 * k) =
          basePairVal k p (blockSamePerm (sh 1) (sh 1) t) := by
        by_cases ht : t.val < k
        · have hv := blockSamePerm_apply_lt (sh 1) (sh 1) ht
          change _ = (sh 1 ⟨t.val, ht⟩).val at hv
          rw [hpair_lt p t ht, hpair_lt p _ (by rw [hv]; exact (sh 1 _).isLt), hv]
          dsimp [sh, shiftPerm]
          have hdiv := Nat.div_add_mod (t.val + 1) k
          have hc : p.val < 4 := p.isLt
          rw [show 4 * t.val + p.val + 4 = 4 * k * ((t.val + 1) / k) + (4 * ((t.val + 1) % k) + p.val) by linarith,
            Nat.mul_add_mod, Nat.mod_eq_of_lt (by have := Nat.mod_lt (t.val + 1) hkpos; omega)]
        · have hv := blockSamePerm_apply_ge (sh 1) (sh 1) (by omega : k ≤ t.val)
          rw [hpair_ge p t (by omega), hpair_ge p _ (by omega), hv]
          dsimp [sh, shiftPerm]
          rw [show k + (t.val - k + 1) % k - k = (t.val - k + 1) % k by omega]
          have hdiv := Nat.div_add_mod (t.val - k + 1) k
          have hc : (p.val + 3) % 4 < 4 := Nat.mod_lt _ (by omega)
          rw [show 4 * (t.val - k) + (p.val + 3) % 4 + 4 =
              4 * k * ((t.val - k + 1) / k) + (4 * ((t.val - k + 1) % k) + (p.val + 3) % 4) by linarith,
            Nat.mul_add_mod, Nat.mod_eq_of_lt (by have := Nat.mod_lt (t.val - k + 1) hkpos; omega)]
      rw [hshift4, Perm.mul_apply, hact]
    · have hshift_row : ∀ s : ℕ, (∀ i, baseH0 k i j = (i + s) % (4 * k)) →
          ∃ (p' : Fin 4) (σ : Perm (Fin (2 * k))), IsEvenBlockPerm k σ ∧
            ∀ t : Fin (2 * k), baseH0 k (basePairVal k p t) j = basePairVal k p' (σ t) := by
        intro s hs
        have hstep1 : ∀ q : Fin 4, ∃ (q' : Fin 4) (σ : Perm (Fin (2 * k))), IsEvenBlockPerm k σ ∧
            ∀ t : Fin (2 * k), (basePairVal k q t + 1) % (4 * k) = basePairVal k q' (σ t) := by
          intro q
          have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by fin_cases q <;> simp
          rcases hq with rfl | rfl | rfl | rfl
          · refine ⟨1, blockSamePerm 1 (sh 1),
              ⟨by rw [sign_blockSamePerm, map_one, hsh_sign 1, mul_one], Or.inl (hsame_blk _ _)⟩,
              fun t => ?_⟩
            by_cases ht : t.val < k
            · have hv := blockSamePerm_apply_lt 1 (sh 1) ht
              change _ = t.val at hv
              rw [hpair_lt 0 t ht, hpair_lt 1 _ (by omega), hv]
              dsimp; exact Nat.mod_eq_of_lt (by omega)
            · have hv := blockSamePerm_apply_ge 1 (sh 1) (by omega : k ≤ t.val)
              rw [hpair_ge 0 t (by omega), hpair_ge 1 _ (by omega), hv]
              dsimp [sh, shiftPerm]
              rw [show k + (t.val - k + 1) % k - k = (t.val - k + 1) % k by omega]
              have hdiv := Nat.div_add_mod (t.val - k + 1) k
              rw [show 4 * (t.val - k) + 3 + 1 = 4 * k * ((t.val - k + 1) / k) + 4 * ((t.val - k + 1) % k) by linarith,
                Nat.mul_add_mod, Nat.mod_eq_of_lt (by have := Nat.mod_lt (t.val - k + 1) hkpos; omega)]
          · refine ⟨2, 1, isEvenBlockPerm_one k, fun t => ?_⟩
            rw [Perm.one_apply]
            by_cases ht : t.val < k
            · rw [hpair_lt 1 t ht, hpair_lt 2 t ht]; dsimp; exact Nat.mod_eq_of_lt (by omega)
            · rw [hpair_ge 1 t (by omega), hpair_ge 2 t (by omega)]; dsimp
              exact Nat.mod_eq_of_lt (by have := t.isLt; omega)
          · refine ⟨3, 1, isEvenBlockPerm_one k, fun t => ?_⟩
            rw [Perm.one_apply]
            by_cases ht : t.val < k
            · rw [hpair_lt 2 t ht, hpair_lt 3 t ht]; dsimp; exact Nat.mod_eq_of_lt (by omega)
            · rw [hpair_ge 2 t (by omega), hpair_ge 3 t (by omega)]; dsimp
              exact Nat.mod_eq_of_lt (by have := t.isLt; omega)
          · refine ⟨0, blockSamePerm (sh 1) 1,
              ⟨by rw [sign_blockSamePerm, hsh_sign 1, map_one, mul_one], Or.inl (hsame_blk _ _)⟩,
              fun t => ?_⟩
            by_cases ht : t.val < k
            · have hv := blockSamePerm_apply_lt (sh 1) 1 ht
              rw [hpair_lt 3 t ht, hpair_lt 0 _ (by rw [hv]; exact (sh 1 _).isLt), hv]
              dsimp [sh, shiftPerm]
              have hdiv := Nat.div_add_mod (t.val + 1) k
              rw [show 4 * t.val + 3 + 1 = 4 * k * ((t.val + 1) / k) + 4 * ((t.val + 1) % k) by linarith,
                Nat.mul_add_mod, Nat.mod_eq_of_lt (by have := Nat.mod_lt (t.val + 1) hkpos; omega)]
            · have hv := blockSamePerm_apply_ge (sh 1) 1 (by omega : k ≤ t.val)
              rw [hpair_ge 3 t (by omega), hpair_ge 0 _ (by omega), hv]
              dsimp; rw [show k + (t.val - k) - k = t.val - k by omega]
              exact Nat.mod_eq_of_lt (by have := t.isLt; omega)
        have hs_eq : ∀ q : Fin 4, ∀ r : ℕ, ∃ (q' : Fin 4) (σ : Perm (Fin (2 * k))), IsEvenBlockPerm k σ ∧
            ∀ t : Fin (2 * k), (basePairVal k q t + r) % (4 * k) = basePairVal k q' (σ t) := by
          intro q r
          induction r generalizing q with
          | zero => exact ⟨q, 1, isEvenBlockPerm_one k, fun t => by simp [Nat.mod_eq_of_lt (basePairVal_lt q t)]⟩
          | succ r ihr =>
            obtain ⟨q₁, σ₁, hσ₁, hact₁⟩ := hstep1 q
            obtain ⟨q₂, σ₂, hσ₂, hact₂⟩ := ihr q₁
            refine ⟨q₂, σ₂ * σ₁, isEvenBlockPerm_mul hσ₂ hσ₁, fun t => ?_⟩
            have h1 := hact₁ t
            have h2 := hact₂ (σ₁ t)
            calc (basePairVal k q t + (r + 1)) % (4 * k)
                = ((basePairVal k q t + 1) + r) % (4 * k) := by congr 1; omega
              _ = ((basePairVal k q t + 1) % (4 * k) + r) % (4 * k) := (Nat.mod_add_mod _ _ _).symm
              _ = (basePairVal k q₁ (σ₁ t) + r) % (4 * k) := by rw [h1]
              _ = basePairVal k q₂ ((σ₂ * σ₁) t) := by rw [Perm.mul_apply, h2]
        obtain ⟨q', σ, hσ, hact⟩ := hs_eq p s
        exact ⟨q', σ, hσ, fun t => by rw [hs, hact]⟩
      by_cases hj3 : j ≤ 3
      · exact hshift_row (j + 1) fun i => by rw [baseH0, ite_eq_left hj3, Nat.add_assoc]
      by_cases hj911 : 9 ≤ j ∧ j ≤ 11
      · exact hshift_row (j - 3) fun i => by
          rw [baseH0, ite_eq_right hj3, ite_eq_left hj911, Nat.add_sub_assoc (by omega)]
      have hj_cases : j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 12 ∨ j = 13 := by omega
      have hbase_tbl : ∀ i : ℕ, j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 12 ∨ j = 13 →
          baseH0 k i j = baseTableRaw k i j := fun i hj' => by
        rw [baseH0]
        rcases hj' with h | h | h | h | h | h | h <;> subst h <;> simp
      have hact_same : ∀ (p' : Fin 4) (f g : Perm (Fin k)),
          Perm.sign f * Perm.sign g = 1 →
          (∀ x : Fin k, baseTableRaw k (4 * x.val + p.val) j = 4 * (f x).val + p'.val) →
          (∀ x : Fin k, baseTableRaw k (4 * x.val + (p.val + 3) % 4) j = 4 * (g x).val + (p'.val + 3) % 4) →
          ∃ (p'' : Fin 4) (σ : Perm (Fin (2 * k))), IsEvenBlockPerm k σ ∧
            ∀ t : Fin (2 * k), baseH0 k (basePairVal k p t) j = basePairVal k p'' (σ t) :=
        fun p' f g hs h1 h2 => hmk_same p' f g hs fun t => by
          rw [hbase_tbl _ hj_cases]
          by_cases ht : t.val < k
          · have hv := blockSamePerm_apply_lt f g ht
            rw [hpair_lt p t ht, hpair_lt p' _ (by rw [hv]; exact (f _).isLt), hv]
            exact h1 ⟨t.val, ht⟩
          · have hv := blockSamePerm_apply_ge f g (by omega : k ≤ t.val)
            rw [hpair_ge p t (by omega), hpair_ge p' _ (by omega), hv]
            rw [show k + (g ⟨t.val - k, by have := t.isLt; omega⟩).val - k =
              (g ⟨t.val - k, by have := t.isLt; omega⟩).val by omega]
            exact h2 ⟨t.val - k, by have := t.isLt; omega⟩
      have hact_cross : ∀ (p' : Fin 4) (f g : Perm (Fin k)),
          Perm.sign f * Perm.sign g = -1 →
          (∀ x : Fin k, baseTableRaw k (4 * x.val + p.val) j = 4 * (f x).val + (p'.val + 3) % 4) →
          (∀ x : Fin k, baseTableRaw k (4 * x.val + (p.val + 3) % 4) j = 4 * (g x).val + p'.val) →
          ∃ (p'' : Fin 4) (σ : Perm (Fin (2 * k))), IsEvenBlockPerm k σ ∧
            ∀ t : Fin (2 * k), baseH0 k (basePairVal k p t) j = basePairVal k p'' (σ t) :=
        fun p' f g hs h1 h2 => hmk_cross p' f g hs fun t => by
          rw [hbase_tbl _ hj_cases]
          by_cases ht : t.val < k
          · have hv := blockCrossPerm_apply_lt f g ht
            rw [hpair_lt p t ht, hpair_ge p' _ (by omega), hv]
            rw [show k + (f ⟨t.val, ht⟩).val - k = (f ⟨t.val, ht⟩).val by omega]
            exact h1 ⟨t.val, ht⟩
          · have hv := blockCrossPerm_apply_ge f g (by omega : k ≤ t.val)
            rw [hpair_ge p t (by omega), hpair_lt p' _ (by rw [hv]; exact (g _).isLt), hv]
            exact h2 ⟨t.val - k, by have := t.isLt; omega⟩
      have hd0' : ∀ a : ℕ, (4 * a) / 4 = a := fun _ => by omega
      have hd1 : ∀ a : ℕ, (4 * a + 1) / 4 = a := fun _ => by omega
      have hd2 : ∀ a : ℕ, (4 * a + 2) / 4 = a := fun _ => by omega
      have hd3 : ∀ a : ℕ, (4 * a + 3) / 4 = a := fun _ => by omega
      have hm0' : ∀ a : ℕ, (4 * a) % 4 = 0 := fun _ => by omega
      have hm1 : ∀ a : ℕ, (4 * a + 1) % 4 = 1 := fun _ => by omega
      have hm2 : ∀ a : ℕ, (4 * a + 2) % 4 = 2 := fun _ => by omega
      have hm3 : ∀ a : ℕ, (4 * a + 3) % 4 = 3 := fun _ => by omega
      have hp : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 := by fin_cases p <;> simp
      have hsimp : ∀ (x : Fin k), ((x.val % k) = x.val) := fun x => Nat.mod_eq_of_lt x.isLt
      rcases hj_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rcases hp with rfl | rfl | rfl | rfl
      · exact hact_cross 0 1 (sh 2 * sT) (by simp [hsh_sign, hsT_sign])
          (fun x => by simp [baseTableRaw, hd0', hm0', hsimp x])
          (fun x => by simp [baseTableRaw, hd3, hm3, sh, shiftPerm, sT, swapTPerm_val])
      · exact hact_cross 3 (sh 1 * sT) 1 (by simp [hsh_sign, hsT_sign])
          (fun x => by simp [baseTableRaw, hd1, hm1, sh, shiftPerm, sT, swapTPerm_val])
          (fun x => by simp [baseTableRaw, hd0', hm0', hsimp x])
      · exact hact_same 3 (sh 1 * sT) (sh 1 * sT) (by simp [hsh_sign, hsT_sign])
          (fun x => by simp [baseTableRaw, hd2, hm2, sh, shiftPerm, sT, swapTPerm_val])
          (fun x => by simp [baseTableRaw, hd1, hm1, sh, shiftPerm, sT, swapTPerm_val])
      · exact hact_same 0 (sh 2 * sT) (sh 1 * sT) (by simp [hsh_sign, hsT_sign])
          (fun x => by simp [baseTableRaw, hd3, hm3, sh, shiftPerm, sT, swapTPerm_val])
          (fun x => by simp [baseTableRaw, hd2, hm2, sh, shiftPerm, sT, swapTPerm_val])
      · exact hact_same 0 (sh 1) (sh 1) (by simp [hsh_sign])
          (fun x => by simp [baseTableRaw, hd0', hm0', sh, shiftPerm])
          (fun x => by simp [baseTableRaw, hd3, hm3, sh, shiftPerm])
      · exact hact_cross 0 (sh 1 * sT) (sh 1) (by simp [hsh_sign, hsT_sign])
          (fun x => by simp [baseTableRaw, hd1, hm1, sh, shiftPerm, sT, swapTPerm_val])
          (fun x => by simp [baseTableRaw, hd0', hm0', sh, shiftPerm])
      · exact hact_same 0 (sh 2 * sT) (sh 1 * sT) (by simp [hsh_sign, hsT_sign])
          (fun x => by simp [baseTableRaw, hd2, hm2, sh, shiftPerm, sT, swapTPerm_val])
          (fun x => by simp [baseTableRaw, hd1, hm1, sh, shiftPerm, sT, swapTPerm_val])
      · exact hact_cross 0 (sh 1) (sh 2 * sT) (by simp [hsh_sign, hsT_sign])
          (fun x => by simp [baseTableRaw, hd3, hm3, sh, shiftPerm])
          (fun x => by simp [baseTableRaw, hd2, hm2, sh, shiftPerm, sT, swapTPerm_val])
      · exact hact_cross 0 1 (sh 2 * sT) (by simp [hsh_sign, hsT_sign])
          (fun x => by simp [baseTableRaw, hd0', hm0', hsimp x])
          (fun x => by simp [baseTableRaw, hd3, hm3, sh, shiftPerm, sT, swapTPerm_val])
      · exact hact_same 0 (sh 2) 1 (by simp [hsh_sign])
          (fun x => by simp [baseTableRaw, hd1, hm1, sh, shiftPerm])
          (fun x => by simp [baseTableRaw, hd0', hm0', hsimp x])
      · exact hact_cross 0 (sh 1 * sT) (sh 2) (by simp [hsh_sign, hsT_sign])
          (fun x => by simp [baseTableRaw, hd2, hm2, sh, shiftPerm, sT, swapTPerm_val])
          (fun x => by simp [baseTableRaw, hd1, hm1, sh, shiftPerm])
      · exact hact_same 0 (sh 2 * sT) (sh 1 * sT) (by simp [hsh_sign, hsT_sign])
          (fun x => by simp [baseTableRaw, hd3, hm3, sh, shiftPerm, sT, swapTPerm_val])
          (fun x => by simp [baseTableRaw, hd2, hm2, sh, shiftPerm, sT, swapTPerm_val])
      · exact hact_same 0 (sh 1) (sh 1) (by simp [hsh_sign])
          (fun x => by simp [baseTableRaw, hd0', hm0', sh, shiftPerm])
          (fun x => by simp [baseTableRaw, hd3, hm3, sh, shiftPerm])
      · exact hact_cross 0 (sh 1 * sT) (sh 1) (by simp [hsh_sign, hsT_sign])
          (fun x => by simp [baseTableRaw, hd1, hm1, sh, shiftPerm, sT, swapTPerm_val])
          (fun x => by simp [baseTableRaw, hd0', hm0', sh, shiftPerm])
      · exact hact_same 0 (sh 2 * sT) (sh 1 * sT) (by simp [hsh_sign, hsT_sign])
          (fun x => by simp [baseTableRaw, hd2, hm2, sh, shiftPerm, sT, swapTPerm_val])
          (fun x => by simp [baseTableRaw, hd1, hm1, sh, shiftPerm, sT, swapTPerm_val])
      · exact hact_cross 0 (sh 1) (sh 2 * sT) (by simp [hsh_sign, hsT_sign])
          (fun x => by simp [baseTableRaw, hd3, hm3, sh, shiftPerm])
          (fun x => by simp [baseTableRaw, hd2, hm2, sh, shiftPerm, sT, swapTPerm_val])
      · exact hact_same 1 (sh 1) (sh 2) (by simp [hsh_sign])
          (fun x => by simp [baseTableRaw, hd0', hm0', sh, shiftPerm])
          (fun x => by simp [baseTableRaw, hd3, hm3, sh, shiftPerm])
      · exact hact_cross 1 (sh 2 * sT) (sh 1) (by simp [hsh_sign, hsT_sign])
          (fun x => by simp [baseTableRaw, hd1, hm1, sh, shiftPerm, sT, swapTPerm_val])
          (fun x => by simp [baseTableRaw, hd0', hm0', sh, shiftPerm])
      · exact hact_cross 0 (sh 1) (sh 2 * sT) (by simp [hsh_sign, hsT_sign])
          (fun x => by simp [baseTableRaw, hd2, hm2, sh, shiftPerm])
          (fun x => by simp [baseTableRaw, hd1, hm1, sh, shiftPerm, sT, swapTPerm_val])
      · exact hact_same 0 (sh 2) (sh 1) (by simp [hsh_sign])
          (fun x => by simp [baseTableRaw, hd3, hm3, sh, shiftPerm])
          (fun x => by simp [baseTableRaw, hd2, hm2, sh, shiftPerm])
      · exact hact_cross 0 (sh 1 * sT) (sh 3) (by simp [hsh_sign, hsT_sign])
          (fun x => by simp [baseTableRaw, hd0', hm0', sh, shiftPerm, sT, swapTPerm_val])
          (fun x => by simp [baseTableRaw, hd3, hm3, sh, shiftPerm])
      · exact hact_cross 3 (sh 2) (sh 1 * sT) (by simp [hsh_sign, hsT_sign])
          (fun x => by simp [baseTableRaw, hd1, hm1, sh, shiftPerm])
          (fun x => by simp [baseTableRaw, hd0', hm0', sh, shiftPerm, sT, swapTPerm_val])
      · exact hact_same 3 (sh 2) (sh 2) (by simp [hsh_sign])
          (fun x => by simp [baseTableRaw, hd2, hm2, sh, shiftPerm])
          (fun x => by simp [baseTableRaw, hd1, hm1, sh, shiftPerm])
      · exact hact_same 0 (sh 3) (sh 2) (by simp [hsh_sign])
          (fun x => by simp [baseTableRaw, hd3, hm3, sh, shiftPerm])
          (fun x => by simp [baseTableRaw, hd2, hm2, sh, shiftPerm])
      · exact hact_same 0 (sh 2 * sT) (sh 2 * sU) (by simp [hsh_sign, hsT_sign, hsU_sign])
          (fun x => by simp [baseTableRaw, hd0', hm0', sh, shiftPerm, sT, swapTPerm_val])
          (fun x => by simp [baseTableRaw, hd3, hm3, sh, shiftPerm, sU, swapUPerm_val])
      · exact hact_cross 0 (sh 2) (sh 2 * sT) (by simp [hsh_sign, hsT_sign])
          (fun x => by simp [baseTableRaw, hd1, hm1, sh, shiftPerm])
          (fun x => by simp [baseTableRaw, hd0', hm0', sh, shiftPerm, sT, swapTPerm_val])
      · exact hact_same 0 (sh 3) (sh 2) (by simp [hsh_sign])
          (fun x => by simp [baseTableRaw, hd2, hm2, sh, shiftPerm])
          (fun x => by simp [baseTableRaw, hd1, hm1, sh, shiftPerm])
      · exact hact_cross 0 (sh 2 * sU) (sh 3) (by simp [hsh_sign, hsU_sign])
          (fun x => by simp [baseTableRaw, hd3, hm3, sh, shiftPerm, sU, swapUPerm_val])
          (fun x => by simp [baseTableRaw, hd2, hm2, sh, shiftPerm])

/-- Helper: if `baseH0 k (basePairVal k p t) 5 = basePairVal k p' (σ t)` for all `t`, then `p' = 0`. -/
private theorem pair_eq_zero_of_h0_five {k : ℕ} (hk : 3 ≤ k) {p p' : Fin 4} {σ : Perm (Fin (2 * k))}
    (hact : ∀ t : Fin (2 * k), baseH0 k (basePairVal k p t) 5 = basePairVal k p' (σ t)) :
    p' = 0 := by
  have hcheck : ∀ u : Fin (2 * k), basePairVal k p' u % 4 = 0 ∨ basePairVal k p' u % 4 = 3 := fun u => by
    have h0 := baseH_five_mem_F hk .base (basePairVal k p (σ⁻¹ u)) (basePairVal_lt p _)
    rw [baseH, ite_eq_left rfl, show baseRho .base = id from rfl, id_eq, hact,
      Equiv.Perm.inv_def, Equiv.apply_symm_apply] at h0
    exact h0
  have hA := hcheck ⟨0, by omega⟩
  have hD := hcheck ⟨k, by omega⟩
  dsimp [basePairVal] at hA hD
  rw [ite_eq_left (by omega : 0 < k)] at hA
  rw [ite_eq_right (by omega : ¬ (k < k))] at hD
  fin_cases p' <;> simp_all

/-- For `v = simple`, `baseRho .simple` is the 3-cycle `(7, 11, 8)` inside `baseF`, so every
`baseH k .simple · j` maps pair `p` to pair `p'` via an **even** permutation! -/
theorem baseH_pair_even_simple {k : ℕ} (hk : 3 ≤ k) (hodd : Odd k) (p : Fin 4) (j : ℕ) :
    ∃ (p' : Fin 4) (σ : Perm (Fin (2 * k))),
      Perm.sign σ = 1 ∧
      ∀ t : Fin (2 * k), baseH k .simple (basePairVal k p t) j = basePairVal k p' (σ t) := by
  obtain ⟨p', σ, hσ, hact⟩ := baseH0_pair_even_block hk hodd p j
  by_cases h5 : j = 5
  · rw [h5] at hact ⊢
    have hp'0 : p' = 0 := pair_eq_zero_of_h0_five hk hact
    rw [hp'0] at hact
    let ρ : Perm (Fin (2 * k)) :=
      c3 ⟨k + 1, by omega⟩ ⟨k + 2, by omega⟩ ⟨2, by omega⟩
    have hρ_val : ∀ t : Fin (2 * k), basePairVal k 0 (ρ t) = baseRho .simple (basePairVal k 0 t) := by
      intro t
      dsimp [ρ, basePairVal, baseRho]
      have hne1 : (⟨k + 1, by omega⟩ : Fin (2 * k)) ≠ ⟨k + 2, by omega⟩ := fun h => by
        have := congrArg Fin.val h; dsimp at this; omega
      have hne2 : (⟨k + 1, by omega⟩ : Fin (2 * k)) ≠ ⟨2, by omega⟩ := fun h => by
        have := congrArg Fin.val h; dsimp at this; omega
      have hne3 : (⟨k + 2, by omega⟩ : Fin (2 * k)) ≠ ⟨2, by omega⟩ := fun h => by
        have := congrArg Fin.val h; dsimp at this; omega
      have h7eq : basePairVal k 0 ⟨k + 1, by omega⟩ = 7 := by
        unfold basePairVal; dsimp only; rw [ite_eq_right (by omega)]; omega
      have h11eq : basePairVal k 0 ⟨k + 2, by omega⟩ = 11 := by
        unfold basePairVal; dsimp only; rw [ite_eq_right (by omega)]; omega
      have h8eq : basePairVal k 0 ⟨2, by omega⟩ = 8 := by
        unfold basePairVal; dsimp only; rw [ite_eq_left (by omega)]; rfl
      by_cases h7 : t = ⟨k + 1, by omega⟩
      · rw [h7, c3_apply_first hne1 hne2 hne3]
        change basePairVal k 0 ⟨k + 2, by omega⟩ = baseRho .simple (basePairVal k 0 ⟨k + 1, by omega⟩)
        rw [h11eq, h7eq]; rfl
      · by_cases h11 : t = ⟨k + 2, by omega⟩
        · rw [h11, c3_apply_second hne1 hne2 hne3]
          change basePairVal k 0 ⟨2, by omega⟩ = baseRho .simple (basePairVal k 0 ⟨k + 2, by omega⟩)
          rw [h8eq, h11eq]; rfl
        · by_cases h8 : t = ⟨2, by omega⟩
          · rw [h8, c3_apply_third hne1 hne2 hne3]
            change basePairVal k 0 ⟨k + 1, by omega⟩ = baseRho .simple (basePairVal k 0 ⟨2, by omega⟩)
            rw [h7eq, h8eq]; rfl
          · rw [c3_apply_of_ne h7 h11 h8]
            have hne7 : basePairVal k 0 t ≠ 7 := fun he => h7 (basePairVal_injective 0 (he.trans h7eq.symm))
            have hne11 : basePairVal k 0 t ≠ 11 := fun he => h11 (basePairVal_injective 0 (he.trans h11eq.symm))
            have hne8 : basePairVal k 0 t ≠ 8 := fun he => h8 (basePairVal_injective 0 (he.trans h8eq.symm))
            exact (baseRho_of_ne .simple hne7 hne8 hne11).symm
    have hρ_sign : Perm.sign ρ = 1 := by
      dsimp [ρ, c3]
      rw [map_mul, Perm.sign_swap (by intro h; have := congrArg Fin.val h; dsimp at this; omega),
        Perm.sign_swap (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
      simp
    refine ⟨0, ρ * σ, by rw [map_mul, hρ_sign, hσ.1, mul_one], fun t => ?_⟩
    rw [baseH, ite_eq_left rfl, hact t, Perm.mul_apply, hρ_val (σ t)]
  · exact ⟨p', σ, hσ.1, fun t => by rw [baseH_eq_baseH0_of_ne_five _ _ _ _ h5, hact t]⟩

/-- Helper: every `baseH k v · j` sends each pair `p` bijectively onto some pair `p'`. -/
private theorem baseH_pair_perm {k : ℕ} (hk : 3 ≤ k) (hodd : Odd k) (v : BaseVariant)
    (p : Fin 4) (j : ℕ) :
    ∃ (p' : Fin 4) (σ : Perm (Fin (2 * k))),
      (v = .simple → Perm.sign σ = 1) ∧
      (v = .base → IsEvenBlockPerm k σ) ∧
      ∀ t : Fin (2 * k), baseH k v (basePairVal k p t) j = basePairVal k p' (σ t) := by
  cases v with
  | base =>
    obtain ⟨p', σ, hσ, hact⟩ := baseH0_pair_even_block hk hodd p j
    refine ⟨p', σ, by simp, fun _ => hσ, fun t => ?_⟩
    rw [baseH, show baseRho .base = id from rfl]; simp only [id_eq]
    by_cases h5 : j = 5
    · rw [ite_eq_left h5, ← h5]; exact hact t
    · rw [ite_eq_right h5]; exact hact t
  | simple =>
    obtain ⟨p', σ, hσ, hact⟩ := baseH_pair_even_simple hk hodd p j
    exact ⟨p', σ, fun _ => hσ, by simp, fun t => hact t⟩
  | symm =>
    obtain ⟨p', σ, _, hact⟩ := baseH0_pair_even_block hk hodd p j
    by_cases h5 : j = 5
    · rw [h5] at hact ⊢
      have hp'0 : p' = 0 := pair_eq_zero_of_h0_five hk hact
      rw [hp'0] at hact
      let ρ : Perm (Fin (2 * k)) := Equiv.swap ⟨k + 1, by omega⟩ ⟨2, by omega⟩
      have hρ_val : ∀ t : Fin (2 * k), basePairVal k 0 (ρ t) = baseRho .symm (basePairVal k 0 t) := by
        intro t
        have h7eq : basePairVal k 0 ⟨k + 1, by omega⟩ = 7 := by
          unfold basePairVal; dsimp only; rw [ite_eq_right (by omega)]; omega
        have h8eq : basePairVal k 0 ⟨2, by omega⟩ = 8 := by
          unfold basePairVal; dsimp only; rw [ite_eq_left (by omega)]; rfl
        by_cases h7 : t = ⟨k + 1, by omega⟩
        · rw [h7]; dsimp [ρ]; rw [Equiv.swap_apply_left, h8eq, h7eq]; rfl
        · by_cases h8 : t = ⟨2, by omega⟩
          · rw [h8]; dsimp [ρ]; rw [Equiv.swap_apply_right, h7eq, h8eq]; rfl
          · dsimp [ρ]; rw [Equiv.swap_apply_of_ne_of_ne h7 h8]
            have hne7 : basePairVal k 0 t ≠ 7 := fun he => h7 (basePairVal_injective 0 (he.trans h7eq.symm))
            have hne8 : basePairVal k 0 t ≠ 8 := fun he => h8 (basePairVal_injective 0 (he.trans h8eq.symm))
            simp only [baseRho, hne7, hne8, ite_false]
      exact ⟨0, ρ * σ, by simp, by simp,
        fun t => by rw [baseH, ite_eq_left rfl, hact t, Perm.mul_apply, hρ_val (σ t)]⟩
    · exact ⟨p', σ, by simp, by simp,
        fun t => by rw [baseH_eq_baseH0_of_ne_five _ _ _ _ h5, hact t]⟩

/-- Helper: splitting a word containing `1` at its first `1`. -/
private theorem list_split_first_one : ∀ (u : List (Fin 2)), (1 : Fin 2) ∈ u →
    ∃ (j : ℕ) (rest : List (Fin 2)), u = List.replicate j 0 ++ [1] ++ rest := by
  intro u
  induction u with
  | nil => intro h; simp at h
  | cons a as ih =>
    intro h
    fin_cases a
    · rcases List.mem_cons.mp h with h1 | h1
      · exact absurd h1 (by decide)
      · obtain ⟨j, rest, hr⟩ := ih h1
        exact ⟨j + 1, rest, by simp [List.replicate_succ, hr]⟩
    · exact ⟨0, as, by simp⟩

/-- Running a word that is `[]` or ends in `1` maps each pair `p` bijectively onto some pair `p'`. -/
private theorem baseDFA_blocks_pair {k : ℕ} (hk : 3 ≤ k) (hodd : Odd k) (v : BaseVariant)
    (w : List (Fin 2)) (p : Fin 4) (hw : w = [] ∨ ∃ w', w = w' ++ [1]) :
    ∃ (p' : Fin 4) (σ : Perm (Fin (2 * k))),
      (v = .simple → Perm.sign σ = 1) ∧
      (v = .base → IsEvenBlockPerm k σ) ∧
      ∀ t : Fin (2 * k),
        (baseDFA hk v).run
          ⟨basePairVal k p t, basePairVal_lt p t, 0, baseTimeout_pos (basePairVal_lt p t)⟩ w =
        ⟨basePairVal k p' (σ t), basePairVal_lt p' (σ t), 0, baseTimeout_pos (basePairVal_lt p' (σ t))⟩ := by
  induction hlen : w.length using Nat.strong_induction_on generalizing w p with
  | ind n ih =>
    rcases hw with rfl | ⟨w', hw'⟩
    · exact ⟨p, 1, fun _ => map_one _, fun _ => isEvenBlockPerm_one k, fun _ => rfl⟩
    · obtain ⟨j, rest, hr⟩ := list_split_first_one w (by rw [hw']; simp)
      obtain ⟨p₁, σ₁, hs₁, hb₁, hact₁⟩ := baseH_pair_perm hk hodd v p j
      have hrest_ok : rest = [] ∨ ∃ r', rest = r' ++ [1] := by
        cases rest with
        | nil => exact Or.inl rfl
        | cons c cs =>
          right
          have hlast1 : (c :: cs).getLast (by simp) = 1 := by
            have := congrArg (fun l : List (Fin 2) => l.getLast?) (hr.symm.trans hw')
            simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil c cs),
              List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
              List.getLast?_singleton, List.getLast?_eq_some_getLast (List.cons_ne_nil c cs)] at this
            exact Option.some.inj this
          exact ⟨(c :: cs).dropLast, by rw [← hlast1]; exact (List.dropLast_append_getLast (by simp)).symm⟩
      obtain ⟨p₂, σ₂, hs₂, hb₂, hact₂⟩ :=
        ih rest.length (by rw [← hlen, hr]; simp; omega) rest p₁ hrest_ok rfl
      refine ⟨p₂, σ₂ * σ₁,
        fun hv => by rw [map_mul, hs₂ hv, hs₁ hv, mul_one],
        fun hv => isEvenBlockPerm_mul (hb₂ hv) (hb₁ hv),
        fun t => ?_⟩
      rw [hr, CompleteDFA.run_append, baseDFA_run_a_b hk v _ j (basePairVal_lt p t)]
      have hst : (⟨baseH k v (basePairVal k p t) j, baseH_lt hk v _ j, 0,
          baseTimeout_pos (baseH_lt hk v _ j)⟩ : BaseState k) =
          ⟨basePairVal k p₁ (σ₁ t), basePairVal_lt p₁ (σ₁ t), 0, baseTimeout_pos (basePairVal_lt p₁ (σ₁ t))⟩ :=
        BaseState.ext (hact₁ t) rfl
      rw [hst, hact₂ (σ₁ t), Perm.mul_apply]

/-- Image of `basePairSet hk p` under a word that is `[]` or ends in `1` is some `basePairSet hk p'`. -/
private theorem baseDFA_image_blocks_pair {k : ℕ} (hk : 3 ≤ k) (hodd : Odd k) (v : BaseVariant)
    (w : List (Fin 2)) (p : Fin 4) (hw : w = [] ∨ ∃ w', w = w' ++ [1]) :
    ∃ p' : Fin 4, dfaImage (baseDFA hk v) (basePairSet hk p) w = basePairSet hk p' := by
  obtain ⟨p', σ, _, _, hact⟩ := baseDFA_blocks_pair hk hodd v w p hw
  refine ⟨p', ?_⟩
  ext s
  simp only [dfaImage, Finset.mem_image, basePairSet, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
    exact ⟨σ t, (hact t).symm⟩
  · rintro ⟨t', rfl⟩
    refine ⟨⟨basePairVal k p (σ⁻¹ t'), basePairVal_lt p _, 0, baseTimeout_pos (basePairVal_lt p _)⟩,
      ⟨σ⁻¹ t', rfl⟩, ?_⟩
    rw [hact (σ⁻¹ t')]
    exact BaseState.ext (by rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply]) rfl

/-- **`baseF` is a minimal image of `baseDFA hk v` of size `2k`**! -/
theorem baseDFA_minImage_F {k : ℕ} (hk : 3 ≤ k) (hodd : Odd k) (v : BaseVariant) :
    IsMinImage (baseDFA hk v) (baseF hk) := by
  refine ⟨⟨[1, 0, 0, 0, 0, 0, 1], baseDFA_image_b_a5_b hk v⟩, fun w => ?_⟩
  have hge_wb : (dfaImage (baseDFA hk v) Finset.univ (w ++ [1])).card ≤
      (dfaImage (baseDFA hk v) Finset.univ w).card := by
    rw [dfaImage_append]; exact dfaImage_card_le (baseDFA hk v) _ _
  have hsub_ge : (dfaImage (baseDFA hk v) (baseF hk) (w ++ [1])).card ≤
      (dfaImage (baseDFA hk v) Finset.univ (w ++ [1])).card :=
    Finset.card_le_card (Finset.image_subset_image (Finset.subset_univ _))
  obtain ⟨p', hp'⟩ := baseDFA_image_blocks_pair hk hodd v (w ++ [1]) 0 (Or.inr ⟨w, rfl⟩)
  calc (baseF hk).card = 2 * k := basePairSet_card hk 0
    _ = (basePairSet hk p').card := (basePairSet_card hk p').symm
    _ = (dfaImage (baseDFA hk v) (baseF hk) (w ++ [1])).card := by rw [← hp']; rfl
    _ ≤ (dfaImage (baseDFA hk v) Finset.univ (w ++ [1])).card := hsub_ge
    _ ≤ (dfaImage (baseDFA hk v) Finset.univ w).card := hge_wb

/-- Canonical bijection `Fin (2 * k) ≃ {s : BaseState k // s ∈ baseF hk}`. -/
noncomputable def baseFEquiv {k : ℕ} (hk : 3 ≤ k) : Fin (2 * k) ≃ {s : BaseState k // s ∈ baseF hk} :=
  Equiv.ofBijective
    (fun t => ⟨⟨basePairVal k 0 t, basePairVal_lt 0 t, 0, baseTimeout_pos (basePairVal_lt 0 t)⟩,
      Finset.mem_image.mpr ⟨t, Finset.mem_univ t, rfl⟩⟩)
    ⟨fun _ _ h => basePairVal_injective 0 (congrArg (fun x => x.1.i) h),
     fun ⟨_, hs⟩ => by
       obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hs
       exact ⟨t, rfl⟩⟩

/-- Any word mapping `baseF hk` into `baseF hk` either is `[]` or ends in `1`. -/
private theorem word_stabilizing_baseF_ends_in_b {k : ℕ} (hk : 3 ≤ k) (hodd : Odd k) (v : BaseVariant)
    (w : List (Fin 2)) (hw : ∀ s ∈ baseF hk, (baseDFA hk v).run s w ∈ baseF hk) :
    w = [] ∨ ∃ w' : List (Fin 2), w = w' ++ [1] := by
  by_cases hnil : w = []
  · exact Or.inl hnil
  · right
    by_contra hno1
    have hlast : w.getLast hnil = 0 := by
      have hne1 : w.getLast hnil ≠ 1 := fun h1 => hno1 ⟨w.dropLast, by
        rw [← h1]; exact (List.dropLast_append_getLast hnil).symm⟩
      have := (w.getLast hnil).isLt
      exact Fin.ext (by omega)
    have hsplit : ∃ (pref : List (Fin 2)) (t : ℕ), 0 < t ∧ w = pref ++ List.replicate t 0 ∧
        (pref = [] ∨ ∃ p', pref = p' ++ [1]) := by
      have hrev : ∀ (l : List (Fin 2)), ∀ hne : l ≠ [], l.getLast hne = 0 →
          ∃ (pref : List (Fin 2)) (t : ℕ), 0 < t ∧ l = pref ++ List.replicate t 0 ∧
            (pref = [] ∨ ∃ p', pref = p' ++ [1]) := by
        intro l
        induction hlen : l.length using Nat.strong_induction_on generalizing l with
        | ind n ih =>
          intro hne hl0
          let dl := l.dropLast
          have heq : l = dl ++ [0] := by rw [← hl0]; exact (List.dropLast_append_getLast hne).symm
          by_cases hdl : dl = []
          · exact ⟨[], 1, by omega, by rw [heq, hdl]; rfl, Or.inl rfl⟩
          · by_cases hdlast : dl.getLast hdl = 0
            · obtain ⟨pref, t, ht, hdl_eq, hp⟩ := ih dl.length (by rw [← hlen, heq]; simp) dl rfl hdl hdlast
              exact ⟨pref, t + 1, by omega, by rw [heq, hdl_eq, List.append_assoc, List.replicate_succ'], hp⟩
            · have hdlast1 : dl.getLast hdl = 1 := Fin.ext (by have := (dl.getLast hdl).isLt; omega)
              exact ⟨dl, 1, by omega, heq, Or.inr ⟨dl.dropLast, by
                rw [← hdlast1]; exact (List.dropLast_append_getLast hdl).symm⟩⟩
      exact hrev w hnil hlast
    obtain ⟨pref, t, ht, hw_eq, hpref⟩ := hsplit
    have hrun_a_j0 : ∀ (i : ℕ) (hi : i < 4 * k) (r : ℕ),
        ((baseDFA hk v).run ⟨i, hi, 0, baseTimeout_pos hi⟩ (List.replicate r 0)).j = 0 →
        r = 0 ∨ (baseTimeout k i ≤ r ∧ 8 * k ∣ (r - baseTimeout k i)) := by
      intro i hi r
      induction hlen : r using Nat.strong_induction_on generalizing i r with
      | ind n ih =>
        intro hj0
        by_cases hr0 : r = 0
        · exact Or.inl (by rw [← hlen, hr0])
        · right
          have hTpos : 0 < baseTimeout k i := baseTimeout_pos hi
          have hrun_a : ∀ (s : BaseState k) (m : ℕ),
              (baseDFA hk v).run s (List.replicate m 0) =
              if h : s.j + m < baseTimeout k s.i then ⟨s.i, s.hi, s.j + m, h⟩
              else (baseDFA hk v).run (baseRoot hk) (List.replicate (m - (baseTimeout k s.i - s.j)) 0) := by
            intro s m
            induction m generalizing s with
            | zero => simp only [List.replicate_zero, CompleteDFA.run, Nat.add_zero, s.hj, dite_true]
            | succ m ihm =>
              rw [List.replicate_succ, CompleteDFA.run]
              have hstep : (baseDFA hk v).step s 0 =
                  if h : s.j + 1 < baseTimeout k s.i then ⟨s.i, s.hi, s.j + 1, h⟩ else baseRoot hk := by
                simp only [baseDFA, ite_true]
              rw [hstep]
              by_cases h1 : s.j + 1 < baseTimeout k s.i
              · rw [dite_eq_left h1, ihm ⟨s.i, s.hi, s.j + 1, h1⟩]
                by_cases h2 : s.j + (m + 1) < baseTimeout k s.i
                · rw [dite_eq_left (by dsimp; omega), dite_eq_left h2]; exact BaseState.ext rfl (by dsimp; omega)
                · rw [dite_eq_right (by dsimp; omega), dite_eq_right h2]; congr 2; dsimp; omega
              · rw [dite_eq_right h1, dite_eq_right (by omega : ¬ s.j + (m + 1) < baseTimeout k s.i)]
                have heq_m : m = m + 1 - (baseTimeout k s.i - s.j) := by have := s.hj; omega
                rw [← heq_m]
          have hrun_r := hrun_a ⟨i, hi, 0, hTpos⟩ r
          rw [← hlen] at hj0 ⊢
          rw [hrun_r] at hj0
          by_cases hlt : 0 + r < baseTimeout k i
          · rw [dite_eq_left hlt] at hj0; dsimp at hj0; omega
          · rw [dite_eq_right hlt] at hj0
            have hge : baseTimeout k i ≤ r := by omega
            refine ⟨hge, ?_⟩
            have hj0' : ((baseDFA hk v).run ⟨0, by omega, 0, baseTimeout_pos (by omega)⟩
                (List.replicate (r - baseTimeout k i) 0)).j = 0 := by
              simpa [baseRoot] using hj0
            rcases ih (r - baseTimeout k i) (by omega) 0 (by omega) (r - baseTimeout k i) rfl hj0' with
              h0 | ⟨hge2, hdvd⟩
            · rw [h0]; exact dvd_zero _
            · have hT0 : baseTimeout k 0 = 8 * k := by simp [baseTimeout]
              rw [hT0] at hge2 hdvd
              rw [show r - baseTimeout k i = 8 * k + (r - baseTimeout k i - 8 * k) by omega]
              exact dvd_add (dvd_refl _) hdvd
    obtain ⟨p, hp⟩ := baseDFA_image_blocks_pair hk hodd v pref 0 hpref
    have hmem_pair : ∀ x : Fin (2 * k),
        ((baseDFA hk v).run ⟨basePairVal k p x, basePairVal_lt p x, 0, baseTimeout_pos (basePairVal_lt p x)⟩
          (List.replicate t 0)).j = 0 := fun x => by
      have hmem : (⟨basePairVal k p x, basePairVal_lt p x, 0, baseTimeout_pos (basePairVal_lt p x)⟩ : BaseState k) ∈
          dfaImage (baseDFA hk v) (baseF hk) pref := by
        change _ ∈ dfaImage (baseDFA hk v) (basePairSet hk 0) pref
        rw [hp]; exact Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩
      obtain ⟨s, hs, hseq⟩ := Finset.mem_image.mp hmem
      have hr := hw s hs
      rw [hw_eq, CompleteDFA.run_append, hseq] at hr
      exact ((mem_baseF_iff hk _).mp hr).1
    have h1 := (hrun_a_j0 _ (basePairVal_lt p ⟨0, by omega⟩) t (hmem_pair ⟨0, by omega⟩)).resolve_left (by omega)
    have h2 := (hrun_a_j0 _ (basePairVal_lt p ⟨1, by omega⟩) t (hmem_pair ⟨1, by omega⟩)).resolve_left (by omega)
    have hT0_eq : baseTimeout k (basePairVal k p ⟨0, by omega⟩) =
        8 * k - (if p.val = 0 then 0 else 4 + p.val) := by
      unfold baseTimeout basePairVal
      simp only [show (0 : ℕ) < k by omega, ite_true, Nat.mul_zero, Nat.zero_add,
        Nat.div_eq_of_lt p.isLt, Nat.mod_eq_of_lt p.isLt, Nat.sub_zero]
    have hT1_eq : baseTimeout k (basePairVal k p ⟨1, by omega⟩) =
        8 * (k - 1) - (if p.val = 0 then 0 else 4 + p.val) := by
      unfold baseTimeout basePairVal
      have hp4 : p.val < 4 := p.isLt
      simp only [show (1 : ℕ) < k by omega, ite_true, Nat.mul_one,
        show (4 + p.val) / 4 = 1 by omega, show (4 + p.val) % 4 = p.val by omega]
    have hdiff : baseTimeout k (basePairVal k p ⟨0, by omega⟩) -
        baseTimeout k (basePairVal k p ⟨1, by omega⟩) = 8 := by
      rw [hT0_eq, hT1_eq]; by_cases h0 : p.val = 0 <;> simp only [h0, ite_true, ite_false] <;> omega
    have hdvd8 : 8 * k ∣ 8 := by
      have := Nat.dvd_sub h2.2 h1.2
      rwa [show t - baseTimeout k (basePairVal k p ⟨1, by omega⟩) -
          (t - baseTimeout k (basePairVal k p ⟨0, by omega⟩)) = 8 by omega] at this
    have := Nat.le_of_dvd (by omega) hdvd8
    omega

/-- Common extraction helper: every element of `dfaGroup (baseDFA hk v) (baseF hk) _`
comes from a block word preserving `p = 0`. -/
private theorem dfaGroup_base_spec {k : ℕ} (hk : 3 ≤ k) (hodd : Odd k) (v : BaseVariant)
    {g : Perm {s : BaseState k // s ∈ baseF hk}}
    (hg : g ∈ dfaGroup (baseDFA hk v) (baseF hk) (baseDFA_minImage_F hk hodd v)) :
    (v = .simple → Perm.sign ((baseFEquiv hk).symm.permCongr g) = 1) ∧
    (v = .base → IsEvenBlockPerm k ((baseFEquiv hk).symm.permCongr g)) := by
  obtain ⟨w, hw⟩ := hg
  have hstab : ∀ s ∈ baseF hk, (baseDFA hk v).run s w ∈ baseF hk := fun s hs => by
    have := hw ⟨s, hs⟩; rw [this]; exact (g ⟨s, hs⟩).2
  obtain ⟨p', σ, hs, hb, hact⟩ :=
    baseDFA_blocks_pair hk hodd v w 0 (word_stabilizing_baseF_ends_in_b hk hodd v w hstab)
  have hp'0 : p' = 0 := by
    have hA := hstab _ (baseFEquiv hk (σ⁻¹ ⟨0, by omega⟩)).2
    have hD := hstab _ (baseFEquiv hk (σ⁻¹ ⟨k, by omega⟩)).2
    have hrunA := hact (σ⁻¹ ⟨0, by omega⟩)
    have hrunD := hact (σ⁻¹ ⟨k, by omega⟩)
    change (baseDFA hk v).run (baseFEquiv hk (σ⁻¹ ⟨0, by omega⟩)).1 w = _ at hrunA
    change (baseDFA hk v).run (baseFEquiv hk (σ⁻¹ ⟨k, by omega⟩)).1 w = _ at hrunD
    rw [hrunA] at hA; rw [hrunD] at hD
    have hcA := ((mem_baseF_iff hk _).mp hA).2
    have hcD := ((mem_baseF_iff hk _).mp hD).2
    rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at hcA hcD
    have hp4 : p'.val < 4 := p'.isLt
    change basePairVal k p' ⟨0, by omega⟩ % 4 = 0 ∨ basePairVal k p' ⟨0, by omega⟩ % 4 = 3 at hcA
    change basePairVal k p' ⟨k, by omega⟩ % 4 = 0 ∨ basePairVal k p' ⟨k, by omega⟩ % 4 = 3 at hcD
    unfold basePairVal at hcA hcD
    simp only [show (0 : ℕ) < k by omega, show ¬ (k : ℕ) < k by omega, ite_true, ite_false] at hcA hcD
    apply Fin.ext; dsimp; omega
  rw [hp'0] at hact
  have heq : (baseFEquiv hk).symm.permCongr g = σ := by
    ext t
    have h1 := hact t
    have h2 := hw (baseFEquiv hk t)
    change (baseDFA hk v).run (baseFEquiv hk t).1 w = _ at h1
    have hval := congrArg BaseState.i (h1.symm.trans h2)
    have h3 : (baseFEquiv hk ((baseFEquiv hk).symm (g (baseFEquiv hk t)))).1.i =
        (g (baseFEquiv hk t)).1.i := congrArg (fun x => x.1.i) ((baseFEquiv hk).apply_symm_apply _)
    have hval' : basePairVal k 0 (σ t) = basePairVal k 0 ((baseFEquiv hk).symm.permCongr g t) := by
      rw [Equiv.permCongr_apply, Equiv.symm_symm]
      exact hval.trans h3.symm
    exact congrArg Fin.val (basePairVal_injective 0 hval').symm
  rw [heq]; exact ⟨hs, hb⟩

/-- **§6.2 Base group bound**: For every odd `k ≥ 3`, `G(base)` preserves the two-block
partition `{A, D}` and consists solely of even permutations! -/
theorem base_group_le_evenBlock {k : ℕ} (hk : 3 ≤ k) (hodd : Odd k) :
    ∀ g ∈ dfaGroup (baseDFA hk .base) (baseF hk) (baseDFA_minImage_F hk hodd .base),
      IsEvenBlockPerm k ((baseFEquiv hk).symm.permCongr g) :=
  fun _ hg => (dfaGroup_base_spec hk hodd .base hg).2 rfl

/-- **§7 Simple group bound**: For every odd `k ≥ 3`, every element of `G(simple)` is even. -/
theorem simple_group_le_alternating {k : ℕ} (hk : 3 ≤ k) (hodd : Odd k) :
    ∀ g ∈ dfaGroup (baseDFA hk .simple) (baseF hk) (baseDFA_minImage_F hk hodd .simple),
      (baseFEquiv hk).symm.permCongr g ∈ alternatingGroup (Fin (2 * k)) :=
  fun _ hg => mem_alternatingGroup.mpr ((dfaGroup_base_spec hk hodd .simple hg).1 rfl)

/-! ### §6.2–7: Exact Suschkewitch groups for `base`, `simple`, and `symm` -/

/-- The Suschkewitch group of `baseDFA hk v` transported to `Perm (Fin (2 * k))` via `baseFEquiv`. -/
noncomputable def baseConjGroup {k : ℕ} (hk : 3 ≤ k) (hodd : Odd k) (v : BaseVariant) :
    Subgroup (Perm (Fin (2 * k))) :=
  (dfaGroup (baseDFA hk v) (baseF hk) (baseDFA_minImage_F hk hodd v)).map
    (Equiv.permCongrHom (baseFEquiv hk).symm)

/-- The even block-stabilizer subgroup of `Perm (Fin (2 * k))` preserving `{{0..k-1}, {k..2k-1}}`. -/
def evenBlockGroup (k : ℕ) : Subgroup (Perm (Fin (2 * k))) where
  carrier := {σ | IsEvenBlockPerm k σ}
  one_mem' := isEvenBlockPerm_one k
  mul_mem' ha hb := isEvenBlockPerm_mul ha hb
  inv_mem' ha := isEvenBlockPerm_inv ha

theorem evenBlockGroup_three_eq : evenBlockGroup 3 = evenStabTwoTriples := rfl

theorem blockSamePerm_one (k : ℕ) : blockSamePerm (1 : Perm (Fin k)) 1 = 1 := by
  ext t
  by_cases h : t.val < k
  · rw [blockSamePerm_apply_lt _ _ h]; rfl
  · rw [blockSamePerm_apply_ge _ _ (by omega)]; dsimp; omega

theorem blockSamePerm_mul {k : ℕ} (f₁ g₁ f₂ g₂ : Perm (Fin k)) :
    blockSamePerm f₁ g₁ * blockSamePerm f₂ g₂ = blockSamePerm (f₁ * f₂) (g₁ * g₂) := by
  ext t; rw [Perm.mul_apply]
  by_cases h : t.val < k
  · have h2 := blockSamePerm_apply_lt f₂ g₂ h
    have h2_lt : (blockSamePerm f₂ g₂ t).val < k := by rw [h2]; exact (f₂ _).isLt
    rw [blockSamePerm_apply_lt f₁ g₁ h2_lt, blockSamePerm_apply_lt (f₁ * f₂) (g₁ * g₂) h]
    change (f₁ ⟨(blockSamePerm f₂ g₂ t).val, h2_lt⟩).val = (f₁ (f₂ ⟨t.val, h⟩)).val
    congr 2; exact Fin.ext h2
  · have h2 := blockSamePerm_apply_ge f₂ g₂ (by omega : k ≤ t.val)
    have h2_ge : k ≤ (blockSamePerm f₂ g₂ t).val := by rw [h2]; omega
    rw [blockSamePerm_apply_ge f₁ g₁ h2_ge, blockSamePerm_apply_ge (f₁ * f₂) (g₁ * g₂) (by omega : k ≤ t.val)]
    change k + (g₁ ⟨(blockSamePerm f₂ g₂ t).val - k, by have := (blockSamePerm f₂ g₂ t).isLt; omega⟩).val =
      k + (g₁ (g₂ ⟨t.val - k, by have := t.isLt; omega⟩)).val
    congr 3; exact Fin.ext (by dsimp; omega)

theorem blockSamePerm_inv {k : ℕ} (f g : Perm (Fin k)) :
    (blockSamePerm f g)⁻¹ = blockSamePerm f⁻¹ g⁻¹ :=
  inv_eq_of_mul_eq_one_right (by rw [blockSamePerm_mul, mul_inv_cancel, mul_inv_cancel, blockSamePerm_one])

theorem blockSwapPerm_sq (k : ℕ) : blockSwapPerm k * blockSwapPerm k = 1 := by
  ext t; rw [Perm.mul_apply]
  by_cases h : t.val < k
  · have h1 := blockSwapPerm_apply_lt h
    rw [blockSwapPerm_apply_ge (by omega : k ≤ (blockSwapPerm k t).val), h1]; dsimp; omega
  · have h1 := blockSwapPerm_apply_ge (by omega : k ≤ t.val)
    rw [blockSwapPerm_apply_lt (by have := t.isLt; omega : (blockSwapPerm k t).val < k), h1]; dsimp; omega

theorem blockSwapPerm_inv (k : ℕ) : (blockSwapPerm k)⁻¹ = blockSwapPerm k :=
  inv_eq_of_mul_eq_one_right (blockSwapPerm_sq k)

theorem blockSwapPerm_conj_blockSamePerm {k : ℕ} (f g : Perm (Fin k)) :
    blockSwapPerm k * blockSamePerm f g * blockSwapPerm k = blockSamePerm g f := by
  ext t; simp only [Perm.mul_apply]
  by_cases h : t.val < k
  · have h1 := blockSwapPerm_apply_lt h
    have h2 := blockSamePerm_apply_ge f g (by omega : k ≤ (blockSwapPerm k t).val)
    have h3 := blockSwapPerm_apply_ge (by omega : k ≤ (blockSamePerm f g (blockSwapPerm k t)).val)
    rw [h3, h2, blockSamePerm_apply_lt g f h]
    have hfin : (⟨(blockSwapPerm k t).val - k, by omega⟩ : Fin k) = ⟨t.val, h⟩ := Fin.ext (by dsimp; omega)
    rw [hfin]; omega
  · have h1 := blockSwapPerm_apply_ge (by omega : k ≤ t.val)
    have h2 := blockSamePerm_apply_lt f g (by have := t.isLt; omega : (blockSwapPerm k t).val < k)
    have h3 := blockSwapPerm_apply_lt (by rw [h2]; exact (f _).isLt : (blockSamePerm f g (blockSwapPerm k t)).val < k)
    rw [h3, h2, blockSamePerm_apply_ge g f (by omega)]
    have hfin : (⟨(blockSwapPerm k t).val, by have := t.isLt; omega⟩ : Fin k) =
        ⟨t.val - k, by have := t.isLt; omega⟩ := Fin.ext h1
    rw [hfin]; omega

theorem blockCrossPerm_mul_blockCrossPerm {k : ℕ} (f₁ g₁ f₂ g₂ : Perm (Fin k)) :
    blockCrossPerm f₁ g₁ * blockCrossPerm f₂ g₂ = blockSamePerm (g₁ * f₂) (f₁ * g₂) := by
  unfold blockCrossPerm
  have h : blockSwapPerm k * blockSamePerm f₁ g₁ * (blockSwapPerm k * blockSamePerm f₂ g₂) =
      (blockSwapPerm k * blockSamePerm f₁ g₁ * blockSwapPerm k) * blockSamePerm f₂ g₂ := by group
  rw [h, blockSwapPerm_conj_blockSamePerm, blockSamePerm_mul]

/-- Factor a block-preserving permutation into its two block components `(f, g)`. -/
private def blockSameFactor {k : ℕ} (σ : Perm (Fin (2 * k)))
    (hsame : ∀ t : Fin (2 * k), (σ t).val < k ↔ t.val < k) :
    Perm (Fin k) × Perm (Fin k) :=
  ( { toFun := fun x => ⟨(σ ⟨x.val, by have := x.isLt; omega⟩).val, (hsame _).mpr x.isLt⟩
      invFun := fun x => ⟨(σ⁻¹ ⟨x.val, by have := x.isLt; omega⟩).val, by
        have := (hsame (σ⁻¹ ⟨x.val, by have := x.isLt; omega⟩)).mp
        rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at this; exact this x.isLt⟩
      left_inv := fun x => Fin.ext (by
        have := congrArg Fin.val (σ.symm_apply_apply ⟨x.val, by have := x.isLt; omega⟩)
        exact this)
      right_inv := fun x => Fin.ext (by
        have := congrArg Fin.val (σ.apply_symm_apply ⟨x.val, by have := x.isLt; omega⟩)
        exact this) },
    { toFun := fun x => ⟨(σ ⟨k + x.val, by have := x.isLt; omega⟩).val - k, by
        have hlt := (σ ⟨k + x.val, by have := x.isLt; omega⟩).isLt
        have hge : ¬ (σ ⟨k + x.val, by have := x.isLt; omega⟩).val < k := fun h => by
          have := (hsame ⟨k + x.val, by have := x.isLt; omega⟩).mp h; dsimp at this; omega
        omega⟩
      invFun := fun x => ⟨(σ⁻¹ ⟨k + x.val, by have := x.isLt; omega⟩).val - k, by
        have hlt := (σ⁻¹ ⟨k + x.val, by have := x.isLt; omega⟩).isLt
        have hge : ¬ (σ⁻¹ ⟨k + x.val, by have := x.isLt; omega⟩).val < k := fun h => by
          have := (hsame (σ⁻¹ ⟨k + x.val, by have := x.isLt; omega⟩)).mpr h
          rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at this; dsimp at this; omega
        omega⟩
      left_inv := fun x => Fin.ext (by
        dsimp
        have hge : ¬ (σ ⟨k + x.val, by have := x.isLt; omega⟩).val < k := fun h => by
          have := (hsame ⟨k + x.val, by have := x.isLt; omega⟩).mp h; dsimp at this; omega
        have hfin : (⟨k + ((σ ⟨k + x.val, by have := x.isLt; omega⟩).val - k), by
            have := (σ ⟨k + x.val, by have := x.isLt; omega⟩).isLt; omega⟩ : Fin (2 * k)) =
            σ ⟨k + x.val, by have := x.isLt; omega⟩ := Fin.ext (by dsimp; omega)
        rw [show (σ.symm ⟨k + ((σ ⟨k + x.val, by have := x.isLt; omega⟩).val - k), _⟩) =
          σ.symm (σ ⟨k + x.val, by have := x.isLt; omega⟩) from congrArg σ.symm hfin]
        rw [Equiv.symm_apply_apply]; dsimp; omega)
      right_inv := fun x => Fin.ext (by
        dsimp
        have hge : ¬ (σ⁻¹ ⟨k + x.val, by have := x.isLt; omega⟩).val < k := fun h => by
          have := (hsame (σ⁻¹ ⟨k + x.val, by have := x.isLt; omega⟩)).mpr h
          rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at this; dsimp at this; omega
        have hfin : (⟨k + ((σ.symm ⟨k + x.val, by have := x.isLt; omega⟩).val - k), by
            have := (σ.symm ⟨k + x.val, by have := x.isLt; omega⟩).isLt; omega⟩ : Fin (2 * k)) =
            σ.symm ⟨k + x.val, by have := x.isLt; omega⟩ := Fin.ext (by dsimp; rw [← Equiv.Perm.inv_def]; omega)
        rw [show (σ ⟨k + ((σ.symm ⟨k + x.val, by have := x.isLt; omega⟩).val - k), _⟩) =
          σ (σ.symm ⟨k + x.val, by have := x.isLt; omega⟩) from congrArg σ hfin]
        rw [Equiv.apply_symm_apply]; dsimp; omega) } )

private theorem blockSamePerm_blockSameFactor {k : ℕ} (σ : Perm (Fin (2 * k)))
    (hsame : ∀ t : Fin (2 * k), (σ t).val < k ↔ t.val < k) :
    blockSamePerm (blockSameFactor σ hsame).1 (blockSameFactor σ hsame).2 = σ := by
  ext t
  by_cases ht : t.val < k
  · rw [blockSamePerm_apply_lt _ _ ht]; rfl
  · rw [blockSamePerm_apply_ge _ _ (by omega)]
    dsimp [blockSameFactor]
    have ht' : (⟨k + (t.val - k), by have := t.isLt; omega⟩ : Fin (2 * k)) = t :=
      Fin.ext (by dsimp; omega)
    rw [ht']
    have hge : ¬ (σ t).val < k := fun h => ht ((hsame t).mp h)
    omega

/-- Exact cardinality of `evenBlockGroup k` for odd `k`: `(k!)^2`. -/
theorem card_evenBlockGroup {k : ℕ} (hodd : Odd k) :
    Nat.card (evenBlockGroup k) = (Nat.factorial k) ^ 2 := by
  let toFun : Perm (Fin k) × Perm (Fin k) → evenBlockGroup k := fun ⟨f, g⟩ =>
    if hs : Perm.sign f * Perm.sign g = 1 then
      ⟨blockSamePerm f g, by
        refine ⟨by rw [sign_blockSamePerm, hs], Or.inl fun t => ?_⟩
        by_cases h : t.val < k
        · rw [blockSamePerm_apply_lt f g h]; exact ⟨fun _ => h, fun _ => (f _).isLt⟩
        · rw [blockSamePerm_apply_ge f g (by omega)]; exact ⟨fun h' => by omega, fun h' => absurd h' h⟩⟩
    else
      ⟨blockCrossPerm f g, by
        have hneg : Perm.sign f * Perm.sign g = -1 := by
          rcases Int.units_eq_one_or (Perm.sign f * Perm.sign g) with h | h
          · exact absurd h hs
          · exact h
        refine ⟨by rw [sign_blockCrossPerm hodd, hneg]; simp, Or.inr fun t => ?_⟩
        by_cases h : t.val < k
        · rw [blockCrossPerm_apply_lt f g h]; exact ⟨fun h' => by omega, fun h' => absurd h h'⟩
        · rw [blockCrossPerm_apply_ge f g (by omega)]
          exact ⟨fun _ => h, fun _ => (g _).isLt⟩⟩
  have hbij : Function.Bijective toFun := by
    have hkpos : 0 < k := by rcases hodd with ⟨t, rfl⟩; omega
    constructor
    · rintro ⟨f₁, g₁⟩ ⟨f₂, g₂⟩ heq
      have hv : (toFun (f₁, g₁)).1 = (toFun (f₂, g₂)).1 := congrArg Subtype.val heq
      dsimp [toFun] at hv
      by_cases h1 : Perm.sign f₁ * Perm.sign g₁ = 1 <;>
        by_cases h2 : Perm.sign f₂ * Perm.sign g₂ = 1 <;>
        simp only [h1, h2, dite_true, dite_false] at hv
      · refine Prod.ext (Equiv.ext fun x => Fin.ext ?_) (Equiv.ext fun x => Fin.ext ?_)
        · have := congrArg (fun p : Perm (Fin (2 * k)) => (p ⟨x.val, by have := x.isLt; omega⟩).val) hv
          rwa [blockSamePerm_apply_lt f₁ g₁ x.isLt, blockSamePerm_apply_lt f₂ g₂ x.isLt] at this
        · have := congrArg (fun p : Perm (Fin (2 * k)) => (p ⟨k + x.val, by have := x.isLt; omega⟩).val) hv
          rw [blockSamePerm_apply_ge f₁ g₁ (by dsimp; omega),
              blockSamePerm_apply_ge f₂ g₂ (by dsimp; omega)] at this
          have hfx : (⟨k + x.val - k, by have := x.isLt; omega⟩ : Fin k) = x := Fin.ext (by dsimp; omega)
          rw [hfx] at this; dsimp at this ⊢; omega
      · exfalso
        have := congrArg (fun p : Perm (Fin (2 * k)) => (p ⟨0, by omega⟩).val) hv
        rw [blockSamePerm_apply_lt f₁ g₁ hkpos, blockCrossPerm_apply_lt f₂ g₂ hkpos] at this
        have := (f₁ ⟨0, hkpos⟩).isLt; omega
      · exfalso
        have := congrArg (fun p : Perm (Fin (2 * k)) => (p ⟨0, by omega⟩).val) hv
        rw [blockCrossPerm_apply_lt f₁ g₁ hkpos, blockSamePerm_apply_lt f₂ g₂ hkpos] at this
        have := (f₂ ⟨0, hkpos⟩).isLt; omega
      · have hv' : blockSamePerm f₁ g₁ = blockSamePerm f₂ g₂ := by
          unfold blockCrossPerm at hv
          exact mul_left_cancel hv
        refine Prod.ext (Equiv.ext fun x => Fin.ext ?_) (Equiv.ext fun x => Fin.ext ?_)
        · have := congrArg (fun p : Perm (Fin (2 * k)) => (p ⟨x.val, by have := x.isLt; omega⟩).val) hv'
          rwa [blockSamePerm_apply_lt f₁ g₁ x.isLt, blockSamePerm_apply_lt f₂ g₂ x.isLt] at this
        · have := congrArg (fun p : Perm (Fin (2 * k)) => (p ⟨k + x.val, by have := x.isLt; omega⟩).val) hv'
          rw [blockSamePerm_apply_ge f₁ g₁ (by dsimp; omega),
              blockSamePerm_apply_ge f₂ g₂ (by dsimp; omega)] at this
          have hfx : (⟨k + x.val - k, by have := x.isLt; omega⟩ : Fin k) = x := Fin.ext (by dsimp; omega)
          rw [hfx] at this; dsimp at this ⊢; omega
    · rintro ⟨σ, hsign, hblk⟩
      rcases hblk with hsame | hcross
      · let fg := blockSameFactor σ hsame
        have hσ_eq : blockSamePerm fg.1 fg.2 = σ := blockSamePerm_blockSameFactor σ hsame
        have hfg_sign : Perm.sign fg.1 * Perm.sign fg.2 = 1 := by
          rw [← sign_blockSamePerm, hσ_eq, hsign]
        refine ⟨fg, Subtype.ext ?_⟩
        dsimp only [toFun]
        rw [dite_eq_left hfg_sign]
        exact hσ_eq
      · let τ := blockSwapPerm k * σ
        have hτ_same : ∀ t : Fin (2 * k), (τ t).val < k ↔ t.val < k := fun t => by
          change (blockSwapPerm k (σ t)).val < k ↔ t.val < k
          by_cases h : (σ t).val < k
          · rw [blockSwapPerm_apply_lt h]
            have := (hcross t).mp h; constructor <;> intro h' <;> omega
          · rw [blockSwapPerm_apply_ge (by omega)]; have := (σ t).isLt
            constructor
            · intro _; by_contra hnt; exact h ((hcross t).mpr hnt)
            · intro _; omega
        have hτ_sign : Perm.sign τ = -1 := by
          rw [map_mul, sign_blockSwapPerm, hsign, mul_one]
          rcases hodd with ⟨m, rfl⟩; simp [pow_add, pow_mul]
        let fg := blockSameFactor τ hτ_same
        have hτ_eq : blockSamePerm fg.1 fg.2 = τ := blockSamePerm_blockSameFactor τ hτ_same
        have hfg_ne : Perm.sign fg.1 * Perm.sign fg.2 ≠ 1 := by
          rw [← sign_blockSamePerm, hτ_eq, hτ_sign]; decide
        have hσ_eq : blockCrossPerm fg.1 fg.2 = σ := by
          unfold blockCrossPerm
          rw [hτ_eq]; dsimp [τ]; rw [← mul_assoc, blockSwapPerm_sq, one_mul]
        refine ⟨fg, Subtype.ext ?_⟩
        dsimp only [toFun]
        rw [dite_eq_right hfg_ne]
        exact hσ_eq
  rw [← Nat.card_congr (Equiv.ofBijective toFun hbij), Nat.card_prod, Nat.card_perm, Nat.card_fin, sq]

/-- Helper: if `∀ t, baseH k v (basePairVal k 0 t) j = basePairVal k 0 (σ t)`,
then `σ ∈ baseConjGroup hk hodd v`. -/
private theorem mem_baseConjGroup_of_a_b {k : ℕ} (hk : 3 ≤ k) (hodd : Odd k) (v : BaseVariant)
    (j : ℕ) (σ : Perm (Fin (2 * k)))
    (hact : ∀ t : Fin (2 * k), baseH k v (basePairVal k 0 t) j = basePairVal k 0 (σ t)) :
    σ ∈ baseConjGroup hk hodd v := by
  let g : Perm {s : BaseState k // s ∈ baseF hk} := (baseFEquiv hk).permCongr σ
  have hg_mem : g ∈ dfaGroup (baseDFA hk v) (baseF hk) (baseDFA_minImage_F hk hodd v) := by
    refine ⟨List.replicate j 0 ++ [1], fun x => ?_⟩
    let t := (baseFEquiv hk).symm x
    have hx : baseFEquiv hk t = x := (baseFEquiv hk).apply_symm_apply x
    rw [← hx]
    have hlhs : (baseFEquiv hk t).1 =
        ⟨basePairVal k 0 t, basePairVal_lt 0 t, 0, baseTimeout_pos (basePairVal_lt 0 t)⟩ := rfl
    have hrhs : (g (baseFEquiv hk t)).1 =
        ⟨basePairVal k 0 (σ t), basePairVal_lt 0 (σ t), 0, baseTimeout_pos (basePairVal_lt 0 (σ t))⟩ := by
      have : g (baseFEquiv hk t) = baseFEquiv hk (σ t) := by
        simp [g, Equiv.permCongr_apply]
      rw [this]; rfl
    rw [hlhs, hrhs, baseDFA_run_a_b hk v _ j (basePairVal_lt 0 t)]
    exact BaseState.ext (hact t) rfl
  refine ⟨g, hg_mem, ?_⟩
  ext t
  change ((baseFEquiv hk).symm (g (baseFEquiv hk t))).val = (σ t).val
  have : (baseFEquiv hk).symm (g (baseFEquiv hk t)) = σ t := by
    simp [g, Equiv.permCongr_apply]
  rw [this]

private theorem base_a3b_mem {k : ℕ} (hk : 3 ≤ k) (hodd : Odd k) (v : BaseVariant) :
    blockSamePerm (shiftPerm k 1 (by omega)) (shiftPerm k 1 (by omega)) ∈ baseConjGroup hk hodd v := by
  refine mem_baseConjGroup_of_a_b hk hodd v 3 _ fun t => ?_
  rw [baseH_eq_baseH0_of_ne_five _ _ _ _ (by omega), baseH0, ite_eq_left (by omega)]
  by_cases ht : t.val < k
  · have hv := blockSamePerm_apply_lt (shiftPerm k 1 (by omega)) (shiftPerm k 1 (by omega)) ht
    have hvlt : (blockSamePerm (shiftPerm k 1 (by omega)) (shiftPerm k 1 (by omega)) t).val < k := by
      rw [hv]; exact (shiftPerm k 1 (by omega) _).isLt
    unfold basePairVal; rw [ite_eq_left ht, ite_eq_left hvlt, hv]
    dsimp [shiftPerm]
    have hdiv := Nat.div_add_mod (t.val + 1) k
    rw [show 4 * t.val + 0 + 3 + 1 = 4 * k * ((t.val + 1) / k) + (4 * ((t.val + 1) % k) + 0) by linarith,
      Nat.mul_add_mod, Nat.mod_eq_of_lt (by have := Nat.mod_lt (t.val + 1) (by omega : 0 < k); omega), Nat.add_zero]
  · have hv := blockSamePerm_apply_ge (shiftPerm k 1 (by omega)) (shiftPerm k 1 (by omega)) (by omega : k ≤ t.val)
    unfold basePairVal; rw [ite_eq_right ht, ite_eq_right (by omega), hv]
    dsimp [shiftPerm]
    rw [show k + (t.val - k + 1) % k - k = (t.val - k + 1) % k by omega]
    have hdiv := Nat.div_add_mod (t.val - k + 1) k
    rw [show 4 * (t.val - k) + 3 + 3 + 1 = 4 * k * ((t.val - k + 1) / k) + (4 * ((t.val - k + 1) % k) + 3) by linarith,
      Nat.mul_add_mod, Nat.mod_eq_of_lt (by have := Nat.mod_lt (t.val - k + 1) (by omega : 0 < k); omega)]

private theorem base_a4b_mem {k : ℕ} (hk : 3 ≤ k) (hodd : Odd k) (v : BaseVariant) :
    blockCrossPerm 1 (shiftPerm k 2 (by omega) * swapTPerm k hk) ∈ baseConjGroup hk hodd v := by
  refine mem_baseConjGroup_of_a_b hk hodd v 4 _ fun t => ?_
  rw [baseH_eq_baseH0_of_ne_five _ _ _ _ (by omega), baseH0]
  simp only [show ¬ (4 ≤ 3) by omega, show ¬ (9 ≤ 4 ∧ 4 ≤ 11) by omega, show ¬ (14 ≤ 4) by omega, ite_false]
  by_cases ht : t.val < k
  · have hv := blockCrossPerm_apply_lt (1 : Perm (Fin k)) (shiftPerm k 2 (by omega) * swapTPerm k hk) ht
    unfold basePairVal; rw [ite_eq_left ht, ite_eq_right (by omega), hv]
    dsimp
    rw [show k + t.val - k = t.val by omega]
    simp [baseTableRaw, show (4 * t.val) / 4 = t.val by omega,
      show (4 * t.val) % 4 = 0 by omega, Nat.mod_eq_of_lt ht]
  · have hv := blockCrossPerm_apply_ge (1 : Perm (Fin k)) (shiftPerm k 2 (by omega) * swapTPerm k hk) (by omega : k ≤ t.val)
    have hvlt : (blockCrossPerm (1 : Perm (Fin k)) (shiftPerm k 2 (by omega) * swapTPerm k hk) t).val < k := by
      rw [hv]; exact ((shiftPerm k 2 (by omega) * swapTPerm k hk) _).isLt
    unfold basePairVal; rw [ite_eq_right ht, ite_eq_left hvlt, hv]
    dsimp [shiftPerm]
    have hst := swapTPerm_val hk ⟨t.val - k, by have := t.isLt; omega⟩
    simp [baseTableRaw, show (4 * (t.val - k) + 3) / 4 = t.val - k by omega,
      show (4 * (t.val - k) + 3) % 4 = 3 by omega, hst]

private theorem base_a5b_mem {k : ℕ} (hk : 3 ≤ k) (hodd : Odd k) (v : BaseVariant)
    (ρ : Perm (Fin (2 * k)))
    (hρ : ∀ t : Fin (2 * k), basePairVal k 0 (ρ t) = baseRho v (basePairVal k 0 t)) :
    ρ * blockSamePerm (shiftPerm k 1 (by omega)) (shiftPerm k 1 (by omega)) ∈
      baseConjGroup hk hodd v := by
  refine mem_baseConjGroup_of_a_b hk hodd v 5 _ fun t => ?_
  rw [baseH, ite_eq_left rfl, Perm.mul_apply, hρ]
  congr 1
  rw [baseH0]
  simp only [show ¬ (5 ≤ 3) by omega, show ¬ (9 ≤ 5 ∧ 5 ≤ 11) by omega, show ¬ (14 ≤ 5) by omega, ite_false]
  by_cases ht : t.val < k
  · have hv := blockSamePerm_apply_lt (shiftPerm k 1 (by omega)) (shiftPerm k 1 (by omega)) ht
    have hvlt : (blockSamePerm (shiftPerm k 1 (by omega)) (shiftPerm k 1 (by omega)) t).val < k := by
      rw [hv]; exact (shiftPerm k 1 (by omega) _).isLt
    unfold basePairVal; rw [ite_eq_left ht, ite_eq_left hvlt, hv]
    dsimp [shiftPerm]
    simp [baseTableRaw, show (4 * t.val) / 4 = t.val by omega,
      show (4 * t.val) % 4 = 0 by omega]
  · have hv := blockSamePerm_apply_ge (shiftPerm k 1 (by omega)) (shiftPerm k 1 (by omega)) (by omega : k ≤ t.val)
    unfold basePairVal; rw [ite_eq_right ht, ite_eq_right (by omega), hv]
    dsimp [shiftPerm]
    rw [show k + (t.val - k + 1) % k - k = (t.val - k + 1) % k by omega]
    simp [baseTableRaw, show (4 * (t.val - k) + 3) / 4 = t.val - k by omega,
      show (4 * (t.val - k) + 3) % 4 = 3 by omega]

private theorem shiftPerm_mul {k : ℕ} (hk : 0 < k) (r s : ℕ) :
    shiftPerm k r hk * shiftPerm k s hk = shiftPerm k (r + s) hk := by
  ext x; change ((x.val + s) % k + r) % k = (x.val + (r + s)) % k
  rw [Nat.mod_add_mod]; congr 1; omega

private theorem shiftPerm_pow {k : ℕ} (hk : 0 < k) (r : ℕ) :
    (shiftPerm k 1 hk) ^ r = shiftPerm k r hk := by
  induction r with
  | zero => ext x; change x.val = (x.val + 0) % k; simp [Nat.mod_eq_of_lt x.isLt]
  | succ r ih => rw [pow_succ', ih, shiftPerm_mul, add_comm]

private theorem shiftPerm_conj_swap {k : ℕ} (hk : 0 < k) (r : ℕ) (a b : Fin k) :
    shiftPerm k r hk * Equiv.swap a b * (shiftPerm k r hk)⁻¹ =
      Equiv.swap (shiftPerm k r hk a) (shiftPerm k r hk b) := by
  ext x; rw [Perm.mul_apply, Perm.mul_apply]
  by_cases ha : (shiftPerm k r hk)⁻¹ x = a
  · have hx : x = shiftPerm k r hk a := by rw [← ha, Equiv.Perm.inv_def, Equiv.apply_symm_apply]
    rw [ha, hx, Equiv.swap_apply_left, Equiv.swap_apply_left]
  · by_cases hb : (shiftPerm k r hk)⁻¹ x = b
    · have hx : x = shiftPerm k r hk b := by rw [← hb, Equiv.Perm.inv_def, Equiv.apply_symm_apply]
      rw [hb, hx, Equiv.swap_apply_right, Equiv.swap_apply_right]
    · have hxa : x ≠ shiftPerm k r hk a := fun hx => ha (by rw [hx, Equiv.Perm.inv_def, Equiv.symm_apply_apply])
      have hxb : x ≠ shiftPerm k r hk b := fun hx => hb (by rw [hx, Equiv.Perm.inv_def, Equiv.symm_apply_apply])
      rw [Equiv.swap_apply_of_ne_of_ne ha hb, Equiv.swap_apply_of_ne_of_ne hxa hxb,
        Equiv.Perm.inv_def, Equiv.apply_symm_apply]

/-- Adjacent transpositions generate `Perm (Fin k)`. -/
private theorem perm_fin_top_of_adj_swaps {k : ℕ} (H : Subgroup (Perm (Fin k)))
    (hadj : ∀ r : ℕ, (hr : r + 1 < k) → Equiv.swap (⟨r, by omega⟩ : Fin k) ⟨r + 1, hr⟩ ∈ H) :
    H = ⊤ := by
  have hlt_swap : ∀ (d i : ℕ) (hid : i + d < k), 0 < d →
      Equiv.swap (⟨i, by omega⟩ : Fin k) ⟨i + d, hid⟩ ∈ H := by
    intro d
    induction d with
    | zero => intro _ _ hd; omega
    | succ d ih =>
      intro i hid _
      by_cases hd0 : d = 0
      · subst hd0; exact hadj i hid
      · have h1 : Equiv.swap (⟨i, by omega⟩ : Fin k) ⟨i + d, by omega⟩ ∈ H := ih i (by omega) (by omega)
        have h2 : Equiv.swap (⟨i + d, by omega⟩ : Fin k) ⟨i + d + 1, by omega⟩ ∈ H := hadj (i + d) (by omega)
        have hconj : Equiv.swap (⟨i + d, by omega⟩ : Fin k) ⟨i + d + 1, by omega⟩ *
            Equiv.swap (⟨i, by omega⟩ : Fin k) ⟨i + d, by omega⟩ *
            Equiv.swap (⟨i + d, by omega⟩ : Fin k) ⟨i + d + 1, by omega⟩ =
            Equiv.swap (⟨i, by omega⟩ : Fin k) ⟨i + (d + 1), hid⟩ := by
          ext x
          rw [Perm.mul_apply, Perm.mul_apply]
          have hne1 : (⟨i, by omega⟩ : Fin k) ≠ ⟨i + d, by omega⟩ := fun h => by
            have := congrArg Fin.val h; dsimp at this; omega
          have hne2 : (⟨i, by omega⟩ : Fin k) ≠ ⟨i + (d + 1), hid⟩ := fun h => by
            have := congrArg Fin.val h; dsimp at this; omega
          have hne3 : (⟨i + d, by omega⟩ : Fin k) ≠ ⟨i + (d + 1), hid⟩ := fun h => by
            have := congrArg Fin.val h; dsimp at this; omega
          have heq_last : (⟨i + d + 1, by omega⟩ : Fin k) = ⟨i + (d + 1), hid⟩ := Fin.ext (by dsimp; omega)
          rw [heq_last]
          by_cases hx1 : x = ⟨i, by omega⟩
          · rw [hx1, Equiv.swap_apply_of_ne_of_ne hne1 hne2, Equiv.swap_apply_left, Equiv.swap_apply_left,
              Equiv.swap_apply_left]
          · by_cases hx2 : x = ⟨i + (d + 1), hid⟩
            · rw [hx2, Equiv.swap_apply_right, Equiv.swap_apply_right,
                Equiv.swap_apply_of_ne_of_ne hne1 hne2, Equiv.swap_apply_right]
            · by_cases hx3 : x = ⟨i + d, by omega⟩
              · rw [hx3, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hne2.symm hne3.symm,
                  Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hne1.symm hne3]
              · rw [Equiv.swap_apply_of_ne_of_ne hx3 hx2, Equiv.swap_apply_of_ne_of_ne hx1 hx3,
                  Equiv.swap_apply_of_ne_of_ne hx3 hx2, Equiv.swap_apply_of_ne_of_ne hx1 hx2]
        rw [← hconj]
        exact H.mul_mem (H.mul_mem h2 h1) h2
  have hall_swap : ∀ a b : Fin k, Equiv.swap a b ∈ H := fun a b => by
    rcases lt_trichotomy a.val b.val with hlt | heq | hgt
    · have hb : (⟨a.val + (b.val - a.val), by have := b.isLt; omega⟩ : Fin k) = b := Fin.ext (by dsimp; omega)
      have ha : (⟨a.val, a.isLt⟩ : Fin k) = a := rfl
      have := hlt_swap (b.val - a.val) a.val (by have := b.isLt; omega) (by omega)
      rwa [ha, hb] at this
    · rw [Fin.ext heq, Equiv.swap_self]; exact H.one_mem
    · rw [Equiv.swap_comm]
      have ha : (⟨b.val + (a.val - b.val), by have := a.isLt; omega⟩ : Fin k) = a := Fin.ext (by dsimp; omega)
      have hb : (⟨b.val, b.isLt⟩ : Fin k) = b := rfl
      have := hlt_swap (a.val - b.val) b.val (by have := a.isLt; omega) (by omega)
      rwa [hb, ha] at this
  have hmem_all : ∀ p : Perm (Fin k), p ∈ H := fun p => by
    induction p using Equiv.Perm.swap_induction_on with
    | one => exact H.one_mem
    | swap_mul q a b _ ih => exact H.mul_mem (hall_swap a b) ih
  exact eq_top_iff.mpr fun p _ => hmem_all p

/-- **§6.2 Key generation theorem**: `evenBlockGroup k ≤ baseConjGroup hk hodd v`
for ALL odd `k ≥ 3` and ALL three variants `v ∈ {base, simple, symm}`! -/
theorem evenBlockGroup_le_baseConjGroup {k : ℕ} (hk : 3 ≤ k) (hodd : Odd k) (v : BaseVariant) :
    evenBlockGroup k ≤ baseConjGroup hk hodd v := by
  let G := baseConjGroup hk hodd v
  let sh := fun r : ℕ => shiftPerm k r (by omega)
  let sT := swapTPerm k hk
  let σ3 : Perm (Fin (2 * k)) := blockSamePerm (sh 1) (sh 1)
  let σ4 : Perm (Fin (2 * k)) := blockCrossPerm 1 (sh 2 * sT)
  have hσ3 : σ3 ∈ G := base_a3b_mem hk hodd v
  have hσ4 : σ4 ∈ G := base_a4b_mem hk hodd v
  -- Step 1: `blockSamePerm sT sT ∈ G`.
  have hσ3_pow : ∀ r : ℕ, σ3 ^ r = blockSamePerm (sh r) (sh r) := fun r => by
    induction r with
    | zero =>
      rw [pow_zero]; ext t
      change t.val = (blockSamePerm (sh 0) (sh 0) t).val
      by_cases h : t.val < k
      · rw [blockSamePerm_apply_lt _ _ h]
        change t.val = (t.val + 0) % k; rw [Nat.add_zero, Nat.mod_eq_of_lt h]
      · rw [blockSamePerm_apply_ge _ _ (by omega)]
        change t.val = k + (t.val - k + 0) % k
        rw [Nat.add_zero, Nat.mod_eq_of_lt (by have := t.isLt; omega)]; omega
    | succ r ih =>
      rw [pow_succ', ih, blockSamePerm_mul, shiftPerm_mul, add_comm]
  have hsTsT : blockSamePerm sT sT ∈ G := by
    have h4sq : σ4 * σ4 = blockSamePerm (sh 2 * sT) (sh 2 * sT) := by
      dsimp [σ4]; rw [blockCrossPerm_mul_blockCrossPerm, mul_one, one_mul]
    have hcalc : (σ3 ^ 2)⁻¹ * (σ4 * σ4) = blockSamePerm sT sT := by
      rw [hσ3_pow 2, h4sq, blockSamePerm_inv, blockSamePerm_mul]
      simp
    rw [← hcalc]
    exact G.mul_mem (G.inv_mem (G.pow_mem hσ3 2)) (G.mul_mem hσ4 hσ4)
  -- Step 2: ALL simultaneous permutations `blockSamePerm f f ∈ G`.
  let diagH : Subgroup (Perm (Fin k)) :=
    { carrier := {f | blockSamePerm f f ∈ G}
      one_mem' := by change blockSamePerm 1 1 ∈ G; rw [blockSamePerm_one]; exact G.one_mem
      mul_mem' := fun ha hb => by
        change blockSamePerm _ _ ∈ G
        rw [← blockSamePerm_mul]; exact G.mul_mem ha hb
      inv_mem' := fun ha => by
        change blockSamePerm _ _ ∈ G
        rw [← blockSamePerm_inv]; exact G.inv_mem ha }
  have hdiag_top : diagH = ⊤ := by
    refine perm_fin_top_of_adj_swaps diagH fun r hr => ?_
    change blockSamePerm (Equiv.swap ⟨r, by omega⟩ ⟨r + 1, hr⟩) (Equiv.swap ⟨r, by omega⟩ ⟨r + 1, hr⟩) ∈ G
    have hconj : sh r * sT * (sh r)⁻¹ = Equiv.swap ⟨r, by omega⟩ ⟨r + 1, hr⟩ := by
      rw [show sT = Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩ from rfl, shiftPerm_conj_swap]
      congr 1 <;> apply Fin.ext <;> dsimp [sh, shiftPerm]
      · rw [zero_add, Nat.mod_eq_of_lt (by omega)]
      · rw [show 1 + r = r + 1 by omega, Nat.mod_eq_of_lt hr]
    rw [← hconj, ← blockSamePerm_mul, ← blockSamePerm_mul, ← blockSamePerm_inv, ← hσ3_pow r]
    exact G.mul_mem (G.mul_mem (G.pow_mem hσ3 r) hsTsT) (G.inv_mem (G.pow_mem hσ3 r))
  have hdiag_mem : ∀ f : Perm (Fin k), blockSamePerm f f ∈ G := fun f => by
    have : f ∈ diagH := hdiag_top.symm ▸ Subgroup.mem_top f
    exact this
  -- Step 3: `blockSamePerm 1 (c3 0 1 2) ∈ G` via `σ4⁻¹ * σ3 * σ4 * σ3⁻¹`.
  have hc3_right : blockSamePerm 1 (c3 ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩) ∈ G := by
    have hσ4_inv : σ4⁻¹ = blockSamePerm 1 (sh 2 * sT)⁻¹ * blockSwapPerm k := by
      dsimp [σ4, blockCrossPerm]
      rw [mul_inv_rev, blockSamePerm_inv, blockSwapPerm_inv, inv_one]
    have hcom : σ4⁻¹ * σ3 * σ4 * σ3⁻¹ =
        blockSamePerm 1 (sT * sh 1 * sT * (sh 1)⁻¹) := by
      rw [hσ4_inv]; dsimp [σ4, σ3, blockCrossPerm]
      have h1 : blockSamePerm 1 (sh 2 * sT)⁻¹ * blockSwapPerm k * blockSamePerm (sh 1) (sh 1) *
          (blockSwapPerm k * blockSamePerm 1 (sh 2 * sT)) =
          blockSamePerm 1 (sh 2 * sT)⁻¹ * (blockSwapPerm k * blockSamePerm (sh 1) (sh 1) * blockSwapPerm k) *
          blockSamePerm 1 (sh 2 * sT) := by group
      rw [h1, blockSwapPerm_conj_blockSamePerm, blockSamePerm_mul, blockSamePerm_mul,
        blockSamePerm_inv, blockSamePerm_mul]
      congr 1
      · simp
      · have hsT_inv : sT⁻¹ = sT := Equiv.swap_inv _ _
        have hcomm : (sh 2)⁻¹ * sh 1 * sh 2 = sh 1 := by
          have : sh 1 * sh 2 = sh 2 * sh 1 := by
            rw [shiftPerm_mul, shiftPerm_mul]
          rw [mul_assoc, this, ← mul_assoc, inv_mul_cancel, one_mul]
        rw [mul_inv_rev, hsT_inv]
        calc sT * (sh 2)⁻¹ * sh 1 * (sh 2 * sT) * (sh 1)⁻¹
            = sT * ((sh 2)⁻¹ * sh 1 * sh 2) * sT * (sh 1)⁻¹ := by group
          _ = sT * sh 1 * sT * (sh 1)⁻¹ := by rw [hcomm]
    have heq_c3 : sT * sh 1 * sT * (sh 1)⁻¹ = c3 ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ := by
      have hconj : sh 1 * sT * (sh 1)⁻¹ = Equiv.swap ⟨1, by omega⟩ ⟨2, by omega⟩ := by
        rw [show sT = Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩ from rfl, shiftPerm_conj_swap]
        congr 1 <;> apply Fin.ext <;> dsimp [sh, shiftPerm]
        · rw [Nat.mod_eq_of_lt (by omega)]
        · rw [Nat.mod_eq_of_lt (by omega)]
      rw [mul_assoc, mul_assoc, show sh 1 * (sT * (sh 1)⁻¹) = sh 1 * sT * (sh 1)⁻¹ by group, hconj]
      rfl
    rw [← heq_c3, ← hcom]
    exact G.mul_mem (G.mul_mem (G.mul_mem (G.inv_mem hσ4) hσ3) hσ4) (G.inv_mem hσ3)
  -- Step 4: `blockSamePerm 1 g ∈ G` for ALL `g ∈ alternatingGroup (Fin k)`.
  let rightH : Subgroup (Perm (Fin k)) :=
    { carrier := {g | blockSamePerm 1 g ∈ G}
      one_mem' := by change blockSamePerm 1 1 ∈ G; rw [blockSamePerm_one]; exact G.one_mem
      mul_mem' := fun {x y} ha hb => by
        change blockSamePerm 1 (x * y) ∈ G
        have : blockSamePerm 1 (x * y) = blockSamePerm 1 x * blockSamePerm 1 y := by
          rw [blockSamePerm_mul, one_mul]
        rw [this]; exact G.mul_mem ha hb
      inv_mem' := fun {x} ha => by
        change blockSamePerm 1 x⁻¹ ∈ G
        have : blockSamePerm 1 x⁻¹ = (blockSamePerm 1 x)⁻¹ := by
          rw [blockSamePerm_inv, inv_one]
        rw [this]; exact G.inv_mem ha }
  have hright_alt : alternatingGroup (Fin k) ≤ rightH := by
    refine alternating_le_of_all_c3 fun a b c hab hac hbc => ?_
    change blockSamePerm 1 (c3 a b c) ∈ G
    let e1 : Perm (Fin k) := Equiv.swap ⟨0, by omega⟩ a
    let e2 : Perm (Fin k) := Equiv.swap ⟨1, by omega⟩ (e1⁻¹ b)
    have he2_0 : e2 ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
      refine Equiv.swap_apply_of_ne_of_ne (by intro h; have := congrArg Fin.val h; dsimp at this; omega) ?_
      intro h
      have h1 : e1 ⟨0, by omega⟩ = b := by rw [h, Equiv.Perm.inv_def, Equiv.apply_symm_apply]
      dsimp [e1] at h1; rw [Equiv.swap_apply_left] at h1; exact hab h1
    let e12 : Perm (Fin k) := e1 * e2
    have h0 : e12 ⟨0, by omega⟩ = a := by
      change e1 (e2 ⟨0, by omega⟩) = a; rw [he2_0]; exact Equiv.swap_apply_left _ _
    have h1 : e12 ⟨1, by omega⟩ = b := by
      change e1 (e2 ⟨1, by omega⟩) = b
      rw [show e2 ⟨1, by omega⟩ = e1⁻¹ b from Equiv.swap_apply_left _ _,
        Equiv.Perm.inv_def, Equiv.apply_symm_apply]
    let e3 : Perm (Fin k) := Equiv.swap ⟨2, by omega⟩ (e12⁻¹ c)
    have he3_0 : e3 ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
      refine Equiv.swap_apply_of_ne_of_ne (by intro h; have := congrArg Fin.val h; dsimp at this; omega) ?_
      intro h
      have := congrArg e12 h
      rw [h0, Equiv.Perm.inv_def, Equiv.apply_symm_apply] at this
      exact hac this
    have he3_1 : e3 ⟨1, by omega⟩ = ⟨1, by omega⟩ := by
      refine Equiv.swap_apply_of_ne_of_ne (by intro h; have := congrArg Fin.val h; dsimp at this; omega) ?_
      intro h
      have := congrArg e12 h
      rw [h1, Equiv.Perm.inv_def, Equiv.apply_symm_apply] at this
      exact hbc this
    let f : Perm (Fin k) := e12 * e3
    have hf0 : f ⟨0, by omega⟩ = a := by change e12 (e3 ⟨0, by omega⟩) = a; rw [he3_0, h0]
    have hf1 : f ⟨1, by omega⟩ = b := by change e12 (e3 ⟨1, by omega⟩) = b; rw [he3_1, h1]
    have hf2 : f ⟨2, by omega⟩ = c := by
      change e12 (e3 ⟨2, by omega⟩) = c
      rw [show e3 ⟨2, by omega⟩ = e12⁻¹ c from Equiv.swap_apply_left _ _,
        Equiv.Perm.inv_def, Equiv.apply_symm_apply]
    have hconj : blockSamePerm f f * blockSamePerm 1 (c3 ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩) *
        (blockSamePerm f f)⁻¹ = blockSamePerm 1 (c3 a b c) := by
      rw [blockSamePerm_inv, blockSamePerm_mul, blockSamePerm_mul]
      congr 1
      · simp
      · rw [c3_conj f (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
          (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
          (by intro h; have := congrArg Fin.val h; dsimp at this; omega), hf0, hf1, hf2]
    rw [← hconj]
    exact G.mul_mem (G.mul_mem (hdiag_mem f) hc3_right) (G.inv_mem (hdiag_mem f))
  -- Step 5: every `σ ∈ evenBlockGroup k` is in `G`!
  have hsame_mem : ∀ σ : Perm (Fin (2 * k)), Perm.sign σ = 1 →
      (∀ t : Fin (2 * k), (σ t).val < k ↔ t.val < k) → σ ∈ G := by
    intro σ hsign hsame
    let fg := blockSameFactor σ hsame
    have hσ_eq : blockSamePerm fg.1 fg.2 = σ := blockSamePerm_blockSameFactor σ hsame
    have hfg_even : fg.1⁻¹ * fg.2 ∈ alternatingGroup (Fin k) := by
      rw [mem_alternatingGroup, map_mul, map_inv]
      have hfg1 : Perm.sign fg.1 * Perm.sign fg.2 = 1 := by rw [← sign_blockSamePerm, hσ_eq, hsign]
      rcases Int.units_eq_one_or (Perm.sign fg.1) with hf | hf <;>
        rcases Int.units_eq_one_or (Perm.sign fg.2) with hg | hg <;>
        simp_all
    have hdecomp : σ = blockSamePerm fg.1 fg.1 * blockSamePerm 1 (fg.1⁻¹ * fg.2) := by
      rw [blockSamePerm_mul, mul_one, mul_inv_cancel_left, hσ_eq]
    rw [hdecomp]
    exact G.mul_mem (hdiag_mem fg.1) (hright_alt hfg_even)
  intro σ ⟨hsign, hblk⟩
  rcases hblk with hsame | hcross
  · exact hsame_mem σ hsign hsame
  · have hσ4_cross : ∀ t : Fin (2 * k), (σ4 t).val < k ↔ ¬ t.val < k := fun t => by
      by_cases h : t.val < k
      · rw [blockCrossPerm_apply_lt _ _ h]; exact ⟨fun h' => by omega, fun h' => absurd h h'⟩
      · rw [blockCrossPerm_apply_ge _ _ (by omega)]
        exact ⟨fun _ => h, fun _ => ((sh 2 * sT) _).isLt⟩
    have hσ4_sign : Perm.sign σ4 = 1 := by
      rw [sign_blockCrossPerm hodd, map_one, map_mul, sign_shiftPerm hodd, sign_swapTPerm hk]; simp
    have hprod_same : ∀ t : Fin (2 * k), ((σ4⁻¹ * σ) t).val < k ↔ t.val < k := fun t => by
      rw [Perm.mul_apply]
      have hinv : (σ4⁻¹ (σ t)).val < k ↔ ¬ (σ t).val < k := by
        have := hσ4_cross (σ4⁻¹ (σ t))
        rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at this
        tauto
      rw [hinv, hcross t, not_not]
    have hmem := hsame_mem (σ4⁻¹ * σ) (by rw [map_mul, map_inv, hσ4_sign, hsign, inv_one, mul_one]) hprod_same
    have hσ_eq : σ = σ4 * (σ4⁻¹ * σ) := by group
    rw [hσ_eq]
    exact G.mul_mem hσ4 hmem

/-- **§6.2 Exact base group theorem**: For every odd `k ≥ 3`, the Suschkewitch group of
`baseDFA hk .base` (transported via `baseFEquiv`) equals the full even block-stabilizer
`evenBlockGroup k` of order `(k!)^2`, and contains no `2k`-cycle. -/
theorem base_group_eq_partition_stab {k : ℕ} (hk : 3 ≤ k) (hodd : Odd k) :
    baseConjGroup hk hodd .base = evenBlockGroup k ∧
    Nat.card (baseConjGroup hk hodd .base) = (Nat.factorial k) ^ 2 ∧
    ¬ HasFullCycle (baseConjGroup hk hodd .base) := by
  have heq : baseConjGroup hk hodd .base = evenBlockGroup k := by
    refine le_antisymm ?_ (evenBlockGroup_le_baseConjGroup hk hodd .base)
    rintro _ ⟨g, hg, rfl⟩
    exact base_group_le_evenBlock hk hodd g hg
  refine ⟨heq, by rw [heq, card_evenBlockGroup hodd], ?_⟩
  rw [heq]
  rintro ⟨g, hg, hcyc⟩
  exact not_hasFullCycle_alternating_even (Ω := Fin (2 * k))
    ⟨k, by simp; omega⟩ (by simp; omega) ⟨g, mem_alternatingGroup.mpr hg.1, hcyc⟩

/-- **§7 Degree-six base group**: For `k = 3`, `base` group equals `evenStabTwoTriples`,
has order `36`, is solvable, and contains no `6`-cycle. -/
theorem base_k3_group_solvable_order_36 :
    baseConjGroup (by omega : 3 ≤ 3) (by decide : Odd 3) .base = evenStabTwoTriples ∧
    Nat.card (baseConjGroup (by omega : 3 ≤ 3) (by decide : Odd 3) .base) = 36 ∧
    Group.IsSolvable (baseConjGroup (by omega : 3 ≤ 3) (by decide : Odd 3) .base) ∧
    ¬ HasFullCycle (baseConjGroup (by omega : 3 ≤ 3) (by decide : Odd 3) .base) := by
  obtain ⟨heq, hcard, hno⟩ := base_group_eq_partition_stab (k := 3) (by omega) (by decide)
  rw [evenBlockGroup_three_eq] at heq
  have hcard36 : Nat.card (baseConjGroup (by omega : 3 ≤ 3) (by decide : Odd 3) .base) = 36 := by
    rw [hcard]; norm_num [Nat.factorial]
  have hsolv : Group.IsSolvable evenStabTwoTriples := by
    let par : evenStabTwoTriples →* ℤˣ :=
      { toFun := fun g => if (g.1 0).val < 3 then 1 else -1
        map_one' := by simp
        map_mul' := fun ⟨a, ha⟩ ⟨b, hb⟩ => by
          dsimp
          rcases ha.2 with ha1 | ha1 <;> rcases hb.2 with hb1 | hb1
          · have hb0 : (b 0).val < 3 := (hb1 0).mpr (by decide)
            have hab0 : (a (b 0)).val < 3 := (ha1 (b 0)).mpr hb0
            have ha0 : (a 0).val < 3 := (ha1 0).mpr (by decide)
            simp only [ha0, hb0, hab0, ite_true]; rfl
          · have hb0 : ¬ (b 0).val < 3 := fun h => by have := (hb1 0).mp h; simp at this
            have hab0 : ¬ (a (b 0)).val < 3 := fun h => hb0 ((ha1 (b 0)).mp h)
            have ha0 : (a 0).val < 3 := (ha1 0).mpr (by decide)
            simp only [ha0, hb0, hab0, ite_true, ite_false]; rfl
          · have hb0 : (b 0).val < 3 := (hb1 0).mpr (by decide)
            have hab0 : ¬ (a (b 0)).val < 3 := fun h => ((ha1 (b 0)).mp h) hb0
            have ha0 : ¬ (a 0).val < 3 := fun h => by have := (ha1 0).mp h; simp at this
            simp only [ha0, hb0, hab0, ite_true, ite_false]; rfl
          · have hb0 : ¬ (b 0).val < 3 := fun h => by have := (hb1 0).mp h; simp at this
            have hab0 : (a (b 0)).val < 3 := (ha1 (b 0)).mpr hb0
            have ha0 : ¬ (a 0).val < 3 := fun h => by have := (ha1 0).mp h; simp at this
            simp only [ha0, hb0, hab0, ite_true, ite_false]; decide }
    have hker_same : ∀ x : par.ker, ∀ i : Fin (2 * 3), (x.1.1 i).val < 3 ↔ i.val < 3 := by
      rintro ⟨⟨σ, hσ1, hblk⟩, hker⟩
      rcases hblk with hs | hc
      · exact hs
      · exfalso
        have hp : par ⟨σ, hσ1, Or.inr hc⟩ = 1 := hker
        dsimp [par] at hp
        have h0 : ¬ (σ 0).val < 3 := fun h => by have := (hc 0).mp h; simp at this
        rw [ite_eq_right h0] at hp; exact absurd hp (by decide)
    have hker_solv : Group.IsSolvable par.ker := by
      let emb : par.ker →* Perm (Fin 3) × Perm (Fin 3) :=
        { toFun := fun x => blockSameFactor (k := 3) x.1.1 (hker_same x)
          map_one' := by
            have h1 := blockSamePerm_blockSameFactor (k := 3) (1 : par.ker).1.1 (hker_same 1)
            refine Prod.ext (Equiv.ext fun i => Fin.ext ?_) (Equiv.ext fun i => Fin.ext ?_)
            · have := congrArg (fun p : Perm (Fin (2 * 3)) => (p ⟨i.val, by omega⟩).val) h1
              rw [blockSamePerm_apply_lt _ _ i.isLt] at this; exact this
            · have := congrArg (fun p : Perm (Fin (2 * 3)) => (p ⟨3 + i.val, by omega⟩).val) h1
              rw [blockSamePerm_apply_ge _ _ (by dsimp; omega)] at this
              have hfx : (⟨3 + i.val - 3, by omega⟩ : Fin 3) = i := Fin.ext (by dsimp; omega)
              rw [hfx] at this; dsimp at this ⊢; omega
          map_mul' := fun x y => by
            have hx := blockSamePerm_blockSameFactor (k := 3) x.1.1 (hker_same x)
            have hy := blockSamePerm_blockSameFactor (k := 3) y.1.1 (hker_same y)
            have hxy := blockSamePerm_blockSameFactor (k := 3) (x * y).1.1 (hker_same (x * y))
            have hprod : blockSamePerm (blockSameFactor (k := 3) (x * y).1.1 (hker_same (x * y))).1
                (blockSameFactor (k := 3) (x * y).1.1 (hker_same (x * y))).2 =
                blockSamePerm ((blockSameFactor (k := 3) x.1.1 (hker_same x)).1 * (blockSameFactor (k := 3) y.1.1 (hker_same y)).1)
                  ((blockSameFactor (k := 3) x.1.1 (hker_same x)).2 * (blockSameFactor (k := 3) y.1.1 (hker_same y)).2) := by
              rw [hxy, ← blockSamePerm_mul, hx, hy]; rfl
            refine Prod.ext (Equiv.ext fun i => Fin.ext ?_) (Equiv.ext fun i => Fin.ext ?_)
            · have := congrArg (fun p : Perm (Fin (2 * 3)) => (p ⟨i.val, by omega⟩).val) hprod
              rwa [blockSamePerm_apply_lt _ _ i.isLt, blockSamePerm_apply_lt _ _ i.isLt] at this
            · have := congrArg (fun p : Perm (Fin (2 * 3)) => (p ⟨3 + i.val, by omega⟩).val) hprod
              rw [blockSamePerm_apply_ge _ _ (by dsimp; omega), blockSamePerm_apply_ge _ _ (by dsimp; omega)] at this
              have hfx : (⟨3 + i.val - 3, by omega⟩ : Fin 3) = i := Fin.ext (by dsimp; omega)
              rw [hfx] at this; dsimp at this ⊢; omega }
      have hinj : Function.Injective emb := fun x y heq => by
        apply Subtype.ext; apply Subtype.ext
        have hfx := blockSamePerm_blockSameFactor (k := 3) x.1.1 (hker_same x)
        have hfy := blockSamePerm_blockSameFactor (k := 3) y.1.1 (hker_same y)
        have h1 : (blockSameFactor (k := 3) x.1.1 (hker_same x)).1 = (blockSameFactor (k := 3) y.1.1 (hker_same y)).1 :=
          congrArg Prod.fst heq
        have h2 : (blockSameFactor (k := 3) x.1.1 (hker_same x)).2 = (blockSameFactor (k := 3) y.1.1 (hker_same y)).2 :=
          congrArg Prod.snd heq
        rw [← hfx, ← hfy, h1, h2]
      have : Group.IsSolvable (Perm (Fin 3)) := Equiv.Perm.isSolvable (by simp)
      have : Group.IsSolvable (Perm (Fin 3) × Perm (Fin 3)) := inferInstance
      exact Group.isSolvable_of_isSolvable_injective hinj
    have : Group.IsSolvable par.ker := hker_solv
    have : Group.IsSolvable ℤˣ := inferInstance
    exact Group.isSolvable_of_ker_le_range par.ker.subtype par (by simp)
  refine ⟨heq, hcard36, ?_, ?_⟩
  · rw [heq]; exact hsolv
  · exact hno

/-- Helper: if `c3 x y z ∈ G` (with distinct `x, y, z`), then `c3 a b c ∈ G` for every
ordering `{a, b, c} = {x, y, z}`. -/
private theorem c3_mem_of_set_eq {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {G : Subgroup (Perm Ω)} {x y z : Ω} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hmem : c3 x y z ∈ G) {a b c : Ω} (hset : ({x, y, z} : Finset Ω) = {a, b, c}) :
    c3 a b c ∈ G := by
  have hinv : c3 x z y ∈ G := by
    rw [← c3_inv hxy hxz hyz]; exact G.inv_mem hmem
  have ha : a ∈ ({x, y, z} : Finset Ω) := hset ▸ by simp
  have hb : b ∈ ({x, y, z} : Finset Ω) := hset ▸ by simp
  have hc : c ∈ ({x, y, z} : Finset Ω) := hset ▸ by simp
  have hx : x ∈ ({a, b, c} : Finset Ω) := hset.symm ▸ by simp
  have hy : y ∈ ({a, b, c} : Finset Ω) := hset.symm ▸ by simp
  have hz : z ∈ ({a, b, c} : Finset Ω) := hset.symm ▸ by simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc hx hy hz
  have hrot1 : c3 y z x = c3 x y z := (c3_rot hxy hxz hyz).symm
  have hrot2 : c3 z x y = c3 x y z := (c3_rot hyz hxy.symm hxz.symm).symm.trans hrot1
  have hrot3 : c3 z y x = c3 x z y := (c3_rot hxz hxy hyz.symm).symm
  have hrot4 : c3 y x z = c3 x z y := (c3_rot hyz.symm hxz.symm hxy.symm).symm.trans hrot3
  rcases ha with rfl | rfl | rfl <;>
    rcases hb with rfl | rfl | rfl <;>
    rcases hc with rfl | rfl | rfl
  all_goals
    first
    | exact hmem
    | exact hinv
    | (rw [hrot1]; exact hmem)
    | (rw [hrot2]; exact hmem)
    | (rw [hrot3]; exact hinv)
    | (rw [hrot4]; exact hinv)
    | (exfalso; tauto)

/-- Helper: if `evenBlockGroup k ≤ G` and `c3 (k+1) (k+2) 2 ∈ G` (odd `k ≥ 3`),
then `alternatingGroup (Fin (2 * k)) ≤ G`. -/
private theorem alternating_le_of_evenBlock_and_bridge {k : ℕ} (hk : 3 ≤ k) (_hodd : Odd k)
    {G : Subgroup (Perm (Fin (2 * k)))}
    (hE : evenBlockGroup k ≤ G)
    (hbr : c3 ⟨k + 1, by omega⟩ ⟨k + 2, by omega⟩ ⟨2, by omega⟩ ∈ G) :
    alternatingGroup (Fin (2 * k)) ≤ G := by
  have hbridge_in_G : ∀ a b c : Fin (2 * k),
      ({⟨k + 1, by omega⟩, ⟨k + 2, by omega⟩, ⟨2, by omega⟩} : Finset (Fin (2 * k))) = {a, b, c} →
      c3 a b c ∈ G := fun a b c hset =>
    c3_mem_of_set_eq
      (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
      (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
      (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
      hbr hset
  -- All 3-cycles inside `A` and inside `D` lie in `evenBlockGroup k ≤ G`!
  have hc3_A : ∀ a b c : Fin (2 * k), a.val < k → b.val < k → c.val < k →
      a ≠ b → a ≠ c → b ≠ c → c3 a b c ∈ G := fun a b c ha hb hc hab hac hbc => by
    let g := c3 (⟨a.val, ha⟩ : Fin k) ⟨b.val, hb⟩ ⟨c.val, hc⟩
    have hne1 : (⟨a.val, ha⟩ : Fin k) ≠ ⟨b.val, hb⟩ := fun h => hab (Fin.ext (congrArg (fun x : Fin k => x.val) h))
    have hne2 : (⟨a.val, ha⟩ : Fin k) ≠ ⟨c.val, hc⟩ := fun h => hac (Fin.ext (congrArg (fun x : Fin k => x.val) h))
    have hne3 : (⟨b.val, hb⟩ : Fin k) ≠ ⟨c.val, hc⟩ := fun h => hbc (Fin.ext (congrArg (fun x : Fin k => x.val) h))
    have heq : blockSamePerm g 1 = c3 a b c := by
      ext t
      by_cases ht : t.val < k
      · rw [blockSamePerm_apply_lt g 1 ht]
        by_cases h1 : t = a
        · subst h1; rw [c3_apply_first hab hac hbc]
          change (g ⟨t.val, ha⟩).val = b.val
          rw [c3_apply_first hne1 hne2 hne3]
        · by_cases h2 : t = b
          · subst h2; rw [c3_apply_second hab hac hbc]
            change (g ⟨t.val, hb⟩).val = c.val
            rw [c3_apply_second hne1 hne2 hne3]
          · by_cases h3 : t = c
            · subst h3; rw [c3_apply_third hab hac hbc]
              change (g ⟨t.val, hc⟩).val = a.val
              rw [c3_apply_third hne1 hne2 hne3]
            · rw [c3_apply_of_ne h1 h2 h3]
              rw [c3_apply_of_ne (fun h => h1 (Fin.ext (congrArg (fun x : Fin k => x.val) h)))
                (fun h => h2 (Fin.ext (congrArg (fun x : Fin k => x.val) h)))
                (fun h => h3 (Fin.ext (congrArg (fun x : Fin k => x.val) h)))]
      · rw [blockSamePerm_apply_ge g 1 (by omega)]
        rw [c3_apply_of_ne (fun h => by subst h; omega) (fun h => by subst h; omega) (fun h => by subst h; omega)]
        dsimp; omega
    have hsign_g : Perm.sign g = 1 := by
      dsimp [g, c3]; rw [map_mul, Perm.sign_swap hne1, Perm.sign_swap hne3]; simp
    rw [← heq]
    refine hE ⟨by rw [sign_blockSamePerm, hsign_g, map_one, mul_one], Or.inl fun t => ?_⟩
    by_cases ht : t.val < k
    · rw [blockSamePerm_apply_lt g 1 ht]; exact ⟨fun _ => ht, fun _ => (g _).isLt⟩
    · rw [blockSamePerm_apply_ge g 1 (by omega)]; exact ⟨fun h' => by omega, fun h' => absurd h' ht⟩
  have hc3_D : ∀ a b c : Fin (2 * k), k ≤ a.val → k ≤ b.val → k ≤ c.val →
      a ≠ b → a ≠ c → b ≠ c → c3 a b c ∈ G := fun a b c ha hb hc hab hac hbc => by
    let g := c3 (⟨a.val - k, by have := a.isLt; omega⟩ : Fin k)
      ⟨b.val - k, by have := b.isLt; omega⟩ ⟨c.val - k, by have := c.isLt; omega⟩
    have hne1 : (⟨a.val - k, by have := a.isLt; omega⟩ : Fin k) ≠ ⟨b.val - k, by have := b.isLt; omega⟩ :=
      fun h => hab (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
    have hne2 : (⟨a.val - k, by have := a.isLt; omega⟩ : Fin k) ≠ ⟨c.val - k, by have := c.isLt; omega⟩ :=
      fun h => hac (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
    have hne3 : (⟨b.val - k, by have := b.isLt; omega⟩ : Fin k) ≠ ⟨c.val - k, by have := c.isLt; omega⟩ :=
      fun h => hbc (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
    have heq : blockSamePerm 1 g = c3 a b c := by
      ext t
      by_cases ht : t.val < k
      · rw [blockSamePerm_apply_lt 1 g ht]
        rw [c3_apply_of_ne (fun h => by have := congrArg Fin.val h; omega)
          (fun h => by have := congrArg Fin.val h; omega) (fun h => by have := congrArg Fin.val h; omega)]
        rfl
      · rw [blockSamePerm_apply_ge 1 g (by omega)]
        by_cases h1 : t = a
        · subst h1; rw [c3_apply_first hab hac hbc]
          change k + (g ⟨t.val - k, by have := t.isLt; omega⟩).val = b.val
          rw [c3_apply_first hne1 hne2 hne3]; dsimp; omega
        · by_cases h2 : t = b
          · subst h2; rw [c3_apply_second hab hac hbc]
            change k + (g ⟨t.val - k, by have := t.isLt; omega⟩).val = c.val
            rw [c3_apply_second hne1 hne2 hne3]; dsimp; omega
          · by_cases h3 : t = c
            · subst h3; rw [c3_apply_third hab hac hbc]
              change k + (g ⟨t.val - k, by have := t.isLt; omega⟩).val = a.val
              rw [c3_apply_third hne1 hne2 hne3]; dsimp; omega
            · rw [c3_apply_of_ne h1 h2 h3]
              change k + (g ⟨t.val - k, by have := t.isLt; omega⟩).val = t.val
              rw [c3_apply_of_ne (fun h => h1 (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))
                (fun h => h2 (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))
                (fun h => h3 (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))]
              dsimp; omega
    have hsign_g : Perm.sign g = 1 := by
      dsimp [g, c3]; rw [map_mul, Perm.sign_swap hne1, Perm.sign_swap hne3]; simp
    rw [← heq]
    refine hE ⟨by rw [sign_blockSamePerm, map_one, hsign_g, mul_one], Or.inl fun t => ?_⟩
    by_cases ht : t.val < k
    · rw [blockSamePerm_apply_lt 1 g ht]; exact ⟨fun _ => ht, fun _ => ht⟩
    · rw [blockSamePerm_apply_ge 1 g (by omega)]; exact ⟨fun h' => by omega, fun h' => absurd h' ht⟩
  -- Apply `alternating_le_of_connected_c3` with `T` = all triples in `A`, all triples in `D`, and the bridge!
  let br : Finset (Fin (2 * k)) := {⟨k + 1, by omega⟩, ⟨k + 2, by omega⟩, ⟨2, by omega⟩}
  let T : Set (Finset (Fin (2 * k))) :=
    {t | t.card = 3 ∧ ((∀ x ∈ t, x.val < k) ∨ (∀ x ∈ t, k ≤ x.val) ∨ t = br)}
  refine alternating_le_of_connected_c3 T (fun _ ht => ht.1) ?_ ?_
  · rintro t ⟨hcard, hkind⟩ a b c hset
    have hdist : a ≠ b ∧ a ≠ c ∧ b ≠ c := by
      rw [hset] at hcard
      by_contra h
      push Not at h
      have hle : ({a, b, c} : Finset (Fin (2 * k))).card ≤ 2 := by
        by_cases h1 : a = b
        · rw [h1, show ({b, b, c} : Finset (Fin (2 * k))) = {b, c} by simp]
          exact Finset.card_le_two
        · by_cases h2 : a = c
          · rw [h2, show ({c, b, c} : Finset (Fin (2 * k))) = {b, c} by ext x; simp [or_comm]]
            exact Finset.card_le_two
          · have h3 : b = c := h h1 h2
            rw [h3, show ({a, c, c} : Finset (Fin (2 * k))) = {a, c} by simp]
            exact Finset.card_le_two
      omega
    rcases hkind with hA | hD | hB
    · exact hc3_A a b c (hA a (hset ▸ by simp)) (hA b (hset ▸ by simp)) (hA c (hset ▸ by simp))
        hdist.1 hdist.2.1 hdist.2.2
    · exact hc3_D a b c (hD a (hset ▸ by simp)) (hD b (hset ▸ by simp)) (hD c (hset ▸ by simp))
        hdist.1 hdist.2.1 hdist.2.2
    · rw [hB] at hset; exact hbridge_in_G a b c hset
  · -- Connectivity: every `x ∈ A` reaches `2`, every `x ∈ D` reaches `k+1`, and `br` links `2` and `k+1`.
    have hA_to_2 : ∀ x : Fin (2 * k), x.val < k →
        ∃ t ∈ T, x ∈ t ∧ (⟨2, by omega⟩ : Fin (2 * k)) ∈ t := fun x hx => by
      have hw : ∃ w : Fin (2 * k), w.val < k ∧ w ≠ x ∧ w ≠ ⟨2, by omega⟩ := by
        by_cases hx0 : x.val = 0
        · exact ⟨⟨1, by omega⟩, by show (1 : ℕ) < k; omega,
            fun h => by have := congrArg Fin.val h; dsimp at this; omega,
            fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
        · by_cases hx2 : x.val = 2
          · exact ⟨⟨1, by omega⟩, by show (1 : ℕ) < k; omega,
              fun h => by have := congrArg Fin.val h; dsimp at this; omega,
              fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
          · exact ⟨⟨0, by omega⟩, by show (0 : ℕ) < k; omega,
              fun h => hx0 (congrArg Fin.val h).symm,
              fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
      obtain ⟨w, hwk, hwx, hw2⟩ := hw
      by_cases hx2 : x = ⟨2, by omega⟩
      · refine ⟨{⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩}, ⟨?_, Or.inl ?_⟩, ?_, by simp⟩
        · rw [Finset.card_insert_of_notMem (by simp),
            Finset.card_insert_of_notMem (by simp), Finset.card_singleton]
        · intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl | rfl
          · show (0 : ℕ) < k; omega
          · show (1 : ℕ) < k; omega
          · show (2 : ℕ) < k; omega
        · rw [hx2]; simp
      · refine ⟨{x, ⟨2, by omega⟩, w}, ⟨?_, Or.inl ?_⟩, by simp, by simp⟩
        · rw [Finset.card_insert_of_notMem (by simp [hx2, hwx.symm]),
            Finset.card_insert_of_notMem (by simp [hw2.symm]), Finset.card_singleton]
        · intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl | rfl
          · exact hx
          · show (2 : ℕ) < k; omega
          · exact hwk
    have hD_to_k1 : ∀ x : Fin (2 * k), k ≤ x.val →
        ∃ t ∈ T, x ∈ t ∧ (⟨k + 1, by omega⟩ : Fin (2 * k)) ∈ t := fun x hx => by
      have hw : ∃ w : Fin (2 * k), k ≤ w.val ∧ w ≠ x ∧ w ≠ ⟨k + 1, by omega⟩ := by
        by_cases hx0 : x.val = k
        · exact ⟨⟨k + 2, by omega⟩, by show k ≤ k + 2; omega,
            fun h => by have := congrArg Fin.val h; dsimp at this; omega,
            fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
        · exact ⟨⟨k, by omega⟩, by show k ≤ k; omega,
            fun h => hx0 (congrArg Fin.val h).symm,
            fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
      obtain ⟨w, hwk, hwx, hwk1⟩ := hw
      by_cases hxk1 : x = ⟨k + 1, by omega⟩
      · refine ⟨{⟨k, by omega⟩, ⟨k + 1, by omega⟩, ⟨k + 2, by omega⟩}, ⟨?_, Or.inr (Or.inl ?_)⟩, ?_, by simp⟩
        · rw [Finset.card_insert_of_notMem (by simp),
            Finset.card_insert_of_notMem (by simp), Finset.card_singleton]
        · intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl | rfl
          · show k ≤ k; omega
          · show k ≤ k + 1; omega
          · show k ≤ k + 2; omega
        · rw [hxk1]; simp
      · refine ⟨{x, ⟨k + 1, by omega⟩, w}, ⟨?_, Or.inr (Or.inl ?_)⟩, by simp, by simp⟩
        · rw [Finset.card_insert_of_notMem (by simp [hxk1, hwx.symm]),
            Finset.card_insert_of_notMem (by simp [hwk1.symm]), Finset.card_singleton]
        · intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl | rfl
          · exact hx
          · show k ≤ k + 1; omega
          · exact hwk
    have hbr_mem : br ∈ T := ⟨by
      dsimp [br]
      rw [Finset.card_insert_of_notMem (by simp; omega),
        Finset.card_insert_of_notMem (by simp; omega), Finset.card_singleton], Or.inr (Or.inr rfl)⟩
    have hto_2 : ∀ x : Fin (2 * k), Relation.ReflTransGen
        (fun u v => ∃ t ∈ T, u ∈ t ∧ v ∈ t) x ⟨2, by omega⟩ := fun x => by
      by_cases hx : x.val < k
      · exact Relation.ReflTransGen.single (hA_to_2 x hx)
      · exact Relation.ReflTransGen.head (hD_to_k1 x (by omega))
          (Relation.ReflTransGen.single ⟨br, hbr_mem, by simp [br], by simp [br]⟩)
    have hrt_symm : ∀ {a b : Fin (2 * k)},
        Relation.ReflTransGen (fun u v => ∃ t ∈ T, u ∈ t ∧ v ∈ t) a b →
        Relation.ReflTransGen (fun u v => ∃ t ∈ T, u ∈ t ∧ v ∈ t) b a := fun hab => by
      induction hab with
      | refl => exact .refl
      | tail _ hstep ih =>
        obtain ⟨t, ht, hu, hv⟩ := hstep
        exact Relation.ReflTransGen.head ⟨t, ht, hv, hu⟩ ih
    intro x y
    exact (hto_2 x).trans (hrt_symm (hto_2 y))

/-- **§7 Simple group exact identification**: For every odd `k ≥ 3`, the Suschkewitch group
of `baseDFA hk .simple` (transported via `baseFEquiv`) equals `alternatingGroup (Fin (2 * k))` —
hence is primitive, simple, `(2k - 2)`-transitive, has order `(2k)! / 2`, and contains no
`2k`-cycle. -/
theorem simple_group_eq_alternating {k : ℕ} (hk : 3 ≤ k) (hodd : Odd k) :
    baseConjGroup hk hodd .simple = alternatingGroup (Fin (2 * k)) ∧
    Nat.card (baseConjGroup hk hodd .simple) = Nat.factorial (2 * k) / 2 ∧
    IsKTransitivePerm (baseConjGroup hk hodd .simple) (2 * k - 2) ∧
    IsPrimitivePerm (baseConjGroup hk hodd .simple) ∧
    IsSimpleGroup (baseConjGroup hk hodd .simple) ∧
    ¬ HasFullCycle (baseConjGroup hk hodd .simple) := by
  let G := baseConjGroup hk hodd .simple
  have hle : G ≤ alternatingGroup (Fin (2 * k)) := by
    rintro _ ⟨g, hg, rfl⟩
    exact simple_group_le_alternating hk hodd g hg
  let ρ : Perm (Fin (2 * k)) := c3 ⟨k + 1, by omega⟩ ⟨k + 2, by omega⟩ ⟨2, by omega⟩
  have hρ_val : ∀ t : Fin (2 * k), basePairVal k 0 (ρ t) = baseRho .simple (basePairVal k 0 t) := by
    intro t
    have hne1 : (⟨k + 1, by omega⟩ : Fin (2 * k)) ≠ ⟨k + 2, by omega⟩ := fun h => by
      have := congrArg Fin.val h; dsimp at this; omega
    have hne2 : (⟨k + 1, by omega⟩ : Fin (2 * k)) ≠ ⟨2, by omega⟩ := fun h => by
      have := congrArg Fin.val h; dsimp at this; omega
    have hne3 : (⟨k + 2, by omega⟩ : Fin (2 * k)) ≠ ⟨2, by omega⟩ := fun h => by
      have := congrArg Fin.val h; dsimp at this; omega
    have h7eq : basePairVal k 0 ⟨k + 1, by omega⟩ = 7 := by
      unfold basePairVal; dsimp only; rw [ite_eq_right (by omega)]; omega
    have h11eq : basePairVal k 0 ⟨k + 2, by omega⟩ = 11 := by
      unfold basePairVal; dsimp only; rw [ite_eq_right (by omega)]; omega
    have h8eq : basePairVal k 0 ⟨2, by omega⟩ = 8 := by
      unfold basePairVal; dsimp only; rw [ite_eq_left (by omega)]; rfl
    by_cases h7 : t = ⟨k + 1, by omega⟩
    · rw [h7, c3_apply_first hne1 hne2 hne3]
      change basePairVal k 0 ⟨k + 2, by omega⟩ = baseRho .simple (basePairVal k 0 ⟨k + 1, by omega⟩)
      rw [h11eq, h7eq]; rfl
    · by_cases h11 : t = ⟨k + 2, by omega⟩
      · rw [h11, c3_apply_second hne1 hne2 hne3]
        change basePairVal k 0 ⟨2, by omega⟩ = baseRho .simple (basePairVal k 0 ⟨k + 2, by omega⟩)
        rw [h8eq, h11eq]; rfl
      · by_cases h8 : t = ⟨2, by omega⟩
        · rw [h8, c3_apply_third hne1 hne2 hne3]
          change basePairVal k 0 ⟨k + 1, by omega⟩ = baseRho .simple (basePairVal k 0 ⟨2, by omega⟩)
          rw [h7eq, h8eq]; rfl
        · rw [c3_apply_of_ne h7 h11 h8]
          have hne7 : basePairVal k 0 t ≠ 7 := fun he => h7 (basePairVal_injective 0 (he.trans h7eq.symm))
          have hne11 : basePairVal k 0 t ≠ 11 := fun he => h11 (basePairVal_injective 0 (he.trans h11eq.symm))
          have hne8 : basePairVal k 0 t ≠ 8 := fun he => h8 (basePairVal_injective 0 (he.trans h8eq.symm))
          simp only [baseRho, hne7, hne11, hne8, ite_false]
  have hρ_mem : ρ ∈ G := by
    have h5 := base_a5b_mem hk hodd .simple ρ hρ_val
    have h3 := base_a3b_mem hk hodd .simple
    have : ρ = (ρ * blockSamePerm (shiftPerm k 1 (by omega)) (shiftPerm k 1 (by omega))) *
        (blockSamePerm (shiftPerm k 1 (by omega)) (shiftPerm k 1 (by omega)))⁻¹ := by group
    rw [this]; exact G.mul_mem h5 (G.inv_mem h3)
  have hge : alternatingGroup (Fin (2 * k)) ≤ G :=
    alternating_le_of_evenBlock_and_bridge hk hodd (evenBlockGroup_le_baseConjGroup hk hodd .simple) hρ_mem
  have heq : G = alternatingGroup (Fin (2 * k)) := le_antisymm hle hge
  -- Order `(2k)! / 2`.
  have hcard : Nat.card (alternatingGroup (Fin (2 * k))) = Nat.factorial (2 * k) / 2 := by
    have : Nontrivial (Fin (2 * k)) := Fin.nontrivial_iff_two_le.mpr (by omega)
    rw [nat_card_alternatingGroup, Nat.card_fin]
  -- `(2k - 2)`-transitivity!
  have hktrans : IsKTransitivePerm (alternatingGroup (Fin (2 * k))) (2 * k - 2) := by
    intro f₁ f₂
    have hrem : ∀ f : Fin (2 * k - 2) ↪ Fin (2 * k),
        ∃ u v : Fin (2 * k), u ≠ v ∧ u ∉ Set.range f ∧ v ∉ Set.range f := fun f => by
      let S : Finset (Fin (2 * k)) := Finset.univ.image f
      have hScard : S.card = 2 * k - 2 := by
        rw [Finset.card_image_of_injective _ f.injective, Finset.card_fin]
      have hCcard : Sᶜ.card = 2 := by
        have := Finset.card_compl S; rw [Fintype.card_fin, hScard] at this; omega
      obtain ⟨u, v, huv, hcompl⟩ := Finset.card_eq_two.mp hCcard
      refine ⟨u, v, huv, ?_, ?_⟩
      · intro hu; have : u ∈ S := by rcases hu with ⟨i, hi⟩; exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩
        have : u ∈ Sᶜ := hcompl ▸ by simp
        exact (Finset.mem_compl.mp this) ‹u ∈ S›
      · intro hv; have : v ∈ S := by rcases hv with ⟨i, hi⟩; exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩
        have : v ∈ Sᶜ := hcompl ▸ by simp
        exact (Finset.mem_compl.mp this) ‹v ∈ S›
    obtain ⟨u₁, v₁, huv₁, hu₁, hv₁⟩ := hrem f₁
    obtain ⟨u₂, v₂, huv₂, hu₂, hv₂⟩ := hrem f₂
    have hext : ∀ (f : Fin (2 * k - 2) ↪ Fin (2 * k)) (u v : Fin (2 * k)),
        u ≠ v → u ∉ Set.range f → v ∉ Set.range f →
        ∃ e : Perm (Fin (2 * k)), (∀ i : Fin (2 * k - 2), e ⟨i.val, by omega⟩ = f i) ∧
          e ⟨2 * k - 2, by omega⟩ = u ∧ e ⟨2 * k - 1, by omega⟩ = v := fun f u v huv hu hv => by
      let φ : Fin (2 * k) → Fin (2 * k) := fun i =>
        if h : i.val < 2 * k - 2 then f ⟨i.val, h⟩
        else if i.val = 2 * k - 2 then u else v
      have hinj : Function.Injective φ := fun a b hab => by
        dsimp [φ] at hab
        by_cases ha : a.val < 2 * k - 2 <;> by_cases hb : b.val < 2 * k - 2
        · rw [dite_eq_left ha, dite_eq_left hb] at hab
          exact Fin.ext (congrArg (fun x : Fin (2 * k - 2) => x.val) (f.injective hab))
        · rw [dite_eq_left ha, dite_eq_right hb] at hab
          split_ifs at hab
          · exact absurd ⟨⟨a.val, ha⟩, hab⟩ hu
          · exact absurd ⟨⟨a.val, ha⟩, hab⟩ hv
        · rw [dite_eq_right ha, dite_eq_left hb] at hab
          split_ifs at hab
          · exact absurd ⟨⟨b.val, hb⟩, hab.symm⟩ hu
          · exact absurd ⟨⟨b.val, hb⟩, hab.symm⟩ hv
        · rw [dite_eq_right ha, dite_eq_right hb] at hab
          have := a.isLt; have := b.isLt
          split_ifs at hab with h1 h2
          · exact Fin.ext (by omega)
          · exact absurd hab huv
          · exact absurd hab.symm huv
          · exact Fin.ext (by omega)
      let e := Equiv.ofBijective φ (Finite.injective_iff_bijective.mp hinj)
      refine ⟨e, fun i => ?_, ?_, ?_⟩
      · change φ ⟨i.val, by omega⟩ = f i; dsimp only [φ]
        rw [dite_eq_left i.isLt]
      · change φ ⟨2 * k - 2, by omega⟩ = u; dsimp only [φ]
        rw [dite_eq_right (by omega), ite_eq_left rfl]
      · change φ ⟨2 * k - 1, by omega⟩ = v; dsimp only [φ]
        rw [dite_eq_right (by omega), ite_eq_right (by omega)]
    obtain ⟨e₁, he₁, _, _⟩ := hext f₁ u₁ v₁ huv₁ hu₁ hv₁
    obtain ⟨e₂, he₂, _, _⟩ := hext f₂ u₂ v₂ huv₂ hu₂ hv₂
    let σ := e₂ * e₁⁻¹
    have hσ_map : ∀ i : Fin (2 * k - 2), σ (f₁ i) = f₂ i := fun i => by
      change e₂ (e₁⁻¹ (f₁ i)) = f₂ i
      rw [← he₁ i, Equiv.Perm.inv_def, Equiv.symm_apply_apply, he₂ i]
    by_cases hs : Perm.sign σ = 1
    · exact ⟨σ, mem_alternatingGroup.mpr hs, hσ_map⟩
    · have hs_neg : Perm.sign σ = -1 := (Int.units_eq_one_or _).resolve_left hs
      let σ' := Equiv.swap u₂ v₂ * σ
      refine ⟨σ', mem_alternatingGroup.mpr (by rw [map_mul, Perm.sign_swap huv₂, hs_neg]; simp), fun i => ?_⟩
      change Equiv.swap u₂ v₂ (σ (f₁ i)) = f₂ i
      rw [hσ_map i]
      exact Equiv.swap_apply_of_ne_of_ne (fun h => hu₂ ⟨i, h⟩) (fun h => hv₂ ⟨i, h⟩)
  -- Primitivity (follows immediately from 2-transitivity since `2k - 2 ≥ 4 ≥ 2`!).
  have hprim : IsPrimitivePerm (alternatingGroup (Fin (2 * k))) := by
    refine ⟨fun x y => ?_, fun B hnt hne => ?_⟩
    · by_cases hxy : x = y
      · exact ⟨1, Subgroup.one_mem _, by simp [hxy]⟩
      · have hlt : ({x, y} : Finset (Fin (2 * k))).card < (Finset.univ : Finset (Fin (2 * k))).card := by
          have h1 : ({x, y} : Finset (Fin (2 * k))).card ≤ 2 := Finset.card_le_two
          rw [Finset.card_fin]; omega
        obtain ⟨w, _, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
        exact ⟨c3 x y w, mem_alternatingGroup.mpr (by
          dsimp [c3]; rw [map_mul, Perm.sign_swap hxy, Perm.sign_swap (Ne.symm hw.2)]; simp),
          c3_apply_first hxy (Ne.symm hw.1) (Ne.symm hw.2)⟩
    · obtain ⟨x, hx, y, hy, hxy⟩ := hnt
      have hz_ex : ∃ z : Fin (2 * k), z ∉ B := by
        by_contra hall; push Not at hall; exact hne (Set.eq_univ_of_forall hall)
      obtain ⟨z, hz⟩ := hz_ex
      have hxz : x ≠ z := fun h => hz (h ▸ hx)
      have hyz : y ≠ z := fun h => hz (h ▸ hy)
      have hw_ex : ∃ w : Fin (2 * k), w ≠ x ∧ w ≠ y ∧ w ≠ z := by
        have hlt : ({x, y, z} : Finset (Fin (2 * k))).card < (Finset.univ : Finset (Fin (2 * k))).card := by
          have h1 : ({x, y, z} : Finset (Fin (2 * k))).card ≤ 3 :=
            (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_two 1)
          rw [Finset.card_fin]; omega
        obtain ⟨w, _, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
        exact ⟨w, hw.1, hw.2.1, hw.2.2⟩
      obtain ⟨w, hwx, hwy, hwz⟩ := hw_ex
      refine ⟨c3 y z w, mem_alternatingGroup.mpr (by
        dsimp [c3]; rw [map_mul, Perm.sign_swap hyz, Perm.sign_swap (Ne.symm hwz)]; simp), ?_⟩
      rintro (heqB | hdisj)
      · have hz_in : z ∈ (c3 y z w) '' B := ⟨y, hy, c3_apply_first hyz (Ne.symm hwy) (Ne.symm hwz)⟩
        exact hz (heqB ▸ hz_in)
      · have hx_fix : c3 y z w x = x := c3_apply_of_ne hxy hxz (Ne.symm hwx)
        exact Set.disjoint_left.mp hdisj ⟨x, hx, hx_fix⟩ hx
  -- Simplicity (from Mathlib's `alternatingGroup.isSimpleGroup`!).
  have hsimple : IsSimpleGroup (alternatingGroup (Fin (2 * k))) :=
    alternatingGroup.isSimpleGroup (by rw [Nat.card_fin]; omega)
  -- No `2k`-cycle (since `2k` is even!).
  have hno : ¬ HasFullCycle (alternatingGroup (Fin (2 * k))) :=
    not_hasFullCycle_alternating_even (Ω := Fin (2 * k)) ⟨k, by simp; omega⟩ (by simp; omega)
  dsimp only [G] at heq
  exact ⟨heq, by rw [heq]; exact hcard, by rw [heq]; exact hktrans,
    by rw [heq]; exact hprim, by rw [heq]; exact hsimple, by rw [heq]; exact hno⟩

/-- **§7 Symmetric group exact identification**: For every odd `k ≥ 3`, the Suschkewitch group
of `baseDFA hk .symm` (transported via `baseFEquiv`) equals `⊤` (all of `Perm (Fin (2 * k))`) —
hence has order `(2k)!` and contains a full `2k`-cycle. -/
theorem symm_group_eq_symmetric {k : ℕ} (hk : 3 ≤ k) (hodd : Odd k) :
    baseConjGroup hk hodd .symm = ⊤ ∧
    Nat.card (baseConjGroup hk hodd .symm) = Nat.factorial (2 * k) ∧
    HasFullCycle (baseConjGroup hk hodd .symm) := by
  let G := baseConjGroup hk hodd .symm
  have hE : evenBlockGroup k ≤ G := evenBlockGroup_le_baseConjGroup hk hodd .symm
  let ρ : Perm (Fin (2 * k)) := Equiv.swap ⟨k + 1, by omega⟩ ⟨2, by omega⟩
  have hρ_val : ∀ t : Fin (2 * k), basePairVal k 0 (ρ t) = baseRho .symm (basePairVal k 0 t) := by
    intro t
    have h7eq : basePairVal k 0 ⟨k + 1, by omega⟩ = 7 := by
      unfold basePairVal; dsimp only; rw [ite_eq_right (by omega)]; omega
    have h8eq : basePairVal k 0 ⟨2, by omega⟩ = 8 := by
      unfold basePairVal; dsimp only; rw [ite_eq_left (by omega)]; rfl
    by_cases h7 : t = ⟨k + 1, by omega⟩
    · rw [h7]; dsimp [ρ]; rw [Equiv.swap_apply_left, h8eq, h7eq]; rfl
    · by_cases h8 : t = ⟨2, by omega⟩
      · rw [h8]; dsimp [ρ]; rw [Equiv.swap_apply_right, h7eq, h8eq]; rfl
      · dsimp [ρ]; rw [Equiv.swap_apply_of_ne_of_ne h7 h8]
        have hne7 : basePairVal k 0 t ≠ 7 := fun he => h7 (basePairVal_injective 0 (he.trans h7eq.symm))
        have hne8 : basePairVal k 0 t ≠ 8 := fun he => h8 (basePairVal_injective 0 (he.trans h8eq.symm))
        simp only [baseRho, hne7, hne8, ite_false]
  have hρ_mem : ρ ∈ G := by
    have h5 := base_a5b_mem hk hodd .symm ρ hρ_val
    have h3 := base_a3b_mem hk hodd .symm
    have : ρ = (ρ * blockSamePerm (shiftPerm k 1 (by omega)) (shiftPerm k 1 (by omega))) *
        (blockSamePerm (shiftPerm k 1 (by omega)) (shiftPerm k 1 (by omega)))⁻¹ := by group
    rw [this]; exact G.mul_mem h5 (G.inv_mem h3)
  let cD : Perm (Fin (2 * k)) := blockSamePerm 1 (c3 ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩)
  have hcD_mem : cD ∈ G := hE ⟨by
    dsimp [cD]; rw [sign_blockSamePerm, map_one, one_mul]; dsimp [c3]
    rw [map_mul, Perm.sign_swap (by intro h; have := congrArg Fin.val h; dsimp at this; omega),
      Perm.sign_swap (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]; simp,
    Or.inl fun t => by
      dsimp [cD]
      by_cases ht : t.val < k
      · rw [blockSamePerm_apply_lt _ _ ht]; exact ⟨fun _ => ht, fun _ => ht⟩
      · rw [blockSamePerm_apply_ge _ _ (by omega)]; exact ⟨fun h' => by omega, fun h' => absurd h' ht⟩⟩
  have hcD_k1 : cD ⟨k + 1, by omega⟩ = ⟨k + 2, by omega⟩ := by
    apply Fin.ext; dsimp [cD]
    rw [blockSamePerm_apply_ge 1 (c3 ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩) (by dsimp; omega)]
    have hfin : (⟨k + 1 - k, by omega⟩ : Fin k) = ⟨1, by omega⟩ := Fin.ext (by dsimp; omega)
    dsimp; rw [hfin, c3_apply_second (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
      (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
      (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
  have hcD_2 : cD ⟨2, by omega⟩ = ⟨2, by omega⟩ := by
    apply Fin.ext; dsimp [cD]
    rw [blockSamePerm_apply_lt 1 (c3 ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩) (by dsimp; omega)]; rfl
  have hswap_k2_2 : Equiv.swap (⟨k + 2, by omega⟩ : Fin (2 * k)) ⟨2, by omega⟩ ∈ G := by
    have hconj : cD * ρ * cD⁻¹ = Equiv.swap ⟨k + 2, by omega⟩ ⟨2, by omega⟩ := by
      ext x; rw [Perm.mul_apply, Perm.mul_apply]
      by_cases h1 : x = ⟨k + 2, by omega⟩
      · rw [h1, ← hcD_k1, Equiv.Perm.inv_def, Equiv.symm_apply_apply, Equiv.swap_apply_left, hcD_2,
          hcD_k1, Equiv.swap_apply_left]
      · by_cases h2 : x = ⟨2, by omega⟩
        · rw [h2, ← hcD_2, Equiv.Perm.inv_def, Equiv.symm_apply_apply, Equiv.swap_apply_right, hcD_k1,
            hcD_2, Equiv.swap_apply_right]
        · have hne1 : cD⁻¹ x ≠ ⟨k + 1, by omega⟩ := fun h => h1 (by
            have := congrArg cD h; rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply, hcD_k1] at this; exact this)
          have hne2 : cD⁻¹ x ≠ ⟨2, by omega⟩ := fun h => h2 (by
            have := congrArg cD h; rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply, hcD_2] at this; exact this)
          rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2, Equiv.Perm.inv_def, Equiv.apply_symm_apply,
            Equiv.swap_apply_of_ne_of_ne h1 h2]
    rw [← hconj]; exact G.mul_mem (G.mul_mem hcD_mem hρ_mem) (G.inv_mem hcD_mem)
  have hbr_mem : c3 ⟨k + 1, by omega⟩ ⟨k + 2, by omega⟩ ⟨2, by omega⟩ ∈ G := by
    have hprod : Equiv.swap (⟨k + 2, by omega⟩ : Fin (2 * k)) ⟨2, by omega⟩ * ρ =
        c3 ⟨k + 1, by omega⟩ ⟨k + 2, by omega⟩ ⟨2, by omega⟩ := by
      have hne1 : (⟨k + 1, by omega⟩ : Fin (2 * k)) ≠ ⟨k + 2, by omega⟩ := fun h => by
        have := congrArg Fin.val h; dsimp at this; omega
      have hne2 : (⟨k + 1, by omega⟩ : Fin (2 * k)) ≠ ⟨2, by omega⟩ := fun h => by
        have := congrArg Fin.val h; dsimp at this; omega
      have hne3 : (⟨k + 2, by omega⟩ : Fin (2 * k)) ≠ ⟨2, by omega⟩ := fun h => by
        have := congrArg Fin.val h; dsimp at this; omega
      ext x; rw [Perm.mul_apply]
      by_cases h1 : x = ⟨k + 1, by omega⟩
      · rw [h1, Equiv.swap_apply_left, Equiv.swap_apply_right, c3_apply_first hne1 hne2 hne3]
      · by_cases h2 : x = ⟨k + 2, by omega⟩
        · rw [h2, Equiv.swap_apply_of_ne_of_ne hne1.symm hne3, Equiv.swap_apply_left,
            c3_apply_second hne1 hne2 hne3]
        · by_cases h3 : x = ⟨2, by omega⟩
          · rw [h3, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hne1 hne2,
              c3_apply_third hne1 hne2 hne3]
          · rw [Equiv.swap_apply_of_ne_of_ne h1 h3, Equiv.swap_apply_of_ne_of_ne h2 h3,
              c3_apply_of_ne h1 h2 h3]
    rw [← hprod]; exact G.mul_mem hswap_k2_2 hρ_mem
  have hAlt_le : alternatingGroup (Fin (2 * k)) ≤ G :=
    alternating_le_of_evenBlock_and_bridge hk hodd hE hbr_mem
  have heq : G = ⊤ := eq_top_iff.mpr fun σ _ => by
    rcases Int.units_eq_one_or (Perm.sign σ) with hs | hs
    · exact hAlt_le (mem_alternatingGroup.mpr hs)
    · have hρ_sign : Perm.sign ρ = -1 := Perm.sign_swap (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
      have heven : ρ * σ ∈ alternatingGroup (Fin (2 * k)) :=
        mem_alternatingGroup.mpr (by rw [map_mul, hρ_sign, hs]; simp)
      have : σ = ρ⁻¹ * (ρ * σ) := by group
      rw [this]; exact G.mul_mem (G.inv_mem hρ_mem) (hAlt_le heven)
  dsimp only [G] at heq
  exact ⟨heq, by rw [heq, Nat.card_congr Subgroup.topEquiv.toEquiv, Nat.card_perm, Nat.card_fin],
    by rw [heq]; exact hasFullCycle_top_of_two_le (by simp; omega)⟩

end FullCyclesInPrefixCodes

