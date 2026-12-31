module

public import FiniteGroupRankConjecture.BinaryTemplate
public import Mathlib.Tactic

@[expose] public section

set_option autoImplicit false

/-!
# Section 4: Ten words where Conjecture 1 requires seventeen (`d = 8, k = 3`)

Formalizes the explicit ten-word binary bifix code
`X = {b^10, b a b^6, b^2 a b^5, b^3 a b^2, b^4 a b^4, b^5 a, b^6 a b^8, b^7 a b^3, b^8 a b, b^9 a b^7}`,
proves `X = binaryCode 10 (nonzeroMarks 10) tenWordPermA`, proves its full transitive
syntactic group `H` on the 8 points `{1, 2, 3, 4, 6, 7, 8, 9}` has order 32 and exact
minimum generator count `k = 3`, and records `10 < 1 + 8 * (3 - 1) = 17`, disproving
Conjecture 1 of Berstel–De Felice–Perrin–Reutenauer–Rindone (2012).
-/

namespace FiniteGroupRankConjecture

/-! ### Fast `ZMod 10` finite-case helpers (zero `decide` on `Equiv.Perm`) -/

private lemma zmod10_val_of_lt (n : ℕ) (h : n < 10) : (n : ZMod 10).val = n := by
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt h]

private lemma zmod10_cases {P : ZMod 10 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4)
    (h5 : P 5) (h6 : P 6) (h7 : P 7) (h8 : P 8) (h9 : P 9) (x : ZMod 10) : P x := by
  have hx : x.val < 10 := x.val_lt
  rw [← ZMod.natCast_zmod_val x]
  interval_cases x.val
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9

private lemma zmod10_ne {a b : ℕ} (ha : a < 10) (hb : b < 10) (h : a ≠ b) :
    (a : ZMod 10) ≠ (b : ZMod 10) := fun heq => by
  have hv := congrArg ZMod.val heq
  rw [zmod10_val_of_lt a ha, zmod10_val_of_lt b hb] at hv
  exact h hv

private lemma zmod10_eq_iff_val {a b : ZMod 10} : a = b ↔ a.val = b.val :=
  ⟨congrArg ZMod.val, fun h => ZMod.val_injective 10 h⟩

private def twANat : ℕ → ℕ
  | 0 => 0 | 1 => 3 | 2 => 4 | 3 => 7 | 4 => 5
  | 5 => 9 | 6 => 1 | 7 => 6 | 8 => 8 | 9 => 2 | _ => 0

private def twUNat : ℕ → ℕ
  | 0 => 5 | 1 => 6 | 2 => 7 | 3 => 8 | 4 => 9
  | 5 => 0 | 6 => 1 | 7 => 2 | 8 => 3 | 9 => 4 | _ => 0

private def twVNat : ℕ → ℕ
  | 0 => 0 | 1 => 7 | 2 => 4 | 3 => 1 | 4 => 8
  | 5 => 5 | 6 => 2 | 7 => 9 | 8 => 6 | 9 => 3 | _ => 0

private def twX0Nat : ℕ → ℕ
  | 0 => 0 | 1 => 1 | 2 => 8 | 3 => 4 | 4 => 3
  | 5 => 5 | 6 => 7 | 7 => 6 | 8 => 2 | 9 => 9 | _ => 0

private def twCNat : ℕ → ℕ
  | 0 => 0 | 1 => 2 | 2 => 9 | 3 => 4 | 4 => 7
  | 5 => 5 | 6 => 3 | 7 => 6 | 8 => 1 | 9 => 8 | _ => 0

private lemma twANat_lt (n : ℕ) : twANat n < 10 := by
  unfold twANat; split <;> omega

private lemma twUNat_lt (n : ℕ) : twUNat n < 10 := by
  unfold twUNat; split <;> omega

private lemma twVNat_lt (n : ℕ) : twVNat n < 10 := by
  unfold twVNat; split <;> omega

private lemma twX0Nat_lt (n : ℕ) : twX0Nat n < 10 := by
  unfold twX0Nat; split <;> omega

private lemma twCNat_lt (n : ℕ) : twCNat n < 10 := by
  unfold twCNat; split <;> omega

private lemma zmod10_swap_eq (a b x : ℕ) (ha : a < 10) (hb : b < 10) (hx : x < 10) :
    Equiv.swap (a : ZMod 10) (b : ZMod 10) (x : ZMod 10) =
      if x = a then (b : ZMod 10) else if x = b then (a : ZMod 10) else (x : ZMod 10) := by
  by_cases h1 : x = a
  · subst h1; simp [Equiv.swap_apply_left]
  · by_cases h2 : x = b
    · subst h2; simp [h1, Equiv.swap_apply_right]
    · simp [h1, h2, Equiv.swap_apply_of_ne_of_ne (zmod10_ne hx ha h1) (zmod10_ne hx hb h2)]

private lemma zmod10_ofNat_eq (n : ℕ) (hn : n < 10) : (n : ZMod 10).val = n :=
  zmod10_val_of_lt n hn

private lemma tenWordPermA_val (x : ZMod 10) : tenWordPermA x = (twANat x.val : ZMod 10) := by
  have h1 : ∀ a b y : ZMod 10, Equiv.swap a b y = if y = a then b else if y = b then a else y :=
    fun a b y => Equiv.swap_apply_def a b y
  have hxv : x.val < 10 := x.val_lt
  rw [← ZMod.natCast_zmod_val x]
  interval_cases h : x.val <;>
    simp only [tenWordPermA, Equiv.Perm.mul_apply, h1, twANat,
      zmod10_ofNat_eq _ (by omega : _ < 10)] <;>
    exact ZMod.val_injective 10 (by
      repeat first
        | rw [ite_eq_left (by decide)]
        | rw [ite_eq_right (by decide)]
        | rfl)

private lemma twA_val_eq (x : ZMod 10) : (tenWordPermA x).val = twANat x.val := by
  rw [tenWordPermA_val, zmod10_val_of_lt _ (twANat_lt _)]

private lemma twA_pow2 (x : ZMod 10) : (tenWordPermA ^ 2) x = (twANat (twANat x.val) : ZMod 10) := by
  rw [pow_two, Equiv.Perm.mul_apply, tenWordPermA_val, tenWordPermA_val, zmod10_val_of_lt _ (twANat_lt _)]

private lemma twA_pow3 (x : ZMod 10) :
    (tenWordPermA ^ 3) x = (twANat (twANat (twANat x.val)) : ZMod 10) := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, Equiv.Perm.mul_apply, twA_pow2, tenWordPermA_val,
    zmod10_val_of_lt _ (twANat_lt _)]

private lemma tenWordPermA_zero_aux : tenWordPermA 0 = 0 := by
  rw [tenWordPermA_val]; norm_num [zmod10_val_of_lt, twANat]

lemma tenWordPermA_zero : tenWordPermA 0 = 0 := tenWordPermA_zero_aux

lemma tenWordPermA_pow4 : tenWordPermA ^ 4 = 1 := by
  ext x
  rw [show (4 : ℕ) = 3 + 1 from rfl, pow_succ, Equiv.Perm.mul_apply, twA_pow3, tenWordPermA_val,
    zmod10_val_of_lt _ (twANat_lt _)]
  have hxv : x.val < 10 := x.val_lt
  rw [← ZMod.natCast_zmod_val x]
  interval_cases h : x.val
  all_goals
    rw [zmod10_val_of_lt _ (by omega : _ < 10)]
    simp [twANat]

private lemma tenWordPermA_inv_eq : tenWordPermA⁻¹ = tenWordPermA ^ 3 :=
  inv_eq_of_mul_eq_one_right (by
    rw [show tenWordPermA * tenWordPermA ^ 3 = tenWordPermA ^ 4 by rw [← pow_succ'],
      tenWordPermA_pow4])

private lemma tenWordPermA_pow2_inv_eq : (tenWordPermA ^ 2)⁻¹ = tenWordPermA ^ 2 :=
  inv_eq_of_mul_eq_one_right (by rw [← pow_add]; exact tenWordPermA_pow4)

private lemma tenWordPermA_pow3_inv_eq : (tenWordPermA ^ 3)⁻¹ = tenWordPermA :=
  inv_eq_of_mul_eq_one_right (by
    rw [show tenWordPermA ^ 3 * tenWordPermA = tenWordPermA ^ 4 by rw [← pow_succ],
      tenWordPermA_pow4])

private lemma addRight_inv_eq (c : ZMod 10) : (Equiv.addRight c)⁻¹ = Equiv.addRight (-c) := by
  ext y; simp [Equiv.Perm.inv_def, Equiv.coe_addRight]

/-! ### Exact code and tree access permutations on `ZMod 10` -/

lemma tenWordCode_eq_binaryCode :
    tenWordCode = binaryCode 10 (nonzeroMarks 10) tenWordPermA := by
  have hword : ∀ (j : ℕ), 1 ≤ j → j < 10 →
      List.replicate ((j : ZMod 10).val) (1 : Fin 2) ++ [0] ++
        List.replicate (10 - 1 - (tenWordPermA (j : ZMod 10)).val) 1 =
      List.replicate j 1 ++ [0] ++ List.replicate (9 - twANat j) 1 := by
    intro j _ hj
    rw [twA_val_eq, zmod10_val_of_lt j hj]
  ext w
  simp only [tenWordCode, binaryCode, nonzeroMarks, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
  constructor
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · left; rfl
    · right; exact ⟨(1 : ℕ), fun h => by have := congrArg ZMod.val h; rw [zmod10_val_of_lt 1 (by omega)] at this; exact absurd this (by decide), by rw [hword 1 (by omega) (by omega)]; rfl⟩
    · right; exact ⟨(2 : ℕ), fun h => by have := congrArg ZMod.val h; rw [zmod10_val_of_lt 2 (by omega)] at this; exact absurd this (by decide), by rw [hword 2 (by omega) (by omega)]; rfl⟩
    · right; exact ⟨(3 : ℕ), fun h => by have := congrArg ZMod.val h; rw [zmod10_val_of_lt 3 (by omega)] at this; exact absurd this (by decide), by rw [hword 3 (by omega) (by omega)]; rfl⟩
    · right; exact ⟨(4 : ℕ), fun h => by have := congrArg ZMod.val h; rw [zmod10_val_of_lt 4 (by omega)] at this; exact absurd this (by decide), by rw [hword 4 (by omega) (by omega)]; rfl⟩
    · right; exact ⟨(5 : ℕ), fun h => by have := congrArg ZMod.val h; rw [zmod10_val_of_lt 5 (by omega)] at this; exact absurd this (by decide), by rw [hword 5 (by omega) (by omega)]; rfl⟩
    · right; exact ⟨(6 : ℕ), fun h => by have := congrArg ZMod.val h; rw [zmod10_val_of_lt 6 (by omega)] at this; exact absurd this (by decide), by rw [hword 6 (by omega) (by omega)]; rfl⟩
    · right; exact ⟨(7 : ℕ), fun h => by have := congrArg ZMod.val h; rw [zmod10_val_of_lt 7 (by omega)] at this; exact absurd this (by decide), by rw [hword 7 (by omega) (by omega)]; rfl⟩
    · right; exact ⟨(8 : ℕ), fun h => by have := congrArg ZMod.val h; rw [zmod10_val_of_lt 8 (by omega)] at this; exact absurd this (by decide), by rw [hword 8 (by omega) (by omega)]; rfl⟩
    · right; exact ⟨(9 : ℕ), fun h => by have := congrArg ZMod.val h; rw [zmod10_val_of_lt 9 (by omega)] at this; exact absurd this (by decide), by rw [hword 9 (by omega) (by omega)]; rfl⟩
  · rintro (rfl | ⟨j, hj, rfl⟩)
    · left; rfl
    · have hjv : j.val < 10 := j.val_lt
      have hj0 : j.val ≠ 0 := fun h => hj (ZMod.val_injective 10 (by simpa using h))
      rw [← ZMod.natCast_zmod_val j, hword j.val (by omega) hjv]
      interval_cases h : j.val
      · exfalso; exact hj0 rfl
      · right; left; simp [twANat]
      · right; right; left; simp [twANat]
      · right; right; right; left; simp [twANat]
      · right; right; right; right; left; simp [twANat]
      · right; right; right; right; right; left; simp [twANat]
      · right; right; right; right; right; right; left; simp [twANat]
      · right; right; right; right; right; right; right; left; simp [twANat]
      · right; right; right; right; right; right; right; right; left; simp [twANat]
      · right; right; right; right; right; right; right; right; right; simp [twANat]

lemma tenWordCode_card : tenWordCode.card = 10 := by
  decide

lemma tenWordCode_isBifixCode : IsBifixCode (tenWordCode : Set (List (Fin 2))) := by
  rw [tenWordCode_eq_binaryCode]
  exact binaryCode_isBifixCode 10 (nonzeroMarks 10) tenWordPermA

/-- Tree-access permutations `t_j` on `ZMod 10` (in Lean function-composition order). -/
def tenWordT (j : ZMod 10) : Equiv.Perm (ZMod 10) :=
  match j.val with
  | 5 => 1
  | 9 => tenWordPermA
  | 2 => tenWordPermA ^ 2
  | 4 => tenWordPermA ^ 3
  | 8 => Equiv.addRight (-2 : ZMod 10) * tenWordPermA ^ 2
  | 1 => Equiv.addRight (-9 : ZMod 10) * tenWordPermA
  | 3 => tenWordPermA * (Equiv.addRight (-9 : ZMod 10) * tenWordPermA)
  | 7 => tenWordPermA ^ 2 * (Equiv.addRight (-9 : ZMod 10) * tenWordPermA)
  | 6 => tenWordPermA ^ 3 * (Equiv.addRight (-9 : ZMod 10) * tenWordPermA)
  | _ => 1

/-- The three generators `U, V, X₀` and commutator square `C = (U * X₀)^2` on `ZMod 10`. -/
def twU : Equiv.Perm (ZMod 10) := Equiv.addRight (5 : ZMod 10)
def twV : Equiv.Perm (ZMod 10) := (tenWordT 8)⁻¹ * tenWordPermA * tenWordT 8
def twX0 : Equiv.Perm (ZMod 10) := (tenWordT 6)⁻¹ * Equiv.addRight (-4 : ZMod 10) * tenWordT 4
def twC : Equiv.Perm (ZMod 10) := (twU * twX0) ^ 2

private lemma zmod10_val_num (n : ℕ) (h : n < 10) : (n : ZMod 10).val = n := zmod10_val_of_lt n h

private lemma twT_eq_5 : tenWordT 5 = 1 := by
  have hv : (5 : ZMod 10).val = 5 := zmod10_val_of_lt 5 (by omega)
  unfold tenWordT; rw [hv]; rfl
private lemma twT_eq_9 : tenWordT 9 = tenWordPermA := by
  have hv : (9 : ZMod 10).val = 9 := zmod10_val_of_lt 9 (by omega)
  unfold tenWordT; rw [hv]; rfl
private lemma twT_eq_2 : tenWordT 2 = tenWordPermA ^ 2 := by
  have hv : (2 : ZMod 10).val = 2 := zmod10_val_of_lt 2 (by omega)
  unfold tenWordT; rw [hv]; rfl
private lemma twT_eq_4 : tenWordT 4 = tenWordPermA ^ 3 := by
  have hv : (4 : ZMod 10).val = 4 := zmod10_val_of_lt 4 (by omega)
  unfold tenWordT; rw [hv]; rfl
private lemma twT_eq_8 : tenWordT 8 = Equiv.addRight (-2 : ZMod 10) * tenWordPermA ^ 2 := by
  have hv : (8 : ZMod 10).val = 8 := zmod10_val_of_lt 8 (by omega)
  unfold tenWordT; rw [hv]; rfl
private lemma twT_eq_1 : tenWordT 1 = Equiv.addRight (-9 : ZMod 10) * tenWordPermA := by
  have hv : (1 : ZMod 10).val = 1 := zmod10_val_of_lt 1 (by omega)
  unfold tenWordT; rw [hv]; rfl
private lemma twT_eq_3 : tenWordT 3 = tenWordPermA * (Equiv.addRight (-9 : ZMod 10) * tenWordPermA) := by
  have hv : (3 : ZMod 10).val = 3 := zmod10_val_of_lt 3 (by omega)
  unfold tenWordT; rw [hv]; rfl
private lemma twT_eq_7 : tenWordT 7 = tenWordPermA ^ 2 * (Equiv.addRight (-9 : ZMod 10) * tenWordPermA) := by
  have hv : (7 : ZMod 10).val = 7 := zmod10_val_of_lt 7 (by omega)
  unfold tenWordT; rw [hv]; rfl
private lemma twT_eq_6 : tenWordT 6 = tenWordPermA ^ 3 * (Equiv.addRight (-9 : ZMod 10) * tenWordPermA) := by
  have hv : (6 : ZMod 10).val = 6 := zmod10_val_of_lt 6 (by omega)
  unfold tenWordT; rw [hv]; rfl

private lemma twU_val (x : ZMod 10) : twU x = (twUNat x.val : ZMod 10) := by
  have hxv : x.val < 10 := x.val_lt
  rw [← ZMod.natCast_zmod_val x]
  interval_cases h : x.val
  all_goals
    simp only [twU, Equiv.coe_addRight, zmod10_val_of_lt _ (by omega : _ < 10)]
    exact ZMod.val_injective 10 (by decide)

private lemma twV_val (x : ZMod 10) : twV x = (twVNat x.val : ZMod 10) := by
  have heq : ∀ y : ZMod 10, twV y =
      (tenWordPermA ^ 2) ((tenWordPermA ((tenWordPermA ^ 2) y + 8)) + 2) := fun y => by
    simp only [twV, twT_eq_8, mul_inv_rev, addRight_inv_eq, tenWordPermA_pow2_inv_eq,
      Equiv.Perm.mul_apply, Equiv.coe_addRight,
      show (-2 : ZMod 10) = 8 by decide, show (-8 : ZMod 10) = 2 by decide]
  have hxv : x.val < 10 := x.val_lt
  rw [heq, ← ZMod.natCast_zmod_val x]
  interval_cases h : x.val
  all_goals
    simp only [twA_pow2, tenWordPermA_val, zmod10_val_of_lt _ (by omega : _ < 10), twANat]
    exact ZMod.val_injective 10 (by decide)

private lemma twX0_val (x : ZMod 10) : twX0 x = (twX0Nat x.val : ZMod 10) := by
  have heq : ∀ y : ZMod 10, twX0 y =
      (tenWordPermA ^ 3) ((tenWordPermA ((tenWordPermA ^ 3) y + 6)) + 9) := fun y => by
    simp only [twX0, twT_eq_6, twT_eq_4, mul_inv_rev, addRight_inv_eq, tenWordPermA_inv_eq,
      tenWordPermA_pow3_inv_eq, Equiv.Perm.mul_apply, Equiv.coe_addRight,
      show (-4 : ZMod 10) = 6 by decide, show (-(-9 : ZMod 10)) = 9 by decide]
  have hxv : x.val < 10 := x.val_lt
  rw [heq, ← ZMod.natCast_zmod_val x]
  interval_cases h : x.val
  all_goals
    simp only [twA_pow3, tenWordPermA_val, zmod10_val_of_lt _ (by omega : _ < 10), twANat]
    exact ZMod.val_injective 10 (by decide)

private lemma twC_val (x : ZMod 10) : twC x = (twCNat x.val : ZMod 10) := by
  have heq : ∀ y : ZMod 10, twC y = twU (twX0 (twU (twX0 y))) := fun y => by
    simp only [twC, pow_two, Equiv.Perm.mul_apply]
  have hxv : x.val < 10 := x.val_lt
  rw [heq, ← ZMod.natCast_zmod_val x]
  interval_cases h : x.val
  all_goals
    simp only [twU_val, twX0_val, zmod10_val_of_lt _ (by omega : _ < 10),
      twUNat, twX0Nat, twCNat]
    rfl

private lemma mem_evenActive5_iff (x : ZMod 10) :
    x ∈ evenActiveSet 5 ↔ x.val ≠ 0 ∧ x.val ≠ 5 := by
  change (x ≠ (0 : ZMod 10) ∧ x ≠ ((5 : ℕ) : ZMod 10)) ↔ x.val ≠ 0 ∧ x.val ≠ 5
  rw [ne_eq, ne_eq, zmod10_eq_iff_val, zmod10_eq_iff_val, ZMod.val_zero,
    zmod10_val_of_lt 5 (by omega)]

/-- Preservation of `evenActiveSet 5` by `twU, twV, twX0, twC`. -/
lemma twU_pres : ∀ x : ZMod 10, x ∈ evenActiveSet 5 ↔ twU x ∈ evenActiveSet 5 := by
  intro x
  rw [mem_evenActive5_iff, mem_evenActive5_iff, twU_val, zmod10_val_of_lt _ (twUNat_lt _)]
  have hx := x.val_lt; interval_cases x.val <;> decide

lemma twV_pres : ∀ x : ZMod 10, x ∈ evenActiveSet 5 ↔ twV x ∈ evenActiveSet 5 := by
  intro x
  rw [mem_evenActive5_iff, mem_evenActive5_iff, twV_val, zmod10_val_of_lt _ (twVNat_lt _)]
  have hx := x.val_lt; interval_cases x.val <;> decide

lemma twX0_pres : ∀ x : ZMod 10, x ∈ evenActiveSet 5 ↔ twX0 x ∈ evenActiveSet 5 := by
  intro x
  rw [mem_evenActive5_iff, mem_evenActive5_iff, twX0_val, zmod10_val_of_lt _ (twX0Nat_lt _)]
  have hx := x.val_lt; interval_cases x.val <;> decide

lemma twC_pres : ∀ x : ZMod 10, x ∈ evenActiveSet 5 ↔ twC x ∈ evenActiveSet 5 := by
  intro x
  rw [mem_evenActive5_iff, mem_evenActive5_iff, twC_val, zmod10_val_of_lt _ (twCNat_lt _)]
  have hx := x.val_lt; interval_cases x.val <;> decide

/-! ### Explicit generating words for `U, V, X₀` in `Fin 2` -/

def wordTwU : List (Fin 2) := List.replicate 5 1

def wordTwV : List (Fin 2) :=
  wordPow (binaryMoveWord 10) 2 ++ List.replicate 8 1 ++
  binaryMoveWord 10 ++ List.replicate 2 1 ++ wordPow (binaryMoveWord 10) 2

def wordTwX0 : List (Fin 2) :=
  wordPow (binaryMoveWord 10) 3 ++ List.replicate 6 1 ++
  binaryMoveWord 10 ++ List.replicate 9 1 ++ wordPow (binaryMoveWord 10) 3

/-- Helper to evaluate `binaryDecoder 10 8 (nonzeroMarks 10) tenWordPermA` on active marks. -/
abbrev twDec := binaryDecoder 10 8 (nonzeroMarks 10) tenWordPermA

lemma tw_rem : ∀ j ∈ nonzeroMarks 10, 10 - 1 - (tenWordPermA j).val ≤ 8 := by
  intro j hj
  have hj0 : j.val ≠ 0 := fun h => (Finset.mem_erase.mp hj).1 (ZMod.val_injective 10 (by simpa using h))
  have hjv : j.val < 10 := j.val_lt
  rw [twA_val_eq]
  interval_cases h : j.val
  · exfalso; exact hj0 rfl
  all_goals simp [twANat]

lemma tw_AD : ∀ j : ZMod 10, j ∈ nonzeroMarks 10 ↔ tenWordPermA j ∈ nonzeroMarks 10 := by
  intro j
  simp only [nonzeroMarks, Finset.mem_erase, Finset.mem_univ, and_true, ne_eq,
    zmod10_eq_iff_val, ZMod.val_zero, twA_val_eq]
  have hjv : j.val < 10 := j.val_lt
  interval_cases j.val <;> decide

private lemma mem_nonzero10_iff (x : ZMod 10) : x ∈ nonzeroMarks 10 ↔ x.val ≠ 0 := by
  simp only [nonzeroMarks, Finset.mem_erase, Finset.mem_univ, and_true, ne_eq,
    zmod10_eq_iff_val, ZMod.val_zero]

lemma wordTwU_eval : ∀ x ∈ evenActiveSet 5,
    evalWord twDec (Sum.inl x) wordTwU = some (Sum.inl (twU x)) := by
  intro x _; rw [wordTwU, twDec, evalWord_binary_inl_rep_one]; rfl

lemma wordTwV_eval : ∀ x ∈ evenActiveSet 5,
    evalWord twDec (Sum.inl x) wordTwV = some (Sum.inl (twV x)) := by
  intro x hx
  rw [mem_evenActive5_iff] at hx
  have h1 : ∀ y ∈ nonzeroMarks 10,
      evalWord twDec (Sum.inl y) (wordPow (binaryMoveWord 10) 2) =
        some (Sum.inl ((tenWordPermA ^ 2) y)) := by
    intro y hy; rw [twDec, binaryMoveWord_pow_eval 10 8 _ _ tw_rem tw_AD 2]; simp [hy]
  have h2 : ∀ y ∈ nonzeroMarks 10,
      evalWord twDec (Sum.inl y) (binaryMoveWord 10) = some (Sum.inl (tenWordPermA y)) := by
    intro y hy; rw [twDec, binaryMoveWord_eval 10 8 _ _ tw_rem]; simp [hy]
  have h1m : x ∈ nonzeroMarks 10 := (mem_nonzero10_iff x).mpr hx.1
  have h2m : (tenWordPermA ^ 2) x + ((8 : ℕ) : ZMod 10) ∈ nonzeroMarks 10 := by
    rw [mem_nonzero10_iff, ZMod.val_add, twA_pow2, zmod10_val_of_lt _ (twANat_lt _),
      zmod10_val_of_lt 8 (by omega)]
    have hxv : x.val < 10 := x.val_lt
    interval_cases x.val <;> first | exact absurd rfl hx.1 | exact absurd rfl hx.2 | decide
  have h3m : tenWordPermA ((tenWordPermA ^ 2) x + ((8 : ℕ) : ZMod 10)) + ((2 : ℕ) : ZMod 10) ∈ nonzeroMarks 10 := by
    rw [mem_nonzero10_iff, ZMod.val_add, twA_val_eq, ZMod.val_add, twA_pow2,
      zmod10_val_of_lt _ (twANat_lt _),
      zmod10_val_of_lt 8 (by omega), zmod10_val_of_lt 2 (by omega)]
    have hxv : x.val < 10 := x.val_lt
    interval_cases x.val <;> first | exact absurd rfl hx.1 | exact absurd rfl hx.2 | decide
  rw [wordTwV, evalWord_append, evalWord_append, evalWord_append, evalWord_append,
    h1 x h1m, Option.bind_some, twDec, evalWord_binary_inl_rep_one, Option.bind_some,
    h2 _ h2m, Option.bind_some, evalWord_binary_inl_rep_one, Option.bind_some,
    h1 _ h3m]
  apply congrArg (fun z => some (Sum.inl z))
  have h8 : ((8 : ℕ) : ZMod 10) = -2 := by decide
  have h2c : ((2 : ℕ) : ZMod 10) = 2 := by decide
  have heq : twV x = (tenWordPermA ^ 2) (tenWordPermA ((tenWordPermA ^ 2) x + (-2)) + 2) := by
    simp only [twV, twT_eq_8, mul_inv_rev, addRight_inv_eq, tenWordPermA_pow2_inv_eq,
      Equiv.Perm.mul_apply, Equiv.coe_addRight, show (-2 : ZMod 10) = 8 by decide,
      show (-8 : ZMod 10) = 2 by decide]
  rw [heq, h8, h2c]

lemma wordTwX0_eval : ∀ x ∈ evenActiveSet 5,
    evalWord twDec (Sum.inl x) wordTwX0 = some (Sum.inl (twX0 x)) := by
  intro x hx
  rw [mem_evenActive5_iff] at hx
  have h3 : ∀ y ∈ nonzeroMarks 10,
      evalWord twDec (Sum.inl y) (wordPow (binaryMoveWord 10) 3) =
        some (Sum.inl ((tenWordPermA ^ 3) y)) := by
    intro y hy; rw [twDec, binaryMoveWord_pow_eval 10 8 _ _ tw_rem tw_AD 3]; simp [hy]
  have h2 : ∀ y ∈ nonzeroMarks 10,
      evalWord twDec (Sum.inl y) (binaryMoveWord 10) = some (Sum.inl (tenWordPermA y)) := by
    intro y hy; rw [twDec, binaryMoveWord_eval 10 8 _ _ tw_rem]; simp [hy]
  have h1m : x ∈ nonzeroMarks 10 := (mem_nonzero10_iff x).mpr hx.1
  have h2m : (tenWordPermA ^ 3) x + ((6 : ℕ) : ZMod 10) ∈ nonzeroMarks 10 := by
    rw [mem_nonzero10_iff, ZMod.val_add, twA_pow3, zmod10_val_of_lt _ (twANat_lt _),
      zmod10_val_of_lt 6 (by omega)]
    have hxv : x.val < 10 := x.val_lt
    interval_cases x.val <;> first | exact absurd rfl hx.1 | exact absurd rfl hx.2 | decide
  have h3m : tenWordPermA ((tenWordPermA ^ 3) x + ((6 : ℕ) : ZMod 10)) + ((9 : ℕ) : ZMod 10) ∈ nonzeroMarks 10 := by
    rw [mem_nonzero10_iff, ZMod.val_add, twA_val_eq, ZMod.val_add, twA_pow3,
      zmod10_val_of_lt _ (twANat_lt _),
      zmod10_val_of_lt 6 (by omega), zmod10_val_of_lt 9 (by omega)]
    have hxv : x.val < 10 := x.val_lt
    interval_cases x.val <;> first | exact absurd rfl hx.1 | exact absurd rfl hx.2 | decide
  rw [wordTwX0, evalWord_append, evalWord_append, evalWord_append, evalWord_append,
    h3 x h1m, Option.bind_some, twDec, evalWord_binary_inl_rep_one, Option.bind_some,
    h2 _ h2m, Option.bind_some, evalWord_binary_inl_rep_one, Option.bind_some,
    h3 _ h3m]
  apply congrArg (fun z => some (Sum.inl z))
  have h6 : ((6 : ℕ) : ZMod 10) = -4 := by decide
  have h9c : ((9 : ℕ) : ZMod 10) = 9 := by decide
  have heq : twX0 x = (tenWordPermA ^ 3) (tenWordPermA ((tenWordPermA ^ 3) x + (-4)) + 9) := by
    simp only [twX0, twT_eq_6, twT_eq_4, mul_inv_rev, addRight_inv_eq, tenWordPermA_inv_eq,
      tenWordPermA_pow3_inv_eq, Equiv.Perm.mul_apply, Equiv.coe_addRight,
      show (-4 : ZMod 10) = 6 by decide, show (-(-9 : ZMod 10)) = 9 by decide]
  rw [heq, h6, h9c]

/-! ### Exact group structure of `H = ⟨U, V, X₀⟩` of order 32 -/

private lemma tw_perm_eq_of_nat (f g : Equiv.Perm (ZMod 10)) (fn gn : ℕ → ℕ)
    (hf : ∀ x, f x = (fn x.val : ZMod 10)) (hg : ∀ x, g x = (gn x.val : ZMod 10))
    (h : ∀ n : ℕ, n < 10 → fn n = gn n) : f = g := by
  ext x; rw [hf, hg, h x.val x.val_lt]

private lemma tw_mul_val (f g : Equiv.Perm (ZMod 10)) (fn gn : ℕ → ℕ)
    (hf : ∀ x, f x = (fn x.val : ZMod 10)) (hg : ∀ x, g x = (gn x.val : ZMod 10))
    (hgn : ∀ n, gn n < 10) : ∀ x, (f * g) x = (fn (gn x.val) : ZMod 10) := fun x => by
  rw [Equiv.Perm.mul_apply, hg, hf, zmod10_val_of_lt _ (hgn _)]

private lemma tw_pow2_val (f : Equiv.Perm (ZMod 10)) (fn : ℕ → ℕ)
    (hf : ∀ x, f x = (fn x.val : ZMod 10)) (hfn : ∀ n, fn n < 10) :
    ∀ x, (f ^ 2) x = (fn (fn x.val) : ZMod 10) := by
  rw [pow_two]; exact tw_mul_val f f fn fn hf hf hfn

private lemma tw_pow3_val (f : Equiv.Perm (ZMod 10)) (fn : ℕ → ℕ)
    (hf : ∀ x, f x = (fn x.val : ZMod 10)) (hfn : ∀ n, fn n < 10) :
    ∀ x, (f ^ 3) x = (fn (fn (fn x.val)) : ZMod 10) := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ]
  exact tw_mul_val (f ^ 2) f (fun n => fn (fn n)) fn (tw_pow2_val f fn hf hfn) hf hfn

private lemma tw_pow4_val (f : Equiv.Perm (ZMod 10)) (fn : ℕ → ℕ)
    (hf : ∀ x, f x = (fn x.val : ZMod 10)) (hfn : ∀ n, fn n < 10) :
    ∀ x, (f ^ 4) x = (fn (fn (fn (fn x.val))) : ZMod 10) := by
  rw [show (4 : ℕ) = 3 + 1 from rfl, pow_succ]
  exact tw_mul_val (f ^ 3) f (fun n => fn (fn (fn n))) fn (tw_pow3_val f fn hf hfn) hf hfn

lemma tw_rel_U2 : twU ^ 2 = 1 :=
  tw_perm_eq_of_nat _ _ (fun n => twUNat (twUNat n)) id
    (tw_pow2_val twU twUNat twU_val twUNat_lt)
    (fun x => by simp) (fun n hn => by interval_cases n <;> rfl)

lemma tw_rel_X02 : twX0 ^ 2 = 1 :=
  tw_perm_eq_of_nat _ _ (fun n => twX0Nat (twX0Nat n)) id
    (tw_pow2_val twX0 twX0Nat twX0_val twX0Nat_lt)
    (fun x => by simp) (fun n hn => by interval_cases n <;> rfl)

lemma tw_rel_C4 : twC ^ 4 = 1 :=
  tw_perm_eq_of_nat _ _ (fun n => twCNat (twCNat (twCNat (twCNat n)))) id
    (tw_pow4_val twC twCNat twC_val twCNat_lt)
    (fun x => by simp) (fun n hn => by interval_cases n <;> rfl)

lemma tw_rel_V2 : twV ^ 2 = twC ^ 2 :=
  tw_perm_eq_of_nat _ _ (fun n => twVNat (twVNat n)) (fun n => twCNat (twCNat n))
    (tw_pow2_val twV twVNat twV_val twVNat_lt)
    (tw_pow2_val twC twCNat twC_val twCNat_lt) (fun n hn => by interval_cases n <;> rfl)

lemma tw_rel_UV : twV * twU = twU * twV :=
  tw_perm_eq_of_nat _ _ (fun n => twVNat (twUNat n)) (fun n => twUNat (twVNat n))
    (tw_mul_val _ _ _ _ twV_val twU_val twUNat_lt)
    (tw_mul_val _ _ _ _ twU_val twV_val twVNat_lt) (fun n hn => by interval_cases n <;> rfl)

lemma tw_rel_UC : twC * twU = twU * twC ^ 3 :=
  tw_perm_eq_of_nat _ _ (fun n => twCNat (twUNat n)) (fun n => twUNat (twCNat (twCNat (twCNat n))))
    (tw_mul_val twC twU twCNat twUNat twC_val twU_val twUNat_lt)
    (tw_mul_val twU (twC ^ 3) twUNat (fun n => twCNat (twCNat (twCNat n))) twU_val
      (tw_pow3_val twC twCNat twC_val twCNat_lt) (fun _ => twCNat_lt _))
    (fun n hn => by interval_cases n <;> rfl)

lemma tw_rel_VC : twC * twV = twV * twC ^ 3 :=
  tw_perm_eq_of_nat _ _ (fun n => twCNat (twVNat n)) (fun n => twVNat (twCNat (twCNat (twCNat n))))
    (tw_mul_val twC twV twCNat twVNat twC_val twV_val twVNat_lt)
    (tw_mul_val twV (twC ^ 3) twVNat (fun n => twCNat (twCNat (twCNat n))) twV_val
      (tw_pow3_val twC twCNat twC_val twCNat_lt) (fun _ => twCNat_lt _))
    (fun n hn => by interval_cases n <;> rfl)

lemma tw_rel_X0C : twC * twX0 = twX0 * twC ^ 3 :=
  tw_perm_eq_of_nat _ _ (fun n => twCNat (twX0Nat n)) (fun n => twX0Nat (twCNat (twCNat (twCNat n))))
    (tw_mul_val twC twX0 twCNat twX0Nat twC_val twX0_val twX0Nat_lt)
    (tw_mul_val twX0 (twC ^ 3) twX0Nat (fun n => twCNat (twCNat (twCNat n))) twX0_val
      (tw_pow3_val twC twCNat twC_val twCNat_lt) (fun _ => twCNat_lt _))
    (fun n hn => by interval_cases n <;> rfl)

lemma tw_rel_X0U : twX0 * twU = twU * twX0 * twC ^ 3 :=
  tw_perm_eq_of_nat _ _ (fun n => twX0Nat (twUNat n))
    (fun n => twUNat (twX0Nat (twCNat (twCNat (twCNat n)))))
    (tw_mul_val twX0 twU twX0Nat twUNat twX0_val twU_val twUNat_lt)
    (tw_mul_val (twU * twX0) (twC ^ 3) (fun n => twUNat (twX0Nat n))
      (fun n => twCNat (twCNat (twCNat n)))
      (tw_mul_val twU twX0 twUNat twX0Nat twU_val twX0_val twX0Nat_lt)
      (tw_pow3_val twC twCNat twC_val twCNat_lt) (fun _ => twCNat_lt _))
    (fun n hn => by interval_cases n <;> rfl)

lemma tw_rel_X0V : twX0 * twV = twV * twX0 * twC :=
  tw_perm_eq_of_nat _ _ (fun n => twX0Nat (twVNat n)) (fun n => twVNat (twX0Nat (twCNat n)))
    (tw_mul_val twX0 twV twX0Nat twVNat twX0_val twV_val twVNat_lt)
    (tw_mul_val (twV * twX0) twC (fun n => twVNat (twX0Nat n)) twCNat
      (tw_mul_val twV twX0 twVNat twX0Nat twV_val twX0_val twX0Nat_lt) twC_val twCNat_lt)
    (fun n hn => by interval_cases n <;> rfl)

/-- Normal form element `U^a * V^b * X₀^c * C^d` in `Equiv.Perm (ZMod 10)`. -/
def twNF (a b c : Fin 2) (d : Fin 4) : Equiv.Perm (ZMod 10) :=
  twU ^ a.val * twV ^ b.val * twX0 ^ c.val * twC ^ d.val

private def twNFNat (a b c : Fin 2) (d : Fin 4) (n : ℕ) : ℕ :=
  let n₁ := match d.val with
    | 0 => n | 1 => twCNat n | 2 => twCNat (twCNat n) | _ => twCNat (twCNat (twCNat n))
  let n₂ := if c.val = 0 then n₁ else twX0Nat n₁
  let n₃ := if b.val = 0 then n₂ else twVNat n₂
  if a.val = 0 then n₃ else twUNat n₃

private lemma twNF_val (a b c : Fin 2) (d : Fin 4) (x : ZMod 10) :
    twNF a b c d x = (twNFNat a b c d x.val : ZMod 10) := by
  have hd : ∀ y : ZMod 10, (twC ^ d.val) y =
      (((match d.val with
        | 0 => y.val | 1 => twCNat y.val | 2 => twCNat (twCNat y.val)
        | _ => twCNat (twCNat (twCNat y.val))) : ℕ) : ZMod 10) := by
    fin_cases d
    · intro y; simp
    · intro y; simp [twC_val]
    · intro y; exact tw_pow2_val twC twCNat twC_val twCNat_lt y
    · intro y; exact tw_pow3_val twC twCNat twC_val twCNat_lt y
  have hc : ∀ y : ZMod 10, (twX0 ^ c.val) y = (((if c.val = 0 then y.val else twX0Nat y.val) : ℕ) : ZMod 10) := by
    fin_cases c <;> intro y <;> simp [twX0_val]
  have hb : ∀ y : ZMod 10, (twV ^ b.val) y = (((if b.val = 0 then y.val else twVNat y.val) : ℕ) : ZMod 10) := by
    fin_cases b <;> intro y <;> simp [twV_val]
  have ha : ∀ y : ZMod 10, (twU ^ a.val) y = (((if a.val = 0 then y.val else twUNat y.val) : ℕ) : ZMod 10) := by
    fin_cases a <;> intro y <;> simp [twU_val]
  have hlt1 : ∀ n, n < 10 → (match d.val with
      | 0 => n | 1 => twCNat n | 2 => twCNat (twCNat n)
      | _ => twCNat (twCNat (twCNat n))) < 10 := by
    intro n hn; fin_cases d <;> simp [hn, twCNat_lt]
  have hlt2 : ∀ n, n < 10 → (if c.val = 0 then n else twX0Nat n) < 10 := by
    intro n hn; split_ifs <;> simp [hn, twX0Nat_lt]
  have hlt3 : ∀ n, n < 10 → (if b.val = 0 then n else twVNat n) < 10 := by
    intro n hn; split_ifs <;> simp [hn, twVNat_lt]
  change (twU ^ a.val) ((twV ^ b.val) ((twX0 ^ c.val) ((twC ^ d.val) x))) = _
  rw [hd x, hc, zmod10_val_of_lt _ (hlt1 x.val x.val_lt),
    hb, zmod10_val_of_lt _ (hlt2 _ (hlt1 x.val x.val_lt)),
    ha, zmod10_val_of_lt _ (hlt3 _ (hlt2 _ (hlt1 x.val x.val_lt)))]
  rfl

lemma twNF_mul_C (a b c : Fin 2) (d : Fin 4) :
    twNF a b c d * twC = twNF a b c (d + 1) := by
  simp only [twNF, mul_assoc, ← pow_succ]
  congr 3
  have : d.val + 1 = (d + 1).val ∨ (d.val = 3 ∧ (d + 1).val = 0) := by fin_cases d <;> simp
  rcases this with h | ⟨h3, h0⟩
  · rw [h]
  · rw [h3, h0]; exact tw_rel_C4

private lemma tw_C_pow_comm_inv (g : Equiv.Perm (ZMod 10)) (hcomm : twC * g = g * twC ^ 3) :
    ∀ k : ℕ, twC ^ k * g = g * (twC ^ 3) ^ k
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ, mul_assoc, hcomm, ← mul_assoc, tw_C_pow_comm_inv g hcomm k, mul_assoc, ← pow_succ]

lemma twNF_mul_X0 (a b c : Fin 2) (d : Fin 4) :
    ∃ d' : Fin 4, twNF a b c d * twX0 = twNF a b (c + 1) d' := by
  have h1 : twC ^ d.val * twX0 = twX0 * (twC ^ 3) ^ d.val := tw_C_pow_comm_inv twX0 tw_rel_X0C d.val
  have hpowC : ∃ d' : Fin 4, (twC ^ 3) ^ d.val = twC ^ d'.val :=
    ⟨⟨(3 * d.val) % 4, Nat.mod_lt _ (by omega)⟩, by
      rw [← pow_mul]
      have hmod := Nat.div_add_mod (3 * d.val) 4
      conv_lhs => rw [← hmod, pow_add, pow_mul, tw_rel_C4, one_pow, one_mul]⟩
  obtain ⟨d', hd'⟩ := hpowC
  refine ⟨d', ?_⟩
  have hsq : twX0 ^ c.val * twX0 = twX0 ^ (c + 1).val := by
    fin_cases c
    · simp
    · simpa [pow_two] using tw_rel_X02
  unfold twNF
  calc twU ^ a.val * twV ^ b.val * twX0 ^ c.val * twC ^ d.val * twX0
      = twU ^ a.val * twV ^ b.val * twX0 ^ c.val * (twC ^ d.val * twX0) := by simp only [mul_assoc]
    _ = twU ^ a.val * twV ^ b.val * twX0 ^ c.val * (twX0 * (twC ^ 3) ^ d.val) := by rw [h1]
    _ = twU ^ a.val * twV ^ b.val * (twX0 ^ c.val * twX0) * (twC ^ 3) ^ d.val := by simp only [mul_assoc]
    _ = twU ^ a.val * twV ^ b.val * twX0 ^ (c + 1).val * twC ^ d'.val := by rw [hsq, hd']

lemma twNF_mul_V (a b c : Fin 2) (d : Fin 4) :
    ∃ d' : Fin 4, twNF a b c d * twV = twNF a (b + 1) c d' := by
  have hC : twC ^ d.val * twV = twV * (twC ^ 3) ^ d.val := tw_C_pow_comm_inv twV tw_rel_VC d.val
  have hX : twX0 ^ c.val * twV = twV * twX0 ^ c.val * twC ^ c.val := by
    fin_cases c <;> simp [tw_rel_X0V]
  have hpow : ∃ e : ℕ, twC ^ c.val * (twC ^ 3) ^ d.val = twC ^ e :=
    ⟨c.val + 3 * d.val, by rw [← pow_mul, ← pow_add]⟩
  obtain ⟨e, he⟩ := hpow
  have hV2 : ∃ f : ℕ, (f = 0 ∨ f = 2) ∧ twV ^ b.val * twV = twV ^ (b + 1).val * twC ^ f := by
    fin_cases b
    · exact ⟨0, Or.inl rfl, by simp⟩
    · exact ⟨2, Or.inr rfl, by simpa [pow_two] using tw_rel_V2⟩
  obtain ⟨f, hf02, hf⟩ := hV2
  refine ⟨⟨(f + e) % 4, Nat.mod_lt _ (by omega)⟩, ?_⟩
  have hred : twC ^ (f + e) = twC ^ ((f + e) % 4) := by
    have hmod := Nat.div_add_mod (f + e) 4
    conv_lhs => rw [← hmod, pow_add, pow_mul, tw_rel_C4, one_pow, one_mul]
  have hf_eq : (twC ^ 3) ^ f = twC ^ f := by
    rcases hf02 with rfl | rfl
    · simp
    · rw [← pow_mul, show 3 * 2 = 4 + 2 by omega, pow_add, tw_rel_C4, one_mul]
  calc twNF a b c d * twV
      = twU ^ a.val * twV ^ b.val * (twX0 ^ c.val * (twC ^ d.val * twV)) := by
        simp only [twNF, mul_assoc]
    _ = twU ^ a.val * twV ^ b.val * (twX0 ^ c.val * twV) * (twC ^ 3) ^ d.val := by
        rw [hC]; simp only [mul_assoc]
    _ = twU ^ a.val * (twV ^ b.val * twV) * twX0 ^ c.val * (twC ^ c.val * (twC ^ 3) ^ d.val) := by
        rw [hX]; simp only [mul_assoc]
    _ = twU ^ a.val * twV ^ (b + 1).val * (twC ^ f * twX0 ^ c.val) * twC ^ e := by
        rw [hf, he]; simp only [mul_assoc]
    _ = twU ^ a.val * twV ^ (b + 1).val * twX0 ^ c.val * ((twC ^ 3) ^ f * twC ^ e) := by
        have hcf : twC ^ f * twX0 ^ c.val = twX0 ^ c.val * (twC ^ 3) ^ f := by
          fin_cases c
          · simp [hf_eq]
          · simpa using tw_C_pow_comm_inv twX0 tw_rel_X0C f
        rw [hcf]; simp only [mul_assoc]
    _ = twNF a (b + 1) c ⟨(f + e) % 4, Nat.mod_lt _ (by omega)⟩ := by
        rw [hf_eq, ← pow_add, hred]; rfl

lemma twNF_mul_U (a b c : Fin 2) (d : Fin 4) :
    ∃ d' : Fin 4, twNF a b c d * twU = twNF (a + 1) b c d' := by
  have hC : twC ^ d.val * twU = twU * (twC ^ 3) ^ d.val := tw_C_pow_comm_inv twU tw_rel_UC d.val
  have hX : twX0 ^ c.val * twU = twU * twX0 ^ c.val * (twC ^ 3) ^ c.val := by
    fin_cases c <;> simp [tw_rel_X0U]
  have hV : twV ^ b.val * twU = twU * twV ^ b.val := by
    fin_cases b <;> simp [tw_rel_UV]
  have hU2 : twU ^ a.val * twU = twU ^ (a + 1).val := by
    fin_cases a
    · simp
    · simpa [pow_two] using tw_rel_U2
  refine ⟨⟨(3 * c.val + 3 * d.val) % 4, Nat.mod_lt _ (by omega)⟩, ?_⟩
  have hred : twC ^ (3 * c.val + 3 * d.val) = twC ^ ((3 * c.val + 3 * d.val) % 4) := by
    have hmod := Nat.div_add_mod (3 * c.val + 3 * d.val) 4
    conv_lhs => rw [← hmod, pow_add, pow_mul, tw_rel_C4, one_pow, one_mul]
  calc twNF a b c d * twU
      = twU ^ a.val * twV ^ b.val * (twX0 ^ c.val * (twC ^ d.val * twU)) := by
        simp only [twNF, mul_assoc]
    _ = twU ^ a.val * twV ^ b.val * (twX0 ^ c.val * twU) * (twC ^ 3) ^ d.val := by
        rw [hC]; simp only [mul_assoc]
    _ = twU ^ a.val * (twV ^ b.val * twU) * twX0 ^ c.val * ((twC ^ 3) ^ c.val * (twC ^ 3) ^ d.val) := by
        rw [hX]; simp only [mul_assoc]
    _ = (twU ^ a.val * twU) * twV ^ b.val * twX0 ^ c.val * twC ^ (3 * c.val + 3 * d.val) := by
        rw [hV, ← pow_mul, ← pow_mul, ← pow_add]; simp only [mul_assoc]
    _ = twNF (a + 1) b c ⟨(3 * c.val + 3 * d.val) % 4, Nat.mod_lt _ (by omega)⟩ := by
        rw [hU2, hred]; rfl

private lemma twNFNat_lt (a b c : Fin 2) (d : Fin 4) (n : ℕ) (hn : n < 10) :
    twNFNat a b c d n < 10 := by
  unfold twNFNat; dsimp only
  have h1 : (match d.val with
      | 0 => n
      | 1 => twCNat n
      | 2 => twCNat (twCNat n)
      | _ => twCNat (twCNat (twCNat n))) < 10 := by
    fin_cases d <;> simp [hn, twCNat_lt]
  split_ifs <;> simp [h1, twX0Nat_lt, twVNat_lt, twUNat_lt]

/-- Any element `twNF a b c d` fixing `evenActiveSet 5` is the trivial word `(0,0,0,0)`. -/
lemma twNF_eq_one_of_fixActive (a b c : Fin 2) (d : Fin 4)
    (hfix : ∀ x ∈ evenActiveSet 5, twNF a b c d x = x) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  have h01 : (1 : ZMod 10).val = 1 := zmod10_val_of_lt 1 (by omega)
  have h02 : (2 : ZMod 10).val = 2 := zmod10_val_of_lt 2 (by omega)
  have h03 : (3 : ZMod 10).val = 3 := zmod10_val_of_lt 3 (by omega)
  have h1 : twNFNat a b c d 1 = 1 := by
    have h := congrArg ZMod.val (hfix 1 ((mem_evenActive5_iff 1).mpr (by rw [h01]; omega)))
    rw [twNF_val, h01, zmod10_val_of_lt _ (twNFNat_lt _ _ _ _ 1 (by omega))] at h
    exact h
  have h2 : twNFNat a b c d 2 = 2 := by
    have h := congrArg ZMod.val (hfix 2 ((mem_evenActive5_iff 2).mpr (by rw [h02]; omega)))
    rw [twNF_val, h02, zmod10_val_of_lt _ (twNFNat_lt _ _ _ _ 2 (by omega))] at h
    exact h
  have h3 : twNFNat a b c d 3 = 3 := by
    have h := congrArg ZMod.val (hfix 3 ((mem_evenActive5_iff 3).mpr (by rw [h03]; omega)))
    rw [twNF_val, h03, zmod10_val_of_lt _ (twNFNat_lt _ _ _ _ 3 (by omega))] at h
    exact h
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d
  · exact ⟨rfl, rfl, rfl, rfl⟩
  all_goals
    simp [twNFNat, twCNat, twX0Nat, twVNat, twUNat] at h1 h2 h3

lemma twNF_mul_closed (a₁ b₁ c₁ : Fin 2) (d₁ : Fin 4) (a₂ b₂ c₂ : Fin 2) (d₂ : Fin 4) :
    ∃ d' : Fin 4, twNF a₁ b₁ c₁ d₁ * twNF a₂ b₂ c₂ d₂ = twNF (a₁ + a₂) (b₁ + b₂) (c₁ + c₂) d' := by
  have hmul_pow_U : ∀ (a b c : Fin 2) (d : Fin 4) (k : Fin 2),
      ∃ d', twNF a b c d * twU ^ k.val = twNF (a + k) b c d' := by
    intro a b c d k; fin_cases k
    · exact ⟨d, by simp⟩
    · simpa using twNF_mul_U a b c d
  have hmul_pow_V : ∀ (a b c : Fin 2) (d : Fin 4) (k : Fin 2),
      ∃ d', twNF a b c d * twV ^ k.val = twNF a (b + k) c d' := by
    intro a b c d k; fin_cases k
    · exact ⟨d, by simp⟩
    · simpa using twNF_mul_V a b c d
  have hmul_pow_X0 : ∀ (a b c : Fin 2) (d : Fin 4) (k : Fin 2),
      ∃ d', twNF a b c d * twX0 ^ k.val = twNF a b (c + k) d' := by
    intro a b c d k; fin_cases k
    · exact ⟨d, by simp⟩
    · simpa using twNF_mul_X0 a b c d
  have hmul_pow_C : ∀ (a b c : Fin 2) (d : Fin 4) (k : Fin 4),
      ∃ d', twNF a b c d * twC ^ k.val = twNF a b c d' := by
    intro a b c d k
    induction hk : k.val generalizing d k with
    | zero => exact ⟨d, by simp⟩
    | succ m ih =>
      let k' : Fin 4 := ⟨m, by omega⟩
      obtain ⟨d₀, hd₀⟩ := ih d k' rfl
      refine ⟨d₀ + 1, ?_⟩
      rw [pow_succ, ← mul_assoc, hd₀, twNF_mul_C]
  obtain ⟨d₀, hd₀⟩ := hmul_pow_U a₁ b₁ c₁ d₁ a₂
  obtain ⟨d₁', hd₁'⟩ := hmul_pow_V (a₁ + a₂) b₁ c₁ d₀ b₂
  obtain ⟨d₂', hd₂'⟩ := hmul_pow_X0 (a₁ + a₂) (b₁ + b₂) c₁ d₁' c₂
  obtain ⟨d₃', hd₃'⟩ := hmul_pow_C (a₁ + a₂) (b₁ + b₂) (c₁ + c₂) d₂' d₂
  refine ⟨d₃', ?_⟩
  calc twNF a₁ b₁ c₁ d₁ * twNF a₂ b₂ c₂ d₂
      = (((twNF a₁ b₁ c₁ d₁ * twU ^ a₂.val) * twV ^ b₂.val) * twX0 ^ c₂.val) * twC ^ d₂.val := by
        simp only [twNF, mul_assoc]
    _ = twNF (a₁ + a₂) (b₁ + b₂) (c₁ + c₂) d₃' := by rw [hd₀, hd₁', hd₂', hd₃']

/-- The 32-element subgroup `⟨U, V, X₀⟩ ≤ Equiv.Perm (ZMod 10)`. -/
def twSubgroup : Subgroup (Equiv.Perm (ZMod 10)) where
  carrier := {g | ∃ a b c : Fin 2, ∃ d : Fin 4, g = twNF a b c d}
  one_mem' := ⟨0, 0, 0, 0, by simp [twNF]⟩
  mul_mem' := by
    rintro _ _ ⟨a₁, b₁, c₁, d₁, rfl⟩ ⟨a₂, b₂, c₂, d₂, rfl⟩
    obtain ⟨d', hd'⟩ := twNF_mul_closed a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂
    exact ⟨a₁ + a₂, b₁ + b₂, c₁ + c₂, d', hd'⟩
  inv_mem' := by
    rintro _ ⟨a, b, c, d, rfl⟩
    obtain ⟨d₀, hd₀⟩ := twNF_mul_closed a b c d a b c 0
    have ha2 : a + a = 0 := by fin_cases a <;> decide
    have hb2 : b + b = 0 := by fin_cases b <;> decide
    have hc2 : c + c = 0 := by fin_cases c <;> decide
    rw [ha2, hb2, hc2] at hd₀
    have hC_inv : twNF a b c d * twNF a b c (-d₀) = 1 := by
      have hstep : twNF a b c d * twNF a b c 0 * twC ^ (-d₀).val = 1 := by
        rw [hd₀]
        have : twNF 0 0 0 d₀ = twC ^ d₀.val := by simp [twNF]
        rw [this, ← pow_add]
        have hdvd : 4 ∣ d₀.val + (-d₀).val := by fin_cases d₀ <;> decide
        obtain ⟨q, hq⟩ := hdvd
        rw [hq, pow_mul, tw_rel_C4, one_pow]
      have heq : twNF a b c 0 * twC ^ (-d₀).val = twNF a b c (-d₀) := by simp [twNF]
      rwa [mul_assoc, heq] at hstep
    exact ⟨a, b, c, -d₀, by
      have hmul := congrArg (fun x => (twNF a b c d)⁻¹ * x) hC_inv
      rw [inv_mul_cancel_left, mul_one] at hmul
      exact hmul.symm⟩

lemma twNF_injective : Function.Injective (fun p : Fin 2 × Fin 2 × Fin 2 × Fin 4 =>
    twNF p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  rintro ⟨a₁, b₁, c₁, d₁⟩ ⟨a₂, b₂, c₂, d₂⟩ h
  have h1 : twNF a₁ b₁ c₁ d₁ = twNF a₂ b₂ c₂ d₂ := h
  obtain ⟨d₀, hd₀⟩ := twNF_mul_closed a₂ b₂ c₂ d₂ a₂ b₂ c₂ 0
  have ha2 : a₂ + a₂ = 0 := by fin_cases a₂ <;> decide
  have hb2 : b₂ + b₂ = 0 := by fin_cases b₂ <;> decide
  have hc2 : c₂ + c₂ = 0 := by fin_cases c₂ <;> decide
  rw [ha2, hb2, hc2] at hd₀
  have hinv_eq : (twNF a₂ b₂ c₂ d₂)⁻¹ = twNF a₂ b₂ c₂ (-d₀) := by
    have hC_inv : twNF a₂ b₂ c₂ d₂ * twNF a₂ b₂ c₂ (-d₀) = 1 := by
      have hstep : twNF a₂ b₂ c₂ d₂ * twNF a₂ b₂ c₂ 0 * twC ^ (-d₀).val = 1 := by
        rw [hd₀, show twNF 0 0 0 d₀ = twC ^ d₀.val by simp [twNF], ← pow_add]
        obtain ⟨q, hq⟩ : 4 ∣ d₀.val + (-d₀).val := by fin_cases d₀ <;> decide
        rw [hq, pow_mul, tw_rel_C4, one_pow]
      have heq : twNF a₂ b₂ c₂ 0 * twC ^ (-d₀).val = twNF a₂ b₂ c₂ (-d₀) := by simp [twNF]
      rwa [mul_assoc, heq] at hstep
    calc (twNF a₂ b₂ c₂ d₂)⁻¹
        = (twNF a₂ b₂ c₂ d₂)⁻¹ * 1 := (mul_one _).symm
      _ = (twNF a₂ b₂ c₂ d₂)⁻¹ * (twNF a₂ b₂ c₂ d₂ * twNF a₂ b₂ c₂ (-d₀)) := by rw [← hC_inv]
      _ = twNF a₂ b₂ c₂ (-d₀) := by rw [← mul_assoc, inv_mul_cancel, one_mul]
  obtain ⟨d', hd'⟩ := twNF_mul_closed a₁ b₁ c₁ d₁ a₂ b₂ c₂ (-d₀)
  have hprod1 : twNF (a₁ + a₂) (b₁ + b₂) (c₁ + c₂) d' = 1 := by
    rw [← hd', ← hinv_eq, h1, mul_inv_cancel]
  obtain ⟨ha, hb, hc, _⟩ := twNF_eq_one_of_fixActive _ _ _ _ (fun x _ => by rw [hprod1]; rfl)
  have ha_eq : a₁ = a₂ := by fin_cases a₁ <;> fin_cases a₂ <;> simp_all
  have hb_eq : b₁ = b₂ := by fin_cases b₁ <;> fin_cases b₂ <;> simp_all
  have hc_eq : c₁ = c₂ := by fin_cases c₁ <;> fin_cases c₂ <;> simp_all
  subst ha_eq hb_eq hc_eq
  have hCd : twC ^ d₁.val = twC ^ d₂.val :=
    mul_left_cancel (a := twU ^ a₁.val * twV ^ b₁.val * twX0 ^ c₁.val) h1
  have hd_eq : d₁ = d₂ := by
    have hval := congrArg (fun p : Equiv.Perm (ZMod 10) => (p 1).val) hCd
    have h01 : (1 : ZMod 10).val = 1 := zmod10_val_of_lt 1 (by omega)
    have hC1 : ∀ d : Fin 4, ((twC ^ d.val) 1).val = (twNFNat 0 0 0 d 1) := fun d => by
      have := congrArg ZMod.val (twNF_val 0 0 0 d 1)
      simp only [twNF, Fin.val_zero, pow_zero, one_mul] at this
      rw [this, zmod10_val_of_lt _ (twNFNat_lt _ _ _ _ _ (by rw [h01]; omega)), h01]
    rw [hC1 d₁, hC1 d₂] at hval
    fin_cases d₁ <;> fin_cases d₂ <;>
      first | rfl | (simp [twNFNat, twCNat] at hval)
  subst hd_eq; rfl

lemma twSubgroup_eq_closure :
    Subgroup.closure ({twU, twV, twX0} : Set (Equiv.Perm (ZMod 10))) = twSubgroup := by
  apply le_antisymm
  · apply (Subgroup.closure_le _).mpr
    rintro g (rfl | rfl | rfl)
    · exact ⟨1, 0, 0, 0, by simp [twNF]⟩
    · exact ⟨0, 1, 0, 0, by simp [twNF]⟩
    · exact ⟨0, 0, 1, 0, by simp [twNF]⟩
  · rintro _ ⟨a, b, c, d, rfl⟩
    let G := Subgroup.closure ({twU, twV, twX0} : Set (Equiv.Perm (ZMod 10)))
    have hU : twU ∈ G := Subgroup.subset_closure (by simp)
    have hV : twV ∈ G := Subgroup.subset_closure (by simp)
    have hX0 : twX0 ∈ G := Subgroup.subset_closure (by simp)
    have hC : twC ∈ G := G.pow_mem (G.mul_mem hU hX0) 2
    exact G.mul_mem (G.mul_mem (G.mul_mem (G.pow_mem hU a.val) (G.pow_mem hV b.val))
      (G.pow_mem hX0 c.val)) (G.pow_mem hC d.val)

open scoped Classical in
lemma twSubgroup_card : Fintype.card twSubgroup = 32 := by
  let f : Fin 2 × Fin 2 × Fin 2 × Fin 4 → twSubgroup := fun p =>
    ⟨twNF p.1 p.2.1 p.2.2.1 p.2.2.2, p.1, p.2.1, p.2.2.1, p.2.2.2, rfl⟩
  have hbij : Function.Bijective f :=
    ⟨fun p₁ p₂ h => twNF_injective (congrArg Subtype.val h),
     fun ⟨_, a, b, c, d, h⟩ => ⟨(a, b, c, d), Subtype.ext h.symm⟩⟩
  rw [Fintype.card_congr (Equiv.ofBijective f hbij).symm]
  simp

lemma twSubgroup_minGenCount : HasMinGenCount twSubgroup 3 := by
  classical
  refine ⟨?_, ?_⟩
  · have h01 : (1 : ZMod 10).val = 1 := zmod10_val_of_lt 1 (by omega)
    have h1 : twU ≠ twV := fun h => by
      have hv := congrArg (fun p : Equiv.Perm (ZMod 10) => (p 1).val) h
      rw [twU_val, twV_val, zmod10_val_of_lt _ (twUNat_lt _), zmod10_val_of_lt _ (twVNat_lt _), h01] at hv
      norm_num [twUNat, twVNat] at hv
    have h2 : twU ≠ twX0 := fun h => by
      have hv := congrArg (fun p : Equiv.Perm (ZMod 10) => (p 1).val) h
      rw [twU_val, twX0_val, zmod10_val_of_lt _ (twUNat_lt _), zmod10_val_of_lt _ (twX0Nat_lt _), h01] at hv
      norm_num [twUNat, twX0Nat] at hv
    have h3 : twV ≠ twX0 := fun h => by
      have hv := congrArg (fun p : Equiv.Perm (ZMod 10) => (p 1).val) h
      rw [twV_val, twX0_val, zmod10_val_of_lt _ (twVNat_lt _), zmod10_val_of_lt _ (twX0Nat_lt _), h01] at hv
      norm_num [twVNat, twX0Nat] at hv
    refine ⟨{twU, twV, twX0}, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem (by simp [h1, h2]),
        Finset.card_insert_of_notMem (by simp [h3]), Finset.card_singleton]
    · simpa [Finset.coe_insert, Finset.coe_singleton] using twSubgroup_eq_closure
  · let f : Fin 2 × Fin 2 × Fin 2 × Fin 4 ≃ twSubgroup :=
      Equiv.ofBijective
        (fun p => ⟨twNF p.1 p.2.1 p.2.2.1 p.2.2.2, p.1, p.2.1, p.2.2.1, p.2.2.2, rfl⟩)
        ⟨fun p₁ p₂ h => twNF_injective (congrArg Subtype.val h),
         fun ⟨_, a, b, c, d, h⟩ => ⟨(a, b, c, d), Subtype.ext h.symm⟩⟩
    let Q := Multiplicative (ZMod 2 × ZMod 2 × ZMod 2)
    let proj : twSubgroup → Q := fun g =>
      let p := f.symm g
      Multiplicative.ofAdd ((p.1.val : ZMod 2), (p.2.1.val : ZMod 2), (p.2.2.1.val : ZMod 2))
    have hproj_nf : ∀ (a b c : Fin 2) (d : Fin 4),
        proj ⟨twNF a b c d, a, b, c, d, rfl⟩ =
          Multiplicative.ofAdd ((a.val : ZMod 2), (b.val : ZMod 2), (c.val : ZMod 2)) := by
      intro a b c d
      have : f.symm ⟨twNF a b c d, a, b, c, d, rfl⟩ = (a, b, c, d) := f.symm_apply_apply (a, b, c, d)
      simp [proj, this]
    let ψ : twSubgroup →* Q :=
      { toFun := proj
        map_one' := by
          have : (1 : twSubgroup) = ⟨twNF 0 0 0 0, 0, 0, 0, 0, rfl⟩ := Subtype.ext (by simp [twNF])
          rw [this, hproj_nf]; rfl
        map_mul' := fun g₁ g₂ => by
          obtain ⟨⟨a₁, b₁, c₁, d₁⟩, rfl⟩ := f.surjective g₁
          obtain ⟨⟨a₂, b₂, c₂, d₂⟩, rfl⟩ := f.surjective g₂
          obtain ⟨d', hd'⟩ := twNF_mul_closed a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂
          have hmul : f (a₁, b₁, c₁, d₁) * f (a₂, b₂, c₂, d₂) =
              ⟨twNF (a₁ + a₂) (b₁ + b₂) (c₁ + c₂) d', _, _, _, _, rfl⟩ := Subtype.ext hd'
          have hcast : ∀ x y : Fin 2, ((x + y).val : ZMod 2) = (x.val : ZMod 2) + (y.val : ZMod 2) := by
            intro x y; fin_cases x <;> fin_cases y <;> decide
          rw [hmul, hproj_nf]
          change Multiplicative.ofAdd (((a₁ + a₂).val : ZMod 2), ((b₁ + b₂).val : ZMod 2), ((c₁ + c₂).val : ZMod 2)) =
            proj ⟨twNF a₁ b₁ c₁ d₁, _, _, _, _, rfl⟩ * proj ⟨twNF a₂ b₂ c₂ d₂, _, _, _, _, rfl⟩
          rw [hproj_nf, hproj_nf]
          change Multiplicative.ofAdd (((a₁ + a₂).val : ZMod 2), ((b₁ + b₂).val : ZMod 2), ((c₁ + c₂).val : ZMod 2)) =
            Multiplicative.ofAdd (((a₁.val : ZMod 2) + (a₂.val : ZMod 2)),
              ((b₁.val : ZMod 2) + (b₂.val : ZMod 2)), ((c₁.val : ZMod 2) + (c₂.val : ZMod 2)))
          rw [hcast a₁ a₂, hcast b₁ b₂, hcast c₁ c₂] }
    have hψ_surj : Function.Surjective ψ := fun q => by
      rcases hq : Multiplicative.toAdd q with ⟨a, b, c⟩
      refine ⟨⟨twNF ⟨a.val, a.val_lt⟩ ⟨b.val, b.val_lt⟩ ⟨c.val, c.val_lt⟩ 0,
        ⟨a.val, a.val_lt⟩, ⟨b.val, b.val_lt⟩, ⟨c.val, c.val_lt⟩, 0, rfl⟩, ?_⟩
      change proj _ = q; rw [hproj_nf]
      simp only [ZMod.natCast_zmod_val]
      rw [← hq, ofAdd_toAdd]
    intro S hS
    by_contra hlt; push Not at hlt
    let Sf := S.attach.filter fun g => g.1 ∈ twSubgroup
    let S' : Finset Q := Sf.attach.image fun g =>
      ψ ⟨g.1.1, (Finset.mem_filter.mp (show g.1 ∈ S.attach.filter (fun x => x.1 ∈ twSubgroup) from g.2)).2⟩
    have hS'_card : S'.card ≤ 2 := by
      calc S'.card
          ≤ Sf.attach.card := Finset.card_image_le
        _ = Sf.card := Finset.card_attach
        _ ≤ S.attach.card := Finset.card_filter_le _ _
        _ = S.card := Finset.card_attach
        _ ≤ 2 := by omega
    have hS'_gen : Subgroup.closure (S' : Set Q) = ⊤ := by
      rw [eq_top_iff]; intro q _
      obtain ⟨g, rfl⟩ := hψ_surj q
      have hg_cl : g.1 ∈ Subgroup.closure (S : Set (Equiv.Perm (ZMod 10))) := by rw [hS]; exact g.2
      have hmap : ∀ x ∈ Subgroup.closure (S : Set (Equiv.Perm (ZMod 10))),
          ∀ hx : x ∈ twSubgroup, ψ ⟨x, hx⟩ ∈ Subgroup.closure (S' : Set Q) := by
        intro x hx
        refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hx
        · intro a ha hax
          apply Subgroup.subset_closure
          exact Finset.mem_image.mpr
            ⟨⟨⟨a, ha⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hax⟩⟩, Finset.mem_attach _ _, rfl⟩
        · intro _; change ψ 1 ∈ _; rw [map_one]; exact one_mem _
        · intro a b ha hb iha ihb hab
          have ha' : a ∈ twSubgroup := hS ▸ ha
          have hb' : b ∈ twSubgroup := hS ▸ hb
          have hmul : ψ ⟨a * b, hab⟩ = ψ ⟨a, ha'⟩ * ψ ⟨b, hb'⟩ := map_mul ψ ⟨a, ha'⟩ ⟨b, hb'⟩
          rw [hmul]; exact Subgroup.mul_mem _ (iha ha') (ihb hb')
        · intro a ha iha hainv
          have ha' : a ∈ twSubgroup := hS ▸ ha
          have hinv : ψ ⟨a⁻¹, hainv⟩ = (ψ ⟨a, ha'⟩)⁻¹ := map_inv ψ ⟨a, ha'⟩
          rw [hinv]; exact Subgroup.inv_mem _ (iha ha')
      exact hmap g.1 hg_cl g.2
    have hpow2 : ∀ q : Q, q * q = 1 := by
      intro q; change Multiplicative.ofAdd (Multiplicative.toAdd q + Multiplicative.toAdd q) = 1
      rcases Multiplicative.toAdd q with ⟨a, b, c⟩
      have ha : a + a = 0 := by fin_cases a <;> decide
      have hb : b + b = 0 := by fin_cases b <;> decide
      have hc : c + c = 0 := by fin_cases c <;> decide
      change Multiplicative.ofAdd (a + a, b + b, c + c) = Multiplicative.ofAdd (0, 0, 0)
      rw [ha, hb, hc]
    have hcomm : ∀ x y : Q, x * y = y * x := fun x y => by
      change Multiplicative.ofAdd (Multiplicative.toAdd x + Multiplicative.toAdd y) =
        Multiplicative.ofAdd (Multiplicative.toAdd y + Multiplicative.toAdd x)
      rw [add_comm]
    have hcard_Q : Fintype.card Q ≤ S'.powerset.card := by
      have hsurj : ∀ q : Q, ∃ s ∈ S'.powerset, s.prod id = q := by
        intro q
        have hq : q ∈ Subgroup.closure (S' : Set Q) := hS'_gen ▸ Subgroup.mem_top q
        refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hq
        · intro x hx
          exact ⟨{x}, Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hx), by simp⟩
        · exact ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset _), by simp⟩
        · rintro x y _ _ ⟨s₁, hs₁, rfl⟩ ⟨s₂, hs₂, rfl⟩
          refine ⟨(s₁ \ s₂) ∪ (s₂ \ s₁), Finset.mem_powerset.mpr
            (Finset.union_subset (Finset.sdiff_subset.trans (Finset.mem_powerset.mp hs₁))
              (Finset.sdiff_subset.trans (Finset.mem_powerset.mp hs₂))), ?_⟩
          have hdisj1 : Disjoint (s₁ \ s₂) (s₁ ∩ s₂) := Finset.disjoint_sdiff_inter s₁ s₂
          have hdisj2 : Disjoint (s₂ \ s₁) (s₁ ∩ s₂) := by
            rw [Finset.inter_comm]; exact Finset.disjoint_sdiff_inter s₂ s₁
          have hdisj12 : Disjoint (s₁ \ s₂) (s₂ \ s₁) := disjoint_sdiff_sdiff
          have h1 : s₁.prod id = (s₁ \ s₂).prod id * (s₁ ∩ s₂).prod id := by
            rw [← Finset.prod_union hdisj1, Finset.sdiff_union_inter]
          have h2 : s₂.prod id = (s₂ \ s₁).prod id * (s₁ ∩ s₂).prod id := by
            rw [← Finset.prod_union hdisj2, Finset.inter_comm, Finset.sdiff_union_inter]
          rw [h1, h2, Finset.prod_union hdisj12]
          symm
          calc (s₁ \ s₂).prod id * (s₁ ∩ s₂).prod id * ((s₂ \ s₁).prod id * (s₁ ∩ s₂).prod id)
              = (s₁ \ s₂).prod id * (s₂ \ s₁).prod id * ((s₁ ∩ s₂).prod id * (s₁ ∩ s₂).prod id) := by
                simp only [mul_assoc]; congr 1
                rw [← mul_assoc ((s₁ ∩ s₂).prod id), hcomm ((s₁ ∩ s₂).prod id), mul_assoc]
            _ = (s₁ \ s₂).prod id * (s₂ \ s₁).prod id := by rw [hpow2, mul_one]
        · rintro x _ ⟨s, hs, rfl⟩
          exact ⟨s, hs, (inv_eq_of_mul_eq_one_right (hpow2 (s.prod id))).symm⟩
      have hcard_le : Fintype.card Q ≤ (S'.powerset.image fun s => s.prod id).card := by
        have huniv : S'.powerset.image (fun s => s.prod id) = Finset.univ := by
          ext q; simp only [Finset.mem_image, Finset.mem_univ, iff_true]
          exact hsurj q
        rw [huniv, Finset.card_univ]
      exact hcard_le.trans Finset.card_image_le
    rw [Finset.card_powerset] at hcard_Q
    have hQ8 : Fintype.card Q = 8 := by simp [Q]
    have h2le4 : 2 ^ S'.card ≤ 4 := by
      calc 2 ^ S'.card ≤ 2 ^ 2 := Nat.pow_le_pow_right (by omega) hS'_card
        _ = 4 := by norm_num
    omega

/-! ### Main Section 4 theorem: the ten-word counterexample -/

/-- Every tree-access return of the omission graph on `ZMod 10` lies in `twSubgroup`. -/
lemma tw_returns_in_subgroup :
    (∀ j ∈ nonzeroMarks 10, (tenWordT (tenWordPermA j))⁻¹ * tenWordPermA * tenWordT j ∈ twSubgroup) ∧
    (∀ j ∈ nonzeroMarks 10, (tenWordT (-j))⁻¹ * Equiv.addRight (-j) * tenWordT j ∈ twSubgroup) := by
  have hret_3 : (tenWordT 7)⁻¹ * Equiv.addRight (-3 : ZMod 10) * tenWordT 3 = twNF 1 1 0 0 := by
    have heq : ∀ x : ZMod 10, ((tenWordT 7)⁻¹ * Equiv.addRight (-3 : ZMod 10) * tenWordT 3) x =
        (tenWordPermA ^ 3) ((tenWordPermA ^ 2) ((tenWordPermA (tenWordPermA x + (1 : ℕ))) + (7 : ℕ)) + (9 : ℕ)) := fun x => by
      simp only [twT_eq_7, twT_eq_3, mul_inv_rev, addRight_inv_eq, tenWordPermA_inv_eq,
        tenWordPermA_pow2_inv_eq, Equiv.Perm.mul_apply, Equiv.coe_addRight,
        show (-9 : ZMod 10) = ((1 : ℕ) : ZMod 10) by decide,
        show (-3 : ZMod 10) = ((7 : ℕ) : ZMod 10) by decide,
        show (-((1 : ℕ) : ZMod 10)) = ((9 : ℕ) : ZMod 10) by decide]
    apply Equiv.ext; intro x
    have hxv : x.val < 10 := x.val_lt
    rw [heq, twNF_val, ← ZMod.natCast_zmod_val x]
    interval_cases h : x.val
    all_goals
      simp only [twA_pow2, twA_pow3, tenWordPermA_val,
        zmod10_val_of_lt _ (by omega : _ < 10), twANat]
      exact ZMod.val_injective 10 (by decide)
  have hret_6 : (tenWordT 4)⁻¹ * Equiv.addRight (-6 : ZMod 10) * tenWordT 6 = twNF 0 0 1 0 := by
    have heq : ∀ x : ZMod 10, ((tenWordT 4)⁻¹ * Equiv.addRight (-6 : ZMod 10) * tenWordT 6) x =
        tenWordPermA ((tenWordPermA ^ 3) ((tenWordPermA x) + (1 : ℕ)) + (4 : ℕ)) := fun x => by
      simp only [twT_eq_4, twT_eq_6, tenWordPermA_pow3_inv_eq,
        Equiv.Perm.mul_apply, Equiv.coe_addRight,
        show (-9 : ZMod 10) = ((1 : ℕ) : ZMod 10) by decide,
        show (-6 : ZMod 10) = ((4 : ℕ) : ZMod 10) by decide]
    apply Equiv.ext; intro x
    have hxv : x.val < 10 := x.val_lt
    rw [heq, twNF_val, ← ZMod.natCast_zmod_val x]
    interval_cases h : x.val
    all_goals
      simp only [twA_pow3, tenWordPermA_val,
        zmod10_val_of_lt _ (by omega : _ < 10), twANat]
      exact ZMod.val_injective 10 (by decide)
  have hret_7 : (tenWordT 3)⁻¹ * Equiv.addRight (-7 : ZMod 10) * tenWordT 7 = twNF 1 1 0 2 := by
    have heq : ∀ x : ZMod 10, ((tenWordT 3)⁻¹ * Equiv.addRight (-7 : ZMod 10) * tenWordT 7) x =
        (tenWordPermA ^ 3) ((tenWordPermA ^ 3) ((tenWordPermA ^ 2) ((tenWordPermA x) + (1 : ℕ)) + (3 : ℕ)) + (9 : ℕ)) := fun x => by
      simp only [twT_eq_3, twT_eq_7, mul_inv_rev, addRight_inv_eq, tenWordPermA_inv_eq,
        Equiv.Perm.mul_apply, Equiv.coe_addRight,
        show (-9 : ZMod 10) = ((1 : ℕ) : ZMod 10) by decide,
        show (-7 : ZMod 10) = ((3 : ℕ) : ZMod 10) by decide,
        show (-((1 : ℕ) : ZMod 10)) = ((9 : ℕ) : ZMod 10) by decide]
    apply Equiv.ext; intro x
    have hxv : x.val < 10 := x.val_lt
    rw [heq, twNF_val, ← ZMod.natCast_zmod_val x]
    interval_cases h : x.val
    all_goals
      simp only [twA_pow2, twA_pow3, tenWordPermA_val,
        zmod10_val_of_lt _ (by omega : _ < 10), twANat]
      exact ZMod.val_injective 10 (by decide)
  have hNF0 : twNF 0 0 0 0 = 1 := by simp [twNF]
  have hA4' : tenWordPermA * tenWordPermA ^ 3 = 1 := by
    rw [← pow_succ', tenWordPermA_pow4]
  have hA_nat : ∀ (n : ℕ), n < 10 → tenWordPermA (n : ZMod 10) = (twANat n : ZMod 10) :=
    fun n hn => by rw [tenWordPermA_val, zmod10_val_of_lt n hn]
  constructor
  · intro j hj
    have hj0 : j.val ≠ 0 := fun h => (Finset.mem_erase.mp hj).1 (ZMod.val_injective 10 (by simpa using h))
    have hjv : j.val < 10 := j.val_lt
    rw [← ZMod.natCast_zmod_val j]
    interval_cases h : j.val
    · exfalso; exact hj0 rfl
    · exact ⟨0, 0, 0, 0, by rw [show tenWordPermA ((1 : ℕ) : ZMod 10) = 3 by rw [hA_nat 1 (by omega)]; rfl, twT_eq_3, show ((1 : ℕ) : ZMod 10) = 1 by rfl, twT_eq_1, hNF0]; group⟩
    · exact ⟨0, 0, 0, 0, by rw [show tenWordPermA ((2 : ℕ) : ZMod 10) = 4 by rw [hA_nat 2 (by omega)]; rfl, twT_eq_4, show ((2 : ℕ) : ZMod 10) = 2 by rfl, twT_eq_2, hNF0]; rw [show tenWordPermA ^ 3 = tenWordPermA ^ 2 * tenWordPermA by rw [← pow_succ]]; group⟩
    · exact ⟨0, 0, 0, 0, by rw [show tenWordPermA ((3 : ℕ) : ZMod 10) = 7 by rw [hA_nat 3 (by omega)]; rfl, twT_eq_7, show ((3 : ℕ) : ZMod 10) = 3 by rfl, twT_eq_3, hNF0]; rw [show tenWordPermA ^ 2 = tenWordPermA * tenWordPermA from sq _]; group⟩
    · exact ⟨0, 0, 0, 0, by rw [show tenWordPermA ((4 : ℕ) : ZMod 10) = 5 by rw [hA_nat 4 (by omega)]; rfl, twT_eq_5, show ((4 : ℕ) : ZMod 10) = 4 by rfl, twT_eq_4, hNF0]; simp [hA4']⟩
    · exact ⟨0, 0, 0, 0, by rw [show tenWordPermA ((5 : ℕ) : ZMod 10) = 9 by rw [hA_nat 5 (by omega)]; rfl, twT_eq_9, show ((5 : ℕ) : ZMod 10) = 5 by rfl, twT_eq_5, hNF0]; group⟩
    · exact ⟨0, 0, 0, 0, by
        rw [show tenWordPermA ((6 : ℕ) : ZMod 10) = 1 by rw [hA_nat 6 (by omega)]; rfl, twT_eq_1, show ((6 : ℕ) : ZMod 10) = 6 by rfl, twT_eq_6, hNF0]
        rw [mul_inv_rev, mul_assoc, mul_assoc, ← mul_assoc tenWordPermA (tenWordPermA ^ 3), hA4', one_mul]
        group⟩
    · exact ⟨0, 0, 0, 0, by rw [show tenWordPermA ((7 : ℕ) : ZMod 10) = 6 by rw [hA_nat 7 (by omega)]; rfl, twT_eq_6, show ((7 : ℕ) : ZMod 10) = 7 by rfl, twT_eq_7, hNF0]; rw [show tenWordPermA ^ 3 = tenWordPermA ^ 2 * tenWordPermA by rw [← pow_succ]]; group⟩
    · exact ⟨0, 1, 0, 0, by rw [show tenWordPermA ((8 : ℕ) : ZMod 10) = 8 by rw [hA_nat 8 (by omega)]; rfl]; simp [twV, twNF]⟩
    · exact ⟨0, 0, 0, 0, by rw [show tenWordPermA ((9 : ℕ) : ZMod 10) = 2 by rw [hA_nat 9 (by omega)]; rfl, twT_eq_2, show ((9 : ℕ) : ZMod 10) = 9 by rfl, twT_eq_9, hNF0]; rw [sq]; group⟩
  · intro j hj
    have hj0 : j.val ≠ 0 := fun h => (Finset.mem_erase.mp hj).1 (ZMod.val_injective 10 (by simpa using h))
    have hjv : j.val < 10 := j.val_lt
    rw [← ZMod.natCast_zmod_val j]
    interval_cases h : j.val
    · exfalso; exact hj0 rfl
    · exact ⟨0, 0, 0, 0, by
        rw [show -((1 : ℕ) : ZMod 10) = 9 by decide, twT_eq_9, show ((1 : ℕ) : ZMod 10) = 1 by rfl, twT_eq_1, hNF0]
        rw [show Equiv.addRight (9 : ZMod 10) = (Equiv.addRight (-9 : ZMod 10))⁻¹ by rw [addRight_inv_eq]; congr 1]
        group⟩
    · exact ⟨0, 0, 0, 0, by
        rw [show -((2 : ℕ) : ZMod 10) = 8 by decide, twT_eq_8, show ((2 : ℕ) : ZMod 10) = 2 by rfl, twT_eq_2, hNF0]
        rw [show Equiv.addRight (8 : ZMod 10) = Equiv.addRight (-2 : ZMod 10) by congr 1]
        group⟩
    · exact ⟨1, 1, 0, 0, by
        rw [show -((3 : ℕ) : ZMod 10) = 7 by decide, show ((3 : ℕ) : ZMod 10) = 3 by rfl]
        exact hret_3⟩
    · exact ⟨0, 0, 1, 0, by
        rw [show -((4 : ℕ) : ZMod 10) = 6 by decide, show ((4 : ℕ) : ZMod 10) = 4 by rfl]
        rw [show (6 : ZMod 10) = -4 by decide]
        change twX0 = twNF 0 0 1 0
        simp [twNF]⟩
    · exact ⟨1, 0, 0, 0, by
        rw [show -((5 : ℕ) : ZMod 10) = 5 by decide, show ((5 : ℕ) : ZMod 10) = 5 by rfl, twT_eq_5, twNF]
        simp [twU]⟩
    · exact ⟨0, 0, 1, 0, by
        rw [show -((6 : ℕ) : ZMod 10) = 4 by decide, show ((6 : ℕ) : ZMod 10) = 6 by rfl]
        exact hret_6⟩
    · exact ⟨1, 1, 0, 2, by
        rw [show -((7 : ℕ) : ZMod 10) = 3 by decide, show ((7 : ℕ) : ZMod 10) = 7 by rfl]
        exact hret_7⟩
    · exact ⟨0, 0, 0, 0, by
        rw [show -((8 : ℕ) : ZMod 10) = 2 by decide, twT_eq_2, show ((8 : ℕ) : ZMod 10) = 8 by rfl, twT_eq_8, hNF0]
        rw [show Equiv.addRight (2 : ZMod 10) = (Equiv.addRight (-2 : ZMod 10))⁻¹ by rw [addRight_inv_eq]; congr 1]
        group⟩
    · exact ⟨0, 0, 0, 0, by
        rw [show -((9 : ℕ) : ZMod 10) = 1 by decide, twT_eq_1, show ((9 : ℕ) : ZMod 10) = 9 by rfl, twT_eq_9, hNF0]
        rw [show Equiv.addRight (1 : ZMod 10) = Equiv.addRight (-9 : ZMod 10) by congr 1]
        group⟩

lemma twSubgroup_pres : ∀ g ∈ twSubgroup, ∀ x : ZMod 10,
    x ∈ evenActiveSet 5 ↔ g x ∈ evenActiveSet 5 := by
  let P : Subgroup (Equiv.Perm (ZMod 10)) :=
    { carrier := {g | ∀ x : ZMod 10, x ∈ evenActiveSet 5 ↔ g x ∈ evenActiveSet 5}
      one_mem' := fun _ => Iff.rfl
      mul_mem' := fun ha hb x => (hb x).trans (ha _)
      inv_mem' := fun {g} ha x => by simpa using (ha (g⁻¹ x)).symm }
  have hcl : twSubgroup ≤ P := by
    rw [← twSubgroup_eq_closure]
    apply (Subgroup.closure_le _).mpr
    rintro g (rfl | rfl | rfl)
    · exact twU_pres
    · exact twV_pres
    · exact twX0_pres
  exact fun g hg x => hcl hg x

lemma twSubgroup_transitive : ∀ x y : ZMod 10, x ∈ evenActiveSet 5 → y ∈ evenActiveSet 5 →
    ∃ g ∈ twSubgroup, g x = y := by
  intro x y hx hy
  have horb : ∀ z ∈ evenActiveSet 5, ∃ a b : Fin 2, ∃ d : Fin 4, twNF a b 0 d 1 = z := by
    intro z hz
    rw [mem_evenActive5_iff] at hz
    have hzv : z.val < 10 := z.val_lt
    rw [← ZMod.natCast_zmod_val z]
    interval_cases h : z.val
    · exfalso; exact hz.1 rfl
    · exact ⟨0, 0, 0, by rw [twNF_val]; exact ZMod.val_injective 10 (by rw [show (1 : ZMod 10).val = 1 from zmod10_val_of_lt 1 (by omega)]; decide)⟩
    · exact ⟨0, 0, 1, by rw [twNF_val]; exact ZMod.val_injective 10 (by rw [show (1 : ZMod 10).val = 1 from zmod10_val_of_lt 1 (by omega)]; decide)⟩
    · exact ⟨0, 1, 2, by rw [twNF_val]; exact ZMod.val_injective 10 (by rw [show (1 : ZMod 10).val = 1 from zmod10_val_of_lt 1 (by omega)]; decide)⟩
    · exact ⟨0, 1, 1, by rw [twNF_val]; exact ZMod.val_injective 10 (by rw [show (1 : ZMod 10).val = 1 from zmod10_val_of_lt 1 (by omega)]; decide)⟩
    · exfalso; exact hz.2 rfl
    · exact ⟨0, 1, 3, by rw [twNF_val]; exact ZMod.val_injective 10 (by rw [show (1 : ZMod 10).val = 1 from zmod10_val_of_lt 1 (by omega)]; decide)⟩
    · exact ⟨0, 1, 0, by rw [twNF_val]; exact ZMod.val_injective 10 (by rw [show (1 : ZMod 10).val = 1 from zmod10_val_of_lt 1 (by omega)]; decide)⟩
    · exact ⟨0, 0, 3, by rw [twNF_val]; exact ZMod.val_injective 10 (by rw [show (1 : ZMod 10).val = 1 from zmod10_val_of_lt 1 (by omega)]; decide)⟩
    · exact ⟨0, 0, 2, by rw [twNF_val]; exact ZMod.val_injective 10 (by rw [show (1 : ZMod 10).val = 1 from zmod10_val_of_lt 1 (by omega)]; decide)⟩
  obtain ⟨ax, bx, dx, hgx⟩ := horb x hx
  obtain ⟨ay, by_, dy, hgy⟩ := horb y hy
  let gx := twNF ax bx 0 dx
  let gy := twNF ay by_ 0 dy
  have hgx_mem : gx ∈ twSubgroup := ⟨ax, bx, 0, dx, rfl⟩
  have hgy_mem : gy ∈ twSubgroup := ⟨ay, by_, 0, dy, rfl⟩
  refine ⟨gy * gx⁻¹, twSubgroup.mul_mem hgy_mem (twSubgroup.inv_mem hgx_mem), ?_⟩
  rw [Equiv.Perm.mul_apply, show (gx⁻¹) x = 1 by rw [← hgx]; exact gx.symm_apply_apply 1, hgy]

open scoped Classical in
/-- Section 4 Main Theorem: the ten-word binary bifix code has degree `8`, transitive syntactic
group of order `32`, exact minimum generator count `3`, and violates Conjecture 1
(`10 < 1 + 8 * (3 - 1) = 17`). -/
theorem ten_word_counterexample :
    tenWordCode.card = 10 ∧
    IsBifixCode (tenWordCode : Set (List (Fin 2))) ∧
    HasSyntacticGroupRank (tenWordCode : Set (List (Fin 2))) 8 3 ∧
    tenWordCode.card < 1 + 8 * (3 - 1) ∧
    (∃ (Q : Type) (_ : Fintype Q) (A : PartialDetAuto (Fin 2) Q) (e : Q → Option Q)
      (H : Subgroup (Equiv.Perm (pIm e))),
        IsTrimMinimalFor A (tenWordCode : Set (List (Fin 2))) ∧
        IsIdempotent A e ∧
        (pIm e).ncard = 8 ∧
        (H : Set (Equiv.Perm (pIm e))) = maxSubgroupPermSet A e ∧
        IsTransitivePermSet (H : Set (Equiv.Perm (pIm e))) ∧
        Fintype.card H = 32 ∧
        HasMinGenCount H 3) := by
  classical
  have hprops := even_idempotent_props 5 (by omega) tenWordPermA tenWordPermA_zero 4 (by omega)
    tenWordPermA_pow4
  obtain ⟨htrim0, he, he_eval, hpIm, hcard8⟩ := hprops
  have hpIm' : pIm (syntaxMorph twDec tenWordIdempWord) = Sum.inl '' evenActiveSet 5 := hpIm
  have htrim : IsTrimMinimalFor twDec (tenWordCode : Set (List (Fin 2))) := by
    rwa [tenWordCode_eq_binaryCode]
  have hfinI : (pIm (syntaxMorph twDec tenWordIdempWord)).Finite := Set.toFinite _
  let eqI : evenActiveSet 5 ≃ pIm (syntaxMorph twDec tenWordIdempWord) :=
    { toFun := fun x => ⟨Sum.inl x.1, hpIm' ▸ ⟨x.1, x.2, rfl⟩⟩
      invFun := fun q => match q with
        | ⟨Sum.inl x, hq⟩ => ⟨x, by rw [hpIm'] at hq; obtain ⟨y, hy, heq⟩ := hq; exact Sum.inl.inj heq ▸ hy⟩
        | ⟨Sum.inr _, hq⟩ => by rw [hpIm'] at hq; simp at hq
      left_inv := fun _ => rfl
      right_inv := by rintro ⟨q, hq⟩; rw [hpIm'] at hq; obtain ⟨x, _, rfl⟩ := hq; rfl }
  let resHom : twSubgroup →* Equiv.Perm (evenActiveSet 5) :=
    { toFun := fun g => restrictActive g.1 (twSubgroup_pres g.1 g.2)
      map_one' := by ext x; rfl
      map_mul' := fun _ _ => by ext x; rfl }
  have hres_inj : Function.Injective resHom := by
    intro g₁ g₂ h
    apply Subtype.ext
    have hmem_inv : (g₁.1⁻¹ * g₂.1) ∈ twSubgroup := twSubgroup.mul_mem (twSubgroup.inv_mem g₁.2) g₂.2
    obtain ⟨a, b, c, d, heq⟩ := hmem_inv
    have hfixI : ∀ x ∈ evenActiveSet 5, twNF a b c d x = x := by
      intro x hx
      rw [← heq]
      have hx' : g₁.1 x = g₂.1 x := congrArg Subtype.val (Equiv.Perm.ext_iff.mp h ⟨x, hx⟩)
      rw [Equiv.Perm.mul_apply, ← hx']; exact g₁.1.symm_apply_apply x
    have ⟨ha, hb, hc, hd⟩ := twNF_eq_one_of_fixActive a b c d hfixI
    subst ha hb hc hd
    have h1 : g₁.1⁻¹ * g₂.1 = 1 := by simpa [twNF] using heq
    exact inv_mul_eq_one.mp h1
  let G_act : Subgroup (Equiv.Perm (evenActiveSet 5)) := resHom.range
  let hlift : Equiv.Perm (evenActiveSet 5) ≃* Equiv.Perm (pIm (syntaxMorph twDec tenWordIdempWord)) :=
    { toEquiv := Equiv.permCongr eqI
      map_mul' := fun σ τ => by ext q; simp [Equiv.permCongr_apply, Equiv.Perm.mul_apply] }
  let H : Subgroup (Equiv.Perm (pIm (syntaxMorph twDec tenWordIdempWord))) := G_act.map hlift.toMonoidHom
  have hH_le : (H : Set (Equiv.Perm (pIm (syntaxMorph twDec tenWordIdempWord)))) ⊆
      maxSubgroupPermSet twDec (syntaxMorph twDec tenWordIdempWord) := by
    let φ : twSubgroup →* Equiv.Perm (pIm (syntaxMorph twDec tenWordIdempWord)) :=
      hlift.toMonoidHom.comp resHom
    let M : Subgroup (Equiv.Perm (pIm (syntaxMorph twDec tenWordIdempWord))) :=
      maxSubgroup twDec (syntaxMorph twDec tenWordIdempWord) he hfinI
    have hU_mem : φ ⟨twU, 1, 0, 0, 0, by simp [twNF]⟩ ∈ M :=
      (maxSubgroupPermSet_iff_words he hfinI _).mpr ⟨wordTwU, fun q => by
        obtain ⟨y, rfl⟩ := eqI.surjective q
        have hact : (φ ⟨twU, 1, 0, 0, 0, by simp [twNF]⟩ (eqI y)).1 = Sum.inl (twU y.1) := by
          simp [φ, hlift, resHom, restrictActive, Equiv.permCongr_apply, eqI]
        change evalWord twDec (Sum.inl y.1) wordTwU = some (φ ⟨twU, 1, 0, 0, 0, by simp [twNF]⟩ (eqI y)).1
        rw [hact]; exact wordTwU_eval y.1 y.2⟩
    have hV_mem : φ ⟨twV, 0, 1, 0, 0, by simp [twNF]⟩ ∈ M :=
      (maxSubgroupPermSet_iff_words he hfinI _).mpr ⟨wordTwV, fun q => by
        obtain ⟨y, rfl⟩ := eqI.surjective q
        have hact : (φ ⟨twV, 0, 1, 0, 0, by simp [twNF]⟩ (eqI y)).1 = Sum.inl (twV y.1) := by
          simp [φ, hlift, resHom, restrictActive, Equiv.permCongr_apply, eqI]
        change evalWord twDec (Sum.inl y.1) wordTwV = some (φ ⟨twV, 0, 1, 0, 0, by simp [twNF]⟩ (eqI y)).1
        rw [hact]; exact wordTwV_eval y.1 y.2⟩
    have hX0_mem : φ ⟨twX0, 0, 0, 1, 0, by simp [twNF]⟩ ∈ M :=
      (maxSubgroupPermSet_iff_words he hfinI _).mpr ⟨wordTwX0, fun q => by
        obtain ⟨y, rfl⟩ := eqI.surjective q
        have hact : (φ ⟨twX0, 0, 0, 1, 0, by simp [twNF]⟩ (eqI y)).1 = Sum.inl (twX0 y.1) := by
          simp [φ, hlift, resHom, restrictActive, Equiv.permCongr_apply, eqI]
        change evalWord twDec (Sum.inl y.1) wordTwX0 = some (φ ⟨twX0, 0, 0, 1, 0, by simp [twNF]⟩ (eqI y)).1
        rw [hact]; exact wordTwX0_eval y.1 y.2⟩
    have hC_mem : φ ⟨twC, 0, 0, 0, 1, by simp [twNF]⟩ ∈ M := by
      have hmul : (⟨twC, 0, 0, 0, 1, by simp [twNF]⟩ : twSubgroup) =
          (⟨twU, 1, 0, 0, 0, by simp [twNF]⟩ * ⟨twX0, 0, 0, 1, 0, by simp [twNF]⟩) ^ 2 :=
        Subtype.ext rfl
      rw [hmul, map_pow, map_mul]
      exact M.pow_mem (M.mul_mem hU_mem hX0_mem) 2
    intro σ hσ
    obtain ⟨τ, hτ, rfl⟩ := hσ
    obtain ⟨⟨g, hg⟩, rfl⟩ := hτ
    obtain ⟨a, b, c, d, rfl⟩ := hg
    have hfac : (⟨twNF a b c d, a, b, c, d, rfl⟩ : twSubgroup) =
        ⟨twU, 1, 0, 0, 0, by simp [twNF]⟩ ^ a.val *
        ⟨twV, 0, 1, 0, 0, by simp [twNF]⟩ ^ b.val *
        ⟨twX0, 0, 0, 1, 0, by simp [twNF]⟩ ^ c.val *
        ⟨twC, 0, 0, 0, 1, by simp [twNF]⟩ ^ d.val :=
      Subtype.ext rfl
    change φ ⟨twNF a b c d, a, b, c, d, rfl⟩ ∈ M
    rw [hfac, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow]
    exact M.mul_mem (M.mul_mem (M.mul_mem (M.pow_mem hU_mem _) (M.pow_mem hV_mem _))
      (M.pow_mem hX0_mem _)) (M.pow_mem hC_mem _)
  have hH_ge : maxSubgroupPermSet twDec (syntaxMorph twDec tenWordIdempWord) ⊆
      (H : Set (Equiv.Perm (pIm (syntaxMorph twDec tenWordIdempWord)))) := by
    intro σ hσ
    obtain ⟨w, hw⟩ := (maxSubgroupPermSet_iff_words he hfinI σ).mp hσ
    let τ : Equiv.Perm (evenActiveSet 5) := hlift.symm σ
    let π : Equiv.Perm (ZMod 10) :=
      { toFun := fun x => if hx : x ∈ evenActiveSet 5 then (τ ⟨x, hx⟩).1 else x
        invFun := fun x => if hx : x ∈ evenActiveSet 5 then (τ⁻¹ ⟨x, hx⟩).1 else x
        left_inv := fun x => by
          by_cases hx : x ∈ evenActiveSet 5
          · simp [hx, (τ ⟨x, hx⟩).2]
          · simp [hx]
        right_inv := fun x => by
          by_cases hx : x ∈ evenActiveSet 5
          · simp [hx]
          · simp [hx] }
    have hπ_pres : ∀ x, x ∈ evenActiveSet 5 ↔ π x ∈ evenActiveSet 5 := by
      intro x; by_cases hx : x ∈ evenActiveSet 5
      · simp [π, hx, (τ ⟨x, hx⟩).2]
      · simp [π, hx]
    have hπ_word : ∀ x ∈ evenActiveSet 5, evalWord twDec (Sum.inl x) w = some (Sum.inl (π x)) := by
      intro x hx
      have h1 := hw (eqI ⟨x, hx⟩)
      have heq_inl : (σ (eqI ⟨x, hx⟩)).1 = Sum.inl (π x) := by
        have h2 : eqI (τ ⟨x, hx⟩) = σ (eqI ⟨x, hx⟩) := by
          simp [τ, hlift, Equiv.permCongr_apply]
        rw [← h2]; simp [eqI, π, hx]
      change evalWord twDec (Sum.inl x) w = some (σ (eqI ⟨x, hx⟩)).1 at h1
      rwa [heq_inl] at h1
    have ht_map : ∀ j ∈ nonzeroMarks 10, True → ∀ x : ZMod 10,
        x ∈ evenActiveSet 5 ↔ tenWordT j x ≠ 0 ∧ tenWordT j x ≠ j := by
      have h1 : ∀ (j : ZMod 10) (f : ℕ → ℕ), (∀ n, f n < 10) →
          (∀ x : ZMod 10, tenWordT j x = (f x.val : ZMod 10)) →
          (∀ n : ℕ, n < 10 → ((n ≠ 0 ∧ n ≠ 5) ↔ (f n ≠ 0 ∧ f n ≠ j.val))) →
          ∀ x : ZMod 10, x ∈ evenActiveSet 5 ↔ tenWordT j x ≠ 0 ∧ tenWordT j x ≠ j := by
        intro j f hflt hf hiff x
        rw [mem_evenActive5_iff]
        have hz1 : tenWordT j x ≠ 0 ↔ f x.val ≠ 0 := by
          rw [ne_eq, ne_eq, zmod10_eq_iff_val, ZMod.val_zero, hf, zmod10_val_of_lt _ (hflt _)]
        have hz2 : tenWordT j x ≠ j ↔ f x.val ≠ j.val := by
          rw [ne_eq, ne_eq, zmod10_eq_iff_val, hf, zmod10_val_of_lt _ (hflt _)]
        rw [hz1, hz2]; exact hiff x.val x.val_lt
      intro j hj _
      have hj0 : j.val ≠ 0 := fun h => (Finset.mem_erase.mp hj).1 (ZMod.val_injective 10 (by simpa using h))
      have hjv : j.val < 10 := j.val_lt
      rw [← ZMod.natCast_zmod_val j]
      interval_cases h : j.val
      · exfalso; exact hj0 rfl
      · refine h1 _ (fun n => (twANat n + 1) % 10) (fun _ => Nat.mod_lt _ (by omega))
          (fun x => by
            rw [show ((1 : ℕ) : ZMod 10) = 1 by rfl, twT_eq_1, Equiv.Perm.mul_apply,
              Equiv.coe_addRight, tenWordPermA_val, show (-9 : ZMod 10) = 1 by decide]
            exact ZMod.val_injective 10 (by
              rw [ZMod.val_add, zmod10_val_of_lt _ (twANat_lt _),
                show (1 : ZMod 10).val = 1 from zmod10_val_of_lt 1 (by omega), ZMod.val_natCast,
                Nat.mod_mod]))
          (fun n hn => by
            rw [show ((1 : ℕ) : ZMod 10).val = 1 from zmod10_val_of_lt 1 (by omega)]
            interval_cases n <;> simp [twANat])
      · refine h1 _ (fun n => twANat (twANat n)) (fun _ => twANat_lt _)
          (fun x => by rw [show ((2 : ℕ) : ZMod 10) = 2 by rfl, twT_eq_2, twA_pow2])
          (fun n hn => by
            rw [show ((2 : ℕ) : ZMod 10).val = 2 from zmod10_val_of_lt 2 (by omega)]
            interval_cases n <;> simp [twANat])
      · refine h1 _ (fun n => twANat ((twANat n + 1) % 10)) (fun _ => twANat_lt _)
          (fun x => by
            rw [show ((3 : ℕ) : ZMod 10) = 3 by rfl, twT_eq_3, Equiv.Perm.mul_apply,
              Equiv.Perm.mul_apply, Equiv.coe_addRight, tenWordPermA_val, tenWordPermA_val,
              show (-9 : ZMod 10) = 1 by decide, ZMod.val_add, zmod10_val_of_lt _ (twANat_lt _),
              show (1 : ZMod 10).val = 1 from zmod10_val_of_lt 1 (by omega)])
          (fun n hn => by
            rw [show ((3 : ℕ) : ZMod 10).val = 3 from zmod10_val_of_lt 3 (by omega)]
            interval_cases n <;> simp [twANat])
      · refine h1 _ (fun n => twANat (twANat (twANat n))) (fun _ => twANat_lt _)
          (fun x => by rw [show ((4 : ℕ) : ZMod 10) = 4 by rfl, twT_eq_4, twA_pow3])
          (fun n hn => by
            rw [show ((4 : ℕ) : ZMod 10).val = 4 from zmod10_val_of_lt 4 (by omega)]
            interval_cases n <;> simp [twANat])
      · refine h1 _ (fun n => n % 10) (fun _ => Nat.mod_lt _ (by omega))
          (fun x => by
            rw [show ((5 : ℕ) : ZMod 10) = 5 by rfl, twT_eq_5]
            exact ZMod.val_injective 10 (by rw [ZMod.val_natCast]; simp [Nat.mod_eq_of_lt x.val_lt]))
          (fun n hn => by
            rw [show ((5 : ℕ) : ZMod 10).val = 5 from zmod10_val_of_lt 5 (by omega)]
            interval_cases n <;> simp)
      · refine h1 _ (fun n => twANat (twANat (twANat ((twANat n + 1) % 10)))) (fun _ => twANat_lt _)
          (fun x => by
            rw [show ((6 : ℕ) : ZMod 10) = 6 by rfl, twT_eq_6, Equiv.Perm.mul_apply,
              Equiv.Perm.mul_apply, Equiv.coe_addRight, twA_pow3, tenWordPermA_val,
              show (-9 : ZMod 10) = 1 by decide, ZMod.val_add, zmod10_val_of_lt _ (twANat_lt _),
              show (1 : ZMod 10).val = 1 from zmod10_val_of_lt 1 (by omega)])
          (fun n hn => by
            rw [show ((6 : ℕ) : ZMod 10).val = 6 from zmod10_val_of_lt 6 (by omega)]
            interval_cases n <;> simp [twANat])
      · refine h1 _ (fun n => twANat (twANat ((twANat n + 1) % 10))) (fun _ => twANat_lt _)
          (fun x => by
            rw [show ((7 : ℕ) : ZMod 10) = 7 by rfl, twT_eq_7, Equiv.Perm.mul_apply,
              Equiv.Perm.mul_apply, Equiv.coe_addRight, twA_pow2, tenWordPermA_val,
              show (-9 : ZMod 10) = 1 by decide, ZMod.val_add, zmod10_val_of_lt _ (twANat_lt _),
              show (1 : ZMod 10).val = 1 from zmod10_val_of_lt 1 (by omega)])
          (fun n hn => by
            rw [show ((7 : ℕ) : ZMod 10).val = 7 from zmod10_val_of_lt 7 (by omega)]
            interval_cases n <;> simp [twANat])
      · refine h1 _ (fun n => (twANat (twANat n) + 8) % 10) (fun _ => Nat.mod_lt _ (by omega))
          (fun x => by
            rw [show ((8 : ℕ) : ZMod 10) = 8 by rfl, twT_eq_8, Equiv.Perm.mul_apply,
              Equiv.coe_addRight, twA_pow2, show (-2 : ZMod 10) = 8 by decide]
            exact ZMod.val_injective 10 (by
              rw [ZMod.val_add, zmod10_val_of_lt _ (twANat_lt _),
                show (8 : ZMod 10).val = 8 from zmod10_val_of_lt 8 (by omega), ZMod.val_natCast,
                Nat.mod_mod]))
          (fun n hn => by
            rw [show ((8 : ℕ) : ZMod 10).val = 8 from zmod10_val_of_lt 8 (by omega)]
            interval_cases n <;> simp [twANat])
      · refine h1 _ twANat twANat_lt
          (fun x => by rw [show ((9 : ℕ) : ZMod 10) = 9 by rfl, twT_eq_9, tenWordPermA_val])
          (fun n hn => by
            rw [show ((9 : ℕ) : ZMod 10).val = 9 from zmod10_val_of_lt 9 (by omega)]
            interval_cases n <;> simp [twANat])
    have hmem_G : restrictActive π hπ_pres ∈ G_act := by
      refine even_omission_tree_gen 5 (by omega) tenWordPermA tenWordPermA_zero 4 (by omega)
        tenWordPermA_pow4 (fun _ => True) trivial (fun _ _ _ => trivial) (fun _ _ _ => trivial)
        tenWordT twT_eq_5 ht_map G_act ?_ ?_
        π hπ_pres ⟨w, hπ_word⟩
      · intro j hj _ hpres
        have hsub := tw_returns_in_subgroup.1 j hj
        refine ⟨⟨_, hsub⟩, ?_⟩
        ext x; rfl
      · intro j hj _ hpres
        have hsub := tw_returns_in_subgroup.2 j hj
        refine ⟨⟨_, hsub⟩, ?_⟩
        ext x; rfl
    refine ⟨τ, ?_, by simp [τ]⟩
    have hτ_eq : restrictActive π hπ_pres = τ := by
      ext x; simp [restrictActive, π]
    rwa [← hτ_eq]
  have hH_eq : (H : Set (Equiv.Perm (pIm (syntaxMorph twDec tenWordIdempWord)))) =
      maxSubgroupPermSet twDec (syntaxMorph twDec tenWordIdempWord) :=
    Set.Subset.antisymm hH_le hH_ge
  let iso : twSubgroup ≃* H :=
    (MulEquiv.ofBijective resHom.rangeRestrict ⟨fun g₁ g₂ h => hres_inj (congrArg Subtype.val h),
      resHom.rangeRestrict_surjective⟩).trans (hlift.subgroupMap G_act)
  have hcard_H : Fintype.card H = 32 := by
    rw [Fintype.card_congr iso.symm.toEquiv, twSubgroup_card]
  have hrank_H : HasMinGenCount H 3 := by
    refine ⟨?_, ?_⟩
    · obtain ⟨S, hScard, hScl⟩ := twSubgroup_minGenCount.1
      let Sf := S.attach.filter fun g => g.1 ∈ twSubgroup
      let S' : Finset (Equiv.Perm (pIm (syntaxMorph twDec tenWordIdempWord))) :=
        Sf.attach.image fun g => (iso ⟨g.1.1, (Finset.mem_filter.mp (show g.1 ∈ S.attach.filter (fun x => x.1 ∈ twSubgroup) from g.2)).2⟩).1
      refine ⟨S', ?_, ?_⟩
      · have hmem_all : ∀ g ∈ S, g ∈ twSubgroup := fun g hg => hScl ▸ Subgroup.subset_closure hg
        have hcard_f : Sf.card = S.card := by
          rw [show Sf = S.attach.filter fun g => g.1 ∈ twSubgroup from rfl,
            Finset.filter_true_of_mem (fun g _ => hmem_all g.1 g.2), Finset.card_attach]
        have hfIso_inj : Function.Injective (fun g : {x // x ∈ Sf} =>
            (iso ⟨g.1.1, (Finset.mem_filter.mp (show g.1 ∈ S.attach.filter (fun x => x.1 ∈ twSubgroup) from g.2)).2⟩).1) :=
          fun a b h => Subtype.ext (Subtype.ext (by
            have h1 := iso.injective (Subtype.ext h)
            exact congrArg (fun z : twSubgroup => z.1) h1))
        exact (Finset.card_image_of_injective Sf.attach hfIso_inj).trans
          (by rw [Finset.card_attach, hcard_f, hScard])
      · apply le_antisymm
        · apply (Subgroup.closure_le _).mpr
          intro y hy
          obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hy
          exact (iso _).2
        · intro y hy
          obtain ⟨x, hx⟩ := iso.surjective ⟨y, hy⟩
          have hx_cl : x.1 ∈ Subgroup.closure (S : Set (Equiv.Perm (ZMod 10))) := by
            rw [hScl]; exact x.2
          have hmap : ∀ z ∈ Subgroup.closure (S : Set (Equiv.Perm (ZMod 10))),
              ∀ hz : z ∈ twSubgroup, (iso ⟨z, hz⟩).1 ∈ Subgroup.closure (S' : Set _) := by
            intro z hz
            refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hz
            · intro a ha haz
              apply Subgroup.subset_closure
              exact Finset.mem_image.mpr
                ⟨⟨⟨a, ha⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, haz⟩⟩, Finset.mem_attach _ _, rfl⟩
            · intro _; change (iso 1).1 ∈ _; rw [map_one]; exact one_mem _
            · intro a b ha hb iha ihb hab
              have ha' : a ∈ twSubgroup := hScl ▸ ha
              have hb' : b ∈ twSubgroup := hScl ▸ hb
              have hmul : iso ⟨a * b, hab⟩ = iso ⟨a, ha'⟩ * iso ⟨b, hb'⟩ := map_mul iso ⟨a, ha'⟩ ⟨b, hb'⟩
              rw [hmul]; exact Subgroup.mul_mem _ (iha ha') (ihb hb')
            · intro a ha iha hainv
              have ha' : a ∈ twSubgroup := hScl ▸ ha
              have hinv : iso ⟨a⁻¹, hainv⟩ = (iso ⟨a, ha'⟩)⁻¹ := map_inv iso ⟨a, ha'⟩
              rw [hinv]; exact Subgroup.inv_mem _ (iha ha')
          have := hmap x.1 hx_cl x.2
          rwa [hx] at this
    · intro S hS
      let Sf := S.attach.filter fun y => y.1 ∈ H
      let S' : Finset (Equiv.Perm (ZMod 10)) :=
        Sf.attach.image fun y => (iso.symm ⟨y.1.1, (Finset.mem_filter.mp (show y.1 ∈ S.attach.filter (fun z => z.1 ∈ H) from y.2)).2⟩).1
      have hS'_cl : Subgroup.closure (S' : Set (Equiv.Perm (ZMod 10))) = twSubgroup := by
        apply le_antisymm
        · apply (Subgroup.closure_le _).mpr
          intro x hx
          obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
          exact (iso.symm _).2
        · intro x hx
          have hy_cl : (iso ⟨x, hx⟩).1 ∈ Subgroup.closure (S : Set _) := by
            rw [hS]; exact (iso ⟨x, hx⟩).2
          have hmap : ∀ z ∈ Subgroup.closure (S : Set _),
              ∀ hz : z ∈ H, (iso.symm ⟨z, hz⟩).1 ∈ Subgroup.closure (S' : Set _) := by
            intro z hz
            refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hz
            · intro a ha haz
              apply Subgroup.subset_closure
              exact Finset.mem_image.mpr
                ⟨⟨⟨a, ha⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, haz⟩⟩, Finset.mem_attach _ _, rfl⟩
            · intro _; change (iso.symm 1).1 ∈ _; rw [map_one]; exact one_mem _
            · intro a b ha hb iha ihb hab
              have ha' : a ∈ H := hS ▸ ha
              have hb' : b ∈ H := hS ▸ hb
              have hmul : iso.symm ⟨a * b, hab⟩ = iso.symm ⟨a, ha'⟩ * iso.symm ⟨b, hb'⟩ :=
                map_mul iso.symm ⟨a, ha'⟩ ⟨b, hb'⟩
              rw [hmul]; exact Subgroup.mul_mem _ (iha ha') (ihb hb')
            · intro a ha iha hainv
              have ha' : a ∈ H := hS ▸ ha
              have hinv : iso.symm ⟨a⁻¹, hainv⟩ = (iso.symm ⟨a, ha'⟩)⁻¹ :=
                map_inv iso.symm ⟨a, ha'⟩
              rw [hinv]; exact Subgroup.inv_mem _ (iha ha')
          have := hmap (iso ⟨x, hx⟩).1 hy_cl (iso ⟨x, hx⟩).2
          simpa using this
      calc 3 ≤ S'.card := twSubgroup_minGenCount.2 S' hS'_cl
        _ ≤ Sf.attach.card := Finset.card_image_le
        _ = Sf.card := Finset.card_attach
        _ ≤ S.attach.card := Finset.card_filter_le _ _
        _ = S.card := Finset.card_attach
  have htrans_H : IsTransitivePermSet (H : Set (Equiv.Perm (pIm (syntaxMorph twDec tenWordIdempWord)))) := by
    intro x y
    obtain ⟨x', rfl⟩ := eqI.surjective x
    obtain ⟨y', rfl⟩ := eqI.surjective y
    obtain ⟨g, hg, hxy⟩ := twSubgroup_transitive x'.1 y'.1 x'.2 y'.2
    refine ⟨hlift (resHom ⟨g, hg⟩), ⟨resHom ⟨g, hg⟩, ⟨⟨g, hg⟩, rfl⟩, rfl⟩, ?_⟩
    exact Subtype.ext (by simp [hlift, resHom, restrictActive, eqI, hxy])
  refine ⟨tenWordCode_card, tenWordCode_isBifixCode, ?_, by rw [tenWordCode_card]; norm_num, ?_⟩
  · exact ⟨ZMod 10 ⊕ Fin 8, inferInstance, twDec, syntaxMorph twDec tenWordIdempWord, H,
      htrim, he, hcard8, by omega, hH_eq, htrans_H, hrank_H⟩
  · exact ⟨ZMod 10 ⊕ Fin 8, inferInstance, twDec, syntaxMorph twDec tenWordIdempWord, H,
      htrim, he, hcard8, hH_eq, htrans_H, by convert hcard_H, hrank_H⟩

end FiniteGroupRankConjecture
