module

public import FullCyclesInPrefixCodes.Defs
public import FullCyclesInPrefixCodes.ThreeCycleGen
public import FullCyclesInPrefixCodes.LetterOrderBound
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.HasseDeriv
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.FieldTheory.Separable
public import Mathlib.FieldTheory.SplittingField.Construction
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.GroupTheory.Sylow

@[expose] public section

set_option autoImplicit false

/-!
# Degree four theorem (§8): no double cyclic factorization has only even permutations

Formalizes Sections 8.2–8.4:
1. The finite field `GF4` (a 1-field structure wrapping `Fin 4` so `GF4` and `Fin 4` instances
   never clash) and the exact sign test `g.sign = 1 ↔ ∑ x, x * g(x) = 0`.
2. Every transitive subgroup of `Perm (Fin 4)` without a 4-cycle lies in `alternatingGroup (Fin 4)`.
3. Over any field of characteristic 2, polynomial dilation `X ↦ X^k` (for odd `k ≡ 1 [MOD h]`)
   in one factor preserves `f * g ≡ 0` and `f * g ≡ J` modulo `X^m - 1`, where `m = h * 2^n`,
   `h` odd.
4. Binary digit lemma for a cyclic factorization `A ⊕ B = ZMod m` over `ZMod 2`.
5. Divisibility `2^{popcount(μ)} ∣ |A|`.
6. Two unoccupied binary positions `ℓ < L < n` changing every partner, and the dilation
   `k = 1 + h * 2^{L - ℓ}` producing a single transposition — contradiction!
-/

namespace FullCyclesInPrefixCodes

open Equiv Equiv.Perm
open scoped Polynomial

/-! ### Part 1: Concrete `GF(4)` and the degree-4 sign test (§8.2) -/

/-- The 4-element field `GF(4)` (`0 = 0`, `1 = 1`, `2 = w`, `3 = w + 1 = w^2`). -/
@[ext]
structure GF4 where
  val : Fin 4
  deriving DecidableEq

instance : Fintype GF4 := Fintype.ofEquiv (Fin 4)
  { toFun := GF4.mk
    invFun := GF4.val
    left_inv := fun _ => rfl
    right_inv := fun ⟨_⟩ => rfl }

namespace GF4

def zero : GF4 := ⟨0⟩
def one : GF4 := ⟨1⟩
def w : GF4 := ⟨2⟩
def w2 : GF4 := ⟨3⟩

def add (x y : GF4) : GF4 :=
  match x.val.val, y.val.val with
  | 0, _b => ⟨y.val⟩ | _a, 0 => ⟨x.val⟩
  | 1, 1 => zero | 1, 2 => w2 | 1, 3 => w
  | 2, 1 => w2 | 2, 2 => zero | 2, 3 => one
  | 3, 1 => w | 3, 2 => one | 3, 3 => zero
  | _, _ => zero

def mul (x y : GF4) : GF4 :=
  match x.val.val, y.val.val with
  | 0, _ => zero | _, 0 => zero
  | 1, _ => y
  | _, 1 => x
  | 2, 2 => w2 | 2, 3 => one
  | 3, 2 => one | 3, 3 => w
  | _, _ => zero

def inv (x : GF4) : GF4 :=
  match x.val.val with
  | 1 => one | 2 => w2 | 3 => w | _ => zero

instance : Zero GF4 := ⟨zero⟩
instance : One GF4 := ⟨one⟩
instance : Add GF4 := ⟨add⟩
instance : Neg GF4 := ⟨id⟩
instance : Sub GF4 := ⟨add⟩
instance : Mul GF4 := ⟨mul⟩
instance : Inv GF4 := ⟨inv⟩

instance : Field GF4 where
  add_assoc := by decide
  zero_add := by decide
  add_zero := by decide
  add_comm := by decide
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel := by decide
  sub_eq_add_neg := by decide
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  left_distrib := by decide
  right_distrib := by decide
  zero_mul := by decide
  mul_zero := by decide
  mul_comm := by decide
  exists_pair_ne := ⟨0, 1, by decide⟩
  mul_inv_cancel := by decide
  inv_zero := by decide
  qsmul := _
  nnqsmul := _

instance : CharP GF4 2 where
  cast_eq_zero_iff n := by
    have h2 : ((2 : ℕ) : GF4) = 0 := by decide
    constructor
    · intro h
      have hmod : (n : GF4) = ((n % 2 : ℕ) : GF4) := by
        conv_lhs => rw [← Nat.div_add_mod n 2]
        rw [Nat.cast_add, Nat.cast_mul, h2, zero_mul, zero_add]
      rw [hmod] at h
      rcases Nat.mod_two_eq_zero_or_one n with hn | hn
      · exact Nat.dvd_of_mod_eq_zero hn
      · rw [hn, Nat.cast_one] at h
        exact absurd h one_ne_zero
    · rintro ⟨k, rfl⟩
      rw [Nat.cast_mul, h2, zero_mul]

/-- The bijection `Fin 4 ≃ GF4`. -/
def ofFin4 : Fin 4 ≃ GF4 where
  toFun := GF4.mk
  invFun := GF4.val
  left_inv := fun _ => rfl
  right_inv := fun ⟨_⟩ => rfl

/-- The canonical ring homomorphism `ZMod 2 →+* GF4`. -/
def fromZMod2 : ZMod 2 →+* GF4 := ZMod.castHom (dvd_refl 2) GF4

theorem add_self_gf4 (x : GF4) : x + x = 0 := by decide +revert
theorem frob_inv (x : GF4) : (x ^ 2) ^ 2 = x := by decide +revert

end GF4

/-- Over `GF(4)`, `∑ x, x = 0`, `∑ x, x^2 = 0`, and `∑ x, x^3 = 1`. -/
theorem gf4_power_sums :
    (∑ x : GF4, x) = 0 ∧
    (∑ x : GF4, x ^ 2) = 0 ∧
    (∑ x : GF4, x ^ 3) = 1 := by
  decide

/-- Every permutation of `GF(4)` is even iff it has the form `x ↦ a * x + b` (`a ≠ 0`),
equivalently iff `∑ x : GF4, x * g x = 0`. -/
theorem perm_gf4_sign_eq_one_iff_sum (g : Perm GF4) :
    Perm.sign g = 1 ↔ (∑ x : GF4, x * g x) = 0 := by
  let aff (a b x : GF4) : GF4 := a * x + b
  let sqaff (a b x : GF4) : GF4 := a * x ^ 2 + b
  have hsum_aff : ∀ a b : GF4, ∑ x : GF4, x * aff a b x = 0 := by decide
  have hsum_sqaff : ∀ a b : GF4, a ≠ 0 → ∑ x : GF4, x * sqaff a b x ≠ 0 := by decide
  have hall : ∀ x : GF4, x = GF4.zero ∨ x = GF4.one ∨ x = GF4.w ∨ x = GF4.w2 := by decide
  have hclass :
      (∃ a b : GF4, a ≠ 0 ∧ ∀ x : GF4, g x = aff a b x) ∨
      (∃ a b : GF4, a ≠ 0 ∧ ∀ x : GF4, g x = sqaff a b x) := by
    let b : GF4 := g GF4.zero
    let a : GF4 := g GF4.one - b
    have ha : a ≠ 0 := fun h0 =>
      (by decide : GF4.one ≠ GF4.zero) (g.injective (sub_eq_zero.mp h0))
    let c : GF4 := a⁻¹ * (g GF4.w - b)
    have hc0 : c ≠ 0 := fun h0 => by
      have h1 : g GF4.w - b = 0 := by
        have := congrArg (a * ·) h0
        simpa [c, mul_inv_cancel_left₀ ha] using this
      exact (by decide : GF4.w ≠ GF4.zero) (g.injective (sub_eq_zero.mp h1))
    have hc1 : c ≠ 1 := fun h1 => by
      have h2 : g GF4.w - b = a := by
        have := congrArg (a * ·) h1
        simpa [c, mul_inv_cancel_left₀ ha] using this
      have h3 : g GF4.w = g GF4.one := by
        calc g GF4.w = (g GF4.w - b) + b := by abel
          _ = a + b := by rw [h2]
          _ = g GF4.one := by dsimp [a]; abel
      exact (by decide : GF4.w ≠ GF4.one) (g.injective h3)
    have hc23 : c = GF4.w ∨ c = GF4.w2 := by
      rcases hall c with h | h | h | h
      · exact absurd h hc0
      · exact absurd h hc1
      · exact Or.inl h
      · exact Or.inr h
    have hg3_unique : ∀ y : GF4, y ≠ g GF4.zero → y ≠ g GF4.one → y ≠ g GF4.w → y = g GF4.w2 := by
      intro y h0 h1 h2
      rcases hall (g.symm y) with h | h | h | h
      · exact absurd (by rw [← h, g.apply_symm_apply]) h0
      · exact absurd (by rw [← h, g.apply_symm_apply]) h1
      · exact absurd (by rw [← h, g.apply_symm_apply]) h2
      · rw [← h, g.apply_symm_apply]
    rcases hc23 with hcw | hcw2
    · left
      refine ⟨a, b, ha, fun x => ?_⟩
      have hgw : g GF4.w = aff a b GF4.w := by
        have : g GF4.w - b = a * GF4.w := by
          have := congrArg (a * ·) hcw
          simpa [c, mul_inv_cancel_left₀ ha] using this
        dsimp [aff]; calc g GF4.w = (g GF4.w - b) + b := by abel
          _ = a * GF4.w + b := by rw [this]
      rcases hall x with rfl | rfl | rfl | rfl
      · change g GF4.zero = a * 0 + b; simp [b]
      · change g GF4.one = a * 1 + b; simp [a, b]
      · exact hgw
      · symm; apply hg3_unique
        · intro h
          have : a * GF4.w2 = 0 := by
            have := congrArg (· - b) h
            dsimp [aff, b] at this; simpa using this
          exact (mul_ne_zero ha (by decide : GF4.w2 ≠ 0)) this
        · intro h
          have h1eq : a * GF4.w2 = a * 1 := by
            have := congrArg (· - b) h
            dsimp [aff] at this
            rw [mul_one]
            calc a * GF4.w2 = (a * GF4.w2 + b) - b := by abel
              _ = g GF4.one - b := by rw [this]
              _ = a := rfl
          exact (by decide : GF4.w2 ≠ 1) (mul_left_cancel₀ ha h1eq)
        · intro h
          have hweq : a * GF4.w2 = a * GF4.w := by
            have := congrArg (· - b) h; dsimp [aff] at this; rw [hgw] at this
            dsimp [aff] at this; simpa using this
          exact (by decide : GF4.w2 ≠ GF4.w) (mul_left_cancel₀ ha hweq)
    · right
      refine ⟨a, b, ha, fun x => ?_⟩
      have hgw : g GF4.w = sqaff a b GF4.w := by
        have : g GF4.w - b = a * GF4.w2 := by
          have := congrArg (a * ·) hcw2
          simpa [c, mul_inv_cancel_left₀ ha] using this
        dsimp [sqaff]
        rw [show GF4.w ^ 2 = GF4.w2 by decide]
        calc g GF4.w = (g GF4.w - b) + b := by abel
          _ = a * GF4.w2 + b := by rw [this]
      rcases hall x with rfl | rfl | rfl | rfl
      · change g GF4.zero = a * 0 ^ 2 + b; simp [b]
      · change g GF4.one = a * 1 ^ 2 + b; simp [a, b]
      · exact hgw
      · symm; apply hg3_unique
        · intro h
          have : a * GF4.w2 ^ 2 = 0 := by
            have := congrArg (· - b) h
            dsimp [sqaff, b] at this; simpa using this
          exact (mul_ne_zero ha (by decide : GF4.w2 ^ 2 ≠ 0)) this
        · intro h
          have h1eq : a * GF4.w2 ^ 2 = a * 1 := by
            have := congrArg (· - b) h
            dsimp [sqaff] at this
            rw [mul_one]
            calc a * GF4.w2 ^ 2 = (a * GF4.w2 ^ 2 + b) - b := by abel
              _ = g GF4.one - b := by rw [this]
              _ = a := rfl
          exact (by decide : GF4.w2 ^ 2 ≠ 1) (mul_left_cancel₀ ha h1eq)
        · intro h
          have hweq : a * GF4.w2 ^ 2 = a * GF4.w ^ 2 := by
            have := congrArg (· - b) h; dsimp [sqaff] at this; rw [hgw] at this
            dsimp [sqaff] at this; simpa using this
          exact (by decide : GF4.w2 ^ 2 ≠ GF4.w ^ 2) (mul_left_cancel₀ ha hweq)
  have haff_even : ∀ (f : Perm GF4) (a b : GF4), a ≠ 0 →
      (∀ x : GF4, f x = aff a b x) → Perm.sign f = 1 := by
    intro f a b ha hf
    let t : Perm GF4 :=
      { toFun := fun x => x + b
        invFun := fun x => x + b
        left_inv := fun x => by dsimp; rw [add_assoc, GF4.add_self_gf4, add_zero]
        right_inv := fun x => by dsimp; rw [add_assoc, GF4.add_self_gf4, add_zero] }
    let s : Perm GF4 :=
      { toFun := fun x => a * x
        invFun := fun x => a⁻¹ * x
        left_inv := fun x => by dsimp; rw [← mul_assoc, inv_mul_cancel₀ ha, one_mul]
        right_inv := fun x => by dsimp; rw [← mul_assoc, mul_inv_cancel₀ ha, one_mul] }
    have hts : f = t * s := by
      ext x; rw [hf x, Perm.mul_apply]; rfl
    have ht_even : Perm.sign t = 1 := by
      rcases hall b with hb | hb | hb | hb
      · have : t = 1 := Equiv.ext fun x => by change x + b = x; rw [hb]; exact add_zero x
        rw [this, map_one]
      · have : t = Equiv.swap GF4.zero GF4.one * Equiv.swap GF4.w GF4.w2 := by
          ext x; simp only [t, Equiv.coe_fn_mk, hb]; revert x; decide
        rw [this, map_mul, Perm.sign_swap (by decide), Perm.sign_swap (by decide)]; decide
      · have : t = Equiv.swap GF4.zero GF4.w * Equiv.swap GF4.one GF4.w2 := by
          ext x; simp only [t, Equiv.coe_fn_mk, hb]; revert x; decide
        rw [this, map_mul, Perm.sign_swap (by decide), Perm.sign_swap (by decide)]; decide
      · have : t = Equiv.swap GF4.zero GF4.w2 * Equiv.swap GF4.one GF4.w := by
          ext x; simp only [t, Equiv.coe_fn_mk, hb]; revert x; decide
        rw [this, map_mul, Perm.sign_swap (by decide), Perm.sign_swap (by decide)]; decide
    have hs_even : Perm.sign s = 1 := by
      rcases hall a with ha0 | ha1 | haw | haw2
      · exact absurd ha0 ha
      · have : s = 1 := Equiv.ext fun x => by change a * x = x; rw [ha1]; exact one_mul x
        rw [this, map_one]
      · have : s = Equiv.swap GF4.one GF4.w * Equiv.swap GF4.w GF4.w2 := by
          ext x; simp only [s, Equiv.coe_fn_mk, haw]; revert x; decide
        rw [this, map_mul, Perm.sign_swap (by decide), Perm.sign_swap (by decide)]; decide
      · have : s = Equiv.swap GF4.one GF4.w2 * Equiv.swap GF4.w2 GF4.w := by
          ext x; simp only [s, Equiv.coe_fn_mk, haw2]; revert x; decide
        rw [this, map_mul, Perm.sign_swap (by decide), Perm.sign_swap (by decide)]; decide
    rw [hts, map_mul, ht_even, hs_even, mul_one]
  let frob : Perm GF4 := Equiv.swap GF4.w GF4.w2
  have hfrob_odd : Perm.sign frob = -1 := Perm.sign_swap (by decide : GF4.w ≠ GF4.w2)
  have hfrob_sq : ∀ x : GF4, frob x = x ^ 2 := by decide
  rcases hclass with ⟨a, b, ha, hg⟩ | ⟨a, b, ha, hg⟩
  · have hsign : Perm.sign g = 1 := haff_even g a b ha hg
    have hsum : ∑ x : GF4, x * g x = 0 := by simpa [hg] using hsum_aff a b
    simp [hsign, hsum]
  · have hsign_neg : Perm.sign g = -1 := by
      have heven : Perm.sign (g * frob) = 1 :=
        haff_even (g * frob) a b ha fun x => by
          rw [Perm.mul_apply, hg, hfrob_sq]
          dsimp [aff, sqaff]
          rw [GF4.frob_inv]
      have hmul : Perm.sign g * (-1) = 1 := by rw [← hfrob_odd, ← map_mul, heven]
      have hsq1 : (-1 : ℤˣ) * (-1 : ℤˣ) = 1 := by decide
      calc Perm.sign g = Perm.sign g * ((-1) * (-1)) := by rw [hsq1, mul_one]
        _ = (Perm.sign g * (-1)) * (-1) := (mul_assoc _ _ _).symm
        _ = -1 := by rw [hmul, one_mul]
    have hsum_ne : ∑ x : GF4, x * g x ≠ 0 := by simpa [hg] using hsum_sqaff a b ha
    simp [hsign_neg, hsum_ne]

/-! ### Part 2: Dilation preserves `0` and `J` modulo `X^m - 1` (§8.3) -/

/-- The polynomial `J_m = 1 + X + ... + X^{m-1}` over a commutative ring `R`. -/
noncomputable def polyJ (R : Type*) [CommSemiring R] (m : ℕ) : Polynomial R :=
  ∑ i ∈ Finset.range m, Polynomial.X ^ i

theorem polyJ_mul_X_sub_one (R : Type*) [CommRing R] (m : ℕ) :
    polyJ R m * (Polynomial.X - 1) = Polynomial.X ^ m - 1 := by
  unfold polyJ
  exact geom_sum_mul Polynomial.X m

theorem X_pow_mul_two_pow_sub_one {K : Type*} [Field K] [CharP K 2] (h n : ℕ) :
    (Polynomial.X : Polynomial K) ^ (h * 2 ^ n) - 1 =
      (Polynomial.X ^ h - 1) ^ (2 ^ n) := by
  have h2 : (2 : Polynomial K) = 0 := by
    rw [show (2 : Polynomial K) = ((2 : ℕ) : Polynomial K) by norm_num,
      show ((2 : ℕ) : Polynomial K) = Polynomial.C ((2 : ℕ) : K) by rw [Polynomial.C_eq_natCast],
      CharP.cast_eq_zero K 2, map_zero]
  have hpow2 : ∀ (p q : Polynomial K), (p - q) ^ 2 = p ^ 2 - q ^ 2 := fun p q => by
    calc (p - q) ^ 2 = p ^ 2 - 2 * (p * q) + q ^ 2 := by ring
      _ = p ^ 2 + q ^ 2 := by rw [h2, zero_mul, sub_zero]
      _ = p ^ 2 - q ^ 2 := by rw [sub_eq_add_neg, CharTwo.neg_eq]
  induction n with
  | zero => simp
  | succ n ih =>
    calc (Polynomial.X : Polynomial K) ^ (h * 2 ^ (n + 1)) - 1
        = ((Polynomial.X : Polynomial K) ^ (h * 2 ^ n)) ^ 2 - 1 ^ 2 := by
            rw [pow_succ, ← mul_assoc, pow_mul, one_pow]
      _ = ((Polynomial.X : Polynomial K) ^ (h * 2 ^ n) - 1) ^ 2 := (hpow2 _ _).symm
      _ = ((Polynomial.X ^ h - 1) ^ (2 ^ n)) ^ 2 := by rw [ih]
      _ = (Polynomial.X ^ h - 1) ^ (2 ^ (n + 1)) := by rw [← pow_mul, pow_succ]

theorem X_pow_odd_sub_one_separable {K : Type*} [Field K] [CharP K 2] {h : ℕ} (hh : Odd h) :
    (Polynomial.X ^ h - 1 : Polynomial K).Separable := by
  have hhpos : 1 ≤ h := by rcases hh with ⟨r, rfl⟩; omega
  have hderiv : Polynomial.derivative (Polynomial.X ^ h - 1 : Polynomial K) =
      Polynomial.X ^ (h - 1) := by
    rw [Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_one, sub_zero]
    have hh1 : (h : K) = 1 := by
      rcases hh with ⟨r, rfl⟩
      push_cast
      rw [show (2 : K) = 0 from by exact_mod_cast CharP.cast_eq_zero K 2, zero_mul, zero_add]
    rw [hh1, Polynomial.C_1, one_mul]
  rw [Polynomial.Separable, hderiv]
  refine ⟨-1, Polynomial.X, ?_⟩
  have hmul : Polynomial.X * (Polynomial.X : Polynomial K) ^ (h - 1) = Polynomial.X ^ h := by
    rw [← pow_succ', show h - 1 + 1 = h by omega]
  rw [hmul]
  ring

theorem X_pow_k_sub_alpha {K : Type*} [Field K] [CharP K 2] {h k : ℕ} {α : K}
    (hh : Odd h) (hα : α ^ h = 1) (hk_odd : Odd k) (hk_mod : k ≡ 1 [MOD h]) :
    ∃ u : Polynomial K, Polynomial.X ^ k - Polynomial.C α =
      (Polynomial.X - Polynomial.C α) * u ∧ u.eval α = 1 := by
  have hhpos : 0 < h := by rcases hh with ⟨r, rfl⟩; omega
  have hkpos : 1 ≤ k := by rcases hk_odd with ⟨r, rfl⟩; omega
  have hk_pow : α ^ k = α := by
    have hk_eq : k = h * (k / h) + k % h := (Nat.div_add_mod k h).symm
    by_cases h1 : h = 1
    · subst h1; have hα1 : α = 1 := by simpa using hα
      rw [hα1, one_pow]
    · have hrem : k % h = 1 := by
        have hmod : k % h = 1 % h := hk_mod
        rwa [Nat.mod_eq_of_lt (by omega : 1 < h)] at hmod
      rw [hk_eq, hrem, pow_add, pow_mul, hα, one_pow, one_mul, pow_one]
  have hdvd : (Polynomial.X - Polynomial.C α) ∣ (Polynomial.X ^ k - Polynomial.C α) := by
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, hk_pow, sub_self]
  obtain ⟨u, hu⟩ := hdvd
  refine ⟨u, hu, ?_⟩
  have hderiv := congrArg Polynomial.derivative hu
  rw [Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_C, sub_zero,
    Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
    Polynomial.derivative_C, sub_zero, one_mul] at hderiv
  have hev := congrArg (Polynomial.eval α) hderiv
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_add, Polynomial.eval_sub, sub_self, zero_mul, add_zero] at hev
  have hk1 : (k : K) = 1 := by
    rcases hk_odd with ⟨r, rfl⟩
    push_cast
    rw [show (2 : K) = 0 from by exact_mod_cast CharP.cast_eq_zero K 2, zero_mul, zero_add]
  have hα_ne : α ≠ 0 := fun h0 => by
    rw [h0, zero_pow hhpos.ne'] at hα; exact zero_ne_one hα
  have hαk1 : α ^ (k - 1) = 1 := by
    have : α * α ^ (k - 1) = α * 1 := by
      rw [← pow_succ', show k - 1 + 1 = k by omega, hk_pow, mul_one]
    exact mul_left_cancel₀ hα_ne this
  rw [hk1, hαk1, mul_one] at hev
  exact hev.symm

theorem comp_X_pow_preserves_leading {K : Type*} [Field K] [CharP K 2]
    {h k : ℕ} {α : K} (hh : Odd h) (hα : α ^ h = 1) (hk_odd : Odd k) (hk_mod : k ≡ 1 [MOD h])
    (f : Polynomial K) (r : ℕ) (q : Polynomial K)
    (hf : f = (Polynomial.X - Polynomial.C α) ^ r * q) :
    ∃ q' : Polynomial K,
      f.comp (Polynomial.X ^ k) = (Polynomial.X - Polynomial.C α) ^ r * q' ∧
      q'.eval α = q.eval α := by
  obtain ⟨u, hu, hu1⟩ := X_pow_k_sub_alpha hh hα hk_odd hk_mod
  refine ⟨u ^ r * q.comp (Polynomial.X ^ k), ?_, ?_⟩
  · rw [hf, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.sub_comp,
      Polynomial.X_comp, Polynomial.C_comp, hu, mul_pow]
    ring
  · rw [Polynomial.eval_mul, Polynomial.eval_pow, hu1, one_pow, one_mul,
      Polynomial.eval_comp, Polynomial.eval_pow, Polynomial.eval_X]
    have hαk : α ^ k = α := by
      have := congrArg (Polynomial.eval α) hu
      simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_C, Polynomial.eval_mul, sub_self, zero_mul] at this
      exact sub_eq_zero.mp this
    rw [hαk]

/-! ### Part 3: Transitive subgroup of `Perm (Fin 4)` without a 4-cycle lies in `Alt_4` (§8.2) -/

/-- A permutation of `Fin 4` is a 4-cycle if `σ 3 ≠ 3`, `σ (σ 3) ≠ 3`, `σ (σ (σ 3)) ≠ 3`. -/
private theorem is_full_cycle_fin4 {G : Subgroup (Perm (Fin 4))} {g : Perm (Fin 4)}
    (hg : g ∈ G) (a : Fin 4) (h1 : g a ≠ a) (h2 : (g ^ 2) a ≠ a) (h3 : (g ^ 3) a ≠ a) :
    HasFullCycle G := by
  have hpow2 : (g ^ 2) a = g (g a) := by rw [pow_two, Perm.mul_apply]
  have hpow3 : (g ^ 3) a = g ((g ^ 2) a) := by rw [pow_succ', Perm.mul_apply]
  have hcyc : ∀ x : Fin 4, x = a ∨ x = g a ∨ x = (g ^ 2) a ∨ x = (g ^ 3) a := by
    intro x
    let S : Finset (Fin 4) := {a, g a, (g ^ 2) a, (g ^ 3) a}
    have h12 : g a ≠ (g ^ 2) a := fun h => h1 (g.injective (by rw [hpow2] at h; exact h.symm))
    have h13 : g a ≠ (g ^ 3) a := fun h => h2 (g.injective (by rw [hpow3] at h; exact h.symm))
    have h23 : (g ^ 2) a ≠ (g ^ 3) a := fun h =>
      h1 (g.injective (g.injective (by rw [hpow3, hpow2] at h; exact h.symm)))
    have hcard : S.card = 4 := by
      simp [S, h1.symm, h2.symm, h3.symm, h12, h13, h23]
    have huniv : S = Finset.univ := Finset.eq_univ_of_card S (hcard.trans (Fintype.card_fin 4).symm)
    have : x ∈ S := huniv ▸ Finset.mem_univ x
    simpa [S] using this
  have h4 : (g ^ 4) a = a := by
    have hpow4 : (g ^ 4) a = g ((g ^ 3) a) := by
      change (g ^ (1 + 3)) a = g ((g ^ 3) a)
      rw [pow_add, pow_one, Perm.mul_apply]
    rcases hcyc ((g ^ 4) a) with h | h | h | h
    · exact h
    · exact absurd (g.injective (h.trans (by rfl) |> fun he => by rwa [hpow4] at he)) h3
    · exact absurd (g.injective (g.injective (by
        have he : g ((g ^ 3) a) = g (g a) := by rw [← hpow4, h, hpow2]
        exact he))) h2
    · exact absurd (g.injective (g.injective (g.injective (by
        have he : g (g (g (g a))) = g (g (g a)) := by
          rw [← hpow2, ← hpow3, ← hpow4, h, hpow3, hpow2]
        exact he)))) h1
  have hstep : ∀ i j : ℕ, (g ^ j) ((g ^ i) a) = (g ^ (j + i)) a := fun i j => by
    rw [← Perm.mul_apply, ← pow_add]
  have hmod4 : ∀ n : ℕ, (g ^ (n + 4)) a = (g ^ n) a := fun n => by
    rw [pow_add, Perm.mul_apply, h4]
  refine ⟨g, hg, fun x y => ?_⟩
  rcases hcyc x with rfl | rfl | rfl | rfl <;> rcases hcyc y with rfl | rfl | rfl | rfl
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩
  · exact ⟨2, by simp⟩
  · exact ⟨3, by simp⟩
  · exact ⟨3, by rw [← Perm.mul_apply, ← pow_succ, h4]⟩
  · exact ⟨0, by simp⟩
  · exact ⟨1, by rw [← Perm.mul_apply, ← pow_succ]⟩
  · exact ⟨2, by rw [← Perm.mul_apply, ← pow_succ]⟩
  · exact ⟨2, by rw [hstep]; exact h4⟩
  · exact ⟨3, by rw [hstep]; exact (hmod4 1).trans (by rw [pow_one])⟩
  · exact ⟨0, by simp⟩
  · exact ⟨1, by rw [hstep]⟩
  · exact ⟨1, by rw [hstep]; exact h4⟩
  · exact ⟨2, by rw [hstep]; exact (hmod4 1).trans (by rw [pow_one])⟩
  · exact ⟨3, by rw [hstep]; exact hmod4 2⟩
  · exact ⟨0, by simp⟩

/-- Helper: deduce the 4th value of a permutation of `Fin 4` from the other three. -/
private theorem fin4_fourth_val (h : Perm (Fin 4)) (i₀ i₁ i₂ i₃ : Fin 4)
    (v₀ v₁ v₂ v₃ : Fin 4)
    (hd : ({v₀, v₁, v₂, v₃} : Finset (Fin 4)).card = 4)
    (h0 : h i₀ = v₀) (h1 : h i₁ = v₁) (h2 : h i₂ = v₂)
    (h30 : i₃ ≠ i₀) (h31 : i₃ ≠ i₁) (h32 : i₃ ≠ i₂) :
    h i₃ = v₃ := by
  have hm : h i₃ ∈ ({v₀, v₁, v₂, v₃} : Finset (Fin 4)) :=
    Finset.eq_univ_of_card _ (hd.trans (Fintype.card_fin 4).symm) ▸ Finset.mem_univ _
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with he | he | he | he
  · exact absurd (h.injective (he.trans h0.symm)) h30
  · exact absurd (h.injective (he.trans h1.symm)) h31
  · exact absurd (h.injective (he.trans h2.symm)) h32
  · exact he

/-- Helper: sign of a 3-cycle on distinct points is `1`. -/
private theorem sign_c3_eq_one {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {x y z : Ω}
    (hxy : x ≠ y) (hyz : y ≠ z) : Perm.sign (c3 x y z) = 1 := by
  change Perm.sign (Equiv.swap x y * Equiv.swap y z) = 1
  rw [map_mul, Perm.sign_swap hxy, Perm.sign_swap hyz]; decide

/-- Every transitive subgroup of `Perm (Fin 4)` without a 4-cycle lies in `alternatingGroup (Fin 4)`. -/
theorem no_four_cycle_le_alternating {G : Subgroup (Perm (Fin 4))}
    (htrans : IsTransitivePerm G) (hno : ¬ HasFullCycle G) :
    G ≤ alternatingGroup (Fin 4) := by
  intro g hg
  rw [mem_alternatingGroup]
  by_contra hne
  have hodd : Perm.sign g = -1 := by
    rcases Int.units_eq_one_or (Perm.sign g) with h | h
    · exact absurd h hne
    · exact h
  -- First show `G` cannot contain any transposition (by conjugating to `swap 0 1`).
  have hno_swap : ∀ a b : Fin 4, a ≠ b → Equiv.swap a b ∉ G := by
    intro a b hab hsw
    have hcard_rem : (Finset.univ \ ({a, b} : Finset (Fin 4))).card = 2 := by
      rw [Finset.card_sdiff]
      · simp [hab]
    obtain ⟨c, d, hcd, hrem_eq⟩ := Finset.card_eq_two.mp hcard_rem
    have hca : c ≠ a := fun h => by
      have := hrem_eq ▸ Finset.mem_insert_self c {d}; simp [h] at this
    have hcb : c ≠ b := fun h => by
      have := hrem_eq ▸ Finset.mem_insert_self c {d}; simp [h] at this
    have hda : d ≠ a := fun h => by
      have := hrem_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self d); simp [h] at this
    have hdb : d ≠ b := fun h => by
      have := hrem_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self d); simp [h] at this
    let φ : Fin 4 ≃ Fin 4 :=
      Equiv.ofBijective (fun i => match i.val with | 0 => a | 1 => b | 2 => c | _ => d)
        (Finite.injective_iff_bijective.mp fun i j hij => by
          fin_cases i <;> fin_cases j <;> simp_all)
    have hφ0 : φ 0 = a := rfl
    have hφ1 : φ 1 = b := rfl
    have hφ2 : φ 2 = c := rfl
    have hφ3 : φ 3 = d := rfl
    let G' : Subgroup (Perm (Fin 4)) := G.map (Equiv.permCongrHom φ.symm)
    have htrans' : IsTransitivePerm G' := fun x y => by
      obtain ⟨u, hu, huy⟩ := htrans (φ x) (φ y)
      exact ⟨φ.symm.permCongr u, ⟨u, hu, rfl⟩, by simp [huy]⟩
    have hno' : ¬ HasFullCycle G' := fun ⟨_, ⟨u, hu, rfl⟩, hcyc⟩ =>
      hno ⟨u, hu, fun x y => by
        obtain ⟨n, hn⟩ := hcyc (φ.symm x) (φ.symm y)
        refine ⟨n, ?_⟩
        have hpow : (φ.symm.permCongr u ^ n) = φ.symm.permCongr (u ^ n) :=
          (map_pow (Equiv.permCongrHom φ.symm) u n).symm
        change ((Equiv.permCongrHom φ.symm u) ^ n) (φ.symm x) = φ.symm y at hn
        rw [← map_pow] at hn
        have hn' : φ.symm.permCongr (u ^ n) (φ.symm x) = φ.symm y := hn
        have := congrArg φ hn'
        simpa [Equiv.permCongr_apply] using this⟩
    have h01' : Equiv.swap (0 : Fin 4) 1 ∈ G' := by
      refine ⟨Equiv.swap a b, hsw, ?_⟩
      ext i
      have : (φ.symm.permCongr (Equiv.swap a b)) i = Equiv.swap (0 : Fin 4) 1 i := by
        apply φ.injective
        change φ (φ.symm (Equiv.swap a b (φ i))) = φ (Equiv.swap (0 : Fin 4) 1 i)
        rw [Equiv.apply_symm_apply]
        fin_cases i
        · simp [hφ0, hφ1]
        · simp [hφ0, hφ1]
        · change Equiv.swap a b (φ 2) = φ (Equiv.swap 0 1 2)
          rw [hφ2, Equiv.swap_apply_of_ne_of_ne hca hcb, Equiv.swap_apply_of_ne_of_ne (by decide) (by decide), hφ2]
        · change Equiv.swap a b (φ 3) = φ (Equiv.swap 0 1 3)
          rw [hφ3, Equiv.swap_apply_of_ne_of_ne hda hdb, Equiv.swap_apply_of_ne_of_ne (by decide) (by decide), hφ3]
      exact congrArg Fin.val this
    have hs3_case : (Equiv.swap (0 : Fin 4) 2 ∈ G' ∧ Equiv.swap (1 : Fin 4) 2 ∈ G') → False := by
      rintro ⟨h02, h12⟩
      obtain ⟨k, hk, hk0⟩ := htrans' 0 3
      have hS3_mem : ∀ π : Perm (Fin 4), π 3 = 3 → π ∈ G' := fun π hπ3 => by
        have h0 : π 0 ≠ 3 := fun h => absurd (π.injective (h.trans hπ3.symm)) (by decide)
        have h1 : π 1 ≠ 3 := fun h => absurd (π.injective (h.trans hπ3.symm)) (by decide)
        have h2 : π 2 ≠ 3 := fun h => absurd (π.injective (h.trans hπ3.symm)) (by decide)
        have h01 : π 0 ≠ π 1 := fun h => absurd (π.injective h) (by decide)
        have h02' : π 0 ≠ π 2 := fun h => absurd (π.injective h) (by decide)
        have h12' : π 1 ≠ π 2 := fun h => absurd (π.injective h) (by decide)
        have h3_cases : (π 0 = 0 ∧ π 1 = 1 ∧ π 2 = 2) ∨
            (π 0 = 1 ∧ π 1 = 0 ∧ π 2 = 2) ∨
            (π 0 = 2 ∧ π 1 = 1 ∧ π 2 = 0) ∨
            (π 0 = 0 ∧ π 1 = 2 ∧ π 2 = 1) ∨
            (π 0 = 1 ∧ π 1 = 2 ∧ π 2 = 0) ∨
            (π 0 = 2 ∧ π 1 = 0 ∧ π 2 = 1) := by
          generalize π 0 = x0 at h0 h01 h02' ⊢
          generalize π 1 = x1 at h1 h01 h12' ⊢
          generalize π 2 = x2 at h2 h02' h12' ⊢
          fin_cases x0 <;> fin_cases x1 <;> fin_cases x2 <;> simp_all
        rcases h3_cases with ⟨p0, p1, p2⟩ | ⟨p0, p1, p2⟩ | ⟨p0, p1, p2⟩ |
            ⟨p0, p1, p2⟩ | ⟨p0, p1, p2⟩ | ⟨p0, p1, p2⟩
        · have : π = 1 := by ext i; fin_cases i <;> simp [p0, p1, p2, hπ3]
          rw [this]; exact G'.one_mem
        · have : π = Equiv.swap 0 1 := by ext i; fin_cases i <;> simp [p0, p1, p2, hπ3] <;> decide
          rw [this]; exact h01'
        · have : π = Equiv.swap 0 2 := by ext i; fin_cases i <;> simp [p0, p1, p2, hπ3] <;> decide
          rw [this]; exact h02
        · have : π = Equiv.swap 1 2 := by ext i; fin_cases i <;> simp [p0, p1, p2, hπ3] <;> decide
          rw [this]; exact h12
        · have : π = Equiv.swap 0 2 * Equiv.swap 0 1 := by
            ext i; fin_cases i <;> simp [Perm.mul_apply, p0, p1, p2, hπ3] <;> decide
          rw [this]; exact G'.mul_mem h02 h01'
        · have : π = Equiv.swap 0 1 * Equiv.swap 0 2 := by
            ext i; fin_cases i <;> simp [Perm.mul_apply, p0, p1, p2, hπ3] <;> decide
          rw [this]; exact G'.mul_mem h01' h02
      have hk3_ne : k 3 ≠ 3 := fun h => absurd (k.injective (h.trans hk0.symm)) (by decide)
      have hki3_ne : k⁻¹ 3 ≠ 3 := fun h => by
        have := congrArg k h; simp [Equiv.Perm.inv_def] at this; exact hk3_ne this.symm
      let σ : Perm (Fin 4) := Equiv.swap (k 3) 0
      let τ : Perm (Fin 4) := Equiv.swap 2 (k⁻¹ 3)
      have hσ_mem : σ ∈ G' := hS3_mem σ (Equiv.swap_apply_of_ne_of_ne hk3_ne.symm (by decide))
      have hτ_mem : τ ∈ G' := hS3_mem τ (Equiv.swap_apply_of_ne_of_ne (by decide) hki3_ne.symm)
      let f : Perm (Fin 4) := σ * k * τ
      have hf_mem : f ∈ G' := G'.mul_mem (G'.mul_mem hσ_mem hk) hτ_mem
      have hf3 : f 3 = 0 := by
        change σ (k (τ 3)) = 0
        rw [show τ 3 = 3 from Equiv.swap_apply_of_ne_of_ne (by decide : (3 : Fin 4) ≠ 2) hki3_ne.symm]
        exact Equiv.swap_apply_left (k 3) 0
      have hf2 : f 2 = 3 := by
        have hk_inv : k (k⁻¹ 3) = 3 := by simp [Equiv.Perm.inv_def]
        change σ (k (τ 2)) = 3
        rw [show τ 2 = k⁻¹ 3 from Equiv.swap_apply_left 2 (k⁻¹ 3), hk_inv]
        exact Equiv.swap_apply_of_ne_of_ne hk3_ne.symm (by decide : (3 : Fin 4) ≠ 0)
      have hf0_cases : f 0 = 1 ∨ f 0 = 2 := by
        have hne0 : f 0 ≠ 0 := fun h => absurd (f.injective (h.trans hf3.symm)) (by decide)
        have hne3 : f 0 ≠ 3 := fun h => absurd (f.injective (h.trans hf2.symm)) (by decide)
        have := (f 0).isLt; omega
      rcases hf0_cases with hf0 | hf0
      · have hf1 : f 1 = 2 :=
          fin4_fourth_val f 3 2 0 1 0 3 1 2 (by decide) hf3 hf2 hf0 (by decide) (by decide) (by decide)
        exact hno' (is_full_cycle_fin4 hf_mem 3 (by rw [hf3]; decide)
          (by rw [pow_two, Perm.mul_apply, hf3, hf0]; decide)
          (by rw [pow_succ _ 2, Perm.mul_apply, pow_two, Perm.mul_apply, hf3, hf0, hf1]; decide))
      · have hf1 : f 1 = 1 :=
          fin4_fourth_val f 3 2 0 1 0 3 2 1 (by decide) hf3 hf2 hf0 (by decide) (by decide) (by decide)
        let f' : Perm (Fin 4) := f * Equiv.swap 0 1
        have hf'_mem : f' ∈ G' := G'.mul_mem hf_mem h01'
        have hf'3 : f' 3 = 0 := by
          change f (Equiv.swap 0 1 3) = 0; rw [Equiv.swap_apply_of_ne_of_ne (by decide) (by decide), hf3]
        have hf'0 : f' 0 = 1 := by
          change f (Equiv.swap 0 1 0) = 1; rw [Equiv.swap_apply_left, hf1]
        have hf'1 : f' 1 = 2 := by
          change f (Equiv.swap 0 1 1) = 2; rw [Equiv.swap_apply_right, hf0]
        exact hno' (is_full_cycle_fin4 hf'_mem 3
          (by rw [hf'3]; decide)
          (by rw [pow_two, Perm.mul_apply, hf'3, hf'0]; decide)
          (by rw [pow_succ _ 2, Perm.mul_apply, pow_two, Perm.mul_apply, hf'3, hf'0, hf'1]; decide))
    obtain ⟨h, hh, hh0⟩ := htrans' 0 2
    have hhb_cases : h 1 = 0 ∨ h 1 = 1 ∨ h 1 = 3 := by
      have hne2 : h 1 ≠ 2 := fun he => absurd (h.injective (he.trans hh0.symm)) (by decide)
      have := (h 1).isLt; omega
    rcases hhb_cases with hh1 | hh1 | hh1
    · have hh2_cases : h 2 = 1 ∨ h 2 = 3 := by
        have hne2 : h 2 ≠ 2 := fun he => absurd (h.injective (he.trans hh0.symm)) (by decide)
        have hne0 : h 2 ≠ 0 := fun he => absurd (h.injective (he.trans hh1.symm)) (by decide)
        have := (h 2).isLt; omega
      rcases hh2_cases with hh2 | hh2
      · have hh3 : h 3 = 3 :=
          fin4_fourth_val h 0 1 2 3 2 0 1 3 (by decide) hh0 hh1 hh2 (by decide) (by decide) (by decide)
        have h02 : Equiv.swap (0 : Fin 4) 2 ∈ G' := by
          have hc := G'.mul_mem (G'.mul_mem hh h01') (G'.inv_mem hh)
          have heq : h * Equiv.swap 0 1 * h⁻¹ = Equiv.swap 2 0 := by
            apply mul_right_cancel (b := h)
            rw [inv_mul_cancel_right]
            refine Equiv.ext fun i => ?_
            fin_cases i
            · change h (Equiv.swap 0 1 0) = Equiv.swap 2 0 (h 0); simp [hh0, hh1]
            · change h (Equiv.swap 0 1 1) = Equiv.swap 2 0 (h 1); simp [hh0, hh1]
            · change h (Equiv.swap 0 1 2) = Equiv.swap 2 0 (h 2)
              rw [Equiv.swap_apply_of_ne_of_ne (by decide) (by decide), hh2,
                  Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
            · change h (Equiv.swap 0 1 3) = Equiv.swap 2 0 (h 3)
              rw [Equiv.swap_apply_of_ne_of_ne (by decide) (by decide), hh3,
                  Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
          rwa [heq, Equiv.swap_comm] at hc
        have h12 : Equiv.swap (1 : Fin 4) 2 ∈ G' := by
          have heq2 : h * Equiv.swap 0 2 * h⁻¹ = Equiv.swap 2 1 := by
            apply mul_right_cancel (b := h)
            rw [inv_mul_cancel_right]
            refine Equiv.ext fun i => ?_
            fin_cases i
            · change h (Equiv.swap 0 2 0) = Equiv.swap 2 1 (h 0); simp [hh0, hh2]
            · change h (Equiv.swap 0 2 1) = Equiv.swap 2 1 (h 1)
              rw [Equiv.swap_apply_of_ne_of_ne (by decide) (by decide), hh1,
                  Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
            · change h (Equiv.swap 0 2 2) = Equiv.swap 2 1 (h 2); simp [hh0, hh2]
            · change h (Equiv.swap 0 2 3) = Equiv.swap 2 1 (h 3)
              rw [Equiv.swap_apply_of_ne_of_ne (by decide) (by decide), hh3,
                  Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
          have hc3 := G'.mul_mem (G'.mul_mem hh h02) (G'.inv_mem hh)
          rwa [heq2, Equiv.swap_comm] at hc3
        exact hs3_case ⟨h02, h12⟩
      · have hh3 : h 3 = 1 :=
          fin4_fourth_val h 0 1 2 3 2 0 3 1 (by decide) hh0 hh1 hh2 (by decide) (by decide) (by decide)
        exact hno' (is_full_cycle_fin4 hh 0 (by rw [hh0]; decide)
          (by rw [pow_two, Perm.mul_apply, hh0, hh2]; decide)
          (by rw [pow_succ _ 2, Perm.mul_apply, pow_two, Perm.mul_apply, hh0, hh2, hh3]; decide))
    · have hh2_cases : h 2 = 0 ∨ h 2 = 3 := by
        have hne2 : h 2 ≠ 2 := fun he => absurd (h.injective (he.trans hh0.symm)) (by decide)
        have hne1 : h 2 ≠ 1 := fun he => absurd (h.injective (he.trans hh1.symm)) (by decide)
        have := (h 2).isLt; omega
      rcases hh2_cases with hh2 | hh2
      · have hh3 : h 3 = 3 :=
          fin4_fourth_val h 0 1 2 3 2 1 0 3 (by decide) hh0 hh1 hh2 (by decide) (by decide) (by decide)
        have h02 : Equiv.swap (0 : Fin 4) 2 ∈ G' := by
          have heq : h = Equiv.swap 0 2 := by ext i; fin_cases i <;> simp [hh0, hh1, hh2, hh3] <;> decide
          rwa [← heq]
        have h12 : Equiv.swap (1 : Fin 4) 2 ∈ G' := by
          have hc := G'.mul_mem (G'.mul_mem h01' h02) h01'
          have heq : Equiv.swap (0 : Fin 4) 1 * Equiv.swap 0 2 * Equiv.swap 0 1 = Equiv.swap 1 2 := by
            decide
          rwa [heq] at hc
        exact hs3_case ⟨h02, h12⟩
      · have hh3 : h 3 = 0 :=
          fin4_fourth_val h 0 1 2 3 2 1 3 0 (by decide) hh0 hh1 hh2 (by decide) (by decide) (by decide)
        let f : Perm (Fin 4) := h * Equiv.swap (0 : Fin 4) 1
        have hf1 : f 0 = 1 := by
          change h (Equiv.swap (0 : Fin 4) 1 0) = 1; rw [Equiv.swap_apply_left, hh1]
        have hf2 : f 1 = 2 := by
          change h (Equiv.swap (0 : Fin 4) 1 1) = 2; rw [Equiv.swap_apply_right, hh0]
        have hf3 : f 2 = 3 := by
          change h (Equiv.swap (0 : Fin 4) 1 2) = 3; rw [Equiv.swap_apply_of_ne_of_ne (by decide) (by decide), hh2]
        exact hno' (is_full_cycle_fin4 (g := f) (G'.mul_mem hh h01') 0
          (by rw [hf1]; decide)
          (by rw [pow_two, Perm.mul_apply, hf1, hf2]; decide)
          (by rw [pow_succ _ 2, Perm.mul_apply, pow_two, Perm.mul_apply, hf1, hf2, hf3]; decide))
    · have hh2_cases : h 2 = 0 ∨ h 2 = 1 := by
        have hne2 : h 2 ≠ 2 := fun he => absurd (h.injective (he.trans hh0.symm)) (by decide)
        have hne3 : h 2 ≠ 3 := fun he => absurd (h.injective (he.trans hh1.symm)) (by decide)
        have := (h 2).isLt; omega
      rcases hh2_cases with hh2 | hh2
      · have hh3 : h 3 = 1 :=
          fin4_fourth_val h 0 1 2 3 2 3 0 1 (by decide) hh0 hh1 hh2 (by decide) (by decide) (by decide)
        let f : Perm (Fin 4) := Equiv.swap (0 : Fin 4) 1 * h
        have hf1 : f 0 = 2 := by
          change Equiv.swap (0 : Fin 4) 1 (h 0) = 2; rw [hh0, Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
        have hf2 : f 2 = 1 := by
          change Equiv.swap (0 : Fin 4) 1 (h 2) = 1; rw [hh2, Equiv.swap_apply_left]
        have hf3 : f 1 = 3 := by
          change Equiv.swap (0 : Fin 4) 1 (h 1) = 3; rw [hh1, Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
        exact hno' (is_full_cycle_fin4 (g := f) (G'.mul_mem h01' hh) 0
          (by rw [hf1]; decide)
          (by rw [pow_two, Perm.mul_apply, hf1, hf2]; decide)
          (by rw [pow_succ _ 2, Perm.mul_apply, pow_two, Perm.mul_apply, hf1, hf2, hf3]; decide))
      · exact hno' (is_full_cycle_fin4 hh 0 (by rw [hh0]; decide)
          (by rw [pow_two, Perm.mul_apply, hh0, hh2]; decide)
          (by rw [pow_succ _ 2, Perm.mul_apply, pow_two, Perm.mul_apply, hh0, hh2, hh1]; decide))
  -- Every odd permutation in `Perm (Fin 4)` is either a 4-cycle or a transposition!
  have hodd_class : HasFullCycle G ∨ ∃ a b : Fin 4, a ≠ b ∧ g = Equiv.swap a b := by
    by_cases hfix : ∃ x : Fin 4, g x = x
    · obtain ⟨x, hx⟩ := hfix
      right
      have hex_move : ∃ a : Fin 4, g a ≠ a := by
        by_contra hall; push Not at hall
        have : g = 1 := Equiv.ext hall; rw [this, map_one] at hodd; exact absurd hodd (by decide)
      obtain ⟨a, ha⟩ := hex_move
      refine ⟨a, g a, Ne.symm ha, ?_⟩
      have hga_ne : g (g a) = a := by
        by_contra hne
        have hax : a ≠ x := fun h => ha (by rw [h, hx])
        have hgax : g a ≠ x := fun h => hax (g.injective (h.trans hx.symm))
        have hggax : g (g a) ≠ x := fun h => hgax (g.injective (h.trans hx.symm))
        have h2a : g (g a) ≠ g a := fun h => ha (g.injective h)
        have hcard : ({x, a, g a, g (g a)} : Finset (Fin 4)).card = 4 := by
          simp [Ne.symm hax, Ne.symm hgax, Ne.symm hggax, Ne.symm ha, Ne.symm hne, Ne.symm h2a]
        have hcard_v : ({x, g a, g (g a), a} : Finset (Fin 4)).card = 4 := by
          rw [Finset.card_insert_of_notMem (by simp [Ne.symm hgax, Ne.symm hggax, Ne.symm hax]),
            Finset.card_insert_of_notMem (by simp [Ne.symm h2a, ha]),
            Finset.card_insert_of_notMem (by simp [hne]), Finset.card_singleton]
        have h3 : g = c3 a (g a) (g (g a)) := by
          ext y
          have hmem : y ∈ ({x, a, g a, g (g a)} : Finset (Fin 4)) :=
            Finset.eq_univ_of_card _ (hcard.trans (Fintype.card_fin 4).symm) ▸ Finset.mem_univ y
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with rfl | rfl | rfl | rfl
          · rw [hx, c3_apply_of_ne (Ne.symm hax) (Ne.symm hgax) (Ne.symm hggax)]
          · rw [c3_apply_first (Ne.symm ha) (Ne.symm hne) (Ne.symm h2a)]
          · rw [c3_apply_second (Ne.symm ha) (Ne.symm hne) (Ne.symm h2a)]
          · rw [c3_apply_third (Ne.symm ha) (Ne.symm hne) (Ne.symm h2a)]
            exact congrArg Fin.val (fin4_fourth_val g x a (g a) (g (g a)) x (g a) (g (g a)) a
              hcard_v hx rfl rfl hggax hne h2a)
        rw [h3, sign_c3_eq_one (Ne.symm ha) (Ne.symm h2a)] at hodd
        exact absurd hodd (by decide)
      ext y
      have hax : a ≠ x := fun h => ha (by rw [h, hx])
      have hgax : g a ≠ x := fun h => hax (g.injective (h.trans hx.symm))
      obtain ⟨z, hz⟩ := Finset.card_eq_one.mp (show (Finset.univ \ ({x, a, g a} : Finset (Fin 4))).card = 1 by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
        simp [Ne.symm hax, Ne.symm hgax, Ne.symm ha])
      have hzx : z ≠ x := fun h => by have := hz ▸ Finset.mem_singleton_self z; simp [h] at this
      have hza : z ≠ a := fun h => by have := hz ▸ Finset.mem_singleton_self z; simp [h] at this
      have hzga : z ≠ g a := fun h => by have := hz ▸ Finset.mem_singleton_self z; simp [h] at this
      have hcard4 : ({x, a, g a, z} : Finset (Fin 4)).card = 4 := by
        simp [Ne.symm hax, Ne.symm hgax, Ne.symm ha, Ne.symm hzx, Ne.symm hza, Ne.symm hzga]
      have hcard4_v : ({x, g a, a, z} : Finset (Fin 4)).card = 4 := by
        simp [Ne.symm hax, Ne.symm hgax, ha, Ne.symm hzx, Ne.symm hza, Ne.symm hzga]
      have hgz : g z = z :=
        fin4_fourth_val g x a (g a) z x (g a) a z hcard4_v hx rfl hga_ne hzx hza hzga
      have hmem : y ∈ ({x, a, g a, z} : Finset (Fin 4)) :=
        Finset.eq_univ_of_card _ (hcard4.trans (Fintype.card_fin 4).symm) ▸ Finset.mem_univ y
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl | rfl
      · rw [hx, Equiv.swap_apply_of_ne_of_ne (Ne.symm hax) (Ne.symm hgax)]
      · simp
      · simp [hga_ne]
      · rw [hgz, Equiv.swap_apply_of_ne_of_ne hza hzga]
    · push Not at hfix
      left
      by_cases h2 : (g ^ 2) 0 = 0
      · exfalso
        have h01 : g 0 ≠ 0 := hfix 0
        have hgg0 : g (g 0) = 0 := by rwa [pow_two, Perm.mul_apply] at h2
        have hcard_rem : (Finset.univ \ ({0, g 0} : Finset (Fin 4))).card = 2 := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
          simp [Ne.symm h01]
        obtain ⟨c, d, hcd, hrem_eq⟩ := Finset.card_eq_two.mp hcard_rem
        have hc0 : c ≠ 0 := fun h => by have := hrem_eq ▸ Finset.mem_insert_self c {d}; simp [h] at this
        have hc1 : c ≠ g 0 := fun h => by have := hrem_eq ▸ Finset.mem_insert_self c {d}; simp [h] at this
        have hd0 : d ≠ 0 := fun h => by have := hrem_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self d); simp [h] at this
        have hd1 : d ≠ g 0 := fun h => by have := hrem_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self d); simp [h] at this
        have hcard4 : ({0, g 0, c, d} : Finset (Fin 4)).card = 4 := by
          simp [Ne.symm h01, Ne.symm hc0, Ne.symm hc1, Ne.symm hd0, Ne.symm hd1, hcd]
        have hgc : g c = d := by
          have hm : g c ∈ ({0, g 0, c, d} : Finset (Fin 4)) :=
            Finset.eq_univ_of_card _ (hcard4.trans (Fintype.card_fin 4).symm) ▸ Finset.mem_univ _
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h | h | h | h
          · exact absurd (g.injective (h.trans hgg0.symm)) hc1
          · exact absurd (g.injective h) hc0
          · exact absurd h (hfix c)
          · exact h
        have hgd : g d = c := by
          have hm : g d ∈ ({0, g 0, c, d} : Finset (Fin 4)) :=
            Finset.eq_univ_of_card _ (hcard4.trans (Fintype.card_fin 4).symm) ▸ Finset.mem_univ _
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h | h | h | h
          · exact absurd (g.injective (h.trans hgg0.symm)) hd1
          · exact absurd (g.injective h) hd0
          · exact h
          · exact absurd h (hfix d)
        have heq : g = Equiv.swap 0 (g 0) * Equiv.swap c d := by
          ext y
          have hm : y ∈ ({0, g 0, c, d} : Finset (Fin 4)) :=
            Finset.eq_univ_of_card _ (hcard4.trans (Fintype.card_fin 4).symm) ▸ Finset.mem_univ _
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl | rfl | rfl
          · simp [Equiv.swap_apply_of_ne_of_ne (Ne.symm hc0) (Ne.symm hd0)]
          · simp [Equiv.swap_apply_of_ne_of_ne (Ne.symm hc1) (Ne.symm hd1), hgg0]
          · simp [hgc, Equiv.swap_apply_of_ne_of_ne hd0 hd1]
          · simp [hgd, Equiv.swap_apply_of_ne_of_ne hc0 hc1]
        rw [heq, map_mul, Perm.sign_swap (Ne.symm h01), Perm.sign_swap hcd] at hodd
        exact absurd hodd (by decide)
      · have h3 : (g ^ 3) 0 ≠ 0 := by
          intro h3
          set a1 := g 0 with ha1_def
          set a2 := g a1 with ha2_def
          have ha2_eq : (g ^ 2) 0 = a2 := by rw [pow_two, Perm.mul_apply, ← ha1_def, ← ha2_def]
          have hga2 : g a2 = 0 := by
            have := h3
            rw [pow_succ' _ 2, Perm.mul_apply, ha2_eq] at this
            exact this
          have h01 : a1 ≠ 0 := hfix 0
          have h02 : a2 ≠ 0 := ha2_eq ▸ h2
          have h12 : a1 ≠ a2 := fun h => h02 (by rw [ha2_def, h, hga2])
          have hcard3 : ({(0 : Fin 4), a1, a2} : Finset (Fin 4)).card = 3 := by
            simp [Ne.symm h01, Ne.symm h02, h12]
          obtain ⟨z, hz⟩ := Finset.card_eq_one.mp (show (Finset.univ \ ({(0 : Fin 4), a1, a2} : Finset (Fin 4))).card = 1 by
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hcard3])
          have hz0 : z ≠ 0 := fun h => by have := hz ▸ Finset.mem_singleton_self z; simp [h] at this
          have hz1 : z ≠ a1 := fun h => by have := hz ▸ Finset.mem_singleton_self z; simp [h] at this
          have hz2 : z ≠ a2 := fun h => by have := hz ▸ Finset.mem_singleton_self z; simp [h] at this
          have hcard4 : ({a1, a2, (0 : Fin 4), z} : Finset (Fin 4)).card = 4 := by
            simp [h12, h01, h02, Ne.symm hz1, Ne.symm hz2, Ne.symm hz0]
          have hgz : g z = z :=
            fin4_fourth_val g 0 a1 a2 z a1 a2 0 z hcard4
              ha1_def.symm ha2_def.symm hga2 hz0 hz1 hz2
          exact hfix z hgz
        exact is_full_cycle_fin4 hg 0 (hfix 0) h2 h3
  rcases hodd_class with hfc | ⟨a, b, hab, rfl⟩
  · exact hno hfc
  · exact hno_swap a b hab hg

/-! ### Part 4: Circular coefficients, splitting-field test, and binary digit lemma (§8.3) -/

/-- The coefficient of `z^r` in `f mod (z^m - 1)`. -/
noncomputable def circCoeff {K : Type*} [Semiring K] (m : ℕ) (f : K[X]) (r : ZMod m) : K :=
  letI := Classical.decEq K
  ∑ i ∈ f.support.filter (fun i : ℕ => (i : ZMod m) = r), f.coeff i

theorem circCoeff_zero {K : Type*} [Semiring K] (m : ℕ) (r : ZMod m) :
    circCoeff m (0 : K[X]) r = 0 := by
  classical
  simp [circCoeff]

theorem circCoeff_add {K : Type*} [Semiring K] (m : ℕ) (f g : K[X]) (r : ZMod m) :
    circCoeff m (f + g) r = circCoeff m f r + circCoeff m g r := by
  classical
  have hsum : ∀ (s : Finset ℕ) (h : K[X]), h.support ⊆ s →
      circCoeff m h r = ∑ i ∈ s.filter (fun i : ℕ => (i : ZMod m) = r), h.coeff i := fun s h hs => by
    unfold circCoeff
    refine Finset.sum_subset (Finset.filter_subset_filter _ hs) fun i hi hni => ?_
    simp only [Finset.mem_filter] at hi hni
    exact Polynomial.notMem_support_iff.mp (fun hm => hni ⟨hm, hi.2⟩)
  rw [hsum (f.support ∪ g.support) (f + g) Polynomial.support_add,
    hsum (f.support ∪ g.support) f Finset.subset_union_left,
    hsum (f.support ∪ g.support) g Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Polynomial.coeff_add f g i

theorem circCoeff_sub {K : Type*} [Ring K] (m : ℕ) (f g : K[X]) (r : ZMod m) :
    circCoeff m (f - g) r = circCoeff m f r - circCoeff m g r := by
  classical
  have hsum : ∀ (s : Finset ℕ) (h : K[X]), h.support ⊆ s →
      circCoeff m h r = ∑ i ∈ s.filter (fun i : ℕ => (i : ZMod m) = r), h.coeff i := fun s h hs => by
    unfold circCoeff
    refine Finset.sum_subset (Finset.filter_subset_filter _ hs) fun i hi hni => ?_
    simp only [Finset.mem_filter] at hi hni
    exact Polynomial.notMem_support_iff.mp (fun hm => hni ⟨hm, hi.2⟩)
  rw [hsum (f.support ∪ g.support) (f - g) (by rw [sub_eq_add_neg]; exact Polynomial.support_add.trans (by simp [Polynomial.support_neg])),
    hsum (f.support ∪ g.support) f Finset.subset_union_left,
    hsum (f.support ∪ g.support) g Finset.subset_union_right,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Polynomial.coeff_sub f g i

theorem circCoeff_C_mul {K : Type*} [CommSemiring K] (m : ℕ) (c : K) (f : K[X]) (r : ZMod m) :
    circCoeff m (Polynomial.C c * f) r = c * circCoeff m f r := by
  classical
  unfold circCoeff
  rw [Finset.mul_sum]
  have hsub : (Polynomial.C c * f).support ⊆ f.support := fun i hi => by
    simp only [Polynomial.mem_support_iff, Polynomial.coeff_C_mul] at hi ⊢
    exact right_ne_zero_of_mul hi
  rw [Finset.sum_subset (Finset.filter_subset_filter _ hsub)]
  · refine Finset.sum_congr rfl fun i _ => Polynomial.coeff_C_mul f
  · intro i hi hni
    simp only [Finset.mem_filter] at hi hni
    exact Polynomial.notMem_support_iff.mp (fun hm => hni ⟨hm, hi.2⟩)

theorem circCoeff_X_pow_mul {K : Type*} [Semiring K] (m d : ℕ) (f : K[X]) (r : ZMod m) :
    circCoeff m (Polynomial.X ^ d * f) r = circCoeff m f (r - (d : ZMod m)) := by
  classical
  unfold circCoeff
  refine Finset.sum_bij (fun i _ => i - d) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Polynomial.mem_support_iff, Polynomial.coeff_X_pow_mul'] at hi ⊢
    by_cases hle : d ≤ i
    · rw [ite_eq_left hle] at hi
      exact ⟨hi.1, by rw [← hi.2, Nat.cast_sub hle]⟩
    · rw [ite_eq_right hle] at hi; exact absurd rfl hi.1
  · intro i₁ hi₁ i₂ hi₂ heq
    simp only [Finset.mem_filter, Polynomial.mem_support_iff, Polynomial.coeff_X_pow_mul'] at hi₁ hi₂
    have h1 : d ≤ i₁ := by by_contra h; rw [ite_eq_right h] at hi₁; exact hi₁.1 rfl
    have h2 : d ≤ i₂ := by by_contra h; rw [ite_eq_right h] at hi₂; exact hi₂.1 rfl
    omega
  · intro j hj
    simp only [Finset.mem_filter, Polynomial.mem_support_iff] at hj
    refine ⟨d + j, ?_, Nat.add_sub_cancel_left d j⟩
    refine Finset.mem_filter.mpr ⟨Polynomial.mem_support_iff.mpr ?_, ?_⟩
    · rw [add_comm, Polynomial.coeff_X_pow_mul]; exact hj.1
    · rw [Nat.cast_add, hj.2]; ring
  · intro i hi
    simp only [Finset.mem_filter, Polynomial.mem_support_iff, Polynomial.coeff_X_pow_mul'] at hi
    by_cases hle : d ≤ i
    · rw [Polynomial.coeff_X_pow_mul', ite_eq_left hle]
    · rw [ite_eq_right hle] at hi; exact absurd rfl hi.1

theorem circCoeff_sum {K ι : Type*} [Semiring K] (m : ℕ) (s : Finset ι) (f : ι → K[X])
    (r : ZMod m) : circCoeff m (∑ x ∈ s, f x) r = ∑ x ∈ s, circCoeff m (f x) r := by
  classical
  induction s using Finset.induction with
  | empty => simp [circCoeff_zero]
  | insert a s ha ih => simp [Finset.sum_insert ha, circCoeff_add, ih]

theorem circCoeff_X_pow {K : Type*} [Semiring K] (m d : ℕ) (r : ZMod m) :
    circCoeff m (Polynomial.X ^ d : K[X]) r = if (d : ZMod m) = r then 1 else 0 := by
  classical
  by_cases hsub : Subsingleton K
  · exact Subsingleton.elim _ _
  have : Nontrivial K := not_subsingleton_iff_nontrivial.mp hsub
  have := circCoeff_X_pow_mul m d (1 : K[X]) r
  rw [mul_one] at this
  rw [this]
  unfold circCoeff
  have hsupp : (1 : K[X]).support = {0} := by
    ext i; simp [Polynomial.mem_support_iff, Polynomial.coeff_one]
  rw [hsupp, Finset.filter_singleton]
  by_cases h1 : (d : ZMod m) = r
  · have h2 : ((0 : ℕ) : ZMod m) = r - (d : ZMod m) := by simp [h1]
    simp [h1, h2]
  · have h2 : (0 : ZMod m) ≠ r - (d : ZMod m) := fun h => h1 (by
      have := h.symm; rw [sub_eq_zero] at this; exact this.symm)
    simp [h1, h2]

theorem circCoeff_eq_zero_of_dvd {K : Type*} [CommRing K] (m : ℕ) {f : K[X]}
    (hdvd : (Polynomial.X ^ m - 1 : K[X]) ∣ f) (r : ZMod m) : circCoeff m f r = 0 := by
  obtain ⟨q, rfl⟩ := hdvd
  induction q using Polynomial.induction_on' with
  | add p q ihp ihq => rw [mul_add, circCoeff_add, ihp, ihq, add_zero]
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, mul_left_comm, circCoeff_C_mul]
    have hexp : (Polynomial.X ^ m - 1 : K[X]) * Polynomial.X ^ n =
        Polynomial.X ^ (m + n) - Polynomial.X ^ n := by rw [sub_mul, one_mul, pow_add]
    rw [hexp, circCoeff_sub, circCoeff_X_pow, circCoeff_X_pow]
    simp [Nat.cast_add]

theorem circCoeff_map {K L : Type*} [Semiring K] [Semiring L] (φ : K →+* L)
    (m : ℕ) (f : K[X]) (r : ZMod m) :
    circCoeff m (f.map φ) r = φ (circCoeff m f r) := by
  classical
  unfold circCoeff
  rw [map_sum]
  have hsub : (f.map φ).support ⊆ f.support := Polynomial.support_map_subset φ f
  rw [Finset.sum_subset (Finset.filter_subset_filter _ hsub)]
  · refine Finset.sum_congr rfl fun i _ => Polynomial.coeff_map φ i
  · intro i hi hni
    simp only [Finset.mem_filter] at hi hni
    exact Polynomial.notMem_support_iff.mp (fun hm => hni ⟨hm, hi.2⟩)

theorem circCoeff_polyJ {K : Type*} [CommSemiring K] (m : ℕ) [NeZero m] (r : ZMod m) :
    circCoeff m (polyJ K m) r = 1 := by
  unfold polyJ
  rw [circCoeff_sum]
  simp only [circCoeff_X_pow]
  rw [Finset.sum_eq_single r.val]
  · simp
  · intro i hi hne
    have hlt : i < m := Finset.mem_range.mp hi
    have : (i : ZMod m) ≠ r := fun h => hne (by
      have := congrArg ZMod.val h; rwa [ZMod.val_natCast, Nat.mod_eq_of_lt hlt] at this)
    simp [this]
  · intro h; exact absurd (Finset.mem_range.mpr r.val_lt) h

/-- The indicator polynomial `∑_{i ∈ S} X^{i.val}` of a subset `S ⊆ ZMod m`. -/
noncomputable def setPoly (K : Type*) [Semiring K] {m : ℕ} (S : Finset (ZMod m)) : K[X] :=
  ∑ i ∈ S, (Polynomial.X : K[X]) ^ i.val

theorem circCoeff_setPoly {K : Type*} [Semiring K] {m : ℕ} [NeZero m]
    (S : Finset (ZMod m)) (r : ZMod m) :
    circCoeff m (setPoly K S) r = if r ∈ S then 1 else 0 := by
  unfold setPoly
  rw [circCoeff_sum]
  simp only [circCoeff_X_pow]
  by_cases hr : r ∈ S
  · rw [ite_eq_left hr, Finset.sum_eq_single r]
    · simp
    · intro i _ hne; simp [hne]
    · intro h; exact absurd hr h
  · rw [ite_eq_right hr]
    exact Finset.sum_eq_zero fun i hi => by
      have : i ≠ r := fun he => hr (he ▸ hi)
      simp [this]

theorem circCoeff_mul {K : Type*} [CommSemiring K] (m : ℕ) [NeZero m]
    (f g : K[X]) (r : ZMod m) :
    circCoeff m (f * g) r = ∑ p ∈ Finset.univ.filter (fun p : ZMod m × ZMod m => p.1 + p.2 = r),
      circCoeff m f p.1 * circCoeff m g p.2 := by
  induction f using Polynomial.induction_on' with
  | add f₁ f₂ ih₁ ih₂ =>
    rw [add_mul, circCoeff_add, ih₁, ih₂, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => by rw [circCoeff_add, add_mul]
  | monomial d c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, mul_assoc, circCoeff_C_mul, circCoeff_X_pow_mul]
    rw [Finset.sum_eq_single ((d : ZMod m), r - (d : ZMod m))]
    · simp [circCoeff_C_mul, circCoeff_X_pow]
    · intro p hp hne
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      have hp1 : p.1 ≠ (d : ZMod m) := fun he => hne (Prod.ext he (by rw [← hp, he]; ring))
      simp [circCoeff_C_mul, circCoeff_X_pow, Ne.symm hp1]
    · intro h; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by ring⟩) h

theorem circCoeff_comp_X_pow {K : Type*} [CommSemiring K] (m k : ℕ) [NeZero m]
    (f : K[X]) (r : ZMod m) :
    circCoeff m (f.comp (Polynomial.X ^ k)) r =
      ∑ s ∈ Finset.univ.filter (fun s : ZMod m => (k : ZMod m) * s = r), circCoeff m f s := by
  induction f using Polynomial.induction_on' with
  | add f₁ f₂ ih₁ ih₂ =>
    rw [Polynomial.add_comp, circCoeff_add, ih₁, ih₂, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => (circCoeff_add m f₁ f₂ s).symm
  | monomial d c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.pow_comp, Polynomial.X_comp, ← pow_mul, circCoeff_C_mul, circCoeff_X_pow]
    simp only [Nat.cast_mul, circCoeff_C_mul, circCoeff_X_pow]
    by_cases he : (k : ZMod m) * (d : ZMod m) = r
    · rw [ite_eq_left he, mul_one, Finset.sum_eq_single (d : ZMod m)]
      · simp
      · intro s _ hne; simp [Ne.symm hne]
      · intro h; exfalso; exact h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩)
    · rw [ite_eq_right he, mul_zero]; symm
      apply Finset.sum_eq_zero; intro s hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
      have : (d : ZMod m) ≠ s := fun h => he (by rw [h, hs])
      simp [this]

private theorem eval_finset_sum' {R ι : Type*} [CommSemiring R] (s : Finset ι) (f : ι → R[X])
    (x : R) : (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x :=
  map_sum (Polynomial.evalRingHom x) f s

private theorem coeff_finset_sum' {R ι : Type*} [Semiring R] (s : Finset ι) (f : ι → R[X])
    (k : ℕ) : (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k :=
  map_sum (Polynomial.lcoeff R k) f s

private theorem rootMultiplicity_pow' {K : Type*} [Field K] (p : K[X]) (α : K) (k : ℕ) :
    (p ^ k).rootMultiplicity α = k * p.rootMultiplicity α := by
  induction k with
  | zero => simp
  | succ k ih =>
    by_cases hp : p = 0
    · subst hp; simp
    · rw [pow_succ', Polynomial.rootMultiplicity_mul (mul_ne_zero hp (pow_ne_zero k hp)), ih,
        Nat.succ_mul, add_comm]

private theorem hasseDeriv_X_pow' {R : Type*} [CommRing R] (k d : ℕ) :
    Polynomial.hasseDeriv k ((Polynomial.X : R[X]) ^ d) =
      ((d.choose k : ℕ) : R) • (Polynomial.X : R[X]) ^ (d - k) := by
  rw [show (Polynomial.X : R[X]) ^ d = Polynomial.monomial d 1 by rw [← Polynomial.C_mul_X_pow_eq_monomial, map_one, one_mul],
    Polynomial.hasseDeriv_monomial, mul_one, ← Polynomial.C_mul_X_pow_eq_monomial,
    Polynomial.smul_eq_C_mul]

/-- In characteristic 2, `(1 + X)^{2^j} = 1 + X^{2^j}`. -/
private theorem one_add_X_pow_two_pow {K : Type*} [Field K] [CharP K 2] (j : ℕ) :
    (1 + Polynomial.X : K[X]) ^ (2 ^ j) = 1 + Polynomial.X ^ (2 ^ j) := by
  have h2 : (2 : K[X]) = 0 := by
    rw [show (2 : K[X]) = ((2 : ℕ) : K[X]) by norm_num,
      show ((2 : ℕ) : K[X]) = Polynomial.C ((2 : ℕ) : K) by rw [Polynomial.C_eq_natCast],
      CharP.cast_eq_zero K 2, map_zero]
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, pow_mul, ih]
    calc (1 + Polynomial.X ^ 2 ^ j : K[X]) ^ 2
        = 1 ^ 2 + 2 * (1 * Polynomial.X ^ 2 ^ j) + (Polynomial.X ^ 2 ^ j) ^ 2 := by ring
      _ = 1 + Polynomial.X ^ (2 ^ (j + 1)) := by
          rw [one_pow, h2, zero_mul, add_zero, ← pow_mul, ← pow_succ]

/-- In a splitting field `E` of `X^h - 1` over char 2 (`h` odd, `m = h * 2^n`, `N = 2^n`),
if `f : E[X]` has multiplicity `≥ N` at every `α ≠ 1` with `α^h = 1`, and `≥ N - 1` at `1`,
then `circCoeff m f` is constant, and equals `0` iff `(X - 1)^N ∣ f`. -/
private theorem circCoeff_const_of_roots {E : Type*} [Field E] [CharP E 2]
    {h n : ℕ} (hh : Odd h)
    (hsplits : ((Polynomial.X ^ h - 1 : E[X])).Splits)
    {f : E[X]}
    (hother : ∀ α : E, α ^ h = 1 → α ≠ 1 → (Polynomial.X - Polynomial.C α) ^ (2 ^ n) ∣ f)
    (hone : (Polynomial.X - 1 : E[X]) ^ (2 ^ n - 1) ∣ f) :
    let m := h * 2 ^ n
    ∃ c : E, (∀ r : ZMod m, circCoeff m f r = c) ∧
      (c = 0 ↔ (Polynomial.X - 1 : E[X]) ^ (2 ^ n) ∣ f) := by
  let m := h * 2 ^ n
  let N := 2 ^ n
  have hN_pos : 0 < N := pow_pos (by omega) n
  have hh_pos : 0 < h := by rcases hh with ⟨r, rfl⟩; omega
  have hm_pos : 0 < m := Nat.mul_pos hh_pos hN_pos
  have : NeZero m := ⟨hm_pos.ne'⟩
  have hXh_sep : (Polynomial.X ^ h - 1 : E[X]).Separable := X_pow_odd_sub_one_separable hh
  have hXm_eq : (Polynomial.X ^ m - 1 : E[X]) = (Polynomial.X ^ h - 1 : E[X]) ^ N :=
    X_pow_mul_two_pow_sub_one h n
  have hsplits_m : (Polynomial.X ^ m - 1 : E[X]).Splits := by
    rw [hXm_eq]; exact hsplits.pow N
  have hdiv_all : ∀ {g : E[X]},
      (∀ α : E, α ^ h = 1 → (Polynomial.X - Polynomial.C α) ^ N ∣ g) →
      (Polynomial.X ^ m - 1 : E[X]) ∣ g := fun {g} hg => by
    classical
    by_cases hg0 : g = 0
    · subst hg0; exact dvd_zero _
    have hmon : (Polynomial.X ^ m - 1 : E[X]).Monic := by
      have := Polynomial.monic_X_pow_sub_C (1 : E) hm_pos.ne'
      rwa [Polynomial.C_1] at this
    rw [hsplits_m.dvd_iff_roots_le_roots hmon.ne_zero hg0, Multiset.le_iff_count]
    intro α
    by_cases hmem : α ∈ (Polynomial.X ^ m - 1 : E[X]).roots
    · have hrt_m : (Polynomial.X ^ m - 1 : E[X]).IsRoot α := (Polynomial.mem_roots hmon.ne_zero).mp hmem
      have hrt_h : (Polynomial.X ^ h - 1 : E[X]).IsRoot α := by
        rw [hXm_eq] at hrt_m
        have : (α ^ h - 1) ^ N = 0 := by simpa [Polynomial.IsRoot] using hrt_m
        simpa [Polynomial.IsRoot] using eq_zero_of_pow_eq_zero this
      have hαh : α ^ h = 1 := sub_eq_zero.mp (by simpa [Polynomial.IsRoot] using hrt_h)
      have hmult_h : (Polynomial.X ^ h - 1 : E[X]).rootMultiplicity α = 1 := by
        have h1 := Polynomial.rootMultiplicity_le_one_of_separable hXh_sep α
        have h2 := (Polynomial.rootMultiplicity_pos (by
          have := Polynomial.X_pow_sub_C_ne_zero hh_pos (1 : E); rwa [Polynomial.C_1] at this)).mpr hrt_h
        omega
      have hmult_m : (Polynomial.X ^ m - 1 : E[X]).rootMultiplicity α = N := by
        rw [hXm_eq, rootMultiplicity_pow', hmult_h, mul_one]
      rw [Polynomial.count_roots, hmult_m, Polynomial.count_roots]
      exact (Polynomial.le_rootMultiplicity_iff hg0).mpr (hg α hαh)
    · simp [Multiset.count_eq_zero.mpr hmem]
  obtain ⟨q, hq⟩ := hone
  have hpolyJ_mul : (Polynomial.X - 1 : E[X]) * polyJ E m = Polynomial.X ^ m - 1 := by
    unfold polyJ; exact mul_geom_sum (Polynomial.X : E[X]) m
  have hXh_fac : (Polynomial.X - 1 : E[X]) * polyJ E h = Polynomial.X ^ h - 1 := by
    unfold polyJ; exact mul_geom_sum (Polynomial.X : E[X]) h
  have hpolyJ_eq : polyJ E m = (Polynomial.X - 1 : E[X]) ^ (N - 1) *
      (polyJ E h) ^ N := by
    apply mul_left_cancel₀ (show (Polynomial.X - 1 : E[X]) ≠ 0 from by
      have := Polynomial.X_sub_C_ne_zero (1 : E); rwa [Polynomial.C_1] at this)
    rw [hpolyJ_mul, hXm_eq, ← hXh_fac, mul_pow, ← mul_assoc, ← pow_succ',
      show N - 1 + 1 = N by omega]
  have hJ_eval1 : ((polyJ E h) ^ N).eval 1 = 1 := by
    rw [Polynomial.eval_pow]
    have h1 : (polyJ E h).eval 1 = (h : E) := by
      unfold polyJ; rw [eval_finset_sum']; simp
    have hh1 : (h : E) = 1 := by
      rcases hh with ⟨r, rfl⟩; push_cast
      rw [show (2 : E) = 0 from by exact_mod_cast CharP.cast_eq_zero E 2, zero_mul, zero_add]
    rw [h1, hh1, one_pow]
  let c : E := q.eval 1
  refine ⟨c, ?_, ?_⟩
  · have hdiff_dvd : (Polynomial.X ^ m - 1 : E[X]) ∣ (f - Polynomial.C c * polyJ E m) := by
      apply hdiv_all
      intro α hαh
      by_cases hα1 : α = 1
      · subst hα1
        rw [hq, hpolyJ_eq, show (Polynomial.X - 1 : E[X]) ^ (N - 1) * q -
            Polynomial.C c * ((Polynomial.X - 1 : E[X]) ^ (N - 1) * polyJ E h ^ N) =
            (Polynomial.X - 1 : E[X]) ^ (N - 1) * (q - Polynomial.C c * polyJ E h ^ N) by ring]
        have hrt : (Polynomial.X - 1 : E[X]) ∣ (q - Polynomial.C c * polyJ E h ^ N) := by
          rw [show (1 : E[X]) = Polynomial.C 1 from Polynomial.C_1.symm, Polynomial.dvd_iff_isRoot,
            Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
            hJ_eval1, mul_one, show c = q.eval 1 from rfl, sub_self]
        obtain ⟨r, hr⟩ := hrt
        refine ⟨r, ?_⟩
        rw [Polynomial.C_1, hr, ← mul_assoc, ← pow_succ, show N - 1 + 1 = N by omega]
      · refine dvd_sub (hother α hαh hα1) (dvd_mul_of_dvd_right ?_ _)
        have hα_J : (Polynomial.X - Polynomial.C α) ∣ polyJ E h := by
          have hd : (Polynomial.X - Polynomial.C α) ∣ (Polynomial.X ^ h - 1 : E[X]) := by
            rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub,
              Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, hαh, sub_self]
          rw [← hXh_fac] at hd
          have hcop : IsCoprime (Polynomial.X - Polynomial.C α) (Polynomial.X - 1 : E[X]) := by
            refine ⟨Polynomial.C (1 - α)⁻¹, -Polynomial.C (1 - α)⁻¹, ?_⟩
            have hne : (1 - α : E) ≠ 0 := sub_ne_zero.mpr (Ne.symm hα1)
            calc Polynomial.C (1 - α)⁻¹ * (Polynomial.X - Polynomial.C α) +
                    (-Polynomial.C (1 - α)⁻¹) * (Polynomial.X - 1)
                = Polynomial.C (1 - α)⁻¹ * (1 - Polynomial.C α) := by ring
              _ = Polynomial.C ((1 - α)⁻¹ * (1 - α)) := by rw [← Polynomial.C_1, ← map_sub, ← map_mul]
              _ = 1 := by rw [inv_mul_cancel₀ hne, map_one]
          exact hcop.dvd_of_dvd_mul_left hd
        rw [hpolyJ_eq]
        exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hα_J N) _
    intro r
    have h0 := circCoeff_eq_zero_of_dvd m hdiff_dvd r
    rw [circCoeff_sub, circCoeff_C_mul, circCoeff_polyJ, mul_one, sub_eq_zero] at h0
    exact h0
  · constructor
    · intro hc0
      have hrt : (Polynomial.X - 1 : E[X]) ∣ q := by
        rw [show (1 : E[X]) = Polynomial.C 1 from Polynomial.C_1.symm, Polynomial.dvd_iff_isRoot,
          Polynomial.IsRoot.def, show q.eval 1 = c from rfl, hc0]
      obtain ⟨r, hr⟩ := hrt
      refine ⟨r, ?_⟩
      rw [hq, hr, ← mul_assoc, ← pow_succ, show N - 1 + 1 = N by omega]
    · rintro ⟨r, hr⟩
      have hq_eq : q = (Polynomial.X - 1 : E[X]) * r := by
        apply mul_left_cancel₀ (show (Polynomial.X - 1 : E[X]) ^ (N - 1) ≠ 0 from
          pow_ne_zero _ (by have := Polynomial.X_sub_C_ne_zero (1 : E); rwa [Polynomial.C_1] at this))
        rw [← hq, hr, ← mul_assoc, ← pow_succ, show N - 1 + 1 = N by omega]
      show q.eval 1 = 0
      rw [hq_eq, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one,
        sub_self, zero_mul]

/-- Binary Lucas lemma for `q = 2^j`: in characteristic 2, `((i.choose (2^j) : ℕ) : K) = 1`
iff bit `j` of `i` is set. -/
theorem choose_two_pow_char_two {K : Type*} [Field K] [CharP K 2] (i j : ℕ) :
    ((i.choose (2 ^ j) : ℕ) : K) = if i.testBit j then 1 else 0 := by
  have h2 : (2 : K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 2
  have hbit : ((i.choose (2 ^ j) : ℕ) : K) = ((i / 2 ^ j % 2 : ℕ) : K) := by
    have hi : i = 2 ^ j * (i / 2 ^ j) + i % 2 ^ j := (Nat.div_add_mod i (2 ^ j)).symm
    have hpoly : ((1 + Polynomial.X : K[X]) ^ i).coeff (2 ^ j) =
        ((i.choose (2 ^ j) : ℕ) : K) := by
      rw [add_comm, add_pow, coeff_finset_sum']
      simp only [one_pow, mul_one]
      by_cases hle : 2 ^ j ≤ i
      · rw [Finset.sum_eq_single (2 ^ j)]
        · simp
        · intro b _ hb; simp [hb.symm]
        · intro hnot; exfalso; exact hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
      · have : i < 2 ^ j := by omega
        rw [Nat.choose_eq_zero_of_lt this, Nat.cast_zero]
        apply Finset.sum_eq_zero; intro b hb
        have : b ≠ 2 ^ j := by have := Finset.mem_range.mp hb; omega
        simp [this.symm]
    rw [← hpoly, hi, pow_add, pow_mul, one_add_X_pow_two_pow]
    rw [Polynomial.coeff_mul]
    rw [Finset.sum_eq_single (2 ^ j, 0)]
    · simp only [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow, Polynomial.eval_add,
        Polynomial.eval_one, Polynomial.eval_X, add_zero, one_pow, mul_one]
      rw [add_comm, add_pow, coeff_finset_sum']
      simp only [one_pow, mul_one, ← pow_mul]
      by_cases hdiv0 : i / 2 ^ j = 0
      · simp [hdiv0]
      · rw [Finset.sum_eq_single 1]
        · rw [mul_one, ← Polynomial.C_eq_natCast, Polynomial.coeff_mul_C, Polynomial.coeff_X_pow, ite_eq_left rfl,
            one_mul, Nat.choose_one_right]
          have hmod := Nat.div_add_mod (i / 2 ^ j) 2
          conv_lhs => rw [← hmod]
          rw [Nat.cast_add, Nat.cast_mul, show ((2 : ℕ) : K) = 0 from by exact_mod_cast h2, zero_mul, zero_add]
          congr 2; rw [← hi]
        · intro b _ hb
          have hne : 2 ^ j * b ≠ 2 ^ j := fun he => hb (by
            have : 2 ^ j * b = 2 ^ j * 1 := by rw [mul_one]; exact he
            exact Nat.eq_of_mul_eq_mul_left (pow_pos (by omega) j) this)
          rw [← Polynomial.C_eq_natCast, Polynomial.coeff_mul_C, Polynomial.coeff_X_pow, ite_eq_right hne.symm, zero_mul]
        · intro hnot; exfalso; exact hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.pos_of_ne_zero hdiv0)))
    · rintro ⟨a, b⟩ hmem hne
      have hab := Finset.mem_antidiagonal.mp hmem
      have hrem_lt : i % 2 ^ j < 2 ^ j := Nat.mod_lt i (pow_pos (by omega) j)
      have hpos2j : 0 < 2 ^ j := pow_pos (by omega) j
      by_cases hb0 : b = 0
      · subst hb0
        have ha_eq : a = 2 ^ j := by omega
        have hp : (a, 0) = (2 ^ j, 0) := Prod.ext ha_eq rfl
        exact absurd hp hne
      · by_cases ha0 : a = 0
        · subst ha0
          have hb_eq : b = 2 ^ j := by omega
          subst hb_eq
          have hdeg : ((1 + Polynomial.X : K[X]) ^ (i % 2 ^ j)).natDegree < 2 ^ j := by
            calc ((1 + Polynomial.X : K[X]) ^ (i % 2 ^ j)).natDegree
                ≤ i % 2 ^ j * (1 + Polynomial.X : K[X]).natDegree := Polynomial.natDegree_pow_le
              _ ≤ i % 2 ^ j * 1 := Nat.mul_le_mul_left _ (by
                  calc (1 + Polynomial.X : K[X]).natDegree
                      ≤ max (1 : K[X]).natDegree (Polynomial.X : K[X]).natDegree :=
                        Polynomial.natDegree_add_le _ _
                    _ ≤ 1 := by simp)
              _ = i % 2 ^ j := mul_one _
              _ < 2 ^ j := hrem_lt
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg, mul_zero]
        · have hzero : ((1 + Polynomial.X ^ 2 ^ j : K[X]) ^ (i / 2 ^ j)).coeff a = 0 := by
            rw [add_comm, add_pow, coeff_finset_sum']
            simp only [one_pow, mul_one, ← pow_mul]
            apply Finset.sum_eq_zero; intro r _
            by_cases hr0 : r = 0
            · subst hr0; simp [Polynomial.coeff_one, ha0]
            · have : 2 ^ j * r ≠ a := by
                have := Nat.le_mul_of_pos_right (2 ^ j) (Nat.pos_of_ne_zero hr0); omega
              rw [← Polynomial.C_eq_natCast, Polynomial.coeff_mul_C, Polynomial.coeff_X_pow, ite_eq_right this.symm, zero_mul]
          rw [hzero, zero_mul]
    · intro h; exfalso; exact h (Finset.mem_antidiagonal.mpr (by omega))
  rw [hbit, Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (i / 2 ^ j) with hm | hm <;> simp [hm]

/-! ### Part 4b: Hasse derivatives, binary digit lemma, and `2^{popcount(μ)} ∣ |A|` (§8.3) -/

/-- `hasseDeriv k ((X - C α)^r) = (r.choose k : K) • (X - C α)^(r - k)`. -/
private theorem hasseDeriv_X_sub_C_pow {K : Type*} [CommRing K] (α : K) :
    ∀ (r k : ℕ), Polynomial.hasseDeriv k ((Polynomial.X - Polynomial.C α) ^ r) =
      ((r.choose k : ℕ) : K) • (Polynomial.X - Polynomial.C α) ^ (r - k)
  | 0, 0 => by simp
  | 0, k + 1 => by
    rw [pow_zero, Polynomial.hasseDeriv_apply_one (k + 1) (Nat.succ_pos k)]
    simp
  | r + 1, 0 => by simp
  | r + 1, k + 1 => by
    rw [pow_succ', Polynomial.hasseDeriv_mul]
    have hlin : ∀ i : ℕ, Polynomial.hasseDeriv i (Polynomial.X - Polynomial.C α) =
        if i = 0 then Polynomial.X - Polynomial.C α else if i = 1 then 1 else 0 := by
      intro i
      rw [map_sub]
      cases i with
      | zero => simp
      | succ i =>
        cases i with
        | zero =>
          simp [Polynomial.hasseDeriv_one]
        | succ i =>
          rw [Polynomial.hasseDeriv_X (i + 2) (by omega : 1 < i + 2),
            Polynomial.hasseDeriv_C (i + 2) α (by omega : 0 < i + 2), sub_zero]; simp
    have hpair : ∑ ij ∈ Finset.antidiagonal (k + 1),
        Polynomial.hasseDeriv ij.1 (Polynomial.X - Polynomial.C α) *
          Polynomial.hasseDeriv ij.2 ((Polynomial.X - Polynomial.C α) ^ r) =
        (Polynomial.X - Polynomial.C α) *
          Polynomial.hasseDeriv (k + 1) ((Polynomial.X - Polynomial.C α) ^ r) +
        Polynomial.hasseDeriv k ((Polynomial.X - Polynomial.C α) ^ r) := by
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
        Polynomial.hasseDeriv i (Polynomial.X - Polynomial.C α) *
          Polynomial.hasseDeriv j ((Polynomial.X - Polynomial.C α) ^ r))]
      have h0 : 0 ∈ Finset.range (k + 2) := Finset.mem_range.mpr (by omega)
      have h1 : 1 ∈ (Finset.range (k + 2)).erase 0 :=
        Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
      rw [← Finset.add_sum_erase _ _ h0, ← Finset.add_sum_erase _ _ h1]
      have hrest : ∑ i ∈ ((Finset.range (k + 2)).erase 0).erase 1,
          Polynomial.hasseDeriv i (Polynomial.X - Polynomial.C α) *
            Polynomial.hasseDeriv (k + 1 - i) ((Polynomial.X - Polynomial.C α) ^ r) = 0 := by
        apply Finset.sum_eq_zero; intro i hi
        have hi1 : i ≠ 1 := (Finset.mem_erase.mp hi).1
        have hi0 : i ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
        simp [hlin, hi0, hi1]
      rw [hrest, add_zero]
      simp
    rw [hpair, hasseDeriv_X_sub_C_pow α r (k + 1), hasseDeriv_X_sub_C_pow α r k, mul_smul_comm]
    by_cases hk : k < r
    · have hpow : (Polynomial.X - Polynomial.C α) * (Polynomial.X - Polynomial.C α) ^ (r - (k + 1)) =
          (Polynomial.X - Polynomial.C α) ^ (r - k) := by
        rw [← pow_succ', show r - (k + 1) + 1 = r - k by omega]
      rw [hpow, show r + 1 - (k + 1) = r - k by omega, Nat.choose_succ_succ r k,
        Nat.cast_add, add_smul, add_comm]
    · by_cases hkeq : k = r
      · subst hkeq
        simp
      · have h1 : r.choose (k + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        have h2 : r.choose k = 0 := Nat.choose_eq_zero_of_lt (by omega)
        have h3 : (r + 1).choose (k + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        simp [h1, h2, h3]

/-- Multiplicity drop and leading coefficient for `hasseDeriv q ((X - C α)^r * s)` at `α`. -/
private theorem hasseDeriv_mul_X_sub_C_pow {K : Type*} [CommRing K] (α : K)
    (r q : ℕ) (s : K[X]) :
    ∃ t : K[X],
      Polynomial.hasseDeriv q ((Polynomial.X - Polynomial.C α) ^ r * s) =
        (Polynomial.X - Polynomial.C α) ^ (r - q) * t ∧
      (q ≤ r → t.eval α = ((r.choose q : ℕ) : K) * s.eval α) := by
  rw [Polynomial.hasseDeriv_mul]
  let t : K[X] := ∑ ij ∈ Finset.antidiagonal q,
    ((r.choose ij.1 : ℕ) : K) • (Polynomial.X - Polynomial.C α) ^ (r - ij.1 - (r - q)) *
      Polynomial.hasseDeriv ij.2 s
  refine ⟨t, ?_, ?_⟩
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ij hij => ?_
    have hij_le : ij.1 ≤ q := by have := Finset.mem_antidiagonal.mp hij; omega
    rw [hasseDeriv_X_sub_C_pow α r ij.1, smul_mul_assoc, smul_mul_assoc, mul_smul_comm]
    congr 1
    rw [← mul_assoc, ← pow_add, show r - q + (r - ij.1 - (r - q)) = r - ij.1 by omega]
  · intro hqr
    change (∑ ij ∈ Finset.antidiagonal q,
      ((r.choose ij.1 : ℕ) : K) • (Polynomial.X - Polynomial.C α) ^ (r - ij.1 - (r - q)) *
        Polynomial.hasseDeriv ij.2 s).eval α = _
    rw [eval_finset_sum']
    rw [Finset.sum_eq_single (q, 0)]
    · simp [Polynomial.eval_smul]
    · rintro ⟨i, j⟩ hij hne
      have hsum := Finset.mem_antidiagonal.mp hij
      have hi_lt : i < q := by by_contra hge; exact hne (Prod.ext (by omega) (by omega))
      have hpos : 0 < r - i - (r - q) := by omega
      simp [Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self,
        zero_pow hpos.ne']
    · intro h; exfalso; exact h (Finset.mem_antidiagonal.mpr (by omega))

private theorem lt_pow_of_testBit_eq_false' {a n : ℕ}
    (h : ∀ l, n ≤ l → a.testBit l = false) : a < 2 ^ n := by
  by_contra hge; push Not at hge
  have hlt_log : n ≤ Nat.log 2 a := Nat.le_log_of_pow_le (by omega) hge
  have hne : a ≠ 0 := by have := pow_pos (by omega : 0 < 2) n; omega
  have htop : a.testBit (Nat.log 2 a) = true := by
    rw [Nat.testBit_eq_decide_div_mod_eq]
    have h1 := Nat.pow_log_le_self 2 hne
    have h2 : a < 2 ^ (Nat.log 2 a + 1) := Nat.lt_pow_succ_log_self (by omega) a
    have hdiv : a / 2 ^ Nat.log 2 a = 1 := by
      have : 1 ≤ a / 2 ^ Nat.log 2 a := (Nat.le_div_iff_mul_le (pow_pos (by omega) _)).mpr (by omega)
      have : a / 2 ^ Nat.log 2 a < 2 := (Nat.div_lt_iff_lt_mul (pow_pos (by omega) _)).mpr
        (by rw [pow_succ'] at h2; omega)
      omega
    simp [hdiv]
  rw [h _ hlt_log] at htop; exact Bool.false_ne_true htop

/-- Remainder theorem in `ZMod m`: `X^m - 1 ∣ f ↔ ∀ t, circCoeff m f t = 0`. -/
private theorem dvd_X_pow_sub_one_of_circCoeff_zero {E : Type*} [Field E] {m : ℕ} [NeZero m]
    (hm2 : 2 ≤ m) {f : E[X]} (hf : ∀ t : ZMod m, circCoeff m f t = 0) :
    (Polynomial.X ^ m - 1 : E[X]) ∣ f := by
  have hm_pos : 0 < m := NeZero.pos m
  have hmon : (Polynomial.X ^ m - 1 : E[X]).Monic := by
    have := Polynomial.monic_X_pow_sub_C (1 : E) hm_pos.ne'
    rwa [Polynomial.C_1] at this
  have hdm : (Polynomial.X ^ m - 1 : E[X]).natDegree = m := by
    have := Polynomial.natDegree_X_pow_sub_C (n := m) (1 : E); rwa [Polynomial.C_1] at this
  let r := f %ₘ (Polynomial.X ^ m - 1 : E[X])
  have hr_deg : r.natDegree < m := by
    have hdeg := Polynomial.natDegree_modByMonic_lt f hmon (fun h1 => by
      have := congrArg Polynomial.natDegree h1
      rw [hdm, Polynomial.natDegree_one] at this; omega)
    rwa [hdm] at hdeg
  have hr_zero : r = 0 := by
    ext i
    by_cases hi : i < m
    · have hcirc_r : circCoeff m r (i : ZMod m) = r.coeff i := by
        unfold circCoeff
        by_cases hmem : i ∈ r.support
        · rw [Finset.sum_eq_single i]
          · intro j hj hne
            simp only [Finset.mem_filter, Polynomial.mem_support_iff] at hj
            have hj_lt : j < m := by
              have := Polynomial.le_natDegree_of_ne_zero hj.1; omega
            exact absurd (by
              have := congrArg ZMod.val hj.2
              rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hj_lt,
                Nat.mod_eq_of_lt hi] at this) hne
          · intro h; exfalso; exact h (Finset.mem_filter.mpr ⟨hmem, rfl⟩)
        · rw [Polynomial.notMem_support_iff.mp hmem]
          apply Finset.sum_eq_zero; intro j hj
          simp only [Finset.mem_filter, Polynomial.mem_support_iff] at hj
          have hj_lt : j < m := by
            have := Polynomial.le_natDegree_of_ne_zero hj.1; omega
          have heq : j = i := by
            have := congrArg ZMod.val hj.2
            rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hj_lt,
              Nat.mod_eq_of_lt hi] at this
          exact absurd (heq ▸ Polynomial.mem_support_iff.mpr hj.1) hmem
      have hdiff : f - r = (Polynomial.X ^ m - 1) * (f /ₘ (Polynomial.X ^ m - 1)) :=
        sub_eq_iff_eq_add.mpr (by rw [add_comm]; exact (Polynomial.modByMonic_add_div f (Polynomial.X ^ m - 1)).symm)
      have h0 := circCoeff_eq_zero_of_dvd m ⟨f /ₘ (Polynomial.X ^ m - 1), hdiff⟩ (i : ZMod m)
      rw [circCoeff_sub, hf, zero_sub, neg_eq_zero, hcirc_r] at h0
      simpa using h0
    · rw [Polynomial.coeff_zero, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
  exact (Polynomial.modByMonic_eq_zero_iff_dvd hmon).mp hr_zero

/-- For a cyclic factorization `A ⊕ B = ZMod m`, `setPoly E A * setPoly E B ≡ polyJ E m (mod X^m - 1)`. -/
private theorem setPoly_mul_sub_polyJ_dvd {E : Type*} [Field E] {m : ℕ} [NeZero m]
    (hm2 : 2 ≤ m) {A B : Finset (ZMod m)} (hAB : IsCyclicFactorization m A B) :
    (Polynomial.X ^ m - 1 : E[X]) ∣ (setPoly E A * setPoly E B - polyJ E m) := by
  apply dvd_X_pow_sub_one_of_circCoeff_zero hm2; intro t
  rw [circCoeff_sub, circCoeff_polyJ, circCoeff_mul]
  obtain ⟨⟨a₀, b₀⟩, ⟨ha₀, hb₀, hsum₀⟩, huniq⟩ := hAB t
  rw [Finset.sum_eq_single (a₀, b₀)]
  · simp [circCoeff_setPoly, ha₀, hb₀]
  · rintro ⟨a', b'⟩ hp hne
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    by_cases hand : a' ∈ A ∧ b' ∈ B
    · exact absurd (huniq (a', b') ⟨hand.1, hand.2, hp⟩) hne
    · simp [circCoeff_setPoly]; tauto
  · intro h; exfalso; exact h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsum₀⟩)

/-- Multiplicity constraints at `h`-th roots of unity for a cyclic factorization `A ⊕ B = ZMod (h * 2^n)`. -/
private theorem cyclicFactorization_mult_sum {E : Type*} [Field E] [CharP E 2]
    {h n : ℕ} (hh : Odd h) (hn_pos : 1 ≤ n)
    [NeZero (h * 2 ^ n)] {A B : Finset (ZMod (h * 2 ^ n))}
    (hAB : IsCyclicFactorization (h * 2 ^ n) A B) :
    let N := 2 ^ n
    (∀ α : E, α ^ h = 1 → α ≠ 1 →
      N ≤ (setPoly E A).rootMultiplicity α + (setPoly E B).rootMultiplicity α) ∧
    (setPoly E A).rootMultiplicity 1 + (setPoly E B).rootMultiplicity 1 = N - 1 := by
  let m := h * 2 ^ n
  let N := 2 ^ n
  have hh_pos : 0 < h := by rcases hh with ⟨t, rfl⟩; omega
  have hN_ge : 2 ≤ N := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hn_pos
  have hm2 : 2 ≤ m := by
    calc 2 ≤ N := hN_ge
      _ = 1 * N := (one_mul N).symm
      _ ≤ h * N := Nat.mul_le_mul_right N hh_pos
  have hXm_eq : (Polynomial.X ^ m - 1 : E[X]) = (Polynomial.X ^ h - 1 : E[X]) ^ N :=
    X_pow_mul_two_pow_sub_one h n
  have hXh_sep : (Polynomial.X ^ h - 1 : E[X]).Separable := X_pow_odd_sub_one_separable hh
  have hAB_J : (Polynomial.X ^ m - 1 : E[X]) ∣ (setPoly E A * setPoly E B - polyJ E m) :=
    setPoly_mul_sub_polyJ_dvd hm2 hAB
  have hAE_ne : setPoly E A ≠ 0 := fun h0 => by
    obtain ⟨⟨a₀, _⟩, ⟨ha₀, _, _⟩, _⟩ := hAB 0
    have := circCoeff_setPoly (K := E) A a₀
    rw [h0, circCoeff_zero, ite_eq_left ha₀] at this; exact zero_ne_one this
  have hBE_ne : setPoly E B ≠ 0 := fun h0 => by
    obtain ⟨⟨_, b₀⟩, ⟨_, hb₀, _⟩, _⟩ := hAB 0
    have := circCoeff_setPoly (K := E) B b₀
    rw [h0, circCoeff_zero, ite_eq_left hb₀] at this; exact zero_ne_one this
  have hAB_ne : setPoly E A * setPoly E B ≠ 0 := mul_ne_zero hAE_ne hBE_ne
  have hpolyJ_mul : (Polynomial.X - 1 : E[X]) * polyJ E m = Polynomial.X ^ m - 1 := by
    unfold polyJ; exact mul_geom_sum (Polynomial.X : E[X]) m
  have hXh_fac : (Polynomial.X - 1 : E[X]) * polyJ E h = Polynomial.X ^ h - 1 := by
    unfold polyJ; exact mul_geom_sum (Polynomial.X : E[X]) h
  have hpolyJ_eq : polyJ E m = (Polynomial.X - 1 : E[X]) ^ (N - 1) * (polyJ E h) ^ N := by
    apply mul_left_cancel₀ (show (Polynomial.X - 1 : E[X]) ≠ 0 from by
      have := Polynomial.X_sub_C_ne_zero (1 : E); rwa [Polynomial.C_1] at this)
    rw [hpolyJ_mul, hXm_eq, ← hXh_fac, mul_pow, ← mul_assoc, ← pow_succ', show N - 1 + 1 = N by omega]
  have hmult_m : ∀ α : E, α ^ h = 1 → (Polynomial.X ^ m - 1 : E[X]).rootMultiplicity α = N := by
    intro α hαh
    have hrt_h : (Polynomial.X ^ h - 1 : E[X]).IsRoot α := by
      simpa [Polynomial.IsRoot] using sub_eq_zero.mpr hαh
    have h1 := Polynomial.rootMultiplicity_le_one_of_separable hXh_sep α
    have h2 := (Polynomial.rootMultiplicity_pos (by
      have := Polynomial.X_pow_sub_C_ne_zero hh_pos (1 : E); rwa [Polynomial.C_1] at this)).mpr hrt_h
    rw [hXm_eq, rootMultiplicity_pow',
      show (Polynomial.X ^ h - 1 : E[X]).rootMultiplicity α = 1 by omega, mul_one]
  constructor
  · intro α hαh hα1
    have hXm_ne : (Polynomial.X ^ m - 1 : E[X]) ≠ 0 := by
      have hne : (Polynomial.X ^ m - Polynomial.C (1 : E)) ≠ 0 :=
        Polynomial.X_pow_sub_C_ne_zero (Nat.mul_pos hh_pos (pow_pos (by omega) n)) (1 : E)
      rwa [Polynomial.C_1] at hne
    have hmult_div : (Polynomial.X - Polynomial.C α) ^ N ∣ (setPoly E A * setPoly E B - polyJ E m) :=
      ((Polynomial.le_rootMultiplicity_iff hXm_ne).mp (le_of_eq (hmult_m α hαh).symm)).trans hAB_J
    have hα_J : (Polynomial.X - Polynomial.C α) ∣ polyJ E h := by
      have hd : (Polynomial.X - Polynomial.C α) ∣ (Polynomial.X ^ h - 1 : E[X]) := by
        rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub,
          Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, hαh, sub_self]
      rw [← hXh_fac] at hd
      have hcop : IsCoprime (Polynomial.X - Polynomial.C α) (Polynomial.X - 1 : E[X]) := by
        refine ⟨Polynomial.C (1 - α)⁻¹, -Polynomial.C (1 - α)⁻¹, ?_⟩
        have hne : (1 - α : E) ≠ 0 := sub_ne_zero.mpr (Ne.symm hα1)
        calc Polynomial.C (1 - α)⁻¹ * (Polynomial.X - Polynomial.C α) +
                (-Polynomial.C (1 - α)⁻¹) * (Polynomial.X - 1)
            = Polynomial.C (1 - α)⁻¹ * (1 - Polynomial.C α) := by ring
          _ = Polynomial.C ((1 - α)⁻¹ * (1 - α)) := by rw [← Polynomial.C_1, ← map_sub, ← map_mul]
          _ = 1 := by rw [inv_mul_cancel₀ hne, map_one]
      exact hcop.dvd_of_dvd_mul_left hd
    have hJ_dvd : (Polynomial.X - Polynomial.C α) ^ N ∣ polyJ E m := by
      rw [hpolyJ_eq]; exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hα_J N) _
    have hprod_dvd : (Polynomial.X - Polynomial.C α) ^ N ∣ (setPoly E A * setPoly E B) := by
      have := dvd_add hmult_div hJ_dvd; simpa using this
    have hle := (Polynomial.le_rootMultiplicity_iff hAB_ne).mpr hprod_dvd
    rwa [Polynomial.rootMultiplicity_mul hAB_ne] at hle
  · have hXm_ne : (Polynomial.X ^ m - 1 : E[X]) ≠ 0 := by
      have hne : (Polynomial.X ^ m - Polynomial.C (1 : E)) ≠ 0 :=
        Polynomial.X_pow_sub_C_ne_zero (Nat.mul_pos hh_pos (pow_pos (by omega) n)) (1 : E)
      rwa [Polynomial.C_1] at hne
    have hmult_div : (Polynomial.X - 1 : E[X]) ^ N ∣ (setPoly E A * setPoly E B - polyJ E m) := by
      have hd := ((Polynomial.le_rootMultiplicity_iff hXm_ne).mp (le_of_eq (hmult_m 1 (one_pow h)).symm)).trans hAB_J
      rwa [Polynomial.C_1] at hd
    have hJ_mult : (polyJ E m).rootMultiplicity 1 = N - 1 := by
      have hJ_ev : ((polyJ E h) ^ N).eval 1 ≠ 0 := by
        rw [Polynomial.eval_pow,
          show (polyJ E h).eval 1 = (h : E) by unfold polyJ; simp [eval_finset_sum']]
        have hh1 : (h : E) = 1 := by
          rcases hh with ⟨t, rfl⟩; push_cast
          rw [show (2 : E) = 0 from by exact_mod_cast CharP.cast_eq_zero E 2, zero_mul, zero_add]
        rw [hh1, one_pow]; exact one_ne_zero
      rw [hpolyJ_eq, Polynomial.rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ (by
          have := Polynomial.X_sub_C_ne_zero (1 : E); rwa [Polynomial.C_1] at this))
        (fun h0 => hJ_ev (by rw [h0, Polynomial.eval_zero])))]
      have h0 : ((polyJ E h) ^ N).rootMultiplicity 1 = 0 :=
        Polynomial.rootMultiplicity_eq_zero hJ_ev
      have hm1 : ((Polynomial.X - 1 : E[X]) ^ (N - 1)).rootMultiplicity 1 = N - 1 := by
        rw [show (1 : E[X]) = Polynomial.C 1 from Polynomial.C_1.symm,
          Polynomial.rootMultiplicity_X_sub_C_pow]
      rw [hm1, h0, add_zero]
    have hAB_mult : (setPoly E A * setPoly E B).rootMultiplicity 1 = N - 1 := by
      obtain ⟨d, hd⟩ := hmult_div
      have h1 : (setPoly E A * setPoly E B).rootMultiplicity 1 ≥ N - 1 := by
        apply (Polynomial.le_rootMultiplicity_iff hAB_ne).mpr
        rw [Polynomial.C_1]
        have hd' : (Polynomial.X - 1 : E[X]) ^ (N - 1) ∣ (setPoly E A * setPoly E B - polyJ E m) :=
          (pow_dvd_pow _ (Nat.sub_le N 1)).trans ⟨d, hd⟩
        have hJ' : (Polynomial.X - 1 : E[X]) ^ (N - 1) ∣ polyJ E m := by
          rw [hpolyJ_eq]; exact dvd_mul_right _ _
        have := dvd_add hd' hJ'; simpa using this
      have h2 : ¬ (Polynomial.X - 1 : E[X]) ^ N ∣ (setPoly E A * setPoly E B) := fun hbad => by
        have hdvdJ : (Polynomial.X - 1 : E[X]) ^ N ∣ polyJ E m := by
          have := dvd_sub hbad ⟨d, hd⟩; simpa using this
        have hJ_ne : polyJ E m ≠ 0 := fun h0 => by
          have := circCoeff_polyJ (K := E) m 0
          rw [h0, circCoeff_zero] at this; exact zero_ne_one this
        have := (Polynomial.le_rootMultiplicity_iff hJ_ne).mpr (by rwa [Polynomial.C_1])
        omega
      have hlt : (setPoly E A * setPoly E B).rootMultiplicity 1 < N := by
        by_contra hge; push Not at hge
        exact h2 (by
          have := (Polynomial.le_rootMultiplicity_iff hAB_ne).mp hge
          rwa [Polynomial.C_1] at this)
      omega
    rwa [Polynomial.rootMultiplicity_mul hAB_ne] at hAB_mult

/-- **Binary Digit Lemma (§8.3)**: For a cyclic factorization `A ⊕ B = ZMod (h * 2^n)` (`h` odd),
let `μ = (setPoly E A).rootMultiplicity 1`. For any `j < n` and any `t : ZMod (h * 2^n)`:
shifting `t` by `h * 2^j` flips bit `j` of the `A`-summand iff bit `j` of `μ` is set. -/
private theorem binary_digit_step {E : Type*} [Field E] [CharP E 2]
    {h n : ℕ} (hh : Odd h) (hn_pos : 1 ≤ n)
    (hsplits : ((Polynomial.X ^ h - 1 : E[X])).Splits)
    [NeZero (h * 2 ^ n)]
    {A B : Finset (ZMod (h * 2 ^ n))} (hAB : IsCyclicFactorization (h * 2 ^ n) A B)
    (a_fun : ZMod (h * 2 ^ n) → ZMod (h * 2 ^ n))
    (ha_spec : ∀ t, ∃ b ∈ B, a_fun t ∈ A ∧ a_fun t + b = t)
    {j : ℕ} (hj : j < n) (t : ZMod (h * 2 ^ n)) :
    let μ := (setPoly E A).rootMultiplicity 1
    ((a_fun (t + ((h * 2 ^ j : ℕ) : ZMod (h * 2 ^ n)))).val.testBit j ≠
      (a_fun t).val.testBit j) ↔ μ.testBit j = true := by
  let m := h * 2 ^ n
  let N := 2 ^ n
  let q := 2 ^ j
  let μ := (setPoly E A).rootMultiplicity 1
  have h2E : (2 : E) = 0 := by exact_mod_cast CharP.cast_eq_zero E 2
  have hh_pos : 0 < h := by rcases hh with ⟨r, rfl⟩; omega
  have hh1 : (h : E) = 1 := by
    rcases hh with ⟨r, rfl⟩; push_cast; rw [h2E, zero_mul, zero_add]
  have hq_lt : q < N := Nat.pow_lt_pow_right (by omega) hj
  have hmul_bounds := cyclicFactorization_mult_sum (E := E) hh hn_pos hAB
  let W_j : E[X] := Polynomial.X ^ q * Polynomial.hasseDeriv q (setPoly E A) * setPoly E B
  have hW_coeff : ∀ s : ZMod m, circCoeff m W_j s = if (a_fun s).val.testBit j then 1 else 0 := by
    intro s
    have hH : Polynomial.X ^ q * Polynomial.hasseDeriv q (setPoly E A) =
        ∑ i ∈ A, (if i.val.testBit j then (1 : E) else 0) • (Polynomial.X : E[X]) ^ i.val := by
      unfold setPoly
      rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hasseDeriv_X_pow',
        show ((i.val.choose q : ℕ) : E) = if i.val.testBit j then 1 else 0 from
          choose_two_pow_char_two i.val j]
      by_cases hle : q ≤ i.val
      · rw [mul_smul_comm, ← pow_add, show q + (i.val - q) = i.val by omega]
      · have hb : i.val.testBit j = false := Nat.testBit_lt_two_pow (by omega)
        simp [hb]
    have hH_c : ∀ p1 : ZMod m,
        circCoeff m (Polynomial.X ^ q * Polynomial.hasseDeriv q (setPoly E A)) p1 =
        if p1 ∈ A then (if p1.val.testBit j then 1 else 0) else 0 := fun p1 => by
      rw [hH, circCoeff_sum]
      by_cases hp1 : p1 ∈ A
      · rw [ite_eq_left hp1, Finset.sum_eq_single p1]
        · rw [Polynomial.smul_eq_C_mul, circCoeff_C_mul, circCoeff_X_pow,
            ZMod.natCast_zmod_val, ite_eq_left rfl, mul_one]
        · intro i _ hne
          rw [Polynomial.smul_eq_C_mul, circCoeff_C_mul, circCoeff_X_pow,
            ZMod.natCast_zmod_val, ite_eq_right hne, mul_zero]
        · intro h; exact absurd hp1 h
      · rw [ite_eq_right hp1]
        apply Finset.sum_eq_zero; intro i hi
        have hne : i ≠ p1 := fun he => hp1 (he ▸ hi)
        rw [Polynomial.smul_eq_C_mul, circCoeff_C_mul, circCoeff_X_pow,
          ZMod.natCast_zmod_val, ite_eq_right hne, mul_zero]
    change circCoeff m ((Polynomial.X ^ q * Polynomial.hasseDeriv q (setPoly E A)) * setPoly E B) s = _
    rw [circCoeff_mul]
    obtain ⟨b₀, hb₀, ha₀, hsum₀⟩ := ha_spec s
    obtain ⟨_, _, huniq⟩ := hAB s
    rw [Finset.sum_eq_single (a_fun s, b₀)]
    · rw [hH_c, circCoeff_setPoly, ite_eq_left ha₀, ite_eq_left hb₀, mul_one]
    · rintro ⟨a', b'⟩ hp hne
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      rw [hH_c, circCoeff_setPoly]
      by_cases hand : a' ∈ A ∧ b' ∈ B
      · have h1 := huniq (a', b') ⟨hand.1, hand.2, hp⟩
        have h2 := huniq (a_fun s, b₀) ⟨ha₀, hb₀, hsum₀⟩
        exact absurd (h1.trans h2.symm) hne
      · by_cases ha' : a' ∈ A
        · have hb' : b' ∉ B := fun h => hand ⟨ha', h⟩
          simp [hb']
        · simp [ha']
    · intro h; exfalso; exact h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsum₀⟩)
  -- Factor `1 + X^{h * q} = (X^h - 1)^q` in characteristic 2!
  have h1hq : (1 + Polynomial.X ^ (h * q) : E[X]) = (Polynomial.X ^ h - 1 : E[X]) ^ q := by
    rw [show (Polynomial.X : E[X]) ^ (h * q) = (Polynomial.X ^ h) ^ q by rw [pow_mul]]
    have hpow := one_add_X_pow_two_pow (K := E) j
    have heq : (1 + Polynomial.X ^ h : E[X]) ^ q = 1 + (Polynomial.X ^ h) ^ q := by
      have := congrArg (fun p : E[X] => p.comp (Polynomial.X ^ h)) hpow
      simpa [Polynomial.pow_comp, Polynomial.add_comp, Polynomial.one_comp, Polynomial.X_comp] using this
    rw [← heq]
    congr 1
    rw [sub_eq_add_neg, CharTwo.neg_eq, add_comm]
  let F_j : E[X] := (1 + Polynomial.X ^ (h * q) : E[X]) * W_j
  have hF_other : ∀ α : E, α ^ h = 1 → α ≠ 1 → (Polynomial.X - Polynomial.C α) ^ N ∣ F_j := by
    intro α hαh hα1
    have hle := hmul_bounds.1 α hαh hα1
    obtain ⟨sA, hsA⟩ := Polynomial.pow_rootMultiplicity_dvd (setPoly E A) α
    obtain ⟨sB, hsB⟩ := Polynomial.pow_rootMultiplicity_dvd (setPoly E B) α
    obtain ⟨tA, htA, _⟩ := hasseDeriv_mul_X_sub_C_pow α ((setPoly E A).rootMultiplicity α) q sA
    have hα_fac : (Polynomial.X - Polynomial.C α) ∣ (Polynomial.X ^ h - 1 : E[X]) := by
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, hαh, sub_self]
    have h1hq_dvd : (Polynomial.X - Polynomial.C α) ^ q ∣ (1 + Polynomial.X ^ (h * q) : E[X]) := by
      rw [h1hq]; exact pow_dvd_pow_of_dvd hα_fac q
    have hW_dvd : (Polynomial.X - Polynomial.C α) ^ ((setPoly E A).rootMultiplicity α - q +
        (setPoly E B).rootMultiplicity α) ∣ W_j := by
      change _ ∣ (Polynomial.X ^ q * Polynomial.hasseDeriv q (setPoly E A) * setPoly E B)
      refine ⟨Polynomial.X ^ q * tA * sB, ?_⟩
      conv_lhs => rw [hsA, htA, hsB]
      rw [pow_add]; ring
    have hd := mul_dvd_mul h1hq_dvd hW_dvd
    rw [← pow_add] at hd
    exact (pow_dvd_pow _ (by omega : N ≤ q + ((setPoly E A).rootMultiplicity α - q +
      (setPoly E B).rootMultiplicity α))).trans hd
  have hF_one : (Polynomial.X - 1 : E[X]) ^ (N - 1) ∣ F_j ∧
      ((Polynomial.X - 1 : E[X]) ^ N ∣ F_j ↔ μ.testBit j = false) := by
    have hsum1 : μ + (setPoly E B).rootMultiplicity 1 = N - 1 := hmul_bounds.2
    have hAE_ne : setPoly E A ≠ 0 := fun h0 => by
      obtain ⟨⟨a₀, _⟩, ⟨ha₀, _, _⟩, _⟩ := hAB 0
      have := circCoeff_setPoly (K := E) A a₀
      rw [h0, circCoeff_zero, ite_eq_left ha₀] at this; exact zero_ne_one this
    have hBE_ne : setPoly E B ≠ 0 := fun h0 => by
      obtain ⟨⟨_, b₀⟩, ⟨_, hb₀, _⟩, _⟩ := hAB 0
      have := circCoeff_setPoly (K := E) B b₀
      rw [h0, circCoeff_zero, ite_eq_left hb₀] at this; exact zero_ne_one this
    obtain ⟨sA, hsA⟩ := Polynomial.pow_rootMultiplicity_dvd (setPoly E A) 1
    obtain ⟨sB, hsB⟩ := Polynomial.pow_rootMultiplicity_dvd (setPoly E B) 1
    rw [Polynomial.C_1] at hsA hsB
    have hsA_ne : sA.eval 1 ≠ 0 := fun he => by
      have hrt : (Polynomial.X - 1 : E[X]) ∣ sA := by
        rw [show (1 : E[X]) = Polynomial.C 1 from Polynomial.C_1.symm,
          Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, he]
      obtain ⟨u, hu⟩ := hrt
      have hdvd : (Polynomial.X - Polynomial.C 1) ^ (μ + 1) ∣ setPoly E A := by
        refine ⟨u, ?_⟩
        rw [Polynomial.C_1, hsA, hu, pow_succ]; ring
      have hle := (Polynomial.le_rootMultiplicity_iff hAE_ne).mpr hdvd
      omega
    have hsB_ne : sB.eval 1 ≠ 0 := fun he => by
      have hrt : (Polynomial.X - 1 : E[X]) ∣ sB := by
        rw [show (1 : E[X]) = Polynomial.C 1 from Polynomial.C_1.symm,
          Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, he]
      obtain ⟨u, hu⟩ := hrt
      have hdvd : (Polynomial.X - Polynomial.C 1) ^ ((setPoly E B).rootMultiplicity 1 + 1) ∣ setPoly E B := by
        refine ⟨u, ?_⟩
        conv_lhs => rw [hsB, hu]
        rw [Polynomial.C_1, pow_succ]; ring
      have hle := (Polynomial.le_rootMultiplicity_iff hBE_ne).mpr hdvd
      omega
    have hXh_fac : (Polynomial.X - 1 : E[X]) * polyJ E h = Polynomial.X ^ h - 1 := by
      unfold polyJ; exact mul_geom_sum (Polynomial.X : E[X]) h
    have h1hq_fac : (1 + Polynomial.X ^ (h * q) : E[X]) =
        (Polynomial.X - 1 : E[X]) ^ q * (polyJ E h) ^ q := by
      rw [h1hq, ← hXh_fac, mul_pow]
    obtain ⟨tA, htA, htA_ev⟩ := hasseDeriv_mul_X_sub_C_pow (1 : E) μ q sA
    rw [Polynomial.C_1] at htA
    by_cases hlt : μ < q
    · have hbit_false : μ.testBit j = false := Nat.testBit_lt_two_pow hlt
      have hN_dvd : (Polynomial.X - 1 : E[X]) ^ N ∣ F_j := by
        change _ ∣ ((1 + Polynomial.X ^ (h * q)) * (Polynomial.X ^ q * Polynomial.hasseDeriv q (setPoly E A) * setPoly E B))
        rw [h1hq_fac, hsA, htA, hsB]
        have hexp : N ≤ q + (μ - q) + (setPoly E B).rootMultiplicity 1 := by omega
        refine (pow_dvd_pow _ hexp).trans ⟨(polyJ E h) ^ q * Polynomial.X ^ q * tA * sB, ?_⟩
        rw [pow_add, pow_add]; ring
      exact ⟨(pow_dvd_pow _ (Nat.sub_le N 1)).trans hN_dvd, by simp [hN_dvd, hbit_false]⟩
    · push Not at hlt
      have hF_eq : F_j = (Polynomial.X - 1 : E[X]) ^ (N - 1) *
          ((polyJ E h) ^ q * Polynomial.X ^ q * tA * sB) := by
        change (1 + Polynomial.X ^ (h * q)) * (Polynomial.X ^ q * Polynomial.hasseDeriv q (setPoly E A) * setPoly E B) = _
        rw [h1hq_fac, hsA, htA, hsB]
        have hexp : q + (μ - q) + (setPoly E B).rootMultiplicity 1 = N - 1 := by omega
        calc (Polynomial.X - 1 : E[X]) ^ q * polyJ E h ^ q *
                (Polynomial.X ^ q * ((Polynomial.X - 1) ^ (μ - q) * tA) *
                  ((Polynomial.X - 1) ^ (setPoly E B).rootMultiplicity 1 * sB))
            = (Polynomial.X - 1) ^ (q + (μ - q) + (setPoly E B).rootMultiplicity 1) *
                (polyJ E h ^ q * Polynomial.X ^ q * tA * sB) := by
                rw [pow_add, pow_add]; ring
          _ = (Polynomial.X - 1) ^ (N - 1) * (polyJ E h ^ q * Polynomial.X ^ q * tA * sB) := by
                rw [hexp]
      refine ⟨⟨_, hF_eq⟩, ?_⟩
      have hne_fac : (Polynomial.X - 1 : E[X]) ^ (N - 1) ≠ 0 :=
        pow_ne_zero _ (by have := Polynomial.X_sub_C_ne_zero (1 : E); rwa [Polynomial.C_1] at this)
      have hcof_ev : ((polyJ E h) ^ q * Polynomial.X ^ q * tA * sB).eval 1 =
          (if μ.testBit j then (1 : E) else 0) * sA.eval 1 * sB.eval 1 := by
        simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, one_pow, mul_one]
        rw [show (polyJ E h).eval 1 = (h : E) by unfold polyJ; simp [eval_finset_sum'],
          hh1, one_pow, one_mul, htA_ev hlt, choose_two_pow_char_two μ j]
      constructor
      · rintro ⟨d, hd⟩
        have hq_eq : (polyJ E h) ^ q * Polynomial.X ^ q * tA * sB = (Polynomial.X - 1 : E[X]) * d := by
          apply mul_left_cancel₀ hne_fac
          rw [← hF_eq, hd, ← mul_assoc, ← pow_succ, show N - 1 + 1 = N by
            have : 2 ≤ N := by
              calc 2 = 2 ^ 1 := by norm_num
                _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hn_pos
            omega]
        have hev0 : ((polyJ E h) ^ q * Polynomial.X ^ q * tA * sB).eval 1 = 0 := by
          rw [hq_eq, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
            Polynomial.eval_one, sub_self, zero_mul]
        rw [hcof_ev] at hev0
        cases hb : μ.testBit j
        · rfl
        · rw [hb] at hev0; simp only [↓reduceIte, one_mul] at hev0
          exact absurd hev0 (mul_ne_zero hsA_ne hsB_ne)
      · intro hbf
        have hev0 : ((polyJ E h) ^ q * Polynomial.X ^ q * tA * sB).eval 1 = 0 := by
          rw [hcof_ev, hbf]; simp
        have hrt : (Polynomial.X - 1 : E[X]) ∣ ((polyJ E h) ^ q * Polynomial.X ^ q * tA * sB) := by
          rw [show (1 : E[X]) = Polynomial.C 1 from Polynomial.C_1.symm,
            Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, hev0]
        obtain ⟨d, hd⟩ := hrt
        refine ⟨d, ?_⟩
        rw [hF_eq, hd, ← mul_assoc, ← pow_succ, show N - 1 + 1 = N by
          have : 2 ≤ N := by
            calc 2 = 2 ^ 1 := by norm_num
              _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hn_pos
          omega]
  obtain ⟨c, hc_all, hc_zero⟩ := circCoeff_const_of_roots hh hsplits hF_other hF_one.1
  have hc_eval := hc_all (t + ((h * q : ℕ) : ZMod m))
  have hcirc_F : circCoeff m F_j (t + ((h * q : ℕ) : ZMod m)) =
      (if (a_fun (t + ((h * q : ℕ) : ZMod m))).val.testBit j then (1 : E) else 0) +
      (if (a_fun t).val.testBit j then (1 : E) else 0) := by
    change circCoeff m ((1 + Polynomial.X ^ (h * q)) * W_j) _ = _
    rw [add_mul, one_mul, circCoeff_add, circCoeff_X_pow_mul, add_sub_cancel_right, hW_coeff, hW_coeff]
  rw [hcirc_F] at hc_eval
  have hchar_xor : ∀ b1 b2 : Bool,
      ((if b1 then (1 : E) else 0) + (if b2 then (1 : E) else 0) = 0) ↔ b1 = b2 := by
    intro b1 b2
    cases b1 <;> cases b2 <;> simp [show (1 : E) + 1 = 0 by
      rw [show (1 : E) + 1 = (2 : E) by norm_num, h2E]]
  have h1 : (c = 0) ↔ μ.testBit j = false := hc_zero.trans hF_one.2
  rw [← hc_eval, hchar_xor] at h1
  exact (by decide : ∀ a b c : Bool, (a = b ↔ c = false) → (a ≠ b ↔ c = true)) _ _ _ h1

/-- Iterated binary digit lemma: shifting `t` by `k * (h * 2^j)` flips bit `j` iff
`k` is odd and bit `j` of `μ` is set; and preserves all bits `< j`. -/
private theorem binary_digit_shift {E : Type*} [Field E] [CharP E 2]
    {h n : ℕ} (hh : Odd h) (hn_pos : 1 ≤ n)
    (hsplits : ((Polynomial.X ^ h - 1 : E[X])).Splits)
    [NeZero (h * 2 ^ n)]
    {A B : Finset (ZMod (h * 2 ^ n))} (hAB : IsCyclicFactorization (h * 2 ^ n) A B)
    (a_fun : ZMod (h * 2 ^ n) → ZMod (h * 2 ^ n))
    (ha_spec : ∀ t, ∃ b ∈ B, a_fun t ∈ A ∧ a_fun t + b = t)
    {j : ℕ} (hj : j < n) :
    let μ := (setPoly E A).rootMultiplicity 1
    (∀ (k : ℕ) (t : ZMod (h * 2 ^ n)),
      (a_fun (t + ((k * (h * 2 ^ j) : ℕ) : ZMod (h * 2 ^ n)))).val.testBit j =
        xor ((a_fun t).val.testBit j) (decide (Odd k) && μ.testBit j)) ∧
    (∀ (k l : ℕ) (t : ZMod (h * 2 ^ n)), l < j →
      (a_fun (t + ((k * (h * 2 ^ j) : ℕ) : ZMod (h * 2 ^ n)))).val.testBit l =
        (a_fun t).val.testBit l) := by
  let μ := (setPoly E A).rootMultiplicity 1
  have hiter : ∀ (l : ℕ), l < n → ∀ (k : ℕ) (t : ZMod (h * 2 ^ n)),
      (a_fun (t + ((k * (h * 2 ^ l) : ℕ) : ZMod (h * 2 ^ n)))).val.testBit l =
        xor ((a_fun t).val.testBit l) (decide (Odd k) && μ.testBit l) := by
    intro l hl k
    induction k with
    | zero => intro t; simp
    | succ k ih =>
      intro t
      have hstep := binary_digit_step hh hn_pos hsplits hAB a_fun ha_spec hl
        (t + ((k * (h * 2 ^ l) : ℕ) : ZMod (h * 2 ^ n)))
      have heq : t + (((k + 1) * (h * 2 ^ l) : ℕ) : ZMod (h * 2 ^ n)) =
          (t + ((k * (h * 2 ^ l) : ℕ) : ZMod (h * 2 ^ n))) +
            ((h * 2 ^ l : ℕ) : ZMod (h * 2 ^ n)) := by
        rw [Nat.add_mul, one_mul, Nat.cast_add, add_assoc]
      rw [heq]
      have hbit_step : (a_fun ((t + ((k * (h * 2 ^ l) : ℕ) : ZMod (h * 2 ^ n))) +
          ((h * 2 ^ l : ℕ) : ZMod (h * 2 ^ n)))).val.testBit l =
          xor ((a_fun (t + ((k * (h * 2 ^ l) : ℕ) : ZMod (h * 2 ^ n)))).val.testBit l)
            (μ.testBit l) :=
        (by decide : ∀ a b c : Bool, (a ≠ b ↔ c = true) → a = xor b c) _ _ _ hstep
      rw [hbit_step, ih t]
      have hodd_succ : Odd (k + 1) ↔ ¬ Odd k := by
        simp [Nat.odd_iff]; omega
      by_cases ho : Odd k <;> simp [ho, hodd_succ]
  refine ⟨hiter j hj, fun k l t hl => ?_⟩
  have hmul : k * (h * 2 ^ j) = (k * 2 ^ (j - l)) * (h * 2 ^ l) := by
    calc k * (h * 2 ^ j) = k * (h * (2 ^ (j - l) * 2 ^ l)) := by
            rw [← pow_add, show j - l + l = j by omega]
      _ = (k * 2 ^ (j - l)) * (h * 2 ^ l) := by ring
  rw [hmul, hiter l (by omega)]
  have hnot_odd : ¬ Odd (k * 2 ^ (j - l)) := by
    rw [Nat.not_odd_iff_even]
    refine even_iff_two_dvd.mpr ?_
    have h2dvd : 2 ∣ 2 ^ (j - l) := dvd_pow_self 2 (by omega)
    exact dvd_mul_of_dvd_right h2dvd k
  simp [hnot_odd]

/-- Helper: adding two natural numbers with disjoint set bits computes their bitwise OR. -/
private theorem testBit_add_of_disjoint {a b : ℕ}
    (h : ∀ l, ¬(a.testBit l = true ∧ b.testBit l = true)) :
    ∀ l, (a + b).testBit l = (a.testBit l || b.testBit l) := by
  have haux : ∀ (x y : ℕ), (∀ l, ¬(x.testBit l = true ∧ y.testBit l = true)) →
      x + y = x ||| y := by
    intro x
    induction x using Nat.strongRecOn with
    | ind x ih =>
      intro y hd
      by_cases hx0 : x = 0
      · subst hx0; simp
      · have hd2 : ∀ l, ¬((x / 2).testBit l = true ∧ (y / 2).testBit l = true) := fun l ⟨h1, h2⟩ =>
          hd (l + 1) ⟨by rwa [Nat.testBit_add_one], by rwa [Nat.testBit_add_one]⟩
        have hstep := ih (x / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hx0) (by omega)) (y / 2) hd2
        have h0 := hd 0
        have hb0 : ¬(x % 2 = 1 ∧ y % 2 = 1) := by
          intro ⟨hx1, hy1⟩
          exact h0 ⟨by simp [Nat.testBit_eq_decide_div_mod_eq, hx1],
            by simp [Nat.testBit_eq_decide_div_mod_eq, hy1]⟩
        apply Nat.eq_of_testBit_eq; intro l
        cases l with
        | zero =>
          simp only [Nat.testBit_or]
          have : x % 2 = 0 ∨ y % 2 = 0 := by omega
          have hxy : x % 2 = 0 ∨ y % 2 = 0 := by omega
          rcases hxy with h | h <;> simp [h, Nat.add_mod]
        | succ l =>
          rw [Nat.testBit_add_one, Nat.testBit_or, Nat.testBit_add_one, Nat.testBit_add_one]
          have hdiv : (x + y) / 2 = x / 2 + y / 2 := by
            have : x % 2 + y % 2 < 2 := by omega
            omega
          rw [hdiv, hstep, Nat.testBit_or]
  intro l; rw [haux a b h, Nat.testBit_or]

/-- **Divisibility Lemma (§8.3)**: If `A ⊕ B = ZMod (h * 2^n)` (`h` odd, `n ≥ 1`),
and `S = (Finset.range n).filter (fun j => μ.testBit j)` where `μ = (setPoly E A).rootMultiplicity 1`,
then `2 ^ S.card ∣ A.card`. -/
private theorem two_pow_popcount_dvd_card {E : Type*} [Field E] [CharP E 2]
    {h n : ℕ} (hh : Odd h) (hn_pos : 1 ≤ n)
    (hsplits : ((Polynomial.X ^ h - 1 : E[X])).Splits)
    [NeZero (h * 2 ^ n)]
    {A B : Finset (ZMod (h * 2 ^ n))} (hAB : IsCyclicFactorization (h * 2 ^ n) A B) :
    let μ := (setPoly E A).rootMultiplicity 1
    2 ^ ((Finset.range n).filter (fun j => μ.testBit j)).card ∣ A.card := by
  classical
  let m := h * 2 ^ n
  let N := 2 ^ n
  let μ := (setPoly E A).rootMultiplicity 1
  let S : Finset ℕ := (Finset.range n).filter (fun j => μ.testBit j)
  have hh_pos : 0 < h := by rcases hh with ⟨r, rfl⟩; omega
  have hN_pos : 0 < N := pow_pos (by omega) n
  have : NeZero h := ⟨hh_pos.ne'⟩
  have : NeZero N := ⟨hN_pos.ne'⟩
  let a_fun : ZMod m → ZMod m := fun t => (hAB t).choose.1
  have ha_spec : ∀ t, ∃ b ∈ B, a_fun t ∈ A ∧ a_fun t + b = t := fun t => by
    obtain ⟨ha, hb, hab⟩ := (hAB t).choose_spec.1
    exact ⟨(hAB t).choose.2, hb, ha, hab⟩
  -- For any pattern `f : S → Bool`, define the integer offset `δ f = ∑ j ∈ S, if f j then 2^j else 0`.
  let δ : (S → Bool) → ℕ := fun f => ∑ j : S, if f j then 2 ^ j.1 else 0
  have hδ_bits : ∀ (T : Finset ℕ) (g : ℕ → Bool),
      (∀ j ∈ T, j < n) →
      (∑ j ∈ T, if g j then 2 ^ j else 0) < 2 ^ n ∧
      ∀ l : ℕ, (∑ j ∈ T, if g j then 2 ^ j else 0).testBit l =
        if l ∈ T then g l else false := by
    intro T g hT
    induction T using Finset.induction with
    | empty => simp
    | insert a T ha ih =>
      have ha_lt : a < n := hT a (Finset.mem_insert_self a T)
      obtain ⟨hT_lt, hT_bits⟩ := ih (fun j hj => hT j (Finset.mem_insert_of_mem hj))
      rw [Finset.sum_insert ha]
      by_cases hga : g a = true
      · rw [ite_eq_left hga]
        have hdisj : ∀ l, ¬((2 ^ a).testBit l = true ∧
            (∑ j ∈ T, if g j then 2 ^ j else 0).testBit l = true) := fun l ⟨h1, h2⟩ => by
          rw [Nat.testBit_two_pow] at h1
          have hla : a = l := by simpa using h1
          subst hla
          rw [hT_bits a, ite_eq_right ha] at h2
          exact Bool.false_ne_true h2
        have hbits : ∀ l, (2 ^ a + ∑ j ∈ T, if g j then 2 ^ j else 0).testBit l =
            if l ∈ insert a T then g l else false := fun l => by
          rw [testBit_add_of_disjoint hdisj l, Nat.testBit_two_pow, hT_bits l]
          by_cases hla : a = l
          · subst hla; simp [ha, hga]
          · simp [hla, Ne.symm hla]
        refine ⟨?_, hbits⟩
        by_contra hge; push Not at hge
        have hbit_lt : ∀ l, n ≤ l → (2 ^ a + ∑ j ∈ T, if g j then 2 ^ j else 0).testBit l = false :=
          fun l hl => by
            rw [hbits l, ite_eq_right]
            intro hm
            rcases Finset.mem_insert.mp hm with rfl | hmem
            · omega
            · have := hT l (Finset.mem_insert_of_mem hmem); omega
        have hlt := lt_pow_of_testBit_eq_false' hbit_lt
        exact not_lt_of_ge hge hlt
      · have hgf : g a = false := Bool.eq_false_iff.mpr hga
        rw [ite_eq_right hga, zero_add]
        refine ⟨hT_lt, fun l => ?_⟩
        rw [hT_bits l]
        by_cases hla : l = a
        · subst hla; simp [ha, hgf]
        · simp [hla]
  have hδ_props : ∀ f : S → Bool, δ f < N ∧
      ∀ l : ℕ, (δ f).testBit l = if h : l ∈ S then f ⟨l, h⟩ else false := by
    intro f
    let g : ℕ → Bool := fun l => if h : l ∈ S then f ⟨l, h⟩ else false
    have heq : δ f = ∑ j ∈ S, if g j then 2 ^ j else 0 := by
      rw [show δ f = _ from rfl]
      refine Finset.sum_bij (fun j _ => j.1) (fun j _ => j.2)
        (fun _ _ _ _ h => Subtype.ext h) (fun j hj => ⟨⟨j, hj⟩, Finset.mem_univ _, rfl⟩)
        (fun j _ => by simp [g, j.2])
    rw [heq]
    obtain ⟨h1, h2⟩ := hδ_bits S g (fun j hj => Finset.mem_range.mp (Finset.mem_filter.mp hj).1)
    exact ⟨h1, fun l => by rw [h2 l]; by_cases hl : l ∈ S <;> simp [g, hl]⟩
  -- For fixed `t₀ : ZMod m`, `f ↦ (fun j : S => (a_fun (t₀ + h * δ f)).val.testBit j.1)` is bijective!
  have hbij_pat : ∀ t₀ : ZMod m,
      Function.Bijective (fun f : S → Bool => fun j : S =>
        (a_fun (t₀ + ((h * δ f : ℕ) : ZMod m))).val.testBit j.1) := by
    intro t₀
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨?_, rfl⟩
    intro f1 f2 hfeq
    by_contra hne
    have hex : ∃ j : ℕ, j ∈ S ∧ (∃ h : j ∈ S, f1 ⟨j, h⟩ ≠ f2 ⟨j, h⟩) := by
      by_contra hall; push Not at hall
      exact hne (funext fun ⟨j, hj⟩ => Classical.byContradiction fun hd => hd (hall j hj hj))
    let D : Finset ℕ := S.filter (fun j => ∃ h : j ∈ S, f1 ⟨j, h⟩ ≠ f2 ⟨j, h⟩)
    have hDne : D.Nonempty := by
      obtain ⟨j, hjS, hdiff⟩ := hex; exact ⟨j, Finset.mem_filter.mpr ⟨hjS, hdiff⟩⟩
    let j₀ := D.min' hDne
    have hj₀_D : j₀ ∈ D := Finset.min'_mem D hDne
    have hj₀_S : j₀ ∈ S := (Finset.mem_filter.mp hj₀_D).1
    have hj₀_lt : j₀ < n := Finset.mem_range.mp (Finset.mem_filter.mp hj₀_S).1
    have hj₀_mu : μ.testBit j₀ = true := (Finset.mem_filter.mp hj₀_S).2
    have hj₀_diff : f1 ⟨j₀, hj₀_S⟩ ≠ f2 ⟨j₀, hj₀_S⟩ := (Finset.mem_filter.mp hj₀_D).2.choose_spec
    have hagree : ∀ l < j₀, (δ f1).testBit l = (δ f2).testBit l := fun l hl => by
      rw [(hδ_props f1).2 l, (hδ_props f2).2 l]
      split_ifs with hlS
      · by_contra hd
        have hlD : l ∈ D := Finset.mem_filter.mpr ⟨hlS, ⟨hlS, hd⟩⟩
        have := Finset.min'_le D l hlD; omega
      · rfl
    -- Cleanly WLOG `δ f1 < δ f2` (by ordering on `ℕ`, since `δ f1 ≠ δ f2`):
    have hδ_ne : δ f1 ≠ δ f2 := fun he => by
      have := congrArg (fun x => x.testBit j₀) he
      rw [(hδ_props f1).2 j₀, (hδ_props f2).2 j₀, dite_eq_left hj₀_S, dite_eq_left hj₀_S] at this
      exact hj₀_diff this
    have hpair : ∀ (g1 g2 : S → Bool), δ g1 < δ g2 →
        (∀ l < j₀, (δ g1).testBit l = (δ g2).testBit l) →
        (δ g1).testBit j₀ ≠ (δ g2).testBit j₀ →
        (∀ j : S, (a_fun (t₀ + ((h * δ g1 : ℕ) : ZMod m))).val.testBit j.1 =
          (a_fun (t₀ + ((h * δ g2 : ℕ) : ZMod m))).val.testBit j.1) → False := by
      intro g1 g2 hlt hag hdb hg_eq
      have hmod_eq : δ g1 % 2 ^ j₀ = δ g2 % 2 ^ j₀ := by
        apply Nat.eq_of_testBit_eq; intro l
        by_cases hl : l < j₀
        · rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]; simp only [hl, decide_true, Bool.true_and, hag l hl]
        · rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]; simp only [hl, decide_false, Bool.false_and]
      let c := δ g2 / 2 ^ j₀ - δ g1 / 2 ^ j₀
      have hsub_eq : δ g2 = δ g1 + c * 2 ^ j₀ := by
        have h1 := (Nat.div_add_mod (δ g1) (2 ^ j₀)).symm
        have h2 := (Nat.div_add_mod (δ g2) (2 ^ j₀)).symm
        have hle_d : δ g1 / 2 ^ j₀ ≤ δ g2 / 2 ^ j₀ := Nat.div_le_div_right (le_of_lt hlt)
        calc δ g2 = 2 ^ j₀ * (δ g2 / 2 ^ j₀) + δ g2 % 2 ^ j₀ := h2
          _ = 2 ^ j₀ * (δ g1 / 2 ^ j₀ + c) + δ g1 % 2 ^ j₀ := by
              rw [hmod_eq, show δ g1 / 2 ^ j₀ + c = δ g2 / 2 ^ j₀ by dsimp [c]; omega]
          _ = (2 ^ j₀ * (δ g1 / 2 ^ j₀) + δ g1 % 2 ^ j₀) + c * 2 ^ j₀ := by ring
          _ = δ g1 + c * 2 ^ j₀ := by rw [← h1]
      have hc_odd : Odd c := by
        rw [Nat.odd_iff]
        have h1 : (δ g1).testBit j₀ = decide (δ g1 / 2 ^ j₀ % 2 = 1) := by
          rw [Nat.testBit_eq_decide_div_mod_eq]
        have h2 : (δ g2).testBit j₀ = decide (δ g2 / 2 ^ j₀ % 2 = 1) := by
          rw [Nat.testBit_eq_decide_div_mod_eq]
        rw [h1, h2] at hdb
        have hle_d : δ g1 / 2 ^ j₀ ≤ δ g2 / 2 ^ j₀ := Nat.div_le_div_right (le_of_lt hlt)
        dsimp [c]
        have hm1 := Nat.mod_two_eq_zero_or_one (δ g1 / 2 ^ j₀)
        have hm2 := Nat.mod_two_eq_zero_or_one (δ g2 / 2 ^ j₀)
        rcases hm1 with h' | h' <;> rcases hm2 with h'' | h'' <;> simp_all <;> omega
      have hshift := (binary_digit_shift hh hn_pos hsplits hAB a_fun ha_spec hj₀_lt).1 c
        (t₀ + ((h * δ g1 : ℕ) : ZMod m))
      have heq_arg : (t₀ + ((h * δ g1 : ℕ) : ZMod m)) + ((c * (h * 2 ^ j₀) : ℕ) : ZMod m) =
          t₀ + ((h * δ g2 : ℕ) : ZMod m) := by
        rw [hsub_eq, mul_add, Nat.cast_add, ← add_assoc]
        congr 2; ring
      rw [heq_arg, hj₀_mu, show decide (Odd c) = true by simp [hc_odd]] at hshift
      have hsame := hg_eq ⟨j₀, hj₀_S⟩
      rw [hsame] at hshift
      cases (a_fun (t₀ + ((h * δ g1 : ℕ) : ZMod m))).val.testBit j₀ <;> simp at hshift
    rcases lt_or_gt_of_ne hδ_ne with hlt | hgt
    · exact hpair f1 f2 hlt hagree
        (by rw [(hδ_props f1).2, (hδ_props f2).2, dite_eq_left hj₀_S, dite_eq_left hj₀_S]; exact hj₀_diff)
        (fun j => congrFun hfeq j)
    · exact hpair f2 f1 hgt (fun l hl => (hagree l hl).symm)
        (by rw [(hδ_props f1).2, (hδ_props f2).2, dite_eq_left hj₀_S, dite_eq_left hj₀_S]; exact Ne.symm hj₀_diff)
        (fun j => (congrFun hfeq j).symm)
  -- Parametrize `ZMod m` by `(u : ZMod h, v₀ : {v : ZMod N // ∀ j ∈ S, v.val.testBit j = false}, f : S → Bool)`.
  let Base := {v : ZMod N // ∀ j ∈ S, v.val.testBit j = false}
  let φ : (ZMod h × Base) × (S → Bool) → ZMod m := fun ⟨⟨u, v₀⟩, f⟩ =>
    ((u.val * N + v₀.1.val * h + h * δ f : ℕ) : ZMod m)
  have hφ_bij : Function.Bijective φ := by
    have hcop : Nat.Coprime h N :=
      Nat.Coprime.pow_right n (Nat.prime_two.coprime_iff_not_dvd.mpr
        (by rw [← even_iff_two_dvd]; exact Nat.not_even_iff_odd.mpr hh)).symm
    have hcard_base : Fintype.card Base * Fintype.card (S → Bool) = N := by
      let ψ : Base × (S → Bool) → ZMod N := fun ⟨v₀, f⟩ => ((v₀.1.val + δ f : ℕ) : ZMod N)
      have hψ_bij : Function.Bijective ψ := by
        constructor
        · rintro ⟨v1, f1⟩ ⟨v2, f2⟩ heq
          have hdisj : ∀ (v : Base) (f : S → Bool) l,
              ¬(v.1.val.testBit l = true ∧ (δ f).testBit l = true) := fun v f l ⟨h1, h2⟩ => by
            rw [(hδ_props f).2 l] at h2
            split_ifs at h2 with hlS
            · rw [v.2 l hlS] at h1; exact Bool.false_ne_true h1
          have hlt_N : ∀ (v : Base) (f : S → Bool), v.1.val + δ f < N := fun v f => by
            by_contra hge; push Not at hge
            have hb : ∀ l, n ≤ l → (v.1.val + δ f).testBit l = false := fun l hl => by
              rw [testBit_add_of_disjoint (hdisj v f) l,
                Nat.testBit_lt_two_pow (lt_of_lt_of_le v.1.val_lt (Nat.pow_le_pow_right (by omega) hl)),
                Nat.testBit_lt_two_pow (lt_of_lt_of_le (hδ_props f).1 (Nat.pow_le_pow_right (by omega) hl))]
              rfl
            exact not_lt_of_ge hge (lt_pow_of_testBit_eq_false' hb)
          have hval : v1.1.val + δ f1 = v2.1.val + δ f2 := by
            have := congrArg ZMod.val heq
            rwa [ZMod.val_natCast, ZMod.val_natCast,
              Nat.mod_eq_of_lt (hlt_N v1 f1), Nat.mod_eq_of_lt (hlt_N v2 f2)] at this
          have hbits : ∀ l, (v1.1.val.testBit l || (δ f1).testBit l) =
              (v2.1.val.testBit l || (δ f2).testBit l) := fun l => by
            rw [← testBit_add_of_disjoint (hdisj v1 f1) l,
              ← testBit_add_of_disjoint (hdisj v2 f2) l, hval]
          have hf_eq : f1 = f2 := funext fun ⟨j, hjS⟩ => by
            have := hbits j
            rw [v1.2 j hjS, v2.2 j hjS, (hδ_props f1).2 j, (hδ_props f2).2 j,
              dite_eq_left hjS, dite_eq_left hjS] at this
            simpa using this
          subst hf_eq
          have hv_eq : v1 = v2 := Subtype.ext (by
            apply ZMod.val_injective; omega)
          exact Prod.ext hv_eq rfl
        · intro v
          let f : S → Bool := fun j => v.val.testBit j.1
          let T := Finset.range n \ S
          let w := ∑ j ∈ T, if v.val.testBit j then 2 ^ j else 0
          obtain ⟨hw_lt, hw_bits⟩ := hδ_bits T v.val.testBit
            (fun j hj => Finset.mem_range.mp (Finset.mem_sdiff.mp hj).1)
          have hdisj_wf : ∀ l, ¬(w.testBit l = true ∧ (δ f).testBit l = true) := fun l ⟨h1, h2⟩ => by
            rw [hw_bits l] at h1; rw [(hδ_props f).2 l] at h2
            by_cases hlS : l ∈ S
            · have : l ∉ T := fun ht => (Finset.mem_sdiff.mp ht).2 hlS
              rw [ite_eq_right this] at h1; exact Bool.false_ne_true h1
            · rw [dite_eq_right hlS] at h2; exact Bool.false_ne_true h2
          have hw_add : w + δ f = v.val := by
            apply Nat.eq_of_testBit_eq; intro l
            rw [testBit_add_of_disjoint hdisj_wf l, hw_bits l, (hδ_props f).2 l]
            by_cases hlS : l ∈ S
            · have hnt : l ∉ T := fun ht => (Finset.mem_sdiff.mp ht).2 hlS
              rw [ite_eq_right hnt, dite_eq_left hlS]; simp [f]
            · rw [dite_eq_right hlS, Bool.or_false]
              by_cases hln : l < n
              · have ht : l ∈ T := Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hln, hlS⟩
                rw [ite_eq_left ht]
              · have hnt : l ∉ T := fun ht => hln (Finset.mem_range.mp (Finset.mem_sdiff.mp ht).1)
                rw [ite_eq_right hnt]
                symm
                exact Nat.testBit_lt_two_pow (lt_of_lt_of_le v.val_lt (Nat.pow_le_pow_right (by omega) (by omega)))
          let v₀ : Base := ⟨(w : ZMod N), fun j hjS => by
            have hnt : j ∉ T := fun ht => (Finset.mem_sdiff.mp ht).2 hjS
            rw [ZMod.val_natCast, Nat.mod_eq_of_lt hw_lt, hw_bits j, ite_eq_right hnt]⟩
          refine ⟨(v₀, f), ?_⟩
          show ((v₀.1.val + δ f : ℕ) : ZMod N) = v
          rw [show v₀.1.val = w by rw [ZMod.val_natCast, Nat.mod_eq_of_lt hw_lt],
            hw_add, ZMod.natCast_zmod_val]
      have := Fintype.card_of_bijective hψ_bij
      simpa [Fintype.card_prod, ZMod.card] using this
    have hcard_eq : Fintype.card ((ZMod h × Base) × (S → Bool)) = Fintype.card (ZMod m) := by
      rw [Fintype.card_prod, Fintype.card_prod, mul_assoc, hcard_base, ZMod.card, ZMod.card]
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨?_, hcard_eq⟩
    rintro ⟨⟨u1, v1⟩, f1⟩ ⟨⟨u2, v2⟩, f2⟩ heq
    have hmod_m : u1.val * N + v1.1.val * h + h * δ f1 ≡
        u2.val * N + v2.1.val * h + h * δ f2 [MOD m] := by
      have := congrArg ZMod.val heq
      rwa [ZMod.val_natCast, ZMod.val_natCast] at this
    have hu_eq : u1 = u2 := by
      have hmod_h : u1.val * N ≡ u2.val * N [MOD h] := by
        have h1 := hmod_m.of_dvd (dvd_mul_right h N)
        have : ∀ a b c : ℕ, (a + b * h + h * c) % h = a % h := fun a b c => by
          rw [show a + b * h + h * c = a + h * (b + c) by ring, Nat.add_mul_mod_self_left]
        simpa [Nat.ModEq, this] using h1
      have := hmod_h.cancel_right_of_coprime (c := N) hcop
      apply ZMod.val_injective
      simpa [Nat.ModEq, Nat.mod_eq_of_lt u1.val_lt, Nat.mod_eq_of_lt u2.val_lt] using this
    have hvf_eq : v1.1.val + δ f1 ≡ v2.1.val + δ f2 [MOD N] := by
      have h1 := hmod_m.of_dvd (dvd_mul_left N h)
      have h2 : (u1.val * N + (v1.1.val + δ f1) * h) % N =
          (u2.val * N + (v2.1.val + δ f2) * h) % N := by
        have e1 : u1.val * N + (v1.1.val + δ f1) * h = u1.val * N + v1.1.val * h + h * δ f1 := by ring
        have e2 : u2.val * N + (v2.1.val + δ f2) * h = u2.val * N + v2.1.val * h + h * δ f2 := by ring
        rw [e1, e2]; exact h1
      rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right] at h2
      have hmod_N : (v1.1.val + δ f1) * h ≡ (v2.1.val + δ f2) * h [MOD N] := h2
      exact hmod_N.cancel_right_of_coprime (c := h) hcop.symm
    have hdisj : ∀ (v : Base) (f : S → Bool) l,
        ¬(v.1.val.testBit l = true ∧ (δ f).testBit l = true) := fun v f l ⟨h1, h2⟩ => by
      rw [(hδ_props f).2 l] at h2
      split_ifs at h2 with hlS
      · rw [v.2 l hlS] at h1; exact Bool.false_ne_true h1
    have hlt_N : ∀ (v : Base) (f : S → Bool), v.1.val + δ f < N := fun v f => by
      by_contra hge; push Not at hge
      have hb : ∀ l, n ≤ l → (v.1.val + δ f).testBit l = false := fun l hl => by
        rw [testBit_add_of_disjoint (hdisj v f) l,
          Nat.testBit_lt_two_pow (lt_of_lt_of_le v.1.val_lt (Nat.pow_le_pow_right (by omega) hl)),
          Nat.testBit_lt_two_pow (lt_of_lt_of_le (hδ_props f).1 (Nat.pow_le_pow_right (by omega) hl))]
        rfl
      exact not_lt_of_ge hge (lt_pow_of_testBit_eq_false' hb)
    have hval : v1.1.val + δ f1 = v2.1.val + δ f2 := by
      simpa [Nat.ModEq, Nat.mod_eq_of_lt (hlt_N v1 f1), Nat.mod_eq_of_lt (hlt_N v2 f2)] using hvf_eq
    have hbits : ∀ l, (v1.1.val.testBit l || (δ f1).testBit l) =
        (v2.1.val.testBit l || (δ f2).testBit l) := fun l => by
      rw [← testBit_add_of_disjoint (hdisj v1 f1) l,
        ← testBit_add_of_disjoint (hdisj v2 f2) l, hval]
    have hf_eq : f1 = f2 := funext fun ⟨j, hjS⟩ => by
      have := hbits j
      rw [v1.2 j hjS, v2.2 j hjS, (hδ_props f1).2 j, (hδ_props f2).2 j,
        dite_eq_left hjS, dite_eq_left hjS] at this
      simpa using this
    subst hu_eq; subst hf_eq
    exact Prod.ext (Prod.ext rfl (Subtype.ext (ZMod.val_injective N (Nat.add_right_cancel hval)))) rfl
  -- Count how many `t : ZMod m` give pattern `p : S → Bool` in `a_fun t`!
  let pat : ZMod m → (S → Bool) := fun x j => x.val.testBit j.1
  have hcount_t : ∀ p : S → Bool,
      (Finset.univ.filter (fun t : ZMod m => pat (a_fun t) = p)).card =
      Fintype.card (ZMod h × Base) := by
    intro p
    have hcard_eq : (Finset.univ.filter (fun t : ZMod m => pat (a_fun t) = p)).card =
        (Finset.univ.filter (fun x : (ZMod h × Base) × (S → Bool) => pat (a_fun (φ x)) = p)).card := by
      refine Finset.card_bij (fun t _ => Function.surjInv hφ_bij.2 t) ?_ ?_ ?_
      · intro t ht
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
        rwa [Function.surjInv_eq hφ_bij.2 t]
      · intro t1 _ t2 _ heq
        have := congrArg φ heq
        rwa [Function.surjInv_eq hφ_bij.2 t1, Function.surjInv_eq hφ_bij.2 t2] at this
      · intro x hx
        refine ⟨φ x, ?_, hφ_bij.1 (Function.surjInv_eq hφ_bij.2 (φ x))⟩
        simpa using hx
    rw [hcard_eq]
    have hcard_ub : (Finset.univ.filter (fun x : (ZMod h × Base) × (S → Bool) => pat (a_fun (φ x)) = p)).card =
        (Finset.univ : Finset (ZMod h × Base)).card := by
      symm
      refine Finset.card_bij (fun ub _ => (ub, Function.surjInv (hbij_pat
          ((ub.1.val * N + ub.2.1.val * h : ℕ) : ZMod m)).2 p)) ?_ ?_ ?_
      · intro ub _
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hspec := Function.surjInv_eq (hbij_pat
          ((ub.1.val * N + ub.2.1.val * h : ℕ) : ZMod m)).2 p
        have hφ_eq : φ (ub, Function.surjInv (hbij_pat
            ((ub.1.val * N + ub.2.1.val * h : ℕ) : ZMod m)).2 p) =
            ((ub.1.val * N + ub.2.1.val * h : ℕ) : ZMod m) +
              ((h * δ (Function.surjInv (hbij_pat
                ((ub.1.val * N + ub.2.1.val * h : ℕ) : ZMod m)).2 p) : ℕ) : ZMod m) := by
          simp [φ, Nat.cast_add]
        rw [hφ_eq]; exact hspec
      · intro ub1 _ ub2 _ heq; exact congrArg Prod.fst heq
      · rintro ⟨ub, f⟩ hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        refine ⟨ub, Finset.mem_univ _, Prod.ext rfl ?_⟩
        apply (hbij_pat ((ub.1.val * N + ub.2.1.val * h : ℕ) : ZMod m)).1
        have hfn := Function.surjInv_eq (hbij_pat ((ub.1.val * N + ub.2.1.val * h : ℕ) : ZMod m)).2 p
        have hφ_eq : φ (ub, f) = ((ub.1.val * N + ub.2.1.val * h : ℕ) : ZMod m) +
            ((h * δ f : ℕ) : ZMod m) := by simp [φ, Nat.cast_add]
        rw [hφ_eq] at hx
        exact hfn.trans hx.symm
    exact hcard_ub.trans rfl
  -- Each `a ∈ A` appears `B.card` times as `a_fun t`, so `B.card * #{a ∈ A | pat a = p}` is independent of `p`!
  have hB_pos : 0 < B.card := by
    obtain ⟨b₀, hb₀, _, _⟩ := ha_spec 0
    exact Finset.card_pos.mpr ⟨b₀, hb₀⟩
  have hcount_a : ∀ p : S → Bool,
      B.card * (A.filter (fun a => pat a = p)).card = Fintype.card (ZMod h × Base) := by
    intro p
    rw [← hcount_t p]
    have hbij : (Finset.univ.filter (fun t : ZMod m => pat (a_fun t) = p)).card =
        ((A.filter (fun a => pat a = p)) ×ˢ B).card := by
      refine Finset.card_bij (fun t _ => (a_fun t, t - a_fun t)) ?_ ?_ ?_
      · intro t ht
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
        obtain ⟨b, hb, ha, hsum⟩ := ha_spec t
        refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨ha, ht⟩, ?_⟩
        have hsub : t - a_fun t = b := (eq_sub_of_add_eq' hsum).symm
        rwa [hsub]
      · intro t1 _ t2 _ heq
        have h1 : a_fun t1 = a_fun t2 := (Prod.mk.inj heq).1
        have h2 : t1 - a_fun t1 = t2 - a_fun t2 := (Prod.mk.inj heq).2
        rw [h1] at h2
        exact sub_left_inj.mp h2
      · rintro ⟨a, b⟩ hab
        obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
        obtain ⟨haA, hpa⟩ := Finset.mem_filter.mp ha
        refine ⟨a + b, ?_, ?_⟩
        · obtain ⟨b', hb', ha', hsum'⟩ := ha_spec (a + b)
          obtain ⟨_, _, huniq⟩ := hAB (a + b)
          have hpair := (huniq (a_fun (a + b), b') ⟨ha', hb', hsum'⟩).trans
            (huniq (a, b) ⟨haA, hb, rfl⟩).symm
          have haf : a_fun (a + b) = a := congrArg Prod.fst hpair
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, haf, hpa]
        · obtain ⟨b', hb', ha', hsum'⟩ := ha_spec (a + b)
          obtain ⟨_, _, huniq⟩ := hAB (a + b)
          have hpair := (huniq (a_fun (a + b), b') ⟨ha', hb', hsum'⟩).trans
            (huniq (a, b) ⟨haA, hb, rfl⟩).symm
          have haf : a_fun (a + b) = a := congrArg Prod.fst hpair
          exact Prod.ext haf (by rw [haf]; ring)
    rw [hbij, Finset.card_product, mul_comm]
  have hconst : ∀ p : S → Bool,
      (A.filter (fun a => pat a = p)).card = (A.filter (fun a => pat a = fun _ => false)).card :=
    fun p => Nat.eq_of_mul_eq_mul_left hB_pos ((hcount_a p).trans (hcount_a (fun _ => false)).symm)
  have hsum_A : A.card = ∑ p : S → Bool, (A.filter (fun a => pat a = p)).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext a; simp
    · intro p1 _ p2 _ hne
      exact Finset.disjoint_filter.mpr fun a _ h1 h2 => hne (h1.symm.trans h2)
  rw [hsum_A]
  simp_rw [hconst]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_coe, smul_eq_mul]
  exact dvd_mul_right _ _

/-- If `A, B ⊆ ZMod m` satisfy `A.card * B.card = m` and `setPoly E A * setPoly E B ≡ polyJ E m`
modulo `X^m - 1` over a field `E` of characteristic 2, then `IsCyclicFactorization m A B`. -/
private theorem isCyclicFactorization_of_dvd_polyJ {E : Type*} [Field E] [CharP E 2]
    {m : ℕ} [NeZero m] {A B : Finset (ZMod m)}
    (hcard : A.card * B.card = m)
    (hdvd : (Polynomial.X ^ m - 1 : E[X]) ∣ (setPoly E A * setPoly E B - polyJ E m)) :
    IsCyclicFactorization m A B := by
  let fiber : ZMod m → Finset (ZMod m × ZMod m) := fun t =>
    (A ×ˢ B).filter (fun p => p.1 + p.2 = t)
  have hpos : ∀ t : ZMod m, 1 ≤ (fiber t).card := fun t => by
    have hc := circCoeff_eq_zero_of_dvd m hdvd t
    rw [circCoeff_sub, circCoeff_polyJ, sub_eq_zero, circCoeff_mul] at hc
    have hsum : circCoeff m (setPoly E A * setPoly E B) t = ((fiber t).card : E) := by
      rw [circCoeff_mul]
      have h1 : ∑ p ∈ Finset.univ.filter (fun p : ZMod m × ZMod m => p.1 + p.2 = t),
          circCoeff m (setPoly E A) p.1 * circCoeff m (setPoly E B) p.2 =
          ∑ p ∈ fiber t, (1 : E) := by
        rw [Finset.sum_congr rfl fun p _ => by
          rw [circCoeff_setPoly, circCoeff_setPoly]]
        have hsub : fiber t ⊆ Finset.univ.filter (fun p : ZMod m × ZMod m => p.1 + p.2 = t) :=
          fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩
        rw [← Finset.sum_subset hsub (fun p hp hnp => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
          have hnot : ¬(p.1 ∈ A ∧ p.2 ∈ B) :=
            fun h => hnp (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr h, hp⟩)
          by_cases hA : p.1 ∈ A
          · have hB : p.2 ∉ B := fun hb => hnot ⟨hA, hb⟩
            rw [ite_eq_left hA, ite_eq_right hB, mul_zero]
          · rw [ite_eq_right hA, zero_mul])]
        refine Finset.sum_congr rfl fun p hp => ?_
        obtain ⟨hmem, _⟩ := Finset.mem_filter.mp hp
        obtain ⟨hA, hB⟩ := Finset.mem_product.mp hmem
        rw [ite_eq_left hA, ite_eq_left hB, mul_one]
      rw [h1, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcast : ((fiber t).card : E) = 1 := by
      rw [← hsum, circCoeff_mul]; exact hc
    by_contra hlt
    have h0 : (fiber t).card = 0 := by omega
    rw [h0, Nat.cast_zero] at hcast
    exact zero_ne_one hcast
  have hsum_card : ∑ t : ZMod m, (fiber t).card = m := by
    rw [← Finset.card_biUnion]
    · have hun : Finset.univ.biUnion fiber = A ×ˢ B := by
        ext p; simp [fiber]
      rw [hun, Finset.card_product, hcard]
    · intro t1 _ t2 _ hne
      exact Finset.disjoint_filter.mpr fun p _ h1 h2 => hne (h1.symm.trans h2)
  have hcard_one : ∀ t : ZMod m, (fiber t).card = 1 := fun t => by
    by_contra hne
    have hgt : 2 ≤ (fiber t).card := by have := hpos t; omega
    have hsum_ge : m + 1 ≤ ∑ s : ZMod m, (fiber s).card := by
      have hsub := Finset.add_sum_erase Finset.univ (fun s : ZMod m => (fiber s).card) (Finset.mem_univ t)
      have hrest : (Finset.univ.erase t).card ≤ ∑ s ∈ Finset.univ.erase t, (fiber s).card :=
        calc (Finset.univ.erase t).card = ∑ _ ∈ Finset.univ.erase t, 1 := by simp
          _ ≤ ∑ s ∈ Finset.univ.erase t, (fiber s).card := Finset.sum_le_sum fun s _ => hpos s
      have hec : (Finset.univ.erase t).card = m - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ t), Finset.card_univ, ZMod.card]
      have hm_pos : 1 ≤ m := NeZero.pos m
      omega
    omega
  intro t
  obtain ⟨p₀, hp₀⟩ := Finset.card_eq_one.mp (hcard_one t)
  refine ⟨p₀, ?_, fun q hq => ?_⟩
  · have hm : p₀ ∈ fiber t := hp₀ ▸ Finset.mem_singleton_self p₀
    simp only [fiber, Finset.mem_filter, Finset.mem_product] at hm
    exact ⟨hm.1.1, hm.1.2, hm.2⟩
  · have hm : q ∈ fiber t := by
      simp only [fiber, Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨hq.1, hq.2.1⟩, hq.2.2⟩
    rw [hp₀] at hm
    exact Finset.mem_singleton.mp hm

/-- Dilation preserves divisibility of `f * g` by `X^m - 1` and of `f * g - polyJ E m` by `X^m - 1`
in characteristic 2, when `k` is odd and `k ≡ 1 [MOD h]` (`m = h * 2^n`). -/
private theorem dilation_preserves_zero_and_J {E : Type*} [Field E] [CharP E 2]
    {h n k : ℕ} (hh : Odd h) (hn_pos : 1 ≤ n)
    (hsplits : ((Polynomial.X ^ h - 1 : E[X])).Splits)
    (hk_odd : Odd k) (hk_mod : k ≡ 1 [MOD h])
    {f g : E[X]} :
    let m := h * 2 ^ n
    ((Polynomial.X ^ m - 1 : E[X]) ∣ f * g →
      (Polynomial.X ^ m - 1 : E[X]) ∣ f.comp (Polynomial.X ^ k) * g) ∧
    ((Polynomial.X ^ m - 1 : E[X]) ∣ f * g - polyJ E m →
      (Polynomial.X ^ m - 1 : E[X]) ∣ f.comp (Polynomial.X ^ k) * g - polyJ E m) := by
  let m := h * 2 ^ n
  let N := 2 ^ n
  have hh_pos : 0 < h := by rcases hh with ⟨t, rfl⟩; omega
  have hN_pos : 0 < N := pow_pos (by omega) n
  have hN_ge : 2 ≤ N := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hn_pos
  have hm_pos : 0 < m := Nat.mul_pos hh_pos hN_pos
  have hXm_eq : (Polynomial.X ^ m - 1 : E[X]) = (Polynomial.X ^ h - 1 : E[X]) ^ N :=
    X_pow_mul_two_pow_sub_one h n
  have hXh_sep : (Polynomial.X ^ h - 1 : E[X]).Separable := X_pow_odd_sub_one_separable hh
  have hsplits_m : (Polynomial.X ^ m - 1 : E[X]).Splits := by
    rw [hXm_eq]; exact hsplits.pow N
  have hmon : (Polynomial.X ^ m - 1 : E[X]).Monic := by
    have := Polynomial.monic_X_pow_sub_C (1 : E) hm_pos.ne'
    rwa [Polynomial.C_1] at this
  have hdiv_all : ∀ {p : E[X]},
      (∀ α : E, α ^ h = 1 → (Polynomial.X - Polynomial.C α) ^ N ∣ p) →
      (Polynomial.X ^ m - 1 : E[X]) ∣ p := fun {p} hp => by
    classical
    by_cases hp0 : p = 0
    · subst hp0; exact dvd_zero _
    rw [hsplits_m.dvd_iff_roots_le_roots hmon.ne_zero hp0, Multiset.le_iff_count]
    intro α
    by_cases hmem : α ∈ (Polynomial.X ^ m - 1 : E[X]).roots
    · have hrt_m : (Polynomial.X ^ m - 1 : E[X]).IsRoot α := (Polynomial.mem_roots hmon.ne_zero).mp hmem
      have hrt_h : (Polynomial.X ^ h - 1 : E[X]).IsRoot α := by
        rw [hXm_eq] at hrt_m
        have : (α ^ h - 1) ^ N = 0 := by simpa [Polynomial.IsRoot] using hrt_m
        simpa [Polynomial.IsRoot] using eq_zero_of_pow_eq_zero this
      have hαh : α ^ h = 1 := sub_eq_zero.mp (by simpa [Polynomial.IsRoot] using hrt_h)
      have hmult_h : (Polynomial.X ^ h - 1 : E[X]).rootMultiplicity α = 1 := by
        have h1 := Polynomial.rootMultiplicity_le_one_of_separable hXh_sep α
        have h2 := (Polynomial.rootMultiplicity_pos (by
          have := Polynomial.X_pow_sub_C_ne_zero hh_pos (1 : E); rwa [Polynomial.C_1] at this)).mpr hrt_h
        omega
      have hmult_m : (Polynomial.X ^ m - 1 : E[X]).rootMultiplicity α = N := by
        rw [hXm_eq, rootMultiplicity_pow', hmult_h, mul_one]
      rw [Polynomial.count_roots, hmult_m, Polynomial.count_roots]
      exact (Polynomial.le_rootMultiplicity_iff hp0).mpr (hp α hαh)
    · simp [Multiset.count_eq_zero.mpr hmem]
  have hmult_m : ∀ α : E, α ^ h = 1 → (Polynomial.X ^ m - 1 : E[X]).rootMultiplicity α = N := by
    intro α hαh
    have hrt_h : (Polynomial.X ^ h - 1 : E[X]).IsRoot α := by
      simpa [Polynomial.IsRoot] using sub_eq_zero.mpr hαh
    have h1 := Polynomial.rootMultiplicity_le_one_of_separable hXh_sep α
    have h2 := (Polynomial.rootMultiplicity_pos (by
      have := Polynomial.X_pow_sub_C_ne_zero hh_pos (1 : E); rwa [Polynomial.C_1] at this)).mpr hrt_h
    rw [hXm_eq, rootMultiplicity_pow',
      show (Polynomial.X ^ h - 1 : E[X]).rootMultiplicity α = 1 by omega, mul_one]
  have hcomp_dvd : ∀ {α : E} {r : ℕ}, α ^ h = 1 →
      (Polynomial.X - Polynomial.C α) ^ r ∣ f →
      (Polynomial.X - Polynomial.C α) ^ r ∣ f.comp (Polynomial.X ^ k) := by
    intro α r hαh ⟨q, hq⟩
    obtain ⟨q', hq', _⟩ := comp_X_pow_preserves_leading hh hαh hk_odd hk_mod f r q hq
    exact ⟨q', hq'⟩
  have hdvd_split : ∀ {α : E} {p1 p2 : E[X]},
      (Polynomial.X - Polynomial.C α) ^ N ∣ p1 * p2 →
      ∃ r1 r2 : ℕ, N ≤ r1 + r2 ∧
        (Polynomial.X - Polynomial.C α) ^ r1 ∣ p1 ∧
        (Polynomial.X - Polynomial.C α) ^ r2 ∣ p2 := by
    intro α p1 p2 hd
    by_cases h1 : p1 = 0
    · subst h1; exact ⟨N, 0, by omega, dvd_zero _, by simp⟩
    by_cases h2 : p2 = 0
    · subst h2; exact ⟨0, N, by omega, by simp, dvd_zero _⟩
    have hle := (Polynomial.le_rootMultiplicity_iff (mul_ne_zero h1 h2)).mpr hd
    rw [Polynomial.rootMultiplicity_mul (mul_ne_zero h1 h2)] at hle
    exact ⟨p1.rootMultiplicity α, p2.rootMultiplicity α, hle,
      Polynomial.pow_rootMultiplicity_dvd p1 α,
      Polynomial.pow_rootMultiplicity_dvd p2 α⟩
  constructor
  · intro hd
    apply hdiv_all; intro α hαh
    have hα_dvd : (Polynomial.X - Polynomial.C α) ^ N ∣ f * g :=
      ((Polynomial.le_rootMultiplicity_iff hmon.ne_zero).mp (le_of_eq (hmult_m α hαh).symm)).trans hd
    obtain ⟨r1, r2, hsum, h1, h2⟩ := hdvd_split hα_dvd
    exact (pow_dvd_pow _ hsum).trans (by rw [pow_add]; exact mul_dvd_mul (hcomp_dvd hαh h1) h2)
  · intro hd
    have hpolyJ_mul : (Polynomial.X - 1 : E[X]) * polyJ E m = Polynomial.X ^ m - 1 := by
      unfold polyJ; exact mul_geom_sum (Polynomial.X : E[X]) m
    have hXh_fac : (Polynomial.X - 1 : E[X]) * polyJ E h = Polynomial.X ^ h - 1 := by
      unfold polyJ; exact mul_geom_sum (Polynomial.X : E[X]) h
    have hpolyJ_eq : polyJ E m = (Polynomial.X - 1 : E[X]) ^ (N - 1) * (polyJ E h) ^ N := by
      apply mul_left_cancel₀ (show (Polynomial.X - 1 : E[X]) ≠ 0 from by
        have := Polynomial.X_sub_C_ne_zero (1 : E); rwa [Polynomial.C_1] at this)
      rw [hpolyJ_mul, hXm_eq, ← hXh_fac, mul_pow, ← mul_assoc, ← pow_succ', show N - 1 + 1 = N by omega]
    apply hdiv_all; intro α hαh
    have hα_sub : (Polynomial.X - Polynomial.C α) ^ N ∣ (f * g - polyJ E m) :=
      ((Polynomial.le_rootMultiplicity_iff hmon.ne_zero).mp (le_of_eq (hmult_m α hαh).symm)).trans hd
    by_cases hα1 : α = 1
    · subst hα1
      have hJ_ev : ((polyJ E h) ^ N).eval 1 = 1 := by
        rw [Polynomial.eval_pow,
          show (polyJ E h).eval 1 = (h : E) by unfold polyJ; simp [eval_finset_sum']]
        have hh1 : (h : E) = 1 := by
          rcases hh with ⟨r, rfl⟩; push_cast
          rw [show (2 : E) = 0 from by exact_mod_cast CharP.cast_eq_zero E 2, zero_mul, zero_add]
        rw [hh1, one_pow]
      have hJ_dvd : (Polynomial.X - Polynomial.C 1) ^ (N - 1) ∣ polyJ E m := by
        rw [Polynomial.C_1, hpolyJ_eq]; exact dvd_mul_right _ _
      have hfg_dvd : (Polynomial.X - Polynomial.C 1) ^ (N - 1) ∣ f * g := by
        have := dvd_add ((pow_dvd_pow _ (Nat.sub_le N 1)).trans hα_sub) hJ_dvd
        simpa using this
      by_cases hf0 : f = 0
      · subst hf0
        exfalso
        have hJ_N : (Polynomial.X - Polynomial.C 1) ^ N ∣ polyJ E m := by
          simpa using hα_sub
        obtain ⟨d, hd'⟩ := hJ_N
        rw [Polynomial.C_1, hpolyJ_eq] at hd'
        have hq_eq : (polyJ E h) ^ N = (Polynomial.X - 1 : E[X]) * d := by
          apply mul_left_cancel₀ (show (Polynomial.X - 1 : E[X]) ^ (N - 1) ≠ 0 from
            pow_ne_zero _ (by have := Polynomial.X_sub_C_ne_zero (1 : E); rwa [Polynomial.C_1] at this))
          rw [← mul_assoc, ← pow_succ, show N - 1 + 1 = N by omega]; exact hd'
        have := congrArg (Polynomial.eval 1) hq_eq
        simp [hJ_ev] at this
      by_cases hg0 : g = 0
      · subst hg0
        exfalso
        have hJ_N : (Polynomial.X - Polynomial.C 1) ^ N ∣ polyJ E m := by
          simpa using hα_sub
        obtain ⟨d, hd'⟩ := hJ_N
        rw [Polynomial.C_1, hpolyJ_eq] at hd'
        have hq_eq : (polyJ E h) ^ N = (Polynomial.X - 1 : E[X]) * d := by
          apply mul_left_cancel₀ (show (Polynomial.X - 1 : E[X]) ^ (N - 1) ≠ 0 from
            pow_ne_zero _ (by have := Polynomial.X_sub_C_ne_zero (1 : E); rwa [Polynomial.C_1] at this))
          rw [← mul_assoc, ← pow_succ, show N - 1 + 1 = N by omega]; exact hd'
        have := congrArg (Polynomial.eval 1) hq_eq
        simp [hJ_ev] at this
      have hle := (Polynomial.le_rootMultiplicity_iff (mul_ne_zero hf0 hg0)).mpr hfg_dvd
      rw [Polynomial.rootMultiplicity_mul (mul_ne_zero hf0 hg0)] at hle
      let r1 := f.rootMultiplicity 1
      let r2 := g.rootMultiplicity 1
      obtain ⟨qf, hqf⟩ := Polynomial.pow_rootMultiplicity_dvd f 1
      obtain ⟨qg, hqg⟩ := Polynomial.pow_rootMultiplicity_dvd g 1
      obtain ⟨qf', hqf', hqf'_ev⟩ := comp_X_pow_preserves_leading hh (one_pow h) hk_odd hk_mod f r1 qf hqf
      by_cases hgt : N - 1 < r1 + r2
      · exfalso
        have hfg_N : (Polynomial.X - Polynomial.C 1) ^ N ∣ f * g := by
          rw [hqf, hqg]
          exact (pow_dvd_pow _ (by omega : N ≤ r1 + r2)).trans ⟨qf * qg, by rw [pow_add]; ring⟩
        have hJ_N : (Polynomial.X - Polynomial.C 1) ^ N ∣ polyJ E m := by
          have := dvd_sub hfg_N hα_sub; simpa using this
        obtain ⟨d, hd'⟩ := hJ_N
        rw [Polynomial.C_1, hpolyJ_eq] at hd'
        have hq_eq : (polyJ E h) ^ N = (Polynomial.X - 1 : E[X]) * d := by
          apply mul_left_cancel₀ (show (Polynomial.X - 1 : E[X]) ^ (N - 1) ≠ 0 from
            pow_ne_zero _ (by have := Polynomial.X_sub_C_ne_zero (1 : E); rwa [Polynomial.C_1] at this))
          rw [← mul_assoc, ← pow_succ, show N - 1 + 1 = N by omega]; exact hd'
        have := congrArg (Polynomial.eval 1) hq_eq
        simp [hJ_ev] at this
      · have heq_sum : r1 + r2 = N - 1 := by omega
        have hdiff_ev : (qf * qg - (polyJ E h) ^ N).eval 1 = 0 := by
          obtain ⟨d, hd'⟩ := hα_sub
          rw [Polynomial.C_1, hqf, hqg, Polynomial.C_1, hpolyJ_eq] at hd'
          have hq_eq : qf * qg - (polyJ E h) ^ N = (Polynomial.X - 1 : E[X]) * d := by
            apply mul_left_cancel₀ (show (Polynomial.X - 1 : E[X]) ^ (N - 1) ≠ 0 from
              pow_ne_zero _ (by have := Polynomial.X_sub_C_ne_zero (1 : E); rwa [Polynomial.C_1] at this))
            calc (Polynomial.X - 1 : E[X]) ^ (N - 1) * (qf * qg - polyJ E h ^ N)
                = ((Polynomial.X - 1) ^ r1 * qf) * ((Polynomial.X - 1) ^ r2 * qg) -
                    (Polynomial.X - 1) ^ (N - 1) * polyJ E h ^ N := by
                    rw [show (N - 1) = r1 + r2 from heq_sum.symm, pow_add]; ring
              _ = (Polynomial.X - 1) ^ N * d := hd'
              _ = (Polynomial.X - 1) ^ (N - 1) * ((Polynomial.X - 1) * d) := by
                    rw [← mul_assoc, ← pow_succ, show N - 1 + 1 = N by omega]
          rw [hq_eq, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
            Polynomial.eval_one, sub_self, zero_mul]
        have hdiff_ev' : (qf' * qg - (polyJ E h) ^ N).eval 1 = 0 := by
          rw [Polynomial.eval_sub, Polynomial.eval_mul, hqf'_ev]
          simpa [Polynomial.eval_sub, Polynomial.eval_mul] using hdiff_ev
        have hrt : (Polynomial.X - 1 : E[X]) ∣ (qf' * qg - (polyJ E h) ^ N) := by
          rw [show (1 : E[X]) = Polynomial.C 1 from Polynomial.C_1.symm,
            Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, hdiff_ev']
        obtain ⟨d, hd'⟩ := hrt
        refine ⟨d, ?_⟩
        rw [Polynomial.C_1, hqf', hqg, Polynomial.C_1, hpolyJ_eq]
        calc (Polynomial.X - 1 : E[X]) ^ r1 * qf' * ((Polynomial.X - 1) ^ r2 * qg) -
                (Polynomial.X - 1) ^ (N - 1) * polyJ E h ^ N
            = (Polynomial.X - 1) ^ (N - 1) * (qf' * qg - polyJ E h ^ N) := by
                rw [show (N - 1) = r1 + r2 from heq_sum.symm, pow_add]; ring
          _ = (Polynomial.X - 1) ^ (N - 1) * ((Polynomial.X - 1) * d) := by rw [hd']
          _ = (Polynomial.X - 1) ^ N * d := by
                rw [← mul_assoc, ← pow_succ, show N - 1 + 1 = N by omega]
    · have hα_J : (Polynomial.X - Polynomial.C α) ∣ polyJ E h := by
        have hd' : (Polynomial.X - Polynomial.C α) ∣ (Polynomial.X ^ h - 1 : E[X]) := by
          rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub,
            Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, hαh, sub_self]
        rw [← hXh_fac] at hd'
        have hcop : IsCoprime (Polynomial.X - Polynomial.C α) (Polynomial.X - 1 : E[X]) := by
          refine ⟨Polynomial.C (1 - α)⁻¹, -Polynomial.C (1 - α)⁻¹, ?_⟩
          have hne : (1 - α : E) ≠ 0 := sub_ne_zero.mpr (Ne.symm hα1)
          calc Polynomial.C (1 - α)⁻¹ * (Polynomial.X - Polynomial.C α) +
                  (-Polynomial.C (1 - α)⁻¹) * (Polynomial.X - 1)
              = Polynomial.C (1 - α)⁻¹ * (1 - Polynomial.C α) := by ring
            _ = Polynomial.C ((1 - α)⁻¹ * (1 - α)) := by rw [← Polynomial.C_1, ← map_sub, ← map_mul]
            _ = 1 := by rw [inv_mul_cancel₀ hne, map_one]
        exact hcop.dvd_of_dvd_mul_left hd'
      have hJ_dvd : (Polynomial.X - Polynomial.C α) ^ N ∣ polyJ E m := by
        rw [hpolyJ_eq]; exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hα_J N) _
      have hfg_dvd : (Polynomial.X - Polynomial.C α) ^ N ∣ f * g := by
        have := dvd_add hα_sub hJ_dvd; simpa using this
      obtain ⟨r1, r2, hsum, h1, h2⟩ := hdvd_split hfg_dvd
      exact dvd_sub ((pow_dvd_pow _ hsum).trans (by rw [pow_add]; exact mul_dvd_mul (hcomp_dvd hαh h1) h2)) hJ_dvd

/-- **Degree 4 Theorem (§8.2–8.4)**: No `DoubleCyclicFactorization m G` with `|Ω| = 4`
can lie entirely in `alternatingGroup` (i.e., without a 4-cycle)! -/
theorem degree_four_no_doubleCyclicFactorization {m : ℕ} [NeZero m]
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (hcard : Fintype.card Ω = 4)
    {G : Subgroup (Perm Ω)} (F : DoubleCyclicFactorization m G)
    (hno : ¬ HasFullCycle G) : False := by
  classical
  have : Nonempty Ω := Fintype.card_pos_iff.mp (by omega)
  let e4 : Ω ≃ Fin 4 := Fintype.equivFinOfCardEq hcard
  let G4 : Subgroup (Perm (Fin 4)) := G.map (Equiv.permCongrHom e4)
  have htrans4 : IsTransitivePerm G4 := fun x y => by
    have ht : F.g (F.pos (e4.symm y) - F.pos (e4.symm x)) (e4.symm x) = e4.symm y :=
      (F.g_spec _ _ _).mpr ⟨-F.pos (e4.symm x), F.pos_R _, F.pos (e4.symm y), F.pos_C _, by ring⟩
    exact ⟨e4.permCongr (F.g (F.pos (e4.symm y) - F.pos (e4.symm x))), ⟨F.g _, F.g_mem _, rfl⟩, by simp [Equiv.permCongr_apply, ht]⟩
  have hno4 : ¬ HasFullCycle G4 := fun ⟨_, ⟨u, hu, rfl⟩, hcyc⟩ =>
    hno ⟨u, hu, fun x y => by
      obtain ⟨k, hk⟩ := hcyc (e4 x) (e4 y)
      refine ⟨k, ?_⟩
      change ((Equiv.permCongrHom e4 u) ^ k) (e4 x) = e4 y at hk
      rw [← map_pow] at hk
      have hk' : e4.permCongr (u ^ k) (e4 x) = e4 y := hk
      have := congrArg e4.symm hk'
      simpa [Equiv.permCongr_apply] using this⟩
  have hG4_alt : G4 ≤ alternatingGroup (Fin 4) := no_four_cycle_le_alternating htrans4 hno4
  have hG_even : ∀ g ∈ G, Perm.sign g = 1 := fun g hg => by
    have hm : e4.permCongr g ∈ alternatingGroup (Fin 4) := hG4_alt ⟨g, hg, rfl⟩
    rw [mem_alternatingGroup] at hm
    rwa [Perm.sign_permCongr] at hm
  -- Factor `m = h * 2^n` with `h` odd and `n ≥ 2` (since `4 ∣ m`).
  obtain ⟨r, c, hr_pos, hc_pos, hr_eq, hc_eq, hm_eq⟩ := F.sizes
  rw [hcard] at hm_eq
  have hex_odd : ∀ x : ℕ, 0 < x → ∃ h n : ℕ, Odd h ∧ x = h * 2 ^ n := by
    intro x
    induction x using Nat.strongRecOn with
    | ind x ih =>
      intro hx
      by_cases hev : Even x
      · obtain ⟨y, hy⟩ := hev
        obtain ⟨h, n, hh, heq⟩ := ih y (by omega) (by omega)
        exact ⟨h, n + 1, hh, by rw [hy, heq, pow_succ]; ring⟩
      · exact ⟨x, 0, Nat.not_even_iff_odd.mp hev, by simp⟩
  obtain ⟨h, n, hh, hm_fac⟩ := hex_odd m (NeZero.pos m)
  obtain ⟨h_r, nr, hh_r, hr_fac⟩ := hex_odd r hr_pos
  obtain ⟨h_c, nc, hh_c, hc_fac⟩ := hex_odd c hc_pos
  have hn_eq : n = nr + nc + 2 := by
    have heq : h * 2 ^ n = (h_r * h_c) * 2 ^ (nr + nc + 2) := by
      rw [← hm_fac, hm_eq, hr_fac, hc_fac, pow_add, pow_add]; ring
    have hcop_l : Nat.Coprime h (2 ^ (nr + nc + 2)) :=
      Nat.Coprime.pow_right _ (Nat.prime_two.coprime_iff_not_dvd.mpr
        (by rw [← even_iff_two_dvd]; exact Nat.not_even_iff_odd.mpr hh)).symm
    have hcop_r : Nat.Coprime (h_r * h_c) (2 ^ n) :=
      Nat.Coprime.pow_right _ (Nat.prime_two.coprime_iff_not_dvd.mpr
        (by
          have hodd_prod : Odd (h_r * h_c) := hh_r.mul hh_c
          rw [← even_iff_two_dvd]; exact Nat.not_even_iff_odd.mpr hodd_prod)).symm
    have h1 : 2 ^ n ∣ 2 ^ (nr + nc + 2) := by
      have : 2 ^ n ∣ (h_r * h_c) * 2 ^ (nr + nc + 2) := ⟨h, by rw [← heq]; ring⟩
      exact hcop_r.symm.dvd_of_dvd_mul_left this
    have h2 : 2 ^ (nr + nc + 2) ∣ 2 ^ n := by
      have : 2 ^ (nr + nc + 2) ∣ h * 2 ^ n := ⟨h_r * h_c, by rw [heq]; ring⟩
      exact hcop_l.symm.dvd_of_dvd_mul_left this
    exact le_antisymm
      ((Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp (Nat.le_of_dvd (pow_pos (by omega) _) h1))
      ((Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp (Nat.le_of_dvd (pow_pos (by omega) _) h2))
  have hn_pos : 1 ≤ n := by omega
  have hh_pos : 0 < h := by rcases hh with ⟨t, rfl⟩; omega
  have hm2 : 2 ≤ m := by rw [hm_eq]; nlinarith
  have : NeZero (h * 2 ^ n) := ⟨by rw [← hm_fac]; exact NeZero.ne m⟩
  -- Work in a splitting field `E` of `X^h - 1` over `GF4` (char 2)!
  let E := (Polynomial.X ^ h - 1 : GF4[X]).SplittingField
  have : CharP E 2 := charP_of_injective_algebraMap (algebraMap GF4 E).injective 2
  have hsplits : (Polynomial.X ^ h - 1 : E[X]).Splits := by
    have := Polynomial.SplittingField.splits (Polynomial.X ^ h - 1 : GF4[X])
    simpa [Polynomial.map_sub, Polynomial.map_pow] using this
  let ι : Ω → GF4 := fun x => GF4.ofFin4 (e4 x)
  let N := 2 ^ n
  have hN_pos : 0 < N := pow_pos (by omega) n
  let allR : Finset (ZMod m) := Finset.univ.biUnion F.R
  let allC : Finset (ZMod m) := Finset.univ.biUnion F.C
  -- Transfer helper lemmas from `h * 2^n` to `m` via `hm_fac`!
  let castM : ZMod m ≃+* ZMod (h * 2 ^ n) := ZMod.ringEquivCongr hm_fac
  have hfactorR' : ∀ x : Ω, IsCyclicFactorization (h * 2 ^ n)
      ((F.R x).map castM.toEquiv.toEmbedding) (allC.map castM.toEquiv.toEmbedding) := fun x t => by
    obtain ⟨⟨a, b⟩, ⟨ha, hb, hab⟩, huniq⟩ := F.factorR x (castM.symm t)
    refine ⟨(castM a, castM b), ⟨Finset.mem_map_of_mem _ ha, Finset.mem_map_of_mem _ hb,
      by rw [← map_add, hab, RingEquiv.apply_symm_apply]⟩, fun ⟨a', b'⟩ ⟨ha', hb', hab'⟩ => ?_⟩
    obtain ⟨a₀, ha₀, rfl⟩ := Finset.mem_map.mp ha'
    obtain ⟨b₀, hb₀, rfl⟩ := Finset.mem_map.mp hb'
    have hsum : a₀ + b₀ = castM.symm t := by
      apply castM.injective; rw [map_add, RingEquiv.apply_symm_apply]; exact hab'
    have heq := huniq (a₀, b₀) ⟨ha₀, hb₀, hsum⟩
    exact Prod.ext (congrArg (fun p => castM p.1) heq) (congrArg (fun p => castM p.2) heq)
  have hfactorC' : ∀ y : Ω, IsCyclicFactorization (h * 2 ^ n)
      ((F.C y).map castM.toEquiv.toEmbedding) (allR.map castM.toEquiv.toEmbedding) := fun y t => by
    obtain ⟨⟨a, b⟩, ⟨ha, hb, hab⟩, huniq⟩ := F.factorC y (castM.symm t)
    refine ⟨(castM b, castM a), ⟨Finset.mem_map_of_mem _ hb, Finset.mem_map_of_mem _ ha,
      by rw [← map_add, add_comm, hab, RingEquiv.apply_symm_apply]⟩, fun ⟨b', a'⟩ ⟨hb', ha', hba'⟩ => ?_⟩
    obtain ⟨b₀, hb₀, rfl⟩ := Finset.mem_map.mp hb'
    obtain ⟨a₀, ha₀, rfl⟩ := Finset.mem_map.mp ha'
    have hsum : a₀ + b₀ = castM.symm t := by
      apply castM.injective; rw [map_add, add_comm, RingEquiv.apply_symm_apply]; exact hba'
    have heq := huniq (a₀, b₀) ⟨ha₀, hb₀, hsum⟩
    exact Prod.ext (congrArg (fun p => castM p.2) heq) (congrArg (fun p => castM p.1) heq)
  -- Define `μ_R` and `ν_C`, independent of `x` and `y`!
  let x₀ : Ω := e4.symm 0
  let μ_R : ℕ := (setPoly E (F.R x₀)).rootMultiplicity 1
  let ν_C : ℕ := (setPoly E (F.C x₀)).rootMultiplicity 1
  have hsetPoly_castM : ∀ S : Finset (ZMod m),
      setPoly E (S.map castM.toEquiv.toEmbedding) = setPoly E S := fun S => by
    unfold setPoly
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hval : (castM i).val = i.val := by
      have heq : castM i = ((i.val : ℕ) : ZMod (h * 2 ^ n)) := by
        conv_lhs => rw [← ZMod.natCast_zmod_val i]
        exact map_natCast castM i.val
      rw [heq, ZMod.val_natCast, Nat.mod_eq_of_lt (by rw [← hm_fac]; exact i.val_lt)]
    simp [hval]
  have hmuR_eq : ∀ x : Ω, (setPoly E (F.R x)).rootMultiplicity 1 = μ_R := fun x => by
    have h1 := (cyclicFactorization_mult_sum (E := E) hh hn_pos (hfactorR' x)).2
    have h2 := (cyclicFactorization_mult_sum (E := E) hh hn_pos (hfactorR' x₀)).2
    simp only [hsetPoly_castM] at h1 h2; omega
  have hnuC_eq : ∀ y : Ω, (setPoly E (F.C y)).rootMultiplicity 1 = ν_C := fun y => by
    have h1 := (cyclicFactorization_mult_sum (E := E) hh hn_pos (hfactorC' y)).2
    have h2 := (cyclicFactorization_mult_sum (E := E) hh hn_pos (hfactorC' x₀)).2
    simp only [hsetPoly_castM] at h1 h2; omega
  -- Apply `two_pow_popcount_dvd_card` to `F.R x₀` and `F.C x₀`!
  let S_R : Finset ℕ := (Finset.range n).filter (fun j => μ_R.testBit j)
  let S_C : Finset ℕ := (Finset.range n).filter (fun j => ν_C.testBit j)
  have hSR_le : S_R.card ≤ nr := by
    have hdvd := two_pow_popcount_dvd_card hh hn_pos hsplits (hfactorR' x₀)
    simp only [hsetPoly_castM, Finset.card_map, hr_eq x₀] at hdvd
    rw [hr_fac] at hdvd
    have hcop : Nat.Coprime h_r (2 ^ S_R.card) :=
      Nat.Coprime.pow_right _ (Nat.prime_two.coprime_iff_not_dvd.mpr
        (by rw [← even_iff_two_dvd]; exact Nat.not_even_iff_odd.mpr hh_r)).symm
    have hdvd2 := hcop.symm.dvd_of_dvd_mul_left hdvd
    exact (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp (Nat.le_of_dvd (pow_pos (by omega) _) hdvd2)
  have hSC_le : S_C.card ≤ nc := by
    have hdvd := two_pow_popcount_dvd_card hh hn_pos hsplits (hfactorC' x₀)
    simp only [hsetPoly_castM, Finset.card_map, hc_eq x₀] at hdvd
    rw [hc_fac] at hdvd
    have hcop : Nat.Coprime h_c (2 ^ S_C.card) :=
      Nat.Coprime.pow_right _ (Nat.prime_two.coprime_iff_not_dvd.mpr
        (by rw [← even_iff_two_dvd]; exact Nat.not_even_iff_odd.mpr hh_c)).symm
    have hdvd2 := hcop.symm.dvd_of_dvd_mul_left hdvd
    exact (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp (Nat.le_of_dvd (pow_pos (by omega) _) hdvd2)
  -- Pick two unoccupied positions `ℓ < L < n`!
  let U : Finset ℕ := Finset.range n \ (S_R ∪ S_C)
  have hU_ge : 2 ≤ U.card := by
    have hsub : S_R ∪ S_C ⊆ Finset.range n :=
      Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_range]
    have := Finset.card_union_le S_R S_C
    omega
  obtain ⟨ℓ, hℓU⟩ := Finset.card_pos.mp (by omega : 0 < U.card)
  obtain ⟨L', hL'U⟩ := Finset.card_pos.mp (show 0 < (U.erase ℓ).card by
    rw [Finset.card_erase_of_mem hℓU]; omega)
  have hL'U' : L' ∈ U := Finset.mem_of_mem_erase hL'U
  have hne_ℓL : ℓ ≠ L' := (Finset.ne_of_mem_erase hL'U).symm
  let ℓ₀ := min ℓ L'
  let L := max ℓ L'
  have hℓL : ℓ₀ < L := by omega
  have hℓ_U : ℓ₀ ∈ U := by dsimp [ℓ₀]; rcases min_choice ℓ L' with h' | h' <;> rw [h'] <;> assumption
  have hL_U : L ∈ U := by dsimp [L]; rcases max_choice ℓ L' with h' | h' <;> rw [h'] <;> assumption
  have hℓ_lt : ℓ₀ < n := Finset.mem_range.mp (Finset.mem_sdiff.mp hℓ_U).1
  have hL_lt : L < n := Finset.mem_range.mp (Finset.mem_sdiff.mp hL_U).1
  have hℓ_R : μ_R.testBit ℓ₀ = false := by
    by_contra ht
    exact (Finset.mem_sdiff.mp hℓ_U).2 (Finset.mem_union_left _
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hℓ_lt, Bool.eq_true_of_not_eq_false ht⟩))
  have hL_R : μ_R.testBit L = false := by
    by_contra ht
    exact (Finset.mem_sdiff.mp hL_U).2 (Finset.mem_union_left _
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hL_lt, Bool.eq_true_of_not_eq_false ht⟩))
  have hℓ_C : ν_C.testBit ℓ₀ = false := by
    by_contra ht
    exact (Finset.mem_sdiff.mp hℓ_U).2 (Finset.mem_union_right _
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hℓ_lt, Bool.eq_true_of_not_eq_false ht⟩))
  have hL_C : ν_C.testBit L = false := by
    by_contra ht
    exact (Finset.mem_sdiff.mp hL_U).2 (Finset.mem_union_right _
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hL_lt, Bool.eq_true_of_not_eq_false ht⟩))
  -- Summand functions `r_x(t) ∈ F.R x` and `c_y(t) ∈ F.C y`.
  let r_fun : Ω → ZMod m → ZMod m := fun x t => (F.factorR x t).choose.1
  let c_fun : Ω → ZMod m → ZMod m := fun y t => (F.factorC y t).choose.2
  have hr_mem : ∀ x t, r_fun x t ∈ F.R x := fun x t => ((F.factorR x t).choose_spec.1).1
  have hc_mem : ∀ y t, c_fun y t ∈ F.C y := fun y t => ((F.factorC y t).choose_spec.1).2.1
  have hr_sum : ∀ x t, ∃ b ∈ allC, r_fun x t ∈ F.R x ∧ r_fun x t + b = t := fun x t => by
    obtain ⟨ha, hb, hab⟩ := (F.factorR x t).choose_spec.1
    exact ⟨(F.factorR x t).choose.2, hb, ha, hab⟩
  have hc_sum : ∀ y t, ∃ a ∈ allR, c_fun y t ∈ F.C y ∧ c_fun y t + a = t := fun y t => by
    obtain ⟨ha, hb, hab⟩ := (F.factorC y t).choose_spec.1
    exact ⟨(F.factorC y t).choose.1, ha, hb, by rw [add_comm, hab]⟩
  have hg_iff : ∀ t x y, F.g t x = y ↔ r_fun x t + c_fun y t = t := fun t x y => by
    constructor
    · intro hxy
      obtain ⟨i, hi, j, hj, hij⟩ := (F.g_spec t x y).mp hxy
      have h1 := ((F.factorR x t).choose_spec.2 (i, j)
        ⟨hi, Finset.mem_biUnion.mpr ⟨y, Finset.mem_univ _, hj⟩, hij⟩)
      have h2 := ((F.factorC y t).choose_spec.2 (i, j)
        ⟨Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ _, hi⟩, hj, hij⟩)
      have hi_eq : r_fun x t = i := (congrArg Prod.fst h1).symm
      have hj_eq : c_fun y t = j := (congrArg Prod.snd h2).symm
      rw [hi_eq, hj_eq, hij]
    · intro hsum
      exact (F.g_spec t x y).mpr ⟨r_fun x t, hr_mem x t, c_fun y t, hc_mem y t, hsum⟩
  -- For any cyclic factorization `A ⊕ B = ZMod m`, if `μ_A.testBit j = false` (`j < n`),
  -- shifting `t` by ANY multiple of `h * 2^j` preserves `a_fun(t).val % 2^{j+1}`!
  have hmod_inv : ∀ (A B : Finset (ZMod m)) (a_fun : ZMod m → ZMod m),
      IsCyclicFactorization m A B →
      (∀ t, ∃ b ∈ B, a_fun t ∈ A ∧ a_fun t + b = t) →
      ∀ (j : ℕ), j < n → ((setPoly E A).rootMultiplicity 1).testBit j = false →
      ∀ (d : ℕ) (t : ZMod m),
        (a_fun (t + ((d * (h * 2 ^ j) : ℕ) : ZMod m))).val % 2 ^ (j + 1) =
        (a_fun t).val % 2 ^ (j + 1) := by
    intro A B a_fun hAB ha_sp j hj hmu0 d t
    let a_fun' : ZMod (h * 2 ^ n) → ZMod (h * 2 ^ n) := fun s => castM (a_fun (castM.symm s))
    have hAB' : IsCyclicFactorization (h * 2 ^ n)
        (A.map castM.toEquiv.toEmbedding) (B.map castM.toEquiv.toEmbedding) := fun s => by
      obtain ⟨⟨a, b⟩, ⟨ha, hb, hab⟩, huniq⟩ := hAB (castM.symm s)
      refine ⟨(castM a, castM b), ⟨Finset.mem_map_of_mem _ ha, Finset.mem_map_of_mem _ hb,
        by rw [← map_add, hab, RingEquiv.apply_symm_apply]⟩, fun ⟨a', b'⟩ ⟨ha', hb', hab'⟩ => ?_⟩
      obtain ⟨a₀, ha₀, rfl⟩ := Finset.mem_map.mp ha'
      obtain ⟨b₀, hb₀, rfl⟩ := Finset.mem_map.mp hb'
      have heq := huniq (a₀, b₀) ⟨ha₀, hb₀, by
        apply castM.injective; rw [map_add, RingEquiv.apply_symm_apply]; exact hab'⟩
      exact Prod.ext (congrArg (fun p => castM p.1) heq) (congrArg (fun p => castM p.2) heq)
    have ha_sp' : ∀ s, ∃ b ∈ B.map castM.toEquiv.toEmbedding,
        a_fun' s ∈ A.map castM.toEquiv.toEmbedding ∧ a_fun' s + b = s := fun s => by
      obtain ⟨b, hb, ha, hab⟩ := ha_sp (castM.symm s)
      exact ⟨castM b, Finset.mem_map_of_mem _ hb, Finset.mem_map_of_mem _ ha,
        by simp [a_fun', ← map_add, hab]⟩
    have hshift := binary_digit_shift hh hn_pos hsplits hAB' a_fun' ha_sp' hj
    have hmu' : (setPoly E (A.map castM.toEquiv.toEmbedding)).rootMultiplicity 1 =
        (setPoly E A).rootMultiplicity 1 := by rw [hsetPoly_castM]
    have hcast_val : ∀ x : ZMod m, (castM x).val = x.val := fun x => by
      have heq : castM x = ((x.val : ℕ) : ZMod (h * 2 ^ n)) := by
        conv_lhs => rw [← ZMod.natCast_zmod_val x]
        exact map_natCast castM x.val
      rw [heq, ZMod.val_natCast, Nat.mod_eq_of_lt (by rw [← hm_fac]; exact x.val_lt)]
    have hcast_nat : ∀ k : ℕ, castM.symm ((k : ℕ) : ZMod (h * 2 ^ n)) = (k : ZMod m) := fun k =>
      map_natCast castM.symm k
    apply Nat.eq_of_testBit_eq; intro l
    by_cases hl : l < j + 1
    · rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]; simp only [hl, decide_true, Bool.true_and]
      have harg : castM.symm (castM t + ((d * (h * 2 ^ j) : ℕ) : ZMod (h * 2 ^ n))) =
          t + ((d * (h * 2 ^ j) : ℕ) : ZMod m) := by
        rw [map_add, RingEquiv.symm_apply_apply, hcast_nat]
      by_cases hlj : l = j
      · subst hlj
        have := hshift.1 d (castM t)
        rw [hmu', hmu0, Bool.and_false, Bool.xor_false] at this
        dsimp only [a_fun'] at this
        rwa [hcast_val, hcast_val, harg, RingEquiv.symm_apply_apply] at this
      · have := hshift.2 d l (castM t) (by omega)
        dsimp only [a_fun'] at this
        rwa [hcast_val, hcast_val, harg, RingEquiv.symm_apply_apply] at this
    · rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]; simp only [hl, decide_false, Bool.false_and]
  have hr_inv : ∀ (j : ℕ), j = ℓ₀ ∨ j = L → ∀ (x : Ω) (d : ℕ) (t : ZMod m),
      (r_fun x (t + ((d * (h * 2 ^ j) : ℕ) : ZMod m))).val % 2 ^ (j + 1) =
      (r_fun x t).val % 2 ^ (j + 1) := by
    intro j hj x d t
    rcases hj with rfl | rfl
    · exact hmod_inv (F.R x) allC (r_fun x) (F.factorR x) (hr_sum x) ℓ₀ hℓ_lt
        (by rw [hmuR_eq]; exact hℓ_R) d t
    · exact hmod_inv (F.R x) allC (r_fun x) (F.factorR x) (hr_sum x) L hL_lt
        (by rw [hmuR_eq]; exact hL_R) d t
  have hc_inv : ∀ (j : ℕ), j = ℓ₀ ∨ j = L → ∀ (y : Ω) (d : ℕ) (t : ZMod m),
      (c_fun y (t + ((d * (h * 2 ^ j) : ℕ) : ZMod m))).val % 2 ^ (j + 1) =
      (c_fun y t).val % 2 ^ (j + 1) := by
    intro j hj y d t
    have hfactorC_sw : IsCyclicFactorization m (F.C y) allR := fun s => by
      obtain ⟨⟨a, b⟩, ⟨ha, hb, hab⟩, huniq⟩ := F.factorC y s
      exact ⟨(b, a), ⟨hb, ha, by rw [add_comm, hab]⟩, fun ⟨b', a'⟩ ⟨hb', ha', hba'⟩ => by
        have heq := huniq (a', b') ⟨ha', hb', by rw [add_comm, hba']⟩
        exact Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)⟩
    rcases hj with rfl | rfl
    · exact hmod_inv (F.C y) allR (c_fun y) hfactorC_sw (hc_sum y) ℓ₀ hℓ_lt
        (by rw [hnuC_eq]; exact hℓ_C) d t
    · exact hmod_inv (F.C y) allR (c_fun y) hfactorC_sw (hc_sum y) L hL_lt
        (by rw [hnuC_eq]; exact hL_C) d t
  -- Helper: modulo `2^{j+1}`, `a + b = t` implies `(a.val + b.val) % 2^{j+1} = t.val % 2^{j+1}`.
  have hmod_add : ∀ (j : ℕ), j < n → ∀ (a b t : ZMod m), a + b = t →
      (a.val + b.val) % 2 ^ (j + 1) = t.val % 2 ^ (j + 1) := fun j hj a b t hab => by
    have hdvd : 2 ^ (j + 1) ∣ m := by
      rw [hm_fac]
      exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow 2 (by omega)) h
    rw [← hab, ZMod.val_add, Nat.mod_mod_of_dvd _ hdvd]
  -- Helper: for any `j ∈ {ℓ₀, L}` and odd `d`, shifting `t` by `d * h * 2^j` changes `F.g t x`!
  have hchange_g : ∀ (j : ℕ), j = ℓ₀ ∨ j = L → ∀ (d : ℕ), Odd d → ∀ (t : ZMod m) (x : Ω),
      F.g (t + ((d * (h * 2 ^ j) : ℕ) : ZMod m)) x ≠ F.g t x := by
    intro j hj d hd t x heq
    have hj_lt : j < n := by rcases hj with rfl | rfl <;> assumption
    let y := F.g t x
    have hs1 : r_fun x t + c_fun y t = t := (hg_iff t x y).mp rfl
    have hs2 : r_fun x (t + ((d * (h * 2 ^ j) : ℕ) : ZMod m)) +
        c_fun y (t + ((d * (h * 2 ^ j) : ℕ) : ZMod m)) =
        t + ((d * (h * 2 ^ j) : ℕ) : ZMod m) := (hg_iff _ x y).mp heq
    have hm1 := hmod_add j hj_lt _ _ _ hs1
    have hm2 := hmod_add j hj_lt _ _ _ hs2
    rw [Nat.add_mod, hr_inv j hj x d t, hc_inv j hj y d t, ← Nat.add_mod] at hm2
    have hteq : (t + ((d * (h * 2 ^ j) : ℕ) : ZMod m)).val % 2 ^ (j + 1) = t.val % 2 ^ (j + 1) :=
      hm2.symm.trans hm1
    have hdvd : 2 ^ (j + 1) ∣ m := by
      rw [hm_fac]; exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow 2 (by omega)) h
    rw [ZMod.val_add, Nat.mod_mod_of_dvd _ hdvd, ZMod.val_natCast,
      Nat.add_mod, Nat.mod_mod_of_dvd _ hdvd, ← Nat.add_mod] at hteq
    have hdvd_d : 2 ^ (j + 1) ∣ d * (h * 2 ^ j) := by
      have hpos : 0 < 2 ^ (j + 1) := pow_pos (by omega) _
      have hlt_t : t.val % 2 ^ (j + 1) < 2 ^ (j + 1) := Nat.mod_lt _ hpos
      have hlt_d : (d * (h * 2 ^ j)) % 2 ^ (j + 1) < 2 ^ (j + 1) := Nat.mod_lt _ hpos
      have : (d * (h * 2 ^ j)) % 2 ^ (j + 1) = 0 := by
        rw [Nat.add_mod] at hteq
        by_cases hs : t.val % 2 ^ (j + 1) + (d * (h * 2 ^ j)) % 2 ^ (j + 1) < 2 ^ (j + 1)
        · rw [Nat.mod_eq_of_lt hs] at hteq; omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hteq; omega
      exact Nat.dvd_of_mod_eq_zero this
    rw [pow_succ, show d * (h * 2 ^ j) = 2 ^ j * (d * h) by ring] at hdvd_d
    have h2dvd : 2 ∣ d * h := by
      exact (mul_dvd_mul_iff_left (pow_pos (by omega) j).ne').mp hdvd_d
    have hodd_dh : Odd (d * h) := hd.mul hh
    rw [← even_iff_two_dvd] at h2dvd
    exact Nat.not_even_iff_odd.mpr hodd_dh h2dvd
  -- Set `u = h * 2^ℓ₀`, `v = h * 2^L`, and `k = 1 + h * 2^{L - ℓ₀}`!
  let uN : ℕ := h * 2 ^ ℓ₀
  let vN : ℕ := h * 2 ^ L
  let u : ZMod m := (uN : ZMod m)
  let v : ZMod m := (vN : ZMod m)
  let k : ℕ := 1 + h * 2 ^ (L - ℓ₀)
  have hk_odd : Odd k := by
    refine ⟨h * 2 ^ (L - ℓ₀ - 1), ?_⟩
    have : 2 ^ (L - ℓ₀) = 2 * 2 ^ (L - ℓ₀ - 1) := by
      rw [← pow_succ', show L - ℓ₀ - 1 + 1 = L - ℓ₀ by omega]
    dsimp [k]; rw [this]; ring
  have hk_mod : k ≡ 1 [MOD h] := by
    simp [Nat.ModEq, k, Nat.add_mul_mod_self_left]
  have hk_cop_m : Nat.Coprime k m := by
    rw [hm_fac]
    apply Nat.Coprime.mul_right
    · refine Nat.coprime_iff_gcd_eq_one.mpr ?_
      rw [Nat.gcd_comm, Nat.gcd_rec, show k % h = 1 % h from hk_mod]
      by_cases h1 : h = 1
      · subst h1; simp
      · rw [Nat.mod_eq_of_lt (by omega : 1 < h)]; simp
    · exact (Nat.prime_two.coprime_iff_not_dvd.mpr
        (by rw [← even_iff_two_dvd]; exact Nat.not_even_iff_odd.mpr hk_odd)).symm.pow_right n
  -- The 4 shifts `{0, u, v, u + v}` produce 4 distinct partners for every `x`!
  have h4dist : ∀ (t : ZMod m) (x : Ω),
      ({F.g t x, F.g (t + u) x, F.g (t + v) x, F.g (t + u + v) x} : Finset Ω) = Finset.univ := by
    intro t x
    have h01 : F.g t x ≠ F.g (t + u) x :=
      (show F.g (t + u) x ≠ F.g t x by simpa [u, uN] using hchange_g ℓ₀ (Or.inl rfl) 1 odd_one t x).symm
    have h02 : F.g t x ≠ F.g (t + v) x :=
      (show F.g (t + v) x ≠ F.g t x by simpa [v, vN] using hchange_g L (Or.inr rfl) 1 odd_one t x).symm
    have hodd_uv : Odd (1 + 2 ^ (L - ℓ₀)) := by
      refine ⟨2 ^ (L - ℓ₀ - 1), ?_⟩
      have : 2 ^ (L - ℓ₀) = 2 * 2 ^ (L - ℓ₀ - 1) := by
        rw [← pow_succ', show L - ℓ₀ - 1 + 1 = L - ℓ₀ by omega]
      rw [this]; ring
    have hodd_vmu : Odd (2 ^ (L - ℓ₀) - 1) := by
      have hp : 2 ≤ 2 ^ (L - ℓ₀) := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (L - ℓ₀) := Nat.pow_le_pow_right (by omega) (by omega)
      refine ⟨2 ^ (L - ℓ₀ - 1) - 1, ?_⟩
      have : 2 ^ (L - ℓ₀) = 2 * 2 ^ (L - ℓ₀ - 1) := by
        rw [← pow_succ', show L - ℓ₀ - 1 + 1 = L - ℓ₀ by omega]
      omega
    have huv_eq : u + v = (((1 + 2 ^ (L - ℓ₀)) * (h * 2 ^ ℓ₀) : ℕ) : ZMod m) := by
      dsimp [u, v, uN, vN]; push_cast
      rw [show (2 : ZMod m) ^ L = 2 ^ (L - ℓ₀) * 2 ^ ℓ₀ by rw [← pow_add, show L - ℓ₀ + ℓ₀ = L by omega]]
      ring
    have h03 : F.g t x ≠ F.g (t + u + v) x := by
      rw [add_assoc, huv_eq]
      exact (hchange_g ℓ₀ (Or.inl rfl) (1 + 2 ^ (L - ℓ₀)) hodd_uv t x).symm
    have h12 : F.g (t + u) x ≠ F.g (t + v) x := by
      have heq : t + v = (t + u) + (((2 ^ (L - ℓ₀) - 1) * (h * 2 ^ ℓ₀) : ℕ) : ZMod m) := by
        have hnat : uN + (2 ^ (L - ℓ₀) - 1) * (h * 2 ^ ℓ₀) = vN := by
          dsimp [uN, vN]
          have : 1 ≤ 2 ^ (L - ℓ₀) := Nat.one_le_pow _ _ (by omega)
          calc h * 2 ^ ℓ₀ + (2 ^ (L - ℓ₀) - 1) * (h * 2 ^ ℓ₀)
              = (1 + (2 ^ (L - ℓ₀) - 1)) * (h * 2 ^ ℓ₀) := by ring
            _ = 2 ^ (L - ℓ₀) * (h * 2 ^ ℓ₀) := by rw [show 1 + (2 ^ (L - ℓ₀) - 1) = 2 ^ (L - ℓ₀) by omega]
            _ = h * (2 ^ (L - ℓ₀) * 2 ^ ℓ₀) := by ring
            _ = h * 2 ^ L := by rw [← pow_add, show L - ℓ₀ + ℓ₀ = L by omega]
        rw [add_assoc, show u + (((2 ^ (L - ℓ₀) - 1) * (h * 2 ^ ℓ₀) : ℕ) : ZMod m) = v by
          dsimp [u, v]; rw [← Nat.cast_add, hnat]]
      rw [heq]; exact (hchange_g ℓ₀ (Or.inl rfl) (2 ^ (L - ℓ₀) - 1) hodd_vmu (t + u) x).symm
    have h13 : F.g (t + u) x ≠ F.g (t + u + v) x :=
      (show F.g (t + u + v) x ≠ F.g (t + u) x by simpa [v, vN] using hchange_g L (Or.inr rfl) 1 odd_one (t + u) x).symm
    have h23 : F.g (t + v) x ≠ F.g (t + u + v) x := by
      rw [show t + u + v = (t + v) + u by ring]
      exact (show F.g (t + v + u) x ≠ F.g (t + v) x by simpa [u, uN] using hchange_g ℓ₀ (Or.inl rfl) 1 odd_one (t + v) x).symm
    apply Finset.eq_univ_of_card
    simp [h01, h02, h03, h12, h13, h23, hcard]
  -- Define the dilated sets `R' x = k * R x` and prove they form a valid `DoubleCyclicFactorization`!
  let mulK : ZMod m ≃ ZMod m :=
    { toFun := fun i => (k : ZMod m) * i
      invFun := fun i => ((k : ZMod m)⁻¹) * i
      left_inv := fun i => by
        dsimp; rw [← mul_assoc]
        have : (k : ZMod m)⁻¹ * (k : ZMod m) = 1 :=
          ZMod.inv_mul_of_unit _ (ZMod.isUnit_iff_coprime k m |>.mpr hk_cop_m)
        rw [this, one_mul]
      right_inv := fun i => by
        dsimp; rw [← mul_assoc]
        have : (k : ZMod m) * (k : ZMod m)⁻¹ = 1 :=
          ZMod.mul_inv_of_unit _ (ZMod.isUnit_iff_coprime k m |>.mpr hk_cop_m)
        rw [this, one_mul] }
  let R' : Ω → Finset (ZMod m) := fun x => (F.R x).map mulK.toEmbedding
  let allR' : Finset (ZMod m) := Finset.univ.biUnion R'
  have hcomp_circ : ∀ (S : Finset (ZMod m)),
      (Polynomial.X ^ m - 1 : E[X]) ∣
        ((setPoly E S).comp (Polynomial.X ^ k) - setPoly E (S.map mulK.toEmbedding)) := by
    intro S
    apply dvd_X_pow_sub_one_of_circCoeff_zero hm2; intro t
    rw [circCoeff_sub, circCoeff_comp_X_pow, circCoeff_setPoly]
    have heq_t : ∑ s ∈ Finset.univ.filter (fun s : ZMod m => (k : ZMod m) * s = t),
        circCoeff m (setPoly E S) s = circCoeff m (setPoly E S) (mulK.symm t) := by
      rw [Finset.sum_eq_single (mulK.symm t)]
      · intro s hs hne
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
        exact absurd (mulK.injective (by change (k : ZMod m) * s = mulK (mulK.symm t); simp [hs])) hne
      · intro h; exfalso; apply h
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        exact mulK.apply_symm_apply t
    rw [heq_t, circCoeff_setPoly]
    have hmem_iff : mulK.symm t ∈ S ↔ t ∈ S.map mulK.toEmbedding := by
      constructor
      · intro hm; exact Finset.mem_map.mpr ⟨mulK.symm t, hm, mulK.apply_symm_apply t⟩
      · intro hm; obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hm; change mulK.symm (mulK a) ∈ S; rwa [mulK.symm_apply_apply]
    by_cases hm : t ∈ S.map mulK.toEmbedding
    · rw [ite_eq_left (hmem_iff.mpr hm), ite_eq_left hm, sub_self]
    · rw [ite_eq_right (fun h => hm (hmem_iff.mp h)), ite_eq_right hm, sub_self]
  have hsetPoly_sum_R : ∀ (f : Ω → GF4),
      (∑ x : Ω, Polynomial.C (algebraMap GF4 E (f x)) * setPoly E (F.R x)).comp (Polynomial.X ^ k) =
      ∑ x : Ω, Polynomial.C (algebraMap GF4 E (f x)) * (setPoly E (F.R x)).comp (Polynomial.X ^ k) :=
    fun f => by
      rw [Polynomial.sum_comp]
      refine Finset.sum_congr rfl fun x _ => by rw [Polynomial.mul_comp, Polynomial.C_comp]
  have hfactorR'_dil : ∀ x : Ω, IsCyclicFactorization m (R' x) allC := fun x => by
    have hdvd0 : (Polynomial.X ^ m - 1 : E[X]) ∣ (setPoly E (F.R x) * setPoly E allC - polyJ E m) :=
      setPoly_mul_sub_polyJ_dvd hm2 (F.factorR x)
    have hXm_eq_m : (Polynomial.X ^ m - 1 : E[X]) = (Polynomial.X ^ (h * 2 ^ n) - 1 : E[X]) := by
      rw [hm_fac]
    have hJ_eq_m : polyJ E m = polyJ E (h * 2 ^ n) := by rw [hm_fac]
    have hdvd1 : (Polynomial.X ^ m - 1 : E[X]) ∣
        ((setPoly E (F.R x)).comp (Polynomial.X ^ k) * setPoly E allC - polyJ E m) := by
      rw [hXm_eq_m, hJ_eq_m] at hdvd0 ⊢
      exact (dilation_preserves_zero_and_J hh hn_pos hsplits hk_odd hk_mod).2 hdvd0
    have hdvd2 : (Polynomial.X ^ m - 1 : E[X]) ∣ (setPoly E (R' x) * setPoly E allC - polyJ E m) := by
      have hdiff := dvd_mul_of_dvd_left (hcomp_circ (F.R x)) (setPoly E allC)
      have := dvd_sub hdvd1 hdiff
      convert this using 1; ring
    have hcard_x : (R' x).card * allC.card = m := by
      rw [Finset.card_map]
      exact isCyclicFactorization_card_mul (F.factorR x)
    exact isCyclicFactorization_of_dvd_polyJ hcard_x hdvd2
  have hR'_disj : Pairwise fun x₁ x₂ => Disjoint (R' x₁) (R' x₂) := fun x₁ x₂ hne =>
    Finset.disjoint_left.mpr fun a h1 h2 => by
      obtain ⟨a1, ha1, rfl⟩ := Finset.mem_map.mp h1
      obtain ⟨a2, ha2, heq⟩ := Finset.mem_map.mp h2
      have : a1 = a2 := mulK.injective heq.symm
      subst this
      exact Finset.disjoint_left.mp (F.Rdisj hne) ha1 ha2
  have hallR'_eq : allR' = allR.map mulK.toEmbedding := by
    ext a; simp only [allR', allR, R', Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · rintro ⟨x, b, hb, rfl⟩; exact ⟨b, ⟨x, hb⟩, rfl⟩
    · rintro ⟨b, ⟨x, hb⟩, rfl⟩; exact ⟨x, b, hb, rfl⟩
  have hfactorC'_dil : ∀ y : Ω, IsCyclicFactorization m allR' (F.C y) := fun y => by
    have hdvd0 : (Polynomial.X ^ m - 1 : E[X]) ∣ (setPoly E allR * setPoly E (F.C y) - polyJ E m) :=
      setPoly_mul_sub_polyJ_dvd hm2 (F.factorC y)
    have hdvd1 : (Polynomial.X ^ m - 1 : E[X]) ∣
        ((setPoly E allR).comp (Polynomial.X ^ k) * setPoly E (F.C y) - polyJ E m) := by
      rw [show (Polynomial.X ^ m - 1 : E[X]) = Polynomial.X ^ (h * 2 ^ n) - 1 by rw [hm_fac],
        show polyJ E m = polyJ E (h * 2 ^ n) by rw [hm_fac]] at hdvd0 ⊢
      exact (dilation_preserves_zero_and_J hh hn_pos hsplits hk_odd hk_mod).2 hdvd0
    have hdvd2 : (Polynomial.X ^ m - 1 : E[X]) ∣ (setPoly E allR' * setPoly E (F.C y) - polyJ E m) := by
      rw [hallR'_eq]
      have hdiff := dvd_mul_of_dvd_left (hcomp_circ allR) (setPoly E (F.C y))
      have := dvd_sub hdvd1 hdiff
      convert this using 1; ring
    have hcard_y : allR'.card * (F.C y).card = m := by
      rw [hallR'_eq, Finset.card_map]
      exact isCyclicFactorization_card_mul (F.factorC y)
    exact isCyclicFactorization_of_dvd_polyJ hcard_y hdvd2
  -- Define the dilated permutations `g' : ZMod m → Perm Ω`!
  have hg'_ex : ∀ (t : ZMod m) (x : Ω), ∃! y : Ω, ∃ i' ∈ R' x, ∃ j ∈ F.C y, i' + j = t := by
    intro t x
    obtain ⟨⟨i', j⟩, ⟨hi', hjC, hsum⟩, huniq⟩ := hfactorR'_dil x t
    obtain ⟨y, _, hj⟩ := Finset.mem_biUnion.mp hjC
    refine ⟨y, ⟨i', hi', j, hj, hsum⟩, fun y' ⟨i'', hi'', j', hj', hsum'⟩ => ?_⟩
    have heq := huniq (i'', j') ⟨hi'', Finset.mem_biUnion.mpr ⟨y', Finset.mem_univ _, hj'⟩, hsum'⟩
    have hj_eq : j' = j := congrArg Prod.snd heq
    subst hj_eq
    by_contra hne
    exact Finset.disjoint_left.mp (F.Cdisj hne) hj' hj
  have hg'_inv_ex : ∀ (t : ZMod m) (y : Ω), ∃! x : Ω, ∃ i' ∈ R' x, ∃ j ∈ F.C y, i' + j = t := by
    intro t y
    obtain ⟨⟨i', j⟩, ⟨hi'R, hj, hsum⟩, huniq⟩ := hfactorC'_dil y t
    obtain ⟨x, _, hi'⟩ := Finset.mem_biUnion.mp hi'R
    refine ⟨x, ⟨i', hi', j, hj, hsum⟩, fun x' ⟨i'', hi'', j', hj', hsum'⟩ => ?_⟩
    have heq := huniq (i'', j') ⟨Finset.mem_biUnion.mpr ⟨x', Finset.mem_univ _, hi''⟩, hj', hsum'⟩
    have hi_eq : i'' = i' := congrArg Prod.fst heq
    subst hi_eq
    by_contra hne
    exact Finset.disjoint_left.mp (hR'_disj hne) hi'' hi'
  let g' : ZMod m → Perm Ω := fun t =>
    { toFun := fun x => (hg'_ex t x).choose
      invFun := fun y => (hg'_inv_ex t y).choose
      left_inv := fun x => by
        dsimp
        have h1 := (hg'_ex t x).choose_spec.1
        exact ((hg'_inv_ex t _).choose_spec.2 x h1).symm
      right_inv := fun y => by
        dsimp
        have h1 := (hg'_inv_ex t y).choose_spec.1
        exact ((hg'_ex t _).choose_spec.2 y h1).symm }
  have hg'_spec : ∀ t x y, g' t x = y ↔ ∃ i' ∈ R' x, ∃ j ∈ F.C y, i' + j = t := fun t x y => by
    constructor
    · intro h; rw [← h]; exact (hg'_ex t x).choose_spec.1
    · intro h; exact ((hg'_ex t x).choose_spec.2 y h).symm
  -- Fundamental shift identity: `g' (t + (k - 1) * r_fun x t) x = F.g t x`!
  have hg'_shift : ∀ (t : ZMod m) (x : Ω),
      g' (t + ((k - 1 : ℕ) : ZMod m) * r_fun x t) x = F.g t x := by
    intro t x
    let y := F.g t x
    have hsum : r_fun x t + c_fun y t = t := (hg_iff t x y).mp rfl
    apply (hg'_spec _ x y).mpr
    refine ⟨mulK (r_fun x t), Finset.mem_map_of_mem _ (hr_mem x t), c_fun y t, hc_mem y t, ?_⟩
    change (k : ZMod m) * r_fun x t + c_fun y t = t + ((k - 1 : ℕ) : ZMod m) * r_fun x t
    have hk_sub : (k : ZMod m) = 1 + ((k - 1 : ℕ) : ZMod m) := by
      have hk1 : 1 ≤ k := by dsimp [k]; omega
      rw [← Nat.cast_one, ← Nat.cast_add, show 1 + (k - 1) = k by omega]
    rw [hk_sub]
    calc (1 + ((k - 1 : ℕ) : ZMod m)) * r_fun x t + c_fun y t
        = (r_fun x t + c_fun y t) + ((k - 1 : ℕ) : ZMod m) * r_fun x t := by ring
      _ = t + ((k - 1 : ℕ) : ZMod m) * r_fun x t := by rw [hsum]
  -- Every `g' t` is even (via `P' * Q ≡ 0 mod X^m - 1`)!
  let P_E : E[X] := ∑ x : Ω, Polynomial.C (algebraMap GF4 E (ι x)) * setPoly E (F.R x)
  let P'_E : E[X] := ∑ x : Ω, Polynomial.C (algebraMap GF4 E (ι x)) * setPoly E (R' x)
  let Q_E : E[X] := ∑ y : Ω, Polynomial.C (algebraMap GF4 E (ι y)) * setPoly E (F.C y)
  have hPQ_zero : ∀ t : ZMod m, circCoeff m (P_E * Q_E) t = 0 := fun t => by
    have hev : (∑ x : Ω, ι x * ι (F.g t x)) = 0 := by
      have hsign : Perm.sign (GF4.ofFin4.permCongr (e4.permCongr (F.g t))) = 1 := by
        rw [Perm.sign_permCongr, Perm.sign_permCongr]; exact hG_even _ (F.g_mem t)
      have hsum := (perm_gf4_sign_eq_one_iff_sum _).mp hsign
      rw [← hsum]
      refine Fintype.sum_equiv (e4.trans GF4.ofFin4) _ _ fun x => by simp [ι, Equiv.permCongr_apply]
    have hcoeff : circCoeff m (P_E * Q_E) t = algebraMap GF4 E (∑ x : Ω, ι x * ι (F.g t x)) := by
      rw [circCoeff_mul, map_sum]
      have hR_c : ∀ p1 : ZMod m, circCoeff m P_E p1 =
          ∑ x : Ω, if p1 ∈ F.R x then algebraMap GF4 E (ι x) else 0 := fun p1 => by
        simp [P_E, circCoeff_sum, circCoeff_C_mul, circCoeff_setPoly]
      have hC_c : ∀ p2 : ZMod m, circCoeff m Q_E p2 =
          ∑ y : Ω, if p2 ∈ F.C y then algebraMap GF4 E (ι y) else 0 := fun p2 => by
        simp [Q_E, circCoeff_sum, circCoeff_C_mul, circCoeff_setPoly]
      have hexp : ∑ p ∈ Finset.univ.filter (fun p : ZMod m × ZMod m => p.1 + p.2 = t),
          circCoeff m P_E p.1 * circCoeff m Q_E p.2 =
          ∑ x : Ω, ∑ y : Ω,
            ∑ p ∈ Finset.univ.filter (fun p : ZMod m × ZMod m => p.1 + p.2 = t),
              if p.1 ∈ F.R x ∧ p.2 ∈ F.C y then algebraMap GF4 E (ι x * ι y) else 0 := by
        simp_rw [hR_c, hC_c, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => ?_
        refine Finset.sum_congr rfl fun p _ => ?_
        by_cases h1 : p.1 ∈ F.R x <;> by_cases h2 : p.2 ∈ F.C y <;> simp [h1, h2, map_mul]
      rw [hexp]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_eq_single (F.g t x)]
      · obtain ⟨i₀, hi₀, j₀, hj₀, hsum₀⟩ := (F.g_spec t x (F.g t x)).mp rfl
        rw [Finset.sum_eq_single (i₀, j₀)]
        · simp [hi₀, hj₀]
        · rintro ⟨i, j⟩ hp hne
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
          by_cases hand : i ∈ F.R x ∧ j ∈ F.C (F.g t x)
          · exfalso
            obtain ⟨_, _, huniq⟩ := F.factorR x t
            have h1 := huniq (i, j) ⟨hand.1, Finset.mem_biUnion.mpr ⟨F.g t x, Finset.mem_univ _, hand.2⟩, hp⟩
            have h2 := huniq (i₀, j₀) ⟨hi₀, Finset.mem_biUnion.mpr ⟨F.g t x, Finset.mem_univ _, hj₀⟩, hsum₀⟩
            exact hne (h1.trans h2.symm)
          · simp [hand]
        · intro h; exfalso; exact h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsum₀⟩)
      · intro y _ hy_ne
        apply Finset.sum_eq_zero; rintro ⟨i, j⟩ hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        by_cases hand : i ∈ F.R x ∧ j ∈ F.C y
        · exact absurd ((F.g_spec t x y).mpr ⟨i, hand.1, j, hand.2, hp⟩) hy_ne.symm
        · simp [hand]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hcoeff, hev, map_zero]
  have hP'Q_dvd : (Polynomial.X ^ m - 1 : E[X]) ∣ P'_E * Q_E := by
    have hd0 := dvd_X_pow_sub_one_of_circCoeff_zero hm2 hPQ_zero
    have hd1 : (Polynomial.X ^ m - 1 : E[X]) ∣ P_E.comp (Polynomial.X ^ k) * Q_E := by
      rw [show (Polynomial.X ^ m - 1 : E[X]) = Polynomial.X ^ (h * 2 ^ n) - 1 by rw [hm_fac]] at hd0 ⊢
      exact (dilation_preserves_zero_and_J hh hn_pos hsplits hk_odd hk_mod).1 hd0
    have hdiffP : (Polynomial.X ^ m - 1 : E[X]) ∣ (P_E.comp (Polynomial.X ^ k) - P'_E) := by
      rw [show P_E.comp (Polynomial.X ^ k) =
          ∑ x : Ω, Polynomial.C (algebraMap GF4 E (ι x)) * (setPoly E (F.R x)).comp (Polynomial.X ^ k)
          from hsetPoly_sum_R ι, show P'_E = ∑ x : Ω, Polynomial.C (algebraMap GF4 E (ι x)) * setPoly E (R' x) from rfl, ← Finset.sum_sub_distrib]
      refine Finset.dvd_sum fun x _ => ?_
      rw [← mul_sub]
      exact dvd_mul_of_dvd_right (hcomp_circ (F.R x)) _
    have := dvd_sub hd1 (dvd_mul_of_dvd_left hdiffP Q_E)
    convert this using 1; ring
  have hg'_even : ∀ t : ZMod m, Perm.sign (g' t) = 1 := fun t => by
    have hcoeff0 : circCoeff m (P'_E * Q_E) t = 0 := circCoeff_eq_zero_of_dvd m hP'Q_dvd t
    have hcoeff : circCoeff m (P'_E * Q_E) t = algebraMap GF4 E (∑ x : Ω, ι x * ι (g' t x)) := by
      rw [circCoeff_mul, map_sum]
      have hR_c : ∀ p1 : ZMod m, circCoeff m P'_E p1 =
          ∑ x : Ω, if p1 ∈ R' x then algebraMap GF4 E (ι x) else 0 := fun p1 => by
        simp [P'_E, circCoeff_sum, circCoeff_C_mul, circCoeff_setPoly]
      have hC_c : ∀ p2 : ZMod m, circCoeff m Q_E p2 =
          ∑ y : Ω, if p2 ∈ F.C y then algebraMap GF4 E (ι y) else 0 := fun p2 => by
        simp [Q_E, circCoeff_sum, circCoeff_C_mul, circCoeff_setPoly]
      have hexp : ∑ p ∈ Finset.univ.filter (fun p : ZMod m × ZMod m => p.1 + p.2 = t),
          circCoeff m P'_E p.1 * circCoeff m Q_E p.2 =
          ∑ x : Ω, ∑ y : Ω,
            ∑ p ∈ Finset.univ.filter (fun p : ZMod m × ZMod m => p.1 + p.2 = t),
              if p.1 ∈ R' x ∧ p.2 ∈ F.C y then algebraMap GF4 E (ι x * ι y) else 0 := by
        simp_rw [hR_c, hC_c, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => ?_
        refine Finset.sum_congr rfl fun p _ => ?_
        by_cases h1 : p.1 ∈ R' x <;> by_cases h2 : p.2 ∈ F.C y <;> simp [h1, h2, map_mul]
      rw [hexp]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_eq_single (g' t x)]
      · obtain ⟨i₀, hi₀, j₀, hj₀, hsum₀⟩ := (hg'_spec t x (g' t x)).mp rfl
        rw [Finset.sum_eq_single (i₀, j₀)]
        · simp [hi₀, hj₀]
        · rintro ⟨i, j⟩ hp hne
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
          by_cases hand : i ∈ R' x ∧ j ∈ F.C (g' t x)
          · exfalso
            obtain ⟨_, _, huniq⟩ := hfactorR'_dil x t
            have h1 := huniq (i, j) ⟨hand.1, Finset.mem_biUnion.mpr ⟨g' t x, Finset.mem_univ _, hand.2⟩, hp⟩
            have h2 := huniq (i₀, j₀) ⟨hi₀, Finset.mem_biUnion.mpr ⟨g' t x, Finset.mem_univ _, hj₀⟩, hsum₀⟩
            exact hne (h1.trans h2.symm)
          · simp [hand]
        · intro h; exfalso; exact h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsum₀⟩)
      · intro y _ hy_ne
        apply Finset.sum_eq_zero; rintro ⟨i, j⟩ hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        by_cases hand : i ∈ R' x ∧ j ∈ F.C y
        · exact absurd ((hg'_spec t x y).mpr ⟨i, hand.1, j, hand.2, hp⟩) hy_ne.symm
        · simp [hand]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hcoeff] at hcoeff0
    have hsum0 : ∑ x : Ω, ι x * ι (g' t x) = 0 :=
      (algebraMap GF4 E).injective (by rwa [map_zero])
    have hsign_eq : Perm.sign (GF4.ofFin4.permCongr (e4.permCongr (g' t))) = 1 :=
      (perm_gf4_sign_eq_one_iff_sum _).mpr (by
        rw [← hsum0]
        symm
        refine Fintype.sum_equiv (e4.trans GF4.ofFin4) _ _ fun x => by simp [ι, Equiv.permCongr_apply])
    rwa [Perm.sign_permCongr, Perm.sign_permCongr] at hsign_eq
  -- `g'` also has period `2 * v` (since `R' x` has the SAME root multiplicity `μ_R` at `1`!)
  have hmuR'_eq : ∀ x : Ω, (setPoly E (R' x)).rootMultiplicity 1 = μ_R := fun x => by
    have hdiff := hcomp_circ (F.R x)
    have hN_dvd : (Polynomial.X - 1 : E[X]) ^ N ∣
        ((setPoly E (F.R x)).comp (Polynomial.X ^ k) - setPoly E (R' x)) := by
      have hm_eq_p : (Polynomial.X ^ m - 1 : E[X]) = (Polynomial.X ^ h - 1 : E[X]) ^ N := by
        rw [hm_fac]; exact X_pow_mul_two_pow_sub_one h n
      have h1_dvd : (Polynomial.X - 1 : E[X]) ∣ (Polynomial.X ^ h - 1 : E[X]) := by
        rw [show (1 : E[X]) = Polynomial.C 1 from Polynomial.C_1.symm,
          Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub,
          Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, one_pow, sub_self]
      rw [hm_eq_p] at hdiff
      exact (pow_dvd_pow_of_dvd h1_dvd N).trans hdiff
    have hmu_lt : μ_R < N := by
      have hsum := (cyclicFactorization_mult_sum (E := E) hh hn_pos (hfactorR' x₀)).2
      simp only [hsetPoly_castM] at hsum; omega
    obtain ⟨q, hq⟩ := Polynomial.pow_rootMultiplicity_dvd (setPoly E (F.R x)) 1
    rw [Polynomial.C_1, hmuR_eq x] at hq
    obtain ⟨q', hq', hq'_ev⟩ := comp_X_pow_preserves_leading hh (one_pow h) hk_odd hk_mod
      (setPoly E (F.R x)) μ_R q hq
    have hq_ne : q.eval 1 ≠ 0 := fun he => by
      have hrt : (Polynomial.X - 1 : E[X]) ∣ q := by
        rw [show (1 : E[X]) = Polynomial.C 1 from Polynomial.C_1.symm,
          Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, he]
      obtain ⟨w, hw⟩ := hrt
      have hdvd : (Polynomial.X - Polynomial.C 1) ^ (μ_R + 1) ∣ setPoly E (F.R x) :=
        ⟨w, by rw [Polynomial.C_1, hq, hw, pow_succ]; ring⟩
      have hRx_ne : setPoly E (F.R x) ≠ 0 := fun h0 => by
        have := circCoeff_setPoly (K := E) (F.R x) (-F.pos x)
        rw [h0, circCoeff_zero, ite_eq_left (F.pos_R x)] at this; exact zero_ne_one this
      have hle := (Polynomial.le_rootMultiplicity_iff hRx_ne).mpr hdvd
      rw [hmuR_eq x] at hle; omega
    obtain ⟨d, hd⟩ := hN_dvd
    have hR'_eq : setPoly E (R' x) = (Polynomial.X - 1 : E[X]) ^ μ_R *
        (q' - (Polynomial.X - 1 : E[X]) ^ (N - μ_R) * d) := by
      have heq : setPoly E (R' x) = (setPoly E (F.R x)).comp (Polynomial.X ^ k) -
          (Polynomial.X - 1 : E[X]) ^ N * d := by
        exact eq_sub_of_add_eq (by rw [← hd]; ring)
      rw [heq, hq', Polynomial.C_1, show (Polynomial.X - 1 : E[X]) ^ N =
          (Polynomial.X - 1 : E[X]) ^ μ_R * (Polynomial.X - 1 : E[X]) ^ (N - μ_R) by
          rw [← pow_add, show μ_R + (N - μ_R) = N by omega]]
      ring
    have hR'x_ne : setPoly E (R' x) ≠ 0 := fun h0 => by
      have := circCoeff_setPoly (K := E) (R' x) (mulK (-F.pos x))
      have hmem : mulK (-F.pos x) ∈ R' x := Finset.mem_map_of_mem mulK.toEmbedding (F.pos_R x)
      rw [h0, circCoeff_zero, ite_eq_left hmem] at this
      exact zero_ne_one this
    have h1_ge : μ_R ≤ (setPoly E (R' x)).rootMultiplicity 1 := by
      apply (Polynomial.le_rootMultiplicity_iff hR'x_ne).mpr
      exact ⟨_, by rwa [Polynomial.C_1]⟩
    have h1_le : (setPoly E (R' x)).rootMultiplicity 1 ≤ μ_R := by
      by_contra hgt; push Not at hgt
      have hdvd_s : (Polynomial.X - Polynomial.C 1) ^ (μ_R + 1) ∣ setPoly E (R' x) :=
        (Polynomial.le_rootMultiplicity_iff hR'x_ne).mp hgt
      obtain ⟨w, hw⟩ := hdvd_s
      rw [Polynomial.C_1, hR'_eq] at hw
      have hne_p : (Polynomial.X - 1 : E[X]) ^ μ_R ≠ 0 :=
        pow_ne_zero _ (by have := Polynomial.X_sub_C_ne_zero (1 : E); rwa [Polynomial.C_1] at this)
      have hcof : q' - (Polynomial.X - 1 : E[X]) ^ (N - μ_R) * d = (Polynomial.X - 1 : E[X]) * w := by
        apply mul_left_cancel₀ hne_p
        rw [hw, ← mul_assoc, ← pow_succ]
      have hev0 := congrArg (Polynomial.eval 1) hcof
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_one, sub_self, zero_mul, zero_pow (by omega : N - μ_R ≠ 0),
        sub_zero] at hev0
      rw [hq'_ev] at hev0
      exact hq_ne hev0
    omega
  have hg'_period : ∀ (t : ZMod m) (x : Ω), g' (t + 2 * v) x = g' t x := by
    let r'_fun : Ω → ZMod m → ZMod m := fun x t => (hfactorR'_dil x t).choose.1
    have hr'_mem : ∀ x t, r'_fun x t ∈ R' x := fun x t => ((hfactorR'_dil x t).choose_spec.1).1
    have hr'_sum : ∀ x t, ∃ b ∈ allC, r'_fun x t ∈ R' x ∧ r'_fun x t + b = t := fun x t => by
      obtain ⟨ha, hb, hab⟩ := (hfactorR'_dil x t).choose_spec.1
      exact ⟨(hfactorR'_dil x t).choose.2, hb, ha, hab⟩
    let c'_fun : Ω → ZMod m → ZMod m := fun y t => (hfactorC'_dil y t).choose.2
    have hc'_mem : ∀ y t, c'_fun y t ∈ F.C y := fun y t => ((hfactorC'_dil y t).choose_spec.1).2.1
    have hc'_sum : ∀ y t, ∃ a ∈ allR', c'_fun y t ∈ F.C y ∧ c'_fun y t + a = t := fun y t => by
      obtain ⟨ha, hb, hab⟩ := (hfactorC'_dil y t).choose_spec.1
      exact ⟨(hfactorC'_dil y t).choose.1, ha, hb, by rw [add_comm, hab]⟩
    have hg'_iff : ∀ t x y, g' t x = y ↔ r'_fun x t + c'_fun y t = t := fun t x y => by
      constructor
      · intro hxy
        obtain ⟨i, hi, j, hj, hij⟩ := (hg'_spec t x y).mp hxy
        have h1 := (hfactorR'_dil x t).choose_spec.2 (i, j)
          ⟨hi, Finset.mem_biUnion.mpr ⟨y, Finset.mem_univ _, hj⟩, hij⟩
        have h2 := (hfactorC'_dil y t).choose_spec.2 (i, j)
          ⟨Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ _, hi⟩, hj, hij⟩
        have h1' : r'_fun x t = i := (congrArg Prod.fst h1).symm
        have h2' : c'_fun y t = j := (congrArg Prod.snd h2).symm
        rw [h1', h2', hij]
      · intro hsum
        exact (hg'_spec t x y).mpr ⟨r'_fun x t, hr'_mem x t, c'_fun y t, hc'_mem y t, hsum⟩
    have hchange_g' : ∀ (j : ℕ), j = ℓ₀ ∨ j = L → ∀ (d : ℕ), Odd d → ∀ (t : ZMod m) (x : Ω),
        g' (t + ((d * (h * 2 ^ j) : ℕ) : ZMod m)) x ≠ g' t x := by
      intro j hj d hd t x heq
      have hj_lt : j < n := by rcases hj with rfl | rfl <;> assumption
      let y := g' t x
      have hs1 : r'_fun x t + c'_fun y t = t := (hg'_iff t x y).mp rfl
      have hs2 : r'_fun x (t + ((d * (h * 2 ^ j) : ℕ) : ZMod m)) +
          c'_fun y (t + ((d * (h * 2 ^ j) : ℕ) : ZMod m)) =
          t + ((d * (h * 2 ^ j) : ℕ) : ZMod m) := (hg'_iff _ x y).mp heq
      have hfactorC_sw : IsCyclicFactorization m (F.C y) allR' := fun s => by
        obtain ⟨⟨a, b⟩, ⟨ha, hb, hab⟩, huniq⟩ := hfactorC'_dil y s
        exact ⟨(b, a), ⟨hb, ha, by rw [add_comm, hab]⟩, fun ⟨b', a'⟩ ⟨hb', ha', hba'⟩ => by
          have heq := huniq (a', b') ⟨ha', hb', by rw [add_comm, hba']⟩
          exact Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)⟩
      have hr'_inv : (r'_fun x (t + ((d * (h * 2 ^ j) : ℕ) : ZMod m))).val % 2 ^ (j + 1) =
          (r'_fun x t).val % 2 ^ (j + 1) := by
        rcases hj with rfl | rfl
        · exact hmod_inv (R' x) allC (r'_fun x) (hfactorR'_dil x) (hr'_sum x) ℓ₀ hℓ_lt
            (by rw [hmuR'_eq]; exact hℓ_R) d t
        · exact hmod_inv (R' x) allC (r'_fun x) (hfactorR'_dil x) (hr'_sum x) L hL_lt
            (by rw [hmuR'_eq]; exact hL_R) d t
      have hc'_inv : (c'_fun y (t + ((d * (h * 2 ^ j) : ℕ) : ZMod m))).val % 2 ^ (j + 1) =
          (c'_fun y t).val % 2 ^ (j + 1) := by
        rcases hj with rfl | rfl
        · exact hmod_inv (F.C y) allR' (c'_fun y) hfactorC_sw (hc'_sum y) ℓ₀ hℓ_lt
            (by rw [hnuC_eq]; exact hℓ_C) d t
        · exact hmod_inv (F.C y) allR' (c'_fun y) hfactorC_sw (hc'_sum y) L hL_lt
            (by rw [hnuC_eq]; exact hL_C) d t
      have hm1 := hmod_add j hj_lt _ _ _ hs1
      have hm2 := hmod_add j hj_lt _ _ _ hs2
      rw [Nat.add_mod, hr'_inv, hc'_inv, ← Nat.add_mod] at hm2
      have hteq := hm2.symm.trans hm1
      have hdvd : 2 ^ (j + 1) ∣ m := by
        rw [hm_fac]; exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow 2 (by omega)) h
      rw [ZMod.val_add, Nat.mod_mod_of_dvd _ hdvd, ZMod.val_natCast,
        Nat.add_mod, Nat.mod_mod_of_dvd _ hdvd, ← Nat.add_mod] at hteq
      have hpos : 0 < 2 ^ (j + 1) := pow_pos (by omega) _
      have hlt_t : t.val % 2 ^ (j + 1) < 2 ^ (j + 1) := Nat.mod_lt _ hpos
      have hlt_d : (d * (h * 2 ^ j)) % 2 ^ (j + 1) < 2 ^ (j + 1) := Nat.mod_lt _ hpos
      have hdvd_d : 2 ^ (j + 1) ∣ d * (h * 2 ^ j) := Nat.dvd_of_mod_eq_zero (by
        rw [Nat.add_mod] at hteq
        by_cases hs : t.val % 2 ^ (j + 1) + (d * (h * 2 ^ j)) % 2 ^ (j + 1) < 2 ^ (j + 1)
        · rw [Nat.mod_eq_of_lt hs] at hteq; omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hteq; omega)
      rw [pow_succ, show d * (h * 2 ^ j) = 2 ^ j * (d * h) by ring] at hdvd_d
      have h2dvd : 2 ∣ d * h := (mul_dvd_mul_iff_left (pow_pos (by omega) j).ne').mp hdvd_d
      rw [← even_iff_two_dvd] at h2dvd
      exact Nat.not_even_iff_odd.mpr (hd.mul hh) h2dvd
    intro t x
    have hpow_ge : 2 ≤ 2 ^ (L - ℓ₀) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (L - ℓ₀) := Nat.pow_le_pow_right (by omega) (by omega)
    have hodd_2vm_u : Odd (2 * 2 ^ (L - ℓ₀) - 1) := ⟨2 ^ (L - ℓ₀) - 1, by omega⟩
    have hodd_vm_u : Odd (2 ^ (L - ℓ₀) - 1) := by
      refine ⟨2 ^ (L - ℓ₀ - 1) - 1, ?_⟩
      have : 2 ^ (L - ℓ₀) = 2 * 2 ^ (L - ℓ₀ - 1) := by
        rw [← pow_succ', show L - ℓ₀ - 1 + 1 = L - ℓ₀ by omega]
      omega
    have hodd_uv : Odd (1 + 2 ^ (L - ℓ₀)) := by
      refine ⟨2 ^ (L - ℓ₀ - 1), ?_⟩
      have : 2 ^ (L - ℓ₀) = 2 * 2 ^ (L - ℓ₀ - 1) := by
        rw [← pow_succ', show L - ℓ₀ - 1 + 1 = L - ℓ₀ by omega]
      rw [this]; ring
    have hne1 : g' (t + 2 * v) x ≠ g' (t + u) x := by
      have heq : t + 2 * v = (t + u) + (((2 * 2 ^ (L - ℓ₀) - 1) * (h * 2 ^ ℓ₀) : ℕ) : ZMod m) := by
        have hnat : uN + (2 * 2 ^ (L - ℓ₀) - 1) * (h * 2 ^ ℓ₀) = 2 * vN := by
          dsimp [uN, vN]
          calc h * 2 ^ ℓ₀ + (2 * 2 ^ (L - ℓ₀) - 1) * (h * 2 ^ ℓ₀)
              = (1 + (2 * 2 ^ (L - ℓ₀) - 1)) * (h * 2 ^ ℓ₀) := by ring
            _ = (2 * 2 ^ (L - ℓ₀)) * (h * 2 ^ ℓ₀) := by rw [show 1 + (2 * 2 ^ (L - ℓ₀) - 1) = 2 * 2 ^ (L - ℓ₀) by omega]
            _ = 2 * (h * (2 ^ (L - ℓ₀) * 2 ^ ℓ₀)) := by ring
            _ = 2 * (h * 2 ^ L) := by rw [← pow_add, show L - ℓ₀ + ℓ₀ = L by omega]
        rw [add_assoc, show u + (((2 * 2 ^ (L - ℓ₀) - 1) * (h * 2 ^ ℓ₀) : ℕ) : ZMod m) = 2 * v by
          dsimp [u, v]; rw [← Nat.cast_add, hnat, Nat.cast_mul, Nat.cast_ofNat]]
      rw [heq]; exact hchange_g' ℓ₀ (Or.inl rfl) (2 * 2 ^ (L - ℓ₀) - 1) hodd_2vm_u (t + u) x
    have hne2 : g' (t + 2 * v) x ≠ g' (t + v) x := by
      have heq : t + 2 * v = (t + v) + ((1 * (h * 2 ^ L) : ℕ) : ZMod m) := by
        dsimp [v, vN]; push_cast; ring
      rw [heq]; exact hchange_g' L (Or.inr rfl) 1 odd_one (t + v) x
    have hne3 : g' (t + 2 * v) x ≠ g' (t + u + v) x := by
      have heq : t + 2 * v = (t + u + v) + (((2 ^ (L - ℓ₀) - 1) * (h * 2 ^ ℓ₀) : ℕ) : ZMod m) := by
        have hnat : uN + (2 ^ (L - ℓ₀) - 1) * (h * 2 ^ ℓ₀) = vN := by
          dsimp [uN, vN]
          calc h * 2 ^ ℓ₀ + (2 ^ (L - ℓ₀) - 1) * (h * 2 ^ ℓ₀)
              = (1 + (2 ^ (L - ℓ₀) - 1)) * (h * 2 ^ ℓ₀) := by ring
            _ = 2 ^ (L - ℓ₀) * (h * 2 ^ ℓ₀) := by rw [show 1 + (2 ^ (L - ℓ₀) - 1) = 2 ^ (L - ℓ₀) by omega]
            _ = h * (2 ^ (L - ℓ₀) * 2 ^ ℓ₀) := by ring
            _ = h * 2 ^ L := by rw [← pow_add, show L - ℓ₀ + ℓ₀ = L by omega]
        rw [add_assoc, add_assoc, show v + (((2 ^ (L - ℓ₀) - 1) * (h * 2 ^ ℓ₀) : ℕ) : ZMod m) =
          v + (v - u) by
            congr 1; dsimp [u, v]
            have : (((2 ^ (L - ℓ₀) - 1) * (h * 2 ^ ℓ₀) : ℕ) : ZMod m) + u = v := by
              dsimp [u, v]; rw [← Nat.cast_add, add_comm, hnat]
            exact eq_sub_of_add_eq this]
        ring
      rw [heq]; exact hchange_g' ℓ₀ (Or.inl rfl) (2 ^ (L - ℓ₀) - 1) hodd_vm_u (t + u + v) x
    have h01 : g' t x ≠ g' (t + u) x := (show g' (t + u) x ≠ g' t x by simpa [u, uN] using hchange_g' ℓ₀ (Or.inl rfl) 1 odd_one t x).symm
    have h02 : g' t x ≠ g' (t + v) x := (show g' (t + v) x ≠ g' t x by simpa [v, vN] using hchange_g' L (Or.inr rfl) 1 odd_one t x).symm
    have h03 : g' t x ≠ g' (t + u + v) x := by
      have huv_eq : u + v = (((1 + 2 ^ (L - ℓ₀)) * (h * 2 ^ ℓ₀) : ℕ) : ZMod m) := by
        dsimp [u, v, uN, vN]; push_cast
        rw [show (2 : ZMod m) ^ L = 2 ^ (L - ℓ₀) * 2 ^ ℓ₀ by rw [← pow_add, show L - ℓ₀ + ℓ₀ = L by omega]]
        ring
      rw [add_assoc, huv_eq]
      exact (hchange_g' ℓ₀ (Or.inl rfl) (1 + 2 ^ (L - ℓ₀)) hodd_uv t x).symm
    have h12 : g' (t + u) x ≠ g' (t + v) x := by
      have heq : t + v = (t + u) + (((2 ^ (L - ℓ₀) - 1) * (h * 2 ^ ℓ₀) : ℕ) : ZMod m) := by
        have hnat : uN + (2 ^ (L - ℓ₀) - 1) * (h * 2 ^ ℓ₀) = vN := by
          dsimp [uN, vN]
          calc h * 2 ^ ℓ₀ + (2 ^ (L - ℓ₀) - 1) * (h * 2 ^ ℓ₀)
              = (1 + (2 ^ (L - ℓ₀) - 1)) * (h * 2 ^ ℓ₀) := by ring
            _ = 2 ^ (L - ℓ₀) * (h * 2 ^ ℓ₀) := by rw [show 1 + (2 ^ (L - ℓ₀) - 1) = 2 ^ (L - ℓ₀) by omega]
            _ = h * (2 ^ (L - ℓ₀) * 2 ^ ℓ₀) := by ring
            _ = h * 2 ^ L := by rw [← pow_add, show L - ℓ₀ + ℓ₀ = L by omega]
        rw [add_assoc, show u + (((2 ^ (L - ℓ₀) - 1) * (h * 2 ^ ℓ₀) : ℕ) : ZMod m) = v by
          dsimp [u, v]; rw [← Nat.cast_add, hnat]]
      rw [heq]; exact (hchange_g' ℓ₀ (Or.inl rfl) (2 ^ (L - ℓ₀) - 1) hodd_vm_u (t + u) x).symm
    have h13 : g' (t + u) x ≠ g' (t + u + v) x :=
      (show g' (t + u + v) x ≠ g' (t + u) x by simpa [v, vN] using hchange_g' L (Or.inr rfl) 1 odd_one (t + u) x).symm
    have h23 : g' (t + v) x ≠ g' (t + u + v) x := by
      rw [show t + u + v = (t + v) + u by ring]
      exact (show g' (t + v + u) x ≠ g' (t + v) x by simpa [u, uN] using hchange_g' ℓ₀ (Or.inl rfl) 1 odd_one (t + v) x).symm
    have huniv : ({g' t x, g' (t + u) x, g' (t + v) x, g' (t + u + v) x} : Finset Ω) = Finset.univ := by
      apply Finset.eq_univ_of_card; simp [h01, h02, h03, h12, h13, h23, hcard]
    have hmem : g' (t + 2 * v) x ∈ ({g' t x, g' (t + u) x, g' (t + v) x, g' (t + u + v) x} : Finset Ω) :=
      huniv ▸ Finset.mem_univ _
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h | h
    · exact h
    · exact absurd h hne1
    · exact absurd h hne2
    · exact absurd h hne3
  have hg'_period_z : ∀ (q : ℤ) (t : ZMod m) (x : Ω),
      g' (t + (q : ZMod m) * (2 * v)) x = g' t x := fun q => by
    induction q using Int.induction_on with
    | zero => intro t x; simp
    | succ i ih =>
      intro t x
      rw [Int.cast_add, Int.cast_one, add_mul, one_mul, ← add_assoc, hg'_period, ih]
    | pred i ih =>
      intro t x
      have h := ih (t - 2 * v) x
      have h2 := hg'_period (t - 2 * v) x
      rw [sub_add_cancel] at h2
      rw [show ((-(i : ℤ) - 1 : ℤ) : ZMod m) = ((-(i : ℤ) : ℤ) : ZMod m) - 1 by push_cast; rfl,
        sub_mul, one_mul,
        show t + (((-(i : ℤ) : ℤ) : ZMod m) * (2 * v) - 2 * v) =
          (t - 2 * v) + ((-(i : ℤ) : ℤ) : ZMod m) * (2 * v) by ring, h, h2]
  -- Finale (§8.4): fix `y₀`, partition `Ω` into 2 rows with `r_x(0) ≡ s` and 2 with `s + 2^ℓ₀ (mod 2^{ℓ₀+1})`!
  let y₀ : Ω := x₀
  let s : ℕ := (2 ^ (ℓ₀ + 1) - (c_fun y₀ 0).val % 2 ^ (ℓ₀ + 1)) % 2 ^ (ℓ₀ + 1)
  let S0 : Finset Ω := Finset.univ.filter (fun x => F.g 0 x = y₀ ∨ F.g v x = y₀)
  let S1 : Finset Ω := Finset.univ.filter (fun x => F.g u x = y₀ ∨ F.g (u + v) x = y₀)
  have hS0_card : S0.card = 2 := by
    have hneq : (F.g 0)⁻¹ y₀ ≠ (F.g v)⁻¹ y₀ := fun he => by
      have h1 : F.g v ((F.g v)⁻¹ y₀) = y₀ := (F.g v).apply_symm_apply y₀
      have h2 : F.g 0 ((F.g 0)⁻¹ y₀) = y₀ := (F.g 0).apply_symm_apply y₀
      have : F.g v ((F.g 0)⁻¹ y₀) = F.g 0 ((F.g 0)⁻¹ y₀) :=
        calc F.g v ((F.g 0)⁻¹ y₀) = F.g v ((F.g v)⁻¹ y₀) := by rw [he]
          _ = y₀ := h1
          _ = F.g 0 ((F.g 0)⁻¹ y₀) := h2.symm
      exact hchange_g L (Or.inr rfl) 1 odd_one 0 ((F.g 0)⁻¹ y₀) (by simpa [v, vN] using this)
    have hS0_eq : S0 = {(F.g 0)⁻¹ y₀, (F.g v)⁻¹ y₀} := by
      ext x; simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro (h | h)
        · left; rw [← h]; simp
        · right; rw [← h]; simp
      · rintro (rfl | rfl)
        · left; exact (F.g 0).apply_symm_apply y₀
        · right; exact (F.g v).apply_symm_apply y₀
    rw [hS0_eq, Finset.card_pair hneq]
  have hS1_card : S1.card = 2 := by
    have hneq : (F.g u)⁻¹ y₀ ≠ (F.g (u + v))⁻¹ y₀ := fun he => by
      have h1 : F.g (u + v) ((F.g (u + v))⁻¹ y₀) = y₀ := (F.g (u + v)).apply_symm_apply y₀
      have h2 : F.g u ((F.g u)⁻¹ y₀) = y₀ := (F.g u).apply_symm_apply y₀
      have : F.g (u + v) ((F.g u)⁻¹ y₀) = F.g u ((F.g u)⁻¹ y₀) :=
        calc F.g (u + v) ((F.g u)⁻¹ y₀) = F.g (u + v) ((F.g (u + v))⁻¹ y₀) := by rw [he]
          _ = y₀ := h1
          _ = F.g u ((F.g u)⁻¹ y₀) := h2.symm
      exact hchange_g L (Or.inr rfl) 1 odd_one u ((F.g u)⁻¹ y₀) (by simpa [v, vN] using this)
    have hS1_eq : S1 = {(F.g u)⁻¹ y₀, (F.g (u + v))⁻¹ y₀} := by
      ext x; simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro (h | h)
        · left; rw [← h]; simp
        · right; rw [← h]; simp
      · rintro (rfl | rfl)
        · left; exact (F.g u).apply_symm_apply y₀
        · right; exact (F.g (u + v)).apply_symm_apply y₀
    rw [hS1_eq, Finset.card_pair hneq]
  have hS0_S1_disj : Disjoint S0 S1 := Finset.disjoint_filter.mpr fun x _ h0 h1 => by
    have h4 := h4dist 0 x
    simp only [zero_add] at h4
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
    · exact (hchange_g ℓ₀ (Or.inl rfl) 1 odd_one 0 x) (by simpa [u, uN] using h1.trans h0.symm)
    · have huv_eq : u + v = (((1 + 2 ^ (L - ℓ₀)) * (h * 2 ^ ℓ₀) : ℕ) : ZMod m) := by
        dsimp [u, v, uN, vN]; push_cast
        rw [show (2 : ZMod m) ^ L = 2 ^ (L - ℓ₀) * 2 ^ ℓ₀ by rw [← pow_add, show L - ℓ₀ + ℓ₀ = L by omega]]
        ring
      have hodd_uv : Odd (1 + 2 ^ (L - ℓ₀)) := by
        refine ⟨2 ^ (L - ℓ₀ - 1), ?_⟩
        have : 2 ^ (L - ℓ₀) = 2 * 2 ^ (L - ℓ₀ - 1) := by
          rw [← pow_succ', show L - ℓ₀ - 1 + 1 = L - ℓ₀ by omega]
        rw [this]; ring
      exact (hchange_g ℓ₀ (Or.inl rfl) (1 + 2 ^ (L - ℓ₀)) hodd_uv 0 x)
        (by rw [zero_add, ← huv_eq]; exact h1.trans h0.symm)
    · have hodd_vmu : Odd (2 ^ (L - ℓ₀) - 1) := by
        have hp : 2 ≤ 2 ^ (L - ℓ₀) := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ (L - ℓ₀) := Nat.pow_le_pow_right (by omega) (by omega)
        refine ⟨2 ^ (L - ℓ₀ - 1) - 1, ?_⟩
        have : 2 ^ (L - ℓ₀) = 2 * 2 ^ (L - ℓ₀ - 1) := by
          rw [← pow_succ', show L - ℓ₀ - 1 + 1 = L - ℓ₀ by omega]
        omega
      have heq : v = u + (((2 ^ (L - ℓ₀) - 1) * (h * 2 ^ ℓ₀) : ℕ) : ZMod m) := by
        have hnat : uN + (2 ^ (L - ℓ₀) - 1) * (h * 2 ^ ℓ₀) = vN := by
          dsimp [uN, vN]
          have : 1 ≤ 2 ^ (L - ℓ₀) := Nat.one_le_pow _ _ (by omega)
          calc h * 2 ^ ℓ₀ + (2 ^ (L - ℓ₀) - 1) * (h * 2 ^ ℓ₀)
              = (1 + (2 ^ (L - ℓ₀) - 1)) * (h * 2 ^ ℓ₀) := by ring
            _ = 2 ^ (L - ℓ₀) * (h * 2 ^ ℓ₀) := by rw [show 1 + (2 ^ (L - ℓ₀) - 1) = 2 ^ (L - ℓ₀) by omega]
            _ = h * (2 ^ (L - ℓ₀) * 2 ^ ℓ₀) := by ring
            _ = h * 2 ^ L := by rw [← pow_add, show L - ℓ₀ + ℓ₀ = L by omega]
        dsimp [u, v]; rw [← Nat.cast_add, hnat]
      exact (hchange_g ℓ₀ (Or.inl rfl) (2 ^ (L - ℓ₀) - 1) hodd_vmu u x)
        (by rw [← heq]; exact h0.trans h1.symm)
    · exact (hchange_g ℓ₀ (Or.inl rfl) 1 odd_one v x)
        (by rw [show v + ((1 * (h * 2 ^ ℓ₀) : ℕ) : ZMod m) = u + v by
          dsimp [u, uN]; push_cast; ring]; exact h1.trans h0.symm)
  have hS0_S1_union : S0 ∪ S1 = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_union_of_disjoint hS0_S1_disj, hS0_card, hS1_card, hcard]
  have hshift_mod : ∀ (t : ZMod m), (∃ d : ℕ, t = ((d * (h * 2 ^ ℓ₀) : ℕ) : ZMod m)) →
      ∀ (x : Ω), F.g t x = y₀ →
      ((r_fun x 0).val + (c_fun y₀ 0).val) % 2 ^ (ℓ₀ + 1) = t.val % 2 ^ (ℓ₀ + 1) := by
    intro t ⟨d, hd⟩ x hgx
    have hs := (hg_iff t x y₀).mp hgx
    have hm_t := hmod_add ℓ₀ hℓ_lt _ _ _ hs
    have h0add : ((d * (h * 2 ^ ℓ₀) : ℕ) : ZMod m) = 0 + ((d * (h * 2 ^ ℓ₀) : ℕ) : ZMod m) := (zero_add _).symm
    have hrv : (r_fun x t).val % 2 ^ (ℓ₀ + 1) = (r_fun x 0).val % 2 ^ (ℓ₀ + 1) := by
      rw [hd, h0add]; exact hr_inv ℓ₀ (Or.inl rfl) x d 0
    have hcv : (c_fun y₀ t).val % 2 ^ (ℓ₀ + 1) = (c_fun y₀ 0).val % 2 ^ (ℓ₀ + 1) := by
      rw [hd, h0add]; exact hc_inv ℓ₀ (Or.inl rfl) y₀ d 0
    rw [Nat.add_mod, hrv, hcv, ← Nat.add_mod] at hm_t
    exact hm_t
  have h2ℓ_dvd_m : 2 ^ (ℓ₀ + 1) ∣ m := by
    rw [hm_fac]; exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow 2 (by omega)) h
  have hv_mod : v.val % 2 ^ (ℓ₀ + 1) = 0 := by
    rw [show v = (vN : ZMod m) from rfl, ZMod.val_natCast, Nat.mod_mod_of_dvd _ h2ℓ_dvd_m]
    apply Nat.mod_eq_zero_of_dvd
    dsimp [vN]; exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow 2 (by omega)) h
  have hu_mod : u.val % 2 ^ (ℓ₀ + 1) = 2 ^ ℓ₀ := by
    rw [show u = (uN : ZMod m) from rfl, ZMod.val_natCast, Nat.mod_mod_of_dvd _ h2ℓ_dvd_m]
    dsimp [uN]
    rcases hh with ⟨r', rfl⟩
    rw [show (2 * r' + 1) * 2 ^ ℓ₀ = 2 ^ ℓ₀ + r' * 2 ^ (ℓ₀ + 1) by rw [pow_succ]; ring,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self ℓ₀))]
  have huv_mod : (u + v).val % 2 ^ (ℓ₀ + 1) = 2 ^ ℓ₀ := by
    rw [ZMod.val_add, Nat.mod_mod_of_dvd _ h2ℓ_dvd_m, Nat.add_mod, hu_mod, hv_mod, add_zero,
      Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self ℓ₀))]
  have hk1_2ℓ : ((k - 1 : ℕ) : ZMod m) * ((2 ^ (ℓ₀ + 1) : ℕ) : ZMod m) = 2 * v := by
    have hk_sub : k - 1 = h * 2 ^ (L - ℓ₀) := by dsimp [k]; omega
    rw [hk_sub]; dsimp [v, vN]; push_cast
    rw [show (2 : ZMod m) ^ (ℓ₀ + 1) = 2 * 2 ^ ℓ₀ by rw [pow_succ']]
    calc (h : ZMod m) * 2 ^ (L - ℓ₀) * (2 * 2 ^ ℓ₀)
        = 2 * ((h : ZMod m) * (2 ^ (L - ℓ₀) * 2 ^ ℓ₀)) := by ring
      _ = 2 * ((h : ZMod m) * 2 ^ L) := by rw [← pow_add, show L - ℓ₀ + ℓ₀ = L by omega]
  have hk1_ℓ : ((k - 1 : ℕ) : ZMod m) * ((2 ^ ℓ₀ : ℕ) : ZMod m) = v := by
    have hk_sub : k - 1 = h * 2 ^ (L - ℓ₀) := by dsimp [k]; omega
    rw [hk_sub]; dsimp [v, vN]; push_cast
    calc (h : ZMod m) * 2 ^ (L - ℓ₀) * 2 ^ ℓ₀
        = (h : ZMod m) * (2 ^ (L - ℓ₀) * 2 ^ ℓ₀) := by ring
      _ = (h : ZMod m) * 2 ^ L := by rw [← pow_add, show L - ℓ₀ + ℓ₀ = L by omega]
  let tStar : ZMod m := ((k - 1 : ℕ) : ZMod m) * (s : ZMod m)
  -- On `S0`: `g' tStar x = F.g 0 x`!
  have hS0_eq : ∀ x ∈ S0, g' tStar x = F.g 0 x := by
    intro x hx
    have hmod0 : ((r_fun x 0).val + (c_fun y₀ 0).val) % 2 ^ (ℓ₀ + 1) = 0 := by
      simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      rcases hx with h0 | hv
      · have := hshift_mod 0 ⟨0, by simp⟩ x h0; simpa using this
      · have := hshift_mod v ⟨2 ^ (L - ℓ₀), by
          dsimp [v, vN]; congr 1
          rw [show 2 ^ (L - ℓ₀) * (h * 2 ^ ℓ₀) = h * (2 ^ (L - ℓ₀) * 2 ^ ℓ₀) by ring,
            ← pow_add, show L - ℓ₀ + ℓ₀ = L by omega]⟩ x hv
        rwa [hv_mod] at this
    let M := 2 ^ (ℓ₀ + 1)
    have hM_pos : 0 < M := pow_pos (by omega) _
    have hr_mod : (r_fun x 0).val % M = s := by
      have hc_lt : (c_fun y₀ 0).val % M < M := Nat.mod_lt _ hM_pos
      have hr_lt : (r_fun x 0).val % M < M := Nat.mod_lt _ hM_pos
      have hsum_m : ((r_fun x 0).val % M + (c_fun y₀ 0).val % M) % M = 0 := by
        rwa [← Nat.add_mod]
      change (r_fun x 0).val % M = (M - (c_fun y₀ 0).val % M) % M
      by_cases hc0 : (c_fun y₀ 0).val % M = 0
      · simp only [hc0, add_zero, Nat.mod_mod, Nat.sub_zero, Nat.mod_self] at hsum_m ⊢; exact hsum_m
      · rw [Nat.mod_eq_of_lt (by omega : M - (c_fun y₀ 0).val % M < M)]
        by_cases hsum_eq : (r_fun x 0).val % M + (c_fun y₀ 0).val % M < M
        · rw [Nat.mod_eq_of_lt hsum_eq] at hsum_m; omega
        · have hsub : ((r_fun x 0).val % M + (c_fun y₀ 0).val % M) % M =
              (r_fun x 0).val % M + (c_fun y₀ 0).val % M - M := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          rw [hsub] at hsum_m; omega
    have hs_lt : s < M := Nat.mod_lt _ hM_pos
    have hz : (M : ℤ) ∣ (((r_fun x 0).val : ℤ) - (s : ℤ)) := by
      have hmod_z : (((r_fun x 0).val : ℤ) - (s : ℤ)) % (M : ℤ) = 0 := by
        have h1 : ((r_fun x 0).val : ℤ) % (M : ℤ) = (s : ℤ) := by exact_mod_cast hr_mod
        have hs_m : (s : ℤ) % (M : ℤ) = (s : ℤ) := Int.emod_eq_of_lt (Int.natCast_nonneg s) (by exact_mod_cast hs_lt)
        rw [Int.sub_emod, h1, hs_m, sub_self, Int.zero_emod]
      exact Int.dvd_of_emod_eq_zero hmod_z
    obtain ⟨q, hq⟩ := hz
    have harg : ((k - 1 : ℕ) : ZMod m) * r_fun x 0 = tStar + (q : ZMod m) * (2 * v) := by
      have hr_z : r_fun x 0 = (s : ZMod m) + (q : ZMod m) * ((2 ^ (ℓ₀ + 1) : ℕ) : ZMod m) := by
        have := congrArg (fun z : ℤ => (z : ZMod m)) hq
        simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val] at this
        linear_combination this
      rw [hr_z, mul_add, ← mul_assoc, mul_comm ((k - 1 : ℕ) : ZMod m) (q : ZMod m), mul_assoc,
        hk1_2ℓ]
    rw [← hg'_shift 0 x, zero_add, harg, hg'_period_z]
  -- On `S1`: `g' tStar x = F.g v x`!
  have hS1_eq : ∀ x ∈ S1, g' tStar x = F.g v x := by
    intro x hx
    have hmod1 : ((r_fun x 0).val + (c_fun y₀ 0).val) % 2 ^ (ℓ₀ + 1) = 2 ^ ℓ₀ := by
      simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      rcases hx with hu | huv
      · have := hshift_mod u ⟨1, by simp [u, uN]⟩ x hu; rwa [hu_mod] at this
      · have := hshift_mod (u + v) ⟨1 + 2 ^ (L - ℓ₀), by
          dsimp [u, v, uN, vN]; push_cast
          rw [show (2 : ZMod m) ^ L = 2 ^ (L - ℓ₀) * 2 ^ ℓ₀ by
            rw [← pow_add, show L - ℓ₀ + ℓ₀ = L by omega]]; ring⟩ x huv
        rwa [huv_mod] at this
    have hrv_mod : (r_fun x v).val % 2 ^ (ℓ₀ + 1) = (r_fun x 0).val % 2 ^ (ℓ₀ + 1) := by
      have hv_eq : v = 0 + (((2 ^ (L - ℓ₀) * (h * 2 ^ ℓ₀)) : ℕ) : ZMod m) := by
        dsimp [v, vN]; simp only [zero_add]; congr 1
        rw [show 2 ^ (L - ℓ₀) * (h * 2 ^ ℓ₀) = h * (2 ^ (L - ℓ₀) * 2 ^ ℓ₀) by ring,
          ← pow_add, show L - ℓ₀ + ℓ₀ = L by omega]
      rw [hv_eq]; exact hr_inv ℓ₀ (Or.inl rfl) x (2 ^ (L - ℓ₀)) 0
    let M := 2 ^ (ℓ₀ + 1)
    have hM_pos : 0 < M := pow_pos (by omega) _
    have h2l : M = 2 * 2 ^ ℓ₀ := by dsimp [M]; rw [pow_succ']
    have hr_mod : (r_fun x v).val % M = (s + 2 ^ ℓ₀) % M := by
      rw [hrv_mod]
      have hc_lt : (c_fun y₀ 0).val % M < M := Nat.mod_lt _ hM_pos
      have hr_lt : (r_fun x 0).val % M < M := Nat.mod_lt _ hM_pos
      have hsum_m : ((r_fun x 0).val % M + (c_fun y₀ 0).val % M) % M = 2 ^ ℓ₀ := by
        rwa [← Nat.add_mod]
      have hadd_mod : (s + 2 ^ ℓ₀) % M = ((M - (c_fun y₀ 0).val % M) + 2 ^ ℓ₀) % M := by
        dsimp [s, M]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [hadd_mod]
      have heq_sum : ((r_fun x 0).val % M + (c_fun y₀ 0).val % M) % M = 2 ^ ℓ₀ := hsum_m
      apply Nat.ModEq.add_right_cancel' ((c_fun y₀ 0).val)
      rw [Nat.ModEq, hmod1]
      calc 2 ^ ℓ₀ = (2 ^ ℓ₀ + M) % M := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : 2 ^ ℓ₀ < M)]
        _ = ((M - (c_fun y₀ 0).val % M + 2 ^ ℓ₀) + (c_fun y₀ 0).val % M) % M := by
            congr 1; omega
        _ = ((M - (c_fun y₀ 0).val % M + 2 ^ ℓ₀) + (c_fun y₀ 0).val) % M := by
            rw [Nat.add_mod (M - (c_fun y₀ 0).val % M + 2 ^ ℓ₀), Nat.mod_mod, ← Nat.add_mod]
    have hz : (M : ℤ) ∣ (((r_fun x v).val : ℤ) - (s : ℤ) - (2 ^ ℓ₀ : ℕ)) := by
      have hmod_z : (((r_fun x v).val : ℤ) - ((s : ℤ) + (2 ^ ℓ₀ : ℕ))) % (M : ℤ) = 0 := by
        have h1 : ((r_fun x v).val : ℤ) % (M : ℤ) = (((s + 2 ^ ℓ₀) : ℕ) : ℤ) % (M : ℤ) := by
          exact_mod_cast hr_mod
        rw [Int.sub_emod, h1, show (s : ℤ) + (2 ^ ℓ₀ : ℕ) = ((s + 2 ^ ℓ₀ : ℕ) : ℤ) by push_cast; rfl,
          sub_self, Int.zero_emod]
      rw [show ((r_fun x v).val : ℤ) - (s : ℤ) - (2 ^ ℓ₀ : ℕ) =
          ((r_fun x v).val : ℤ) - ((s : ℤ) + (2 ^ ℓ₀ : ℕ)) by ring]
      exact Int.dvd_of_emod_eq_zero hmod_z
    obtain ⟨q, hq⟩ := hz
    have harg : v + ((k - 1 : ℕ) : ZMod m) * r_fun x v = tStar + ((q + 1 : ℤ) : ZMod m) * (2 * v) := by
      have hr_z : r_fun x v = (s : ZMod m) + ((2 ^ ℓ₀ : ℕ) : ZMod m) +
          (q : ZMod m) * ((2 ^ (ℓ₀ + 1) : ℕ) : ZMod m) := by
        have := congrArg (fun z : ℤ => (z : ZMod m)) hq
        simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val] at this
        linear_combination this
      rw [hr_z, mul_add, mul_add, hk1_ℓ,
        ← mul_assoc, mul_comm ((k - 1 : ℕ) : ZMod m) (q : ZMod m), mul_assoc, hk1_2ℓ,
        Int.cast_add, Int.cast_one]
      ring
    rw [← hg'_shift v x, harg, hg'_period_z]
  -- Thus `σ := (F.g 0)⁻¹ * g' tStar` fixes the 2 elements of `S0` and moves the 2 elements of `S1`,
  -- so `σ` is a single transposition (`Perm.sign σ = -1`), contradicting evenness of `F.g 0` and `g' tStar`!
  let σ : Perm Ω := (F.g 0)⁻¹ * g' tStar
  have hσ_fix : ∀ x ∈ S0, σ x = x := fun x hx => by
    simp [σ, Perm.mul_apply, hS0_eq x hx]
  have hσ_move : ∀ x ∈ S1, σ x ≠ x := fun x hx hfix => by
    have : g' tStar x = F.g 0 x := by
      have := congrArg (F.g 0) hfix; simpa [σ, Perm.mul_apply] using this
    rw [hS1_eq x hx] at this
    exact hchange_g L (Or.inr rfl) 1 odd_one 0 x (by simpa [v, vN] using this)
  obtain ⟨a, b, hab, hS1_pair⟩ := Finset.card_eq_two.mp hS1_card
  have ha1 : a ∈ S1 := hS1_pair ▸ Finset.mem_insert_self a {b}
  have hb1 : b ∈ S1 := hS1_pair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
  have hσa : σ a = b := by
    have hmem : σ a ∈ S0 ∪ S1 := hS0_S1_union ▸ Finset.mem_univ _
    rcases Finset.mem_union.mp hmem with h0 | h1
    · exact absurd (σ.injective (hσ_fix (σ a) h0)) (hσ_move a ha1)
    · rw [hS1_pair] at h1
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1
      exact h1.resolve_left (hσ_move a ha1)
  have hσb : σ b = a := by
    have hmem : σ b ∈ S0 ∪ S1 := hS0_S1_union ▸ Finset.mem_univ _
    rcases Finset.mem_union.mp hmem with h0 | h1
    · exact absurd (σ.injective (hσ_fix (σ b) h0)) (hσ_move b hb1)
    · rw [hS1_pair] at h1
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1
      exact h1.resolve_right (hσ_move b hb1)
  have hσ_swap : σ = Equiv.swap a b := by
    ext x
    have hmem : x ∈ S0 ∪ S1 := hS0_S1_union ▸ Finset.mem_univ x
    rcases Finset.mem_union.mp hmem with h0 | h1
    · have hxa : x ≠ a := fun h => Finset.disjoint_left.mp hS0_S1_disj h0 (h ▸ ha1)
      have hxb : x ≠ b := fun h => Finset.disjoint_left.mp hS0_S1_disj h0 (h ▸ hb1)
      rw [hσ_fix x h0, Equiv.swap_apply_of_ne_of_ne hxa hxb]
    · rw [hS1_pair] at h1
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1
      rcases h1 with rfl | rfl
      · simp [hσa]
      · simp [hσb]
  have hsign_neg : Perm.sign σ = -1 := by rw [hσ_swap, Perm.sign_swap hab]
  have hsign_one : Perm.sign σ = 1 := by
    rw [map_mul, map_inv, hG_even _ (F.g_mem 0), hg'_even tStar]; simp
  exact absurd (hsign_one.symm.trans hsign_neg) (by decide)

end FullCyclesInPrefixCodes


