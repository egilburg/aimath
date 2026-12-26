module

public import Mathlib.Tactic
public import SharpCubicCodeCompletion.CoreDefs
public import SharpCubicCodeCompletion.IntervalFactorization

/-!
# Unary-Factor Row Criterion and Polynomial-Time Cap-2 Solver (`SharpCubicCodeCompletion`)

This module formalizes Section 3 (`sec:unary`) of `sharp_cubic_code_completion`:
1. `UnaryRowSpec`, `solveUnaryRow`, and `lem_unary_row`: exact decidable criterion and
   reconstruction for the unary row equation
   `((if pi_i then 1 else 0) + P₁(X) * (X - 1)) * Q₀(X) = Y(X)`.
2. `natSolveCap2`: computable cap-2 inclusion solver searching orders `1 ≤ n ≤ 2 * H`
   and all interval factorizations `(P₀, Q₀)` in both orientations (`Q = Q₀` and reversed
   `P = P₀`), reconstructing the finite maximal code `C` without signed subtraction.
3. `solveCap2_sound`: soundness of `natSolveCap2` via `char_maximalCode_of_factorization`.
4. `solveCap2_complete_of_order_le`: completeness assuming a cap-2 factorization of order
   `1 ≤ n ≤ 2 * H` with `nonADeg 0 P + nonADeg 0 Q ≤ 1`.
-/

set_option autoImplicit false

@[expose] public section

namespace SharpCubicCodeCompletion

open BoundedCodeFactors ReutenauerFactorization Polynomial

section UnaryRow

/-- Specification for a single unary row at prefix `a^i β`. -/
structure UnaryRowSpec where
  order : ℕ
  P₀ : List ℕ
  Q₀ : List ℕ
  pi_i : Bool
  forcedK : List ℕ
  forcedY : List ℕ
  deriving Repr, DecidableEq

/-- Canonical `P₁` row computed from a lifted complement `Y` of `P₀` modulo `n`:
    `{k | ∃ y ∈ Y, ∃ p ∈ P₀, (y + p) % n = k % n ∧ k < y + p}`. -/
def computeRowP1 (n : ℕ) (P₀ Y : List ℕ) : List ℕ :=
  (Y.flatMap fun y =>
    P₀.flatMap fun p =>
      (List.range ((y + p) / n)).map fun t => (y + p) % n + t * n).dedup

/-- Check that no forced terminal `y ∈ forcedY` blocks a forced gap `k ∈ forcedK`
    via `(y + p) % n = k % n` with `y + p ≤ k`. -/
def noBlockedPairs (n : ℕ) (P₀ forcedK forcedY : List ℕ) : Bool :=
  forcedK.all fun k =>
    forcedY.all fun y =>
      P₀.all fun p =>
        !((y + p) % n == k % n) || decide (k < y + p)

/-- Computable solver for a single unary row `(Y_row, P₁_row)`. -/
def solveUnaryRow (spec : UnaryRowSpec) : Option (List ℕ × List ℕ) :=
  if spec.order == 0 then none
  else if !spec.pi_i then
    if spec.forcedK.isEmpty && spec.forcedY.isEmpty then some ([], [])
    else none
  else if !noBlockedPairs spec.order spec.P₀ spec.forcedK spec.forcedY then none
  else
    let shiftM := if spec.forcedK.isEmpty then 0 else spec.forcedK.foldl max 0 + 1
    (extendComplement spec.order spec.P₀ spec.Q₀ spec.forcedY shiftM).map fun Y =>
      (Y, computeRowP1 spec.order spec.P₀ Y)

/-- Polynomial row equation (`eq:unary`) for a unary row. -/
def UnaryRowEq (_P₀ Q₀ Y P₁ : Finset ℕ) (pi_i : Bool) : Prop :=
  ((if pi_i then (1 : ℤ[X]) else 0) + (P₁.sum fun k => (X : ℤ[X]) ^ k) * (X - 1)) *
    (Q₀.sum fun q => (X : ℤ[X]) ^ q) = (Y.sum fun y => (X : ℤ[X]) ^ y)

/-- Valid solution to `spec` satisfying `eq:unary` and containing all forced entries. -/
def IsUnaryRowSolution (spec : UnaryRowSpec) (Y P₁ : Finset ℕ) : Prop :=
  UnaryRowEq spec.P₀.toFinset spec.Q₀.toFinset Y P₁ spec.pi_i ∧
  (∀ k ∈ spec.forcedK, k ∈ P₁) ∧
  (∀ y ∈ spec.forcedY, y ∈ Y)

private lemma list_mem_le_foldl_max {L : List ℕ} {init x : ℕ} (hx : x ∈ L) :
    x ≤ L.foldl max init := by
  induction L generalizing init with
  | nil => simp at hx
  | cons y ys ih =>
    have hinit : ∀ (M : List ℕ) (a : ℕ), a ≤ M.foldl max a := by
      intro M
      induction M with
      | nil => intro a; exact le_rfl
      | cons z zs ihz =>
        intro a
        exact le_trans (le_max_left a z) (ihz (max a z))
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · simp only [List.foldl_cons]
      exact le_trans (le_max_right init x) (hinit ys (max init x))
    · simp only [List.foldl_cons]
      exact ih hx

private lemma coeff_finset_sum_X_pow' (S : Finset ℕ) (t : ℕ) :
    (S.sum fun i => (X : ℤ[X]) ^ i).coeff t = if t ∈ S then 1 else 0 := by
  classical
  simp only [finsetSum_coeff, coeff_X_pow, eq_comm (a := t)]
  rw [Finset.sum_ite_eq']

private lemma computeRowP1_toFinset (n : ℕ) (P₀ Y : List ℕ) :
    (computeRowP1 n P₀ Y).toFinset =
      (Y.toFinset ×ˢ P₀.toFinset).biUnion fun q =>
        (Finset.range ((q.1 + q.2) / n)).image fun t => (q.1 + q.2) % n + t * n := by
  ext k
  simp only [computeRowP1, List.mem_toFinset, List.mem_dedup, List.mem_flatMap,
    List.mem_map, List.mem_range, Finset.mem_biUnion, Finset.mem_product,
    Finset.mem_image, Finset.mem_range, Prod.exists]
  constructor
  · rintro ⟨y, hy, p, hp, t, ht, rfl⟩
    exact ⟨y, p, ⟨hy, hp⟩, t, ht, rfl⟩
  · rintro ⟨y, p, ⟨hy, hp⟩, t, ht, rfl⟩
    exact ⟨y, hy, p, hp, t, ht, rfl⟩

private lemma rowPoly_of_liftedComplement_canonical {n : ℕ} (hn : 1 ≤ n)
    {P₀ Q₀ Y : Finset ℕ} (hPQ : IsIntervalFact n P₀ Q₀) (hY : IsLiftedComplement n P₀ Y) :
    let P₁c : Finset ℕ := (Y ×ˢ P₀).biUnion fun q =>
      (Finset.range ((q.1 + q.2) / n)).image fun t => (q.1 + q.2) % n + t * n
    (∀ k : ℕ, k ∈ P₁c ↔ ∃ y ∈ Y, ∃ p ∈ P₀, (y + p) % n = k % n ∧ k < y + p) ∧
    (1 + (P₁c.sum fun k => (X : ℤ[X]) ^ k) * (X - 1)) *
      (Q₀.sum fun q => (X : ℤ[X]) ^ q) = (Y.sum fun y => (X : ℤ[X]) ^ y) := by
  intro P₁c
  have hmem : ∀ k : ℕ, k ∈ P₁c ↔ ∃ y ∈ Y, ∃ p ∈ P₀, (y + p) % n = k % n ∧ k < y + p := by
    intro k
    simp only [P₁c, Finset.mem_biUnion, Finset.mem_product, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨⟨y, p⟩, ⟨hy, hp⟩, t, ht, rfl⟩
      refine ⟨y, hy, p, hp, ?_, ?_⟩
      · rw [Nat.add_mul_mod_self_right, Nat.mod_mod]
      · have hdiv := Nat.div_add_mod (y + p) n
        nlinarith
    · rintro ⟨y, hy, p, hp, hmod, hlt⟩
      refine ⟨(y, p), ⟨hy, hp⟩, k / n, ?_, ?_⟩
      · have h1 := Nat.div_add_mod k n
        have h2 := Nat.div_add_mod (y + p) n
        have hrem : k % n = (y + p) % n := hmod.symm
        nlinarith
      · rw [hmod, add_comm (k % n) ((k / n) * n), mul_comm (k / n) n]
        exact Nat.div_add_mod k n
  refine ⟨hmem, ?_⟩
  let P0p : ℤ[X] := P₀.sum fun p => X ^ p
  let Q0p : ℤ[X] := Q₀.sum fun q => X ^ q
  let Yp : ℤ[X] := Y.sum fun y => X ^ y
  let Np : ℤ[X] := (Finset.range n).sum fun t => X ^ t
  have hP0_ne : P0p ≠ 0 := by
    intro h0
    have hev := congrArg (Polynomial.eval (1 : ℤ)) h0
    simp only [P0p, eval_finsetSum, eval_X_pow, one_pow, Finset.sum_const, nsmul_eq_mul,
      mul_one, eval_zero] at hev
    have hPc : P₀.card = 0 := by exact_mod_cast hev
    have hm := hY.1
    rw [hPc, zero_mul] at hm
    omega
  have hNp_mul : Np * (X - 1) = X ^ n - 1 := geom_sum_mul (X : ℤ[X]) n
  have hP0Q0 : P0p * Q0p = Np := hPQ
  have hdisj : ∀ q₁ ∈ Y ×ˢ P₀, ∀ q₂ ∈ Y ×ˢ P₀, q₁ ≠ q₂ →
      Disjoint ((Finset.range ((q₁.1 + q₁.2) / n)).image fun t => (q₁.1 + q₁.2) % n + t * n)
               ((Finset.range ((q₂.1 + q₂.2) / n)).image fun t => (q₂.1 + q₂.2) % n + t * n) := by
    intro q₁ hq₁ q₂ hq₂ hne
    rw [Finset.disjoint_left]
    intro k hk₁ hk₂
    rw [Finset.mem_image] at hk₁ hk₂
    obtain ⟨t₁, _, rfl⟩ := hk₁
    obtain ⟨t₂, _, heqk⟩ := hk₂
    have hmod_eq := congrArg (· % n) heqk
    rw [Nat.add_mul_mod_self_right, Nat.mod_mod, Nat.add_mul_mod_self_right, Nat.mod_mod] at hmod_eq
    rw [Finset.mem_product] at hq₁ hq₂
    obtain ⟨h1, h2⟩ := hY.2 q₁.1 hq₁.1 q₁.2 hq₁.2 q₂.1 hq₂.1 q₂.2 hq₂.2 hmod_eq.symm
    exact hne (Prod.ext h1 h2)
  have hsum_bi : (P₁c.sum fun k => (X : ℤ[X]) ^ k) =
      ∑ q ∈ Y ×ˢ P₀, ∑ t ∈ Finset.range ((q.1 + q.2) / n),
        (X : ℤ[X]) ^ ((q.1 + q.2) % n + t * n) := by
    rw [Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_image]
    intro a _ b _ hab
    have hmul : a * n = b * n := Nat.add_left_cancel hab
    exact Nat.eq_of_mul_eq_mul_right (by omega) hmul
  have hP1c_poly : (P₁c.sum fun k => (X : ℤ[X]) ^ k) * (X ^ n - 1) = P0p * Yp - Np := by
    rw [hsum_bi, Finset.sum_mul]
    have hterm : ∀ q ∈ Y ×ˢ P₀,
        (∑ t ∈ Finset.range ((q.1 + q.2) / n), (X : ℤ[X]) ^ ((q.1 + q.2) % n + t * n)) *
          (X ^ n - 1) = (X : ℤ[X]) ^ (q.1 + q.2) - (X : ℤ[X]) ^ ((q.1 + q.2) % n) := by
      intro q _
      rw [Finset.sum_mul]
      have htel := Finset.sum_range_sub (fun t => (X : ℤ[X]) ^ ((q.1 + q.2) % n + t * n))
        ((q.1 + q.2) / n)
      have hrewrite : ∀ t : ℕ, (X : ℤ[X]) ^ ((q.1 + q.2) % n + t * n) * (X ^ n - 1) =
          (X : ℤ[X]) ^ ((q.1 + q.2) % n + (t + 1) * n) -
          (X : ℤ[X]) ^ ((q.1 + q.2) % n + t * n) := by
        intro t; rw [mul_sub, mul_one, ← pow_add]; congr 2; ring
      simp_rw [hrewrite]
      rw [htel, zero_mul, add_zero]
      have hdiv := Nat.div_add_mod (q.1 + q.2) n
      congr 2; linarith
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
    have hsum1 : (∑ q ∈ Y ×ˢ P₀, (X : ℤ[X]) ^ (q.1 + q.2)) = P0p * Yp := by
      rw [Finset.sum_product]
      dsimp [P0p, Yp]
      rw [Finset.sum_comm, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← pow_add, add_comm p y]
    have hsum2 : (∑ q ∈ Y ×ˢ P₀, (X : ℤ[X]) ^ ((q.1 + q.2) % n)) = Np := by
      dsimp [Np]
      refine Finset.sum_bij (fun q _ => (q.1 + q.2) % n) ?_ ?_ ?_ ?_
      · intro q _; exact Finset.mem_range.mpr (Nat.mod_lt _ (by omega))
      · intro q₁ hq₁ q₂ hq₂ heqm
        rw [Finset.mem_product] at hq₁ hq₂
        obtain ⟨h1, h2⟩ := hY.2 q₁.1 hq₁.1 q₁.2 hq₁.2 q₂.1 hq₂.1 q₂.2 hq₂.2 heqm
        exact Prod.ext h1 h2
      · intro r hr
        rw [Finset.mem_range] at hr
        obtain ⟨q, ⟨hq1, hq2, hqm⟩, _⟩ := hY.existsUnique_add_mod hn r hr
        exact ⟨q, Finset.mem_product.mpr ⟨hq1, hq2⟩, hqm⟩
      · intro _ _; rfl
    rw [hsum1, hsum2]
  apply mul_left_cancel₀ hP0_ne
  calc
    P0p * ((1 + (P₁c.sum fun k => (X : ℤ[X]) ^ k) * (X - 1)) * Q0p)
      = P0p * Q0p + (P₁c.sum fun k => (X : ℤ[X]) ^ k) * ((P0p * Q0p) * (X - 1)) := by ring
    _ = Np + (P₁c.sum fun k => (X : ℤ[X]) ^ k) * (X ^ n - 1) := by rw [hP0Q0, hNp_mul]
    _ = P0p * Yp := by rw [hP1c_poly]; ring

private lemma unaryRowEq_false_iff {n : ℕ} (hn : 1 ≤ n) {P₀ Q₀ Y P₁ : Finset ℕ}
    (hPQ : IsIntervalFact n P₀ Q₀) :
    UnaryRowEq P₀ Q₀ Y P₁ false ↔ Y = ∅ ∧ P₁ = ∅ := by
  constructor
  · intro h
    simp only [UnaryRowEq, Bool.false_eq_true, ↓reduceIte, zero_add] at h
    have hev := congrArg (Polynomial.eval (1 : ℤ)) h
    simp only [eval_mul, eval_sub, eval_X, eval_one, sub_self, mul_zero, zero_mul,
      eval_finsetSum, eval_X_pow, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hev
    have hY_card : Y.card = 0 := by exact_mod_cast hev.symm
    have hY : Y = ∅ := Finset.card_eq_zero.mp hY_card
    subst hY
    simp only [Finset.sum_empty] at h
    have hQ0_ne : (Q₀.sum fun q => (X : ℤ[X]) ^ q) ≠ 0 := by
      intro h0
      have hq := congrArg (Polynomial.eval (1 : ℤ)) h0
      simp only [eval_finsetSum, eval_X_pow, one_pow, Finset.sum_const, nsmul_eq_mul,
        mul_one, eval_zero] at hq
      have hQc : Q₀.card = 0 := by exact_mod_cast hq
      have h0Q : 0 ∈ Q₀ := hPQ.zero_mem_right hn
      rw [Finset.card_eq_zero] at hQc
      rw [hQc] at h0Q
      exact Finset.notMem_empty 0 h0Q
    have hX1_ne : (X - 1 : ℤ[X]) ≠ 0 := by
      intro h0
      have hc := congrArg (fun f : ℤ[X] => f.coeff 1) h0
      simp only [coeff_sub, coeff_X_one, coeff_one] at hc
      norm_num at hc
    have hP1_poly : (P₁.sum fun k => (X : ℤ[X]) ^ k) = 0 := by
      rcases mul_eq_zero.mp h with h1 | h2
      · rcases mul_eq_zero.mp h1 with h11 | h12
        · exact h11
        · exact absurd h12 hX1_ne
      · exact absurd h2 hQ0_ne
    have hP1 : P₁ = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro k hk
      have hc := congrArg (fun f : ℤ[X] => f.coeff k) hP1_poly
      rw [coeff_finset_sum_X_pow', ite_eq_left hk, coeff_zero] at hc
      omega
    exact ⟨rfl, hP1⟩
  · rintro ⟨rfl, rfl⟩
    simp [UnaryRowEq]

/-- Soundness of `solveUnaryRow`: any returned `(Y, P₁)` is `Nodup`, satisfies `eq:unary`,
    contains `forcedY` and `forcedK`, and bounds every element of `Y`. -/
theorem solveUnaryRow_sound (spec : UnaryRowSpec) (hn : 1 ≤ spec.order)
    (hPQ : IsIntervalFact spec.order spec.P₀.toFinset spec.Q₀.toFinset)
    {Y P₁ : List ℕ} (hres : solveUnaryRow spec = some (Y, P₁)) :
    Y.Nodup ∧ P₁.Nodup ∧ IsUnaryRowSolution spec Y.toFinset P₁.toFinset ∧
    ∀ y ∈ Y, y ≤ max (spec.forcedY.foldl max 0)
      ((if spec.forcedK.isEmpty then 0 else spec.forcedK.foldl max 0 + 1) + spec.order) := by
  have hn0 : (spec.order == 0) = false := by simp; omega
  dsimp only [solveUnaryRow] at hres
  rw [ite_eq_right (by simp [hn0])] at hres
  cases hpi : spec.pi_i with
  | false =>
    rw [hpi] at hres
    simp only [Bool.not_false, ↓reduceIte] at hres
    by_cases hfk : (spec.forcedK.isEmpty && spec.forcedY.isEmpty) = true
    · rw [ite_eq_left hfk] at hres
      simp only [Option.some.injEq, Prod.mk.injEq] at hres
      rcases hres with ⟨rfl, rfl⟩
      simp only [Bool.and_eq_true, List.isEmpty_iff] at hfk
      refine ⟨List.nodup_nil, List.nodup_nil, ?_, by simp⟩
      simp only [IsUnaryRowSolution, List.toFinset_nil, hpi]
      refine ⟨(unaryRowEq_false_iff hn hPQ).mpr ⟨rfl, rfl⟩, ?_, ?_⟩
      · intro k hk; rw [hfk.1] at hk; simp at hk
      · intro y hy; rw [hfk.2] at hy; simp at hy
    · have hfk_f : (spec.forcedK.isEmpty && spec.forcedY.isEmpty) = false :=
        Bool.eq_false_iff.mpr hfk
      rw [ite_eq_right (by simp only [hfk_f, Bool.false_eq_true, not_false_eq_true])] at hres
      simp at hres
  | true =>
    rw [hpi] at hres
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hres
    by_cases hnb : noBlockedPairs spec.order spec.P₀ spec.forcedK spec.forcedY = true
    · have hnb_neg : (!noBlockedPairs spec.order spec.P₀ spec.forcedK spec.forcedY) = false := by
        simp only [hnb, Bool.not_true]
      rw [ite_eq_right (by simp only [hnb_neg, Bool.false_eq_true, not_false_eq_true])] at hres
      set shiftM := if spec.forcedK.isEmpty then 0 else spec.forcedK.foldl max 0 + 1
      cases hext : extendComplement spec.order spec.P₀ spec.Q₀ spec.forcedY shiftM with
      | none => rw [hext] at hres; simp at hres
      | some Y' =>
        rw [hext] at hres
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hres
        rcases hres with ⟨rfl, rfl⟩
        obtain ⟨hY_nd, hY_lc, hY_forced, hY_new, hY_max⟩ :=
          extendComplement_sound hn hPQ hext
        obtain ⟨hP1_mem, hP1_poly⟩ := rowPoly_of_liftedComplement_canonical hn hPQ hY_lc
        have hP1_eq : (computeRowP1 spec.order spec.P₀ Y').toFinset =
            (Y'.toFinset ×ˢ spec.P₀.toFinset).biUnion fun q =>
              (Finset.range ((q.1 + q.2) / spec.order)).image fun t =>
                (q.1 + q.2) % spec.order + t * spec.order :=
          computeRowP1_toFinset spec.order spec.P₀ Y'
        refine ⟨hY_nd, List.nodup_dedup _, ?_, hY_max⟩
        refine ⟨?_, ?_, fun y hy => List.mem_toFinset.mpr (hY_forced y hy)⟩
        · dsimp [UnaryRowEq]
          rw [ite_eq_left hpi, hP1_eq]
          exact hP1_poly
        · intro k hk
          rw [hP1_eq, hP1_mem]
          obtain ⟨q, ⟨hq1, hq2, hqmod⟩, _⟩ :=
            hY_lc.existsUnique_add_mod hn (k % spec.order) (Nat.mod_lt k (by omega))
          refine ⟨q.1, hq1, q.2, hq2, hqmod, ?_⟩
          · by_cases hy_mem : q.1 ∈ spec.forcedY
            · dsimp only [noBlockedPairs] at hnb
              rw [List.all_eq_true] at hnb
              have h1 := hnb k hk
              rw [List.all_eq_true] at h1
              have h2 := h1 q.1 hy_mem
              rw [List.all_eq_true] at h2
              have h3 := h2 q.2 (List.mem_toFinset.mp hq2)
              simp only [Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq,
                decide_eq_true_eq] at h3
              rcases h3 with hne | hlt
              · exact absurd hqmod hne
              · exact hlt
            · have hshift_le : shiftM ≤ q.1 :=
                (hY_new q.1 (List.mem_toFinset.mp hq1) hy_mem).1
              have hk_lt_shift : k < shiftM := by
                have hne_empty : spec.forcedK.isEmpty = false := by
                  cases hk_eq : spec.forcedK with
                  | nil => rw [hk_eq] at hk; simp at hk
                  | cons _ _ => rfl
                dsimp [shiftM]
                rw [ite_eq_right (by simp [hne_empty])]
                have := list_mem_le_foldl_max (init := 0) hk
                omega
              omega
    · have hnb_false : noBlockedPairs spec.order spec.P₀ spec.forcedK spec.forcedY = false :=
        Bool.eq_false_iff.mpr hnb
      have hnb_pos : (!noBlockedPairs spec.order spec.P₀ spec.forcedK spec.forcedY) = true := by
        simp only [hnb_false, Bool.not_false]
      rw [ite_eq_left hnb_pos] at hres
      simp at hres

/-- Lemma `lem:unary-row`: `solveUnaryRow spec` succeeds iff there exist `Y, P₁ : Finset ℕ`
    satisfying the unary row equation (`eq:unary`) and containing `forcedK` and `forcedY`. -/
theorem lem_unary_row (spec : UnaryRowSpec) (hn : 1 ≤ spec.order)
    (hPQ : IsIntervalFact spec.order spec.P₀.toFinset spec.Q₀.toFinset) :
    (solveUnaryRow spec).isSome ↔ ∃ Y P₁ : Finset ℕ, IsUnaryRowSolution spec Y P₁ := by
  constructor
  · intro hsome
    obtain ⟨⟨Y, P₁⟩, hres⟩ := Option.isSome_iff_exists.mp hsome
    exact ⟨Y.toFinset, P₁.toFinset, (solveUnaryRow_sound spec hn hPQ hres).2.2.1⟩
  · rintro ⟨Y_wit, P₁_wit, hEq, hK_sub, hY_sub⟩
    have hn0 : (spec.order == 0) = false := by simp; omega
    dsimp only [solveUnaryRow]
    rw [ite_eq_right (by simp [hn0])]
    cases hpi : spec.pi_i with
    | false =>
      rw [hpi] at hEq
      simp only [Bool.not_false, ↓reduceIte]
      obtain ⟨rfl, rfl⟩ := (unaryRowEq_false_iff hn hPQ).mp hEq
      have hK_nil : spec.forcedK.isEmpty = true := by
        rw [List.isEmpty_iff]
        cases hk : spec.forcedK with
        | nil => rfl
        | cons k _ => exact absurd (hK_sub k (by simp [hk])) (Finset.notMem_empty k)
      have hY_nil : spec.forcedY.isEmpty = true := by
        rw [List.isEmpty_iff]
        cases hy : spec.forcedY with
        | nil => rfl
        | cons y _ => exact absurd (hY_sub y (by simp [hy])) (Finset.notMem_empty y)
      simp [hK_nil, hY_nil]
    | true =>
      rw [hpi] at hEq
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      dsimp only [UnaryRowEq] at hEq
      rw [ite_eq_left rfl] at hEq
      have hY_lc : IsLiftedComplement spec.order spec.P₀.toFinset Y_wit :=
        (liftedComplement_iff_rowPoly hn hPQ).mpr ⟨P₁_wit, hEq⟩
      have hP1_uniq := liftedComplement_rowPoly_unique hn hPQ hEq
      have hnb : noBlockedPairs spec.order spec.P₀ spec.forcedK spec.forcedY = true := by
        dsimp only [noBlockedPairs]
        rw [List.all_eq_true]
        intro k hk
        rw [List.all_eq_true]
        intro y hy
        rw [List.all_eq_true]
        intro p hp
        simp only [Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq,
          decide_eq_true_eq]
        by_cases hmod : (y + p) % spec.order = k % spec.order
        · right
          obtain ⟨y', hy', p', hp', hmod', hlt'⟩ := (hP1_uniq k).mp (hK_sub k hk)
          have heq_yp := hY_lc.2 y (hY_sub y hy) p (List.mem_toFinset.mpr hp)
            y' hy' p' hp' (hmod.trans hmod'.symm)
          rw [heq_yp.1, heq_yp.2]
          exact hlt'
        · exact Or.inl hmod
      have hnb_neg : (!noBlockedPairs spec.order spec.P₀ spec.forcedK spec.forcedY) = false := by
        simp [hnb]
      rw [ite_eq_right (by simp [hnb_neg])]
      set shiftM := if spec.forcedK.isEmpty then 0 else spec.forcedK.foldl max 0 + 1
      have hext : (extendComplement spec.order spec.P₀ spec.Q₀ spec.forcedY shiftM).isSome := by
        rw [Option.isSome_iff_exists]
        exact (extendComplement_iff hn hPQ).mpr ⟨Y_wit, hY_lc, hY_sub⟩
      obtain ⟨Y, hY⟩ := Option.isSome_iff_exists.mp hext
      simp [hY]

end UnaryRow

section Cap2Solver

/-- Return the first `some` result from applying `f` to elements of `xs`. -/
def firstSome {α β : Type*} (f : α → Option β) : List α → Option β
  | [] => none
  | x :: xs =>
      match f x with
      | some y => some y
      | none => firstSome f xs

lemma firstSome_eq_some_iff {α β : Type*} {f : α → Option β} {xs : List α} {b : β} :
    firstSome f xs = some b → ∃ x ∈ xs, f x = some b := by
  induction xs with
  | nil => intro h; simp [firstSome] at h
  | cons a rest ih =>
    intro h
    dsimp [firstSome] at h
    cases hfa : f a with
    | some y =>
      rw [hfa] at h
      simp only [Option.some.injEq] at h
      subst h
      exact ⟨a, List.mem_cons_self .., hfa⟩
    | none =>
      rw [hfa] at h
      obtain ⟨x, hx, hfx⟩ := ih h
      exact ⟨x, List.mem_cons_of_mem a hx, hfx⟩

lemma firstSome_isSome_of_mem {α β : Type*} {f : α → Option β} {xs : List α} {x : α}
    (hx : x ∈ xs) (hfx : (f x).isSome) : (firstSome f xs).isSome := by
  induction xs with
  | nil => simp at hx
  | cons a rest ih =>
    dsimp [firstSome]
    cases hfa : f a with
    | some y => simp
    | none =>
      rw [List.mem_cons] at hx
      rcases hx with rfl | hx
      · simp [hfa] at hfx
      · exact ih hx

/-- Monadic map over `Option` for lists. -/
def mapMOption {α β : Type*} (f : α → Option β) : List α → Option (List β)
  | [] => some []
  | x :: xs =>
      match f x, mapMOption f xs with
      | some y, some ys => some (y :: ys)
      | _, _ => none

lemma mapMOption_eq_some_iff {α β : Type*} {f : α → Option β} {xs : List α} {ys : List β} :
    mapMOption f xs = some ys →
    ∀ x ∈ xs, ∃ y ∈ ys, f x = some y := by
  induction xs generalizing ys with
  | nil =>
    intro _ x hx
    simp at hx
  | cons a rest ih =>
    intro h x hx
    dsimp [mapMOption] at h
    cases hfa : f a with
    | none => rw [hfa] at h; simp at h
    | some b =>
      rw [hfa] at h
      cases hrest : mapMOption f rest with
      | none => rw [hrest] at h; simp at h
      | some bs =>
        rw [hrest] at h
        simp only [Option.some.injEq] at h
        subst h
        rw [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact ⟨b, List.mem_cons_self .., hfa⟩
        · obtain ⟨y, hy, hfy⟩ := ih hrest x hx
          exact ⟨y, List.mem_cons_of_mem b hy, hfy⟩

lemma mapMOption_mem_some {α β : Type*} {f : α → Option β} {xs : List α} {ys : List β}
    (h : mapMOption f xs = some ys) :
    ∀ y ∈ ys, ∃ x ∈ xs, f x = some y := by
  induction xs generalizing ys with
  | nil =>
    simp only [mapMOption, Option.some.injEq] at h
    subst h
    intro y hy
    simp at hy
  | cons a rest ih =>
    dsimp [mapMOption] at h
    cases hfa : f a with
    | none => rw [hfa] at h; simp at h
    | some b =>
      rw [hfa] at h
      cases hrest : mapMOption f rest with
      | none => rw [hrest] at h; simp at h
      | some bs =>
        rw [hrest] at h
        simp only [Option.some.injEq] at h
        subst h
        intro y hy
        rw [List.mem_cons] at hy
        rcases hy with rfl | hy
        · exact ⟨a, List.mem_cons_self .., hfa⟩
        · obtain ⟨x, hx, hfx⟩ := ih hrest y hy
          exact ⟨x, List.mem_cons_of_mem a hx, hfx⟩

lemma mapMOption_isSome_iff {α β : Type*} {f : α → Option β} {xs : List α} :
    (mapMOption f xs).isSome ↔ ∀ x ∈ xs, (f x).isSome := by
  induction xs with
  | nil => simp [mapMOption]
  | cons a rest ih =>
    dsimp [mapMOption]
    constructor
    · intro h x hx
      cases hfa : f a with
      | none => rw [hfa] at h; simp at h
      | some b =>
        rw [hfa] at h
        cases hrest : mapMOption f rest with
        | none => rw [hrest] at h; simp at h
        | some bs =>
          rw [List.mem_cons] at hx
          rcases hx with rfl | hx
          · simp [hfa]
          · exact ih.mp (by simp [hrest]) x hx
    · intro hall
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hall a (List.mem_cons_self ..))
      have hrest_some : (mapMOption f rest).isSome :=
        ih.mpr (fun x hx => hall x (List.mem_cons_of_mem a hx))
      obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.mp hrest_some
      rw [hb, hbs]
      simp

/-- Extract 1-marker `(i, β, y)` and 2-marker `(i, β, k, γ, q)` constraints from `D`. -/
def extractCap2Constraints (D : List (List ℕ)) :
    List (ℕ × ℕ × ℕ) × List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  (D.filterMap fun w =>
      match wordRuns 0 w with
      | ([i, y], [β]) => some (i, β, y)
      | _ => none,
   D.filterMap fun w =>
      match wordRuns 0 w with
      | ([i, k, q], [β, γ]) => some (i, β, k, γ, q)
      | _ => none)

private lemma extractCap2Constraints_oneM_mem {D : List (List ℕ)} {i β y : ℕ} :
    (i, β, y) ∈ (extractCap2Constraints D).1 ↔
      ∃ w ∈ D, wordRuns 0 w = ([i, y], [β]) := by
  dsimp only [extractCap2Constraints]
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨w, hwD, hmatch⟩
    cases hwr : wordRuns 0 w with
    | mk rs bs =>
      rw [hwr] at hmatch
      rcases rs with _ | ⟨r0, _ | ⟨r1, _ | ⟨r2, rs3⟩⟩⟩ <;>
        rcases bs with _ | ⟨b1, _ | ⟨b2, bs2⟩⟩ <;>
        simp at hmatch
      rcases hmatch with ⟨rfl, rfl, rfl⟩
      exact ⟨w, hwD, hwr⟩
  · rintro ⟨w, hwD, hwr⟩
    exact ⟨w, hwD, by simp [hwr]⟩

private lemma extractCap2Constraints_twoM_mem {D : List (List ℕ)} {i β k γ q : ℕ} :
    (i, β, k, γ, q) ∈ (extractCap2Constraints D).2 ↔
      ∃ w ∈ D, wordRuns 0 w = ([i, k, q], [β, γ]) := by
  dsimp only [extractCap2Constraints]
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨w, hwD, hmatch⟩
    cases hwr : wordRuns 0 w with
    | mk rs bs =>
      rw [hwr] at hmatch
      rcases rs with _ | ⟨r0, _ | ⟨r1, _ | ⟨r2, _ | ⟨r3, rs4⟩⟩⟩⟩ <;>
        rcases bs with _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, bs3⟩⟩⟩ <;>
        simp at hmatch
      rcases hmatch with ⟨rfl, rfl, rfl, rfl, rfl⟩
      exact ⟨w, hwD, hwr⟩
  · rintro ⟨w, hwD, hwr⟩
    exact ⟨w, hwD, by simp [hwr]⟩

/-- Solve the unary row for active prefix `(i, β)`, returning `(Q₀, [])` directly
    on untracked rows. -/
def solveRowForPair (n : ℕ) (P₀ Q₀ : List ℕ)
    (oneM : List (ℕ × ℕ × ℕ)) (twoM : List (ℕ × ℕ × ℕ × ℕ × ℕ))
    (i β : ℕ) : Option (List ℕ × List ℕ) :=
  let fY := (oneM.filter (fun t => t.1 == i && t.2.1 == β)).map (fun t => t.2.2)
  let fK := (twoM.filter (fun t => t.1 == i && t.2.1 == β)).map (fun t => t.2.2.1)
  if fY.isEmpty && fK.isEmpty then some (Q₀, [])
  else solveUnaryRow ⟨n, P₀, Q₀, true, fK, fY⟩

/-- Solve cap-2 inclusion for a fixed interval factorization `(P₀, Q₀)` of order `n`
    under `Q = Q₀`. -/
def solveUnaryCap2Fixed (A_size n : ℕ) (P₀ Q₀ : List ℕ)
    (oneM : List (ℕ × ℕ × ℕ)) (twoM : List (ℕ × ℕ × ℕ × ℕ × ℕ)) :
    Option (List (List ℕ)) :=
  if !(oneM.all fun t => decide (t.1 ∈ P₀)) then none
  else if !(twoM.all fun t => decide (t.1 ∈ P₀) && decide (t.2.2.2.2 ∈ Q₀)) then none
  else
    let markers := (List.range A_size).drop 1
    let pairs := P₀.flatMap fun i => markers.map fun β => (i, β)
    (mapMOption (fun p =>
      (solveRowForPair n P₀ Q₀ oneM twoM p.1 p.2).map fun res => (p.1, p.2, res.1, res.2))
      pairs).map fun rows =>
      let C₀ := [List.replicate n 0]
      let C₁ := rows.flatMap fun r =>
        r.2.2.1.map fun y => List.replicate r.1 0 ++ [r.2.1] ++ List.replicate y 0
      let C₂ := rows.flatMap fun r =>
        r.2.2.2.flatMap fun k =>
          markers.flatMap fun γ =>
            Q₀.map fun q =>
              List.replicate r.1 0 ++ [r.2.1] ++ List.replicate k 0 ++ [γ] ++ List.replicate q 0
      C₀ ++ C₁ ++ C₂

/-- Solve cap-2 inclusion at a fixed order `n` under `Q = Q₀`. -/
def solveUnaryCap2AtOrder (A_size : ℕ) (D : List (List ℕ)) (n : ℕ) :
    Option (List (List ℕ)) :=
  if !(D.all fun w => if nonACount 0 w == 0 then w.length == n else true) then none
  else
    let (oneM, twoM) := extractCap2Constraints D
    firstSome (fun pq => solveUnaryCap2Fixed A_size n pq.1 pq.2 oneM twoM)
      (allIntervalFactsList n)

/-- Full polynomial-time cap-2 finite maximal code inclusion solver over alphabet `{0, ..., A_size - 1}`
    with distinguished pure letter `0`. -/
def natSolveCap2 (A_size : ℕ) (D : List (List ℕ)) : Option (List (List ℕ)) :=
  if A_size == 0 then
    if D.isEmpty then some [] else none
  else if D.any List.isEmpty then none
  else if D.any (fun w => 2 < nonACount 0 w) then none
  else if D.any (fun w => w.any (fun c => A_size ≤ c)) then none
  else
    let H := finHeightBound 0 D
    let Drev := D.map List.reverse
    firstSome (fun n =>
      match solveUnaryCap2AtOrder A_size D n with
      | some C => some C
      | none => (solveUnaryCap2AtOrder A_size Drev n).map (List.map List.reverse))
      ((List.range (2 * H + 1)).drop 1)

end Cap2Solver

section FPSAlgebra

private noncomputable def evalPowFPS {A : Type*} [DecidableEq A] (a : A) :
    ℤ[X] →+* FPS A ℤ :=
  (Polynomial.aeval (FPS.single [a] (1 : ℤ))).toRingHom

private lemma evalPowFPS_X_pow {A : Type*} [DecidableEq A] (a : A) (k : ℕ) :
    evalPowFPS a ((X : ℤ[X]) ^ k) = FPS.single (List.replicate k a) (1 : ℤ) := by
  simp only [evalPowFPS, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_pow, aeval_X]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ih, FPS.single_mul_single, one_mul, List.replicate_succ]
    rfl

private lemma evalPowFPS_finsetSum {A : Type*} [DecidableEq A] (a : A) (S : Finset ℕ) :
    evalPowFPS a (S.sum fun k => (X : ℤ[X]) ^ k) =
      ∑ k ∈ S, FPS.single (List.replicate k a) (1 : ℤ) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => evalPowFPS_X_pow a k

private lemma evalPowFPS_X_sub_one {A : Type*} [DecidableEq A] (a : A) :
    evalPowFPS a ((X : ℤ[X]) - 1) = FPS.single [a] (1 : ℤ) - 1 := by
  simp [evalPowFPS]

private lemma fps_char_finset_eq_sum {A : Type*} (S : Finset (List A)) :
    (FPS.char (S : Set (List A)) : FPS A ℤ) = ∑ w ∈ S, FPS.single w (1 : ℤ) := by
  ext u
  rw [sum_coeff]
  classical
  simp only [FPS.char_coeff, Finset.mem_coe, FPS.single_coeff, eq_comm (a := u)]
  rw [Finset.sum_ite_eq']

private lemma word1_eq_build {A : Type*} (a β : A) (i y : ℕ) :
    List.replicate i a ++ [β] ++ List.replicate y a = buildWordFromRuns a [i, y] [β] := by
  simp [List.append_assoc]

private lemma word2_eq_build {A : Type*} (a β γ : A) (i k q : ℕ) :
    List.replicate i a ++ [β] ++ List.replicate k a ++ [γ] ++ List.replicate q a =
      buildWordFromRuns a [i, k, q] [β, γ] := by
  simp [List.append_assoc]

private lemma word1_inj {A : Type*} [DecidableEq A] {a : A}
    {i₁ i₂ y₁ y₂ : ℕ} {β₁ β₂ : A} (hβ₁ : β₁ ≠ a) (hβ₂ : β₂ ≠ a)
    (heq : List.replicate i₁ a ++ [β₁] ++ List.replicate y₁ a =
           List.replicate i₂ a ++ [β₂] ++ List.replicate y₂ a) :
    i₁ = i₂ ∧ β₁ = β₂ ∧ y₁ = y₂ := by
  have hwr := congrArg (wordRuns a) heq
  rw [word1_eq_build, word1_eq_build,
    wordRuns_buildWordFromRuns a [i₁, y₁] [β₁] rfl (by simp [hβ₁]),
    wordRuns_buildWordFromRuns a [i₂, y₂] [β₂] rfl (by simp [hβ₂])] at hwr
  cases hwr
  exact ⟨rfl, rfl, rfl⟩

private lemma word2_inj {A : Type*} [DecidableEq A] {a : A}
    {i₁ i₂ k₁ k₂ q₁ q₂ : ℕ} {β₁ β₂ γ₁ γ₂ : A}
    (hβ₁ : β₁ ≠ a) (hβ₂ : β₂ ≠ a) (hγ₁ : γ₁ ≠ a) (hγ₂ : γ₂ ≠ a)
    (heq : List.replicate i₁ a ++ [β₁] ++ List.replicate k₁ a ++ [γ₁] ++ List.replicate q₁ a =
           List.replicate i₂ a ++ [β₂] ++ List.replicate k₂ a ++ [γ₂] ++ List.replicate q₂ a) :
    i₁ = i₂ ∧ β₁ = β₂ ∧ k₁ = k₂ ∧ γ₁ = γ₂ ∧ q₁ = q₂ := by
  have hwr := congrArg (wordRuns a) heq
  rw [word2_eq_build, word2_eq_build,
    wordRuns_buildWordFromRuns a [i₁, k₁, q₁] [β₁, γ₁] rfl (by simp [hβ₁, hγ₁]),
    wordRuns_buildWordFromRuns a [i₂, k₂, q₂] [β₂, γ₂] rfl (by simp [hβ₂, hγ₂])] at hwr
  cases hwr
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private lemma fps_alpha_sub_one_decomp {A : Type*} [Fintype A] [DecidableEq A] (a : A) :
    (FPS.alpha A : FPS A ℤ) - 1 =
      (FPS.single [a] (1 : ℤ) - 1) +
        ∑ γ ∈ Finset.univ.erase a, FPS.single [γ] (1 : ℤ) := by
  ext w
  simp only [sub_coeff, FPS.alpha_coeff, one_coeff, add_coeff, sum_coeff, FPS.single_coeff]
  cases w with
  | nil => simp
  | cons c cs =>
    cases cs with
    | nil =>
      by_cases hca : c = a
      · subst hca
        rw [Finset.sum_eq_zero (fun γ hγ => by simp [Ne.symm (Finset.mem_erase.mp hγ).1])]
        simp
      · rw [Finset.sum_eq_single c (fun γ _ hne => by simp [Ne.symm hne])
          (fun hnot => absurd (Finset.mem_erase.mpr ⟨hca, Finset.mem_univ c⟩) hnot)]
        simp [hca]
    | cons d ds =>
      rw [Finset.sum_eq_zero (fun γ _ => by simp)]
      simp

private lemma fps_cap2_raw_expansion {A : Type*} [Fintype A] [DecidableEq A] (a : A)
    {n : ℕ} {I₀ P₀ Q₀ : Finset ℕ} (hPsub : P₀ ⊆ I₀)
    (hPQ : IsIntervalFact n P₀ Q₀)
    (P₁_row : ℕ → A → Finset ℕ) :
    let Bfin : Finset A := Finset.univ.erase a
    let P_fps : FPS A ℤ :=
      (∑ i ∈ P₀, FPS.single (List.replicate i a) 1) +
      ∑ i ∈ I₀, ∑ β ∈ Bfin,
        FPS.single (List.replicate i a ++ [β]) 1 *
          (∑ k ∈ P₁_row i β, FPS.single (List.replicate k a) 1)
    let Q_fps : FPS A ℤ := ∑ q ∈ Q₀, FPS.single (List.replicate q a) 1
    1 + P_fps * (FPS.alpha A - 1) * Q_fps =
      FPS.single (List.replicate n a) 1 +
      (∑ i ∈ I₀, ∑ β ∈ Bfin,
        FPS.single (List.replicate i a ++ [β]) 1 *
          evalPowFPS a (((if i ∈ P₀ then (1 : ℤ[X]) else 0) +
            ((P₁_row i β).sum fun k => (X : ℤ[X]) ^ k) * (X - 1)) *
            (Q₀.sum fun q => (X : ℤ[X]) ^ q))) +
      (∑ i ∈ I₀, ∑ β ∈ Bfin, ∑ k ∈ P₁_row i β,
        ∑ γ ∈ Bfin, ∑ q ∈ Q₀,
          FPS.single (List.replicate i a ++ [β] ++ List.replicate k a ++ [γ] ++
            List.replicate q a) 1) := by
  intro Bfin P_fps Q_fps
  let P0p : ℤ[X] := P₀.sum fun i => X ^ i
  let Q0p : ℤ[X] := Q₀.sum fun q => X ^ q
  let Np : ℤ[X] := (Finset.range n).sum fun t => X ^ t
  have hQ : Q_fps = evalPowFPS a Q0p := (evalPowFPS_finsetSum a Q₀).symm
  have hP0 : (∑ i ∈ P₀, FPS.single (List.replicate i a) (1 : ℤ)) = evalPowFPS a P0p :=
    (evalPowFPS_finsetSum a P₀).symm
  have hpure : evalPowFPS a P0p * (FPS.single [a] 1 - 1) * evalPowFPS a Q0p =
      FPS.single (List.replicate n a) 1 - 1 := by
    rw [← evalPowFPS_X_sub_one a, ← map_mul, ← map_mul]
    have hpoly : P0p * (X - 1) * Q0p = X ^ n - 1 := by
      calc
        P0p * (X - 1) * Q0p = (P0p * Q0p) * (X - 1) := by ring
        _ = Np * (X - 1) := by rw [hPQ]
        _ = X ^ n - 1 := geom_sum_mul (X : ℤ[X]) n
    rw [hpoly, map_sub, map_one, evalPowFPS_X_pow]
  have hP0_mul_B : evalPowFPS a P0p * (∑ β ∈ Bfin, FPS.single [β] (1 : ℤ)) * evalPowFPS a Q0p =
      ∑ i ∈ P₀, ∑ β ∈ Bfin,
        FPS.single (List.replicate i a ++ [β]) (1 : ℤ) * evalPowFPS a Q0p := by
    rw [← hP0, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [FPS.single_mul_single, one_mul]
  have hP0_split : (∑ i ∈ P₀, ∑ β ∈ Bfin,
        FPS.single (List.replicate i a ++ [β]) (1 : ℤ) * evalPowFPS a Q0p) =
      ∑ i ∈ I₀, ∑ β ∈ Bfin,
        (if i ∈ P₀ then FPS.single (List.replicate i a ++ [β]) (1 : ℤ) * evalPowFPS a Q0p else 0) := by
    symm
    have hinner : ∀ i : ℕ,
        (∑ β ∈ Bfin, if i ∈ P₀ then FPS.single (List.replicate i a ++ [β]) (1 : ℤ) * evalPowFPS a Q0p else 0) =
        if i ∈ P₀ then ∑ β ∈ Bfin, FPS.single (List.replicate i a ++ [β]) (1 : ℤ) * evalPowFPS a Q0p else 0 := by
      intro i; by_cases hi : i ∈ P₀ <;> simp [hi]
    simp_rw [hinner]
    rw [← Finset.sum_filter]
    have hfilt : I₀.filter (· ∈ P₀) = P₀ := by
      ext i
      simp only [Finset.mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨hPsub h, h⟩⟩
    rw [hfilt]
  have hP1_mul_A :
      (∑ i ∈ I₀, ∑ β ∈ Bfin,
        FPS.single (List.replicate i a ++ [β]) 1 *
          (∑ k ∈ P₁_row i β, FPS.single (List.replicate k a) 1)) *
        (FPS.single [a] 1 - 1) * evalPowFPS a Q0p =
      ∑ i ∈ I₀, ∑ β ∈ Bfin,
        FPS.single (List.replicate i a ++ [β]) 1 *
          (evalPowFPS a ((P₁_row i β).sum fun k => (X : ℤ[X]) ^ k) * (FPS.single [a] 1 - 1) *
            evalPowFPS a Q0p) := by
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [← evalPowFPS_finsetSum a (P₁_row i β)]
    simp only [mul_assoc]
  have hP1_mul_B :
      (∑ i ∈ I₀, ∑ β ∈ Bfin,
        FPS.single (List.replicate i a ++ [β]) 1 *
          (∑ k ∈ P₁_row i β, FPS.single (List.replicate k a) 1)) *
        (∑ γ ∈ Bfin, FPS.single [γ] 1) * evalPowFPS a Q0p =
      ∑ i ∈ I₀, ∑ β ∈ Bfin, ∑ k ∈ P₁_row i β, ∑ γ ∈ Bfin, ∑ q ∈ Q₀,
        FPS.single (List.replicate i a ++ [β] ++ List.replicate k a ++ [γ] ++
          List.replicate q a) 1 := by
    rw [← hQ]
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun β _ => ?_
    conv_lhs => arg 1; arg 1; rw [Finset.mul_sum]
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    conv_lhs => arg 1; rw [Finset.mul_sum]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [FPS.single_mul_single, one_mul, List.append_assoc]
  have hrow_combine :
      (∑ i ∈ I₀, ∑ β ∈ Bfin,
        (if i ∈ P₀ then FPS.single (List.replicate i a ++ [β]) (1 : ℤ) * evalPowFPS a Q0p else 0)) +
      (∑ i ∈ I₀, ∑ β ∈ Bfin,
        FPS.single (List.replicate i a ++ [β]) 1 *
          (evalPowFPS a ((P₁_row i β).sum fun k => (X : ℤ[X]) ^ k) * (FPS.single [a] 1 - 1) *
            evalPowFPS a Q0p)) =
      ∑ i ∈ I₀, ∑ β ∈ Bfin,
        FPS.single (List.replicate i a ++ [β]) 1 *
          evalPowFPS a (((if i ∈ P₀ then (1 : ℤ[X]) else 0) +
            ((P₁_row i β).sum fun k => (X : ℤ[X]) ^ k) * (X - 1)) * Q0p) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [map_mul, map_add, map_mul, evalPowFPS_X_sub_one, add_mul, mul_add]
    by_cases hip : i ∈ P₀
    · simp only [hip, ↓reduceIte, map_one, one_mul]
    · simp only [hip, ↓reduceIte, map_zero, mul_zero, zero_mul, zero_add]
  have hdecomp := fps_alpha_sub_one_decomp a
  calc
    1 + P_fps * (FPS.alpha A - 1) * Q_fps
      = 1 + (evalPowFPS a P0p + ∑ i ∈ I₀, ∑ β ∈ Bfin,
          FPS.single (List.replicate i a ++ [β]) 1 *
            (∑ k ∈ P₁_row i β, FPS.single (List.replicate k a) 1)) *
          ((FPS.single [a] 1 - 1) + ∑ γ ∈ Bfin, FPS.single [γ] 1) * evalPowFPS a Q0p := by
        rw [hQ]
        dsimp only [P_fps]
        rw [hP0, hdecomp]
    _ = (1 + evalPowFPS a P0p * (FPS.single [a] 1 - 1) * evalPowFPS a Q0p) +
        (evalPowFPS a P0p * (∑ γ ∈ Bfin, FPS.single [γ] 1) * evalPowFPS a Q0p +
          (∑ i ∈ I₀, ∑ β ∈ Bfin,
            FPS.single (List.replicate i a ++ [β]) 1 *
              (∑ k ∈ P₁_row i β, FPS.single (List.replicate k a) 1)) *
            (FPS.single [a] 1 - 1) * evalPowFPS a Q0p) +
        (∑ i ∈ I₀, ∑ β ∈ Bfin,
          FPS.single (List.replicate i a ++ [β]) 1 *
            (∑ k ∈ P₁_row i β, FPS.single (List.replicate k a) 1)) *
          (∑ γ ∈ Bfin, FPS.single [γ] 1) * evalPowFPS a Q0p := by
        simp only [add_mul, mul_add]; abel
    _ = FPS.single (List.replicate n a) 1 +
        (∑ i ∈ I₀, ∑ β ∈ Bfin,
          FPS.single (List.replicate i a ++ [β]) 1 *
            evalPowFPS a (((if i ∈ P₀ then (1 : ℤ[X]) else 0) +
              ((P₁_row i β).sum fun k => (X : ℤ[X]) ^ k) * (X - 1)) * Q0p)) +
        (∑ i ∈ I₀, ∑ β ∈ Bfin, ∑ k ∈ P₁_row i β, ∑ γ ∈ Bfin, ∑ q ∈ Q₀,
          FPS.single (List.replicate i a ++ [β] ++ List.replicate k a ++ [γ] ++
            List.replicate q a) 1) := by
        rw [hpure, add_sub_cancel, hP0_mul_B, hP0_split, hP1_mul_A, hrow_combine, hP1_mul_B]

private lemma fps_cap2_factor_expansion {A : Type*} [Fintype A] [DecidableEq A] (a : A)
    {n : ℕ} {I₀ P₀ Q₀ : Finset ℕ} (hPsub : P₀ ⊆ I₀)
    (hPQ : IsIntervalFact n P₀ Q₀)
    (Y_row P₁_row : ℕ → A → Finset ℕ)
    (hrow : ∀ i ∈ I₀, ∀ β ∈ Finset.univ.erase a,
      UnaryRowEq P₀ Q₀ (Y_row i β) (P₁_row i β) (decide (i ∈ P₀))) :
    let Bfin : Finset A := Finset.univ.erase a
    let P_fps : FPS A ℤ :=
      (∑ i ∈ P₀, FPS.single (List.replicate i a) 1) +
      ∑ i ∈ I₀, ∑ β ∈ Bfin,
        FPS.single (List.replicate i a ++ [β]) 1 *
          (∑ k ∈ P₁_row i β, FPS.single (List.replicate k a) 1)
    let Q_fps : FPS A ℤ := ∑ q ∈ Q₀, FPS.single (List.replicate q a) 1
    1 + P_fps * (FPS.alpha A - 1) * Q_fps =
      FPS.single (List.replicate n a) 1 +
      (∑ i ∈ I₀, ∑ β ∈ Bfin, ∑ y ∈ Y_row i β,
        FPS.single (List.replicate i a ++ [β] ++ List.replicate y a) 1) +
      (∑ i ∈ I₀, ∑ β ∈ Bfin, ∑ k ∈ P₁_row i β,
        ∑ γ ∈ Bfin, ∑ q ∈ Q₀,
          FPS.single (List.replicate i a ++ [β] ++ List.replicate k a ++ [γ] ++
            List.replicate q a) 1) := by
  intro Bfin P_fps Q_fps
  rw [fps_cap2_raw_expansion a hPsub hPQ P₁_row]
  congr 1
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  refine Finset.sum_congr rfl fun β hβ => ?_
  have hrb := hrow i hi β hβ
  simp only [UnaryRowEq, decide_eq_true_eq] at hrb
  have hrb_eval : evalPowFPS a (((if i ∈ P₀ then (1 : ℤ[X]) else 0) +
      ((P₁_row i β).sum fun k => (X : ℤ[X]) ^ k) * (X - 1)) *
      (Q₀.sum fun q => (X : ℤ[X]) ^ q)) =
      ∑ y ∈ Y_row i β, FPS.single (List.replicate y a) (1 : ℤ) := by
    rw [hrb, evalPowFPS_finsetSum]
  rw [hrb_eval, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [FPS.single_mul_single, one_mul]

private lemma sum_single_coeff_eq_ite {A : Type*} {ι : Type*} (S : Finset ι)
    (f : ι → List A) (hinj : Set.InjOn f S) (w : List A) :
    (∑ x ∈ S, FPS.single (f x) (1 : ℤ)).coeff w =
      by classical exact if ∃ x ∈ S, f x = w then 1 else 0 := by
  classical
  rw [sum_coeff]
  by_cases hw : ∃ x ∈ S, f x = w
  · obtain ⟨x₀, hx₀, rfl⟩ := hw
    rw [ite_eq_left ⟨x₀, hx₀, rfl⟩, Finset.sum_eq_single x₀]
    · simp
    · intro x hx hne
      rw [FPS.single_coeff]
      rw [ite_eq_right]
      intro hfx
      exact hne (hinj hx hx₀ hfx.symm)
    · intro hnot; exact absurd hx₀ hnot
  · rw [ite_eq_right hw]
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [FPS.single_coeff, ite_eq_right]
    intro hfx
    exact hw ⟨x, hx, hfx.symm⟩

private lemma fps_cap2_factor_coeff {A : Type*} [Fintype A] [DecidableEq A] (a : A)
    {n : ℕ} {I₀ P₀ Q₀ : Finset ℕ} (hPsub : P₀ ⊆ I₀)
    (hPQ : IsIntervalFact n P₀ Q₀)
    (Y_row P₁_row : ℕ → A → Finset ℕ)
    (hrow : ∀ i ∈ I₀, ∀ β ∈ Finset.univ.erase a,
      UnaryRowEq P₀ Q₀ (Y_row i β) (P₁_row i β) (decide (i ∈ P₀)))
    (w : List A) :
    let Bfin : Finset A := Finset.univ.erase a
    let P_fps : FPS A ℤ :=
      (∑ i ∈ P₀, FPS.single (List.replicate i a) 1) +
      ∑ i ∈ I₀, ∑ β ∈ Bfin,
        FPS.single (List.replicate i a ++ [β]) 1 *
          (∑ k ∈ P₁_row i β, FPS.single (List.replicate k a) 1)
    let Q_fps : FPS A ℤ := ∑ q ∈ Q₀, FPS.single (List.replicate q a) 1
    ((1 + P_fps * (FPS.alpha A - 1) * Q_fps).coeff w = 0 ∨
      (1 + P_fps * (FPS.alpha A - 1) * Q_fps).coeff w = 1) ∧
    ((1 + P_fps * (FPS.alpha A - 1) * Q_fps).coeff w = 1 ↔
      (w = List.replicate n a) ∨
      (∃ i ∈ I₀, ∃ β ∈ Bfin, ∃ y ∈ Y_row i β,
         w = List.replicate i a ++ [β] ++ List.replicate y a) ∨
      (∃ i ∈ I₀, ∃ β ∈ Bfin, ∃ k ∈ P₁_row i β, ∃ γ ∈ Bfin, ∃ q ∈ Q₀,
         w = List.replicate i a ++ [β] ++ List.replicate k a ++ [γ] ++ List.replicate q a)) := by
  intro Bfin P_fps Q_fps
  rw [fps_cap2_factor_expansion a hPsub hPQ Y_row P₁_row hrow]
  rw [add_coeff, add_coeff]
  let S1 : Finset (ℕ × A × ℕ) :=
    I₀.biUnion fun i => Bfin.biUnion fun β => (Y_row i β).image fun y => (i, β, y)
  let f1 : ℕ × A × ℕ → List A := fun t => List.replicate t.1 a ++ [t.2.1] ++ List.replicate t.2.2 a
  have hS1_sum : (∑ i ∈ I₀, ∑ β ∈ Bfin, ∑ y ∈ Y_row i β,
        FPS.single (List.replicate i a ++ [β] ++ List.replicate y a) (1 : ℤ)) =
      ∑ t ∈ S1, FPS.single (f1 t) (1 : ℤ) := by
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun β _ => ?_
        rw [Finset.sum_image]
        intro y₁ _ y₂ _ h; cases h; rfl
      · intro β₁ _ β₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro t ht₁ ht₂
        simp only [Finset.mem_image] at ht₁ ht₂
        rcases ht₁ with ⟨y₁, _, rfl⟩
        rcases ht₂ with ⟨y₂, _, h⟩
        cases h; exact hne rfl
    · intro i₁ _ i₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro t ht₁ ht₂
      simp only [Finset.mem_biUnion, Finset.mem_image] at ht₁ ht₂
      rcases ht₁ with ⟨β₁, _, y₁, _, rfl⟩
      rcases ht₂ with ⟨β₂, _, y₂, _, h⟩
      cases h; exact hne rfl
  have hf1_inj : Set.InjOn f1 S1 := by
    intro t₁ ht₁ t₂ ht₂ heq
    simp only [S1, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_image] at ht₁ ht₂
    rcases ht₁ with ⟨i₁, _, β₁, hβ₁, y₁, _, rfl⟩
    rcases ht₂ with ⟨i₂, _, β₂, hβ₂, y₂, _, rfl⟩
    have hβ₁' : β₁ ≠ a := (Finset.mem_erase.mp hβ₁).1
    have hβ₂' : β₂ ≠ a := (Finset.mem_erase.mp hβ₂).1
    obtain ⟨rfl, rfl, rfl⟩ := word1_inj hβ₁' hβ₂' heq
    rfl
  let S2 : Finset (ℕ × A × ℕ × A × ℕ) :=
    I₀.biUnion fun i => Bfin.biUnion fun β => (P₁_row i β).biUnion fun k =>
      Bfin.biUnion fun γ => Q₀.image fun q => (i, β, k, γ, q)
  let f2 : ℕ × A × ℕ × A × ℕ → List A := fun t =>
    List.replicate t.1 a ++ [t.2.1] ++ List.replicate t.2.2.1 a ++ [t.2.2.2.1] ++
      List.replicate t.2.2.2.2 a
  have hS2_sum : (∑ i ∈ I₀, ∑ β ∈ Bfin, ∑ k ∈ P₁_row i β, ∑ γ ∈ Bfin, ∑ q ∈ Q₀,
        FPS.single (List.replicate i a ++ [β] ++ List.replicate k a ++ [γ] ++
          List.replicate q a) (1 : ℤ)) =
      ∑ t ∈ S2, FPS.single (f2 t) (1 : ℤ) := by
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun β _ => ?_
        rw [Finset.sum_biUnion]
        · refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_biUnion]
          · refine Finset.sum_congr rfl fun γ _ => ?_
            rw [Finset.sum_image]
            intro q₁ _ q₂ _ h; cases h; rfl
          · intro γ₁ _ γ₂ _ hne
            dsimp only [Function.onFun]
            rw [Finset.disjoint_left]
            intro t ht₁ ht₂
            simp only [Finset.mem_image] at ht₁ ht₂
            rcases ht₁ with ⟨q₁, _, rfl⟩
            rcases ht₂ with ⟨q₂, _, h⟩
            cases h; exact hne rfl
        · intro k₁ _ k₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro t ht₁ ht₂
          simp only [Finset.mem_biUnion, Finset.mem_image] at ht₁ ht₂
          rcases ht₁ with ⟨γ₁, _, q₁, _, rfl⟩
          rcases ht₂ with ⟨γ₂, _, q₂, _, h⟩
          cases h; exact hne rfl
      · intro β₁ _ β₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro t ht₁ ht₂
        simp only [Finset.mem_biUnion, Finset.mem_image] at ht₁ ht₂
        rcases ht₁ with ⟨k₁, _, γ₁, _, q₁, _, rfl⟩
        rcases ht₂ with ⟨k₂, _, γ₂, _, q₂, _, h⟩
        cases h; exact hne rfl
    · intro i₁ _ i₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro t ht₁ ht₂
      simp only [Finset.mem_biUnion, Finset.mem_image] at ht₁ ht₂
      rcases ht₁ with ⟨β₁, _, k₁, _, γ₁, _, q₁, _, rfl⟩
      rcases ht₂ with ⟨β₂, _, k₂, _, γ₂, _, q₂, _, h⟩
      cases h; exact hne rfl
  have hf2_inj : Set.InjOn f2 S2 := by
    intro t₁ ht₁ t₂ ht₂ heq
    simp only [S2, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_image] at ht₁ ht₂
    rcases ht₁ with ⟨i₁, _, β₁, hβ₁, k₁, _, γ₁, hγ₁, q₁, _, rfl⟩
    rcases ht₂ with ⟨i₂, _, β₂, hβ₂, k₂, _, γ₂, hγ₂, q₂, _, rfl⟩
    have hβ₁' : β₁ ≠ a := (Finset.mem_erase.mp hβ₁).1
    have hβ₂' : β₂ ≠ a := (Finset.mem_erase.mp hβ₂).1
    have hγ₁' : γ₁ ≠ a := (Finset.mem_erase.mp hγ₁).1
    have hγ₂' : γ₂ ≠ a := (Finset.mem_erase.mp hγ₂).1
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := word2_inj hβ₁' hβ₂' hγ₁' hγ₂' heq
    rfl
  rw [hS1_sum, hS2_sum, sum_single_coeff_eq_ite S1 f1 hf1_inj w,
    sum_single_coeff_eq_ite S2 f2 hf2_inj w, FPS.single_coeff]
  have h1_iff : (∃ t ∈ S1, f1 t = w) ↔
      ∃ i ∈ I₀, ∃ β ∈ Bfin, ∃ y ∈ Y_row i β,
        w = List.replicate i a ++ [β] ++ List.replicate y a := by
    simp only [S1, f1, Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨i, hi, β, hβ, y, hy, rfl⟩, rfl⟩
      exact ⟨i, hi, β, hβ, y, hy, rfl⟩
    · rintro ⟨i, hi, β, hβ, y, hy, rfl⟩
      exact ⟨(i, β, y), ⟨i, hi, β, hβ, y, hy, rfl⟩, rfl⟩
  have h2_iff : (∃ t ∈ S2, f2 t = w) ↔
      ∃ i ∈ I₀, ∃ β ∈ Bfin, ∃ k ∈ P₁_row i β, ∃ γ ∈ Bfin, ∃ q ∈ Q₀,
        w = List.replicate i a ++ [β] ++ List.replicate k a ++ [γ] ++ List.replicate q a := by
    simp only [S2, f2, Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨i, hi, β, hβ, k, hk, γ, hγ, q, hq, rfl⟩, rfl⟩
      exact ⟨i, hi, β, hβ, k, hk, γ, hγ, q, hq, rfl⟩
    · rintro ⟨i, hi, β, hβ, k, hk, γ, hγ, q, hq, rfl⟩
      exact ⟨(i, β, k, γ, q), ⟨i, hi, β, hβ, k, hk, γ, hγ, q, hq, rfl⟩, rfl⟩
  have h0_deg : w = List.replicate n a → nonACount a w = 0 := by
    rintro rfl; simp
  have h1_deg : (∃ t ∈ S1, f1 t = w) → nonACount a w = 1 := by
    rintro ⟨t, ht, rfl⟩
    simp only [S1, Finset.mem_biUnion, Finset.mem_image] at ht
    rcases ht with ⟨i, _, β, hβ, y, _, rfl⟩
    have hβ' : β ≠ a := (Finset.mem_erase.mp hβ).1
    simp [f1, hβ']
  have h2_deg : (∃ t ∈ S2, f2 t = w) → nonACount a w = 2 := by
    rintro ⟨t, ht, rfl⟩
    simp only [S2, Finset.mem_biUnion, Finset.mem_image] at ht
    rcases ht with ⟨i, _, β, hβ, k, _, γ, hγ, q, _, rfl⟩
    have hβ' : β ≠ a := (Finset.mem_erase.mp hβ).1
    have hγ' : γ ≠ a := (Finset.mem_erase.mp hγ).1
    simp [f2, hβ', hγ']
  by_cases hc0 : w = List.replicate n a
  · have hc1 : ¬ (∃ t ∈ S1, f1 t = w) := fun h => by
      have := h0_deg hc0; have := h1_deg h; omega
    have hc2 : ¬ (∃ t ∈ S2, f2 t = w) := fun h => by
      have := h0_deg hc0; have := h2_deg h; omega
    rw [ite_eq_left hc0, ite_eq_right hc1, ite_eq_right hc2]
    rw [add_zero, add_zero]
    exact ⟨Or.inr rfl, iff_of_true rfl (Or.inl hc0)⟩
  · by_cases hc1 : ∃ t ∈ S1, f1 t = w
    · have hc2 : ¬ (∃ t ∈ S2, f2 t = w) := fun h => by
        have := h1_deg hc1; have := h2_deg h; omega
      rw [ite_eq_right hc0, ite_eq_left hc1, ite_eq_right hc2]
      rw [zero_add, add_zero]
      exact ⟨Or.inr rfl, iff_of_true rfl (Or.inr (Or.inl (h1_iff.mp hc1)))⟩
    · by_cases hc2 : ∃ t ∈ S2, f2 t = w
      · rw [ite_eq_right hc0, ite_eq_right hc1, ite_eq_left hc2]
        rw [zero_add, zero_add]
        exact ⟨Or.inr rfl, iff_of_true rfl (Or.inr (Or.inr (h2_iff.mp hc2)))⟩
      · rw [ite_eq_right hc0, ite_eq_right hc1, ite_eq_right hc2]
        rw [add_zero, add_zero]
        refine ⟨Or.inl rfl, iff_of_false (by decide) ?_⟩
        rintro (h | h | h)
        · exact hc0 h
        · exact hc1 (h1_iff.mpr h)
        · exact hc2 (h2_iff.mpr h)

end FPSAlgebra

section Soundness

private lemma mem_markers_iff {A_size β : ℕ} :
    β ∈ (List.range A_size).drop 1 ↔ 1 ≤ β ∧ β < A_size := by
  cases A_size with
  | zero => simp
  | succ m =>
    rw [List.range_succ_eq_map, List.drop_succ_cons, List.drop_zero, List.mem_map]
    constructor
    · rintro ⟨k, hk, rfl⟩
      rw [List.mem_range] at hk
      omega
    · intro ⟨h1, hlt⟩
      refine ⟨β - 1, List.mem_range.mpr (by omega), by omega⟩

private lemma nonACount_zero_map_finVal {A_size : ℕ} (hA : 1 ≤ A_size)
    (w : List (Fin A_size)) :
    nonACount 0 (w.map Fin.val) = nonACount ⟨0, hA⟩ w := by
  induction w with
  | nil => simp
  | cons c cs ih =>
    simp only [List.map_cons, nonACount_cons, ih]
    have hiff : c.val = 0 ↔ c = ⟨0, hA⟩ := by
      constructor
      · intro h; exact Fin.ext h
      · intro h; simp [h]
    by_cases h : c = ⟨0, hA⟩
    · simp [h]
    · have h' : c.val ≠ 0 := fun hv => h (hiff.mp hv)
      simp [h, h']

private lemma exists_fin_word {A_size : ℕ} (w : List ℕ) (hw : ∀ c ∈ w, c < A_size) :
    ∃ w' : List (Fin A_size), w'.map Fin.val = w := by
  induction w with
  | nil => exact ⟨[], rfl⟩
  | cons c cs ih =>
    have hc : c < A_size := hw c (List.mem_cons_self ..)
    obtain ⟨cs', hcs'⟩ := ih (fun x hx => hw x (List.mem_cons_of_mem c hx))
    exact ⟨⟨c, hc⟩ :: cs', by simp [hcs']⟩

private lemma solveRowForPair_sound {n : ℕ} (hn : 1 ≤ n) {P₀ Q₀ : List ℕ}
    (hPQ : IsIntervalFact n P₀.toFinset Q₀.toFinset)
    (oneM : List (ℕ × ℕ × ℕ)) (twoM : List (ℕ × ℕ × ℕ × ℕ × ℕ))
    {i β : ℕ} {Y P₁ : List ℕ}
    (hres : solveRowForPair n P₀ Q₀ oneM twoM i β = some (Y, P₁)) :
    UnaryRowEq P₀.toFinset Q₀.toFinset Y.toFinset P₁.toFinset true ∧
    (∀ y, (i, β, y) ∈ oneM → y ∈ Y) ∧
    (∀ k γ q, (i, β, k, γ, q) ∈ twoM → k ∈ P₁) := by
  dsimp only [solveRowForPair] at hres
  set fY := (oneM.filter (fun t => t.1 == i && t.2.1 == β)).map (fun t => t.2.2)
  set fK := (twoM.filter (fun t => t.1 == i && t.2.1 == β)).map (fun t => t.2.2.1)
  split_ifs at hres with hfk
  · simp only [Option.some.injEq, Prod.mk.injEq] at hres
    rcases hres with ⟨rfl, rfl⟩
    simp only [Bool.and_eq_true, List.isEmpty_iff] at hfk
    refine ⟨?_, ?_, ?_⟩
    · simp [UnaryRowEq]
    · intro y hy
      have hym : y ∈ fY := List.mem_map.mpr
        ⟨(i, β, y), List.mem_filter.mpr ⟨hy, by simp⟩, rfl⟩
      rw [hfk.1] at hym
      simp at hym
    · intro k γ q hmem
      have hkm : k ∈ fK := List.mem_map.mpr
        ⟨(i, β, k, γ, q), List.mem_filter.mpr ⟨hmem, by simp⟩, rfl⟩
      rw [hfk.2] at hkm
      simp at hkm
  · obtain ⟨_, _, ⟨hEq, hK_sub, hY_sub⟩, _⟩ :=
      solveUnaryRow_sound ⟨n, P₀, Q₀, true, fK, fY⟩ hn hPQ hres
    refine ⟨hEq, ?_, ?_⟩
    · intro y hy
      exact List.mem_toFinset.mp (hY_sub y (List.mem_map.mpr
        ⟨(i, β, y), List.mem_filter.mpr ⟨hy, by simp⟩, rfl⟩))
    · intro k γ q hmem
      exact List.mem_toFinset.mp (hK_sub k (List.mem_map.mpr
        ⟨(i, β, k, γ, q), List.mem_filter.mpr ⟨hmem, by simp⟩, rfl⟩))

private lemma solveUnaryCap2AtOrder_sound (A_size : ℕ) (hA : 1 ≤ A_size)
    (D C : List (List ℕ)) (n : ℕ) (hn : 1 ≤ n)
    (hD_cap : ∀ w ∈ D, nonACount 0 w ≤ 2)
    (hD_alpha : ∀ w ∈ D, ∀ c ∈ w, c < A_size)
    (hres : solveUnaryCap2AtOrder A_size D n = some C) :
    let Cset : Set (List (Fin A_size)) := {w | w.map Fin.val ∈ C}
    Cset.Finite ∧ IsMaximalCode Cset ∧
      (∀ w ∈ D, w ∈ C) ∧ (∀ w ∈ C, ∀ c ∈ w, c < A_size) ∧
      (∀ w ∈ C, nonACount 0 w ≤ 2) ∧ List.replicate n 0 ∈ C := by
  intro Cset
  let a0 : Fin A_size := ⟨0, hA⟩
  dsimp only [solveUnaryCap2AtOrder] at hres
  by_cases hpure : (D.all fun w => if nonACount 0 w == 0 then w.length == n else true) = true
  · have hpure_neg : (!(D.all fun w => if nonACount 0 w == 0 then w.length == n else true)) = false := by
      simp only [hpure, Bool.not_true]
    rw [ite_eq_right (by simp only [hpure_neg, Bool.false_eq_true, not_false_eq_true])] at hres
    obtain ⟨⟨P₀, Q₀⟩, hPQ_mem, hfixed⟩ := firstSome_eq_some_iff hres
    obtain ⟨_, _, hPQ_fact⟩ := mem_allIntervalFactsList_sound hn hPQ_mem
    set oneM := (extractCap2Constraints D).1
    set twoM := (extractCap2Constraints D).2
    dsimp only [solveUnaryCap2Fixed] at hfixed
    by_cases h1 : (oneM.all fun t => decide (t.1 ∈ P₀)) = true
    · have h1_neg : (!(oneM.all fun t => decide (t.1 ∈ P₀))) = false := by simp only [h1, Bool.not_true]
      rw [ite_eq_right (by simp only [h1_neg, Bool.false_eq_true, not_false_eq_true])] at hfixed
      by_cases h2 : (twoM.all fun t => decide (t.1 ∈ P₀) && decide (t.2.2.2.2 ∈ Q₀)) = true
      · have h2_neg : (!(twoM.all fun t => decide (t.1 ∈ P₀) && decide (t.2.2.2.2 ∈ Q₀))) = false := by
          simp only [h2, Bool.not_true]
        rw [ite_eq_right (by simp only [h2_neg, Bool.false_eq_true, not_false_eq_true])] at hfixed
        set markers := (List.range A_size).drop 1
        set pairs := P₀.flatMap fun i => markers.map fun β => (i, β)
        cases hmap : mapMOption (fun p : ℕ × ℕ =>
            (solveRowForPair n P₀ Q₀ oneM twoM p.1 p.2).map fun res =>
              (p.1, p.2, res.1, res.2)) pairs with
        | none => rw [hmap] at hfixed; simp at hfixed
        | some rows =>
          rw [hmap] at hfixed
          simp only [Option.map_some, Option.some.injEq] at hfixed
          subst hfixed
          let Y_row : ℕ → Fin A_size → Finset ℕ := fun i β =>
            ((solveRowForPair n P₀ Q₀ oneM twoM i β.val).getD ([], [])).1.toFinset
          let P₁_row : ℕ → Fin A_size → Finset ℕ := fun i β =>
            ((solveRowForPair n P₀ Q₀ oneM twoM i β.val).getD ([], [])).2.toFinset
          have hpair_ok : ∀ i ∈ P₀.toFinset, ∀ β ∈ Finset.univ.erase a0,
              ∃ res, solveRowForPair n P₀ Q₀ oneM twoM i β.val = some res ∧
                (i, β.val, res.1, res.2) ∈ rows ∧
                Y_row i β = res.1.toFinset ∧ P₁_row i β = res.2.toFinset := by
            intro i hi β hβ
            have hβ_ne : β ≠ a0 := (Finset.mem_erase.mp hβ).1
            have hβ_pos : 1 ≤ β.val := by
              have hne0 : β.val ≠ 0 := fun h0 => hβ_ne (Fin.ext h0)
              omega
            have hβ_mem : β.val ∈ markers := mem_markers_iff.mpr ⟨hβ_pos, β.isLt⟩
            have hp_mem : (i, β.val) ∈ pairs :=
              List.mem_flatMap.mpr ⟨i, List.mem_toFinset.mp hi, List.mem_map.mpr ⟨β.val, hβ_mem, rfl⟩⟩
            obtain ⟨r, hr_mem, hrf⟩ := mapMOption_eq_some_iff hmap (i, β.val) hp_mem
            cases hsol : solveRowForPair n P₀ Q₀ oneM twoM i β.val with
            | none => rw [hsol] at hrf; simp at hrf
            | some res =>
              rw [hsol] at hrf
              simp only [Option.map_some, Option.some.injEq] at hrf
              rw [← hrf] at hr_mem
              refine ⟨res, rfl, hr_mem, ?_, ?_⟩
              · simp [Y_row, hsol]
              · simp [P₁_row, hsol]
          have hrow_eq : ∀ i ∈ P₀.toFinset, ∀ β ∈ Finset.univ.erase a0,
              UnaryRowEq P₀.toFinset Q₀.toFinset (Y_row i β) (P₁_row i β) (decide (i ∈ P₀.toFinset)) := by
            intro i hi β hβ
            obtain ⟨res, hsol, _, hYeq, hP1eq⟩ := hpair_ok i hi β hβ
            have hsol' := (solveRowForPair_sound hn hPQ_fact oneM twoM hsol).1
            rw [hYeq, hP1eq, decide_eq_true hi]
            exact hsol'
          let Bfin : Finset (Fin A_size) := Finset.univ.erase a0
          let P_fin : Finset (List (Fin A_size)) :=
            (P₀.toFinset.image fun i => List.replicate i a0) ∪
            (P₀.toFinset.biUnion fun i => Bfin.biUnion fun β =>
              (P₁_row i β).image fun k => List.replicate i a0 ++ [β] ++ List.replicate k a0)
          let Q_fin : Finset (List (Fin A_size)) :=
            Q₀.toFinset.image fun q => List.replicate q a0
          have hP0_mem : [] ∈ P_fin := by
            apply Finset.mem_union_left
            exact Finset.mem_image.mpr ⟨0, hPQ_fact.zero_mem_left hn, rfl⟩
          have hQ0_mem : [] ∈ Q_fin :=
            Finset.mem_image.mpr ⟨0, hPQ_fact.zero_mem_right hn, rfl⟩
          have hP_char : (FPS.char (P_fin : Set (List (Fin A_size))) : FPS (Fin A_size) ℤ) =
              (∑ i ∈ P₀.toFinset, FPS.single (List.replicate i a0) 1) +
              ∑ i ∈ P₀.toFinset, ∑ β ∈ Bfin,
                FPS.single (List.replicate i a0 ++ [β]) 1 *
                  (∑ k ∈ P₁_row i β, FPS.single (List.replicate k a0) 1) := by
            rw [fps_char_finset_eq_sum]
            have hdisj : Disjoint (P₀.toFinset.image fun i => List.replicate i a0)
                (P₀.toFinset.biUnion fun i => Bfin.biUnion fun β =>
                  (P₁_row i β).image fun k => List.replicate i a0 ++ [β] ++ List.replicate k a0) := by
              rw [Finset.disjoint_left]
              intro w hw1 hw2
              simp only [Finset.mem_image, Finset.mem_biUnion] at hw1 hw2
              rcases hw1 with ⟨i₁, _, rfl⟩
              rcases hw2 with ⟨i₂, _, β, hβ, k, _, heq⟩
              have h0 := congrArg (nonACount a0) heq
              have hβ' : β ≠ a0 := (Finset.mem_erase.mp hβ).1
              simp [hβ'] at h0
            rw [Finset.sum_union hdisj]
            congr 1
            · rw [Finset.sum_image]
              intro i₁ _ i₂ _ h
              simpa using h
            · rw [Finset.sum_biUnion]
              · refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.sum_biUnion]
                · refine Finset.sum_congr rfl fun β _ => ?_
                  rw [Finset.sum_image]
                  · rw [Finset.mul_sum]
                    refine Finset.sum_congr rfl fun k _ => ?_
                    rw [FPS.single_mul_single, one_mul]
                  · intro k₁ _ k₂ _ heq
                    have := congrArg List.length heq
                    simp only [List.length_append, List.length_replicate, List.length_singleton] at this
                    omega
                · intro β₁ hβ₁ β₂ hβ₂ hne
                  dsimp only [Function.onFun]
                  rw [Finset.disjoint_left]
                  intro w hw1 hw2
                  simp only [Finset.mem_image] at hw1 hw2
                  rcases hw1 with ⟨k₁, _, rfl⟩
                  rcases hw2 with ⟨k₂, _, heq⟩
                  have hβ₁' : β₁ ≠ a0 := (Finset.mem_erase.mp hβ₁).1
                  have hβ₂' : β₂ ≠ a0 := (Finset.mem_erase.mp hβ₂).1
                  exact hne (word1_inj hβ₂' hβ₁' heq).2.1.symm
              · intro i₁ _ i₂ _ hne
                dsimp only [Function.onFun]
                rw [Finset.disjoint_left]
                intro w hw1 hw2
                simp only [Finset.mem_biUnion, Finset.mem_image] at hw1 hw2
                rcases hw1 with ⟨β₁, hβ₁, k₁, _, rfl⟩
                rcases hw2 with ⟨β₂, hβ₂, k₂, _, heq⟩
                have hβ₁' : β₁ ≠ a0 := (Finset.mem_erase.mp hβ₁).1
                have hβ₂' : β₂ ≠ a0 := (Finset.mem_erase.mp hβ₂).1
                exact hne (word1_inj hβ₂' hβ₁' heq).1.symm
          have hQ_char : (FPS.char (Q_fin : Set (List (Fin A_size))) : FPS (Fin A_size) ℤ) =
              ∑ q ∈ Q₀.toFinset, FPS.single (List.replicate q a0) 1 := by
            rw [fps_char_finset_eq_sum, Finset.sum_image]
            intro q₁ _ q₂ _ h
            simpa using h
          let F : FPS (Fin A_size) ℤ :=
            1 + (FPS.char (P_fin : Set (List (Fin A_size))) : FPS (Fin A_size) ℤ) *
              (FPS.alpha (Fin A_size) - 1) * FPS.char (Q_fin : Set (List (Fin A_size)))
          have hF_coeff : ∀ w : List (Fin A_size),
              (F.coeff w = 0 ∨ F.coeff w = 1) ∧
              (F.coeff w = 1 ↔
                (w = List.replicate n a0) ∨
                (∃ i ∈ P₀.toFinset, ∃ β ∈ Bfin, ∃ y ∈ Y_row i β,
                   w = List.replicate i a0 ++ [β] ++ List.replicate y a0) ∨
                (∃ i ∈ P₀.toFinset, ∃ β ∈ Bfin, ∃ k ∈ P₁_row i β, ∃ γ ∈ Bfin, ∃ q ∈ Q₀.toFinset,
                   w = List.replicate i a0 ++ [β] ++ List.replicate k a0 ++ [γ] ++ List.replicate q a0)) := by
            intro w
            dsimp only [F]
            rw [hP_char, hQ_char]
            have hfc := fps_cap2_factor_coeff a0 (Finset.Subset.refl P₀.toFinset) hPQ_fact Y_row P₁_row hrow_eq w
            exact hfc
          have hC_iff : ∀ w : List (Fin A_size), F.coeff w = 1 ↔ w ∈ Cset := by
            intro w
            have hcond_iff :
                ((w = List.replicate n a0) ∨
                 (∃ i ∈ P₀.toFinset, ∃ β ∈ Bfin, ∃ y ∈ Y_row i β,
                    w = List.replicate i a0 ++ [β] ++ List.replicate y a0) ∨
                 (∃ i ∈ P₀.toFinset, ∃ β ∈ Bfin, ∃ k ∈ P₁_row i β, ∃ γ ∈ Bfin, ∃ q ∈ Q₀.toFinset,
                    w = List.replicate i a0 ++ [β] ++ List.replicate k a0 ++ [γ] ++ List.replicate q a0)) ↔
                w ∈ Cset := by
              dsimp only [Cset]
              rw [Set.mem_ofPred_eq]
              simp only [List.mem_append, List.mem_singleton, List.mem_flatMap, List.mem_map]
              constructor
              · rintro (rfl | ⟨i, hi, β, hβ, y, hy, rfl⟩ | ⟨i, hi, β, hβ, k, hk, γ, hγ, q, hq, rfl⟩)
                · left; left; simp [a0]
                · obtain ⟨res, _, hr_mem, hYeq, _⟩ := hpair_ok i hi β hβ
                  left; right
                  refine ⟨(i, β.val, res.1, res.2), hr_mem, y, ?_, ?_⟩
                  · rw [← List.mem_toFinset, ← hYeq]; exact hy
                  · simp [a0]
                · obtain ⟨res, _, hr_mem, _, hP1eq⟩ := hpair_ok i hi β hβ
                  have hγ_ne : γ ≠ a0 := (Finset.mem_erase.mp hγ).1
                  have hγ_pos : 1 ≤ γ.val := by
                    have hne0 : γ.val ≠ 0 := fun h0 => hγ_ne (Fin.ext h0)
                    omega
                  have hγ_mem : γ.val ∈ markers := mem_markers_iff.mpr ⟨hγ_pos, γ.isLt⟩
                  right
                  refine ⟨(i, β.val, res.1, res.2), hr_mem, k, ?_, γ.val, hγ_mem, q,
                    List.mem_toFinset.mp hq, ?_⟩
                  · rw [← List.mem_toFinset, ← hP1eq]; exact hk
                  · simp [a0]
              · rintro ((hw0 | ⟨r, hr_mem, y, hy, hwy⟩) | ⟨r, hr_mem, k, hk, γ_val, hγ_mem, q, hq, hwy⟩)
                · left
                  apply List.map_injective_iff.mpr Fin.val_injective
                  simpa [a0] using hw0
                · obtain ⟨⟨i, β_val⟩, hp_mem, hrf⟩ := mapMOption_mem_some hmap r hr_mem
                  cases hsol : solveRowForPair n P₀ Q₀ oneM twoM i β_val with
                  | none => rw [hsol] at hrf; simp at hrf
                  | some res =>
                    rw [hsol] at hrf
                    simp only [Option.map_some, Option.some.injEq] at hrf
                    subst hrf
                    simp only [pairs, List.mem_flatMap, List.mem_map] at hp_mem
                    rcases hp_mem with ⟨i', hi', β', hβ_mem, heqp⟩
                    cases heqp
                    obtain ⟨_, hβlt⟩ := mem_markers_iff.mp hβ_mem
                    let β : Fin A_size := ⟨β_val, hβlt⟩
                    have hβ_fin : β ∈ Bfin := Finset.mem_erase.mpr
                      ⟨fun heq => by have := congrArg Fin.val heq; simp [β, a0] at this; omega, Finset.mem_univ _⟩
                    right; left
                    refine ⟨i, List.mem_toFinset.mpr hi', β, hβ_fin, y, ?_, ?_⟩
                    · simp only [Y_row, β, hsol, Option.getD_some, List.mem_toFinset]
                      exact hy
                    · apply List.map_injective_iff.mpr Fin.val_injective
                      simpa [a0, β] using hwy.symm
                · obtain ⟨⟨i, β_val⟩, hp_mem, hrf⟩ := mapMOption_mem_some hmap r hr_mem
                  cases hsol : solveRowForPair n P₀ Q₀ oneM twoM i β_val with
                  | none => rw [hsol] at hrf; simp at hrf
                  | some res =>
                    rw [hsol] at hrf
                    simp only [Option.map_some, Option.some.injEq] at hrf
                    subst hrf
                    simp only [pairs, List.mem_flatMap, List.mem_map] at hp_mem
                    rcases hp_mem with ⟨i', hi', β', hβ_mem, heqp⟩
                    cases heqp
                    obtain ⟨_, hβlt⟩ := mem_markers_iff.mp hβ_mem
                    let β : Fin A_size := ⟨β_val, hβlt⟩
                    have hβ_fin : β ∈ Bfin := Finset.mem_erase.mpr
                      ⟨fun heq => by have := congrArg Fin.val heq; simp [β, a0] at this; omega, Finset.mem_univ _⟩
                    obtain ⟨_, hγlt⟩ := mem_markers_iff.mp hγ_mem
                    let γ : Fin A_size := ⟨γ_val, hγlt⟩
                    have hγ_fin : γ ∈ Bfin := Finset.mem_erase.mpr
                      ⟨fun heq => by have := congrArg Fin.val heq; simp [γ, a0] at this; omega, Finset.mem_univ _⟩
                    right; right
                    refine ⟨i, List.mem_toFinset.mpr hi', β, hβ_fin, k, ?_, γ, hγ_fin,
                      q, List.mem_toFinset.mpr hq, ?_⟩
                    · simp only [P₁_row, β, hsol, Option.getD_some, List.mem_toFinset]
                      exact hk
                    · apply List.map_injective_iff.mpr Fin.val_injective
                      simpa [a0, β, γ] using hwy.symm
            exact (hF_coeff w).2.trans hcond_iff
          have h01 : ∀ w, F.coeff w = 0 ∨ F.coeff w = 1 := fun w => (hF_coeff w).1
          obtain ⟨hCfin, hCmax, _⟩ := char_maximalCode_of_factorization P_fin Q_fin hP0_mem hQ0_mem h01
          have hCeq : {w : List (Fin A_size) | F.coeff w = 1} = Cset := by
            ext w; exact hC_iff w
          rw [hCeq] at hCfin hCmax
          refine ⟨hCfin, hCmax, ?_, ?_, ?_, ?_⟩
          · intro w hwD
            have hw_cap := hD_cap w hwD
            have hlen_wr := wordRuns_length 0 w
            have hsnd_wr := wordRuns_snd_length 0 w
            have hbuild := buildWordFromRuns_wordRuns 0 w
            have hbs_ne := wordRuns_mem_snd_ne 0 w
            rcases hwr : wordRuns 0 w with ⟨rs, bs⟩
            rw [hwr] at hlen_wr hsnd_wr hbuild hbs_ne
            dsimp only at hlen_wr hsnd_wr hbuild hbs_ne
            rcases bs with _ | ⟨β, _ | ⟨γ, bs2⟩⟩
            · have hdeg0 : nonACount 0 w = 0 := by
                simp only [List.length_nil] at hsnd_wr; exact hsnd_wr.symm
              rw [List.all_eq_true] at hpure
              have hlen_n := hpure w hwD
              simp only [hdeg0, beq_self_eq_true, ↓reduceIte, beq_iff_eq] at hlen_n
              have hw_rep := (nonACount_eq_zero_iff 0 w).mp hdeg0
              rw [hlen_n] at hw_rep
              simp [hw_rep]
            · rcases rs with _ | ⟨i, rs1⟩
              · simp at hlen_wr
              rcases rs1 with _ | ⟨y, rs2⟩
              · simp at hlen_wr
              rcases rs2 with _ | ⟨z, rs3⟩
              swap
              · simp at hlen_wr
              have h1m : (i, β, y) ∈ oneM :=
                extractCap2Constraints_oneM_mem.mpr ⟨w, hwD, hwr⟩
              rw [List.all_eq_true] at h1
              have hi_mem : i ∈ P₀ := by simpa using h1 (i, β, y) h1m
              have hβ_ne : β ≠ 0 := hbs_ne β (by simp)
              have hβ_lt : β < A_size := hD_alpha w hwD β (by rw [← hbuild]; simp)
              have hβ_mem : β ∈ markers := mem_markers_iff.mpr ⟨by omega, hβ_lt⟩
              have hp_mem : (i, β) ∈ pairs :=
                List.mem_flatMap.mpr ⟨i, hi_mem, List.mem_map.mpr ⟨β, hβ_mem, rfl⟩⟩
              obtain ⟨r, hr_mem, hrf⟩ := mapMOption_eq_some_iff hmap (i, β) hp_mem
              cases hsol : solveRowForPair n P₀ Q₀ oneM twoM i β with
              | none => rw [hsol] at hrf; simp at hrf
              | some res =>
                rw [hsol] at hrf
                simp only [Option.map_some, Option.some.injEq] at hrf
                subst hrf
                have hy_mem : y ∈ res.1 := (solveRowForPair_sound hn hPQ_fact oneM twoM hsol).2.1 y h1m
                have hw_eq : w = List.replicate i 0 ++ [β] ++ List.replicate y 0 := by
                  rw [← hbuild]
                  simp [buildWordFromRuns, List.append_assoc]
                rw [hw_eq]
                simp only [List.mem_append, List.mem_flatMap, List.mem_map]
                left; right
                exact ⟨(i, β, res.1, res.2), hr_mem, y, hy_mem, rfl⟩
            · have hbs2_nil : bs2 = [] := by
                simp only [List.length_cons] at hsnd_wr
                exact List.length_eq_zero_iff.mp (by omega)
              subst hbs2_nil
              rcases rs with _ | ⟨i, rs1⟩
              · simp at hlen_wr
              rcases rs1 with _ | ⟨k, rs2⟩
              · simp at hlen_wr
              rcases rs2 with _ | ⟨q, rs3⟩
              · simp at hlen_wr
              rcases rs3 with _ | ⟨z, rs4⟩
              swap
              · simp at hlen_wr
              have h2m : (i, β, k, γ, q) ∈ twoM :=
                extractCap2Constraints_twoM_mem.mpr ⟨w, hwD, hwr⟩
              rw [List.all_eq_true] at h2
              have h2check := h2 (i, β, k, γ, q) h2m
              simp only [Bool.and_eq_true, decide_eq_true_eq] at h2check
              rcases h2check with ⟨hi_mem, hq_mem⟩
              have hβ_ne : β ≠ 0 := hbs_ne β (by simp)
              have hγ_ne : γ ≠ 0 := hbs_ne γ (by simp)
              have hβ_lt : β < A_size := hD_alpha w hwD β (by rw [← hbuild]; simp)
              have hγ_lt : γ < A_size := hD_alpha w hwD γ (by rw [← hbuild]; simp)
              have hβ_mem : β ∈ markers := mem_markers_iff.mpr ⟨by omega, hβ_lt⟩
              have hγ_mem : γ ∈ markers := mem_markers_iff.mpr ⟨by omega, hγ_lt⟩
              have hp_mem : (i, β) ∈ pairs :=
                List.mem_flatMap.mpr ⟨i, hi_mem, List.mem_map.mpr ⟨β, hβ_mem, rfl⟩⟩
              obtain ⟨r, hr_mem, hrf⟩ := mapMOption_eq_some_iff hmap (i, β) hp_mem
              cases hsol : solveRowForPair n P₀ Q₀ oneM twoM i β with
              | none => rw [hsol] at hrf; simp at hrf
              | some res =>
                rw [hsol] at hrf
                simp only [Option.map_some, Option.some.injEq] at hrf
                subst hrf
                have hk_mem : k ∈ res.2 :=
                  (solveRowForPair_sound hn hPQ_fact oneM twoM hsol).2.2 k γ q h2m
                have hw_eq : w = List.replicate i 0 ++ [β] ++ List.replicate k 0 ++ [γ] ++ List.replicate q 0 := by
                  rw [← hbuild]
                  simp [buildWordFromRuns, List.append_assoc]
                rw [hw_eq]
                simp only [List.mem_append, List.mem_flatMap, List.mem_map]
                right
                exact ⟨(i, β, res.1, res.2), hr_mem, k, hk_mem, γ, hγ_mem, q, hq_mem, rfl⟩
          · intro w hwC c hc
            simp only [List.mem_append, List.mem_singleton, List.mem_flatMap, List.mem_map] at hwC
            rcases hwC with (rfl | ⟨r, hr_mem, y, _, rfl⟩) | ⟨r, hr_mem, k, _, γ, hγ_mem, q, _, rfl⟩
            · rcases List.mem_replicate.mp hc with ⟨_, rfl⟩; exact hA
            · obtain ⟨⟨i, β⟩, hp_mem, hrf⟩ := mapMOption_mem_some hmap r hr_mem
              cases hsol : solveRowForPair n P₀ Q₀ oneM twoM i β with
              | none => rw [hsol] at hrf; simp at hrf
              | some res =>
                rw [hsol] at hrf; simp only [Option.map_some, Option.some.injEq] at hrf; subst hrf
                simp only [pairs, List.mem_flatMap, List.mem_map] at hp_mem
                rcases hp_mem with ⟨_, _, β', hβ_mem, heqp⟩
                cases heqp
                have hβ_lt := (mem_markers_iff.mp hβ_mem).2
                simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at hc
                rcases hc with (⟨_, rfl⟩ | rfl) | ⟨_, rfl⟩ <;> omega
            · obtain ⟨⟨i, β⟩, hp_mem, hrf⟩ := mapMOption_mem_some hmap r hr_mem
              cases hsol : solveRowForPair n P₀ Q₀ oneM twoM i β with
              | none => rw [hsol] at hrf; simp at hrf
              | some res =>
                rw [hsol] at hrf; simp only [Option.map_some, Option.some.injEq] at hrf; subst hrf
                simp only [pairs, List.mem_flatMap, List.mem_map] at hp_mem
                rcases hp_mem with ⟨_, _, β', hβ_mem, heqp⟩
                cases heqp
                have hβ_lt := (mem_markers_iff.mp hβ_mem).2
                have hγ_lt := (mem_markers_iff.mp hγ_mem).2
                simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at hc
                rcases hc with (((⟨_, rfl⟩ | rfl) | ⟨_, rfl⟩) | rfl) | ⟨_, rfl⟩ <;> omega
          · intro w hwC
            simp only [List.mem_append, List.mem_singleton, List.mem_flatMap, List.mem_map] at hwC
            rcases hwC with (rfl | ⟨r, _, y, _, rfl⟩) | ⟨r, _, k, _, γ, _, q, _, rfl⟩
            · simp
            · simp only [nonACount_append, nonACount_replicate_self, zero_add, add_zero]
              by_cases h : r.2.1 = 0 <;> simp [h]
            · simp only [nonACount_append, nonACount_replicate_self, zero_add, add_zero]
              by_cases h1 : r.2.1 = 0 <;> by_cases h2 : γ = 0 <;> simp [h1, h2]
          · simp
      · have h2f : (twoM.all fun t => decide (t.1 ∈ P₀) && decide (t.2.2.2.2 ∈ Q₀)) = false :=
          Bool.eq_false_iff.mpr h2
        have h2pos : (!(twoM.all fun t => decide (t.1 ∈ P₀) && decide (t.2.2.2.2 ∈ Q₀))) = true := by
          simp only [h2f, Bool.not_false]
        rw [ite_eq_left h2pos] at hfixed
        simp at hfixed
    · have h1f : (oneM.all fun t => decide (t.1 ∈ P₀)) = false := Bool.eq_false_iff.mpr h1
      have h1pos : (!(oneM.all fun t => decide (t.1 ∈ P₀))) = true := by
        simp only [h1f, Bool.not_false]
      rw [ite_eq_left h1pos] at hfixed
      simp at hfixed
  · have hpf : (D.all fun w => if nonACount 0 w == 0 then w.length == n else true) = false :=
      Bool.eq_false_iff.mpr hpure
    have hppos : (!(D.all fun w => if nonACount 0 w == 0 then w.length == n else true)) = true := by
      simp only [hpf, Bool.not_false]
    rw [ite_eq_left hppos] at hres
    simp at hres

/-- Soundness of `natSolveCap2`: if `natSolveCap2 A_size D = some C`, then `C` defines a
    finite maximal code over `Fin A_size` containing `D`, of cap `≤ 2` and pure-`0` order
    `1 ≤ n ≤ 2 * finHeightBound 0 D`. -/
theorem solveCap2_sound (A_size : ℕ) (hA : 1 ≤ A_size) (D C : List (List ℕ))
    (hD : ∀ w ∈ D, ∀ c ∈ w, c < A_size)
    (hres : natSolveCap2 A_size D = some C) :
    ({w : List (Fin A_size) | w.map Fin.val ∈ C}).Finite ∧
      IsMaximalCode ({w : List (Fin A_size) | w.map Fin.val ∈ C}) ∧
      (∀ w ∈ D, w ∈ C) ∧ (∀ w ∈ C, ∀ c ∈ w, c < A_size) ∧
      (∀ w ∈ C, nonACount (0 : ℕ) w ≤ 2) ∧
      ∃ n, 1 ≤ n ∧ n ≤ 2 * finHeightBound 0 D ∧ List.replicate n 0 ∈ C := by
  dsimp only [natSolveCap2] at hres
  have hA0 : (A_size == 0) = false := by simp; omega
  rw [ite_eq_right (by simp [hA0])] at hres
  by_cases hnil : D.any List.isEmpty = true
  · rw [ite_eq_left hnil] at hres; simp at hres
  · rw [ite_eq_right hnil] at hres
    by_cases hcap : D.any (fun w => 2 < nonACount 0 w) = true
    · rw [ite_eq_left hcap] at hres; simp at hres
    · rw [ite_eq_right hcap] at hres
      by_cases halpha : D.any (fun w => w.any (fun c => A_size ≤ c)) = true
      · rw [ite_eq_left halpha] at hres; simp at hres
      · rw [ite_eq_right halpha] at hres
        have hD_cap : ∀ w ∈ D, nonACount 0 w ≤ 2 := by
          intro w hw
          by_contra hgt
          apply hcap
          rw [List.any_eq_true]
          exact ⟨w, hw, by simpa using Nat.lt_of_not_ge hgt⟩
        obtain ⟨n, hn_mem, hn_res⟩ := firstSome_eq_some_iff hres
        have hn_bounds : 1 ≤ n ∧ n ≤ 2 * finHeightBound 0 D := by
          have hmem_range : n ∈ List.range (2 * finHeightBound 0 D + 1) :=
            List.mem_of_mem_drop hn_mem
          have hlt := List.mem_range.mp hmem_range
          have hpos : 1 ≤ n := by
            by_contra hn0
            have h0 : n = 0 := by omega
            subst h0
            rw [List.range_succ_eq_map] at hn_mem
            simp only [List.drop_succ_cons, List.drop_zero, List.mem_map] at hn_mem
            rcases hn_mem with ⟨k, _, hk⟩
            omega
          exact ⟨hpos, by omega⟩
        cases hfwd : solveUnaryCap2AtOrder A_size D n with
        | some Cf =>
          rw [hfwd] at hn_res
          simp only [Option.some.injEq] at hn_res
          subst hn_res
          obtain ⟨hfin, hmax, hDC, hCa, hCcap, hrep⟩ :=
            solveUnaryCap2AtOrder_sound A_size hA D Cf n hn_bounds.1 hD_cap hD hfwd
          exact ⟨hfin, hmax, hDC, hCa, hCcap, n, hn_bounds.1, hn_bounds.2, hrep⟩
        | none =>
          rw [hfwd] at hn_res
          cases hrev : solveUnaryCap2AtOrder A_size (D.map List.reverse) n with
          | none => rw [hrev] at hn_res; simp at hn_res
          | some Crev =>
            rw [hrev] at hn_res
            simp only [Option.map_some, Option.some.injEq] at hn_res
            subst hn_res
            have hDrev_cap : ∀ w ∈ D.map List.reverse, nonACount 0 w ≤ 2 := by
              intro w hw
              rw [List.mem_map] at hw
              rcases hw with ⟨u, hu, rfl⟩
              rw [nonACount_reverse]
              exact hD_cap u hu
            have hDrev_alpha : ∀ w ∈ D.map List.reverse, ∀ c ∈ w, c < A_size := by
              intro w hw c hc
              rw [List.mem_map] at hw
              rcases hw with ⟨u, hu, rfl⟩
              exact hD u hu c (List.mem_reverse.mp hc)
            obtain ⟨hfin_r, hmax_r, hDC_r, hCa_r, hCcap_r, hrep_r⟩ :=
              solveUnaryCap2AtOrder_sound A_size hA (D.map List.reverse) Crev n hn_bounds.1
                hDrev_cap hDrev_alpha hrev
            have hCset_eq : {w : List (Fin A_size) | w.map Fin.val ∈ Crev.map List.reverse} =
                List.reverse '' {w : List (Fin A_size) | w.map Fin.val ∈ Crev} := by
              ext w
              simp only [Set.mem_ofPred_eq, Set.mem_image, List.mem_map]
              constructor
              · intro ⟨u, hu, huw⟩
                refine ⟨w.reverse, ?_, List.reverse_reverse w⟩
                rw [List.map_reverse, ← huw, List.reverse_reverse]
                exact hu
              · rintro ⟨u, hu, rfl⟩
                exact ⟨u.map Fin.val, hu, by simp⟩
            refine ⟨?_, ?_, ?_, ?_, ?_, n, hn_bounds.1, hn_bounds.2, ?_⟩
            · rw [hCset_eq]
              exact hfin_r.image List.reverse
            · rw [hCset_eq, isMaximalCode_reverse_general]
              exact hmax_r
            · intro w hwD
              rw [List.mem_map]
              exact ⟨w.reverse, hDC_r w.reverse (List.mem_map_of_mem hwD), List.reverse_reverse w⟩
            · intro w hwC c hc
              rw [List.mem_map] at hwC
              rcases hwC with ⟨u, hu, rfl⟩
              exact hCa_r u hu c (List.mem_reverse.mp hc)
            · intro w hwC
              rw [List.mem_map] at hwC
              rcases hwC with ⟨u, hu, rfl⟩
              rw [nonACount_reverse]
              exact hCcap_r u hu
            · rw [List.mem_map]
              exact ⟨List.replicate n 0, hrep_r, by simp⟩

end Soundness

section Completeness

private noncomputable def fpsReverse {A : Type*} (F : FPS A ℤ) : FPS A ℤ :=
  ⟨fun w => F.coeff w.reverse⟩

@[simp]
private lemma fpsReverse_coeff {A : Type*} (F : FPS A ℤ) (w : List A) :
    (fpsReverse F).coeff w = F.coeff w.reverse := rfl

private lemma fpsReverse_one {A : Type*} :
    (fpsReverse (1 : FPS A ℤ) : FPS A ℤ) = 1 := by
  ext w
  cases w with
  | nil => simp
  | cons a u => simp

private lemma fpsReverse_sub {A : Type*} (F G : FPS A ℤ) :
    fpsReverse (F - G) = fpsReverse F - fpsReverse G := by
  ext w; simp

private lemma fpsReverse_alpha {A : Type*} :
    (fpsReverse (FPS.alpha A : FPS A ℤ) : FPS A ℤ) = FPS.alpha A := by
  ext w
  simp [List.length_reverse]

private lemma fpsReverse_char {A : Type*} (L : Set (List A)) :
    (fpsReverse (FPS.char L : FPS A ℤ) : FPS A ℤ) = FPS.char (List.reverse '' L) := by
  ext w
  classical
  simp only [fpsReverse_coeff, FPS.char_coeff, Set.mem_image]
  have hiff : w.reverse ∈ L ↔ ∃ x ∈ L, x.reverse = w := by
    constructor
    · intro h; exact ⟨w.reverse, h, List.reverse_reverse w⟩
    · rintro ⟨x, hx, rfl⟩; simpa using hx
  by_cases hw : w.reverse ∈ L
  · rw [ite_eq_left hw, ite_eq_left (hiff.mp hw)]
  · rw [ite_eq_right hw, ite_eq_right (fun h => hw (hiff.mpr h))]

private lemma fpsReverse_mul {A : Type*} (F G : FPS A ℤ) :
    fpsReverse (F * G) = fpsReverse G * fpsReverse F := by
  ext w
  simp only [fpsReverse_coeff, mul_coeff]
  refine Finset.sum_bij (fun i _ => ⟨w.length - i.val, by
      have hi : i.val ≤ w.length :=
        (Nat.lt_succ_iff.mp i.isLt).trans_eq List.length_reverse
      omega⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun i₁ _ i₂ _ h => by
      have h1 : i₁.val ≤ w.length :=
        (Nat.lt_succ_iff.mp i₁.isLt).trans_eq List.length_reverse
      have h2 : i₂.val ≤ w.length :=
        (Nat.lt_succ_iff.mp i₂.isLt).trans_eq List.length_reverse
      have hv := congrArg Fin.val h
      dsimp only at hv
      exact Fin.ext (by omega))
    (fun j _ => ⟨⟨w.length - j.val, by
      have hj : j.val ≤ w.length := Nat.lt_succ_iff.mp j.isLt
      rw [List.length_reverse]
      omega⟩, Finset.mem_univ _, by
      have hj : j.val ≤ w.length := Nat.lt_succ_iff.mp j.isLt
      exact Fin.ext (by dsimp only; omega)⟩) ?_
  intro i _
  have hi : i.val ≤ w.length :=
    (Nat.lt_succ_iff.mp i.isLt).trans_eq List.length_reverse
  have htake : w.reverse.take i.val = (w.drop (w.length - i.val)).reverse := by
    conv_rhs => rw [List.reverse_drop, Nat.sub_sub_self hi]
  have hdrop : w.reverse.drop i.val = (w.take (w.length - i.val)).reverse := by
    conv_rhs => rw [List.reverse_take, Nat.sub_sub_self hi]
  dsimp only
  rw [htake, hdrop, mul_comm]

private lemma solveUnaryCap2AtOrder_complete_of_left
    (A_size : ℕ) (hA : 1 ≤ A_size) (D : List (List ℕ))
    (hD : ∀ w ∈ D, ∀ c ∈ w, c < A_size)
    {C : Set (List (Fin A_size))} {P Q : Finset (List (Fin A_size))} {n : ℕ}
    {P₀ Q₀ : Finset ℕ}
    (hn1 : 1 ≤ n)
    (hP0 : [] ∈ P) (hQ0 : [] ∈ Q)
    (heq : (FPS.char C : FPS (Fin A_size) ℤ) - 1 =
      (FPS.char (P : Set (List (Fin A_size))) : FPS (Fin A_size) ℤ) *
        (FPS.alpha (Fin A_size) - 1) * FPS.char (Q : Set (List (Fin A_size))))
    (hP1 : ∀ u ∈ P, nonACount ⟨0, hA⟩ u ≤ 1)
    (hQ0_pure : ∀ v ∈ Q, nonACount ⟨0, hA⟩ v = 0)
    (hPQ_fact : IsIntervalFact n P₀ Q₀)
    (hP₀_iff : ∀ i : ℕ, i ∈ P₀ ↔ List.replicate i ⟨0, hA⟩ ∈ P)
    (hQ₀_iff : ∀ j : ℕ, j ∈ Q₀ ↔ List.replicate j ⟨0, hA⟩ ∈ Q)
    (hDC : ∀ w : List (Fin A_size), w.map Fin.val ∈ D → w ∈ C) :
    (solveUnaryCap2AtOrder A_size D n).isSome := by
  classical
  let a0 : Fin A_size := ⟨0, hA⟩
  let Bfin : Finset (Fin A_size) := Finset.univ.erase a0
  let M : ℕ := P.sup List.length + 1 + Q.sup List.length
  let I₀ : Finset ℕ := Finset.range (M + 1)
  have hF_eq : (FPS.char C : FPS (Fin A_size) ℤ) =
      1 + (FPS.char (P : Set (List (Fin A_size))) : FPS (Fin A_size) ℤ) *
        (FPS.alpha (Fin A_size) - 1) * FPS.char (Q : Set (List (Fin A_size))) := by
    rw [← heq]
    abel
  have hC_len : ∀ w ∈ C, w.length ≤ M := by
    intro w hwC
    have hcoeff : (FPS.char C : FPS (Fin A_size) ℤ).coeff w = 1 := FPS.char_coeff_mem hwC
    rw [hF_eq, add_coeff] at hcoeff
    have hw_ne : w ≠ [] := by
      intro hnil
      subst hnil
      have h0 := congrArg (fun f : FPS (Fin A_size) ℤ => f.coeff []) hF_eq
      have hPc0 : (FPS.char (P : Set (List (Fin A_size))) : FPS (Fin A_size) ℤ).coeff [] = 1 :=
        FPS.char_coeff_mem (Finset.mem_coe.mpr hP0)
      have hQc0 : (FPS.char (Q : Set (List (Fin A_size))) : FPS (Fin A_size) ℤ).coeff [] = 1 :=
        FPS.char_coeff_mem (Finset.mem_coe.mpr hQ0)
      simp only [add_coeff, one_coeff_nil, mul_coeff_nil, sub_coeff, FPS.alpha_coeff_nil,
        hPc0, hQc0] at h0
      have hmem0 : ([] : List (Fin A_size)) ∈ C := hwC
      rw [FPS.char_coeff_mem hmem0] at h0
      omega
    have hmul_ne : ((FPS.char (P : Set (List (Fin A_size))) : FPS (Fin A_size) ℤ) *
        (FPS.alpha (Fin A_size) - 1) * FPS.char (Q : Set (List (Fin A_size)))).coeff w ≠ 0 := by
      simp only [one_coeff, hw_ne, ↓reduceIte, zero_add] at hcoeff
      omega
    rw [mul_coeff] at hmul_ne
    obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hmul_ne
    have h1 := left_ne_zero_of_mul hi
    have h2 := right_ne_zero_of_mul hi
    rw [mul_coeff] at h1
    obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
    have hj1 := left_ne_zero_of_mul hj
    have hj2 := right_ne_zero_of_mul hj
    have huP : (w.take i).take j ∈ P := by
      by_contra hnot
      rw [FPS.char_coeff_not_mem (Finset.mem_coe.not.mpr hnot)] at hj1
      exact hj1 rfl
    have hvQ : w.drop i ∈ Q := by
      by_contra hnot
      rw [FPS.char_coeff_not_mem (Finset.mem_coe.not.mpr hnot)] at h2
      exact h2 rfl
    have ht_len : ((w.take i).drop j).length ≤ 1 := by
      by_contra hgt
      have hnil : (w.take i).drop j ≠ [] := List.length_pos_iff.mp (by omega)
      have hne1 : ((w.take i).drop j).length ≠ 1 := by omega
      simp only [sub_coeff, FPS.alpha_coeff, one_coeff, hne1, hnil, ↓reduceIte, sub_self] at hj2
      exact hj2 rfl
    have hlen_u : ((w.take i).take j).length ≤ P.sup List.length := Finset.le_sup huP
    have hlen_v : (w.drop i).length ≤ Q.sup List.length := Finset.le_sup hvQ
    have hw_len : w.length = ((w.take i).take j).length + ((w.take i).drop j).length +
        (w.drop i).length := by
      have h1_len := congrArg List.length (List.take_append_drop j (w.take i))
      have h2_len := congrArg List.length (List.take_append_drop i w)
      simp only [List.length_append] at h1_len h2_len
      omega
    omega
  have hPsub : P₀ ⊆ I₀ := by
    intro i hi
    rw [Finset.mem_range]
    have hip := (hP₀_iff i).mp hi
    have hlen : (List.replicate i a0).length ≤ P.sup List.length := Finset.le_sup hip
    simp only [List.length_replicate] at hlen
    omega
  let P₁_row : ℕ → Fin A_size → Finset ℕ := fun i β =>
    (Finset.range (M + 1)).filter fun k =>
      List.replicate i a0 ++ [β] ++ List.replicate k a0 ∈ P
  let Y_row : ℕ → Fin A_size → Finset ℕ := fun i β =>
    (Finset.range (M + 1)).filter fun y =>
      List.replicate i a0 ++ [β] ++ List.replicate y a0 ∈ C
  have hP1_iff : ∀ i ∈ I₀, ∀ β ∈ Bfin, ∀ k : ℕ,
      k ∈ P₁_row i β ↔ List.replicate i a0 ++ [β] ++ List.replicate k a0 ∈ P := by
    intro i _ β _ k
    simp only [P₁_row, Finset.mem_filter, Finset.mem_range]
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    have hlen : (List.replicate i a0 ++ [β] ++ List.replicate k a0).length ≤ P.sup List.length :=
      Finset.le_sup h
    simp only [List.length_append, List.length_replicate, List.length_singleton] at hlen
    omega
  have hY_iff : ∀ i β y : ℕ, ∀ γ ∈ Bfin,
      y ∈ Y_row i γ ↔ List.replicate i a0 ++ [γ] ++ List.replicate y a0 ∈ C := by
    intro i _ y γ _
    simp only [Y_row, Finset.mem_filter, Finset.mem_range]
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    have hlen := hC_len _ h
    simp only [List.length_append, List.length_replicate, List.length_singleton] at hlen
    omega
  have hP_decomp : P =
      (P₀.image fun i => List.replicate i a0) ∪
      (I₀.biUnion fun i => Bfin.biUnion fun β =>
        (P₁_row i β).image fun k => List.replicate i a0 ++ [β] ++ List.replicate k a0) := by
    ext u
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_biUnion]
    constructor
    · intro hu
      have hdeg : nonACount a0 u ≤ 1 := hP1 u hu
      have hlen_u : u.length ≤ P.sup List.length := Finset.le_sup hu
      rcases (by omega : nonACount a0 u = 0 ∨ nonACount a0 u = 1) with h0 | h1
      · left
        have hu_rep := (nonACount_eq_zero_iff a0 u).mp h0
        refine ⟨u.length, (hP₀_iff u.length).mpr ?_, hu_rep.symm⟩
        rwa [← hu_rep]
      · right
        have hlen_wr := wordRuns_length a0 u
        have hsnd_wr := wordRuns_snd_length a0 u
        have hbuild := buildWordFromRuns_wordRuns a0 u
        have hbs_ne := wordRuns_mem_snd_ne a0 u
        rcases hwr : wordRuns a0 u with ⟨rs, bs⟩
        rw [hwr] at hlen_wr hsnd_wr hbuild hbs_ne
        rcases bs with _ | ⟨β, _ | ⟨γ, bs2⟩⟩
        · simp at hsnd_wr; omega
        · rcases rs with _ | ⟨i, rs1⟩
          · simp at hlen_wr
          rcases rs1 with _ | ⟨k, rs2⟩
          · simp at hlen_wr
          rcases rs2 with _ | ⟨z, rs3⟩
          swap
          · simp at hlen_wr
          have hu_eq : u = List.replicate i a0 ++ [β] ++ List.replicate k a0 := by
            rw [← hbuild]; simp [buildWordFromRuns, List.append_assoc]
          have hβ_fin : β ∈ Bfin := Finset.mem_erase.mpr ⟨hbs_ne β (by simp), Finset.mem_univ _⟩
          have hi_mem : i ∈ I₀ := by
            rw [Finset.mem_range]
            have hlen' := congrArg List.length hu_eq
            simp only [List.length_append, List.length_replicate, List.length_singleton] at hlen'
            omega
          refine ⟨i, hi_mem, β, hβ_fin, k, (hP1_iff i hi_mem β hβ_fin k).mpr ?_, hu_eq.symm⟩
          rwa [← hu_eq]
        · simp at hsnd_wr; omega
    · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, β, hβ, k, hk, rfl⟩)
      · exact (hP₀_iff i).mp hi
      · exact (hP1_iff i hi β hβ k).mp hk
  have hQ_decomp : Q = Q₀.image (fun q => List.replicate q a0) := by
    ext v
    simp only [Finset.mem_image]
    constructor
    · intro hv
      have h0 := hQ0_pure v hv
      have hv_rep := (nonACount_eq_zero_iff a0 v).mp h0
      exact ⟨v.length, (hQ₀_iff v.length).mpr (hv_rep ▸ hv), hv_rep.symm⟩
    · rintro ⟨q, hq, rfl⟩
      exact (hQ₀_iff q).mp hq
  have hP_fps : (FPS.char (P : Set (List (Fin A_size))) : FPS (Fin A_size) ℤ) =
      (∑ i ∈ P₀, FPS.single (List.replicate i a0) 1) +
      ∑ i ∈ I₀, ∑ β ∈ Bfin,
        FPS.single (List.replicate i a0 ++ [β]) 1 *
          (∑ k ∈ P₁_row i β, FPS.single (List.replicate k a0) 1) := by
    rw [hP_decomp, fps_char_finset_eq_sum]
    have hdisj : Disjoint (P₀.image fun i => List.replicate i a0)
        (I₀.biUnion fun i => Bfin.biUnion fun β =>
          (P₁_row i β).image fun k => List.replicate i a0 ++ [β] ++ List.replicate k a0) := by
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      simp only [Finset.mem_image, Finset.mem_biUnion] at hw1 hw2
      rcases hw1 with ⟨i₁, _, rfl⟩
      rcases hw2 with ⟨i₂, _, β, hβ, k, _, heq⟩
      have h0 := congrArg (nonACount a0) heq
      have hβ' : β ≠ a0 := (Finset.mem_erase.mp hβ).1
      simp [hβ'] at h0
    rw [Finset.sum_union hdisj]
    congr 1
    · rw [Finset.sum_image]
      intro i₁ _ i₂ _ h; simpa using h
    · rw [Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_biUnion]
        · refine Finset.sum_congr rfl fun β _ => ?_
          rw [Finset.sum_image]
          · rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [FPS.single_mul_single, one_mul]
          · intro k₁ _ k₂ _ heq
            have := congrArg List.length heq
            simp only [List.length_append, List.length_replicate, List.length_singleton] at this
            omega
        · intro β₁ hβ₁ β₂ hβ₂ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro w hw1 hw2
          simp only [Finset.mem_image] at hw1 hw2
          rcases hw1 with ⟨k₁, _, rfl⟩
          rcases hw2 with ⟨k₂, _, heq⟩
          have hβ₁' : β₁ ≠ a0 := (Finset.mem_erase.mp hβ₁).1
          have hβ₂' : β₂ ≠ a0 := (Finset.mem_erase.mp hβ₂).1
          exact hne (word1_inj hβ₂' hβ₁' heq).2.1.symm
      · intro i₁ _ i₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro w hw1 hw2
        simp only [Finset.mem_biUnion, Finset.mem_image] at hw1 hw2
        rcases hw1 with ⟨β₁, hβ₁, k₁, _, rfl⟩
        rcases hw2 with ⟨β₂, hβ₂, k₂, _, heq⟩
        have hβ₁' : β₁ ≠ a0 := (Finset.mem_erase.mp hβ₁).1
        have hβ₂' : β₂ ≠ a0 := (Finset.mem_erase.mp hβ₂).1
        exact hne (word1_inj hβ₂' hβ₁' heq).1.symm
  have hQ_fps : (FPS.char (Q : Set (List (Fin A_size))) : FPS (Fin A_size) ℤ) =
      ∑ q ∈ Q₀, FPS.single (List.replicate q a0) 1 := by
    rw [hQ_decomp, fps_char_finset_eq_sum, Finset.sum_image]
    intro q₁ _ q₂ _ h; simpa using h
  have hraw := fps_cap2_raw_expansion a0 hPsub hPQ_fact P₁_row
  dsimp only at hraw
  rw [← hP_fps, ← hQ_fps, ← hF_eq] at hraw
  have hrow_eq : ∀ i ∈ I₀, ∀ β ∈ Bfin,
      UnaryRowEq P₀ Q₀ (Y_row i β) (P₁_row i β) (decide (i ∈ P₀)) := by
    intro i hi β hβ
    dsimp only [UnaryRowEq]
    ext y
    rw [coeff_finset_sum_X_pow']
    have hβ_ne : β ≠ a0 := (Finset.mem_erase.mp hβ).1
    let w := List.replicate i a0 ++ [β] ++ List.replicate y a0
    have hcoeff_w := congrArg (fun f : FPS (Fin A_size) ℤ => f.coeff w) hraw
    rw [add_coeff, add_coeff] at hcoeff_w
    have h0_zero : (FPS.single (List.replicate n a0) (1 : ℤ)).coeff w = 0 := by
      rw [FPS.single_coeff, ite_eq_right]
      intro hw
      have := congrArg (nonACount a0) hw
      simp [w, hβ_ne] at this
    have h2_zero : (∑ i' ∈ I₀, ∑ β' ∈ Bfin, ∑ k ∈ P₁_row i' β', ∑ γ ∈ Bfin, ∑ q ∈ Q₀,
        FPS.single (List.replicate i' a0 ++ [β'] ++ List.replicate k a0 ++ [γ] ++
          List.replicate q a0) (1 : ℤ)).coeff w = 0 := by
      rw [sum_coeff]
      refine Finset.sum_eq_zero fun i' _ => ?_
      rw [sum_coeff]
      refine Finset.sum_eq_zero fun β' hβ' => ?_
      rw [sum_coeff]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [sum_coeff]
      refine Finset.sum_eq_zero fun γ hγ => ?_
      rw [sum_coeff]
      refine Finset.sum_eq_zero fun q _ => ?_
      rw [FPS.single_coeff, ite_eq_right]
      intro hw
      have hdeg := congrArg (nonACount a0) hw
      have hβ'' : β' ≠ a0 := (Finset.mem_erase.mp hβ').1
      have hγ'' : γ ≠ a0 := (Finset.mem_erase.mp hγ).1
      simp [w, hβ_ne, hβ'', hγ''] at hdeg
    have h1_val : (∑ i' ∈ I₀, ∑ β' ∈ Bfin,
        FPS.single (List.replicate i' a0 ++ [β']) (1 : ℤ) *
          evalPowFPS a0 (((if i' ∈ P₀ then (1 : ℤ[X]) else 0) +
            ((P₁_row i' β').sum fun k => (X : ℤ[X]) ^ k) * (X - 1)) *
            (Q₀.sum fun q => (X : ℤ[X]) ^ q))).coeff w =
        (((if decide (i ∈ P₀) then (1 : ℤ[X]) else 0) +
          ((P₁_row i β).sum fun k => (X : ℤ[X]) ^ k) * (X - 1)) *
          (Q₀.sum fun q => (X : ℤ[X]) ^ q)).coeff y := by
      have heval_sum : ∀ (f : ℤ[X]) (i' : ℕ) (β' : Fin A_size),
          (FPS.single (List.replicate i' a0 ++ [β']) (1 : ℤ) * evalPowFPS a0 f).coeff w =
            if i' = i ∧ β' = β then f.coeff y else 0 := by
        intro f i' β'
        have hf_rep : evalPowFPS a0 f =
            ∑ d ∈ Finset.range (f.natDegree + 1),
              f.coeff d • FPS.single (List.replicate d a0) (1 : ℤ) := by
          have hf_sum : f = ∑ d ∈ Finset.range (f.natDegree + 1),
              Polynomial.C (f.coeff d) * (X : ℤ[X]) ^ d := Polynomial.as_sum_range_C_mul_X_pow f
          conv_lhs => rw [hf_sum, map_sum]
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [map_mul, evalPowFPS_X_pow]
          have hC : evalPowFPS a0 (Polynomial.C (f.coeff d)) =
              algebraMap ℤ (FPS (Fin A_size) ℤ) (f.coeff d) := by
            simp [evalPowFPS]
          rw [hC, Algebra.smul_def]
        rw [hf_rep, Finset.mul_sum, sum_coeff]
        by_cases hmatch : i' = i ∧ β' = β
        · rcases hmatch with ⟨rfl, rfl⟩
          rw [ite_eq_left ⟨rfl, rfl⟩]
          by_cases hy_deg : y ∈ Finset.range (f.natDegree + 1)
          · rw [Finset.sum_eq_single y]
            · rw [mul_smul_comm, smul_coeff, FPS.single_mul_single, one_mul, List.append_assoc,
                ← List.append_assoc (List.replicate i' a0), FPS.single_coeff_self, mul_one]
            · intro d _ hne
              rw [mul_smul_comm, smul_coeff, FPS.single_mul_single, one_mul, List.append_assoc,
                FPS.single_coeff_of_ne]
              · simp
              · intro heqw
                have := congrArg List.length heqw
                simp only [w, List.length_append, List.length_replicate, List.length_singleton] at this
                omega
            · intro hnot; exact absurd hy_deg hnot
          · have hy_zero : f.coeff y = 0 := by
              apply Polynomial.coeff_eq_zero_of_natDegree_lt
              rw [Finset.mem_range] at hy_deg
              omega
            rw [hy_zero]
            refine Finset.sum_eq_zero fun d hd => ?_
            rw [mul_smul_comm, smul_coeff, FPS.single_mul_single, one_mul, List.append_assoc,
              FPS.single_coeff_of_ne]
            · simp
            · intro heqw
              have hlen := congrArg List.length heqw
              simp only [w, List.length_append, List.length_replicate, List.length_singleton] at hlen
              have : d = y := by omega
              subst this
              exact hy_deg hd
        · rw [ite_eq_right hmatch]
          refine Finset.sum_eq_zero fun d _ => ?_
          rw [mul_smul_comm, smul_coeff, FPS.single_mul_single, one_mul, List.append_assoc]
          by_cases hβ'_ne : β' = a0
          · subst hβ'_ne
            rw [FPS.single_coeff_of_ne]
            · simp
            · intro heqw
              have hdeg := congrArg (nonACount a0) heqw
              simp [w, hβ_ne] at hdeg
          · rw [FPS.single_coeff_of_ne]
            · simp
            · intro heqw
              rw [← List.append_assoc (List.replicate i' a0)] at heqw
              obtain ⟨hi', hβ', _⟩ := word1_inj hβ_ne hβ'_ne heqw
              exact hmatch ⟨hi'.symm, hβ'.symm⟩
      rw [sum_coeff, Finset.sum_eq_single i]
      · rw [sum_coeff, Finset.sum_eq_single β]
        · rw [heval_sum, ite_eq_left ⟨rfl, rfl⟩]
          by_cases hip : i ∈ P₀ <;> simp [hip]
        · intro β' _ hne
          rw [heval_sum, ite_eq_right (fun h => hne h.2)]
        · intro hnot; exact absurd hβ hnot
      · intro i' _ hne
        rw [sum_coeff]
        refine Finset.sum_eq_zero fun β' _ => ?_
        rw [heval_sum, ite_eq_right (fun h => hne h.1)]
      · intro hnot; exact absurd hi hnot
    rw [h0_zero, h2_zero, zero_add, add_zero, h1_val] at hcoeff_w
    rw [← hcoeff_w]
    by_cases hy : y ∈ Y_row i β
    · rw [ite_eq_left hy]
      exact FPS.char_coeff_mem ((hY_iff i β y β hβ).mp hy)
    · rw [ite_eq_right hy]
      exact FPS.char_coeff_not_mem (fun hmem => hy ((hY_iff i β y β hβ).mpr hmem))
  have hF_coeff := fps_cap2_factor_coeff a0 hPsub hPQ_fact Y_row P₁_row hrow_eq
  have hpure_ok : (D.all fun w => if nonACount 0 w == 0 then w.length == n else true) = true := by
    rw [List.all_eq_true]
    intro w hwD
    by_cases hdeg0 : nonACount 0 w = 0
    · simp only [hdeg0, beq_self_eq_true, ↓reduceIte, beq_iff_eq]
      obtain ⟨w', hw'⟩ := exists_fin_word w (hD w hwD)
      have hw'C : w' ∈ C := hDC w' (hw'.symm ▸ hwD)
      have hdeg0' : nonACount a0 w' = 0 := by
        rw [← nonACount_zero_map_finVal hA, hw']
        exact hdeg0
      have hc := (hF_coeff w').2.mp (by rw [← hP_fps, ← hQ_fps, ← hF_eq, FPS.char_coeff_mem hw'C])
      have hlen_eq : w'.length = n := by
        rcases hc with h0 | ⟨i, _, β, hβ, y, _, h1⟩ | ⟨i, _, β, hβ, k, _, γ, hγ, q, _, h2⟩
        · rw [h0, List.length_replicate]
        · have h0' := congrArg (nonACount a0) h1
          have hβ' : β ≠ a0 := (Finset.mem_erase.mp hβ).1
          simp [hdeg0', hβ'] at h0'
        · have h0' := congrArg (nonACount a0) h2
          have hβ' : β ≠ a0 := (Finset.mem_erase.mp hβ).1
          have hγ' : γ ≠ a0 := (Finset.mem_erase.mp hγ).1
          simp [hdeg0', hβ', hγ'] at h0'
      rw [← hw', List.length_map, hlen_eq]
    · simp [hdeg0]
  dsimp only [solveUnaryCap2AtOrder]
  have hpure_neg : (!(D.all fun w => if nonACount 0 w == 0 then w.length == n else true)) = false := by
    simp only [hpure_ok, Bool.not_true]
  rw [ite_eq_right (by simp only [hpure_neg, Bool.false_eq_true, not_false_eq_true])]
  obtain ⟨⟨p1, p2⟩, hp_mem, hp1, hp2⟩ := mem_allIntervalFactsList_complete hn1 hPQ_fact
  dsimp only at hp1 hp2
  apply firstSome_isSome_of_mem hp_mem
  set oneM := (extractCap2Constraints D).1
  set twoM := (extractCap2Constraints D).2
  have hP1_empty_of_not : ∀ i ∈ I₀, ∀ β ∈ Bfin, i ∉ P₀ →
      Y_row i β = ∅ ∧ P₁_row i β = ∅ := by
    intro i hi β hβ hiP
    have hrw := hrow_eq i hi β hβ
    simp only [decide_eq_false hiP] at hrw
    exact (unaryRowEq_false_iff hn1 hPQ_fact).mp hrw
  have honeM_ok : ∀ i β y, (i, β, y) ∈ oneM →
      i ∈ P₀ ∧ ∃ (βf : Fin A_size) (hβf : βf ∈ Bfin),
        βf.val = β ∧ y ∈ Y_row i βf := by
    intro i β y hm
    obtain ⟨w, hwD, hwr⟩ := extractCap2Constraints_oneM_mem.mp hm
    have hbs_ne := wordRuns_mem_snd_ne 0 w
    have hbuild := buildWordFromRuns_wordRuns 0 w
    rw [hwr] at hbs_ne hbuild
    have hβ_ne : β ≠ 0 := hbs_ne β (by simp)
    have hw_eq : w = List.replicate i 0 ++ [β] ++ List.replicate y 0 := by
      rw [← hbuild]; simp [buildWordFromRuns, List.append_assoc]
    obtain ⟨w', hw'⟩ := exists_fin_word w (hD w hwD)
    have hw'C : w' ∈ C := hDC w' (hw'.symm ▸ hwD)
    have hβ_lt : β < A_size := hD w hwD β (by rw [hw_eq]; simp)
    let βf : Fin A_size := ⟨β, hβ_lt⟩
    have hβf_mem : βf ∈ Bfin := Finset.mem_erase.mpr
      ⟨fun heq => by have := congrArg Fin.val heq; simp [βf, a0] at this; exact hβ_ne this,
       Finset.mem_univ _⟩
    have hw'_eq : w' = List.replicate i a0 ++ [βf] ++ List.replicate y a0 := by
      apply List.map_injective_iff.mpr Fin.val_injective
      simpa [a0, βf] using hw'.trans hw_eq
    have hcoeff := (hF_coeff w').2.mp (by rw [← hP_fps, ← hQ_fps, ← hF_eq, FPS.char_coeff_mem hw'C])
    rcases hcoeff with h0 | ⟨i', hi', β', hβ', y', hy', heq1⟩ | ⟨i', _, β', hβ', _, _, γ', hγ', _, _, heq2⟩
    · have h0' := congrArg (nonACount a0) h0
      simp [hw'_eq, a0, βf, hβ_ne] at h0'
    · rw [hw'_eq] at heq1
      have hβf_ne : βf ≠ a0 := (Finset.mem_erase.mp hβf_mem).1
      have hβ'_ne : β' ≠ a0 := (Finset.mem_erase.mp hβ').1
      obtain ⟨rfl, rfl, rfl⟩ := word1_inj hβf_ne hβ'_ne heq1
      by_cases hiP : i ∈ P₀
      · exact ⟨hiP, βf, hβf_mem, rfl, hy'⟩
      · have hempty := (hP1_empty_of_not i hi' βf hβf_mem hiP).1
        rw [hempty] at hy'
        exact absurd hy' (Finset.notMem_empty y)
    · have h0' := congrArg (nonACount a0) heq2
      have hβ'_ne : β' ≠ a0 := (Finset.mem_erase.mp hβ').1
      have hγ'_ne : γ' ≠ a0 := (Finset.mem_erase.mp hγ').1
      simp [hw'_eq, a0, βf, hβ_ne, hβ'_ne, hγ'_ne] at h0'
  have htwoM_ok : ∀ i β k γ q, (i, β, k, γ, q) ∈ twoM →
      i ∈ P₀ ∧ q ∈ Q₀ ∧ ∃ (βf : Fin A_size) (hβf : βf ∈ Bfin),
        βf.val = β ∧ k ∈ P₁_row i βf := by
    intro i β k γ q hm
    obtain ⟨w, hwD, hwr⟩ := extractCap2Constraints_twoM_mem.mp hm
    have hbs_ne := wordRuns_mem_snd_ne 0 w
    have hbuild := buildWordFromRuns_wordRuns 0 w
    rw [hwr] at hbs_ne hbuild
    have hβ_ne : β ≠ 0 := hbs_ne β (by simp)
    have hγ_ne : γ ≠ 0 := hbs_ne γ (by simp)
    have hw_eq : w = List.replicate i 0 ++ [β] ++ List.replicate k 0 ++ [γ] ++ List.replicate q 0 := by
      rw [← hbuild]; simp [buildWordFromRuns, List.append_assoc]
    obtain ⟨w', hw'⟩ := exists_fin_word w (hD w hwD)
    have hw'C : w' ∈ C := hDC w' (hw'.symm ▸ hwD)
    have hβ_lt : β < A_size := hD w hwD β (by rw [hw_eq]; simp)
    have hγ_lt : γ < A_size := hD w hwD γ (by rw [hw_eq]; simp)
    let βf : Fin A_size := ⟨β, hβ_lt⟩
    let γf : Fin A_size := ⟨γ, hγ_lt⟩
    have hβf_mem : βf ∈ Bfin := Finset.mem_erase.mpr
      ⟨fun heq => by have := congrArg Fin.val heq; simp [βf, a0] at this; exact hβ_ne this,
       Finset.mem_univ _⟩
    have hγf_mem : γf ∈ Bfin := Finset.mem_erase.mpr
      ⟨fun heq => by have := congrArg Fin.val heq; simp [γf, a0] at this; exact hγ_ne this,
       Finset.mem_univ _⟩
    have hw'_eq : w' = List.replicate i a0 ++ [βf] ++ List.replicate k a0 ++ [γf] ++ List.replicate q a0 := by
      apply List.map_injective_iff.mpr Fin.val_injective
      simpa [a0, βf, γf] using hw'.trans hw_eq
    have hcoeff := (hF_coeff w').2.mp (by rw [← hP_fps, ← hQ_fps, ← hF_eq, FPS.char_coeff_mem hw'C])
    rcases hcoeff with h0 | ⟨i', _, β', hβ', y', _, heq1⟩ | ⟨i', hi', β', hβ', k', hk', γ', hγ', q', hq', heq2⟩
    · have h0' := congrArg (nonACount a0) h0
      simp [hw'_eq, a0, βf, γf, hβ_ne, hγ_ne] at h0'
    · have h0' := congrArg (nonACount a0) heq1
      have hβ'_ne : β' ≠ a0 := (Finset.mem_erase.mp hβ').1
      simp [hw'_eq, a0, βf, γf, hβ_ne, hγ_ne, hβ'_ne] at h0'
    · rw [hw'_eq] at heq2
      have hβf_ne : βf ≠ a0 := (Finset.mem_erase.mp hβf_mem).1
      have hβ'_ne : β' ≠ a0 := (Finset.mem_erase.mp hβ').1
      have hγf_ne : γf ≠ a0 := (Finset.mem_erase.mp hγf_mem).1
      have hγ'_ne : γ' ≠ a0 := (Finset.mem_erase.mp hγ').1
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := word2_inj hβf_ne hβ'_ne hγf_ne hγ'_ne heq2
      by_cases hiP : i ∈ P₀
      · exact ⟨hiP, hq', βf, hβf_mem, rfl, hk'⟩
      · have hempty := (hP1_empty_of_not i hi' βf hβf_mem hiP).2
        rw [hempty] at hk'
        exact absurd hk' (Finset.notMem_empty k)
  have h1_all : (oneM.all fun t => decide (t.1 ∈ p1)) = true := by
    rw [List.all_eq_true]
    intro ⟨i, β, y⟩ hm
    simp only [decide_eq_true_eq, ← List.mem_toFinset, hp1]
    exact (honeM_ok i β y hm).1
  have h2_all : (twoM.all fun t => decide (t.1 ∈ p1) && decide (t.2.2.2.2 ∈ p2)) = true := by
    rw [List.all_eq_true]
    intro ⟨i, β, k, γ, q⟩ hm
    simp only [Bool.and_eq_true, decide_eq_true_eq, ← List.mem_toFinset, hp1, hp2]
    exact ⟨(htwoM_ok i β k γ q hm).1, (htwoM_ok i β k γ q hm).2.1⟩
  dsimp only [solveUnaryCap2Fixed]
  have h1_neg : (!(oneM.all fun t => decide (t.1 ∈ p1))) = false := by simp only [h1_all, Bool.not_true]
  have h2_neg : (!(twoM.all fun t => decide (t.1 ∈ p1) && decide (t.2.2.2.2 ∈ p2))) = false := by
    simp only [h2_all, Bool.not_true]
  rw [ite_eq_right (by simp only [h1_neg, Bool.false_eq_true, not_false_eq_true]),
    ite_eq_right (by simp only [h2_neg, Bool.false_eq_true, not_false_eq_true])]
  rw [Option.isSome_map, mapMOption_isSome_iff]
  intro ⟨i, β_val⟩ hp_pair
  simp only [List.mem_flatMap, List.mem_map] at hp_pair
  rcases hp_pair with ⟨i', hi', β', hβ_mem, heqp⟩
  cases heqp
  obtain ⟨_, hβlt⟩ := mem_markers_iff.mp hβ_mem
  let βf : Fin A_size := ⟨β_val, hβlt⟩
  have hβf_mem : βf ∈ Bfin := Finset.mem_erase.mpr
    ⟨fun heq => by have := congrArg Fin.val heq; simp [βf, a0] at this; omega, Finset.mem_univ _⟩
  have hiP : i ∈ P₀ := hp1 ▸ List.mem_toFinset.mpr hi'
  have hiI : i ∈ I₀ := hPsub hiP
  rw [Option.isSome_map]
  dsimp only [solveRowForPair]
  set fY := (oneM.filter (fun t => t.1 == i && t.2.1 == β_val)).map (fun t => t.2.2)
  set fK := (twoM.filter (fun t => t.1 == i && t.2.1 == β_val)).map (fun t => t.2.2.1)
  by_cases hfk : fY.isEmpty && fK.isEmpty
  · simp [hfk]
  · rw [ite_eq_right hfk]
    rw [lem_unary_row ⟨n, p1, p2, true, fK, fY⟩ hn1 (by rw [hp1, hp2]; exact hPQ_fact)]
    refine ⟨Y_row i βf, P₁_row i βf, ?_, ?_, ?_⟩
    · dsimp only [UnaryRowEq]
      rw [ite_eq_left rfl, hp2]
      have hre := hrow_eq i hiI βf hβf_mem
      simpa [UnaryRowEq, hiP] using hre
    · intro k hk
      rw [List.mem_map] at hk
      rcases hk with ⟨⟨i', β', k', γ', q'⟩, hflt, rfl⟩
      rw [List.mem_filter] at hflt
      simp only [Bool.and_eq_true, beq_iff_eq] at hflt
      obtain ⟨hm, rfl, rfl⟩ := hflt
      obtain ⟨_, _, βf', _, hval, hk'⟩ := htwoM_ok i' β' k' γ' q' hm
      have hβeq : βf' = βf := Fin.ext hval
      rwa [← hβeq]
    · intro y hy
      rw [List.mem_map] at hy
      rcases hy with ⟨⟨i', β', y'⟩, hflt, rfl⟩
      rw [List.mem_filter] at hflt
      simp only [Bool.and_eq_true, beq_iff_eq] at hflt
      obtain ⟨hm, rfl, rfl⟩ := hflt
      obtain ⟨_, βf', _, hval, hy'⟩ := honeM_ok i' β' y' hm
      have hβeq : βf' = βf := Fin.ext hval
      rwa [← hβeq]

/-- Completeness of `natSolveCap2` when a cap-2 factorization exists at order `1 ≤ n ≤ 2 * H`
    with `nonADeg 0 P + nonADeg 0 Q ≤ 1` (`Q ⊆ 0*` or `P ⊆ 0*`). -/
theorem solveCap2_complete_of_order_le (A_size : ℕ) (hA : 1 ≤ A_size) (D : List (List ℕ))
    (hD : ∀ w ∈ D, ∀ c ∈ w, c < A_size)
    {C : Set (List (Fin A_size))} {P Q : Finset (List (Fin A_size))} {n : ℕ}
    {P₀ Q₀ : Finset ℕ}
    (hn1 : 1 ≤ n) (hnH : n ≤ 2 * finHeightBound 0 D)
    (hP0 : [] ∈ P) (hQ0 : [] ∈ Q)
    (heq : (FPS.char C : FPS (Fin A_size) ℤ) - 1 =
      (FPS.char (P : Set (List (Fin A_size))) : FPS (Fin A_size) ℤ) *
        (FPS.alpha (Fin A_size) - 1) * FPS.char (Q : Set (List (Fin A_size))))
    (hdeg : ((∀ u ∈ P, nonACount ⟨0, hA⟩ u ≤ 1) ∧ (∀ v ∈ Q, nonACount ⟨0, hA⟩ v = 0)) ∨
            ((∀ u ∈ P, nonACount ⟨0, hA⟩ u = 0) ∧ (∀ v ∈ Q, nonACount ⟨0, hA⟩ v ≤ 1)))
    (hPQ_fact : IsIntervalFact n P₀ Q₀)
    (hP₀_iff : ∀ i : ℕ, i ∈ P₀ ↔ List.replicate i ⟨0, hA⟩ ∈ P)
    (hQ₀_iff : ∀ j : ℕ, j ∈ Q₀ ↔ List.replicate j ⟨0, hA⟩ ∈ Q)
    (hDC : ∀ w : List (Fin A_size), w.map Fin.val ∈ D → w ∈ C) :
    (natSolveCap2 A_size D).isSome := by
  let a0 : Fin A_size := ⟨0, hA⟩
  have hF_eq : (FPS.char C : FPS (Fin A_size) ℤ) =
      1 + (FPS.char (P : Set (List (Fin A_size))) : FPS (Fin A_size) ℤ) *
        (FPS.alpha (Fin A_size) - 1) * FPS.char (Q : Set (List (Fin A_size))) := by
    rw [← heq]
    abel
  have hC0 : ([] : List (Fin A_size)) ∉ C := by
    intro h0
    have h0eq := congrArg (fun f : FPS (Fin A_size) ℤ => f.coeff []) hF_eq
    have hPc0 : (FPS.char (P : Set (List (Fin A_size))) : FPS (Fin A_size) ℤ).coeff [] = 1 :=
      FPS.char_coeff_mem (Finset.mem_coe.mpr hP0)
    have hQc0 : (FPS.char (Q : Set (List (Fin A_size))) : FPS (Fin A_size) ℤ).coeff [] = 1 :=
      FPS.char_coeff_mem (Finset.mem_coe.mpr hQ0)
    simp only [FPS.char_coeff_mem h0, add_coeff, one_coeff_nil, mul_coeff_nil, sub_coeff,
      FPS.alpha_coeff_nil, hPc0, hQc0] at h0eq
    omega
  have hC_cap : ∀ w ∈ C, nonACount a0 w ≤ 2 := by
    intro w hwC
    have hcoeff : (FPS.char C : FPS (Fin A_size) ℤ).coeff w = 1 := FPS.char_coeff_mem hwC
    have hw_ne : w ≠ [] := fun hnil => hC0 (hnil ▸ hwC)
    rw [hF_eq, add_coeff] at hcoeff
    simp only [one_coeff, hw_ne, ↓reduceIte, zero_add] at hcoeff
    have hmul_ne : ((FPS.char (P : Set (List (Fin A_size))) : FPS (Fin A_size) ℤ) *
        (FPS.alpha (Fin A_size) - 1) * FPS.char (Q : Set (List (Fin A_size)))).coeff w ≠ 0 := by
      omega
    rw [mul_coeff] at hmul_ne
    obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hmul_ne
    have h1 := left_ne_zero_of_mul hi
    have h2 := right_ne_zero_of_mul hi
    rw [mul_coeff] at h1
    obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
    have hj1 := left_ne_zero_of_mul hj
    have hj2 := right_ne_zero_of_mul hj
    have huP : (w.take i).take j ∈ P := by
      by_contra hnot
      rw [FPS.char_coeff_not_mem (Finset.mem_coe.not.mpr hnot)] at hj1
      exact hj1 rfl
    have hvQ : w.drop i ∈ Q := by
      by_contra hnot
      rw [FPS.char_coeff_not_mem (Finset.mem_coe.not.mpr hnot)] at h2
      exact h2 rfl
    have ht_len : ((w.take i).drop j).length ≤ 1 := by
      by_contra hgt
      have hnil : (w.take i).drop j ≠ [] := List.length_pos_iff.mp (by omega)
      have hne1 : ((w.take i).drop j).length ≠ 1 := by omega
      simp only [sub_coeff, FPS.alpha_coeff, one_coeff, hne1, hnil, ↓reduceIte, sub_self] at hj2
      exact hj2 rfl
    have hw_split : w = ((w.take i).take j) ++ ((w.take i).drop j) ++ w.drop i := by
      rw [List.take_append_drop, List.take_append_drop]
    have hdeg_w : nonACount a0 w =
        nonACount a0 ((w.take i).take j) + nonACount a0 ((w.take i).drop j) +
          nonACount a0 (w.drop i) := by
      calc
        nonACount a0 w =
            nonACount a0 (((w.take i).take j) ++ ((w.take i).drop j) ++ w.drop i) := by
          rw [← hw_split]
        _ = nonACount a0 ((w.take i).take j) + nonACount a0 ((w.take i).drop j) +
            nonACount a0 (w.drop i) := by
          simp only [nonACount_append]
    have ht_deg : nonACount a0 ((w.take i).drop j) ≤ 1 :=
      le_trans (nonACount_le_length a0 _) ht_len
    rw [hdeg_w]
    rcases hdeg with ⟨hP1, hQ0p⟩ | ⟨hP0p, hQ1⟩
    · have h1 : nonACount a0 ((w.take i).take j) ≤ 1 := hP1 _ huP
      have h2 : nonACount a0 (w.drop i) = 0 := hQ0p _ hvQ
      omega
    · have h1 : nonACount a0 ((w.take i).take j) = 0 := hP0p _ huP
      have h2 : nonACount a0 (w.drop i) ≤ 1 := hQ1 _ hvQ
      omega
  have hnil : D.any List.isEmpty = false := by
    rw [Bool.eq_false_iff]
    intro htrue
    rw [List.any_eq_true] at htrue
    rcases htrue with ⟨w, hwD, hwe⟩
    rw [List.isEmpty_iff] at hwe
    subst hwe
    exact hC0 (hDC [] (by simpa using hwD))
  have hcap_f : D.any (fun w => 2 < nonACount 0 w) = false := by
    rw [Bool.eq_false_iff]
    intro htrue
    rw [List.any_eq_true] at htrue
    rcases htrue with ⟨w, hwD, hgt⟩
    simp only [decide_eq_true_eq] at hgt
    obtain ⟨w', hw'⟩ := exists_fin_word w (hD w hwD)
    have hw'C := hDC w' (hw'.symm ▸ hwD)
    have hle := hC_cap w' hw'C
    rw [← nonACount_zero_map_finVal hA, hw'] at hle
    omega
  have halpha_f : D.any (fun w => w.any (fun c => A_size ≤ c)) = false := by
    rw [Bool.eq_false_iff]
    intro htrue
    rw [List.any_eq_true] at htrue
    rcases htrue with ⟨w, hwD, htrue2⟩
    rw [List.any_eq_true] at htrue2
    rcases htrue2 with ⟨c, hc, hle⟩
    simp only [decide_eq_true_eq] at hle
    have := hD w hwD c hc
    omega
  dsimp only [natSolveCap2]
  have hA0 : (A_size == 0) = false := by simp only [beq_eq_false_iff_ne, ne_eq]; omega
  rw [ite_eq_right (by simp only [hA0, Bool.false_eq_true, not_false_eq_true]),
    ite_eq_right (by simp only [hnil, Bool.false_eq_true, not_false_eq_true]),
    ite_eq_right (by simp only [hcap_f, Bool.false_eq_true, not_false_eq_true]),
    ite_eq_right (by simp only [halpha_f, Bool.false_eq_true, not_false_eq_true])]
  have hn_mem : n ∈ (List.range (2 * finHeightBound 0 D + 1)).drop 1 := by
    rw [List.range_succ_eq_map, List.drop_succ_cons, List.drop_zero, List.mem_map]
    exact ⟨n - 1, List.mem_range.mpr (by omega), by omega⟩
  apply firstSome_isSome_of_mem hn_mem
  rcases hdeg with ⟨hP1, hQ0p⟩ | ⟨hP0p, hQ1⟩
  · have hfwd := solveUnaryCap2AtOrder_complete_of_left A_size hA D hD hn1 hP0 hQ0 heq
      hP1 hQ0p hPQ_fact hP₀_iff hQ₀_iff hDC
    obtain ⟨Cf, hCf⟩ := Option.isSome_iff_exists.mp hfwd
    simp [hCf]
  · let Drev := D.map List.reverse
    have hDrev : ∀ w ∈ Drev, ∀ c ∈ w, c < A_size := by
      intro w hw c hc
      rw [List.mem_map] at hw
      rcases hw with ⟨u, hu, rfl⟩
      exact hD u hu c (List.mem_reverse.mp hc)
    let Crev : Set (List (Fin A_size)) := List.reverse '' C
    let Prev : Finset (List (Fin A_size)) := Q.image List.reverse
    let Qrev : Finset (List (Fin A_size)) := P.image List.reverse
    have hPrev0 : [] ∈ Prev := Finset.mem_image.mpr ⟨[], hQ0, rfl⟩
    have hQrev0 : [] ∈ Qrev := Finset.mem_image.mpr ⟨[], hP0, rfl⟩
    have heq_rev : (FPS.char Crev : FPS (Fin A_size) ℤ) - 1 =
        (FPS.char (Prev : Set (List (Fin A_size))) : FPS (Fin A_size) ℤ) *
          (FPS.alpha (Fin A_size) - 1) * FPS.char (Qrev : Set (List (Fin A_size))) := by
      have h1 := congrArg fpsReverse heq
      rw [fpsReverse_sub, fpsReverse_one, fpsReverse_char, fpsReverse_mul, fpsReverse_mul,
        fpsReverse_sub, fpsReverse_alpha, fpsReverse_one, fpsReverse_char, fpsReverse_char] at h1
      have hPset : (Prev : Set (List (Fin A_size))) = List.reverse '' (Q : Set (List (Fin A_size))) := by
        ext w; simp [Prev]
      have hQset : (Qrev : Set (List (Fin A_size))) = List.reverse '' (P : Set (List (Fin A_size))) := by
        ext w; simp [Qrev]
      rw [hPset, hQset, mul_assoc]
      exact h1
    have hPrev1 : ∀ u ∈ Prev, nonACount a0 u ≤ 1 := by
      intro u hu
      rw [Finset.mem_image] at hu
      rcases hu with ⟨v, hv, rfl⟩
      rw [nonACount_reverse]
      exact hQ1 v hv
    have hQrev0_pure : ∀ v ∈ Qrev, nonACount a0 v = 0 := by
      intro v hv
      rw [Finset.mem_image] at hv
      rcases hv with ⟨u, hu, rfl⟩
      rw [nonACount_reverse]
      exact hP0p u hu
    have hP₀_rev : ∀ i : ℕ, i ∈ Q₀ ↔ List.replicate i a0 ∈ Prev := by
      intro i
      rw [hQ₀_iff]
      simp only [Prev, Finset.mem_image]
      constructor
      · intro h; exact ⟨List.replicate i a0, h, by simp⟩
      · rintro ⟨v, hv, hv_eq⟩
        have h1 := congrArg List.reverse hv_eq
        rw [List.reverse_reverse, List.reverse_replicate] at h1
        rwa [← h1]
    have hQ₀_rev : ∀ j : ℕ, j ∈ P₀ ↔ List.replicate j a0 ∈ Qrev := by
      intro j
      rw [hP₀_iff]
      simp only [Qrev, Finset.mem_image]
      constructor
      · intro h; exact ⟨List.replicate j a0, h, by simp⟩
      · rintro ⟨u, hu, hu_eq⟩
        have h1 := congrArg List.reverse hu_eq
        rw [List.reverse_reverse, List.reverse_replicate] at h1
        rwa [← h1]
    have hDCrev : ∀ w : List (Fin A_size), w.map Fin.val ∈ Drev → w ∈ Crev := by
      intro w hw
      rw [List.mem_map] at hw
      rcases hw with ⟨u, huD, huw⟩
      refine ⟨w.reverse, hDC w.reverse ?_, List.reverse_reverse w⟩
      rw [List.map_reverse, ← huw, List.reverse_reverse]
      exact huD
    have hrev := solveUnaryCap2AtOrder_complete_of_left A_size hA Drev hDrev hn1 hPrev0 hQrev0
      heq_rev hPrev1 hQrev0_pure hPQ_fact.comm hP₀_rev hQ₀_rev hDCrev
    cases hfwd : solveUnaryCap2AtOrder A_size D n with
    | some Cf => simp
    | none =>
      obtain ⟨Crev_list, hCrev_list⟩ := Option.isSome_iff_exists.mp hrev
      simp [Drev, hCrev_list]

end Completeness

end SharpCubicCodeCompletion
