module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import ShorAndStrongTriangle.CyclicTiling

/-!
# Ordinary Interval Factorizations and Lifted Complements

This module formalizes:
1. Ordinary interval factorizations `IsIntervalFact n I J` (`I(X) * J(X) = [n]_X` in `ℤ[X]`),
2. The Krasner–Ranulac mixed-radix structure theorem (`interval_factorization_step`,
   `isIntervalFact_iff_mixedRadix`) and its dyadic consequence (`intervalFact_dyadic_Q0`),
3. Computable enumeration `allIntervalFacts` / `allIntervalFactsList` with cubic bound `≤ n ^ 3`,
4. Lifted complements `IsLiftedComplement`, polynomial equivalence (`liftedComplement_iff_rowPoly`),
   block residue congruence (`liftedComplement_mod_of_block`), and computable complement
   extension `extendComplement` (`extendComplement_iff`).
-/

@[expose] public section

namespace SharpCubicCodeCompletion

set_option autoImplicit false

open Polynomial

/-! ## Section 1: Ordinary Interval Factorizations -/

/-- `I, J ⊆ ℕ` form an ordinary interval factorization of `[n]` if
    `(∑ i ∈ I, X^i) * (∑ j ∈ J, X^j) = ∑ t ∈ range n, X^t` in `ℤ[X]`. -/
def IsIntervalFact (n : ℕ) (I J : Finset ℕ) : Prop :=
  (I.sum fun i => (X : ℤ[X]) ^ i) * (J.sum fun j => (X : ℤ[X]) ^ j) =
    (Finset.range n).sum fun t => (X : ℤ[X]) ^ t

theorem IsIntervalFact.comm {n : ℕ} {I J : Finset ℕ} (h : IsIntervalFact n I J) :
    IsIntervalFact n J I := by
  unfold IsIntervalFact at h ⊢
  rwa [mul_comm]

private lemma coeff_finset_sum_X_pow (S : Finset ℕ) (t : ℕ) :
    (S.sum fun i => (X : ℤ[X]) ^ i).coeff t = if t ∈ S then 1 else 0 := by
  classical
  simp only [finsetSum_coeff, coeff_X_pow, eq_comm (a := t)]
  rw [Finset.sum_ite_eq']

private lemma coeff_mul_X_pow_sum (I J : Finset ℕ) (t : ℕ) :
    ((I.sum fun i => (X : ℤ[X]) ^ i) * (J.sum fun j => (X : ℤ[X]) ^ j)).coeff t =
      (((I ×ˢ J).filter fun p : ℕ × ℕ => p.1 + p.2 = t).card : ℤ) := by
  classical
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum, ← pow_add, finsetSum_coeff, coeff_X_pow]
  rw [← Finset.sum_product']
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases h : p.1 + p.2 = t
  · simp [h]
  · simp [h, ne_comm.mp h]

theorem isIntervalFact_iff_card_filter {n : ℕ} {I J : Finset ℕ} :
    IsIntervalFact n I J ↔
      ∀ t : ℕ, ((I ×ˢ J).filter fun p : ℕ × ℕ => p.1 + p.2 = t).card = if t < n then 1 else 0 := by
  unfold IsIntervalFact
  rw [AddMonoidAlgebra.ext_iff, Finsupp.ext_iff]
  refine forall_congr' fun t => ?_
  rw [coeff_mul_X_pow_sum, coeff_finset_sum_X_pow]
  simp only [Finset.mem_range]
  constructor
  · intro h
    split_ifs at h ⊢ <;> omega
  · intro h
    rw [h]
    split_ifs <;> rfl

theorem IsIntervalFact.iff_bijective_add {n : ℕ} {I J : Finset ℕ} :
    IsIntervalFact n I J ↔
      (∀ i ∈ I, ∀ j ∈ J, i + j < n) ∧
      (∀ t < n, ∃! p : ℕ × ℕ, p.1 ∈ I ∧ p.2 ∈ J ∧ p.1 + p.2 = t) := by
  rw [isIntervalFact_iff_card_filter]
  constructor
  · intro h
    constructor
    · intro i hi j hj
      have hcard := h (i + j)
      have hmem : (i, j) ∈ (I ×ˢ J).filter fun p : ℕ × ℕ => p.1 + p.2 = i + j :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hi, hj⟩, rfl⟩
      have hpos : 0 < ((I ×ˢ J).filter fun p : ℕ × ℕ => p.1 + p.2 = i + j).card :=
        Finset.card_pos.mpr ⟨(i, j), hmem⟩
      rw [hcard] at hpos
      by_contra hge
      simp [hge] at hpos
    · intro t ht
      have hcard := h t
      rw [ite_eq_left ht, Finset.card_eq_one] at hcard
      obtain ⟨p, hp⟩ := hcard
      refine ⟨p, ?_, ?_⟩
      · have hmem : p ∈ (I ×ˢ J).filter fun q : ℕ × ℕ => q.1 + q.2 = t := by
          rw [hp]; exact Finset.mem_singleton_self p
        rw [Finset.mem_filter, Finset.mem_product] at hmem
        exact ⟨hmem.1.1, hmem.1.2, hmem.2⟩
      · intro q ⟨hq1, hq2, hq3⟩
        have hmem : q ∈ (I ×ˢ J).filter fun r : ℕ × ℕ => r.1 + r.2 = t :=
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hq1, hq2⟩, hq3⟩
        rw [hp, Finset.mem_singleton] at hmem
        exact hmem
  · rintro ⟨hlt, huniq⟩ t
    by_cases ht : t < n
    · rw [ite_eq_left ht, Finset.card_eq_one]
      obtain ⟨p, ⟨hp1, hp2, hp3⟩, hpuniq⟩ := huniq t ht
      refine ⟨p, ?_⟩
      ext q
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton]
      exact ⟨fun ⟨⟨hq1, hq2⟩, hq3⟩ => hpuniq q ⟨hq1, hq2, hq3⟩, fun h => h ▸ ⟨⟨hp1, hp2⟩, hp3⟩⟩
    · rw [ite_eq_right ht, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro p hp heq
      rw [Finset.mem_product] at hp
      exact ht (heq ▸ hlt p.1 hp.1 p.2 hp.2)

theorem isIntervalFact_iff_directSum {n : ℕ} {I J : Finset ℕ} :
    IsIntervalFact n I J ↔
      (∀ t, t < n ↔ ∃ i ∈ I, ∃ j ∈ J, i + j = t) ∧
      (∀ i₁ ∈ I, ∀ j₁ ∈ J, ∀ i₂ ∈ I, ∀ j₂ ∈ J, i₁ + j₁ = i₂ + j₂ → i₁ = i₂ ∧ j₁ = j₂) := by
  rw [IsIntervalFact.iff_bijective_add]
  constructor
  · rintro ⟨hlt, huniq⟩
    refine ⟨fun t => ⟨fun ht => ?_, ?_⟩, fun i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂ heq => ?_⟩
    · obtain ⟨p, ⟨hp1, hp2, hp3⟩, _⟩ := huniq t ht
      exact ⟨p.1, hp1, p.2, hp2, hp3⟩
    · rintro ⟨i, hi, j, hj, rfl⟩
      exact hlt i hi j hj
    · obtain ⟨p, _, hpuniq⟩ := huniq (i₁ + j₁) (hlt i₁ hi₁ j₁ hj₁)
      have h1 : (i₁, j₁) = p := hpuniq (i₁, j₁) ⟨hi₁, hj₁, rfl⟩
      have h2 : (i₂, j₂) = p := hpuniq (i₂, j₂) ⟨hi₂, hj₂, heq.symm⟩
      have h12 := h1.trans h2.symm
      exact ⟨congrArg Prod.fst h12, congrArg Prod.snd h12⟩
  · rintro ⟨hiff, hinj⟩
    refine ⟨fun i hi j hj => (hiff (i + j)).mpr ⟨i, hi, j, hj, rfl⟩, fun t ht => ?_⟩
    obtain ⟨i, hi, j, hj, hij⟩ := (hiff t).mp ht
    refine ⟨(i, j), ⟨hi, hj, hij⟩, ?_⟩
    rintro ⟨i', j'⟩ ⟨hi', hj', hij'⟩
    obtain ⟨rfl, rfl⟩ := hinj i' hi' j' hj' i hi j hj (hij'.trans hij.symm)
    rfl

theorem IsIntervalFact.sum_lt {n : ℕ} {I J : Finset ℕ} (h : IsIntervalFact n I J)
    {i j : ℕ} (hi : i ∈ I) (hj : j ∈ J) : i + j < n :=
  (IsIntervalFact.iff_bijective_add.mp h).1 i hi j hj

theorem IsIntervalFact.existsUnique_add {n : ℕ} {I J : Finset ℕ} (h : IsIntervalFact n I J)
    {t : ℕ} (ht : t < n) : ∃! p : ℕ × ℕ, p.1 ∈ I ∧ p.2 ∈ J ∧ p.1 + p.2 = t :=
  (IsIntervalFact.iff_bijective_add.mp h).2 t ht

theorem IsIntervalFact.exists_add {n : ℕ} {I J : Finset ℕ} (h : IsIntervalFact n I J)
    {t : ℕ} (ht : t < n) : ∃ i ∈ I, ∃ j ∈ J, i + j = t :=
  ((isIntervalFact_iff_directSum.mp h).1 t).mp ht

theorem IsIntervalFact.unique_sum {n : ℕ} {I J : Finset ℕ} (h : IsIntervalFact n I J)
    {i₁ j₁ i₂ j₂ : ℕ} (hi₁ : i₁ ∈ I) (hj₁ : j₁ ∈ J) (hi₂ : i₂ ∈ I) (hj₂ : j₂ ∈ J)
    (heq : i₁ + j₁ = i₂ + j₂) : i₁ = i₂ ∧ j₁ = j₂ :=
  (isIntervalFact_iff_directSum.mp h).2 i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂ heq

theorem IsIntervalFact.card_mul {n : ℕ} {I J : Finset ℕ} (h : IsIntervalFact n I J) :
    I.card * J.card = n := by
  have hev := congrArg (Polynomial.eval (1 : ℤ)) h
  simp only [Polynomial.eval_mul, Polynomial.eval_finsetSum, Polynomial.eval_X_pow,
    one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_range] at hev
  exact_mod_cast hev

theorem IsIntervalFact.zero_mem_left {n : ℕ} (hn : 1 ≤ n) {I J : Finset ℕ}
    (h : IsIntervalFact n I J) : 0 ∈ I := by
  obtain ⟨i, hi, j, _, hij⟩ := h.exists_add hn
  have hi0 : i = 0 := by omega
  rwa [← hi0]

theorem IsIntervalFact.zero_mem_right {n : ℕ} (hn : 1 ≤ n) {I J : Finset ℕ}
    (h : IsIntervalFact n I J) : 0 ∈ J :=
  h.comm.zero_mem_left hn

theorem IsIntervalFact.lt_of_mem_left {n : ℕ} (hn : 1 ≤ n) {I J : Finset ℕ}
    (h : IsIntervalFact n I J) {i : ℕ} (hi : i ∈ I) : i < n := by
  simpa using h.sum_lt hi (h.zero_mem_right hn)

theorem IsIntervalFact.lt_of_mem_right {n : ℕ} (hn : 1 ≤ n) {I J : Finset ℕ}
    (h : IsIntervalFact n I J) {j : ℕ} (hj : j ∈ J) : j < n :=
  h.comm.lt_of_mem_left hn hj

theorem IsIntervalFact.one_mem_or {n : ℕ} (hn : 2 ≤ n) {I J : Finset ℕ}
    (h : IsIntervalFact n I J) : 1 ∈ I ∨ 1 ∈ J := by
  obtain ⟨i, hi, j, hj, hij⟩ := h.exists_add (by omega : 1 < n)
  rcases (by omega : i = 1 ∧ j = 0 ∨ i = 0 ∧ j = 1) with ⟨rfl, _⟩ | ⟨_, rfl⟩
  · exact Or.inl hi
  · exact Or.inr hj

theorem IsIntervalFact.not_one_mem_both {n : ℕ} (hn : 1 ≤ n) {I J : Finset ℕ}
    (h : IsIntervalFact n I J) : ¬ (1 ∈ I ∧ 1 ∈ J) := by
  rintro ⟨hI, hJ⟩
  have h0I := h.zero_mem_left hn
  have h0J := h.zero_mem_right hn
  have heq := h.unique_sum hI h0J h0I hJ (by omega : 1 + 0 = 0 + 1)
  omega

theorem IsIntervalFact.of_one {I J : Finset ℕ} (h : IsIntervalFact 1 I J) :
    I = {0} ∧ J = {0} := by
  have hI0 : 0 ∈ I := h.zero_mem_left le_rfl
  have hJ0 : 0 ∈ J := h.zero_mem_right le_rfl
  constructor
  · ext i
    simp only [Finset.mem_singleton]
    exact ⟨fun hi => by have := h.lt_of_mem_left le_rfl hi; omega, fun hi => hi ▸ hI0⟩
  · ext j
    simp only [Finset.mem_singleton]
    exact ⟨fun hj => by have := h.lt_of_mem_right le_rfl hj; omega, fun hj => hj ▸ hJ0⟩

theorem isIntervalFact_one_iff (I J : Finset ℕ) :
    IsIntervalFact 1 I J ↔ I = {0} ∧ J = {0} := by
  constructor
  · exact IsIntervalFact.of_one
  · rintro ⟨rfl, rfl⟩
    simp [IsIntervalFact]

theorem IsIntervalFact.trivial_left (n : ℕ) : IsIntervalFact n {0} (Finset.range n) := by
  simp [IsIntervalFact]

theorem IsIntervalFact.trivial_right (n : ℕ) : IsIntervalFact n (Finset.range n) {0} :=
  (IsIntervalFact.trivial_left n).comm

theorem IsIntervalFact.eq_trivial_of_left_singleton {n : ℕ} (hn : 1 ≤ n) {I J : Finset ℕ}
    (h : IsIntervalFact n I J) (hI : I = {0}) : J = Finset.range n := by
  subst hI
  ext j
  rw [Finset.mem_range]
  constructor
  · exact h.lt_of_mem_right hn
  · intro hj
    obtain ⟨i, hi, j', hj', hij⟩ := h.exists_add hj
    rw [Finset.mem_singleton] at hi
    subst hi
    rw [zero_add] at hij
    exact hij ▸ hj'

theorem IsIntervalFact.eq_trivial_of_right_singleton {n : ℕ} (hn : 1 ≤ n) {I J : Finset ℕ}
    (h : IsIntervalFact n I J) (hJ : J = {0}) : I = Finset.range n :=
  h.comm.eq_trivial_of_left_singleton hn hJ

theorem IsIntervalFact.zmodTiling {n : ℕ} (hn : 1 ≤ n) {I J : Finset ℕ}
    (h : IsIntervalFact n I J) :
    letI : NeZero n := ⟨by omega⟩
    ShorAndStrongTriangle.ZModTiling n (I.image (Nat.cast : ℕ → ZMod n))
      (J.image (Nat.cast : ℕ → ZMod n)) ∧
    (I.image (Nat.cast : ℕ → ZMod n)).card = I.card ∧
    (J.image (Nat.cast : ℕ → ZMod n)).card = J.card := by
  have : NeZero n := ⟨by omega⟩
  have hinjI : Set.InjOn (Nat.cast : ℕ → ZMod n) I := by
    intro i₁ hi₁ i₂ hi₂ heq
    have hlt1 := h.lt_of_mem_left hn hi₁
    have hlt2 := h.lt_of_mem_left hn hi₂
    have hv := congrArg ZMod.val heq
    rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hv
    exact hv
  have hinjJ : Set.InjOn (Nat.cast : ℕ → ZMod n) J := by
    intro j₁ hj₁ j₂ hj₂ heq
    have hlt1 := h.lt_of_mem_right hn hj₁
    have hlt2 := h.lt_of_mem_right hn hj₂
    have hv := congrArg ZMod.val heq
    rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hv
    exact hv
  have hcardI : (I.image (Nat.cast : ℕ → ZMod n)).card = I.card := Finset.card_image_of_injOn hinjI
  have hcardJ : (J.image (Nat.cast : ℕ → ZMod n)).card = J.card := Finset.card_image_of_injOn hinjJ
  refine ⟨?_, hcardI, hcardJ⟩
  rw [ShorAndStrongTriangle.zmodTiling_iff_card_and_surj]
  refine ⟨by rw [hcardI, hcardJ, h.card_mul], fun g => ?_⟩
  obtain ⟨i, hi, j, hj, hij⟩ := h.exists_add (ZMod.val_lt g)
  refine ⟨(i : ZMod n), Finset.mem_image_of_mem _ hi, (j : ZMod n), Finset.mem_image_of_mem _ hj, ?_⟩
  rw [← Nat.cast_add, hij, ZMod.natCast_zmod_val]

theorem IsIntervalFact.of_stepLeft {n r : ℕ} (hr : 1 ≤ r) {I' J' : Finset ℕ}
    (h : IsIntervalFact n I' J') :
    IsIntervalFact (r * n)
      ((Finset.range r ×ˢ I').image fun p => p.1 + r * p.2)
      (J'.image fun j => r * j) := by
  rw [isIntervalFact_iff_directSum]
  constructor
  · intro t
    constructor
    · intro ht
      have hdiv : t / r < n := by
        rw [Nat.div_lt_iff_lt_mul hr]
        rwa [mul_comm]
      obtain ⟨i', hi', j', hj', hij'⟩ := h.exists_add hdiv
      refine ⟨t % r + r * i', Finset.mem_image.mpr ⟨(t % r, i'),
        Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt t hr), hi'⟩, rfl⟩,
        r * j', Finset.mem_image_of_mem _ hj', ?_⟩
      have hmod := Nat.mod_add_div t r
      calc
        t % r + r * i' + r * j' = t % r + r * (i' + j') := by ring
        _ = t % r + r * (t / r) := by rw [hij']
        _ = t := hmod
    · rintro ⟨i, hi, j, hj, rfl⟩
      rw [Finset.mem_image] at hi hj
      obtain ⟨⟨s, i'⟩, hsi, rfl⟩ := hi
      obtain ⟨j', hj', rfl⟩ := hj
      rw [Finset.mem_product, Finset.mem_range] at hsi
      have hlt := h.sum_lt hsi.2 hj'
      have : s + r * i' + r * j' = s + r * (i' + j') := by ring
      rw [this]
      nlinarith
  · intro i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂ heq
    rw [Finset.mem_image] at hi₁ hj₁ hi₂ hj₂
    obtain ⟨⟨s₁, i₁'⟩, hsi₁, rfl⟩ := hi₁
    obtain ⟨j₁', hj₁', rfl⟩ := hj₁
    obtain ⟨⟨s₂, i₂'⟩, hsi₂, rfl⟩ := hi₂
    obtain ⟨j₂', hj₂', rfl⟩ := hj₂
    rw [Finset.mem_product, Finset.mem_range] at hsi₁ hsi₂
    have hs1 : (s₁ + r * i₁' + r * j₁') % r = s₁ := by
      rw [show s₁ + r * i₁' + r * j₁' = s₁ + r * (i₁' + j₁') by ring,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hsi₁.1]
    have hs2 : (s₂ + r * i₂' + r * j₂') % r = s₂ := by
      rw [show s₂ + r * i₂' + r * j₂' = s₂ + r * (i₂' + j₂') by ring,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hsi₂.1]
    have hs : s₁ = s₂ := hs1.symm.trans ((congrArg (· % r) heq).trans hs2)
    subst hs
    have hmul : r * (i₁' + j₁') = r * (i₂' + j₂') := by linarith
    have hsum : i₁' + j₁' = i₂' + j₂' := Nat.eq_of_mul_eq_mul_left hr hmul
    obtain ⟨rfl, rfl⟩ := h.unique_sum hsi₁.2 hj₁' hsi₂.2 hj₂' hsum
    exact ⟨rfl, rfl⟩

theorem IsIntervalFact.of_stepRight {n r : ℕ} (hr : 1 ≤ r) {I' J' : Finset ℕ}
    (h : IsIntervalFact n I' J') :
    IsIntervalFact (r * n)
      (I'.image fun i => r * i)
      ((Finset.range r ×ˢ J').image fun p => p.1 + r * p.2) :=
  (h.comm.of_stepLeft hr).comm

/-! ## Section 2: Krasner–Ranulac Mixed-Radix Structure Theorem -/

inductive MixedRadixStep : Type
  | left (r : ℕ) (hr : 2 ≤ r)
  | right (r : ℕ) (hr : 2 ≤ r)
  deriving DecidableEq

def stepMixedRadix (s : MixedRadixStep) (st : ℕ × Finset ℕ × Finset ℕ) :
    ℕ × Finset ℕ × Finset ℕ :=
  let (n, I, J) := st
  match s with
  | .left r _ =>
      (r * n, (Finset.range r ×ˢ I).image (fun p => p.1 + r * p.2), J.image (fun j => r * j))
  | .right r _ =>
      (r * n, I.image (fun i => r * i), (Finset.range r ×ˢ J).image (fun p => p.1 + r * p.2))

def evalMixedRadix : List MixedRadixStep → ℕ × Finset ℕ × Finset ℕ
  | [] => (1, {0}, {0})
  | s :: rest => stepMixedRadix s (evalMixedRadix rest)

theorem evalMixedRadix_isIntervalFact (chain : List MixedRadixStep) :
    1 ≤ (evalMixedRadix chain).1 ∧
    IsIntervalFact (evalMixedRadix chain).1 (evalMixedRadix chain).2.1 (evalMixedRadix chain).2.2 := by
  induction chain with
  | nil =>
    exact ⟨le_rfl, (isIntervalFact_one_iff {0} {0}).mpr ⟨rfl, rfl⟩⟩
  | cons s rest ih =>
    rcases ih with ⟨hn, hIJ⟩
    rcases s with ⟨r, hr⟩ | ⟨r, hr⟩
    · refine ⟨by dsimp [evalMixedRadix, stepMixedRadix]; nlinarith, ?_⟩
      exact hIJ.of_stepLeft (by omega)
    · refine ⟨by dsimp [evalMixedRadix, stepMixedRadix]; nlinarith, ?_⟩
      exact hIJ.of_stepRight (by omega)

/-- Core asymmetric step of Krasner–Ranulac when `1 ∈ I` and `J ≠ {0}`. -/
theorem interval_factorization_step_left {n : ℕ} {I J : Finset ℕ} (hn : 2 ≤ n)
    (hIJ : IsIntervalFact n I J) (h1I : 1 ∈ I) (hJ : J ≠ {0}) :
    ∃ (r : ℕ) (_ : 2 ≤ r) (_ : r ∣ n) (I' J' : Finset ℕ),
      IsIntervalFact (n / r) I' J' ∧
      I = (Finset.range r ×ˢ I').image (fun p => p.1 + r * p.2) ∧
      J = J'.image (fun j => r * j) ∧
      (J.erase 0).Nonempty ∧ r = (J.erase 0).min' (by
        have h0J : 0 ∈ J := hIJ.zero_mem_right (by omega)
        by_contra hne
        rw [Finset.not_nonempty_iff_eq_empty] at hne
        apply hJ
        ext j
        simp only [Finset.mem_singleton]
        constructor
        · intro hj
          by_contra hj0
          have hmem : j ∈ J.erase 0 := Finset.mem_erase.mpr ⟨hj0, hj⟩
          rw [hne] at hmem
          exact Finset.notMem_empty j hmem
        · intro hj; exact hj ▸ h0J) := by
  have hn1 : 1 ≤ n := by omega
  have h0I : 0 ∈ I := hIJ.zero_mem_left hn1
  have h0J : 0 ∈ J := hIJ.zero_mem_right hn1
  have h1nJ : 1 ∉ J := fun h1J => hIJ.not_one_mem_both hn1 ⟨h1I, h1J⟩
  have hJ_ne : (J.erase 0).Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    apply hJ
    ext j
    simp only [Finset.mem_singleton]
    constructor
    · intro hj
      by_contra hj0
      have hmem : j ∈ J.erase 0 := Finset.mem_erase.mpr ⟨hj0, hj⟩
      rw [hne] at hmem
      exact Finset.notMem_empty j hmem
    · intro hj; exact hj ▸ h0J
  set r := (J.erase 0).min' hJ_ne
  have hr_mem_erase : r ∈ J.erase 0 := Finset.min'_mem (J.erase 0) hJ_ne
  have hr_ne0 : r ≠ 0 := (Finset.mem_erase.mp hr_mem_erase).1
  have hr_mem : r ∈ J := (Finset.mem_erase.mp hr_mem_erase).2
  have hr_le : ∀ j ∈ J, j ≠ 0 → r ≤ j := fun j hj hj0 =>
    Finset.min'_le (J.erase 0) j (Finset.mem_erase.mpr ⟨hj0, hj⟩)
  have hr2 : 2 ≤ r := by
    have : r ≠ 1 := fun h1 => h1nJ (h1 ▸ hr_mem)
    omega
  have hr_lt_n : r < n := hIJ.lt_of_mem_right hn1 hr_mem
  have hlt_r_mem_I : ∀ k < r, k ∈ I := by
    intro k hk
    obtain ⟨i, hi, j, hj, hij⟩ := hIJ.exists_add (by omega : k < n)
    have hj0 : j = 0 := by
      by_contra hjne
      have := hr_le j hj hjne
      omega
    subst hj0
    rw [← hij]
    simpa using hi
  have hr_not_I : r ∉ I := by
    intro hrI
    have := hIJ.unique_sum hrI h0J h0I hr_mem (by omega : r + 0 = 0 + r)
    exact hr_ne0 this.1
  have hind : ∀ m < n, (m % r ≠ 0 → m ∉ J) ∧ (m ∈ I ↔ r * (m / r) ∈ I) := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm
      by_cases hm_lt : m < r
      · constructor
        · intro hmod hmJ
          have hm0 : m ≠ 0 := by
            intro h0; subst h0; simp at hmod
          have := hr_le m hmJ hm0
          omega
        · have hdiv0 : m / r = 0 := Nat.div_eq_of_lt hm_lt
          rw [hdiv0, mul_zero]
          exact ⟨fun _ => h0I, fun _ => hlt_r_mem_I m hm_lt⟩
      · have hm_ge : r ≤ m := Nat.le_of_not_lt hm_lt
        set q := m / r
        set s := m % r
        have hq_pos : 1 ≤ q := Nat.div_pos hm_ge (by omega)
        have hs_lt : s < r := Nat.mod_lt m (by omega)
        have hdecomp : m = r * q + s := (Nat.div_add_mod m r).symm
        have ha : s ≠ 0 → m ∉ J := by
          intro hs_ne hmJ
          have hs1 : 1 ≤ s := Nat.pos_of_ne_zero hs_ne
          have hrq_lt : r * q < n := by linarith
          obtain ⟨i₀, hi₀, j₀, hj₀, hij₀⟩ := hIJ.exists_add hrq_lt
          have hj₀_lt : j₀ < m := by linarith
          have hj₀_dvd : r ∣ j₀ := by
            by_cases hj₀_mod : j₀ % r = 0
            · exact Nat.dvd_of_mod_eq_zero hj₀_mod
            · exfalso
              exact (ih j₀ hj₀_lt (by omega)).1 hj₀_mod hj₀
          by_cases hj₀_0 : j₀ = 0
          · subst hj₀_0
            simp only [add_zero] at hij₀
            rw [hij₀] at hi₀
            have hrs_lt : r - s < r := by omega
            have hrs_I : r - s ∈ I := hlt_r_mem_I (r - s) hrs_lt
            have heq : (r - s) + m = r * q + r := by omega
            have huniq := hIJ.unique_sum hrs_I hmJ hi₀ hr_mem heq
            have : m = r := huniq.2
            nlinarith
          · obtain ⟨q_j, rfl⟩ := hj₀_dvd
            have hqj_pos : 1 ≤ q_j := Nat.pos_of_ne_zero fun h0 => by subst h0; simp at hj₀_0
            have hqj_le : q_j ≤ q :=
              Nat.le_of_mul_le_mul_left (by omega : r * q_j ≤ r * q) (by omega)
            have hi₀_lt : i₀ + s < m := by nlinarith
            have hi₀_eq : i₀ = r * (q - q_j) := by
              rw [Nat.mul_sub_left_distrib]
              omega
            have hi₀_div : r * ((i₀ + s) / r) = i₀ := by
              rw [hi₀_eq, show r * (q - q_j) + s = s + r * (q - q_j) by ring,
                Nat.add_mul_div_left s (q - q_j) (by omega), Nat.div_eq_of_lt hs_lt, zero_add]
            have hi₀s_I : i₀ + s ∈ I := by
              have hiff := (ih (i₀ + s) hi₀_lt (by omega)).2
              rw [hi₀_div] at hiff
              exact hiff.mpr hi₀
            have heq : (i₀ + s) + r * q_j = 0 + m := by linarith
            have := hIJ.unique_sum hi₀s_I hj₀ h0I hmJ heq
            omega
        refine ⟨ha, ?_⟩
        by_cases hs0 : s = 0
        · rw [hdecomp, hs0, add_zero]
        · have hs1 : 1 ≤ s := Nat.pos_of_ne_zero hs0
          constructor
          · intro hmI
            have hrq_lt_m : r * q < m := by omega
            obtain ⟨i₀, hi₀, j₀, hj₀, hij₀⟩ := hIJ.exists_add (by omega : r * q < n)
            by_cases hj₀_0 : j₀ = 0
            · subst hj₀_0
              rw [add_zero] at hij₀
              exact hij₀ ▸ hi₀
            · exfalso
              have hj₀_lt : j₀ < m := by omega
              have hj₀_mod : j₀ % r = 0 := by
                by_contra hne
                exact (ih j₀ hj₀_lt (by omega)).1 hne hj₀
              have hj₀_dvd : r ∣ j₀ := Nat.dvd_of_mod_eq_zero hj₀_mod
              obtain ⟨q_j, rfl⟩ := hj₀_dvd
              have hqj_pos : 1 ≤ q_j := Nat.pos_of_ne_zero fun h0 => by subst h0; simp at hj₀_0
              have hqj_le : q_j ≤ q :=
                Nat.le_of_mul_le_mul_left (by omega : r * q_j ≤ r * q) (by omega)
              have hi₀_lt : i₀ + s < m := by nlinarith
              have hi₀_eq : i₀ = r * (q - q_j) := by
                rw [Nat.mul_sub_left_distrib]
                omega
              have hi₀_div : r * ((i₀ + s) / r) = i₀ := by
                rw [hi₀_eq, show r * (q - q_j) + s = s + r * (q - q_j) by ring,
                  Nat.add_mul_div_left s (q - q_j) (by omega), Nat.div_eq_of_lt hs_lt, zero_add]
              have hi₀s_I : i₀ + s ∈ I := by
                have hiff := (ih (i₀ + s) hi₀_lt (by omega)).2
                rw [hi₀_div] at hiff
                exact hiff.mpr hi₀
              have heq : (i₀ + s) + r * q_j = m + 0 := by linarith
              have := hIJ.unique_sum hi₀s_I hj₀ hmI h0J heq
              omega
          · intro hrqI
            obtain ⟨i₀, hi₀, j₀, hj₀, hij₀⟩ := hIJ.exists_add hm
            by_cases hj₀_0 : j₀ = 0
            · subst hj₀_0
              rw [add_zero] at hij₀
              exact hij₀ ▸ hi₀
            · exfalso
              have hj₀_le : j₀ ≤ m := by omega
              have hj₀_mod : j₀ % r = 0 := by
                by_cases hj₀_eq : j₀ = m
                · subst hj₀_eq; exact absurd hj₀ (ha hs0)
                · by_contra hne
                  exact (ih j₀ (by omega) (by omega)).1 hne hj₀
              have hj₀_dvd : r ∣ j₀ := Nat.dvd_of_mod_eq_zero hj₀_mod
              obtain ⟨q_j, rfl⟩ := hj₀_dvd
              have hqj_pos : 1 ≤ q_j := Nat.pos_of_ne_zero fun h0 => by subst h0; simp at hj₀_0
              have hqj_le : q_j ≤ q := by
                by_contra hgt
                have hge1 : q + 1 ≤ q_j := by omega
                have : r * (q + 1) ≤ r * q_j := Nat.mul_le_mul_left r hge1
                have : r * q + r ≤ r * q_j := by linarith
                omega
              have hi₀_lt : i₀ < m := by
                have : r ≤ r * q_j := Nat.le_mul_of_pos_right r (by omega)
                omega
              have hi₀_eq : i₀ = r * (q - q_j) + s := by
                rw [Nat.mul_sub_left_distrib]
                have : r * q_j ≤ r * q := Nat.mul_le_mul_left r hqj_le
                omega
              have hi₀_div : r * (i₀ / r) = r * (q - q_j) := by
                rw [hi₀_eq, show r * (q - q_j) + s = s + r * (q - q_j) by ring,
                  Nat.add_mul_div_left s (q - q_j) (by omega), Nat.div_eq_of_lt hs_lt, zero_add]
              have hrqq_I : r * (q - q_j) ∈ I := by
                have hiff := (ih i₀ hi₀_lt (by omega)).2
                rw [hi₀_div] at hiff
                exact hiff.mp hi₀
              have heq : r * (q - q_j) + r * q_j = r * q + 0 := by
                rw [Nat.mul_sub_left_distrib]
                have : r * q_j ≤ r * q := Nat.mul_le_mul_left r hqj_le
                omega
              have := hIJ.unique_sum hrqq_I hj₀ hrqI h0J heq
              omega
  let I' : Finset ℕ := (I.filter fun i => i % r = 0).image (· / r)
  let J' : Finset ℕ := J.image (· / r)
  have hI_eq : I = (Finset.range r ×ˢ I').image fun p => p.1 + r * p.2 := by
    ext i
    rw [Finset.mem_image]
    constructor
    · intro hi
      have hi_lt : i < n := hIJ.lt_of_mem_left hn1 hi
      refine ⟨(i % r, i / r), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt i (by omega)), ?_⟩, ?_⟩
      · rw [Finset.mem_image]
        refine ⟨r * (i / r), Finset.mem_filter.mpr ⟨(hind i hi_lt).2.mp hi, by simp⟩, ?_⟩
        exact Nat.mul_div_cancel_left (i / r) (by omega)
      · exact Nat.mod_add_div i r
    · rintro ⟨⟨s, q⟩, hsq, rfl⟩
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_image] at hsq
      obtain ⟨hs, ⟨i₀, hi₀, hi₀_eq⟩⟩ := hsq
      rw [Finset.mem_filter] at hi₀
      have hdiv_mul : r * q = i₀ := by
        dsimp at hi₀_eq
        rw [← hi₀_eq]
        exact Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hi₀.2)
      have hrq_I : r * q ∈ I := hdiv_mul ▸ hi₀.1
      have hsum_lt : r * q + r < n := by
        rw [hdiv_mul]
        exact hIJ.sum_lt hi₀.1 hr_mem
      have hsq_lt : s + r * q < n := by omega
      have hiff := (hind (s + r * q) hsq_lt).2
      have hdiv : (s + r * q) / r = q := by
        rw [Nat.add_mul_div_left s q (by omega), Nat.div_eq_of_lt hs, zero_add]
      rw [hdiv] at hiff
      exact hiff.mpr hrq_I
  have hJ_eq : J = J'.image fun j => r * j := by
    ext j
    rw [Finset.mem_image]
    constructor
    · intro hj
      have hj_lt : j < n := hIJ.lt_of_mem_right hn1 hj
      have hj_mod : j % r = 0 := by
        by_contra hne
        exact (hind j hj_lt).1 hne hj
      refine ⟨j / r, Finset.mem_image_of_mem _ hj, ?_⟩
      exact Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hj_mod)
    · rintro ⟨q, hq, rfl⟩
      rw [Finset.mem_image] at hq
      obtain ⟨j₀, hj₀, rfl⟩ := hq
      have hj₀_lt : j₀ < n := hIJ.lt_of_mem_right hn1 hj₀
      have hj₀_mod : j₀ % r = 0 := by
        by_contra hne
        exact (hind j₀ hj₀_lt).1 hne hj₀
      rwa [Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hj₀_mod)]
  have hinj_I : Set.InjOn (fun p : ℕ × ℕ => p.1 + r * p.2) (Finset.range r ×ˢ I' : Finset (ℕ × ℕ)) := by
    rintro ⟨s₁, q₁⟩ h1 ⟨s₂, q₂⟩ h2 heq
    rw [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at h1 h2
    have hm1 : (s₁ + r * q₁) % r = s₁ := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1.1]
    have hm2 : (s₂ + r * q₂) % r = s₂ := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h2.1]
    have hs : s₁ = s₂ := hm1.symm.trans ((congrArg (· % r) heq).trans hm2)
    subst hs
    dsimp at heq
    have hq : q₁ = q₂ := Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_left_cancel heq)
    subst hq
    rfl
  have hcard_I : I.card = r * I'.card := by
    rw [hI_eq, Finset.card_image_of_injOn hinj_I, Finset.card_product, Finset.card_range]
  have hcard_J : J.card = J'.card := by
    rw [hJ_eq, Finset.card_image_of_injOn]
    intro a _ b _ heq
    exact Nat.eq_of_mul_eq_mul_left (by omega) heq
  have hdvd : r ∣ n := by
    rw [← hIJ.card_mul, hcard_I, mul_assoc]
    exact dvd_mul_right r _
  have hIJ' : IsIntervalFact (n / r) I' J' := by
    rw [isIntervalFact_iff_directSum]
    constructor
    · intro t
      constructor
      · intro ht
        have hrt : r * t < n := by
          rw [← Nat.mul_div_cancel' hdvd]
          exact Nat.mul_lt_mul_of_pos_left ht (by omega)
        obtain ⟨i, hi, j, hj, hij⟩ := hIJ.exists_add hrt
        rw [hI_eq, Finset.mem_image] at hi
        rw [hJ_eq, Finset.mem_image] at hj
        obtain ⟨⟨s, i'⟩, hsi, rfl⟩ := hi
        obtain ⟨j', hj', rfl⟩ := hj
        rw [Finset.mem_product, Finset.mem_range] at hsi
        have hs0 : s = 0 := by
          have := congrArg (· % r) hij
          rw [show s + r * i' + r * j' = s + r * (i' + j') by ring,
            Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hsi.1, Nat.mul_mod_right] at this
          exact this
        subst hs0
        refine ⟨i', hsi.2, j', hj', ?_⟩
        have hmul : r * (i' + j') = r * t := by
          have h1 : 0 + r * i' + r * j' = r * (i' + j') := by ring
          linarith
        exact Nat.eq_of_mul_eq_mul_left (by omega) hmul
      · rintro ⟨i', hi', j', hj', rfl⟩
        have hi : r * i' ∈ I := by
          rw [hI_eq, Finset.mem_image]
          exact ⟨(0, i'), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), hi'⟩, by ring⟩
        have hj : r * j' ∈ J := by
          rw [hJ_eq, Finset.mem_image]
          exact ⟨j', hj', rfl⟩
        have hlt := hIJ.sum_lt hi hj
        rw [← Nat.mul_div_cancel' hdvd] at hlt
        exact Nat.lt_of_mul_lt_mul_left (by linarith : r * (i' + j') < r * (n / r))
    · intro i₁' hi₁' j₁' hj₁' i₂' hi₂' j₂' hj₂' heq
      have hi₁ : r * i₁' ∈ I := by
        rw [hI_eq, Finset.mem_image]
        exact ⟨(0, i₁'), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), hi₁'⟩, by ring⟩
      have hi₂ : r * i₂' ∈ I := by
        rw [hI_eq, Finset.mem_image]
        exact ⟨(0, i₂'), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), hi₂'⟩, by ring⟩
      have hj₁ : r * j₁' ∈ J := by
        rw [hJ_eq, Finset.mem_image]
        exact ⟨j₁', hj₁', rfl⟩
      have hj₂ : r * j₂' ∈ J := by
        rw [hJ_eq, Finset.mem_image]
        exact ⟨j₂', hj₂', rfl⟩
      have heq' : r * i₁' + r * j₁' = r * i₂' + r * j₂' := by nlinarith
      obtain ⟨h1, h2⟩ := hIJ.unique_sum hi₁ hj₁ hi₂ hj₂ heq'
      exact ⟨Nat.eq_of_mul_eq_mul_left (by omega) h1, Nat.eq_of_mul_eq_mul_left (by omega) h2⟩
  exact ⟨r, hr2, hdvd, I', J', hIJ', hI_eq, hJ_eq, hJ_ne, rfl⟩

theorem interval_factorization_step {n : ℕ} {I J : Finset ℕ} (hn : 2 ≤ n)
    (hIJ : IsIntervalFact n I J) (hI : I ≠ {0}) (hJ : J ≠ {0}) :
    ∃ (r : ℕ) (_ : 2 ≤ r) (_ : r ∣ n) (I' J' : Finset ℕ),
      IsIntervalFact (n / r) I' J' ∧
      ((1 ∈ I ∧ I = (Finset.range r ×ˢ I').image (fun p => p.1 + r * p.2) ∧
          J = J'.image (fun j => r * j)) ∨
       (1 ∈ J ∧ I = I'.image (fun i => r * i) ∧
          J = (Finset.range r ×ˢ J').image (fun p => p.1 + r * p.2))) := by
  rcases hIJ.one_mem_or hn with h1I | h1J
  · obtain ⟨r, hr, hdvd, I', J', hIJ', hIeq, hJeq, _⟩ :=
      interval_factorization_step_left hn hIJ h1I hJ
    exact ⟨r, hr, hdvd, I', J', hIJ', Or.inl ⟨h1I, hIeq, hJeq⟩⟩
  · obtain ⟨r, hr, hdvd, J', I', hJI', hJeq, hIeq, _⟩ :=
      interval_factorization_step_left hn hIJ.comm h1J hI
    exact ⟨r, hr, hdvd, I', J', hJI'.comm, Or.inr ⟨h1J, hIeq, hJeq⟩⟩

theorem isIntervalFact_iff_mixedRadix (n : ℕ) (hn : 1 ≤ n) (I J : Finset ℕ) :
    IsIntervalFact n I J ↔ ∃ chain : List MixedRadixStep, evalMixedRadix chain = (n, I, J) := by
  constructor
  · intro hIJ
    induction n using Nat.strong_induction_on generalizing I J with
    | ind n ih =>
      rcases le_or_gt n 1 with hn1 | hn2
      · have hn_eq : n = 1 := by omega
        subst hn_eq
        obtain ⟨rfl, rfl⟩ := hIJ.of_one
        exact ⟨[], rfl⟩
      · by_cases hI : I = {0}
        · have hJeq := hIJ.eq_trivial_of_left_singleton hn hI
          subst hI hJeq
          refine ⟨[MixedRadixStep.right n hn2], ?_⟩
          simp only [evalMixedRadix, stepMixedRadix, mul_one]
          refine Prod.ext rfl (Prod.ext ?_ ?_)
          · ext x; simp
          · ext x
            simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range,
              Finset.mem_singleton, Prod.exists]
            constructor
            · rintro ⟨a, b, ⟨ha, rfl⟩, rfl⟩
              simpa using ha
            · intro hx
              exact ⟨x, 0, ⟨hx, rfl⟩, by simp⟩
        · by_cases hJ : J = {0}
          · have hIeq := hIJ.eq_trivial_of_right_singleton hn hJ
            subst hJ hIeq
            refine ⟨[MixedRadixStep.left n hn2], ?_⟩
            simp only [evalMixedRadix, stepMixedRadix, mul_one]
            refine Prod.ext rfl (Prod.ext ?_ ?_)
            · ext x
              simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range,
                Finset.mem_singleton, Prod.exists]
              constructor
              · rintro ⟨a, b, ⟨ha, rfl⟩, rfl⟩
                simpa using ha
              · intro hx
                exact ⟨x, 0, ⟨hx, rfl⟩, by simp⟩
            · ext x; simp
          · obtain ⟨r, hr, hdvd, I', J', hIJ', hcase⟩ :=
              interval_factorization_step hn2 hIJ hI hJ
            have hm_pos : 1 ≤ n / r := by
              obtain ⟨k, rfl⟩ := hdvd
              rcases k with _ | k
              · simp at hn
              · rw [Nat.mul_div_cancel_left (k + 1) (by omega)]; omega
            have hm_lt : n / r < n := Nat.div_lt_self (by omega) (by omega)
            obtain ⟨rest, hrest⟩ := ih (n / r) hm_lt hm_pos I' J' hIJ'
            rcases hcase with ⟨_, hIeq, hJeq⟩ | ⟨_, hIeq, hJeq⟩
            · refine ⟨MixedRadixStep.left r hr :: rest, ?_⟩
              simp only [evalMixedRadix, hrest, stepMixedRadix]
              rw [Nat.mul_div_cancel' hdvd, ← hIeq, ← hJeq]
            · refine ⟨MixedRadixStep.right r hr :: rest, ?_⟩
              simp only [evalMixedRadix, hrest, stepMixedRadix]
              rw [Nat.mul_div_cancel' hdvd, ← hIeq, ← hJeq]
  · rintro ⟨chain, hchain⟩
    have h := (evalMixedRadix_isIntervalFact chain).2
    rw [hchain] at h
    exact h

/-- Collapsing all leading right-radix steps (`1 ∉ P₀` while `Q₀ ≠ {0}` and `1 ∈ Q₀`) into
    a maximal block `[M] ⊆ Q₀`. -/
theorem intervalFact_leading_right_block {n : ℕ} (hn : 1 ≤ n)
    {P₀ Q₀ : Finset ℕ} (hPQ : IsIntervalFact n P₀ Q₀) (hP₀ : P₀ ≠ {0}) (h1 : 1 ∉ P₀) :
    ∃ (M : ℕ) (_ : 2 ≤ M) (_ : M ∣ n) (P₀' Q₀' : Finset ℕ),
      IsIntervalFact (n / M) P₀' Q₀' ∧
      P₀ = P₀'.image (fun i => M * i) ∧
      Q₀ = (Finset.range M ×ˢ Q₀').image (fun p => p.1 + M * p.2) ∧
      P₀' ≠ {0} ∧ (Q₀' = {0} ∨ 1 ∈ P₀') := by
  induction n using Nat.strong_induction_on generalizing P₀ Q₀ with
  | ind n ih =>
    have hn2 : 2 ≤ n := by
      rcases le_or_gt n 1 with hn1 | hn2
      · have hn_eq : n = 1 := by omega
        subst hn_eq
        exact absurd hPQ.of_one.1 hP₀
      · exact hn2
    have h1Q : 1 ∈ Q₀ := by
      rcases hPQ.one_mem_or hn2 with h1P | h1Q
      · exact absurd h1P h1
      · exact h1Q
    obtain ⟨r, hr, hdvd, Q₀_1, P₀_1, hQP1, hQeq, hPeq, _⟩ :=
      interval_factorization_step_left hn2 hPQ.comm h1Q hP₀
    have hPQ1 : IsIntervalFact (n / r) P₀_1 Q₀_1 := hQP1.comm
    have hm_pos : 1 ≤ n / r := by
      obtain ⟨k, rfl⟩ := hdvd
      rcases k with _ | k
      · simp at hn
      · rw [Nat.mul_div_cancel_left (k + 1) (by omega)]; omega
    have hm_lt : n / r < n := Nat.div_lt_self (by omega) (by omega)
    have hP1_ne : P₀_1 ≠ {0} := by
      intro h0
      apply hP₀
      rw [hPeq, h0]
      ext x; simp
    by_cases hdone : Q₀_1 = {0} ∨ 1 ∈ P₀_1
    · exact ⟨r, hr, hdvd, P₀_1, Q₀_1, hPQ1, hPeq, hQeq, hP1_ne, hdone⟩
    · have hQ1_ne : Q₀_1 ≠ {0} := fun h => hdone (Or.inl h)
      have h1P1_nmem : 1 ∉ P₀_1 := fun h => hdone (Or.inr h)
      obtain ⟨M', hM', hdvd', P₀', Q₀', hPQ', hP1_eq, hQ1_eq, hP'_ne, hdone'⟩ :=
        ih (n / r) hm_lt hm_pos hPQ1 hP1_ne h1P1_nmem
      have hM_dvd : r * M' ∣ n := by
        obtain ⟨k, hk⟩ := hdvd'
        obtain ⟨m, rfl⟩ := hdvd
        rw [Nat.mul_div_cancel_left m (by omega)] at hk
        rw [hk]
        exact ⟨k, by ring⟩
      refine ⟨r * M', by nlinarith, hM_dvd, P₀', Q₀', ?_, ?_, ?_, hP'_ne, hdone'⟩
      · rw [Nat.div_div_eq_div_mul] at hPQ'
        exact hPQ'
      · rw [hPeq, hP1_eq, Finset.image_image]
        ext x
        simp only [Finset.mem_image, Function.comp_apply]
        constructor
        · rintro ⟨a, ha, rfl⟩; exact ⟨a, ha, mul_assoc r M' a⟩
        · rintro ⟨a, ha, rfl⟩; exact ⟨a, ha, (mul_assoc r M' a).symm⟩
      · rw [hQeq, hQ1_eq]
        ext x
        simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]
        constructor
        · rintro ⟨s₁, y, ⟨hs₁, hmy⟩, rfl⟩
          obtain ⟨s₂, q, ⟨hs₂, hq⟩, rfl⟩ := hmy
          refine ⟨s₁ + r * s₂, q, ⟨?_, hq⟩, ?_⟩
          · nlinarith
          · ring
        · rintro ⟨s, q, ⟨hs, hq⟩, rfl⟩
          refine ⟨s % r, s / r + M' * q, ⟨Nat.mod_lt s (by omega), ?_⟩, ?_⟩
          · refine ⟨s / r, q, ⟨?_, hq⟩, rfl⟩
            exact (Nat.div_lt_iff_lt_mul (by omega)).mpr (by simpa [mul_comm] using hs)
          · have hmod := Nat.mod_add_div s r
            linarith

private lemma exists_pow_two_between {M L : ℕ} (hM : 2 ≤ M) (hML : M ≤ 2 ^ L) :
    ∃ k ≤ L, M ≤ 2 ^ k ∧ 2 ^ k < 2 * M := by
  induction L with
  | zero => simp at hML; omega
  | succ L ih =>
    by_cases h : M ≤ 2 ^ L
    · obtain ⟨k, hkL, hk1, hk2⟩ := ih h
      exact ⟨k, by omega, hk1, hk2⟩
    · refine ⟨L + 1, le_rfl, hML, ?_⟩
      rw [pow_succ']
      omega

/-- Krasner–Ranulac dyadic theorem used in `Cap3Hardness`:
    if `IsIntervalFact n P₀ Q₀`, `1 ≤ n`, `1 ≤ L`, `n ≤ 2 * (2^L + 1)`, `1 ∉ P₀`,
    and `{2^0, ..., 2^L} ⊆ Q₀`, then either `P₀ = {0}, Q₀ = [n], 2^L + 1 ≤ n`
    or `P₀ = {0, 2^L + 1}, Q₀ = [2^L + 1], n = 2 * (2^L + 1)`. -/
theorem intervalFact_dyadic_Q0 {n L : ℕ} (hn : 1 ≤ n) (hL : 1 ≤ L)
    {P₀ Q₀ : Finset ℕ} (hPQ : IsIntervalFact n P₀ Q₀)
    (hns : n ≤ 2 * (2 ^ L + 1)) (h1 : 1 ∉ P₀)
    (hpow : ∀ k ≤ L, 2 ^ k ∈ Q₀) :
    (P₀ = {0} ∧ Q₀ = Finset.range n ∧ 2 ^ L + 1 ≤ n) ∨
    (P₀ = {0, 2 ^ L + 1} ∧ Q₀ = Finset.range (2 ^ L + 1) ∧ n = 2 * (2 ^ L + 1)) := by
  by_cases hP₀ : P₀ = {0}
  · refine Or.inl ⟨hP₀, hPQ.eq_trivial_of_left_singleton hn hP₀, ?_⟩
    have h2L : 2 ^ L ∈ Q₀ := hpow L le_rfl
    have hlt := hPQ.lt_of_mem_right hn h2L
    omega
  · right
    obtain ⟨M, hM, hdvd, P₀', Q₀', hPQ', hPeq, hQeq, hP'_ne, hcase⟩ :=
      intervalFact_leading_right_block hn hPQ hP₀ h1
    have hm_pos : 1 ≤ n / M := by
      obtain ⟨k, rfl⟩ := hdvd
      rcases k with _ | k
      · simp at hn
      · rw [Nat.mul_div_cancel_left (k + 1) (by omega)]; omega
    by_cases hQ'_eq : Q₀' = {0}
    · subst hQ'_eq
      have hP'_eq : P₀' = Finset.range (n / M) := hPQ'.eq_trivial_of_right_singleton hm_pos rfl
      have hm2 : 2 ≤ n / M := by
        by_contra hlt
        have hm1 : n / M = 1 := by omega
        rw [hm1] at hP'_eq
        exact hP'_ne (by simpa using hP'_eq)
      have hQ_range : Q₀ = Finset.range M := by
        rw [hQeq]
        ext x
        simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range,
          Finset.mem_singleton, Prod.exists]
        constructor
        · rintro ⟨s, q, ⟨hs, rfl⟩, rfl⟩
          simpa using hs
        · intro hx
          exact ⟨x, 0, ⟨hx, rfl⟩, by simp⟩
      have h2L_lt : 2 ^ L < M := by
        have := hpow L le_rfl
        rwa [hQ_range, Finset.mem_range] at this
      have hn_eq : n = M * (n / M) := (Nat.mul_div_cancel' hdvd).symm
      have hM_le : M ≤ 2 ^ L + 1 := by nlinarith
      have hM_eq : M = 2 ^ L + 1 := by omega
      have hm_eq : n / M = 2 := by nlinarith
      have hn_final : n = 2 * (2 ^ L + 1) := by nlinarith
      have hP_final : P₀ = {0, 2 ^ L + 1} := by
        rw [hPeq, hP'_eq, hm_eq, hM_eq]
        ext x
        simp only [Finset.mem_image, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨i, hi, rfl⟩
          rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp
        · rintro (rfl | rfl)
          · exact ⟨0, by omega, by ring⟩
          · exact ⟨1, by omega, by ring⟩
      refine ⟨hP_final, ?_, hn_final⟩
      rw [hQ_range, hM_eq]
    · exfalso
      have h1P' : 1 ∈ P₀' := by
        rcases hcase with h0 | h1P'
        · exact absurd h0 hQ'_eq
        · exact h1P'
      have hm2 : 2 ≤ n / M := by
        by_contra hlt
        have hm1 : n / M = 1 := by omega
        rw [hm1] at hPQ'
        exact hP'_ne hPQ'.of_one.1
      obtain ⟨r, hr, _, _, Q₀'', _, _, hQ'eq, _⟩ :=
        interval_factorization_step_left hm2 hPQ' h1P' hQ'_eq
      have hP'_card : 2 ≤ P₀'.card := by
        have h0 : 0 ∈ P₀' := hPQ'.zero_mem_left hm_pos
        have hsub : {0, 1} ⊆ P₀' := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have h2 : ({0, 1} : Finset ℕ).card = 2 := by decide
        rw [← h2]
        exact Finset.card_le_card hsub
      have hQ'_card : 2 ≤ Q₀'.card := by
        have h0 : 0 ∈ Q₀' := hPQ'.zero_mem_right hm_pos
        by_contra hlt
        apply hQ'_eq
        have hle1 : Q₀'.card ≤ 1 := by omega
        obtain ⟨q, hq⟩ := Finset.card_eq_one.mp (le_antisymm hle1 (Finset.card_pos.mpr ⟨0, h0⟩))
        rw [hq] at h0
        simp only [Finset.mem_singleton] at h0
        rw [hq, h0]
      have hm_ge4 : 4 ≤ n / M := by
        rw [← hPQ'.card_mul]
        nlinarith
      have hn_ge : 4 * M ≤ n := by
        have hn_eq : n = M * (n / M) := (Nat.mul_div_cancel' hdvd).symm
        nlinarith
      have hML : M ≤ 2 ^ L := by
        rcases (by omega : L = 1 ∨ 2 ≤ L) with rfl | hL2
        · omega
        · have hpow_split : 2 ^ L = 2 * 2 ^ (L - 1) := by
            conv_lhs => rw [show L = (L - 1) + 1 by omega, pow_succ']
          have h4M : 4 * M ≤ 4 * 2 ^ (L - 1) + 2 := by omega
          have hM_le : M ≤ 2 ^ (L - 1) := by omega
          have h2_le : 2 ^ (L - 1) ≤ 2 ^ L := Nat.pow_le_pow_right (by omega) (by omega)
          omega
      obtain ⟨k, hkL, hk1, hk2⟩ := exists_pow_two_between hM hML
      have hk_mem : 2 ^ k ∈ Q₀ := hpow k hkL
      rw [hQeq, Finset.mem_image] at hk_mem
      obtain ⟨⟨s, q'⟩, hsq, heq⟩ := hk_mem
      rw [Finset.mem_product, Finset.mem_range] at hsq
      have hq1 : q' = 1 := by nlinarith
      subst hq1
      have h1Q' : 1 ∈ Q₀' := hsq.2
      rw [hQ'eq, Finset.mem_image] at h1Q'
      obtain ⟨q'', _, hmul⟩ := h1Q'
      have : r ≤ r * q'' := by
        rcases q'' with _ | q''
        · simp at hmul
        · nlinarith
      omega

/-! ## Section 3: Computable Enumerator and Cubic Bound -/

def stepLeftList (r : ℕ) (p : List ℕ × List ℕ) : List ℕ × List ℕ :=
  ((List.range r).flatMap (fun s => p.1.map (fun i => s + r * i)), p.2.map (fun j => r * j))

def stepRightList (r : ℕ) (p : List ℕ × List ℕ) : List ℕ × List ℕ :=
  (p.1.map (fun i => r * i), (List.range r).flatMap (fun s => p.2.map (fun j => s + r * j)))

def allIntervalFactsList : ℕ → List (List ℕ × List ℕ)
  | 0 => []
  | 1 => [([0], [0])]
  | n + 2 =>
      let triv : List (List ℕ × List ℕ) := [([0], List.range (n + 2)), (List.range (n + 2), [0])]
      let sub := (List.range (n + 2)).flatMap fun r =>
        if 2 ≤ r ∧ r < n + 2 ∧ (n + 2) % r = 0 then
          let subList := allIntervalFactsList ((n + 2) / r)
          subList.map (stepLeftList r) ++ subList.map (stepRightList r)
        else []
      triv ++ sub
termination_by n => n
decreasing_by
  exact Nat.div_lt_self (by omega) (by omega)

def allIntervalFacts (n : ℕ) : List (Finset ℕ × Finset ℕ) :=
  (allIntervalFactsList n).map fun p => (p.1.toFinset, p.2.toFinset)

private lemma stepLeftList_toFinset (r : ℕ) (p : List ℕ × List ℕ) :
    ((stepLeftList r p).1.toFinset, (stepLeftList r p).2.toFinset) =
      ((Finset.range r ×ˢ p.1.toFinset).image fun q => q.1 + r * q.2,
       p.2.toFinset.image fun j => r * j) := by
  ext x
  · simp only [stepLeftList, List.mem_toFinset, List.mem_flatMap, List.mem_range, List.mem_map,
      Finset.mem_image, Finset.mem_product, Prod.exists]
    constructor
    · rintro ⟨s, hs, i, hi, rfl⟩
      exact ⟨s, i, ⟨Finset.mem_range.mpr hs, hi⟩, rfl⟩
    · rintro ⟨s, i, ⟨hs, hi⟩, rfl⟩
      exact ⟨s, Finset.mem_range.mp hs, i, hi, rfl⟩
  · simp [stepLeftList]

private lemma stepRightList_toFinset (r : ℕ) (p : List ℕ × List ℕ) :
    ((stepRightList r p).1.toFinset, (stepRightList r p).2.toFinset) =
      (p.1.toFinset.image fun i => r * i,
       (Finset.range r ×ˢ p.2.toFinset).image fun q => q.1 + r * q.2) := by
  ext x
  · simp [stepRightList]
  · simp only [stepRightList, List.mem_toFinset, List.mem_flatMap, List.mem_range, List.mem_map,
      Finset.mem_image, Finset.mem_product, Prod.exists]
    constructor
    · rintro ⟨s, hs, i, hi, rfl⟩
      exact ⟨s, i, ⟨Finset.mem_range.mpr hs, hi⟩, rfl⟩
    · rintro ⟨s, i, ⟨hs, hi⟩, rfl⟩
      exact ⟨s, Finset.mem_range.mp hs, i, hi, rfl⟩

private lemma nodup_flatMap_shift {r : ℕ} (hr : 1 ≤ r) {L : List ℕ} (hL : L.Nodup) :
    ((List.range r).flatMap fun s => L.map fun i => s + r * i).Nodup := by
  rw [List.nodup_flatMap]
  refine ⟨fun s _ => hL.map (fun a b hab => Nat.eq_of_mul_eq_mul_left hr (by omega)), ?_⟩
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij x hx₁ hx₂
  simp only [List.length_range] at hi hj
  simp only [List.getElem_range, List.mem_map] at hx₁ hx₂
  obtain ⟨i₁, _, rfl⟩ := hx₁
  obtain ⟨i₂, _, heq⟩ := hx₂
  have hm1 : (i + r * i₁) % r = i := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have hm2 : (j + r * i₂) % r = j := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]
  have heqi : i = j := hm1.symm.trans ((congrArg (· % r) heq.symm).trans hm2)
  omega

theorem mem_allIntervalFactsList_sound {n : ℕ} (hn : 1 ≤ n) {I J : List ℕ}
    (hmem : (I, J) ∈ allIntervalFactsList n) :
    I.Nodup ∧ J.Nodup ∧ IsIntervalFact n I.toFinset J.toFinset := by
  induction n using Nat.strong_induction_on generalizing I J with
  | ind n ih =>
    rcases n with _ | _ | n
    · omega
    · simp only [show (0 + 1 : ℕ) = 1 from rfl, allIntervalFactsList,
        List.mem_singleton, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩
      refine ⟨by decide, by decide, ?_⟩
      simp [IsIntervalFact]
    · rw [show n + 1 + 1 = n + 2 from rfl] at hn ⊢
      rw [allIntervalFactsList] at hmem
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
        List.mem_flatMap] at hmem
      rcases hmem with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨r, _, hsub⟩
      · refine ⟨by decide, List.nodup_range, ?_⟩
        rw [List.toFinset_range]
        simpa using IsIntervalFact.trivial_left (n + 2)
      · refine ⟨List.nodup_range, by decide, ?_⟩
        rw [List.toFinset_range]
        simpa using IsIntervalFact.trivial_right (n + 2)
      · split_ifs at hsub with hr
        · rcases hr with ⟨hr2, hr_lt, hmod⟩
          have hdvd : r ∣ n + 2 := Nat.dvd_of_mod_eq_zero hmod
          have hm_lt : (n + 2) / r < n + 2 := Nat.div_lt_self (by omega) (by omega)
          have hm_pos : 1 ≤ (n + 2) / r := by
            obtain ⟨k, hk⟩ := hdvd
            rcases k with _ | k
            · simp at hk
            · rw [hk, Nat.mul_div_cancel_left (k + 1) (by omega)]; omega
          simp only [List.mem_append, List.mem_map] at hsub
          rcases hsub with ⟨⟨I', J'⟩, hp, hpeq⟩ | ⟨⟨I', J'⟩, hp, hpeq⟩
          · obtain ⟨hI'n, hJ'n, hIJ'⟩ := ih ((n + 2) / r) hm_lt hm_pos hp
            have hIeq : I = (stepLeftList r (I', J')).1 := by rw [hpeq]
            have hJeq : J = (stepLeftList r (I', J')).2 := by rw [hpeq]
            rw [hIeq, hJeq]
            refine ⟨nodup_flatMap_shift (by omega) hI'n,
              hJ'n.map (fun a b hab => Nat.eq_of_mul_eq_mul_left (by omega) hab), ?_⟩
            have hfin := stepLeftList_toFinset r (I', J')
            have h1 := congrArg Prod.fst hfin
            have h2 := congrArg Prod.snd hfin
            dsimp [stepLeftList] at h1 h2 ⊢
            rw [h1, h2]
            have hmul : r * ((n + 2) / r) = n + 2 := Nat.mul_div_cancel' hdvd
            simpa [hmul] using hIJ'.of_stepLeft (by omega : 1 ≤ r)
          · obtain ⟨hI'n, hJ'n, hIJ'⟩ := ih ((n + 2) / r) hm_lt hm_pos hp
            have hIeq : I = (stepRightList r (I', J')).1 := by rw [hpeq]
            have hJeq : J = (stepRightList r (I', J')).2 := by rw [hpeq]
            rw [hIeq, hJeq]
            refine ⟨hI'n.map (fun a b hab => Nat.eq_of_mul_eq_mul_left (by omega) hab),
              nodup_flatMap_shift (by omega) hJ'n, ?_⟩
            have hfin := stepRightList_toFinset r (I', J')
            have h1 := congrArg Prod.fst hfin
            have h2 := congrArg Prod.snd hfin
            dsimp [stepRightList] at h1 h2 ⊢
            rw [h1, h2]
            have hmul : r * ((n + 2) / r) = n + 2 := Nat.mul_div_cancel' hdvd
            simpa [hmul] using hIJ'.of_stepRight (by omega : 1 ≤ r)
        · simp at hsub

theorem mem_allIntervalFactsList_complete {n : ℕ} (hn : 1 ≤ n) {I J : Finset ℕ}
    (hIJ : IsIntervalFact n I J) :
    ∃ p ∈ allIntervalFactsList n, p.1.toFinset = I ∧ p.2.toFinset = J := by
  induction n using Nat.strong_induction_on generalizing I J with
  | ind n ih =>
    rcases n with _ | _ | n
    · omega
    · obtain ⟨rfl, rfl⟩ := hIJ.of_one
      exact ⟨([0], [0]), by simp [allIntervalFactsList], by simp, by simp⟩
    · rw [show n + 1 + 1 = n + 2 from rfl] at hn hIJ ⊢
      by_cases hI : I = {0}
      · have hJ := hIJ.eq_trivial_of_left_singleton hn hI
        subst hI hJ
        refine ⟨([0], List.range (n + 2)), ?_, by simp, by simp [List.toFinset_range]⟩
        rw [allIntervalFactsList]
        simp
      · by_cases hJ : J = {0}
        · have hI := hIJ.eq_trivial_of_right_singleton hn hJ
          subst hI hJ
          refine ⟨(List.range (n + 2), [0]), ?_, by simp [List.toFinset_range], by simp⟩
          rw [allIntervalFactsList]
          simp
        · obtain ⟨r, hr2, hdvd, I', J', hIJ', hcase⟩ :=
            interval_factorization_step (by omega : 2 ≤ n + 2) hIJ hI hJ
          have hm_pos : 1 ≤ (n + 2) / r := by
            obtain ⟨k, hk⟩ := hdvd
            rcases k with _ | k
            · simp at hk
            · rw [hk, Nat.mul_div_cancel_left (k + 1) (by omega)]; omega
          have hr_lt : r < n + 2 := by
            rcases hcase with ⟨_, _, hJeq⟩ | ⟨_, hIeq, _⟩
            · have hJ'_ne : J' ≠ {0} := by
                intro h0; apply hJ; rw [hJeq, h0]; ext x; simp
              have h0J' : 0 ∈ J' := hIJ'.zero_mem_right hm_pos
              obtain ⟨j', hj', hj'0⟩ : ∃ j' ∈ J', j' ≠ 0 := by
                by_contra hno
                apply hJ'_ne
                ext x
                simp only [Finset.mem_singleton]
                exact ⟨fun hx => by by_contra hx0; exact hno ⟨x, hx, hx0⟩, fun hx => hx ▸ h0J'⟩
              have hmemJ : r * j' ∈ J := by
                rw [hJeq]; exact Finset.mem_image_of_mem _ hj'
              have hlt := hIJ.lt_of_mem_right hn hmemJ
              have : r ≤ r * j' := by
                rcases j' with _ | j'
                · exact absurd rfl hj'0
                · nlinarith
              omega
            · have hI'_ne : I' ≠ {0} := by
                intro h0; apply hI; rw [hIeq, h0]; ext x; simp
              have h0I' : 0 ∈ I' := hIJ'.zero_mem_left hm_pos
              obtain ⟨i', hi', hi'0⟩ : ∃ i' ∈ I', i' ≠ 0 := by
                by_contra hno
                apply hI'_ne
                ext x
                simp only [Finset.mem_singleton]
                exact ⟨fun hx => by by_contra hx0; exact hno ⟨x, hx, hx0⟩, fun hx => hx ▸ h0I'⟩
              have hmemI : r * i' ∈ I := by
                rw [hIeq]; exact Finset.mem_image_of_mem _ hi'
              have hlt := hIJ.lt_of_mem_left hn hmemI
              have : r ≤ r * i' := by
                rcases i' with _ | i'
                · exact absurd rfl hi'0
                · nlinarith
              omega
          have hm_lt : (n + 2) / r < n + 2 := Nat.div_lt_self (by omega) (by omega)
          obtain ⟨⟨p1, p2⟩, hp_mem, hp1, hp2⟩ := ih ((n + 2) / r) hm_lt hm_pos hIJ'
          have hcond : 2 ≤ r ∧ r < n + 2 ∧ (n + 2) % r = 0 :=
            ⟨hr2, hr_lt, Nat.mod_eq_zero_of_dvd hdvd⟩
          rcases hcase with ⟨_, hIeq, hJeq⟩ | ⟨_, hIeq, hJeq⟩
          · refine ⟨stepLeftList r (p1, p2), ?_, ?_, ?_⟩
            · rw [allIntervalFactsList]
              simp only [List.mem_append, List.mem_flatMap, List.mem_range]
              right
              refine ⟨r, hr_lt, ?_⟩
              rw [ite_eq_left hcond]
              exact List.mem_append_left _ (List.mem_map_of_mem hp_mem)
            · have hfin := congrArg Prod.fst (stepLeftList_toFinset r (p1, p2))
              dsimp at hfin
              rw [hfin, hp1, ← hIeq]
            · have hfin := congrArg Prod.snd (stepLeftList_toFinset r (p1, p2))
              dsimp at hfin
              rw [hfin, hp2, ← hJeq]
          · refine ⟨stepRightList r (p1, p2), ?_, ?_, ?_⟩
            · rw [allIntervalFactsList]
              simp only [List.mem_append, List.mem_flatMap, List.mem_range]
              right
              refine ⟨r, hr_lt, ?_⟩
              rw [ite_eq_left hcond]
              exact List.mem_append_right _ (List.mem_map_of_mem hp_mem)
            · have hfin := congrArg Prod.fst (stepRightList_toFinset r (p1, p2))
              dsimp at hfin
              rw [hfin, hp1, ← hIeq]
            · have hfin := congrArg Prod.snd (stepRightList_toFinset r (p1, p2))
              dsimp at hfin
              rw [hfin, hp2, ← hJeq]

theorem mem_allIntervalFacts_iff {n : ℕ} (hn : 1 ≤ n) (I J : Finset ℕ) :
    (I, J) ∈ allIntervalFacts n ↔ IsIntervalFact n I J := by
  simp only [allIntervalFacts, List.mem_map, Prod.exists]
  constructor
  · rintro ⟨a, b, hmem, heq⟩
    have h1 : a.toFinset = I := congrArg Prod.fst heq
    have h2 : b.toFinset = J := congrArg Prod.snd heq
    rw [← h1, ← h2]
    exact (mem_allIntervalFactsList_sound hn hmem).2.2
  · intro hIJ
    obtain ⟨⟨a, b⟩, hmem, ha, hb⟩ := mem_allIntervalFactsList_complete hn hIJ
    exact ⟨a, b, hmem, Prod.ext ha hb⟩

private lemma list_sum_map_range (m : ℕ) (f : ℕ → ℕ) :
    ((List.range m).map f).sum = ∑ r ∈ Finset.range m, f r := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

private lemma rat_telescoping_sub (n : ℕ) (hn : 2 ≤ n) :
    ∑ r ∈ Finset.Ico 2 n, ((1 : ℚ) / ((r : ℚ) - 1) - 1 / (r : ℚ)) =
      1 - 1 / ((n : ℚ) - 1) := by
  induction n with
  | zero => omega
  | succ m ih =>
    rcases le_or_gt m 1 with hm1 | hm2
    · have : m = 1 := by omega
      subst this
      norm_num
    · rw [Finset.sum_Ico_succ_top (by omega), ih (by omega)]
      push_cast
      ring

private lemma rat_telescoping_inv (n : ℕ) (hn : 2 ≤ n) :
    ∑ r ∈ Finset.Ico 2 n, ((1 : ℚ) / ((r : ℚ) - 1) - 1 / (r : ℚ)) ≤ 1 := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · simp
  · rw [rat_telescoping_sub n hn]
    have hm1 : (1 : ℚ) < (n : ℚ) := by exact_mod_cast (by omega : 1 < n)
    have hpos : (0 : ℚ) ≤ 1 / ((n : ℚ) - 1) := by positivity
    linarith

theorem allIntervalFactsList_length_le (n : ℕ) :
    (allIntervalFactsList n).length ≤ n ^ 3 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | n
    · simp [allIntervalFactsList]
    · simp [allIntervalFactsList]
    · set m := n + 2
      have hm2 : 2 ≤ m := by omega
      have hlen : (allIntervalFactsList m).length =
          2 + ∑ r ∈ Finset.range m,
            if 2 ≤ r ∧ r < m ∧ m % r = 0 then 2 * (allIntervalFactsList (m / r)).length else 0 := by
        rw [show m = n + 2 from rfl, allIntervalFactsList]
        rw [List.length_append, List.length_flatMap, list_sum_map_range]
        congr 1
        refine Finset.sum_congr rfl fun r _ => ?_
        split_ifs <;> simp [two_mul]
      have hq : ((allIntervalFactsList m).length : ℚ) ≤ (m : ℚ) ^ 3 := by
        rw [hlen]
        push_cast
        have hsum_le : ∑ r ∈ Finset.range m,
            (if 2 ≤ r ∧ r < m ∧ m % r = 0 then
              2 * ((allIntervalFactsList (m / r)).length : ℚ) else 0) ≤
            ∑ r ∈ Finset.Ico 2 m, 2 * ((m : ℚ) ^ 3 * (1 / (r : ℚ) ^ 3)) := by
          have hsplit : Finset.range m = Finset.range 2 ∪ Finset.Ico 2 m := by
            ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
          rw [hsplit, Finset.sum_union (by
            rw [Finset.disjoint_left]
            intro x hx1 hx2
            simp only [Finset.mem_range, Finset.mem_Ico] at hx1 hx2
            omega)]
          have hzero : ∑ r ∈ Finset.range 2,
              (if 2 ≤ r ∧ r < m ∧ m % r = 0 then
                2 * ((allIntervalFactsList (m / r)).length : ℚ) else 0) = 0 := by
            refine Finset.sum_eq_zero fun r hr => ?_
            rw [Finset.mem_range] at hr
            rw [ite_eq_right (by omega)]
          rw [hzero, zero_add]
          refine Finset.sum_le_sum fun r hr => ?_
          rw [Finset.mem_Ico] at hr
          split_ifs with hc
          · have hih := ih (m / r) (Nat.div_lt_self (by omega) (by omega))
            have hih_q : ((allIntervalFactsList (m / r)).length : ℚ) ≤ ((m / r : ℕ) : ℚ) ^ 3 := by
              exact_mod_cast hih
            have hdvd : r ∣ m := Nat.dvd_of_mod_eq_zero hc.2.2
            have hr_ne : (r : ℚ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
            have hdiv_q : ((m / r : ℕ) : ℚ) = (m : ℚ) / (r : ℚ) := by
              rw [eq_div_iff hr_ne]
              exact_mod_cast Nat.div_mul_cancel hdvd
            rw [hdiv_q] at hih_q
            have hcube : ((m : ℚ) / (r : ℚ)) ^ 3 = (m : ℚ) ^ 3 * (1 / (r : ℚ) ^ 3) := by ring
            linarith
          · have hm_nonneg : (0 : ℚ) ≤ (m : ℚ) ^ 3 := by positivity
            have hr_nonneg : (0 : ℚ) ≤ (1 : ℚ) / (r : ℚ) ^ 3 := by positivity
            nlinarith
        have hinv_le : ∑ r ∈ Finset.Ico 2 m, (1 : ℚ) / (r : ℚ) ^ 3 ≤
            ∑ r ∈ Finset.Ico 2 m, (1 / 4 : ℚ) * (1 / ((r : ℚ) - 1) - 1 / (r : ℚ)) := by
          refine Finset.sum_le_sum fun r hr => ?_
          rw [Finset.mem_Ico] at hr
          have hr1 : (0 : ℚ) < (r : ℚ) - 1 := by
            have : (2 : ℚ) ≤ (r : ℚ) := by exact_mod_cast hr.1
            linarith
          have hr0 : (0 : ℚ) < (r : ℚ) := by linarith
          have hr0' : (r : ℚ) ≠ 0 := hr0.ne'
          have hr1' : (r : ℚ) - 1 ≠ 0 := hr1.ne'
          have hr3 : (r : ℚ) ^ 3 ≠ 0 := pow_ne_zero 3 hr0'
          have hdiff : (1 / 4 : ℚ) * (1 / ((r : ℚ) - 1) - 1 / (r : ℚ)) - 1 / (r : ℚ) ^ 3 =
              ((r : ℚ) - 2) ^ 2 / (4 * ((r : ℚ) - 1) * (r : ℚ) ^ 3) := by
            field_simp [hr1', hr0', hr3]
            ring
          have hnonneg : 0 ≤ ((r : ℚ) - 2) ^ 2 / (4 * ((r : ℚ) - 1) * (r : ℚ) ^ 3) := by
            positivity
          linarith
        have htel := rat_telescoping_inv m hm2
        have hm8 : (8 : ℚ) ≤ (m : ℚ) ^ 3 := by
          have hm_q : (2 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm2
          have hm4 : (4 : ℚ) ≤ (m : ℚ) ^ 2 := by nlinarith
          nlinarith
        have hfactor : ∑ r ∈ Finset.Ico 2 m, 2 * ((m : ℚ) ^ 3 * (1 / (r : ℚ) ^ 3)) =
            2 * (m : ℚ) ^ 3 * ∑ r ∈ Finset.Ico 2 m, (1 : ℚ) / (r : ℚ) ^ 3 := by
          rw [← Finset.mul_sum, ← Finset.mul_sum]
          ring
        have hsum_inv : ∑ r ∈ Finset.Ico 2 m, (1 : ℚ) / (r : ℚ) ^ 3 ≤ 1 / 4 := by
          have hmul_sum : ∑ r ∈ Finset.Ico 2 m, (1 / 4 : ℚ) * (1 / ((r : ℚ) - 1) - 1 / (r : ℚ)) =
              (1 / 4 : ℚ) * ∑ r ∈ Finset.Ico 2 m, (1 / ((r : ℚ) - 1) - 1 / (r : ℚ)) := by
            rw [← Finset.mul_sum]
          linarith
        rw [hfactor] at hsum_le
        have h2m : 2 * (m : ℚ) ^ 3 * (∑ r ∈ Finset.Ico 2 m, (1 : ℚ) / (r : ℚ) ^ 3) ≤
            (m : ℚ) ^ 3 / 2 := by nlinarith
        linarith
      exact_mod_cast hq

theorem allIntervalFacts_length_le (n : ℕ) :
    (allIntervalFacts n).length ≤ n ^ 3 := by
  simpa [allIntervalFacts, List.length_map] using allIntervalFactsList_length_le n

/-! ## Section 4: Lifted Complements and Residue Congruence -/

/-- `Y` is a lifted complement of `P₀` modulo `n` if `P₀.card * Y.card = n` and
    `p + y` is injective modulo `n` on `P₀ × Y`. -/
def IsLiftedComplement (n : ℕ) (P₀ Y : Finset ℕ) : Prop :=
  P₀.card * Y.card = n ∧
  ∀ y₁ ∈ Y, ∀ p₁ ∈ P₀, ∀ y₂ ∈ Y, ∀ p₂ ∈ P₀,
    (y₁ + p₁) % n = (y₂ + p₂) % n → y₁ = y₂ ∧ p₁ = p₂

theorem IsLiftedComplement.of_isIntervalFact {n : ℕ} (_ : 1 ≤ n) {P₀ Q₀ : Finset ℕ}
    (hPQ : IsIntervalFact n P₀ Q₀) : IsLiftedComplement n P₀ Q₀ := by
  refine ⟨hPQ.card_mul, fun q₁ hq₁ p₁ hp₁ q₂ hq₂ p₂ hp₂ heq => ?_⟩
  have h1 := hPQ.sum_lt hp₁ hq₁
  have h2 := hPQ.sum_lt hp₂ hq₂
  rw [add_comm q₁ p₁, add_comm q₂ p₂, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at heq
  obtain ⟨rfl, rfl⟩ := hPQ.unique_sum hp₁ hq₁ hp₂ hq₂ heq
  exact ⟨rfl, rfl⟩

theorem IsLiftedComplement.existsUnique_add_mod {n : ℕ} (hn : 1 ≤ n) {P₀ Y : Finset ℕ}
    (hY : IsLiftedComplement n P₀ Y) :
    ∀ r < n, ∃! q : ℕ × ℕ, q.1 ∈ Y ∧ q.2 ∈ P₀ ∧ (q.1 + q.2) % n = r := by
  have hinj : Set.InjOn (fun q : ℕ × ℕ => (q.1 + q.2) % n) (Y ×ˢ P₀ : Finset (ℕ × ℕ)) := by
    rintro ⟨y₁, p₁⟩ h1 ⟨y₂, p₂⟩ h2 heq
    rw [Finset.mem_coe, Finset.mem_product] at h1 h2
    obtain ⟨hy, hp⟩ := hY.2 y₁ h1.1 p₁ h1.2 y₂ h2.1 p₂ h2.2 heq
    exact Prod.ext hy hp
  have himg_sub : (Y ×ˢ P₀).image (fun q : ℕ × ℕ => (q.1 + q.2) % n) ⊆ Finset.range n := by
    intro r hr
    rw [Finset.mem_image] at hr
    obtain ⟨_, _, rfl⟩ := hr
    exact Finset.mem_range.mpr (Nat.mod_lt _ (by omega))
  have himg_eq : (Y ×ˢ P₀).image (fun q : ℕ × ℕ => (q.1 + q.2) % n) = Finset.range n := by
    apply Finset.eq_of_subset_of_card_le himg_sub
    rw [Finset.card_image_of_injOn hinj, Finset.card_product, Finset.card_range,
      mul_comm, hY.1]
  intro r hr
  have hr_mem : r ∈ (Y ×ˢ P₀).image (fun q : ℕ × ℕ => (q.1 + q.2) % n) :=
    himg_eq.symm ▸ Finset.mem_range.mpr hr
  rw [Finset.mem_image] at hr_mem
  obtain ⟨q, hq_prod, hq_mod⟩ := hr_mem
  rw [Finset.mem_product] at hq_prod
  refine ⟨q, ⟨hq_prod.1, hq_prod.2, hq_mod⟩, ?_⟩
  rintro q' ⟨hq'1, hq'2, hq'mod⟩
  exact hinj (Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨hq'1, hq'2⟩))
    (Finset.mem_coe.mpr (Finset.mem_product.mpr hq_prod)) (hq'mod.trans hq_mod.symm)

theorem IsLiftedComplement.mod_inj_right {n : ℕ} (hn : 1 ≤ n) {P₀ Y : Finset ℕ}
    (hY : IsLiftedComplement n P₀ Y) {y₁ y₂ : ℕ} (hy₁ : y₁ ∈ Y) (hy₂ : y₂ ∈ Y)
    (heq : y₁ % n = y₂ % n) : y₁ = y₂ := by
  have hPne : P₀.Nonempty := by
    rw [← Finset.card_pos]
    by_contra h0
    have hPc : P₀.card = 0 := by omega
    have hmul := hY.1
    rw [hPc, zero_mul] at hmul
    omega
  obtain ⟨p₀, hp₀⟩ := hPne
  have heq' : (y₁ + p₀) % n = (y₂ + p₀) % n := by
    rw [Nat.add_mod, heq, ← Nat.add_mod]
  exact (hY.2 y₁ hy₁ p₀ hp₀ y₂ hy₂ p₀ hp₀ heq').1

theorem IsLiftedComplement.lift_mod_congr {n : ℕ} (hn : 1 ≤ n) {P₀ Y : Finset ℕ}
    (hY : IsLiftedComplement n P₀ Y) (f : ℕ → ℕ) (hf : ∀ y ∈ Y, f y % n = y % n) :
    IsLiftedComplement n P₀ (Y.image f) := by
  have hinj : Set.InjOn f Y := by
    intro y₁ hy₁ y₂ hy₂ heq
    exact hY.mod_inj_right hn hy₁ hy₂ ((hf y₁ hy₁).symm.trans ((congrArg (· % n) heq).trans (hf y₂ hy₂)))
  refine ⟨by rw [Finset.card_image_of_injOn hinj, hY.1], ?_⟩
  intro z₁ hz₁ p₁ hp₁ z₂ hz₂ p₂ hp₂ heq
  rw [Finset.mem_image] at hz₁ hz₂
  obtain ⟨y₁, hy₁, rfl⟩ := hz₁
  obtain ⟨y₂, hy₂, rfl⟩ := hz₂
  have heq' : (y₁ + p₁) % n = (y₂ + p₂) % n := by
    have h1 : (f y₁ + p₁) % n = (y₁ + p₁) % n := by rw [Nat.add_mod, hf y₁ hy₁, ← Nat.add_mod]
    have h2 : (f y₂ + p₂) % n = (y₂ + p₂) % n := by rw [Nat.add_mod, hf y₂ hy₂, ← Nat.add_mod]
    exact h1.symm.trans (heq.trans h2)
  obtain ⟨rfl, rfl⟩ := hY.2 y₁ hy₁ p₁ hp₁ y₂ hy₂ p₂ hp₂ heq'
  exact ⟨rfl, rfl⟩

private def resSumB (n r B : ℕ) (F : ℤ[X]) : ℤ :=
  ∑ t ∈ Finset.range B, F.coeff (r + t * n)

private lemma resSumB_add (n r B : ℕ) (F G : ℤ[X]) :
    resSumB n r B (F + G) = resSumB n r B F + resSumB n r B G := by
  simp [resSumB, Finset.sum_add_distrib]

private lemma resSumB_X_pow_mul_X_pow_sub_one {n r B k : ℕ} (hn : 1 ≤ n) (hr : r < n)
    (hB : k + n < B * n) :
    resSumB n r B ((X : ℤ[X]) ^ k * (X ^ n - 1)) = 0 := by
  have hmul : (X : ℤ[X]) ^ k * (X ^ n - 1) = X ^ (k + n) - X ^ k := by
    rw [mul_sub, mul_one, pow_add]
  rw [hmul, resSumB]
  simp only [coeff_sub, coeff_X_pow, Finset.sum_sub_distrib]
  have h1 : (∑ t ∈ Finset.range B, if r + t * n = k + n then (1 : ℤ) else 0) =
      if k % n = r then 1 else 0 := by
    by_cases hkr : k % n = r
    · rw [ite_eq_left hkr]
      have hdiv_lt : k / n + 1 < B := by
        have hmod := Nat.div_add_mod k n
        nlinarith
      rw [Finset.sum_eq_single (k / n + 1)]
      · rw [ite_eq_left]; have hmod := Nat.div_add_mod k n; linarith
      · intro t _ hne
        rw [ite_eq_right]
        intro heq
        have ht_eq : (r + t * n) / n = (k + n) / n := congrArg (· / n) heq
        rw [Nat.add_mul_div_right r t (by omega), Nat.div_eq_of_lt hr, zero_add,
          Nat.add_div_right k (by omega)] at ht_eq
        exact hne ht_eq
      · intro hnot; exact absurd (Finset.mem_range.mpr hdiv_lt) hnot
    · rw [ite_eq_right hkr]
      refine Finset.sum_eq_zero fun t _ => ?_
      rw [ite_eq_right]
      intro heq
      have hmod_eq : (r + t * n) % n = (k + n) % n := congrArg (· % n) heq
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr, Nat.add_mod_right] at hmod_eq
      exact hkr hmod_eq.symm
  have h2 : (∑ t ∈ Finset.range B, if r + t * n = k then (1 : ℤ) else 0) =
      if k % n = r then 1 else 0 := by
    by_cases hkr : k % n = r
    · rw [ite_eq_left hkr]
      have hdiv_lt : k / n < B := by
        have hmod := Nat.div_add_mod k n
        nlinarith
      rw [Finset.sum_eq_single (k / n)]
      · rw [ite_eq_left]; have hmod := Nat.div_add_mod k n; linarith
      · intro t _ hne
        rw [ite_eq_right]
        intro heq
        have ht_eq : (r + t * n) / n = k / n := congrArg (· / n) heq
        rw [Nat.add_mul_div_right r t (by omega), Nat.div_eq_of_lt hr, zero_add] at ht_eq
        exact hne ht_eq
      · intro hnot; exact absurd (Finset.mem_range.mpr hdiv_lt) hnot
    · rw [ite_eq_right hkr]
      refine Finset.sum_eq_zero fun t _ => ?_
      rw [ite_eq_right]
      intro heq
      have hmod_eq : (r + t * n) % n = k % n := congrArg (· % n) heq
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr] at hmod_eq
      exact hkr hmod_eq.symm
  rw [h1, h2, sub_self]

private lemma resSumB_range {n r B : ℕ} (hr : r < n) (hB : 1 ≤ B) :
    resSumB n r B ((Finset.range n).sum fun t => (X : ℤ[X]) ^ t) = 1 := by
  rw [resSumB]
  simp_rw [coeff_finset_sum_X_pow, Finset.mem_range]
  rw [Finset.sum_eq_single 0]
  · simp [hr]
  · intro t _ hne
    have hge : n ≤ r + t * n := by
      rcases t with _ | t
      · exact absurd rfl hne
      · nlinarith
    simp [not_lt.mpr hge]
  · intro hnot; exact absurd (Finset.mem_range.mpr hB) hnot

private lemma rowPoly_implies_liftedComplement {n : ℕ} (hn : 1 ≤ n) {P₀ Q₀ Y P₁ : Finset ℕ}
    (hPQ : IsIntervalFact n P₀ Q₀)
    (heq : (1 + (P₁.sum fun k => (X : ℤ[X]) ^ k) * (X - 1)) *
      (Q₀.sum fun q => (X : ℤ[X]) ^ q) = (Y.sum fun y => (X : ℤ[X]) ^ y)) :
    IsLiftedComplement n P₀ Y ∧
    (P₀.sum fun p => (X : ℤ[X]) ^ p) * (Y.sum fun y => (X : ℤ[X]) ^ y) =
      ((Finset.range n).sum fun t => (X : ℤ[X]) ^ t) +
        (P₁.sum fun k => (X : ℤ[X]) ^ k) * (X ^ n - 1) := by
  let P0p : ℤ[X] := P₀.sum fun p => X ^ p
  let Q0p : ℤ[X] := Q₀.sum fun q => X ^ q
  let Yp : ℤ[X] := Y.sum fun y => X ^ y
  let P1p : ℤ[X] := P₁.sum fun k => X ^ k
  let Np : ℤ[X] := (Finset.range n).sum fun t => X ^ t
  have hNp_mul : Np * (X - 1) = X ^ n - 1 := geom_sum_mul (X : ℤ[X]) n
  have hP0Q0 : P0p * Q0p = Np := hPQ
  have hmul : P0p * Yp = Np + P1p * (X ^ n - 1) := by
    have h1 := congrArg (P0p * ·) heq
    dsimp [P0p, Q0p, Yp, P1p] at h1 ⊢
    calc
      P0p * Yp = P0p * ((1 + P1p * (X - 1)) * Q0p) := h1.symm
      _ = P0p * Q0p + P1p * ((P0p * Q0p) * (X - 1)) := by ring
      _ = Np + P1p * (Np * (X - 1)) := by rw [hP0Q0]
      _ = Np + P1p * (X ^ n - 1) := by rw [hNp_mul]
  have hcard : P₀.card * Y.card = n := by
    have hev := congrArg (Polynomial.eval (1 : ℤ)) hmul
    simp only [P0p, Yp, Np, eval_mul, eval_add, eval_sub, eval_pow, eval_X, eval_one,
      eval_finsetSum, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one,
      Finset.card_range, sub_self, mul_zero, add_zero] at hev
    exact_mod_cast hev
  let B : ℕ := P₀.sup id + Y.sup id + P₁.sup id + n + 2
  have hB1 : 1 ≤ B := by omega
  have hBn : B ≤ B * n := Nat.le_mul_of_pos_right B (by omega)
  have hres_eq : ∀ r < n, ((P₀ ×ˢ Y).filter fun q : ℕ × ℕ => (q.1 + q.2) % n = r).card = 1 := by
    intro r hr
    have hL : resSumB n r B (P0p * Yp) =
        (((P₀ ×ˢ Y).filter fun q : ℕ × ℕ => (q.1 + q.2) % n = r).card : ℤ) := by
      rw [resSumB]
      have hcoeff : ∀ t, (P0p * Yp).coeff (r + t * n) =
          (((P₀ ×ˢ Y).filter fun q : ℕ × ℕ => q.1 + q.2 = r + t * n).card : ℤ) :=
        fun t => coeff_mul_X_pow_sum P₀ Y (r + t * n)
      simp_rw [hcoeff, Finset.card_filter, Nat.cast_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q hq => ?_
      rw [Finset.mem_product] at hq
      have hp_le : q.1 ≤ P₀.sup id := Finset.le_sup (f := id) hq.1
      have hq_le : q.2 ≤ Y.sup id := Finset.le_sup (f := id) hq.2
      have hsum_lt : q.1 + q.2 < B * n := by omega
      by_cases hmod : (q.1 + q.2) % n = r
      · rw [ite_eq_left hmod, Nat.cast_one]
        have hdiv_lt : (q.1 + q.2) / n < B := by
          have := Nat.div_add_mod (q.1 + q.2) n
          nlinarith
        rw [Finset.sum_eq_single ((q.1 + q.2) / n)]
        · have heq_div : r + (q.1 + q.2) / n * n = q.1 + q.2 := by
            have := Nat.div_add_mod (q.1 + q.2) n
            linarith
          simp [heq_div]
        · intro t _ hne
          rw [ite_eq_right]
          · simp
          · intro heqt
            have hdiv := congrArg (· / n) heqt
            rw [Nat.add_mul_div_right r t (by omega), Nat.div_eq_of_lt hr, zero_add] at hdiv
            exact hne hdiv.symm
        · intro hnot; exact absurd (Finset.mem_range.mpr hdiv_lt) hnot
      · rw [ite_eq_right hmod, Nat.cast_zero]
        refine Finset.sum_eq_zero fun t _ => ?_
        rw [ite_eq_right]
        · simp
        · intro heqt
          have hmod_eq := congrArg (· % n) heqt
          rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr] at hmod_eq
          exact hmod hmod_eq
    have hR : resSumB n r B (Np + P1p * (X ^ n - 1)) = 1 := by
      rw [resSumB_add, resSumB_range hr hB1]
      have hP1z : resSumB n r B (P1p * (X ^ n - 1)) = 0 := by
        simp only [P1p, Finset.sum_mul, resSumB]
        simp_rw [finsetSum_coeff]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun k hk => ?_
        have hk_le : k ≤ P₁.sup id := Finset.le_sup (f := id) hk
        have hkn : k + n < B * n := by omega
        exact resSumB_X_pow_mul_X_pow_sub_one hn hr hkn
      rw [hP1z, add_zero]
    have hLR : resSumB n r B (P0p * Yp) = resSumB n r B (Np + P1p * (X ^ n - 1)) := by
      rw [hmul]
    rw [hL, hR] at hLR
    exact_mod_cast hLR
  refine ⟨⟨hcard, fun y₁ hy₁ p₁ hp₁ y₂ hy₂ p₂ hp₂ heq_mod => ?_⟩, hmul⟩
  set r := (y₁ + p₁) % n
  have hr : r < n := Nat.mod_lt _ (by omega)
  have hcard1 := hres_eq r hr
  rw [Finset.card_eq_one] at hcard1
  obtain ⟨q, hq⟩ := hcard1
  have hm1 : (p₁, y₁) ∈ (P₀ ×ˢ Y).filter fun q : ℕ × ℕ => (q.1 + q.2) % n = r :=
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp₁, hy₁⟩, by simp [r, add_comm]⟩
  have hm2 : (p₂, y₂) ∈ (P₀ ×ˢ Y).filter fun q : ℕ × ℕ => (q.1 + q.2) % n = r :=
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp₂, hy₂⟩, by
      rw [add_comm p₂ y₂, ← heq_mod]⟩
  rw [hq, Finset.mem_singleton] at hm1 hm2
  have h12 := hm1.trans hm2.symm
  exact ⟨congrArg Prod.snd h12, congrArg Prod.fst h12⟩

private lemma liftedComplement_canonical_poly {n : ℕ} (hn : 1 ≤ n) {P₀ Y : Finset ℕ}
    (hY : IsLiftedComplement n P₀ Y) :
    let P₁c : Finset ℕ := (Y ×ˢ P₀).biUnion fun q =>
      (Finset.range ((q.1 + q.2) / n)).image fun t => (q.1 + q.2) % n + t * n
    (∀ k : ℕ, k ∈ P₁c ↔ ∃ y ∈ Y, ∃ p ∈ P₀, (y + p) % n = k % n ∧ k < y + p) ∧
    (P₁c.sum fun k => (X : ℤ[X]) ^ k) * (X ^ n - 1) =
      (P₀.sum fun p => (X : ℤ[X]) ^ p) * (Y.sum fun y => (X : ℤ[X]) ^ y) -
        ((Finset.range n).sum fun t => (X : ℤ[X]) ^ t) := by
  let P0p : ℤ[X] := P₀.sum fun p => X ^ p
  let Yp : ℤ[X] := Y.sum fun y => X ^ y
  let Np : ℤ[X] := (Finset.range n).sum fun t => X ^ t
  let P₁c : Finset ℕ := (Y ×ˢ P₀).biUnion fun q =>
    (Finset.range ((q.1 + q.2) / n)).image fun t => (q.1 + q.2) % n + t * n
  constructor
  · intro k
    simp only [Finset.mem_biUnion, Finset.mem_product, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨⟨y, p⟩, ⟨hy, hp⟩, t, ht, rfl⟩
      have hmod : ((y + p) % n + t * n) % n = (y + p) % n := by
        rw [Nat.add_mul_mod_self_right, Nat.mod_mod]
      refine ⟨y, hy, p, hp, hmod.symm, ?_⟩
      have hdiv := Nat.div_add_mod (y + p) n
      nlinarith
    · rintro ⟨y, hy, p, hp, hmod, hlt⟩
      refine ⟨(y, p), ⟨hy, hp⟩, k / n, ?_, ?_⟩
      · have h1 := Nat.div_add_mod k n
        have h2 := Nat.div_add_mod (y + p) n
        have hrem : k % n = (y + p) % n := hmod.symm
        nlinarith
      · rw [hmod, add_comm (k % n) ((k / n) * n), mul_comm (k / n) n]
        exact Nat.div_add_mod k n
  · have hdisj : ∀ q₁ ∈ Y ×ˢ P₀, ∀ q₂ ∈ Y ×ˢ P₀, q₁ ≠ q₂ →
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

theorem liftedComplement_rowPoly_unique {n : ℕ} (hn : 1 ≤ n) {P₀ Q₀ Y P₁ : Finset ℕ}
    (hPQ : IsIntervalFact n P₀ Q₀)
    (heq : (1 + (P₁.sum fun k => (X : ℤ[X]) ^ k) * (X - 1)) *
      (Q₀.sum fun q => (X : ℤ[X]) ^ q) = (Y.sum fun y => (X : ℤ[X]) ^ y)) :
    ∀ k : ℕ, k ∈ P₁ ↔ ∃ y ∈ Y, ∃ p ∈ P₀, (y + p) % n = k % n ∧ k < y + p := by
  obtain ⟨hY, hmul⟩ := rowPoly_implies_liftedComplement hn hPQ heq
  obtain ⟨hP1c_mem, hP1c_poly⟩ := liftedComplement_canonical_poly hn hY
  have hP1_eq_P1c : (P₁.sum fun k => (X : ℤ[X]) ^ k) * (X ^ n - 1) =
      (((Y ×ˢ P₀).biUnion fun q =>
        (Finset.range ((q.1 + q.2) / n)).image fun t => (q.1 + q.2) % n + t * n).sum
        fun k => (X : ℤ[X]) ^ k) * (X ^ n - 1) := by
    rw [hP1c_poly]
    linear_combination -hmul
  have hXn_ne : (X ^ n - 1 : ℤ[X]) ≠ 0 := by
    intro h0
    have hc := congrArg (fun f : ℤ[X] => f.coeff n) h0
    simp only [coeff_sub, coeff_X_pow, coeff_one, coeff_zero] at hc
    have hne : n ≠ 0 := by omega
    simp [hne] at hc
  have hpoly_eq := mul_right_cancel₀ hXn_ne hP1_eq_P1c
  intro k
  have hc := congrArg (fun f : ℤ[X] => f.coeff k) hpoly_eq
  rw [coeff_finset_sum_X_pow, coeff_finset_sum_X_pow] at hc
  have hk_iff : k ∈ P₁ ↔ k ∈ (Y ×ˢ P₀).biUnion fun q =>
      (Finset.range ((q.1 + q.2) / n)).image fun t => (q.1 + q.2) % n + t * n := by
    by_cases h1 : k ∈ P₁ <;>
      by_cases h2 : k ∈ (Y ×ˢ P₀).biUnion (fun q =>
        (Finset.range ((q.1 + q.2) / n)).image fun t => (q.1 + q.2) % n + t * n)
    · exact iff_of_true h1 h2
    · exfalso; simp only [h1, h2, ↓reduceIte] at hc; norm_num at hc
    · exfalso; simp only [h1, h2, ↓reduceIte] at hc; norm_num at hc
    · exact iff_of_false h1 h2
  rw [hk_iff, hP1c_mem]

theorem liftedComplement_iff_rowPoly {n : ℕ} (hn : 1 ≤ n) {P₀ Q₀ Y : Finset ℕ}
    (hPQ : IsIntervalFact n P₀ Q₀) :
    IsLiftedComplement n P₀ Y ↔
      ∃ P₁ : Finset ℕ,
        (1 + (P₁.sum fun k => (X : ℤ[X]) ^ k) * (X - 1)) *
          (Q₀.sum fun q => (X : ℤ[X]) ^ q) =
          (Y.sum fun y => (X : ℤ[X]) ^ y) := by
  constructor
  · intro hY
    let P0p : ℤ[X] := P₀.sum fun p => X ^ p
    let Q0p : ℤ[X] := Q₀.sum fun q => X ^ q
    let Yp : ℤ[X] := Y.sum fun y => X ^ y
    let Np : ℤ[X] := (Finset.range n).sum fun t => X ^ t
    let P₁c : Finset ℕ := (Y ×ˢ P₀).biUnion fun q =>
      (Finset.range ((q.1 + q.2) / n)).image fun t => (q.1 + q.2) % n + t * n
    refine ⟨P₁c, ?_⟩
    obtain ⟨_, hP1c_poly⟩ := liftedComplement_canonical_poly hn hY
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
    apply mul_left_cancel₀ hP0_ne
    calc
      P0p * ((1 + (P₁c.sum fun k => (X : ℤ[X]) ^ k) * (X - 1)) * Q0p)
        = P0p * Q0p + (P₁c.sum fun k => (X : ℤ[X]) ^ k) * ((P0p * Q0p) * (X - 1)) := by ring
      _ = Np + (P₁c.sum fun k => (X : ℤ[X]) ^ k) * (X ^ n - 1) := by rw [hP0Q0, hNp_mul]
      _ = P0p * Yp := by rw [hP1c_poly]; ring
  · rintro ⟨P₁, heq⟩
    exact (rowPoly_implies_liftedComplement hn hPQ heq).1

private lemma mod_succ_iff_prev {x j m : ℕ} (hm : 1 ≤ m) (hj : j < m) :
    (x + 1) % m = j ↔ x % m = (j + m - 1) % m := by
  constructor
  · intro h
    calc
      x % m = (x + m) % m := by rw [Nat.add_mod_right]
      _ = ((x + 1) + (m - 1)) % m := by congr 1; omega
      _ = ((x + 1) % m + (m - 1) % m) % m := Nat.add_mod (x + 1) (m - 1) m
      _ = (j + (m - 1) % m) % m := by rw [h]
      _ = (j + (m - 1)) % m := by rw [Nat.mod_eq_of_lt (by omega : m - 1 < m)]
      _ = (j + m - 1) % m := by congr 1; omega
  · intro h
    calc
      (x + 1) % m = (x % m + 1 % m) % m := Nat.add_mod x 1 m
      _ = ((j + m - 1) % m + 1 % m) % m := by rw [h]
      _ = ((j + m - 1) + 1) % m := (Nat.add_mod (j + m - 1) 1 m).symm
      _ = (j + m) % m := by congr 1; omega
      _ = j := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hj]

private lemma add_mul_mod_mul_eq {s k r m : ℕ} (hs : s < r) (hm : 1 ≤ m) :
    (s + r * k) % (r * m) = s + r * (k % m) := by
  have hk : k = k % m + m * (k / m) := (Nat.mod_add_div k m).symm
  have hlt : s + r * (k % m) < r * m := by
    have := Nat.mod_lt k hm
    nlinarith
  conv_lhs =>
    rw [hk, mul_add, ← add_assoc, ← mul_assoc, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hlt]

private lemma mod_add_split {s si t r : ℕ} (hs : s < r) (hsi : si < r) (ht : t < r)
    (hmod : (s + si) % r = t) :
    (s ≤ t → si = t - s) ∧ (t < s → si = r + t - s) := by
  rcases lt_or_ge (s + si) r with hlt | hge
  · rw [Nat.mod_eq_of_lt hlt] at hmod
    exact ⟨fun _ => by omega, fun hts => by omega⟩
  · have hlt2 : s + si - r < r := by omega
    rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt2] at hmod
    exact ⟨fun hst => by omega, fun _ => by omega⟩

theorem liftedComplement_mod_of_block {n r : ℕ} (hn : 1 ≤ n) (hr : 2 ≤ r) (hdvd : r ∣ n)
    {P₀' Q₀' : Finset ℕ} (hPQ' : IsIntervalFact (n / r) P₀' Q₀')
    {Y : Finset ℕ}
    (hY : IsLiftedComplement n ((Finset.range r ×ˢ P₀').image (fun p => p.1 + r * p.2)) Y) :
    ∃ s₀ < r, ∀ y ∈ Y, y % r = s₀ := by
  set m := n / r
  have hm_pos : 1 ≤ m := by
    obtain ⟨k, rfl⟩ := hdvd
    rcases k with _ | k
    · simp at hn
    · rw [show m = r * (k + 1) / r from rfl, Nat.mul_div_cancel_left (k + 1) (by omega)]; omega
  have hn_eq : n = r * m := (Nat.mul_div_cancel' hdvd).symm
  let I : Finset ℕ := (Finset.range r ×ˢ P₀').image fun p => p.1 + r * p.2
  let f : ℕ → ℕ → ℕ := fun s j =>
    ((P₀' ×ˢ (Y.filter fun y => y % r = s)).filter fun q => (q.1 + q.2 / r) % m = j).card
  let prev : ℕ → ℕ := fun j => (j + m - 1) % m
  have hprev_succ : ∀ j, j + 1 < m → prev (j + 1) = j := by
    intro j hj
    dsimp [prev]
    rw [show j + 1 + m - 1 = j + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hrow_eq : ∀ t < r, ∀ j < m,
      (∑ s ∈ Finset.range (t + 1), f s j) + ∑ s ∈ Finset.Ico (t + 1) r, f s (prev j) = 1 := by
    intro t ht j hj
    have htarget_lt : t + r * j < n := by rw [hn_eq]; nlinarith
    have hun := hY.existsUnique_add_mod hn (t + r * j) htarget_lt
    have hcard_one : ((Y ×ˢ I).filter fun q : ℕ × ℕ => (q.1 + q.2) % n = t + r * j).card = 1 := by
      rw [Finset.card_eq_one]
      obtain ⟨q, ⟨hq1, hq2, hq3⟩, hq_uniq⟩ := hun
      refine ⟨q, ?_⟩
      ext q'
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton]
      exact ⟨fun ⟨⟨a, b⟩, c⟩ => hq_uniq q' ⟨a, b, c⟩, fun h => h ▸ ⟨⟨hq1, hq2⟩, hq3⟩⟩
    have hpart : ((Y ×ˢ I).filter fun q : ℕ × ℕ => (q.1 + q.2) % n = t + r * j).card =
        ∑ s ∈ Finset.range r,
          ((Y.filter fun y => y % r = s) ×ˢ I |>.filter
            fun q : ℕ × ℕ => (q.1 + q.2) % n = t + r * j).card := by
      have hbi : ((Y ×ˢ I).filter fun q : ℕ × ℕ => (q.1 + q.2) % n = t + r * j) =
          (Finset.range r).biUnion fun s =>
            ((Y.filter fun y => y % r = s) ×ˢ I).filter
              fun q : ℕ × ℕ => (q.1 + q.2) % n = t + r * j := by
        ext ⟨y, i⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_range]
        constructor
        · rintro ⟨⟨hy, hi⟩, hmod⟩
          exact ⟨y % r, Nat.mod_lt y (by omega), ⟨⟨hy, rfl⟩, hi⟩, hmod⟩
        · rintro ⟨s, _, ⟨⟨hy, _⟩, hi⟩, hmod⟩
          exact ⟨⟨hy, hi⟩, hmod⟩
      rw [hbi, Finset.card_biUnion]
      intro s₁ _ s₂ _ hne
      dsimp [Function.onFun]
      rw [Finset.disjoint_left]
      intro ⟨y, i⟩ h1 h2
      simp only [Finset.mem_filter, Finset.mem_product] at h1 h2
      exact hne (h1.1.1.2.symm.trans h2.1.1.2)
    have hsplit : Finset.range r = Finset.range (t + 1) ∪ Finset.Ico (t + 1) r := by
      ext s; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hsum_one :
        (∑ s ∈ Finset.range (t + 1),
          ((Y.filter fun y => y % r = s) ×ˢ I |>.filter
            fun q : ℕ × ℕ => (q.1 + q.2) % n = t + r * j).card) +
        (∑ s ∈ Finset.Ico (t + 1) r,
          ((Y.filter fun y => y % r = s) ×ˢ I |>.filter
            fun q : ℕ × ℕ => (q.1 + q.2) % n = t + r * j).card) = 1 := by
      have h := hpart.symm.trans hcard_one
      rw [hsplit, Finset.sum_union (by
        rw [Finset.disjoint_left]
        intro s hs1 hs2
        simp only [Finset.mem_range, Finset.mem_Ico] at hs1 hs2
        omega)] at h
      exact h
    have hl : (∑ s ∈ Finset.range (t + 1), f s j) =
        ∑ s ∈ Finset.range (t + 1),
          ((Y.filter fun y => y % r = s) ×ˢ I |>.filter
            fun q : ℕ × ℕ => (q.1 + q.2) % n = t + r * j).card := by
      refine Finset.sum_congr rfl fun s hs => ?_
      rw [Finset.mem_range] at hs
      have hst : s ≤ t := by omega
      have hs_r : s < r := by omega
      symm
      refine Finset.card_bij (fun q _ => (q.2 / r, q.1)) ?_ ?_ ?_
      · intro ⟨y, i⟩ hq
        simp only [Finset.mem_filter, Finset.mem_product] at hq
        obtain ⟨⟨⟨hy, hys⟩, hi⟩, hmod⟩ := hq
        rw [Finset.mem_image] at hi
        obtain ⟨⟨si, pi⟩, hsi, rfl⟩ := hi
        rw [Finset.mem_product, Finset.mem_range] at hsi
        have hy_eq : y = s + r * (y / r) := by rw [← hys, Nat.mod_add_div y r]
        have hmod_r : (s + si) % r = t := by
          have := congrArg (· % r) hmod
          rw [Nat.mod_mod_of_dvd _ hdvd, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ht,
            hy_eq, show s + r * (y / r) + (si + r * pi) = (s + si) + r * (y / r + pi) by ring,
            Nat.add_mul_mod_self_left] at this
          exact this
        have hsi_eq : si = t - s := (mod_add_split hs_r hsi.1 ht hmod_r).1 hst
        have hdiv_i : (si + r * pi) / r = pi := by
          rw [Nat.add_mul_div_left si pi (by omega), Nat.div_eq_of_lt hsi.1, zero_add]
        have hdiv_n : ((y + (si + r * pi)) % n) / r = j := by
          rw [hmod, Nat.add_mul_div_left t j (by omega), Nat.div_eq_of_lt ht, zero_add]
        have hsum_eq : y + (si + r * pi) = t + r * (pi + y / r) := by
          have : r * (pi + y / r) = r * (y / r) + r * pi := by ring
          conv_lhs => rw [hy_eq, hsi_eq]
          omega
        rw [hsum_eq, hn_eq, add_mul_mod_mul_eq ht hm_pos,
          Nat.add_mul_div_left t _ (by omega), Nat.div_eq_of_lt ht, zero_add] at hdiv_n
        simp only [Finset.mem_filter, Finset.mem_product]
        rw [hdiv_i]
        exact ⟨⟨hsi.2, hy, hys⟩, hdiv_n⟩
      · intro ⟨y₁, i₁⟩ h1 ⟨y₂, i₂⟩ h2 heq
        simp only [Finset.mem_filter, Finset.mem_product] at h1 h2
        have hy_eq : y₁ = y₂ := congrArg Prod.snd heq
        subst hy_eq
        have hsi_gen : ∀ {i}, i ∈ I → (y₁ + i) % n = t + r * j → i % r = t - s := by
          intro i hi hmodi
          obtain ⟨⟨si, pi⟩, hsi, rfl⟩ := Finset.mem_image.mp hi
          rw [Finset.mem_product, Finset.mem_range] at hsi
          have hy_eq : y₁ = s + r * (y₁ / r) := by rw [← h1.1.1.2, Nat.mod_add_div y₁ r]
          have hmod_r : (s + si) % r = t := by
            have := congrArg (· % r) hmodi
            rw [Nat.mod_mod_of_dvd _ hdvd, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ht,
              hy_eq, show s + r * (y₁ / r) + (si + r * pi) = (s + si) + r * (y₁ / r + pi) by ring,
              Nat.add_mul_mod_self_left] at this
            exact this
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hsi.1]
          exact (mod_add_split hs_r hsi.1 ht hmod_r).1 hst
        have hsi1 := hsi_gen h1.1.2 h1.2
        have hsi2 := hsi_gen h2.1.2 h2.2
        have hi_div : i₁ / r = i₂ / r := congrArg Prod.fst heq
        have hi_eq : i₁ = i₂ := by
          have d1 := Nat.mod_add_div i₁ r
          have d2 := Nat.mod_add_div i₂ r
          rw [hsi1] at d1; rw [hsi2] at d2; rw [hi_div] at d1; linarith
        exact Prod.ext rfl hi_eq
      · intro ⟨pi, y⟩ hpy
        simp only [Finset.mem_filter, Finset.mem_product] at hpy
        obtain ⟨⟨hpi, hy, hys⟩, hmodm⟩ := hpy
        refine ⟨(y, (t - s) + r * pi), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_product]
          refine ⟨⟨⟨hy, hys⟩, Finset.mem_image.mpr ⟨(t - s, pi),
            Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), hpi⟩, rfl⟩⟩, ?_⟩
          have hy_eq : y = s + r * (y / r) := by rw [← hys, Nat.mod_add_div y r]
          have hrew : s + r * (y / r) + ((t - s) + r * pi) = t + r * (pi + y / r) := by
            have : r * (pi + y / r) = r * (y / r) + r * pi := by ring
            omega
          rw [hy_eq, hrew, hn_eq, add_mul_mod_mul_eq ht hm_pos, hmodm]
        · ext
          · dsimp; rw [Nat.add_mul_div_left (t - s) pi (by omega), Nat.div_eq_of_lt (by omega), zero_add]
          · rfl
    have hr : (∑ s ∈ Finset.Ico (t + 1) r, f s (prev j)) =
        ∑ s ∈ Finset.Ico (t + 1) r,
          ((Y.filter fun y => y % r = s) ×ˢ I |>.filter
            fun q : ℕ × ℕ => (q.1 + q.2) % n = t + r * j).card := by
      refine Finset.sum_congr rfl fun s hs => ?_
      rw [Finset.mem_Ico] at hs
      have hts : t < s := hs.1
      have hsr : s < r := hs.2
      symm
      refine Finset.card_bij (fun q _ => (q.2 / r, q.1)) ?_ ?_ ?_
      · intro ⟨y, i⟩ hq
        simp only [Finset.mem_filter, Finset.mem_product] at hq
        obtain ⟨⟨⟨hy, hys⟩, hi⟩, hmod⟩ := hq
        rw [Finset.mem_image] at hi
        obtain ⟨⟨si, pi⟩, hsi, rfl⟩ := hi
        rw [Finset.mem_product, Finset.mem_range] at hsi
        have hy_eq : y = s + r * (y / r) := by rw [← hys, Nat.mod_add_div y r]
        have hmod_r : (s + si) % r = t := by
          have := congrArg (· % r) hmod
          rw [Nat.mod_mod_of_dvd _ hdvd, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ht,
            hy_eq, show s + r * (y / r) + (si + r * pi) = (s + si) + r * (y / r + pi) by ring,
            Nat.add_mul_mod_self_left] at this
          exact this
        have hsi_eq : si = r + t - s := (mod_add_split hsr hsi.1 ht hmod_r).2 hts
        have hdiv_i : (si + r * pi) / r = pi := by
          rw [Nat.add_mul_div_left si pi (by omega), Nat.div_eq_of_lt hsi.1, zero_add]
        have hdiv_n : ((y + (si + r * pi)) % n) / r = j := by
          rw [hmod, Nat.add_mul_div_left t j (by omega), Nat.div_eq_of_lt ht, zero_add]
        have hsum_eq : y + (si + r * pi) = t + r * (pi + y / r + 1) := by
          have : r * (pi + y / r + 1) = r * (y / r) + r * pi + r := by ring
          conv_lhs => rw [hy_eq, hsi_eq]
          omega
        rw [hsum_eq, hn_eq, add_mul_mod_mul_eq ht hm_pos,
          Nat.add_mul_div_left t _ (by omega), Nat.div_eq_of_lt ht, zero_add] at hdiv_n
        have hprev : (pi + y / r) % m = prev j :=
          (mod_succ_iff_prev hm_pos hj).mp hdiv_n
        simp only [Finset.mem_filter, Finset.mem_product]
        rw [hdiv_i]
        exact ⟨⟨hsi.2, hy, hys⟩, hprev⟩
      · intro ⟨y₁, i₁⟩ h1 ⟨y₂, i₂⟩ h2 heq
        simp only [Finset.mem_filter, Finset.mem_product] at h1 h2
        have hy_eq : y₁ = y₂ := congrArg Prod.snd heq
        subst hy_eq
        have hsi_gen : ∀ {i}, i ∈ I → (y₁ + i) % n = t + r * j → i % r = r + t - s := by
          intro i hi hmodi
          obtain ⟨⟨si, pi⟩, hsi, rfl⟩ := Finset.mem_image.mp hi
          rw [Finset.mem_product, Finset.mem_range] at hsi
          have hy_eq : y₁ = s + r * (y₁ / r) := by rw [← h1.1.1.2, Nat.mod_add_div y₁ r]
          have hmod_r : (s + si) % r = t := by
            have := congrArg (· % r) hmodi
            rw [Nat.mod_mod_of_dvd _ hdvd, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ht,
              hy_eq, show s + r * (y₁ / r) + (si + r * pi) = (s + si) + r * (y₁ / r + pi) by ring,
              Nat.add_mul_mod_self_left] at this
            exact this
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hsi.1]
          exact (mod_add_split hsr hsi.1 ht hmod_r).2 hts
        have hsi1 := hsi_gen h1.1.2 h1.2
        have hsi2 := hsi_gen h2.1.2 h2.2
        have hi_div : i₁ / r = i₂ / r := congrArg Prod.fst heq
        have hi_eq : i₁ = i₂ := by
          have d1 := Nat.mod_add_div i₁ r
          have d2 := Nat.mod_add_div i₂ r
          rw [hsi1] at d1; rw [hsi2] at d2; rw [hi_div] at d1; linarith
        exact Prod.ext rfl hi_eq
      · intro ⟨pi, y⟩ hpy
        simp only [Finset.mem_filter, Finset.mem_product] at hpy
        obtain ⟨⟨hpi, hy, hys⟩, hmodm⟩ := hpy
        refine ⟨(y, (r + t - s) + r * pi), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_product]
          refine ⟨⟨⟨hy, hys⟩, Finset.mem_image.mpr ⟨(r + t - s, pi),
            Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), hpi⟩, rfl⟩⟩, ?_⟩
          have hy_eq : y = s + r * (y / r) := by rw [← hys, Nat.mod_add_div y r]
          have hsucc : (pi + y / r + 1) % m = j := (mod_succ_iff_prev hm_pos hj).mpr hmodm
          have hrew : s + r * (y / r) + ((r + t - s) + r * pi) = t + r * (pi + y / r + 1) := by
            have : r * (pi + y / r + 1) = r * (y / r) + r * pi + r := by ring
            omega
          rw [hy_eq, hrew, hn_eq, add_mul_mod_mul_eq ht hm_pos, hsucc]
        · ext
          · dsimp; rw [Nat.add_mul_div_left (r + t - s) pi (by omega),
              Nat.div_eq_of_lt (by omega), zero_add]
          · rfl
    rw [hl, hr]
    exact hsum_one
  have hf_succ : ∀ s < r, ∀ j, j + 1 < m → f s (j + 1) = f s j := by
    intro s hs j hj
    rcases s with _ | s
    · have h0 := hrow_eq 0 (by omega) (j + 1) hj
      have h1 := hrow_eq (r - 1) (by omega) j (by omega)
      rw [show (0 + 1 : ℕ) = 1 by rfl, Finset.sum_range_one, hprev_succ j hj] at h0
      rw [show r - 1 + 1 = r by omega, Finset.Ico_self, Finset.sum_empty, add_zero] at h1
      have hsplit : Finset.range r = insert 0 (Finset.Ico 1 r) := by
        ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hsplit, Finset.sum_insert (by simp)] at h1
      omega
    · have h0 := hrow_eq s (by omega) (j + 1) hj
      have h1 := hrow_eq (s + 1) (by omega) (j + 1) hj
      rw [hprev_succ j hj] at h0 h1
      have hr1 : Finset.range (s + 1 + 1) = insert (s + 1) (Finset.range (s + 1)) := by
        ext x; simp only [Finset.mem_range, Finset.mem_insert]; omega
      have hi0 : Finset.Ico (s + 1) r = insert (s + 1) (Finset.Ico (s + 1 + 1) r) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hi0, Finset.sum_insert (by simp)] at h0
      rw [hr1, Finset.sum_insert (by simp)] at h1
      omega
  have hf_const : ∀ s < r, ∀ j < m, f s j = f s 0 := by
    intro s hs j hj
    induction j with
    | zero => rfl
    | succ j ih => exact (hf_succ s hs j hj).trans (ih (by omega))
  have hsum0 : ∑ s ∈ Finset.range r, f s 0 = 1 := by
    have h1 := hrow_eq (r - 1) (by omega) 0 hm_pos
    rwa [show r - 1 + 1 = r by omega, Finset.Ico_self, Finset.sum_empty, add_zero] at h1
  have hex_s0 : ∃ s₀ ∈ Finset.range r, f s₀ 0 = 1 := by
    by_contra hnone
    have hne1 : ∀ s ∈ Finset.range r, f s 0 ≠ 1 := fun s hs h => hnone ⟨s, hs, h⟩
    have hpos : 0 < ∑ s ∈ Finset.range r, f s 0 := by omega
    obtain ⟨s₀, hs₀, hfs₀⟩ := Finset.sum_pos_iff.mp hpos
    have hge2 : 2 ≤ f s₀ 0 := by have := hne1 s₀ hs₀; omega
    have hle : f s₀ 0 ≤ ∑ s ∈ Finset.range r, f s 0 :=
      Finset.single_le_sum (f := fun s => f s 0) (fun _ _ => Nat.zero_le _) hs₀
    omega
  obtain ⟨s₀, hs₀_mem, hs₀_eq⟩ := hex_s0
  rw [Finset.mem_range] at hs₀_mem
  have hzero : ∀ s ∈ Finset.range r, s ≠ s₀ → f s 0 = 0 := by
    intro s hs hne
    have hpair : f s 0 + f s₀ 0 = ∑ t ∈ ({s, s₀} : Finset ℕ), f t 0 :=
      (Finset.sum_pair (f := fun t => f t 0) hne).symm
    have hle : ∑ t ∈ ({s, s₀} : Finset ℕ), f t 0 ≤ ∑ t ∈ Finset.range r, f t 0 :=
      Finset.sum_le_sum_of_subset
        (Finset.insert_subset hs (Finset.singleton_subset_iff.mpr (Finset.mem_range.mpr hs₀_mem)))
    omega
  refine ⟨s₀, hs₀_mem, fun y hy => ?_⟩
  have h0P : 0 ∈ P₀' := hPQ'.zero_mem_left hm_pos
  set s := y % r
  have hs_lt : s < r := Nat.mod_lt y (by omega)
  have hj_lt : (0 + y / r) % m < m := Nat.mod_lt _ (by omega)
  have hpos : 0 < f s ((0 + y / r) % m) := by
    rw [Finset.card_pos]
    exact ⟨(0, y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h0P, Finset.mem_filter.mpr ⟨hy, rfl⟩⟩, rfl⟩⟩
  rw [hf_const s hs_lt _ hj_lt] at hpos
  by_contra hne
  have := hzero s (Finset.mem_range.mpr hs_lt) hne
  omega

theorem liftedComplement_block_left_iff {n r : ℕ} (hn : 1 ≤ n) (hr : 2 ≤ r) (hdvd : r ∣ n)
    {P₀' Q₀' : Finset ℕ} (hPQ' : IsIntervalFact (n / r) P₀' Q₀') (Y : Finset ℕ) :
    IsLiftedComplement n ((Finset.range r ×ˢ P₀').image (fun p => p.1 + r * p.2)) Y ↔
      ∃ s₀ < r, (∀ y ∈ Y, y % r = s₀) ∧ IsLiftedComplement (n / r) P₀' (Y.image (· / r)) := by
  set m := n / r
  have hm_pos : 1 ≤ m := by
    obtain ⟨k, rfl⟩ := hdvd
    rcases k with _ | k
    · simp at hn
    · rw [show m = r * (k + 1) / r from rfl, Nat.mul_div_cancel_left (k + 1) (by omega)]; omega
  have hn_eq : n = r * m := (Nat.mul_div_cancel' hdvd).symm
  let P₀ : Finset ℕ := (Finset.range r ×ˢ P₀').image fun p => p.1 + r * p.2
  have hinjP : Set.InjOn (fun p : ℕ × ℕ => p.1 + r * p.2) (Finset.range r ×ˢ P₀' : Finset (ℕ × ℕ)) := by
    rintro ⟨s₁, p₁⟩ h1 ⟨s₂, p₂⟩ h2 heq
    rw [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at h1 h2
    have hs1 : (s₁ + r * p₁) % r = s₁ := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1.1]
    have hs2 : (s₂ + r * p₂) % r = s₂ := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h2.1]
    have hs : s₁ = s₂ := hs1.symm.trans ((congrArg (· % r) heq).trans hs2)
    subst hs
    dsimp at heq
    have hp : p₁ = p₂ := Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_left_cancel heq)
    subst hp; rfl
  have hcardP : P₀.card = r * P₀'.card := by
    rw [Finset.card_image_of_injOn hinjP, Finset.card_product, Finset.card_range]
  constructor
  · intro hY
    obtain ⟨s₀, hs₀, hmod⟩ := liftedComplement_mod_of_block hn hr hdvd hPQ' hY
    refine ⟨s₀, hs₀, hmod, ?_⟩
    have hinj_div : Set.InjOn (· / r) Y := by
      intro y₁ hy₁ y₂ hy₂ heq
      have d1 := Nat.mod_add_div y₁ r
      have d2 := Nat.mod_add_div y₂ r
      dsimp at heq
      rw [hmod y₁ hy₁] at d1; rw [hmod y₂ hy₂] at d2; rw [heq] at d1; linarith
    refine ⟨?_, ?_⟩
    · have hP0_card : ((Finset.range r ×ˢ P₀').image (fun p => p.1 + r * p.2)).card = r * P₀'.card :=
        hcardP
      have hmul : r * (P₀'.card * (Y.image (· / r)).card) = r * m := by
        rw [Finset.card_image_of_injOn hinj_div, ← mul_assoc, ← hP0_card, hY.1, hn_eq]
      exact Nat.eq_of_mul_eq_mul_left (by omega) hmul
    · intro k₁ hk₁ p₁' hp₁' k₂ hk₂ p₂' hp₂' heq_mod
      rw [Finset.mem_image] at hk₁ hk₂
      obtain ⟨y₁, hy₁, rfl⟩ := hk₁
      obtain ⟨y₂, hy₂, rfl⟩ := hk₂
      have hy1_eq : y₁ = s₀ + r * (y₁ / r) := by rw [← hmod y₁ hy₁, Nat.mod_add_div y₁ r]
      have hy2_eq : y₂ = s₀ + r * (y₂ / r) := by rw [← hmod y₂ hy₂, Nat.mod_add_div y₂ r]
      have hp1 : 0 + r * p₁' ∈ P₀ := Finset.mem_image.mpr ⟨(0, p₁'),
        Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), hp₁'⟩, rfl⟩
      have hp2 : 0 + r * p₂' ∈ P₀ := Finset.mem_image.mpr ⟨(0, p₂'),
        Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), hp₂'⟩, rfl⟩
      have heqn : (y₁ + (0 + r * p₁')) % n = (y₂ + (0 + r * p₂')) % n := by
        rw [hy1_eq, hy2_eq, hn_eq,
          show s₀ + r * (y₁ / r) + (0 + r * p₁') = s₀ + r * (y₁ / r + p₁') by ring,
          show s₀ + r * (y₂ / r) + (0 + r * p₂') = s₀ + r * (y₂ / r + p₂') by ring,
          add_mul_mod_mul_eq hs₀ hm_pos, add_mul_mod_mul_eq hs₀ hm_pos, heq_mod]
      obtain ⟨hy_eq, hp_eq⟩ := hY.2 y₁ hy₁ _ hp1 y₂ hy₂ _ hp2 heqn
      have hdiv_p : p₁' = p₂' := Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_left_cancel hp_eq)
      exact ⟨congrArg (· / r) hy_eq, hdiv_p⟩
  · rintro ⟨s₀, hs₀, hmod, hY'⟩
    have hinj_div : Set.InjOn (· / r) Y := by
      intro y₁ hy₁ y₂ hy₂ heq
      have d1 := Nat.mod_add_div y₁ r
      have d2 := Nat.mod_add_div y₂ r
      dsimp at heq
      rw [hmod y₁ hy₁] at d1; rw [hmod y₂ hy₂] at d2; rw [heq] at d1; linarith
    refine ⟨?_, ?_⟩
    · have hP0_card : ((Finset.range r ×ˢ P₀').image (fun p => p.1 + r * p.2)).card = r * P₀'.card :=
        hcardP
      rw [hP0_card, mul_assoc, ← Finset.card_image_of_injOn hinj_div, hY'.1, hn_eq]
    · intro y₁ hy₁ p₁ hp₁ y₂ hy₂ p₂ hp₂ heqn
      rw [Finset.mem_image] at hp₁ hp₂
      obtain ⟨⟨si₁, pi₁⟩, hsi₁, rfl⟩ := hp₁
      obtain ⟨⟨si₂, pi₂⟩, hsi₂, rfl⟩ := hp₂
      rw [Finset.mem_product, Finset.mem_range] at hsi₁ hsi₂
      have hy1_eq : y₁ = s₀ + r * (y₁ / r) := by rw [← hmod y₁ hy₁, Nat.mod_add_div y₁ r]
      have hy2_eq : y₂ = s₀ + r * (y₂ / r) := by rw [← hmod y₂ hy₂, Nat.mod_add_div y₂ r]
      have hmod_r : (s₀ + si₁) % r = (s₀ + si₂) % r := by
        have := congrArg (· % r) heqn
        rw [Nat.mod_mod_of_dvd _ hdvd, Nat.mod_mod_of_dvd _ hdvd, hy1_eq, hy2_eq,
          show s₀ + r * (y₁ / r) + (si₁ + r * pi₁) = (s₀ + si₁) + r * (y₁ / r + pi₁) by ring,
          show s₀ + r * (y₂ / r) + (si₂ + r * pi₂) = (s₀ + si₂) + r * (y₂ / r + pi₂) by ring,
          Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left] at this
        exact this
      have hsi : si₁ = si₂ := by
        rcases lt_or_ge (s₀ + si₁) r with h1 | h1 <;> rcases lt_or_ge (s₀ + si₂) r with h2 | h2
        · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod_r; omega
        · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_sub_mod h2, Nat.mod_eq_of_lt (by omega)] at hmod_r; omega
        · rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt h2] at hmod_r; omega
        · rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_sub_mod h2, Nat.mod_eq_of_lt (by omega)] at hmod_r; omega
      subst hsi
      have hdiv_m : (y₁ / r + pi₁) % m = (y₂ / r + pi₂) % m := by
        have heq_div := congrArg (· / r) heqn
        rcases lt_or_ge (s₀ + si₁) r with hlt | hge
        · rw [hy1_eq, hy2_eq, hn_eq,
            show s₀ + r * (y₁ / r) + (si₁ + r * pi₁) = (s₀ + si₁) + r * (y₁ / r + pi₁) by ring,
            show s₀ + r * (y₂ / r) + (si₁ + r * pi₂) = (s₀ + si₁) + r * (y₂ / r + pi₂) by ring,
            add_mul_mod_mul_eq hlt hm_pos, add_mul_mod_mul_eq hlt hm_pos,
            Nat.add_mul_div_left _ _ (by omega), Nat.add_mul_div_left _ _ (by omega),
            Nat.div_eq_of_lt hlt, zero_add, zero_add] at heq_div
          exact heq_div
        · have hlt' : s₀ + si₁ - r < r := by omega
          have hrew1 : s₀ + r * (y₁ / r) + (si₁ + r * pi₁) = (s₀ + si₁ - r) + r * (y₁ / r + pi₁ + 1) := by
            have : r * (y₁ / r + pi₁ + 1) = r * (y₁ / r) + r * pi₁ + r := by ring
            omega
          have hrew2 : s₀ + r * (y₂ / r) + (si₁ + r * pi₂) = (s₀ + si₁ - r) + r * (y₂ / r + pi₂ + 1) := by
            have : r * (y₂ / r + pi₂ + 1) = r * (y₂ / r) + r * pi₂ + r := by ring
            omega
          rw [hy1_eq, hy2_eq, hn_eq, hrew1, hrew2,
            add_mul_mod_mul_eq hlt' hm_pos, add_mul_mod_mul_eq hlt' hm_pos,
            Nat.add_mul_div_left _ _ (by omega), Nat.add_mul_div_left _ _ (by omega),
            Nat.div_eq_of_lt hlt', zero_add, zero_add] at heq_div
          have h1 := (mod_succ_iff_prev hm_pos (Nat.mod_lt (y₂ / r + pi₂ + 1) (by omega))).mp heq_div
          have h2 := (mod_succ_iff_prev hm_pos (Nat.mod_lt (y₂ / r + pi₂ + 1) (by omega))).mp rfl
          exact h1.trans h2.symm
      obtain ⟨hk, hp⟩ := hY'.2 (y₁ / r) (Finset.mem_image_of_mem _ hy₁) pi₁ hsi₁.2
        (y₂ / r) (Finset.mem_image_of_mem _ hy₂) pi₂ hsi₂.2 hdiv_m
      exact ⟨hinj_div hy₁ hy₂ hk, by subst hp; rfl⟩

theorem liftedComplement_block_right_iff {n r : ℕ} (hn : 1 ≤ n) (hr : 2 ≤ r) (hdvd : r ∣ n)
    (P₀' Y : Finset ℕ) :
    IsLiftedComplement n (P₀'.image (fun i => r * i)) Y ↔
      ∀ s < r, IsLiftedComplement (n / r) P₀' ((Y.filter (· % r = s)).image (· / r)) := by
  set m := n / r
  have hm_pos : 1 ≤ m := by
    obtain ⟨k, rfl⟩ := hdvd
    rcases k with _ | k
    · simp at hn
    · rw [show m = r * (k + 1) / r from rfl, Nat.mul_div_cancel_left (k + 1) (by omega)]; omega
  have hn_eq : n = r * m := (Nat.mul_div_cancel' hdvd).symm
  let P₀ := P₀'.image fun i => r * i
  have hcardP : P₀.card = P₀'.card :=
    Finset.card_image_of_injOn fun a _ b _ hab => Nat.eq_of_mul_eq_mul_left (by omega) hab
  have hslice_inj : ∀ s, Set.InjOn (· / r) (Y.filter (· % r = s)) := by
    intro s y₁ hy₁ y₂ hy₂ heq
    rw [Finset.mem_coe, Finset.mem_filter] at hy₁ hy₂
    have d1 := Nat.mod_add_div y₁ r
    have d2 := Nat.mod_add_div y₂ r
    dsimp at heq
    rw [hy₁.2] at d1; rw [hy₂.2] at d2; rw [heq] at d1; linarith
  have hcard_sum : ∑ s ∈ Finset.range r, ((Y.filter (· % r = s)).image (· / r)).card = Y.card := by
    have h1 : ∀ s ∈ Finset.range r, ((Y.filter (· % r = s)).image (· / r)).card =
        (Y.filter (· % r = s)).card := fun s _ => Finset.card_image_of_injOn (hslice_inj s)
    rw [Finset.sum_congr rfl h1, ← Finset.card_biUnion]
    · congr 1
      ext y
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
      exact ⟨fun ⟨_, _, hy, _⟩ => hy, fun hy => ⟨y % r, Nat.mod_lt y (by omega), hy, rfl⟩⟩
    · intro s₁ _ s₂ _ hne
      dsimp [Function.onFun]
      rw [Finset.disjoint_left]
      intro y h1 h2
      rw [Finset.mem_filter] at h1 h2
      exact hne (h1.2.symm.trans h2.2)
  constructor
  · intro hY
    have hinj_slice : ∀ s < r,
        ∀ k₁ ∈ (Y.filter (· % r = s)).image (· / r), ∀ p₁ ∈ P₀',
        ∀ k₂ ∈ (Y.filter (· % r = s)).image (· / r), ∀ p₂ ∈ P₀',
        (k₁ + p₁) % m = (k₂ + p₂) % m → k₁ = k₂ ∧ p₁ = p₂ := by
      intro s hs k₁ hk₁ p₁ hp₁ k₂ hk₂ p₂ hp₂ heq_mod
      rw [Finset.mem_image] at hk₁ hk₂
      obtain ⟨y₁, hy₁, rfl⟩ := hk₁
      obtain ⟨y₂, hy₂, rfl⟩ := hk₂
      rw [Finset.mem_filter] at hy₁ hy₂
      have hy1_eq : y₁ = s + r * (y₁ / r) := by rw [← hy₁.2, Nat.mod_add_div y₁ r]
      have hy2_eq : y₂ = s + r * (y₂ / r) := by rw [← hy₂.2, Nat.mod_add_div y₂ r]
      have heqn : (y₁ + r * p₁) % n = (y₂ + r * p₂) % n := by
        rw [hy1_eq, hy2_eq, hn_eq,
          show s + r * (y₁ / r) + r * p₁ = s + r * (y₁ / r + p₁) by ring,
          show s + r * (y₂ / r) + r * p₂ = s + r * (y₂ / r + p₂) by ring,
          add_mul_mod_mul_eq hs hm_pos, add_mul_mod_mul_eq hs hm_pos, heq_mod]
      obtain ⟨hy_eq, hp_eq⟩ := hY.2 y₁ hy₁.1 (r * p₁) (Finset.mem_image_of_mem _ hp₁)
        y₂ hy₂.1 (r * p₂) (Finset.mem_image_of_mem _ hp₂) heqn
      exact ⟨congrArg (· / r) hy_eq, Nat.eq_of_mul_eq_mul_left (by omega) hp_eq⟩
    have hle_slice : ∀ s ∈ Finset.range r,
        P₀'.card * ((Y.filter (· % r = s)).image (· / r)).card ≤ m := by
      intro s hs
      rw [Finset.mem_range] at hs
      let Ys := (Y.filter (· % r = s)).image (· / r)
      have hinj : Set.InjOn (fun q : ℕ × ℕ => (q.1 + q.2) % m) (Ys ×ˢ P₀' : Finset (ℕ × ℕ)) := by
        rintro ⟨k₁, p₁⟩ h1 ⟨k₂, p₂⟩ h2 heq
        rw [Finset.mem_coe, Finset.mem_product] at h1 h2
        obtain ⟨hk, hp⟩ := hinj_slice s hs k₁ h1.1 p₁ h1.2 k₂ h2.1 p₂ h2.2 heq
        exact Prod.ext hk hp
      have himg_sub : (Ys ×ˢ P₀').image (fun q : ℕ × ℕ => (q.1 + q.2) % m) ⊆ Finset.range m := by
        intro x hx; rw [Finset.mem_image] at hx; obtain ⟨_, _, rfl⟩ := hx
        exact Finset.mem_range.mpr (Nat.mod_lt _ (by omega))
      calc
        P₀'.card * Ys.card = (Ys ×ˢ P₀').card := by rw [Finset.card_product, mul_comm]
        _ = ((Ys ×ˢ P₀').image (fun q : ℕ × ℕ => (q.1 + q.2) % m)).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.range m).card := Finset.card_le_card himg_sub
        _ = m := Finset.card_range m
    have hsum_eq : ∑ s ∈ Finset.range r,
        P₀'.card * ((Y.filter (· % r = s)).image (· / r)).card =
        ∑ _ ∈ Finset.range r, m := by
      have hP0_card : (P₀'.image fun i => r * i).card = P₀'.card := hcardP
      rw [← Finset.mul_sum, hcard_sum, ← hP0_card, hY.1, hn_eq, Finset.sum_const,
        Finset.card_range, smul_eq_mul]
    intro s hs
    have hcard_s : P₀'.card * ((Y.filter (· % r = s)).image (· / r)).card = m :=
      (Finset.sum_eq_sum_iff_of_le hle_slice).mp hsum_eq s (Finset.mem_range.mpr hs)
    exact ⟨hcard_s, hinj_slice s hs⟩
  · intro hslices
    refine ⟨?_, ?_⟩
    · have hP0_card : (P₀'.image fun i => r * i).card = P₀'.card := hcardP
      rw [hP0_card, ← hcard_sum, Finset.mul_sum]
      have h1 : ∀ s ∈ Finset.range r,
          P₀'.card * ((Y.filter (· % r = s)).image (· / r)).card = m :=
        fun s hs => (hslices s (Finset.mem_range.mp hs)).1
      rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, smul_eq_mul, hn_eq]
    · intro y₁ hy₁ p₁ hp₁ y₂ hy₂ p₂ hp₂ heqn
      rw [Finset.mem_image] at hp₁ hp₂
      obtain ⟨p₁', hp₁', rfl⟩ := hp₁
      obtain ⟨p₂', hp₂', rfl⟩ := hp₂
      have hmod_r : y₁ % r = y₂ % r := by
        have := congrArg (· % r) heqn
        rw [Nat.mod_mod_of_dvd _ hdvd, Nat.mod_mod_of_dvd _ hdvd,
          Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left] at this
        exact this
      set s := y₁ % r
      have hs : s < r := Nat.mod_lt y₁ (by omega)
      have hy1_mem : y₁ ∈ Y.filter (· % r = s) := Finset.mem_filter.mpr ⟨hy₁, rfl⟩
      have hy2_mem : y₂ ∈ Y.filter (· % r = s) := Finset.mem_filter.mpr ⟨hy₂, hmod_r.symm⟩
      have hy1_eq : y₁ = s + r * (y₁ / r) := by rw [Nat.mod_add_div y₁ r]
      have hy2_eq : y₂ = s + r * (y₂ / r) := by rw [hmod_r, Nat.mod_add_div y₂ r]
      have heq_m : (y₁ / r + p₁') % m = (y₂ / r + p₂') % m := by
        have h1 := congrArg (· / r) heqn
        rw [hy1_eq, hy2_eq, hn_eq,
          show s + r * (y₁ / r) + r * p₁' = s + r * (y₁ / r + p₁') by ring,
          show s + r * (y₂ / r) + r * p₂' = s + r * (y₂ / r + p₂') by ring,
          add_mul_mod_mul_eq hs hm_pos, add_mul_mod_mul_eq hs hm_pos,
          Nat.add_mul_div_left s _ (by omega), Nat.add_mul_div_left s _ (by omega),
          Nat.div_eq_of_lt hs, zero_add, zero_add] at h1
        exact h1
      obtain ⟨hk, hp⟩ := (hslices s hs).2 (y₁ / r) (Finset.mem_image_of_mem _ hy1_mem) p₁' hp₁'
        (y₂ / r) (Finset.mem_image_of_mem _ hy2_mem) p₂' hp₂' heq_m
      exact ⟨hslice_inj s hy1_mem hy2_mem hk, by subst hp; rfl⟩

/-! ### Computable Complement Extension (`extendComplement`) -/

def extendSlices (r : ℕ) (pins : List ℕ) (f : List ℕ → Option (List ℕ)) :
    List ℕ → Option (List ℕ)
  | [] => some []
  | s :: ss =>
      match f ((pins.filter (fun p => p % r == s)).map (· / r)),
            extendSlices r pins f ss with
      | some Rs, some rest => some (Rs.map (fun k => s + r * k) ++ rest)
      | _, _ => none

def extendResiduesFuel : ℕ → ℕ → List ℕ → List ℕ → List ℕ → Option (List ℕ)
  | 0, _, _, _, _ => none
  | fuel + 1, n, P₀, Q₀, pins =>
      if n = 0 then none
      else if n = 1 then some [0]
      else if P₀.all (· == 0) then some (List.range n)
      else if Q₀.all (· == 0) then
        let d := pins.dedup
        if d.length ≤ 1 then some (if d.isEmpty then [0] else d) else none
      else if 1 ∈ P₀ then
        let r := (Q₀.filter (· != 0)).foldl min n
        if 2 ≤ r ∧ r < n ∧ n % r = 0 then
          let P₀' := (P₀.filter (fun i => i % r == 0)).map (· / r)
          let Q₀' := Q₀.map (· / r)
          match pins with
          | [] =>
              (extendResiduesFuel fuel (n / r) P₀' Q₀' []).map (List.map (fun k => r * k))
          | p₀ :: _ =>
              let s₀ := p₀ % r
              if pins.all (fun p => p % r == s₀) then
                (extendResiduesFuel fuel (n / r) P₀' Q₀'
                  ((pins.map (· / r)).dedup)).map (List.map (fun k => s₀ + r * k))
              else none
        else none
      else
        let r := (P₀.filter (· != 0)).foldl min n
        if 2 ≤ r ∧ r < n ∧ n % r = 0 then
          let P₀' := P₀.map (· / r)
          let Q₀' := (Q₀.filter (fun j => j % r == 0)).map (· / r)
          extendSlices r pins (extendResiduesFuel fuel (n / r) P₀' Q₀') (List.range r)
        else none

def extendResidues (n : ℕ) (P₀ Q₀ pins : List ℕ) : Option (List ℕ) :=
  extendResiduesFuel n n P₀ Q₀ pins

def liftAbove (n shiftM r : ℕ) : ℕ :=
  if shiftM ≤ r then r else r + n * ((shiftM - r + n - 1) / n)

def extendComplement (n : ℕ) (P₀ Q₀ Y₀ : List ℕ) (shiftM : ℕ) : Option (List ℕ) :=
  if n == 0 then none
  else
    let Y₀' := Y₀.dedup
    if Y₀'.all (fun y₁ => Y₀'.all (fun y₂ => (y₁ % n != y₂ % n) || (y₁ == y₂))) then
      (extendResidues n P₀ Q₀ ((Y₀'.map (· % n)).dedup)).map fun R =>
        R.map fun r =>
          match Y₀'.find? (fun y => y % n == r) with
          | some y => y
          | none => liftAbove n shiftM r
    else none

private lemma liftAbove_spec {n shiftM r : ℕ} (hn : 1 ≤ n) (hr : r < n) :
    liftAbove n shiftM r % n = r ∧
    shiftM ≤ liftAbove n shiftM r ∧
    liftAbove n shiftM r < shiftM + n := by
  unfold liftAbove
  split_ifs with h
  · exact ⟨Nat.mod_eq_of_lt hr, h, by omega⟩
  · have hlt : r < shiftM := by omega
    set k := shiftM - r
    have hk : 1 ≤ k := by omega
    have hk_eq : r + k = shiftM := by omega
    set q := (k + n - 1) / n
    have hdiv : k + n - 1 = n * q + (k + n - 1) % n := (Nat.div_add_mod (k + n - 1) n).symm
    have hrem : (k + n - 1) % n < n := Nat.mod_lt _ (by omega)
    have hsub : k + n - 1 + 1 = k + n := by omega
    refine ⟨?_, ?_, ?_⟩
    · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
    · omega
    · omega

private lemma list_foldl_min_eq (L : List ℕ) (acc : ℕ) (hne : L.toFinset.Nonempty) :
    L.foldl min acc = min acc (L.toFinset.min' hne) := by
  induction L generalizing acc with
  | nil => simp at hne
  | cons a t ih =>
    rcases t with _ | ⟨b, t'⟩
    · simp
    · have hne' : (b :: t').toFinset.Nonempty := ⟨b, by simp⟩
      rw [List.foldl_cons, ih (min acc a) hne']
      have hmin_eq : (a :: b :: t').toFinset.min' hne = min a ((b :: t').toFinset.min' hne') := by
        apply le_antisymm
        · refine le_min (Finset.min'_le _ a (by simp)) ?_
          exact Finset.min'_le _ _ (List.mem_toFinset.mpr
            (List.mem_cons_of_mem a (List.mem_toFinset.mp (Finset.min'_mem _ hne'))))
        · apply Finset.le_min'
          intro x hx
          rw [List.toFinset_cons, Finset.mem_insert] at hx
          rcases hx with rfl | hx
          · exact min_le_left _ _
          · exact le_trans (min_le_right _ _) (Finset.min'_le _ x hx)
      rw [hmin_eq, min_assoc]

private lemma list_foldl_min_eq_min' (L : List ℕ) (n : ℕ) (hne : L.toFinset.Nonempty)
    (hlt : ∀ x ∈ L, x < n) : L.foldl min n = L.toFinset.min' hne := by
  rw [list_foldl_min_eq L n hne]
  apply min_eq_right
  have hm := Finset.min'_mem L.toFinset hne
  rw [List.mem_toFinset] at hm
  exact (hlt _ hm).le

private lemma list_all_eq_zero_iff (L : List ℕ) (h0 : 0 ∈ L.toFinset) :
    L.all (· == 0) = true ↔ L.toFinset = {0} := by
  rw [List.all_eq_true]
  constructor
  · intro hall
    ext x
    simp only [List.mem_toFinset, Finset.mem_singleton]
    exact ⟨fun hx => by simpa using hall x hx, fun hx => hx ▸ (List.mem_toFinset.mp h0)⟩
  · intro hset x hx
    have : x ∈ L.toFinset := List.mem_toFinset.mpr hx
    rw [hset, Finset.mem_singleton] at this
    simp [this]

private lemma extendSlices_spec (r m : ℕ) (hr : 2 ≤ r) (_hm : 1 ≤ m) (P₀' : Finset ℕ)
    (pins : List ℕ) (ss : List ℕ) (hss_nodup : ss.Nodup) (hss_lt : ∀ s ∈ ss, s < r)
    (f : List ℕ → Option (List ℕ))
    (hf_sound : ∀ ps R, (∀ p ∈ ps, p < m) → f ps = some R →
      R.Nodup ∧ (∀ k ∈ R, k < m) ∧ IsLiftedComplement m P₀' R.toFinset ∧ ∀ p ∈ ps, p ∈ R)
    (hf_comp : ∀ ps, (∀ p ∈ ps, p < m) →
      (∃ R_wit : Finset ℕ, (∀ k ∈ R_wit, k < m) ∧ IsLiftedComplement m P₀' R_wit ∧
        ∀ p ∈ ps, p ∈ R_wit) → (f ps).isSome)
    (hpins_lt : ∀ p ∈ pins, p < r * m) :
    (∀ R, extendSlices r pins f ss = some R →
      R.Nodup ∧ (∀ x ∈ R, x < r * m) ∧ (∀ x ∈ R, x % r ∈ ss) ∧
      (∀ p ∈ pins, p % r ∈ ss → p ∈ R) ∧
      (∀ s ∈ ss, IsLiftedComplement m P₀' ((R.toFinset.filter (· % r = s)).image (· / r)))) ∧
    ((∀ s ∈ ss, ∃ R_wit : Finset ℕ, (∀ k ∈ R_wit, k < m) ∧ IsLiftedComplement m P₀' R_wit ∧
        ∀ p ∈ pins, p % r = s → p / r ∈ R_wit) →
      (extendSlices r pins f ss).isSome) := by
  induction ss with
  | nil =>
    refine ⟨fun R hR => ?_, fun _ => by simp [extendSlices]⟩
    simp only [extendSlices, Option.some.injEq] at hR
    subst hR
    simp
  | cons s ss ih =>
    rcases ih hss_nodup.of_cons (fun x hx => hss_lt x (List.mem_cons_of_mem s hx)) with
      ⟨ih_sound, ih_comp⟩
    have hs_lt : s < r := hss_lt s (List.mem_cons_self ..)
    have hs_nmem : s ∉ ss := (List.nodup_cons.mp hss_nodup).1
    let ps := (pins.filter (fun p => p % r == s)).map (· / r)
    have hps_lt : ∀ p ∈ ps, p < m := by
      intro p hp
      rw [List.mem_map] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      rw [List.mem_filter] at hq
      exact (Nat.div_lt_iff_lt_mul (by omega)).mpr (by simpa [mul_comm] using hpins_lt q hq.1)
    constructor
    · intro R hR
      dsimp [extendSlices] at hR
      cases hf : f ps with
      | none => rw [hf] at hR; simp at hR
      | some Rs =>
        rw [hf] at hR
        cases hrest : extendSlices r pins f ss with
        | none => rw [hrest] at hR; simp at hR
        | some rest =>
          rw [hrest] at hR
          simp only [Option.some.injEq] at hR
          subst hR
          obtain ⟨hRs_nd, hRs_lt, hRs_lc, hRs_pins⟩ := hf_sound ps Rs hps_lt hf
          obtain ⟨hrest_nd, hrest_lt, hrest_mod, hrest_pins, hrest_lc⟩ := ih_sound rest hrest
          have hhead_mod : ∀ x ∈ Rs.map (fun k => s + r * k), x % r = s := by
            intro x hx
            rw [List.mem_map] at hx
            obtain ⟨k, _, rfl⟩ := hx
            rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hs_lt]
          have hhead_nd : (Rs.map (fun k => s + r * k)).Nodup :=
            hRs_nd.map fun a b hab => Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_left_cancel hab)
          have hdisj : List.Disjoint (Rs.map (fun k => s + r * k)) rest := by
            intro x hx1 hx2
            have h1 := hhead_mod x hx1
            have h2 := hrest_mod x hx2
            exact hs_nmem (h1 ▸ h2)
          refine ⟨hhead_nd.append hrest_nd hdisj, ?_, ?_, ?_, ?_⟩
          · intro x hx
            rw [List.mem_append] at hx
            rcases hx with hx | hx
            · rw [List.mem_map] at hx
              obtain ⟨k, hk, rfl⟩ := hx
              have := hRs_lt k hk
              nlinarith
            · exact hrest_lt x hx
          · intro x hx
            rw [List.mem_append] at hx
            rcases hx with hx | hx
            · exact (hhead_mod x hx) ▸ List.mem_cons_self ..
            · exact List.mem_cons_of_mem s (hrest_mod x hx)
          · intro p hp hpmod
            rw [List.mem_cons] at hpmod
            rcases hpmod with hps_eq | hpss
            · rw [List.mem_append]
              left
              have hdiv_mem : p / r ∈ Rs := hRs_pins (p / r) (List.mem_map.mpr
                ⟨p, List.mem_filter.mpr ⟨hp, by simpa using hps_eq⟩, rfl⟩)
              rw [List.mem_map]
              refine ⟨p / r, hdiv_mem, ?_⟩
              have := Nat.mod_add_div p r
              omega
            · exact List.mem_append_right _ (hrest_pins p hp hpss)
          · intro s' hs'
            rw [List.mem_cons] at hs'
            rcases hs' with heq | hs'
            · rw [heq]
              have hfilt : ((Rs.map (fun k => s + r * k) ++ rest).toFinset.filter (· % r = s)).image
                  (· / r) = Rs.toFinset := by
                ext k
                simp only [Finset.mem_image, Finset.mem_filter, List.mem_toFinset,
                  List.mem_append, List.mem_map]
                constructor
                · rintro ⟨x, ⟨hx | hx, hxm⟩, rfl⟩
                  · obtain ⟨k', hk', rfl⟩ := hx
                    rw [Nat.add_mul_div_left s k' (by omega), Nat.div_eq_of_lt hs_lt, zero_add]
                    exact hk'
                  · exfalso; exact hs_nmem (hxm ▸ hrest_mod x hx)
                · intro hk
                  refine ⟨s + r * k, ⟨Or.inl ⟨k, hk, rfl⟩, ?_⟩, ?_⟩
                  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hs_lt]
                  · rw [Nat.add_mul_div_left s k (by omega), Nat.div_eq_of_lt hs_lt, zero_add]
              rwa [hfilt]
            · have hne_s : s' ≠ s := fun heq => hs_nmem (heq ▸ hs')
              have hfilt : ((Rs.map (fun k => s + r * k) ++ rest).toFinset.filter (· % r = s')).image
                  (· / r) = (rest.toFinset.filter (· % r = s')).image (· / r) := by
                ext k
                simp only [Finset.mem_image, Finset.mem_filter, List.mem_toFinset, List.mem_append]
                constructor
                · rintro ⟨x, ⟨hx | hx, hxm⟩, rfl⟩
                  · exfalso; exact hne_s (hxm.symm.trans (hhead_mod x hx))
                  · exact ⟨x, ⟨hx, hxm⟩, rfl⟩
                · rintro ⟨x, ⟨hx, hxm⟩, rfl⟩
                  exact ⟨x, ⟨Or.inr hx, hxm⟩, rfl⟩
              rw [hfilt]
              exact hrest_lc s' hs'
    · intro hwits
      have hf_some : (f ps).isSome := by
        apply hf_comp ps hps_lt
        obtain ⟨R_wit, h1, h2, h3⟩ := hwits s (List.mem_cons_self ..)
        refine ⟨R_wit, h1, h2, fun p hp => ?_⟩
        rw [List.mem_map] at hp
        obtain ⟨q, hq, rfl⟩ := hp
        rw [List.mem_filter] at hq
        exact h3 q hq.1 (by simpa using hq.2)
      have hrest_some : (extendSlices r pins f ss).isSome :=
        ih_comp (fun s' hs' => hwits s' (List.mem_cons_of_mem s hs'))
      obtain ⟨Rs, hRs⟩ := Option.isSome_iff_exists.mp hf_some
      obtain ⟨rest, hrest⟩ := Option.isSome_iff_exists.mp hrest_some
      dsimp [extendSlices]
      rw [hRs, hrest]
      simp

private theorem extendResiduesFuel_spec (n : ℕ) :
    ∀ (fuel : ℕ) (_ : 1 ≤ n) (_ : n ≤ fuel) (P₀ Q₀ pins : List ℕ)
      (_ : IsIntervalFact n P₀.toFinset Q₀.toFinset)
      (_ : ∀ p ∈ pins, p < n),
      (∀ R, extendResiduesFuel fuel n P₀ Q₀ pins = some R →
        R.Nodup ∧ (∀ r ∈ R, r < n) ∧ IsLiftedComplement n P₀.toFinset R.toFinset ∧
        ∀ p ∈ pins, p ∈ R) ∧
      ((∃ R_wit : Finset ℕ, (∀ r ∈ R_wit, r < n) ∧ IsLiftedComplement n P₀.toFinset R_wit ∧
          ∀ p ∈ pins, p ∈ R_wit) →
        (extendResiduesFuel fuel n P₀ Q₀ pins).isSome) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro fuel hn hn_fuel P₀ Q₀ pins hPQ hpins
    rcases fuel with _ | fuel
    · omega
    have h0P : 0 ∈ P₀.toFinset := hPQ.zero_mem_left hn
    have h0Q : 0 ∈ Q₀.toFinset := hPQ.zero_mem_right hn
    have hn_ne0 : n ≠ 0 := by omega
    by_cases hn1 : n = 1
    · subst hn1
      obtain ⟨hP1, _⟩ := hPQ.of_one
      have heq_fn : extendResiduesFuel (fuel + 1) 1 P₀ Q₀ pins = some [0] := by
        simp [extendResiduesFuel]
      rw [heq_fn]
      constructor
      · intro R hR
        simp only [Option.some.injEq] at hR
        subst hR
        refine ⟨by decide, fun r hr => by simp at hr; omega, ?_, ?_⟩
        · rw [hP1]
          refine ⟨by simp, fun y₁ hy₁ p₁ hp₁ y₂ hy₂ p₂ hp₂ _ => ?_⟩
          simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
            Finset.mem_singleton] at hy₁ hp₁ hy₂ hp₂
          exact ⟨hy₁.trans hy₂.symm, hp₁.trans hp₂.symm⟩
        · intro p hp
          have := hpins p hp
          simp [show p = 0 by omega]
      · intro _; simp
    · have hn2 : 2 ≤ n := by omega
      by_cases hP_all : P₀.all (· == 0)
      · have hP0 : P₀.toFinset = {0} := (list_all_eq_zero_iff P₀ h0P).mp hP_all
        have heq_fn : extendResiduesFuel (fuel + 1) n P₀ Q₀ pins = some (List.range n) := by
          simp [extendResiduesFuel, hn_ne0, hn1, hP_all]
        rw [heq_fn]
        constructor
        · intro R hR
          simp only [Option.some.injEq] at hR
          subst hR
          refine ⟨List.nodup_range, fun r hr => List.mem_range.mp hr, ?_, ?_⟩
          · rw [hP0]
            have hQ_range : Q₀.toFinset = Finset.range n :=
              hPQ.eq_trivial_of_left_singleton hn hP0
            have hlc := IsLiftedComplement.of_isIntervalFact hn hPQ
            rw [hP0, hQ_range] at hlc
            simpa [List.toFinset_range] using hlc
          · intro p hp
            exact List.mem_range.mpr (hpins p hp)
        · intro _; simp
      · have hP_ne0 : P₀.toFinset ≠ {0} := by
          intro h
          exact hP_all ((list_all_eq_zero_iff P₀ h0P).mpr h)
        by_cases hQ_all : Q₀.all (· == 0)
        · have hQ0 : Q₀.toFinset = {0} := (list_all_eq_zero_iff Q₀ h0Q).mp hQ_all
          have hP_range : P₀.toFinset = Finset.range n :=
            hPQ.eq_trivial_of_right_singleton hn hQ0
          have heq_fn : extendResiduesFuel (fuel + 1) n P₀ Q₀ pins =
              if pins.dedup.length ≤ 1 then some (if pins.dedup.isEmpty then [0] else pins.dedup)
              else none := by
            simp [extendResiduesFuel, hn_ne0, hn1, hP_all, hQ_all]
          rw [heq_fn]
          constructor
          · intro R hR
            by_cases hlen : pins.dedup.length ≤ 1
            · rw [ite_eq_left hlen] at hR
              simp only [Option.some.injEq] at hR
              subst hR
              have hsingle : ∃ r₀ < n, (if pins.dedup.isEmpty then [0] else pins.dedup) = [r₀] ∧
                  ∀ p ∈ pins, p = r₀ := by
                rcases hd : pins.dedup with _ | ⟨a, t⟩
                · refine ⟨0, by omega, by simp, fun p hp => ?_⟩
                  have : p ∈ pins.dedup := List.mem_dedup.mpr hp
                  rw [hd] at this; simp at this
                · have ht : t = [] := by
                    rw [hd, List.length_cons] at hlen
                    exact List.length_eq_zero_iff.mp (by omega)
                  subst ht
                  refine ⟨a, hpins a (List.mem_dedup.mp (hd ▸ List.mem_cons_self ..)),
                    rfl, fun p hp => ?_⟩
                  have hp' : p ∈ pins.dedup := List.mem_dedup.mpr hp
                  rw [hd] at hp'
                  simpa using hp'
              obtain ⟨r₀, hr₀, hReq, hpins_eq⟩ := hsingle
              rw [hReq]
              refine ⟨List.nodup_singleton r₀,
                fun r hr => by simp only [List.mem_singleton] at hr; omega, ?_, ?_⟩
              · rw [hP_range]
                refine ⟨by simp, fun y₁ hy₁ p₁ hp₁ y₂ hy₂ p₂ hp₂ heqm => ?_⟩
                simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
                  Finset.mem_singleton] at hy₁ hy₂
                rw [hy₁, hy₂] at heqm ⊢
                rw [Finset.mem_range] at hp₁ hp₂
                have h1 : (r₀ + p₁) % n = (r₀ + p₂) % n → p₁ = p₂ := by
                  intro heq
                  rcases lt_or_ge (r₀ + p₁) n with hlt1 | hge1 <;>
                    rcases lt_or_ge (r₀ + p₂) n with hlt2 | hge2
                  · rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at heq; omega
                  · rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_sub_mod hge2,
                      Nat.mod_eq_of_lt (by omega)] at heq; omega
                  · rw [Nat.mod_eq_sub_mod hge1, Nat.mod_eq_of_lt (by omega),
                      Nat.mod_eq_of_lt hlt2] at heq; omega
                  · rw [Nat.mod_eq_sub_mod hge1, Nat.mod_eq_of_lt (by omega),
                      Nat.mod_eq_sub_mod hge2, Nat.mod_eq_of_lt (by omega)] at heq; omega
                exact ⟨rfl, h1 heqm⟩
              · intro p hp; simp [hpins_eq p hp]
            · rw [ite_eq_right hlen] at hR; simp at hR
          · rintro ⟨R_wit, hR_lt, hR_lc, hR_pins⟩
            have hR_card : R_wit.card = 1 := by
              have hm := hR_lc.1
              rw [hP_range, Finset.card_range] at hm
              nlinarith
            obtain ⟨r₀, hr₀⟩ := Finset.card_eq_one.mp hR_card
            have hdedup_sub : ∀ p ∈ pins.dedup, p = r₀ := by
              intro p hp
              have := hR_pins p (List.mem_dedup.mp hp)
              rwa [hr₀, Finset.mem_singleton] at this
            have hlen : pins.dedup.length ≤ 1 := by
              rcases hd : pins.dedup with _ | ⟨a, t⟩
              · simp
              · have ht_empty : t = [] := by
                  by_contra hne
                  obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil t hne
                  have ha_eq := hdedup_sub a (hd ▸ List.mem_cons_self ..)
                  have hb_eq := hdedup_sub b (hd ▸ List.mem_cons_of_mem a hb)
                  have hnd := List.nodup_dedup pins
                  rw [hd, List.nodup_cons] at hnd
                  exact hnd.1 (ha_eq ▸ hb_eq ▸ hb)
                simp [ht_empty]
            simp [hlen]
        · have hQ_ne0 : Q₀.toFinset ≠ {0} := by
            intro h
            exact hQ_all ((list_all_eq_zero_iff Q₀ h0Q).mpr h)
          by_cases h1P : 1 ∈ P₀
          · have h1P_fin : 1 ∈ P₀.toFinset := List.mem_toFinset.mpr h1P
            obtain ⟨r, hr2, hdvd, P₀', Q₀', hPQ', hPeq, hQeq, hQnz, hr_min⟩ :=
              interval_factorization_step_left hn2 hPQ h1P_fin hQ_ne0
            have hfilt_eq : (Q₀.filter (· != 0)).toFinset = Q₀.toFinset.erase 0 := by
              ext x; simp [Finset.mem_erase, and_comm]
            have hfilt_ne : (Q₀.filter (· != 0)).toFinset.Nonempty := by rwa [hfilt_eq]
            have hfilt_lt : ∀ x ∈ Q₀.filter (· != 0), x < n := fun x hx =>
              hPQ.lt_of_mem_right hn (List.mem_toFinset.mpr (List.mem_filter.mp hx).1)
            have hr_fold : (Q₀.filter (· != 0)).foldl min n = r := by
              rw [list_foldl_min_eq_min' _ n hfilt_ne hfilt_lt]
              simp only [hr_min, hfilt_eq]
            have hr_lt : r < n := by
              have hmem := Finset.min'_mem (Q₀.toFinset.erase 0) hQnz
              rw [← hr_min] at hmem
              exact hPQ.lt_of_mem_right hn (Finset.mem_erase.mp hmem).2
            have hcond : 2 ≤ r ∧ r < n ∧ n % r = 0 :=
              ⟨hr2, hr_lt, Nat.mod_eq_zero_of_dvd hdvd⟩
            have hm_pos : 1 ≤ n / r := by
              obtain ⟨k, rfl⟩ := hdvd
              have hk : 1 ≤ k := Nat.pos_of_ne_zero fun h0 => by subst h0; simp at hn
              rwa [Nat.mul_div_cancel_left k (by omega)]
            have hm_lt : n / r < n := Nat.div_lt_self (by omega) (by omega)
            have hm_fuel : n / r ≤ fuel := by omega
            have hP'_fin : ((P₀.filter (fun i => i % r == 0)).map (· / r)).toFinset = P₀' := by
              ext k
              simp only [List.mem_toFinset, List.mem_map, List.mem_filter, beq_iff_eq]
              constructor
              · rintro ⟨i, ⟨hi, him⟩, rfl⟩
                have hi' : i ∈ P₀.toFinset := List.mem_toFinset.mpr hi
                rw [hPeq, Finset.mem_image] at hi'
                obtain ⟨⟨s, p'⟩, hsp, rfl⟩ := hi'
                rw [Finset.mem_product, Finset.mem_range] at hsp
                rw [Nat.add_mul_div_left s p' (by omega), Nat.div_eq_of_lt hsp.1, zero_add]
                exact hsp.2
              · intro hk
                have hmem : 0 + r * k ∈ P₀.toFinset := by
                  rw [hPeq, Finset.mem_image]
                  exact ⟨(0, k), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), hk⟩, rfl⟩
                rw [List.mem_toFinset] at hmem
                exact ⟨r * k, ⟨by simpa using hmem, by simp⟩, Nat.mul_div_cancel_left k (by omega)⟩
            have hQ'_fin : (Q₀.map (· / r)).toFinset = Q₀' := by
              ext k
              simp only [List.mem_toFinset, List.mem_map]
              constructor
              · rintro ⟨j, hj, rfl⟩
                have hj' : j ∈ Q₀.toFinset := List.mem_toFinset.mpr hj
                rw [hQeq, Finset.mem_image] at hj'
                obtain ⟨q', hq', rfl⟩ := hj'
                rwa [Nat.mul_div_cancel_left q' (by omega)]
              · intro hk
                have hmem : r * k ∈ Q₀.toFinset := by rw [hQeq]; exact Finset.mem_image_of_mem _ hk
                rw [List.mem_toFinset] at hmem
                exact ⟨r * k, hmem, Nat.mul_div_cancel_left k (by omega)⟩
            have hPQ'_fin : IsIntervalFact (n / r)
                ((P₀.filter (fun i => i % r == 0)).map (· / r)).toFinset
                (Q₀.map (· / r)).toFinset := by
              rwa [hP'_fin, hQ'_fin]
            rcases pins with _ | ⟨p₀, pins_tl⟩
            · have heq_fn : extendResiduesFuel (fuel + 1) n P₀ Q₀ [] =
                  (extendResiduesFuel fuel (n / r)
                    ((P₀.filter (fun i => i % r == 0)).map (· / r)) (Q₀.map (· / r)) []).map
                    (List.map (fun k => r * k)) := by
                dsimp only [extendResiduesFuel]
                rw [ite_eq_right hn_ne0, ite_eq_right hn1, ite_eq_right (by simpa using hP_all),
                  ite_eq_right (by simpa using hQ_all), ite_eq_left h1P, hr_fold, ite_eq_left hcond]
              rw [heq_fn]
              obtain ⟨ih_sound, ih_comp⟩ :=
                ih (n / r) hm_lt fuel hm_pos hm_fuel _ _ [] hPQ'_fin (by simp)
              constructor
              · intro R hR
                cases hsub : extendResiduesFuel fuel (n / r)
                    ((P₀.filter (fun i => i % r == 0)).map (· / r)) (Q₀.map (· / r)) [] with
                | none => rw [hsub] at hR; simp at hR
                | some R' =>
                  rw [hsub] at hR
                  simp only [Option.map_some, Option.some.injEq] at hR
                  subst hR
                  obtain ⟨hR'_nd, hR'_lt, hR'_lc, _⟩ := ih_sound R' hsub
                  refine ⟨hR'_nd.map fun a b hab => Nat.eq_of_mul_eq_mul_left (by omega) hab,
                    fun x hx => ?_, ?_, by simp⟩
                  · rw [List.mem_map] at hx
                    obtain ⟨k, hk, rfl⟩ := hx
                    have := hR'_lt k hk
                    have hmul := Nat.mul_div_cancel' hdvd
                    nlinarith
                  · rw [hPeq]
                    refine (liftedComplement_block_left_iff hn hr2 hdvd hPQ' _).mpr
                      ⟨0, by omega, ?_, ?_⟩
                    · intro y hy
                      rw [List.mem_toFinset, List.mem_map] at hy
                      obtain ⟨k, _, rfl⟩ := hy
                      simp
                    · have himg : ((R'.map (fun k => r * k)).toFinset.image (· / r)) = R'.toFinset := by
                        ext k
                        simp only [Finset.mem_image, List.mem_toFinset, List.mem_map]
                        constructor
                        · rintro ⟨x, ⟨k', hk', rfl⟩, rfl⟩
                          rwa [Nat.mul_div_cancel_left k' (by omega)]
                        · intro hk
                          exact ⟨r * k, ⟨k, hk, rfl⟩, Nat.mul_div_cancel_left k (by omega)⟩
                      rw [himg]
                      rwa [hP'_fin] at hR'_lc
              · rintro ⟨R_wit, hR_lt, hR_lc, _⟩
                have hR_lc' := hR_lc
                rw [hPeq] at hR_lc'
                obtain ⟨_, _, _, hR'_lc⟩ :=
                  (liftedComplement_block_left_iff hn hr2 hdvd hPQ' R_wit).mp hR_lc'
                have hsome : (extendResiduesFuel fuel (n / r)
                    ((P₀.filter (fun i => i % r == 0)).map (· / r)) (Q₀.map (· / r)) []).isSome := by
                  apply ih_comp
                  refine ⟨R_wit.image (· / r), fun k hk => ?_, ?_, by simp⟩
                  · rw [Finset.mem_image] at hk
                    obtain ⟨y, hy, rfl⟩ := hk
                    exact (Nat.div_lt_iff_lt_mul (by omega)).mpr
                      (by rw [mul_comm, Nat.mul_div_cancel' hdvd]; exact hR_lt y hy)
                  · rwa [hP'_fin]
                obtain ⟨R', hR'⟩ := Option.isSome_iff_exists.mp hsome
                rw [hR']
                simp
            · set pins' := p₀ :: pins_tl
              set s₀ := p₀ % r
              have hs₀_lt : s₀ < r := Nat.mod_lt p₀ (by omega)
              have heq_fn : extendResiduesFuel (fuel + 1) n P₀ Q₀ pins' =
                  if pins'.all (fun p => p % r == s₀) then
                    (extendResiduesFuel fuel (n / r)
                      ((P₀.filter (fun i => i % r == 0)).map (· / r)) (Q₀.map (· / r))
                      ((pins'.map (· / r)).dedup)).map (List.map (fun k => s₀ + r * k))
                  else none := by
                dsimp only [extendResiduesFuel]
                rw [ite_eq_right hn_ne0, ite_eq_right hn1, ite_eq_right (by simpa using hP_all),
                  ite_eq_right (by simpa using hQ_all), ite_eq_left h1P, hr_fold, ite_eq_left hcond]
              rw [heq_fn]
              have hpins_div_lt : ∀ q ∈ (pins'.map (· / r)).dedup, q < n / r := by
                intro q hq
                rw [List.mem_dedup, List.mem_map] at hq
                obtain ⟨p, hp, rfl⟩ := hq
                exact (Nat.div_lt_iff_lt_mul (by omega)).mpr
                  (by rw [mul_comm, Nat.mul_div_cancel' hdvd]; exact hpins p hp)
              obtain ⟨ih_sound, ih_comp⟩ :=
                ih (n / r) hm_lt fuel hm_pos hm_fuel _ _ ((pins'.map (· / r)).dedup)
                  hPQ'_fin hpins_div_lt
              constructor
              · intro R hR
                by_cases hall : pins'.all (fun p => p % r == s₀) = true
                · rw [ite_eq_left hall] at hR
                  cases hsub : extendResiduesFuel fuel (n / r)
                      ((P₀.filter (fun i => i % r == 0)).map (· / r)) (Q₀.map (· / r))
                      ((pins'.map (· / r)).dedup) with
                  | none => rw [hsub] at hR; simp at hR
                  | some R' =>
                    rw [hsub] at hR
                    simp only [Option.map_some, Option.some.injEq] at hR
                    subst hR
                    obtain ⟨hR'_nd, hR'_lt, hR'_lc, hR'_pins⟩ := ih_sound R' hsub
                    refine ⟨hR'_nd.map fun a b hab =>
                        Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_left_cancel hab),
                      fun x hx => ?_, ?_, fun p hp => ?_⟩
                    · rw [List.mem_map] at hx
                      obtain ⟨k, hk, rfl⟩ := hx
                      have := hR'_lt k hk
                      have hmul := Nat.mul_div_cancel' hdvd
                      nlinarith
                    · rw [hPeq]
                      refine (liftedComplement_block_left_iff hn hr2 hdvd hPQ' _).mpr
                        ⟨s₀, hs₀_lt, ?_, ?_⟩
                      · intro y hy
                        rw [List.mem_toFinset, List.mem_map] at hy
                        obtain ⟨k, _, rfl⟩ := hy
                        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hs₀_lt]
                      · have himg : ((R'.map (fun k => s₀ + r * k)).toFinset.image (· / r)) = R'.toFinset := by
                          ext k
                          simp only [Finset.mem_image, List.mem_toFinset, List.mem_map]
                          constructor
                          · rintro ⟨x, ⟨k', hk', rfl⟩, rfl⟩
                            rwa [Nat.add_mul_div_left s₀ k' (by omega), Nat.div_eq_of_lt hs₀_lt, zero_add]
                          · intro hk
                            exact ⟨s₀ + r * k, ⟨k, hk, rfl⟩,
                              by rw [Nat.add_mul_div_left s₀ k (by omega), Nat.div_eq_of_lt hs₀_lt, zero_add]⟩
                        rw [himg]
                        rwa [hP'_fin] at hR'_lc
                    · have hmod_p : p % r = s₀ := by
                        rw [List.all_eq_true] at hall
                        simpa using hall p hp
                      have hdiv_mem : p / r ∈ R' := hR'_pins (p / r)
                        (List.mem_dedup.mpr (List.mem_map.mpr ⟨p, hp, rfl⟩))
                      rw [List.mem_map]
                      refine ⟨p / r, hdiv_mem, ?_⟩
                      have := Nat.mod_add_div p r
                      omega
                · rw [ite_eq_right hall] at hR; simp at hR
              · rintro ⟨R_wit, hR_lt, hR_lc, hR_pins⟩
                have hR_lc' := hR_lc
                rw [hPeq] at hR_lc'
                obtain ⟨s_wit, hs_wit_lt, hs_wit_mod, hR'_lc⟩ :=
                  (liftedComplement_block_left_iff hn hr2 hdvd hPQ' R_wit).mp hR_lc'
                have hs_eq : s_wit = s₀ :=
                  (hs_wit_mod p₀ (hR_pins p₀ (List.mem_cons_self ..))).symm
                subst hs_eq
                have hall : pins'.all (fun p => p % r == s₀) = true := by
                  rw [List.all_eq_true]
                  intro p hp
                  simp [hs_wit_mod p (hR_pins p hp)]
                rw [ite_eq_left hall]
                have hsome : (extendResiduesFuel fuel (n / r)
                    ((P₀.filter (fun i => i % r == 0)).map (· / r)) (Q₀.map (· / r))
                    ((pins'.map (· / r)).dedup)).isSome := by
                  apply ih_comp
                  refine ⟨R_wit.image (· / r), fun k hk => ?_, ?_, fun q hq => ?_⟩
                  · rw [Finset.mem_image] at hk
                    obtain ⟨y, hy, rfl⟩ := hk
                    exact (Nat.div_lt_iff_lt_mul (by omega)).mpr
                      (by rw [mul_comm, Nat.mul_div_cancel' hdvd]; exact hR_lt y hy)
                  · rwa [hP'_fin]
                  · rw [List.mem_dedup, List.mem_map] at hq
                    obtain ⟨p, hp, rfl⟩ := hq
                    exact Finset.mem_image_of_mem _ (hR_pins p hp)
                obtain ⟨R', hR'⟩ := Option.isSome_iff_exists.mp hsome
                rw [hR']
                simp
          · have h1P_nmem : 1 ∉ P₀.toFinset := fun h => h1P (List.mem_toFinset.mp h)
            have h1Q_fin : 1 ∈ Q₀.toFinset := by
              rcases hPQ.one_mem_or hn2 with h1 | h1
              · exact absurd h1 h1P_nmem
              · exact h1
            obtain ⟨r, hr2, hdvd, Q₀', P₀', hQP', hQeq, hPeq, hPnz, hr_min⟩ :=
              interval_factorization_step_left hn2 hPQ.comm h1Q_fin hP_ne0
            have hPQ' : IsIntervalFact (n / r) P₀' Q₀' := hQP'.comm
            have hfilt_eq : (P₀.filter (· != 0)).toFinset = P₀.toFinset.erase 0 := by
              ext x; simp [Finset.mem_erase, and_comm]
            have hfilt_ne : (P₀.filter (· != 0)).toFinset.Nonempty := by rwa [hfilt_eq]
            have hfilt_lt : ∀ x ∈ P₀.filter (· != 0), x < n := fun x hx =>
              hPQ.lt_of_mem_left hn (List.mem_toFinset.mpr (List.mem_filter.mp hx).1)
            have hr_fold : (P₀.filter (· != 0)).foldl min n = r := by
              rw [list_foldl_min_eq_min' _ n hfilt_ne hfilt_lt]
              simp only [hr_min, hfilt_eq]
            have hr_lt : r < n := by
              have hmem := Finset.min'_mem (P₀.toFinset.erase 0) hPnz
              rw [← hr_min] at hmem
              exact hPQ.lt_of_mem_left hn (Finset.mem_erase.mp hmem).2
            have hcond : 2 ≤ r ∧ r < n ∧ n % r = 0 :=
              ⟨hr2, hr_lt, Nat.mod_eq_zero_of_dvd hdvd⟩
            have hm_pos : 1 ≤ n / r := by
              obtain ⟨k, rfl⟩ := hdvd
              have hk : 1 ≤ k := Nat.pos_of_ne_zero fun h0 => by subst h0; simp at hn
              rwa [Nat.mul_div_cancel_left k (by omega)]
            have hm_lt : n / r < n := Nat.div_lt_self (by omega) (by omega)
            have hm_fuel : n / r ≤ fuel := by omega
            have hP'_fin : (P₀.map (· / r)).toFinset = P₀' := by
              ext k
              simp only [List.mem_toFinset, List.mem_map]
              constructor
              · rintro ⟨i, hi, rfl⟩
                have hi' : i ∈ P₀.toFinset := List.mem_toFinset.mpr hi
                rw [hPeq, Finset.mem_image] at hi'
                obtain ⟨p', hp', rfl⟩ := hi'
                rwa [Nat.mul_div_cancel_left p' (by omega)]
              · intro hk
                have hmem : r * k ∈ P₀.toFinset := by rw [hPeq]; exact Finset.mem_image_of_mem _ hk
                rw [List.mem_toFinset] at hmem
                exact ⟨r * k, hmem, Nat.mul_div_cancel_left k (by omega)⟩
            have hQ'_fin : ((Q₀.filter (fun j => j % r == 0)).map (· / r)).toFinset = Q₀' := by
              ext k
              simp only [List.mem_toFinset, List.mem_map, List.mem_filter, beq_iff_eq]
              constructor
              · rintro ⟨j, ⟨hj, hjm⟩, rfl⟩
                have hj' : j ∈ Q₀.toFinset := List.mem_toFinset.mpr hj
                rw [hQeq, Finset.mem_image] at hj'
                obtain ⟨⟨s, q'⟩, hsq, rfl⟩ := hj'
                rw [Finset.mem_product, Finset.mem_range] at hsq
                rw [Nat.add_mul_div_left s q' (by omega), Nat.div_eq_of_lt hsq.1, zero_add]
                exact hsq.2
              · intro hk
                have hmem : 0 + r * k ∈ Q₀.toFinset := by
                  rw [hQeq, Finset.mem_image]
                  exact ⟨(0, k), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), hk⟩, rfl⟩
                rw [List.mem_toFinset] at hmem
                exact ⟨r * k, ⟨by simpa using hmem, by simp⟩, Nat.mul_div_cancel_left k (by omega)⟩
            have hPQ'_fin : IsIntervalFact (n / r)
                (P₀.map (· / r)).toFinset
                ((Q₀.filter (fun j => j % r == 0)).map (· / r)).toFinset := by
              rwa [hP'_fin, hQ'_fin]
            have heq_fn : extendResiduesFuel (fuel + 1) n P₀ Q₀ pins =
                extendSlices r pins
                  (extendResiduesFuel fuel (n / r) (P₀.map (· / r))
                    ((Q₀.filter (fun j => j % r == 0)).map (· / r)))
                  (List.range r) := by
              dsimp only [extendResiduesFuel]
              rw [ite_eq_right hn_ne0, ite_eq_right hn1, ite_eq_right (by simpa using hP_all),
                ite_eq_right (by simpa using hQ_all), ite_eq_right h1P, hr_fold, ite_eq_left hcond]
            rw [heq_fn]
            have hpins_rm : ∀ p ∈ pins, p < r * (n / r) := by
              intro p hp
              rw [Nat.mul_div_cancel' hdvd]
              exact hpins p hp
            have hf_sound : ∀ ps R, (∀ p ∈ ps, p < n / r) →
                extendResiduesFuel fuel (n / r) (P₀.map (· / r))
                  ((Q₀.filter (fun j => j % r == 0)).map (· / r)) ps = some R →
                R.Nodup ∧ (∀ k ∈ R, k < n / r) ∧ IsLiftedComplement (n / r) P₀' R.toFinset ∧
                ∀ p ∈ ps, p ∈ R := by
              intro ps R hps_lt hsome
              have hres := (ih (n / r) hm_lt fuel hm_pos hm_fuel _ _ ps hPQ'_fin hps_lt).1 R hsome
              rwa [hP'_fin] at hres
            have hf_comp : ∀ ps, (∀ p ∈ ps, p < n / r) →
                (∃ R_wit : Finset ℕ, (∀ k ∈ R_wit, k < n / r) ∧ IsLiftedComplement (n / r) P₀' R_wit ∧
                  ∀ p ∈ ps, p ∈ R_wit) →
                (extendResiduesFuel fuel (n / r) (P₀.map (· / r))
                  ((Q₀.filter (fun j => j % r == 0)).map (· / r)) ps).isSome := by
              intro ps hps_lt hwit
              apply (ih (n / r) hm_lt fuel hm_pos hm_fuel _ _ ps hPQ'_fin hps_lt).2
              rwa [hP'_fin]
            obtain ⟨hslices_sound, hslices_comp⟩ :=
              extendSlices_spec r (n / r) hr2 hm_pos P₀' pins (List.range r)
                List.nodup_range (fun s hs => List.mem_range.mp hs)
                (extendResiduesFuel fuel (n / r) (P₀.map (· / r))
                  ((Q₀.filter (fun j => j % r == 0)).map (· / r)))
                hf_sound hf_comp hpins_rm
            constructor
            · intro R hR
              obtain ⟨hR_nd, hR_lt, _, hR_pins, hR_lc⟩ := hslices_sound R hR
              refine ⟨hR_nd, fun x hx => ?_, ?_, fun p hp => ?_⟩
              · rw [← Nat.mul_div_cancel' hdvd]; exact hR_lt x hx
              · rw [hPeq]
                exact (liftedComplement_block_right_iff hn hr2 hdvd P₀' R.toFinset).mpr
                  (fun s hs => hR_lc s (List.mem_range.mpr hs))
              · exact hR_pins p hp (List.mem_range.mpr (Nat.mod_lt p (by omega)))
            · rintro ⟨R_wit, hR_lt, hR_lc, hR_pins⟩
              apply hslices_comp
              intro s hs
              rw [List.mem_range] at hs
              rw [hPeq] at hR_lc
              have hslice := (liftedComplement_block_right_iff hn hr2 hdvd P₀' R_wit).mp hR_lc s hs
              refine ⟨(R_wit.filter (· % r = s)).image (· / r), fun k hk => ?_, hslice, fun p hp hpm => ?_⟩
              · rw [Finset.mem_image] at hk
                obtain ⟨y, hy, rfl⟩ := hk
                rw [Finset.mem_filter] at hy
                exact (Nat.div_lt_iff_lt_mul (by omega)).mpr
                  (by rw [mul_comm, Nat.mul_div_cancel' hdvd]; exact hR_lt y hy.1)
              · exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hR_pins p hp, hpm⟩)

theorem extendComplement_sound {n : ℕ} (hn : 1 ≤ n) {P₀ Q₀ Y₀ Y : List ℕ} {shiftM : ℕ}
    (hPQ : IsIntervalFact n P₀.toFinset Q₀.toFinset)
    (hres : extendComplement n P₀ Q₀ Y₀ shiftM = some Y) :
    Y.Nodup ∧ IsLiftedComplement n P₀.toFinset Y.toFinset ∧
    (∀ y₀ ∈ Y₀, y₀ ∈ Y) ∧
    (∀ y ∈ Y, y ∉ Y₀ → shiftM ≤ y ∧ y < shiftM + n) ∧
    (∀ y ∈ Y, y ≤ max (Y₀.foldl max 0) (shiftM + n)) := by
  have hn0 : (n == 0) = false := by simp; omega
  dsimp [extendComplement] at hres
  rw [ite_eq_right (by simp; omega)] at hres
  split_ifs at hres with huniq
  cases hR : extendResidues n P₀ Q₀ ((Y₀.dedup.map (· % n)).dedup) with
  | none => rw [hR] at hres; simp at hres
  | some R =>
    rw [hR] at hres
    simp only [Option.map_some, Option.some.injEq] at hres
    subst hres
    have hpins_lt : ∀ p ∈ (Y₀.dedup.map (· % n)).dedup, p < n := by
      intro p hp
      rw [List.mem_dedup, List.mem_map] at hp
      obtain ⟨y, _, rfl⟩ := hp
      exact Nat.mod_lt y (by omega)
    obtain ⟨hR_nd, hR_lt, hR_lc, hR_pins⟩ :=
      (extendResiduesFuel_spec n n hn le_rfl P₀ Q₀ ((Y₀.dedup.map (· % n)).dedup) hPQ hpins_lt).1
        R hR
    let f : ℕ → ℕ := fun r =>
      match Y₀.dedup.find? (fun y => y % n == r) with
      | some y => y
      | none => liftAbove n shiftM r
    have hf_mod : ∀ r ∈ R, f r % n = r := by
      intro r hr
      dsimp [f]
      cases hfind : Y₀.dedup.find? (fun y => y % n == r) with
      | none => exact (liftAbove_spec hn (hR_lt r hr)).1
      | some y =>
        have hp := List.find?_some hfind
        simpa using hp
    have hf_inj : ∀ r₁ ∈ R, ∀ r₂ ∈ R, f r₁ = f r₂ → r₁ = r₂ := by
      intro r₁ hr₁ r₂ hr₂ heq
      exact (hf_mod r₁ hr₁).symm.trans ((congrArg (· % n) heq).trans (hf_mod r₂ hr₂))
    have hY_nd : (R.map f).Nodup := hR_nd.map_on hf_inj
    have hY_lc : IsLiftedComplement n P₀.toFinset (R.map f).toFinset := by
      have himg : (R.map f).toFinset = R.toFinset.image f := by
        ext x; simp
      rw [himg]
      exact hR_lc.lift_mod_congr hn f (fun r hr => by
        rw [List.mem_toFinset] at hr
        rw [hf_mod r hr, Nat.mod_eq_of_lt (hR_lt r hr)])
    have hY₀_mem : ∀ y₀ ∈ Y₀, y₀ ∈ R.map f := by
      intro y₀ hy₀
      have hy₀' : y₀ ∈ Y₀.dedup := List.mem_dedup.mpr hy₀
      have hr_mem : y₀ % n ∈ R :=
        hR_pins (y₀ % n) (List.mem_dedup.mpr (List.mem_map.mpr ⟨y₀, hy₀', rfl⟩))
      rw [List.mem_map]
      refine ⟨y₀ % n, hr_mem, ?_⟩
      dsimp [f]
      cases hfind : Y₀.dedup.find? (fun y => y % n == y₀ % n) with
      | none =>
        exfalso
        exact (List.find?_eq_none.mp hfind y₀ hy₀') (by simp)
      | some y =>
        have hy_mem := List.mem_of_find?_eq_some hfind
        have hy_mod : y % n = y₀ % n := by simpa using List.find?_some hfind
        rw [List.all_eq_true] at huniq
        have hpair := huniq y hy_mem
        rw [List.all_eq_true] at hpair
        have hcheck := hpair y₀ hy₀'
        simp [hy_mod] at hcheck
        exact hcheck
    have hnew_bound : ∀ y ∈ R.map f, y ∉ Y₀ → shiftM ≤ y ∧ y < shiftM + n := by
      intro y hy hy_nmem
      rw [List.mem_map] at hy
      obtain ⟨r, hr, rfl⟩ := hy
      dsimp [f] at hy_nmem ⊢
      cases hfind : Y₀.dedup.find? (fun y => y % n == r) with
      | none =>
        exact ⟨(liftAbove_spec hn (hR_lt r hr)).2.1, (liftAbove_spec hn (hR_lt r hr)).2.2⟩
      | some y' =>
        rw [hfind] at hy_nmem
        exact absurd (List.mem_dedup.mp (List.mem_of_find?_eq_some hfind)) hy_nmem
    have hmax_bound : ∀ y ∈ R.map f, y ≤ max (Y₀.foldl max 0) (shiftM + n) := by
      intro y hy
      by_cases hy0 : y ∈ Y₀
      · have hle : ∀ (L : List ℕ) (acc : ℕ), y ∈ L → y ≤ L.foldl max acc := by
          intro L acc hyL
          induction L generalizing acc with
          | nil => simp at hyL
          | cons a t ih =>
            rw [List.foldl_cons]
            rw [List.mem_cons] at hyL
            rcases hyL with rfl | hyL
            · have hacc : ∀ (M : List ℕ) (x : ℕ), x ≤ M.foldl max x := by
                intro M
                induction M with
                | nil => intro x; exact le_rfl
                | cons b s ihM => intro x; exact le_trans (le_max_left x b) (ihM (max x b))
              exact le_trans (le_max_right acc y) (hacc t (max acc y))
            · exact ih (max acc a) hyL
        exact le_trans (hle Y₀ 0 hy0) (le_max_left _ _)
      · have := (hnew_bound y hy hy0).2
        omega
    exact ⟨hY_nd, hY_lc, hY₀_mem, hnew_bound, hmax_bound⟩

theorem extendComplement_iff {n : ℕ} (hn : 1 ≤ n) {P₀ Q₀ Y₀ : List ℕ} {shiftM : ℕ}
    (hPQ : IsIntervalFact n P₀.toFinset Q₀.toFinset) :
    (∃ Y : List ℕ, extendComplement n P₀ Q₀ Y₀ shiftM = some Y) ↔
      ∃ Y_wit : Finset ℕ, IsLiftedComplement n P₀.toFinset Y_wit ∧ ∀ y₀ ∈ Y₀, y₀ ∈ Y_wit := by
  constructor
  · rintro ⟨Y, hY⟩
    obtain ⟨_, hlc, hmem, _⟩ := extendComplement_sound hn hPQ hY
    exact ⟨Y.toFinset, hlc, fun y₀ hy₀ => List.mem_toFinset.mpr (hmem y₀ hy₀)⟩
  · rintro ⟨Y_wit, hY_lc, hY_mem⟩
    have huniq : Y₀.dedup.all
        (fun y₁ => Y₀.dedup.all (fun y₂ => (y₁ % n != y₂ % n) || (y₁ == y₂))) = true := by
      rw [List.all_eq_true]
      intro y₁ hy₁
      rw [List.all_eq_true]
      intro y₂ hy₂
      by_cases hm : y₁ % n = y₂ % n
      · have heq := hY_lc.mod_inj_right hn (hY_mem y₁ (List.mem_dedup.mp hy₁))
          (hY_mem y₂ (List.mem_dedup.mp hy₂)) hm
        simp [heq]
      · simp [hm]
    have hpins_lt : ∀ p ∈ (Y₀.dedup.map (· % n)).dedup, p < n := by
      intro p hp
      rw [List.mem_dedup, List.mem_map] at hp
      obtain ⟨y, _, rfl⟩ := hp
      exact Nat.mod_lt y (by omega)
    have hsome : (extendResidues n P₀ Q₀ ((Y₀.dedup.map (· % n)).dedup)).isSome := by
      apply (extendResiduesFuel_spec n n hn le_rfl P₀ Q₀ _ hPQ hpins_lt).2
      refine ⟨Y_wit.image (· % n), fun r hr => ?_, ?_, fun p hp => ?_⟩
      · rw [Finset.mem_image] at hr
        obtain ⟨y, _, rfl⟩ := hr
        exact Nat.mod_lt y (by omega)
      · exact hY_lc.lift_mod_congr hn (· % n) (fun y _ => Nat.mod_mod y n)
      · rw [List.mem_dedup, List.mem_map] at hp
        obtain ⟨y, hy, rfl⟩ := hp
        exact Finset.mem_image_of_mem _ (hY_mem y (List.mem_dedup.mp hy))
    obtain ⟨R, hR⟩ := Option.isSome_iff_exists.mp hsome
    refine ⟨R.map (fun r => match Y₀.dedup.find? (fun y => y % n == r) with
      | some y => y
      | none => liftAbove n shiftM r), ?_⟩
    dsimp [extendComplement]
    rw [ite_eq_right (by simp; omega), ite_eq_left huniq, hR]
    rfl

end SharpCubicCodeCompletion



