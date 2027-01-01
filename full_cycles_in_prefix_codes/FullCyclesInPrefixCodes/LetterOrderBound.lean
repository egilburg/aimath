module

public import FullCyclesInPrefixCodes.Defs
public import FullCyclesInPrefixCodes.CodeFoundations
public import FullCyclesInPrefixCodes.ThreeCycleGen
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Prime.Basic

@[expose] public section

set_option autoImplicit false

/-!
# Flower-automaton letter cycle, Equation (3), order lower bound `m ≥ 2d`, and Condition (4)

Formalizes:
- §8.1: For any finite maximal code `X` of degree `d` and any letter `a` of order `m` in the
  flower automaton, there exist an idempotent `e` (power of `a`), its `m` fixed points `S ≃ ZMod m`
  on which `a` acts by rotation `+1`, a minimal-ideal idempotent `f ∈ eKe` with `d` fixed points
  `D ⊆ S`, and nonempty subsets `R_x, C_y ⊆ ZMod m` (`x, y ∈ D`) such that:
  - `R = ⋃_x R_x` and `C = ⋃_y C_y` are disjoint unions,
  - `R_x ⊕ C = ZMod m = R ⊕ C_y` for every `x, y ∈ D` (Equation (3)),
  - `|R_x| = r`, `|C_y| = c` independent of `x, y`, so `m = d * r * c` and `d ∣ m`,
  - for each shift `t : ZMod m`, the permutation `g_t ∈ G(X)` satisfies
    `g_t x = y ↔ ∃ i ∈ R_x, ∃ j ∈ C_y, i + j = t`.
- §8.1: If `m = d`, then `g_1` is a `d`-cycle, so **every letter of any arbitrary finite maximal
  code whose group has no full cycle has order `m ≥ 2d`**.
- §9: Condition (4) holds:
  1. For every finite maximal prefix code (using a minimal-rank word followed by a high power
     of a letter of order `m` in the complete DFA).
  2. For any arbitrary finite maximal code whenever some letter order `m` satisfies `(m / d).Prime`
     (so `r = 1` or `c = 1` in Equation (3)).
-/

namespace FullCyclesInPrefixCodes

open Equiv Equiv.Perm

/-! ### Abstract double cyclic factorization (Equation (3)) -/

/-- A subset sum decomposition `A ⊕ B = ZMod m` (unique expression of every element). -/
def IsCyclicFactorization (m : ℕ) (A B : Finset (ZMod m)) : Prop :=
  ∀ t : ZMod m, ∃! p : ZMod m × ZMod m, p.1 ∈ A ∧ p.2 ∈ B ∧ p.1 + p.2 = t

theorem isCyclicFactorization_card_mul {m : ℕ} [NeZero m] {A B : Finset (ZMod m)}
    (h : IsCyclicFactorization m A B) : A.card * B.card = m := by
  have hbij : Function.Bijective (fun p : A × B => p.1.1 + p.2.1) := by
    constructor
    · intro p q hpq
      obtain ⟨r, hr, huniq⟩ := h (p.1.1 + p.2.1)
      have hp : (p.1.1, p.2.1) = r := huniq (p.1.1, p.2.1) ⟨p.1.2, p.2.2, rfl⟩
      have hq : (q.1.1, q.2.1) = r := huniq (q.1.1, q.2.1) ⟨q.1.2, q.2.2, hpq.symm⟩
      have heq := hp.trans hq.symm
      exact Prod.ext (Subtype.ext (congrArg Prod.fst heq)) (Subtype.ext (congrArg Prod.snd heq))
    · intro t
      obtain ⟨⟨a, b⟩, ⟨ha, hb, hab⟩, _⟩ := h t
      exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), hab⟩
  have := Fintype.card_of_bijective hbij
  simpa [Fintype.card_prod, ZMod.card] using this

/-- Equation (3): a double cyclic factorization of `ZMod m` associated to a subgroup `G ≤ Perm Ω`. -/
structure DoubleCyclicFactorization (m : ℕ) [NeZero m] {Ω : Type*} [Fintype Ω]
    (G : Subgroup (Perm Ω)) where
  R : Ω → Finset (ZMod m)
  C : Ω → Finset (ZMod m)
  Rdisj : Pairwise fun x₁ x₂ => Disjoint (R x₁) (R x₂)
  Cdisj : Pairwise fun y₁ y₂ => Disjoint (C y₁) (C y₂)
  pos : Ω → ZMod m
  pos_R : ∀ x : Ω, -pos x ∈ R x
  pos_C : ∀ x : Ω, pos x ∈ C x
  factorR : ∀ x : Ω, IsCyclicFactorization m (R x) (Finset.univ.biUnion C)
  factorC : ∀ y : Ω, IsCyclicFactorization m (Finset.univ.biUnion R) (C y)
  g : ZMod m → Perm Ω
  g_mem : ∀ t : ZMod m, g t ∈ G
  g_spec : ∀ (t : ZMod m) (x y : Ω),
    g t x = y ↔ ∃ i ∈ R x, ∃ j ∈ C y, i + j = t

/-- Constant row and column sizes `r, c` with `m = d * r * c`, and `d ∣ m`. -/
theorem DoubleCyclicFactorization.sizes {m : ℕ} [NeZero m] {Ω : Type*} [Fintype Ω]
    [DecidableEq Ω] [Nonempty Ω] {G : Subgroup (Perm Ω)} (F : DoubleCyclicFactorization m G) :
    ∃ r c : ℕ, 0 < r ∧ 0 < c ∧
      (∀ x : Ω, (F.R x).card = r) ∧
      (∀ y : Ω, (F.C y).card = c) ∧
      m = Fintype.card Ω * r * c := by
  have hallR : ∀ x : Ω, 0 < (F.R x).card := fun x =>
    Finset.card_pos.mpr ⟨-F.pos x, F.pos_R x⟩
  have hallC : ∀ y : Ω, 0 < (F.C y).card := fun y =>
    Finset.card_pos.mpr ⟨F.pos y, F.pos_C y⟩
  have hsumR : (Finset.univ.biUnion F.R).card = ∑ x : Ω, (F.R x).card :=
    Finset.card_biUnion (fun x₁ _ x₂ _ hne => F.Rdisj hne)
  have hsumC : (Finset.univ.biUnion F.C).card = ∑ y : Ω, (F.C y).card :=
    Finset.card_biUnion (fun y₁ _ y₂ _ hne => F.Cdisj hne)
  obtain ⟨x₀⟩ := ‹Nonempty Ω›
  let r := (F.R x₀).card
  let c := (F.C x₀).card
  have hr_pos : 0 < r := hallR x₀
  have hc_pos : 0 < c := hallC x₀
  have hC_pos : 0 < (Finset.univ.biUnion F.C).card :=
    Finset.card_pos.mpr ⟨F.pos x₀, Finset.mem_biUnion.mpr ⟨x₀, Finset.mem_univ _, F.pos_C x₀⟩⟩
  have hR_pos : 0 < (Finset.univ.biUnion F.R).card :=
    Finset.card_pos.mpr ⟨-F.pos x₀, Finset.mem_biUnion.mpr ⟨x₀, Finset.mem_univ _, F.pos_R x₀⟩⟩
  have hr_eq : ∀ x : Ω, (F.R x).card = r := fun x => by
    have h1 := isCyclicFactorization_card_mul (F.factorR x)
    have h2 := isCyclicFactorization_card_mul (F.factorR x₀)
    exact Nat.eq_of_mul_eq_mul_right hC_pos (h1.trans h2.symm)
  have hc_eq : ∀ y : Ω, (F.C y).card = c := fun y => by
    have h1 := isCyclicFactorization_card_mul (F.factorC y)
    have h2 := isCyclicFactorization_card_mul (F.factorC x₀)
    exact Nat.eq_of_mul_eq_mul_left hR_pos (h1.trans h2.symm)
  refine ⟨r, c, hr_pos, hc_pos, hr_eq, hc_eq, ?_⟩
  have h1 := isCyclicFactorization_card_mul (F.factorR x₀)
  rw [hsumC] at h1
  have : ∑ y : Ω, (F.C y).card = Fintype.card Ω * c := by simp [hc_eq]
  rw [this] at h1
  calc m = r * (Fintype.card Ω * c) := h1.symm
    _ = Fintype.card Ω * r * c := by ring

/-- If `m = |Ω|` in a `DoubleCyclicFactorization`, then `g 1` is a full cycle, so `HasFullCycle G`! -/
theorem DoubleCyclicFactorization.hasFullCycle_of_eq {m : ℕ} [NeZero m]
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
    {G : Subgroup (Perm Ω)} (F : DoubleCyclicFactorization m G)
    (hm : m = Fintype.card Ω) : HasFullCycle G := by
  obtain ⟨r, c, hr_pos, hc_pos, hr_eq, hc_eq, hmul⟩ := F.sizes
  have hrc : r * c = 1 := by
    have hd_pos : 0 < Fintype.card Ω := Fintype.card_pos
    nlinarith
  have hr1 : r = 1 := by nlinarith
  have hc1 : c = 1 := by nlinarith
  have hR_sing : ∀ x : Ω, F.R x = {-F.pos x} := fun x =>
    Finset.eq_singleton_iff_unique_mem.mpr ⟨F.pos_R x, fun z hz =>
      Finset.card_le_one.mp ((hr_eq x).trans hr1).le z hz (-F.pos x) (F.pos_R x)⟩
  have hC_sing : ∀ y : Ω, F.C y = {F.pos y} := fun y =>
    Finset.eq_singleton_iff_unique_mem.mpr ⟨F.pos_C y, fun z hz =>
      Finset.card_le_one.mp ((hc_eq y).trans hc1).le z hz (F.pos y) (F.pos_C y)⟩
  have hpos_inj : Function.Injective F.pos := fun x y hxy => by
    by_contra hne
    have hdisj := F.Cdisj hne
    exact Finset.disjoint_left.mp hdisj (F.pos_C x) (hxy ▸ F.pos_C y)
  have hpos_bij : Function.Bijective F.pos :=
    (Fintype.bijective_iff_injective_and_card F.pos).mpr ⟨hpos_inj, by rw [ZMod.card, hm]⟩
  have hpos_g : ∀ (t : ZMod m) (x : Ω), F.pos (F.g t x) = t + F.pos x := fun t x => by
    have h := (F.g_spec t x (F.g t x)).mp rfl
    rw [hR_sing x, hC_sing (F.g t x)] at h
    obtain ⟨i, hi, j, hj, hij⟩ := h
    simp only [Finset.mem_singleton] at hi hj
    rw [hi, hj] at hij
    calc F.pos (F.g t x) = -F.pos x + F.pos (F.g t x) + F.pos x := by abel
      _ = t + F.pos x := by rw [hij]
  have hg_pow : ∀ (n : ℕ) (x : Ω), F.pos ((F.g 1 ^ n) x) = (n : ZMod m) + F.pos x := by
    intro n x
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Perm.mul_apply, hpos_g 1, ih, Nat.cast_succ]
      ring
  refine ⟨F.g 1, F.g_mem 1, fun x y => ?_⟩
  let d : ZMod m := F.pos y - F.pos x
  refine ⟨d.val, ?_⟩
  apply hpos_inj
  rw [hg_pow d.val x, ZMod.natCast_zmod_val]
  dsimp [d]; ring

/-- **§8.1 Lower bound**: In any `DoubleCyclicFactorization` of `ZMod m` for a group `G`
without a full cycle, `2 * |Ω| ≤ m`. -/
theorem DoubleCyclicFactorization.two_mul_card_le {m : ℕ} [NeZero m]
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
    {G : Subgroup (Perm Ω)} (F : DoubleCyclicFactorization m G)
    (hno : ¬ HasFullCycle G) : 2 * Fintype.card Ω ≤ m := by
  obtain ⟨r, c, hr_pos, hc_pos, _, _, hmul⟩ := F.sizes
  have hrc_ge2 : 2 ≤ r * c := by
    by_contra hlt
    push Not at hlt
    have hrc1 : r * c = 1 := by nlinarith
    apply hno
    exact F.hasFullCycle_of_eq (by rw [hmul, mul_assoc, hrc1, mul_one])
  calc 2 * Fintype.card Ω = Fintype.card Ω * 2 := Nat.mul_comm _ _
    _ ≤ Fintype.card Ω * (r * c) := Nat.mul_le_mul_left _ hrc_ge2
    _ = Fintype.card Ω * r * c := by ring
    _ = m := hmul.symm

/-- **§9 Prime quotient implies Condition (4)**: If a `DoubleCyclicFactorization` has
`(m / |Ω|).Prime`, then `r = 1` or `c = 1`, and Condition (4) holds! -/
theorem DoubleCyclicFactorization.satisfiesCond4_of_prime_quot {m : ℕ} [NeZero m]
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
    {G : Subgroup (Perm Ω)} (F : DoubleCyclicFactorization m G)
    (hprime : (m / Fintype.card Ω).Prime) : SatisfiesCond4 G := by
  obtain ⟨r, c, hr_pos, hc_pos, hr_eq, hc_eq, hmul⟩ := F.sizes
  have hquot : m / Fintype.card Ω = r * c := by
    have hd : 0 < Fintype.card Ω := Fintype.card_pos
    have : m = Fintype.card Ω * (r * c) := by rw [hmul]; ring
    rw [this, Nat.mul_div_cancel_left _ hd]
  rw [hquot] at hprime
  have hrc1 : r = 1 ∨ c = 1 := by
    rcases hprime.eq_one_or_self_of_dvd r ⟨c, rfl⟩ with h | h
    · left; exact h
    · right
      have : r * c = r * 1 := by rw [mul_one, ← h]
      exact mul_left_cancel₀ hr_pos.ne' this
  rcases hrc1 with hr1 | hc1
  · -- `r = 1`: `R_x = {-pos x}` and the `C_y` partition `ZMod m`. Define `F(t) = y` for `t ∈ C_y`.
    have hR_sing : ∀ x : Ω, F.R x = {-F.pos x} := fun x =>
      Finset.eq_singleton_iff_unique_mem.mpr ⟨F.pos_R x, fun z hz =>
        Finset.card_le_one.mp ((hr_eq x).trans hr1).le z hz (-F.pos x) (F.pos_R x)⟩
    have hcov : ∀ t : ZMod m, ∃ y : Ω, t ∈ F.C y := fun t => by
      obtain ⟨x₀⟩ := ‹Nonempty Ω›
      obtain ⟨⟨i, j⟩, ⟨hi, hj, hij⟩, _⟩ := F.factorR x₀ (t + (-F.pos x₀))
      dsimp only at hi hj hij
      rw [hR_sing x₀, Finset.mem_singleton] at hi
      subst hi
      have hjt : j = t := by
        calc j = -F.pos x₀ + j + F.pos x₀ := by abel
          _ = t + (-F.pos x₀) + F.pos x₀ := by rw [hij]
          _ = t := by abel
      subst hjt
      exact Finset.mem_biUnion.mp hj |> fun ⟨y, _, hy⟩ => ⟨y, hy⟩
    let Φ : ZMod m → Ω := fun t => Classical.choose (hcov t)
    have hΦ : ∀ (t : ZMod m) (y : Ω), t ∈ F.C y → Φ t = y := fun t y hty => by
      have hspec : t ∈ F.C (Φ t) := Classical.choose_spec (hcov t)
      by_contra hne
      exact Finset.disjoint_left.mp (F.Cdisj hne) hspec hty
    refine ⟨m, inferInstance, Φ, F.pos, fun x => hΦ (F.pos x) x (F.pos_C x), fun t => ?_⟩
    refine ⟨F.g t, F.g_mem t, fun x => ?_⟩
    have h := (F.g_spec t x (F.g t x)).mp rfl
    rw [hR_sing x] at h
    obtain ⟨i, hi, j, hj, hij⟩ := h
    rw [Finset.mem_singleton] at hi
    subst hi
    have hjeq : j = t + F.pos x := by
      calc j = -F.pos x + j + F.pos x := by abel
        _ = t + F.pos x := by rw [hij]
    subst hjeq
    exact (hΦ (t + F.pos x) (F.g t x) hj).symm
  · -- `c = 1`: `C_y = {pos y}` and the `R_x` partition `ZMod m`. Define `Φ(t) = x` for `t ∈ R_x`,
    -- `s(x) = -pos x`, and use `(F.g t)⁻¹ ∈ G`!
    have hC_sing : ∀ y : Ω, F.C y = {F.pos y} := fun y =>
      Finset.eq_singleton_iff_unique_mem.mpr ⟨F.pos_C y, fun z hz =>
        Finset.card_le_one.mp ((hc_eq y).trans hc1).le z hz (F.pos y) (F.pos_C y)⟩
    have hcov : ∀ t : ZMod m, ∃ x : Ω, t ∈ F.R x := fun t => by
      obtain ⟨y₀⟩ := ‹Nonempty Ω›
      obtain ⟨⟨i, j⟩, ⟨hi, hj, hij⟩, _⟩ := F.factorC y₀ (t + F.pos y₀)
      rw [hC_sing y₀, Finset.mem_singleton] at hj
      subst hj
      have hit : i = t := add_right_cancel hij
      subst hit
      exact Finset.mem_biUnion.mp hi |> fun ⟨x, _, hx⟩ => ⟨x, hx⟩
    let Φ : ZMod m → Ω := fun t => Classical.choose (hcov t)
    have hΦ : ∀ (t : ZMod m) (x : Ω), t ∈ F.R x → Φ t = x := fun t x htx => by
      have hspec : t ∈ F.R (Φ t) := Classical.choose_spec (hcov t)
      by_contra hne
      exact Finset.disjoint_left.mp (F.Rdisj hne) hspec htx
    refine ⟨m, inferInstance, Φ, fun x => -F.pos x,
      fun x => hΦ (-F.pos x) x (F.pos_R x), fun t => ?_⟩
    refine ⟨(F.g t)⁻¹, G.inv_mem (F.g_mem t), fun y => ?_⟩
    let x := (F.g t)⁻¹ y
    have hgx : F.g t x = y := by simp [x]
    have h := (F.g_spec t x y).mp hgx
    rw [hC_sing y] at h
    obtain ⟨i, hi, j, hj, hij⟩ := h
    rw [Finset.mem_singleton] at hj
    subst hj
    have hieq : i = t + (-F.pos y) := by
      have : i = t - F.pos y := eq_sub_of_add_eq hij
      simpa [sub_eq_add_neg] using this
    subst hieq
    exact (hΦ (t + (-F.pos y)) x hi).symm

/-- **§9 Prefix codes satisfy Condition (4)**: In any complete finite DFA `M` with a minimal
image `D` and a letter `b` of order `m` whose cycle absorbs all states (`∃ N, ∀ q, ∃ k ≤ N,
run q (b^k) = root`), Condition (4) holds for `dfaGroup M D hD`! -/
theorem dfaGroup_satisfiesCond4 {α Q : Type*} [Fintype Q] [DecidableEq Q]
    (M : CompleteDFA α Q) (b : α) (m : ℕ) [NeZero m]
    (hb_ret : M.run M.root (List.replicate m b) = M.root)
    (hb_absorb : ∃ N : ℕ, ∀ q : Q, ∃ k : ℕ, k ≤ N ∧ M.run q (List.replicate k b) = M.root)
    {D : Finset Q} (hD : IsMinImage M D) :
    SatisfiesCond4 (dfaGroup M D hD) := by
  obtain ⟨N, hN⟩ := hb_absorb
  let cyc (t : ZMod m) : Q := M.run M.root (List.replicate t.val b)
  have hcyc_add : ∀ t₁ t₂ : ZMod m, M.run (cyc t₁) (List.replicate t₂.val b) = cyc (t₁ + t₂) := by
    intro t₁ t₂
    have hdiv : ∀ q r : ℕ, M.run M.root (List.replicate (m * q + r) b) =
        M.run M.root (List.replicate r b) := by
      intro q r
      induction q with
      | zero => simp
      | succ q ih =>
        rw [show m * (q + 1) + r = m + (m * q + r) by ring,
          List.replicate_add, M.run_append, hb_ret, ih]
    simp only [cyc, ← M.run_append, ← List.replicate_add]
    have hmod : (t₁ + t₂).val = (t₁.val + t₂.val) % m := ZMod.val_add t₁ t₂
    rw [hmod]
    conv_lhs => rw [← Nat.div_add_mod (t₁.val + t₂.val) m]
    exact hdiv ((t₁.val + t₂.val) / m) ((t₁.val + t₂.val) % m)
  -- Move `D` into the `b`-cycle via `b^N` to get a minimal image `D' ⊆ range cyc`.
  let wN := List.replicate N b
  let D' := dfaImage M D wN
  have hD'_min : IsMinImage M D' := (isMinImage_image_and_injOn M hD wN).1
  have hD'_sub : ∀ q ∈ D', ∃ t : ZMod m, cyc t = q := by
    intro q hq
    simp only [D', dfaImage, Finset.mem_image] at hq
    obtain ⟨p, _, rfl⟩ := hq
    obtain ⟨k, hkN, hk⟩ := hN p
    have hsplit : wN = List.replicate k b ++ List.replicate (N - k) b := by
      simp [wN, show k + (N - k) = N by omega]
    rw [hsplit, M.run_append, hk]
    refine ⟨((N - k : ℕ) : ZMod m), ?_⟩
    simp only [cyc, ZMod.val_natCast]
    have hdiv : ∀ q' r' : ℕ, M.run M.root (List.replicate (m * q' + r') b) =
        M.run M.root (List.replicate r' b) := by
      intro q' r'
      induction q' with
      | zero => simp
      | succ q' ih =>
        rw [show m * (q' + 1) + r' = m + (m * q' + r') by ring,
          List.replicate_add, M.run_append, hb_ret, ih]
    conv_rhs => rw [← Nat.div_add_mod (N - k) m]
    exact (hdiv ((N - k) / m) ((N - k) % m)).symm
  -- Choose a word `w` with `dfaImage M Finset.univ w = D`.
  have ⟨⟨w, hw⟩, hDmin⟩ := hD
  have hmemD : ∀ q : Q, M.run q w ∈ D := fun q => by
    rw [← hw]; exact Finset.mem_image.mpr ⟨q, Finset.mem_univ q, rfl⟩
  -- Define `F : ZMod m → D` and `s₀ : D → ZMod m`.
  let F : ZMod m → {q : Q // q ∈ D} := fun t => ⟨M.run (cyc t) w, hmemD (cyc t)⟩
  let s₀ : {q : Q // q ∈ D} → ZMod m := fun x =>
    Classical.choose (hD'_sub (M.run x.1 wN) (Finset.mem_image.mpr ⟨x.1, x.2, rfl⟩))
  have hs₀ : ∀ x : {q : Q // q ∈ D}, cyc (s₀ x) = M.run x.1 wN := fun x =>
    Classical.choose_spec (hD'_sub (M.run x.1 wN) (Finset.mem_image.mpr ⟨x.1, x.2, rfl⟩))
  -- For every `t : ZMod m`, `u_t = wN ++ b^{t.val} ++ w` induces a permutation `h t ∈ dfaGroup M D hD`
  -- with `(h t) x = F (t + s₀ x)`.
  have hperm : ∀ t : ZMod m, ∃ g ∈ dfaGroup M D hD, ∀ x : {q : Q // q ∈ D}, g x = F (t + s₀ x) := by
    intro t
    let ut := wN ++ List.replicate t.val b ++ w
    have hact : ∀ x : {q : Q // q ∈ D}, M.run x.1 ut = (F (t + s₀ x)).1 := fun x => by
      simp only [ut, M.run_append, ← hs₀ x, hcyc_add (s₀ x) t, add_comm (s₀ x) t, F]
    have hsub : dfaImage M D ut ⊆ D := by
      intro q hq
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      rw [hact ⟨p, hp⟩]
      exact (F (t + s₀ ⟨p, hp⟩)).2
    have hcard_ge : D.card ≤ (dfaImage M D ut).card := by
      obtain ⟨wD, hwD⟩ := hD.1
      conv_rhs => rw [← hwD, ← dfaImage_append]
      exact hDmin (wD ++ ut)
    have hcard_eq : (dfaImage M D ut).card = D.card :=
      le_antisymm (Finset.card_le_card hsub) hcard_ge
    have hinjOn : Set.InjOn (fun q => M.run q ut) (D : Set Q) :=
      Finset.injOn_of_card_image_eq hcard_eq
    have hinj : Function.Injective (fun x : {q : Q // q ∈ D} => F (t + s₀ x)) := by
      intro x y hxy
      apply Subtype.ext
      apply hinjOn x.2 y.2
      exact (hact x).trans ((congrArg Subtype.val hxy).trans (hact y).symm)
    let g : Perm {q : Q // q ∈ D} :=
      Equiv.ofBijective (fun x => F (t + s₀ x)) (Finite.injective_iff_bijective.mp hinj)
    refine ⟨g, ⟨ut, fun x => hact x⟩, fun x => rfl⟩
  obtain ⟨σ, hσ_mem, hσ_act⟩ := hperm 0
  let s : {q : Q // q ∈ D} → ZMod m := fun x => s₀ (σ⁻¹ x)
  refine ⟨m, inferInstance, F, s, ?_, ?_⟩
  · intro x
    have := hσ_act (σ⁻¹ x)
    simp only [zero_add] at this
    rw [← this]
    simp
  · intro t
    obtain ⟨ht, hht_mem, hht_act⟩ := hperm t
    refine ⟨ht * σ⁻¹, (dfaGroup M D hD).mul_mem hht_mem ((dfaGroup M D hD).inv_mem hσ_mem),
      fun x => ?_⟩
    rw [Perm.mul_apply, hht_act (σ⁻¹ x)]

end FullCyclesInPrefixCodes
