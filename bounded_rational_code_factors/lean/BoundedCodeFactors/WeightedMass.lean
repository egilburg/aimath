import BoundedCodeFactors.Core
import Mathlib.Data.ENNReal.Basic
import Mathlib.Data.ENNReal.Inv
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Weighted Bernoulli Mass, Kraft–McMillan, and Uniform Specialization

This module generalizes the Bernoulli word/language mass and Kraft–McMillan inequality from
uniform letter weights `|A|⁻¹` to arbitrary strictly positive probability distributions
`μ : A → ℝ≥0∞` (`IsPosLetterDist μ`), and provides:
- `weightedWordMass`, `weightedLangMass`, `weightedLangMassLen`
- `IsPosLetterDist` with `ne_top`, `le_one`, `nonempty`, and `uniform`
- Generalized Kraft–McMillan (`weighted_kraft_mcmillan_finset`, `weighted_kraft_mcmillan`),
  `weightedLangMass_wordMonoid_eq_tsum_pow`, `weightedLangMass_eq_one_of_isCode_wordMonoid_top`,
  and `isMaximalCode_of_isCode_weightedLangMass_eq_one`
- Prefix-encoding weight pullback `weightedLangMass_eq_langMass_image`
- Uniform specializations (`wordMass`, `langMass`, `langMassLen`, and all uniform theorems
  matching `r5_lean/BoundedCodeFactors/Mass.lean`).
-/

set_option autoImplicit false

namespace BoundedCodeFactors

open BoundedCodeFactors.WordBasis
open scoped ENNReal

section WeightedMassDefs

/-- Weighted Bernoulli mass `∏_{a ∈ w} μ(a)` of a word `w : List A` in `ℝ≥0∞`. -/
noncomputable def weightedWordMass {A : Type*} (μ : A → ℝ≥0∞) (w : List A) : ℝ≥0∞ :=
  (w.map μ).prod

/-- Weighted Bernoulli mass `μ(L) = ∑_{w ∈ L} μ(w)` of a language `L`. -/
noncomputable def weightedLangMass {A : Type*} (μ : A → ℝ≥0∞) (L : Set (List A)) : ℝ≥0∞ :=
  by classical exact ∑' w : List A, if w ∈ L then weightedWordMass μ w else 0

/-- Weighted mass of words of fixed length `m` in `L`: `μ(L ∩ A^m)`. -/
noncomputable def weightedLangMassLen {A : Type*} (μ : A → ℝ≥0∞) (L : Set (List A))
    (m : ℕ) : ℝ≥0∞ :=
  by classical exact ∑' w : {w : List A // w.length = m},
    if w.1 ∈ L then weightedWordMass μ w.1 else 0

/-- A strictly positive probability distribution on a finite alphabet `A`. -/
structure IsPosLetterDist {A : Type*} [Fintype A] (μ : A → ℝ≥0∞) : Prop where
  pos : ∀ a : A, 0 < μ a
  sum_eq_one : ∑ a : A, μ a = 1

theorem IsPosLetterDist.le_one {A : Type*} [Fintype A] {μ : A → ℝ≥0∞}
    (hμ : IsPosLetterDist μ) (a : A) : μ a ≤ 1 := by
  calc
    μ a ≤ ∑ b : A, μ b :=
      Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ a)
    _ = 1 := hμ.sum_eq_one

private theorem fin_prod_univ_succ {M : Type*} [CommMonoid M] {n : ℕ} (f : Fin (n + 1) → M) :
    (∏ i : Fin (n + 1), f i) = f 0 * ∏ i : Fin n, f i.succ := by
  let e : Option (Fin n) ≃ Fin (n + 1) :=
    { toFun := fun o => Option.elim o 0 Fin.succ
      invFun := Fin.cases none some
      left_inv := by rintro (_ | i) <;> rfl
      right_inv := by intro i; refine Fin.cases rfl (fun _ => rfl) i }
  rw [← e.prod_comp, Fintype.prod_option]
  rfl

theorem IsPosLetterDist.ne_top {A : Type*} [Fintype A] {μ : A → ℝ≥0∞}
    (hμ : IsPosLetterDist μ) (a : A) : μ a ≠ ⊤ :=
  (lt_of_le_of_lt (hμ.le_one a) ENNReal.one_lt_top).ne

theorem IsPosLetterDist.nonempty {A : Type*} [Fintype A] {μ : A → ℝ≥0∞}
    (hμ : IsPosLetterDist μ) : Nonempty A := by
  by_contra h
  rw [not_nonempty_iff] at h
  have hsum := hμ.sum_eq_one
  simp at hsum

theorem IsPosLetterDist.uniform {A : Type*} [Fintype A] [Nonempty A] :
    IsPosLetterDist (fun _ : A => (Fintype.card A : ℝ≥0∞)⁻¹) where
  pos _ := ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)
  sum_eq_one := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcard_pos : (0 : ℝ≥0∞) < Fintype.card A := by
      exact_mod_cast Fintype.card_pos (α := A)
    exact ENNReal.mul_inv_cancel hcard_pos.ne' (ENNReal.natCast_ne_top _)

@[simp]
theorem weightedWordMass_nil {A : Type*} (μ : A → ℝ≥0∞) :
    weightedWordMass μ ([] : List A) = 1 := by
  simp [weightedWordMass]

@[simp]
theorem weightedWordMass_cons {A : Type*} (μ : A → ℝ≥0∞) (a : A) (w : List A) :
    weightedWordMass μ (a :: w) = μ a * weightedWordMass μ w := by
  simp [weightedWordMass]

theorem weightedWordMass_append {A : Type*} (μ : A → ℝ≥0∞) (u v : List A) :
    weightedWordMass μ (u ++ v) = weightedWordMass μ u * weightedWordMass μ v := by
  simp [weightedWordMass, List.map_append, List.prod_append]

@[simp]
theorem weightedWordMass_const {A : Type*} (c : ℝ≥0∞) (w : List A) :
    weightedWordMass (fun _ : A => c) w = c ^ w.length := by
  induction w with
  | nil => simp
  | cons a w ih => simp [ih, pow_succ']

theorem weightedWordMass_pos {A : Type*} {μ : A → ℝ≥0∞} (hμ : ∀ a : A, 0 < μ a)
    (w : List A) : 0 < weightedWordMass μ w := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [weightedWordMass_cons]
    exact ENNReal.mul_pos (hμ a).ne' ih.ne'

theorem IsPosLetterDist.weightedWordMass_pos {A : Type*} [Fintype A] {μ : A → ℝ≥0∞}
    (hμ : IsPosLetterDist μ) (w : List A) : 0 < weightedWordMass μ w :=
  BoundedCodeFactors.weightedWordMass_pos hμ.pos w

theorem weightedWordMass_ne_top {A : Type*} {μ : A → ℝ≥0∞} (hμ : ∀ a : A, μ a ≠ ⊤)
    (w : List A) : weightedWordMass μ w ≠ ⊤ := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [weightedWordMass_cons]
    exact ENNReal.mul_ne_top (hμ a) ih

theorem IsPosLetterDist.weightedWordMass_ne_top {A : Type*} [Fintype A] {μ : A → ℝ≥0∞}
    (hμ : IsPosLetterDist μ) (w : List A) : weightedWordMass μ w ≠ ⊤ :=
  BoundedCodeFactors.weightedWordMass_ne_top hμ.ne_top w

theorem weightedWordMass_le_one {A : Type*} {μ : A → ℝ≥0∞} (hμ : ∀ a : A, μ a ≤ 1)
    (w : List A) : weightedWordMass μ w ≤ 1 := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [weightedWordMass_cons]
    calc
      μ a * weightedWordMass μ w ≤ 1 * 1 := mul_le_mul' (hμ a) ih
      _ = 1 := one_mul 1

theorem IsPosLetterDist.weightedWordMass_le_one {A : Type*} [Fintype A] {μ : A → ℝ≥0∞}
    (hμ : IsPosLetterDist μ) (w : List A) : weightedWordMass μ w ≤ 1 :=
  BoundedCodeFactors.weightedWordMass_le_one hμ.le_one w

theorem weightedLangMass_mono {A : Type*} (μ : A → ℝ≥0∞) {L₁ L₂ : Set (List A)}
    (h : L₁ ⊆ L₂) : weightedLangMass μ L₁ ≤ weightedLangMass μ L₂ := by
  classical
  refine ENNReal.tsum_le_tsum fun w => ?_
  by_cases hw : w ∈ L₁
  · simp [hw, h hw]
  · simp [hw]

theorem weightedLangMass_eq_tsum_len {A : Type*} (μ : A → ℝ≥0∞) (L : Set (List A)) :
    weightedLangMass μ L = ∑' m : ℕ, weightedLangMassLen μ L m := by
  classical
  let e : (Σ m : ℕ, {w : List A // w.length = m}) ≃ List A :=
    { toFun := fun p => p.2.1
      invFun := fun w => ⟨w.length, ⟨w, rfl⟩⟩
      left_inv := fun ⟨m, w, hw⟩ => by subst hw; rfl
      right_inv := fun _ => rfl }
  rw [weightedLangMass, ← e.tsum_eq (fun w => if w ∈ L then weightedWordMass μ w else 0)]
  exact ENNReal.tsum_sigma' (fun (p : Σ m : ℕ, {w : List A // w.length = m}) =>
    if p.2.1 ∈ L then weightedWordMass μ p.2.1 else 0)

theorem weightedLangMassLen_univ {A : Type*} [Fintype A] {μ : A → ℝ≥0∞}
    (hμ : IsPosLetterDist μ) (m : ℕ) :
    weightedLangMassLen μ (Set.univ : Set (List A)) m = 1 := by
  classical
  let e : {w : List A // w.length = m} ≃ (Fin m → A) :=
    { toFun := fun w i => w.1[i.1]'(by rw [w.2]; exact i.2)
      invFun := fun f => ⟨List.ofFn f, List.length_ofFn⟩
      left_inv := fun ⟨w, hw⟩ => by
        ext1
        subst hw
        simp
      right_inv := fun f => by
        ext i
        simp }
  simp only [weightedLangMassLen, Set.mem_univ, ↓reduceIte]
  rw [← e.symm.tsum_eq (fun w : {w : List A // w.length = m} => weightedWordMass μ w.1)]
  have hofFn : ∀ f : Fin m → A,
      weightedWordMass μ (e.symm f).1 = ∏ i : Fin m, μ (f i) := by
    intro f
    change weightedWordMass μ (List.ofFn f) = ∏ i : Fin m, μ (f i)
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.ofFn_succ, weightedWordMass_cons, fin_prod_univ_succ]
      congr 1
      exact ih (fun i => f i.succ)
  simp_rw [hofFn]
  rw [tsum_fintype, ← Fintype.sum_pow, hμ.sum_eq_one, one_pow]

theorem weightedLangMass_univ {A : Type*} [Fintype A] {μ : A → ℝ≥0∞}
    (hμ : IsPosLetterDist μ) :
    weightedLangMass μ (Set.univ : Set (List A)) = ⊤ := by
  rw [weightedLangMass_eq_tsum_len]
  simp_rw [weightedLangMassLen_univ hμ]
  simp

theorem weightedLangMass_langMul_le {A : Type*} (μ : A → ℝ≥0∞) (L₁ L₂ : Set (List A)) :
    weightedLangMass μ (langMul L₁ L₂) ≤ weightedLangMass μ L₁ * weightedLangMass μ L₂ := by
  classical
  have hsub : ∀ L : Set (List A), weightedLangMass μ L = ∑' u : L, weightedWordMass μ u.1 := by
    intro L
    rw [weightedLangMass]
    simp_rw [← Set.indicator_apply (s := L) (f := weightedWordMass μ)]
    exact (tsum_subtype L (weightedWordMass μ)).symm
  rw [hsub L₁, hsub L₂, hsub (langMul L₁ L₂)]
  have hprod : (∑' u : L₁, weightedWordMass μ u.1) * (∑' v : L₂, weightedWordMass μ v.1) =
      ∑' p : L₁ × L₂, weightedWordMass μ p.1.1 * weightedWordMass μ p.2.1 := by
    rw [ENNReal.tsum_prod']
    rw [← ENNReal.tsum_mul_right]
    refine tsum_congr fun u => ?_
    exact (ENNReal.tsum_mul_left).symm
  rw [hprod]
  let f : L₁ × L₂ → langMul L₁ L₂ := fun p => ⟨p.1.1 ++ p.2.1, ⟨p.1.1, p.1.2, p.2.1, p.2.2, rfl⟩⟩
  have hf : Function.Surjective f := by
    rintro ⟨w, u, hu, v, hv, rfl⟩
    exact ⟨(⟨u, hu⟩, ⟨v, hv⟩), rfl⟩
  calc
    ∑' w : langMul L₁ L₂, weightedWordMass μ w.1
        ≤ ∑' p : L₁ × L₂, weightedWordMass μ (f p).1 :=
      ENNReal.tsum_le_tsum_comp_of_surjective (f := f) hf
        (fun w : langMul L₁ L₂ => weightedWordMass μ w.1)
    _ = ∑' p : L₁ × L₂, weightedWordMass μ p.1.1 * weightedWordMass μ p.2.1 := by
      refine tsum_congr fun p => ?_
      exact weightedWordMass_append μ p.1.1 p.2.1

theorem weightedLangMass_langMul_eq_of_unambiguous {A : Type*} (μ : A → ℝ≥0∞)
    {L₁ L₂ : Set (List A)}
    (huniq : ∀ u₁ ∈ L₁, ∀ v₁ ∈ L₂, ∀ u₂ ∈ L₁, ∀ v₂ ∈ L₂,
      u₁ ++ v₁ = u₂ ++ v₂ → u₁ = u₂ ∧ v₁ = v₂) :
    weightedLangMass μ (langMul L₁ L₂) = weightedLangMass μ L₁ * weightedLangMass μ L₂ := by
  classical
  have hsub : ∀ L : Set (List A), weightedLangMass μ L = ∑' u : L, weightedWordMass μ u.1 := by
    intro L
    rw [weightedLangMass]
    simp_rw [← Set.indicator_apply (s := L) (f := weightedWordMass μ)]
    exact (tsum_subtype L (weightedWordMass μ)).symm
  rw [hsub L₁, hsub L₂, hsub (langMul L₁ L₂)]
  have hprod : (∑' u : L₁, weightedWordMass μ u.1) * (∑' v : L₂, weightedWordMass μ v.1) =
      ∑' p : L₁ × L₂, weightedWordMass μ p.1.1 * weightedWordMass μ p.2.1 := by
    rw [ENNReal.tsum_prod']
    rw [← ENNReal.tsum_mul_right]
    refine tsum_congr fun u => ?_
    exact (ENNReal.tsum_mul_left).symm
  rw [hprod]
  let f : L₁ × L₂ → langMul L₁ L₂ := fun p => ⟨p.1.1 ++ p.2.1, ⟨p.1.1, p.1.2, p.2.1, p.2.2, rfl⟩⟩
  have hbij : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨u₁, hu₁⟩, ⟨v₁, hv₁⟩⟩ ⟨⟨u₂, hu₂⟩, ⟨v₂, hv₂⟩⟩ h
      have heq : u₁ ++ v₁ = u₂ ++ v₂ := congrArg Subtype.val h
      obtain ⟨rfl, rfl⟩ := huniq u₁ hu₁ v₁ hv₁ u₂ hu₂ v₂ hv₂ heq
      rfl
    · rintro ⟨w, u, hu, v, hv, rfl⟩
      exact ⟨(⟨u, hu⟩, ⟨v, hv⟩), rfl⟩
  let e : (L₁ × L₂) ≃ langMul L₁ L₂ := Equiv.ofBijective f hbij
  rw [← e.tsum_eq (fun w : langMul L₁ L₂ => weightedWordMass μ w.1)]
  refine tsum_congr fun p => ?_
  exact weightedWordMass_append μ p.1.1 p.2.1

end WeightedMassDefs

section WeightedKraftMcMillan

/-- Finite generalized Kraft–McMillan inequality: for any strictly positive distribution `μ`,
any code `C`, and any finite subset `S ⊆ C`, `∑ x ∈ S, weightedWordMass μ x ≤ 1`. -/
theorem weighted_kraft_mcmillan_finset {A : Type*} [Fintype A] {μ : A → ℝ≥0∞}
    (hμ : IsPosLetterDist μ) {C : Set (List A)} (hC : IsCode C)
    (S : Finset (List A)) (hSC : (S : Set (List A)) ⊆ C) :
    ∑ x ∈ S, weightedWordMass μ x ≤ 1 := by
  classical
  let M : ℕ := S.sup List.length
  have hpow_le : ∀ k : ℕ, (∑ x ∈ S, weightedWordMass μ x) ^ k ≤ (k * M + 1 : ℝ≥0∞) := by
    intro k
    rw [Finset.sum_pow']
    have hsum_ofFn : ∀ {m : ℕ} (h : Fin m → ℕ), (List.ofFn h).sum = ∑ i : Fin m, h i := by
      intro m
      induction m with
      | zero => intro h; simp
      | succ m ih =>
        intro h
        let g0 : ℕ → ℕ := fun j => if hj : j < m + 1 then h ⟨j, hj⟩ else 0
        have h1 : (∑ i : Fin (m + 1), h i) = ∑ j ∈ Finset.range (m + 1), g0 j := by
          rw [← Fin.sum_univ_eq_sum_range g0]
          refine Finset.sum_congr rfl fun i _ => ?_
          dsimp [g0]
          rw [if_pos i.isLt]
        let g1 : ℕ → ℕ := fun j => if hj : j < m then h (Fin.succ ⟨j, hj⟩) else 0
        have h2 : (∑ i : Fin m, h i.succ) = ∑ j ∈ Finset.range m, g1 j := by
          rw [← Fin.sum_univ_eq_sum_range g1]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [g1, i.isLt, ↓reduceDIte]
        have h3 : (∑ j ∈ Finset.range (m + 1), g0 j) = g0 0 + ∑ j ∈ Finset.range m, g0 (j + 1) := by
          rw [Finset.sum_range_succ', add_comm]
        have h4 : (∑ j ∈ Finset.range m, g0 (j + 1)) = ∑ j ∈ Finset.range m, g1 j := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hjm : j < m := Finset.mem_range.mp hj
          simp only [g0, g1, Nat.succ_lt_succ hjm, hjm, ↓reduceDIte]
          rfl
        have h0 : g0 0 = h 0 := by
          simp only [g0, Nat.zero_lt_succ, ↓reduceDIte]
          rfl
        rw [List.ofFn_succ, List.sum_cons, ih (fun i => h i.succ), h1, h2, h3, h4, h0]
    have hflat_mass_gen : ∀ {m : ℕ} (f : Fin m → S),
        (∏ i : Fin m, weightedWordMass μ (f i).1) =
          weightedWordMass μ (List.ofFn (fun i => (f i).1)).flatten := by
      intro m
      induction m with
      | zero => intro f; simp
      | succ m ih =>
        intro f
        rw [fin_prod_univ_succ, List.ofFn_succ, List.flatten_cons, weightedWordMass_append]
        congr 1
        exact ih (fun i => f i.succ)
    let g : (Fin k → S) → List A := fun f => (List.ofFn (fun i => (f i).1)).flatten
    have hginj : Function.Injective g := by
      intro f₁ f₂ heq
      have hlist : List.ofFn (fun i => (f₁ i).1) = List.ofFn (fun i => (f₂ i).1) :=
        hC.unique
          (fun z hz => by
            rcases List.mem_ofFn.mp hz with ⟨i, rfl⟩
            exact hSC (f₁ i).2)
          (fun z hz => by
            rcases List.mem_ofFn.mp hz with ⟨i, rfl⟩
            exact hSC (f₂ i).2)
          heq
      funext i
      ext1
      have hi := congrArg (fun l : List (List A) => l[i.1]?) hlist
      simpa using hi
    let ePi : (Fin k → S) ≃ {p : Fin k → List A // p ∈ Fintype.piFinset fun _ : Fin k => S} :=
      { toFun := fun f => ⟨fun i => (f i).1, Fintype.mem_piFinset.mpr fun i => (f i).2⟩
        invFun := fun p i => ⟨p.1 i, Fintype.mem_piFinset.mp p.2 i⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hpi_eq : (∑ p ∈ Fintype.piFinset fun _ : Fin k => S, ∏ i : Fin k, weightedWordMass μ (p i)) =
        ∑ f : Fin k → S, weightedWordMass μ (g f) := by
      rw [← Finset.sum_coe_sort (Fintype.piFinset fun _ : Fin k => S)]
      rw [← ePi.sum_comp]
      refine Finset.sum_congr rfl fun f _ => ?_
      exact hflat_mass_gen f
    let T : Finset (List A) := Finset.univ.image g
    have hsum_eq : (∑ f : Fin k → S, weightedWordMass μ (g f)) = ∑ w ∈ T, weightedWordMass μ w := by
      symm
      exact Finset.sum_image (fun f₁ _ f₂ _ h => hginj h)
    rw [hpi_eq, hsum_eq]
    have hlen_le : ∀ w ∈ T, w.length ∈ Finset.range (k * M + 1) := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨f, _, rfl⟩
      rw [Finset.mem_range, Nat.lt_succ_iff]
      have hfl : (g f).length = ∑ i : Fin k, (f i).1.length := by
        simp only [g, List.length_flatten, List.map_ofFn, Function.comp_def]
        exact hsum_ofFn (fun i => (f i).1.length)
      calc
        (g f).length = ∑ i : Fin k, (f i).1.length := hfl
        _ ≤ ∑ _i : Fin k, M := Finset.sum_le_sum fun i _ => Finset.le_sup (f i).2
        _ = k * M := by simp
    rw [← Finset.sum_fiberwise_of_maps_to hlen_le (weightedWordMass μ)]
    have hterm_le : ∀ m ∈ Finset.range (k * M + 1),
        (∑ w ∈ T with w.length = m, weightedWordMass μ w) ≤ 1 := by
      intro m _
      let : Fintype {w : List A // w.length = m} :=
        Fintype.ofEquiv (Fin m → A)
          { toFun := fun f => ⟨List.ofFn f, List.length_ofFn⟩
            invFun := fun w i => w.1[i.1]'(by rw [w.2]; exact i.2)
            left_inv := fun f => by ext i; simp
            right_inv := fun ⟨w, hw⟩ => by ext1; subst hw; simp }
      let Tsub : Finset {w : List A // w.length = m} :=
        Finset.univ.filter (fun w => w.1 ∈ T)
      have hTsub : (∑ w ∈ T with w.length = m, weightedWordMass μ w) =
          ∑ w ∈ Tsub, weightedWordMass μ w.1 := by
        refine Finset.sum_bij (fun w hw => ⟨w, (Finset.mem_filter.mp hw).2⟩)
          (fun w hw => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).1⟩)
          (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun w hw => ⟨w.1, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).2, w.2⟩, rfl⟩)
          (fun _ _ => rfl)
      rw [hTsub]
      calc
        ∑ w ∈ Tsub, weightedWordMass μ w.1
            ≤ ∑ w : {w : List A // w.length = m}, weightedWordMass μ w.1 :=
          Finset.sum_le_sum_of_subset (Finset.subset_univ Tsub)
        _ = weightedLangMassLen μ (Set.univ : Set (List A)) m := by
          simp [weightedLangMassLen, tsum_fintype]
        _ = 1 := weightedLangMassLen_univ hμ m
    calc
      ∑ m ∈ Finset.range (k * M + 1), ∑ w ∈ T with w.length = m, weightedWordMass μ w
          ≤ ∑ _m ∈ Finset.range (k * M + 1), (1 : ℝ≥0∞) :=
        Finset.sum_le_sum hterm_le
      _ = (k * M + 1 : ℝ≥0∞) := by simp
  by_contra hgt
  push Not at hgt
  have hS_ne_top : ∑ x ∈ S, weightedWordMass μ x ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun x _ => hμ.weightedWordMass_ne_top x
  let r : ℝ := (∑ x ∈ S, weightedWordMass μ x).toReal
  have hr_gt : 1 < r := by
    rw [← ENNReal.toReal_one]
    exact (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hS_ne_top).mpr hgt
  let δ : ℝ := r - 1
  have hδ_pos : 0 < δ := sub_pos.mpr hr_gt
  obtain ⟨k₀, hk₀⟩ := exists_nat_gt (2 * (M : ℝ) / δ ^ 2)
  let k : ℕ := k₀ + 2
  have hpow_real : r ^ k ≤ (k : ℝ) * M + 1 := by
    have hk_le := hpow_le k
    have hpow_ne_top : (∑ x ∈ S, weightedWordMass μ x) ^ k ≠ ⊤ := ENNReal.pow_ne_top hS_ne_top
    have hrhs_ne_top : ((k * M + 1 : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    have hk_le' : (∑ x ∈ S, weightedWordMass μ x) ^ k ≤ ((k * M + 1 : ℕ) : ℝ≥0∞) := by
      simpa [Nat.cast_add, Nat.cast_mul] using hk_le
    have htoReal := (ENNReal.toReal_le_toReal hpow_ne_top hrhs_ne_top).mpr hk_le'
    rw [ENNReal.toReal_pow, ENNReal.toReal_natCast] at htoReal
    simpa [r, Nat.cast_add, Nat.cast_mul] using htoReal
  have hquad_ind : ∀ n : ℕ, 1 + (n : ℝ) * δ + ((n : ℝ) * ((n : ℝ) - 1) / 2) * δ ^ 2 ≤ (1 + δ) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 : (1 + δ) ^ (n + 1) = (1 + δ) ^ n * (1 + δ) := pow_succ _ _
      rw [h1]
      have h2 : (1 + (n : ℝ) * δ + ((n : ℝ) * ((n : ℝ) - 1) / 2) * δ ^ 2) * (1 + δ) ≤
          (1 + δ) ^ n * (1 + δ) :=
        mul_le_mul_of_nonneg_right ih (by linarith)
      have hnonneg : 0 ≤ ((n : ℝ) * ((n : ℝ) - 1) / 2) * δ ^ 3 := by
        have hn : (0 : ℝ) ≤ (n : ℝ) * ((n : ℝ) - 1) := by
          cases n with
          | zero => simp
          | succ m =>
            simp only [Nat.cast_succ]
            nlinarith
        positivity
      have hpoly : 1 + ((n + 1 : ℕ) : ℝ) * δ + (((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) - 1) / 2) * δ ^ 2 +
          ((n : ℝ) * ((n : ℝ) - 1) / 2) * δ ^ 3 =
          (1 + (n : ℝ) * δ + ((n : ℝ) * ((n : ℝ) - 1) / 2) * δ ^ 2) * (1 + δ) := by
        push_cast
        ring
      linarith
  have hbinom : 1 + (k : ℝ) * δ + ((k : ℝ) * ((k : ℝ) - 1) / 2) * δ ^ 2 ≤ r ^ k := by
    have hr_eq : r = 1 + δ := by simp [δ]
    rw [hr_eq]
    exact hquad_ind k
  have hk_gt : 2 * (M : ℝ) / δ ^ 2 < (k : ℝ) - 1 := by
    have hk_cast : (k : ℝ) = (k₀ : ℝ) + 2 := by simp [k]
    linarith
  have hk_pos : (0 : ℝ) < k := by positivity
  have hδ2_pos : 0 < δ ^ 2 := by positivity
  have h1 : 2 * (M : ℝ) < ((k : ℝ) - 1) * δ ^ 2 := (div_lt_iff₀ hδ2_pos).mp hk_gt
  have h2 : (k : ℝ) * (2 * (M : ℝ)) < (k : ℝ) * (((k : ℝ) - 1) * δ ^ 2) :=
    mul_lt_mul_of_pos_left h1 hk_pos
  have hkd_pos : 0 < (k : ℝ) * δ := by positivity
  linarith

/-- Generalized Kraft–McMillan inequality for any code `C` (finite or infinite):
`weightedLangMass μ C ≤ 1`. -/
theorem weighted_kraft_mcmillan {A : Type*} [Fintype A] {μ : A → ℝ≥0∞}
    (hμ : IsPosLetterDist μ) {C : Set (List A)} (hC : IsCode C) :
    weightedLangMass μ C ≤ 1 := by
  classical
  rw [weightedLangMass, ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun S => ?_
  calc
    ∑ w ∈ S, (if w ∈ C then weightedWordMass μ w else 0)
        = ∑ w ∈ S.filter (· ∈ C), weightedWordMass μ w := by
      rw [Finset.sum_filter]
    _ ≤ 1 := weighted_kraft_mcmillan_finset hμ hC (S.filter (· ∈ C))
      (fun w hw => (Finset.mem_filter.mp hw).2)

/-- For any code `C`, `μ(C*) = ∑_{k : ℕ} μ(C)^k`. -/
theorem weightedLangMass_wordMonoid_eq_tsum_pow {A : Type*} (μ : A → ℝ≥0∞)
    {C : Set (List A)} (hC : IsCode C) :
    weightedLangMass μ (WordMonoid C) = ∑' k : ℕ, (weightedLangMass μ C) ^ k := by
  classical
  have hsub : ∀ L : Set (List A), weightedLangMass μ L = ∑' u : L, weightedWordMass μ u.1 := by
    intro L
    rw [weightedLangMass]
    simp_rw [← Set.indicator_apply (s := L) (f := weightedWordMass μ)]
    exact (tsum_subtype L (weightedWordMass μ)).symm
  rw [hsub (WordMonoid C), hsub C]
  let f : (Σ k : ℕ, Fin k → C) → WordMonoid C := fun ⟨k, p⟩ =>
    ⟨(List.ofFn (fun i => (p i).1)).flatten,
      ⟨List.ofFn (fun i => (p i).1), fun x hx => by
        rcases List.mem_ofFn.mp hx with ⟨i, rfl⟩
        exact (p i).2, rfl⟩⟩
  have hbij : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · rintro ⟨k₁, p₁⟩ ⟨k₂, p₂⟩ heq
      have hflat : (List.ofFn (fun i => (p₁ i).1)).flatten =
          (List.ofFn (fun i => (p₂ i).1)).flatten := congrArg Subtype.val heq
      have hlist : List.ofFn (fun i => (p₁ i).1) = List.ofFn (fun i => (p₂ i).1) :=
        hC.unique
          (fun x hx => by rcases List.mem_ofFn.mp hx with ⟨i, rfl⟩; exact (p₁ i).2)
          (fun x hx => by rcases List.mem_ofFn.mp hx with ⟨i, rfl⟩; exact (p₂ i).2)
          hflat
      have hk : k₁ = k₂ := by
        have := congrArg List.length hlist
        simpa using this
      subst hk
      congr 1
      funext i
      ext1
      have hi := congrArg (fun l : List (List A) => l[i.1]?) hlist
      simpa using hi
    · rintro ⟨w, ws, hws, rfl⟩
      refine ⟨⟨ws.length, fun i => ⟨ws[i.1], hws ws[i.1] (List.getElem_mem ..)⟩⟩, ?_⟩
      ext1
      simp [f, List.ofFn_getElem]
  let e : (Σ k : ℕ, Fin k → C) ≃ WordMonoid C := Equiv.ofBijective f hbij
  rw [← e.tsum_eq (fun w : WordMonoid C => weightedWordMass μ w.1)]
  rw [ENNReal.tsum_sigma']
  refine tsum_congr fun k => ?_
  have he_val : ∀ (m : ℕ) (p : Fin m → C), (e ⟨m, p⟩).1 = (List.ofFn (fun i => (p i).1)).flatten :=
    fun _ _ => rfl
  simp_rw [he_val]
  symm
  induction k with
  | zero =>
    simp [weightedWordMass_nil]
  | succ k ih =>
    let eFin : (C × (Fin k → C)) ≃ (Fin (k + 1) → C) :=
      { toFun := fun q => Fin.cons q.1 q.2
        invFun := fun p => (p 0, fun i => p i.succ)
        left_inv := fun q => by ext <;> simp
        right_inv := fun p => by
          funext i
          refine Fin.cases rfl (fun j => rfl) i }
    rw [← eFin.tsum_eq (fun p : Fin (k + 1) → C =>
      weightedWordMass μ (List.ofFn (fun i => (p i).1)).flatten)]
    rw [ENNReal.tsum_prod']
    have hstep : ∀ (c : C) (p : Fin k → C),
        weightedWordMass μ (List.ofFn (fun i => (eFin (c, p) i).1)).flatten =
          weightedWordMass μ c.1 * weightedWordMass μ (List.ofFn (fun i => (p i).1)).flatten := by
      intro c p
      have hcons : (fun i : Fin (k + 1) => (eFin (c, p) i).1) =
          Fin.cons c.1 (fun i : Fin k => (p i).1) := by
        funext i
        refine Fin.cases rfl (fun j => rfl) i
      rw [hcons, List.ofFn_succ, List.flatten_cons, weightedWordMass_append]
      rfl
    simp_rw [hstep, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
    rw [← ih, pow_succ']

/-- If `C` is a code and `μ(C*) = ⊤`, then `μ(C) = 1`. -/
theorem weightedLangMass_eq_one_of_isCode_wordMonoid_top {A : Type*} [Fintype A]
    {μ : A → ℝ≥0∞} (hμ : IsPosLetterDist μ) {C : Set (List A)} (hC : IsCode C)
    (htop : weightedLangMass μ (WordMonoid C) = ⊤) :
    weightedLangMass μ C = 1 := by
  have hle : weightedLangMass μ C ≤ 1 := weighted_kraft_mcmillan hμ hC
  refine le_antisymm hle ?_
  by_contra hlt
  have hlt1 : weightedLangMass μ C < 1 := not_le.mp hlt
  have hpos : 0 < 1 - weightedLangMass μ C := tsub_pos_iff_lt.mpr hlt1
  have hne_top : 1 - weightedLangMass μ C ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
  have hpartial : ∀ n : ℕ,
      (∑ k ∈ Finset.range n, (weightedLangMass μ C) ^ k) * (1 - weightedLangMass μ C) +
        (weightedLangMass μ C) ^ n = 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, add_mul, add_assoc, pow_succ, ← mul_add,
        tsub_add_cancel_of_le hlt1.le, mul_one]
      exact ih
  have hbound : ∀ n : ℕ,
      ∑ k ∈ Finset.range n, (weightedLangMass μ C) ^ k ≤ (1 - weightedLangMass μ C)⁻¹ := by
    intro n
    have hmul_le : (∑ k ∈ Finset.range n, (weightedLangMass μ C) ^ k) *
        (1 - weightedLangMass μ C) ≤ 1 :=
      le_trans le_self_add (hpartial n).le
    calc
      ∑ k ∈ Finset.range n, (weightedLangMass μ C) ^ k
          = (∑ k ∈ Finset.range n, (weightedLangMass μ C) ^ k) *
              ((1 - weightedLangMass μ C) * (1 - weightedLangMass μ C)⁻¹) := by
            rw [ENNReal.mul_inv_cancel hpos.ne' hne_top, mul_one]
      _ = ((∑ k ∈ Finset.range n, (weightedLangMass μ C) ^ k) * (1 - weightedLangMass μ C)) *
            (1 - weightedLangMass μ C)⁻¹ := by rw [mul_assoc]
      _ ≤ 1 * (1 - weightedLangMass μ C)⁻¹ :=
            mul_le_mul_of_nonneg_right hmul_le zero_le
      _ = (1 - weightedLangMass μ C)⁻¹ := one_mul _
  have hne : weightedLangMass μ (WordMonoid C) ≠ ⊤ := by
    rw [weightedLangMass_wordMonoid_eq_tsum_pow μ hC, ENNReal.tsum_eq_iSup_nat]
    exact ne_of_lt (lt_of_le_of_lt (iSup_le hbound) (ENNReal.inv_lt_top.mpr hpos))
  exact hne htop

/-- Conversely, if `C` is a code with `μ(C) = 1` for a strictly positive letter distribution `μ`,
then `C` is a maximal code. -/
theorem isMaximalCode_of_isCode_weightedLangMass_eq_one {A : Type*} [Fintype A]
    {μ : A → ℝ≥0∞} (hμ : IsPosLetterDist μ) {C : Set (List A)} (hC : IsCode C)
    (hone : weightedLangMass μ C = 1) :
    IsMaximalCode C := by
  classical
  refine ⟨hC, fun C' hC' hsub => ?_⟩
  ext w
  refine ⟨fun hwC' => ?_, fun hwC => hsub hwC⟩
  by_contra hwC
  have hsub_ins : insert w C ⊆ C' := Set.insert_subset_iff.mpr ⟨hwC', hsub⟩
  have hmass_le : weightedLangMass μ (insert w C) ≤ 1 :=
    (weightedLangMass_mono μ hsub_ins).trans (weighted_kraft_mcmillan hμ hC')
  have hsplit : weightedLangMass μ (insert w C) = weightedLangMass μ C + weightedWordMass μ w := by
    rw [weightedLangMass, weightedLangMass]
    have hpt : ∀ x : List A,
        (if x ∈ insert w C then weightedWordMass μ x else 0) =
          (if x ∈ C then weightedWordMass μ x else 0) + (if x = w then weightedWordMass μ w else 0) := by
      intro x
      by_cases hxw : x = w
      · subst hxw
        rw [if_pos (Set.mem_insert _ _), if_neg hwC, if_pos rfl, zero_add]
      · simp [Set.mem_insert_iff, hxw]
    trans ∑' x : List A,
        ((if x ∈ C then weightedWordMass μ x else 0) + (if x = w then weightedWordMass μ w else 0))
    · exact tsum_congr fun x => by convert hpt x
    · rw [ENNReal.tsum_add, tsum_ite_eq]
  rw [hsplit, hone] at hmass_le
  have hpos : (0 : ℝ≥0∞) < weightedWordMass μ w := hμ.weightedWordMass_pos w
  have hlt : (1 : ℝ≥0∞) < 1 + weightedWordMass μ w := ENNReal.lt_add_right ENNReal.one_ne_top hpos.ne'
  exact not_lt_of_ge hmass_le hlt

end WeightedKraftMcMillan

section UniformMass

variable {A : Type*} [Fintype A] [Nonempty A]

/-- Uniform Bernoulli mass `|A|^{-|w|}` of a word `w : List A` in `ℝ≥0∞`. -/
noncomputable def wordMass (w : List A) : ℝ≥0∞ :=
  ((Fintype.card A : ℝ≥0∞)⁻¹) ^ w.length

/-- Uniform Bernoulli mass `μ(L) = ∑_{w ∈ L} |A|^{-|w|}` of a language `L`. -/
noncomputable def langMass (L : Set (List A)) : ℝ≥0∞ :=
  by classical exact ∑' w : List A, if w ∈ L then wordMass w else 0

/-- Mass of words of fixed length `m` in `L`: `μ(L ∩ A^m)`. -/
noncomputable def langMassLen (L : Set (List A)) (m : ℕ) : ℝ≥0∞ :=
  by classical exact ∑' w : {w : List A // w.length = m}, if w.1 ∈ L then wordMass w.1 else 0

omit [Nonempty A] in
theorem wordMass_eq_weightedWordMass (w : List A) :
    wordMass w = weightedWordMass (fun _ : A => (Fintype.card A : ℝ≥0∞)⁻¹) w := by
  simp [wordMass]

omit [Nonempty A] in
theorem langMass_eq_weightedLangMass (L : Set (List A)) :
    langMass L = weightedLangMass (fun _ : A => (Fintype.card A : ℝ≥0∞)⁻¹) L := by
  classical
  simp only [langMass, weightedLangMass, wordMass_eq_weightedWordMass]

omit [Nonempty A] in
theorem langMassLen_eq_weightedLangMassLen (L : Set (List A)) (m : ℕ) :
    langMassLen L m = weightedLangMassLen (fun _ : A => (Fintype.card A : ℝ≥0∞)⁻¹) L m := by
  classical
  simp only [langMassLen, weightedLangMassLen, wordMass_eq_weightedWordMass]

omit [Nonempty A] in
theorem wordMass_nil : (wordMass ([] : List A) : ℝ≥0∞) = 1 := by
  simp [wordMass]

omit [Nonempty A] in
theorem wordMass_append (u v : List A) :
    wordMass (u ++ v) = wordMass u * wordMass v := by
  simp [wordMass, pow_add]

omit [Nonempty A] in
theorem wordMass_pos (w : List A) : 0 < wordMass w := by
  have hcard_ne_top : (Fintype.card A : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hinv_pos : (0 : ℝ≥0∞) < (Fintype.card A : ℝ≥0∞)⁻¹ :=
    ENNReal.inv_pos.mpr hcard_ne_top
  exact ENNReal.pow_pos hinv_pos w.length

theorem wordMass_ne_top (w : List A) : wordMass w ≠ ⊤ := by
  rw [wordMass_eq_weightedWordMass]
  exact (IsPosLetterDist.uniform (A := A)).weightedWordMass_ne_top w

theorem wordMass_le_one (w : List A) : wordMass w ≤ 1 := by
  rw [wordMass_eq_weightedWordMass]
  exact (IsPosLetterDist.uniform (A := A)).weightedWordMass_le_one w

omit [Nonempty A] in
theorem langMass_mono {L₁ L₂ : Set (List A)} (h : L₁ ⊆ L₂) :
    langMass L₁ ≤ langMass L₂ := by
  simp only [langMass_eq_weightedLangMass]
  exact weightedLangMass_mono _ h

omit [Nonempty A] in
theorem langMass_eq_tsum_len (L : Set (List A)) :
    langMass L = ∑' m : ℕ, langMassLen L m := by
  simp only [langMass_eq_weightedLangMass, langMassLen_eq_weightedLangMassLen]
  exact weightedLangMass_eq_tsum_len _ L

theorem langMassLen_univ (m : ℕ) :
    langMassLen (Set.univ : Set (List A)) m = 1 := by
  rw [langMassLen_eq_weightedLangMassLen]
  exact weightedLangMassLen_univ IsPosLetterDist.uniform m

theorem langMass_univ :
    langMass (Set.univ : Set (List A)) = ⊤ := by
  rw [langMass_eq_weightedLangMass]
  exact weightedLangMass_univ IsPosLetterDist.uniform

omit [Nonempty A] in
theorem langMass_langMul_le (L₁ L₂ : Set (List A)) :
    langMass (langMul L₁ L₂) ≤ langMass L₁ * langMass L₂ := by
  simp only [langMass_eq_weightedLangMass]
  exact weightedLangMass_langMul_le _ L₁ L₂

omit [Nonempty A] in
theorem langMass_langMul_eq_of_unambiguous {L₁ L₂ : Set (List A)}
    (huniq : ∀ u₁ ∈ L₁, ∀ v₁ ∈ L₂, ∀ u₂ ∈ L₁, ∀ v₂ ∈ L₂,
      u₁ ++ v₁ = u₂ ++ v₂ → u₁ = u₂ ∧ v₁ = v₂) :
    langMass (langMul L₁ L₂) = langMass L₁ * langMass L₂ := by
  simp only [langMass_eq_weightedLangMass]
  exact weightedLangMass_langMul_eq_of_unambiguous _ huniq

/-- Finite Kraft–McMillan inequality: for any code `C` and any finite subset `S ⊆ C`,
`∑ x ∈ S, wordMass x ≤ 1`. -/
theorem kraft_mcmillan_finset {C : Set (List A)} (hC : IsCode C)
    (S : Finset (List A)) (hSC : (S : Set (List A)) ⊆ C) :
    ∑ x ∈ S, wordMass x ≤ 1 := by
  simp_rw [wordMass_eq_weightedWordMass]
  exact weighted_kraft_mcmillan_finset IsPosLetterDist.uniform hC S hSC

/-- Kraft–McMillan inequality for any code `C` (finite or infinite): `μ(C) ≤ 1`. -/
theorem kraft_mcmillan {C : Set (List A)} (hC : IsCode C) :
    langMass C ≤ 1 := by
  rw [langMass_eq_weightedLangMass]
  exact weighted_kraft_mcmillan IsPosLetterDist.uniform hC

omit [Nonempty A] in
/-- For any code `C`, `μ(C*) = ∑_{k : ℕ} μ(C)^k`. -/
theorem langMass_wordMonoid_eq_tsum_pow {C : Set (List A)} (hC : IsCode C) :
    langMass (WordMonoid C) = ∑' k : ℕ, (langMass C) ^ k := by
  simp only [langMass_eq_weightedLangMass]
  exact weightedLangMass_wordMonoid_eq_tsum_pow _ hC

/-- If `C` is a code and `μ(C*) = ⊤`, then `μ(C) = 1`. -/
theorem langMass_eq_one_of_isCode_wordMonoid_top {C : Set (List A)} (hC : IsCode C)
    (htop : langMass (WordMonoid C) = ⊤) :
    langMass C = 1 := by
  rw [langMass_eq_weightedLangMass] at htop ⊢
  exact weightedLangMass_eq_one_of_isCode_wordMonoid_top IsPosLetterDist.uniform hC htop

/-- Conversely, if `C` is a code with `μ(C) = 1`, then `C` is a maximal code. -/
theorem isMaximalCode_of_isCode_langMass_eq_one {C : Set (List A)} (hC : IsCode C)
    (hone : langMass C = 1) :
    IsMaximalCode C := by
  rw [langMass_eq_weightedLangMass] at hone
  exact isMaximalCode_of_isCode_weightedLangMass_eq_one IsPosLetterDist.uniform hC hone

end UniformMass

section WeightPullback

/-- General weight pullback under an injective word morphism `List.flatMap h`. -/
theorem weightedLangMass_pullback {A B : Type*} (ν : B → ℝ≥0∞) (h : A → List B)
    (h_inj : Function.Injective (List.flatMap h)) (C : Set (List A)) :
    weightedLangMass (fun a => weightedWordMass ν (h a)) C =
      weightedLangMass ν (List.flatMap h '' C) := by
  classical
  have hword : ∀ w : List A,
      weightedWordMass (fun a => weightedWordMass ν (h a)) w =
        weightedWordMass ν (w.flatMap h) := by
    intro w
    induction w with
    | nil => simp
    | cons a w ih =>
      rw [weightedWordMass_cons, List.flatMap_cons, weightedWordMass_append, ih]
  have hsub₁ : weightedLangMass (fun a => weightedWordMass ν (h a)) C =
      ∑' w : C, weightedWordMass (fun a => weightedWordMass ν (h a)) w.1 := by
    rw [weightedLangMass]
    simp_rw [← Set.indicator_apply (s := C) (f := weightedWordMass (fun a => weightedWordMass ν (h a)))]
    exact (tsum_subtype C (weightedWordMass (fun a => weightedWordMass ν (h a)))).symm
  have hsub₂ : weightedLangMass ν (List.flatMap h '' C) =
      ∑' y : (List.flatMap h '' C), weightedWordMass ν y.1 := by
    rw [weightedLangMass]
    simp_rw [← Set.indicator_apply (s := List.flatMap h '' C) (f := weightedWordMass ν)]
    exact (tsum_subtype (List.flatMap h '' C) (weightedWordMass ν)).symm
  rw [hsub₁, hsub₂]
  let f : C → (List.flatMap h '' C) := fun w => ⟨w.1.flatMap h, w.1, w.2, rfl⟩
  have hbij : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · rintro ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ heq
      have hflat : w₁.flatMap h = w₂.flatMap h := congrArg Subtype.val heq
      exact Subtype.ext (h_inj hflat)
    · rintro ⟨y, w, hw, rfl⟩
      exact ⟨⟨w, hw⟩, rfl⟩
  let e : C ≃ (List.flatMap h '' C) := Equiv.ofBijective f hbij
  rw [← e.tsum_eq (fun y : (List.flatMap h '' C) => weightedWordMass ν y.1)]
  refine tsum_congr fun w => ?_
  exact hword w.1

/-- Prefix-encoding weight pullback: for an injective encoding `List.flatMap h`,
the weighted mass of `C` under `a ↦ wordMass (h a)` equals the uniform mass of `h(C)`. -/
theorem weightedLangMass_eq_langMass_image {A B : Type*} [Fintype A] [Fintype B]
    (h : A → List B) (h_inj : Function.Injective (List.flatMap h))
    (C : Set (List A)) :
    weightedLangMass (fun a => wordMass (h a)) C = langMass (List.flatMap h '' C) := by
  simp_rw [wordMass_eq_weightedWordMass, langMass_eq_weightedLangMass]
  exact weightedLangMass_pullback _ h h_inj C

end WeightPullback

end BoundedCodeFactors
