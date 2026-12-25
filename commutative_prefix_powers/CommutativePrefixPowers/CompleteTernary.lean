module

public import CommutativePrefixPowers.TernaryExample
public import CommutativePrefixPowers.PersistentObstruction
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic

@[expose] public section

set_option autoImplicit false

/-!
# Sections 8–9: The 4,213-word complete ternary code `Z` and its permanent deficit

This module constructs the complete ternary code `Z = 1 + L (A - 1) K` over `Fin 3`
(`0 = a`, `1 = b`, `2 = z`) from Section 8, proves nonnegativity via the exact cancellation
matching of equations (5)–(6), proves unique decipherability via `K (Z* L) = (1 - A)⁻¹` and the
prefix `zz`, deduces `|Z| = 4,213`, maximum word length `32`, Kraft equality
`∑ w ∈ Z, 3^(32 - |w|) = 3^32`, maximality, and completeness, verifies the structural
comparison with `C` at `z = 0`, and proves the Section 9 weight bound `wt₃ ≤ 2r - 1` and exact
permanent deficit `[a^(8r-2) b^(3r) z] B_r(Z) = -1` for every `r ≥ 1`.
-/

namespace CommutativePrefixPowers

/-! ### 1. General noncommutative series helpers (`wsStar`, `wsEvalOn`, `wsToCSOn`) -/

/-- Noncommutative Kleene star of a word series `F` with `F [] = 0`, defined by length recursion. -/
def wsStar {α : Type*} (F : WordSeries α) (w : List α) : ℤ :=
  if _h : w = [] then 1
  else ∑ i : Fin w.length, F (w.take (i.1 + 1)) * wsStar F (w.drop (i.1 + 1))
termination_by w.length
decreasing_by
  simp only [List.length_drop]
  have hi : i.1 < w.length := i.2
  omega

theorem wsStar_nil {α : Type*} (F : WordSeries α) : wsStar F [] = 1 := by
  rw [wsStar]; simp

theorem wsStar_ne_nil {α : Type*} (F : WordSeries α) {w : List α} (hw : w ≠ []) :
    wsStar F w = ∑ i : Fin w.length, F (w.take (i.1 + 1)) * wsStar F (w.drop (i.1 + 1)) := by
  conv_lhs => rw [wsStar]
  simp [hw]

theorem one_sub_mul_wsStar {α : Type*} (F : WordSeries α) (hF0 : F [] = 0) :
    wsMul (wsSub wsOne F) (wsStar F) = wsOne := by
  funext w
  unfold wsMul wsSub wsOne
  by_cases hw : w = []
  · subst hw
    simp [wsStar_nil, hF0]
  · simp only [hw, ite_false]
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, List.take_zero, List.drop_zero, ite_true, hF0, sub_zero, one_mul]
    have htail :
        (∑ i : Fin w.length,
          ((if w.take (i.succ : ℕ) = [] then (1 : ℤ) else 0) - F (w.take (i.succ : ℕ))) *
            wsStar F (w.drop (i.succ : ℕ))) =
        -(∑ i : Fin w.length, F (w.take (i.1 + 1)) * wsStar F (w.drop (i.1 + 1))) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i _
      have hne : w.take (i.1 + 1) ≠ [] := by
        intro h
        have hlen : (w.take (i.1 + 1)).length = 0 := by rw [h]; rfl
        rw [List.length_take] at hlen
        have hi : i.1 < w.length := i.2
        omega
      simp only [Fin.val_succ, hne, ite_false, zero_sub, neg_mul]
    rw [htail, wsStar_ne_nil F hw, add_neg_cancel]

theorem wsStar_eq_one_add_mul {α : Type*} (F : WordSeries α) (hF0 : F [] = 0) :
    wsStar F = wsAdd wsOne (wsMul F (wsStar F)) := by
  have h := one_sub_mul_wsStar F hF0
  funext w
  have hw := congrFun h w
  rw [wsSub_mul, wsOne_mul] at hw
  simp only [wsSub, wsAdd] at hw ⊢
  omega

theorem wsStar_nonneg {α : Type*} {F : WordSeries α} (hF : ∀ w, 0 ≤ F w) :
    ∀ w : List α, 0 ≤ wsStar F w := by
  intro w
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | ind n ih =>
    by_cases hw : w = []
    · subst hw; simp [wsStar_nil]
    · rw [wsStar_ne_nil F hw]
      apply Finset.sum_nonneg
      intro i _
      apply mul_nonneg (hF _)
      apply ih (w.drop (i.1 + 1)).length
      · rw [List.length_drop]; have := i.2; omega
      · rfl

theorem le_wsStar {α : Type*} {F : WordSeries α} (hF0 : F [] = 0) (hF : ∀ w, 0 ≤ F w)
    (w : List α) : F w ≤ wsStar F w := by
  by_cases hw : w = []
  · subst hw; simp [hF0, wsStar_nil]
  · rw [wsStar_ne_nil F hw]
    have hpos : 0 < w.length := List.length_pos_of_ne_nil hw
    let ilast : Fin w.length := ⟨w.length - 1, by omega⟩
    have hsingle := Finset.single_le_sum
      (f := fun i : Fin w.length => F (w.take (i.1 + 1)) * wsStar F (w.drop (i.1 + 1)))
      (fun i _ => mul_nonneg (hF _) (wsStar_nonneg hF _)) (Finset.mem_univ ilast)
    have hlen : ilast.1 + 1 = w.length := by dsimp [ilast]; omega
    rw [hlen, List.take_length, List.drop_length, wsStar_nil, mul_one] at hsingle
    exact hsingle

theorem wsMul_nonneg {α : Type*} {F G : WordSeries α}
    (hF : ∀ w, 0 ≤ F w) (hG : ∀ w, 0 ≤ G w) :
    ∀ w, 0 ≤ wsMul F G w := by
  intro w
  unfold wsMul
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hF _) (hG _)

theorem wsMul_term_le {α : Type*} {F G : WordSeries α}
    (hF : ∀ w, 0 ≤ F w) (hG : ∀ w, 0 ≤ G w) (u v : List α) :
    F u * G v ≤ wsMul F G (u ++ v) := by
  unfold wsMul
  let idx : Fin ((u ++ v).length + 1) := ⟨u.length, by rw [List.length_append]; omega⟩
  have hle := Finset.single_le_sum
    (f := fun i : Fin ((u ++ v).length + 1) => F ((u ++ v).take i) * G ((u ++ v).drop i))
    (fun i _ => mul_nonneg (hF _) (hG _)) (Finset.mem_univ idx)
  simpa [idx] using hle

theorem wsStar_eq_starCount {α : Type*} [DecidableEq α]
    (C : Finset (List α)) (hne : ∀ w ∈ C, w ≠ []) :
    wsStar (wsInd C) = fun w => (starCount C hne w : ℤ) := by
  have hC0 : wsInd C [] = 0 := by
    simp [wsInd, show [] ∉ C from fun h => hne [] h rfl]
  have h1 := one_sub_mul_wsStar (wsInd C) hC0
  have h2 := one_sub_ind_mul_starCount C hne
  apply wsMul_left_cancel_of_const_one (P := wsSub wsOne (wsInd C))
  · simp [wsSub, wsOne, hC0]
  · exact h1.trans h2.symm

/-- Finite-support evaluation of a `WordSeries α` into a commutative ring `R` via letter weights
`f : α → R`. -/
def wsEvalOn {α R : Type*} [CommRing R] (B : Finset (List α)) (f : α → R)
    (F : WordSeries α) : R :=
  ∑ w ∈ B, (F w : R) * (w.map f).prod

theorem wsEvalOn_eq_of_subset {α R : Type*} [CommRing R] {B₁ B₂ : Finset (List α)}
    (hsub : B₁ ⊆ B₂) (f : α → R) {F : WordSeries α}
    (hsupp : ∀ w, F w ≠ 0 → w ∈ B₁) :
    wsEvalOn B₁ f F = wsEvalOn B₂ f F := by
  unfold wsEvalOn
  refine Finset.sum_subset hsub ?_
  intro w _ hw1
  have h0 : F w = 0 := by
    by_contra hne
    exact hw1 (hsupp w hne)
  simp [h0]

theorem wsEvalOn_wsOne {α R : Type*} [CommRing R] {B : Finset (List α)}
    (hnil : [] ∈ B) (f : α → R) :
    wsEvalOn B f wsOne = 1 := by
  unfold wsEvalOn wsOne
  rw [Finset.sum_eq_single []]
  · simp
  · intro w _ hw; simp [hw]
  · intro h; exact absurd hnil h

theorem wsEvalOn_wsAdd {α R : Type*} [CommRing R] (B : Finset (List α)) (f : α → R)
    (F G : WordSeries α) :
    wsEvalOn B f (wsAdd F G) = wsEvalOn B f F + wsEvalOn B f G := by
  unfold wsEvalOn wsAdd
  simp_rw [Int.cast_add, add_mul, Finset.sum_add_distrib]

theorem wsEvalOn_wsSub {α R : Type*} [CommRing R] (B : Finset (List α)) (f : α → R)
    (F G : WordSeries α) :
    wsEvalOn B f (wsSub F G) = wsEvalOn B f F - wsEvalOn B f G := by
  unfold wsEvalOn wsSub
  simp_rw [Int.cast_sub, sub_mul, Finset.sum_sub_distrib]

theorem wsEvalOn_wsInd {α R : Type*} [DecidableEq α] [CommRing R]
    (S : Finset (List α)) (f : α → R) :
    wsEvalOn S f (wsInd S) = ∑ w ∈ S, (w.map f).prod := by
  unfold wsEvalOn wsInd
  apply Finset.sum_congr rfl
  intro w hw
  simp [hw]

/-- Reusable bijection between finite-support `wsMul F G w` and product pairs `p.1 ++ p.2 = w`. -/
theorem wsMul_eq_sum_pairs {α : Type*} [DecidableEq α]
    {B₁ B₂ : Finset (List α)} {F G : WordSeries α}
    (hF : ∀ w, F w ≠ 0 → w ∈ B₁) (hG : ∀ w, G w ≠ 0 → w ∈ B₂)
    (w : List α) :
    wsMul F G w = ∑ p ∈ (B₁ ×ˢ B₂).filter (fun p => p.1 ++ p.2 = w), F p.1 * G p.2 := by
  unfold wsMul
  rw [← Finset.sum_filter_ne_zero]
  symm
  rw [← Finset.sum_filter_ne_zero]
  refine Finset.sum_bij
    (fun p hp =>
      (⟨p.1.length, by
        have hcat : p.1 ++ p.2 = w := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
        have hlen : p.1.length + p.2.length = w.length := by rw [← List.length_append, hcat]
        omega⟩ : Fin (w.length + 1)))
    ?_ ?_ ?_ ?_
  · intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hp1, hne⟩
    have hcat : p.1 ++ p.2 = w := (Finset.mem_filter.mp hp1).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have htake : w.take p.1.length = p.1 := by rw [← hcat]; exact List.take_left
    have hdrop : w.drop p.1.length = p.2 := by rw [← hcat]; exact List.drop_left
    simpa [htake, hdrop] using hne
  · intro p₁ hp₁ p₂ hp₂ hfin
    have hlen : p₁.1.length = p₂.1.length := congrArg Fin.val hfin
    have hcat1 : p₁.1 ++ p₁.2 = w := (Finset.mem_filter.mp (Finset.mem_filter.mp hp₁).1).2
    have hcat2 : p₂.1 ++ p₂.2 = w := (Finset.mem_filter.mp (Finset.mem_filter.mp hp₂).1).2
    have hf1 : p₁.1 = p₂.1 := by
      have t1 : w.take p₁.1.length = p₁.1 := by rw [← hcat1]; exact List.take_left
      have t2 : w.take p₂.1.length = p₂.1 := by rw [← hcat2]; exact List.take_left
      rw [← t1, ← t2, hlen]
    have hf2 : p₁.2 = p₂.2 := by
      have d1 : w.drop p₁.1.length = p₁.2 := by rw [← hcat1]; exact List.drop_left
      have d2 : w.drop p₂.1.length = p₂.2 := by rw [← hcat2]; exact List.drop_left
      rw [← d1, ← d2, hlen]
    exact Prod.ext hf1 hf2
  · intro i hi
    have hne : F (w.take i) * G (w.drop i) ≠ 0 := (Finset.mem_filter.mp hi).2
    refine ⟨(w.take i, w.drop i), Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨hF _ (left_ne_zero_of_mul hne), hG _ (right_ne_zero_of_mul hne)⟩,
        List.take_append_drop _ _⟩, hne⟩, ?_⟩
    apply Fin.ext
    dsimp only
    rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt_succ i.2)]
  · intro p hp
    have hcat : p.1 ++ p.2 = w := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
    have htake : w.take p.1.length = p.1 := by rw [← hcat]; exact List.take_left
    have hdrop : w.drop p.1.length = p.2 := by rw [← hcat]; exact List.drop_left
    simp [htake, hdrop]

theorem wsEvalOn_wsMul {α R : Type*} [DecidableEq α] [CommRing R]
    {B₁ B₂ B₃ : Finset (List α)} (f : α → R)
    {F G : WordSeries α}
    (hF : ∀ w, F w ≠ 0 → w ∈ B₁)
    (hG : ∀ w, G w ≠ 0 → w ∈ B₂)
    (hB3 : ∀ u ∈ B₁, ∀ v ∈ B₂, u ++ v ∈ B₃) :
    wsEvalOn B₃ f (wsMul F G) = wsEvalOn B₁ f F * wsEvalOn B₂ f G := by
  let Bimg := (B₁ ×ˢ B₂).image (fun p => p.1 ++ p.2)
  have hsupp_mul : ∀ w, wsMul F G w ≠ 0 → w ∈ Bimg := by
    intro w hw
    unfold wsMul at hw
    have hex : ∃ i : Fin (w.length + 1), F (w.take i) * G (w.drop i) ≠ 0 := by
      by_contra hall; push Not at hall
      exact hw (Finset.sum_eq_zero fun i _ => hall i)
    rcases hex with ⟨i, hi⟩
    exact Finset.mem_image.mpr
      ⟨(w.take i, w.drop i), Finset.mem_product.mpr
        ⟨hF _ (left_ne_zero_of_mul hi), hG _ (right_ne_zero_of_mul hi)⟩,
        List.take_append_drop _ _⟩
  have hsub : Bimg ⊆ B₃ := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨⟨u, v⟩, hp, rfl⟩
    exact hB3 u (Finset.mem_product.mp hp).1 v (Finset.mem_product.mp hp).2
  rw [← wsEvalOn_eq_of_subset hsub f hsupp_mul]
  unfold wsEvalOn
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_product']
  have hmaps : ∀ p ∈ B₁ ×ˢ B₂, p.1 ++ p.2 ∈ Bimg := fun p hp =>
    Finset.mem_image.mpr ⟨p, hp, rfl⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  apply Finset.sum_congr rfl
  intro w _
  rw [wsMul_eq_sum_pairs hF hG w, Int.cast_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x hx
  have hcat : x.1 ++ x.2 = w := (Finset.mem_filter.mp hx).2
  rw [← hcat, List.map_append, List.prod_append, Int.cast_mul]
  ring

/-- Commutative projection of a finite-support `WordSeries α` onto `CommSeries α`. -/
def wsToCSOn {α : Type*} [Fintype α] [DecidableEq α]
    (B : Finset (List α)) (F : WordSeries α) : CommSeries α :=
  fun v => ∑ w ∈ B.filter (fun w => ∀ c : α, w.count c = v c), F w

theorem wsToCSOn_eq_of_subset {α : Type*} [Fintype α] [DecidableEq α]
    {B₁ B₂ : Finset (List α)} (hsub : B₁ ⊆ B₂) {F : WordSeries α}
    (hsupp : ∀ w, F w ≠ 0 → w ∈ B₁) :
    wsToCSOn B₁ F = wsToCSOn B₂ F := by
  funext v
  unfold wsToCSOn
  refine Finset.sum_subset (Finset.filter_subset_filter _ hsub) ?_
  intro w hw2 hw1
  by_contra hne
  have hwB1 : w ∈ B₁ := hsupp w hne
  have hcnt : ∀ c : α, w.count c = v c := (Finset.mem_filter.mp hw2).2
  exact hw1 (Finset.mem_filter.mpr ⟨hwB1, hcnt⟩)

theorem wsToCSOn_wsOne {α : Type*} [Fintype α] [DecidableEq α]
    {B : Finset (List α)} (hnil : [] ∈ B) :
    wsToCSOn B wsOne = csOne := by
  funext v
  unfold wsToCSOn wsOne csOne
  by_cases hv : v = 0
  · subst hv
    rw [ite_eq_left_iff.mpr (fun h => absurd rfl h)]
    rw [Finset.sum_eq_single []]
    · simp
    · intro w _ hw; simp [hw]
    · intro h
      exact absurd (Finset.mem_filter.mpr ⟨hnil, fun c => by simp⟩) h
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hv)]
    apply Finset.sum_eq_zero
    intro w hw
    have hcnt := (Finset.mem_filter.mp hw).2
    have hwne : w ≠ [] := by
      intro h; subst h
      apply hv; funext c; simpa using (hcnt c).symm
    simp [hwne]

theorem wsToCSOn_wsAdd {α : Type*} [Fintype α] [DecidableEq α]
    (B : Finset (List α)) (F G : WordSeries α) :
    wsToCSOn B (wsAdd F G) = csAdd (wsToCSOn B F) (wsToCSOn B G) := by
  funext v; unfold wsToCSOn wsAdd csAdd; rw [Finset.sum_add_distrib]

theorem wsToCSOn_wsSub {α : Type*} [Fintype α] [DecidableEq α]
    (B : Finset (List α)) (F G : WordSeries α) :
    wsToCSOn B (wsSub F G) = csSub (wsToCSOn B F) (wsToCSOn B G) := by
  funext v; unfold wsToCSOn wsSub csSub; rw [Finset.sum_sub_distrib]

theorem wsToCSOn_wsInd {α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset (List α)) :
    wsToCSOn S (wsInd S) = csHist S := by
  funext v
  unfold wsToCSOn wsInd csHist
  have : ∀ w ∈ S.filter (fun w => ∀ c : α, w.count c = v c),
      (if w ∈ S then (1 : ℤ) else 0) = 1 := fun w hw =>
    ite_eq_left_iff.mpr (fun h => absurd (Finset.mem_filter.mp hw).1 h)
  rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_one]

theorem wsToCSOn_wsMul {α : Type*} [Fintype α] [DecidableEq α]
    {B₁ B₂ B₃ : Finset (List α)} {F G : WordSeries α}
    (hF : ∀ w, F w ≠ 0 → w ∈ B₁)
    (hG : ∀ w, G w ≠ 0 → w ∈ B₂)
    (hB3 : ∀ u ∈ B₁, ∀ v ∈ B₂, u ++ v ∈ B₃) :
    wsToCSOn B₃ (wsMul F G) = csMul (wsToCSOn B₁ F) (wsToCSOn B₂ G) := by
  let Bimg := (B₁ ×ˢ B₂).image (fun p => p.1 ++ p.2)
  have hsupp_mul : ∀ w, wsMul F G w ≠ 0 → w ∈ Bimg := by
    intro w hw
    unfold wsMul at hw
    have hex : ∃ i : Fin (w.length + 1), F (w.take i) * G (w.drop i) ≠ 0 := by
      by_contra hall; push Not at hall
      exact hw (Finset.sum_eq_zero fun i _ => hall i)
    rcases hex with ⟨i, hi⟩
    exact Finset.mem_image.mpr
      ⟨(w.take i, w.drop i), Finset.mem_product.mpr
        ⟨hF _ (left_ne_zero_of_mul hi), hG _ (right_ne_zero_of_mul hi)⟩,
        List.take_append_drop _ _⟩
  have hsub : Bimg ⊆ B₃ := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨⟨u, v⟩, hp, rfl⟩
    exact hB3 u (Finset.mem_product.mp hp).1 v (Finset.mem_product.mp hp).2
  rw [← wsToCSOn_eq_of_subset hsub hsupp_mul]
  funext v
  unfold wsToCSOn csMul
  let P := (B₁ ×ˢ B₂).filter (fun p => ∀ c : α, (p.1 ++ p.2).count c = v c)
  have hlhs :
      (∑ w ∈ Bimg.filter (fun w => ∀ c : α, w.count c = v c), wsMul F G w) =
      ∑ p ∈ P, F p.1 * G p.2 := by
    have hmaps : ∀ p ∈ P, p.1 ++ p.2 ∈ Bimg.filter (fun w => ∀ c : α, w.count c = v c) := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hp1, hcnt⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨p, hp1, rfl⟩, hcnt⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    apply Finset.sum_congr rfl
    intro w hw
    have hwcnt : ∀ c : α, w.count c = v c := (Finset.mem_filter.mp hw).2
    have hfib : P.filter (fun p => p.1 ++ p.2 = w) =
        (B₁ ×ˢ B₂).filter (fun p => p.1 ++ p.2 = w) := by
      ext p; simp only [P, Finset.mem_filter]
      exact ⟨fun ⟨⟨h1, _⟩, h3⟩ => ⟨h1, h3⟩,
             fun ⟨h1, h3⟩ => ⟨⟨h1, fun c => by rw [h3]; exact hwcnt c⟩, h3⟩⟩
    rw [hfib, wsMul_eq_sum_pairs hF hG w]
  have hrhs :
      (∑ u ∈ boxFinset v,
        (∑ x ∈ B₁.filter (fun w => ∀ c : α, w.count c = u c), F x) *
        (∑ y ∈ B₂.filter (fun w => ∀ c : α, w.count c = v c - u c), G y)) =
      ∑ p ∈ P, F p.1 * G p.2 := by
    have hmaps : ∀ p ∈ P, (fun c => p.1.count c) ∈ boxFinset v := by
      intro p hp
      rw [mem_boxFinset]
      intro c
      have hcnt := (Finset.mem_filter.mp hp).2 c
      rw [List.count_append] at hcnt
      omega
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    apply Finset.sum_congr rfl
    intro u hu
    have hu_le : ∀ c : α, u c ≤ v c := mem_boxFinset.mp hu
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_product']
    apply Finset.sum_congr
    · ext ⟨x, y⟩
      simp only [P, Finset.mem_product, Finset.mem_filter, funext_iff]
      constructor
      · rintro ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
        refine ⟨⟨⟨hx1, hy1⟩, fun c => ?_⟩, hx2⟩
        rw [List.count_append, hx2 c, hy2 c]
        have := hu_le c; omega
      · rintro ⟨⟨⟨hx1, hy1⟩, hsum⟩, hx2⟩
        refine ⟨⟨hx1, hx2⟩, ⟨hy1, fun c => ?_⟩⟩
        have h := hsum c
        rw [List.count_append, hx2 c] at h
        omega
    · intro _ _; rfl
  exact hlhs.trans hrhs.symm

/-! ### 2. Explicit Section 8 definitions over `Fin 3` (`0 = a`, `1 = b`, `2 = z`) -/

def word3_u : List (Fin 3) := [0, 0, 1]
def word3_m : List (Fin 3) := [2, 0, 1]
def word3_c : List (Fin 3) := [1, 2, 0, 1, 2]
def word3_N : List (Fin 3) := [0, 1, 0, 0]
def word3_w : List (Fin 3) := [0, 1, 0, 2, 1, 0]
def word3_wN : List (Fin 3) := word3_w ++ word3_N

def P3_list : List (List (Fin 3)) := P_list.map embed2

def T3_list : List (List (Fin 3)) :=
  (P3_list.map (· ++ word3_m)) ++
    [word3_m ++ word3_u, word3_c, word3_c ++ word3_u, word3_c ++ [1, 0, 1]]

def L3_list : List (List (Fin 3)) :=
  P3_list ++ T3_list ++ (T3_list.map (· ++ word3_m)) ++ [word3_c ++ word3_m ++ word3_m]

def U3_list : List (List (Fin 3)) :=
  [[], [0], [1], [0, 1], [2], [1, 2], [0, 1, 2], [2, 0, 1, 2]]

def bV3_list : List (List (Fin 3)) :=
  [[1, 0], [1, 1], word3_c]

def A3_list : List (List (Fin 3)) := [[0], [1], [2]]

def S3_list : List (List (Fin 3)) :=
  [ [0, 0], [0, 0, 1], [0, 0, 1, 2], [0, 2], [0, 2, 0, 1, 2],
    [1, 0], [1, 0, 1], [1, 0, 1, 2], [1, 1], [1, 1, 2], [1, 2, 0, 1, 2],
    [2, 0], [2, 0, 1], [2, 1], [2, 1, 2], [2, 2], [2, 2, 0, 1, 2] ]

def UbV3_list : List (List (Fin 3)) :=
  U3_list.flatMap fun u => bV3_list.map fun bv => u ++ bv

def UbVt3_list : List (List (Fin 3)) :=
  (UbV3_list.map (· ++ word3_N)) ++ (UbV3_list.map (· ++ word3_wN))

def K3_pos_list : List (List (Fin 3)) :=
  U3_list ++ UbVt3_list

def K3_neg_list : List (List (Fin 3)) :=
  [word3_N, word3_wN]

def L3_finset : Finset (List (Fin 3)) := L3_list.toFinset
def U3_finset : Finset (List (Fin 3)) := U3_list.toFinset
def bV3_finset : Finset (List (Fin 3)) := bV3_list.toFinset
def A3_finset : Finset (List (Fin 3)) := A3_list.toFinset
def S3_finset : Finset (List (Fin 3)) := S3_list.toFinset
def UbV3_finset : Finset (List (Fin 3)) := UbV3_list.toFinset
def UbVt3_finset : Finset (List (Fin 3)) := UbVt3_list.toFinset
def K3_pos_finset : Finset (List (Fin 3)) := K3_pos_list.toFinset
def K3_neg_finset : Finset (List (Fin 3)) := K3_neg_list.toFinset
def K3_supp_finset : Finset (List (Fin 3)) := K3_pos_finset ∪ K3_neg_finset
def tails3_finset : Finset (List (Fin 3)) := K3_neg_finset

theorem L3_list_nodup : L3_list.Nodup := by decide
theorem U3_list_nodup : U3_list.Nodup := by decide
theorem bV3_list_nodup : bV3_list.Nodup := by decide
theorem S3_list_nodup : S3_list.Nodup := by decide
theorem UbV3_list_nodup : UbV3_list.Nodup := by decide
theorem UbVt3_list_nodup : UbVt3_list.Nodup := by decide
theorem K3_pos_list_nodup : K3_pos_list.Nodup := by decide
theorem K3_neg_list_nodup : K3_neg_list.Nodup := by decide
theorem K3_pos_neg_disjoint : ∀ w ∈ K3_neg_list, w ∉ K3_pos_list := by decide

theorem L3_card : L3_finset.card = 39 := by
  rw [L3_finset, List.toFinset_card_of_nodup L3_list_nodup]; decide

theorem U3_card : U3_finset.card = 8 := by
  rw [U3_finset, List.toFinset_card_of_nodup U3_list_nodup]; decide

theorem S3_card : S3_finset.card = 17 := by
  rw [S3_finset, List.toFinset_card_of_nodup S3_list_nodup]; decide

theorem K3_pos_card : K3_pos_finset.card = 56 := by
  rw [K3_pos_finset, List.toFinset_card_of_nodup K3_pos_list_nodup]; decide

theorem K3_neg_card : K3_neg_finset.card = 2 := by
  rw [K3_neg_finset, List.toFinset_card_of_nodup K3_neg_list_nodup]; decide

def L3_ws : WordSeries (Fin 3) := wsInd L3_finset
def U3_ws : WordSeries (Fin 3) := wsInd U3_finset
def bV3_ws : WordSeries (Fin 3) := wsInd bV3_finset
def A3_ws : WordSeries (Fin 3) := wsInd A3_finset
def D3_ws : WordSeries (Fin 3) := wsSub wsOne A3_ws
def S3_ws : WordSeries (Fin 3) := wsInd S3_finset
def tails3_ws : WordSeries (Fin 3) := wsInd tails3_finset
def K3_ws : WordSeries (Fin 3) :=
  wsAdd U3_ws (wsMul (wsSub (wsMul U3_ws bV3_ws) wsOne) tails3_ws)
def Z3_ws : WordSeries (Fin 3) :=
  wsAdd wsOne (wsMul L3_ws (wsMul (wsSub A3_ws wsOne) K3_ws))

/-- Helper: indicator of a product `X * Y` when concatenation is injective on `X ×ˢ Y`. -/
theorem wsMul_wsInd_eq_image {α : Type*} [DecidableEq α]
    (X Y : Finset (List α))
    (hinj : ∀ x₁ ∈ X, ∀ y₁ ∈ Y, ∀ x₂ ∈ X, ∀ y₂ ∈ Y, x₁ ++ y₁ = x₂ ++ y₂ → x₁ = x₂ ∧ y₁ = y₂) :
    wsMul (wsInd X) (wsInd Y) = wsInd ((X ×ˢ Y).image fun p => p.1 ++ p.2) := by
  funext w
  unfold wsMul wsInd
  by_cases hw : w ∈ (X ×ˢ Y).image fun p => p.1 ++ p.2
  · rw [ite_eq_left_iff.mpr (fun h => absurd hw h)]
    rcases Finset.mem_image.mp hw with ⟨⟨x, y⟩, hxy, rfl⟩
    rcases Finset.mem_product.mp hxy with ⟨hx, hy⟩
    let idx : Fin ((x ++ y).length + 1) := ⟨x.length, by rw [List.length_append]; omega⟩
    rw [Finset.sum_eq_single idx]
    · simp [idx, hx, hy]
    · intro i _ hi
      by_cases h1 : (x ++ y).take i ∈ X
      · by_cases h2 : (x ++ y).drop i ∈ Y
        · have heq := hinj _ h1 _ h2 x hx y hy (List.take_append_drop i (x ++ y))
          have hlen : ((x ++ y).take i).length = x.length := by rw [heq.1]
          rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt_succ i.2)] at hlen
          exact absurd (Fin.ext hlen) hi
        · simp [h2]
      · simp [h1]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hw)]
    apply Finset.sum_eq_zero
    intro i _
    by_cases h1 : w.take i ∈ X
    · by_cases h2 : w.drop i ∈ Y
      · exfalso
        exact hw (Finset.mem_image.mpr ⟨(w.take i, w.drop i),
          Finset.mem_product.mpr ⟨h1, h2⟩, List.take_append_drop _ _⟩)
      · simp [h2]
    · simp [h1]

/-- Any suffix-free set `Y` makes `(x, y) ↦ x ++ y` injective on `X ×ˢ Y`. -/
theorem concat_inj_of_suffix_free {α : Type*}
    {X Y : Finset (List α)}
    (hsuf : ∀ y₁ ∈ Y, ∀ y₂ ∈ Y, y₁ <:+ y₂ → y₁ = y₂) :
    ∀ x₁ ∈ X, ∀ y₁ ∈ Y, ∀ x₂ ∈ X, ∀ y₂ ∈ Y, x₁ ++ y₁ = x₂ ++ y₂ → x₁ = x₂ ∧ y₁ = y₂ := by
  intro x₁ _ y₁ hy₁ x₂ _ y₂ hy₂ hcat
  have hy : y₁ = y₂ := by
    have hlen : x₁.length + y₁.length = x₂.length + y₂.length := by
      simpa [List.length_append] using congrArg List.length hcat
    by_cases hle : y₁.length ≤ y₂.length
    · have hs : y₁ <:+ y₂ := by
        refine ⟨x₁.drop x₂.length, ?_⟩
        have hdrop : (x₁ ++ y₁).drop x₂.length = y₂ := by rw [hcat]; exact List.drop_left
        rw [List.drop_append_of_le_length (by omega)] at hdrop
        exact hdrop
      exact hsuf y₁ hy₁ y₂ hy₂ hs
    · have hs : y₂ <:+ y₁ := by
        refine ⟨x₂.drop x₁.length, ?_⟩
        have hdrop : (x₂ ++ y₂).drop x₁.length = y₁ := by rw [← hcat]; exact List.drop_left
        rw [List.drop_append_of_le_length (by omega)] at hdrop
        exact hdrop
      exact (hsuf y₂ hy₂ y₁ hy₁ hs).symm
  subst hy
  exact ⟨List.append_cancel_right hcat, rfl⟩

/-- Suffix-freeness of `S3`, `bV3`, `A3` (checked on lists, lifted to finsets). -/
theorem S3_suffix_free : ∀ s₁ ∈ S3_finset, ∀ s₂ ∈ S3_finset, s₁ <:+ s₂ → s₁ = s₂ := by
  have h : ∀ s₁ ∈ S3_list, ∀ s₂ ∈ S3_list, s₁ <:+ s₂ → s₁ = s₂ := by decide
  intro s₁ hs₁ s₂ hs₂; exact h s₁ (List.mem_toFinset.mp hs₁) s₂ (List.mem_toFinset.mp hs₂)

theorem bV3_suffix_free : ∀ v₁ ∈ bV3_finset, ∀ v₂ ∈ bV3_finset, v₁ <:+ v₂ → v₁ = v₂ := by
  have h : ∀ v₁ ∈ bV3_list, ∀ v₂ ∈ bV3_list, v₁ <:+ v₂ → v₁ = v₂ := by decide
  intro v₁ hv₁ v₂ hv₂; exact h v₁ (List.mem_toFinset.mp hv₁) v₂ (List.mem_toFinset.mp hv₂)

theorem A3_suffix_free : ∀ a₁ ∈ A3_finset, ∀ a₂ ∈ A3_finset, a₁ <:+ a₂ → a₁ = a₂ := by
  have h : ∀ a₁ ∈ A3_list, ∀ a₂ ∈ A3_list, a₁ <:+ a₂ → a₁ = a₂ := by decide
  intro a₁ ha₁ a₂ ha₂; exact h a₁ (List.mem_toFinset.mp ha₁) a₂ (List.mem_toFinset.mp ha₂)

theorem S3_ws_eq : S3_ws = wsAdd wsOne (wsMul (wsSub A3_ws wsOne) U3_ws) := by
  let AU_list : List (List (Fin 3)) := A3_list.flatMap fun a => U3_list.map fun u => a ++ u
  have hAU_eq : (A3_finset ×ˢ U3_finset).image (fun p => p.1 ++ p.2) = AU_list.toFinset := by
    ext w
    simp only [AU_list, Finset.mem_image, Finset.mem_product, A3_finset, U3_finset,
      List.mem_toFinset, List.mem_flatMap, List.mem_map]
    exact ⟨fun ⟨⟨a, u⟩, ⟨ha, hu⟩, heq⟩ => ⟨a, ha, u, hu, heq⟩,
           fun ⟨a, ha, u, hu, heq⟩ => ⟨(a, u), ⟨ha, hu⟩, heq⟩⟩
  have hAU : wsMul A3_ws U3_ws = wsInd AU_list.toFinset := by
    rw [A3_ws, U3_ws, wsMul_wsInd_eq_image, hAU_eq]
    intro x₁ hx₁ y₁ _ x₂ hx₂ y₂ _ hcat
    have hA1 : ∀ a ∈ A3_list, a.length = 1 := by decide
    have hx1 : x₁.length = 1 := hA1 x₁ (List.mem_toFinset.mp hx₁)
    have hx2 : x₂.length = 1 := hA1 x₂ (List.mem_toFinset.mp hx₂)
    have ht : (x₁ ++ y₁).take 1 = (x₂ ++ y₂).take 1 := congrArg (List.take 1) hcat
    rw [← hx1, List.take_left, hx1, ← hx2, List.take_left] at ht
    subst ht
    exact ⟨rfl, List.append_cancel_left hcat⟩
  rw [wsSub_mul, wsOne_mul, hAU]
  have hdisj : ∀ w ∈ S3_list, w ∉ U3_list := by decide
  have hsub1 : ∀ w ∈ S3_list, w ∈ AU_list := by decide
  have hsub2 : ∀ w ∈ U3_list, w = [] ∨ w ∈ AU_list := by decide
  have hcov : ∀ w ∈ AU_list, w ∈ S3_list ∨ w ∈ U3_list := by decide
  have hnilU : [] ∈ U3_list := by decide
  have hnilS : [] ∉ S3_list := by decide
  have hnilAU : [] ∉ AU_list := by decide
  funext w
  simp only [S3_ws, U3_ws, wsAdd, wsSub, wsOne, wsInd, S3_finset, U3_finset, List.mem_toFinset]
  by_cases hw : w = []
  · subst hw; simp [hnilU, hnilS, hnilAU]
  · simp only [hw, ite_false, zero_add]
    by_cases hS : w ∈ S3_list
    · simp [hS, hdisj w hS, hsub1 w hS]
    · by_cases hU : w ∈ U3_list
      · have hAU' : w ∈ AU_list := (hsub2 w hU).resolve_left hw
        simp [hS, hU, hAU']
      · have hnotAU : w ∉ AU_list := fun hm => (hcov w hm).elim hS hU
        simp [hS, hU, hnotAU]

theorem K3_ws_eq : K3_ws = wsSub (wsInd K3_pos_finset) (wsInd K3_neg_finset) := by
  have hUbV_eq : (U3_finset ×ˢ bV3_finset).image (fun p => p.1 ++ p.2) = UbV3_finset := by
    ext w
    simp only [Finset.mem_image, Finset.mem_product, U3_finset, bV3_finset, UbV3_finset,
      UbV3_list, List.mem_toFinset, List.mem_flatMap, List.mem_map]
    exact ⟨fun ⟨⟨u, bv⟩, ⟨hu, hbv⟩, heq⟩ => ⟨u, hu, bv, hbv, heq⟩,
           fun ⟨u, hu, bv, hbv, heq⟩ => ⟨(u, bv), ⟨hu, hbv⟩, heq⟩⟩
  have hUbV : wsMul U3_ws bV3_ws = wsInd UbV3_finset := by
    rw [U3_ws, bV3_ws, wsMul_wsInd_eq_image U3_finset bV3_finset
      (concat_inj_of_suffix_free bV3_suffix_free), hUbV_eq]
  have hUbVt_inj : ∀ a ∈ UbV3_list, ∀ b ∈ K3_neg_list, ∀ c ∈ UbV3_list, ∀ d ∈ K3_neg_list,
      a ++ b = c ++ d → a = c ∧ b = d := by decide
  have hUbVt_eq :
      (UbV3_finset ×ˢ tails3_finset).image (fun p => p.1 ++ p.2) = UbVt3_finset := by
    ext w
    simp only [Finset.mem_image, Finset.mem_product, UbV3_finset, tails3_finset, K3_neg_finset,
      K3_neg_list, UbVt3_finset, UbVt3_list, List.mem_toFinset, List.mem_append, List.mem_map,
      List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨⟨a, b⟩, ⟨ha, rfl | rfl⟩, rfl⟩
      · exact Or.inl ⟨a, ha, rfl⟩
      · exact Or.inr ⟨a, ha, rfl⟩
    · rintro (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
      · exact ⟨(a, word3_N), ⟨ha, Or.inl rfl⟩, rfl⟩
      · exact ⟨(a, word3_wN), ⟨ha, Or.inr rfl⟩, rfl⟩
  have hUbVt : wsMul (wsInd UbV3_finset) tails3_ws = wsInd UbVt3_finset := by
    rw [tails3_ws, wsMul_wsInd_eq_image UbV3_finset tails3_finset (fun x₁ hx₁ y₁ hy₁ x₂ hx₂ y₂ hy₂ =>
      hUbVt_inj x₁ (List.mem_toFinset.mp hx₁) y₁ (List.mem_toFinset.mp hy₁)
        x₂ (List.mem_toFinset.mp hx₂) y₂ (List.mem_toFinset.mp hy₂)), hUbVt_eq]
  unfold K3_ws
  rw [hUbV, wsSub_mul, wsOne_mul, hUbVt]
  have hdisj : ∀ w ∈ U3_list, w ∉ UbVt3_list := by decide
  funext w
  simp only [U3_ws, tails3_ws, tails3_finset, wsAdd, wsSub, wsInd, K3_pos_finset, K3_pos_list,
    U3_finset, UbVt3_finset, List.mem_toFinset, List.mem_append]
  by_cases hU : w ∈ U3_list
  · by_cases hK : w ∈ K3_neg_finset <;> simp [hU, hdisj w hU, hK]
  · by_cases hT : w ∈ UbVt3_list <;> by_cases hK : w ∈ K3_neg_finset <;> simp [hU, hT, hK]

theorem K3_ws_nil : K3_ws [] = 1 := by
  rw [K3_ws_eq]
  have h1 : [] ∈ K3_pos_list := by decide
  have h2 : [] ∉ K3_neg_list := by decide
  simp [wsSub, wsInd, K3_pos_finset, K3_neg_finset, List.mem_toFinset, h1, h2]

theorem K3_ws_neg_starts_with_a (p : List (Fin 3)) (hp : K3_ws p < 0) :
    p.head? = some 0 := by
  rw [K3_ws_eq] at hp
  simp only [wsSub, wsInd, K3_pos_finset, K3_neg_finset, List.mem_toFinset] at hp
  have hneg : p ∈ K3_neg_list := by
    by_contra h
    simp [h] at hp
    split_ifs at hp <;> omega
  have hhead : ∀ q ∈ K3_neg_list, q.head? = some 0 := by decide
  exact hhead p hneg

theorem K3_ws_supp (w : List (Fin 3)) (hw : K3_ws w ≠ 0) : w ∈ K3_supp_finset := by
  rw [K3_ws_eq] at hw
  simp only [wsSub, wsInd, K3_supp_finset, Finset.mem_union] at hw ⊢
  by_contra h
  push Not at h
  simp [h.1, h.2] at hw

/-! ### 3. Section 8 matching proof of nonnegativity (`0 ≤ Z3_ws w`) -/

theorem LS3_set_finite :
    {w : List (Fin 3) | ∃ l ∈ L3_finset, ∃ s ∈ S3_finset, l ++ s = w}.Finite := by
  refine ((L3_finset.finite_toSet.prod S3_finset.finite_toSet).image
    (fun p : List (Fin 3) × List (Fin 3) => p.1 ++ p.2)).subset ?_
  rintro w ⟨l, hl, s, hs, rfl⟩
  exact ⟨(l, s), ⟨hl, hs⟩, rfl⟩

noncomputable def LS3_finset : Finset (List (Fin 3)) := LS3_set_finite.toFinset

theorem mem_LS3_finset (w : List (Fin 3)) :
    w ∈ LS3_finset ↔ ∃ l ∈ L3_finset, ∃ s ∈ S3_finset, l ++ s = w :=
  LS3_set_finite.mem_toFinset

theorem C0_set_finite :
    {w : List (Fin 3) | w ∈ LS3_finset ∧ w ∉ L3_finset}.Finite :=
  LS3_finset.finite_toSet.subset fun _ hw => hw.1

noncomputable def C0_finset : Finset (List (Fin 3)) := C0_set_finite.toFinset

theorem mem_C0_finset (w : List (Fin 3)) :
    w ∈ C0_finset ↔ w ∈ LS3_finset ∧ w ∉ L3_finset :=
  C0_set_finite.mem_toFinset

noncomputable def C0_ws : WordSeries (Fin 3) := wsInd C0_finset

theorem C0_ws_eq : C0_ws = wsAdd wsOne (wsMul L3_ws (wsSub S3_ws wsOne)) := by
  have hLS_eq : (L3_finset ×ˢ S3_finset).image (fun p => p.1 ++ p.2) = LS3_finset := by
    ext w
    rw [Finset.mem_image, mem_LS3_finset]
    exact ⟨fun ⟨⟨l, s⟩, hmem, hcat⟩ => ⟨l, (Finset.mem_product.mp hmem).1, s,
             (Finset.mem_product.mp hmem).2, hcat⟩,
           fun ⟨l, hl, s, hs, hcat⟩ => ⟨(l, s), Finset.mem_product.mpr ⟨hl, hs⟩, hcat⟩⟩
  have hLS : wsMul L3_ws S3_ws = wsInd LS3_finset := by
    rw [L3_ws, S3_ws, wsMul_wsInd_eq_image L3_finset S3_finset
      (concat_inj_of_suffix_free S3_suffix_free), hLS_eq]
  rw [wsMul_sub, wsMul_one, hLS]
  have hnilL : [] ∈ L3_finset := List.mem_toFinset.mpr (by decide)
  have hnilLS : [] ∉ LS3_finset := by
    rw [mem_LS3_finset]
    rintro ⟨l, _, s, hs, heq⟩
    have hsne : ∀ x ∈ S3_list, x ≠ [] := by decide
    exact hsne s (List.mem_toFinset.mp hs) (List.append_eq_nil_iff.mp heq).2
  have hLsub : ∀ w ∈ L3_finset, w ≠ [] → w ∈ LS3_finset := by
    intro w hw hwne
    have hsplit : ∀ x ∈ L3_list, x = [] ∨ ∃ l ∈ L3_list, ∃ s ∈ S3_list, l ++ s = x := by decide
    rcases hsplit w (List.mem_toFinset.mp hw) with rfl | ⟨l, hl, s, hs, hcat⟩
    · exact absurd rfl hwne
    · rw [mem_LS3_finset]
      exact ⟨l, List.mem_toFinset.mpr hl, s, List.mem_toFinset.mpr hs, hcat⟩
  funext w
  simp only [C0_ws, L3_ws, wsAdd, wsSub, wsOne, wsInd, mem_C0_finset]
  by_cases hw : w = []
  · subst hw; simp [hnilL, hnilLS]
  · simp only [hw, ite_false, zero_add]
    by_cases hL : w ∈ L3_finset
    · have hLS' : w ∈ LS3_finset := hLsub w hL hw
      simp [hL, hLS']
    · by_cases hLS' : w ∈ LS3_finset
      · simp [hL, hLS']
      · simp [hL, hLS']

theorem C0bV_set_finite :
    {w : List (Fin 3) | ∃ c ∈ C0_finset, ∃ bv ∈ bV3_finset, c ++ bv = w}.Finite := by
  refine ((C0_finset.finite_toSet.prod bV3_finset.finite_toSet).image
    (fun p : List (Fin 3) × List (Fin 3) => p.1 ++ p.2)).subset ?_
  rintro w ⟨c, hc, bv, hbv, rfl⟩
  exact ⟨(c, bv), ⟨hc, hbv⟩, rfl⟩

noncomputable def C0bV_finset : Finset (List (Fin 3)) := C0bV_set_finite.toFinset

theorem mem_C0bV_finset (w : List (Fin 3)) :
    w ∈ C0bV_finset ↔ ∃ c ∈ C0_finset, ∃ bv ∈ bV3_finset, c ++ bv = w :=
  C0bV_set_finite.mem_toFinset

noncomputable def C0bV_ws : WordSeries (Fin 3) := wsInd C0bV_finset

theorem C0bV_ws_eq : C0bV_ws = wsMul C0_ws bV3_ws := by
  have heq : (C0_finset ×ˢ bV3_finset).image (fun p => p.1 ++ p.2) = C0bV_finset := by
    ext w
    rw [Finset.mem_image, mem_C0bV_finset]
    exact ⟨fun ⟨⟨c, bv⟩, hm, hcat⟩ => ⟨c, (Finset.mem_product.mp hm).1, bv,
             (Finset.mem_product.mp hm).2, hcat⟩,
           fun ⟨c, hc, bv, hbv, hcat⟩ => ⟨(c, bv), Finset.mem_product.mpr ⟨hc, hbv⟩, hcat⟩⟩
  rw [C0bV_ws, C0_ws, bV3_ws,
    wsMul_wsInd_eq_image C0_finset bV3_finset (concat_inj_of_suffix_free bV3_suffix_free), heq]

def LA3_list : List (List (Fin 3)) :=
  L3_list.flatMap fun l => A3_list.map fun a => l ++ a

def LA3_finset : Finset (List (Fin 3)) := LA3_list.toFinset

theorem LA3_finset_eq_image :
    (L3_finset ×ˢ A3_finset).image (fun p => p.1 ++ p.2) = LA3_finset := by
  ext w
  simp only [Finset.mem_image, Finset.mem_product, L3_finset, A3_finset, LA3_finset, LA3_list,
    List.mem_toFinset, List.mem_flatMap, List.mem_map]
  exact ⟨fun ⟨⟨l, a⟩, ⟨hl, ha⟩, heq⟩ => ⟨l, hl, a, ha, heq⟩,
         fun ⟨l, hl, a, ha, heq⟩ => ⟨(l, a), ⟨hl, ha⟩, heq⟩⟩

theorem LA3_ws_eq : wsMul L3_ws A3_ws = wsInd LA3_finset := by
  rw [L3_ws, A3_ws, wsMul_wsInd_eq_image L3_finset A3_finset
    (concat_inj_of_suffix_free A3_suffix_free), LA3_finset_eq_image]

/-- Equation (5) from Section 8: `Z = C₀ + (C₀ bV + L - bV - LA)(N + wN)`. -/
theorem section_8_eq_5 :
    Z3_ws = wsAdd C0_ws
      (wsMul (wsSub (wsSub (wsAdd C0bV_ws L3_ws) bV3_ws) (wsInd LA3_finset)) tails3_ws) := by
  have hC0 : C0_ws = wsAdd wsOne (wsMul L3_ws (wsMul (wsSub A3_ws wsOne) U3_ws)) := by
    rw [C0_ws_eq, S3_ws_eq]
    congr 1; congr 1; funext w; simp [wsAdd, wsSub]
  have hpar :
      wsSub (wsSub (wsAdd C0bV_ws L3_ws) bV3_ws) (wsInd LA3_finset) =
      wsMul L3_ws (wsMul (wsSub A3_ws wsOne) (wsSub (wsMul U3_ws bV3_ws) wsOne)) := by
    rw [C0bV_ws_eq, hC0, ← LA3_ws_eq]
    rw [wsAdd_mul, wsOne_mul, wsMul_assoc L3_ws, wsMul_assoc (wsSub A3_ws wsOne)]
    rw [wsMul_sub (wsSub A3_ws wsOne), wsMul_one, wsMul_sub L3_ws]
    rw [wsSub_mul A3_ws wsOne, wsOne_mul]
    rw [wsMul_sub L3_ws A3_ws wsOne, wsMul_one]
    funext w
    simp only [wsAdd, wsSub]
    ring
  rw [hpar]
  unfold Z3_ws K3_ws
  rw [wsMul_add (wsSub A3_ws wsOne), wsMul_add L3_ws, hC0]
  rw [wsMul_assoc L3_ws, wsMul_assoc (wsSub A3_ws wsOne)]
  funext w
  simp only [wsAdd]
  ring

/-- Fast decidable sufficient check for `w ∈ C0_finset` using the three symbols `aa, ba, za ∈ S3`
featured in the Section 8 proof of equation (6). -/
def inC0Fast (w : List (Fin 3)) : Bool :=
  2 ≤ w.length &&
  (let s := w.drop (w.length - 2)
   (s == [0, 0] || s == [1, 0] || s == [2, 0]) &&
   L3_list.elem (w.take (w.length - 2)) &&
   !L3_list.elem w)

theorem inC0Fast_mem (w : List (Fin 3)) (h : inC0Fast w = true) : w ∈ C0_finset := by
  simp only [inC0Fast, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, beq_iff_eq, List.elem_eq_mem, decide_eq_false_iff_not] at h
  rcases h with ⟨hle, ⟨⟨hs, hl⟩, hnotL⟩⟩
  have hsS : w.drop (w.length - 2) ∈ S3_finset := by
    rw [S3_finset, List.mem_toFinset]
    rcases hs with (h0 | h1) | h2
    · rw [h0]; decide
    · rw [h1]; decide
    · rw [h2]; decide
  rw [mem_C0_finset, mem_LS3_finset]
  refine ⟨⟨w.take (w.length - 2), List.mem_toFinset.mpr hl, w.drop (w.length - 2), hsS,
    List.take_append_drop _ _⟩, ?_⟩
  rw [L3_finset, List.mem_toFinset]; exact hnotL

/-- Fast decidable sufficient check for `w ∈ C0bV_finset`. -/
def inC0bVFast (w : List (Fin 3)) : Bool :=
  bV3_list.any fun bv =>
    bv.length ≤ w.length &&
    w.drop (w.length - bv.length) == bv &&
    inC0Fast (w.take (w.length - bv.length))

theorem inC0bVFast_mem (w : List (Fin 3)) (h : inC0bVFast w = true) : w ∈ C0bV_finset := by
  simp only [inC0bVFast, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨bv, hbv, ⟨hle, hdrop⟩, hc0⟩
  rw [mem_C0bV_finset]
  refine ⟨w.take (w.length - bv.length), inC0Fast_mem _ hc0, bv, List.mem_toFinset.mpr hbv, ?_⟩
  conv_rhs => rw [← List.take_append_drop (w.length - bv.length) w]
  rw [hdrop]

/-- Equation (6) from Section 8: every `v ∈ LA` satisfies `v = bab`, `v ∈ C₀ bV`, or `v ab ∈ L`. -/
theorem section_8_eq_6 :
    ∀ v ∈ LA3_finset, v = [1, 0, 1] ∨ v ∈ C0bV_finset ∨ v ++ [0, 1] ∈ L3_finset := by
  have h1 : ∀ v ∈ LA3_list.take 40, v = [1, 0, 1] ∨ inC0bVFast v = true ∨ v ++ [0, 1] ∈ L3_list := by
    decide
  have h2 : ∀ v ∈ (LA3_list.drop 40).take 40, v = [1, 0, 1] ∨ inC0bVFast v = true ∨ v ++ [0, 1] ∈ L3_list := by
    decide
  have h3 : ∀ v ∈ LA3_list.drop 80, v = [1, 0, 1] ∨ inC0bVFast v = true ∨ v ++ [0, 1] ∈ L3_list := by
    decide
  have hdec : ∀ v ∈ LA3_list, v = [1, 0, 1] ∨ inC0bVFast v = true ∨ v ++ [0, 1] ∈ L3_list := by
    intro v hv
    have hsplit : LA3_list = LA3_list.take 40 ++ (LA3_list.drop 40).take 40 ++ LA3_list.drop 80 := by
      rw [List.append_assoc, show LA3_list.drop 80 = (LA3_list.drop 40).drop 40 from by simp [List.drop_drop],
        List.take_append_drop, List.take_append_drop]
    rw [hsplit] at hv
    simp only [List.mem_append] at hv
    rcases hv with (ha | hb) | hc
    · exact h1 v ha
    · exact h2 v hb
    · exact h3 v hc
  intro v hv
  rcases hdec v (List.mem_toFinset.mp hv) with ha | hb | hc
  · exact Or.inl ha
  · exact Or.inr (Or.inl (inC0bVFast_mem v hb))
  · exact Or.inr (Or.inr (List.mem_toFinset.mpr hc))

theorem L3_append_aa_mem_C0 (l : List (Fin 3)) (hl : l ∈ L3_finset) :
    l ++ [0, 0] ∈ C0_finset := by
  have haaS : [0, 0] ∈ S3_finset := List.mem_toFinset.mpr (by decide)
  have hno_aa : ∀ x ∈ L3_list, ¬([0, 0] <:+ x) := by decide
  rw [mem_C0_finset, mem_LS3_finset]
  refine ⟨⟨l, hl, [0, 0], haaS, rfl⟩, ?_⟩
  intro hmem
  exact hno_aa (l ++ [0, 0]) (List.mem_toFinset.mp hmem) ⟨l, rfl⟩

theorem L3_append_az_mem_C0 (l : List (Fin 3)) (hl : l ∈ L3_finset) :
    l ++ [0, 2] ∈ C0_finset := by
  have hazS : [0, 2] ∈ S3_finset := List.mem_toFinset.mpr (by decide)
  have hno_az : ∀ x ∈ L3_list, ¬([0, 2] <:+ x) := by decide
  rw [mem_C0_finset, mem_LS3_finset]
  refine ⟨⟨l, hl, [0, 2], hazS, rfl⟩, ?_⟩
  intro hmem
  exact hno_az (l ++ [0, 2]) (List.mem_toFinset.mp hmem) ⟨l, rfl⟩

/-- Abstract nonnegativity lemma for the Section 8 matching identity (equations (5)–(6)).
Stated over abstract `Finset` parameters so Lean never unfolds large ground finsets. -/
theorem nonneg_of_section_8_matching
    {α : Type*} [DecidableEq α]
    (C0 C0bV L bV LA : Finset (List α))
    (bab N w : List α)
    (hNe : N ≠ w ++ N)
    (hbabLA : bab ∈ LA) (hbV_sub_L : bV ⊆ L) (hbabL : bab ∈ L) (hbab_not_bV : bab ∉ bV)
    (hmatch : ∀ v ∈ LA, v = bab ∨ v ∈ C0bV ∨ (v ++ N ∈ C0 ∧ v ++ w ∈ C0bV ∧ v ++ w ∉ LA)) :
    ∀ u : List α,
      0 ≤ wsAdd (wsInd C0)
        (wsMul (wsSub (wsSub (wsAdd (wsInd C0bV) (wsInd L)) (wsInd bV)) (wsInd LA))
          (wsInd ({N, w ++ N} : Finset (List α)))) u := by
  let LA1 : Finset (List α) := {bab}
  let LA2 : Finset (List α) := (LA \ LA1).filter (fun v => v ∈ C0bV)
  let LA3 : Finset (List α) := (LA \ LA1).filter (fun v => v ∉ C0bV)
  have hLA1_sub : LA1 ⊆ LA := Finset.singleton_subset_iff.mpr hbabLA
  have hLA3_prop : ∀ v ∈ LA3, v ++ N ∈ C0 ∧ v ++ w ∈ C0bV ∧ v ++ w ∉ LA := by
    intro v hv
    rcases Finset.mem_filter.mp hv with ⟨hsd, hnot⟩
    rcases Finset.mem_sdiff.mp hsd with ⟨hvLA, hvne⟩
    have hvne' : v ≠ bab := by simpa [LA1] using hvne
    rcases hmatch v hvLA with h1 | h2 | h3
    · exact absurd h1 hvne'
    · exact absurd h2 hnot
    · exact h3
  let LA3_N : Finset (List α) := LA3.image (· ++ N)
  let LA3_w : Finset (List α) := LA3.image (· ++ w)
  have hLA3_N_sub_C0 : LA3_N ⊆ C0 := by
    intro u hu; rcases Finset.mem_image.mp hu with ⟨v, hv, rfl⟩; exact (hLA3_prop v hv).1
  have hLA3_w_sub_C0bV : LA3_w ⊆ C0bV := by
    intro u hu; rcases Finset.mem_image.mp hu with ⟨v, hv, rfl⟩; exact (hLA3_prop v hv).2.1
  have hLA3_w_disj_LA2 : Disjoint LA3_w LA2 := by
    rw [Finset.disjoint_left]
    intro u huW hu2
    rcases Finset.mem_image.mp huW with ⟨v, hv, rfl⟩
    exact (hLA3_prop v hv).2.2 (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu2).1).1
  let R_L : WordSeries α := wsInd (L \ (bV ∪ LA1))
  let R_2 : WordSeries α := wsInd (C0bV \ (LA2 ∪ LA3_w))
  let R_0 : WordSeries α := wsInd (C0 \ LA3_N)
  have hL_split : wsSub (wsInd L) (wsInd bV) = wsAdd (wsInd LA1) R_L := by
    funext u
    simp only [R_L, LA1, wsSub, wsAdd, wsInd, Finset.mem_sdiff, Finset.mem_union,
      Finset.mem_singleton]
    by_cases h1 : u = bab
    · subst h1; simp [hbabL, hbab_not_bV]
    · by_cases h2 : u ∈ bV
      · simp [h1, h2, hbV_sub_L h2]
      · by_cases h3 : u ∈ L <;> simp [h1, h2, h3]
  have hC0bV_split : wsInd C0bV = wsAdd (wsAdd (wsInd LA2) (wsInd LA3_w)) R_2 := by
    funext u
    simp only [R_2, wsAdd, wsInd, Finset.mem_sdiff, Finset.mem_union]
    by_cases h2 : u ∈ LA2
    · have hC : u ∈ C0bV := (Finset.mem_filter.mp h2).2
      have hnot3 : u ∉ LA3_w := Finset.disjoint_right.mp hLA3_w_disj_LA2 h2
      simp [h2, hC, hnot3]
    · by_cases h3 : u ∈ LA3_w
      · simp [h2, h3, hLA3_w_sub_C0bV h3]
      · by_cases hC : u ∈ C0bV <;> simp [h2, h3, hC]
  have hC0_split : wsInd C0 = wsAdd (wsInd LA3_N) R_0 := by
    funext u
    simp only [R_0, wsAdd, wsInd, Finset.mem_sdiff]
    by_cases hN : u ∈ LA3_N
    · simp [hN, hLA3_N_sub_C0 hN]
    · by_cases hC : u ∈ C0 <;> simp [hN, hC]
  have hLA_split : wsInd LA = wsAdd (wsAdd (wsInd LA1) (wsInd LA2)) (wsInd LA3) := by
    funext u
    simp only [LA2, LA3, wsAdd, wsInd, Finset.mem_filter, Finset.mem_sdiff]
    by_cases h1 : u ∈ LA1
    · simp [h1, hLA1_sub h1]
    · by_cases hLA : u ∈ LA
      · by_cases hC : u ∈ C0bV <;> simp [h1, hLA, hC]
      · simp [h1, hLA]
  have htails_split :
      wsInd ({N, w ++ N} : Finset (List α)) = wsAdd (wsInd {N}) (wsInd {w ++ N}) := by
    funext u
    simp only [wsAdd, wsInd, Finset.mem_insert, Finset.mem_singleton]
    by_cases h1 : u = N
    · subst h1; simp [hNe]
    · by_cases h2 : u = w ++ N
      · subst h2; simp [hNe.symm]
      · simp [h1, h2]
  have hLA3_mul_N : wsMul (wsInd LA3) (wsInd {N}) = wsInd LA3_N := by
    have h1 := wsMul_wsInd_eq_image LA3 {N} (by
      intro x₁ _ y₁ hy₁ x₂ _ y₂ hy₂ hcat
      rw [Finset.mem_singleton.mp hy₁, Finset.mem_singleton.mp hy₂] at hcat ⊢
      exact ⟨List.append_cancel_right hcat, rfl⟩)
    have h2 : (LA3 ×ˢ ({N} : Finset (List α))).image (fun p => p.1 ++ p.2) = LA3_N := by
      ext u; simp [LA3_N]
    rw [h2] at h1; exact h1
  have hLA3_w_mul_N : wsMul (wsInd LA3_w) (wsInd {N}) = wsMul (wsInd LA3) (wsInd {w ++ N}) := by
    have h1 := wsMul_wsInd_eq_image LA3_w {N} (by
      intro x₁ _ y₁ hy₁ x₂ _ y₂ hy₂ hcat
      rw [Finset.mem_singleton.mp hy₁, Finset.mem_singleton.mp hy₂] at hcat ⊢
      exact ⟨List.append_cancel_right hcat, rfl⟩)
    have h2 := wsMul_wsInd_eq_image LA3 {w ++ N} (by
      intro x₁ _ y₁ hy₁ x₂ _ y₂ hy₂ hcat
      rw [Finset.mem_singleton.mp hy₁, Finset.mem_singleton.mp hy₂] at hcat ⊢
      exact ⟨List.append_cancel_right hcat, rfl⟩)
    rw [h1, h2]
    congr 1
    ext u
    simp only [LA3_w, Finset.mem_image, Finset.mem_product, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨x, y⟩, ⟨⟨v, hv, hx⟩, hy⟩, hu⟩
      refine ⟨(v, w ++ N), ⟨hv, rfl⟩, ?_⟩
      rw [← hu, ← hx, hy, List.append_assoc]
    · rintro ⟨⟨v, y⟩, ⟨hv, hy⟩, hu⟩
      refine ⟨(v ++ w, N), ⟨⟨v, hv, rfl⟩, rfl⟩, ?_⟩
      rw [← hu, hy, List.append_assoc]
  have hZ_pos_form :
      wsAdd (wsInd C0)
        (wsMul (wsSub (wsSub (wsAdd (wsInd C0bV) (wsInd L)) (wsInd bV)) (wsInd LA))
          (wsInd ({N, w ++ N} : Finset (List α)))) =
      wsAdd R_0
        (wsAdd (wsMul (wsAdd R_2 R_L) (wsInd ({N, w ++ N} : Finset (List α))))
          (wsMul (wsInd LA3_w) (wsInd {w ++ N}))) := by
    have hmid :
        wsSub (wsSub (wsAdd (wsInd C0bV) (wsInd L)) (wsInd bV)) (wsInd LA) =
        wsAdd (wsAdd R_2 R_L) (wsSub (wsInd LA3_w) (wsInd LA3)) := by
      funext u
      have h1 := congrFun hL_split u
      have h2 := congrFun hC0bV_split u
      have h3 := congrFun hLA_split u
      simp only [wsSub, wsAdd] at h1 h2 h3 ⊢
      linarith
    rw [hmid, wsAdd_mul, hC0_split]
    have hcancel :
        wsAdd (wsInd LA3_N) (wsMul (wsSub (wsInd LA3_w) (wsInd LA3))
          (wsInd ({N, w ++ N} : Finset (List α)))) =
        wsMul (wsInd LA3_w) (wsInd {w ++ N}) := by
      rw [htails_split, wsMul_add, wsSub_mul, wsSub_mul, hLA3_mul_N, hLA3_w_mul_N]
      funext u; simp only [wsAdd, wsSub]; ring
    funext u
    have hc := congrFun hcancel u
    simp only [wsAdd] at hc ⊢
    linarith
  rw [hZ_pos_form]
  intro u
  have hInd_nonneg : ∀ (S : Finset (List α)) (x : List α), 0 ≤ wsInd S x := by
    intro S x; unfold wsInd; split_ifs <;> omega
  have h1 : 0 ≤ R_0 u := hInd_nonneg _ u
  have h2 : 0 ≤ wsMul (wsAdd R_2 R_L) (wsInd ({N, w ++ N} : Finset (List α))) u :=
    wsMul_nonneg (fun x => add_nonneg (hInd_nonneg _ x) (hInd_nonneg _ x)) (hInd_nonneg _) u
  have h3 : 0 ≤ wsMul (wsInd LA3_w) (wsInd {w ++ N}) u :=
    wsMul_nonneg (hInd_nonneg _) (hInd_nonneg _) u
  simp only [wsAdd]
  omega

theorem Z3_ws_nonneg : ∀ w : List (Fin 3), 0 ≤ Z3_ws w := by
  have htails : tails3_finset = {word3_N, word3_w ++ word3_N} := by
    ext u; simp [tails3_finset, K3_neg_finset, K3_neg_list, word3_wN]
  have hbabLA : [1, 0, 1] ∈ LA3_finset := List.mem_toFinset.mpr (by decide)
  have hbV_sub_L : bV3_finset ⊆ L3_finset := by
    have h : ∀ w ∈ bV3_list, w ∈ L3_list := by decide
    intro w hw; exact List.mem_toFinset.mpr (h w (List.mem_toFinset.mp hw))
  have hbabL : [1, 0, 1] ∈ L3_finset := List.mem_toFinset.mpr (by decide)
  have hbab_not_bV : [1, 0, 1] ∉ bV3_finset := by
    rw [bV3_finset, List.mem_toFinset]; decide
  have hno_zb : ∀ l ∈ L3_list, ¬([2, 1] <:+ l) := by decide
  have hA1 : ∀ x ∈ A3_list, x.length = 1 := by decide
  have hba : [1, 0] ∈ bV3_finset := List.mem_toFinset.mpr (by decide)
  have hmatch : ∀ v ∈ LA3_finset,
      v = [1, 0, 1] ∨ v ∈ C0bV_finset ∨
        (v ++ word3_N ∈ C0_finset ∧ v ++ word3_w ∈ C0bV_finset ∧ v ++ word3_w ∉ LA3_finset) := by
    intro v hv
    rcases section_8_eq_6 v hv with h1 | h2 | h3
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · refine Or.inr (Or.inr ⟨?_, ?_, ?_⟩)
      · simpa [word3_N, List.append_assoc] using L3_append_aa_mem_C0 _ h3
      · have h1 := L3_append_az_mem_C0 _ h3
        rw [mem_C0bV_finset]
        exact ⟨(v ++ [0, 1]) ++ [0, 2], h1, [1, 0], hba, by simp [word3_w, List.append_assoc]⟩
      · intro huLA
        rw [← LA3_finset_eq_image] at huLA
        rcases Finset.mem_image.mp huLA with ⟨⟨l, a⟩, hla, hcat⟩
        rcases Finset.mem_product.mp hla with ⟨hl, ha⟩
        have ha_len : a.length = 1 := hA1 a (List.mem_toFinset.mp ha)
        have hlen : l.length = (v ++ [0, 1, 0, 2, 1]).length := by
          have := congrArg List.length hcat
          simp only [word3_w, List.length_append, ha_len, List.length_cons, List.length_nil] at this ⊢
          omega
        have hpref : l = v ++ [0, 1, 0, 2, 1] := by
          have h1 : (l ++ a).take l.length = l := List.take_left
          have h2 : v ++ word3_w = (v ++ [0, 1, 0, 2, 1]) ++ [0] := by
            simp [word3_w, List.append_assoc]
          rw [hcat, h2, hlen, List.take_left] at h1
          exact h1.symm
        exact hno_zb l (List.mem_toFinset.mp hl)
          ⟨v ++ [0, 1, 0], by simpa [List.append_assoc] using hpref.symm⟩
  intro u
  rw [section_8_eq_5]
  change 0 ≤ wsAdd (wsInd C0_finset)
    (wsMul (wsSub (wsSub (wsAdd (wsInd C0bV_finset) (wsInd L3_finset)) (wsInd bV3_finset))
      (wsInd LA3_finset)) (wsInd tails3_finset)) u
  rw [htails]
  exact nonneg_of_section_8_matching C0_finset C0bV_finset L3_finset bV3_finset LA3_finset
    [1, 0, 1] word3_N word3_w (by decide) hbabLA hbV_sub_L hbabL hbab_not_bV hmatch u

/-! ### 4. Section 8 decoding (`K G = (1 - A)⁻¹`), 0/1-valued `Z`, and codehood -/

theorem L3_ws_nil : L3_ws [] = 1 := by
  have : [] ∈ L3_list := by decide
  simp [L3_ws, wsInd, L3_finset, List.mem_toFinset, this]

theorem Z3_ws_nil : Z3_ws [] = 0 := by
  have hA0 : A3_ws [] = 0 := by
    have : [] ∉ A3_list := by decide
    simp [A3_ws, wsInd, A3_finset, List.mem_toFinset, this]
  unfold Z3_ws wsAdd wsMul wsSub wsOne
  simp [L3_ws_nil, hA0, K3_ws_nil]

theorem Z3_ws_zz : Z3_ws [2, 2] = 1 := by
  have hL1 : L3_ws [2] = 0 := by
    have : [2] ∉ L3_list := by decide
    simp [L3_ws, wsInd, L3_finset, List.mem_toFinset, this]
  have hL2 : L3_ws [2, 2] = 0 := by
    have : [2, 2] ∉ L3_list := by decide
    simp [L3_ws, wsInd, L3_finset, List.mem_toFinset, this]
  have hK1 : K3_ws [2] = 1 := by
    rw [K3_ws_eq]
    have hp : [2] ∈ K3_pos_list := by decide
    have hn : [2] ∉ K3_neg_list := by decide
    simp [wsSub, wsInd, K3_pos_finset, K3_neg_finset, List.mem_toFinset, hp, hn]
  have hK2 : K3_ws [2, 2] = 0 := by
    rw [K3_ws_eq]
    have hp : [2, 2] ∉ K3_pos_list := by decide
    have hn : [2, 2] ∉ K3_neg_list := by decide
    simp [wsSub, wsInd, K3_pos_finset, K3_neg_finset, List.mem_toFinset, hp, hn]
  have hA0 : A3_ws [] = 0 := by
    have : [] ∉ A3_list := by decide
    simp [A3_ws, wsInd, A3_finset, List.mem_toFinset, this]
  have hA1 : A3_ws [2] = 1 := by
    have : [2] ∈ A3_list := by decide
    simp [A3_ws, wsInd, A3_finset, List.mem_toFinset, this]
  have hA2 : A3_ws [2, 2] = 0 := by
    have : [2, 2] ∉ A3_list := by decide
    simp [A3_ws, wsInd, A3_finset, List.mem_toFinset, this]
  unfold Z3_ws wsAdd wsMul wsSub wsOne
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd,
    Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two,
    List.take_zero, List.drop_zero, List.take_succ_cons, List.drop_succ_cons,
    List.cons_ne_nil, ite_false, zero_add, L3_ws_nil, hL1, hL2, zero_mul, add_zero, one_mul]
  change ∑ x : Fin 3,
    (A3_ws (List.take (x : ℕ) [2, 2]) - if List.take (x : ℕ) [2, 2] = [] then 1 else 0) *
      K3_ws (List.drop (x : ℕ) [2, 2]) = 1
  rw [Fin.sum_univ_three]
  simp [hA0, hA1, hA2, K3_ws_nil, hK1, hK2]

def ternAll : WordSeries (Fin 3) := fun _ => 1

theorem ternAll_mul_D3 : wsMul ternAll D3_ws = wsOne := by
  funext w
  unfold wsMul ternAll D3_ws wsSub wsOne A3_ws wsInd
  have hA_len : ∀ a ∈ A3_list, a.length = 1 := by decide
  by_cases hw : w = []
  · subst hw
    have h0 : [] ∉ A3_list := by decide
    simp [A3_finset, List.mem_toFinset, h0]
  · simp only [hw, ite_false]
    have hpos : 0 < w.length := List.length_pos_of_ne_nil hw
    let ilast : Fin (w.length + 1) := ⟨w.length, by omega⟩
    let iprev : Fin (w.length + 1) := ⟨w.length - 1, by omega⟩
    have hne_idx : iprev ≠ ilast := by
      intro h; have := congrArg Fin.val h; dsimp [iprev, ilast] at this; omega
    have hsum :
        (∑ i : Fin (w.length + 1),
          (1 : ℤ) * ((if w.drop i = [] then 1 else 0) - if w.drop i ∈ A3_finset then 1 else 0)) =
        ∑ i ∈ ({iprev, ilast} : Finset (Fin (w.length + 1))),
          (1 : ℤ) * ((if w.drop i = [] then 1 else 0) - if w.drop i ∈ A3_finset then 1 else 0) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) ?_
      intro i _ hi
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      have hdrop_len : 2 ≤ (w.drop i).length := by
        rw [List.length_drop]
        have hi1 : i.1 ≠ w.length := fun h => hi.2 (Fin.ext h)
        have hi2 : i.1 ≠ w.length - 1 := fun h => hi.1 (Fin.ext h)
        have hile : i.1 ≤ w.length := Nat.le_of_lt_succ i.2
        omega
      have hne_nil : w.drop i ≠ [] := by
        intro h; rw [h] at hdrop_len; simp at hdrop_len
      have hnotA : w.drop i ∉ A3_finset := by
        intro hmem
        have := hA_len _ (List.mem_toFinset.mp hmem)
        omega
      simp [hne_nil, hnotA]
    rw [hsum, Finset.sum_pair hne_idx]
    have hlast_drop : w.drop ilast = [] := by simp [ilast]
    have hlast_notA : [] ∉ A3_finset := by
      rw [A3_finset, List.mem_toFinset]; decide
    have hprev_len : (w.drop iprev).length = 1 := by
      rw [List.length_drop]; dsimp [iprev]; omega
    have hprev_ne : w.drop iprev ≠ [] := by
      intro h; rw [h] at hprev_len; simp at hprev_len
    have hprev_memA : w.drop iprev ∈ A3_finset := by
      rw [A3_finset, List.mem_toFinset]
      cases hd : w.drop iprev with
      | nil => exact absurd hd hprev_ne
      | cons c t =>
        rw [hd] at hprev_len
        have ht : t = [] := List.length_eq_zero_iff.mp (by simpa using hprev_len)
        subst ht
        fin_cases c <;> decide
    simp [hlast_drop, hlast_notA, hprev_ne, hprev_memA]

/-- Key Section 8 bound: `Z* [v] ≤ G[v] ≤ G[zzv] ≤ 1` for every ternary word `v`. -/
theorem Z3_wsStar_le_one (v : List (Fin 3)) : wsStar Z3_ws v ≤ 1 := by
  let G : WordSeries (Fin 3) := wsMul (wsStar Z3_ws) L3_ws
  have h1subZ : wsSub wsOne Z3_ws = wsMul L3_ws (wsMul D3_ws K3_ws) := by
    unfold Z3_ws D3_ws
    funext w
    simp only [wsSub, wsAdd, wsMul]
    have hinner :
        (∑ i : Fin (w.length + 1),
          L3_ws (w.take i) *
            ∑ j : Fin ((w.drop i).length + 1),
              (A3_ws ((w.drop i).take j) - wsOne ((w.drop i).take j)) *
                K3_ws ((w.drop i).drop j)) =
        -(∑ i : Fin (w.length + 1),
          L3_ws (w.take i) *
            ∑ j : Fin ((w.drop i).length + 1),
              (wsOne ((w.drop i).take j) - A3_ws ((w.drop i).take j)) *
                K3_ws ((w.drop i).drop j)) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [← mul_neg, ← Finset.sum_neg_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      ring
    linarith
  have hD3KG : wsMul D3_ws (wsMul K3_ws G) = wsOne := by
    apply wsMul_left_cancel_of_const_one (P := L3_ws) L3_ws_nil
    rw [wsMul_one]
    calc wsMul L3_ws (wsMul D3_ws (wsMul K3_ws G))
        = wsMul (wsMul L3_ws (wsMul D3_ws K3_ws)) G := by simp only [wsMul_assoc]
      _ = wsMul (wsSub wsOne Z3_ws) (wsMul (wsStar Z3_ws) L3_ws) := by rw [← h1subZ]
      _ = wsMul (wsMul (wsSub wsOne Z3_ws) (wsStar Z3_ws)) L3_ws := by rw [wsMul_assoc]
      _ = wsMul wsOne L3_ws := by rw [one_sub_mul_wsStar Z3_ws Z3_ws_nil]
      _ = L3_ws := wsOne_mul L3_ws
  have hKG : wsMul K3_ws G = ternAll := by
    calc wsMul K3_ws G
        = wsMul wsOne (wsMul K3_ws G) := (wsOne_mul _).symm
      _ = wsMul (wsMul ternAll D3_ws) (wsMul K3_ws G) := by rw [ternAll_mul_D3]
      _ = wsMul ternAll (wsMul D3_ws (wsMul K3_ws G)) := wsMul_assoc _ _ _
      _ = wsMul ternAll wsOne := by rw [hD3KG]
      _ = ternAll := wsMul_one _
  have hL_nonneg : ∀ w, 0 ≤ L3_ws w := fun w => by unfold L3_ws wsInd; split_ifs <;> omega
  have hZstar_nonneg : ∀ w, 0 ≤ wsStar Z3_ws w := wsStar_nonneg Z3_ws_nonneg
  have hG_nonneg : ∀ w, 0 ≤ G w := wsMul_nonneg hZstar_nonneg hL_nonneg
  have h1 : wsStar Z3_ws v ≤ G v := by
    have := wsMul_term_le hZstar_nonneg hL_nonneg v []
    simpa [G, L3_ws_nil] using this
  have h2 : G v ≤ G ([2, 2] ++ v) := by
    have hGeq : G = wsAdd L3_ws (wsMul Z3_ws G) := by
      dsimp only [G]
      conv_lhs => rw [wsStar_eq_one_add_mul Z3_ws Z3_ws_nil]
      rw [wsAdd_mul, wsOne_mul, wsMul_assoc]
    have hterm := wsMul_term_le Z3_ws_nonneg hG_nonneg [2, 2] v
    rw [Z3_ws_zz, one_mul] at hterm
    have hAt := congrFun hGeq ([2, 2] ++ v)
    simp only [wsAdd] at hAt
    have hLnn := hL_nonneg ([2, 2] ++ v)
    omega
  have h3 : G ([2, 2] ++ v) ≤ 1 := by
    have hAt : wsMul K3_ws G ([2, 2] ++ v) = 1 := congrFun hKG ([2, 2] ++ v)
    unfold wsMul at hAt
    rw [Fin.sum_univ_succ] at hAt
    simp only [Fin.val_zero, List.take_zero, List.drop_zero, K3_ws_nil, one_mul] at hAt
    have htail_nonneg :
        0 ≤ ∑ i : Fin ([2, 2] ++ v).length,
          K3_ws (([2, 2] ++ v).take (i.succ : ℕ)) * G (([2, 2] ++ v).drop (i.succ : ℕ)) := by
      apply Finset.sum_nonneg
      intro i _
      apply mul_nonneg _ (hG_nonneg _)
      by_contra hlt
      push Not at hlt
      have hhead := K3_ws_neg_starts_with_a _ hlt
      rw [Fin.val_succ] at hhead
      have htake_head : (([2, 2] ++ v).take (i.1 + 1)).head? = some 2 := by
        simp [List.take_succ_cons]
      rw [htake_head] at hhead
      exact absurd hhead (by decide)
    omega
  omega

theorem Z3_ws_le_one (w : List (Fin 3)) : Z3_ws w ≤ 1 :=
  le_trans (le_wsStar Z3_ws_nil Z3_ws_nonneg w) (Z3_wsStar_le_one w)

/-! ### 5. Constructing `Z3_finset`, codehood, cardinality, max length, and completeness -/

def A3_one_finset : Finset (List (Fin 3)) := insert [] A3_finset

theorem B_AK_set_finite :
    {w : List (Fin 3) | ∃ a ∈ A3_one_finset, ∃ k ∈ K3_supp_finset, a ++ k = w}.Finite := by
  refine ((A3_one_finset.finite_toSet.prod K3_supp_finset.finite_toSet).image
    (fun p : List (Fin 3) × List (Fin 3) => p.1 ++ p.2)).subset ?_
  rintro w ⟨a, ha, k, hk, rfl⟩
  exact ⟨(a, k), ⟨ha, hk⟩, rfl⟩

noncomputable def B_AK_finset : Finset (List (Fin 3)) := B_AK_set_finite.toFinset

theorem mem_B_AK_finset (w : List (Fin 3)) :
    w ∈ B_AK_finset ↔ ∃ a ∈ A3_one_finset, ∃ k ∈ K3_supp_finset, a ++ k = w :=
  B_AK_set_finite.mem_toFinset

theorem Z3_cand_set_finite :
    {w : List (Fin 3) |
      w = [] ∨ ∃ l ∈ L3_finset, ∃ a ∈ A3_one_finset, ∃ k ∈ K3_supp_finset,
        l ++ a ++ k = w}.Finite := by
  have h1 : {w : List (Fin 3) | ∃ l ∈ L3_finset, ∃ b ∈ B_AK_finset, l ++ b = w}.Finite := by
    refine ((L3_finset.finite_toSet.prod B_AK_finset.finite_toSet).image
      (fun p : List (Fin 3) × List (Fin 3) => p.1 ++ p.2)).subset ?_
    rintro w ⟨l, hl, b, hb, rfl⟩
    exact ⟨(l, b), ⟨hl, hb⟩, rfl⟩
  refine (h1.insert []).subset ?_
  rintro w (rfl | ⟨l, hl, a, ha, k, hk, rfl⟩)
  · exact Set.mem_insert _ _
  · refine Set.mem_insert_of_mem _ ⟨l, hl, a ++ k, (mem_B_AK_finset _).mpr ⟨a, ha, k, hk, rfl⟩, ?_⟩
    simp [List.append_assoc]

noncomputable def Z3_cand_finset : Finset (List (Fin 3)) := Z3_cand_set_finite.toFinset

theorem mem_Z3_cand_finset (w : List (Fin 3)) :
    w ∈ Z3_cand_finset ↔
      w = [] ∨ ∃ l ∈ L3_finset, ∃ a ∈ A3_one_finset, ∃ k ∈ K3_supp_finset, l ++ a ++ k = w :=
  Z3_cand_set_finite.mem_toFinset

theorem nil_mem_Z3_cand : [] ∈ Z3_cand_finset :=
  (mem_Z3_cand_finset []).mpr (Or.inl rfl)

theorem concat_mem_Z3_cand {l a k : List (Fin 3)}
    (hl : l ∈ L3_finset) (ha : a ∈ A3_one_finset) (hk : k ∈ K3_supp_finset) :
    l ++ a ++ k ∈ Z3_cand_finset :=
  (mem_Z3_cand_finset _).mpr (Or.inr ⟨l, hl, a, ha, k, hk, rfl⟩)

theorem Z3_cand_length_le : ∀ w ∈ Z3_cand_finset, w.length ≤ 32 := by
  have hL : ∀ x ∈ L3_list, x.length ≤ 12 := by decide
  have hA : ∀ x ∈ A3_list, x.length ≤ 1 := by decide
  have hKp : ∀ x ∈ K3_pos_list, x.length ≤ 19 := by decide
  have hKn : ∀ x ∈ K3_neg_list, x.length ≤ 19 := by decide
  intro w hw
  rcases (mem_Z3_cand_finset w).mp hw with rfl | ⟨l, hl, a, ha, k, hk, rfl⟩
  · simp
  · have h1 : l.length ≤ 12 := hL l (List.mem_toFinset.mp hl)
    have h2 : a.length ≤ 1 := by
      rcases Finset.mem_insert.mp ha with rfl | ha'
      · simp
      · exact hA a (List.mem_toFinset.mp ha')
    have h3 : k.length ≤ 19 := by
      rcases Finset.mem_union.mp hk with hp | hn
      · exact hKp k (List.mem_toFinset.mp hp)
      · exact hKn k (List.mem_toFinset.mp hn)
    simp only [List.length_append]
    omega

theorem Z3_ws_supp (w : List (Fin 3)) (hw : Z3_ws w ≠ 0) : w ∈ Z3_cand_finset := by
  by_cases hnil : w = []
  · subst hnil; exact nil_mem_Z3_cand
  · unfold Z3_ws wsAdd wsOne at hw
    simp only [hnil, ite_false, zero_add] at hw
    unfold wsMul at hw
    have hex1 : ∃ i : Fin (w.length + 1),
        L3_ws (w.take i) *
          (∑ j : Fin ((w.drop i).length + 1),
            wsSub A3_ws wsOne ((w.drop i).take j) * K3_ws ((w.drop i).drop j)) ≠ 0 := by
      by_contra hall; push Not at hall
      exact hw (Finset.sum_eq_zero fun i _ => hall i)
    rcases hex1 with ⟨i, hi⟩
    have hL : w.take i ∈ L3_finset := by
      have := left_ne_zero_of_mul hi
      unfold L3_ws wsInd at this
      by_contra h; simp [h] at this
    have hrem := right_ne_zero_of_mul hi
    have hex2 : ∃ j : Fin ((w.drop i).length + 1),
        wsSub A3_ws wsOne ((w.drop i).take j) * K3_ws ((w.drop i).drop j) ≠ 0 := by
      by_contra hall; push Not at hall
      exact hrem (Finset.sum_eq_zero fun j _ => hall j)
    rcases hex2 with ⟨j, hj⟩
    have hA1 : (w.drop i).take j ∈ A3_one_finset := by
      have hne := left_ne_zero_of_mul hj
      unfold wsSub A3_ws wsInd wsOne at hne
      simp only [A3_one_finset, Finset.mem_insert]
      by_contra h; push Not at h
      simp [h.1, h.2] at hne
    have hK : (w.drop i).drop j ∈ K3_supp_finset := K3_ws_supp _ (right_ne_zero_of_mul hj)
    have hcat : w.take i ++ (w.drop i).take j ++ (w.drop i).drop j = w := by
      simp only [List.append_assoc, List.take_append_drop]
    rw [← hcat]
    exact concat_mem_Z3_cand hL hA1 hK

theorem Z3_set_finite : {w : List (Fin 3) | Z3_ws w ≠ 0}.Finite :=
  Z3_cand_finset.finite_toSet.subset fun w hw => Z3_ws_supp w hw

/-- The 4,213-word complete ternary code `Z` of Section 8. -/
noncomputable def Z3_finset : Finset (List (Fin 3)) := Z3_set_finite.toFinset

theorem mem_Z3_finset (w : List (Fin 3)) : w ∈ Z3_finset ↔ Z3_ws w ≠ 0 :=
  Z3_set_finite.mem_toFinset

theorem Z3_subset_cand : Z3_finset ⊆ Z3_cand_finset :=
  fun w hw => Z3_ws_supp w ((mem_Z3_finset w).mp hw)

theorem wsInd_Z3_finset : wsInd Z3_finset = Z3_ws := by
  funext w
  unfold wsInd
  have hnn := Z3_ws_nonneg w
  have hle := Z3_ws_le_one w
  by_cases hw : w ∈ Z3_finset
  · have hne : Z3_ws w ≠ 0 := (mem_Z3_finset w).mp hw
    rw [ite_eq_left_iff.mpr (fun h => absurd hw h)]; omega
  · have h0 : Z3_ws w = 0 := by
      by_contra hne; exact hw ((mem_Z3_finset w).mpr hne)
    rw [ite_eq_right_iff.mpr (fun h => absurd h hw), h0]

theorem Z3_ne_nil : ∀ w ∈ Z3_finset, w ≠ [] := by
  intro w hw rfl
  exact ((mem_Z3_finset []).mp hw) Z3_ws_nil

theorem Z3_isCode : IsCode (Z3_finset : Set (List (Fin 3))) := by
  apply isCode_of_starCount_le_one Z3_finset Z3_ne_nil
  intro v
  have heq : (starCount Z3_finset Z3_ne_nil v : ℤ) = wsStar Z3_ws v := by
    rw [← wsInd_Z3_finset]
    exact (congrFun (wsStar_eq_starCount Z3_finset Z3_ne_nil) v).symm
  have hle := Z3_wsStar_le_one v
  omega

theorem Z3_mem_zz : [2, 2] ∈ Z3_finset := by
  rw [mem_Z3_finset, Z3_ws_zz]; omega

/-- General evaluation identity for `Z3_finset` into any commutative ring `R`. -/
theorem Z3_eval {R : Type*} [CommRing R] (f : Fin 3 → R) :
    (∑ w ∈ Z3_finset, (w.map f).prod) =
      1 + (∑ l ∈ L3_finset, (l.map f).prod) *
          ((f 0 + f 1 + f 2) - 1) *
          ((∑ k ∈ K3_pos_finset, (k.map f).prod) - (∑ k ∈ K3_neg_finset, (k.map f).prod)) := by
  have hA1_supp : ∀ w, wsSub A3_ws wsOne w ≠ 0 → w ∈ A3_one_finset := by
    intro w hw
    unfold wsSub A3_ws wsInd wsOne at hw
    simp only [A3_one_finset, Finset.mem_insert]
    by_contra h; push Not at h; simp [h.1, h.2] at hw
  have hAK_supp : ∀ w, wsMul (wsSub A3_ws wsOne) K3_ws w ≠ 0 → w ∈ B_AK_finset := by
    intro w hw
    unfold wsMul at hw
    have hex : ∃ i : Fin (w.length + 1),
        wsSub A3_ws wsOne (w.take i) * K3_ws (w.drop i) ≠ 0 := by
      by_contra hall; push Not at hall
      exact hw (Finset.sum_eq_zero fun i _ => hall i)
    rcases hex with ⟨i, hi⟩
    exact (mem_B_AK_finset w).mpr
      ⟨w.take i, hA1_supp _ (left_ne_zero_of_mul hi),
        w.drop i, K3_ws_supp _ (right_ne_zero_of_mul hi), List.take_append_drop _ _⟩
  have hL_supp : ∀ w, L3_ws w ≠ 0 → w ∈ L3_finset := fun w hw => by
    unfold L3_ws wsInd at hw; by_contra h; simp [h] at hw
  have hB3_LAK : ∀ u ∈ L3_finset, ∀ v ∈ B_AK_finset, u ++ v ∈ Z3_cand_finset := by
    intro u hu v hv
    rcases (mem_B_AK_finset v).mp hv with ⟨a, ha, k, hk, rfl⟩
    simpa [List.append_assoc] using concat_mem_Z3_cand hu ha hk
  have h1 : (∑ w ∈ Z3_finset, (w.map f).prod) = wsEvalOn Z3_cand_finset f Z3_ws := by
    rw [← wsEvalOn_wsInd, wsInd_Z3_finset]
    exact wsEvalOn_eq_of_subset Z3_subset_cand f (fun w hw => (mem_Z3_finset w).mpr hw)
  rw [h1]
  unfold Z3_ws
  rw [wsEvalOn_wsAdd, wsEvalOn_wsOne nil_mem_Z3_cand]
  rw [wsEvalOn_wsMul f hL_supp hAK_supp hB3_LAK]
  rw [wsEvalOn_wsMul f hA1_supp K3_ws_supp
    (fun a ha k hk => (mem_B_AK_finset _).mpr ⟨a, ha, k, hk, rfl⟩)]
  rw [L3_ws, wsEvalOn_wsInd]
  have hnilA1 : [] ∈ A3_one_finset := Finset.mem_insert_self _ _
  have hAsubA1 : A3_finset ⊆ A3_one_finset := Finset.subset_insert _ _
  have hA1_eval : wsEvalOn A3_one_finset f (wsSub A3_ws wsOne) = (f 0 + f 1 + f 2) - 1 := by
    rw [wsEvalOn_wsSub, wsEvalOn_wsOne hnilA1]
    have hA_supp : ∀ w, A3_ws w ≠ 0 → w ∈ A3_finset := fun w hw => by
      unfold A3_ws wsInd at hw; by_contra h; simp [h] at hw
    rw [← wsEvalOn_eq_of_subset hAsubA1 f hA_supp, A3_ws, wsEvalOn_wsInd]
    have hAeq : A3_finset = {[0], [1], [2]} := by
      ext u; simp [A3_finset, A3_list]
    rw [hAeq]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      show ([0] : List (Fin 3)) ≠ [1] by decide, show ([0] : List (Fin 3)) ≠ [2] by decide,
      show ([1] : List (Fin 3)) ≠ [2] by decide, or_self, not_false_eq_true]
    ring
  have hKpos_sub : K3_pos_finset ⊆ K3_supp_finset := Finset.subset_union_left
  have hKneg_sub : K3_neg_finset ⊆ K3_supp_finset := Finset.subset_union_right
  have hK_eval : wsEvalOn K3_supp_finset f K3_ws =
      (∑ k ∈ K3_pos_finset, (k.map f).prod) - (∑ k ∈ K3_neg_finset, (k.map f).prod) := by
    rw [K3_ws_eq, wsEvalOn_wsSub]
    have hpos_supp : ∀ w, wsInd K3_pos_finset w ≠ 0 → w ∈ K3_pos_finset := fun w hw => by
      unfold wsInd at hw; by_contra h; simp [h] at hw
    have hneg_supp : ∀ w, wsInd K3_neg_finset w ≠ 0 → w ∈ K3_neg_finset := fun w hw => by
      unfold wsInd at hw; by_contra h; simp [h] at hw
    rw [← wsEvalOn_eq_of_subset hKpos_sub f hpos_supp,
      ← wsEvalOn_eq_of_subset hKneg_sub f hneg_supp,
      wsEvalOn_wsInd, wsEvalOn_wsInd]
  rw [hA1_eval, hK_eval, mul_assoc]

theorem K3_sum_ones : (K3_pos_finset.card : ℤ) - (K3_neg_finset.card : ℤ) = 54 := by
  rw [K3_pos_card, K3_neg_card]; norm_num

theorem Z3_card : Z3_finset.card = 4213 := by
  have h := Z3_eval (R := ℤ) (fun _ => (1 : ℤ))
  have hprod : ∀ (S : Finset (List (Fin 3))),
      (∑ w ∈ S, (w.map (fun _ => (1 : ℤ))).prod) = (S.card : ℤ) := by
    intro S
    have h1 : ∀ w ∈ S, (w.map (fun _ => (1 : ℤ))).prod = 1 := fun w _ => by
      induction w with
      | nil => rfl
      | cons _ t ih => simp
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hprod Z3_finset, hprod L3_finset, hprod K3_pos_finset, hprod K3_neg_finset,
    L3_card, K3_pos_card, K3_neg_card] at h
  omega

theorem L3_eval_112 :
    (∑ l ∈ L3_finset, (l.map (fun c : Fin 3 => if c = 2 then (2 : ℤ) else 1)).prod) = 128 := by
  rw [L3_finset, List.sum_toFinset _ L3_list_nodup]; decide

theorem K3_eval_112 :
    (∑ k ∈ K3_pos_finset, (k.map (fun c : Fin 3 => if c = 2 then (2 : ℤ) else 1)).prod) -
    (∑ k ∈ K3_neg_finset, (k.map (fun c : Fin 3 => if c = 2 then (2 : ℤ) else 1)).prod) = 263 := by
  rw [K3_pos_finset, K3_neg_finset, List.sum_toFinset _ K3_pos_list_nodup,
    List.sum_toFinset _ K3_neg_list_nodup]
  decide

theorem Z3_weighted_card : ∑ u ∈ Z3_finset, 2 ^ (u.count 2) = 100993 := by
  let f : Fin 3 → ℤ := fun c => if c = 2 then 2 else 1
  have h := Z3_eval (R := ℤ) f
  have hpow : ∀ u : List (Fin 3), (u.map f).prod = (2 : ℤ) ^ (u.count 2) := by
    intro u
    induction u with
    | nil => simp
    | cons c t ih =>
      simp only [List.map_cons, List.prod_cons, ih, List.count_cons, f]
      by_cases hc : c = 2
      · subst hc; simp [pow_succ']
      · have hne : (c == 2) = false := beq_false_of_ne hc
        simp [hc, hne]
  have hLHS : (∑ u ∈ Z3_finset, (u.map f).prod) =
      ((∑ u ∈ Z3_finset, 2 ^ (u.count 2) : ℕ) : ℤ) := by
    push_cast
    exact Finset.sum_congr rfl fun u _ => hpow u
  have hfsum : f 0 + f 1 + f 2 - 1 = 3 := by decide
  rw [hLHS, hfsum] at h
  change ((∑ u ∈ Z3_finset, 2 ^ (u.count 2) : ℕ) : ℤ) =
    1 + (∑ l ∈ L3_finset, (l.map (fun c : Fin 3 => if c = 2 then (2 : ℤ) else 1)).prod) * 3 *
      ((∑ k ∈ K3_pos_finset, (k.map (fun c : Fin 3 => if c = 2 then (2 : ℤ) else 1)).prod) -
       (∑ k ∈ K3_neg_finset, (k.map (fun c : Fin 3 => if c = 2 then (2 : ℤ) else 1)).prod)) at h
  rw [L3_eval_112, K3_eval_112] at h
  omega

theorem Z3_length_le : ∀ w ∈ Z3_finset, w.length ≤ 32 :=
  fun w hw => Z3_cand_length_le w (Z3_subset_cand hw)

/-- Explicit length-32 witness in `Z3_finset`: `babaabzabzab · a · zabzbzabzabazbaabaa`. -/
def word3_len32_L : List (Fin 3) := [1, 0, 1, 0, 0, 1, 2, 0, 1, 2, 0, 1]
def word3_len32_K : List (Fin 3) :=
  [2, 0, 1, 2, 1, 2, 0, 1, 2, 0, 1, 0, 2, 1, 0, 0, 1, 0, 0]
def word3_len32 : List (Fin 3) := word3_len32_L ++ [0] ++ word3_len32_K

theorem word3_len32_mem_Z3 : word3_len32 ∈ Z3_finset := by
  rw [mem_Z3_finset]
  have hL_le : ∀ x ∈ L3_list, x.length ≤ 12 := by decide
  have hA_le : ∀ x ∈ A3_list, x.length ≤ 1 := by decide
  have hKp_le : ∀ x ∈ K3_pos_list, x.length ≤ 19 := by decide
  have hKn_le : ∀ x ∈ K3_neg_list, x.length ≤ 19 := by decide
  have hA1_le : ∀ x ∈ A3_one_finset, x.length ≤ 1 := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · simp
    · exact hA_le x (List.mem_toFinset.mp hx')
  have hK_le : ∀ x ∈ K3_supp_finset, x.length ≤ 19 := by
    intro x hx
    rcases Finset.mem_union.mp hx with hp | hn
    · exact hKp_le x (List.mem_toFinset.mp hp)
    · exact hKn_le x (List.mem_toFinset.mp hn)
  have hL_hit : word3_len32_L ∈ L3_finset := List.mem_toFinset.mpr (by decide)
  have hA_hit : ([0] : List (Fin 3)) ∈ A3_finset := List.mem_toFinset.mpr (by decide)
  have hKp_hit : word3_len32_K ∈ K3_pos_finset := List.mem_toFinset.mpr (by decide)
  have hKn_hit : word3_len32_K ∉ K3_neg_finset := by
    rw [K3_neg_finset, List.mem_toFinset]; decide
  have hval : Z3_ws word3_len32 = 1 := by
    have hlen : word3_len32.length = 32 := by decide
    have hne : word3_len32 ≠ [] := by decide
    unfold Z3_ws wsAdd wsOne
    rw [ite_eq_right_iff.mpr (fun h => absurd h hne), zero_add]
    unfold wsMul
    let i12 : Fin (word3_len32.length + 1) := ⟨12, by omega⟩
    rw [Finset.sum_eq_single i12]
    · have htake12 : word3_len32.take 12 = word3_len32_L := by decide
      have hdrop12 : word3_len32.drop 12 = [0] ++ word3_len32_K := by decide
      have hL1 : L3_ws (word3_len32.take i12) = 1 := by
        change L3_ws (word3_len32.take 12) = 1
        rw [htake12]; simp [L3_ws, wsInd, hL_hit]
      rw [hL1, one_mul]
      change ∑ j : Fin ((word3_len32.drop 12).length + 1),
        wsSub A3_ws wsOne ((word3_len32.drop 12).take j) *
          K3_ws ((word3_len32.drop 12).drop j) = 1
      let u : List (Fin 3) := [0] ++ word3_len32_K
      have hdu : word3_len32.drop 12 = u := hdrop12
      rw [hdu]
      have hulen : u.length = 20 := by decide
      let j1 : Fin (u.length + 1) := ⟨1, by omega⟩
      rw [Finset.sum_eq_single j1]
      · have ht1 : u.take 1 = [0] := by decide
        have hd1 : u.drop 1 = word3_len32_K := by decide
        change wsSub A3_ws wsOne (u.take 1) * K3_ws (u.drop 1) = 1
        rw [ht1, hd1, K3_ws_eq]
        simp [wsSub, A3_ws, wsOne, wsInd, hA_hit, hKp_hit, hKn_hit]
      · intro j _ hj
        by_cases hA0 : wsSub A3_ws wsOne (u.take j) = 0
        · rw [hA0, zero_mul]
        · by_cases hK0 : K3_ws (u.drop j) = 0
          · rw [hK0, mul_zero]
          · exfalso
            have hAm : u.take j ∈ A3_one_finset := by
              unfold wsSub A3_ws wsInd wsOne at hA0
              simp only [A3_one_finset, Finset.mem_insert]
              by_contra h; push Not at h; simp [h.1, h.2] at hA0
            have hKm : u.drop j ∈ K3_supp_finset := K3_ws_supp _ hK0
            have hlA := hA1_le _ hAm
            have hlK := hK_le _ hKm
            have hjle : j.1 ≤ u.length := Nat.le_of_lt_succ j.2
            have hlenT : (u.take j.1).length = j.1 := by rw [List.length_take, Nat.min_eq_left hjle]
            have hlenD : (u.drop j.1).length = u.length - j.1 := List.length_drop
            have hj1 : j.1 = 1 := by omega
            exact hj (Fin.ext hj1)
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro i _ hi
      by_cases hL0 : L3_ws (word3_len32.take i) = 0
      · rw [hL0, zero_mul]
      · have hLm : word3_len32.take i ∈ L3_list := by
          unfold L3_ws wsInd at hL0
          have hm : word3_len32.take i ∈ L3_finset := by by_contra h; simp [h] at hL0
          exact List.mem_toFinset.mp hm
        have hlL := hL_le _ hLm
        have hile : i.1 ≤ word3_len32.length := Nat.le_of_lt_succ i.2
        have hlenT : (word3_len32.take i.1).length = i.1 := by
          rw [List.length_take, Nat.min_eq_left hile]
        have hne12 : i.1 ≠ 12 := fun h => hi (Fin.ext h)
        have hlt : i.1 < 12 := by omega
        have h0 : ∑ j : Fin ((word3_len32.drop i).length + 1),
            wsSub A3_ws wsOne ((word3_len32.drop i).take j) *
              K3_ws ((word3_len32.drop i).drop j) = 0 := by
          apply Finset.sum_eq_zero
          intro j _
          by_cases hA0 : wsSub A3_ws wsOne ((word3_len32.drop i).take j) = 0
          · rw [hA0, zero_mul]
          · by_cases hK0 : K3_ws ((word3_len32.drop i).drop j) = 0
            · rw [hK0, mul_zero]
            · exfalso
              have hAm : (word3_len32.drop i).take j ∈ A3_one_finset := by
                unfold wsSub A3_ws wsInd wsOne at hA0
                simp only [A3_one_finset, Finset.mem_insert]
                by_contra h; push Not at h; simp [h.1, h.2] at hA0
              have hKm : (word3_len32.drop i).drop j ∈ K3_supp_finset := K3_ws_supp _ hK0
              have hlA := hA1_le _ hAm
              have hlK := hK_le _ hKm
              have hjle : j.1 ≤ (word3_len32.drop i).length := Nat.le_of_lt_succ j.2
              have hlenTj : ((word3_len32.drop i).take j.1).length = j.1 := by
                rw [List.length_take, Nat.min_eq_left hjle]
              have hlenDj : ((word3_len32.drop i).drop j.1).length =
                  (word3_len32.drop i.1).length - j.1 := List.length_drop
              have hlenDi : (word3_len32.drop i.1).length = word3_len32.length - i.1 := List.length_drop
              omega
        change L3_ws (word3_len32.take i) *
          (∑ j : Fin ((word3_len32.drop i).length + 1),
            wsSub A3_ws wsOne ((word3_len32.drop i).take j) *
              K3_ws ((word3_len32.drop i).drop j)) = 0
        rw [h0, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  omega

theorem Z3_has_length_32 : ∃ w ∈ Z3_finset, w.length = 32 :=
  ⟨word3_len32, word3_len32_mem_Z3, by decide⟩

theorem Z3_kraft_eq : ∑ w ∈ Z3_finset, 3 ^ (32 - w.length) = 3 ^ 32 := by
  have h := Z3_eval (R := ℚ) (fun _ => (1 / 3 : ℚ))
  have hprod : ∀ w : List (Fin 3),
      (w.map (fun _ => (1 / 3 : ℚ))).prod = ((3 : ℚ)⁻¹) ^ w.length := by
    intro w
    induction w with
    | nil => simp
    | cons _ t ih => simp [pow_succ']
  have hLHS : ∑ w ∈ Z3_finset, ((3 : ℚ)⁻¹) ^ w.length = 1 := by
    have hsub : (1 / 3 : ℚ) + 1 / 3 + 1 / 3 - 1 = 0 := by norm_num
    rw [hsub, mul_zero, zero_mul, add_zero] at h
    simpa [hprod] using h
  have hQ : ((∑ w ∈ Z3_finset, 3 ^ (32 - w.length) : ℕ) : ℚ) = ((3 ^ 32 : ℕ) : ℚ) := by
    calc ((∑ w ∈ Z3_finset, 3 ^ (32 - w.length) : ℕ) : ℚ)
        = ∑ w ∈ Z3_finset, (3 : ℚ) ^ (32 - w.length) := by push_cast; rfl
      _ = ∑ w ∈ Z3_finset, ((3 : ℚ)⁻¹) ^ w.length * (3 : ℚ) ^ 32 := by
          apply Finset.sum_congr rfl
          intro w hw
          have hle := Z3_length_le w hw
          have hsplit : (32 : ℕ) = w.length + (32 - w.length) := (Nat.add_sub_of_le hle).symm
          conv_rhs => rw [hsplit, pow_add, ← mul_assoc, ← mul_pow,
            inv_mul_cancel₀ (by norm_num : (3 : ℚ) ≠ 0), one_pow, one_mul]
      _ = (∑ w ∈ Z3_finset, ((3 : ℚ)⁻¹) ^ w.length) * (3 : ℚ) ^ 32 := (Finset.sum_mul _ _ _).symm
      _ = (3 : ℚ) ^ 32 := by rw [hLHS, one_mul]
      _ = ((3 ^ 32 : ℕ) : ℚ) := by push_cast; rfl
  exact_mod_cast hQ

theorem Z3_isMaximal : IsMaximalCode (Z3_finset : Set (List (Fin 3))) := by
  have hcard : Fintype.card (Fin 3) = 3 := Fintype.card_fin 3
  apply maximal_of_kraft_eq_one (by omega) Z3_finset 32 Z3_isCode Z3_length_le
  simpa [hcard] using Z3_kraft_eq

theorem Z3_isComplete : IsCompleteCode (Z3_finset : Set (List (Fin 3))) :=
  complete_of_maximal (a := (0 : Fin 3)) (b := (1 : Fin 3)) (by decide) Z3_isMaximal

/-- Bernoulli evaluation `Z(p², q², 2pq) = 1` for every `p + q = 1` (used in Section 10 for binary
and arbitrary finite alphabets). -/
theorem Z3_bernoulli_eval (p q : ℚ) (hpq : p + q = 1) :
    ∑ u ∈ Z3_finset, (p ^ 2) ^ (u.count 0) * (q ^ 2) ^ (u.count 1) * (2 * p * q) ^ (u.count 2) = 1 := by
  let f : Fin 3 → ℚ := ![p ^ 2, q ^ 2, 2 * p * q]
  have h := Z3_eval (R := ℚ) f
  have hzero : f 0 + f 1 + f 2 - 1 = 0 := by
    simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have : p ^ 2 + q ^ 2 + 2 * p * q = (p + q) ^ 2 := by ring
    rw [this, hpq]; ring
  rw [hzero, mul_zero, zero_mul, add_zero] at h
  have hterm : ∀ u : List (Fin 3),
      (u.map f).prod = (p ^ 2) ^ (u.count 0) * (q ^ 2) ^ (u.count 1) * (2 * p * q) ^ (u.count 2) := by
    intro u
    induction u with
    | nil => simp
    | cons c t ih =>
      simp only [List.map_cons, List.prod_cons, ih, List.count_cons]
      fin_cases c
      · simp [f, pow_succ']; ring
      · simp [f, pow_succ']; ring
      · simp [f, pow_succ']; ring
  simpa [hterm] using h

/-! ### 6. Section 8 comparison at `z = 0` (`L, K, Z` recover `P, Q, C`) -/

theorem L3_z_free_eq_P (u : List (Fin 2)) : L3_ws (embed2 u) = wsInd P_finset u := by
  have hdec : ∀ w ∈ L3_list, (2 : Fin 3) ∉ w ↔ w ∈ P3_list := by decide
  have hsub : ∀ w ∈ P3_list, w ∈ L3_list := by decide
  unfold L3_ws wsInd
  by_cases hu : u ∈ P_finset
  · have hmem : embed2 u ∈ L3_finset := by
      have hp3 : embed2 u ∈ P3_list := List.mem_map.mpr ⟨u, List.mem_toFinset.mp hu, rfl⟩
      exact List.mem_toFinset.mpr (hsub _ hp3)
    simp [hu, hmem]
  · have hnot : embed2 u ∉ L3_finset := by
      intro hmem
      have hnoz : (2 : Fin 3) ∉ embed2 u := embed2_no_z u
      have hp3 : embed2 u ∈ P3_list := (hdec (embed2 u) (List.mem_toFinset.mp hmem)).mp hnoz
      rcases List.mem_map.mp hp3 with ⟨v, hv, hveq⟩
      have := embed2_inj hveq
      subst this
      exact hu (List.mem_toFinset.mpr hv)
    simp [hu, hnot]

theorem K3_z_free_eq_Q (u : List (Fin 2)) : K3_ws (embed2 u) = Q_trie.getZ u := by
  let Qpos : List (List (Fin 2)) :=
    [[], [0], [1], [0, 1]] ++ H_list.map (· ++ [0, 1, 0, 0])
  have h1 : ∀ w ∈ K3_pos_list, (2 : Fin 3) ∉ w → w ∈ Qpos.map embed2 := by decide
  have h2 : ∀ w ∈ Qpos.map embed2, w ∈ K3_pos_list := by decide
  have h3 : ∀ w ∈ K3_neg_list, (2 : Fin 3) ∉ w ↔ w = embed2 [0, 1, 0, 0] := by decide
  have h4 : embed2 [0, 1, 0, 0] ∈ K3_neg_list := by decide
  have hQpos_sub : ∀ w ∈ Qpos, Q_trie.getZ w = 1 := by decide
  have hQneg_val : Q_trie.getZ [0, 1, 0, 0] = -1 := by decide
  have hQ_supp : ∀ w ∈ Q_trie.supportList, w ∈ Qpos ∨ w = [0, 1, 0, 0] := by decide
  have hQ_not_in : [0, 1, 0, 0] ∉ Qpos := by decide
  have hQ_trie_val :
      Q_trie.getZ u = (if u ∈ Qpos then (1 : ℤ) else 0) - (if u = [0, 1, 0, 0] then 1 else 0) := by
    by_cases hp : u ∈ Qpos
    · have hne : u ≠ [0, 1, 0, 0] := fun h => hQ_not_in (h ▸ hp)
      rw [hQpos_sub u hp, ite_eq_left_iff.mpr (fun h => absurd hp h),
        ite_eq_right_iff.mpr (fun h => absurd h hne)]; norm_num
    · by_cases hn : u = [0, 1, 0, 0]
      · subst hn; rw [hQneg_val, ite_eq_right_iff.mpr (fun h => absurd h hp),
          ite_eq_left_iff.mpr (fun h => absurd rfl h)]; norm_num
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hp), ite_eq_right_iff.mpr (fun h => absurd h hn),
          sub_self]
        by_contra hnz
        have hmem := (BinTrie.mem_supportList_iff Q_trie u).mpr hnz
        rcases hQ_supp u hmem with ha | hb
        · exact hp ha
        · exact hn hb
  have hpos_iff : embed2 u ∈ K3_pos_list ↔ u ∈ Qpos := by
    constructor
    · intro hm
      rcases List.mem_map.mp (h1 _ hm (embed2_no_z u)) with ⟨v, hv, hveq⟩
      exact embed2_inj hveq ▸ hv
    · intro hu
      exact h2 _ (List.mem_map.mpr ⟨u, hu, rfl⟩)
  have hneg_iff : embed2 u ∈ K3_neg_list ↔ u = [0, 1, 0, 0] := by
    constructor
    · intro hm
      exact embed2_inj ((h3 _ hm).mp (embed2_no_z u))
    · rintro rfl; exact h4
  rw [K3_ws_eq, hQ_trie_val]
  simp only [wsSub, wsInd, K3_pos_finset, K3_neg_finset, List.mem_toFinset, hpos_iff, hneg_iff]

theorem wsMul_embed2 {F G : WordSeries (Fin 3)} {F₂ G₂ : WordSeries (Fin 2)}
    (hF : ∀ v, F (embed2 v) = F₂ v) (hG : ∀ v, G (embed2 v) = G₂ v)
    (u : List (Fin 2)) :
    wsMul F G (embed2 u) = wsMul F₂ G₂ u := by
  unfold wsMul
  have hlen : (embed2 u).length = u.length := by simp [embed2]
  refine Finset.sum_bij (fun i _ => (⟨i.1, by omega⟩ : Fin (u.length + 1)))
    (fun _ _ => Finset.mem_univ _)
    (fun i₁ _ i₂ _ h => Fin.ext (congrArg (fun x : Fin (u.length + 1) => x.1) h))
    (fun i _ => ⟨⟨i.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    ?_
  intro i _
  dsimp only
  rw [show (embed2 u).take i.1 = embed2 (u.take i.1) from by simp [embed2, List.map_take],
      show (embed2 u).drop i.1 = embed2 (u.drop i.1) from by simp [embed2, List.map_drop],
      hF, hG]

theorem Z3_z_free_eq_C (u : List (Fin 2)) : embed2 u ∈ Z3_finset ↔ u ∈ C_finset := by
  have hD_emb : ∀ v : List (Fin 2), wsSub A3_ws wsOne (embed2 v) = - binD v := by
    intro v
    unfold wsSub A3_ws wsInd wsOne binD
    have hA_len : ∀ a ∈ A3_list, a.length = 1 := by decide
    cases v with
    | nil =>
      have h0 : ([] : List (Fin 3)) ∉ A3_list := by decide
      simp [embed2, A3_finset, List.mem_toFinset, h0]
    | cons c t =>
      cases t with
      | nil =>
        simp only [A3_finset, List.mem_toFinset]
        fin_cases c <;> decide
      | cons c₂ t₂ =>
        have hnot : embed2 (c :: c₂ :: t₂) ∉ A3_finset := by
          intro hm
          have := hA_len _ (List.mem_toFinset.mp hm)
          simp [embed2] at this
        have hne : embed2 (c :: c₂ :: t₂) ≠ [] := by simp [embed2]
        simp [hnot, hne]
  have hDK : ∀ v : List (Fin 2),
      wsMul (wsSub A3_ws wsOne) K3_ws (embed2 v) =
        - wsMul binD Q_trie.getZ v := by
    intro v
    rw [wsMul_embed2 hD_emb K3_z_free_eq_Q v]
    unfold wsMul
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _; ring
  have hLDK : wsMul L3_ws (wsMul (wsSub A3_ws wsOne) K3_ws) (embed2 u) =
      - wsMul (wsInd P_finset) (wsMul binD Q_trie.getZ) u := by
    rw [wsMul_embed2 L3_z_free_eq_P hDK u]
    unfold wsMul
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _; ring
  have hws : Z3_ws (embed2 u) = wsInd C_finset u := by
    have hC := congrFun one_sub_C_eq_PDQ u
    simp only [wsSub] at hC
    unfold Z3_ws wsAdd
    rw [hLDK]
    have h1 : wsOne (embed2 u) = wsOne u := by
      unfold wsOne
      by_cases hu : u = []
      · subst hu; simp [embed2]
      · have hu' : embed2 u ≠ [] := by simp [embed2, hu]
        simp [hu, hu']
    rw [h1]
    omega
  rw [mem_Z3_finset, hws]
  unfold wsInd
  split_ifs with h <;> simp [h]

/-! ### 7. Section 9: Weight bound `wt₃ ≤ 2r - 1` and exact deficit `-1` at `(8r-2, 3r, 1)` -/

/-- Section 9 weight function `wt₃(i, j, k) = i - 2j + k`. -/
def wt3 (v : Fin 3 → ℕ) : ℤ :=
  (v 0 : ℤ) - 2 * (v 1 : ℤ) + (v 2 : ℤ)

theorem wt3_add (u v : Fin 3 → ℕ) : wt3 (fun c => u c + v c) = wt3 u + wt3 v := by
  unfold wt3; push_cast; ring

theorem wt3_sub {u v : Fin 3 → ℕ} (hle : ∀ c, u c ≤ v c) :
    wt3 (fun c => v c - u c) = wt3 v - wt3 u := by
  unfold wt3
  rw [Nat.cast_sub (hle 0), Nat.cast_sub (hle 1), Nat.cast_sub (hle 2)]
  ring

/-- A `CommSeries (Fin 3)` has weight at most `W` if it vanishes on all profiles with `wt₃ > W`. -/
def CS3WtLe (F : CommSeries (Fin 3)) (W : ℤ) : Prop :=
  ∀ v : Fin 3 → ℕ, W < wt3 v → F v = 0

theorem CS3WtLe_add {F G : CommSeries (Fin 3)} {W : ℤ}
    (hF : CS3WtLe F W) (hG : CS3WtLe G W) : CS3WtLe (csAdd F G) W := by
  intro v hv; simp [csAdd, hF v hv, hG v hv]

theorem CS3WtLe_sub {F G : CommSeries (Fin 3)} {W : ℤ}
    (hF : CS3WtLe F W) (hG : CS3WtLe G W) : CS3WtLe (csSub F G) W := by
  intro v hv; simp [csSub, hF v hv, hG v hv]

theorem CS3WtLe_mono {F : CommSeries (Fin 3)} {W₁ W₂ : ℤ}
    (hF : CS3WtLe F W₁) (hle : W₁ ≤ W₂) : CS3WtLe F W₂ :=
  fun v hv => hF v (lt_of_le_of_lt hle hv)

theorem CS3WtLe_mul {F G : CommSeries (Fin 3)} {W₁ W₂ : ℤ}
    (hF : CS3WtLe F W₁) (hG : CS3WtLe G W₂) : CS3WtLe (csMul F G) (W₁ + W₂) := by
  intro v hv
  unfold csMul
  apply Finset.sum_eq_zero
  intro u hu
  have hle := mem_boxFinset.mp hu
  have hwt := wt3_sub hle
  by_cases h1 : W₁ < wt3 u
  · simp [hF u h1]
  · have h2 : W₂ < wt3 (fun c => v c - u c) := by omega
    simp [hG _ h2]

theorem CS3WtLe_pow {F : CommSeries (Fin 3)} {W : ℤ} (hF : CS3WtLe F W) :
    ∀ r : ℕ, CS3WtLe (csPow F r) ((r : ℤ) * W)
  | 0 => by
    intro v hv
    simp only [csPow, csOne]
    have hne : v ≠ 0 := by
      intro h; subst h; unfold wt3 at hv; simp at hv
    simp [hne]
  | r + 1 => by
    have ih := CS3WtLe_pow hF r
    have hmul := CS3WtLe_mul hF ih
    have heq : W + (r : ℤ) * W = ((r + 1 : ℕ) : ℤ) * W := by push_cast; ring
    rw [heq] at hmul
    exact hmul

/-- Finite sum of `CommSeries α`. -/
def csSum {α : Type*} (f : ℕ → CommSeries α) : ℕ → CommSeries α
  | 0 => fun _ => 0
  | n + 1 => csAdd (csSum f n) (f n)

theorem csMul_geomSum {α : Type*} [Fintype α] [DecidableEq α]
    (Z : CommSeries α) (r : ℕ) :
    csMul (csSub csOne Z) (csSum (csPow Z) r) = csSub csOne (csPow Z r) := by
  induction r with
  | zero =>
    funext v; simp [csSum, csPow, csSub, csMul]
  | succ r ih =>
    simp only [csSum, csMul_add, ih]
    rw [csSub_mul, csOne_mul]
    funext v
    simp only [csAdd, csSub, csPow]
    ring

def csL3 : CommSeries (Fin 3) := csHist L3_finset
def csK3 : CommSeries (Fin 3) := csSub (csHist K3_pos_finset) (csHist K3_neg_finset)
noncomputable def csZ3 : CommSeries (Fin 3) := csHist Z3_finset

theorem csZ3_eq : csZ3 = csSub csOne (csMul csD (csMul csL3 csK3)) := by
  have hA1_supp : ∀ w, wsSub A3_ws wsOne w ≠ 0 → w ∈ A3_one_finset := by
    intro w hw
    unfold wsSub A3_ws wsInd wsOne at hw
    simp only [A3_one_finset, Finset.mem_insert]
    by_contra h; push Not at h; simp [h.1, h.2] at hw
  have hAK_supp : ∀ w, wsMul (wsSub A3_ws wsOne) K3_ws w ≠ 0 → w ∈ B_AK_finset := by
    intro w hw
    unfold wsMul at hw
    have hex : ∃ i : Fin (w.length + 1),
        wsSub A3_ws wsOne (w.take i) * K3_ws (w.drop i) ≠ 0 := by
      by_contra hall; push Not at hall
      exact hw (Finset.sum_eq_zero fun i _ => hall i)
    rcases hex with ⟨i, hi⟩
    exact (mem_B_AK_finset w).mpr
      ⟨w.take i, hA1_supp _ (left_ne_zero_of_mul hi),
        w.drop i, K3_ws_supp _ (right_ne_zero_of_mul hi), List.take_append_drop _ _⟩
  have hL_supp : ∀ w, L3_ws w ≠ 0 → w ∈ L3_finset := fun w hw => by
    unfold L3_ws wsInd at hw; by_contra h; simp [h] at hw
  have hB3_LAK : ∀ u ∈ L3_finset, ∀ v ∈ B_AK_finset, u ++ v ∈ Z3_cand_finset := by
    intro u hu v hv
    rcases (mem_B_AK_finset v).mp hv with ⟨a, ha, k, hk, rfl⟩
    simpa [List.append_assoc] using concat_mem_Z3_cand hu ha hk
  have h1 : csZ3 = wsToCSOn Z3_cand_finset Z3_ws := by
    unfold csZ3
    rw [← wsToCSOn_wsInd, wsInd_Z3_finset]
    exact wsToCSOn_eq_of_subset Z3_subset_cand (fun w hw => (mem_Z3_finset w).mpr hw)
  rw [h1]
  unfold Z3_ws
  rw [wsToCSOn_wsAdd, wsToCSOn_wsOne nil_mem_Z3_cand]
  rw [wsToCSOn_wsMul hL_supp hAK_supp hB3_LAK]
  rw [wsToCSOn_wsMul hA1_supp K3_ws_supp
    (fun a ha k hk => (mem_B_AK_finset _).mpr ⟨a, ha, k, hk, rfl⟩)]
  have hL_cs : wsToCSOn L3_finset L3_ws = csL3 := wsToCSOn_wsInd L3_finset
  have hKpos_sub : K3_pos_finset ⊆ K3_supp_finset := Finset.subset_union_left
  have hKneg_sub : K3_neg_finset ⊆ K3_supp_finset := Finset.subset_union_right
  have hK_cs : wsToCSOn K3_supp_finset K3_ws = csK3 := by
    rw [K3_ws_eq, wsToCSOn_wsSub]
    have hpos_supp : ∀ w, wsInd K3_pos_finset w ≠ 0 → w ∈ K3_pos_finset := fun w hw => by
      unfold wsInd at hw; by_contra h; simp [h] at hw
    have hneg_supp : ∀ w, wsInd K3_neg_finset w ≠ 0 → w ∈ K3_neg_finset := fun w hw => by
      unfold wsInd at hw; by_contra h; simp [h] at hw
    rw [← wsToCSOn_eq_of_subset hKpos_sub hpos_supp,
      ← wsToCSOn_eq_of_subset hKneg_sub hneg_supp,
      wsToCSOn_wsInd, wsToCSOn_wsInd]
    rfl
  have hnilA1 : [] ∈ A3_one_finset := Finset.mem_insert_self _ _
  have hAsubA1 : A3_finset ⊆ A3_one_finset := Finset.subset_insert _ _
  have hA1_cs : wsToCSOn A3_one_finset (wsSub A3_ws wsOne) = fun v => - csD v := by
    rw [wsToCSOn_wsSub, wsToCSOn_wsOne hnilA1]
    have hA_supp : ∀ w, A3_ws w ≠ 0 → w ∈ A3_finset := fun w hw => by
      unfold A3_ws wsInd at hw; by_contra h; simp [h] at hw
    rw [← wsToCSOn_eq_of_subset hAsubA1 hA_supp, A3_ws, wsToCSOn_wsInd]
    have hAeq : ∀ a ∈ A3_list, ∃ c : Fin 3, a = [c] := by decide
    funext v
    simp only [csSub, csHist, csOne, csD]
    by_cases hv : v = 0
    · subst hv
      have hfilt : (A3_finset.filter (fun w => ∀ c : Fin 3, w.count c = (0 : Fin 3 → ℕ) c)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro w hw hcnt
        rcases hAeq w (List.mem_toFinset.mp hw) with ⟨c, rfl⟩
        have := hcnt c; simp at this
      have hfilt' : ((A3_finset.filter (fun w => ∀ c : Fin 3, w.count c = (0 : Fin 3 → ℕ) c)).card : ℤ) = 0 := by
        exact_mod_cast hfilt
      simp only [ite_true]
      have hlhs : ((A3_finset.filter (fun w => ∀ c : Fin 3, w.count c = (0 : Fin 3 → ℕ) c)).card : ℤ) - 1 = -1 := by
        omega
      convert hlhs
    · simp only [hv, ite_false, sub_zero]
      by_cases hs : ∃ c : Fin 3, v = Pi.single c 1
      · rcases hs with ⟨c, rfl⟩
        have hfilt : (A3_finset.filter (fun w => ∀ d : Fin 3, w.count d = (Pi.single c (1 : ℕ) : Fin 3 → ℕ) d)).card = 1 := by
          have heq : A3_finset.filter (fun w => ∀ d : Fin 3, w.count d = (Pi.single c (1 : ℕ) : Fin 3 → ℕ) d) = {[c]} := by
            ext w
            simp only [Finset.mem_filter, Finset.mem_singleton, A3_finset, List.mem_toFinset]
            constructor
            · rintro ⟨hw, hcnt⟩
              rcases hAeq w hw with ⟨c', rfl⟩
              have hc := hcnt c
              by_cases hcc : c' = c
              · subst hcc; rfl
              · simp only [List.count_cons, List.count_nil, beq_iff_eq, hcc, ite_false,
                  add_zero, Pi.single_eq_same] at hc
                omega
            · rintro rfl
              refine ⟨by fin_cases c <;> decide, fun d => ?_⟩
              by_cases hdc : d = c
              · subst hdc; simp
              · simp only [Pi.single_eq_of_ne hdc, List.count_cons, List.count_nil, beq_iff_eq,
                  Ne.symm hdc, ite_false, add_zero]
          rw [heq, Finset.card_singleton]
        have hfilt' : ((A3_finset.filter (fun w => ∀ d : Fin 3, w.count d = (Pi.single c (1 : ℕ) : Fin 3 → ℕ) d)).card : ℤ) = 1 := by
          exact_mod_cast hfilt
        have hex : ∃ d : Fin 3, (Pi.single c (1 : ℕ) : Fin 3 → ℕ) = Pi.single d 1 := ⟨c, rfl⟩
        simp only [hex, ite_true, neg_neg]
        convert hfilt'
      · simp only [hs, ite_false, neg_zero]
        have hfilt : (A3_finset.filter (fun w => ∀ d : Fin 3, w.count d = v d)).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro w hw hcnt
          rcases hAeq w (List.mem_toFinset.mp hw) with ⟨c, rfl⟩
          apply hs
          refine ⟨c, funext fun d => ?_⟩
          have hd := (hcnt d).symm
          by_cases hdc : d = c
          · subst hdc; simp [hd]
          · simp only [Pi.single_eq_of_ne hdc, List.count_cons, List.count_nil, beq_iff_eq,
              Ne.symm hdc, ite_false, add_zero] at hd ⊢
            exact hd
        have hfilt' : ((A3_finset.filter (fun w => ∀ d : Fin 3, w.count d = v d)).card : ℤ) = 0 := by
          exact_mod_cast hfilt
        convert hfilt'
  rw [hL_cs, hK_cs, hA1_cs]
  have hneg_mul : csMul csL3 (csMul (fun v => - csD v) csK3) =
      fun v => - csMul csD (csMul csL3 csK3) v := by
    have hcomm : csMul csL3 (csMul (fun v => - csD v) csK3) =
        csMul (fun v => - csD v) (csMul csL3 csK3) := by
      rw [← csMul_assoc, csMul_comm csL3, csMul_assoc]
    rw [hcomm]
    funext v
    unfold csMul
    simp only [neg_mul, Finset.sum_neg_distrib]
  rw [hneg_mul]
  funext v
  simp only [csAdd, csSub]
  ring

theorem treeExcess_Z3_pow_eq (r : ℕ) :
    treeExcess (codePowFinset Z3_finset r) =
      csMul (csMul csL3 csK3) (csSum (csPow csZ3) r) := by
  apply csMul_left_cancel_of_const_one (P := csD) (by simp [csD])
  rw [csD_mul_treeExcess, csHist_codePowFinset Z3_finset Z3_isCode r]
  have h1Z : csSub csOne csZ3 = csMul csD (csMul csL3 csK3) := by
    rw [csZ3_eq]
    funext v; simp only [csSub]; ring
  calc csSub csOne (csPow csZ3 r)
      = csMul (csSub csOne csZ3) (csSum (csPow csZ3) r) := (csMul_geomSum csZ3 r).symm
    _ = csMul (csMul csD (csMul csL3 csK3)) (csSum (csPow csZ3) r) := by rw [h1Z]
    _ = csMul csD (csMul (csMul csL3 csK3) (csSum (csPow csZ3) r)) := csMul_assoc _ _ _

/-- Weight upper bounds for `csL3`, `csK3`, `csD`, `csZ3`. -/
theorem csL3_wtLe : CS3WtLe csL3 0 := by
  have hall : ∀ w ∈ L3_list, (w.count 0 : ℤ) - 2 * (w.count 1 : ℤ) + (w.count 2 : ℤ) ≤ 0 := by
    decide
  intro v hv
  unfold csL3 csHist
  have hcard : (L3_finset.filter (fun w => ∀ c : Fin 3, w.count c = v c)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro w hw hcnt
    have h1 := hall w (List.mem_toFinset.mp hw)
    rw [hcnt 0, hcnt 1, hcnt 2] at h1
    unfold wt3 at hv
    omega
  have hcard' : ((L3_finset.filter (fun w => ∀ c : Fin 3, w.count c = v c)).card : ℤ) = 0 := by
    exact_mod_cast hcard
  convert hcard'

theorem csK3_wtLe : CS3WtLe csK3 1 := by
  have hp : ∀ w ∈ K3_pos_list, (w.count 0 : ℤ) - 2 * (w.count 1 : ℤ) + (w.count 2 : ℤ) ≤ 1 := by
    decide
  have hn : ∀ w ∈ K3_neg_list, (w.count 0 : ℤ) - 2 * (w.count 1 : ℤ) + (w.count 2 : ℤ) ≤ 1 := by
    decide
  intro v hv
  unfold csK3 csSub csHist
  have hcp : (K3_pos_finset.filter (fun w => ∀ c : Fin 3, w.count c = v c)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro w hw hcnt
    have h1 := hp w (List.mem_toFinset.mp hw); rw [hcnt 0, hcnt 1, hcnt 2] at h1; unfold wt3 at hv; omega
  have hcn : (K3_neg_finset.filter (fun w => ∀ c : Fin 3, w.count c = v c)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro w hw hcnt
    have h1 := hn w (List.mem_toFinset.mp hw); rw [hcnt 0, hcnt 1, hcnt 2] at h1; unfold wt3 at hv; omega
  have h1 : ((K3_pos_finset.filter (fun w => ∀ c : Fin 3, w.count c = v c)).card : ℤ) = 0 := by
    exact_mod_cast hcp
  have h2 : ((K3_neg_finset.filter (fun w => ∀ c : Fin 3, w.count c = v c)).card : ℤ) = 0 := by
    exact_mod_cast hcn
  have h1' : ((K3_pos_finset.filter (fun w => ∀ c : Fin 3, w.count c = v c)).card : ℤ) -
      ((K3_neg_finset.filter (fun w => ∀ c : Fin 3, w.count c = v c)).card : ℤ) = 0 := by omega
  convert h1'

theorem csD3_wtLe : CS3WtLe (csD (α := Fin 3)) 1 := by
  intro v hv
  unfold csD
  have hv0 : v ≠ 0 := by
    intro h; subst h; unfold wt3 at hv; simp at hv
  have hnotS : ¬∃ c : Fin 3, v = Pi.single c 1 := by
    rintro ⟨c, rfl⟩
    fin_cases c <;> unfold wt3 at hv <;> simp at hv
  simp [hv0, hnotS]

theorem csZ3_wtLe : CS3WtLe csZ3 2 := by
  rw [csZ3_eq]
  apply CS3WtLe_sub
  · intro v hv
    have hne : v ≠ 0 := by intro h; subst h; unfold wt3 at hv; simp at hv
    simp [csOne, hne]
  · have hLK : CS3WtLe (csMul csL3 csK3) 1 := by
      simpa using CS3WtLe_mul csL3_wtLe csK3_wtLe
    have hDLK := CS3WtLe_mul csD3_wtLe hLK
    simpa using hDLK

/-- Key Section 9 weight bound used in Section 10: `B_r(Z)` has weight at most `2r - 1`. -/
theorem treeExcess_Z3_pow_wtLe {r : ℕ} (hr : 1 ≤ r) :
    CS3WtLe (treeExcess (codePowFinset Z3_finset r)) (2 * (r : ℤ) - 1) := by
  rw [treeExcess_Z3_pow_eq]
  have hLK : CS3WtLe (csMul csL3 csK3) 1 := by
    simpa using CS3WtLe_mul csL3_wtLe csK3_wtLe
  have hsum : ∀ n : ℕ, 1 ≤ n → CS3WtLe (csSum (csPow csZ3) n) (2 * ((n : ℤ) - 1)) := by
    intro n
    induction n with
    | zero => intro h; omega
    | succ m ih =>
      intro _
      cases m with
      | zero =>
        simp only [csSum, csPow]
        apply CS3WtLe_add (fun _ _ => rfl)
        intro v hv
        have hne : v ≠ 0 := by intro h; subst h; unfold wt3 at hv; simp at hv
        simp [csOne, hne]
      | succ k =>
        simp only [csSum]
        apply CS3WtLe_add
        · exact CS3WtLe_mono (ih (by omega)) (by push_cast; omega)
        · have hp := CS3WtLe_pow csZ3_wtLe (k + 1)
          exact CS3WtLe_mono hp (by push_cast; omega)
  have hmul := CS3WtLe_mul hLK (hsum r hr)
  exact CS3WtLe_mono hmul (by omega)

/-! ### 8. Exact leading-weight slices modulo `s²` (`v 2 ≤ 1`) for Section 9 -/

/-- The `t`-polynomial of `L` at weight `0` and `s^k` (`k ∈ {0, 1}`): `1 + t + s(t + 2t²)`. -/
def leadL3 (k j : ℕ) : ℤ :=
  match k, j with
  | 0, 0 => 1
  | 0, 1 => 1
  | 1, 1 => 1
  | 1, 2 => 2
  | _, _ => 0

/-- The `t`-polynomial of `K` at weight `1` and `s^k` (`k ∈ {0, 1}`):
`1 + s + (t(1 + s) - 1)(t + s t³) = (1 - t + t²) + s(1 + t² - t³ + t⁴)`. -/
def leadK3 (k j : ℕ) : ℤ :=
  match k, j with
  | 0, 0 => 1
  | 0, 1 => -1
  | 0, 2 => 1
  | 1, 0 => 1
  | 1, 2 => 1
  | 1, 3 => -1
  | 1, 4 => 1
  | _, _ => 0

/-- `f = 1 + t³` as a function `ℕ → ℤ`. -/
def seqF3 (j : ℕ) : ℤ :=
  if j = 0 ∨ j = 3 then 1 else 0

/-- `M = 2 + 2t + 2t² + 2t⁴ + t⁵` as a function `ℕ → ℤ`. -/
def seqM3 (j : ℕ) : ℤ :=
  match j with
  | 0 => 2
  | 1 => 2
  | 2 => 2
  | 4 => 2
  | 5 => 1
  | _ => 0

/-- Fast helper connecting `csHist l.toFinset ![a, b, z]` to `List.countP` for nodup lists. -/
theorem csHist_toFinset_eq_countP {l : List (List (Fin 3))} (hl : l.Nodup) (a b z : ℕ) :
    csHist l.toFinset ![a, b, z] =
      ((l.countP fun w => w.count 0 == a && w.count 1 == b && w.count 2 == z) : ℤ) := by
  unfold csHist
  congr 1
  have hcard : (l.toFinset.filter (fun w => ∀ c : Fin 3, w.count c = (![a, b, z] : Fin 3 → ℕ) c)).card =
      (l.filter fun w => w.count 0 == a && w.count 1 == b && w.count 2 == z).toFinset.card := by
    congr 1
    ext w
    simp only [Finset.mem_filter, List.mem_toFinset, List.mem_filter, Bool.and_eq_true, beq_iff_eq]
    constructor
    · rintro ⟨hw, hcnt⟩
      exact ⟨hw, ⟨hcnt 0, hcnt 1⟩, hcnt 2⟩
    · rintro ⟨hw, ⟨h0, h1⟩, h2⟩
      refine ⟨hw, fun c => ?_⟩
      fin_cases c <;> simpa using ‹_›
  rw [List.toFinset_card_of_nodup (hl.filter _), ← List.countP_eq_length_filter] at hcard
  convert hcard

theorem csL3_lead (j : ℕ) :
    csL3 ![2 * j, j, 0] = leadL3 0 j ∧
    (1 ≤ 2 * j → csL3 ![2 * j - 1, j, 1] = leadL3 1 j) := by
  have hmax : ∀ w ∈ L3_list,
      (w.count 0 : ℤ) - 2 * (w.count 1 : ℤ) + (w.count 2 : ℤ) = 0 → w.count 2 ≤ 1 → w.count 1 ≤ 2 := by
    decide
  have h0 : ∀ j ∈ [0, 1, 2],
      ((L3_list.countP fun w => w.count 0 == 2 * j && w.count 1 == j && w.count 2 == 0) : ℤ) =
        leadL3 0 j := by decide
  have h1 : ∀ j ∈ [1, 2],
      ((L3_list.countP fun w => w.count 0 == 2 * j - 1 && w.count 1 == j && w.count 2 == 1) : ℤ) =
        leadL3 1 j := by decide
  constructor
  · rw [csL3, L3_finset, csHist_toFinset_eq_countP L3_list_nodup]
    by_cases hj : j ≤ 2
    · have hjmem : j ∈ [0, 1, 2] := by simp; omega
      exact h0 j hjmem
    · have hl0 : leadL3 0 j = 0 := by
        match h : j with | 0 | 1 | 2 => omega | _ + 3 => rfl
      rw [hl0]
      suffices hcp : (L3_list.countP fun w => w.count 0 == 2 * j && w.count 1 == j && w.count 2 == 0) = 0 by
        simp [hcp]
      rw [List.countP_eq_zero]
      intro w hw hpred
      simp only [Bool.and_eq_true, beq_iff_eq] at hpred
      have := hmax w hw (by omega) (by omega)
      omega
  · intro hj1
    rw [csL3, L3_finset, csHist_toFinset_eq_countP L3_list_nodup]
    by_cases hj : j ≤ 2
    · have hjmem : j ∈ [1, 2] := by simp; omega
      exact h1 j hjmem
    · have hl1 : leadL3 1 j = 0 := by
        match h : j with | 0 | 1 | 2 => omega | _ + 3 => rfl
      rw [hl1]
      suffices hcp : (L3_list.countP fun w => w.count 0 == 2 * j - 1 && w.count 1 == j && w.count 2 == 1) = 0 by
        simp [hcp]
      rw [List.countP_eq_zero]
      intro w hw hpred
      simp only [Bool.and_eq_true, beq_iff_eq] at hpred
      have := hmax w hw (by omega) (by omega)
      omega

theorem csK3_lead (j : ℕ) :
    csK3 ![2 * j + 1, j, 0] = leadK3 0 j ∧
    csK3 ![2 * j, j, 1] = leadK3 1 j := by
  have hmaxP : ∀ w ∈ K3_pos_list,
      (w.count 0 : ℤ) - 2 * (w.count 1 : ℤ) + (w.count 2 : ℤ) = 1 → w.count 2 ≤ 1 → w.count 1 ≤ 4 := by
    decide
  have hmaxN : ∀ w ∈ K3_neg_list,
      (w.count 0 : ℤ) - 2 * (w.count 1 : ℤ) + (w.count 2 : ℤ) = 1 → w.count 2 ≤ 1 → w.count 1 ≤ 4 := by
    decide
  have h0 : ∀ j ∈ [0, 1, 2, 3, 4],
      ((K3_pos_list.countP fun w => w.count 0 == 2 * j + 1 && w.count 1 == j && w.count 2 == 0) : ℤ) -
      ((K3_neg_list.countP fun w => w.count 0 == 2 * j + 1 && w.count 1 == j && w.count 2 == 0) : ℤ) =
        leadK3 0 j := by decide
  have h1 : ∀ j ∈ [0, 1, 2, 3, 4],
      ((K3_pos_list.countP fun w => w.count 0 == 2 * j && w.count 1 == j && w.count 2 == 1) : ℤ) -
      ((K3_neg_list.countP fun w => w.count 0 == 2 * j && w.count 1 == j && w.count 2 == 1) : ℤ) =
        leadK3 1 j := by decide
  constructor
  · rw [csK3, csSub, K3_pos_finset, K3_neg_finset,
      csHist_toFinset_eq_countP K3_pos_list_nodup, csHist_toFinset_eq_countP K3_neg_list_nodup]
    by_cases hj : j ≤ 4
    · have hjmem : j ∈ [0, 1, 2, 3, 4] := by simp; omega
      exact h0 j hjmem
    · have hk0 : leadK3 0 j = 0 := by
        match h : j with | 0 | 1 | 2 | 3 | 4 => omega | _ + 5 => rfl
      rw [hk0]
      have hcpP : (K3_pos_list.countP fun w => w.count 0 == 2 * j + 1 && w.count 1 == j && w.count 2 == 0) = 0 := by
        rw [List.countP_eq_zero]; intro w hw hp
        simp only [Bool.and_eq_true, beq_iff_eq] at hp
        have := hmaxP w hw (by omega) (by omega); omega
      have hcpN : (K3_neg_list.countP fun w => w.count 0 == 2 * j + 1 && w.count 1 == j && w.count 2 == 0) = 0 := by
        rw [List.countP_eq_zero]; intro w hw hp
        simp only [Bool.and_eq_true, beq_iff_eq] at hp
        have := hmaxN w hw (by omega) (by omega); omega
      simp [hcpP, hcpN]
  · rw [csK3, csSub, K3_pos_finset, K3_neg_finset,
      csHist_toFinset_eq_countP K3_pos_list_nodup, csHist_toFinset_eq_countP K3_neg_list_nodup]
    by_cases hj : j ≤ 4
    · have hjmem : j ∈ [0, 1, 2, 3, 4] := by simp; omega
      exact h1 j hjmem
    · have hk1 : leadK3 1 j = 0 := by
        match h : j with | 0 | 1 | 2 | 3 | 4 => omega | _ + 5 => rfl
      rw [hk1]
      have hcpP : (K3_pos_list.countP fun w => w.count 0 == 2 * j && w.count 1 == j && w.count 2 == 1) = 0 := by
        rw [List.countP_eq_zero]; intro w hw hp
        simp only [Bool.and_eq_true, beq_iff_eq] at hp
        have := hmaxP w hw (by omega) (by omega); omega
      have hcpN : (K3_neg_list.countP fun w => w.count 0 == 2 * j && w.count 1 == j && w.count 2 == 1) = 0 := by
        rw [List.countP_eq_zero]; intro w hw hp
        simp only [Bool.and_eq_true, beq_iff_eq] at hp
        have := hmaxN w hw (by omega) (by omega); omega
      simp [hcpP, hcpN]

/-- Convolution of 1D integer sequences (`ℕ → ℤ`). -/
def seqConv (f g : ℕ → ℤ) (n : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (n + 1), f i * g (n - i)

/-- Powers of a 1D integer sequence under convolution. -/
def seqPow (f : ℕ → ℤ) : ℕ → ℕ → ℤ
  | 0 => fun n => if n = 0 then 1 else 0
  | r + 1 => seqConv f (seqPow f r)

/-- General leading-weight product lemma for `CommSeries (Fin 3)` modulo `s²` (`v 2 ∈ {0, 1}`). -/
theorem csMul_lead_slices {F G : CommSeries (Fin 3)} {W₁ W₂ : ℤ}
    (hF : CS3WtLe F W₁) (hG : CS3WtLe G W₂)
    {f0 f1 g0 g1 : ℕ → ℤ}
    (hF0 : ∀ (i j : ℕ), (i : ℤ) - 2 * (j : ℤ) = W₁ → F ![i, j, 0] = f0 j)
    (hF1 : ∀ (i j : ℕ), (i : ℤ) - 2 * (j : ℤ) + 1 = W₁ → F ![i, j, 1] = f1 j)
    (hF0_neg : ∀ (j : ℕ), W₁ + 2 * (j : ℤ) < 0 → f0 j = 0)
    (hF1_neg : ∀ (j : ℕ), W₁ + 2 * (j : ℤ) - 1 < 0 → f1 j = 0)
    (hG0 : ∀ (i j : ℕ), (i : ℤ) - 2 * (j : ℤ) = W₂ → G ![i, j, 0] = g0 j)
    (hG1 : ∀ (i j : ℕ), (i : ℤ) - 2 * (j : ℤ) + 1 = W₂ → G ![i, j, 1] = g1 j)
    (hG0_neg : ∀ (j : ℕ), W₂ + 2 * (j : ℤ) < 0 → g0 j = 0)
    (hG1_neg : ∀ (j : ℕ), W₂ + 2 * (j : ℤ) - 1 < 0 → g1 j = 0) :
    (∀ (i j : ℕ), (i : ℤ) - 2 * (j : ℤ) = W₁ + W₂ →
      csMul F G ![i, j, 0] = seqConv f0 g0 j) ∧
    (∀ (i j : ℕ), (i : ℤ) - 2 * (j : ℤ) + 1 = W₁ + W₂ →
      csMul F G ![i, j, 1] = seqConv f0 g1 j + seqConv f1 g0 j) := by
  have hterm0 : ∀ (v : Fin 3 → ℕ), wt3 v = W₁ + W₂ →
      ∀ u ∈ boxFinset v, wt3 u ≠ W₁ → F u * G (fun c => v c - u c) = 0 := by
    intro v hv u hu hne
    have hle := mem_boxFinset.mp hu
    have hwt := wt3_sub hle
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : W₂ < wt3 (fun c => v c - u c) := by omega
      simp [hG _ this]
    · simp [hF u hgt]
  have hvec3 : ∀ (u : Fin 3 → ℕ), u = ![u 0, u 1, u 2] := by
    intro u; funext c; fin_cases c <;> rfl
  constructor
  · intro i j hij
    let v : Fin 3 → ℕ := ![i, j, 0]
    have hv : wt3 v = W₁ + W₂ := by unfold wt3 v; simp; omega
    unfold csMul seqConv
    have hfilt :
        (∑ u ∈ boxFinset v, F u * G (fun c => v c - u c)) =
        ∑ u ∈ (boxFinset v).filter (fun u => wt3 u = W₁), F u * G (fun c => v c - u c) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro u hu
      by_cases h : wt3 u = W₁
      · simp [h]
      · simp [h, hterm0 v hv u hu h]
    rw [hfilt]
    symm
    rw [← Finset.sum_filter_ne_zero]
    symm
    rw [← Finset.sum_filter_ne_zero]
    refine Finset.sum_bij (fun u _ => u 1) ?_ ?_ ?_ ?_
    · intro u hu
      rcases Finset.mem_filter.mp hu with ⟨hu1, hne⟩
      rcases Finset.mem_filter.mp hu1 with ⟨hubox, hwtu⟩
      have hle := mem_boxFinset.mp hubox
      have hu2 : u 2 = 0 := by have := hle 2; simp [v] at this; omega
      have hu1_le : u 1 ≤ j := by simpa [v] using hle 1
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
      have hF_eq : F u = f0 (u 1) := by
        rw [hvec3 u, hu2]; exact hF0 (u 0) (u 1) (by unfold wt3 at hwtu; omega)
      have hG_eq : G (fun c => v c - u c) = g0 (j - u 1) := by
        have hsub : (fun c => v c - u c) = ![i - u 0, j - u 1, 0] := by
          funext c; fin_cases c <;> simp [v, hu2]
        rw [hsub]
        have hu0le : u 0 ≤ i := by simpa [v] using hle 0
        exact hG0 (i - u 0) (j - u 1) (by unfold wt3 at hwtu; omega)
      rw [hF_eq, hG_eq] at hne; exact hne
    · intro u₁ hu₁ u₂ hu₂ h1
      have hwt1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hu₁).1).2
      have hwt2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hu₂).1).2
      have hle1 := mem_boxFinset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hu₁).1).1
      have hle2 := mem_boxFinset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hu₂).1).1
      have hz1 : u₁ 2 = 0 := by have := hle1 2; simp [v] at this; omega
      have hz2 : u₂ 2 = 0 := by have := hle2 2; simp [v] at this; omega
      have h0 : u₁ 0 = u₂ 0 := by unfold wt3 at hwt1 hwt2; omega
      have h2 : u₁ 2 = u₂ 2 := hz1.trans hz2.symm
      funext c; fin_cases c <;> assumption
    · intro k hk
      rcases Finset.mem_filter.mp hk with ⟨hkr, hne⟩
      have hkj : k ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hkr)
      have hge1 : 0 ≤ W₁ + 2 * (k : ℤ) := by
        by_contra hlt; push Not at hlt
        exact hne (by simp [hF0_neg k hlt])
      have hge2 : 0 ≤ W₂ + 2 * ((j - k : ℕ) : ℤ) := by
        by_contra hlt; push Not at hlt
        exact hne (by simp [hG0_neg (j - k) hlt])
      let u0 : ℕ := (W₁ + 2 * (k : ℤ)).toNat
      have hu0_eq : (u0 : ℤ) = W₁ + 2 * (k : ℤ) := Int.toNat_of_nonneg hge1
      have hu0_le : u0 ≤ i := by omega
      let u : Fin 3 → ℕ := ![u0, k, 0]
      have hwtu : wt3 u = W₁ := by unfold wt3 u; simp; omega
      have hubox : u ∈ boxFinset v := by
        rw [mem_boxFinset]; intro c; fin_cases c <;> simp [u, v, hu0_le, hkj]
      have hF_eq : F u = f0 k := hF0 u0 k (by omega)
      have hG_eq : G (fun c => v c - u c) = g0 (j - k) := by
        have hsub : (fun c => v c - u c) = ![i - u0, j - k, 0] := by
          funext c; fin_cases c <;> simp [u, v]
        rw [hsub]; exact hG0 (i - u0) (j - k) (by omega)
      refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hubox, hwtu⟩, ?_⟩, rfl⟩
      rw [hF_eq, hG_eq]; exact hne
    · intro u hu
      have hwtu := (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2
      have hle := mem_boxFinset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).1
      have hu2 : u 2 = 0 := by have := hle 2; simp [v] at this; omega
      have hu0le : u 0 ≤ i := by simpa [v] using hle 0
      have hu1le : u 1 ≤ j := by simpa [v] using hle 1
      have hF_eq : F u = f0 (u 1) := by
        rw [hvec3 u, hu2]; exact hF0 (u 0) (u 1) (by unfold wt3 at hwtu; omega)
      have hG_eq : G (fun c => v c - u c) = g0 (j - u 1) := by
        have hsub : (fun c => v c - u c) = ![i - u 0, j - u 1, 0] := by
          funext c; fin_cases c <;> simp [v, hu2]
        rw [hsub]; exact hG0 (i - u 0) (j - u 1) (by unfold wt3 at hwtu; omega)
      rw [hF_eq, hG_eq]
  · intro i j hij
    let v : Fin 3 → ℕ := ![i, j, 1]
    have hv : wt3 v = W₁ + W₂ := by unfold wt3 v; simp; omega
    unfold csMul seqConv
    have hfilt :
        (∑ u ∈ boxFinset v, F u * G (fun c => v c - u c)) =
        (∑ u ∈ (boxFinset v).filter (fun u => wt3 u = W₁ ∧ u 2 = 0),
            F u * G (fun c => v c - u c)) +
        (∑ u ∈ (boxFinset v).filter (fun u => wt3 u = W₁ ∧ u 2 = 1),
            F u * G (fun c => v c - u c)) := by
      have h1 :
          (∑ u ∈ boxFinset v, F u * G (fun c => v c - u c)) =
          ∑ u ∈ (boxFinset v).filter (fun u => wt3 u = W₁), F u * G (fun c => v c - u c) := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro u hu
        by_cases h : wt3 u = W₁
        · simp [h]
        · simp [h, hterm0 v hv u hu h]
      rw [h1, ← Finset.sum_union]
      · apply Finset.sum_congr
        · ext u
          simp only [Finset.mem_union, Finset.mem_filter]
          constructor
          · intro ⟨hb, hw⟩
            have h2 := mem_boxFinset.mp hb 2; simp [v] at h2
            rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h2 with h0 | h1'
            · exact Or.inl ⟨hb, hw, h0⟩
            · exact Or.inr ⟨hb, hw, h1'⟩
          · rintro (⟨hb, hw, _⟩ | ⟨hb, hw, _⟩) <;> exact ⟨hb, hw⟩
        · intro _ _; rfl
      · rw [Finset.disjoint_left]
        intro u hu1 hu2
        have h0 := (Finset.mem_filter.mp hu1).2.2
        have h1' := (Finset.mem_filter.mp hu2).2.2
        omega
    rw [hfilt]
    congr 1
    · symm; rw [← Finset.sum_filter_ne_zero]; symm; rw [← Finset.sum_filter_ne_zero]
      refine Finset.sum_bij (fun u _ => u 1) ?_ ?_ ?_ ?_
      · intro u hu
        rcases Finset.mem_filter.mp hu with ⟨hu1, hne⟩
        rcases Finset.mem_filter.mp hu1 with ⟨hubox, hwtu, hu2⟩
        have hle := mem_boxFinset.mp hubox
        have hu0le : u 0 ≤ i := by simpa [v] using hle 0
        have hu1le : u 1 ≤ j := by simpa [v] using hle 1
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
        have hF_eq : F u = f0 (u 1) := by
          rw [hvec3 u, hu2]; exact hF0 (u 0) (u 1) (by unfold wt3 at hwtu; omega)
        have hG_eq : G (fun c => v c - u c) = g1 (j - u 1) := by
          have hsub : (fun c => v c - u c) = ![i - u 0, j - u 1, 1] := by
            funext c; fin_cases c <;> simp [v, hu2]
          rw [hsub]; exact hG1 (i - u 0) (j - u 1) (by unfold wt3 at hwtu; omega)
        rw [hF_eq, hG_eq] at hne; exact hne
      · intro u₁ hu₁ u₂ hu₂ h1
        have hp1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hu₁).1).2
        have hp2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hu₂).1).2
        have h0 : u₁ 0 = u₂ 0 := by unfold wt3 at hp1 hp2; omega
        have h2 : u₁ 2 = u₂ 2 := hp1.2.trans hp2.2.symm
        funext c; fin_cases c <;> assumption
      · intro k hk
        rcases Finset.mem_filter.mp hk with ⟨hkr, hne⟩
        have hkj : k ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hkr)
        have hge1 : 0 ≤ W₁ + 2 * (k : ℤ) := by
          by_contra hlt; push Not at hlt; exact hne (by simp [hF0_neg k hlt])
        have hge2 : 0 ≤ W₂ + 2 * ((j - k : ℕ) : ℤ) - 1 := by
          by_contra hlt; push Not at hlt; exact hne (by simp [hG1_neg (j - k) hlt])
        let u0 : ℕ := (W₁ + 2 * (k : ℤ)).toNat
        have hu0_eq : (u0 : ℤ) = W₁ + 2 * (k : ℤ) := Int.toNat_of_nonneg hge1
        have hu0_le : u0 ≤ i := by omega
        let u : Fin 3 → ℕ := ![u0, k, 0]
        have hwtu : wt3 u = W₁ := by unfold wt3 u; simp; omega
        have hubox : u ∈ boxFinset v := by
          rw [mem_boxFinset]; intro c; fin_cases c <;> simp [u, v, hu0_le, hkj]
        have hF_eq : F u = f0 k := hF0 u0 k (by omega)
        have hG_eq : G (fun c => v c - u c) = g1 (j - k) := by
          have hsub : (fun c => v c - u c) = ![i - u0, j - k, 1] := by
            funext c; fin_cases c <;> simp [u, v]
          rw [hsub]; exact hG1 (i - u0) (j - k) (by omega)
        refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hubox, hwtu, rfl⟩, ?_⟩, rfl⟩
        rw [hF_eq, hG_eq]; exact hne
      · intro u hu
        rcases Finset.mem_filter.mp (Finset.mem_filter.mp hu).1 with ⟨hubox, hwtu, hu2⟩
        have hle := mem_boxFinset.mp hubox
        have hu0le : u 0 ≤ i := by simpa [v] using hle 0
        have hu1le : u 1 ≤ j := by simpa [v] using hle 1
        have hF_eq : F u = f0 (u 1) := by
          rw [hvec3 u, hu2]; exact hF0 (u 0) (u 1) (by unfold wt3 at hwtu; omega)
        have hG_eq : G (fun c => v c - u c) = g1 (j - u 1) := by
          have hsub : (fun c => v c - u c) = ![i - u 0, j - u 1, 1] := by
            funext c; fin_cases c <;> simp [v, hu2]
          rw [hsub]; exact hG1 (i - u 0) (j - u 1) (by unfold wt3 at hwtu; omega)
        rw [hF_eq, hG_eq]
    · symm; rw [← Finset.sum_filter_ne_zero]; symm; rw [← Finset.sum_filter_ne_zero]
      refine Finset.sum_bij (fun u _ => u 1) ?_ ?_ ?_ ?_
      · intro u hu
        rcases Finset.mem_filter.mp hu with ⟨hu1, hne⟩
        rcases Finset.mem_filter.mp hu1 with ⟨hubox, hwtu, hu2⟩
        have hle := mem_boxFinset.mp hubox
        have hu0le : u 0 ≤ i := by simpa [v] using hle 0
        have hu1le : u 1 ≤ j := by simpa [v] using hle 1
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
        have hF_eq : F u = f1 (u 1) := by
          rw [hvec3 u, hu2]; exact hF1 (u 0) (u 1) (by unfold wt3 at hwtu; omega)
        have hG_eq : G (fun c => v c - u c) = g0 (j - u 1) := by
          have hsub : (fun c => v c - u c) = ![i - u 0, j - u 1, 0] := by
            funext c; fin_cases c <;> simp [v, hu2]
          rw [hsub]; exact hG0 (i - u 0) (j - u 1) (by unfold wt3 at hwtu; omega)
        rw [hF_eq, hG_eq] at hne; exact hne
      · intro u₁ hu₁ u₂ hu₂ h1
        have hp1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hu₁).1).2
        have hp2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hu₂).1).2
        have h0 : u₁ 0 = u₂ 0 := by unfold wt3 at hp1 hp2; omega
        have h2 : u₁ 2 = u₂ 2 := hp1.2.trans hp2.2.symm
        funext c; fin_cases c <;> assumption
      · intro k hk
        rcases Finset.mem_filter.mp hk with ⟨hkr, hne⟩
        have hkj : k ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hkr)
        have hge1 : 0 ≤ W₁ + 2 * (k : ℤ) - 1 := by
          by_contra hlt; push Not at hlt; exact hne (by simp [hF1_neg k hlt])
        have hge2 : 0 ≤ W₂ + 2 * ((j - k : ℕ) : ℤ) := by
          by_contra hlt; push Not at hlt; exact hne (by simp [hG0_neg (j - k) hlt])
        let u0 : ℕ := (W₁ + 2 * (k : ℤ) - 1).toNat
        have hu0_eq : (u0 : ℤ) = W₁ + 2 * (k : ℤ) - 1 := Int.toNat_of_nonneg hge1
        have hu0_le : u0 ≤ i := by omega
        let u : Fin 3 → ℕ := ![u0, k, 1]
        have hwtu : wt3 u = W₁ := by unfold wt3 u; simp; omega
        have hubox : u ∈ boxFinset v := by
          rw [mem_boxFinset]; intro c; fin_cases c <;> simp [u, v, hu0_le, hkj]
        have hF_eq : F u = f1 k := hF1 u0 k (by omega)
        have hG_eq : G (fun c => v c - u c) = g0 (j - k) := by
          have hsub : (fun c => v c - u c) = ![i - u0, j - k, 0] := by
            funext c; fin_cases c <;> simp [u, v]
          rw [hsub]; exact hG0 (i - u0) (j - k) (by omega)
        refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hubox, hwtu, rfl⟩, ?_⟩, rfl⟩
        rw [hF_eq, hG_eq]; exact hne
      · intro u hu
        rcases Finset.mem_filter.mp (Finset.mem_filter.mp hu).1 with ⟨hubox, hwtu, hu2⟩
        have hle := mem_boxFinset.mp hubox
        have hu0le : u 0 ≤ i := by simpa [v] using hle 0
        have hu1le : u 1 ≤ j := by simpa [v] using hle 1
        have hF_eq : F u = f1 (u 1) := by
          rw [hvec3 u, hu2]; exact hF1 (u 0) (u 1) (by unfold wt3 at hwtu; omega)
        have hG_eq : G (fun c => v c - u c) = g0 (j - u 1) := by
          have hsub : (fun c => v c - u c) = ![i - u 0, j - u 1, 0] := by
            funext c; fin_cases c <;> simp [v, hu2]
          rw [hsub]; exact hG0 (i - u 0) (j - u 1) (by unfold wt3 at hwtu; omega)
        rw [hF_eq, hG_eq]

/-- Section 9 leading-weight calculation for `Z`: at weight `2` modulo `s²`, `Z` is `f + sM`
with `f = 1 + t³` and `M = 2 + 2t + 2t² + 2t⁴ + t⁵`. -/
theorem csZ3_lead :
    (∀ (i j : ℕ), (i : ℤ) - 2 * (j : ℤ) = 2 → csZ3 ![i, j, 0] = seqF3 j) ∧
    (∀ (i j : ℕ), (i : ℤ) - 2 * (j : ℤ) + 1 = 2 → csZ3 ![i, j, 1] = seqM3 j) := by
  have hLK := csMul_lead_slices csL3_wtLe csK3_wtLe
    (f0 := leadL3 0) (f1 := leadL3 1) (g0 := leadK3 0) (g1 := leadK3 1)
    (fun i j hij => by
      have hi : i = 2 * j := by omega
      subst hi; exact (csL3_lead j).1)
    (fun i j hij => by
      have hi : i = 2 * j - 1 := by omega
      subst hi; exact (csL3_lead j).2 (by omega))
    (fun j hj => by omega)
    (fun j hj => by
      have hj0 : j = 0 := by omega
      subst hj0; rfl)
    (fun i j hij => by
      have hi : i = 2 * j + 1 := by omega
      subst hi; exact (csK3_lead j).1)
    (fun i j hij => by
      have hi : i = 2 * j := by omega
      subst hi; exact (csK3_lead j).2)
    (fun j hj => by omega)
    (fun j hj => by omega)
  let lk0 : ℕ → ℤ := seqConv (leadL3 0) (leadK3 0)
  let lk1 : ℕ → ℤ := fun j => seqConv (leadL3 0) (leadK3 1) j + seqConv (leadL3 1) (leadK3 0) j
  let d0 : ℕ → ℤ := fun j => if j = 0 then -1 else 0
  let d1 : ℕ → ℤ := fun j => if j = 0 then -1 else 0
  have hLK_wt : CS3WtLe (csMul csL3 csK3) 1 := by simpa using CS3WtLe_mul csL3_wtLe csK3_wtLe
  have hD0 : ∀ (i j : ℕ), (i : ℤ) - 2 * (j : ℤ) = 1 → csD ![i, j, 0] = d0 j := by
    intro i j hij
    unfold csD d0
    have hne : (![i, j, 0] : Fin 3 → ℕ) ≠ 0 := by
      intro h; have := congrFun h 0; simp at this; omega
    by_cases hj : j = 0
    · subst hj
      have hi : i = 1 := by omega
      subst hi
      have hs : ∃ c : Fin 3, (![1, 0, 0] : Fin 3 → ℕ) = Pi.single c 1 :=
        ⟨0, by funext c; fin_cases c <;> rfl⟩
      simp [hne, hs]
    · have hns : ¬∃ c : Fin 3, (![i, j, 0] : Fin 3 → ℕ) = Pi.single c 1 := by
        rintro ⟨c, hc⟩
        fin_cases c
        · have := congrFun hc 1; simp at this; exact hj this
        · have := congrFun hc 0; simp at this; omega
        · have := congrFun hc 2; simp at this
      simp [hne, hns, hj]
  have hD1 : ∀ (i j : ℕ), (i : ℤ) - 2 * (j : ℤ) + 1 = 1 → csD ![i, j, 1] = d1 j := by
    intro i j hij
    unfold csD d1
    have hne : (![i, j, 1] : Fin 3 → ℕ) ≠ 0 := by
      intro h; have := congrFun h 2; simp at this
    by_cases hj : j = 0
    · subst hj
      have hi : i = 0 := by omega
      subst hi
      have hs : ∃ c : Fin 3, (![0, 0, 1] : Fin 3 → ℕ) = Pi.single c 1 :=
        ⟨2, by funext c; fin_cases c <;> rfl⟩
      simp [hne, hs]
    · have hns : ¬∃ c : Fin 3, (![i, j, 1] : Fin 3 → ℕ) = Pi.single c 1 := by
        rintro ⟨c, hc⟩
        fin_cases c
        · have := congrFun hc 2; simp at this
        · have := congrFun hc 2; simp at this
        · have := congrFun hc 1; simp at this; exact hj this
      simp [hne, hns, hj]
  have hDLK := csMul_lead_slices csD3_wtLe hLK_wt
    (f0 := d0) (f1 := d1) (g0 := lk0) (g1 := lk1)
    hD0 hD1 (fun _ h => by omega) (fun _ h => by omega)
    (fun i j hij => hLK.1 i j (by omega))
    (fun i j hij => hLK.2 i j (by omega))
    (fun _ h => by omega) (fun _ h => by omega)
  have hsmallF : ∀ j ∈ [0, 1, 2, 3, 4, 5, 6], seqConv (leadL3 0) (leadK3 0) j = seqF3 j := by
    decide
  have hsmallM : ∀ j ∈ [0, 1, 2, 3, 4, 5, 6],
      (seqConv (leadL3 0) (leadK3 1) j + seqConv (leadL3 1) (leadK3 0) j) +
      seqConv (leadL3 0) (leadK3 0) j = seqM3 j := by
    decide
  have hL0b : ∀ k > 2, leadL3 0 k = 0 := fun k hk => by
    match h : k with | 0 | 1 | 2 => omega | _ + 3 => rfl
  have hL1b : ∀ k > 2, leadL3 1 k = 0 := fun k hk => by
    match h : k with | 0 | 1 | 2 => omega | _ + 3 => rfl
  have hK0b : ∀ k > 4, leadK3 0 k = 0 := fun k hk => by
    match h : k with | 0 | 1 | 2 | 3 | 4 => omega | _ + 5 => rfl
  have hK1b : ∀ k > 4, leadK3 1 k = 0 := fun k hk => by
    match h : k with | 0 | 1 | 2 | 3 | 4 => omega | _ + 5 => rfl
  have hpolyF : ∀ j, -(seqConv d0 lk0 j) = seqF3 j := by
    intro j
    have hsimp : seqConv d0 lk0 j = - lk0 j := by
      unfold seqConv d0
      rw [Finset.sum_eq_single 0]
      · simp
      · intro k _ hk; simp [hk]
      · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h
    rw [hsimp, neg_neg]
    by_cases hj : j ≤ 6
    · exact hsmallF j (by simp; omega)
    · have hF0 : seqF3 j = 0 := by unfold seqF3; split_ifs <;> omega
      rw [hF0]
      unfold lk0 seqConv
      apply Finset.sum_eq_zero
      intro k hk
      have hkle : k ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      by_cases hk2 : k ≤ 2
      · simp [hK0b (j - k) (by omega)]
      · simp [hL0b k (by omega)]
  have hpolyM : ∀ j, -(seqConv d0 lk1 j + seqConv d1 lk0 j) = seqM3 j := by
    intro j
    have hsimp1 : seqConv d0 lk1 j = - lk1 j := by
      unfold seqConv d0
      rw [Finset.sum_eq_single 0]
      · simp
      · intro k _ hk; simp [hk]
      · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h
    have hsimp2 : seqConv d1 lk0 j = - lk0 j := by
      unfold seqConv d1
      rw [Finset.sum_eq_single 0]
      · simp
      · intro k _ hk; simp [hk]
      · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h
    rw [hsimp1, hsimp2]
    have hneg : -(-lk1 j + -lk0 j) = lk1 j + lk0 j := by ring
    rw [hneg]
    by_cases hj : j ≤ 6
    · exact hsmallM j (by simp; omega)
    · have hM0 : seqM3 j = 0 := by
        match h : j with | 0 | 1 | 2 | 3 | 4 | 5 | 6 => omega | _ + 7 => rfl
      rw [hM0]
      have h0 : ∀ (a b : ℕ → ℤ), (∀ k > 2, a k = 0) → (∀ k > 4, b k = 0) → seqConv a b j = 0 := by
        intro a b ha hb
        unfold seqConv
        apply Finset.sum_eq_zero
        intro k hk
        have hkle : k ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
        by_cases hk2 : k ≤ 2
        · simp [hb (j - k) (by omega)]
        · simp [ha k (by omega)]
      simp [lk1, lk0, h0 _ _ hL0b hK1b, h0 _ _ hL1b hK0b, h0 _ _ hL0b hK0b]
  constructor
  · intro i j hij
    rw [csZ3_eq]
    have hne : (![i, j, 0] : Fin 3 → ℕ) ≠ 0 := by
      intro h; have := congrFun h 0; simp at this; omega
    simp only [csSub, csOne, hne, ite_false, zero_sub]
    rw [hDLK.1 i j (by omega), hpolyF j]
  · intro i j hij
    rw [csZ3_eq]
    have hne : (![i, j, 1] : Fin 3 → ℕ) ≠ 0 := by
      intro h; have := congrFun h 2; simp at this
    simp only [csSub, csOne, hne, ite_false, zero_sub]
    rw [hDLK.2 i j (by omega), hpolyM j]

theorem seqConv_comm (f g : ℕ → ℤ) (n : ℕ) : seqConv f g n = seqConv g f n := by
  unfold seqConv
  refine Finset.sum_bij (fun i _ => n - i) ?_ ?_ ?_ ?_
  · intro i hi; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega)
  · intro i₁ hi₁ i₂ hi₂ h
    have := Finset.mem_range.mp hi₁; have := Finset.mem_range.mp hi₂; omega
  · intro k hk
    have := Finset.mem_range.mp hk
    exact ⟨n - k, Finset.mem_range.mpr (by omega), by omega⟩
  · intro i hi
    have := Finset.mem_range.mp hi
    rw [Nat.sub_sub_self (by omega), mul_comm]

theorem seqConv_assoc (f g h : ℕ → ℤ) (n : ℕ) :
    seqConv (seqConv f g) h n = seqConv f (seqConv g h) n := by
  unfold seqConv
  let S : Finset (ℕ × ℕ) :=
    (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter fun p => p.1 + p.2 ≤ n
  have hlhs :
      (∑ k ∈ Finset.range (n + 1), (∑ i ∈ Finset.range (k + 1), f i * g (k - i)) * h (n - k)) =
      ∑ p ∈ S, f p.1 * g p.2 * h (n - (p.1 + p.2)) := by
    simp_rw [Finset.sum_mul]
    rw [← Finset.sum_sigma (f := fun x : Σ _ : ℕ, ℕ => f x.2 * g (x.1 - x.2) * h (n - x.1))]
    refine Finset.sum_bij (fun x _ => (x.2, x.1 - x.2)) ?_ ?_ ?_ ?_
    · intro x hx
      rcases Finset.mem_sigma.mp hx with ⟨h1, h2⟩
      have hk := Nat.le_of_lt_succ (Finset.mem_range.mp h1)
      have hi := Nat.le_of_lt_succ (Finset.mem_range.mp h2)
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩,
          by omega⟩
    · intro x₁ hx₁ x₂ hx₂ heq
      rcases Finset.mem_sigma.mp hx₁ with ⟨_, h12⟩
      rcases Finset.mem_sigma.mp hx₂ with ⟨_, h22⟩
      have hi1 := Nat.le_of_lt_succ (Finset.mem_range.mp h12)
      have hi2 := Nat.le_of_lt_succ (Finset.mem_range.mp h22)
      have hf := congrArg Prod.fst heq
      have hs := congrArg Prod.snd heq
      cases x₁ with | mk k₁ i₁ =>
      cases x₂ with | mk k₂ i₂ =>
      simp only at hf hs hi1 hi2
      have hfst : k₁ = k₂ := by omega
      subst hfst; subst hf; rfl
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨_, hsum⟩
      refine ⟨⟨p.1 + p.2, p.1⟩, Finset.mem_sigma.mpr
        ⟨Finset.mem_range.mpr (by dsimp only; omega), Finset.mem_range.mpr (by dsimp only; omega)⟩, ?_⟩
      ext <;> simp
    · intro x hx
      rcases Finset.mem_sigma.mp hx with ⟨_, h2⟩
      have hi := Nat.le_of_lt_succ (Finset.mem_range.mp h2)
      have : x.2 + (x.1 - x.2) = x.1 := by omega
      rw [this]
  have hrhs :
      (∑ i ∈ Finset.range (n + 1), f i * ∑ j ∈ Finset.range (n - i + 1), g j * h (n - i - j)) =
      ∑ p ∈ S, f p.1 * g p.2 * h (n - (p.1 + p.2)) := by
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_sigma (f := fun x : Σ _ : ℕ, ℕ => f x.1 * (g x.2 * h (n - x.1 - x.2)))]
    refine Finset.sum_bij (fun x _ => (x.1, x.2)) ?_ ?_ ?_ ?_
    · intro x hx
      rcases Finset.mem_sigma.mp hx with ⟨h1, h2⟩
      have hi := Nat.le_of_lt_succ (Finset.mem_range.mp h1)
      have hj := Nat.le_of_lt_succ (Finset.mem_range.mp h2)
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩,
          by omega⟩
    · intro x₁ _ x₂ _ heq
      cases x₁; cases x₂; simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩; rfl
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨_, hsum⟩
      exact ⟨⟨p.1, p.2⟩, Finset.mem_sigma.mpr
        ⟨Finset.mem_range.mpr (by dsimp only; omega), Finset.mem_range.mpr (by dsimp only; omega)⟩, rfl⟩
    · intro x _
      rw [← mul_assoc, Nat.sub_sub]
  exact hlhs.trans hrhs.symm

theorem seqConv_one_left (f g : ℕ → ℤ) (n : ℕ) : seqConv (seqPow f 0) g n = g n := by
  unfold seqConv seqPow
  rw [Finset.sum_eq_single 0]
  · simp
  · intro i _ hi; simp [hi]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h

theorem csZ3_pow_lead :
    ∀ r : ℕ, 1 ≤ r →
      (∀ (i j : ℕ), (i : ℤ) - 2 * (j : ℤ) = 2 * (r : ℤ) →
        csPow csZ3 r ![i, j, 0] = seqPow seqF3 r j) ∧
      (∀ (i j : ℕ), (i : ℤ) - 2 * (j : ℤ) + 1 = 2 * (r : ℤ) →
        csPow csZ3 r ![i, j, 1] = (r : ℤ) * seqConv (seqPow seqF3 (r - 1)) seqM3 j) := by
  intro r hr
  induction r with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      simp only [Nat.reduceAdd, Nat.cast_one, mul_one, Nat.sub_self, one_mul]
      have h1 : csPow csZ3 1 = csZ3 := csMul_one csZ3
      rw [h1]
      constructor
      · intro i j hij
        rw [csZ3_lead.1 i j (by omega)]
        change seqF3 j = seqConv seqF3 (seqPow seqF3 0) j
        rw [seqConv_comm, seqConv_one_left]
      · intro i j hij
        rw [csZ3_lead.2 i j (by omega), seqConv_one_left]
    | succ k =>
      have hih := ih (by omega)
      have hstep := csMul_lead_slices csZ3_wtLe (CS3WtLe_pow csZ3_wtLe (k + 1))
        (f0 := seqF3) (f1 := seqM3)
        (g0 := seqPow seqF3 (k + 1))
        (g1 := fun j => ((k + 1 : ℕ) : ℤ) * seqConv (seqPow seqF3 k) seqM3 j)
        csZ3_lead.1 csZ3_lead.2
        (fun _ h => by omega) (fun _ h => by omega)
        (fun i j hij => hih.1 i j (by push_cast at hij ⊢; omega))
        (fun i j hij => by
          have h := hih.2 i j (by push_cast at hij ⊢; omega)
          simpa using h)
        (fun _ h => by push_cast at h; omega)
        (fun _ h => by push_cast at h; omega)
      constructor
      · intro i j hij
        change csMul csZ3 (csPow csZ3 (k + 1)) ![i, j, 0] = seqConv seqF3 (seqPow seqF3 (k + 1)) j
        exact hstep.1 i j (by push_cast at hij ⊢; omega)
      · intro i j hij
        change csMul csZ3 (csPow csZ3 (k + 1)) ![i, j, 1] =
          ((k + 2 : ℕ) : ℤ) * seqConv (seqPow seqF3 (k + 1)) seqM3 j
        rw [hstep.2 i j (by push_cast at hij ⊢; omega)]
        have hconv1 :
            seqConv seqF3 (fun t => ((k + 1 : ℕ) : ℤ) * seqConv (seqPow seqF3 k) seqM3 t) j =
            ((k + 1 : ℕ) : ℤ) * seqConv (seqPow seqF3 (k + 1)) seqM3 j := by
          have hpull :
              seqConv seqF3 (fun t => ((k + 1 : ℕ) : ℤ) * seqConv (seqPow seqF3 k) seqM3 t) j =
              ((k + 1 : ℕ) : ℤ) * seqConv seqF3 (seqConv (seqPow seqF3 k) seqM3) j := by
            unfold seqConv; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro _ _; ring
          rw [hpull, ← seqConv_assoc]
          rfl
        have hconv2 : seqConv seqM3 (seqPow seqF3 (k + 1)) j =
            seqConv (seqPow seqF3 (k + 1)) seqM3 j := seqConv_comm _ _ _
        rw [hconv1, hconv2]
        push_cast; ring

theorem seqPow_seqF3_support (r j : ℕ) (h : seqPow seqF3 r j ≠ 0) :
    3 ∣ j ∧ j ≤ 3 * r := by
  induction r generalizing j with
  | zero =>
    unfold seqPow at h
    have hj : j = 0 := by by_contra hne; simp [hne] at h
    subst hj; exact ⟨dvd_zero 3, le_rfl⟩
  | succ r ih =>
    unfold seqPow seqConv at h
    have hex : ∃ i ∈ Finset.range (j + 1), seqF3 i * seqPow seqF3 r (j - i) ≠ 0 := by
      by_contra hall; push Not at hall
      exact h (Finset.sum_eq_zero fun i hi => hall i hi)
    rcases hex with ⟨i, hi, hne⟩
    have hij : i ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have h1 := left_ne_zero_of_mul hne
    have h2 := ih (j - i) (right_ne_zero_of_mul hne)
    unfold seqF3 at h1
    have hi03 : i = 0 ∨ i = 3 := by by_contra hno; simp [hno] at h1
    rcases hi03 with rfl | rfl
    · simpa using ⟨h2.1, by omega⟩
    · refine ⟨?_, by omega⟩
      have hd : 3 ∣ 3 + (j - 3) := dvd_add dvd_rfl h2.1
      rwa [Nat.add_sub_of_le hij] at hd

theorem seqPow_seqF3_top (r : ℕ) : seqPow seqF3 r (3 * r) = 1 := by
  induction r with
  | zero => simp [seqPow]
  | succ r ih =>
    unfold seqPow seqConv
    rw [Finset.sum_eq_single 3]
    · have hsub : 3 * (r + 1) - 3 = 3 * r := by omega
      rw [hsub, ih]
      simp [seqF3]
    · intro i hi hne3
      by_cases h0 : i = 0
      · subst h0
        have hgt : ¬(3 * (r + 1) ≤ 3 * r) := by omega
        have hzero : seqPow seqF3 r (3 * (r + 1)) = 0 := by
          by_contra hnz; exact hgt (seqPow_seqF3_support r _ hnz).2
        simp [hzero]
      · have hF0 : seqF3 i = 0 := by unfold seqF3; simp [h0, hne3]
        simp [hF0]
    · intro h
      exact absurd (Finset.mem_range.mpr (by omega)) h

theorem seqConv_seqF3_seqM3_top {r : ℕ} (hr : 1 ≤ r) :
    seqConv (seqPow seqF3 (r - 1)) seqM3 (3 * r) = 0 := by
  unfold seqConv
  apply Finset.sum_eq_zero
  intro i hi
  by_cases h1 : seqPow seqF3 (r - 1) i = 0
  · simp [h1]
  · have hsup := seqPow_seqF3_support (r - 1) i h1
    have hd : 3 ∣ (3 * r - i) := by
      rcases hsup.1 with ⟨m, rfl⟩
      refine ⟨r - m, ?_⟩
      omega
    have hpos : 3 ≤ 3 * r - i := by omega
    have hM0 : seqM3 (3 * r - i) = 0 := by
      rcases hd with ⟨q, hq⟩
      rw [hq]
      cases q with
      | zero => omega
      | succ q' =>
        cases q' with
        | zero => rfl
        | succ q'' =>
          have hge6 : 6 ≤ 3 * (q'' + 2) := by omega
          match h : 3 * (q'' + 2) with
          | 0 | 1 | 2 | 3 | 4 | 5 => omega
          | _ + 6 => rfl
    simp [hM0]

/-- Section 9 main theorem: `[a^(8r-2) b^(3r) z] B_r(Z) = -1` for every `r ≥ 1`. -/
theorem treeExcess_Z3_pow_exact_deficit {r : ℕ} (hr : 1 ≤ r) :
    treeExcess (codePowFinset Z3_finset r) ![8 * r - 2, 3 * r, 1] = -1 := by
  let B := treeExcess (codePowFinset Z3_finset r)
  have hB_wt : CS3WtLe B (2 * (r : ℤ) - 1) := treeExcess_Z3_pow_wtLe hr
  have hDB : csMul csD B = csSub csOne (csPow csZ3 r) := by
    rw [csD_mul_treeExcess, csHist_codePowFinset Z3_finset Z3_isCode r]; rfl
  have hcsD_eval_wt : ∀ (v : Fin 3 → ℕ), wt3 v = 2 * (r : ℤ) →
      csMul csD B v =
        -(if 1 ≤ v 0 then B ![v 0 - 1, v 1, v 2] else 0) -
        (if 1 ≤ v 2 then B ![v 0, v 1, v 2 - 1] else 0) := by
    intro v hv
    unfold csMul
    have hzero_other : ∀ u ∈ boxFinset v,
        u ≠ Pi.single (0 : Fin 3) 1 → u ≠ Pi.single (2 : Fin 3) 1 →
        csD u * B (fun c => v c - u c) = 0 := by
      intro u hu hne0 hne2
      have hle := mem_boxFinset.mp hu
      have hwt_sub := wt3_sub hle
      by_cases hD0 : csD u = 0
      · simp [hD0]
      · have hwt_u : wt3 u ≤ 0 := by
          unfold csD at hD0
          by_cases hu0 : u = 0
          · subst hu0; unfold wt3; simp
          · have hs : ∃ c : Fin 3, u = Pi.single c 1 := by
              by_contra h; simp [hu0, h] at hD0
            rcases hs with ⟨c, rfl⟩
            fin_cases c
            · exact absurd rfl hne0
            · unfold wt3; simp
            · exact absurd rfl hne2
        have hgt : 2 * (r : ℤ) - 1 < wt3 (fun c => v c - u c) := by omega
        simp [hB_wt _ hgt]
    let e0 : Fin 3 → ℕ := Pi.single 0 1
    let e2 : Fin 3 → ℕ := Pi.single 2 1
    have he02 : e0 ≠ e2 := by
      intro h; have := congrFun h 0; simp [e0, e2] at this
    have hDe0 : csD e0 = -1 := by
      have hne : e0 ≠ 0 := by intro h; have := congrFun h 0; simp [e0] at this
      simp [csD, hne, show ∃ c : Fin 3, e0 = Pi.single c 1 from ⟨0, rfl⟩]
    have hDe2 : csD e2 = -1 := by
      have hne : e2 ≠ 0 := by intro h; have := congrFun h 2; simp [e2] at this
      simp [csD, hne, show ∃ c : Fin 3, e2 = Pi.single c 1 from ⟨2, rfl⟩]
    have hsum_pair :
        (∑ u ∈ boxFinset v, csD u * B (fun c => v c - u c)) =
        (if e0 ∈ boxFinset v then csD e0 * B (fun c => v c - e0 c) else 0) +
        (if e2 ∈ boxFinset v then csD e2 * B (fun c => v c - e2 c) else 0) := by
      have hfilt :
          (∑ u ∈ boxFinset v, csD u * B (fun c => v c - u c)) =
          ∑ u ∈ (boxFinset v).filter (fun u => u = e0 ∨ u = e2), csD u * B (fun c => v c - u c) := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro u hu
        by_cases h : u = e0 ∨ u = e2
        · simp [h]
        · push Not at h; simp [h.1, h.2, hzero_other u hu h.1 h.2]
      rw [hfilt]
      by_cases h0 : e0 ∈ boxFinset v <;> by_cases h2 : e2 ∈ boxFinset v
      · have heq : (boxFinset v).filter (fun u => u = e0 ∨ u = e2) = {e0, e2} := by
          ext u; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨by rcases h with rfl | rfl <;> assumption, h⟩⟩
        rw [heq, Finset.sum_pair he02]; simp [h0, h2]
      · have heq : (boxFinset v).filter (fun u => u = e0 ∨ u = e2) = {e0} := by
          ext u; simp only [Finset.mem_filter, Finset.mem_singleton]
          exact ⟨fun ⟨hb, h⟩ => h.resolve_right (fun hu => h2 (hu ▸ hb)),
                 fun h => ⟨h ▸ h0, Or.inl h⟩⟩
        rw [heq, Finset.sum_singleton]; simp [h0, h2]
      · have heq : (boxFinset v).filter (fun u => u = e0 ∨ u = e2) = {e2} := by
          ext u; simp only [Finset.mem_filter, Finset.mem_singleton]
          exact ⟨fun ⟨hb, h⟩ => h.resolve_left (fun hu => h0 (hu ▸ hb)),
                 fun h => ⟨h ▸ h2, Or.inr h⟩⟩
        rw [heq, Finset.sum_singleton]; simp [h0, h2]
      · have heq : (boxFinset v).filter (fun u => u = e0 ∨ u = e2) = ∅ := by
          ext u; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
          rintro ⟨hb, rfl | rfl⟩ <;> contradiction
        rw [heq, Finset.sum_empty]; simp [h0, h2]
    rw [hsum_pair, hDe0, hDe2]
    have h0iff : e0 ∈ boxFinset v ↔ 1 ≤ v 0 := by
      rw [mem_boxFinset]
      exact ⟨fun h => by simpa [e0] using h 0,
             fun h c => by fin_cases c <;> simp [e0, h]⟩
    have h2iff : e2 ∈ boxFinset v ↔ 1 ≤ v 2 := by
      rw [mem_boxFinset]
      exact ⟨fun h => by simpa [e2] using h 2,
             fun h c => by fin_cases c <;> simp [e2, h]⟩
    have hsub0 : (fun c => v c - e0 c) = ![v 0 - 1, v 1, v 2] := by
      funext c; fin_cases c <;> simp [e0]
    have hsub2 : (fun c => v c - e2 c) = ![v 0, v 1, v 2 - 1] := by
      funext c; fin_cases c <;> simp [e2]
    simp only [h0iff, h2iff, hsub0, hsub2]
    split_ifs <;> ring
  have hAt0 : B ![8 * r - 1, 3 * r, 0] = 1 := by
    have h1 := congrFun hDB ![8 * r, 3 * r, 0]
    have h2 := hcsD_eval_wt ![8 * r, 3 * r, 0] (by unfold wt3; simp; omega)
    rw [h2] at h1
    have hne : (![8 * r, 3 * r, 0] : Fin 3 → ℕ) ≠ 0 := by
      intro h; have := congrFun h 0; simp at this; omega
    have hlead := (csZ3_pow_lead r hr).1 (8 * r) (3 * r) (by omega)
    rw [seqPow_seqF3_top r] at hlead
    simp only [csSub, csOne, hne, ite_false, zero_sub, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, show 1 ≤ 8 * r by omega, ite_true, show ¬(1 ≤ (0 : ℕ)) by omega,
      sub_zero] at h1
    rw [hlead] at h1
    omega
  have hAt1 : B ![8 * r - 2, 3 * r, 1] + B ![8 * r - 1, 3 * r, 0] = 0 := by
    have h1 := congrFun hDB ![8 * r - 1, 3 * r, 1]
    have h2 := hcsD_eval_wt ![8 * r - 1, 3 * r, 1] (by unfold wt3; simp; omega)
    rw [h2] at h1
    have hne : (![8 * r - 1, 3 * r, 1] : Fin 3 → ℕ) ≠ 0 := by
      intro h; have := congrFun h 2; simp at this
    have hlead := (csZ3_pow_lead r hr).2 (8 * r - 1) (3 * r) (by omega)
    rw [seqConv_seqF3_seqM3_top hr, mul_zero] at hlead
    have hsub1 : (8 * r - 1) - 1 = 8 * r - 2 := by omega
    simp only [csSub, csOne, hne, ite_false, zero_sub, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, show 1 ≤ 8 * r - 1 by omega, ite_true, le_rfl, Nat.sub_self, hsub1] at h1
    rw [hlead] at h1
    omega
  change B ![8 * r - 2, 3 * r, 1] = -1
  omega

theorem Z3_pow_not_commutatively_prefix {r : ℕ} (hr : 1 ≤ r) :
    ¬ IsCommutativelyPrefix (codePow (Z3_finset : Set (List (Fin 3))) r) := by
  intro hcp
  rw [← codePowFinset_coe] at hcp
  have hne : ∀ w ∈ codePowFinset Z3_finset r, w ≠ [] := by
    intro w hw
    rw [← Finset.mem_coe, codePowFinset_coe] at hw
    rcases hw with ⟨l, hlen, hl, rfl⟩
    cases l with
    | nil => simp at hlen; omega
    | cons u t =>
      simp only [List.flatten_cons, ne_eq, List.append_eq_nil_iff, not_and]
      intro hu; exact absurd hu (Z3_ne_nil u (hl u (by simp)))
  have hnonneg := (prefix_tree_criterion (codePowFinset Z3_finset r) hne).mp hcp
    ![8 * r - 2, 3 * r, 1]
  rw [treeExcess_Z3_pow_exact_deficit hr] at hnonneg
  omega

/-- Headline Sections 8–9 theorem for the 4,213-word complete ternary witness `Z`. -/
theorem theorem_3_complete_ternary_properties_proof :
    ∃ Z : Finset (List (Fin 3)),
      IsCompleteCode (Z : Set (List (Fin 3))) ∧
      IsMaximalCode (Z : Set (List (Fin 3))) ∧
      Z.card = 4213 ∧
      (∀ w ∈ Z, w.length ≤ 32) ∧
      (∃ w ∈ Z, w.length = 32) ∧
      (∑ w ∈ Z, 3 ^ (32 - w.length) = 3 ^ 32) ∧
      [2, 2] ∈ Z ∧
      (∀ r : ℕ, 1 ≤ r →
        treeExcess (codePowFinset Z r) ![8 * r - 2, 3 * r, 1] = -1) ∧
      (∀ r : ℕ, 1 ≤ r → ¬ IsCommutativelyPrefix (codePow (Z : Set (List (Fin 3))) r)) :=
  ⟨Z3_finset, Z3_isComplete, Z3_isMaximal, Z3_card, Z3_length_le, Z3_has_length_32,
    Z3_kraft_eq, Z3_mem_zz, fun _ hr => treeExcess_Z3_pow_exact_deficit hr,
    fun _ hr => Z3_pow_not_commutatively_prefix hr⟩

end CommutativePrefixPowers
