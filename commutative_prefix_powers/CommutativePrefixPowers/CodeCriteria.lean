module

public import CommutativePrefixPowers.Defs
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic

@[expose] public section

set_option autoImplicit false

/-!
# General code-theoretic criteria

This module proves four general, alphabet-polymorphic criteria used across the report:
1. Noncommutative formal word series (`WordSeries α := List α → ℤ`), `starCount` for
   factorization counting, left-cancellation for unit-constant series, and unique-splitting
   criteria from bounded product series (Section 4).
2. Soundness of the Sardinas–Patterson remainder closure certificate (Section 7).
3. Unbordered-word code extensions (Section 4) and the implication
   `IsMaximalCode X → IsCompleteCode X` over alphabets with at least two letters.
4. The Kraft–McMillan inequality for finite codes and the deduction
   `Kraft sum = 1 → IsMaximalCode X` (Section 7).
-/

namespace CommutativePrefixPowers

/-! ### 1. Noncommutative formal word series -/

abbrev WordSeries (α : Type*) := List α → ℤ

def wsOne {α : Type*} : WordSeries α :=
  fun w => if w = [] then 1 else 0

def wsMul {α : Type*} (F G : WordSeries α) : WordSeries α :=
  fun w => ∑ i : Fin (w.length + 1), F (w.take i) * G (w.drop i)

def wsAdd {α : Type*} (F G : WordSeries α) : WordSeries α :=
  fun w => F w + G w

def wsSub {α : Type*} (F G : WordSeries α) : WordSeries α :=
  fun w => F w - G w

def wsInd {α : Type*} [DecidableEq α] (A : Finset (List α)) : WordSeries α :=
  fun w => if w ∈ A then 1 else 0

theorem wsOne_mul {α : Type*} (F : WordSeries α) : wsMul wsOne F = F := by
  funext w
  unfold wsMul wsOne
  rw [Finset.sum_eq_single (0 : Fin (w.length + 1))]
  · simp
  · intro i _ hi
    have hne : w.take i ≠ [] := by
      intro h
      have hlen : (w.take i).length = 0 := by rw [h]; rfl
      rw [List.length_take] at hlen
      have hi_le : i.1 ≤ w.length := Nat.le_of_lt_succ i.2
      have hi0 : i.1 = 0 := by omega
      exact hi (Fin.ext hi0)
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem wsMul_one {α : Type*} (F : WordSeries α) : wsMul F wsOne = F := by
  funext w
  unfold wsMul wsOne
  rw [Finset.sum_eq_single (Fin.last w.length)]
  · simp
  · intro i _ hi
    have hne : w.drop i ≠ [] := by
      intro h
      have hlen : (w.drop i).length = 0 := by rw [h]; rfl
      rw [List.length_drop] at hlen
      have hi_le : i.1 ≤ w.length := Nat.le_of_lt_succ i.2
      have hilast : i.1 = w.length := by omega
      exact hi (Fin.ext (by simpa [Fin.last] using hilast))
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem wsMul_add {α : Type*} (F G H : WordSeries α) :
    wsMul F (wsAdd G H) = wsAdd (wsMul F G) (wsMul F H) := by
  funext w
  simp only [wsMul, wsAdd, mul_add, Finset.sum_add_distrib]

theorem wsAdd_mul {α : Type*} (F G H : WordSeries α) :
    wsMul (wsAdd F G) H = wsAdd (wsMul F H) (wsMul G H) := by
  funext w
  simp only [wsMul, wsAdd, add_mul, Finset.sum_add_distrib]

theorem wsMul_sub {α : Type*} (F G H : WordSeries α) :
    wsMul F (wsSub G H) = wsSub (wsMul F G) (wsMul F H) := by
  funext w
  simp only [wsMul, wsSub, mul_sub, Finset.sum_sub_distrib]

theorem wsSub_mul {α : Type*} (F G H : WordSeries α) :
    wsMul (wsSub F G) H = wsSub (wsMul F H) (wsMul G H) := by
  funext w
  simp only [wsMul, wsSub, sub_mul, Finset.sum_sub_distrib]

private theorem list_drop_take_eq_take_drop {α : Type*} (w : List α) {i k : ℕ} :
    (w.take k).drop i = (w.drop i).take (k - i) := by
  rw [List.drop_take]

theorem wsMul_assoc {α : Type*} (F G H : WordSeries α) :
    wsMul (wsMul F G) H = wsMul F (wsMul G H) := by
  funext w
  unfold wsMul
  let n := w.length
  let S : Finset (ℕ × ℕ) :=
    (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter fun p => p.1 ≤ p.2
  have hlhs :
      (∑ k : Fin (n + 1), (∑ i : Fin ((w.take k).length + 1),
          F ((w.take k).take i) * G ((w.take k).drop i)) * H (w.drop k)) =
      ∑ p ∈ S, F (w.take p.1) * G ((w.drop p.1).take (p.2 - p.1)) * H (w.drop p.2) := by
    simp_rw [Finset.sum_mul]
    rw [← Finset.sum_sigma (f := fun x : Σ k : Fin (n + 1), Fin ((w.take k).length + 1) =>
      F ((w.take x.1).take x.2) * G ((w.take x.1).drop x.2) * H (w.drop x.1))]
    refine Finset.sum_bij (fun x _ => (x.2.1, x.1.1)) ?_ ?_ ?_ ?_
    · intro x _
      have hk : x.1.1 ≤ n := Nat.le_of_lt_succ x.1.2
      have hlen_tk : (w.take x.1.1).length = x.1.1 := by rw [List.length_take, Nat.min_eq_left hk]
      have hi : x.2.1 ≤ x.1.1 := by
        have h' := Nat.le_of_lt_succ x.2.2
        omega
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩,
         hi⟩
    · intro x₁ _ x₂ _ h
      have h2 : x₁.2.1 = x₂.2.1 := congrArg Prod.fst h
      have h1 : x₁.1.1 = x₂.1.1 := congrArg Prod.snd h
      cases x₁ with | mk k₁ i₁ =>
      cases x₂ with | mk k₂ i₂ =>
      have hk : k₁ = k₂ := Fin.ext h1
      subst hk
      have hi : i₁ = i₂ := Fin.ext h2
      subst hi
      rfl
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hprod, hle⟩
      rcases Finset.mem_product.mp hprod with ⟨hp1, hp2⟩
      have hk : p.2 ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hp2)
      have hi : p.1 < (w.take p.2).length + 1 := by
        rw [List.length_take, Nat.min_eq_left hk]; omega
      exact ⟨⟨⟨p.2, Finset.mem_range.mp hp2⟩, ⟨p.1, hi⟩⟩,
        Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, rfl⟩
    · intro x _
      have hk : x.1.1 ≤ n := Nat.le_of_lt_succ x.1.2
      have hlen_tk : (w.take x.1.1).length = x.1.1 := by rw [List.length_take, Nat.min_eq_left hk]
      have hi : x.2.1 ≤ x.1.1 := by
        have h' := Nat.le_of_lt_succ x.2.2
        omega
      rw [List.take_take, Nat.min_eq_left hi, list_drop_take_eq_take_drop w]
  have hrhs :
      (∑ i : Fin (n + 1), F (w.take i) * ∑ j : Fin ((w.drop i).length + 1),
          G ((w.drop i).take j) * H ((w.drop i).drop j)) =
      ∑ p ∈ S, F (w.take p.1) * G ((w.drop p.1).take (p.2 - p.1)) * H (w.drop p.2) := by
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_sigma (f := fun x : Σ i : Fin (n + 1), Fin ((w.drop i).length + 1) =>
      F (w.take x.1) * (G ((w.drop x.1).take x.2) * H ((w.drop x.1).drop x.2)))]
    refine Finset.sum_bij (fun x _ => (x.1.1, x.1.1 + x.2.1)) ?_ ?_ ?_ ?_
    · intro x _
      have hi : x.1.1 ≤ n := Nat.le_of_lt_succ x.1.2
      have hlen_dr : (w.drop x.1.1).length = n - x.1.1 := List.length_drop
      have hj : x.2.1 ≤ n - x.1.1 := by
        have h' := Nat.le_of_lt_succ x.2.2
        omega
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩,
         Nat.le_add_right _ _⟩
    · intro x₁ _ x₂ _ h
      have h1 : x₁.1.1 = x₂.1.1 := congrArg Prod.fst h
      have h2 : x₁.1.1 + x₁.2.1 = x₂.1.1 + x₂.2.1 := congrArg Prod.snd h
      cases x₁ with | mk i₁ j₁ =>
      cases x₂ with | mk i₂ j₂ =>
      have hi : i₁ = i₂ := Fin.ext h1
      subst hi
      have hj : j₁ = j₂ := Fin.ext (by dsimp at h2; omega)
      subst hj
      rfl
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hprod, hle⟩
      rcases Finset.mem_product.mp hprod with ⟨hp1, hp2⟩
      have hp1' : p.1 ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hp1)
      have hp2' : p.2 ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hp2)
      have hj : p.2 - p.1 < (w.drop p.1).length + 1 := by
        rw [List.length_drop]; omega
      refine ⟨⟨⟨p.1, Finset.mem_range.mp hp1⟩, ⟨p.2 - p.1, hj⟩⟩,
        Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, ?_⟩
      ext
      · rfl
      · dsimp; omega
    · intro x _
      have hsub : x.1.1 + x.2.1 - x.1.1 = x.2.1 := Nat.add_sub_cancel_left _ _
      rw [hsub, List.drop_drop, mul_assoc]
  exact hlhs.trans hrhs.symm

theorem wsMul_left_cancel_of_const_one {α : Type*} {P F G : WordSeries α}
    (hP : P [] = 1) (hEq : wsMul P F = wsMul P G) : F = G := by
  funext w
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | ind n ih =>
    have hAt := congrFun hEq w
    unfold wsMul at hAt
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at hAt
    simp only [Fin.val_zero, List.take_zero, List.drop_zero, hP, one_mul] at hAt
    have htail :
        (∑ i : Fin w.length, P (w.take i.succ) * F (w.drop i.succ)) =
        (∑ i : Fin w.length, P (w.take i.succ) * G (w.drop i.succ)) := by
      apply Finset.sum_congr rfl
      intro i _
      have hlt : (w.drop i.succ).length < n := by
        rw [List.length_drop]
        have hi : i.succ.1 = i.1 + 1 := rfl
        omega
      rw [ih _ hlt (w.drop i.succ) rfl]
    omega

/-- Number of factorizations of `w` into words of `C`, defined by length recursion. -/
def starCount {α : Type*} [DecidableEq α] (C : Finset (List α))
    (hne : ∀ w ∈ C, w ≠ []) (w : List α) : ℕ :=
  if _h : w = [] then 1
  else ∑ u ∈ C.attach,
    if _ : u.1 <+: w then
      starCount C hne (w.drop u.1.length)
    else 0
termination_by w.length
decreasing_by
  have h1 := List.length_pos_of_ne_nil ‹w ≠ []›
  have h2 := List.length_pos_of_ne_nil (hne u.1 u.2)
  simp only [List.length_drop]
  omega

theorem starCount_nil {α : Type*} [DecidableEq α] (C : Finset (List α))
    (hne : ∀ w ∈ C, w ≠ []) : starCount C hne [] = 1 := by
  rw [starCount]; simp

theorem starCount_ne_nil {α : Type*} [DecidableEq α] (C : Finset (List α))
    (hne : ∀ w ∈ C, w ≠ []) {w : List α} (hw : w ≠ []) :
    starCount C hne w =
      ∑ u ∈ C, if u <+: w then starCount C hne (w.drop u.length) else 0 := by
  conv_lhs => rw [starCount]
  simp only [hw, dite_false]
  rw [← Finset.sum_attach C (fun u => if u <+: w then starCount C hne (w.drop u.length) else 0)]
  apply Finset.sum_congr rfl
  intro u _
  split_ifs <;> rfl

theorem starCount_pos_of_factorization {α : Type*} [DecidableEq α]
    (C : Finset (List α)) (hne : ∀ w ∈ C, w ≠ []) :
    ∀ l : List (List α), (∀ u ∈ l, u ∈ C) → 1 ≤ starCount C hne l.flatten
  | [], _ => by simp [starCount_nil]
  | u :: t, hl => by
    have hu : u ∈ C := hl u (by simp)
    have hune : u ≠ [] := hne u hu
    have hflne : (u :: t).flatten ≠ [] := by
      simp only [List.flatten_cons, ne_eq, List.append_eq_nil_iff, not_and]
      intro h; exact absurd h hune
    rw [starCount_ne_nil C hne hflne]
    have hih : 1 ≤ starCount C hne t.flatten :=
      starCount_pos_of_factorization C hne t (fun x hx => hl x (by simp [hx]))
    have hle := Finset.single_le_sum (f := fun x =>
        if x <+: (u :: t).flatten then starCount C hne ((u :: t).flatten.drop x.length) else 0)
      (fun _ _ => Nat.zero_le _) hu
    have hpref : u <+: (u :: t).flatten := ⟨t.flatten, rfl⟩
    have hdrop : (u :: t).flatten.drop u.length = t.flatten := by
      simp only [List.flatten_cons, List.drop_left]
    rw [ite_eq_left_iff.mpr (fun h => absurd hpref h), hdrop] at hle
    exact le_trans hih hle

theorem one_sub_ind_mul_starCount {α : Type*} [DecidableEq α]
    (C : Finset (List α)) (hne : ∀ w ∈ C, w ≠ []) :
    wsMul (wsSub wsOne (wsInd C)) (fun w => (starCount C hne w : ℤ)) = wsOne := by
  funext w
  unfold wsMul wsSub wsOne wsInd
  have hnilC : [] ∉ C := fun h => hne [] h rfl
  by_cases hw : w = []
  · subst hw
    simp [starCount_nil, hnilC]
  · simp only [hw, ite_false]
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, List.take_zero, List.drop_zero, ite_true, hnilC, ite_false,
      sub_zero, one_mul]
    have htail :
        (∑ i : Fin w.length,
          ((if w.take i.succ = [] then (1 : ℤ) else 0) - if w.take i.succ ∈ C then 1 else 0) *
            (starCount C hne (w.drop i.succ) : ℤ)) =
        -(starCount C hne w : ℤ) := by
      rw [starCount_ne_nil C hne hw, Nat.cast_sum, ← Finset.sum_neg_distrib]
      have hfilter :
          (∑ u ∈ C, -(↑(if u <+: w then starCount C hne (w.drop u.length) else 0) : ℤ)) =
          ∑ u ∈ C.filter (fun u => u <+: w), -(starCount C hne (w.drop u.length) : ℤ) := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro u _
        split_ifs <;> simp
      rw [hfilter]
      have hfilter2 :
          (∑ i : Fin w.length,
            ((if w.take i.succ = [] then (1 : ℤ) else 0) - if w.take i.succ ∈ C then 1 else 0) *
              (starCount C hne (w.drop i.succ) : ℤ)) =
          ∑ i ∈ (Finset.univ : Finset (Fin w.length)).filter (fun i => w.take i.succ ∈ C),
            -(starCount C hne (w.drop i.succ) : ℤ) := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro i _
        have hne_take : w.take i.succ ≠ [] := by
          intro h0
          have hlen : (w.take i.succ).length = 0 := by rw [h0]; rfl
          rw [List.length_take] at hlen
          have hi : i.succ.1 ≤ w.length := i.2
          have hpos : 0 < i.succ.1 := Nat.succ_pos i.1
          omega
        simp only [hne_take, ite_false, zero_sub]
        split_ifs <;> ring
      rw [hfilter2]
      refine Finset.sum_bij (fun i _ => w.take i.succ) ?_ ?_ ?_ ?_
      · intro i hi
        have hmem := (Finset.mem_filter.mp hi).2
        exact Finset.mem_filter.mpr ⟨hmem, List.take_prefix _ _⟩
      · intro i₁ _ i₂ _ h
        have hlen := congrArg List.length h
        rw [List.length_take, List.length_take] at hlen
        have h1 : i₁.succ.1 ≤ w.length := i₁.2
        have h2 : i₂.succ.1 ≤ w.length := i₂.2
        rw [Nat.min_eq_left h1, Nat.min_eq_left h2] at hlen
        exact Fin.ext (Nat.succ.inj hlen)
      · intro u hu
        rcases Finset.mem_filter.mp hu with ⟨huC, hpref⟩
        have hpos : 0 < u.length := List.length_pos_of_ne_nil (hne u huC)
        have hle : u.length ≤ w.length := hpref.length_le
        let idx : Fin w.length := ⟨u.length - 1, by omega⟩
        have htake : w.take idx.succ = u := by
          have hval : (idx.succ : ℕ) = u.length := by simp [idx]; omega
          rw [hval]
          obtain ⟨s, rfl⟩ := hpref
          exact List.take_left
        refine ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, htake⟩
        rw [htake]; exact huC
      · intro i _
        have hle : i.succ.1 ≤ w.length := i.2
        have hlen : (w.take i.succ).length = i.succ.1 := by
          rw [List.length_take, Nat.min_eq_left hle]
        rw [hlen]
    rw [htail, add_neg_cancel]

/-- Binary `D = 1 - a - b` as a noncommutative word series on `Fin 2`. -/
def binD : WordSeries (Fin 2) :=
  fun w => if w = [] then 1 else if w = [0] ∨ w = [1] then -1 else 0

/-- The all-words series `B* = ∑_{w ∈ {a, b}*} w` on `Fin 2`. -/
def binAll : WordSeries (Fin 2) :=
  fun _ => 1

theorem binAll_mul_binD : wsMul binAll binD = wsOne := by
  funext w
  unfold wsMul binAll binD wsOne
  cases w with
  | nil => simp
  | cons a t =>
    simp only [List.length_cons]
    have hne_cons : a :: t ≠ [] := List.cons_ne_nil a t
    simp only [hne_cons, ite_false]
    have hsum :
        (∑ i : Fin (t.length + 1 + 1),
          (1 : ℤ) * (if (a :: t).drop i = [] then 1
            else if (a :: t).drop i = [0] ∨ (a :: t).drop i = [1] then -1 else 0)) =
        (∑ i ∈ ({Fin.last (t.length + 1), ⟨t.length, by omega⟩} : Finset (Fin (t.length + 2))),
          (1 : ℤ) * (if (a :: t).drop i = [] then 1
            else if (a :: t).drop i = [0] ∨ (a :: t).drop i = [1] then -1 else 0)) := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hi
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      have hlen : ((a :: t).drop i).length ≥ 2 := by
        rw [List.length_drop, List.length_cons]
        have hi1 : i.1 ≠ t.length + 1 := fun h => hi.1 (Fin.ext h)
        have hi2 : i.1 ≠ t.length := fun h => hi.2 (Fin.ext h)
        omega
      have hne0 : (a :: t).drop i ≠ [] := by intro h; rw [h] at hlen; simp at hlen
      have hne1 : (a :: t).drop i ≠ [0] := by intro h; rw [h] at hlen; simp at hlen
      have hne2 : (a :: t).drop i ≠ [1] := by intro h; rw [h] at hlen; simp at hlen
      simp [hne0, hne1, hne2]
    rw [hsum, Finset.sum_pair (by intro h; have := congrArg Fin.val h; simp at this)]
    have hpen_len : ((a :: t).drop t.length).length = 1 := by
      rw [List.length_drop, List.length_cons]; omega
    rcases List.length_eq_one_iff.mp hpen_len with ⟨c, hc⟩
    have hc01 : c = 0 ∨ c = 1 := by fin_cases c <;> simp
    have hpen : (a :: t).drop t.length = [0] ∨ (a :: t).drop t.length = [1] := by
      rcases hc01 with rfl | rfl
      · left; exact hc
      · right; exact hc
    have hpen_ne : (a :: t).drop t.length ≠ [] := by rw [hc]; simp
    simp [hpen_ne, hpen]

/-- Algebraic inversion identity: if `1 - C = P * D * Q` with `P [] = 1`, then
`D * Q * C* * P = 1` and `Q * C* * P = B*`. -/
theorem binary_factorization_identities
    (C : Finset (List (Fin 2))) (hne : ∀ w ∈ C, w ≠ [])
    (P Q : WordSeries (Fin 2)) (hP0 : P [] = 1)
    (hfac : wsSub wsOne (wsInd C) = wsMul P (wsMul binD Q)) :
    wsMul (wsMul binD Q) (wsMul (fun w => (starCount C hne w : ℤ)) P) = wsOne ∧
    wsMul Q (wsMul (fun w => (starCount C hne w : ℤ)) P) = binAll := by
  let Cs : WordSeries (Fin 2) := fun w => (starCount C hne w : ℤ)
  have h1 : wsMul (wsSub wsOne (wsInd C)) Cs = wsOne := one_sub_ind_mul_starCount C hne
  have h2 : wsMul P (wsMul (wsMul binD Q) (wsMul Cs P)) = wsMul P wsOne := by
    rw [wsMul_one]
    calc wsMul P (wsMul (wsMul binD Q) (wsMul Cs P))
        = wsMul (wsMul (wsMul P (wsMul binD Q)) Cs) P := by simp only [wsMul_assoc]
      _ = wsMul (wsMul (wsSub wsOne (wsInd C)) Cs) P := by rw [← hfac]
      _ = wsMul wsOne P := by rw [h1]
      _ = P := wsOne_mul P
  have hDQ : wsMul (wsMul binD Q) (wsMul Cs P) = wsOne :=
    wsMul_left_cancel_of_const_one hP0 h2
  have hQ : wsMul Q (wsMul Cs P) = binAll := by
    calc wsMul Q (wsMul Cs P)
        = wsMul wsOne (wsMul Q (wsMul Cs P)) := (wsOne_mul _).symm
      _ = wsMul (wsMul binAll binD) (wsMul Q (wsMul Cs P)) := by rw [binAll_mul_binD]
      _ = wsMul binAll (wsMul (wsMul binD Q) (wsMul Cs P)) := by simp only [wsMul_assoc]
      _ = wsMul binAll wsOne := by rw [hDQ]
      _ = binAll := wsMul_one binAll
  exact ⟨hDQ, hQ⟩

/-- If `starCount C w ≤ 1` for every `w`, then `C` is a code. -/
theorem isCode_of_starCount_le_one {α : Type*} [DecidableEq α]
    (C : Finset (List α)) (hne : ∀ w ∈ C, w ≠ [])
    (hle : ∀ w : List α, starCount C hne w ≤ 1) :
    IsCode (C : Set (List α)) := by
  refine ⟨fun w hw => hne w hw, ?_⟩
  intro l₁
  induction l₁ with
  | nil =>
    intro l₂ _ hl₂ hflat
    cases l₂ with
    | nil => rfl
    | cons u t =>
      simp only [List.flatten_nil, List.flatten_cons, List.nil_eq, List.append_eq_nil_iff] at hflat
      exact absurd hflat.1 (hne u (hl₂ u (by simp)))
  | cons u₁ t₁ ih =>
    intro l₂ hl₁ hl₂ hflat
    cases l₂ with
    | nil =>
      simp only [List.flatten_cons, List.flatten_nil, List.append_eq_nil_iff] at hflat
      exact absurd hflat.1 (hne u₁ (hl₁ u₁ (by simp)))
    | cons u₂ t₂ =>
      have hu₁ : u₁ ∈ C := hl₁ u₁ (by simp)
      have hu₂ : u₂ ∈ C := hl₂ u₂ (by simp)
      by_cases hu : u₁ = u₂
      · subst hu
        simp only [List.flatten_cons] at hflat
        have htail : t₁.flatten = t₂.flatten := List.append_cancel_left hflat
        congr 1
        exact ih t₂ (fun x hx => hl₁ x (by simp [hx])) (fun x hx => hl₂ x (by simp [hx])) htail
      · exfalso
        let w := (u₁ :: t₁).flatten
        have hwne : w ≠ [] := by
          simp only [w, List.flatten_cons, ne_eq, List.append_eq_nil_iff, not_and]
          intro h; exact absurd h (hne u₁ hu₁)
        have h1 : 1 ≤ starCount C hne t₁.flatten :=
          starCount_pos_of_factorization C hne t₁ (fun x hx => hl₁ x (by simp [hx]))
        have h2 : 1 ≤ starCount C hne t₂.flatten :=
          starCount_pos_of_factorization C hne t₂ (fun x hx => hl₂ x (by simp [hx]))
        have hsum : 2 ≤ starCount C hne w := by
          rw [starCount_ne_nil C hne hwne]
          have hsub : ({u₁, u₂} : Finset (List α)) ⊆ C := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
          have hle2 := Finset.sum_le_sum_of_subset (f := fun x =>
            if x <+: w then starCount C hne (w.drop x.length) else 0) hsub
          rw [Finset.sum_pair hu] at hle2
          have hp1 : u₁ <+: w := ⟨t₁.flatten, rfl⟩
          have hp2 : u₂ <+: w := ⟨t₂.flatten, hflat.symm⟩
          have hd1 : w.drop u₁.length = t₁.flatten := by simp [w]
          have hd2 : w.drop u₂.length = t₂.flatten := by
            have : w = u₂ ++ t₂.flatten := hflat
            rw [this, List.drop_left]
          simp only [hp1, hp2, ite_true, hd1, hd2] at hle2
          omega
        have := hle w
        omega

/-- Unique-splitting criterion: if `A * C* * B ≤ 1` coefficientwise (for nonnegative `A, B`),
then any word in `A C* B` splits uniquely into `(a, l, b)`. -/
theorem unique_split_of_mul_starCount_le_one {α : Type*} [DecidableEq α]
    (A C B : Finset (List α)) (hne : ∀ w ∈ C, w ≠ [])
    (hCcode : IsCode (C : Set (List α)))
    (hle : ∀ w : List α,
      wsMul (wsInd A) (wsMul (fun u => (starCount C hne u : ℤ)) (wsInd B)) w ≤ 1)
    {a₁ a₂ b₁ b₂ : List α} {l₁ l₂ : List (List α)}
    (ha₁ : a₁ ∈ A) (ha₂ : a₂ ∈ A) (hb₁ : b₁ ∈ B) (hb₂ : b₂ ∈ B)
    (hl₁ : ∀ u ∈ l₁, u ∈ C) (hl₂ : ∀ u ∈ l₂, u ∈ C)
    (heq : a₁ ++ l₁.flatten ++ b₁ = a₂ ++ l₂.flatten ++ b₂) :
    a₁ = a₂ ∧ l₁ = l₂ ∧ b₁ = b₂ := by
  let w := a₁ ++ l₁.flatten ++ b₁
  have hterm : ∀ (a b : List α) (l : List (List α)),
      a ∈ A → b ∈ B → (∀ u ∈ l, u ∈ C) → a ++ l.flatten ++ b = w →
      ∃ i : Fin (w.length + 1), ∃ j : Fin ((w.drop i).length + 1),
        i.1 = a.length ∧ j.1 = l.flatten.length ∧
        1 ≤ wsInd A (w.take i) * ((starCount C hne ((w.drop i).take j) : ℤ) *
            wsInd B ((w.drop i).drop j)) := by
    intro a b l ha hb hl hw
    have ha_le : a.length ≤ w.length := by rw [← hw]; simp
    let i : Fin (w.length + 1) := ⟨a.length, by omega⟩
    have hw_eq : w = a ++ (l.flatten ++ b) := by rw [← hw, List.append_assoc]
    have hdrop_i : w.drop i.1 = l.flatten ++ b := by
      change w.drop a.length = l.flatten ++ b
      rw [hw_eq]; exact List.drop_left
    have htake_i : w.take i.1 = a := by
      change w.take a.length = a
      rw [hw_eq]; exact List.take_left
    have hl_le : l.flatten.length ≤ (w.drop i).length := by rw [hdrop_i]; simp
    let j : Fin ((w.drop i).length + 1) := ⟨l.flatten.length, by omega⟩
    have htake_j : (w.drop i).take j.1 = l.flatten := by
      change (w.drop i.1).take l.flatten.length = l.flatten
      rw [hdrop_i]; exact List.take_left
    have hdrop_j : (w.drop i).drop j.1 = b := by
      change (w.drop i.1).drop l.flatten.length = b
      rw [hdrop_i]; exact List.drop_left
    refine ⟨i, j, rfl, rfl, ?_⟩
    rw [htake_i, htake_j, hdrop_j]
    simp only [wsInd, ha, hb, ite_true, one_mul, mul_one]
    exact_mod_cast starCount_pos_of_factorization C hne l hl
  obtain ⟨i₁, j₁, hi₁, hj₁, hge₁⟩ := hterm a₁ b₁ l₁ ha₁ hb₁ hl₁ rfl
  obtain ⟨i₂, j₂, hi₂, hj₂, hge₂⟩ := hterm a₂ b₂ l₂ ha₂ hb₂ hl₂ heq.symm
  have hnonneg : ∀ (i : Fin (w.length + 1)) (j : Fin ((w.drop i).length + 1)),
      0 ≤ wsInd A (w.take i) * ((starCount C hne ((w.drop i).take j) : ℤ) *
          wsInd B ((w.drop i).drop j)) := by
    intro i j
    unfold wsInd
    split_ifs <;> positivity
  have hij : i₁ = i₂ ∧ (i₁.1 + j₁.1 = i₂.1 + j₂.1) := by
    have hbound := hle w
    unfold wsMul at hbound
    simp_rw [Finset.mul_sum] at hbound
    rw [← Finset.sum_sigma (f := fun x : Σ i : Fin (w.length + 1), Fin ((w.drop i).length + 1) =>
      wsInd A (w.take x.1) *
        ((starCount C hne ((w.drop x.1).take x.2) : ℤ) * wsInd B ((w.drop x.1).drop x.2)))] at hbound
    let x₁ : Σ i : Fin (w.length + 1), Fin ((w.drop i).length + 1) := ⟨i₁, j₁⟩
    let x₂ : Σ i : Fin (w.length + 1), Fin ((w.drop i).length + 1) := ⟨i₂, j₂⟩
    have hxeq : x₁ = x₂ := by
      by_contra hne_x
      have h2 : (2 : ℤ) ≤ ∑ x ∈ (Finset.univ : Finset (Fin (w.length + 1))).sigma
            (fun i => (Finset.univ : Finset (Fin ((w.drop i).length + 1)))),
          wsInd A (w.take x.1) *
            ((starCount C hne ((w.drop x.1).take x.2) : ℤ) * wsInd B ((w.drop x.1).drop x.2)) := by
        have hsub : ({x₁, x₂} : Finset _) ⊆
            (Finset.univ : Finset (Fin (w.length + 1))).sigma
              (fun i => (Finset.univ : Finset (Fin ((w.drop i).length + 1)))) := by
          intro x _
          exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩
        have hle2 := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => hnonneg x.1 x.2)
        rw [Finset.sum_pair hne_x] at hle2
        linarith
      linarith
    have hi_eq : i₁ = i₂ := congrArg Sigma.fst hxeq
    have hj_eq : j₁.1 = j₂.1 := congrArg (fun x : Σ i : Fin (w.length + 1), Fin ((w.drop i).length + 1) => x.2.1) hxeq
    exact ⟨hi_eq, by have hi_val : i₁.1 = i₂.1 := congrArg Fin.val hi_eq; omega⟩
  have ha_len : a₁.length = a₂.length := by rw [← hi₁, ← hi₂, hij.1]
  have ha_eq : a₁ = a₂ := by
    have h1 : w = a₁ ++ (l₁.flatten ++ b₁) := by simp [w, List.append_assoc]
    have h2 : w = a₂ ++ (l₂.flatten ++ b₂) := by
      change a₁ ++ l₁.flatten ++ b₁ = a₂ ++ (l₂.flatten ++ b₂)
      rw [heq, List.append_assoc]
    have ht1 : w.take a₁.length = a₁ := by rw [h1]; exact List.take_left
    have ht2 : w.take a₂.length = a₂ := by rw [h2]; exact List.take_left
    rw [← ht1, ha_len, ht2]
  subst ha_eq
  have hl_len : l₁.flatten.length = l₂.flatten.length := by
    have := hij.2; omega
  have htail : l₁.flatten ++ b₁ = l₂.flatten ++ b₂ := by
    have := heq
    rw [List.append_assoc, List.append_assoc] at this
    exact List.append_cancel_left this
  have hfl_eq : l₁.flatten = l₂.flatten := by
    have ht1 : (l₁.flatten ++ b₁).take l₁.flatten.length = l₁.flatten := List.take_left
    have ht2 : (l₂.flatten ++ b₂).take l₂.flatten.length = l₂.flatten := List.take_left
    rw [← ht1, htail, hl_len, ht2]
  have hb_eq : b₁ = b₂ := by
    rw [hfl_eq] at htail
    exact List.append_cancel_left htail
  have hl_eq : l₁ = l₂ := hCcode.2 l₁ l₂ hl₁ hl₂ hfl_eq
  exact ⟨rfl, hl_eq, hb_eq⟩

/-! ### 2. Sardinas–Patterson remainder closure soundness -/

/-- If `InRem` is a set of nonempty remainders closed under all initial codeword-prefix
differences and under cancelling codewords against remainders on either side, then `E` is a
code. -/
theorem isCode_of_sardinas_patterson {α : Type*}
    (E : Set (List α)) (hne : ∀ w ∈ E, w ≠ [])
    (InRem : List α → Prop)
    (hrem_ne : ¬ InRem [])
    (hinit : ∀ x ∈ E, ∀ y ∈ E, x ≠ y → ∀ r : List α, x ++ r = y → InRem r)
    (hleft : ∀ r : List α, InRem r → ∀ w ∈ E, ∀ r' : List α, r ++ r' = w → InRem r')
    (hright : ∀ r : List α, InRem r → ∀ w ∈ E, ∀ r' : List α, w ++ r' = r → InRem r') :
    IsCode E := by
  have hno : ∀ (n : ℕ) (r : List α) (t₁ t₂ : List (List α)),
      t₁.length + t₂.length = n →
      InRem r → (∀ w ∈ t₁, w ∈ E) → (∀ w ∈ t₂, w ∈ E) →
      t₁.flatten ≠ r ++ t₂.flatten := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro r t₁ t₂ hn hr ht₁ ht₂ heq
      cases t₁ with
      | nil =>
        simp only [List.flatten_nil] at heq
        have hr0 : r = [] := (List.append_eq_nil_iff.mp heq.symm).1
        exact hrem_ne (hr0 ▸ hr)
      | cons w t₁' =>
        simp only [List.flatten_cons] at heq
        have hw : w ∈ E := ht₁ w (by simp)
        have ht₁' : ∀ u ∈ t₁', u ∈ E := fun u hu => ht₁ u (by simp [hu])
        rcases List.append_eq_append_iff.mp heq with ⟨r', hr_eq, htail⟩ | ⟨r', hw_eq, htail⟩
        · have hr' : InRem r' := hright r hr w hw r' hr_eq.symm
          exact ih (t₁'.length + t₂.length) (by simp at hn; omega) r' t₁' t₂ rfl hr' ht₁' ht₂ htail
        · have hr' : InRem r' := hleft r hr w hw r' hw_eq.symm
          exact ih (t₂.length + t₁'.length) (by simp at hn; omega) r' t₂ t₁' rfl hr' ht₂ ht₁'
            htail
  refine ⟨hne, ?_⟩
  intro l₁
  induction l₁ with
  | nil =>
    intro l₂ _ hl₂ hflat
    cases l₂ with
    | nil => rfl
    | cons w t =>
      simp only [List.flatten_nil, List.flatten_cons, List.nil_eq, List.append_eq_nil_iff] at hflat
      exact absurd hflat.1 (hne w (hl₂ w (by simp)))
  | cons x t₁ ih =>
    intro l₂ hl₁ hl₂ hflat
    cases l₂ with
    | nil =>
      simp only [List.flatten_cons, List.flatten_nil, List.append_eq_nil_iff] at hflat
      exact absurd hflat.1 (hne x (hl₁ x (by simp)))
    | cons y t₂ =>
      have hx : x ∈ E := hl₁ x (by simp)
      have hy : y ∈ E := hl₂ y (by simp)
      have ht₁ : ∀ u ∈ t₁, u ∈ E := fun u hu => hl₁ u (by simp [hu])
      have ht₂ : ∀ u ∈ t₂, u ∈ E := fun u hu => hl₂ u (by simp [hu])
      by_cases hxy : x = y
      · subst hxy
        simp only [List.flatten_cons] at hflat
        congr 1
        exact ih t₂ ht₁ ht₂ (List.append_cancel_left hflat)
      · exfalso
        simp only [List.flatten_cons] at hflat
        rcases List.append_eq_append_iff.mp hflat with ⟨r, hy_eq, htail⟩ | ⟨r, hx_eq, htail⟩
        · exact hno _ r t₁ t₂ rfl (hinit x hx y hy hxy r hy_eq.symm) ht₁ ht₂ htail
        · exact hno _ r t₂ t₁ rfl (hinit y hy x hx (Ne.symm hxy) r hx_eq.symm) ht₂ ht₁ htail

/-! ### 3. Unbordered word extensions and completeness of maximal codes -/

/-- A word `u` is *unbordered* if no nonempty proper prefix of `u` is also a suffix of `u`. -/
def IsUnbordered {α : Type*} (u : List α) : Prop :=
  ∀ p : List α, p ≠ [] → p ≠ u → p <+: u → ¬ (p <:+ u)

/-- If `u` is nonempty, unbordered, and never occurs as a contiguous factor of any product of
codewords in `X`, then `insert u X` is still a code. -/
theorem isCode_insert_unbordered {α : Type*} {X : Set (List α)} {u : List α}
    (hX : IsCode X) (hu_ne : u ≠ []) (hunb : IsUnbordered u)
    (havoid : ∀ (p s : List α) (l : List (List α)), (∀ w ∈ l, w ∈ X) → l.flatten ≠ p ++ u ++ s) :
    IsCode (insert u X) := by
  have hprefix_split : ∀ (l : List (List α)), (∀ w ∈ l, w ∈ insert u X) →
      (∀ w ∈ l, w ∈ X) ∨
      ∃ (l₁ l₂ : List (List α)), (∀ w ∈ l₁, w ∈ X) ∧ (∀ w ∈ l₂, w ∈ insert u X) ∧
        l = l₁ ++ u :: l₂ := by
    intro l
    induction l with
    | nil => intro _; left; simp
    | cons w t ih =>
      intro hl
      rcases hl w (by simp) with rfl | hwX
      · right
        exact ⟨[], t, by simp, fun x hx => hl x (by simp [hx]), rfl⟩
      · rcases ih (fun x hx => hl x (by simp [hx])) with hall | ⟨l₁, l₂, hl₁, hl₂, rfl⟩
        · left
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hwX
          · exact hall x hx
        · right
          refine ⟨w :: l₁, l₂, ?_, hl₂, rfl⟩
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hwX
          · exact hl₁ x hx
  have hfirst_eq : ∀ (a₁ a₂ b₁ b₂ : List α) (l₁ l₂ : List (List α)),
      (∀ w ∈ l₁, w ∈ X) → (∀ w ∈ l₂, w ∈ X) →
      a₁ = l₁.flatten → a₂ = l₂.flatten →
      a₁ ++ u ++ b₁ = a₂ ++ u ++ b₂ → a₁ = a₂ := by
    intro a₁ a₂ b₁ b₂ l₁ l₂ hl₁ hl₂ ha₁ ha₂ heq
    subst ha₁; subst ha₂
    by_contra hne
    have hlt_or : l₁.flatten.length < l₂.flatten.length ∨ l₂.flatten.length < l₁.flatten.length := by
      by_contra hnot
      push Not at hnot
      have hlen : l₁.flatten.length = l₂.flatten.length := le_antisymm hnot.2 hnot.1
      have htake1 : (l₁.flatten ++ (u ++ b₁)).take l₁.flatten.length = l₁.flatten := List.take_left
      have htake2 : (l₂.flatten ++ (u ++ b₂)).take l₂.flatten.length = l₂.flatten := List.take_left
      have heq' : l₁.flatten ++ (u ++ b₁) = l₂.flatten ++ (u ++ b₂) := by
        simpa [List.append_assoc] using heq
      exact hne (by rw [← htake1, heq', hlen, htake2])
    have hcontra : ∀ (m₁ m₂ : List (List α)) (s₁ s₂ : List α),
        (∀ w ∈ m₁, w ∈ X) → (∀ w ∈ m₂, w ∈ X) →
        m₁.flatten.length < m₂.flatten.length →
        m₁.flatten ++ u ++ s₁ = m₂.flatten ++ u ++ s₂ → False := by
      intro m₁ m₂ s₁ s₂ hm₁ hm₂ hlt heq'
      have hpref : m₁.flatten <+: m₂.flatten := by
        have hlen_le : m₁.flatten.length ≤ m₂.flatten.length := le_of_lt hlt
        have heq_assoc : m₁.flatten ++ (u ++ s₁) = m₂.flatten ++ (u ++ s₂) := by
          simpa [List.append_assoc] using heq'
        have h1 : m₂.flatten.take m₁.flatten.length = m₁.flatten := by
          have := congrArg (List.take m₁.flatten.length) heq_assoc
          rw [List.take_left, List.take_append_of_le_length hlen_le] at this
          exact this.symm
        exact ⟨m₂.flatten.drop m₁.flatten.length,
          by have := List.take_append_drop m₁.flatten.length m₂.flatten; rwa [h1] at this⟩
      obtain ⟨d, hd⟩ := hpref
      have hd_ne : d ≠ [] := by
        intro h0
        rw [h0, List.append_nil] at hd
        rw [hd] at hlt
        exact lt_irrefl _ hlt
      have htail : u ++ s₁ = d ++ (u ++ s₂) := by
        have : m₁.flatten ++ (u ++ s₁) = m₁.flatten ++ (d ++ (u ++ s₂)) := by
          calc m₁.flatten ++ (u ++ s₁) = m₁.flatten ++ u ++ s₁ := (List.append_assoc _ _ _).symm
            _ = m₂.flatten ++ u ++ s₂ := heq'
            _ = (m₁.flatten ++ d) ++ u ++ s₂ := by rw [← hd]
            _ = m₁.flatten ++ (d ++ (u ++ s₂)) := by simp [List.append_assoc]
        exact List.append_cancel_left this
      by_cases hdu : u.length ≤ d.length
      · have hu_pref_d : u <+: d := by
          have h1 : d.take u.length = u := by
            have := congrArg (List.take u.length) htail
            rw [List.take_left, List.take_append_of_le_length hdu] at this
            exact this.symm
          exact ⟨d.drop u.length, by have := List.take_append_drop u.length d; rwa [h1] at this⟩
        obtain ⟨r, rfl⟩ := hu_pref_d
        exact havoid m₁.flatten r m₂ hm₂ (by rw [← hd, List.append_assoc])
      · have hlt_du : d.length < u.length := Nat.lt_of_not_ge hdu
        have hd_pref_u : d <+: u := by
          have h1 : u.take d.length = d := by
            have := congrArg (List.take d.length) htail
            rw [List.take_left, List.take_append_of_le_length (le_of_lt hlt_du)] at this
            exact this
          exact ⟨u.drop d.length, by have := List.take_append_drop d.length u; rwa [h1] at this⟩
        obtain ⟨p, hp⟩ := hd_pref_u
        have hp_ne : p ≠ [] := by
          intro h0; rw [h0, List.append_nil] at hp; rw [← hp] at hlt_du; omega
        have hp_ne_u : p ≠ u := by
          intro h0; rw [h0] at hp
          have hlen := congrArg List.length hp
          simp only [List.length_append] at hlen
          have : d.length = 0 := by omega
          exact hd_ne (List.length_eq_zero_iff.mp this)
        have hp_suf : p <:+ u := ⟨d, hp⟩
        have hp_pref : p <+: u := by
          have hps : p ++ s₁ = u ++ s₂ := by
            have htail' : d ++ (p ++ s₁) = d ++ (u ++ s₂) := by
              rw [← List.append_assoc, hp]; exact htail
            exact List.append_cancel_left htail'
          have hp_le_u : p.length ≤ u.length := by
            rw [← hp, List.length_append]; omega
          have h1 : u.take p.length = p := by
            have := congrArg (List.take p.length) hps
            rw [List.take_left, List.take_append_of_le_length hp_le_u] at this
            exact this.symm
          exact ⟨u.drop p.length, by have := List.take_append_drop p.length u; rwa [h1] at this⟩
        exact hunb p hp_ne hp_ne_u hp_pref hp_suf
    rcases hlt_or with hlt | hlt
    · exact hcontra l₁ l₂ b₁ b₂ hl₁ hl₂ hlt heq
    · exact hcontra l₂ l₁ b₂ b₁ hl₂ hl₁ hlt heq.symm
  refine ⟨fun w hw => hw.elim (fun h => h ▸ hu_ne) (hX.1 w), ?_⟩
  intro l₁
  induction hn : l₁.length using Nat.strong_induction_on generalizing l₁ with
  | ind n ih =>
    intro l₂ hl₁ hl₂ hflat
    rcases hprefix_split l₁ hl₁ with h₁X | ⟨a₁, b₁, ha₁, hb₁, rfl⟩
    · rcases hprefix_split l₂ hl₂ with h₂X | ⟨a₂, b₂, _, _, rfl⟩
      · exact hX.2 l₁ l₂ h₁X h₂X hflat
      · exfalso
        simp only [List.flatten_append, List.flatten_cons] at hflat
        exact havoid a₂.flatten b₂.flatten l₁ h₁X (by simpa [List.append_assoc] using hflat)
    · rcases hprefix_split l₂ hl₂ with h₂X | ⟨a₂, b₂, ha₂, hb₂, rfl⟩
      · exfalso
        simp only [List.flatten_append, List.flatten_cons] at hflat
        exact havoid a₁.flatten b₁.flatten l₂ h₂X (by simpa [List.append_assoc] using hflat.symm)
      · simp only [List.flatten_append, List.flatten_cons] at hflat
        have hflat' : a₁.flatten ++ u ++ b₁.flatten = a₂.flatten ++ u ++ b₂.flatten := by
          simpa [List.append_assoc] using hflat
        have ha_flat : a₁.flatten = a₂.flatten :=
          hfirst_eq a₁.flatten a₂.flatten b₁.flatten b₂.flatten a₁ a₂ ha₁ ha₂ rfl rfl hflat'
        have ha_eq : a₁ = a₂ := hX.2 a₁ a₂ ha₁ ha₂ ha_flat
        subst ha_eq
        have hb_flat : b₁.flatten = b₂.flatten :=
          List.append_cancel_left (List.append_cancel_left hflat)
        have hblt : b₁.length < n := by
          rw [← hn, List.length_append, List.length_cons]; omega
        have hb_eq : b₁ = b₂ := ih b₁.length hblt b₁ rfl b₂ hb₁ hb₂ hb_flat
        rw [hb_eq]

/-- Over any alphabet with at least two distinct letters, every maximal code is complete. -/
theorem complete_of_maximal {α : Type*} {a b : α} (hab : a ≠ b)
    {X : Set (List α)} (hmax : IsMaximalCode X) : IsCompleteCode X := by
  refine ⟨hmax.1, ?_⟩
  intro w
  by_contra hnot
  push Not at hnot
  let n := w.length + 2
  let u : List α := List.replicate n a ++ [b] ++ w ++ [b]
  have hu_ne : u ≠ [] := by simp [u, n]
  have hunb : IsUnbordered u := by
    intro p hp_ne hp_ne_u hp_pref hp_suf
    obtain ⟨s, hs⟩ := hp_pref
    obtain ⟨q, hq⟩ := hp_suf
    have hp_lt : p.length < u.length := by
      have hle : p.length ≤ u.length := by rw [← hs, List.length_append]; omega
      rcases lt_or_eq_of_le hle with h | h
      · exact h
      · exfalso
        have hs0 : s = [] := by
          have : p.length + s.length = u.length := by rw [← hs, List.length_append]
          exact List.length_eq_zero_iff.mp (by omega)
        rw [hs0, List.append_nil] at hs
        exact hp_ne_u hs
    have hq_pos : 0 < q.length := by
      have : q.length + p.length = u.length := by rw [← hq, List.length_append]
      omega
    by_cases hple : p.length ≤ n
    · have hp_rep : p = List.replicate p.length a := by
        have h1 : u.take p.length = p := by rw [← hs]; exact List.take_left
        have h2 : u = List.replicate n a ++ ([b] ++ w ++ [b]) := by simp [u, List.append_assoc]
        rw [h2, List.take_append_of_le_length (by simp [hple]), List.take_replicate,
          Nat.min_eq_left hple] at h1
        exact h1.symm
      have hp_last : p.getLast hp_ne = a := by
        have hmem : p.getLast hp_ne ∈ List.replicate p.length a :=
          hp_rep ▸ List.getLast_mem hp_ne
        exact List.eq_of_mem_replicate hmem
      have hu_last : u.getLast hu_ne = b := by
        simp [u]
      have hlast_eq : p.getLast hp_ne = u.getLast hu_ne := by
        have h1 : (q ++ p).getLast (by simp [hp_ne]) = p.getLast hp_ne :=
          List.getLast_append_of_ne_nil _ hp_ne
        simpa [hq] using h1.symm
      exact hab (hp_last.symm.trans (hlast_eq.trans hu_last))
    · have hgt : n < p.length := Nat.lt_of_not_ge hple
      have hu_len : u.length = n + 1 + w.length + 1 := by simp [u]; omega
      have hq_le : q.length + n ≤ u.length := by
        have : q.length + p.length = u.length := by rw [← hq, List.length_append]
        omega
      have ha_at : ∀ j : ℕ, (hj : j < n) → u[q.length + j]'(by omega) = a := by
        intro j hj
        have hp_j : p[j]'(by omega) = a := by
          have h1 : p[j]'(by omega) = u[j]'(by omega) := by
            have hps_lt : j < (p ++ s).length := by rw [List.length_append]; omega
            have hget : (p ++ s)[j]'hps_lt = p[j]'(by omega) :=
              List.getElem_append_left (by omega)
            simpa [hs] using hget.symm
          rw [h1]
          have h2 : u = List.replicate n a ++ ([b] ++ w ++ [b]) := by simp [u, List.append_assoc]
          have h3 : (List.replicate n a ++ ([b] ++ w ++ [b]))[j]'(by simp; omega) =
              (List.replicate n a)[j]'(by simp [hj]) :=
            List.getElem_append_left (by simp [hj])
          simpa [h2] using h3
        have hlen_qp : q.length + j < (q ++ p).length := by
          rw [List.length_append]; omega
        have h4 : (q ++ p)[q.length + j]'hlen_qp = p[j]'(by omega) := by
          rw [List.getElem_append_right (Nat.le_add_right q.length j)]
          simp
        simpa [hq] using h4.trans hp_j
      by_cases hqn : q.length ≤ n
      · have hj : n - q.length < n := by omega
        have hEqA : u[n]'(by omega) = a := by
          have := ha_at (n - q.length) hj
          convert this using 2; omega
        have hEqB : u[n]'(by omega) = b := by
          have h2 : u = List.replicate n a ++ ([b] ++ (w ++ [b])) := by simp [u, List.append_assoc]
          have hlen_n : n < (List.replicate n a ++ ([b] ++ (w ++ [b]))).length := by simp
          have h3 : (List.replicate n a ++ ([b] ++ (w ++ [b])))[n]'hlen_n = b := by
            rw [List.getElem_append_right (by simp)]
            simp
          simp [h2]
        exact hab (hEqA.symm.trans hEqB)
      · omega
  have havoid : ∀ (p s : List α) (l : List (List α)), (∀ x ∈ l, x ∈ X) → l.flatten ≠ p ++ u ++ s := by
    intro p s l hl heq
    have : l.flatten = (p ++ List.replicate n a ++ [b]) ++ w ++ ([b] ++ s) := by
      simpa [u, List.append_assoc] using heq
    exact hnot (p ++ List.replicate n a ++ [b]) ([b] ++ s) l hl this
  have hcode' : IsCode (insert u X) := isCode_insert_unbordered hmax.1 hu_ne hunb havoid
  have heq_set : insert u X = X := hmax.2 (insert u X) hcode' (Set.subset_insert u X)
  have huX : u ∈ X := heq_set ▸ Set.mem_insert u X
  exact havoid [] [] [u] (by intro x hx; rw [List.mem_singleton.mp hx]; exact huX) (by simp)

/-! ### 4. Kraft–McMillan inequality and maximality from Kraft equality -/

theorem codePowFinset_length_le {α : Type*} [DecidableEq α]
    (Y : Finset (List α)) (k : ℕ) :
    ∀ w ∈ codePowFinset Y k, w.length ≤ k * Y.sup List.length := by
  induction k with
  | zero =>
    intro w hw
    simp [codePowFinset] at hw
    subst hw; simp
  | succ k ih =>
    intro w hw
    simp only [codePowFinset, Finset.mem_image, Finset.mem_product] at hw
    rcases hw with ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    have hu_le : u.length ≤ Y.sup List.length := Finset.le_sup (f := List.length) hu
    have hv_le : v.length ≤ k * Y.sup List.length := ih v hv
    change (u ++ v).length ≤ (k + 1) * Y.sup List.length
    rw [List.length_append, Nat.succ_mul]
    omega

theorem sum_kraft_codePowFinset {α : Type*} [DecidableEq α]
    (Y : Finset (List α)) (hY : IsCode (Y : Set (List α))) (c : ℚ) (k : ℕ) :
    ∑ w ∈ codePowFinset Y k, c ^ w.length = (∑ w ∈ Y, c ^ w.length) ^ k := by
  induction k with
  | zero => simp [codePowFinset]
  | succ k ih =>
    rw [codePowFinset, Finset.sum_image]
    · simp only [List.length_append, pow_add, Finset.sum_product, ← Finset.mul_sum,
        ← Finset.sum_mul, ih, pow_succ']
    · intro p₁ hp₁ p₂ hp₂ heq
      rcases Finset.mem_product.mp hp₁ with ⟨hu₁, hv₁⟩
      rcases Finset.mem_product.mp hp₂ with ⟨hu₂, hv₂⟩
      have hv₁' : p₁.2 ∈ codePow (Y : Set (List α)) k := by
        rw [← codePowFinset_coe]; exact hv₁
      have hv₂' : p₂.2 ∈ codePow (Y : Set (List α)) k := by
        rw [← codePowFinset_coe]; exact hv₂
      rcases hv₁' with ⟨l₁, _, hl₁, hfl₁⟩
      rcases hv₂' with ⟨l₂, _, hl₂, hfl₂⟩
      have hlist : p₁.1 :: l₁ = p₂.1 :: l₂ := by
        apply hY.2 (p₁.1 :: l₁) (p₂.1 :: l₂)
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hu₁
          · exact hl₁ x hx
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hu₂
          · exact hl₂ x hx
        · simp only [List.flatten_cons, hfl₁, hfl₂]
          exact heq
      rcases List.cons.inj hlist with ⟨h1, h2⟩
      exact Prod.ext h1 (hfl₁.symm.trans ((congrArg List.flatten h2).trans hfl₂))

theorem card_filter_length_le_pow {α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset (List α)) (n : ℕ) :
    (S.filter fun w => w.length = n).card ≤ (Fintype.card α) ^ n := by
  have : Nonempty (Fin n → α) ∨ (S.filter fun w => w.length = n) = ∅ := by
    by_cases h : (S.filter fun w => w.length = n).Nonempty
    · left
      obtain ⟨w, hw⟩ := h
      have hlen : w.length = n := (Finset.mem_filter.mp hw).2
      exact ⟨fun i => w[i.1]'(by omega)⟩
    · right
      exact Finset.not_nonempty_iff_eq_empty.mp h
  rcases this with ⟨⟨g₀⟩⟩ | hemp
  · let toFn : List α → (Fin n → α) := fun w =>
      if h : w.length = n then fun i => w[i.1]'(by omega) else g₀
    have hinj : Set.InjOn toFn (S.filter fun w => w.length = n : Set (List α)) := by
      intro w₁ hw₁ w₂ hw₂ heq
      have h1 : w₁.length = n := (Finset.mem_filter.mp hw₁).2
      have h2 : w₂.length = n := (Finset.mem_filter.mp hw₂).2
      simp only [toFn, h1, h2, dite_true] at heq
      apply List.ext_getElem (h1.trans h2.symm)
      intro i hi₁ _
      exact congrFun heq ⟨i, by omega⟩
    calc (S.filter fun w => w.length = n).card
        ≤ (Finset.univ : Finset (Fin n → α)).card :=
          Finset.card_le_card_of_injOn toFn (fun _ _ => Finset.mem_univ _) hinj
      _ = (Fintype.card α) ^ n := by simp
  · rw [hemp]; simp

private theorem one_add_pow_quad_le {ε : ℚ} (hε : 0 ≤ ε) :
    ∀ k : ℕ, 1 + (k : ℚ) * ε + ((k * (k - 1) : ℕ) : ℚ) / 2 * ε ^ 2 ≤ (1 + ε) ^ k := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : (1 + ε) ^ (k + 1) = (1 + ε) ^ k * (1 + ε) := pow_succ (1 + ε) k
    rw [hstep]
    have hmul : (1 + (k : ℚ) * ε + ((k * (k - 1) : ℕ) : ℚ) / 2 * ε ^ 2) * (1 + ε) ≤
        (1 + ε) ^ k * (1 + ε) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    have hnat : ((k + 1) * k : ℕ) = k * (k - 1) + 2 * k := by
      cases k with
      | zero => simp
      | succ m =>
        simp only [Nat.add_sub_cancel]
        ring
    have hq : (((k + 1) * k : ℕ) : ℚ) = ((k * (k - 1) : ℕ) : ℚ) + 2 * (k : ℚ) := by
      exact_mod_cast hnat
    have hdiff :
        (1 + ((k + 1 : ℕ) : ℚ) * ε + (((k + 1) * ((k + 1) - 1) : ℕ) : ℚ) / 2 * ε ^ 2) ≤
        (1 + (k : ℚ) * ε + ((k * (k - 1) : ℕ) : ℚ) / 2 * ε ^ 2) * (1 + ε) := by
      simp only [Nat.add_sub_cancel, hq, Nat.cast_add, Nat.cast_one]
      have hcub : (0 : ℚ) ≤ ((k * (k - 1) : ℕ) : ℚ) / 2 * ε ^ 3 := by positivity
      linarith
    exact le_trans hdiff hmul

/-- The Kraft–McMillan inequality for any finite code `Y` over a finite nonempty alphabet `α`. -/
theorem kraft_ineq_of_isCode {α : Type*} [Fintype α] [DecidableEq α]
    (hpos : 0 < Fintype.card α) (Y : Finset (List α))
    (hY : IsCode (Y : Set (List α))) :
    ∑ w ∈ Y, ((Fintype.card α : ℚ)⁻¹) ^ w.length ≤ 1 := by
  let q : ℕ := Fintype.card α
  have hq_pos : (0 : ℚ) < q := by exact_mod_cast hpos
  let S : ℚ := ∑ w ∈ Y, ((q : ℚ)⁻¹) ^ w.length
  let M : ℕ := Y.sup List.length
  have hpow_le : ∀ k : ℕ, S ^ k ≤ (k * M + 1 : ℚ) := by
    intro k
    rw [← sum_kraft_codePowFinset Y hY ((q : ℚ)⁻¹) k]
    have hmaps : ∀ w ∈ codePowFinset Y k, w.length ∈ Finset.range (k * M + 1) := by
      intro w hw
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (codePowFinset_length_le Y k w hw))
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    calc ∑ n ∈ Finset.range (k * M + 1),
            ∑ w ∈ (codePowFinset Y k).filter (fun w => w.length = n), ((q : ℚ)⁻¹) ^ w.length
        ≤ ∑ _n ∈ Finset.range (k * M + 1), (1 : ℚ) := by
          apply Finset.sum_le_sum
          intro n _
          have heq : ∑ w ∈ (codePowFinset Y k).filter (fun w => w.length = n),
              ((q : ℚ)⁻¹) ^ w.length =
              (((codePowFinset Y k).filter (fun w => w.length = n)).card : ℚ) * ((q : ℚ)⁻¹) ^ n := by
            rw [← nsmul_eq_mul, ← Finset.sum_const]
            apply Finset.sum_congr rfl
            intro w hw
            rw [(Finset.mem_filter.mp hw).2]
          rw [heq]
          have hcard : (((codePowFinset Y k).filter (fun w => w.length = n)).card : ℚ) ≤
              (q : ℚ) ^ n := by
            exact_mod_cast card_filter_length_le_pow (codePowFinset Y k) n
          have hnonneg : (0 : ℚ) ≤ ((q : ℚ)⁻¹) ^ n := by positivity
          calc (((codePowFinset Y k).filter (fun w => w.length = n)).card : ℚ) * ((q : ℚ)⁻¹) ^ n
              ≤ (q : ℚ) ^ n * ((q : ℚ)⁻¹) ^ n := mul_le_mul_of_nonneg_right hcard hnonneg
            _ = 1 := by rw [← mul_pow, mul_inv_cancel₀ (ne_of_gt hq_pos), one_pow]
      _ = (k * M + 1 : ℚ) := by simp
  by_contra hgt
  push Not at hgt
  let ε : ℚ := S - 1
  have hε : 0 < ε := by linarith
  have hS : S = 1 + ε := by ring
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * (M : ℚ) / ε ^ 2)
  let k : ℕ := N + 2
  have h1 := hpow_le k
  rw [hS] at h1
  have h2 := one_add_pow_quad_le (le_of_lt hε) k
  have h3 : (k : ℚ) * ((k - 1 : ℕ) : ℚ) / 2 * ε ^ 2 > (k : ℚ) * (M : ℚ) := by
    have hk_pos : (0 : ℚ) < k := by positivity
    have hε2 : 0 < ε ^ 2 := by positivity
    have hkm1 : (2 * (M : ℚ) / ε ^ 2) < ((k - 1 : ℕ) : ℚ) := by
      have : (N : ℚ) < ((k - 1 : ℕ) : ℚ) := by
        have : N < k - 1 := by omega
        exact_mod_cast this
      linarith
    have hmul1 : 2 * (M : ℚ) < ((k - 1 : ℕ) : ℚ) * ε ^ 2 := (div_lt_iff₀ hε2).mp hkm1
    have hmul2 : (k : ℚ) * (2 * (M : ℚ)) < (k : ℚ) * (((k - 1 : ℕ) : ℚ) * ε ^ 2) :=
      mul_lt_mul_of_pos_left hmul1 hk_pos
    linarith
  have hcast : ((k * (k - 1) : ℕ) : ℚ) = (k : ℚ) * ((k - 1 : ℕ) : ℚ) := by push_cast; rfl
  rw [hcast] at h2
  have hkε : (0 : ℚ) ≤ (k : ℚ) * ε := by positivity
  linarith

/-- If a finite code `E` over a finite nonempty alphabet satisfies Kraft equality
`∑ w ∈ E, |α|^(M - |w|) = |α|^M` (with all words of length `≤ M`), then `E` is a maximal code. -/
theorem maximal_of_kraft_eq_one {α : Type*} [Fintype α] [DecidableEq α]
    (hpos : 0 < Fintype.card α) (E : Finset (List α)) (M : ℕ)
    (hE : IsCode (E : Set (List α)))
    (hlen : ∀ w ∈ E, w.length ≤ M)
    (hkraft : ∑ w ∈ E, (Fintype.card α) ^ (M - w.length) = (Fintype.card α) ^ M) :
    IsMaximalCode (E : Set (List α)) := by
  let q : ℕ := Fintype.card α
  have hq_pos : (0 : ℚ) < q := by exact_mod_cast hpos
  have hkraftQ : ∑ w ∈ E, ((q : ℚ)⁻¹) ^ w.length = 1 := by
    have h1 : (∑ w ∈ E, ((q : ℚ)⁻¹) ^ w.length) * (q : ℚ) ^ M = (q : ℚ) ^ M := by
      rw [Finset.sum_mul]
      have hterm : ∀ w ∈ E, ((q : ℚ)⁻¹) ^ w.length * (q : ℚ) ^ M = (q : ℚ) ^ (M - w.length) := by
        intro w hw
        have hle := hlen w hw
        have hsplit : M = w.length + (M - w.length) := (Nat.add_sub_of_le hle).symm
        conv_lhs => rw [hsplit, pow_add, ← mul_assoc, ← mul_pow,
          inv_mul_cancel₀ (ne_of_gt hq_pos), one_pow, one_mul]
      rw [Finset.sum_congr rfl hterm]
      exact_mod_cast hkraft
    have hqM : (q : ℚ) ^ M ≠ 0 := by positivity
    exact mul_right_cancel₀ hqM (by simpa using h1)
  refine ⟨hE, ?_⟩
  intro Y hY hEY
  ext u
  constructor
  · intro huY
    by_contra huE
    have hsub : ((insert u E : Finset (List α)) : Set (List α)) ⊆ Y := by
      intro x hx
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx
      rcases hx with rfl | hx
      · exact huY
      · exact hEY hx
    have hcode' : IsCode ((insert u E : Finset (List α)) : Set (List α)) :=
      ⟨fun x hx => hY.1 x (hsub hx),
       fun l₁ l₂ hl₁ hl₂ => hY.2 l₁ l₂ (fun x hx => hsub (hl₁ x hx)) (fun x hx => hsub (hl₂ x hx))⟩
    have hineq := kraft_ineq_of_isCode hpos (insert u E) hcode'
    rw [Finset.sum_insert huE, hkraftQ] at hineq
    have hu_pos : (0 : ℚ) < ((q : ℚ)⁻¹) ^ u.length := by positivity
    linarith
  · intro huE
    exact hEY huE

end CommutativePrefixPowers
