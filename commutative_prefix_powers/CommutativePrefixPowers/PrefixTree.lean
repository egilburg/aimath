module

public import CommutativePrefixPowers.Defs
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic

@[expose] public section

set_option autoImplicit false

/-!
# Prefix-tree counting and commutative formal power series (Section 5)

This module proves:
1. The exact multinomial word count `card_wordsWithProfile` and continuation count
   `card_continuationsWithProfile`.
2. The Section 5 characterization `prefix_tree_criterion`: over any finite alphabet `α`,
   a finite set `W` of nonempty words is commutatively equivalent to a prefix code if and
   only if `0 ≤ treeExcess W v` for every letter-count vector `v : α → ℕ`.
3. The commutative formal-series calculus (`CommSeries α := (α → ℕ) → ℤ`), showing
   `csD * treeExcess W = 1 - csHist W`, left-cancellation by `csD`, and
   `csHist (codePowFinset X r) = (csHist X)^r` whenever `X` is a code.
-/

namespace CommutativePrefixPowers

/-! ### 1. Words with a prescribed letter-count profile -/

/-- The `Finset` of all words over `α` having exact letter counts `v : α → ℕ`. -/
def wordsWithProfile {α : Type*} [Fintype α] [DecidableEq α] (v : α → ℕ) : Finset (List α) :=
  ((Finset.univ : Finset (Fin (∑ c : α, v c) → α)).filter
    fun f => ∀ c : α, (List.ofFn f).count c = v c).image List.ofFn

theorem list_sum_count {α : Type*} [Fintype α] [DecidableEq α] (w : List α) :
    ∑ c : α, w.count c = w.length := by
  induction w with
  | nil => simp
  | cons a t ih =>
    simp only [List.count_cons, List.length_cons]
    rw [Finset.sum_add_distrib, ih]
    have h1 : (∑ c : α, if a == c then 1 else 0) = 1 := by
      rw [Finset.sum_eq_single a]
      · simp
      · intro c _ hca
        simp [beq_iff_eq, Ne.symm hca]
      · intro h; exact absurd (Finset.mem_univ a) h
    omega

theorem mem_wordsWithProfile {α : Type*} [Fintype α] [DecidableEq α]
    {v : α → ℕ} {w : List α} :
    w ∈ wordsWithProfile v ↔ ∀ c : α, w.count c = v c := by
  unfold wordsWithProfile
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact hf
  · intro hw
    have hlen : w.length = ∑ c : α, v c := by
      rw [← list_sum_count w]
      exact Finset.sum_congr rfl fun c _ => hw c
    refine ⟨fun i => w[i.1]'(by omega), ?_, ?_⟩
    · intro c
      have hof : List.ofFn (fun i : Fin (∑ c : α, v c) => w[i.1]'(by omega)) = w := by
        apply List.ext_getElem (by simp [hlen])
        intro i hi₁ _
        simp
      rw [hof]
      exact hw c
    · apply List.ext_getElem (by simp [hlen])
      intro i hi₁ _
      simp

theorem wordsWithProfile_zero {α : Type*} [Fintype α] [DecidableEq α] :
    wordsWithProfile (0 : α → ℕ) = {[]} := by
  ext w
  rw [mem_wordsWithProfile, Finset.mem_singleton]
  constructor
  · intro h
    have hlen : w.length = 0 := by
      rw [← list_sum_count w]
      simp [h]
    exact List.length_eq_zero_iff.mp hlen
  · rintro rfl c
    simp

/-- Pascal recurrence for `Nat.multinomial`: when `∑ c, v c > 0`,
`multinomial v = ∑ a with 0 < v a, multinomial (update v a (v a - 1))`. -/
theorem multinomial_pascal {α : Type*} [Fintype α] [DecidableEq α]
    {v : α → ℕ} (hpos : 0 < ∑ c : α, v c) :
    Nat.multinomial Finset.univ v =
      ∑ a ∈ Finset.univ.filter (fun c => 0 < v c),
        Nat.multinomial Finset.univ (Function.update v a (v a - 1)) := by
  have hprod_pos : 0 < ∏ c : α, (v c).factorial :=
    Finset.prod_pos fun c _ => Nat.factorial_pos _
  apply Nat.eq_of_mul_eq_mul_left hprod_pos
  rw [Nat.multinomial_spec]
  rw [Finset.mul_sum]
  have hterm : ∀ a ∈ Finset.univ.filter (fun c => 0 < v c),
      (∏ c : α, (v c).factorial) *
        Nat.multinomial Finset.univ (Function.update v a (v a - 1)) =
      v a * ((∑ c : α, v c) - 1).factorial := by
    intro a ha
    have hva : 0 < v a := (Finset.mem_filter.mp ha).2
    have hsum_upd : ∑ c : α, Function.update v a (v a - 1) c = (∑ c : α, v c) - 1 := by
      have h1 := Finset.add_sum_erase Finset.univ v (Finset.mem_univ a)
      have h2 := Finset.add_sum_erase Finset.univ (Function.update v a (v a - 1)) (Finset.mem_univ a)
      have hrest : ∑ c ∈ Finset.univ.erase a, Function.update v a (v a - 1) c =
          ∑ c ∈ Finset.univ.erase a, v c := by
        apply Finset.sum_congr rfl
        intro c hc
        simp [Function.update_of_ne (Finset.ne_of_mem_erase hc)]
      rw [Function.update_self, hrest] at h2
      omega
    have hprod_upd : ∏ c : α, (v c).factorial =
        v a * ∏ c : α, (Function.update v a (v a - 1) c).factorial := by
      rw [← Finset.mul_prod_erase Finset.univ (fun c => (v c).factorial) (Finset.mem_univ a)]
      rw [← Finset.mul_prod_erase Finset.univ
        (fun c => (Function.update v a (v a - 1) c).factorial) (Finset.mem_univ a)]
      have hrest : ∏ c ∈ Finset.univ.erase a, (Function.update v a (v a - 1) c).factorial =
          ∏ c ∈ Finset.univ.erase a, (v c).factorial := by
        apply Finset.prod_congr rfl
        intro c hc
        simp [Function.update_of_ne (Finset.ne_of_mem_erase hc)]
      rw [Function.update_self, hrest, ← mul_assoc, Nat.mul_factorial_pred (Nat.ne_of_gt hva)]
    rw [hprod_upd, mul_assoc, Nat.multinomial_spec, hsum_upd]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
  have hsum_filt : ∑ a ∈ Finset.univ.filter (fun c => 0 < v c), v a = ∑ a : α, v a := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro a _
    by_cases h : 0 < v a
    · simp [h]
    · have : v a = 0 := by omega
      simp [this]
  rw [hsum_filt, Nat.mul_factorial_pred (Nat.ne_of_gt hpos)]

theorem multinomial_zero_fun {α : Type*} [Fintype α] [DecidableEq α] :
    Nat.multinomial (Finset.univ : Finset α) (fun _ => 0) = 1 := by
  have hspec := Nat.multinomial_spec (Finset.univ : Finset α) (fun _ => 0)
  simp at hspec
  exact hspec

theorem card_wordsWithProfile {α : Type*} [Fintype α] [DecidableEq α] (v : α → ℕ) :
    (wordsWithProfile v).card = Nat.multinomial Finset.univ v := by
  induction hn : ∑ c : α, v c generalizing v with
  | zero =>
    have hv0 : v = 0 := by
      funext c
      have := Finset.single_le_sum (f := v) (fun _ _ => Nat.zero_le _) (Finset.mem_univ c)
      change v c = 0
      omega
    subst hv0
    rw [wordsWithProfile_zero, Finset.card_singleton]
    exact multinomial_zero_fun.symm
  | succ n ih =>
    have hpos : 0 < ∑ c : α, v c := by omega
    rw [multinomial_pascal hpos]
    let S := Finset.univ.filter (fun c : α => 0 < v c)
    have hbiUnion : wordsWithProfile v =
        S.biUnion (fun a => (wordsWithProfile (Function.update v a (v a - 1))).image (List.cons a)) := by
      ext w
      simp only [mem_wordsWithProfile, Finset.mem_biUnion, Finset.mem_image, S,
        Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hw
        cases w with
        | nil =>
          have : ∑ c : α, v c = 0 := by
            rw [← Finset.sum_congr rfl (fun c _ => hw c)]
            simp
          omega
        | cons a t =>
          refine ⟨a, ?_, t, ?_, rfl⟩
          · have := hw a; simp at this; omega
          · intro c
            have hc := hw c
            by_cases hca : c = a
            · subst hca
              simp only [List.count_cons_self, Function.update_self] at hc ⊢
              omega
            · simp only [List.count_cons, beq_iff_eq, Ne.symm hca, ite_false, add_zero,
                Function.update_of_ne hca] at hc ⊢
              exact hc
      · rintro ⟨a, hva, t, ht, rfl⟩ c
        by_cases hca : c = a
        · subst hca
          have := ht c
          simp only [Function.update_self] at this
          simp only [List.count_cons_self]
          omega
        · have := ht c
          simp only [Function.update_of_ne hca] at this
          simp only [List.count_cons, beq_iff_eq, Ne.symm hca, ite_false, add_zero]
          exact this
    rw [hbiUnion, Finset.card_biUnion]
    · apply Finset.sum_congr rfl
      intro a ha
      have hva : 0 < v a := (Finset.mem_filter.mp ha).2
      rw [Finset.card_image_of_injective _ (fun _ _ h => (List.cons.inj h).2)]
      apply ih
      have h1 := Finset.add_sum_erase Finset.univ v (Finset.mem_univ a)
      have h2 := Finset.add_sum_erase Finset.univ (Function.update v a (v a - 1)) (Finset.mem_univ a)
      have hrest : ∑ c ∈ Finset.univ.erase a, Function.update v a (v a - 1) c =
          ∑ c ∈ Finset.univ.erase a, v c := by
        apply Finset.sum_congr rfl
        intro c hc
        simp [Function.update_of_ne (Finset.ne_of_mem_erase hc)]
      rw [Function.update_self, hrest] at h2
      omega
    · intro a _ b _ hab
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro w hw₁ hw₂
      rcases Finset.mem_image.mp hw₁ with ⟨t₁, _, rfl⟩
      rcases Finset.mem_image.mp hw₂ with ⟨t₂, _, h⟩
      exact hab (List.cons.inj h).1.symm

theorem card_continuationsWithProfile {α : Type*} [Fintype α] [DecidableEq α]
    (y : List α) (v : α → ℕ) (hle : ∀ c : α, y.count c ≤ v c) :
    ((wordsWithProfile v).filter (fun w => y <+: w)).card =
      Nat.multinomial Finset.univ (fun c => v c - y.count c) := by
  rw [← card_wordsWithProfile]
  have heq : (wordsWithProfile v).filter (fun w => y <+: w) =
      (wordsWithProfile (fun c => v c - y.count c)).image (fun u => y ++ u) := by
    ext w
    simp only [Finset.mem_filter, mem_wordsWithProfile, Finset.mem_image]
    constructor
    · rintro ⟨hw, ⟨u, rfl⟩⟩
      refine ⟨u, ?_, rfl⟩
      intro c
      have hc := hw c
      rw [List.count_append] at hc
      omega
    · rintro ⟨u, hu, rfl⟩
      refine ⟨?_, ⟨u, rfl⟩⟩
      intro c
      rw [List.count_append, hu c]
      exact Nat.add_sub_of_le (hle c)
  rw [heq, Finset.card_image_of_injective _ (fun _ _ h => List.append_cancel_left h)]

/-! ### 2. Prefix-tree criterion (Section 5) -/

theorem card_blocked_by_prefixCode {α : Type*} [Fintype α] [DecidableEq α]
    (Y : Finset (List α)) (hY : IsPrefixCode (Y : Set (List α))) (v : α → ℕ) :
    ((wordsWithProfile v).filter (fun w => ∃ y ∈ Y, y <+: w)).card =
      ∑ y ∈ Y.filter (fun y => ∀ c : α, y.count c ≤ v c),
        Nat.multinomial Finset.univ (fun c => v c - y.count c) := by
  let Yle := Y.filter (fun y => ∀ c : α, y.count c ≤ v c)
  have hbiUnion : (wordsWithProfile v).filter (fun w => ∃ y ∈ Y, y <+: w) =
      Yle.biUnion (fun y => (wordsWithProfile v).filter (fun w => y <+: w)) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_biUnion, Yle]
    constructor
    · rintro ⟨hw, ⟨y, hyY, hpref⟩⟩
      refine ⟨y, ⟨hyY, ?_⟩, hw, hpref⟩
      intro c
      obtain ⟨s, hs⟩ := hpref
      have hwc := mem_wordsWithProfile.mp hw c
      rw [← hs, List.count_append] at hwc
      omega
    · rintro ⟨y, ⟨hyY, _⟩, hw, hpref⟩
      exact ⟨hw, ⟨y, hyY, hpref⟩⟩
  rw [hbiUnion, Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro y hy
    exact card_continuationsWithProfile y v (Finset.mem_filter.mp hy).2
  · intro y₁ hy₁ y₂ hy₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro w hw₁ hw₂
    have hp₁ : y₁ <+: w := (Finset.mem_filter.mp hw₁).2
    have hp₂ : y₂ <+: w := (Finset.mem_filter.mp hw₂).2
    have hmem₁ : y₁ ∈ (Y : Set (List α)) := (Finset.mem_filter.mp hy₁).1
    have hmem₂ : y₂ ∈ (Y : Set (List α)) := (Finset.mem_filter.mp hy₂).1
    obtain ⟨s₁, hs₁⟩ := hp₁
    obtain ⟨s₂, hs₂⟩ := hp₂
    have heq : y₁ ++ s₁ = y₂ ++ s₂ := hs₁.trans hs₂.symm
    rcases List.append_eq_append_iff.mp heq with ⟨k, rfl, _⟩ | ⟨k, rfl, _⟩
    · exact hne (hY.2 y₁ hmem₁ (y₁ ++ k) hmem₂ ⟨k, rfl⟩)
    · exact hne (hY.2 y₂ hmem₂ (y₂ ++ k) hmem₁ ⟨k, rfl⟩).symm

theorem treeExcess_eq_of_equiv {α : Type*} [Fintype α] [DecidableEq α]
    {W Y : Finset (List α)}
    (heq : IsCommutativelyEquiv (W : Set (List α)) (Y : Set (List α)))
    (v : α → ℕ) :
    treeExcess W v = treeExcess Y v := by
  obtain ⟨e, he⟩ := heq
  unfold treeExcess
  congr 1
  refine Finset.sum_bij (fun w hw => (e ⟨w, (Finset.mem_filter.mp hw).1⟩ : List α)) ?_ ?_ ?_ ?_
  · intro w hw
    rcases Finset.mem_filter.mp hw with ⟨hwW, hle⟩
    refine Finset.mem_filter.mpr ⟨(e ⟨w, hwW⟩).2, fun c => ?_⟩
    rw [he ⟨w, hwW⟩ c]
    exact hle c
  · intro w₁ hw₁ w₂ hw₂ h
    have h1 := (Finset.mem_filter.mp hw₁).1
    have h2 := (Finset.mem_filter.mp hw₂).1
    have he' : e ⟨w₁, h1⟩ = e ⟨w₂, h2⟩ := Subtype.ext h
    exact congrArg Subtype.val (e.injective he')
  · intro y hy
    rcases Finset.mem_filter.mp hy with ⟨hyY, hle⟩
    let w := e.symm ⟨y, hyY⟩
    refine ⟨w.1, Finset.mem_filter.mpr ⟨w.2, fun c => ?_⟩, ?_⟩
    · have hc := he w c
      have hval : (e w : List α) = y := by simp [w]
      rw [hval] at hc
      rw [← hc]
      exact hle c
    · simp [w]
  · intro w hw
    have hwW := (Finset.mem_filter.mp hw).1
    congr 1
    apply congrArg (Nat.multinomial Finset.univ)
    funext c
    rw [he ⟨w, hwW⟩ c]

/-- **Section 5 (Prefix-tree criterion)**: Over any finite alphabet `α`, a finite set `W` of
nonempty words is commutatively equivalent to a prefix code if and only if every coefficient
`treeExcess W v` is nonnegative. -/
theorem prefix_tree_criterion {α : Type*} [Fintype α] [DecidableEq α]
    (W : Finset (List α)) (hne : ∀ w ∈ W, w ≠ []) :
    IsCommutativelyPrefix (W : Set (List α)) ↔
      ∀ v : α → ℕ, 0 ≤ treeExcess W v := by
  constructor
  · rintro ⟨Y, hYpref, heq⟩ v
    obtain ⟨e, he⟩ := heq
    have hYfin : Y.Finite := by
      have : Finite (W : Set (List α)) := W.finite_toSet.to_subtype
      exact Set.finite_coe_iff.mp (Finite.of_equiv _ e)
    let Yf : Finset (List α) := hYfin.toFinset
    have hYf_coe : (Yf : Set (List α)) = Y := Set.Finite.coe_toFinset hYfin
    have hYf_pref : IsPrefixCode (Yf : Set (List α)) := hYf_coe.symm ▸ hYpref
    have hYf_eq : IsCommutativelyEquiv (W : Set (List α)) (Yf : Set (List α)) :=
      hYf_coe.symm ▸ ⟨e, he⟩
    rw [treeExcess_eq_of_equiv hYf_eq v]
    unfold treeExcess
    rw [← Nat.cast_sum, ← card_blocked_by_prefixCode Yf hYf_pref v, ← card_wordsWithProfile v]
    have hcard : ((wordsWithProfile v).filter (fun w => ∃ y ∈ Yf, y <+: w)).card ≤
        (wordsWithProfile v).card := Finset.card_filter_le _ _
    omega
  · intro hnonneg
    have hstep : ∀ n : ℕ, ∃ Y : Finset (List α),
        IsPrefixCode (Y : Set (List α)) ∧
        (∀ y ∈ Y, y.length ≤ n) ∧
        ∀ v : α → ℕ, ∑ c : α, v c ≤ n →
          (Y.filter (fun y => ∀ c : α, y.count c = v c)).card =
          (W.filter (fun w => ∀ c : α, w.count c = v c)).card := by
      intro n
      induction n with
      | zero =>
        refine ⟨∅, ⟨by simp, by simp⟩, by simp, ?_⟩
        intro v hv
        have hW0 : W.filter (fun w => ∀ c : α, w.count c = v c) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro w hw hcnt
          have hlen : w.length = 0 := by
            rw [← list_sum_count w]
            have : ∑ c : α, w.count c = ∑ c : α, v c := Finset.sum_congr rfl fun c _ => hcnt c
            omega
          exact hne w hw (List.length_eq_zero_iff.mp hlen)
        simp [hW0]
      | succ n ih =>
        obtain ⟨Yn, hYn_pref, hYn_len, hYn_cnt⟩ := ih
        let P_next : Finset (α → ℕ) :=
          (Fintype.piFinset fun _ : α => Finset.range (n + 2)).filter
            fun v => ∑ c : α, v c = n + 1
        have hmem_Pnext : ∀ v : α → ℕ, v ∈ P_next ↔ ∑ c : α, v c = n + 1 := by
          intro v
          simp only [P_next, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
          constructor
          · exact And.right
          · intro hsum
            refine ⟨fun c => ?_, hsum⟩
            have := Finset.single_le_sum (f := v) (fun _ _ => Nat.zero_le _) (Finset.mem_univ c)
            omega
        have hex_pick : ∀ v : α → ℕ, ∑ c : α, v c = n + 1 →
            ∃ S : Finset (List α),
              S ⊆ (wordsWithProfile v).filter (fun w => ∀ y ∈ Yn, ¬ (y <+: w)) ∧
              S.card = (W.filter (fun w => ∀ c : α, w.count c = v c)).card := by
          intro v hv
          apply Finset.exists_subset_card_eq
          let avail := (wordsWithProfile v).filter (fun w => ∀ y ∈ Yn, ¬ (y <+: w))
          let blocked := (wordsWithProfile v).filter (fun w => ∃ y ∈ Yn, y <+: w)
          have hpart : avail.card + blocked.card = (wordsWithProfile v).card := by
            have h1 := Finset.card_filter_add_card_filter_not
              (s := wordsWithProfile v) (p := fun w => ∃ y ∈ Yn, y <+: w)
            have hav : avail = (wordsWithProfile v).filter (fun w => ¬ ∃ y ∈ Yn, y <+: w) := by
              ext w; simp [avail]
            rw [hav]
            change ((wordsWithProfile v).filter (fun w => ¬ ∃ y ∈ Yn, y <+: w)).card +
                ((wordsWithProfile v).filter (fun w => ∃ y ∈ Yn, y <+: w)).card =
                (wordsWithProfile v).card
            omega
          have hblk : blocked.card =
              ∑ y ∈ Yn.filter (fun y => ∀ c : α, y.count c ≤ v c),
                Nat.multinomial Finset.univ (fun c => v c - y.count c) :=
            card_blocked_by_prefixCode Yn hYn_pref v
          have hsum_eq :
              (∑ y ∈ Yn.filter (fun y => ∀ c : α, y.count c ≤ v c),
                Nat.multinomial Finset.univ (fun c => v c - y.count c)) =
              ∑ w ∈ W.filter (fun w => w.length ≤ n ∧ ∀ c : α, w.count c ≤ v c),
                Nat.multinomial Finset.univ (fun c => v c - w.count c) := by
            let Bv : Finset (α → ℕ) :=
              (Fintype.piFinset fun c : α => Finset.range (v c + 1)).filter
                fun u => ∑ c : α, u c ≤ n
            have hmapsY : ∀ y ∈ Yn.filter (fun y => ∀ c : α, y.count c ≤ v c),
                (fun c => y.count c) ∈ Bv := by
              intro y hy
              rcases Finset.mem_filter.mp hy with ⟨hyYn, hle⟩
              refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun c =>
                Finset.mem_range.mpr (Nat.lt_succ_of_le (hle c))), ?_⟩
              rw [list_sum_count y]
              exact hYn_len y hyYn
            have hmapsW : ∀ w ∈ W.filter (fun w => w.length ≤ n ∧ ∀ c : α, w.count c ≤ v c),
                (fun c => w.count c) ∈ Bv := by
              intro w hw
              rcases Finset.mem_filter.mp hw with ⟨_, hwlen, hle⟩
              refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun c =>
                Finset.mem_range.mpr (Nat.lt_succ_of_le (hle c))), ?_⟩
              rw [list_sum_count w]
              exact hwlen
            rw [← Finset.sum_fiberwise_of_maps_to hmapsY, ← Finset.sum_fiberwise_of_maps_to hmapsW]
            apply Finset.sum_congr rfl
            intro u hu
            have hu_len : ∑ c : α, u c ≤ n := (Finset.mem_filter.mp hu).2
            have hu_le : ∀ c : α, u c ≤ v c := fun c =>
              Nat.le_of_lt_succ (Finset.mem_range.mp (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hu).1 c))
            have hfibY : (Yn.filter (fun y => ∀ c : α, y.count c ≤ v c)).filter
                (fun y => (fun c => y.count c) = u) =
                Yn.filter (fun y => ∀ c : α, y.count c = u c) := by
              ext y
              simp only [Finset.mem_filter, funext_iff]
              exact ⟨fun ⟨⟨h1, _⟩, h3⟩ => ⟨h1, h3⟩,
                     fun ⟨h1, h2⟩ => ⟨⟨h1, fun c => by rw [h2 c]; exact hu_le c⟩, h2⟩⟩
            have hfibW : (W.filter (fun w => w.length ≤ n ∧ ∀ c : α, w.count c ≤ v c)).filter
                (fun w => (fun c => w.count c) = u) =
                W.filter (fun w => ∀ c : α, w.count c = u c) := by
              ext w
              simp only [Finset.mem_filter, funext_iff]
              refine ⟨fun ⟨⟨h1, _⟩, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h2⟩ => ⟨⟨h1, ?_, ?_⟩, h2⟩⟩
              · rw [← list_sum_count w]
                have : ∑ c : α, w.count c = ∑ c : α, u c := Finset.sum_congr rfl fun c _ => h2 c
                omega
              · intro c; rw [h2 c]; exact hu_le c
            rw [hfibY, hfibW]
            have hconstY : ∀ y ∈ Yn.filter (fun y => ∀ c : α, y.count c = u c),
                Nat.multinomial Finset.univ (fun c => v c - y.count c) =
                Nat.multinomial Finset.univ (fun c => v c - u c) := by
              intro y hy
              apply congrArg (Nat.multinomial Finset.univ)
              funext c; rw [(Finset.mem_filter.mp hy).2 c]
            have hconstW : ∀ w ∈ W.filter (fun w => ∀ c : α, w.count c = u c),
                Nat.multinomial Finset.univ (fun c => v c - w.count c) =
                Nat.multinomial Finset.univ (fun c => v c - u c) := by
              intro w hw
              apply congrArg (Nat.multinomial Finset.univ)
              funext c; rw [(Finset.mem_filter.mp hw).2 c]
            rw [Finset.sum_congr rfl hconstY, Finset.sum_congr rfl hconstW,
              Finset.sum_const, Finset.sum_const, hYn_cnt u hu_len]
          have hsplit : W.filter (fun w => ∀ c : α, w.count c ≤ v c) =
              W.filter (fun w => w.length ≤ n ∧ ∀ c : α, w.count c ≤ v c) ∪
              W.filter (fun w => ∀ c : α, w.count c = v c) := by
            ext w
            simp only [Finset.mem_filter, Finset.mem_union]
            constructor
            · rintro ⟨hwW, hle⟩
              have hlen_le : w.length ≤ n + 1 := by
                rw [← list_sum_count w, ← hv]
                exact Finset.sum_le_sum fun c _ => hle c
              by_cases hlen : w.length ≤ n
              · left; exact ⟨hwW, hlen, hle⟩
              · right
                refine ⟨hwW, fun c => ?_⟩
                have hlen_eq : ∑ c' : α, w.count c' = ∑ c' : α, v c' := by
                  rw [list_sum_count w]; omega
                by_contra hne_c
                have hlt_c : w.count c < v c := lt_of_le_of_ne (hle c) hne_c
                have hlt_sum := Finset.sum_lt_sum (fun c' _ => hle c') ⟨c, Finset.mem_univ c, hlt_c⟩
                omega
            · rintro (⟨hwW, _, hle⟩ | ⟨hwW, heq⟩)
              · exact ⟨hwW, hle⟩
              · exact ⟨hwW, fun c => le_of_eq (heq c)⟩
          have hdisj : Disjoint
              (W.filter (fun w => w.length ≤ n ∧ ∀ c : α, w.count c ≤ v c))
              (W.filter (fun w => ∀ c : α, w.count c = v c)) := by
            rw [Finset.disjoint_left]
            intro w h1 h2
            have hlen1 : w.length ≤ n := (Finset.mem_filter.mp h1).2.1
            have hcnt2 : ∀ c, w.count c = v c := (Finset.mem_filter.mp h2).2
            have hlen2 : w.length = n + 1 := by
              rw [← list_sum_count w]
              rw [Finset.sum_congr rfl fun c _ => hcnt2 c]; exact hv
            omega
          have hW_exact_sum :
              (∑ w ∈ W.filter (fun w => ∀ c : α, w.count c = v c),
                Nat.multinomial Finset.univ (fun c => v c - w.count c)) =
              (W.filter (fun w => ∀ c : α, w.count c = v c)).card := by
            have h1 : ∀ w ∈ W.filter (fun w => ∀ c : α, w.count c = v c),
                Nat.multinomial Finset.univ (fun c => v c - w.count c) = 1 := by
              intro w hw
              have h0 : (fun c => v c - w.count c) = (fun _ => 0) := by
                funext c; rw [(Finset.mem_filter.mp hw).2 c, Nat.sub_self]
              rw [h0]
              exact multinomial_zero_fun
            rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]
          have hexcess := hnonneg v
          unfold treeExcess at hexcess
          have htot :
              (∑ w ∈ W.filter (fun w => ∀ c : α, w.count c ≤ v c),
                Nat.multinomial Finset.univ (fun c => v c - w.count c)) =
              blocked.card + (W.filter (fun w => ∀ c : α, w.count c = v c)).card := by
            rw [hsplit, Finset.sum_union hdisj, hblk, hsum_eq, hW_exact_sum]
          have htotZ :
              (∑ w ∈ W.filter (fun w => ∀ c : α, w.count c ≤ v c),
                (Nat.multinomial Finset.univ (fun c => v c - w.count c) : ℤ)) =
              (blocked.card : ℤ) + ((W.filter (fun w => ∀ c : α, w.count c = v c)).card : ℤ) := by
            rw [← Nat.cast_sum, htot, Nat.cast_add]
          rw [htotZ, ← card_wordsWithProfile v] at hexcess
          change (W.filter (fun w => ∀ c : α, w.count c = v c)).card ≤ avail.card
          omega
        let pick : (α → ℕ) → Finset (List α) := fun v =>
          if h : ∑ c : α, v c = n + 1 then Classical.choose (hex_pick v h) else ∅
        have hpick_sub : ∀ v, ∑ c : α, v c = n + 1 →
            pick v ⊆ (wordsWithProfile v).filter (fun w => ∀ y ∈ Yn, ¬ (y <+: w)) := by
          intro v hv
          simp only [pick, hv, dite_true]
          exact (Classical.choose_spec (hex_pick v hv)).1
        have hpick_card : ∀ v, ∑ c : α, v c = n + 1 →
            (pick v).card = (W.filter (fun w => ∀ c : α, w.count c = v c)).card := by
          intro v hv
          simp only [pick, hv, dite_true]
          exact (Classical.choose_spec (hex_pick v hv)).2
        let Y_new : Finset (List α) := P_next.biUnion pick
        let Y_next : Finset (List α) := Yn ∪ Y_new
        have hnew_prop : ∀ w ∈ Y_new,
            w.length = n + 1 ∧ (∀ y ∈ Yn, ¬ (y <+: w)) := by
          intro w hw
          rcases Finset.mem_biUnion.mp hw with ⟨v, hvP, hwv⟩
          have hv : ∑ c : α, v c = n + 1 := (hmem_Pnext v).mp hvP
          have hmem := hpick_sub v hv hwv
          rcases Finset.mem_filter.mp hmem with ⟨hwprof, hunblk⟩
          refine ⟨?_, hunblk⟩
          rw [← list_sum_count w]
          rw [Finset.sum_congr rfl fun c _ => mem_wordsWithProfile.mp hwprof c]
          exact hv
        refine ⟨Y_next, ?_, ?_, ?_⟩
        · constructor
          · intro w hw
            rcases Finset.mem_union.mp hw with hw | hw
            · exact hYn_pref.1 w hw
            · have hlen := (hnew_prop w hw).1
              intro h0; rw [h0] at hlen; simp at hlen
          · intro u hu v hv huv
            rcases Finset.mem_union.mp hu with hu | hu <;>
              rcases Finset.mem_union.mp hv with hv | hv
            · exact hYn_pref.2 u hu v hv huv
            · exact absurd huv ((hnew_prop v hv).2 u hu)
            · exfalso
              have hu_len := (hnew_prop u hu).1
              have hv_len := hYn_len v hv
              have hle := huv.length_le
              omega
            · have hu_len := (hnew_prop u hu).1
              have hv_len := (hnew_prop v hv).1
              obtain ⟨s, hs⟩ := huv
              have hs0 : s = [] := by
                have := congrArg List.length hs
                rw [List.length_append] at this
                exact List.length_eq_zero_iff.mp (by omega)
              rw [hs0, List.append_nil] at hs
              exact hs
        · intro y hy
          rcases Finset.mem_union.mp hy with hy | hy
          · exact Nat.le_succ_of_le (hYn_len y hy)
          · exact le_of_eq (hnew_prop y hy).1
        · intro v hv
          by_cases hv_le : ∑ c : α, v c ≤ n
          · have hfilt : Y_next.filter (fun y => ∀ c : α, y.count c = v c) =
                Yn.filter (fun y => ∀ c : α, y.count c = v c) := by
              ext y
              simp only [Y_next, Finset.mem_filter, Finset.mem_union]
              constructor
              · rintro ⟨hy | hy, hcnt⟩
                · exact ⟨hy, hcnt⟩
                · exfalso
                  have hlen := (hnew_prop y hy).1
                  rw [← list_sum_count y] at hlen
                  have hsum : ∑ c : α, y.count c = ∑ c : α, v c :=
                    Finset.sum_congr rfl fun c _ => hcnt c
                  omega
              · rintro ⟨hy, hcnt⟩
                exact ⟨Or.inl hy, hcnt⟩
            rw [hfilt]
            exact hYn_cnt v hv_le
          · have hv_eq : ∑ c : α, v c = n + 1 := by omega
            have hfilt : Y_next.filter (fun y => ∀ c : α, y.count c = v c) = pick v := by
              ext y
              simp only [Y_next, Finset.mem_filter, Finset.mem_union]
              constructor
              · rintro ⟨hy | hy, hcnt⟩
                · exfalso
                  have hlen := hYn_len y hy
                  rw [← list_sum_count y] at hlen
                  have hsum : ∑ c : α, y.count c = ∑ c : α, v c :=
                    Finset.sum_congr rfl fun c _ => hcnt c
                  omega
                · rcases Finset.mem_biUnion.mp hy with ⟨v', hv'P, hy'⟩
                  have hv' : ∑ c : α, v' c = n + 1 := (hmem_Pnext v').mp hv'P
                  have hyprof := (Finset.mem_filter.mp (hpick_sub v' hv' hy')).1
                  have hveq : v' = v := by
                    funext c
                    exact (mem_wordsWithProfile.mp hyprof c).symm.trans (hcnt c)
                  rwa [← hveq]
              · intro hy
                have hmem := hpick_sub v hv_eq hy
                have hyprof := (Finset.mem_filter.mp hmem).1
                refine ⟨Or.inr (Finset.mem_biUnion.mpr ⟨v, (hmem_Pnext v).mpr hv_eq, hy⟩),
                  mem_wordsWithProfile.mp hyprof⟩
            rw [hfilt]
            exact hpick_card v hv_eq
    let N := W.sup List.length
    obtain ⟨Y, hYpref, hYlen, hYcnt⟩ := hstep N
    refine ⟨(Y : Set (List α)), hYpref, ?_⟩
    have hcnt_all : ∀ v : α → ℕ,
        (Y.filter (fun y => ∀ c : α, y.count c = v c)).card =
        (W.filter (fun w => ∀ c : α, w.count c = v c)).card := by
      intro v
      by_cases hv : ∑ c : α, v c ≤ N
      · exact hYcnt v hv
      · have hY0 : Y.filter (fun y => ∀ c : α, y.count c = v c) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro y hy hcnt
          have hlen := hYlen y hy
          rw [← list_sum_count y] at hlen
          have hsum : ∑ c : α, y.count c = ∑ c : α, v c :=
            Finset.sum_congr rfl fun c _ => hcnt c
          omega
        have hW0 : W.filter (fun w => ∀ c : α, w.count c = v c) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro w hw hcnt
          have hlen : w.length ≤ N := Finset.le_sup (f := List.length) hw
          rw [← list_sum_count w] at hlen
          have hsum : ∑ c : α, w.count c = ∑ c : α, v c :=
            Finset.sum_congr rfl fun c _ => hcnt c
          omega
        simp [hY0, hW0]
    let equivFib (v : α → ℕ) :
        {w : List α // w ∈ W.filter (fun w => ∀ c : α, w.count c = v c)} ≃
        {y : List α // y ∈ Y.filter (fun y => ∀ c : α, y.count c = v c)} :=
      Fintype.equivOfCardEq (by simp [hcnt_all v])
    let toY : ↥(W : Set (List α)) → ↥(Y : Set (List α)) := fun w =>
      let v : α → ℕ := fun c => (w : List α).count c
      let y := equivFib v ⟨w.1, Finset.mem_filter.mpr ⟨w.2, fun _ => rfl⟩⟩
      ⟨y.1, (Finset.mem_filter.mp y.2).1⟩
    let toW : ↥(Y : Set (List α)) → ↥(W : Set (List α)) := fun y =>
      let v : α → ℕ := fun c => (y : List α).count c
      let w := (equivFib v).symm ⟨y.1, Finset.mem_filter.mpr ⟨y.2, fun _ => rfl⟩⟩
      ⟨w.1, (Finset.mem_filter.mp w.2).1⟩
    have htoY_cnt : ∀ (w : ↥(W : Set (List α))) (c : α),
        (toY w : List α).count c = (w : List α).count c := by
      intro w c
      exact (Finset.mem_filter.mp (equivFib (fun c => (w : List α).count c)
        ⟨w.1, Finset.mem_filter.mpr ⟨w.2, fun _ => rfl⟩⟩).2).2 c
    have htoW_cnt : ∀ (y : ↥(Y : Set (List α))) (c : α),
        (toW y : List α).count c = (y : List α).count c := by
      intro y c
      exact (Finset.mem_filter.mp ((equivFib (fun c => (y : List α).count c)).symm
        ⟨y.1, Finset.mem_filter.mpr ⟨y.2, fun _ => rfl⟩⟩).2).2 c
    refine ⟨⟨toY, toW, ?_, ?_⟩, htoY_cnt⟩
    · intro w
      have hv : (fun c => (toY w : List α).count c) = (fun c => (w : List α).count c) :=
        funext (htoY_cnt w)
      apply Subtype.ext
      dsimp only [toW, toY]
      have h2 : ∀ (v₁ v₂ : α → ℕ) (h : v₁ = v₂)
          (x : {w // w ∈ W.filter (fun w => ∀ c, w.count c = v₁ c)})
          (hy : (equivFib v₁ x).1 ∈ Y.filter (fun y => ∀ c, y.count c = v₂ c)),
          ((equivFib v₂).symm ⟨(equivFib v₁ x).1, hy⟩).1 = x.1 := by
        rintro v₁ _ rfl x hy
        have heq : (⟨(equivFib v₁ x).1, hy⟩ : _) = equivFib v₁ x := Subtype.ext rfl
        rw [heq, Equiv.symm_apply_apply]
      exact h2 (fun c => (w : List α).count c) (fun c => (toY w : List α).count c) hv.symm
        ⟨w.1, Finset.mem_filter.mpr ⟨w.2, fun _ => rfl⟩⟩ _
    · intro y
      have hv : (fun c => (toW y : List α).count c) = (fun c => (y : List α).count c) :=
        funext (htoW_cnt y)
      apply Subtype.ext
      dsimp only [toY, toW]
      have h2 : ∀ (v₁ v₂ : α → ℕ) (h : v₁ = v₂)
          (x : {y // y ∈ Y.filter (fun y => ∀ c, y.count c = v₁ c)})
          (hw : ((equivFib v₁).symm x).1 ∈ W.filter (fun w => ∀ c, w.count c = v₂ c)),
          (equivFib v₂ ⟨((equivFib v₁).symm x).1, hw⟩).1 = x.1 := by
        rintro v₁ _ rfl x hw
        have heq : (⟨((equivFib v₁).symm x).1, hw⟩ : _) = (equivFib v₁).symm x := Subtype.ext rfl
        rw [heq, Equiv.apply_symm_apply]
      exact h2 (fun c => (y : List α).count c) (fun c => (toW y : List α).count c) hv.symm
        ⟨y.1, Finset.mem_filter.mpr ⟨y.2, fun _ => rfl⟩⟩ _

/-! ### 3. Commutative formal power series calculus -/

abbrev CommSeries (α : Type*) := (α → ℕ) → ℤ

def boxFinset {α : Type*} [Fintype α] [DecidableEq α] (v : α → ℕ) : Finset (α → ℕ) :=
  Fintype.piFinset fun c => Finset.range (v c + 1)

theorem mem_boxFinset {α : Type*} [Fintype α] [DecidableEq α] {v u : α → ℕ} :
    u ∈ boxFinset v ↔ ∀ c : α, u c ≤ v c := by
  simp [boxFinset]

def csOne {α : Type*} [DecidableEq α] [Fintype α] : CommSeries α :=
  fun v => if v = 0 then 1 else 0

def csAdd {α : Type*} (F G : CommSeries α) : CommSeries α :=
  fun v => F v + G v

def csSub {α : Type*} (F G : CommSeries α) : CommSeries α :=
  fun v => F v - G v

def csMul {α : Type*} [Fintype α] [DecidableEq α] (F G : CommSeries α) : CommSeries α :=
  fun v => ∑ u ∈ boxFinset v, F u * G (fun c => v c - u c)

def csPow {α : Type*} [Fintype α] [DecidableEq α] (F : CommSeries α) : ℕ → CommSeries α
  | 0 => csOne
  | r + 1 => csMul F (csPow F r)

def csD {α : Type*} [Fintype α] [DecidableEq α] : CommSeries α :=
  fun v => if v = 0 then 1 else if ∃ c : α, v = Pi.single c 1 then -1 else 0

def csMult {α : Type*} [Fintype α] [DecidableEq α] : CommSeries α :=
  fun v => (Nat.multinomial Finset.univ v : ℤ)

def csHist {α : Type*} [Fintype α] [DecidableEq α] (W : Finset (List α)) : CommSeries α :=
  fun v => ((W.filter (fun w : List α => ∀ c : α, w.count c = v c)).card : ℤ)

theorem csMul_comm {α : Type*} [Fintype α] [DecidableEq α] (F G : CommSeries α) :
    csMul F G = csMul G F := by
  funext v
  unfold csMul
  refine Finset.sum_bij (fun u _ => fun c => v c - u c) ?_ ?_ ?_ ?_
  · intro u hu
    rw [mem_boxFinset] at hu ⊢
    intro c; exact Nat.sub_le _ _
  · intro u₁ hu₁ u₂ hu₂ h
    rw [mem_boxFinset] at hu₁ hu₂
    funext c
    have hc := congrFun h c
    have := hu₁ c; have := hu₂ c
    omega
  · intro w hw
    rw [mem_boxFinset] at hw
    refine ⟨fun c => v c - w c, mem_boxFinset.mpr (fun c => Nat.sub_le _ _), ?_⟩
    funext c
    dsimp only
    have := hw c
    omega
  · intro u hu
    rw [mem_boxFinset] at hu
    have hsub : (fun c => v c - (v c - u c)) = u := by
      funext c; have := hu c; omega
    rw [hsub, mul_comm]

theorem csOne_mul {α : Type*} [Fintype α] [DecidableEq α] (F : CommSeries α) :
    csMul csOne F = F := by
  funext v
  unfold csMul csOne
  rw [Finset.sum_eq_single (0 : α → ℕ)]
  · simp
  · intro u _ hu; simp [hu]
  · intro h; exact absurd (mem_boxFinset.mpr fun _ => Nat.zero_le _) h

theorem csMul_one {α : Type*} [Fintype α] [DecidableEq α] (F : CommSeries α) :
    csMul F csOne = F := by
  rw [csMul_comm, csOne_mul]

theorem csMul_add {α : Type*} [Fintype α] [DecidableEq α] (F G H : CommSeries α) :
    csMul F (csAdd G H) = csAdd (csMul F G) (csMul F H) := by
  funext v
  simp only [csMul, csAdd, mul_add, Finset.sum_add_distrib]

theorem csAdd_mul {α : Type*} [Fintype α] [DecidableEq α] (F G H : CommSeries α) :
    csMul (csAdd F G) H = csAdd (csMul F H) (csMul G H) := by
  funext v
  simp only [csMul, csAdd, add_mul, Finset.sum_add_distrib]

theorem csMul_sub {α : Type*} [Fintype α] [DecidableEq α] (F G H : CommSeries α) :
    csMul F (csSub G H) = csSub (csMul F G) (csMul F H) := by
  funext v
  simp only [csMul, csSub, mul_sub, Finset.sum_sub_distrib]

theorem csSub_mul {α : Type*} [Fintype α] [DecidableEq α] (F G H : CommSeries α) :
    csMul (csSub F G) H = csSub (csMul F H) (csMul G H) := by
  funext v
  simp only [csMul, csSub, sub_mul, Finset.sum_sub_distrib]

theorem csMul_assoc {α : Type*} [Fintype α] [DecidableEq α] (F G H : CommSeries α) :
    csMul (csMul F G) H = csMul F (csMul G H) := by
  funext v
  unfold csMul
  let S : Finset ((α → ℕ) × (α → ℕ)) :=
    (boxFinset v ×ˢ boxFinset v).filter fun p => ∀ c : α, p.1 c + p.2 c ≤ v c
  have hlhs :
      (∑ w ∈ boxFinset v, (∑ u ∈ boxFinset w, F u * G (fun c => w c - u c)) *
          H (fun c => v c - w c)) =
      ∑ p ∈ S, F p.1 * G p.2 * H (fun c => v c - (p.1 c + p.2 c)) := by
    simp_rw [Finset.sum_mul]
    rw [← Finset.sum_sigma (f := fun x : Σ _w : α → ℕ, α → ℕ =>
      (F x.2 * G (fun c => x.1 c - x.2 c)) * H (fun c => v c - x.1 c))]
    refine Finset.sum_bij (fun x _ => (x.2, fun c => x.1 c - x.2 c)) ?_ ?_ ?_ ?_
    · intro x hx
      rcases Finset.mem_sigma.mp hx with ⟨hx1, hx2⟩
      rw [mem_boxFinset] at hx1 hx2
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
      · exact mem_boxFinset.mpr fun c => le_trans (hx2 c) (hx1 c)
      · exact mem_boxFinset.mpr fun c => le_trans (Nat.sub_le _ _) (hx1 c)
      · intro c; dsimp only; have := hx1 c; have := hx2 c; omega
    · intro x₁ hx₁ x₂ hx₂ h
      rcases Finset.mem_sigma.mp hx₁ with ⟨hx₁1, hx₁2⟩
      rcases Finset.mem_sigma.mp hx₂ with ⟨hx₂1, hx₂2⟩
      rw [mem_boxFinset] at hx₁1 hx₁2 hx₂1 hx₂2
      have hfst : x₁.2 = x₂.2 := congrArg Prod.fst h
      have hsnd : (fun c => x₁.1 c - x₁.2 c) = (fun c => x₂.1 c - x₂.2 c) := congrArg Prod.snd h
      have hx1eq : x₁.1 = x₂.1 := by
        funext c
        have hc1 := congrFun hfst c
        have hc2 := congrFun hsnd c
        have := hx₁2 c; have := hx₂2 c
        omega
      cases x₁; cases x₂
      simp only at hx1eq hfst
      subst hx1eq; subst hfst; rfl
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨_, hsum⟩
      let w : α → ℕ := fun c => p.1 c + p.2 c
      refine ⟨⟨w, p.1⟩, Finset.mem_sigma.mpr ⟨mem_boxFinset.mpr hsum,
        mem_boxFinset.mpr fun c => Nat.le_add_right _ _⟩, ?_⟩
      apply Prod.ext
      · rfl
      · funext c; simp [w]
    · intro x hx
      rcases Finset.mem_sigma.mp hx with ⟨_, hx2⟩
      rw [mem_boxFinset] at hx2
      congr 1
      apply congrArg H
      funext c; dsimp only; have := hx2 c; omega
  have hrhs :
      (∑ u ∈ boxFinset v, F u * ∑ w ∈ boxFinset (fun c => v c - u c),
          G w * H (fun c => (v c - u c) - w c)) =
      ∑ p ∈ S, F p.1 * G p.2 * H (fun c => v c - (p.1 c + p.2 c)) := by
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_sigma (f := fun x : Σ _u : α → ℕ, α → ℕ =>
      F x.1 * (G x.2 * H (fun c => (v c - x.1 c) - x.2 c)))]
    refine Finset.sum_bij (fun x _ => (x.1, x.2)) ?_ ?_ ?_ ?_
    · intro x hx
      rcases Finset.mem_sigma.mp hx with ⟨hx1, hx2⟩
      rw [mem_boxFinset] at hx1 hx2
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨mem_boxFinset.mpr hx1, ?_⟩, ?_⟩
      · exact mem_boxFinset.mpr fun c => by dsimp only; have := hx1 c; have := hx2 c; omega
      · intro c; dsimp only; have := hx1 c; have := hx2 c; omega
    · intro x₁ _ x₂ _ h
      cases x₁; cases x₂
      simp only [Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩; rfl
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨_, hsum⟩
      refine ⟨⟨p.1, p.2⟩, Finset.mem_sigma.mpr ⟨mem_boxFinset.mpr (fun c => by
        dsimp only; have := hsum c; omega), mem_boxFinset.mpr (fun c => by
        dsimp only; have := hsum c; omega)⟩, rfl⟩
    · intro x _
      rw [← mul_assoc]
      congr 1
      apply congrArg H
      funext c; exact Nat.sub_sub _ _ _
  exact hlhs.trans hrhs.symm

theorem csMul_left_cancel_of_const_one {α : Type*} [Fintype α] [DecidableEq α]
    {P F G : CommSeries α} (hP : P 0 = 1) (hEq : csMul P F = csMul P G) :
    F = G := by
  funext v
  induction hn : ∑ c : α, v c using Nat.strong_induction_on generalizing v with
  | ind n ih =>
    have hAt := congrFun hEq v
    unfold csMul at hAt
    have h0mem : (0 : α → ℕ) ∈ boxFinset v := mem_boxFinset.mpr fun _ => Nat.zero_le _
    rw [← Finset.add_sum_erase _ _ h0mem, ← Finset.add_sum_erase _ _ h0mem] at hAt
    simp only [Pi.zero_apply, Nat.sub_zero, hP, one_mul] at hAt
    have htail :
        (∑ u ∈ (boxFinset v).erase 0, P u * F (fun c => v c - u c)) =
        (∑ u ∈ (boxFinset v).erase 0, P u * G (fun c => v c - u c)) := by
      apply Finset.sum_congr rfl
      intro u hu
      have hu_ne : u ≠ 0 := (Finset.mem_erase.mp hu).1
      have hu_le : ∀ c : α, u c ≤ v c := mem_boxFinset.mp (Finset.mem_erase.mp hu).2
      have hpos_u : 0 < ∑ c : α, u c := by
        by_contra h0
        apply hu_ne
        funext c
        have := Finset.single_le_sum (f := u) (fun _ _ => Nat.zero_le _) (Finset.mem_univ c)
        change u c = 0
        omega
      have hlt : ∑ c : α, (v c - u c) < n := by
        have hsum_add : (∑ c : α, (v c - u c)) + ∑ c : α, u c = ∑ c : α, v c := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro c _
          exact Nat.sub_add_cancel (hu_le c)
        omega
      rw [ih _ hlt (fun c => v c - u c) rfl]
    have hAt' : F v + ∑ u ∈ (boxFinset v).erase 0, P u * F (fun c => v c - u c) =
        G v + ∑ u ∈ (boxFinset v).erase 0, P u * G (fun c => v c - u c) := hAt
    rw [htail] at hAt'
    omega

theorem csD_mul_csMult {α : Type*} [Fintype α] [DecidableEq α] :
    csMul (csD (α := α)) csMult = csOne := by
  funext v
  unfold csMul csD csMult csOne
  by_cases hv : v = 0
  · subst hv
    have hbox : boxFinset (0 : α → ℕ) = {0} := by
      ext u; rw [mem_boxFinset, Finset.mem_singleton]
      exact ⟨fun h => funext fun c => Nat.le_zero.mp (h c), fun h => h ▸ fun _ => le_rfl⟩
    simp only [hbox, Finset.sum_singleton, ite_true, Pi.zero_apply, Nat.sub_zero, one_mul]
    exact_mod_cast multinomial_zero_fun (α := α)
  · simp only [hv, ite_false]
    have hpos : 0 < ∑ c : α, v c := by
      by_contra h0
      apply hv
      funext c
      have := Finset.single_le_sum (f := v) (fun _ _ => Nat.zero_le _) (Finset.mem_univ c)
      change v c = 0
      omega
    have h0mem : (0 : α → ℕ) ∈ boxFinset v := mem_boxFinset.mpr fun _ => Nat.zero_le _
    rw [← Finset.add_sum_erase _ _ h0mem]
    simp only [ite_true, Pi.zero_apply, Nat.sub_zero, one_mul]
    have hsing :
        (∑ u ∈ (boxFinset v).erase 0,
          (if u = 0 then (1 : ℤ) else if ∃ c : α, u = Pi.single c 1 then -1 else 0) *
            (Nat.multinomial Finset.univ (fun c => v c - u c) : ℤ)) =
        -(∑ a ∈ Finset.univ.filter (fun c : α => 0 < v c),
            (Nat.multinomial Finset.univ (Function.update v a (v a - 1)) : ℤ)) := by
      rw [← Finset.sum_neg_distrib]
      have hsub :
          (∑ u ∈ (boxFinset v).erase 0,
            (if u = 0 then (1 : ℤ) else if ∃ c : α, u = Pi.single c 1 then -1 else 0) *
              (Nat.multinomial Finset.univ (fun c => v c - u c) : ℤ)) =
          ∑ u ∈ ((boxFinset v).erase 0).filter (fun u => ∃ c : α, u = Pi.single c 1),
            -(Nat.multinomial Finset.univ (fun c => v c - u c) : ℤ) := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro u hu
        have hu0 : u ≠ 0 := (Finset.mem_erase.mp hu).1
        simp only [hu0, ite_false]
        split_ifs <;> ring
      rw [hsub]
      symm
      refine Finset.sum_bij (fun a _ => Pi.single a 1) ?_ ?_ ?_ ?_
      · intro a ha
        have hva : 0 < v a := (Finset.mem_filter.mp ha).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨?_, mem_boxFinset.mpr ?_⟩, ⟨a, rfl⟩⟩
        · intro h0; have := congrFun h0 a; simp at this
        · intro c
          by_cases hca : c = a
          · subst hca; simp; omega
          · simp [Pi.single_eq_of_ne hca]
      · intro a₁ _ a₂ _ h
        by_contra hne
        have := congrFun h a₁
        simp [Pi.single_eq_of_ne hne] at this
      · intro u hu
        rcases Finset.mem_filter.mp hu with ⟨hu_er, ⟨a, rfl⟩⟩
        have hle := mem_boxFinset.mp (Finset.mem_erase.mp hu_er).2 a
        simp only [Pi.single_eq_same] at hle
        exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, by omega⟩, rfl⟩
      · intro a _
        congr 1
        apply congrArg (fun f => (Nat.multinomial Finset.univ f : ℤ))
        funext c
        by_cases hca : c = a
        · subst hca; simp
        · simp [Pi.single_eq_of_ne hca, Function.update_of_ne hca]
    rw [hsing, ← Nat.cast_sum, ← multinomial_pascal hpos, add_neg_cancel]

theorem treeExcess_eq_csMul {α : Type*} [Fintype α] [DecidableEq α]
    (W : Finset (List α)) :
    treeExcess W = csMul csMult (csSub csOne (csHist W)) := by
  funext v
  rw [csMul_sub, csMul_one, csMul_comm csMult (csHist W)]
  unfold csSub treeExcess csMult csMul csHist
  congr 1
  have hmaps : ∀ w ∈ W.filter (fun w => ∀ c : α, w.count c ≤ v c),
      (fun c => w.count c) ∈ boxFinset v := fun w hw =>
    mem_boxFinset.mpr (Finset.mem_filter.mp hw).2
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  apply Finset.sum_congr rfl
  intro u hu
  have hu_le : ∀ c : α, u c ≤ v c := mem_boxFinset.mp hu
  have hfib : (W.filter (fun w => ∀ c : α, w.count c ≤ v c)).filter
      (fun w => (fun c => w.count c) = u) =
      W.filter (fun w => ∀ c : α, w.count c = u c) := by
    ext w
    simp only [Finset.mem_filter, funext_iff]
    exact ⟨fun ⟨⟨h1, _⟩, h3⟩ => ⟨h1, h3⟩,
           fun ⟨h1, h2⟩ => ⟨⟨h1, fun c => by rw [h2 c]; exact hu_le c⟩, h2⟩⟩
  rw [hfib]
  have hconst : ∀ w ∈ W.filter (fun w => ∀ c : α, w.count c = u c),
      (Nat.multinomial Finset.univ (fun c => v c - w.count c) : ℤ) =
      (Nat.multinomial Finset.univ (fun c => v c - u c) : ℤ) := by
    intro w hw
    congr 1
    apply congrArg (Nat.multinomial Finset.univ)
    funext c; rw [(Finset.mem_filter.mp hw).2 c]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]

theorem csD_mul_treeExcess {α : Type*} [Fintype α] [DecidableEq α]
    (W : Finset (List α)) :
    csMul csD (treeExcess W) = csSub csOne (csHist W) := by
  rw [treeExcess_eq_csMul, ← csMul_assoc, csD_mul_csMult, csOne_mul]

theorem csHist_codePowFinset {α : Type*} [Fintype α] [DecidableEq α]
    (X : Finset (List α)) (hX : IsCode (X : Set (List α))) (r : ℕ) :
    csHist (codePowFinset X r) = csPow (csHist X) r := by
  induction r with
  | zero =>
    funext v
    unfold csHist csPow csOne codePowFinset
    by_cases hv : v = 0
    · subst hv
      have hfilt : ({[]} : Finset (List α)).filter (fun w => ∀ c : α, w.count c = 0) = {[]} := by
        ext w; simp only [Finset.mem_filter, Finset.mem_singleton, and_iff_left_iff_imp]
        rintro rfl c; simp
      simp [hfilt]
    · simp only [hv, ite_false]
      have hfilt : ({[]} : Finset (List α)).filter (fun w => ∀ c : α, w.count c = v c) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro w hw hcnt
        simp only [Finset.mem_singleton] at hw
        subst hw
        apply hv
        funext c
        simpa using (hcnt c).symm
      simp [hfilt]
  | succ r ih =>
    funext v
    rw [csPow, ← ih]
    unfold csHist csMul
    have hinj : Set.InjOn (fun p : List α × List α => p.1 ++ p.2)
        ((X ×ˢ codePowFinset X r : Finset (List α × List α)) : Set (List α × List α)) := by
      intro p₁ hp₁ p₂ hp₂ heq
      rcases Finset.mem_product.mp (Finset.mem_coe.mp hp₁) with ⟨hu₁, hv₁⟩
      rcases Finset.mem_product.mp (Finset.mem_coe.mp hp₂) with ⟨hu₂, hv₂⟩
      have hv₁' : p₁.2 ∈ codePow (X : Set (List α)) r := by
        rw [← codePowFinset_coe]; exact hv₁
      have hv₂' : p₂.2 ∈ codePow (X : Set (List α)) r := by
        rw [← codePowFinset_coe]; exact hv₂
      rcases hv₁' with ⟨l₁, _, hl₁, hfl₁⟩
      rcases hv₂' with ⟨l₂, _, hl₂, hfl₂⟩
      have hlist : p₁.1 :: l₁ = p₂.1 :: l₂ := by
        apply hX.2 (p₁.1 :: l₁) (p₂.1 :: l₂)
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
    have hcard_nat :
        ((codePowFinset X (r + 1)).filter (fun w => ∀ c : α, w.count c = v c)).card =
        ∑ u ∈ boxFinset v,
          (X.filter (fun w => ∀ c : α, w.count c = u c)).card *
          ((codePowFinset X r).filter (fun w => ∀ c : α, w.count c = v c - u c)).card := by
      have hfilt_eq :
          (codePowFinset X (r + 1)).filter (fun w => ∀ c : α, w.count c = v c) =
          ((X ×ˢ codePowFinset X r).filter
            (fun p => ∀ c : α, p.1.count c + p.2.count c = v c)).image (fun p => p.1 ++ p.2) := by
        ext w
        simp only [codePowFinset, Finset.mem_filter, Finset.mem_image, Finset.mem_product]
        constructor
        · rintro ⟨⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩, hcnt⟩
          refine ⟨(a, b), ⟨⟨ha, hb⟩, fun c => ?_⟩, rfl⟩
          simpa [List.count_append] using hcnt c
        · rintro ⟨⟨a, b⟩, ⟨⟨ha, hb⟩, hcnt⟩, rfl⟩
          refine ⟨⟨(a, b), ⟨ha, hb⟩, rfl⟩, fun c => ?_⟩
          simpa [List.count_append] using hcnt c
      rw [hfilt_eq, Finset.card_image_of_injOn (hinj.mono (by
        intro p hp
        exact Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).1))]
      let P := (X ×ˢ codePowFinset X r).filter
        (fun p => ∀ c : α, p.1.count c + p.2.count c = v c)
      have hmaps : ∀ p ∈ P, (fun c => p.1.count c) ∈ boxFinset v := by
        intro p hp
        have hcnt := (Finset.mem_filter.mp hp).2
        exact mem_boxFinset.mpr fun c => by have := hcnt c; omega
      rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to hmaps]
      apply Finset.sum_congr rfl
      intro u hu
      have hu_le : ∀ c : α, u c ≤ v c := mem_boxFinset.mp hu
      rw [← Finset.card_eq_sum_ones]
      have hfib : P.filter (fun p => (fun c => p.1.count c) = u) =
          (X.filter (fun w => ∀ c : α, w.count c = u c)) ×ˢ
          ((codePowFinset X r).filter (fun w => ∀ c : α, w.count c = v c - u c)) := by
        ext ⟨a, b⟩
        simp only [P, Finset.mem_filter, Finset.mem_product, funext_iff]
        constructor
        · rintro ⟨⟨⟨ha, hb⟩, hadd⟩, ha_eq⟩
          exact ⟨⟨ha, ha_eq⟩, ⟨hb, fun c => by have := hadd c; have := ha_eq c; omega⟩⟩
        · rintro ⟨⟨ha, ha_eq⟩, ⟨hb, hb_eq⟩⟩
          exact ⟨⟨⟨ha, hb⟩, fun c => by rw [ha_eq c, hb_eq c]; exact Nat.add_sub_of_le (hu_le c)⟩,
            ha_eq⟩
      rw [hfib, Finset.card_product]
    dsimp only
    exact_mod_cast hcard_nat

theorem csMul_nonneg {α : Type*} [Fintype α] [DecidableEq α] {F G : CommSeries α}
    (hF : ∀ v, 0 ≤ F v) (hG : ∀ v, 0 ≤ G v) (v : α → ℕ) :
    0 ≤ csMul F G v :=
  Finset.sum_nonneg fun u _ => mul_nonneg (hF u) (hG _)

end CommutativePrefixPowers
