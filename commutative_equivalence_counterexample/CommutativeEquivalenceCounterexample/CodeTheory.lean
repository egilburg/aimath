module

public import CommutativeEquivalenceCounterexample.Defs
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

/-!
# General Binary Code Theory, Kraft–McMillan, and Prefix Counting

This module proves the elementary general results used in Sections 4, 5, and 7:
1. Binary word counts: `word_length_eq_count_add`, number of binary words of
   length `n` is `2^n`, and number of binary words with `i` copies of `a` and
   `j` copies of `b` is `Nat.choose (i + j) i`.
2. **Kraft–McMillan inequality** for finite binary codes (`kraft_mcmillan`) and
   **maximality from Kraft sum 1** (`isMaximalCode_of_kraft_eq_one`).
3. **Prefix counting obstruction** (`prefix_count_bound`,
   `not_comm_equiv_prefix_of_places_gt`): for any prefix set `B`, the sum over
   a finite subset `F ⊆ B` of `C(I + J - |u|, I - |u|_a)` (over words with
   `|u|_a ≤ I, |u|_b ≤ J`) is at most `C(I + J, I)`; hence no superset of a
   finite set `F` whose sum exceeds `C(I + J, I)` can be commutatively
   equivalent to a prefix set.
-/

namespace CommutativeEquivalenceCounterexample

/-- Every binary word has length equal to its count of `a` plus its count of `b`. -/
lemma word_length_eq_count_add (w : Word) :
    w.length = w.count Letter.a + w.count Letter.b := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> simp [ih] <;> omega

/-- The Finset of all binary words of exact length `n`. -/
def wordsOfLen : ℕ → Finset Word
  | 0 => {[]}
  | n + 1 =>
    (wordsOfLen n).image (Letter.a :: ·) ∪ (wordsOfLen n).image (Letter.b :: ·)

lemma mem_wordsOfLen {n : ℕ} {w : Word} : w ∈ wordsOfLen n ↔ w.length = n := by
  induction n generalizing w with
  | zero =>
    simp [wordsOfLen]
  | succ n ih =>
    cases w with
    | nil =>
      simp [wordsOfLen]
    | cons x xs =>
      cases x <;> simp [wordsOfLen, ih]

lemma card_wordsOfLen (n : ℕ) : (wordsOfLen n).card = 2 ^ n := by
  induction n with
  | zero => simp [wordsOfLen]
  | succ n ih =>
    rw [wordsOfLen, Finset.card_union_of_disjoint]
    · rw [Finset.card_image_of_injective _ (fun _ _ h => List.cons.inj h |>.2)]
      rw [Finset.card_image_of_injective _ (fun _ _ h => List.cons.inj h |>.2)]
      rw [ih, pow_succ]
      omega
    · rw [Finset.disjoint_left]
      intro w hw1 hw2
      rcases Finset.mem_image.mp hw1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hw2 with ⟨_, _, h⟩
      cases h

/-- The Finset of all binary words with exactly `i` copies of `a` and `j` copies of `b`. -/
def wordsWithCounts : ℕ → ℕ → Finset Word
  | 0, 0 => {[]}
  | i + 1, 0 => (wordsWithCounts i 0).image (Letter.a :: ·)
  | 0, j + 1 => (wordsWithCounts 0 j).image (Letter.b :: ·)
  | i + 1, j + 1 =>
    (wordsWithCounts i (j + 1)).image (Letter.a :: ·) ∪
    (wordsWithCounts (i + 1) j).image (Letter.b :: ·)

lemma mem_wordsWithCounts {i j : ℕ} {w : Word} :
    w ∈ wordsWithCounts i j ↔ w.count Letter.a = i ∧ w.count Letter.b = j := by
  induction h : i + j generalizing i j w with
  | zero =>
    have hi : i = 0 := by omega
    have hj : j = 0 := by omega
    subst hi; subst hj
    cases w with
    | nil => simp [wordsWithCounts]
    | cons x xs =>
      cases x <;> simp [wordsWithCounts]
  | succ s ih =>
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ j =>
        cases w with
        | nil => simp [wordsWithCounts]
        | cons x xs =>
          cases x
          · simp [wordsWithCounts]
          · simp only [wordsWithCounts, Finset.mem_image, List.cons.injEq, true_and,
              exists_eq_right, List.count_cons_of_ne (show Letter.b ≠ Letter.a by decide),
              List.count_cons_self, Nat.succ_inj]
            exact ih (by omega)
    | succ i =>
      cases j with
      | zero =>
        cases w with
        | nil => simp [wordsWithCounts]
        | cons x xs =>
          cases x
          · simp only [wordsWithCounts, Finset.mem_image, List.cons.injEq, true_and,
              exists_eq_right, List.count_cons_self,
              List.count_cons_of_ne (show Letter.a ≠ Letter.b by decide), Nat.succ_inj]
            exact ih (by omega)
          · simp [wordsWithCounts]
      | succ j =>
        cases w with
        | nil => simp [wordsWithCounts]
        | cons x xs =>
          cases x
          · simp only [wordsWithCounts, Finset.mem_union, Finset.mem_image, List.cons.injEq,
              true_and, exists_eq_right,
              List.count_cons_self, List.count_cons_of_ne (show Letter.a ≠ Letter.b by decide),
              Nat.succ_inj]
            simpa using ih (i := i) (j := j + 1) (w := xs) (by omega)
          · simp only [wordsWithCounts, Finset.mem_union, Finset.mem_image, List.cons.injEq,
              true_and, exists_eq_right,
              List.count_cons_of_ne (show Letter.b ≠ Letter.a by decide),
              List.count_cons_self, Nat.succ_inj]
            simpa using ih (i := i + 1) (j := j) (w := xs) (by omega)

lemma card_wordsWithCounts (i j : ℕ) :
    (wordsWithCounts i j).card = Nat.choose (i + j) i := by
  induction h : i + j generalizing i j with
  | zero =>
    have hi : i = 0 := by omega
    have hj : j = 0 := by omega
    subst hi; subst hj
    simp [wordsWithCounts]
  | succ s ih =>
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ j =>
        rw [wordsWithCounts, Finset.card_image_of_injective _ (fun _ _ h => List.cons.inj h |>.2)]
        rw [ih 0 j (by omega)]
        simp
    | succ i =>
      cases j with
      | zero =>
        rw [wordsWithCounts, Finset.card_image_of_injective _ (fun _ _ h => List.cons.inj h |>.2)]
        rw [ih i 0 (by omega)]
        have hs : s = i := by omega
        subst hs
        simp [Nat.choose_self]
      | succ j =>
        rw [wordsWithCounts, Finset.card_union_of_disjoint]
        · rw [Finset.card_image_of_injective _ (fun _ _ h => List.cons.inj h |>.2)]
          rw [Finset.card_image_of_injective _ (fun _ _ h => List.cons.inj h |>.2)]
          rw [ih i (j + 1) (by omega), ih (i + 1) j (by omega)]
          rw [Nat.choose_succ_succ]
        · rw [Finset.disjoint_left]
          intro w hw1 hw2
          rcases Finset.mem_image.mp hw1 with ⟨_, _, rfl⟩
          rcases Finset.mem_image.mp hw2 with ⟨_, _, h⟩
          cases h

/-- The Kraft sum `∑_{w ∈ C} 2^{-|w|}` of a finite binary set over `ℚ`. -/
def kraftSum (C : Finset Word) : ℚ :=
  ∑ w ∈ C, ((1 : ℚ) / 2) ^ w.length

lemma kraftSum_eq_div_pow {C : Finset Word} {m : ℕ} (hmax : ∀ w ∈ C, w.length ≤ m) :
    kraftSum C = (∑ w ∈ C, (2 : ℕ) ^ (m - w.length) : ℕ) / (2 : ℚ) ^ m := by
  unfold kraftSum
  rw [Nat.cast_sum]
  conv_rhs => rw [div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun w hw => ?_
  have hle : w.length ≤ m := hmax w hw
  have hpow : (2 : ℚ) ^ m = (2 : ℚ) ^ (m - w.length) * (2 : ℚ) ^ w.length := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  rw [Nat.cast_pow, Nat.cast_ofNat, ← div_eq_mul_inv, hpow,
    div_mul_eq_div_div, div_self (by positivity), one_div, inv_pow, one_div]

/-- A subset of a code is a code. -/
lemma IsCode.subset {α : Type*} {C₁ C₂ : Set (List α)} (hC₂ : IsCode C₂) (hsub : C₁ ⊆ C₂) :
    IsCode C₁ := by
  refine ⟨fun w hw => hC₂.1 w (hsub hw), fun u v hu hv hflat => ?_⟩
  exact hC₂.2 u v (fun w hw => hsub (hu w hw)) (fun w hw => hsub (hv w hw)) hflat

/-- Elementary quadratic lower bound `(1 + δ)^k ≥ 1 + k δ + k(k-1)/2 · δ^2` for `δ ≥ 0` over `ℚ`. -/
lemma pow_add_one_ge_quad {δ : ℚ} (hδ : 0 ≤ δ) (k : ℕ) :
    1 + (k : ℚ) * δ + ((k * (k - 1) / 2 : ℕ) : ℚ) * δ ^ 2 ≤ (1 + δ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have htri : (k + 1) * k / 2 = k * (k - 1) / 2 + k := by
      cases k with
      | zero => simp
      | succ k =>
        rw [Nat.add_sub_cancel]
        have h1 : (k + 2) * (k + 1) = (k + 1) * k + 2 * (k + 1) := by ring
        rw [h1]
        omega
    have hmul : (1 + (k : ℚ) * δ + ((k * (k - 1) / 2 : ℕ) : ℚ) * δ ^ 2) * (1 + δ) ≤
        (1 + δ) ^ k * (1 + δ) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    have hnonneg : 0 ≤ ((k * (k - 1) / 2 : ℕ) : ℚ) * δ ^ 3 := by positivity
    rw [pow_succ (1 + δ) k, Nat.add_sub_cancel, htri, Nat.cast_add, Nat.cast_add, Nat.cast_one]
    have hexp : (1 + (k : ℚ) * δ + ((k * (k - 1) / 2 : ℕ) : ℚ) * δ ^ 2) * (1 + δ) =
        1 + ((k : ℚ) + 1) * δ + (((k * (k - 1) / 2 : ℕ) : ℚ) + (k : ℚ)) * δ ^ 2 +
          ((k * (k - 1) / 2 : ℕ) : ℚ) * δ ^ 3 := by ring
    linarith

/-- Every rational number is strictly bounded above by some natural number. -/
lemma rat_lt_nat (q : ℚ) : ∃ N : ℕ, q < (N : ℚ) := by
  refine ⟨q.num.natAbs + 1, ?_⟩
  have hden : (1 : ℚ) ≤ (q.den : ℚ) := by
    have : 1 ≤ q.den := q.pos
    exact_mod_cast this
  have hnum : (q.num : ℚ) ≤ (q.num.natAbs : ℚ) := by
    have h1 : q.num ≤ (q.num.natAbs : ℤ) := Int.le_natAbs
    have h2 : ((q.num : ℤ) : ℚ) ≤ (((q.num.natAbs : ℕ) : ℤ) : ℚ) := by exact_mod_cast h1
    simpa using h2
  have hdiv : q ≤ (q.num.natAbs : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den q]
    rw [div_le_iff₀ (by positivity)]
    have hnn : (0 : ℚ) ≤ (q.num.natAbs : ℚ) := by positivity
    nlinarith
  push_cast
  linarith

/-- **Kraft–McMillan inequality**: every finite binary code has Kraft sum at most `1`. -/
theorem kraft_mcmillan {C : Finset Word} (hC : IsCode (C : Set Word)) :
    kraftSum C ≤ 1 := by
  by_cases hCempty : C = ∅
  · subst hCempty; simp [kraftSum]
  obtain ⟨m, hm⟩ : ∃ m : ℕ, ∀ w ∈ C, w.length ≤ m := by
    refine ⟨C.sup List.length, fun w hw => Finset.le_sup hw⟩
  have hpow_le : ∀ k : ℕ, (kraftSum C) ^ k ≤ (k * m + 1 : ℚ) := by
    intro k
    have hsum : (kraftSum C) ^ k =
        ∑ f : Fin k → C, ((1 : ℚ) / 2) ^ (List.ofFn (fun i : Fin k => (f i : Word))).flatten.length := by
      unfold kraftSum
      rw [← Finset.sum_attach C (fun w => ((1 : ℚ) / 2) ^ w.length)]
      change (∑ w : C, ((1 : ℚ) / 2) ^ (w : Word).length) ^ k = _
      rw [Fintype.sum_pow (fun w : C => ((1 : ℚ) / 2) ^ (w : Word).length) k]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [Finset.prod_pow_eq_pow_sum]
      congr 1
      rw [List.length_flatten, List.map_ofFn, List.sum_ofFn]
      rfl
    rw [hsum]
    have hinj : Function.Injective (fun f : Fin k → C =>
        (List.ofFn (fun i : Fin k => (f i : Word))).flatten) := by
      intro f g hfg
      have heq := hC.2
        (List.ofFn (fun i : Fin k => (f i : Word)))
        (List.ofFn (fun i : Fin k => (g i : Word)))
        (fun w hw => by
          rw [List.mem_ofFn] at hw
          rcases hw with ⟨i, rfl⟩
          exact (f i).2)
        (fun w hw => by
          rw [List.mem_ofFn] at hw
          rcases hw with ⟨i, rfl⟩
          exact (g i).2)
        hfg
      funext i
      have hi : (f i : Word) = (g i : Word) := by
        have := congrArg (fun L => L[i]?) heq
        simpa [List.getElem?_ofFn] using this
      exact Subtype.ext hi
    have hlen : ∀ f : Fin k → C,
        (List.ofFn (fun i : Fin k => (f i : Word))).flatten.length ≤ k * m := by
      intro f
      rw [List.length_flatten, List.map_ofFn, List.sum_ofFn]
      calc ∑ i : Fin k, (f i : Word).length
          ≤ ∑ _i : Fin k, m := Finset.sum_le_sum fun i _ => hm (f i) (f i).2
        _ = k * m := by simp
    let flat : (Fin k → C) → Word := fun f => (List.ofFn (fun i : Fin k => (f i : Word))).flatten
    have hgroup :
        ∑ f : Fin k → C, ((1 : ℚ) / 2) ^ (flat f).length =
        ∑ ℓ ∈ Finset.range (k * m + 1),
          ∑ _f ∈ Finset.univ.filter (fun f : Fin k → C => (flat f).length = ℓ),
            ((1 : ℚ) / 2) ^ ℓ := by
      rw [← Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin k → C)))
        (t := Finset.range (k * m + 1)) (g := fun f => (flat f).length)
        (fun f _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (hlen f)))]
      refine Finset.sum_congr rfl fun ℓ _ => Finset.sum_congr rfl fun f hf => ?_
      rw [(Finset.mem_filter.mp hf).2]
    change ∑ f : Fin k → C, ((1 : ℚ) / 2) ^ (flat f).length ≤ _
    rw [hgroup]
    calc ∑ ℓ ∈ Finset.range (k * m + 1),
            ∑ _f ∈ Finset.univ.filter (fun f : Fin k → C => (flat f).length = ℓ),
              ((1 : ℚ) / 2) ^ ℓ
        ≤ ∑ ℓ ∈ Finset.range (k * m + 1), (1 : ℚ) := by
          refine Finset.sum_le_sum fun ℓ _ => ?_
          rw [Finset.sum_const, nsmul_eq_mul]
          have hcard : (Finset.univ.filter (fun f : Fin k → C => (flat f).length = ℓ)).card ≤ 2 ^ ℓ := by
            rw [← card_wordsOfLen ℓ]
            refine Finset.card_le_card_of_injOn flat ?_ ?_
            · intro f hf
              exact mem_wordsOfLen.mpr (Finset.mem_filter.mp hf).2
            · intro f _ g _ hfg
              exact hinj hfg
          have hcardQ : ((Finset.univ.filter (fun f : Fin k → C => (flat f).length = ℓ)).card : ℚ) ≤
              (2 : ℚ) ^ ℓ := by exact_mod_cast hcard
          calc ((Finset.univ.filter (fun f : Fin k → C => (flat f).length = ℓ)).card : ℚ) *
                ((1 : ℚ) / 2) ^ ℓ
              ≤ (2 : ℚ) ^ ℓ * ((1 : ℚ) / 2) ^ ℓ :=
                mul_le_mul_of_nonneg_right hcardQ (by positivity)
            _ = 1 := by rw [← mul_pow]; norm_num
      _ = (k * m + 1 : ℚ) := by simp
  by_contra hgt
  push Not at hgt
  set δ : ℚ := kraftSum C - 1 with hδ_def
  have hδ : 0 < δ := sub_pos.mpr hgt
  have hks : kraftSum C = 1 + δ := by linarith
  obtain ⟨N, hN⟩ := rat_lt_nat ((2 * (m : ℚ) + 2) / δ ^ 2)
  let k : ℕ := N + 2
  have hk_ge : 2 ≤ k := by omega
  have h1 := pow_add_one_ge_quad (le_of_lt hδ) k
  have h2 := hpow_le k
  rw [hks] at h2
  have htri_ge : (k : ℚ) * ((k : ℚ) - 1) / 2 = ((k * (k - 1) / 2 : ℕ) : ℚ) := by
    have heven : 2 ∣ k * (k - 1) := by
      rcases Nat.even_or_odd k with ⟨t, ht⟩ | ⟨t, ht⟩
      · rw [ht]; exact ⟨t * (t + t - 1), by ring⟩
      · rw [ht]
        have hsub1 : 2 * t + 1 - 1 = 2 * t := by omega
        rw [hsub1]
        exact ⟨(2 * t + 1) * t, by ring⟩
    have hmul : (2 : ℚ) * ((k * (k - 1) / 2 : ℕ) : ℚ) = ((k * (k - 1) : ℕ) : ℚ) := by
      exact_mod_cast Nat.mul_div_cancel' heven
    have hsub : ((k * (k - 1) : ℕ) : ℚ) = (k : ℚ) * ((k : ℚ) - 1) := by
      rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    linarith
  have hk1 : (N : ℚ) < (k : ℚ) - 1 := by
    have : (k : ℚ) = (N : ℚ) + 2 := by exact_mod_cast rfl
    linarith
  have hδ2 : 0 < δ ^ 2 := sq_pos_of_pos hδ
  have hstrict : (2 * (m : ℚ) + 2) < ((k : ℚ) - 1) * δ ^ 2 := by
    have := mul_lt_mul_of_pos_right (lt_trans hN hk1) hδ2
    rwa [div_mul_cancel₀ _ (ne_of_gt hδ2)] at this
  have hmulk : (k : ℚ) * (2 * (m : ℚ) + 2) < (k : ℚ) * (((k : ℚ) - 1) * δ ^ 2) :=
    mul_lt_mul_of_pos_left hstrict (by positivity)
  have hk_pos : (0 : ℚ) < (k : ℚ) := by positivity
  nlinarith

/-- Any finite binary code with Kraft sum `1` is a maximal code over `Letter`. -/
theorem isMaximalCode_of_kraft_eq_one {C : Finset Word}
    (hC : IsCode (C : Set Word)) (hkraft : kraftSum C = 1) :
    IsMaximalCode (C : Set Word) := by
  refine ⟨hC, fun C' hC' hsub => ?_⟩
  apply Set.Subset.antisymm _ hsub
  intro x hx'
  by_contra hx
  have hC1 : IsCode ((insert x C : Finset Word) : Set Word) := by
    refine hC'.subset ?_
    intro w hw
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hw
    rcases hw with rfl | hw
    · exact hx'
    · exact hsub hw
  have hle := kraft_mcmillan hC1
  have hsum : kraftSum (insert x C) = ((1 : ℚ) / 2) ^ x.length + kraftSum C := by
    unfold kraftSum
    rw [Finset.sum_insert hx]
  have hpos : (0 : ℚ) < ((1 : ℚ) / 2) ^ x.length := by positivity
  linarith

/-- If two words are both prefixes of a common word, one is a prefix of the other. -/
lemma prefix_comparable_of_common {α : Type*} {u v w : List α}
    (hu : u <+: w) (hv : v <+: w) : u <+: v ∨ v <+: u := by
  rcases hu with ⟨t1, rfl⟩
  rcases hv with ⟨t2, h2⟩
  rcases List.append_eq_append_iff.mp h2 with ⟨s, rfl, _⟩ | ⟨s, rfl, _⟩
  · exact Or.inr ⟨s, rfl⟩
  · exact Or.inl ⟨s, rfl⟩

/-- **Prefix counting bound**: for any prefix set `B` and finite subset `F ⊆ B`
whose words all have at most `I` copies of `a` and `J` copies of `b`, the
extensions to composition `(I, J)` are pairwise disjoint and therefore
`∑_{u ∈ F} C(I + J - |u|, I - |u|_a) ≤ C(I + J, I)`. -/
theorem prefix_count_bound {B : Set Word} (hB : IsPrefixSet B)
    {F : Finset Word} (hFB : (F : Set Word) ⊆ B)
    {I J : ℕ} (hF : ∀ u ∈ F, u.count Letter.a ≤ I ∧ u.count Letter.b ≤ J) :
    ∑ u ∈ F, Nat.choose (I + J - u.length) (I - u.count Letter.a) ≤
      Nat.choose (I + J) I := by
  let fiber : Word → Finset Word := fun u =>
    (wordsWithCounts (I - u.count Letter.a) (J - u.count Letter.b)).image (u ++ ·)
  have hfiber_card : ∀ u ∈ F, (fiber u).card = Nat.choose (I + J - u.length) (I - u.count Letter.a) := by
    intro u hu
    rcases hF u hu with ⟨ha, hb⟩
    have hlen := word_length_eq_count_add u
    rw [Finset.card_image_of_injective _ (fun _ _ h => List.append_cancel_left h)]
    rw [card_wordsWithCounts]
    congr 1
    omega
  have hfiber_sub : ∀ u ∈ F, fiber u ⊆ wordsWithCounts I J := by
    intro u hu w hw
    rcases hF u hu with ⟨ha, hb⟩
    rcases Finset.mem_image.mp hw with ⟨t, ht, rfl⟩
    rcases mem_wordsWithCounts.mp ht with ⟨hta, htb⟩
    rw [mem_wordsWithCounts, List.count_append, List.count_append, hta, htb]
    constructor <;> omega
  have hdisj : (F : Set Word).PairwiseDisjoint fiber := by
    intro u hu v hv huv
    change Disjoint (fiber u) (fiber v)
    rw [Finset.disjoint_left]
    intro w hwu hwv
    rcases Finset.mem_image.mp hwu with ⟨t1, _, rfl⟩
    rcases Finset.mem_image.mp hwv with ⟨t2, _, h2⟩
    have hpref_u : u <+: u ++ t1 := ⟨t1, rfl⟩
    have hpref_v : v <+: u ++ t1 := ⟨t2, h2⟩
    rcases prefix_comparable_of_common hpref_u hpref_v with h | h
    · exact huv (hB u (hFB hu) v (hFB hv) h)
    · exact huv (hB v (hFB hv) u (hFB hu) h).symm
  calc ∑ u ∈ F, Nat.choose (I + J - u.length) (I - u.count Letter.a)
      = ∑ u ∈ F, (fiber u).card := by
        refine Finset.sum_congr rfl fun u hu => (hfiber_card u hu).symm
    _ = (F.biUnion fiber).card := (Finset.card_biUnion hdisj).symm
    _ ≤ (wordsWithCounts I J).card := by
        refine Finset.card_le_card ?_
        rw [Finset.biUnion_subset]
        exact hfiber_sub
    _ = Nat.choose (I + J) I := card_wordsWithCounts I J

/-- **Prefix obstruction from excess places**: if a finite set `F` of words with
`≤ I` copies of `a` and `≤ J` copies of `b` requires strictly more than `C(I + J, I)`
places, then no superset `S ⊇ F` is commutatively equivalent to any prefix set. -/
theorem not_comm_equiv_prefix_of_places_gt {F : Finset Word} {I J : ℕ}
    (hF : ∀ u ∈ F, u.count Letter.a ≤ I ∧ u.count Letter.b ≤ J)
    (hgt : Nat.choose (I + J) I <
      ∑ u ∈ F, Nat.choose (I + J - u.length) (I - u.count Letter.a))
    {S : Set Word} (hFS : (F : Set Word) ⊆ S) :
    ¬ ∃ B : Set Word, IsPrefixSet B ∧ CommutativelyEquivalent S B := by
  classical
  rintro ⟨B, hB, e, he⟩
  let mapWord : Word → Word := fun w =>
    if hw : w ∈ S then (e ⟨w, hw⟩ : Word) else []
  have hmap_mem : ∀ w ∈ F, mapWord w ∈ B := by
    intro w hw
    have hwS : w ∈ S := hFS hw
    simp only [mapWord, dite_eq_left, hwS]
    exact (e ⟨w, hwS⟩).2
  have hmap_counts : ∀ w ∈ F, ∀ x : Letter, (mapWord w).count x = w.count x := by
    intro w hw x
    have hwS : w ∈ S := hFS hw
    simp only [mapWord, dite_eq_left, hwS]
    exact he ⟨w, hwS⟩ x
  have hmap_len : ∀ w ∈ F, (mapWord w).length = w.length := by
    intro w hw
    rw [word_length_eq_count_add, word_length_eq_count_add,
      hmap_counts w hw Letter.a, hmap_counts w hw Letter.b]
  have hmap_inj : Set.InjOn mapWord F := by
    intro u hu v hv huv
    have huS : u ∈ S := hFS hu
    have hvS : v ∈ S := hFS hv
    simp only [mapWord, dite_eq_left, huS, hvS] at huv
    have hsub : e ⟨u, huS⟩ = e ⟨v, hvS⟩ := Subtype.ext huv
    have harg := e.injective hsub
    exact congrArg Subtype.val harg
  let F' : Finset Word := F.image mapWord
  have hF'B : (F' : Set Word) ⊆ B := by
    intro u hu
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hu) with ⟨w, hw, rfl⟩
    exact hmap_mem w hw
  have hF'_bounds : ∀ u ∈ F', u.count Letter.a ≤ I ∧ u.count Letter.b ≤ J := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨w, hw, rfl⟩
    rw [hmap_counts w hw Letter.a, hmap_counts w hw Letter.b]
    exact hF w hw
  have hbound := prefix_count_bound hB hF'B hF'_bounds
  have hsum_eq :
      ∑ u ∈ F', Nat.choose (I + J - u.length) (I - u.count Letter.a) =
      ∑ w ∈ F, Nat.choose (I + J - w.length) (I - w.count Letter.a) := by
    rw [Finset.sum_image hmap_inj]
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [hmap_len w hw, hmap_counts w hw Letter.a]
  omega

end CommutativeEquivalenceCounterexample
