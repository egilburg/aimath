module

public import CommutativePrefixPowers.CompleteTernary

@[expose] public section

set_option autoImplicit false

/-!
# Complete binary code with permanent deficit, larger alphabets, and unary case (Sections 2 & 10)

This module proves all results of Section 10 of *Commutatively prefix powers of finite codes*
(and the Section 2 equivalence relating de Luca's Conjectures 1, 2, and 3):

1. Pair substitution `a ↦ xx`, `b ↦ yy`, `z ↦ {xy, yx}` applied to the 4,213-word complete
   ternary code `Z` (`Z3_finset`) yields a binary code `W` (`W2_finset`) of `100,993` words and
   maximum length `64`, satisfying the Kraft equality `∑ w ∈ W, 2^(64 - |w|) = 2^64`, and hence
   both maximal and complete.
2. On commutative formal series, pair substitution `subPair` is a ring homomorphism sending
   `csZ3` to `csHist W2_finset` and `1 - a - b - z` to `(1 - x - y)(1 + x + y)`. Consequently
   `B_r(W) = (1 + x + y) · subPair (B_r(Z))` for every `r ≥ 0`.
3. Parity eliminates the `x`- and `y`-shifts and forces odd `m = 2k + 1` in `B_r(W)` at
   `(16r - 3, 6r + 1)`; the Section 9 weight bound `wt₃ ≤ 2r - 1` eliminates all `k ≥ 1`, leaving
   `B_r(W) ![16r - 3, 6r + 1] = 2 · B_r(Z) ![8r - 2, 3r, 1] = -2` for every `r ≥ 1`. Hence no
   positive power `W^r` is commutatively prefix.
4. For every finite alphabet `α` with `|α| ≥ 2`, the inverse image of `W` under a map
   `π : α → Fin 2` fixing one letter yields a finite complete maximal code over `α` with no
   commutatively prefix positive power (using `W(p, q) = Z(p², q², 2pq) = 1` for `p + q = 1`).
   Conversely, for `|α| = 1`, every finite complete code is a singleton and already prefix.
-/

namespace CommutativePrefixPowers

/-! ### 1. Section 2 remark: de Luca's Conjecture 1 ↔ Conjectures 2 ∧ 3 -/

/-- Section 2 equivalence: for any code `X`, being commutatively prefix (Conjecture 1) is
equivalent to the conjunction of Conjecture 2 (`(∃ r > 1, X^r is CP) → X is CP`) and
Conjecture 3 (`∃ r > 1, X^r is CP`). -/
theorem de_luca_conjecture_1_iff_2_and_3 {α : Type*} [DecidableEq α]
    {X : Set (List α)} (hX : IsCode X) :
    IsCommutativelyPrefix X ↔
      ((∃ r : ℕ, 1 < r ∧ IsCommutativelyPrefix (codePow X r)) → IsCommutativelyPrefix X) ∧
      (∃ r : ℕ, 1 < r ∧ IsCommutativelyPrefix (codePow X r)) :=
  ⟨fun h => ⟨fun _ => h, ⟨2, by omega, h.codePow hX (r := 2) (by omega)⟩⟩, fun ⟨h2, h3⟩ => h2 h3⟩

/-! ### 2. Binary pair substitution `a ↦ xx`, `b ↦ yy`, `z ↦ {xy, yx}` -/

/-- Letter-level binary pair substitution on `Fin 3` (`0 = a`, `1 = b`, `2 = z`) into `Fin 2`
(`0 = x`, `1 = y`). -/
def expandLetter : Fin 3 → Finset (List (Fin 2))
  | 0 => {[0, 0]}
  | 1 => {[1, 1]}
  | 2 => {[0, 1], [1, 0]}

/-- Word-level binary pair substitution: expands each letter independently. -/
def expandWord : List (Fin 3) → Finset (List (Fin 2))
  | [] => {[]}
  | c :: t => (expandLetter c ×ˢ expandWord t).image fun p => p.1 ++ p.2

/-- Inverse decoding of a single binary pair into `Fin 3`. -/
def decodePair : Fin 2 → Fin 2 → Fin 3
  | 0, 0 => 0
  | 1, 1 => 1
  | 0, 1 => 2
  | 1, 0 => 2

/-- Inverse decoding of an even-length binary word into a ternary word, returning `none` on
odd-length words. -/
def decodePairs : List (Fin 2) → Option (List (Fin 3))
  | [] => some []
  | x :: y :: rest => (decodePairs rest).map (decodePair x y :: ·)
  | [_] => none

theorem mem_expandLetter_iff (c : Fin 3) (w : List (Fin 2)) :
    w ∈ expandLetter c ↔ ∃ x y : Fin 2, w = [x, y] ∧ decodePair x y = c := by
  fin_cases c
  · simp only [expandLetter, Finset.mem_singleton]
    constructor
    · rintro rfl; exact ⟨0, 0, rfl, rfl⟩
    · rintro ⟨x, y, rfl, h⟩; fin_cases x <;> fin_cases y <;> simp [decodePair] at h ⊢
  · simp only [expandLetter, Finset.mem_singleton]
    constructor
    · rintro rfl; exact ⟨1, 1, rfl, rfl⟩
    · rintro ⟨x, y, rfl, h⟩; fin_cases x <;> fin_cases y <;> simp [decodePair] at h ⊢
  · simp only [expandLetter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨0, 1, rfl, rfl⟩
      · exact ⟨1, 0, rfl, rfl⟩
    · rintro ⟨x, y, rfl, h⟩; fin_cases x <;> fin_cases y <;> simp [decodePair] at h ⊢

theorem expandLetter_length (c : Fin 3) {w : List (Fin 2)} (hw : w ∈ expandLetter c) :
    w.length = 2 := by
  rcases (mem_expandLetter_iff c w).mp hw with ⟨x, y, rfl, _⟩
  rfl

theorem expandLetter_card (c : Fin 3) :
    (expandLetter c).card = if c = 2 then 2 else 1 := by
  fin_cases c <;> decide

theorem expandWord_length (u : List (Fin 3)) {w : List (Fin 2)} (hw : w ∈ expandWord u) :
    w.length = 2 * u.length := by
  induction u generalizing w with
  | nil =>
    simp only [expandWord, Finset.mem_singleton] at hw
    subst hw; rfl
  | cons c t ih =>
    simp only [expandWord, Finset.mem_image, Finset.mem_product] at hw
    rcases hw with ⟨⟨p, q⟩, ⟨hp, hq⟩, rfl⟩
    have hplen := expandLetter_length c hp
    have hqlen := ih hq
    simp only [List.length_append, List.length_cons, hplen, hqlen]
    omega

theorem mem_expandWord_iff_decodePairs (u : List (Fin 3)) (w : List (Fin 2)) :
    w ∈ expandWord u ↔ decodePairs w = some u := by
  induction u generalizing w with
  | nil =>
    simp only [expandWord, Finset.mem_singleton]
    constructor
    · rintro rfl; rfl
    · intro h
      cases w with
      | nil => rfl
      | cons x rest =>
        cases rest with
        | nil => simp [decodePairs] at h
        | cons y rest' =>
          simp only [decodePairs, Option.map_eq_some_iff] at h
          rcases h with ⟨_, _, hcons⟩
          exact absurd hcons (List.cons_ne_nil _ _)
  | cons c t ih =>
    simp only [expandWord, Finset.mem_image, Finset.mem_product]
    constructor
    · rintro ⟨⟨p, q⟩, ⟨hp, hq⟩, rfl⟩
      rcases (mem_expandLetter_iff c p).mp hp with ⟨x, y, rfl, hdec⟩
      have hqt := (ih q).mp hq
      simp [decodePairs, hqt, hdec]
    · intro h
      cases w with
      | nil => simp [decodePairs] at h
      | cons x rest =>
        cases rest with
        | nil => simp [decodePairs] at h
        | cons y rest' =>
          simp only [decodePairs, Option.map_eq_some_iff] at h
          rcases h with ⟨t', ht', hcons⟩
          rcases List.cons.inj hcons with ⟨hc, rfl⟩
          refine ⟨([x, y], rest'), ⟨(mem_expandLetter_iff c [x, y]).mpr ⟨x, y, rfl, hc⟩,
            (ih rest').mpr ht'⟩, rfl⟩

theorem expandWord_disjoint {u₁ u₂ : List (Fin 3)} (hne : u₁ ≠ u₂) :
    Disjoint (expandWord u₁) (expandWord u₂) := by
  rw [Finset.disjoint_left]
  intro w hw₁ hw₂
  have h1 := (mem_expandWord_iff_decodePairs u₁ w).mp hw₁
  have h2 := (mem_expandWord_iff_decodePairs u₂ w).mp hw₂
  exact hne (Option.some.inj (h1.symm.trans h2))

theorem expandWord_card (u : List (Fin 3)) :
    (expandWord u).card = 2 ^ (u.count 2) := by
  induction u with
  | nil => simp [expandWord]
  | cons c t ih =>
    unfold expandWord
    rw [Finset.card_image_of_injOn]
    · rw [Finset.card_product, expandLetter_card, ih, List.count_cons]
      fin_cases c <;> simp [pow_succ']
    · intro p₁ hp₁ p₂ hp₂ heq
      rcases Finset.mem_product.mp hp₁ with ⟨h1, _⟩
      rcases Finset.mem_product.mp hp₂ with ⟨h2, _⟩
      have hlen : p₁.1.length = p₂.1.length :=
        (expandLetter_length c h1).trans (expandLetter_length c h2).symm
      rcases List.append_inj heq hlen with ⟨ha, hb⟩
      exact Prod.ext ha hb

theorem expandWord_count (u : List (Fin 3)) {w : List (Fin 2)} (hw : w ∈ expandWord u) :
    w.count 0 = 2 * u.count 0 + u.count 2 ∧
    w.count 1 = 2 * u.count 1 + u.count 2 := by
  induction u generalizing w with
  | nil =>
    simp only [expandWord, Finset.mem_singleton] at hw
    subst hw; simp
  | cons c t ih =>
    simp only [expandWord, Finset.mem_image, Finset.mem_product] at hw
    rcases hw with ⟨⟨p, q⟩, ⟨hp, hq⟩, rfl⟩
    change p ∈ expandLetter c at hp
    change q ∈ expandWord t at hq
    rcases ih hq with ⟨h0, h1⟩
    have hp01 :
        p.count 0 = (if c = 0 then 2 else if c = 2 then 1 else 0) ∧
        p.count 1 = (if c = 1 then 2 else if c = 2 then 1 else 0) := by
      rcases (mem_expandLetter_iff c p).mp hp with ⟨x, y, rfl, hdec⟩
      fin_cases x <;> fin_cases y <;> subst hdec <;> decide
    change (p ++ q).count 0 = _ ∧ (p ++ q).count 1 = _
    simp only [List.count_append, List.count_cons]
    fin_cases c <;> simp at hp01 ⊢ <;> omega

theorem decodePairs_append {w₁ w₂ : List (Fin 2)} {u₁ u₂ : List (Fin 3)}
    (h₁ : decodePairs w₁ = some u₁) (h₂ : decodePairs w₂ = some u₂) :
    decodePairs (w₁ ++ w₂) = some (u₁ ++ u₂) := by
  induction u₁ generalizing w₁ with
  | nil =>
    have hw₁ : w₁ = [] := by
      have := (mem_expandWord_iff_decodePairs [] w₁).mpr h₁
      simpa [expandWord] using this
    subst hw₁; simpa using h₂
  | cons c t ih =>
    have hw₁ := (mem_expandWord_iff_decodePairs (c :: t) w₁).mpr h₁
    simp only [expandWord, Finset.mem_image, Finset.mem_product] at hw₁
    rcases hw₁ with ⟨⟨p, q⟩, ⟨hp, hq⟩, rfl⟩
    rcases (mem_expandLetter_iff c p).mp hp with ⟨x, y, rfl, hdec⟩
    have hqt := (mem_expandWord_iff_decodePairs t q).mp hq
    have hrest := ih hqt
    change decodePairs (x :: y :: (q ++ w₂)) = some (c :: (t ++ u₂))
    simp [decodePairs, hrest, hdec]

/-- General helper: two lists of words with equal concatenation and equal word lengths are equal. -/
theorem list_eq_of_flatten_eq_of_map_length_eq {α : Type*} :
    ∀ {l₁ l₂ : List (List α)},
      l₁.flatten = l₂.flatten → l₁.map List.length = l₂.map List.length → l₁ = l₂
  | [], [], _, _ => rfl
  | _ :: _, [], _, hlen => by simp at hlen
  | [], _ :: _, _, hlen => by simp at hlen
  | a :: t₁, b :: t₂, hflat, hlen => by
    simp only [List.map_cons, List.cons.injEq] at hlen
    simp only [List.flatten_cons] at hflat
    rcases List.append_inj hflat hlen.1 with ⟨hab, ht⟩
    rw [hab, list_eq_of_flatten_eq_of_map_length_eq ht hlen.2]

/-! ### 3. The 100,993-word complete binary code `W` (`W2_finset`) -/

/-- Underlying set of the binary code `W = Z(xx, yy, xy + yx)`. -/
def W2_set : Set (List (Fin 2)) :=
  {w | ∃ u ∈ Z3_finset, w ∈ expandWord u}

theorem W2_set_finite : W2_set.Finite := by
  refine (Z3_finset.biUnion expandWord).finite_toSet.subset ?_
  intro w hw
  rcases hw with ⟨u, hu, hwu⟩
  exact Finset.mem_biUnion.mpr ⟨u, hu, hwu⟩

/-- The 100,993-word complete maximal binary code `W`, defined via `Set.Finite.toFinset` so
membership never forces WHNF expansion of `100,993` words. -/
noncomputable def W2_finset : Finset (List (Fin 2)) :=
  W2_set_finite.toFinset

theorem mem_W2_finset {w : List (Fin 2)} :
    w ∈ W2_finset ↔ ∃ u ∈ Z3_finset, w ∈ expandWord u :=
  Set.Finite.mem_toFinset W2_set_finite

theorem mem_W2_finset_iff_decodePairs {w : List (Fin 2)} :
    w ∈ W2_finset ↔ ∃ u ∈ Z3_finset, decodePairs w = some u := by
  rw [mem_W2_finset]
  constructor
  · rintro ⟨u, hu, hw⟩; exact ⟨u, hu, (mem_expandWord_iff_decodePairs u w).mp hw⟩
  · rintro ⟨u, hu, hw⟩; exact ⟨u, hu, (mem_expandWord_iff_decodePairs u w).mpr hw⟩

theorem W2_eq_biUnion : W2_finset = Z3_finset.biUnion expandWord := by
  ext w
  simp [mem_W2_finset]

theorem W2_ne_nil : ∀ w ∈ W2_finset, w ≠ [] := by
  intro w hw
  rcases mem_W2_finset.mp hw with ⟨u, hu, hwu⟩
  have hlen := expandWord_length u hwu
  have hu_pos := List.length_pos_of_ne_nil (Z3_ne_nil u hu)
  intro hnil; rw [hnil, List.length_nil] at hlen; omega

theorem W2_isCode : IsCode (W2_finset : Set (List (Fin 2))) := by
  refine ⟨fun w hw => W2_ne_nil w hw, ?_⟩
  have hdec_list : ∀ l : List (List (Fin 2)), (∀ w ∈ l, w ∈ W2_finset) →
      ∃ ul : List (List (Fin 3)),
        (∀ u ∈ ul, u ∈ Z3_finset) ∧
        decodePairs l.flatten = some ul.flatten ∧
        l.map List.length = ul.map (fun u => 2 * u.length) := by
    intro l
    induction l with
    | nil =>
      intro _
      exact ⟨[], by simp, rfl, rfl⟩
    | cons w t ih =>
      intro hwt
      rcases mem_W2_finset_iff_decodePairs.mp (hwt w (by simp)) with ⟨u, hu, hdec_w⟩
      rcases ih (fun x hx => hwt x (by simp [hx])) with ⟨ut, hut, hdec_t, hlen_t⟩
      refine ⟨u :: ut, ?_, ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hu
        · exact hut x hx
      · simp only [List.flatten_cons]
        exact decodePairs_append hdec_w hdec_t
      · simp only [List.map_cons, hlen_t, List.cons.injEq, and_true]
        exact expandWord_length u ((mem_expandWord_iff_decodePairs u w).mpr hdec_w)
  intro l₁ l₂ hl₁ hl₂ hflat
  rcases hdec_list l₁ hl₁ with ⟨ul₁, hul₁, hdec₁, hlen₁⟩
  rcases hdec_list l₂ hl₂ with ⟨ul₂, hul₂, hdec₂, hlen₂⟩
  have huflat : ul₁.flatten = ul₂.flatten := by
    rw [hflat] at hdec₁
    exact Option.some.inj (hdec₁.symm.trans hdec₂)
  have huleq : ul₁ = ul₂ := Z3_isCode.2 ul₁ ul₂ hul₁ hul₂ huflat
  have hlen_eq : l₁.map List.length = l₂.map List.length := by
    rw [hlen₁, hlen₂, huleq]
  exact list_eq_of_flatten_eq_of_map_length_eq hflat hlen_eq

theorem W2_card : W2_finset.card = 100993 := by
  rw [W2_eq_biUnion, Finset.card_biUnion]
  · simp_rw [expandWord_card]
    exact Z3_weighted_card
  · intro u₁ _ u₂ _ hne
    exact expandWord_disjoint hne

theorem W2_length_le : ∀ w ∈ W2_finset, w.length ≤ 64 := by
  intro w hw
  rcases mem_W2_finset.mp hw with ⟨u, hu, hwu⟩
  have h1 := expandWord_length u hwu
  have h2 := Z3_length_le u hu
  omega

theorem expandWord_nonempty (u : List (Fin 3)) : (expandWord u).Nonempty := by
  rw [← Finset.card_pos, expandWord_card]; positivity

theorem W2_has_length_64 : ∃ w ∈ W2_finset, w.length = 64 := by
  rcases Z3_has_length_32 with ⟨u, hu, hlen⟩
  rcases expandWord_nonempty u with ⟨w, hw⟩
  exact ⟨w, mem_W2_finset.mpr ⟨u, hu, hw⟩, by rw [expandWord_length u hw, hlen]⟩

/-- Bernoulli evaluation `W(p, q) = Z(p², q², 2pq) = 1` for every `p + q = 1`. -/
theorem W2_bernoulli_eval (p q : ℚ) (hpq : p + q = 1) :
    ∑ w ∈ W2_finset, p ^ (w.count 0) * q ^ (w.count 1) = 1 := by
  rw [W2_eq_biUnion, Finset.sum_biUnion]
  · have hterm : ∀ u ∈ Z3_finset,
        (∑ w ∈ expandWord u, p ^ (w.count 0) * q ^ (w.count 1)) =
        (p ^ 2) ^ (u.count 0) * (q ^ 2) ^ (u.count 1) * (2 * p * q) ^ (u.count 2) := by
      intro u _
      have hconst : ∀ w ∈ expandWord u,
          p ^ (w.count 0) * q ^ (w.count 1) =
          (p ^ 2) ^ (u.count 0) * (q ^ 2) ^ (u.count 1) * (p * q) ^ (u.count 2) := by
        intro w hw
        rcases expandWord_count u hw with ⟨h0, h1⟩
        rw [h0, h1, pow_add, pow_add, pow_mul, pow_mul, mul_pow]
        ring
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, expandWord_card, nsmul_eq_mul]
      push_cast
      have h2pq : (2 * p * q) ^ (u.count 2) = (2 : ℚ) ^ (u.count 2) * (p * q) ^ (u.count 2) := by
        rw [mul_assoc, mul_pow]
      rw [h2pq]; ring
    rw [Finset.sum_congr rfl hterm]
    exact Z3_bernoulli_eval p q hpq
  · intro u₁ _ u₂ _ hne
    exact expandWord_disjoint hne

theorem W2_kraft_eq : ∑ w ∈ W2_finset, 2 ^ (64 - w.length) = 2 ^ 64 := by
  have h := W2_bernoulli_eval (1 / 2) (1 / 2) (by norm_num)
  have hterm : ∀ w ∈ W2_finset,
      (1 / 2 : ℚ) ^ (w.count 0) * (1 / 2 : ℚ) ^ (w.count 1) = ((2 : ℚ)⁻¹) ^ w.length := by
    intro w _
    have hsum : w.count 0 + w.count 1 = w.length := by
      have hc := list_sum_count w
      simpa [Fin.sum_univ_two] using hc
    rw [← pow_add, hsum, one_div]
  rw [Finset.sum_congr rfl hterm] at h
  have hQ : ((∑ w ∈ W2_finset, 2 ^ (64 - w.length) : ℕ) : ℚ) = ((2 ^ 64 : ℕ) : ℚ) := by
    calc ((∑ w ∈ W2_finset, 2 ^ (64 - w.length) : ℕ) : ℚ)
        = ∑ w ∈ W2_finset, (2 : ℚ) ^ (64 - w.length) := by push_cast; rfl
      _ = ∑ w ∈ W2_finset, ((2 : ℚ)⁻¹) ^ w.length * (2 : ℚ) ^ 64 := by
          apply Finset.sum_congr rfl
          intro w hw
          have hle := W2_length_le w hw
          have hsplit : (64 : ℕ) = w.length + (64 - w.length) := (Nat.add_sub_of_le hle).symm
          conv_rhs => rw [hsplit, pow_add, ← mul_assoc, ← mul_pow,
            inv_mul_cancel₀ (by norm_num : (2 : ℚ) ≠ 0), one_pow, one_mul]
      _ = (∑ w ∈ W2_finset, ((2 : ℚ)⁻¹) ^ w.length) * (2 : ℚ) ^ 64 := (Finset.sum_mul _ _ _).symm
      _ = (2 : ℚ) ^ 64 := by rw [h, one_mul]
      _ = ((2 ^ 64 : ℕ) : ℚ) := by push_cast; rfl
  exact_mod_cast hQ

theorem W2_isMaximal : IsMaximalCode (W2_finset : Set (List (Fin 2))) := by
  have hcard : Fintype.card (Fin 2) = 2 := Fintype.card_fin 2
  apply maximal_of_kraft_eq_one (by omega) W2_finset 64 W2_isCode W2_length_le
  simpa [hcard] using W2_kraft_eq

theorem W2_isComplete : IsCompleteCode (W2_finset : Set (List (Fin 2))) :=
  complete_of_maximal (a := (0 : Fin 2)) (b := (1 : Fin 2)) (by decide) W2_isMaximal

/-! ### 4. Commutative pair substitution `subPair` and exact deficit `-2` for `W^r` -/

/-- Commutative formal series substitution `F(a, b, z) ↦ F(x², y², 2xy)`. -/
def subPair (F : CommSeries (Fin 3)) : CommSeries (Fin 2) :=
  fun v => ∑ m ∈ Finset.range (min (v 0) (v 1) + 1),
    if (v 0 - m) % 2 = 0 ∧ (v 1 - m) % 2 = 0 then
      (2 : ℤ) ^ m * F ![(v 0 - m) / 2, (v 1 - m) / 2, m]
    else 0

theorem subPair_vec (F : CommSeries (Fin 3)) (a b : ℕ) :
    subPair F ![a, b] = ∑ m ∈ Finset.range (min a b + 1),
      if (a - m) % 2 = 0 ∧ (b - m) % 2 = 0 then
        (2 : ℤ) ^ m * F ![(a - m) / 2, (b - m) / 2, m]
      else 0 := rfl

/-- The commutative polynomial `1 + x + y` over `Fin 2`. -/
def csOnePlusXY : CommSeries (Fin 2) :=
  fun v => if v = 0 ∨ v = Pi.single 0 1 ∨ v = Pi.single 1 1 then 1 else 0

theorem subPair_one : subPair (csOne (α := Fin 3)) = csOne (α := Fin 2) := by
  funext v
  unfold subPair csOne
  by_cases hv : v = 0
  · subst hv
    simp
  · simp only [hv, ite_false]
    apply Finset.sum_eq_zero
    intro m hm
    split_ifs with hpar hzero
    · exfalso
      have hm0 : m = 0 := by simpa using congrFun hzero 2
      have ha0 : (v 0 - m) / 2 = 0 := by simpa using congrFun hzero 0
      have hb0 : (v 1 - m) / 2 = 0 := by simpa using congrFun hzero 1
      apply hv
      funext c
      fin_cases c
      · change v 0 = 0; omega
      · change v 1 = 0; omega
    · simp
    · rfl

theorem subPair_add (F G : CommSeries (Fin 3)) :
    subPair (csAdd F G) = csAdd (subPair F) (subPair G) := by
  funext v
  unfold subPair csAdd
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m _
  split_ifs <;> ring

theorem subPair_sub (F G : CommSeries (Fin 3)) :
    subPair (csSub F G) = csSub (subPair F) (subPair G) := by
  funext v
  unfold subPair csSub
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro m _
  split_ifs <;> ring

theorem subPair_mul (F G : CommSeries (Fin 3)) :
    subPair (csMul F G) = csMul (subPair F) (subPair G) := by
  funext v
  let B3 : Finset (Fin 3 → ℕ) := boxFinset ![v 0, v 1, min (v 0) (v 1)]
  let T : Finset ((Fin 3 → ℕ) × (Fin 3 → ℕ)) :=
    (B3 ×ˢ B3).filter fun p =>
      2 * (p.1 0 + p.2 0) + (p.1 2 + p.2 2) = v 0 ∧
      2 * (p.1 1 + p.2 1) + (p.1 2 + p.2 2) = v 1
  have hmemT : ∀ p : (Fin 3 → ℕ) × (Fin 3 → ℕ), p ∈ T ↔
      2 * (p.1 0 + p.2 0) + (p.1 2 + p.2 2) = v 0 ∧
      2 * (p.1 1 + p.2 1) + (p.1 2 + p.2 2) = v 1 := by
    intro p
    simp only [T, Finset.mem_filter, Finset.mem_product, B3, mem_boxFinset]
    constructor
    · exact fun h => h.2
    · rintro ⟨h0, h1⟩
      refine ⟨⟨?_, ?_⟩, h0, h1⟩
      · intro c; fin_cases c <;> simp <;> omega
      · intro c; fin_cases c <;> simp <;> omega
  have hlhs : subPair (csMul F G) v =
      ∑ p ∈ T, (2 : ℤ) ^ (p.1 2 + p.2 2) * F p.1 * G p.2 := by
    unfold subPair csMul
    let Mset := (Finset.range (min (v 0) (v 1) + 1)).filter fun m =>
      (v 0 - m) % 2 = 0 ∧ (v 1 - m) % 2 = 0
    have hfilt :
        (∑ m ∈ Finset.range (min (v 0) (v 1) + 1),
          if (v 0 - m) % 2 = 0 ∧ (v 1 - m) % 2 = 0 then
            (2 : ℤ) ^ m * ∑ w₁ ∈ boxFinset ![(v 0 - m) / 2, (v 1 - m) / 2, m],
              F w₁ * G (fun c => (![(v 0 - m) / 2, (v 1 - m) / 2, m] : Fin 3 → ℕ) c - w₁ c)
          else 0) =
        ∑ m ∈ Mset, ∑ w₁ ∈ boxFinset ![(v 0 - m) / 2, (v 1 - m) / 2, m],
          (2 : ℤ) ^ m * (F w₁ * G (fun c => (![(v 0 - m) / 2, (v 1 - m) / 2, m] : Fin 3 → ℕ) c - w₁ c)) := by
      rw [← Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro m _
      rw [Finset.mul_sum]
    rw [hfilt, ← Finset.sum_sigma (f := fun x : Σ m : ℕ, Fin 3 → ℕ =>
      (2 : ℤ) ^ x.1 * (F x.2 * G (fun c => (![(v 0 - x.1) / 2, (v 1 - x.1) / 2, x.1] : Fin 3 → ℕ) c - x.2 c)))]
    refine Finset.sum_bij (fun x _ =>
      (x.2, fun c => (![(v 0 - x.1) / 2, (v 1 - x.1) / 2, x.1] : Fin 3 → ℕ) c - x.2 c)) ?_ ?_ ?_ ?_
    · intro x hx
      rcases Finset.mem_sigma.mp hx with ⟨hm, hw₁⟩
      rcases Finset.mem_filter.mp hm with ⟨hmr, hpar0, hpar1⟩
      have hmle : x.1 ≤ min (v 0) (v 1) := Nat.le_of_lt_succ (Finset.mem_range.mp hmr)
      have hw1' := mem_boxFinset.mp hw₁
      have h0le := hw1' 0; have h1le := hw1' 1; have h2le := hw1' 2
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0le h1le h2le
      rw [hmemT]
      dsimp only
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      omega
    · intro x₁ hx₁ x₂ hx₂ h
      rcases Finset.mem_sigma.mp hx₁ with ⟨hm₁, hw₁⟩
      rcases Finset.mem_sigma.mp hx₂ with ⟨hm₂, hw₂⟩
      have hfst : x₁.2 = x₂.2 := congrArg Prod.fst h
      have hsnd := congrFun (congrArg Prod.snd h) 2
      have h2le1 : x₁.2 2 ≤ x₁.1 := by simpa using mem_boxFinset.mp hw₁ 2
      have h2le2 : x₂.2 2 ≤ x₂.1 := by simpa using mem_boxFinset.mp hw₂ 2
      have hx2eq : x₁.2 2 = x₂.2 2 := congrFun hfst 2
      have hm_eq : x₁.1 = x₂.1 := by simp at hsnd; omega
      cases x₁; cases x₂
      simp only at hm_eq hfst
      subst hm_eq; subst hfst; rfl
    · intro p hp
      rcases (hmemT p).mp hp with ⟨h0, h1⟩
      let m := p.1 2 + p.2 2
      have hm_mem : m ∈ Mset := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_, ?_⟩ <;> omega
      have hp1_mem : p.1 ∈ boxFinset ![(v 0 - m) / 2, (v 1 - m) / 2, m] := by
        rw [mem_boxFinset]
        intro c; fin_cases c <;> simp [m] <;> omega
      refine ⟨⟨m, p.1⟩, Finset.mem_sigma.mpr ⟨hm_mem, hp1_mem⟩, ?_⟩
      apply Prod.ext
      · rfl
      · funext c; fin_cases c <;> simp [m] <;> omega
    · intro x hx
      rcases Finset.mem_sigma.mp hx with ⟨_, hw₁⟩
      have h2le : x.2 2 ≤ x.1 := by simpa using mem_boxFinset.mp hw₁ 2
      have hadd : x.2 2 + (x.1 - x.2 2) = x.1 := Nat.add_sub_of_le h2le
      dsimp only
      simp only [Matrix.cons_val, hadd]
      ring
  have hrhs : csMul (subPair F) (subPair G) v =
      ∑ p ∈ T, (2 : ℤ) ^ (p.1 2 + p.2 2) * F p.1 * G p.2 := by
    unfold csMul subPair
    let S1 (u : Fin 2 → ℕ) := (Finset.range (min (u 0) (u 1) + 1)).filter fun m₁ =>
      (u 0 - m₁) % 2 = 0 ∧ (u 1 - m₁) % 2 = 0
    let S2 (u : Fin 2 → ℕ) := (Finset.range (min (v 0 - u 0) (v 1 - u 1) + 1)).filter fun m₂ =>
      (v 0 - u 0 - m₂) % 2 = 0 ∧ (v 1 - u 1 - m₂) % 2 = 0
    have hstep1 :
        (∑ u ∈ boxFinset v,
          (∑ m₁ ∈ Finset.range (min (u 0) (u 1) + 1),
            if (u 0 - m₁) % 2 = 0 ∧ (u 1 - m₁) % 2 = 0 then
              (2 : ℤ) ^ m₁ * F ![(u 0 - m₁) / 2, (u 1 - m₁) / 2, m₁]
            else 0) *
          (∑ m₂ ∈ Finset.range (min (v 0 - u 0) (v 1 - u 1) + 1),
            if (v 0 - u 0 - m₂) % 2 = 0 ∧ (v 1 - u 1 - m₂) % 2 = 0 then
              (2 : ℤ) ^ m₂ * G ![(v 0 - u 0 - m₂) / 2, (v 1 - u 1 - m₂) / 2, m₂]
            else 0)) =
        ∑ u ∈ boxFinset v, ∑ m ∈ S1 u ×ˢ S2 u,
          ((2 : ℤ) ^ m.1 * F ![(u 0 - m.1) / 2, (u 1 - m.1) / 2, m.1]) *
          ((2 : ℤ) ^ m.2 * G ![(v 0 - u 0 - m.2) / 2, (v 1 - u 1 - m.2) / 2, m.2]) := by
      apply Finset.sum_congr rfl
      intro u _
      rw [← Finset.sum_filter, ← Finset.sum_filter, Finset.sum_mul_sum, Finset.sum_product]
    rw [hstep1, ← Finset.sum_sigma (f := fun x : Σ _u : Fin 2 → ℕ, ℕ × ℕ =>
      ((2 : ℤ) ^ x.2.1 * F ![(x.1 0 - x.2.1) / 2, (x.1 1 - x.2.1) / 2, x.2.1]) *
      ((2 : ℤ) ^ x.2.2 * G ![(v 0 - x.1 0 - x.2.2) / 2, (v 1 - x.1 1 - x.2.2) / 2, x.2.2]))]
    refine Finset.sum_bij (fun x _ =>
      (![(x.1 0 - x.2.1) / 2, (x.1 1 - x.2.1) / 2, x.2.1],
       ![(v 0 - x.1 0 - x.2.2) / 2, (v 1 - x.1 1 - x.2.2) / 2, x.2.2])) ?_ ?_ ?_ ?_
    · intro x hx
      rcases Finset.mem_sigma.mp hx with ⟨hu, hm⟩
      rcases Finset.mem_product.mp hm with ⟨hm1, hm2⟩
      rcases Finset.mem_filter.mp hm1 with ⟨hm1r, h1p0, h1p1⟩
      rcases Finset.mem_filter.mp hm2 with ⟨hm2r, h2p0, h2p1⟩
      have hu' := mem_boxFinset.mp hu
      have hu0 := hu' 0; have hu1 := hu' 1
      have hm1le : x.2.1 ≤ min (x.1 0) (x.1 1) := Nat.le_of_lt_succ (Finset.mem_range.mp hm1r)
      have hm2le : x.2.2 ≤ min (v 0 - x.1 0) (v 1 - x.1 1) := Nat.le_of_lt_succ (Finset.mem_range.mp hm2r)
      rw [hmemT]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      omega
    · intro x₁ hx₁ x₂ hx₂ h
      rcases Finset.mem_sigma.mp hx₁ with ⟨hu₁, hm₁⟩
      rcases Finset.mem_sigma.mp hx₂ with ⟨hu₂, hm₂⟩
      rcases Finset.mem_product.mp hm₁ with ⟨hm1₁, hm2₁⟩
      rcases Finset.mem_product.mp hm₂ with ⟨hm1₂, hm2₂⟩
      rcases Finset.mem_filter.mp hm1₁ with ⟨hm1r₁, h1p0₁, h1p1₁⟩
      rcases Finset.mem_filter.mp hm1₂ with ⟨hm1r₂, h1p0₂, h1p1₂⟩
      have hfst := congrArg Prod.fst h
      have hsnd := congrArg Prod.snd h
      have ha_eq := congrFun hfst 0
      have hb_eq := congrFun hfst 1
      have hm1_eq : x₁.2.1 = x₂.2.1 := by simpa using congrFun hfst 2
      have hm2_eq : x₁.2.2 = x₂.2.2 := by simpa using congrFun hsnd 2
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at ha_eq hb_eq
      have hm1le₁ : x₁.2.1 ≤ min (x₁.1 0) (x₁.1 1) := Nat.le_of_lt_succ (Finset.mem_range.mp hm1r₁)
      have hm1le₂ : x₂.2.1 ≤ min (x₂.1 0) (x₂.1 1) := Nat.le_of_lt_succ (Finset.mem_range.mp hm1r₂)
      have hu_eq : x₁.1 = x₂.1 := by
        funext c; fin_cases c <;> simp <;> omega
      have hm_eq : x₁.2 = x₂.2 := Prod.ext hm1_eq hm2_eq
      cases x₁; cases x₂
      simp only at hu_eq hm_eq
      subst hu_eq; subst hm_eq; rfl
    · intro p hp
      rcases (hmemT p).mp hp with ⟨h0, h1⟩
      let u : Fin 2 → ℕ := ![2 * p.1 0 + p.1 2, 2 * p.1 1 + p.1 2]
      have hu_mem : u ∈ boxFinset v := by
        rw [mem_boxFinset]
        intro c; fin_cases c <;> simp [u] <;> omega
      have hm1_mem : p.1 2 ∈ S1 u := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_, ?_⟩ <;> simp [u]
      have hm2_mem : p.2 2 ∈ S2 u := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_, ?_⟩ <;> simp [u] <;> omega
      refine ⟨⟨u, (p.1 2, p.2 2)⟩, Finset.mem_sigma.mpr ⟨hu_mem, Finset.mem_product.mpr ⟨hm1_mem, hm2_mem⟩⟩, ?_⟩
      apply Prod.ext
      · funext c; fin_cases c <;> simp [u]
      · funext c; fin_cases c <;> simp [u] <;> omega
    · intro x _
      dsimp only
      simp only [Matrix.cons_val, pow_add]
      ring
  exact hlhs.trans hrhs.symm

theorem subPair_pow (F : CommSeries (Fin 3)) (r : ℕ) :
    subPair (csPow F r) = csPow (subPair F) r := by
  induction r with
  | zero => exact subPair_one
  | succ r ih => simp only [csPow, subPair_mul, ih]

theorem csHist_W2_eq_subPair : csHist W2_finset = subPair csZ3 := by
  funext v
  unfold csZ3 csHist subPair
  have hW_filt :
      (W2_finset.filter (fun w => ∀ c : Fin 2, w.count c = v c)).card =
      ∑ u ∈ Z3_finset.filter (fun u =>
        2 * u.count 0 + u.count 2 = v 0 ∧ 2 * u.count 1 + u.count 2 = v 1),
        2 ^ (u.count 2) := by
    have hEq : W2_finset.filter (fun w => ∀ c : Fin 2, w.count c = v c) =
        (Z3_finset.filter (fun u =>
          2 * u.count 0 + u.count 2 = v 0 ∧ 2 * u.count 1 + u.count 2 = v 1)).biUnion expandWord := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_biUnion, mem_W2_finset]
      constructor
      · rintro ⟨⟨u, hu, hwu⟩, hcnt⟩
        rcases expandWord_count u hwu with ⟨h0, h1⟩
        exact ⟨u, ⟨hu, by rw [← h0, hcnt 0], by rw [← h1, hcnt 1]⟩, hwu⟩
      · rintro ⟨u, ⟨hu, h0, h1⟩, hwu⟩
        rcases expandWord_count u hwu with ⟨hc0, hc1⟩
        refine ⟨⟨u, hu, hwu⟩, fun c => ?_⟩
        fin_cases c
        · exact hc0.trans h0
        · exact hc1.trans h1
    rw [hEq, Finset.card_biUnion]
    · exact Finset.sum_congr rfl fun u _ => expandWord_card u
    · intro u₁ _ u₂ _ hne
      exact expandWord_disjoint hne
  have hfib :
      (∑ u ∈ Z3_finset.filter (fun u =>
        2 * u.count 0 + u.count 2 = v 0 ∧ 2 * u.count 1 + u.count 2 = v 1),
        (2 : ℤ) ^ (u.count 2)) =
      ∑ m ∈ Finset.range (min (v 0) (v 1) + 1),
        if (v 0 - m) % 2 = 0 ∧ (v 1 - m) % 2 = 0 then
          (2 : ℤ) ^ m *
            ((Z3_finset.filter (fun u => ∀ c : Fin 3,
              u.count c = (![(v 0 - m) / 2, (v 1 - m) / 2, m] : Fin 3 → ℕ) c)).card : ℤ)
        else 0 := by
    let U := Z3_finset.filter (fun u =>
      2 * u.count 0 + u.count 2 = v 0 ∧ 2 * u.count 1 + u.count 2 = v 1)
    have hmaps : ∀ u ∈ U, u.count 2 ∈ Finset.range (min (v 0) (v 1) + 1) := by
      intro u hu
      rcases (Finset.mem_filter.mp hu).2 with ⟨h0, h1⟩
      exact Finset.mem_range.mpr (by omega)
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    apply Finset.sum_congr rfl
    intro m hm
    have hmle : m ≤ min (v 0) (v 1) := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
    by_cases hpar : (v 0 - m) % 2 = 0 ∧ (v 1 - m) % 2 = 0
    · simp only [hpar, and_self, ite_true]
      have hset : U.filter (fun u => u.count 2 = m) =
          Z3_finset.filter (fun u => ∀ c : Fin 3,
            u.count c = (![(v 0 - m) / 2, (v 1 - m) / 2, m] : Fin 3 → ℕ) c) := by
        ext u
        simp only [U, Finset.mem_filter]
        constructor
        · rintro ⟨⟨hu, h0, h1⟩, h2⟩
          refine ⟨hu, fun c => ?_⟩
          fin_cases c <;> simp <;> omega
        · rintro ⟨hu, hcnt⟩
          have h0 := hcnt 0; have h1 := hcnt 1; have h2 := hcnt 2
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2
          exact ⟨⟨hu, by omega, by omega⟩, h2⟩
      rw [hset]
      have hconst : ∀ u ∈ Z3_finset.filter (fun u => ∀ c : Fin 3,
            u.count c = (![(v 0 - m) / 2, (v 1 - m) / 2, m] : Fin 3 → ℕ) c),
          (2 : ℤ) ^ (u.count 2) = (2 : ℤ) ^ m := by
        intro u hu
        have h2 := (Finset.mem_filter.mp hu).2 2
        simp only [Matrix.cons_val] at h2
        rw [h2]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, mul_comm]
    · simp only [hpar, ite_false]
      have hemp : U.filter (fun u => u.count 2 = m) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro u hu h2
        rcases (Finset.mem_filter.mp hu).2 with ⟨h0, h1⟩
        apply hpar; omega
      rw [hemp, Finset.sum_empty]
  have hcast : ((W2_finset.filter (fun w => ∀ c : Fin 2, w.count c = v c)).card : ℤ) =
      ∑ u ∈ Z3_finset.filter (fun u =>
        2 * u.count 0 + u.count 2 = v 0 ∧ 2 * u.count 1 + u.count 2 = v 1),
        (2 : ℤ) ^ (u.count 2) := by
    rw [hW_filt]; push_cast; rfl
  convert hcast.trans hfib

/-- Key Section 10 identity: `subPair (1 - a - b - z) = (1 - x - y)(1 + x + y)`. -/
theorem subPair_csD :
    subPair (csD (α := Fin 3)) = csMul (csD (α := Fin 2)) csOnePlusXY := by
  have hsingle2 : ∀ v : Fin 2 → ℕ,
      (v = 0 ∨ v = Pi.single 0 1 ∨ v = Pi.single 1 1) ↔ v 0 + v 1 ≤ 1 := by
    intro v
    constructor
    · rintro (rfl | rfl | rfl) <;> simp
    · intro hle
      have hv : v = ![v 0, v 1] := by funext c; fin_cases c <;> rfl
      have h0 : v 0 = 0 ∨ v 0 = 1 := by omega
      have h1 : v 1 = 0 ∨ v 1 = 1 := by omega
      rcases h0 with hv0 | hv0 <;> rcases h1 with hv1 | hv1
      · left; funext c; fin_cases c <;> simp [hv0, hv1]
      · right; right; funext c; fin_cases c <;> simp [hv0, hv1]
      · right; left; funext c; fin_cases c <;> simp [hv0, hv1]
      · omega
  have hD2_zero : ∀ u : Fin 2 → ℕ, 1 < u 0 + u 1 → csD u = 0 := by
    intro u hgt
    unfold csD
    have h0 : u ≠ 0 := by intro h; subst h; simp at hgt
    have hs : ¬∃ c : Fin 2, u = Pi.single c 1 := by
      rintro ⟨c, rfl⟩; fin_cases c <;> simp at hgt
    simp [h0, hs]
  have hD3_zero : ∀ u : Fin 3 → ℕ, 1 < u 0 + u 1 + u 2 → csD u = 0 := by
    intro u hgt
    unfold csD
    have h0 : u ≠ 0 := by intro h; subst h; simp at hgt
    have hs : ¬∃ c : Fin 3, u = Pi.single c 1 := by
      rintro ⟨c, rfl⟩; fin_cases c <;> simp at hgt
    simp [h0, hs]
  funext v
  by_cases hbig : 2 < v 0 + v 1
  · have hlhs : subPair (csD (α := Fin 3)) v = 0 := by
      unfold subPair
      apply Finset.sum_eq_zero
      intro m hm
      have hmle : m ≤ min (v 0) (v 1) := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
      split_ifs with hpar
      · have hgt : 1 < (![(v 0 - m) / 2, (v 1 - m) / 2, m] : Fin 3 → ℕ) 0 +
            (![(v 0 - m) / 2, (v 1 - m) / 2, m] : Fin 3 → ℕ) 1 +
            (![(v 0 - m) / 2, (v 1 - m) / 2, m] : Fin 3 → ℕ) 2 := by
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          omega
        rw [hD3_zero _ hgt, mul_zero]
      · rfl
    have hrhs : csMul (csD (α := Fin 2)) csOnePlusXY v = 0 := by
      unfold csMul
      apply Finset.sum_eq_zero
      intro u hu
      have hu' := mem_boxFinset.mp hu
      have hu0 := hu' 0; have hu1 := hu' 1
      by_cases h1 : 1 < u 0 + u 1
      · rw [hD2_zero u h1, zero_mul]
      · have h2 : ¬((fun c => v c - u c) 0 + (fun c => v c - u c) 1 ≤ 1) := by dsimp; omega
        have h3 : csOnePlusXY (fun c => v c - u c) = 0 := by
          unfold csOnePlusXY
          simp only [hsingle2, h2, ite_false]
        rw [h3, mul_zero]
    rw [hlhs, hrhs]
  · have hsum_le : v 0 + v 1 ≤ 2 := by omega
    have hv_eq : v = ![v 0, v 1] := by funext c; fin_cases c <;> rfl
    have hD2_eval : ∀ a b : ℕ, csD (![a, b] : Fin 2 → ℕ) =
        if a = 0 ∧ b = 0 then 1 else if (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) then -1 else 0 := by
      intro a b
      unfold csD
      have h0iff : (![a, b] : Fin 2 → ℕ) = 0 ↔ a = 0 ∧ b = 0 := by
        constructor
        · intro h; exact ⟨by simpa using congrFun h 0, by simpa using congrFun h 1⟩
        · rintro ⟨rfl, rfl⟩; funext c; fin_cases c <;> rfl
      have hsiff : (∃ c : Fin 2, (![a, b] : Fin 2 → ℕ) = Pi.single c 1) ↔
          (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) := by
        constructor
        · rintro ⟨c, hc⟩
          fin_cases c
          · left; exact ⟨by simpa using congrFun hc 0, by simpa using congrFun hc 1⟩
          · right; exact ⟨by simpa using congrFun hc 0, by simpa using congrFun hc 1⟩
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨0, by funext c; fin_cases c <;> rfl⟩
          · exact ⟨1, by funext c; fin_cases c <;> rfl⟩
      simp only [h0iff, hsiff]
    have hD3_eval : ∀ a b z : ℕ, csD (![a, b, z] : Fin 3 → ℕ) =
        if a = 0 ∧ b = 0 ∧ z = 0 then 1
        else if (a = 1 ∧ b = 0 ∧ z = 0) ∨ (a = 0 ∧ b = 1 ∧ z = 0) ∨ (a = 0 ∧ b = 0 ∧ z = 1) then -1
        else 0 := by
      intro a b z
      unfold csD
      have h0iff : (![a, b, z] : Fin 3 → ℕ) = 0 ↔ a = 0 ∧ b = 0 ∧ z = 0 := by
        constructor
        · intro h
          exact ⟨by simpa using congrFun h 0, by simpa using congrFun h 1, by simpa using congrFun h 2⟩
        · rintro ⟨rfl, rfl, rfl⟩; funext c; fin_cases c <;> rfl
      have hsiff : (∃ c : Fin 3, (![a, b, z] : Fin 3 → ℕ) = Pi.single c 1) ↔
          (a = 1 ∧ b = 0 ∧ z = 0) ∨ (a = 0 ∧ b = 1 ∧ z = 0) ∨ (a = 0 ∧ b = 0 ∧ z = 1) := by
        constructor
        · rintro ⟨c, hc⟩
          fin_cases c
          · left; exact ⟨by simpa using congrFun hc 0, by simpa using congrFun hc 1, by simpa using congrFun hc 2⟩
          · right; left; exact ⟨by simpa using congrFun hc 0, by simpa using congrFun hc 1, by simpa using congrFun hc 2⟩
          · right; right; exact ⟨by simpa using congrFun hc 0, by simpa using congrFun hc 1, by simpa using congrFun hc 2⟩
        · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
          · exact ⟨0, by funext c; fin_cases c <;> rfl⟩
          · exact ⟨1, by funext c; fin_cases c <;> rfl⟩
          · exact ⟨2, by funext c; fin_cases c <;> rfl⟩
      simp only [h0iff, hsiff]
    have hrhs_expand : ∀ a b : ℕ, csMul (csD (α := Fin 2)) csOnePlusXY ![a, b] =
        ∑ i ∈ Finset.range (a + 1), ∑ j ∈ Finset.range (b + 1),
          csD (![i, j] : Fin 2 → ℕ) * (if (a - i) + (b - j) ≤ 1 then 1 else 0) := by
      intro a b
      unfold csMul
      rw [← Finset.sum_product']
      refine Finset.sum_bij (fun u _ => (u 0, u 1)) ?_ ?_ ?_ ?_
      · intro u hu
        have hu' := mem_boxFinset.mp hu
        exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by simpa using Nat.lt_succ_of_le (hu' 0)),
          Finset.mem_range.mpr (by simpa using Nat.lt_succ_of_le (hu' 1))⟩
      · intro u₁ _ u₂ _ h
        funext c; fin_cases c
        · exact congrArg Prod.fst h
        · exact congrArg Prod.snd h
      · intro p hp
        rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
        refine ⟨![p.1, p.2], mem_boxFinset.mpr (fun c => by
          fin_cases c <;> simp [Nat.le_of_lt_succ (Finset.mem_range.mp hp1),
            Nat.le_of_lt_succ (Finset.mem_range.mp hp2)]), rfl⟩
      · intro u _
        have hu_eq : u = ![u 0, u 1] := by funext c; fin_cases c <;> rfl
        conv_lhs => rw [hu_eq]
        unfold csOnePlusXY
        simp only [hsingle2]
        simp
    have hcase : ∀ a b : ℕ, a + b ≤ 2 →
        subPair (csD (α := Fin 3)) ![a, b] = csMul (csD (α := Fin 2)) csOnePlusXY ![a, b] := by
      intro a b hab
      rw [hrhs_expand]
      rw [subPair_vec]
      simp only [hD2_eval, hD3_eval]
      have ha : a = 0 ∨ a = 1 ∨ a = 2 := by omega
      have hb : b = 0 ∨ b = 1 ∨ b = 2 := by omega
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> first | omega | decide
    rw [hv_eq]
    exact hcase (v 0) (v 1) hsum_le

/-- Exact Section 10 transfer identity: `B_r(W) = (1 + x + y) · subPair(B_r(Z))`. -/
theorem treeExcess_W2_pow_eq (r : ℕ) :
    treeExcess (codePowFinset W2_finset r) =
      csMul csOnePlusXY (subPair (treeExcess (codePowFinset Z3_finset r))) := by
  apply csMul_left_cancel_of_const_one (P := csD (α := Fin 2)) (by simp [csD])
  calc csMul (csD (α := Fin 2)) (treeExcess (codePowFinset W2_finset r))
      = csSub csOne (csPow (csHist W2_finset) r) := by
        rw [csD_mul_treeExcess, csHist_codePowFinset W2_finset W2_isCode r]
    _ = csSub (subPair csOne) (subPair (csPow csZ3 r)) := by
        rw [csHist_W2_eq_subPair, subPair_one, subPair_pow]
    _ = subPair (csSub csOne (csPow csZ3 r)) := (subPair_sub _ _).symm
    _ = subPair (csMul (csD (α := Fin 3)) (treeExcess (codePowFinset Z3_finset r))) := by
        rw [csD_mul_treeExcess, csHist_codePowFinset Z3_finset Z3_isCode r]; rfl
    _ = csMul (subPair (csD (α := Fin 3))) (subPair (treeExcess (codePowFinset Z3_finset r))) :=
        subPair_mul _ _
    _ = csMul (csMul (csD (α := Fin 2)) csOnePlusXY)
          (subPair (treeExcess (codePowFinset Z3_finset r))) := by rw [subPair_csD]
    _ = csMul (csD (α := Fin 2))
          (csMul csOnePlusXY (subPair (treeExcess (codePowFinset Z3_finset r)))) :=
        csMul_assoc _ _ _

/-- Helper expanding `csMul csOnePlusXY F ![a, b]` when `1 ≤ a` and `1 ≤ b`. -/
theorem csMul_csOnePlusXY_eval (F : CommSeries (Fin 2)) {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    csMul csOnePlusXY F ![a, b] = F ![a, b] + F ![a - 1, b] + F ![a, b - 1] := by
  unfold csMul
  let v : Fin 2 → ℕ := ![a, b]
  let e0 : Fin 2 → ℕ := Pi.single 0 1
  let e1 : Fin 2 → ℕ := Pi.single 1 1
  have h00 : (0 : Fin 2 → ℕ) ≠ e0 := by intro h; have := congrFun h 0; simp [e0] at this
  have h01 : (0 : Fin 2 → ℕ) ≠ e1 := by intro h; have := congrFun h 1; simp [e1] at this
  have h01' : e0 ≠ e1 := by intro h; have := congrFun h 0; simp [e0, e1] at this
  have hmem0 : (0 : Fin 2 → ℕ) ∈ boxFinset v := mem_boxFinset.mpr fun _ => Nat.zero_le _
  have hmeme0 : e0 ∈ boxFinset v := mem_boxFinset.mpr fun c => by fin_cases c <;> simp [v, e0, ha]
  have hmeme1 : e1 ∈ boxFinset v := mem_boxFinset.mpr fun c => by fin_cases c <;> simp [v, e1, hb]
  have hfilt :
      (∑ u ∈ boxFinset v, csOnePlusXY u * F (fun c => v c - u c)) =
      ∑ u ∈ (boxFinset v).filter (fun u => u = 0 ∨ u = e0 ∨ u = e1),
        csOnePlusXY u * F (fun c => v c - u c) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro u _
    unfold csOnePlusXY
    split_ifs <;> simp
  have hset : (boxFinset v).filter (fun u => u = 0 ∨ u = e0 ∨ u = e1) = {0, e0, e1} := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · exact fun h => h.2
    · rintro (rfl | rfl | rfl)
      · exact ⟨hmem0, Or.inl rfl⟩
      · exact ⟨hmeme0, Or.inr (Or.inl rfl)⟩
      · exact ⟨hmeme1, Or.inr (Or.inr rfl)⟩
  rw [hfilt, hset, Finset.sum_insert (by simp [h00, h01]), Finset.sum_pair h01']
  have hc0 : csOnePlusXY 0 = 1 := by simp [csOnePlusXY]
  have hce0 : csOnePlusXY e0 = 1 := by simp [csOnePlusXY, e0]
  have hce1 : csOnePlusXY e1 = 1 := by simp [csOnePlusXY, e1]
  have hs0 : (fun c : Fin 2 => v c - (0 : Fin 2 → ℕ) c) = ![a, b] := by
    funext c; fin_cases c <;> simp [v]
  have hse0 : (fun c : Fin 2 => v c - e0 c) = ![a - 1, b] := by
    funext c; fin_cases c <;> simp [v, e0]
  have hse1 : (fun c : Fin 2 => v c - e1 c) = ![a, b - 1] := by
    funext c; fin_cases c <;> simp [v, e1]
  rw [hc0, hce0, hce1, hs0, hse0, hse1]
  ring

/-- Helper: `subPair F ![a, b] = 0` whenever `a` and `b` have opposite parity. -/
theorem subPair_eq_zero_of_ne_mod_two (F : CommSeries (Fin 3)) {a b : ℕ}
    (hpar : a % 2 ≠ b % 2) : subPair F ![a, b] = 0 := by
  rw [subPair_vec]
  apply Finset.sum_eq_zero
  intro m hm
  have hmle : m ≤ min a b := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
  split_ifs with h
  · exfalso; omega
  · rfl

/-- **Section 10 exact permanent deficit**: `[x^(16r-3) y^(6r+1)] B_r(W) = -2` for all `r ≥ 1`. -/
theorem treeExcess_W2_pow_exact_deficit {r : ℕ} (hr : 1 ≤ r) :
    treeExcess (codePowFinset W2_finset r) ![16 * r - 3, 6 * r + 1] = -2 := by
  rw [treeExcess_W2_pow_eq]
  rw [csMul_csOnePlusXY_eval _ (by omega) (by omega)]
  have hshift1 : subPair (treeExcess (codePowFinset Z3_finset r)) ![16 * r - 3 - 1, 6 * r + 1] = 0 :=
    subPair_eq_zero_of_ne_mod_two _ (by omega)
  have hshift2 : subPair (treeExcess (codePowFinset Z3_finset r)) ![16 * r - 3, 6 * r + 1 - 1] = 0 :=
    subPair_eq_zero_of_ne_mod_two _ (by omega)
  rw [hshift1, hshift2, add_zero, add_zero]
  rw [subPair_vec]
  have h1mem : 1 ∈ Finset.range (min (16 * r - 3) (6 * r + 1) + 1) :=
    Finset.mem_range.mpr (by omega)
  rw [Finset.sum_eq_single 1]
  · have hpar1 : (16 * r - 3 - 1) % 2 = 0 ∧ (6 * r + 1 - 1) % 2 = 0 := by omega
    have ha1 : (16 * r - 3 - 1) / 2 = 8 * r - 2 := by omega
    have hb1 : (6 * r + 1 - 1) / 2 = 3 * r := by omega
    simp only [hpar1, and_self, ite_true, ha1, hb1, treeExcess_Z3_pow_exact_deficit hr]
    norm_num
  · intro m hm hmne
    have hmle : m ≤ min (16 * r - 3) (6 * r + 1) := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
    split_ifs with hpar
    · have hm3 : 3 ≤ m := by omega
      have hwt : 2 * (r : ℤ) - 1 <
          wt3 ![(16 * r - 3 - m) / 2, (6 * r + 1 - m) / 2, m] := by
        unfold wt3
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        omega
      rw [treeExcess_Z3_pow_wtLe hr _ hwt, mul_zero]
    · rfl
  · intro h; exact absurd h1mem h

theorem W2_pow_not_commutatively_prefix {r : ℕ} (hr : 1 ≤ r) :
    ¬ IsCommutativelyPrefix (codePow (W2_finset : Set (List (Fin 2))) r) := by
  intro hcp
  rw [← codePowFinset_coe] at hcp
  have hne : ∀ w ∈ codePowFinset W2_finset r, w ≠ [] := by
    intro w hw
    rw [← Finset.mem_coe, codePowFinset_coe] at hw
    rcases hw with ⟨l, hlen, hl, rfl⟩
    cases l with
    | nil => simp at hlen; omega
    | cons u t =>
      simp only [List.flatten_cons, ne_eq, List.append_eq_nil_iff, not_and]
      intro hu; exact absurd hu (W2_ne_nil u (hl u (by simp)))
  have hnonneg := (prefix_tree_criterion (codePowFinset W2_finset r) hne).mp hcp
    ![16 * r - 3, 6 * r + 1]
  rw [treeExcess_W2_pow_exact_deficit hr] at hnonneg
  omega

/-! ### 5. Section 10: Larger alphabets (`|α| ≥ 2`) and the unary case (`|α| = 1`) -/

/-- Inverse image of a single binary word under the map `π : α → Fin 2` sending `a₀ ↦ 0` and
all other letters `c ≠ a₀ ↦ 1`. -/
def liftWord {α : Type*} [Fintype α] [DecidableEq α] (a₀ : α) : List (Fin 2) → Finset (List α)
  | [] => {[]}
  | 0 :: t => (liftWord a₀ t).image (List.cons a₀)
  | 1 :: t => ((Finset.univ.erase a₀) ×ˢ liftWord a₀ t).image fun p => p.1 :: p.2

theorem mem_liftWord_iff {α : Type*} [Fintype α] [DecidableEq α] (a₀ : α) :
    ∀ (y : List (Fin 2)) (w : List α),
      w ∈ liftWord a₀ y ↔ w.map (fun c => if c = a₀ then (0 : Fin 2) else 1) = y
  | [], w => by
    simp only [liftWord, Finset.mem_singleton, List.map_eq_nil_iff]
  | c :: t, w => by
    fin_cases c
    · simp only [liftWord, Finset.mem_image]
      constructor
      · rintro ⟨u, hu, rfl⟩
        simp [(mem_liftWord_iff a₀ t u).mp hu]
      · intro h
        cases w with
        | nil => simp at h
        | cons x u =>
          simp only [List.map_cons, List.cons.injEq] at h
          have hx : x = a₀ := by
            by_contra hne; simp [hne] at h
          subst x
          exact ⟨u, (mem_liftWord_iff a₀ t u).mpr h.2, rfl⟩
    · simp only [liftWord, Finset.mem_image, Finset.mem_product, Finset.mem_erase,
        Finset.mem_univ, and_true]
      constructor
      · rintro ⟨⟨x, u⟩, ⟨hne, hu⟩, rfl⟩
        simp [hne, (mem_liftWord_iff a₀ t u).mp hu]
      · intro h
        cases w with
        | nil => simp at h
        | cons x u =>
          simp only [List.map_cons, List.cons.injEq] at h
          have hx : x ≠ a₀ := by
            intro heq; subst heq; simp at h
          exact ⟨(x, u), ⟨hx, (mem_liftWord_iff a₀ t u).mpr h.2⟩, rfl⟩

theorem liftWord_disjoint {α : Type*} [Fintype α] [DecidableEq α] (a₀ : α)
    {y₁ y₂ : List (Fin 2)} (hne : y₁ ≠ y₂) :
    Disjoint (liftWord a₀ y₁) (liftWord a₀ y₂) := by
  rw [Finset.disjoint_left]
  intro w hw₁ hw₂
  have h1 := (mem_liftWord_iff a₀ y₁ w).mp hw₁
  have h2 := (mem_liftWord_iff a₀ y₂ w).mp hw₂
  exact hne (h1.symm.trans h2)

theorem liftWord_card {α : Type*} [Fintype α] [DecidableEq α] (a₀ : α) :
    ∀ y : List (Fin 2), (liftWord a₀ y).card = (Fintype.card α - 1) ^ (y.count 1)
  | [] => by simp [liftWord]
  | c :: t => by
    fin_cases c
    · simp only [liftWord, List.count_cons]
      rw [Finset.card_image_of_injective _ (fun _ _ h => (List.cons.inj h).2), liftWord_card]
      simp
    · simp only [liftWord, List.count_cons]
      rw [Finset.card_image_of_injective _ (fun p₁ p₂ h => by
        rcases List.cons.inj h with ⟨h1, h2⟩; exact Prod.ext h1 h2)]
      rw [Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ a₀), Finset.card_univ,
        liftWord_card]
      simp [pow_succ']

/-- Section 10: every finite alphabet `α` with `|α| ≥ 2` admits a finite complete maximal code
whose positive powers are never commutatively prefix. -/
theorem exists_complete_permanent_deficit_of_card_ge_two
    (α : Type) [Fintype α] [DecidableEq α] (hcard : 2 ≤ Fintype.card α) :
    ∃ W : Finset (List α),
      IsCompleteCode (W : Set (List α)) ∧
      IsMaximalCode (W : Set (List α)) ∧
      ∀ r : ℕ, 1 ≤ r → ¬ IsCommutativelyPrefix (codePow (W : Set (List α)) r) := by
  rcases Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card α) with ⟨a₀, a₁, ha01⟩
  let π : α → Fin 2 := fun c => if c = a₀ then 0 else 1
  let ι : Fin 2 → α := fun b => if b = 0 then a₀ else a₁
  have hπι : ∀ b : Fin 2, π (ι b) = b := by
    intro b; fin_cases b <;> simp [π, ι, ha01.symm]
  have hι_inj : Function.Injective ι := by
    intro b₁ b₂ h; fin_cases b₁ <;> fin_cases b₂ <;> simp [ι, ha01, ha01.symm] at h ⊢
  let Wset : Set (List α) := {w | w.map π ∈ W2_finset}
  have hWfin : Wset.Finite := by
    refine (W2_finset.biUnion (liftWord a₀)).finite_toSet.subset ?_
    intro w hw
    exact Finset.mem_biUnion.mpr ⟨w.map π, hw, (mem_liftWord_iff a₀ (w.map π) w).mpr rfl⟩
  let W : Finset (List α) := hWfin.toFinset
  have hmemW : ∀ w : List α, w ∈ W ↔ w.map π ∈ W2_finset := fun _ => Set.Finite.mem_toFinset hWfin
  have hW_eq : W = W2_finset.biUnion (liftWord a₀) := by
    ext w
    simp only [hmemW, Finset.mem_biUnion, mem_liftWord_iff]
    exact ⟨fun hw => ⟨w.map π, hw, rfl⟩, fun ⟨y, hy, heq⟩ => heq ▸ hy⟩
  have hW_code : IsCode (W : Set (List α)) := by
    refine ⟨?_, ?_⟩
    · intro w hw hnil
      have hmap := (hmemW w).mp hw
      subst hnil
      exact W2_ne_nil [] hmap rfl
    · intro l₁ l₂ hl₁ hl₂ hflat
      have hm1 : ∀ u ∈ l₁.map (List.map π), u ∈ (W2_finset : Set (List (Fin 2))) := by
        intro u hu
        rcases List.mem_map.mp hu with ⟨w, hw, rfl⟩
        exact (hmemW w).mp (hl₁ w hw)
      have hm2 : ∀ u ∈ l₂.map (List.map π), u ∈ (W2_finset : Set (List (Fin 2))) := by
        intro u hu
        rcases List.mem_map.mp hu with ⟨w, hw, rfl⟩
        exact (hmemW w).mp (hl₂ w hw)
      have hmflat : (l₁.map (List.map π)).flatten = (l₂.map (List.map π)).flatten := by
        rw [← List.map_flatten, ← List.map_flatten, hflat]
      have hmeq : l₁.map (List.map π) = l₂.map (List.map π) :=
        W2_isCode.2 _ _ hm1 hm2 hmflat
      have hlen_eq : l₁.map List.length = l₂.map List.length := by
        have h1 : (l₁.map (List.map π)).map List.length = l₁.map List.length := by
          simp [List.map_map, Function.comp_def]
        have h2 : (l₂.map (List.map π)).map List.length = l₂.map List.length := by
          simp [List.map_map, Function.comp_def]
        rw [← h1, ← h2, hmeq]
      exact list_eq_of_flatten_eq_of_map_length_eq hflat hlen_eq
  have hW_len : ∀ w ∈ W, w.length ≤ 64 := by
    intro w hw
    have := W2_length_le (w.map π) ((hmemW w).mp hw)
    simpa using this
  have hW_kraft : ∑ w ∈ W, (Fintype.card α) ^ (64 - w.length) = (Fintype.card α) ^ 64 := by
    let n : ℕ := Fintype.card α
    have hn_pos : (0 : ℚ) < n := by exact_mod_cast (by omega : 0 < n)
    let p : ℚ := 1 / n
    let q : ℚ := ((n - 1 : ℕ) : ℚ) / n
    have hpq : p + q = 1 := by
      have hn1 : ((n - 1 : ℕ) : ℚ) = (n : ℚ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      simp only [p, q, hn1]
      field_simp [ne_of_gt hn_pos]
      ring
    have hkraftQ : ∑ w ∈ W, ((n : ℚ)⁻¹) ^ w.length = 1 := by
      rw [hW_eq, Finset.sum_biUnion (fun y₁ _ y₂ _ hne => liftWord_disjoint a₀ hne)]
      have hterm : ∀ y ∈ W2_finset,
          (∑ w ∈ liftWord a₀ y, ((n : ℚ)⁻¹) ^ w.length) =
          p ^ (y.count 0) * q ^ (y.count 1) := by
        intro y _
        have hconst : ∀ w ∈ liftWord a₀ y, ((n : ℚ)⁻¹) ^ w.length = ((n : ℚ)⁻¹) ^ y.length := by
          intro w hw
          have hm := (mem_liftWord_iff a₀ y w).mp hw
          have hlen : w.length = y.length := by rw [← hm, List.length_map]
          rw [hlen]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, liftWord_card, nsmul_eq_mul]
        have hsum : y.count 0 + y.count 1 = y.length := by
          have hc := list_sum_count y
          simpa [Fin.sum_univ_two] using hc
        rw [← hsum, pow_add]
        simp only [p, q, div_eq_mul_inv, one_mul, mul_pow]
        push_cast
        ring
      rw [Finset.sum_congr rfl hterm]
      exact W2_bernoulli_eval p q hpq
    have hQ : ((∑ w ∈ W, n ^ (64 - w.length) : ℕ) : ℚ) = ((n ^ 64 : ℕ) : ℚ) := by
      calc ((∑ w ∈ W, n ^ (64 - w.length) : ℕ) : ℚ)
          = ∑ w ∈ W, (n : ℚ) ^ (64 - w.length) := by push_cast; rfl
        _ = ∑ w ∈ W, ((n : ℚ)⁻¹) ^ w.length * (n : ℚ) ^ 64 := by
            apply Finset.sum_congr rfl
            intro w hw
            have hle := hW_len w hw
            have hsplit : (64 : ℕ) = w.length + (64 - w.length) := (Nat.add_sub_of_le hle).symm
            conv_rhs => rw [hsplit, pow_add, ← mul_assoc, ← mul_pow,
              inv_mul_cancel₀ (ne_of_gt hn_pos), one_pow, one_mul]
        _ = (∑ w ∈ W, ((n : ℚ)⁻¹) ^ w.length) * (n : ℚ) ^ 64 := (Finset.sum_mul _ _ _).symm
        _ = (n : ℚ) ^ 64 := by rw [hkraftQ, one_mul]
        _ = ((n ^ 64 : ℕ) : ℚ) := by push_cast; rfl
    exact_mod_cast hQ
  have hW_max : IsMaximalCode (W : Set (List α)) :=
    maximal_of_kraft_eq_one (by omega) W 64 hW_code hW_len hW_kraft
  have hW_comp : IsCompleteCode (W : Set (List α)) :=
    complete_of_maximal ha01 hW_max
  refine ⟨W, hW_comp, hW_max, ?_⟩
  intro r hr hcp
  rcases hcp with ⟨Y, hYpref, e, he⟩
  -- Restrict to words supported on `{a₀, a₁}` via `ι` and `π`.
  have hmap_ι_mem : ∀ u : List (Fin 2), u ∈ codePow (W2_finset : Set (List (Fin 2))) r →
      u.map ι ∈ codePow (W : Set (List α)) r := by
    intro u hu
    rcases hu with ⟨l, hlen, hl, rfl⟩
    refine ⟨l.map (List.map ι), by simp [hlen], ?_, by rw [List.map_flatten]⟩
    intro w hw
    rcases List.mem_map.mp hw with ⟨v, hv, rfl⟩
    rw [Finset.mem_coe, hmemW, List.map_map]
    have hcomp : π ∘ ι = id := funext hπι
    simpa [hcomp] using hl v hv
  have hsupp_ι : ∀ w : List α, (∀ c ∈ w, c = a₀ ∨ c = a₁) → (w.map π).map ι = w := by
    intro w hsupp
    rw [List.map_map]
    induction w with
    | nil => rfl
    | cons x t ih =>
      simp only [List.map_cons, Function.comp_apply]
      have hx : ι (π x) = x := by
        rcases hsupp x (by simp) with rfl | rfl
        · simp [π, ι]
        · simp [π, ι, ha01.symm]
      rw [hx, ih (fun c hc => hsupp c (by simp [hc]))]
  have hcount_map_ι : ∀ (u : List (Fin 2)) (c : α),
      (u.map ι).count c = if c = a₀ then u.count 0 else if c = a₁ then u.count 1 else 0 := by
    intro u c
    induction u with
    | nil => simp
    | cons b t ih =>
      simp only [List.map_cons, List.count_cons, ih]
      fin_cases b
      · change ((if c = a₀ then t.count 0 else if c = a₁ then t.count 1 else 0) +
            if (a₀ == c) = true then 1 else 0) =
          if c = a₀ then t.count 0 + 1 else if c = a₁ then t.count 1 else 0
        by_cases h0 : c = a₀
        · subst h0; simp
        · by_cases h1 : c = a₁
          · subst h1; simp [h0, ha01, beq_iff_eq]
          · simp [h0, h1, beq_iff_eq, Ne.symm h0]
      · change ((if c = a₀ then t.count 0 else if c = a₁ then t.count 1 else 0) +
            if (a₁ == c) = true then 1 else 0) =
          if c = a₀ then t.count 0 else if c = a₁ then t.count 1 + 1 else 0
        by_cases h0 : c = a₀
        · subst h0; simp [beq_iff_eq, ha01.symm]
        · by_cases h1 : c = a₁
          · subst h1; simp [ha01.symm]
          · simp [h0, h1, beq_iff_eq, Ne.symm h1]
  have hcount_eq_supp : ∀ {w₁ w₂ : List α}, (∀ c : α, w₁.count c = w₂.count c) →
      (∀ c ∈ w₁, c = a₀ ∨ c = a₁) → (∀ c ∈ w₂, c = a₀ ∨ c = a₁) := by
    intro w₁ w₂ hcnt hsupp c hc
    have hpos : 0 < w₂.count c := List.count_pos_iff.mpr hc
    rw [← hcnt c] at hpos
    exact hsupp c (List.count_pos_iff.mp hpos)
  have hsupp_map_ι : ∀ u : List (Fin 2), ∀ c ∈ u.map ι, c = a₀ ∨ c = a₁ := by
    intro u c hc
    rcases List.mem_map.mp hc with ⟨b, _, rfl⟩
    fin_cases b <;> simp [ι]
  have hmap_π_mem : ∀ w : List α, w ∈ codePow (W : Set (List α)) r →
      (∀ c ∈ w, c = a₀ ∨ c = a₁) → w.map π ∈ codePow (W2_finset : Set (List (Fin 2))) r := by
    intro w hw _
    rcases hw with ⟨l, hlen, hl, rfl⟩
    refine ⟨l.map (List.map π), by simp [hlen], ?_, by rw [List.map_flatten]⟩
    intro u hu
    rcases List.mem_map.mp hu with ⟨v, hv, rfl⟩
    exact (hmemW v).mp (hl v hv)
  let Y' : Set (List (Fin 2)) := {y | y.map ι ∈ Y}
  have hY'pref : IsPrefixCode Y' := by
    refine ⟨?_, ?_⟩
    · intro y hy hnil
      subst hnil
      exact hYpref.1 [] hy rfl
    · intro u hu v hv huv
      have hpref_ι : u.map ι <+: v.map ι := huv.map ι
      have heq_ι : u.map ι = v.map ι := hYpref.2 (u.map ι) hu (v.map ι) hv hpref_ι
      exact List.map_injective_iff.mpr hι_inj heq_ι
  have htoFun_mem : ∀ u : codePow (W2_finset : Set (List (Fin 2))) r,
      (e ⟨u.1.map ι, hmap_ι_mem u.1 u.2⟩).1.map π ∈ Y' := by
    intro u
    have hsupp : ∀ c ∈ (e ⟨u.1.map ι, hmap_ι_mem u.1 u.2⟩).1, c = a₀ ∨ c = a₁ :=
      hcount_eq_supp (fun c => (he ⟨u.1.map ι, hmap_ι_mem u.1 u.2⟩ c).symm) (hsupp_map_ι u.1)
    change ((e ⟨u.1.map ι, hmap_ι_mem u.1 u.2⟩).1.map π).map ι ∈ Y
    rw [hsupp_ι _ hsupp]
    exact (e ⟨u.1.map ι, hmap_ι_mem u.1 u.2⟩).2
  have hinvFun_mem : ∀ y : Y',
      (e.symm ⟨y.1.map ι, y.2⟩).1.map π ∈ codePow (W2_finset : Set (List (Fin 2))) r := by
    intro y
    have he_inv : ∀ c : α, (e.symm ⟨y.1.map ι, y.2⟩).1.count c = (y.1.map ι).count c := by
      intro c
      have h := he (e.symm ⟨y.1.map ι, y.2⟩) c
      simp only [Equiv.apply_symm_apply] at h
      exact h.symm
    have hsupp : ∀ c ∈ (e.symm ⟨y.1.map ι, y.2⟩).1, c = a₀ ∨ c = a₁ :=
      hcount_eq_supp (fun c => (he_inv c).symm) (hsupp_map_ι y.1)
    exact hmap_π_mem _ (e.symm ⟨y.1.map ι, y.2⟩).2 hsupp
  let e' : codePow (W2_finset : Set (List (Fin 2))) r ≃ Y' :=
    { toFun := fun u => ⟨(e ⟨u.1.map ι, hmap_ι_mem u.1 u.2⟩).1.map π, htoFun_mem u⟩
      invFun := fun y => ⟨(e.symm ⟨y.1.map ι, y.2⟩).1.map π, hinvFun_mem y⟩
      left_inv := fun u => by
        apply Subtype.ext
        dsimp only
        have hsupp : ∀ c ∈ (e ⟨u.1.map ι, hmap_ι_mem u.1 u.2⟩).1, c = a₀ ∨ c = a₁ :=
          hcount_eq_supp (fun c => (he ⟨u.1.map ι, hmap_ι_mem u.1 u.2⟩ c).symm) (hsupp_map_ι u.1)
        have hsub : (⟨((e ⟨u.1.map ι, hmap_ι_mem u.1 u.2⟩).1.map π).map ι, htoFun_mem u⟩ : Y) =
            e ⟨u.1.map ι, hmap_ι_mem u.1 u.2⟩ :=
          Subtype.ext (hsupp_ι _ hsupp)
        rw [hsub, Equiv.symm_apply_apply]
        rw [List.map_map]
        have hcomp : π ∘ ι = id := funext hπι
        simp [hcomp]
      right_inv := fun y => by
        apply Subtype.ext
        dsimp only
        have he_inv : ∀ c : α, (e.symm ⟨y.1.map ι, y.2⟩).1.count c = (y.1.map ι).count c := by
          intro c
          have h := he (e.symm ⟨y.1.map ι, y.2⟩) c
          simp only [Equiv.apply_symm_apply] at h
          exact h.symm
        have hsupp : ∀ c ∈ (e.symm ⟨y.1.map ι, y.2⟩).1, c = a₀ ∨ c = a₁ :=
          hcount_eq_supp (fun c => (he_inv c).symm) (hsupp_map_ι y.1)
        have hsub : (⟨((e.symm ⟨y.1.map ι, y.2⟩).1.map π).map ι,
            hmap_ι_mem _ (hinvFun_mem y)⟩ : codePow (W : Set (List α)) r) =
            e.symm ⟨y.1.map ι, y.2⟩ :=
          Subtype.ext (hsupp_ι _ hsupp)
        rw [hsub, Equiv.apply_symm_apply]
        rw [List.map_map]
        have hcomp : π ∘ ι = id := funext hπι
        simp [hcomp] }
  have he'_cnt : ∀ (u : codePow (W2_finset : Set (List (Fin 2))) r) (b : Fin 2),
      (e' u : List (Fin 2)).count b = (u : List (Fin 2)).count b := by
    intro u b
    have hsupp : ∀ c ∈ (e ⟨u.1.map ι, hmap_ι_mem u.1 u.2⟩).1, c = a₀ ∨ c = a₁ :=
      hcount_eq_supp (fun c => (he ⟨u.1.map ι, hmap_ι_mem u.1 u.2⟩ c).symm) (hsupp_map_ι u.1)
    have h1 := hcount_map_ι (e' u).1 (ι b)
    have hback : (e' u).1.map ι = (e ⟨u.1.map ι, hmap_ι_mem u.1 u.2⟩).1 :=
      hsupp_ι _ hsupp
    rw [hback, he ⟨u.1.map ι, hmap_ι_mem u.1 u.2⟩ (ι b), hcount_map_ι u.1 (ι b)] at h1
    fin_cases b
    · simpa [ι, ha01] using h1.symm
    · simpa [ι, ha01.symm] using h1.symm
  exact W2_pow_not_commutatively_prefix hr ⟨Y', hY'pref, e', he'_cnt⟩

/-- Section 10 (unary alphabet): over a one-letter alphabet (`|α| = 1`), every finite complete
code is a singleton and is already a prefix code. -/
theorem unary_complete_code_singleton
    (α : Type) [Fintype α] [DecidableEq α] (hcard : Fintype.card α = 1)
    (X : Finset (List α)) (hcomp : IsCompleteCode (X : Set (List α))) :
    X.card = 1 ∧ IsPrefixCode (X : Set (List α)) ∧
      IsCommutativelyPrefix (X : Set (List α)) := by
  rcases Fintype.card_eq_one_iff.mp hcard with ⟨a, ha⟩
  have hrep : ∀ w : List α, w = List.replicate w.length a := by
    intro w
    induction w with
    | nil => rfl
    | cons x t ih =>
      rw [ha x, List.length_cons, List.replicate_succ]
      exact congrArg (List.cons a) ih
  have hne : X.Nonempty := by
    rcases hcomp.2 [a] with ⟨p, s, l, hl, hflat⟩
    cases l with
    | nil => simp at hflat
    | cons u t => exact ⟨u, hl u (by simp)⟩
  rcases hne with ⟨u₀, hu₀⟩
  have huniq : ∀ u ∈ X, u = u₀ := by
    intro u hu
    have hm : 0 < u.length := List.length_pos_of_ne_nil (hcomp.1.1 u hu)
    have hn : 0 < u₀.length := List.length_pos_of_ne_nil (hcomp.1.1 u₀ hu₀)
    let l₁ : List (List α) := List.replicate u₀.length u
    let l₂ : List (List α) := List.replicate u.length u₀
    have hflat_rep : ∀ (k : ℕ) (w : List α),
        (List.replicate k w).flatten = List.replicate (k * w.length) a := by
      intro k w
      induction k with
      | zero => simp
      | succ k ih =>
        rw [List.replicate_succ, List.flatten_cons, ih]
        have hw : w ++ List.replicate (k * w.length) a =
            List.replicate w.length a ++ List.replicate (k * w.length) a :=
          congrArg (· ++ List.replicate (k * w.length) a) (hrep w)
        rw [hw, ← List.replicate_add]
        congr 1; ring
    have hflat : l₁.flatten = l₂.flatten := by
      rw [hflat_rep, hflat_rep, mul_comm]
    have hl₁ : ∀ x ∈ l₁, x ∈ (X : Set (List α)) := by
      intro x hx; rw [List.eq_of_mem_replicate hx]; exact hu
    have hl₂ : ∀ x ∈ l₂, x ∈ (X : Set (List α)) := by
      intro x hx; rw [List.eq_of_mem_replicate hx]; exact hu₀
    have hleq : l₁ = l₂ := hcomp.1.2 l₁ l₂ hl₁ hl₂ hflat
    have hmem : u ∈ l₂ := by
      rw [← hleq]
      exact List.mem_replicate.mpr ⟨Nat.ne_of_gt hn, rfl⟩
    exact List.eq_of_mem_replicate hmem
  have hXeq : X = {u₀} := by
    ext u
    simp only [Finset.mem_singleton]
    exact ⟨huniq u, fun h => h ▸ hu₀⟩
  have hpref : IsPrefixCode (X : Set (List α)) := by
    refine ⟨hcomp.1.1, fun u hu v hv _ => ?_⟩
    rw [huniq u hu, huniq v hv]
  exact ⟨by rw [hXeq, Finset.card_singleton], hpref,
    ⟨(X : Set (List α)), hpref, Equiv.refl _, fun _ _ => rfl⟩⟩

/-! ### 6. Headline proofs for `Solution.lean` -/

/-- Headline Section 10 theorem for the 100,993-word complete binary witness `W`. -/
theorem theorem_3_complete_binary_properties_proof :
    ∃ W : Finset (List (Fin 2)),
      IsCompleteCode (W : Set (List (Fin 2))) ∧
      IsMaximalCode (W : Set (List (Fin 2))) ∧
      W.card = 100993 ∧
      (∀ w ∈ W, w.length ≤ 64) ∧
      (∃ w ∈ W, w.length = 64) ∧
      (∑ w ∈ W, 2 ^ (64 - w.length) = 2 ^ 64) ∧
      (∀ r : ℕ, 1 ≤ r →
        treeExcess (codePowFinset W r) ![16 * r - 3, 6 * r + 1] = -2) ∧
      (∀ r : ℕ, 1 ≤ r → ¬ IsCommutativelyPrefix (codePow (W : Set (List (Fin 2))) r)) :=
  ⟨W2_finset, W2_isComplete, W2_isMaximal, W2_card, W2_length_le, W2_has_length_64,
    W2_kraft_eq, fun _ hr => treeExcess_W2_pow_exact_deficit hr,
    fun _ hr => W2_pow_not_commutatively_prefix hr⟩

/-- Headline Theorem 3 (both complete ternary `Z` and complete binary `W`). -/
theorem theorem_3_complete_permanent_deficit_proof :
    (∃ Z : Finset (List (Fin 3)),
      IsCompleteCode (Z : Set (List (Fin 3))) ∧
      Z.card = 4213 ∧
      (∀ w ∈ Z, w.length ≤ 32) ∧
      (∃ w ∈ Z, w.length = 32) ∧
      ∀ r : ℕ, 1 ≤ r → ¬ IsCommutativelyPrefix (codePow (Z : Set (List (Fin 3))) r)) ∧
    (∃ W : Finset (List (Fin 2)),
      IsCompleteCode (W : Set (List (Fin 2))) ∧
      W.card = 100993 ∧
      (∀ w ∈ W, w.length ≤ 64) ∧
      (∃ w ∈ W, w.length = 64) ∧
      ∀ r : ℕ, 1 ≤ r → ¬ IsCommutativelyPrefix (codePow (W : Set (List (Fin 2))) r)) :=
  ⟨⟨Z3_finset, Z3_isComplete, Z3_card, Z3_length_le, Z3_has_length_32,
     fun _ hr => Z3_pow_not_commutatively_prefix hr⟩,
   ⟨W2_finset, W2_isComplete, W2_card, W2_length_le, W2_has_length_64,
     fun _ hr => W2_pow_not_commutatively_prefix hr⟩⟩

/-- Headline Section 10 theorem covering all finite alphabets (`|α| ≥ 2` and `|α| = 1`). -/
theorem section_10_larger_alphabets_and_unary_proof :
    (∀ (α : Type) [Fintype α] [DecidableEq α], 2 ≤ Fintype.card α →
      ∃ W : Finset (List α),
        IsCompleteCode (W : Set (List α)) ∧
        IsMaximalCode (W : Set (List α)) ∧
        ∀ r : ℕ, 1 ≤ r → ¬ IsCommutativelyPrefix (codePow (W : Set (List α)) r)) ∧
    (∀ (α : Type) [Fintype α] [DecidableEq α], Fintype.card α = 1 →
      ∀ X : Finset (List α), IsCompleteCode (X : Set (List α)) →
        X.card = 1 ∧ IsPrefixCode (X : Set (List α)) ∧
        IsCommutativelyPrefix (X : Set (List α))) :=
  ⟨exists_complete_permanent_deficit_of_card_ge_two, unary_complete_code_singleton⟩

end CommutativePrefixPowers
