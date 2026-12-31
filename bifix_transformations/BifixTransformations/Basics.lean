module

public import BifixTransformations.Defs
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.List
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Set.Countable
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

set_option autoImplicit false

/-!
# Basic combinatorics of slices, bifix codes, parse counts, and bi-infinite words

Formalizes Section 2 of *Generating bifix codes in recurrent languages*:
* `slice` and `biSlice` calculus;
* `parseCount X v = v.length + 1 - occCount X v` (eq. (2)), and agreement with
  `prefixNoCodeSuffix` and `suffixNoCodePrefix` counts;
* coverage from `F`-maximality and from finite `F`-degree;
* construction of a bi-infinite word `α : ℤ → A` realizing `F`;
* cell coverage constancy and the enclosure identity `E_X(a, b) = d - f_X(v)` (eq. (3)).
-/

namespace BifixTransformations

/-! ### `slice` helper lemmas -/

lemma slice_def {A : Type*} (v : List A) (i j : ℕ) :
    slice v i j = (v.drop i).take (j - i) := rfl

lemma slice_length {A : Type*} (v : List A) {i j : ℕ} (hj : j ≤ v.length) :
    (slice v i j).length = j - i := by
  simp [slice, List.length_take, List.length_drop]
  omega

lemma slice_self {A : Type*} (v : List A) (i : ℕ) : slice v i i = [] := by
  simp [slice]

lemma slice_zero {A : Type*} (v : List A) (j : ℕ) : slice v 0 j = v.take j := by
  simp [slice]

lemma slice_end {A : Type*} (v : List A) {i j : ℕ} (hj : v.length ≤ j) :
    slice v i j = v.drop i := by
  rw [slice, List.take_of_length_le]
  simp [List.length_drop]
  omega

lemma slice_all {A : Type*} (v : List A) : slice v 0 v.length = v := by
  simp [slice]

lemma slice_eq_take_drop {A : Type*} (v : List A) {i j : ℕ} :
    slice v i j = (v.take j).drop i := by
  simp [slice, List.drop_take]

lemma slice_append_slice {A : Type*} (v : List A) {i m j : ℕ}
    (him : i ≤ m) (hmj : m ≤ j) :
    slice v i m ++ slice v m j = slice v i j := by
  simp only [slice]
  have h1 : (v.drop i).drop (m - i) = v.drop m := by
    rw [List.drop_drop]; congr 1; omega
  have h2 : j - i = (m - i) + (j - m) := by omega
  rw [h2, List.take_add, h1]

lemma slice_isInfix {A : Type*} (v : List A) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ v.length) :
    slice v i j <:+: v := by
  refine ⟨v.take i, v.drop j, ?_⟩
  have h1 : v.take i = slice v 0 i := by simp [slice]
  have h2 : v.drop j = slice v j v.length := by rw [slice_end v le_rfl]
  rw [h1, h2, slice_append_slice v (Nat.zero_le i) hij,
    slice_append_slice v (Nat.zero_le j) hj, slice_all]

lemma slice_prefix_of_le {A : Type*} (v : List A) {i j k : ℕ}
    (hij : i ≤ j) (hjk : j ≤ k) :
    slice v i j <+: slice v i k :=
  ⟨slice v j k, slice_append_slice v hij hjk⟩

lemma slice_suffix_of_le {A : Type*} (v : List A) {i j k : ℕ}
    (hij : i ≤ j) (hjk : j ≤ k) :
    slice v j k <:+ slice v i k :=
  ⟨slice v i j, slice_append_slice v hij hjk⟩

lemma slice_of_append {A : Type*} (p u s : List A) :
    slice (p ++ u ++ s) p.length (p.length + u.length) = u := by
  simp [slice, List.append_assoc]

lemma slice_getElem {A : Type*} (v : List A) {i j k : ℕ}
    (hk : k < (slice v i j).length) :
    (slice v i j)[k] = v[i + k]'(by
      simp [slice, List.length_take, List.length_drop] at hk
      omega) := by
  simp [slice]

lemma slice_slice {A : Type*} (v : List A) {a b i j : ℕ}
    (hj : j ≤ b - a) :
    slice (slice v a b) i j = slice v (a + i) (a + j) := by
  simp only [slice]
  rw [List.drop_take, List.drop_drop, List.take_take]
  congr 2
  omega

lemma isInfix_iff_exists_slice {A : Type*} {u v : List A} :
    u <:+: v ↔ ∃ i j : ℕ, i ≤ j ∧ j ≤ v.length ∧ slice v i j = u := by
  constructor
  · rintro ⟨p, s, rfl⟩
    refine ⟨p.length, p.length + u.length, by omega, by simp, slice_of_append p u s⟩
  · rintro ⟨i, j, hij, hj, rfl⟩
    exact slice_isInfix v hij hj

lemma isPrefix_iff_slice {A : Type*} {u v : List A} :
    u <+: v ↔ u.length ≤ v.length ∧ v.take u.length = u := by
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨by simp, by simp⟩
  · rintro ⟨hl, h⟩
    refine ⟨v.drop u.length, ?_⟩
    have hlen : (v.take u.length).length = u.length := by rw [List.length_take, Nat.min_eq_left hl]
    rw [← h, hlen, List.take_append_drop]

lemma isSuffix_iff_slice {A : Type*} {u v : List A} :
    u <:+ v ↔ u.length ≤ v.length ∧ v.drop (v.length - u.length) = u := by
  constructor
  · rintro ⟨p, rfl⟩
    refine ⟨by simp, ?_⟩
    have : (p ++ u).length - u.length = p.length := by simp
    rw [this, List.drop_left]
  · rintro ⟨hl, h⟩
    refine ⟨v.take (v.length - u.length), ?_⟩
    have hlen : (v.drop (v.length - u.length)).length = u.length := by
      rw [List.length_drop]; omega
    rw [← h, hlen, List.take_append_drop]

lemma slice_eq_of_isPrefix_append {A : Type*} (v : List A) {i j : ℕ} (hij : i ≤ j) :
    v.take i ++ slice v i j = v.take j := by
  rw [← slice_zero v i, ← slice_zero v j]
  exact slice_append_slice v (Nat.zero_le i) hij

lemma slice_append_drop {A : Type*} (v : List A) {i j : ℕ} (hij : i ≤ j) :
    slice v i j ++ v.drop j = v.drop i := by
  have := slice_append_slice v hij (le_max_right v.length j)
  rw [slice_end v (i := j) (le_max_left v.length j),
      slice_end v (i := i) (le_max_left v.length j)] at this
  exact this

lemma slice_eq_append_left {A : Type*} (v : List A) {i j : ℕ} (hij : i ≤ j) :
    v = v.take i ++ slice v i j ++ v.drop j := by
  rw [slice_eq_of_isPrefix_append v hij, List.take_append_drop]

lemma isStrictFactor_iff_exists_offset {A : Type*} {u v : List A} :
    IsStrictFactor u v ↔ ∃ i : ℕ, isInternalOffset v u i := by
  constructor
  · rintro ⟨p, s, hp, hs, rfl⟩
    refine ⟨p.length, List.length_pos_iff.mpr hp, ?_, slice_of_append p u s⟩
    have hs' : 0 < s.length := List.length_pos_iff.mpr hs
    simp; omega
  · rintro ⟨i, h1, h2, h3⟩
    refine ⟨v.take i, v.drop (i + u.length), ?_, ?_, ?_⟩
    · intro hp
      have := congrArg List.length hp
      simp only [List.length_take, List.length_nil] at this
      omega
    · intro hs
      have := congrArg List.length hs
      simp only [List.length_drop, List.length_nil] at this
      omega
    · have h := (slice_eq_append_left v (Nat.le_add_right i u.length)).symm
      rwa [h3] at h

/-! ### `biSlice` helper lemmas -/

lemma biSlice_length {A : Type*} (α : ℤ → A) {h l : ℤ} :
    (biSlice α h l).length = (l - h).toNat := by
  simp [biSlice]

lemma biSlice_self {A : Type*} (α : ℤ → A) (h : ℤ) : biSlice α h h = [] := by
  simp [biSlice]

lemma biSlice_eq_nil_of_le {A : Type*} (α : ℤ → A) {h l : ℤ} (hle : l ≤ h) :
    biSlice α h l = [] := by
  simp [biSlice, Int.toNat_of_nonpos (by omega : l - h ≤ 0)]

lemma biSlice_getElem {A : Type*} (α : ℤ → A) {h l : ℤ} {k : ℕ}
    (hk : k < (biSlice α h l).length) :
    (biSlice α h l)[k] = α (h + (k : ℤ)) := by
  simp [biSlice]

lemma biSlice_append {A : Type*} (α : ℤ → A) {h m l : ℤ} (hhm : h ≤ m) (hml : m ≤ l) :
    biSlice α h m ++ biSlice α m l = biSlice α h l := by
  apply List.ext_getElem
  · simp [biSlice_length]; omega
  · intro i hi1 hi2
    rw [List.getElem_append]
    split_ifs with hlt
    · rw [biSlice_getElem α hlt, biSlice_getElem α hi2]
    · have hlen : (biSlice α h m).length = (m - h).toNat := biSlice_length α
      rw [biSlice_getElem α (by simp [List.length_append] at hi1; omega),
        biSlice_getElem α hi2]
      congr 1; omega

lemma biSlice_prefix {A : Type*} (α : ℤ → A) {h m l : ℤ} (hhm : h ≤ m) (hml : m ≤ l) :
    biSlice α h m <+: biSlice α h l :=
  ⟨biSlice α m l, biSlice_append α hhm hml⟩

lemma biSlice_suffix {A : Type*} (α : ℤ → A) {h m l : ℤ} (hhm : h ≤ m) (hml : m ≤ l) :
    biSlice α m l <:+ biSlice α h l :=
  ⟨biSlice α h m, biSlice_append α hhm hml⟩

lemma biSlice_isInfix {A : Type*} (α : ℤ → A) {h a b l : ℤ}
    (hha : h ≤ a) (hab : a ≤ b) (hbl : b ≤ l) :
    biSlice α a b <:+: biSlice α h l := by
  refine ⟨biSlice α h a, biSlice α b l, ?_⟩
  rw [biSlice_append α hha hab, biSlice_append α (le_trans hha hab) hbl]

lemma biSlice_take {A : Type*} (α : ℤ → A) {h l : ℤ} {k : ℕ} (hk : h + k ≤ l) :
    (biSlice α h l).take k = biSlice α h (h + k) := by
  have heq : biSlice α h l = biSlice α h (h + k) ++ biSlice α (h + k) l :=
    (biSlice_append α (by omega) hk).symm
  rw [heq, List.take_left' (by simp [biSlice_length])]

lemma biSlice_drop {A : Type*} (α : ℤ → A) {h l : ℤ} {k : ℕ} (hk : h + k ≤ l) :
    (biSlice α h l).drop k = biSlice α (h + k) l := by
  have heq : biSlice α h l = biSlice α h (h + k) ++ biSlice α (h + k) l :=
    (biSlice_append α (by omega) hk).symm
  rw [heq, List.drop_left' (by simp [biSlice_length])]

lemma biSlice_slice {A : Type*} (α : ℤ → A) {h l : ℤ} {i j : ℕ}
    (hj : h + j ≤ l) :
    slice (biSlice α h l) i j = biSlice α (h + i) (h + j) := by
  rw [slice_eq_take_drop, biSlice_take α hj]
  by_cases hij : i ≤ j
  · exact biSlice_drop α (by omega)
  · rw [biSlice_eq_nil_of_le α (by omega : h + j ≤ h + i)]
    apply List.drop_eq_nil_of_le
    rw [biSlice_length]; omega

lemma biSlice_mem_of_isBiInfFor {A : Type*} {F : Set (List A)} {α : ℤ → A}
    (hα : IsBiInfFor F α) {h l : ℤ} (hhl : h ≤ l) :
    biSlice α h l ∈ F := by
  rw [hα]
  refine ⟨h, ?_⟩
  have hlen : ((biSlice α h l).length : ℤ) = l - h := by
    rw [biSlice_length]; omega
  rw [hlen, add_sub_cancel]

lemma exists_biSlice_of_mem {A : Type*} {F : Set (List A)} {α : ℤ → A}
    (hα : IsBiInfFor F α) {w : List A} (hw : w ∈ F) :
    ∃ h l : ℤ, h ≤ l ∧ biSlice α h l = w := by
  obtain ⟨n, hn⟩ := (hα w).mp hw
  exact ⟨n, n + w.length, by omega, hn⟩

lemma isPrefix_of_biSlice_le {A : Type*} {α : ℤ → A} {h l₁ l₂ : ℤ}
    (hl₁ : h ≤ l₁) (hl₂ : h ≤ l₂) :
    biSlice α h l₁ <+: biSlice α h l₂ ∨ biSlice α h l₂ <+: biSlice α h l₁ := by
  rcases le_total l₁ l₂ with hle | hle
  · exact Or.inl (biSlice_prefix α hl₁ hle)
  · exact Or.inr (biSlice_prefix α hl₂ hle)

lemma isSuffix_of_biSlice_le {A : Type*} {α : ℤ → A} {h₁ h₂ l : ℤ}
    (hh₁ : h₁ ≤ l) (hh₂ : h₂ ≤ l) :
    biSlice α h₁ l <:+ biSlice α h₂ l ∨ biSlice α h₂ l <:+ biSlice α h₁ l := by
  rcases le_total h₁ h₂ with hle | hle
  · exact Or.inr (biSlice_suffix α hle hh₂)
  · exact Or.inl (biSlice_suffix α hle hh₁)

/-! ### Bifix code uniqueness on `biSlice` and `slice` -/

lemma isInterval_unique_end {A : Type*} {X : Set (List A)} (hX : IsPrefixCode X)
    {α : ℤ → A} {h l₁ l₂ : ℤ}
    (h1 : isInterval X α h l₁) (h2 : isInterval X α h l₂) : l₁ = l₂ := by
  have heq : biSlice α h l₁ = biSlice α h l₂ := by
    rcases isPrefix_of_biSlice_le h1.1.le h2.1.le with hp | hp
    · exact hX.2 _ h1.2 _ h2.2 hp
    · exact (hX.2 _ h2.2 _ h1.2 hp).symm
  have hlen := congrArg List.length heq
  rw [biSlice_length, biSlice_length] at hlen
  have := h1.1; have := h2.1
  omega

lemma isInterval_unique_start {A : Type*} {X : Set (List A)} (hX : IsSuffixCode X)
    {α : ℤ → A} {h₁ h₂ l : ℤ}
    (h1 : isInterval X α h₁ l) (h2 : isInterval X α h₂ l) : h₁ = h₂ := by
  have heq : biSlice α h₁ l = biSlice α h₂ l := by
    rcases isSuffix_of_biSlice_le h1.1.le h2.1.le with hs | hs
    · exact hX.2 _ h1.2 _ h2.2 hs
    · exact (hX.2 _ h2.2 _ h1.2 hs).symm
  have hlen := congrArg List.length heq
  rw [biSlice_length, biSlice_length] at hlen
  have := h1.1; have := h2.1
  omega

lemma prefixCode_unique_at_start {A : Type*} {X : Set (List A)} (hX : IsPrefixCode X)
    {v : List A} {i j₁ j₂ : ℕ}
    (h1 : (i, j₁) ∈ occSpans X v) (h2 : (i, j₂) ∈ occSpans X v) : j₁ = j₂ := by
  have heq : slice v i j₁ = slice v i j₂ := by
    rcases le_total j₁ j₂ with hle | hle
    · exact hX.2 _ h1.2.2 _ h2.2.2 (slice_prefix_of_le v h1.1.le hle)
    · exact (hX.2 _ h2.2.2 _ h1.2.2 (slice_prefix_of_le v h2.1.le hle)).symm
  have hlen := congrArg List.length heq
  rw [slice_length v h1.2.1, slice_length v h2.2.1] at hlen
  have := h1.1; have := h2.1
  omega

lemma suffixCode_unique_at_end {A : Type*} {X : Set (List A)} (hX : IsSuffixCode X)
    {v : List A} {i₁ i₂ j : ℕ}
    (h1 : (i₁, j) ∈ occSpans X v) (h2 : (i₂, j) ∈ occSpans X v) : i₁ = i₂ := by
  have heq : slice v i₁ j = slice v i₂ j := by
    rcases le_total i₁ i₂ with hle | hle
    · exact (hX.2 _ h2.2.2 _ h1.2.2 (slice_suffix_of_le v hle h2.1.le)).symm
    · exact hX.2 _ h1.2.2 _ h2.2.2 (slice_suffix_of_le v hle h1.1.le)
  have hlen := congrArg List.length heq
  rw [slice_length v h1.2.1, slice_length v h2.2.1] at hlen
  have := h1.1; have := h2.1
  omega

/-! ### Greedy decoding and parse count eq. (2) -/

lemma prefixCode_flatten_inj {A : Type*} {X : Set (List A)} (hX : IsPrefixCode X) :
    ∀ {z₁ z₂ : List (List A)} {p₁ p₂ : List A},
      (∀ x ∈ z₁, x ∈ X) → (∀ x ∈ z₂, x ∈ X) →
      (∀ x ∈ X, ¬ x <+: p₁) → (∀ x ∈ X, ¬ x <+: p₂) →
      z₁.flatten ++ p₁ = z₂.flatten ++ p₂ → z₁ = z₂ ∧ p₁ = p₂ := by
  intro z₁
  induction z₁ with
  | nil =>
    intro z₂ p₁ p₂ _ hz₂ hp₁ _ heq
    cases z₂ with
    | nil => exact ⟨rfl, by simpa using heq⟩
    | cons y ys =>
      exfalso
      apply hp₁ y (hz₂ y (by simp))
      refine ⟨ys.flatten ++ p₂, ?_⟩
      simpa [List.append_assoc] using heq.symm
  | cons x xs ih =>
    intro z₂ p₁ p₂ hz₁ hz₂ hp₁ hp₂ heq
    cases z₂ with
    | nil =>
      exfalso
      apply hp₂ x (hz₁ x (by simp))
      refine ⟨xs.flatten ++ p₁, ?_⟩
      simpa [List.append_assoc] using heq
    | cons y ys =>
      have hx : x ∈ X := hz₁ x (by simp)
      have hy : y ∈ X := hz₂ y (by simp)
      have happ : x ++ (xs.flatten ++ p₁) = y ++ (ys.flatten ++ p₂) := by
        simpa [List.append_assoc] using heq
      have hxy : x = y := by
        rcases List.append_eq_append_iff.mp happ with ⟨t, ht, _⟩ | ⟨t, ht, _⟩
        · exact hX.2 x hx y hy ⟨t, ht.symm⟩
        · exact (hX.2 y hy x hx ⟨t, ht.symm⟩).symm
      subst hxy
      have hrest : xs.flatten ++ p₁ = ys.flatten ++ p₂ := List.append_cancel_left happ
      obtain ⟨hz, hp⟩ := ih (fun a ha => hz₁ a (by simp [ha]))
        (fun a ha => hz₂ a (by simp [ha])) hp₁ hp₂ hrest
      exact ⟨by simp [hz], hp⟩

lemma exists_greedy_decode {A : Type*} {X : Set (List A)} (hX : IsPrefixCode X) :
    ∀ u : List A, ∃ (z : List (List A)) (p : List A),
      z.flatten ++ p = u ∧ (∀ x ∈ z, x ∈ X) ∧ (∀ x ∈ X, ¬ x <+: p) := by
  intro u
  induction hlen : u.length using Nat.strongRecOn generalizing u with
  | ind n ih =>
    by_cases hpref : ∃ x ∈ X, x <+: u
    · obtain ⟨x, hx, r, rfl⟩ := hpref
      have hxpos : 0 < x.length := List.length_pos_iff.mpr (hX.1 x hx)
      have hrlt : r.length < n := by
        rw [← hlen, List.length_append]; omega
      obtain ⟨z, p, hzp, hzX, hpX⟩ := ih r.length hrlt r rfl
      refine ⟨x :: z, p, ?_, ?_, hpX⟩
      · simpa [List.append_assoc] using congrArg (x ++ ·) hzp
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact hx
        · exact hzX y hy
    · push Not at hpref
      exact ⟨[], u, by simp, by simp, hpref⟩

lemma parseCount_eq_prefixNoCodeSuffix {A : Type*} {X : Set (List A)} (hX : IsPrefixCode X)
    (v : List A) :
    parseCount X v = (prefixNoCodeSuffix X v).ncard := by
  classical
  let f : List A × List (List A) × List A → ℕ := fun t => t.1.length
  refine Set.ncard_congr (fun t _ => f t) ?_ ?_ ?_
  · rintro ⟨s, z, p⟩ ⟨heq, _, hs, _⟩
    have hlen : s.length ≤ v.length := by rw [← heq]; simp
    have htake : v.take s.length = s := by
      rw [← heq, List.append_assoc, List.take_left]
    exact ⟨hlen, by rwa [htake]⟩
  · rintro ⟨s₁, z₁, p₁⟩ ⟨s₂, z₂, p₂⟩ ⟨heq₁, hz₁, hs₁, hp₁⟩ ⟨heq₂, hz₂, hs₂, hp₂⟩ hlen
    dsimp only [f] at hlen
    have hs_eq : s₁ = s₂ := by
      have h1 : v.take s₁.length = s₁ := by rw [← heq₁, List.append_assoc, List.take_left]
      have h2 : v.take s₂.length = s₂ := by rw [← heq₂, List.append_assoc, List.take_left]
      rw [← h1, hlen, h2]
    subst hs_eq
    have hrest : z₁.flatten ++ p₁ = z₂.flatten ++ p₂ := by
      have h1 : s₁ ++ (z₁.flatten ++ p₁) = s₁ ++ (z₂.flatten ++ p₂) := by
        simpa [List.append_assoc] using heq₁.trans heq₂.symm
      exact List.append_cancel_left h1
    obtain ⟨hz, hp⟩ := prefixCode_flatten_inj hX hz₁ hz₂ hp₁ hp₂ hrest
    subst hz; subst hp; rfl
  · intro k ⟨hk, hnosuf⟩
    obtain ⟨z, p, hzp, hzX, hpX⟩ := exists_greedy_decode hX (v.drop k)
    refine ⟨(v.take k, z, p), ⟨?_, hzX, hnosuf, hpX⟩, ?_⟩
    · rw [List.append_assoc, hzp, List.take_append_drop]
    · dsimp only [f]; rw [List.length_take, Nat.min_eq_left hk]

lemma suffixCode_flatten_inj {A : Type*} {X : Set (List A)} (hX : IsSuffixCode X) :
    ∀ {z₁ z₂ : List (List A)} {s₁ s₂ : List A},
      (∀ x ∈ z₁, x ∈ X) → (∀ x ∈ z₂, x ∈ X) →
      (∀ x ∈ X, ¬ x <:+ s₁) → (∀ x ∈ X, ¬ x <:+ s₂) →
      s₁ ++ z₁.flatten = s₂ ++ z₂.flatten → s₁ = s₂ ∧ z₁ = z₂ := by
  intro z₁ z₂ s₁ s₂ hz₁ hz₂ hs₁ hs₂ heq
  have hrev : ∀ z : List (List A), z.flatten.reverse = (z.reverse.map List.reverse).flatten := by
    intro z
    induction z with
    | nil => simp
    | cons x xs ih => simp [ih]
  let Xr : Set (List A) := List.reverse '' X
  have hXr : IsPrefixCode Xr := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩; simp [hX.1 x hx]
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ ⟨t, ht⟩
      have hsuf : x <:+ y := ⟨t.reverse, by simpa using congrArg List.reverse ht⟩
      rw [hX.2 x hx y hy hsuf]
  have hz₁r : ∀ x ∈ z₁.reverse.map List.reverse, x ∈ Xr := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact ⟨y, hz₁ y (List.mem_reverse.mp hy), rfl⟩
  have hz₂r : ∀ x ∈ z₂.reverse.map List.reverse, x ∈ Xr := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact ⟨y, hz₂ y (List.mem_reverse.mp hy), rfl⟩
  have hs₁r : ∀ x ∈ Xr, ¬ x <+: s₁.reverse := by
    rintro _ ⟨x, hx, rfl⟩ ⟨t, ht⟩
    apply hs₁ x hx
    exact ⟨t.reverse, by simpa using congrArg List.reverse ht⟩
  have hs₂r : ∀ x ∈ Xr, ¬ x <+: s₂.reverse := by
    rintro _ ⟨x, hx, rfl⟩ ⟨t, ht⟩
    apply hs₂ x hx
    exact ⟨t.reverse, by simpa using congrArg List.reverse ht⟩
  have hreq : (z₁.reverse.map List.reverse).flatten ++ s₁.reverse =
      (z₂.reverse.map List.reverse).flatten ++ s₂.reverse := by
    have := congrArg List.reverse heq
    simpa [hrev] using this
  obtain ⟨hzr, hsr⟩ := prefixCode_flatten_inj hXr hz₁r hz₂r hs₁r hs₂r hreq
  refine ⟨List.reverse_injective hsr, ?_⟩
  have hz_map : (z₁.reverse.map List.reverse).map List.reverse =
      (z₂.reverse.map List.reverse).map List.reverse := congrArg (List.map List.reverse) hzr
  have hinv : ∀ l : List (List A), (l.reverse.map List.reverse).map List.reverse = l.reverse := by
    intro l
    rw [List.map_map]
    simp
  rw [hinv, hinv] at hz_map
  exact List.reverse_injective hz_map

lemma exists_greedy_decode_right {A : Type*} {X : Set (List A)} (hX : IsSuffixCode X) :
    ∀ u : List A, ∃ (s : List A) (z : List (List A)),
      s ++ z.flatten = u ∧ (∀ x ∈ z, x ∈ X) ∧ (∀ x ∈ X, ¬ x <:+ s) := by
  intro u
  let Xr : Set (List A) := List.reverse '' X
  have hXr : IsPrefixCode Xr := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩; simp [hX.1 x hx]
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ ⟨t, ht⟩
      have : x <:+ y := ⟨t.reverse, by simpa using congrArg List.reverse ht⟩
      rw [hX.2 x hx y hy this]
  obtain ⟨zr, sr, hzr_eq, hzr_mem, hsr_no⟩ := exists_greedy_decode hXr u.reverse
  refine ⟨sr.reverse, (zr.map List.reverse).reverse, ?_, ?_, ?_⟩
  · have hrev : ∀ z : List (List A),
        (z.map List.reverse).reverse.flatten = z.flatten.reverse := by
      intro z
      induction z with
      | nil => simp
      | cons x xs ih => simp [ih]
    rw [hrev]
    have := congrArg List.reverse hzr_eq
    simpa using this
  · intro x hx
    have hx' : x ∈ zr.map List.reverse := List.mem_reverse.mp hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx'
    obtain ⟨w, hw, hwy⟩ := hzr_mem y hy
    simpa [← hwy] using hw
  · intro x hx ⟨t, ht⟩
    apply hsr_no x.reverse ⟨x, hx, rfl⟩
    exact ⟨t.reverse, by simpa using congrArg List.reverse ht⟩

lemma parseCount_eq_suffixNoCodePrefix {A : Type*} {X : Set (List A)} (hX : IsSuffixCode X)
    (v : List A) :
    parseCount X v = (suffixNoCodePrefix X v).ncard := by
  classical
  let f : List A × List (List A) × List A → ℕ := fun t => v.length - t.2.2.length
  refine Set.ncard_congr (fun t _ => f t) ?_ ?_ ?_
  · rintro ⟨s, z, p⟩ ⟨heq, _, _, hp⟩
    have hlen : p.length ≤ v.length := by
      have := congrArg List.length heq; simp [List.length_append] at this; omega
    have hdrop : v.drop (v.length - p.length) = p := by
      have hsub : v.length - p.length = (s ++ z.flatten).length := by
        have := congrArg List.length heq
        simp [List.length_append] at this ⊢; omega
      rw [hsub, ← heq, List.drop_left]
    exact ⟨Nat.sub_le _ _, by rwa [hdrop]⟩
  · rintro ⟨s₁, z₁, p₁⟩ ⟨s₂, z₂, p₂⟩ ⟨heq₁, hz₁, hs₁, hp₁⟩ ⟨heq₂, hz₂, hs₂, hp₂⟩ hlen
    dsimp only [f] at hlen
    have hp1len : p₁.length ≤ v.length := by
      have := congrArg List.length heq₁; simp [List.length_append] at this; omega
    have hp2len : p₂.length ≤ v.length := by
      have := congrArg List.length heq₂; simp [List.length_append] at this; omega
    have hplen : p₁.length = p₂.length := by omega
    have hdrop₁ : v.drop (v.length - p₁.length) = p₁ := by
      have : v.length - p₁.length = (s₁ ++ z₁.flatten).length := by
        have := congrArg List.length heq₁
        simp [List.length_append] at this ⊢; omega
      rw [this, ← heq₁, List.drop_left]
    have hdrop₂ : v.drop (v.length - p₂.length) = p₂ := by
      have : v.length - p₂.length = (s₂ ++ z₂.flatten).length := by
        have := congrArg List.length heq₂
        simp [List.length_append] at this ⊢; omega
      rw [this, ← heq₂, List.drop_left]
    have hpeq : p₁ = p₂ := by rw [← hdrop₁, hplen, hdrop₂]
    subst hpeq
    have hrest : s₁ ++ z₁.flatten = s₂ ++ z₂.flatten :=
      List.append_cancel_right (heq₁.trans heq₂.symm)
    obtain ⟨hs, hz⟩ := suffixCode_flatten_inj hX hz₁ hz₂ hs₁ hs₂ hrest
    subst hs; subst hz; rfl
  · intro k ⟨hk, hnopref⟩
    obtain ⟨s, z, hsz, hzX, hsX⟩ := exists_greedy_decode_right hX (v.take k)
    refine ⟨(s, z, v.drop k), ⟨?_, hzX, hsX, hnopref⟩, ?_⟩
    · rw [hsz, List.take_append_drop]
    · dsimp only [f]; rw [List.length_drop]; omega

lemma occSpans_finite {A : Type*} (X : Set (List A)) (v : List A) :
    (occSpans X v).Finite := by
  have hsub : occSpans X v ⊆ ((Finset.Iic v.length ×ˢ Finset.Iic v.length : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    rintro ⟨i, j⟩ ⟨hij, hj, _⟩
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_Iic]
    exact ⟨le_trans hij.le hj, hj⟩
  exact (Finset.finite_toSet _).subset hsub

lemma parseCount_add_occCount {A : Type*} {X : Set (List A)} (hX : IsBifixCode X) (v : List A) :
    parseCount X v + occCount X v = v.length + 1 := by
  rw [parseCount_eq_prefixNoCodeSuffix hX.1 v, occCount]
  let ends : Set ℕ := Prod.snd '' occSpans X v
  have hfin_occ : (occSpans X v).Finite := occSpans_finite X v
  have hfin_ends : ends.Finite := hfin_occ.image Prod.snd
  have hends_card : ends.ncard = (occSpans X v).ncard := by
    have hbij : Set.ncard (occSpans X v) = Set.ncard ends :=
      Set.ncard_congr (fun p _ => p.2)
        (fun p hp => ⟨p, hp, rfl⟩)
        (fun p₁ p₂ h1 h2 heq => by
          have h2' : (p₂.1, p₁.2) ∈ occSpans X v := by rwa [heq]
          exact Prod.ext (suffixCode_unique_at_end hX.2 h1 h2') heq)
        (fun _ ⟨p, hp, hj⟩ => ⟨p, hp, hj⟩)
    exact hbij.symm
  let I : Set ℕ := (Finset.range (v.length + 1) : Finset ℕ)
  have hfin_I : I.Finite := Finset.finite_toSet _
  have hdisj : Disjoint (prefixNoCodeSuffix X v) ends := by
    rw [Set.disjoint_left]
    rintro k ⟨hk, hnosuf⟩ ⟨⟨i, j⟩, ⟨hij, hj, hmem⟩, rfl⟩
    apply hnosuf (slice v i j) hmem
    refine ⟨v.take i, slice_eq_of_isPrefix_append v hij.le⟩
  have hunion : prefixNoCodeSuffix X v ∪ ends = I := by
    ext k
    simp only [Set.mem_union, I, Finset.mem_coe, Finset.mem_range]
    constructor
    · rintro (⟨hk, _⟩ | ⟨⟨i, j⟩, ⟨_, hj, _⟩, rfl⟩) <;> omega
    · intro hk
      have hkle : k ≤ v.length := by omega
      by_cases hsuf : ∃ x ∈ X, x <:+ v.take k
      · right
        obtain ⟨x, hx, p, hp⟩ := hsuf
        have hxpos : 0 < x.length := List.length_pos_iff.mpr (hX.1.1 x hx)
        have hplen : p.length + x.length = k := by
          have := congrArg List.length hp
          simp [List.length_take, Nat.min_eq_left hkle] at this
          exact this
        refine ⟨(p.length, k), ⟨by omega, hkle, ?_⟩, rfl⟩
        have hsl : slice v p.length k = x := by
          rw [slice_eq_take_drop, ← hp, List.drop_left]
        rwa [hsl]
      · left
        push Not at hsuf
        exact ⟨hkle, hsuf⟩
  rw [← hends_card, ← Set.ncard_union_eq hdisj
    (hfin_I.subset (by rw [← hunion]; exact Set.subset_union_left)) hfin_ends, hunion]
  change ((Finset.range (v.length + 1) : Finset ℕ) : Set ℕ).ncard = v.length + 1
  rw [Set.ncard_coe_finset, Finset.card_range]

lemma parseCount_eq_sub_occCount {A : Type*} {X : Set (List A)} (hX : IsBifixCode X) (v : List A) :
    parseCount X v = v.length + 1 - occCount X v := by
  have := parseCount_add_occCount hX v
  omega

lemma parseCount_nil {A : Type*} {X : Set (List A)} (hX : IsPrefixCode X) :
    parseCount X [] = 1 := by
  rw [parseCount_eq_prefixNoCodeSuffix hX []]
  have heq : prefixNoCodeSuffix X [] = {0} := by
    ext k
    simp only [prefixNoCodeSuffix, Set.mem_ofPred_eq, List.length_nil, Nat.le_zero,
      Set.mem_singleton_iff, List.take_nil]
    constructor
    · exact And.left
    · rintro rfl
      refine ⟨rfl, fun x hx hsuf => ?_⟩
      exact hX.1 x hx (List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hsuf.length_le))
  rw [heq, Set.ncard_singleton]

lemma parseCount_pos {A : Type*} {X : Set (List A)} (hX : IsPrefixCode X) (v : List A) :
    0 < parseCount X v := by
  rw [parseCount_eq_prefixNoCodeSuffix hX v]
  have h0 : 0 ∈ prefixNoCodeSuffix X v := by
    refine ⟨Nat.zero_le _, fun x hx hsuf => ?_⟩
    simp at hsuf
    exact hX.1 x hx hsuf
  have hfin : (prefixNoCodeSuffix X v).Finite :=
    (Finset.finite_toSet (Finset.range (v.length + 1))).subset fun k ⟨hk, _⟩ => by
      simp only [Finset.mem_coe, Finset.mem_range]; omega
  exact (Set.ncard_pos hfin).mpr ⟨0, h0⟩

lemma parseCount_of_min_codeword {A : Type*} {X : Set (List A)} (hX : IsBifixCode X)
    {x : List A} (hx : x ∈ X) (hmin : ∀ y ∈ X, x.length ≤ y.length) :
    parseCount X x = x.length := by
  have hocc : occSpans X x = {(0, x.length)} := by
    ext ⟨i, j⟩
    simp only [occSpans, Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨hij, hj, hmem⟩
      have hle := hmin _ hmem
      rw [slice_length x hj] at hle
      omega
    · rintro ⟨rfl, rfl⟩
      exact ⟨List.length_pos_iff.mpr (hX.1.1 x hx), le_rfl, by simpa [slice_all] using hx⟩
  rw [parseCount_eq_sub_occCount hX x, occCount, hocc, Set.ncard_singleton]
  omega

lemma parseCount_of_short_word {A : Type*} {X : Set (List A)} (hX : IsBifixCode X)
    {v : List A} (hshort : ∀ y ∈ X, v.length < y.length) :
    parseCount X v = v.length + 1 := by
  have hocc : occSpans X v = ∅ := by
    ext ⟨i, j⟩
    simp only [occSpans, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨hij, hj, hmem⟩
    have hlt := hshort _ hmem
    rw [slice_length v hj] at hlt
    omega
  rw [parseCount_eq_sub_occCount hX v, occCount, hocc, Set.ncard_empty]
  omega

/-! ### Coverage lemmas (§2) -/

lemma maxLen_exists {A : Type*} {X : Set (List A)} (hfin : X.Finite) :
    ∃ L : ℕ, ∀ x ∈ X, x.length ≤ L := by
  let S := hfin.toFinset
  by_cases hne : S.Nonempty
  · refine ⟨(S.image List.length).max' (hne.image _), fun x hx => ?_⟩
    exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ (hfin.mem_toFinset.mpr hx))
  · refine ⟨0, fun x hx => ?_⟩
    exact absurd ⟨x, hfin.mem_toFinset.mpr hx⟩ hne

lemma maxLen_pos_of_maximal_hasLetter {A : Type*} {F X : Set (List A)}
    (hlet : HasLetter F) (hfin : X.Finite) (hmax : IsMaximalBifixIn F X) :
    ∃ L : ℕ, 0 < L ∧ ∀ x ∈ X, x.length ≤ L := by
  obtain ⟨a, haF⟩ := hlet
  have hne : X.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hmem : [a] ∈ X := hmax.2 [a] haF (by simp) (by
      rw [hemp]
      refine ⟨⟨by simp, by simp⟩, ⟨by simp, by simp⟩⟩)
    simp [hemp] at hmem
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨L, hL⟩ := maxLen_exists hfin
  have hx₀pos : 0 < x₀.length := List.length_pos_iff.mpr (hmax.1.2.1.1 x₀ hx₀)
  exact ⟨L, lt_of_lt_of_le hx₀pos (hL x₀ hx₀), hL⟩

lemma hasPrefix_or_hasSuffix_of_maximal {A : Type*} {F X : Set (List A)}
    (hF : IsRecurrentFactorial F) (hmax : IsMaximalBifixIn F X)
    {L : ℕ} (hL : ∀ x ∈ X, x.length ≤ L) (hLpos : 0 < L) :
    (∀ u ∈ F, u.length = L → ∃ x ∈ X, x <+: u) ∨
    (∀ v ∈ F, v.length = L → ∃ x ∈ X, x <:+ v) := by
  by_contra h
  push Not at h
  obtain ⟨⟨u, huF, huL, huno⟩, ⟨v, hvF, hvL, hvno⟩⟩ := h
  obtain ⟨t, htF⟩ := hF.2.2 huF hvF
  let w := u ++ t ++ v
  have hwlen : w.length = u.length + t.length + v.length := by simp [w, List.length_append]; omega
  have hwne : w ≠ [] := by
    intro heq
    have := congrArg List.length heq
    simp only [List.length_nil] at this
    omega
  have hw_bifix : IsBifixCode (insert w X) := by
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · intro y hy
      rcases hy with rfl | hy
      · exact hwne
      · exact hmax.1.2.1.1 y hy
    · intro x hx y hy hpref
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · rfl
      · exfalso
        have := hpref.length_le
        have := hL y hy
        omega
      · exfalso
        have hxlen : x.length ≤ L := hL x hx
        have hx_u : x <+: u := by
          have hupref : u <+: w := ⟨t ++ v, by simp [w, List.append_assoc]⟩
          exact List.prefix_of_prefix_length_le hpref hupref (by omega)
        exact huno x hx hx_u
      · exact hmax.1.2.1.2 x hx y hy hpref
    · intro y hy
      rcases hy with rfl | hy
      · exact hwne
      · exact hmax.1.2.2.1 y hy
    · intro x hx y hy hsuf
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · rfl
      · exfalso
        have := hsuf.length_le
        have := hL y hy
        omega
      · exfalso
        have hxlen : x.length ≤ L := hL x hx
        have hx_v : x <:+ v := by
          have hvsuf : v <:+ w := ⟨u ++ t, by simp [w]⟩
          have h1 : x.length ≤ v.length := by omega
          have h2 : w.drop (w.length - x.length) = x := (isSuffix_iff_slice.mp hsuf).2
          have h3 : w.drop (w.length - v.length) = v := (isSuffix_iff_slice.mp hvsuf).2
          refine isSuffix_iff_slice.mpr ⟨h1, ?_⟩
          have h4 := congrArg (List.drop (v.length - x.length)) h3
          rw [List.drop_drop] at h4
          have hsub : w.length - v.length + (v.length - x.length) = w.length - x.length := by omega
          rw [hsub, h2] at h4
          exact h4.symm
        exact hvno x hx hx_v
      · exact hmax.1.2.2.2 x hx y hy hsuf
  have hwX : w ∈ X := hmax.2 w htF hwne hw_bifix
  have hwl : w.length ≤ L := hL w hwX
  omega

lemma exists_many_disjoint_copies {A : Type*} {F : Set (List A)}
    (hF : IsRecurrentFactorial F) {u : List A} (hu : u ∈ F) :
    ∀ k : ℕ, ∃ (w : List A) (offs : List ℕ),
      w ∈ F ∧ offs.length = k ∧
      offs.Pairwise (fun i j => i + u.length ≤ j) ∧
      ∀ i ∈ offs, i + u.length ≤ w.length ∧ slice w i (i + u.length) = u := by
  intro k
  induction k with
  | zero => exact ⟨[], [], hF.2.1 hu (by simp), rfl, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨w, offs, hwF, hlen, hpw, hall⟩ := ih
    obtain ⟨t, htF⟩ := hF.2.2 hwF hu
    refine ⟨w ++ t ++ u, offs ++ [w.length + t.length], htF, by simp [hlen], ?_, ?_⟩
    · rw [List.pairwise_append]
      refine ⟨hpw, by simp, ?_⟩
      intro i hi j hj
      simp only [List.mem_singleton] at hj
      subst hj
      have := (hall i hi).1
      omega
    · intro i hi
      rcases List.mem_append.mp hi with hi | hi
      · obtain ⟨hle, hslice⟩ := hall i hi
        refine ⟨by simp; omega, ?_⟩
        rw [slice_eq_take_drop, List.append_assoc,
          List.take_append_of_le_length (by omega),
          ← slice_eq_take_drop, hslice]
      · simp only [List.mem_singleton] at hi
        subst hi
        refine ⟨by simp; omega, ?_⟩
        have h1 : (w ++ t).length = w.length + t.length := List.length_append
        rw [← h1]
        simpa using slice_of_append (w ++ t) u []

lemma parseCount_le_of_prefix_coverage {A : Type*} {F X : Set (List A)}
    (hF : IsRecurrentFactorial F) (hX : IsBifixCode X)
    {L : ℕ} (hcov : ∀ u ∈ F, u.length = L → ∃ x ∈ X, x <+: u)
    {v : List A} (hvF : v ∈ F) :
    parseCount X v ≤ L := by
  by_cases hL0 : L = 0
  · subst hL0
    obtain ⟨x, hxX, hpref⟩ := hcov [] (hF.2.1 hvF (by simp)) rfl
    exact absurd (List.prefix_nil.mp hpref) (hX.1.1 x hxX)
  rw [parseCount_eq_suffixNoCodePrefix hX.2 v]
  have hsub : suffixNoCodePrefix X v ⊆
      ((Finset.Icc (v.length - (L - 1)) v.length : Finset ℕ) : Set ℕ) := by
    intro k ⟨hk, hnopref⟩
    simp only [Finset.mem_coe, Finset.mem_Icc]
    refine ⟨?_, hk⟩
    by_contra hlt
    have huF : slice v k (k + L) ∈ F := hF.2.1 hvF (slice_isInfix v (by omega) (by omega))
    have huL : (slice v k (k + L)).length = L := by
      rw [slice_length v (by omega)]; omega
    obtain ⟨x, hxX, hpref⟩ := hcov _ huF huL
    have hdrop : slice v k (k + L) <+: v.drop k := by
      rw [← slice_end v le_rfl]
      exact slice_prefix_of_le v (by omega) (by omega)
    exact hnopref x hxX (hpref.trans hdrop)
  calc (suffixNoCodePrefix X v).ncard
      ≤ ((Finset.Icc (v.length - (L - 1)) v.length : Finset ℕ) : Set ℕ).ncard :=
        Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = (Finset.Icc (v.length - (L - 1)) v.length).card := Set.ncard_coe_finset _
    _ ≤ L := by
        rw [Nat.card_Icc]
        omega

lemma parseCount_le_of_suffix_coverage {A : Type*} {F X : Set (List A)}
    (hF : IsRecurrentFactorial F) (hX : IsBifixCode X)
    {L : ℕ} (hcov : ∀ u ∈ F, u.length = L → ∃ x ∈ X, x <:+ u)
    {v : List A} (hvF : v ∈ F) :
    parseCount X v ≤ L := by
  rw [parseCount_eq_prefixNoCodeSuffix hX.1 v]
  have hsub : prefixNoCodeSuffix X v ⊆ (Finset.range L : Set ℕ) := by
    intro k ⟨hk, hnosuf⟩
    simp only [Finset.mem_coe, Finset.mem_range]
    by_contra hge
    push Not at hge
    have huF : slice v (k - L) k ∈ F := hF.2.1 hvF (slice_isInfix v (by omega) hk)
    have huL : (slice v (k - L) k).length = L := by
      rw [slice_length v hk]; omega
    obtain ⟨x, hxX, hsuf⟩ := hcov _ huF huL
    have htake : slice v (k - L) k <:+ v.take k := by
      rw [← slice_zero v k]
      exact slice_suffix_of_le v (Nat.zero_le _) (by omega)
    exact hnosuf x hxX (hsuf.trans htake)
  calc (prefixNoCodeSuffix X v).ncard
      ≤ ((Finset.range L : Finset ℕ) : Set ℕ).ncard :=
        Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = (Finset.range L).card := Set.ncard_coe_finset _
    _ = L := Finset.card_range L

lemma hasCoverage_of_finite_degree {A : Type*} {F X : Set (List A)}
    (hF : IsRecurrentFactorial F) (hX : IsBifixCode X)
    {L : ℕ} (hL : ∀ x ∈ X, x.length ≤ L) (hLpos : 0 < L)
    {d : ℕ} (hbound : ∀ v ∈ F, parseCount X v ≤ d) :
    HasCoverageAt F X L := by
  intro u huF huL
  constructor
  · by_contra hnopref
    push Not at hnopref
    obtain ⟨w, offs, hwF, hlen, hpw, hall⟩ := exists_many_disjoint_copies hF huF (d + 1)
    have hsub : (offs.toFinset : Set ℕ) ⊆ suffixNoCodePrefix X w := by
      intro i hi
      have hio : i ∈ offs := List.mem_toFinset.mp hi
      obtain ⟨hile, hslice⟩ := hall i hio
      refine ⟨by omega, fun x hx hpref => ?_⟩
      have hxlen : x.length ≤ L := hL x hx
      have h1 : x <+: slice w i (i + L) := by
        have hdrop : slice w i (i + L) <+: w.drop i := by
          rw [← slice_end w le_rfl]
          exact slice_prefix_of_le w (by omega) (by omega)
        exact List.prefix_of_prefix_length_le hpref hdrop (by
          rw [slice_length w (by omega)]; omega)
      rw [← huL, hslice] at h1
      exact hnopref x hx h1
    have hnodup : offs.Nodup := hpw.imp (fun h => by omega)
    have hcard : d + 1 ≤ parseCount X w := by
      rw [parseCount_eq_suffixNoCodePrefix hX.2 w]
      have hfin : (suffixNoCodePrefix X w).Finite :=
        (Finset.finite_toSet (Finset.range (w.length + 1))).subset fun k ⟨hk, _⟩ => by
          simp only [Finset.mem_coe, Finset.mem_range]; omega
      calc d + 1 = offs.length := hlen.symm
        _ = offs.toFinset.card := (List.toFinset_card_of_nodup hnodup).symm
        _ = (offs.toFinset : Set ℕ).ncard := (Set.ncard_coe_finset _).symm
        _ ≤ (suffixNoCodePrefix X w).ncard := Set.ncard_le_ncard hsub hfin
    have := hbound w hwF
    omega
  · by_contra hnosuf
    push Not at hnosuf
    obtain ⟨w, offs, hwF, hlen, hpw, hall⟩ := exists_many_disjoint_copies hF huF (d + 1)
    let ends := offs.map (· + L)
    have hsub : (ends.toFinset : Set ℕ) ⊆ prefixNoCodeSuffix X w := by
      intro k hk
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hk)
      obtain ⟨hile, hslice⟩ := hall i hi
      refine ⟨by omega, fun x hx hsuf => ?_⟩
      have hxlen : x.length ≤ L := hL x hx
      have h1 : x <:+ slice w i (i + L) := by
        have ht : slice w i (i + L) <:+ w.take (i + L) := by
          rw [← slice_zero w (i + L)]
          exact slice_suffix_of_le w (Nat.zero_le i) (by omega)
        have hlen1 : x.length ≤ (slice w i (i + L)).length := by
          rw [slice_length w (by omega)]; omega
        have h2 := (isSuffix_iff_slice.mp hsuf).2
        have h3 := (isSuffix_iff_slice.mp ht).2
        refine isSuffix_iff_slice.mpr ⟨hlen1, ?_⟩
        have h4 := congrArg (List.drop ((slice w i (i + L)).length - x.length)) h3
        rw [List.drop_drop] at h4
        have hlen_tk : (w.take (i + L)).length = i + L := by rw [List.length_take]; omega
        have hlen_sl : (slice w i (i + L)).length = L := by rw [slice_length w (by omega)]; omega
        have hsub' : (w.take (i + L)).length - (slice w i (i + L)).length +
            ((slice w i (i + L)).length - x.length) = (w.take (i + L)).length - x.length := by
          omega
        rw [hsub', h2] at h4
        exact h4.symm
      rw [← huL, hslice] at h1
      exact hnosuf x hx h1
    have hnodup : ends.Nodup :=
      List.Pairwise.map (· + L) (fun _ _ h => by omega) (hpw.imp (fun h => by omega))
    have hcard : d + 1 ≤ parseCount X w := by
      rw [parseCount_eq_prefixNoCodeSuffix hX.1 w]
      have hfin : (prefixNoCodeSuffix X w).Finite :=
        (Finset.finite_toSet (Finset.range (w.length + 1))).subset fun k ⟨hk, _⟩ => by
          simp only [Finset.mem_coe, Finset.mem_range]; omega
      calc d + 1 = ends.length := by simp [ends, hlen]
        _ = ends.toFinset.card := (List.toFinset_card_of_nodup hnodup).symm
        _ = (ends.toFinset : Set ℕ).ncard := (Set.ncard_coe_finset _).symm
        _ ≤ (prefixNoCodeSuffix X w).ncard := Set.ncard_le_ncard hsub hfin
    have := hbound w hwF
    omega

lemma hasCoverage_of_maximal {A : Type*} {F X : Set (List A)}
    (hF : IsRecurrentFactorial F) (hmax : IsMaximalBifixIn F X)
    {L : ℕ} (hL : ∀ x ∈ X, x.length ≤ L) (hLpos : 0 < L) :
    HasCoverageAt F X L := by
  have hbound : ∀ v ∈ F, parseCount X v ≤ L := by
    rcases hasPrefix_or_hasSuffix_of_maximal hF hmax hL hLpos with hp | hs
    · exact fun v hv => parseCount_le_of_prefix_coverage hF hmax.1.2 hp hv
    · exact fun v hv => parseCount_le_of_suffix_coverage hF hmax.1.2 hs hv
  exact hasCoverage_of_finite_degree hF hmax.1.2 hL hLpos hbound

lemma maximal_of_hasCoverage {A : Type*} {F X : Set (List A)}
    (hF : IsRecurrentFactorial F) (hX : IsBifixCodeIn F X)
    {L : ℕ} (hcov : HasCoverageAt F X L) :
    IsMaximalBifixIn F X := by
  refine ⟨hX, fun w hwF hwne hwb => ?_⟩
  by_contra hwX
  have hlong : ∀ k : ℕ, ∃ z : List A, z ∈ F ∧ k ≤ z.length ∧ w <+: z := by
    intro k
    induction k with
    | zero => exact ⟨w, hwF, Nat.zero_le _, List.prefix_refl w⟩
    | succ m ih =>
      obtain ⟨z, hzF, hzL, hwz⟩ := ih
      obtain ⟨t, htF⟩ := hF.2.2 hzF hwF
      refine ⟨z ++ t ++ w, htF, ?_, hwz.trans ⟨t ++ w, by simp [List.append_assoc]⟩⟩
      have hwpos : 0 < w.length := List.length_pos_iff.mpr hwne
      simp; omega
  obtain ⟨z, hzF, hzL, hwz⟩ := hlong L
  have hzpreF : z.take L ∈ F := hF.2.1 hzF (List.take_prefix L z).isInfix
  have hzpreL : (z.take L).length = L := by rw [List.length_take, Nat.min_eq_left hzL]
  obtain ⟨x, hxX, hpref⟩ := (hcov _ hzpreF hzpreL).1
  have hxz : x <+: z := hpref.trans (List.take_prefix L z)
  rcases le_total x.length w.length with hle | hle
  · have hxw : x <+: w := List.prefix_of_prefix_length_le hxz hwz hle
    have := hwb.1.2 x (Or.inr hxX) w (Or.inl rfl) hxw
    exact hwX (this ▸ hxX)
  · have hwx : w <+: x := List.prefix_of_prefix_length_le hwz hxz hle
    have := hwb.1.2 w (Or.inl rfl) x (Or.inr hxX) hwx
    exact hwX (this.symm ▸ hxX)

lemma exists_degree_of_hasCoverage {A : Type*} {F X : Set (List A)}
    (hF : IsRecurrentFactorial F) (hX : IsBifixCode X)
    {L : ℕ} (hcov : HasCoverageAt F X L) :
    ∃ d : ℕ, HasDegree F X d := by
  classical
  have hbound : ∀ v ∈ F, parseCount X v ≤ L :=
    fun v hv => parseCount_le_of_prefix_coverage hF hX (fun u hu hL => (hcov u hu hL).1) hv
  let S : Finset ℕ := (Finset.Iic L).filter (fun n => ∃ v ∈ F, parseCount X v = n)
  have hSne : S.Nonempty := by
    obtain ⟨v, hv⟩ := hF.1
    exact ⟨parseCount X v, Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr (hbound v hv), v, hv, rfl⟩⟩
  let d := S.max' hSne
  have hd_mem : d ∈ S := Finset.max'_mem S hSne
  obtain ⟨_, v₀, hv₀, hfv₀⟩ := Finset.mem_filter.mp hd_mem
  refine ⟨d, fun v hv => ?_, v₀, hv₀, hfv₀⟩
  exact Finset.le_max' S _ (Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr (hbound v hv), v, hv, rfl⟩)

/-! ### Construction of a bi-infinite word realizing `F` (§2) -/

private structure BiBlock {A : Type*} (F : Set (List A)) where
  word : List A
  mem : word ∈ F
  off : ℕ
  off_le : off ≤ word.length

lemma exists_biInfFor {A : Type*} [Fintype A] {F : Set (List A)}
    (hF : IsRecurrentFactorial F) (hlet : HasLetter F) :
    ∃ α : ℤ → A, IsBiInfFor F α := by
  classical
  obtain ⟨a₀, ha₀F⟩ := hlet
  have hcount : F.Countable := Set.to_countable F
  have hFne : F.Nonempty := ⟨[a₀], ha₀F⟩
  obtain ⟨e, he_surj⟩ := hcount.exists_eq_range hFne
  have he_mem : ∀ k : ℕ, e k ∈ F := fun k => by
    rw [he_surj]; exact ⟨k, rfl⟩
  have hstep : ∀ (k : ℕ) (b : BiBlock F), ∃ b' : BiBlock F,
      b.off + 1 ≤ b'.off ∧
      b.word.length - b.off + 1 ≤ b'.word.length - b'.off ∧
      (e k) <:+: b'.word ∧
      slice b'.word (b'.off - b.off) (b'.off - b.off + b.word.length) = b.word := by
    intro k b
    obtain ⟨t₁, ht₁F⟩ := hF.2.2 ha₀F b.mem
    obtain ⟨t₂, ht₂F⟩ := hF.2.2 ht₁F (he_mem k)
    obtain ⟨t₃, ht₃F⟩ := hF.2.2 ht₂F ha₀F
    let l := [a₀] ++ t₁
    let r := t₂ ++ e k ++ t₃ ++ [a₀]
    let w' := l ++ b.word ++ r
    have hw'F : w' ∈ F := by simpa [w', l, r, List.append_assoc] using ht₃F
    have hwlen : w'.length = l.length + b.word.length + r.length := by
      simp [w', List.length_append]; omega
    have hll : 1 ≤ l.length := by simp [l]
    have hrl : 1 ≤ r.length := by simp [r, List.length_append]; omega
    have hbo := b.off_le
    refine ⟨⟨w', hw'F, l.length + b.off, by omega⟩, by dsimp; omega, by dsimp; omega,
      ⟨l ++ b.word ++ t₂, t₃ ++ [a₀], by simp [w', r, List.append_assoc]⟩, ?_⟩
    have hsub : l.length + b.off - b.off = l.length := by omega
    rw [hsub]
    simpa [w'] using slice_of_append l b.word r
  have hnilF : [] ∈ F := hF.2.1 ha₀F (by simp)
  let bseq : ℕ → BiBlock F :=
    Nat.rec ⟨[], hnilF, 0, le_rfl⟩ (fun k b => Classical.choose (hstep k b))
  have hb_spec : ∀ k : ℕ,
      (bseq k).off + 1 ≤ (bseq (k + 1)).off ∧
      (bseq k).word.length - (bseq k).off + 1 ≤ (bseq (k + 1)).word.length - (bseq (k + 1)).off ∧
      (e k) <:+: (bseq (k + 1)).word ∧
      slice (bseq (k + 1)).word ((bseq (k + 1)).off - (bseq k).off)
        ((bseq (k + 1)).off - (bseq k).off + (bseq k).word.length) = (bseq k).word :=
    fun k => Classical.choose_spec (hstep k (bseq k))
  have hb_left_ge : ∀ k : ℕ, k ≤ (bseq k).off := by
    intro k
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih => have := (hb_spec k).1; omega
  have hb_right_ge : ∀ k : ℕ, k ≤ (bseq k).word.length - (bseq k).off := by
    intro k
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih => have := (hb_spec k).2.1; omega
  have hidx_bound : ∀ {m : ℕ} (b : BiBlock F) (z : ℤ),
      -(b.off : ℤ) ≤ z → z < ((b.word.length - b.off : ℕ) : ℤ) →
      (z + (b.off : ℤ)).toNat < b.word.length := by
    intro _ b z h1 h2; have := b.off_le; omega
  have hb_agree_succ : ∀ (k : ℕ) (z : ℤ)
      (h1 : -((bseq k).off : ℤ) ≤ z) (h2 : z < (((bseq k).word.length - (bseq k).off : ℕ) : ℤ)),
      (bseq (k + 1)).word[(z + (bseq (k + 1)).off).toNat]'(hidx_bound (m := 0) (bseq (k + 1)) z
        (by have := (hb_spec k).1; omega) (by have := (hb_spec k).2.1; omega)) =
      (bseq k).word[(z + (bseq k).off).toNat]'(hidx_bound (m := 0) (bseq k) z h1 h2) := by
    intro k z h1 h2
    have hslice := (hb_spec k).2.2.2
    have hbo := (bseq k).off_le
    have hbo' := (bseq (k + 1)).off_le
    have hs1 := (hb_spec k).1
    have hs2 := (hb_spec k).2.1
    have hidx : (z + (bseq k).off).toNat < (bseq k).word.length := hidx_bound (m := 0) (bseq k) z h1 h2
    have hidx_s : (z + (bseq k).off).toNat <
        (slice (bseq (k + 1)).word ((bseq (k + 1)).off - (bseq k).off)
          ((bseq (k + 1)).off - (bseq k).off + (bseq k).word.length)).length := by
      rw [slice_length _ (by omega)]; omega
    have hget := congrArg (fun u : List A => u[(z + (bseq k).off).toNat]?) hslice
    have h1' : (slice (bseq (k + 1)).word ((bseq (k + 1)).off - (bseq k).off)
        ((bseq (k + 1)).off - (bseq k).off + (bseq k).word.length))[(z + (bseq k).off).toNat]'hidx_s =
        (bseq k).word[(z + (bseq k).off).toNat]'hidx := by
      simpa [List.getElem?_eq_getElem hidx_s, List.getElem?_eq_getElem hidx] using hget
    rw [slice_getElem _ hidx_s] at h1'
    rw [← h1']
    congr 1; omega
  have hb_mono_range : ∀ {k₁ k₂ : ℕ}, k₁ ≤ k₂ →
      (bseq k₁).off ≤ (bseq k₂).off ∧
      (bseq k₁).word.length - (bseq k₁).off ≤ (bseq k₂).word.length - (bseq k₂).off := by
    intro k₁ k₂ hle
    induction hle with
    | refl => exact ⟨le_rfl, le_rfl⟩
    | @step m _ ih =>
      have hs := hb_spec m
      exact ⟨le_trans ih.1 (Nat.le_of_succ_le hs.1), le_trans ih.2 (Nat.le_of_succ_le hs.2.1)⟩
  have hb_agree : ∀ {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) (z : ℤ)
      (h1 : -((bseq k₁).off : ℤ) ≤ z) (h2 : z < (((bseq k₁).word.length - (bseq k₁).off : ℕ) : ℤ)),
      (bseq k₂).word[(z + (bseq k₂).off).toNat]'(hidx_bound (m := 0) (bseq k₂) z
        (by have := (hb_mono_range hle).1; omega)
        (by have := (hb_mono_range hle).2; omega)) =
      (bseq k₁).word[(z + (bseq k₁).off).toNat]'(hidx_bound (m := 0) (bseq k₁) z h1 h2) := by
    intro k₁ k₂ hle
    induction hle with
    | refl => intro z _ _; rfl
    | step hle ih =>
      intro z h1 h2
      have hm := hb_mono_range hle
      rw [hb_agree_succ _ z (by omega) (by omega), ih z h1 h2]
  have hcover : ∀ z : ℤ, ∃ k : ℕ,
      -((bseq k).off : ℤ) ≤ z ∧ z < (((bseq k).word.length - (bseq k).off : ℕ) : ℤ) := by
    intro z
    refine ⟨z.natAbs + 1, ?_, ?_⟩
    · have := hb_left_ge (z.natAbs + 1); omega
    · have := hb_right_ge (z.natAbs + 1); omega
  let α : ℤ → A := fun z =>
    let k := Classical.choose (hcover z)
    let hk := Classical.choose_spec (hcover z)
    (bseq k).word[(z + (bseq k).off).toNat]'(hidx_bound (m := 0) (bseq k) z hk.1 hk.2)
  have hα_eq : ∀ (k : ℕ) (z : ℤ)
      (h1 : -((bseq k).off : ℤ) ≤ z) (h2 : z < (((bseq k).word.length - (bseq k).off : ℕ) : ℤ)),
      α z = (bseq k).word[(z + (bseq k).off).toNat]'(hidx_bound (m := 0) (bseq k) z h1 h2) := by
    intro k z h1 h2
    dsimp only [α]
    set k₀ := Classical.choose (hcover z)
    have hk₀ := Classical.choose_spec (hcover z)
    rcases le_total k₀ k with hle | hle
    · exact (hb_agree hle z hk₀.1 hk₀.2).symm
    · exact hb_agree hle z h1 h2
  refine ⟨α, fun w => ?_⟩
  constructor
  · intro hwF
    have hw_rng : w ∈ Set.range e := by rw [← he_surj]; exact hwF
    obtain ⟨k, rfl⟩ := hw_rng
    obtain ⟨p, s, hps⟩ := (hb_spec k).2.2.1
    refine ⟨(p.length : ℤ) - ((bseq (k + 1)).off : ℤ), ?_⟩
    apply List.ext_getElem
    · simp [biSlice_length]
    · intro i hi1 hi2
      have hilen : i < (e k).length := by rw [biSlice_length] at hi1; omega
      rw [biSlice_getElem α hi1]
      have hlen_w : (bseq (k + 1)).word.length = p.length + (e k).length + s.length := by
        rw [← hps]; simp [List.length_append]; omega
      have hbo := (bseq (k + 1)).off_le
      have hlo : -((bseq (k + 1)).off : ℤ) ≤ (p.length : ℤ) - ↑(bseq (k + 1)).off + ↑i := by omega
      have hhi : (p.length : ℤ) - ↑(bseq (k + 1)).off + ↑i <
          (((bseq (k + 1)).word.length - (bseq (k + 1)).off : ℕ) : ℤ) := by omega
      rw [hα_eq (k + 1) _ hlo hhi]
      have hidx' : ((p.length : ℤ) - ↑(bseq (k + 1)).off + ↑i + ↑(bseq (k + 1)).off).toNat =
          p.length + i := by omega
      simp only [hidx']
      have hlt_pi : p.length + i < (p ++ e k ++ s).length := by
        simp [List.length_append]; omega
      have hlt_w : p.length + i < (bseq (k + 1)).word.length := by omega
      have hget : (p ++ e k ++ s)[p.length + i]'hlt_pi = (bseq (k + 1)).word[p.length + i]'hlt_w := by
        have := congrArg (fun u : List A => u[p.length + i]?) hps
        rw [List.getElem?_eq_getElem hlt_pi, List.getElem?_eq_getElem hlt_w] at this
        exact Option.some.inj this
      have hget' : (p ++ e k ++ s)[p.length + i]'hlt_pi = (e k)[i]'hilen := by
        have heq1 : (p ++ e k ++ s)[p.length + i]'hlt_pi =
            (p ++ (e k ++ s))[p.length + i]'(by simp [List.length_append]; omega) := by
          simp [List.append_assoc]
        rw [heq1, List.getElem_append_right (Nat.le_add_right _ _)]
        simp only [Nat.add_sub_cancel_left]
        exact List.getElem_append_left hilen
      exact hget.symm.trans hget'
  · rintro ⟨n, hn⟩
    let k := n.natAbs + (n + w.length).natAbs + 1
    have hbo := (bseq k).off_le
    have h1 : -((bseq k).off : ℤ) ≤ n := by have := hb_left_ge k; omega
    have h2 : n + w.length ≤ (((bseq k).word.length - (bseq k).off : ℕ) : ℤ) := by
      have := hb_right_ge k; omega
    have hslice : slice (bseq k).word (n + (bseq k).off).toNat
        (n + (bseq k).off + w.length).toNat = w := by
      rw [← hn]
      apply List.ext_getElem
      · have hlen_w : (biSlice α n (n + ↑w.length)).length = w.length := by rw [biSlice_length]; omega
        rw [slice_length _ (by omega), hlen_w]; omega
      · intro i hi1 hi2
        have hilen : i < w.length := by rw [biSlice_length] at hi2; omega
        rw [slice_getElem _ hi1, biSlice_getElem α hi2, hα_eq k _ (by omega) (by omega)]
        congr 1; omega
    rw [← hslice]
    exact hF.2.1 (bseq k).mem (slice_isInfix _ (by omega) (by omega))

/-! ### Interval coverage, cell coverage constancy, and eq. (3) -/

lemma unique_interval_start_of_coverage {A : Type*} {F X : Set (List A)}
    (hX : IsBifixCode X) {α : ℤ → A} (hα : IsBiInfFor F α)
    {L : ℕ} (hL : ∀ x ∈ X, x.length ≤ L) (hcov : HasCoverageAt F X L) (h : ℤ) :
    ∃! l : ℤ, isInterval X α h l := by
  have huF : biSlice α h (h + L) ∈ F := biSlice_mem_of_isBiInfFor hα (by omega)
  have huL : (biSlice α h (h + L)).length = L := by rw [biSlice_length]; omega
  obtain ⟨x, hxX, hpref⟩ := (hcov _ huF huL).1
  have hxpos : 0 < x.length := List.length_pos_iff.mpr (hX.1.1 x hxX)
  have hxlen : x.length ≤ L := hL x hxX
  have htake : biSlice α h (h + x.length) = x := by
    have h1 := (isPrefix_iff_slice.mp hpref).2
    rwa [biSlice_take α (by omega : h + x.length ≤ h + L)] at h1
  refine ⟨h + x.length, ⟨by omega, by rwa [htake]⟩, fun l hl => ?_⟩
  exact isInterval_unique_end hX.1 hl ⟨by omega, by rwa [htake]⟩

lemma unique_interval_end_of_coverage {A : Type*} {F X : Set (List A)}
    (hX : IsBifixCode X) {α : ℤ → A} (hα : IsBiInfFor F α)
    {L : ℕ} (hL : ∀ x ∈ X, x.length ≤ L) (hcov : HasCoverageAt F X L) (l : ℤ) :
    ∃! h : ℤ, isInterval X α h l := by
  have huF : biSlice α (l - L) l ∈ F := biSlice_mem_of_isBiInfFor hα (by omega)
  have huL : (biSlice α (l - L) l).length = L := by rw [biSlice_length]; omega
  obtain ⟨x, hxX, hsuf⟩ := (hcov _ huF huL).2
  have hxpos : 0 < x.length := List.length_pos_iff.mpr (hX.1.1 x hxX)
  have hxlen : x.length ≤ L := hL x hxX
  have hdrop : biSlice α (l - x.length) l = x := by
    have h1 := (isSuffix_iff_slice.mp hsuf).2
    rw [huL, biSlice_drop α (by omega : l - L + ((L - x.length : ℕ) : ℤ) ≤ l)] at h1
    have hsub : l - L + ((L - x.length : ℕ) : ℤ) = l - x.length := by omega
    rwa [hsub] at h1
  refine ⟨l - x.length, ⟨by omega, by rwa [hdrop]⟩, fun h hh => ?_⟩
  exact isInterval_unique_start hX.2 hh ⟨by omega, by rwa [hdrop]⟩

lemma isInterval_length_le {A : Type*} {X : Set (List A)} {α : ℤ → A}
    {L : ℕ} (hL : ∀ x ∈ X, x.length ≤ L) {h l : ℤ} (hi : isInterval X α h l) :
    l - h ≤ L := by
  have h1 := hL _ hi.2
  rw [biSlice_length] at h1
  omega

lemma cellSet_finite {A : Type*} {X : Set (List A)} {α : ℤ → A}
    {L : ℕ} (hL : ∀ x ∈ X, x.length ≤ L) (z : ℤ) :
    (cellSet X α z).Finite := by
  have hsub : cellSet X α z ⊆
      ((Finset.Icc (z - L) z ×ˢ Finset.Icc (z + 1) (z + L) : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) := by
    rintro ⟨h, l⟩ ⟨hh, hl, hi⟩
    have hlen := isInterval_length_le hL hi
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_Icc]
    refine ⟨⟨by omega, hh⟩, ⟨by omega, by omega⟩⟩
  exact (Finset.finite_toSet _).subset hsub

lemma enclosures_finite_of_le {A : Type*} {X : Set (List A)} {α : ℤ → A}
    {L : ℕ} (hL : ∀ x ∈ X, x.length ≤ L) {a b : ℤ} (hab : a ≤ b) :
    (enclosures X α a b).Finite := by
  refine (cellSet_finite (α := α) hL b).subset ?_
  rintro ⟨h, l⟩ ⟨hh, hl, hi⟩
  exact ⟨by omega, hl, hi⟩

lemma cellSet_ncard_succ {A : Type*} {F X : Set (List A)}
    (hX : IsBifixCode X) {α : ℤ → A} (hα : IsBiInfFor F α)
    {L : ℕ} (hL : ∀ x ∈ X, x.length ≤ L) (hcov : HasCoverageAt F X L) (z : ℤ) :
    (cellSet X α (z + 1)).ncard = (cellSet X α z).ncard := by
  obtain ⟨h_end, hend_mem, hend_uniq⟩ := unique_interval_end_of_coverage hX hα hL hcov (z + 1)
  obtain ⟨l_start, hstart_mem, hstart_uniq⟩ := unique_interval_start_of_coverage hX hα hL hcov (z + 1)
  let mid : Set (ℤ × ℤ) := {p | p.1 ≤ z ∧ z + 1 < p.2 ∧ isInterval X α p.1 p.2}
  have hfin_mid : mid.Finite := (cellSet_finite (α := α) hL z).subset (fun ⟨h, l⟩ ⟨hh, hl, hi⟩ =>
    ⟨hh, by omega, hi⟩)
  have h_old : cellSet X α z = insert (h_end, z + 1) mid := by
    ext ⟨h, l⟩
    simp only [cellSet, mid, Set.mem_ofPred_eq, Set.mem_insert_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨hh, hl, hi⟩
      by_cases heq : l = z + 1
      · left; subst heq; exact ⟨hend_uniq h hi, rfl⟩
      · right; exact ⟨hh, by omega, hi⟩
    · rintro (⟨rfl, rfl⟩ | ⟨hh, hl, hi⟩)
      · exact ⟨by have := hend_mem.1; omega, by omega, hend_mem⟩
      · exact ⟨hh, by omega, hi⟩
  have h_new : cellSet X α (z + 1) = insert (z + 1, l_start) mid := by
    ext ⟨h, l⟩
    simp only [cellSet, mid, Set.mem_ofPred_eq, Set.mem_insert_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨hh, hl, hi⟩
      by_cases heq : h = z + 1
      · left; subst heq; exact ⟨rfl, hstart_uniq l hi⟩
      · right; exact ⟨by omega, hl, hi⟩
    · rintro (⟨rfl, rfl⟩ | ⟨hh, hl, hi⟩)
      · exact ⟨le_rfl, hstart_mem.1, hstart_mem⟩
      · exact ⟨by omega, hl, hi⟩
  have h1 : (h_end, z + 1) ∉ mid := by simp [mid]
  have h2 : (z + 1, l_start) ∉ mid := by simp [mid]
  rw [h_new, h_old, Set.ncard_insert_of_notMem h2 hfin_mid,
    Set.ncard_insert_of_notMem h1 hfin_mid]

lemma cellSet_ncard_eq {A : Type*} {F X : Set (List A)}
    (hX : IsBifixCode X) {α : ℤ → A} (hα : IsBiInfFor F α)
    {L : ℕ} (hL : ∀ x ∈ X, x.length ≤ L) (hcov : HasCoverageAt F X L) (z₁ z₂ : ℤ) :
    (cellSet X α z₁).ncard = (cellSet X α z₂).ncard := by
  have hstep : ∀ z : ℤ, (cellSet X α (z + 1)).ncard = (cellSet X α z).ncard :=
    cellSet_ncard_succ hX hα hL hcov
  have hdiff : ∀ (z : ℤ) (n : ℕ), (cellSet X α (z + n)).ncard = (cellSet X α z).ncard := by
    intro z n
    induction n with
    | zero => simp
    | succ n ih =>
      have : z + ((n + 1 : ℕ) : ℤ) = (z + n) + 1 := by push_cast; omega
      rw [this, hstep, ih]
  rcases le_total z₁ z₂ with hle | hle
  · have := hdiff z₁ (z₂ - z₁).toNat
    have heq : z₁ + ((z₂ - z₁).toNat : ℤ) = z₂ := by omega
    rw [heq] at this; exact this.symm
  · have := hdiff z₂ (z₁ - z₂).toNat
    have heq : z₂ + ((z₁ - z₂).toNat : ℤ) = z₁ := by omega
    rw [heq] at this; exact this

lemma enclCount_add_parseCount_eq_cell {A : Type*} {F X : Set (List A)}
    (hX : IsBifixCode X) {α : ℤ → A} (hα : IsBiInfFor F α)
    {L : ℕ} (hL : ∀ x ∈ X, x.length ≤ L) (hcov : HasCoverageAt F X L)
    {a b : ℤ} (hab : a ≤ b) :
    enclCount X α a b + parseCount X (biSlice α a b) = (cellSet X α b).ncard := by
  rw [enclCount, parseCount_eq_suffixNoCodePrefix hX.2 (biSlice α a b)]
  let v := biSlice α a b
  have hvlen : v.length = (b - a).toNat := biSlice_length α
  let rightPart : Set (ℤ × ℤ) := {p ∈ cellSet X α b | a ≤ p.1}
  have hfin_cell : (cellSet X α b).Finite := cellSet_finite (α := α) hL b
  have hfin_encl : (enclosures X α a b).Finite := enclosures_finite_of_le (α := α) hL hab
  have hfin_right : rightPart.Finite := hfin_cell.subset (fun _ h => h.1)
  have hdisj : Disjoint (enclosures X α a b) rightPart := by
    rw [Set.disjoint_left]
    rintro ⟨h, l⟩ ⟨hh, _, _⟩ ⟨_, ha⟩
    omega
  have hunion : enclosures X α a b ∪ rightPart = cellSet X α b := by
    ext ⟨h, l⟩
    simp only [Set.mem_union, enclosures, rightPart, cellSet, Set.mem_ofPred_eq]
    constructor
    · rintro (⟨hh, hl, hi⟩ | ⟨hc, _⟩)
      · exact ⟨by omega, hl, hi⟩
      · exact hc
    · rintro ⟨hh, hl, hi⟩
      by_cases hlt : h < a
      · left; exact ⟨hlt, hl, hi⟩
      · right; exact ⟨⟨hh, hl, hi⟩, by omega⟩
  have hbij : rightPart.ncard = (suffixNoCodePrefix X v).ncard := by
    let f : ℤ × ℤ → ℕ := fun p => (p.1 - a).toNat
    refine Set.ncard_congr (fun p _ => f p) ?_ ?_ ?_
    · rintro ⟨h, l⟩ ⟨⟨hh, hl, hi⟩, ha⟩
      refine ⟨by dsimp [f]; rw [hvlen]; omega, fun x hx hpref => ?_⟩
      dsimp [f] at hpref
      rw [biSlice_drop α (by omega : a + ((h - a).toNat : ℤ) ≤ b)] at hpref
      have heq_a : a + ((h - a).toNat : ℤ) = h := by omega
      rw [heq_a] at hpref
      have hxlen : x.length ≤ (biSlice α h b).length := hpref.length_le
      have hxlen_b : h + x.length ≤ b := by
        rw [biSlice_length] at hxlen; omega
      have htake : biSlice α h (h + x.length) = x := by
        rw [← biSlice_take α hxlen_b]
        exact (isPrefix_iff_slice.mp hpref).2
      have heq_l : h + x.length = l :=
        isInterval_unique_end hX.1 ⟨by
          have := List.length_pos_iff.mpr (hX.1.1 x hx); omega, by rwa [htake]⟩ hi
      omega
    · rintro ⟨h₁, l₁⟩ ⟨h₂, l₂⟩ ⟨⟨hh₁, hl₁, hi₁⟩, ha₁⟩ ⟨⟨hh₂, hl₂, hi₂⟩, ha₂⟩ heq
      dsimp [f] at heq
      have hh : h₁ = h₂ := by omega
      subst hh
      exact Prod.ext rfl (isInterval_unique_end hX.1 hi₁ hi₂)
    · intro k ⟨hk, hnopref⟩
      have hkle : a + k ≤ b := by rw [hvlen] at hk; omega
      obtain ⟨l, hl, _⟩ := unique_interval_start_of_coverage hX hα hL hcov (a + k)
      have hbl : b < l := by
        by_contra hle
        push Not at hle
        apply hnopref (biSlice α (a + k) l) hl.2
        rw [biSlice_drop α hkle]
        exact biSlice_prefix α hl.1.le hle
      refine ⟨(a + k, l), ⟨⟨hkle, hbl, hl⟩, by omega⟩, by dsimp [f]; omega⟩
  rw [← hbij, ← Set.ncard_union_eq hdisj hfin_encl hfin_right, hunion]

lemma enclCount_eq_zero_of_long {A : Type*} {X : Set (List A)} {α : ℤ → A}
    {L : ℕ} (hL : ∀ x ∈ X, x.length ≤ L) {a b : ℤ} (hlong : L ≤ b - a) :
    enclCount X α a b = 0 := by
  have hemp : enclosures X α a b = ∅ := by
    ext ⟨h, l⟩
    simp only [enclosures, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨hh, hl, hi⟩
    have := isInterval_length_le hL hi
    omega
  rw [enclCount, hemp, Set.ncard_empty]

lemma cellCoverage_eq_degree {A : Type*} {F X : Set (List A)}
    (hX : IsBifixCode X) {α : ℤ → A} (hα : IsBiInfFor F α)
    {L : ℕ} (hL : ∀ x ∈ X, x.length ≤ L) (hcov : HasCoverageAt F X L) :
    HasDegree F X (cellSet X α 0).ncard := by
  constructor
  · intro v hvF
    obtain ⟨a, b, hab, rfl⟩ := exists_biSlice_of_mem hα hvF
    have h1 := enclCount_add_parseCount_eq_cell hX hα hL hcov hab
    have h2 := cellSet_ncard_eq hX hα hL hcov b 0
    omega
  · refine ⟨biSlice α 0 L, biSlice_mem_of_isBiInfFor hα (by omega), ?_⟩
    have h1 := enclCount_add_parseCount_eq_cell hX hα hL hcov (by omega : (0 : ℤ) ≤ L)
    have h2 := cellSet_ncard_eq hX hα hL hcov L 0
    have h3 := enclCount_eq_zero_of_long (α := α) hL (by omega : (L : ℤ) ≤ L - 0)
    omega

lemma enclCount_add_parseCount_eq_degree {A : Type*} {F X : Set (List A)}
    (hX : IsBifixCode X) {α : ℤ → A} (hα : IsBiInfFor F α)
    {L : ℕ} (hL : ∀ x ∈ X, x.length ≤ L) (hcov : HasCoverageAt F X L)
    {d : ℕ} (hdeg : HasDegree F X d) {a b : ℤ} (hab : a ≤ b) :
    enclCount X α a b + parseCount X (biSlice α a b) = d := by
  have hcdeg := cellCoverage_eq_degree hX hα hL hcov
  have hdeq : (cellSet X α 0).ncard = d := by
    obtain ⟨v₁, hv₁, hf₁⟩ := hcdeg.2
    obtain ⟨v₂, hv₂, hf₂⟩ := hdeg.2
    have h1 := hdeg.1 v₁ hv₁
    have h2 := hcdeg.1 v₂ hv₂
    omega
  rw [enclCount_add_parseCount_eq_cell hX hα hL hcov hab,
    cellSet_ncard_eq hX hα hL hcov b 0, hdeq]

lemma enclCount_eq_sub_parseCount {A : Type*} {F X : Set (List A)}
    (hX : IsBifixCode X) {α : ℤ → A} (hα : IsBiInfFor F α)
    {L : ℕ} (hL : ∀ x ∈ X, x.length ≤ L) (hcov : HasCoverageAt F X L)
    {d : ℕ} (hdeg : HasDegree F X d) {a b : ℤ} (hab : a ≤ b) :
    enclCount X α a b = d - parseCount X (biSlice α a b) := by
  have := enclCount_add_parseCount_eq_degree hX hα hL hcov hdeg hab
  omega

end BifixTransformations
