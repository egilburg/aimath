module

public import BifixTransformations.Basics

@[expose] public section

set_option autoImplicit false

/-!
# The Single-Move Theorem and path decomposition

Formalizes Section 6 of *Generating bifix codes in recurrent languages*:
* remark on non-proper pivot `w ∈ B` (`M_w(B) = B \ {w}`);
* quotient algebra (`G`, `D`, `G₀`, `D₀`, `G₁`, `D₁`);
* bifixness of `Y = M_w(B)` even when infinite;
* path decomposition on finite words and eq. (5) `f_Y(v) + q(v) = f_B(v)`, `q(w) = 1`;
* Single-Move Theorem: `Y` is finite, `F`-maximal bifix, and of `F`-degree `d`
  if and only if `w D₀* ∩ F` is finite;
* containment along any valid move: every word of `B` is a factor of a word of `Y`.
-/

namespace BifixTransformations

private lemma eq_of_isSuffix_len_eq {A : Type*} {u v : List A} (h : u <:+ v) (hl : u.length = v.length) :
    u = v := by
  obtain ⟨t, ht⟩ := h
  have h1 := congrArg List.length ht
  simp only [List.length_append] at h1
  have ht0 : t = [] := List.eq_nil_of_length_eq_zero (by omega)
  simpa [ht0] using ht

private lemma isSuffix_of_isSuffix_len_le {A : Type*} {u v w : List A}
    (hu : u <:+ w) (hv : v <:+ w) (hle : u.length ≤ v.length) : u <:+ v := by
  have ha := (isSuffix_iff_slice.mp hu).2
  have hb := (isSuffix_iff_slice.mp hv).2
  have hvl := hv.length_le
  refine isSuffix_iff_slice.mpr ⟨hle, ?_⟩
  rw [← hb, List.drop_drop, List.length_drop, show w.length - v.length + (w.length - (w.length - v.length) - u.length) = w.length - u.length by omega, ha]


private lemma fin_words_le {A : Type*} [Fintype A] (L : ℕ) :
    {p : List A | p.length ≤ L}.Finite := by
  have hfin_bi : ∀ (T : Finset ℕ) (f : ℕ → Set (List A)), (∀ k ∈ T, (f k).Finite) →
      (⋃ k ∈ T, f k).Finite := by
    intro T f hf
    induction T using Finset.induction_on with
    | empty => simp
    | @insert k s hks ih =>
      rw [Finset.set_biUnion_insert]
      exact (hf k (Finset.mem_insert_self _ _)).union (ih fun m hm => hf m (Finset.mem_insert_of_mem hm))
  have hsub : {p : List A | p.length ≤ L} ⊆ ⋃ k ∈ Finset.range (L + 1), {p : List A | p.length = k} :=
    fun p hp => Set.mem_biUnion (Finset.mem_range.mpr (by change p.length ≤ L at hp; omega)) rfl
  refine (hfin_bi (Finset.range (L + 1)) (fun k => {p : List A | p.length = k}) fun k _ => ?_).subset hsub
  have : Finite {p : List A | p.length = k} :=
    Finite.of_equiv (Fin k → A)
      { toFun := fun f => ⟨List.ofFn f, List.length_ofFn⟩
        invFun := fun p i => p.1[i.1]'(by rw [p.2]; exact i.2)
        left_inv := fun f => funext fun i => by simp
        right_inv := fun p => Subtype.ext (List.ext_getElem (by simp [show p.1.length = k from p.2]) fun i _ _ => by simp) }
  exact Set.toFinite _

private lemma eq_of_isPrefix_len_eq {A : Type*} {u v : List A} (h : u <+: v) (hl : u.length = v.length) :
    u = v := by
  obtain ⟨t, ht⟩ := h
  have h1 := congrArg List.length ht
  simp only [List.length_append] at h1
  have ht0 : t = [] := List.eq_nil_of_length_eq_zero (by omega)
  simpa [ht0] using ht


/-! ### Non-proper remark: `w ∈ B` (§6) -/

lemma modifiedMove_of_mem {A : Type*} {F B : Set (List A)} (hB : IsBifixCode B)
    {w : List A} (hw : w ∈ B) :
    leftQ B w = {[]} ∧ rightQ B w = {[]} ∧
    leftQ0 B w = {[]} ∧ rightQ0 B w = {[]} ∧
    leftQ1 B w = ∅ ∧ rightQ1 B w = ∅ ∧
    modifiedMove F B w = B \ {w} := by
  have hG : leftQ B w = {[]} := by
    ext g
    simp only [leftQ, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · intro hg
      have heq := hB.2.2 w hw (g ++ w) hg ⟨g, rfl⟩
      have hlen := congrArg List.length heq
      simp at hlen
      exact hlen
    · rintro rfl; simpa using hw
  have hD : rightQ B w = {[]} := by
    ext u
    simp only [rightQ, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · intro hu
      have heq := hB.1.2 w hw (w ++ u) hu ⟨u, rfl⟩
      have hlen := congrArg List.length heq
      simp at hlen
      exact hlen
    · rintro rfl; simpa using hw
  have hG0 : leftQ0 B w = {[]} := by
    ext g
    simp only [leftQ0, Set.mem_ofPred_eq, hD, Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, rfl, heq⟩; simpa using heq
    · rintro rfl; exact ⟨[], rfl, by simp⟩
  have hD0 : rightQ0 B w = {[]} := by
    ext u
    simp only [rightQ0, Set.mem_ofPred_eq, hG, Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, rfl, heq⟩; simpa using heq
    · rintro rfl; exact ⟨[], rfl, by simp⟩
  have hG1 : leftQ1 B w = ∅ := by simp [leftQ1, hG, hG0]
  have hD1 : rightQ1 B w = ∅ := by simp [rightQ1, hD, hD0]
  have hadd : addedWords F B w = ∅ := by simp [addedWords, hG1]
  have hrem : removedWords B w = {w} := by
    ext v; simp [removedWords, hG, hD]
  refine ⟨hG, hD, hG0, hD0, hG1, hD1, ?_⟩
  ext v
  simp only [modifiedMove, hadd, hrem, Set.mem_sdiff, Set.mem_union, Set.mem_singleton_iff,
    Set.union_empty]
  constructor
  · rintro ⟨hv | rfl, hne⟩
    · exact ⟨hv, hne⟩
    · exact absurd rfl hne
  · rintro ⟨hv, hne⟩
    exact ⟨Or.inl hv, hne⟩

/-! ### Basic quotient lemmas for proper internal `w` -/

lemma not_mem_of_isProperInternal {A : Type*} {B : Set (List A)} (hB : IsBifixCode B)
    {w : List A} (hw : IsProperInternal B w) : w ∉ B := by
  intro hwB
  obtain ⟨u, huB, hpref, hne⟩ := hw.2.1
  exact hne (hB.1.2 w hwB u huB hpref)

lemma leftQ_ne_nil {A : Type*} {B : Set (List A)} (hB : IsBifixCode B)
    {w : List A} (hw : IsProperInternal B w) {g : List A} (hg : g ∈ leftQ B w) : g ≠ [] := by
  rintro rfl
  exact not_mem_of_isProperInternal hB hw (by simpa [leftQ] using hg)

lemma rightQ_ne_nil {A : Type*} {B : Set (List A)} (hB : IsBifixCode B)
    {w : List A} (hw : IsProperInternal B w) {u : List A} (hu : u ∈ rightQ B w) : u ≠ [] := by
  rintro rfl
  exact not_mem_of_isProperInternal hB hw (by simpa [rightQ] using hu)

lemma leftQ0_subset_leftQ {A : Type*} {B : Set (List A)} (w : List A) :
    leftQ0 B w ⊆ leftQ B w := by
  rintro g ⟨u, hu, heq⟩
  change g ++ w ∈ B
  rw [heq]; exact hu

lemma rightQ0_subset_rightQ {A : Type*} {B : Set (List A)} (w : List A) :
    rightQ0 B w ⊆ rightQ B w := by
  rintro u ⟨g, hg, heq⟩
  change w ++ u ∈ B
  rw [heq]; exact hg

lemma rightQ0_eq_leftQ0 {A : Type*} {B : Set (List A)} {w : List A}
    {m : List A} (hm : m ∈ rightQ0 B w) :
    ∃ g ∈ leftQ0 B w, w ++ m = g ++ w := by
  obtain ⟨g, hg, heq⟩ := hm
  exact ⟨g, ⟨m, by change w ++ m ∈ B; rw [heq]; exact hg, heq.symm⟩, heq⟩

lemma leftQ0_eq_rightQ0 {A : Type*} {B : Set (List A)} {w : List A}
    {g : List A} (hg : g ∈ leftQ0 B w) :
    ∃ m ∈ rightQ0 B w, g ++ w = w ++ m := by
  obtain ⟨m, hm, heq⟩ := hg
  exact ⟨m, ⟨g, by change g ++ w ∈ B; rw [heq]; exact hm, heq.symm⟩, heq⟩

lemma removedWords_iff {A : Type*} {B : Set (List A)} {w v : List A} :
    v ∈ removedWords B w ↔ v ∈ B ∧ (w <:+ v ∨ w <+: v) := by
  constructor
  · rintro (⟨g, hg, rfl⟩ | ⟨u, hu, rfl⟩)
    · exact ⟨hg, Or.inl ⟨g, rfl⟩⟩
    · exact ⟨hu, Or.inr ⟨u, rfl⟩⟩
  · rintro ⟨hv, ⟨g, rfl⟩ | ⟨u, rfl⟩⟩
    · exact Or.inl ⟨g, hv, rfl⟩
    · exact Or.inr ⟨u, hv, rfl⟩

lemma kleeneStar_nil {A : Type*} (S : Set (List A)) : [] ∈ kleeneStar S :=
  ⟨[], by simp, rfl⟩

lemma kleeneStar_cons {A : Type*} {S : Set (List A)} {x xs : List A}
    (hx : x ∈ S) (hxs : xs ∈ kleeneStar S) : x ++ xs ∈ kleeneStar S := by
  obtain ⟨L, hL, rfl⟩ := hxs
  exact ⟨x :: L, fun y hy => by
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hx
    · exact hL y hy, rfl⟩

lemma kleeneStar_append {A : Type*} {S : Set (List A)} {x y : List A}
    (hx : x ∈ kleeneStar S) (hy : y ∈ kleeneStar S) : x ++ y ∈ kleeneStar S := by
  obtain ⟨L₁, hL₁, rfl⟩ := hx
  obtain ⟨L₂, hL₂, rfl⟩ := hy
  exact ⟨L₁ ++ L₂, fun z hz => by
    rcases List.mem_append.mp hz with hz | hz
    · exact hL₁ z hz
    · exact hL₂ z hz, List.flatten_append⟩

lemma w_mul_kleeneStar_ends_with_w {A : Type*} {B : Set (List A)} {w : List A} :
    ∀ {L : List (List A)}, (∀ m ∈ L, m ∈ rightQ0 B w) →
      ∃ p : List A, w ++ L.flatten = p ++ w := by
  intro L
  induction L with
  | nil => intro _; exact ⟨[], by simp⟩
  | cons m ms ih =>
    intro hL
    obtain ⟨g, _, hgm⟩ := rightQ0_eq_leftQ0 (hL m (by simp))
    obtain ⟨p, hp⟩ := ih (fun x hx => hL x (by simp [hx]))
    refine ⟨g ++ p, ?_⟩
    calc w ++ (m :: ms).flatten = (w ++ m) ++ ms.flatten := by simp [List.append_assoc]
      _ = (g ++ w) ++ ms.flatten := by rw [hgm]
      _ = g ++ (w ++ ms.flatten) := by simp [List.append_assoc]
      _ = g ++ (p ++ w) := by rw [hp]
      _ = (g ++ p) ++ w := by simp [List.append_assoc]

lemma kleeneStar_reverse_step {A : Type*} {B : Set (List A)} {w : List A} :
    ∀ {L : List (List A)}, (∀ m ∈ L, m ∈ rightQ0 B w) →
      L = [] ∨ ∃ (L' : List (List A)) (m : List A),
        (∀ x ∈ L', x ∈ rightQ0 B w) ∧ m ∈ rightQ0 B w ∧ L = L' ++ [m] := by
  intro L
  cases h : L.reverse with
  | nil => intro _; exact Or.inl (List.reverse_eq_nil_iff.mp h)
  | cons m ms =>
    intro hL
    right
    have hL_eq : L = ms.reverse ++ [m] := by
      have := congrArg List.reverse h; simpa using this
    refine ⟨ms.reverse, m, ?_, ?_, hL_eq⟩
    · intro x hx; exact hL x (by rw [hL_eq]; simp [hx])
    · exact hL m (by rw [hL_eq]; simp)

/-! ### Prefix- and suffix-freeness of `G₁ w D₀* D₁` and bifixness of `Y = M_w(B)` -/

lemma added_prefix_cmp_eq {A : Type*} {B : Set (List A)} (hB : IsBifixCode B)
    {w : List A} :
    ∀ {L₁ L₂ : List (List A)} {u₁ u₂ : List A},
      (∀ m ∈ L₁, m ∈ rightQ0 B w) → (∀ m ∈ L₂, m ∈ rightQ0 B w) →
      u₁ ∈ rightQ1 B w → u₂ ∈ rightQ1 B w →
      w ++ L₁.flatten ++ u₁ <+: w ++ L₂.flatten ++ u₂ →
      L₁ = L₂ ∧ u₁ = u₂ := by
  intro L₁
  induction L₁ with
  | nil =>
    intro L₂ u₁ u₂ _ hL₂ hu₁ hu₂ hp
    cases L₂ with
    | nil =>
      simp only [List.flatten_nil, List.append_nil] at hp
      obtain ⟨t, ht⟩ := hp
      have h1 : w ++ u₁ ∈ B := hu₁.1
      have h2 : w ++ u₂ ∈ B := hu₂.1
      have heq := hB.1.2 (w ++ u₁) h1 (w ++ u₂) h2 ⟨t, ht⟩
      exact ⟨rfl, List.append_cancel_left heq⟩
    | cons m₂ ms₂ =>
      exfalso
      have h1 : w ++ u₁ ∈ B := hu₁.1
      have hm₂ : m₂ ∈ rightQ0 B w := hL₂ m₂ (by simp)
      have h2 : w ++ m₂ ∈ B := rightQ0_subset_rightQ w hm₂
      have hp1 : w ++ u₁ <+: w ++ m₂ ++ (ms₂.flatten ++ u₂) := by
        simpa [List.append_assoc] using hp
      have hp2 : w ++ m₂ <+: w ++ m₂ ++ (ms₂.flatten ++ u₂) := ⟨_, rfl⟩
      have heq : w ++ u₁ = w ++ m₂ := by
        rcases le_total (w ++ u₁).length (w ++ m₂).length with hle | hle
        · exact hB.1.2 _ h1 _ h2 (List.prefix_of_prefix_length_le hp1 hp2 hle)
        · exact (hB.1.2 _ h2 _ h1 (List.prefix_of_prefix_length_le hp2 hp1 hle)).symm
      exact hu₁.2 (List.append_cancel_left heq ▸ hm₂)
  | cons m₁ ms₁ ih =>
    intro L₂ u₁ u₂ hL₁ hL₂ hu₁ hu₂ hp
    have hm₁ : m₁ ∈ rightQ0 B w := hL₁ m₁ (by simp)
    have h1 : w ++ m₁ ∈ B := rightQ0_subset_rightQ w hm₁
    cases L₂ with
    | nil =>
      exfalso
      have h2 : w ++ u₂ ∈ B := hu₂.1
      have hp1 : w ++ m₁ <+: w ++ m₁ ++ (ms₁.flatten ++ u₁) := ⟨_, rfl⟩
      have hp2 : w ++ u₂ <+: w ++ u₂ := List.prefix_refl _
      have hp' : w ++ m₁ ++ (ms₁.flatten ++ u₁) <+: w ++ u₂ := by
        simpa [List.append_assoc] using hp
      have heq := hB.1.2 _ h1 _ h2 (hp1.trans hp')
      exact hu₂.2 (List.append_cancel_left heq ▸ hm₁)
    | cons m₂ ms₂ =>
      have hm₂ : m₂ ∈ rightQ0 B w := hL₂ m₂ (by simp)
      have h2 : w ++ m₂ ∈ B := rightQ0_subset_rightQ w hm₂
      have hp1 : w ++ m₁ <+: w ++ m₂ ++ (ms₂.flatten ++ u₂) := by
        refine List.IsPrefix.trans ⟨ms₁.flatten ++ u₁, rfl⟩ ?_
        simpa [List.append_assoc] using hp
      have hp2 : w ++ m₂ <+: w ++ m₂ ++ (ms₂.flatten ++ u₂) := ⟨_, rfl⟩
      have heq : w ++ m₁ = w ++ m₂ := by
        rcases le_total (w ++ m₁).length (w ++ m₂).length with hle | hle
        · exact hB.1.2 _ h1 _ h2 (List.prefix_of_prefix_length_le hp1 hp2 hle)
        · exact (hB.1.2 _ h2 _ h1 (List.prefix_of_prefix_length_le hp2 hp1 hle)).symm
      have hm_eq : m₁ = m₂ := List.append_cancel_left heq
      subst hm_eq
      obtain ⟨g, _, hgm⟩ := rightQ0_eq_leftQ0 hm₁
      have hcancel : w ++ ms₁.flatten ++ u₁ <+: w ++ ms₂.flatten ++ u₂ := by
        obtain ⟨t, ht⟩ := hp
        have hstep : g ++ (w ++ ms₁.flatten ++ u₁ ++ t) = g ++ (w ++ ms₂.flatten ++ u₂) := by
          calc g ++ (w ++ ms₁.flatten ++ u₁ ++ t)
              = (g ++ w) ++ ms₁.flatten ++ u₁ ++ t := by simp [List.append_assoc]
            _ = (w ++ m₁) ++ ms₁.flatten ++ u₁ ++ t := by rw [hgm]
            _ = w ++ (m₁ :: ms₁).flatten ++ u₁ ++ t := by simp [List.append_assoc]
            _ = w ++ (m₁ :: ms₂).flatten ++ u₂ := ht
            _ = (w ++ m₁) ++ ms₂.flatten ++ u₂ := by simp [List.append_assoc]
            _ = (g ++ w) ++ ms₂.flatten ++ u₂ := by rw [hgm]
            _ = g ++ (w ++ ms₂.flatten ++ u₂) := by simp [List.append_assoc]
        exact ⟨t, List.append_cancel_left hstep⟩
      obtain ⟨hL_eq, hu_eq⟩ := ih (fun x hx => hL₁ x (by simp [hx]))
        (fun x hx => hL₂ x (by simp [hx])) hu₁ hu₂ hcancel
      exact ⟨by simp [hL_eq], hu_eq⟩

lemma added_suffix_cmp_eq {A : Type*} {B : Set (List A)} (hB : IsBifixCode B)
    {w : List A} :
    ∀ {L₁ L₂ : List (List A)} {g₁ g₂ : List A},
      (∀ m ∈ L₁, m ∈ rightQ0 B w) → (∀ m ∈ L₂, m ∈ rightQ0 B w) →
      g₁ ∈ leftQ1 B w → g₂ ∈ leftQ1 B w →
      g₁ ++ w ++ L₁.flatten <:+ g₂ ++ w ++ L₂.flatten →
      g₁ = g₂ ∧ L₁ = L₂ := by
  intro L₁ L₂
  induction hlen : L₁.length using Nat.strongRecOn generalizing L₁ L₂ with
  | ind n ih =>
    intro g₁ g₂ hL₁ hL₂ hg₁ hg₂ hsuf
    obtain ⟨p₁, hp₁⟩ := w_mul_kleeneStar_ends_with_w hL₁
    obtain ⟨p₂, hp₂⟩ := w_mul_kleeneStar_ends_with_w hL₂
    rcases kleeneStar_reverse_step hL₁ with rfl | ⟨L₁', m₁, hL₁', hm₁, rfl⟩
    · rcases kleeneStar_reverse_step hL₂ with rfl | ⟨L₂', m₂, hL₂', hm₂, rfl⟩
      · simp only [List.flatten_nil, List.append_nil] at hsuf
        have heq := hB.2.2 (g₁ ++ w) hg₁.1 (g₂ ++ w) hg₂.1 hsuf
        exact ⟨List.append_cancel_right heq, rfl⟩
      · exfalso
        obtain ⟨g₂', hg₂'0, hg₂'m⟩ := rightQ0_eq_leftQ0 hm₂
        obtain ⟨q₂, hq₂⟩ := w_mul_kleeneStar_ends_with_w hL₂'
        have h1 : g₁ ++ w ∈ B := hg₁.1
        have h2 : g₂' ++ w ∈ B := leftQ0_subset_leftQ w hg₂'0
        have h2_suf : g₂' ++ w <:+ g₂ ++ w ++ (L₂' ++ [m₂]).flatten := by
          refine ⟨g₂ ++ q₂, ?_⟩
          calc g₂ ++ q₂ ++ (g₂' ++ w)
              = g₂ ++ q₂ ++ (w ++ m₂) := by rw [hg₂'m]
            _ = g₂ ++ (q₂ ++ w) ++ m₂ := by simp [List.append_assoc]
            _ = g₂ ++ (w ++ L₂'.flatten) ++ m₂ := by rw [hq₂]
            _ = g₂ ++ w ++ (L₂' ++ [m₂]).flatten := by simp [List.append_assoc]
        simp only [List.flatten_nil, List.append_nil] at hsuf
        have heq : g₁ ++ w = g₂' ++ w := by
          have hsuf_len := hsuf.length_le
          have h2_len := h2_suf.length_le
          rcases le_total (g₁ ++ w).length (g₂' ++ w).length with hle | hle
          · exact hB.2.2 _ h1 _ h2 (isSuffix_of_isSuffix_len_le hsuf h2_suf hle)
          · exact (hB.2.2 _ h2 _ h1 (isSuffix_of_isSuffix_len_le h2_suf hsuf hle)).symm
        exact hg₁.2 (List.append_cancel_right heq ▸ hg₂'0)
    · rcases kleeneStar_reverse_step hL₂ with rfl | ⟨L₂', m₂, hL₂', hm₂, rfl⟩
      · exfalso
        obtain ⟨g₁', hg₁'0, hg₁'m⟩ := rightQ0_eq_leftQ0 hm₁
        obtain ⟨q₁, hq₁⟩ := w_mul_kleeneStar_ends_with_w hL₁'
        have h1 : g₁' ++ w ∈ B := leftQ0_subset_leftQ w hg₁'0
        have h2 : g₂ ++ w ∈ B := hg₂.1
        have h1_suf : g₁' ++ w <:+ g₁ ++ w ++ (L₁' ++ [m₁]).flatten := by
          refine ⟨g₁ ++ q₁, ?_⟩
          calc g₁ ++ q₁ ++ (g₁' ++ w)
              = g₁ ++ q₁ ++ (w ++ m₁) := by rw [hg₁'m]
            _ = g₁ ++ (q₁ ++ w) ++ m₁ := by simp [List.append_assoc]
            _ = g₁ ++ (w ++ L₁'.flatten) ++ m₁ := by rw [hq₁]
            _ = g₁ ++ w ++ (L₁' ++ [m₁]).flatten := by simp [List.append_assoc]
        simp only [List.flatten_nil, List.append_nil] at hsuf
        have heq := hB.2.2 _ h1 _ h2 (h1_suf.trans hsuf)
        exact hg₂.2 (List.append_cancel_right heq ▸ hg₁'0)
      · obtain ⟨g₁', hg₁'0, hg₁'m⟩ := rightQ0_eq_leftQ0 hm₁
        obtain ⟨g₂', hg₂'0, hg₂'m⟩ := rightQ0_eq_leftQ0 hm₂
        obtain ⟨q₁, hq₁⟩ := w_mul_kleeneStar_ends_with_w hL₁'
        obtain ⟨q₂, hq₂⟩ := w_mul_kleeneStar_ends_with_w hL₂'
        have h1 : g₁' ++ w ∈ B := leftQ0_subset_leftQ w hg₁'0
        have h2 : g₂' ++ w ∈ B := leftQ0_subset_leftQ w hg₂'0
        have h1_suf : g₁' ++ w <:+ g₂ ++ w ++ (L₂' ++ [m₂]).flatten := by
          refine List.IsSuffix.trans ⟨g₁ ++ q₁, ?_⟩ hsuf
          calc g₁ ++ q₁ ++ (g₁' ++ w)
              = g₁ ++ q₁ ++ (w ++ m₁) := by rw [hg₁'m]
            _ = g₁ ++ (q₁ ++ w) ++ m₁ := by simp [List.append_assoc]
            _ = g₁ ++ (w ++ L₁'.flatten) ++ m₁ := by rw [hq₁]
            _ = g₁ ++ w ++ (L₁' ++ [m₁]).flatten := by simp [List.append_assoc]
        have h2_suf : g₂' ++ w <:+ g₂ ++ w ++ (L₂' ++ [m₂]).flatten := by
          refine ⟨g₂ ++ q₂, ?_⟩
          calc g₂ ++ q₂ ++ (g₂' ++ w)
              = g₂ ++ q₂ ++ (w ++ m₂) := by rw [hg₂'m]
            _ = g₂ ++ (q₂ ++ w) ++ m₂ := by simp [List.append_assoc]
            _ = g₂ ++ (w ++ L₂'.flatten) ++ m₂ := by rw [hq₂]
            _ = g₂ ++ w ++ (L₂' ++ [m₂]).flatten := by simp [List.append_assoc]
        have heq : g₁' ++ w = g₂' ++ w := by
          have hl1 := h1_suf.length_le
          have hl2 := h2_suf.length_le
          rcases le_total (g₁' ++ w).length (g₂' ++ w).length with hle | hle
          · exact hB.2.2 _ h1 _ h2 (isSuffix_of_isSuffix_len_le h1_suf h2_suf hle)
          · exact (hB.2.2 _ h2 _ h1 (isSuffix_of_isSuffix_len_le h2_suf h1_suf hle)).symm
        have hm_eq : m₁ = m₂ := by
          apply List.append_cancel_left (as := w)
          rw [hg₁'m, hg₂'m, heq]
        subst hm_eq
        have hcancel : g₁ ++ w ++ L₁'.flatten <:+ g₂ ++ w ++ L₂'.flatten := by
          obtain ⟨t, ht⟩ := hsuf
          have hstep : (t ++ g₁ ++ w ++ L₁'.flatten) ++ m₁ = (g₂ ++ w ++ L₂'.flatten) ++ m₁ := by
            simpa [List.append_assoc] using ht
          exact ⟨t, by simpa [List.append_assoc] using List.append_cancel_right hstep⟩
        have hlen_lt : L₁'.length < n := by rw [← hlen]; simp
        obtain ⟨hg_eq, hL_eq⟩ := ih L₁'.length hlen_lt rfl hL₁' hL₂' hg₁ hg₂ hcancel
        exact ⟨hg_eq, by simp [hL_eq]⟩

lemma isBifixCode_modifiedMove {A : Type*} {F B : Set (List A)}
    (hB : IsBifixCode B) {w : List A} (hw : IsProperInternal B w) :
    IsBifixCode (modifiedMove F B w) := by
  have hne : ∀ y ∈ modifiedMove F B w, y ≠ [] := by
    rintro y ⟨hy, _⟩
    rcases hy with (hyB | rfl) | ⟨_, g, hg, _, _, u, hu, rfl⟩
    · exact hB.1.1 y hyB
    · exact hw.1
    · intro h; simp [hw.1] at h
  have hadd_pref : ∀ {v : List A}, v ∈ addedWords F B w →
      ∃ g ∈ leftQ1 B w, g ++ w <+: v ∧ g ++ w ≠ v := by
    rintro v ⟨_, g, hg, m, _, u, hu, rfl⟩
    refine ⟨g, hg, ⟨m ++ u, by simp [List.append_assoc]⟩, ?_⟩
    intro heq
    have hlen := congrArg List.length heq
    have hup := List.length_pos_iff.mpr (rightQ_ne_nil hB hw hu.1)
    simp only [List.length_append] at hlen; omega
  have hadd_suf : ∀ {v : List A}, v ∈ addedWords F B w →
      ∃ u ∈ rightQ1 B w, w ++ u <:+ v ∧ w ++ u ≠ v := by
    rintro v ⟨_, g, hg, m, ⟨L, hL, rfl⟩, u, hu, rfl⟩
    obtain ⟨p, hp⟩ := w_mul_kleeneStar_ends_with_w hL
    refine ⟨u, hu, ⟨g ++ p, ?_⟩, ?_⟩
    · calc g ++ p ++ (w ++ u) = g ++ (p ++ w) ++ u := by simp [List.append_assoc]
        _ = g ++ (w ++ L.flatten) ++ u := by rw [hp]
        _ = g ++ w ++ L.flatten ++ u := by simp [List.append_assoc]
    · intro heq
      have := congrArg List.length heq
      have hgp := List.length_pos_iff.mpr (leftQ_ne_nil hB hw hg.1)
      simp at this; omega
  refine ⟨⟨hne, ?_⟩, ⟨hne, ?_⟩⟩
  · -- Prefix-free
    rintro x ⟨hx, hxnr⟩ y ⟨hy, hynr⟩ hpref
    rcases hx with (hxB | rfl) | hxA <;> rcases hy with (hyB | rfl) | hyA
    · exact hB.1.2 x hxB y hyB hpref
    · exfalso
      have hle_xy := hpref.length_le
      obtain ⟨u, huB, hwu, hne'⟩ := hw.2.1
      have hxu := hB.1.2 x hxB u huB (hpref.trans hwu)
      have hle_yu := hwu.length_le
      have hne_yu : y.length ≠ u.length := fun he => hne' (eq_of_isPrefix_len_eq hwu he)
      have hlen_xu := congrArg List.length hxu
      omega
    · exfalso
      obtain ⟨g, hg, hgw, hne'⟩ := hadd_pref hyA
      have h1 : x <+: g ++ w ∨ g ++ w <+: x := by
        rcases le_total x.length (g ++ w).length with hle | hle
        · exact Or.inl (List.prefix_of_prefix_length_le hpref hgw hle)
        · exact Or.inr (List.prefix_of_prefix_length_le hgw hpref hle)
      have heq : x = g ++ w := by
        rcases h1 with h | h
        · exact hB.1.2 x hxB (g ++ w) hg.1 h
        · exact (hB.1.2 (g ++ w) hg.1 x hxB h).symm
      exact hxnr (Or.inl ⟨g, hg.1, heq⟩)
    · exfalso; exact hynr (Or.inr (by
        obtain ⟨t, ht⟩ := hpref
        exact ⟨t, by change _ ++ t ∈ B; rwa [ht], ht.symm⟩))
    · rfl
    · exfalso
      obtain ⟨g, hg, hgw, _⟩ := hadd_pref hyA
      have hgp : 0 < g.length := List.length_pos_iff.mpr (leftQ_ne_nil hB hw hg.1)
      have hwp : x <+: g ++ x := by
        rcases le_total x.length (g ++ x).length with hle | hle
        · exact List.prefix_of_prefix_length_le hpref hgw hle
        · simp only [List.length_append] at hle; omega
      exact hg.2 (by
        obtain ⟨t, ht⟩ := hwp
        exact ⟨t, by change _ ++ t ∈ B; rw [ht]; exact hg.1, ht.symm⟩)
    · exfalso
      obtain ⟨g, hg, hgw, _⟩ := hadd_pref hxA
      exact hynr (Or.inl ⟨g, hg.1, (hB.1.2 (g ++ w) hg.1 y hyB (hgw.trans hpref)).symm⟩)
    · exfalso
      obtain ⟨g, hg, hgw, _⟩ := hadd_pref hxA
      have := hpref.length_le
      have := hgw.length_le
      have := List.length_pos_iff.mpr (leftQ_ne_nil hB hw hg.1)
      simp at *; omega
    · obtain ⟨_, g₁, hg₁, _, ⟨L₁, hL₁, rfl⟩, u₁, hu₁, rfl⟩ := hxA
      obtain ⟨_, g₂, hg₂, _, ⟨L₂, hL₂, rfl⟩, u₂, hu₂, rfl⟩ := hyA
      have hgw1 : g₁ ++ w <+: g₂ ++ w ++ L₂.flatten ++ u₂ :=
        List.IsPrefix.trans ⟨L₁.flatten ++ u₁, by simp [List.append_assoc]⟩ hpref
      have hgw2 : g₂ ++ w <+: g₂ ++ w ++ L₂.flatten ++ u₂ :=
        ⟨L₂.flatten ++ u₂, by simp [List.append_assoc]⟩
      have hgeq : g₁ ++ w = g₂ ++ w := by
        rcases le_total (g₁ ++ w).length (g₂ ++ w).length with hle | hle
        · exact hB.1.2 _ hg₁.1 _ hg₂.1 (List.prefix_of_prefix_length_le hgw1 hgw2 hle)
        · exact (hB.1.2 _ hg₂.1 _ hg₁.1 (List.prefix_of_prefix_length_le hgw2 hgw1 hle)).symm
      have hg_eq : g₁ = g₂ := List.append_cancel_right hgeq
      subst hg_eq
      obtain ⟨t, ht⟩ := hpref
      have hrest : w ++ L₁.flatten ++ u₁ <+: w ++ L₂.flatten ++ u₂ :=
        ⟨t, List.append_cancel_left (as := g₁) (by simpa [List.append_assoc] using ht)⟩
      obtain ⟨hL_eq, hu_eq⟩ := added_prefix_cmp_eq hB hL₁ hL₂ hu₁ hu₂ hrest
      subst hL_eq; subst hu_eq; rfl
  · -- Suffix-free (completely symmetric!)
    rintro x ⟨hx, hxnr⟩ y ⟨hy, hynr⟩ hsuf
    rcases hx with (hxB | rfl) | hxA <;> rcases hy with (hyB | rfl) | hyA
    · exact hB.2.2 x hxB y hyB hsuf
    · exfalso
      obtain ⟨v, hvB, hvw, hne'⟩ := hw.2.2
      have := hB.2.2 x hxB v hvB (hsuf.trans hvw)
      have := congrArg List.length this
      have := hvw.length_le
      have := hsuf.length_le
      have hne_l : x.length < v.length := by
        have : y.length ≠ v.length := fun he => hne' (eq_of_isSuffix_len_eq hvw he); omega
      omega
    · exfalso
      obtain ⟨u, hu, hwu, _⟩ := hadd_suf hyA
      have h1 : x <:+ w ++ u ∨ w ++ u <:+ x := by
        have hx_le := hsuf.length_le
        have hw_le := hwu.length_le
        rcases le_total x.length (w ++ u).length with hle | hle
        · exact Or.inl (isSuffix_of_isSuffix_len_le hsuf hwu hle)
        · exact Or.inr (isSuffix_of_isSuffix_len_le hwu hsuf hle)
      have heq : x = w ++ u := by
        rcases h1 with h | h
        · exact hB.2.2 x hxB (w ++ u) hu.1 h
        · exact (hB.2.2 (w ++ u) hu.1 x hxB h).symm
      exact hxnr (Or.inr ⟨u, hu.1, heq⟩)
    · exfalso
      obtain ⟨t, ht⟩ := hsuf
      exact hynr (Or.inl ⟨t, by change t ++ _ ∈ B; rwa [ht], ht.symm⟩)
    · rfl
    · exfalso
      obtain ⟨u, hu, hwu, _⟩ := hadd_suf hyA
      have hup : 0 < u.length := List.length_pos_iff.mpr (rightQ_ne_nil hB hw hu.1)
      have hw_le := hsuf.length_le
      have hwu_le := hwu.length_le
      have h_a := (isSuffix_iff_slice.mp hsuf).2
      have h_b := (isSuffix_iff_slice.mp hwu).2
      have hws : x <:+ x ++ u := isSuffix_of_isSuffix_len_le hsuf hwu (by simp)
      obtain ⟨t, ht⟩ := hws
      exact hu.2 ⟨t, by change t ++ _ ∈ B; rw [ht]; exact hu.1, ht.symm⟩
    · exfalso
      obtain ⟨u, hu, hwu, _⟩ := hadd_suf hxA
      exact hynr (Or.inr ⟨u, hu.1, (hB.2.2 (w ++ u) hu.1 y hyB (hwu.trans hsuf)).symm⟩)
    · exfalso
      obtain ⟨u, hu, hwu, _⟩ := hadd_suf hxA
      have := hsuf.length_le
      have := hwu.length_le
      have := List.length_pos_iff.mpr (rightQ_ne_nil hB hw hu.1)
      simp at *; omega
    · obtain ⟨_, g₁, hg₁, _, ⟨L₁, hL₁, rfl⟩, u₁, hu₁, rfl⟩ := hxA
      obtain ⟨_, g₂, hg₂, _, ⟨L₂, hL₂, rfl⟩, u₂, hu₂, rfl⟩ := hyA
      obtain ⟨p₁, hp₁⟩ := w_mul_kleeneStar_ends_with_w hL₁
      obtain ⟨p₂, hp₂⟩ := w_mul_kleeneStar_ends_with_w hL₂
      have hs1 : w ++ u₁ <:+ g₂ ++ w ++ L₂.flatten ++ u₂ :=
        List.IsSuffix.trans ⟨g₁ ++ p₁, by
          calc g₁ ++ p₁ ++ (w ++ u₁) = g₁ ++ (p₁ ++ w) ++ u₁ := by simp [List.append_assoc]
            _ = g₁ ++ (w ++ L₁.flatten) ++ u₁ := by rw [hp₁]
            _ = g₁ ++ w ++ L₁.flatten ++ u₁ := by simp [List.append_assoc]⟩ hsuf
      have hs2 : w ++ u₂ <:+ g₂ ++ w ++ L₂.flatten ++ u₂ :=
        ⟨g₂ ++ p₂, by
          calc g₂ ++ p₂ ++ (w ++ u₂) = g₂ ++ (p₂ ++ w) ++ u₂ := by simp [List.append_assoc]
            _ = g₂ ++ (w ++ L₂.flatten) ++ u₂ := by rw [hp₂]
            _ = g₂ ++ w ++ L₂.flatten ++ u₂ := by simp [List.append_assoc]⟩
      have hweq : w ++ u₁ = w ++ u₂ := by
        have hl1 := hs1.length_le; have hl2 := hs2.length_le
        rcases le_total (w ++ u₁).length (w ++ u₂).length with hle | hle
        · exact hB.2.2 _ hu₁.1 _ hu₂.1 (isSuffix_of_isSuffix_len_le hs1 hs2 hle)
        · exact (hB.2.2 _ hu₂.1 _ hu₁.1 (isSuffix_of_isSuffix_len_le hs2 hs1 hle)).symm
      have hu_eq : u₁ = u₂ := List.append_cancel_left hweq
      subst hu_eq
      obtain ⟨t, ht⟩ := hsuf
      have hrest : g₁ ++ w ++ L₁.flatten <:+ g₂ ++ w ++ L₂.flatten :=
        ⟨t, List.append_cancel_right (by simpa [List.append_assoc] using ht)⟩
      obtain ⟨hg_eq, hL_eq⟩ := added_suffix_cmp_eq hB hL₁ hL₂ hg₁ hg₂ hrest
      subst hg_eq; subst hL_eq; rfl

/-! ### Path decomposition and eq. (5) (`f_Y(v) + q(v) = f_B(v)`) -/

lemma pathLink_step_unique_right {A : Type*} {B : Set (List A)} (hB : IsBifixCode B)
    {v w : List A} {i i₁ i₂ : ℕ}
    (h1 : pathLink B v w i i₁) (h2 : pathLink B v w i i₂) : i₁ = i₂ := by
  obtain ⟨_, hi, hi₁, m₁, hm₁, heq₁⟩ := h1
  obtain ⟨_, _, hi₂, m₂, hm₂, heq₂⟩ := h2
  have hs1 : (i, i₁ + w.length) ∈ occSpans B v :=
    ⟨by omega, hi₁.1, by rw [heq₁]; exact rightQ0_subset_rightQ w hm₁⟩
  have hs2 : (i, i₂ + w.length) ∈ occSpans B v :=
    ⟨by omega, hi₂.1, by rw [heq₂]; exact rightQ0_subset_rightQ w hm₂⟩
  have := prefixCode_unique_at_start hB.1 hs1 hs2
  omega

lemma pathLink_step_unique_left {A : Type*} {B : Set (List A)} (hB : IsBifixCode B)
    {v w : List A} {i₁ i₂ j : ℕ}
    (h1 : pathLink B v w i₁ j) (h2 : pathLink B v w i₂ j) : i₁ = i₂ := by
  obtain ⟨_, hi₁, hj, m₁, hm₁, heq₁⟩ := h1
  obtain ⟨_, hi₂, _, m₂, hm₂, heq₂⟩ := h2
  have hs1 : (i₁, j + w.length) ∈ occSpans B v :=
    ⟨by omega, hj.1, by rw [heq₁]; exact rightQ0_subset_rightQ w hm₁⟩
  have hs2 : (i₂, j + w.length) ∈ occSpans B v :=
    ⟨by omega, hj.1, by rw [heq₂]; exact rightQ0_subset_rightQ w hm₂⟩
  exact suffixCode_unique_at_end hB.2 hs1 hs2

lemma not_link_and_leftFlank {A : Type*} {B : Set (List A)} (hB : IsBifixCode B)
    {v w : List A} {i₀ i : ℕ}
    (hlink : pathLink B v w i₀ i) (hlf : hasLeftFlank B v w i) : False := by
  obtain ⟨_, hi₀, hi, m, hm, hml⟩ := hlink
  obtain ⟨_, g, hg, hgi, hgl⟩ := hlf
  have hs1 : (i₀, i + w.length) ∈ occSpans B v :=
    ⟨by omega, hi.1, by rw [hml]; exact rightQ0_subset_rightQ w hm⟩
  have hs2 : (i - g.length, i + w.length) ∈ occSpans B v := by
    have hlen := congrArg List.length hgl; rw [slice_length v hi.1] at hlen
    have hne : g ≠ [] := fun h0 => hg.2 ⟨[], by change w ++ [] ∈ B; have h1 : g ++ w ∈ B := hg.1; rw [h0, List.nil_append] at h1; simpa using h1, by simp [h0]⟩
    have hgp := List.length_pos_iff.mpr hne
    exact ⟨by omega, hi.1, by rw [hgl]; exact hg.1⟩
  have hstart : i₀ = i - g.length := suffixCode_unique_at_end hB.2 hs1 hs2
  have hweq : g ++ w = w ++ m := by rw [← hgl, ← hstart, hml]
  exact hg.2 ⟨m, rightQ0_subset_rightQ w hm, hweq⟩

lemma not_link_and_rightFlank {A : Type*} {B : Set (List A)} (hB : IsBifixCode B)
    {v w : List A} {i i₁ : ℕ}
    (hlink : pathLink B v w i i₁) (hrf : hasRightFlank B v w i) : False := by
  obtain ⟨_, hi, hi₁, m, hm, hml⟩ := hlink
  obtain ⟨_, u, hu, hiu, hul⟩ := hrf
  have hs1 : (i, i₁ + w.length) ∈ occSpans B v :=
    ⟨by omega, hi₁.1, by rw [hml]; exact rightQ0_subset_rightQ w hm⟩
  have hs2 : (i, i + w.length + u.length) ∈ occSpans B v := by
    have hne : u ≠ [] := fun h0 => hu.2 ⟨[], by change [] ++ w ∈ B; have h1 : w ++ u ∈ B := hu.1; rw [h0, List.append_nil] at h1; simpa using h1, by simp [h0]⟩
    have hup := List.length_pos_iff.mpr hne
    exact ⟨by omega, hiu, by rw [hul]; exact hu.1⟩
  have hend : i₁ + w.length = i + w.length + u.length :=
    prefixCode_unique_at_start hB.1 hs1 hs2
  have hweq : w ++ u = w ++ m := by rw [← hul, ← hend, hml]
  exact hu.2 (List.append_cancel_left hweq ▸ hm)

lemma pathLink_slice_in_wD0Star' {A : Type*} {B : Set (List A)} {v w : List A}
    {s e : ℕ} (hpath : Relation.ReflTransGen (pathLink B v w) s e) (he : e ∈ pathVerts v w) :
    ∃ m ∈ kleeneStar (rightQ0 B w), slice v s (e + w.length) = w ++ m := by
  induction hpath with
  | refl =>
    exact ⟨[], kleeneStar_nil _, by rw [List.append_nil]; exact he.2⟩
  | @tail b c hsb hbc ih =>
    obtain ⟨m, hm, hsm⟩ := ih hbc.2.1
    obtain ⟨hlt, hb, hc, m', hm', hbm'⟩ := hbc
    obtain ⟨L, hL, rfl⟩ := hm
    have hle : s ≤ b := by
      have aux : ∀ {x y : ℕ}, Relation.ReflTransGen (pathLink B v w) x y → x ≤ y := by
        intro x y h; induction h with | refl => exact le_rfl | tail _ h' ih' => exact le_trans ih' h'.1.le
      exact aux hsb
    have hslice_eq : slice v s (c + w.length) = slice v s (b + w.length) ++ m' := by
      have hc_eq : slice v s (c + w.length) = slice v s b ++ slice v b (c + w.length) :=
        (slice_append_slice v hle (by omega)).symm
      have hb_eq : slice v s (b + w.length) = slice v s b ++ slice v b (b + w.length) :=
        (slice_append_slice v hle (by omega)).symm
      rw [hc_eq, hbm', hb_eq, hb.2, List.append_assoc]
    refine ⟨L.flatten ++ m', kleeneStar_append ⟨L, hL, rfl⟩ ⟨[m'], by simpa using hm', by simp⟩, ?_⟩
    rw [hslice_eq, hsm, List.append_assoc]

lemma wD0Star_gives_flankless_path {A : Type*} {B : Set (List A)}
    (hB : IsBifixCode B) {w : List A} (hw : IsProperInternal B w) :
    ∀ {L : List (List A)}, (∀ m ∈ L, m ∈ rightQ0 B w) →
      let v := w ++ L.flatten
      ∃ e : ℕ, e + w.length = v.length ∧ isFlanklessPath B v w (0, e) := by
  intro L
  induction L with
  | nil =>
    intro _
    refine ⟨0, by simp, ⟨by simp, by simp [slice_all]⟩, ⟨by simp, by simp [slice_all]⟩,
      Relation.ReflTransGen.refl, ?_, ?_, ?_, ?_⟩
    · intro i₀ hlink; exact absurd hlink.1 (by omega)
    · rintro ⟨_, g, hg, hgi, _⟩
      have := List.length_pos_iff.mpr (leftQ_ne_nil hB hw hg.1); omega
    · intro i₁ hlink
      have := hlink.1; have := hlink.2.2.1.1; simp at this; omega
    · rintro ⟨_, u, hu, hiu, _⟩
      have hup := List.length_pos_iff.mpr (rightQ_ne_nil hB hw hu.1); simp only [List.flatten_nil, List.append_nil] at hiu; omega
  | cons m ms ih =>
    intro hL
    have hm : m ∈ rightQ0 B w := hL m (by simp)
    have hms : ∀ x ∈ ms, x ∈ rightQ0 B w := fun x hx => hL x (by simp [hx])
    obtain ⟨g, _, hgm⟩ := rightQ0_eq_leftQ0 hm
    have hmpos : 0 < m.length := List.length_pos_iff.mpr (rightQ_ne_nil hB hw (rightQ0_subset_rightQ w hm))
    have hgpos : 0 < g.length := List.length_pos_iff.mpr (leftQ_ne_nil hB hw (by
      change g ++ w ∈ B; rw [← hgm]; exact rightQ0_subset_rightQ w hm))
    have hglen : g.length = m.length := by
      have := congrArg List.length hgm; simp [List.length_append] at this; omega
    obtain ⟨e', he'_len, hfp'⟩ := ih hms
    have hveq : w ++ (m :: ms).flatten = g ++ (w ++ ms.flatten) := by
      calc w ++ (m :: ms).flatten = (w ++ m) ++ ms.flatten := by simp [List.append_assoc]
        _ = (g ++ w) ++ ms.flatten := by rw [hgm]
        _ = g ++ (w ++ ms.flatten) := by simp [List.append_assoc]
    have hvlen : (w ++ (m :: ms).flatten).length = g.length + (w ++ ms.flatten).length := by
      rw [hveq, List.length_append]
    have h0v : 0 ∈ pathVerts (w ++ (m :: ms).flatten) w :=
      ⟨by simp, by rw [slice_zero]; simp⟩
    have hgv : g.length ∈ pathVerts (w ++ (m :: ms).flatten) w := by
      refine ⟨by rw [hvlen]; have := hfp'.1.1; omega, ?_⟩
      rw [hveq, slice, List.drop_left]
      simp
    have hstep : pathLink B (w ++ (m :: ms).flatten) w 0 g.length := by
      refine ⟨hgpos, h0v, hgv, m, hm, ?_⟩
      rw [slice_zero, hglen]
      have heq_w : w ++ (m :: ms).flatten = (w ++ m) ++ ms.flatten := by simp [List.append_assoc]
      have hlen_wm : (w ++ m).length = m.length + w.length := by simp [List.length_append]; omega
      rw [heq_w, List.take_left' hlen_wm]
    have hshift : ∀ a b : ℕ, slice (w ++ (m :: ms).flatten) (g.length + a) (g.length + b) =
        slice (w ++ ms.flatten) a b := by
      intro a b; rw [hveq, slice, slice, show g.length + a = g.length + a from rfl, ← List.drop_drop, List.drop_left]; congr 1; omega
    have hlift : ∀ {x y : ℕ}, Relation.ReflTransGen (pathLink B (w ++ ms.flatten) w) x y →
        Relation.ReflTransGen (pathLink B (w ++ (m :: ms).flatten) w) (g.length + x) (g.length + y) := by
      intro x y hr
      induction hr with
      | refl => exact Relation.ReflTransGen.refl
      | @tail b c _ hbc ih' =>
        refine ih'.tail ⟨by have := hbc.1; omega, ?_, ?_, ?_⟩
        · exact ⟨by rw [hvlen]; have := hbc.2.1.1; omega, by
            rw [show g.length + b + w.length = g.length + (b + w.length) by omega, hshift, hbc.2.1.2]⟩
        · exact ⟨by rw [hvlen]; have := hbc.2.2.1.1; omega, by
            rw [show g.length + c + w.length = g.length + (c + w.length) by omega, hshift, hbc.2.2.1.2]⟩
        · obtain ⟨m₀, hm₀, hm₀eq⟩ := hbc.2.2.2
          exact ⟨m₀, hm₀, by
            rw [show g.length + c + w.length = g.length + (c + w.length) by omega, hshift, hm₀eq]⟩
    have hpath : Relation.ReflTransGen (pathLink B (w ++ (m :: ms).flatten) w) 0 (g.length + e') :=
      (Relation.ReflTransGen.single hstep).trans (by simpa using hlift hfp'.2.2.1)
    have hev : g.length + e' ∈ pathVerts (w ++ (m :: ms).flatten) w :=
      ⟨by omega, by
        rw [show g.length + e' + w.length = g.length + (e' + w.length) by omega, hshift, hfp'.2.1.2]⟩
    refine ⟨g.length + e', by omega, h0v, hev, hpath, ?_, ?_, ?_, ?_⟩
    · intro i₀ hlink; exact absurd hlink.1 (by omega)
    · rintro ⟨_, g', hg', hgi, _⟩
      have := List.length_pos_iff.mpr (leftQ_ne_nil hB hw hg'.1); omega
    · intro i₁ hlink
      have := hlink.1; have := hlink.2.2.1.1; omega
    · rintro ⟨_, u', hu', hiu, _⟩
      have := List.length_pos_iff.mpr (rightQ_ne_nil hB hw hu'.1); omega

lemma flanklessCount_w_eq_one {A : Type*} {B : Set (List A)}
    (hB : IsBifixCode B) {w : List A} (hw : IsProperInternal B w) :
    flanklessCount B w w = 1 := by
  have heq : {p | isFlanklessPath B w w p} = {(0, 0)} := by
    ext ⟨s, e⟩
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq]
    constructor
    · intro h
      have hs0 : s = 0 := by have := h.1.1; omega
      have he0 : e = 0 := by have := h.2.1.1; omega
      exact ⟨hs0, he0⟩
    · rintro ⟨rfl, rfl⟩
      refine ⟨⟨by simp, by simp [slice_all]⟩, ⟨by simp, by simp [slice_all]⟩,
        Relation.ReflTransGen.refl, ?_, ?_, ?_, ?_⟩
      · intro i₀ hlink; exact absurd hlink.1 (by omega)
      · rintro ⟨_, g, hg, hgi, _⟩
        have := List.length_pos_iff.mpr (leftQ_ne_nil hB hw hg.1); omega
      · intro i₁ hlink; have := hlink.1; have := hlink.2.2.1.1; omega
      · rintro ⟨_, u, hu, hiu, _⟩
        have := List.length_pos_iff.mpr (rightQ_ne_nil hB hw hu.1); omega
  rw [flanklessCount, heq, Set.ncard_singleton]

lemma leftQ0_star_mul_w_eq_w_mul_rightQ0_star {A : Type*} {B : Set (List A)} (w : List A) :
    {v | ∃ g ∈ kleeneStar (leftQ0 B w), v = g ++ w} =
    {v | ∃ m ∈ kleeneStar (rightQ0 B w), v = w ++ m} := by
  ext v
  constructor
  · rintro ⟨_, ⟨L, hL, rfl⟩, rfl⟩
    induction L with
    | nil => exact ⟨[], kleeneStar_nil _, by simp⟩
    | cons g gs ih =>
      obtain ⟨m, hm, hgm⟩ := leftQ0_eq_rightQ0 (hL g (by simp))
      obtain ⟨m', hm', hgs⟩ := ih (fun x hx => hL x (by simp [hx]))
      refine ⟨m ++ m', kleeneStar_append ⟨[m], by simpa using hm, by simp⟩ hm', ?_⟩
      calc (g :: gs).flatten ++ w = g ++ (gs.flatten ++ w) := by simp [List.append_assoc]
        _ = g ++ (w ++ m') := by rw [hgs]
        _ = (g ++ w) ++ m' := by simp [List.append_assoc]
        _ = (w ++ m) ++ m' := by rw [hgm]
        _ = w ++ (m ++ m') := by simp [List.append_assoc]
  · rintro ⟨_, ⟨L, hL, rfl⟩, rfl⟩
    obtain ⟨p, hp⟩ := w_mul_kleeneStar_ends_with_w hL
    have : ∃ g ∈ kleeneStar (leftQ0 B w), w ++ L.flatten = g ++ w := by
      clear p hp
      induction L with
      | nil => exact ⟨[], kleeneStar_nil _, by simp⟩
      | cons m ms ih =>
        obtain ⟨g, hg, hgm⟩ := rightQ0_eq_leftQ0 (hL m (by simp))
        obtain ⟨g', hg', hms⟩ := ih (fun x hx => hL x (by simp [hx]))
        refine ⟨g ++ g', kleeneStar_append ⟨[g], by simpa using hg, by simp⟩ hg', ?_⟩
        calc w ++ (m :: ms).flatten = (w ++ m) ++ ms.flatten := by simp [List.append_assoc]
          _ = (g ++ w) ++ ms.flatten := by rw [hgm]
          _ = g ++ (w ++ ms.flatten) := by simp [List.append_assoc]
          _ = g ++ (g' ++ w) := by rw [hms]
          _ = (g ++ g') ++ w := by simp [List.append_assoc]
    exact this

lemma parseCount_modifiedMove_add_flankless {A : Type*} {F B : Set (List A)}
    (hF : IsFactorial F) (hB : IsBifixCode B) {w : List A} (hw : IsProperInternal B w)
    {v : List A} (hvF : v ∈ F) :
    parseCount (modifiedMove F B w) v + flanklessCount B v w = parseCount B v := by
  have hY : IsBifixCode (modifiedMove F B w) := isBifixCode_modifiedMove hB hw
  have hBadd := parseCount_add_occCount hB v
  have hYadd := parseCount_add_occCount hY v
  suffices hocc : occCount (modifiedMove F B w) v = occCount B v + flanklessCount B v w by omega
  classical
  have hw_pos : 0 < w.length := List.length_pos_iff.mpr hw.1
  have hw_not_B : w ∉ B := (fun hwB => let ⟨u, huB, hwu, hne'⟩ := hw.2.1; hne' (hB.1.2 w hwB u huB hwu))
  -- Retained B-spans (in `B \ removedWords B w`)
  let Ret : Set (ℕ × ℕ) := occSpans (B \ removedWords B w) v
  let WSp : Set (ℕ × ℕ) := occSpans {w} v
  let AddSp : Set (ℕ × ℕ) := occSpans (addedWords F B w) v
  let LSp : Set (ℕ × ℕ) := occSpans {x | ∃ g ∈ leftQ1 B w, x = g ++ w} v
  let MSp : Set (ℕ × ℕ) := occSpans {x | ∃ m ∈ rightQ0 B w, x = w ++ m} v
  let RSp : Set (ℕ × ℕ) := occSpans {x | ∃ u ∈ rightQ1 B w, x = w ++ u} v
  have hfin_Y := occSpans_finite (modifiedMove F B w) v
  have hfin_B := occSpans_finite B v
  have hfin_Ret : Ret.Finite := hfin_B.subset fun p ⟨h1, h2, h3⟩ => ⟨h1, h2, h3.1⟩
  have hfin_WSp : WSp.Finite := hfin_Y.subset fun p ⟨h1, h2, h3⟩ => by
    refine ⟨h1, h2, Or.inl (Or.inr h3), ?_⟩
    subst h3
    rintro (⟨g, hg, heq⟩ | ⟨u, hu, heq⟩)
    · have hgp := List.length_pos_iff.mpr (leftQ_ne_nil hB hw hg)
      have hlen := congrArg List.length heq; simp only [List.length_append] at hlen; omega
    · have hup := List.length_pos_iff.mpr (rightQ_ne_nil hB hw hu)
      have hlen := congrArg List.length heq; simp only [List.length_append] at hlen; omega
  have hfin_Add : AddSp.Finite := hfin_Y.subset fun p ⟨h1, h2, h3⟩ => by
    refine ⟨h1, h2, Or.inr h3, ?_⟩
    obtain ⟨_, g, hg1, _, ⟨L, hL, rfl⟩, u, hu1, heq⟩ := h3
    rintro (⟨g', hg', heq'⟩ | ⟨u', hu', heq'⟩)
    · obtain ⟨pre, hpre⟩ := w_mul_kleeneStar_ends_with_w hL
      have hs1 : w ++ u <:+ slice v p.1 p.2 := ⟨g ++ pre, by
        rw [heq]; calc g ++ pre ++ (w ++ u) = g ++ (pre ++ w) ++ u := by simp [List.append_assoc]
          _ = g ++ (w ++ L.flatten) ++ u := by rw [hpre]
          _ = g ++ w ++ L.flatten ++ u := by simp [List.append_assoc]⟩
      have hs2 : g' ++ w <:+ slice v p.1 p.2 := ⟨[], by simpa using heq'.symm⟩
      have hlen_u := List.length_pos_iff.mpr (rightQ_ne_nil hB hw hu1.1)
      have := hB.2.2 _ hg' _ hu1.1
      have hl1 := hs1.length_le; have hl2 := hs2.length_le
      rcases le_total (g' ++ w).length (w ++ u).length with hle | hle
      · have heq_w := hB.2.2 _ hg' _ hu1.1 (isSuffix_of_isSuffix_len_le hs2 hs1 hle)
        exact hu1.2 ⟨g', hg', heq_w.symm⟩
      · have heq_w := hB.2.2 _ hu1.1 _ hg' (isSuffix_of_isSuffix_len_le hs1 hs2 hle)
        exact hu1.2 ⟨g', hg', heq_w⟩
    · have hp1 : g ++ w <+: slice v p.1 p.2 := ⟨L.flatten ++ u, by rw [heq]; simp [List.append_assoc]⟩
      have hp2 : w ++ u' <+: slice v p.1 p.2 := ⟨[], by simpa using heq'.symm⟩
      rcases le_total (g ++ w).length (w ++ u').length with hle | hle
      · have heq_w := hB.1.2 _ hg1.1 _ hu' (List.prefix_of_prefix_length_le hp1 hp2 hle)
        exact hg1.2 ⟨u', hu', heq_w⟩
      · have heq_w := hB.1.2 _ hu' _ hg1.1 (List.prefix_of_prefix_length_le hp2 hp1 hle)
        exact hg1.2 ⟨u', hu', heq_w.symm⟩
  -- Helper: `g ∈ G₁` / `m ∈ D₀` / `u ∈ D₁` cannot be in `B \ removedWords B w`
  have hY_part : occSpans (modifiedMove F B w) v = Ret ∪ WSp ∪ AddSp := by
    ext p
    simp only [Set.mem_union, Ret, WSp, AddSp, occSpans, modifiedMove, Set.mem_ofPred_eq, Set.mem_sdiff,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨h1, h2, ((hB' | hw') | hA'), hnr⟩
      · exact Or.inl (Or.inl ⟨h1, h2, hB', hnr⟩)
      · exact Or.inl (Or.inr ⟨h1, h2, hw'⟩)
      · exact Or.inr ⟨h1, h2, hA'⟩
    · rintro ((⟨h1, h2, hB', hnr⟩ | ⟨h1, h2, hw'⟩) | ⟨h1, h2, hA'⟩)
      · exact ⟨h1, h2, Or.inl (Or.inl hB'), hnr⟩
      · refine ⟨h1, h2, Or.inl (Or.inr hw'), ?_⟩
        rw [hw']
        rintro (⟨g, hg, heq⟩ | ⟨u, hu, heq⟩)
        · have hgp := List.length_pos_iff.mpr (leftQ_ne_nil hB hw hg)
          have hlen := congrArg List.length heq; simp only [List.length_append] at hlen; omega
        · have hup := List.length_pos_iff.mpr (rightQ_ne_nil hB hw hu)
          have hlen := congrArg List.length heq; simp only [List.length_append] at hlen; omega
      · refine ⟨h1, h2, Or.inr hA', ?_⟩
        obtain ⟨_, g, hg1, _, ⟨L, hL, rfl⟩, u, hu1, heq⟩ := hA'
        rintro (⟨g', hg', heq'⟩ | ⟨u', hu', heq'⟩)
        · obtain ⟨pre, hpre⟩ := w_mul_kleeneStar_ends_with_w hL
          have hs1 : w ++ u <:+ slice v p.1 p.2 := ⟨g ++ pre, by
            rw [heq]; calc g ++ pre ++ (w ++ u) = g ++ (pre ++ w) ++ u := by simp [List.append_assoc]
              _ = g ++ (w ++ L.flatten) ++ u := by rw [hpre]
              _ = g ++ w ++ L.flatten ++ u := by simp [List.append_assoc]⟩
          have hs2 : g' ++ w <:+ slice v p.1 p.2 := ⟨[], by simpa using heq'.symm⟩
          rcases le_total (g' ++ w).length (w ++ u).length with hle | hle
          · exact hu1.2 ⟨g', hg', (hB.2.2 _ hg' _ hu1.1 (isSuffix_of_isSuffix_len_le hs2 hs1 hle)).symm⟩
          · exact hu1.2 ⟨g', hg', hB.2.2 _ hu1.1 _ hg' (isSuffix_of_isSuffix_len_le hs1 hs2 hle)⟩
        · have hp1 : g ++ w <+: slice v p.1 p.2 := ⟨L.flatten ++ u, by rw [heq]; simp [List.append_assoc]⟩
          have hp2 : w ++ u' <+: slice v p.1 p.2 := ⟨[], by simpa using heq'.symm⟩
          rcases le_total (g ++ w).length (w ++ u').length with hle | hle
          · exact hg1.2 ⟨u', hu', hB.1.2 _ hg1.1 _ hu' (List.prefix_of_prefix_length_le hp1 hp2 hle)⟩
          · exact hg1.2 ⟨u', hu', (hB.1.2 _ hu' _ hg1.1 (List.prefix_of_prefix_length_le hp2 hp1 hle)).symm⟩
  have hY_card : occCount (modifiedMove F B w) v = Ret.ncard + WSp.ncard + AddSp.ncard := by
    have hd1 : Disjoint Ret WSp := by
      rw [Set.disjoint_left]; rintro p h1 h2; exact hw_not_B (h2.2.2 ▸ h1.2.2.1)
    have hd2 : Disjoint (Ret ∪ WSp) AddSp := by
      rw [Set.disjoint_left]; rintro p (h1 | h2) ⟨_, _, _, g, hg1, _, ⟨L, hL, rfl⟩, u, hu1, heq⟩
      · have hp1 : g ++ w <+: slice v p.1 p.2 := ⟨L.flatten ++ u, by rw [heq]; simp [List.append_assoc]⟩
        have heq_w := hB.1.2 _ hg1.1 _ h1.2.2.1 hp1
        have hlen := congrArg List.length heq_w
        have hlu := List.length_pos_iff.mpr (rightQ_ne_nil hB hw hu1.1)
        have hlw : (g ++ w).length = (g ++ w ++ L.flatten ++ u).length := by rw [← heq]; exact hlen
        simp only [List.length_append] at hlw; omega
      · have h2' : slice v p.1 p.2 = w := h2.2.2
        have hlg := List.length_pos_iff.mpr (leftQ_ne_nil hB hw hg1.1)
        have hlu := List.length_pos_iff.mpr (rightQ_ne_nil hB hw hu1.1)
        have := congrArg List.length (h2'.symm.trans heq); simp [List.length_append] at this; omega
    rw [occCount, hY_part, Set.ncard_union_eq hd2 (hfin_Ret.union hfin_WSp) hfin_Add,
      Set.ncard_union_eq hd1 hfin_Ret hfin_WSp]
  have hB_part : occSpans B v = Ret ∪ LSp ∪ MSp ∪ RSp := by
    ext p
    simp only [Set.mem_union, Ret, LSp, MSp, RSp, occSpans, Set.mem_ofPred_eq, Set.mem_sdiff, removedWords]
    constructor
    · rintro ⟨h1, h2, hB'⟩
      by_cases hr : (∃ g ∈ leftQ B w, slice v p.1 p.2 = g ++ w) ∨ (∃ u ∈ rightQ B w, slice v p.1 p.2 = w ++ u)
      · rcases hr with ⟨g, hg, heq⟩ | ⟨u, hu, heq⟩
        · by_cases h0 : g ∈ leftQ0 B w
          · obtain ⟨m, hm, hgm⟩ := h0
            exact Or.inl (Or.inr ⟨h1, h2, m, ⟨g, hg, hgm.symm⟩, by rw [heq, hgm]⟩)
          · exact Or.inl (Or.inl (Or.inr ⟨h1, h2, g, ⟨hg, h0⟩, heq⟩))
        · by_cases h0 : u ∈ rightQ0 B w
          · exact Or.inl (Or.inr ⟨h1, h2, u, h0, heq⟩)
          · exact Or.inr ⟨h1, h2, u, ⟨hu, h0⟩, heq⟩
      · exact Or.inl (Or.inl (Or.inl ⟨h1, h2, hB', hr⟩))
    · rintro (((⟨h1, h2, hB', _⟩ | ⟨h1, h2, g, hg, heq⟩) | ⟨h1, h2, m, hm, heq⟩) | ⟨h1, h2, u, hu, heq⟩)
      · exact ⟨h1, h2, hB'⟩
      · exact ⟨h1, h2, heq ▸ hg.1⟩
      · exact ⟨h1, h2, heq ▸ rightQ0_subset_rightQ w hm⟩
      · exact ⟨h1, h2, heq ▸ hu.1⟩
  have hfin_LSp : LSp.Finite := hfin_B.subset fun p ⟨h1, h2, g, hg, heq⟩ => ⟨h1, h2, heq ▸ hg.1⟩
  have hfin_MSp : MSp.Finite := hfin_B.subset fun p ⟨h1, h2, m, hm, heq⟩ => ⟨h1, h2, heq ▸ rightQ0_subset_rightQ w hm⟩
  have hfin_RSp : RSp.Finite := hfin_B.subset fun p ⟨h1, h2, u, hu, heq⟩ => ⟨h1, h2, heq ▸ hu.1⟩
  have hB_card : occCount B v = Ret.ncard + LSp.ncard + MSp.ncard + RSp.ncard := by
    have hd_RL : Disjoint Ret LSp := by
      rw [Set.disjoint_left]; rintro p h1 ⟨_, _, g, hg, heq⟩
      exact h1.2.2.2 (Or.inl ⟨g, hg.1, heq⟩)
    have hd_M : Disjoint (Ret ∪ LSp) MSp := by
      rw [Set.disjoint_left]; rintro p (h1 | ⟨_, _, g, hg, heq₁⟩) ⟨_, _, m, hm, heq₂⟩
      · exact h1.2.2.2 (Or.inr ⟨m, rightQ0_subset_rightQ w hm, heq₂⟩)
      · exact hg.2 ⟨m, rightQ0_subset_rightQ w hm, heq₁.symm.trans heq₂⟩
    have hd_R : Disjoint (Ret ∪ LSp ∪ MSp) RSp := by
      rw [Set.disjoint_left]; rintro p ((h1 | ⟨_, _, g, hg, heq₁⟩) | ⟨_, _, m, hm, heq₁⟩) ⟨_, _, u, hu, heq₂⟩
      · exact h1.2.2.2 (Or.inr ⟨u, hu.1, heq₂⟩)
      · exact hg.2 ⟨u, hu.1, heq₁.symm.trans heq₂⟩
      · exact hu.2 (List.append_cancel_left (heq₂.symm.trans heq₁) ▸ hm)
    rw [occCount, hB_part, Set.ncard_union_eq hd_R ((hfin_Ret.union hfin_LSp).union hfin_MSp) hfin_RSp,
      Set.ncard_union_eq hd_M (hfin_Ret.union hfin_LSp) hfin_MSp,
      Set.ncard_union_eq hd_RL hfin_Ret hfin_LSp]
  -- Now relate `WSp`, `MSp`, `LSp`, `RSp`, `AddSp`, and `flankless` via maximal paths!
  let V := pathVerts v w
  let E : Set (ℕ × ℕ) := {p | pathLink B v w p.1 p.2}
  let Starts : Set ℕ := {s ∈ V | ∀ i₀, ¬ pathLink B v w i₀ s}
  let Ends : Set ℕ := {e ∈ V | ∀ i₁, ¬ pathLink B v w e i₁}
  let LF : Set ℕ := {i ∈ V | hasLeftFlank B v w i}
  let RF : Set ℕ := {i ∈ V | hasRightFlank B v w i}
  let MaxP : Set (ℕ × ℕ) :=
    {p | p.1 ∈ Starts ∧ p.2 ∈ Ends ∧ Relation.ReflTransGen (pathLink B v w) p.1 p.2}
  have hfin_V : V.Finite := (Finset.finite_toSet (Finset.Iic v.length)).subset fun i hi => by
    simp only [Finset.mem_coe, Finset.mem_Iic]; have := hi.1; omega
  have hfin_E : E.Finite := (Finset.finite_toSet (Finset.Iic v.length ×ˢ Finset.Iic v.length)).subset
    fun ⟨i, j⟩ hp => by
      simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_Iic]
      have := hp.2.1.1; have := hp.2.2.1.1; exact ⟨by omega, by omega⟩
  have hfin_Starts : Starts.Finite := hfin_V.subset fun _ h => h.1
  have hfin_Ends : Ends.Finite := hfin_V.subset fun _ h => h.1
  have hfin_LF : LF.Finite := hfin_V.subset fun _ h => h.1
  have hfin_RF : RF.Finite := hfin_V.subset fun _ h => h.1
  have hfin_MaxP : MaxP.Finite := (hfin_Starts.prod hfin_Ends).subset fun _ h => ⟨h.1, h.2.1⟩
  have hW_eq_V : WSp.ncard = V.ncard :=
    Set.ncard_congr (fun p _ => p.1)
      (fun ⟨i, j⟩ ⟨_, hj, heq⟩ => by
        have hlen := congrArg List.length heq; rw [slice_length v hj] at hlen
        have hj' : j = i + w.length := by omega
        subst hj'; exact ⟨hj, heq⟩)
      (fun ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ ⟨h1, hj1, heq1⟩ ⟨h2, hj2, heq2⟩ heq => by
        dsimp only at heq; subst heq
        have l1 := congrArg List.length heq1; have l2 := congrArg List.length heq2
        rw [slice_length v hj1] at l1; rw [slice_length v hj2] at l2
        exact Prod.ext rfl (by omega))
      (fun i ⟨hi, hsi⟩ => ⟨(i, i + w.length), ⟨by omega, hi, hsi⟩, rfl⟩)
  have hM_eq_E : MSp.ncard = E.ncard :=
    Set.ncard_congr (fun p _ => (p.1, p.2 - w.length))
      (fun ⟨i, j⟩ ⟨hij, hj, m, hm, heq⟩ => by
        have hm_save := hm
        obtain ⟨g, _, hgm⟩ := hm
        have hml : (w ++ m).length = j - i := by rw [← heq, slice_length v hj]
        have hmpos : 0 < m.length := List.length_pos_iff.mpr (rightQ_ne_nil hB hw (rightQ0_subset_rightQ w hm_save))
        have hwm : w.length + m.length = j - i := by simp [List.length_append] at hml; exact hml
        have h1 : i < j - w.length := by omega
        have hi_v : i ∈ V := ⟨by omega, by
          have htk := congrArg (List.take w.length) heq
          rw [List.take_left, slice, List.take_take, Nat.min_eq_left (by omega)] at htk
          simpa [slice, show i + w.length - i = w.length by omega] using htk⟩
        have hj_v : j - w.length ∈ V := ⟨by omega, by
          have hdp := congrArg (List.drop g.length) (heq.trans hgm)
          have hgl : g.length = m.length := by
            have := congrArg List.length hgm; simp [List.length_append] at this; omega
          rw [List.drop_left, slice, List.drop_take, List.drop_drop] at hdp
          simpa [slice, show i + g.length = j - w.length by omega,
            show j - i - g.length = w.length by omega] using hdp⟩
        refine ⟨h1, hi_v, hj_v, m, hm_save, ?_⟩
        simpa [show j - w.length + w.length = j by omega] using heq)
      (fun ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ ⟨_, hj1, m₁, hm₁, heq1⟩ ⟨_, hj2, m₂, hm₂, heq2⟩ heq => by
        simp only [Prod.mk.injEq] at heq
        have l1 := congrArg List.length heq1; rw [slice_length v hj1] at l1
        have l2 := congrArg List.length heq2; rw [slice_length v hj2] at l2
        simp [List.length_append] at l1 l2
        exact Prod.ext heq.1 (by omega))
      (fun ⟨i, i'⟩ ⟨hlt, hi, hi', m, hm, heq⟩ =>
        ⟨(i, i' + w.length), ⟨by omega, hi'.1, m, hm, heq⟩, by simp⟩)
  have hL_eq_LF : LSp.ncard = LF.ncard :=
    Set.ncard_congr (fun p _ => p.2 - w.length)
      (fun ⟨i, j⟩ ⟨hij, hj, g, hg, heq⟩ => by
        have hgl : g.length + w.length = j - i := by
          have := congrArg List.length heq; rw [slice_length v hj] at this; simp [List.length_append] at this; omega
        have hj_v : j - w.length ∈ V := ⟨by omega, by
          have := congrArg (List.drop g.length) heq
          rw [List.drop_left, slice, List.drop_take, List.drop_drop] at this
          simpa [slice, show i + g.length = j - w.length by omega,
            show j - i - g.length = j - w.length + w.length - (j - w.length) by omega] using this⟩
        exact ⟨hj_v, hj_v, g, hg, by omega, by
          simpa [show j - w.length - g.length = i by omega,
            show j - w.length + w.length = j by omega] using heq⟩)
      (fun ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ ⟨_, hj1, g₁, hg₁, heq1⟩ ⟨_, hj2, g₂, hg₂, heq2⟩ heq => by
        dsimp only at heq
        have l1 := congrArg List.length heq1; rw [slice_length v hj1] at l1
        have l2 := congrArg List.length heq2; rw [slice_length v hj2] at l2
        simp [List.length_append] at l1 l2
        have hjeq : j₁ = j₂ := by omega
        subst hjeq
        have hs1 : (i₁, j₁) ∈ occSpans B v := ⟨by omega, hj1, heq1 ▸ hg₁.1⟩
        have hs2 : (i₂, j₁) ∈ occSpans B v := ⟨by omega, hj1, heq2 ▸ hg₂.1⟩
        exact Prod.ext (suffixCode_unique_at_end hB.2 hs1 hs2) rfl)
      (fun i ⟨hi, _, g, hg, hgi, heq⟩ =>
        ⟨(i - g.length, i + w.length), ⟨by
          have := List.length_pos_iff.mpr (leftQ_ne_nil hB hw hg.1); omega, hi.1, g, hg, heq⟩, by omega⟩)
  have hR_eq_RF : RSp.ncard = RF.ncard :=
    Set.ncard_congr (fun p _ => p.1)
      (fun ⟨i, j⟩ ⟨hij, hj, u, hu, heq⟩ => by
        have hul : w.length + u.length = j - i := by
          have := congrArg List.length heq; rw [slice_length v hj] at this; simp [List.length_append] at this; omega
        have hi_v : i ∈ V := ⟨by omega, by
          have := congrArg (List.take w.length) heq
          rw [List.take_left, slice, List.take_take, Nat.min_eq_left (by omega)] at this
          simpa [slice] using this⟩
        exact ⟨hi_v, hi_v, u, hu, by omega, by simpa [show i + w.length + u.length = j by omega] using heq⟩)
      (fun ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ ⟨_, hj1, u₁, hu₁, heq1⟩ ⟨_, hj2, u₂, hu₂, heq2⟩ heq => by
        dsimp only at heq; subst heq
        have l1 := congrArg List.length heq1; rw [slice_length v hj1] at l1
        have l2 := congrArg List.length heq2; rw [slice_length v hj2] at l2
        simp [List.length_append] at l1 l2
        have hs1 : (i₁, j₁) ∈ occSpans B v := ⟨by omega, hj1, heq1 ▸ hu₁.1⟩
        have hs2 : (i₁, j₂) ∈ occSpans B v := ⟨by omega, hj2, heq2 ▸ hu₂.1⟩
        exact Prod.ext rfl (prefixCode_unique_at_start hB.1 hs1 hs2))
      (fun i ⟨hi, _, u, hu, hiu, heq⟩ =>
        ⟨(i, i + w.length + u.length), ⟨by
          have := List.length_pos_iff.mpr (rightQ_ne_nil hB hw hu.1); omega, hiu, u, hu, heq⟩, rfl⟩)
  -- `|V| = |Ends| + |E|`
  have hV_split : V.ncard = Ends.ncard + E.ncard := by
    let HasOut : Set ℕ := {i ∈ V | ∃ i₁, pathLink B v w i i₁}
    have hdisj : Disjoint Ends HasOut := by
      rw [Set.disjoint_left]; rintro i ⟨_, hno⟩ ⟨_, i₁, hlink⟩; exact hno i₁ hlink
    have hunion : Ends ∪ HasOut = V := by
      ext i; simp only [Set.mem_union, Ends, HasOut, Set.mem_ofPred_eq]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h; by_cases hx : ∃ i₁, pathLink B v w i i₁; exact Or.inr ⟨h, hx⟩; exact Or.inl ⟨h, fun i₁ h' => hx ⟨i₁, h'⟩⟩
    have hOut_eq_E : HasOut.ncard = E.ncard := by
      symm
      refine Set.ncard_congr (fun p _ => p.1)
        (fun ⟨i, j⟩ hp => ⟨hp.2.1, j, hp⟩)
        (fun ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h1 h2 heq => by
          dsimp only at heq; subst heq
          exact Prod.ext rfl (pathLink_step_unique_right hB h1 h2))
        (fun i ⟨_, j, hj⟩ => ⟨(i, j), hj, rfl⟩)
    rw [← hunion, Set.ncard_union_eq hdisj hfin_Ends (hfin_V.subset fun _ h => h.1), hOut_eq_E]
  -- Every `s ∈ Starts` reaches a unique `e ∈ Ends`, and vice versa!
  have hpath_le : ∀ {x y : ℕ}, Relation.ReflTransGen (pathLink B v w) x y → x ≤ y := by
    intro x y hr; induction hr with | refl => exact le_rfl | tail _ h ih => exact le_trans ih h.1.le
  have hreach_end : ∀ s ∈ V, ∃ e ∈ Ends, Relation.ReflTransGen (pathLink B v w) s e := by
    have haux : ∀ n s, v.length - s ≤ n → s ∈ V →
        ∃ e ∈ Ends, Relation.ReflTransGen (pathLink B v w) s e := by
      intro n
      induction n with
      | zero =>
        intro s hs hV
        exact ⟨s, ⟨hV, fun i₁ hlink => by have := hlink.1; have := hlink.2.2.1.1; omega⟩, .refl⟩
      | succ k ih =>
        intro s hs hV
        by_cases hx : ∃ i₁, pathLink B v w s i₁
        · obtain ⟨i₁, hlink⟩ := hx
          obtain ⟨e, he, hr⟩ := ih i₁ (by have := hlink.1; omega) hlink.2.2.1
          exact ⟨e, he, (Relation.ReflTransGen.single hlink).trans hr⟩
        · exact ⟨s, ⟨hV, fun i₁ hlink => hx ⟨i₁, hlink⟩⟩, .refl⟩
    exact fun s hs => haux (v.length - s) s le_rfl hs
  have hreach_start : ∀ e ∈ V, ∃ s ∈ Starts, Relation.ReflTransGen (pathLink B v w) s e := by
    have haux : ∀ n e, e ≤ n → e ∈ V →
        ∃ s ∈ Starts, Relation.ReflTransGen (pathLink B v w) s e := by
      intro n
      induction n with
      | zero =>
        intro e he hV
        exact ⟨e, ⟨hV, fun i₀ hlink => by have := hlink.1; omega⟩, .refl⟩
      | succ k ih =>
        intro e he hV
        by_cases hx : ∃ i₀, pathLink B v w i₀ e
        · obtain ⟨i₀, hlink⟩ := hx
          obtain ⟨s, hs, hr⟩ := ih i₀ (by have := hlink.1; omega) hlink.2.1
          exact ⟨s, hs, hr.tail hlink⟩
        · exact ⟨e, ⟨hV, fun i₀ hlink => hx ⟨i₀, hlink⟩⟩, .refl⟩
    exact fun e he => haux e e le_rfl he
  have huniq_end : ∀ {s e₁ e₂ : ℕ},
      Relation.ReflTransGen (pathLink B v w) s e₁ → e₁ ∈ Ends →
      Relation.ReflTransGen (pathLink B v w) s e₂ → e₂ ∈ Ends → e₁ = e₂ := by
    intro s e₁ e₂ h1 he₁ h2 he₂
    induction h1 using Relation.ReflTransGen.head_induction_on with
    | refl =>
      rcases Relation.ReflTransGen.cases_head h2 with rfl | ⟨_, hstep, _⟩
      · rfl
      · exact absurd hstep (he₁.2 _)
    | @head a b hstep _ ih =>
      rcases Relation.ReflTransGen.cases_head h2 with rfl | ⟨_, hstep', hrest'⟩
      · exact absurd hstep (he₂.2 _)
      ·
        have := pathLink_step_unique_right hB hstep hstep'; subst this
        exact ih hrest'
  have huniq_start : ∀ {s₁ s₂ e : ℕ},
      s₁ ∈ Starts → Relation.ReflTransGen (pathLink B v w) s₁ e →
      s₂ ∈ Starts → Relation.ReflTransGen (pathLink B v w) s₂ e → s₁ = s₂ := by
    intro s₁ s₂ e hs₁ h1 hs₂ h2
    induction h1 with
    | refl =>
      cases h2 with
      | refl => rfl
      | tail _ hstep => exact absurd hstep (hs₁.2 _)
    | @tail a b _ hstep ih =>
      cases h2 with
      | refl => exact absurd hstep (hs₂.2 _)
      | tail hrest' hstep' =>
        have := pathLink_step_unique_left hB hstep hstep'; subst this
        exact ih hrest'
  have hMaxP_eq_Ends : MaxP.ncard = Ends.ncard :=
    Set.ncard_congr (fun p _ => p.2)
      (fun p hp => hp.2.1)
      (fun ⟨s₁, e₁⟩ ⟨s₂, e₂⟩ h1 h2 heq => by
        dsimp only at heq; subst heq
        exact Prod.ext (huniq_start h1.1 h1.2.2 h2.1 h2.2.2) rfl)
      (fun e he => by
        obtain ⟨s, hs, hr⟩ := hreach_start e he.1
        exact ⟨(s, e), ⟨hs, he, hr⟩, rfl⟩)
  -- Partition `MaxP` into the 4 flank quadrants!
  let M_LR : Set (ℕ × ℕ) := {p ∈ MaxP | hasLeftFlank B v w p.1 ∧ hasRightFlank B v w p.2}
  let M_L : Set (ℕ × ℕ) := {p ∈ MaxP | hasLeftFlank B v w p.1}
  let M_R : Set (ℕ × ℕ) := {p ∈ MaxP | hasRightFlank B v w p.2}
  let M_NR : Set (ℕ × ℕ) := {p ∈ MaxP | ¬ hasRightFlank B v w p.2}
  let M_L_NR : Set (ℕ × ℕ) := {p ∈ MaxP | hasLeftFlank B v w p.1 ∧ ¬ hasRightFlank B v w p.2}
  let M_NL_R : Set (ℕ × ℕ) := {p ∈ MaxP | ¬ hasLeftFlank B v w p.1 ∧ hasRightFlank B v w p.2}
  let M_0 : Set (ℕ × ℕ) := {p | isFlanklessPath B v w p}
  have hML_card : M_L.ncard = LF.ncard :=
    Set.ncard_congr (fun p _ => p.1)
      (fun p hp => ⟨hp.1.1.1, hp.2⟩)
      (fun ⟨s₁, e₁⟩ ⟨s₂, e₂⟩ h1 h2 heq => by
        dsimp only at heq; subst heq
        exact Prod.ext rfl (huniq_end h1.1.2.2 h1.1.2.1 h2.1.2.2 h2.1.2.1))
      (fun s ⟨hsV, hlf⟩ => by
        obtain ⟨e, he, hr⟩ := hreach_end s hsV
        exact ⟨(s, e), ⟨⟨⟨hsV, fun i₀ hl => not_link_and_leftFlank hB hl hlf⟩, he, hr⟩, hlf⟩, rfl⟩)
  have hMR_card : M_R.ncard = RF.ncard :=
    Set.ncard_congr (fun p _ => p.2)
      (fun p hp => ⟨hp.1.2.1.1, hp.2⟩)
      (fun ⟨s₁, e₁⟩ ⟨s₂, e₂⟩ h1 h2 heq => by
        dsimp only at heq; subst heq
        exact Prod.ext (huniq_start h1.1.1 h1.1.2.2 h2.1.1 h2.1.2.2) rfl)
      (fun e ⟨heV, hrf⟩ => by
        obtain ⟨s, hs, hr⟩ := hreach_start e heV
        exact ⟨(s, e), ⟨⟨hs, ⟨heV, fun i₁ hl => not_link_and_rightFlank hB hl hrf⟩, hr⟩, hrf⟩, rfl⟩)
  have hM_split1 : MaxP.ncard = M_R.ncard + M_NR.ncard := by
    have hd : Disjoint M_R M_NR := by rw [Set.disjoint_left]; rintro p h1 h2; exact h2.2 h1.2
    have hu : M_R ∪ M_NR = MaxP := by
      ext p; simp only [Set.mem_union, M_R, M_NR, Set.mem_ofPred_eq]
      exact ⟨fun h => h.elim (·.1) (·.1), fun h => by by_cases hr : hasRightFlank B v w p.2; exact Or.inl ⟨h, hr⟩; exact Or.inr ⟨h, hr⟩⟩
    rw [← hu, Set.ncard_union_eq hd (hfin_MaxP.subset fun _ h => h.1) (hfin_MaxP.subset fun _ h => h.1)]
  have hML_split : M_L.ncard = M_LR.ncard + M_L_NR.ncard := by
    have hd : Disjoint M_LR M_L_NR := by rw [Set.disjoint_left]; rintro p h1 h2; exact h2.2.2 h1.2.2
    have hu : M_LR ∪ M_L_NR = M_L := by
      ext p; simp only [Set.mem_union, M_LR, M_L_NR, M_L, Set.mem_ofPred_eq]
      exact ⟨fun h => h.elim (fun x => ⟨x.1, x.2.1⟩) (fun x => ⟨x.1, x.2.1⟩),
        fun ⟨h1, h2⟩ => by by_cases hr : hasRightFlank B v w p.2; exact Or.inl ⟨h1, h2, hr⟩; exact Or.inr ⟨h1, h2, hr⟩⟩
    rw [← hu, Set.ncard_union_eq hd (hfin_MaxP.subset fun _ h => h.1) (hfin_MaxP.subset fun _ h => h.1)]
  have hMNR_split : M_NR.ncard = M_L_NR.ncard + M_0.ncard := by
    have hd : Disjoint M_L_NR M_0 := by rw [Set.disjoint_left]; rintro p h1 h2; exact h2.2.2.2.2.1 h1.2.1
    have hu : M_L_NR ∪ M_0 = M_NR := by
      ext p; simp only [Set.mem_union, M_L_NR, M_0, M_NR, MaxP, Starts, Ends, isFlanklessPath, Set.mem_ofPred_eq]
      constructor
      · rintro (⟨h, _, hnr⟩ | ⟨hs, he, hr, hns, hnl, hne, hnr⟩)
        · exact ⟨h, hnr⟩
        · exact ⟨⟨⟨hs, hns⟩, ⟨he, hne⟩, hr⟩, hnr⟩
      · rintro ⟨⟨⟨hs, hns⟩, ⟨he, hne⟩, hr⟩, hnr⟩
        by_cases hl : hasLeftFlank B v w p.1
        · exact Or.inl ⟨⟨⟨hs, hns⟩, ⟨he, hne⟩, hr⟩, hl, hnr⟩
        · exact Or.inr ⟨hs, he, hr, hns, hl, hne, hnr⟩
    rw [← hu, Set.ncard_union_eq hd (hfin_MaxP.subset fun _ h => h.1)
      (hfin_MaxP.subset fun p hp => ⟨⟨hp.1, hp.2.2.2.1⟩, ⟨hp.2.1, hp.2.2.2.2.2.1⟩, hp.2.2.1⟩)]
  -- Helper: lift a `wD0Star` path inside `v`
  have hlift_path : ∀ {L : List (List A)}, (∀ m ∈ L, m ∈ rightQ0 B w) →
      ∀ {s t : ℕ}, t = s + w.length + L.flatten.length → t ≤ v.length →
      slice v s t = w ++ L.flatten →
      ∃ e : ℕ, e + w.length = t ∧ e ∈ V ∧ Relation.ReflTransGen (pathLink B v w) s e := by
    intro L
    induction L with
    | nil =>
      intro _ s t ht htv hs
      have hst : t = s + w.length := by simp at ht; omega
      exact ⟨s, hst.symm, ⟨by omega, by simpa [hst] using hs⟩, .refl⟩
    | cons m ms ih =>
      intro hL s t ht htv hs
      have hm := hL m (by simp)
      have hm_save := hm
      obtain ⟨g, _, hgm⟩ := hm
      have hgl : g.length = m.length := by
        have := congrArg List.length hgm; simp [List.length_append] at this; omega
      have hlen_m : slice v s (s + w.length + m.length) = w ++ m := by
        have := congrArg (List.take (w.length + m.length)) hs
        rw [slice, List.take_take, Nat.min_eq_left (by simp [List.length_append] at ht; omega)] at this
        have hrhs : (w ++ (m :: ms).flatten).take (w.length + m.length) = w ++ m := by
          have : w ++ (m :: ms).flatten = (w ++ m) ++ ms.flatten := by simp [List.append_assoc]
          rw [this, List.take_left' (by simp [List.length_append])]
        rw [hrhs] at this
        simpa [slice, add_assoc] using this
      have hs_v : s ∈ V := ⟨by simp [List.length_append] at ht; omega, by
        have := congrArg (List.take w.length) hlen_m
        rw [List.take_left, slice, List.take_take, Nat.min_eq_left (by omega)] at this
        simpa [slice] using this⟩
      have hm_v : s + m.length ∈ V := ⟨by simp [List.length_append] at ht; omega, by
        have := congrArg (List.drop g.length) (hlen_m.trans hgm)
        rw [List.drop_left, slice, List.drop_take, List.drop_drop] at this
        simpa [slice, hgl, show s + w.length + m.length - s - m.length = w.length by omega,
          show s + m.length + w.length - (s + m.length) = w.length by omega] using this⟩
      have hstep : pathLink B v w s (s + m.length) :=
        ⟨by have := List.length_pos_iff.mpr (rightQ_ne_nil hB hw (rightQ0_subset_rightQ w hm_save)); omega,
          hs_v, hm_v, m, hm_save, by simpa [show s + m.length + w.length = s + w.length + m.length by omega] using hlen_m⟩
      have htail : slice v (s + m.length) t = w ++ ms.flatten := by
        have := congrArg (List.drop m.length) hs
        rw [slice, List.drop_take, List.drop_drop] at this
        have hrhs : (w ++ (m :: ms).flatten).drop m.length = w ++ ms.flatten := by
          calc (w ++ (m :: ms).flatten).drop m.length
              = ((w ++ m) ++ ms.flatten).drop m.length := by simp [List.append_assoc]
            _ = ((g ++ w) ++ ms.flatten).drop g.length := by rw [hgm, hgl]
            _ = (g ++ (w ++ ms.flatten)).drop g.length := by simp [List.append_assoc]
            _ = w ++ ms.flatten := List.drop_left
        rw [hrhs] at this
        simpa [slice, show t - s - m.length = t - (s + m.length) by omega] using this
      obtain ⟨e, he, heV, hrest⟩ := ih (fun x hx => hL x (by simp [hx]))
        (by simp [List.length_append] at ht ⊢; omega) htv htail
      exact ⟨e, he, heV, (Relation.ReflTransGen.single hstep).trans hrest⟩
  -- Bijection `AddSp ≃ M_LR`!
  have hAdd_eq_MLR : AddSp.ncard = M_LR.ncard := by
    have hspec_add : ∀ {a b : ℕ}, (a, b) ∈ AddSp →
        ∃ s e : ℕ, a < s ∧ s ≤ e ∧ e + w.length < b ∧
          ((s, e) ∈ M_LR) ∧
          slice v a (s + w.length) ∈ {x | ∃ g ∈ leftQ1 B w, x = g ++ w} ∧
          slice v e b ∈ {x | ∃ u ∈ rightQ1 B w, x = w ++ u} := by
      rintro a b ⟨hab, hbv, _, g, hg1, _, ⟨L, hL, rfl⟩, u, hu1, heq⟩
      have hlen_tot : g.length + w.length + L.flatten.length + u.length = b - a := by
        have h1 := congrArg List.length heq; rw [slice_length v hbv] at h1; simp only [List.length_append] at h1; omega
      have hgp : 0 < g.length := List.length_pos_iff.mpr (leftQ_ne_nil hB hw hg1.1)
      have hup : 0 < u.length := List.length_pos_iff.mpr (rightQ_ne_nil hB hw hu1.1)
      have hgw_sl : slice v a (a + g.length + w.length) = g ++ w := by
        have := congrArg (List.take (g.length + w.length)) heq
        rw [slice, List.take_take, Nat.min_eq_left (by omega)] at this
        have hrhs : (g ++ w ++ L.flatten ++ u).take (g.length + w.length) = g ++ w := by
          have : g ++ w ++ L.flatten ++ u = (g ++ w) ++ (L.flatten ++ u) := by simp [List.append_assoc]
          rw [this, List.take_left' (by simp [List.length_append])]
        rw [hrhs] at this
        simpa [slice, add_assoc] using this
      have hmid_sl : slice v (a + g.length) (a + g.length + w.length + L.flatten.length) = w ++ L.flatten := by
        have := congrArg (fun x => slice x g.length (g.length + w.length + L.flatten.length)) heq
        have hrhs : slice (g ++ w ++ L.flatten ++ u) g.length (g.length + w.length + L.flatten.length) = w ++ L.flatten := by
          have h := slice_of_append g (w ++ L.flatten) u
          rw [List.length_append] at h
          simpa [List.append_assoc, add_assoc] using h
        rw [hrhs, slice_slice v (by omega)] at this
        simpa [add_assoc] using this
      obtain ⟨e, he_eq, heV, hpath⟩ := hlift_path hL rfl (by omega) hmid_sl
      have hsV : a + g.length ∈ V := by
        have h1 : slice v (a + g.length) (a + g.length + w.length) = w := by
          have := congrArg (List.drop g.length) hgw_sl
          rw [List.drop_left, slice, List.drop_take, List.drop_drop] at this
          simpa [slice, show a + g.length + w.length - a - g.length = w.length by omega] using this
        exact ⟨by omega, h1⟩
      have hwu_sl : slice v e b = w ++ u := by
        have := congrArg (List.drop (g.length + L.flatten.length)) heq
        have hmem_s : w ++ L.flatten ∈ {x | ∃ g' ∈ kleeneStar (leftQ0 B w), x = g' ++ w} := by
          rw [leftQ0_star_mul_w_eq_w_mul_rightQ0_star]; exact ⟨L.flatten, ⟨L, hL, rfl⟩, rfl⟩
        obtain ⟨g', _, hg'⟩ := hmem_s
        have hgl_eq : g'.length = L.flatten.length := by
          have h1 := congrArg List.length hg'; simp only [List.length_append] at h1; omega
        have hrhs : (g ++ w ++ L.flatten ++ u).drop (g.length + L.flatten.length) = w ++ u := by
          calc (g ++ w ++ L.flatten ++ u).drop (g.length + L.flatten.length)
              = (g ++ (w ++ L.flatten) ++ u).drop (g.length + L.flatten.length) := by simp [List.append_assoc]
            _ = (g ++ (g' ++ w) ++ u).drop (g.length + L.flatten.length) := by rw [hg']
            _ = ((g ++ g') ++ (w ++ u)).drop (g ++ g').length := by
                  simp [List.append_assoc, List.length_append, hgl_eq]
            _ = w ++ u := List.drop_left
        rw [hrhs, slice, List.drop_take, List.drop_drop] at this
        have h1 : a + (g.length + L.flatten.length) = e := by omega
        have h2 : b - a - (g.length + L.flatten.length) = b - e := by omega
        rw [h1, h2] at this; exact this
      have hlf : hasLeftFlank B v w (a + g.length) :=
        ⟨hsV, g, hg1, by omega, by simpa [show a + g.length - g.length = a by omega] using hgw_sl⟩
      have hrf : hasRightFlank B v w e :=
        ⟨heV, u, hu1, by omega, by simpa [show e + w.length + u.length = b by omega] using hwu_sl⟩
      refine ⟨a + g.length, e, by omega, hpath_le hpath, by omega,
        ⟨⟨⟨hsV, fun i₀ hl => not_link_and_leftFlank hB hl hlf⟩,
          ⟨heV, fun i₁ hl => not_link_and_rightFlank hB hl hrf⟩, hpath⟩, hlf, hrf⟩,
        ⟨g, hg1, hgw_sl⟩, ⟨u, hu1, hwu_sl⟩⟩
    -- Inverse map: given `(s, e) ∈ M_LR`, recover unique `(a, b) ∈ AddSp`!
    have hMLR_to_add : ∀ {s e : ℕ}, (s, e) ∈ M_LR →
        ∃ a b : ℕ, (a, b) ∈ AddSp ∧
          a < s ∧ e + w.length < b ∧
          slice v a (s + w.length) ∈ {x | ∃ g ∈ leftQ1 B w, x = g ++ w} ∧
          slice v e b ∈ {x | ∃ u ∈ rightQ1 B w, x = w ++ u} := by
      rintro s e ⟨⟨hs, he, hpath⟩, ⟨_, g, hg1, hgs, hgw⟩, ⟨_, u, hu1, heu, hwu⟩⟩
      obtain ⟨m, hm, hmid⟩ := pathLink_slice_in_wD0Star' hpath he.1
      have hgl : 0 < g.length := List.length_pos_iff.mpr (leftQ_ne_nil hB hw hg1.1)
      have hul : 0 < u.length := List.length_pos_iff.mpr (rightQ_ne_nil hB hw hu1.1)
      have hfull : slice v (s - g.length) (e + w.length + u.length) = g ++ w ++ m ++ u := by
        have hs1 := slice_append_slice v (by omega : s - g.length ≤ s) (by have := hpath_le hpath; omega : s ≤ e + w.length)
        have hs2 := slice_append_slice v (by have := hpath_le hpath; omega : s - g.length ≤ e + w.length) (by omega : e + w.length ≤ e + w.length + u.length)
        have hgs' : slice v (s - g.length) s = g := by
          have h1 := congrArg (List.take g.length) hgw
          rw [List.take_left, slice, List.take_take, Nat.min_eq_left (by omega)] at h1
          rw [slice, show s - (s - g.length) = g.length by omega]; exact h1
        have hus' : slice v (e + w.length) (e + w.length + u.length) = u := by
          have := congrArg (List.drop w.length) hwu
          rw [List.drop_left, slice, List.drop_take, List.drop_drop] at this
          simpa [slice, show e + w.length + u.length - e - w.length = u.length by omega] using this
        rw [← hs2, ← hs1, hgs', hmid, hus']; simp [List.append_assoc]
      have hmemF : g ++ w ++ m ++ u ∈ F := by
        rw [← hfull]; exact hF hvF (slice_isInfix v (by have := hpath_le hpath; omega) heu)
      exact ⟨s - g.length, e + w.length + u.length,
        ⟨by have := hpath_le hpath; omega, heu, hfull.symm ▸ hmemF, g, hg1, m, hm, u, hu1, hfull⟩,
        by omega, by omega, ⟨g, hg1, by simpa [show s - g.length + g.length = s by omega] using hgw⟩,
        ⟨u, hu1, hwu⟩⟩
    refine Set.ncard_congr (fun p hp =>
        (Classical.choose (hspec_add hp), Classical.choose (Classical.choose_spec (hspec_add hp))))
      (fun p hp => (Classical.choose_spec (Classical.choose_spec (hspec_add hp))).2.2.2.1)
      (fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h1 h2 heq => by
        simp only [Prod.mk.injEq] at heq
        obtain ⟨has₁, hse₁, heb₁, _, ⟨g₁, hg₁, hgw₁⟩, ⟨u₁, hu₁, hwu₁⟩⟩ :=
          Classical.choose_spec (Classical.choose_spec (hspec_add h1))
        obtain ⟨has₂, hse₂, heb₂, _, ⟨g₂, hg₂, hgw₂⟩, ⟨u₂, hu₂, hwu₂⟩⟩ :=
          Classical.choose_spec (Classical.choose_spec (hspec_add h2))
        set s₁ := Classical.choose (hspec_add h1)
        set e₁ := Classical.choose (Classical.choose_spec (hspec_add h1))
        set s₂ := Classical.choose (hspec_add h2)
        set e₂ := Classical.choose (Classical.choose_spec (hspec_add h2))
        have hs_eq : s₁ = s₂ := heq.1
        have he_eq' : e₁ = e₂ := heq.2
        have hgw₂' : slice v a₂ (s₁ + w.length) = g₂ ++ w := by rwa [hs_eq]
        have hwu₂' : slice v e₁ b₂ = w ++ u₂ := by rwa [he_eq']
        have hse_s₁ : s₁ ≤ e₁ := hse₁
        have hs1 : (a₁, s₁ + w.length) ∈ occSpans B v :=
          ⟨by omega, by have := h1.2.1; omega, by dsimp only; rw [hgw₁]; exact hg₁.1⟩
        have hs2 : (a₂, s₁ + w.length) ∈ occSpans B v :=
          ⟨by omega, by have := h2.2.1; omega, by dsimp only; rw [hgw₂']; exact hg₂.1⟩
        have ha : a₁ = a₂ := suffixCode_unique_at_end hB.2 hs1 hs2
        have ht1 : (e₁, b₁) ∈ occSpans B v :=
          ⟨by omega, h1.2.1, by dsimp only; rw [hwu₁]; exact hu₁.1⟩
        have ht2 : (e₁, b₂) ∈ occSpans B v :=
          ⟨by omega, h2.2.1, by dsimp only; rw [hwu₂']; exact hu₂.1⟩
        have hb : b₁ = b₂ := prefixCode_unique_at_start hB.1 ht1 ht2
        exact Prod.ext ha hb)
      (fun ⟨s, e⟩ hse => by
        obtain ⟨a, b, hab, has, heb, ⟨g, hg, hgw⟩, ⟨u, hu, hwu⟩⟩ := hMLR_to_add hse
        refine ⟨(a, b), hab, ?_⟩
        obtain ⟨has', hse', heb', hm', ⟨g', hg', hgw'⟩, ⟨u', hu', hwu'⟩⟩ :=
          Classical.choose_spec (Classical.choose_spec (hspec_add hab))
        set s' := Classical.choose (hspec_add hab)
        set e' := Classical.choose (Classical.choose_spec (hspec_add hab))
        have hgs_eq : s = s' := by
          have hse_s : s ≤ e := hpath_le hse.1.2.2
          have hs1 : (a, s + w.length) ∈ occSpans B v := ⟨by omega, by have := hab.2.1; omega, by dsimp only; rw [hgw]; exact hg.1⟩
          have hs2 : (a, s' + w.length) ∈ occSpans B v := ⟨by omega, by have := hab.2.1; omega, by dsimp only; rw [hgw']; exact hg'.1⟩
          have := prefixCode_unique_at_start hB.1 hs1 hs2; omega
        have he_eq : e = e' := by
          have hs1 : (e, b) ∈ occSpans B v := ⟨by omega, hab.2.1, by rw [hwu]; exact hu.1⟩
          have hs2 : (e', b) ∈ occSpans B v := ⟨by omega, hab.2.1, by rw [hwu']; exact hu'.1⟩
          exact suffixCode_unique_at_end hB.2 hs1 hs2
        exact Prod.ext hgs_eq.symm he_eq.symm)
  rw [hY_card, hB_card, hW_eq_V, hM_eq_E, hL_eq_LF, hR_eq_RF, hAdd_eq_MLR,
    hV_split, ← hMaxP_eq_Ends, ← hML_card, ← hMR_card]
  change Ret.ncard + (MaxP.ncard + E.ncard) + M_LR.ncard =
    Ret.ncard + M_L.ncard + E.ncard + M_R.ncard + M_0.ncard
  omega

/-! ### Single-Move Theorem (§6.2) -/

private lemma hpath_le_aux {A : Type*} {B : Set (List A)} {v w : List A} {s e : ℕ}
    (h : Relation.ReflTransGen (pathLink B v w) s e) : s ≤ e := by
  induction h with | refl => exact le_rfl | tail _ h' ih => exact le_trans ih h'.1.le

theorem single_move_theorem_proved {A : Type*} [Fintype A] {F B : Set (List A)}
    (hF : IsRecurrentFactorial F) (hlet : HasLetter F)
    (hBfin : B.Finite) (hBmax : IsMaximalBifixIn F B)
    {d : ℕ} (hBdeg : HasDegree F B d)
    {w : List A} (hw : IsProperInternal B w) :
    let Y := modifiedMove F B w
    (Y.Finite ∧ IsMaximalBifixIn F Y ∧ HasDegree F Y d) ↔ (wD0StarIn F B w).Finite := by
  intro Y
  have hB : IsBifixCode B := hBmax.1.2
  have hY_bifix : IsBifixCode Y := isBifixCode_modifiedMove hB hw
  obtain ⟨LB, hLBpos, hLB⟩ := maxLen_pos_of_maximal_hasLetter hlet hBfin hBmax
  have hBcov : HasCoverageAt F B LB := hasCoverage_of_maximal hF hBmax hLB hLBpos
  obtain ⟨α, hα⟩ := exists_biInfFor hF hlet
  constructor
  · rintro ⟨hYfin, hYmax, hYdeg⟩
    by_contra hinf
    obtain ⟨LY, hLYpos, hLY⟩ := maxLen_pos_of_maximal_hasLetter hlet hYfin hYmax
    have hYcov : HasCoverageAt F Y LY := hasCoverage_of_maximal hF hYmax hLY hLYpos
    -- Infinite `wD0StarIn F B w` contains a word of length > LY!
    have hlong : ∃ v ∈ wD0StarIn F B w, LY ≤ v.length := by
      by_contra hbdd
      push Not at hbdd
      have hfin_sub : wD0StarIn F B w ⊆ {v : List A | v.length ≤ LY} := fun v hv => (hbdd v hv).le
      exact hinf ((fin_words_le LY).subset hfin_sub)
    obtain ⟨v, ⟨hvF, m, ⟨L, hL, rfl⟩, rfl⟩, hlen⟩ := hlong
    obtain ⟨e, _, hfp⟩ := wD0Star_gives_flankless_path hB hw hL
    have hq_pos : 0 < flanklessCount B (w ++ L.flatten) w := by
      have hfin_fp : {p | isFlanklessPath B (w ++ L.flatten) w p}.Finite :=
        (Finset.finite_toSet (Finset.Iic (w ++ L.flatten).length ×ˢ
          Finset.Iic (w ++ L.flatten).length)).subset fun ⟨s, t⟩ hp => by
            simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_Iic]
            have := hp.1.1; have := hp.2.1.1; exact ⟨by omega, by omega⟩
      exact (Set.ncard_pos hfin_fp).mpr ⟨(0, e), hfp⟩
    have hdiff := parseCount_modifiedMove_add_flankless hF.2.1 hB hw hvF
    have hBle := hBdeg.1 _ hvF
    have hYeq_d : parseCount Y (w ++ L.flatten) = d := by
      obtain ⟨a, b, hab, hbv⟩ := exists_biSlice_of_mem hα hvF
      have hlen_ab : (LY : ℤ) ≤ b - a := by
        have := congrArg List.length hbv; rw [biSlice_length] at this; omega
      have h1 := enclCount_add_parseCount_eq_degree hY_bifix hα hLY hYcov hYdeg hab
      have h2 := enclCount_eq_zero_of_long (α := α) hLY hlen_ab
      rw [hbv] at h1; omega
    have hYeq_d' : parseCount (modifiedMove F B w) (w ++ L.flatten) = d := hYeq_d
    omega
  · intro hstar_fin
    obtain ⟨K, hK⟩ := maxLen_exists hstar_fin
    have hYfin : Y.Finite := by
      have hsub : Y ⊆ {v : List A | v.length ≤ K + 2 * LB} := by
        rintro v ⟨hv, _⟩
        simp only [Set.mem_ofPred_eq]
        rcases hv with (hvB | rfl) | ⟨hvF, g, hg, m, hm, u, hu, rfl⟩
        · have := hLB v hvB; omega
        · obtain ⟨u, huB, hwu, _⟩ := hw.2.1
          have := hLB u huB; have := hwu.length_le; omega
        · have hwmF : w ++ m ∈ F := hF.2.1 hvF ⟨g, u, by simp [List.append_assoc]⟩
          have hwmK : (w ++ m).length ≤ K := hK _ ⟨hwmF, m, hm, rfl⟩
          have hgL : g.length ≤ LB := by
            have := hLB (g ++ w) hg.1; simp at this; omega
          have huL : u.length ≤ LB := by
            have := hLB (w ++ u) hu.1; simp at this; omega
          simp [List.length_append] at hwmK ⊢; omega
      exact (fin_words_le (K + 2 * LB)).subset hsub
    have hYF : Y ⊆ F := by
      rintro v ⟨hv, _⟩
      rcases hv with (hvB | rfl) | ⟨hvF, _⟩
      · exact hBmax.1.1 hvB
      · obtain ⟨u, huB, hwu, _⟩ := hw.2.1
        exact hF.2.1 (hBmax.1.1 huB) hwu.isInfix
      · exact hvF
    have hY_eq_B_of_long : ∀ v ∈ F, K + 2 * LB < v.length → parseCount Y v = parseCount B v := by
      intro v hvF hlong
      have hq0 : flanklessCount B v w = 0 := by
        have hemp : {p | isFlanklessPath B v w p} = ∅ := by
          ext ⟨s, e⟩
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          intro ⟨hs, he, hpath, hnoL_link, hnoL_flank, hnoR_link, hnoR_flank⟩
          obtain ⟨m, hm, hslice⟩ := pathLink_slice_in_wD0Star' hpath he
          have hspanF : w ++ m ∈ F := by
            rw [← hslice]
            exact hF.2.1 hvF (slice_isInfix v (by
              clear hnoL_link hnoL_flank hnoR_link hnoR_flank hslice hm
              exact le_trans (hpath_le_aux hpath) (Nat.le_add_right _ _)) he.1)
          have hspanK : (w ++ m).length ≤ K := hK _ ⟨hspanF, m, hm, rfl⟩
          have hse : e + w.length - s ≤ K := by
            have := congrArg List.length hslice
            rw [slice_length v he.1] at this; omega
          obtain ⟨a, b, hab, hbv⟩ := exists_biSlice_of_mem hα hvF
          have hlen_ab : (b - a).toNat = v.length := by rw [← biSlice_length α, hbv]
          -- Unique B-word ending at a + s + |w| must start < a!
          obtain ⟨h_l, h_lint, _⟩ := unique_interval_end_of_coverage hB hα hLB hBcov (a + s + w.length)
          have hh_lt_a : h_l < a := by
            by_contra hge; push Not at hge
            let i₀ := (h_l - a).toNat
            have hbi : biSlice α h_l (a + s + w.length) = slice v i₀ (s + w.length) := by
              rw [← hbv, biSlice_slice α (by have := hs.1; omega)]; congr 1 <;> omega
            have hgB : slice v i₀ (s + w.length) ∈ B := hbi ▸ h_lint.2
            have hs_eq : slice v s (s + w.length) = w := hs.2
            have hi₀_lt : i₀ < s := by
              have hlen_g := h_lint.1
              have hgt : w.length < (slice v i₀ (s + w.length)).length := by
                by_contra hle; push Not at hle
                have hsuf : slice v i₀ (s + w.length) <:+ w := by
                  conv_rhs => rw [← hs_eq]
                  have h1 : slice v i₀ (s + w.length) <:+ slice v 0 (s + w.length) := by
                    refine isSuffix_iff_slice.mpr ⟨by rw [slice_length v hs.1, slice_length v hs.1]; omega, ?_⟩
                    rw [slice_length v hs.1, slice_length v hs.1, slice, slice, List.drop_zero, List.drop_take]
                    simp [show s + w.length - (s + w.length - i₀) = i₀ by omega]
                  have h2 : slice v s (s + w.length) <:+ slice v 0 (s + w.length) := by
                    refine isSuffix_iff_slice.mpr ⟨by rw [slice_length v hs.1, slice_length v hs.1]; omega, ?_⟩
                    rw [slice_length v hs.1, slice_length v hs.1, slice, slice, List.drop_zero, List.drop_take]
                    simp
                  have hle' : (slice v i₀ (s + w.length)).length ≤ (slice v s (s + w.length)).length := by
                    rw [hs_eq]; exact hle
                  exact isSuffix_of_isSuffix_len_le h1 h2 hle'
                obtain ⟨u, huB, hwu, hwu_ne⟩ := hw.2.2
                have heq_u := hB.2.2 _ hgB _ huB (hsuf.trans hwu)
                exact hwu_ne (eq_of_isSuffix_len_eq hwu (le_antisymm hwu.length_le (by rw [← heq_u]; exact hle)))
              rw [slice_length v hs.1] at hgt; omega
            have hgw : slice v i₀ s ++ w ∈ B := by
              rw [← hs_eq, slice_append_slice v hi₀_lt.le (Nat.le_add_right s w.length)]; exact hgB
            by_cases h0 : slice v i₀ s ∈ leftQ0 B w
            · obtain ⟨m₀, hm₀, hm₀eq⟩ := leftQ0_eq_rightQ0 h0
              have hm₀_len : m₀.length = (slice v i₀ s).length := by
                have h1 := congrArg List.length hm₀eq; simp only [List.length_append] at h1; omega
              have hfull : slice v i₀ (s + w.length) = w ++ m₀ := by
                have h1 := slice_append_slice v hi₀_lt.le (Nat.le_add_right s w.length)
                rw [hs_eq] at h1; rw [← hm₀eq, ← h1]
              have hi₀_w_eq : slice v i₀ (i₀ + w.length) = w := by
                have htk := congrArg (List.take w.length) hfull
                rw [List.take_left, slice, List.take_take, Nat.min_eq_left (by omega)] at htk
                simpa [slice, show i₀ + w.length - i₀ = w.length by omega] using htk
              apply hnoL_link i₀
              exact ⟨hi₀_lt, ⟨by have := hs.1; omega, hi₀_w_eq⟩, hs, m₀, hm₀, hfull⟩
            · apply hnoL_flank
              have hs_len : s ≤ v.length := by have := hs.1; omega
              refine ⟨hs, slice v i₀ s, ⟨hgw, h0⟩, by rw [slice_length v hs_len]; omega, ?_⟩
              have hlen_i : s - (slice v i₀ s).length = i₀ := by rw [slice_length v hs_len]; omega
              rw [hlen_i]
              have h1 := slice_append_slice v hi₀_lt.le (Nat.le_add_right s w.length)
              rw [hs_eq] at h1; exact h1.symm
          have hs_lt_LB : s < LB := by
            have := isInterval_length_le hLB h_lint; omega
          -- Dually, unique B-word starting at a + e must end > b!
          obtain ⟨l_r, l_rint, _⟩ := unique_interval_start_of_coverage hB hα hLB hBcov (a + e)
          have hb_lt_l : b < l_r := by
            by_contra hle; push Not at hle
            let j₀ := (l_r - a).toNat
            have hj₀_le : j₀ ≤ v.length := by
              have hlen_v : (b - a).toNat = v.length := by rw [← biSlice_length α, hbv]
              have := l_rint.1; omega
            have hbi : biSlice α (a + e) l_r = slice v e j₀ := by
              have h_alr : a + (e : ℤ) < l_r := l_rint.1
              have he_le : e ≤ j₀ := by omega
              have hlen_v : (b - a).toNat = v.length := by rw [← biSlice_length α, hbv]
              rw [← hbv, biSlice_slice α (by omega)]; congr 1 ; omega
            have huB : slice v e j₀ ∈ B := hbi ▸ l_rint.2
            have he_eq : slice v e (e + w.length) = w := he.2
            have he_lt_j₀ : e + w.length < j₀ := by
              have hlen_u := l_rint.1
              have hgt : w.length < (slice v e j₀).length := by
                by_contra hle'; push Not at hle'
                have hlen_ej : (slice v e j₀).length = j₀ - e := slice_length v hj₀_le
                have hpref : slice v e j₀ <+: w := by
                  rw [← he_eq]
                  refine isPrefix_iff_slice.mpr ⟨by rw [he_eq]; exact hle', ?_⟩
                  have hmin : j₀ - e ≤ e + w.length - e := by
                    rw [hlen_ej] at hle'; omega
                  rw [hlen_ej, slice, slice, List.take_take, Nat.min_eq_left hmin]
                obtain ⟨u, huB', hwu, hwu_ne⟩ := hw.2.1
                have heq_u := hB.1.2 _ huB _ huB' (hpref.trans hwu)
                exact hwu_ne (eq_of_isPrefix_len_eq hwu (le_antisymm hwu.length_le (by rw [← heq_u]; exact hle')))
              rw [slice_length v hj₀_le] at hgt; omega
            have hwu : w ++ slice v (e + w.length) j₀ ∈ B := by
              have h1 := slice_append_slice v (Nat.le_add_right e w.length) he_lt_j₀.le
              rw [he_eq] at h1; rwa [h1]
            by_cases h0 : slice v (e + w.length) j₀ ∈ rightQ0 B w
            · apply hnoR_link (j₀ - w.length)
              have h0_save := h0
              have hj₀_len : j₀ - (e + w.length) = (slice v (e + w.length) j₀).length := by
                rw [slice_length v (by omega)]
              obtain ⟨g₀, _, hg₀eq⟩ := h0
              have hg₀_len : g₀.length = (slice v (e + w.length) j₀).length := by
                have := congrArg List.length hg₀eq; simp [List.length_append] at this; omega
              have hj₀_w : w.length ≤ j₀ - e := by omega
              refine ⟨by have := List.length_pos_iff.mpr (rightQ_ne_nil hB hw (rightQ0_subset_rightQ w h0_save)); omega,
                he, ⟨by omega, ?_⟩, slice v (e + w.length) j₀, h0_save, ?_⟩
              · have h1 := congrArg (List.drop g₀.length) hg₀eq
                rw [List.drop_left] at h1
                have hsa := slice_append_slice v (Nat.le_add_right e w.length) he_lt_j₀.le
                rw [he_eq] at hsa; rw [hsa] at h1
                rw [slice, List.drop_take, List.drop_drop] at h1
                have ha_e : e + g₀.length = j₀ - w.length := by omega
                have hb_e : j₀ - e - g₀.length = w.length := by omega
                rw [ha_e, hb_e] at h1
                simp only [slice, show j₀ - w.length + w.length - (j₀ - w.length) = w.length by omega]
                exact h1
              · rw [show j₀ - w.length + w.length = j₀ by omega]
                have h1 := slice_append_slice v (Nat.le_add_right e w.length) he_lt_j₀.le
                rw [he_eq] at h1; exact h1.symm
            · apply hnoR_flank
              refine ⟨he, slice v (e + w.length) j₀, ⟨hwu, h0⟩, by rw [slice_length v (by omega)]; omega, ?_⟩
              rw [show e + w.length + (slice v (e + w.length) j₀).length = j₀ by rw [slice_length v (by omega)]; omega]
              have h1 := slice_append_slice v (Nat.le_add_right e w.length) he_lt_j₀.le
              rw [he_eq] at h1; exact h1.symm
          have he_lt_LB : v.length - e < LB := by
            have := isInterval_length_le hLB l_rint; omega
          omega
        rw [flanklessCount, hemp, Set.ncard_empty]
      have hdiff : parseCount Y v + flanklessCount B v w = parseCount B v :=
        parseCount_modifiedMove_add_flankless hF.2.1 hB hw hvF
      omega
    have hYdeg : HasDegree F Y d := by
      constructor
      · intro v hvF
        have hdiff : parseCount Y v + flanklessCount B v w = parseCount B v :=
          parseCount_modifiedMove_add_flankless hF.2.1 hB hw hvF
        have hBle := hBdeg.1 v hvF
        omega
      · let M := max (K + 2 * LB + 1) LB
        have hvF : biSlice α 0 M ∈ F := biSlice_mem_of_isBiInfFor hα (by omega)
        have hvlen : (biSlice α 0 M).length = M := by rw [biSlice_length]; omega
        refine ⟨biSlice α 0 M, hvF, ?_⟩
        rw [hY_eq_B_of_long _ hvF (by omega)]
        have h1 := enclCount_add_parseCount_eq_degree hB hα hLB hBcov hBdeg (by omega : (0 : ℤ) ≤ M)
        have h2 := enclCount_eq_zero_of_long (α := α) hLB (by omega : (LB : ℤ) ≤ M - 0)
        omega
    have hLpos : 0 < K + 2 * LB + 1 := Nat.succ_pos _
    have hYL : ∀ y ∈ Y, y.length ≤ K + 2 * LB + 1 := by
      rintro y ⟨hy, _⟩
      rcases hy with (hyB | rfl) | ⟨hyF, g, hg, m, hm, u, hu, rfl⟩
      · have := hLB y hyB; omega
      · obtain ⟨u, huB, hwu, _⟩ := hw.2.1; have := hLB u huB; have := hwu.length_le; omega
      · have hwmF : w ++ m ∈ F := hF.2.1 hyF ⟨g, u, by simp [List.append_assoc]⟩
        have hwmK := hK _ ⟨hwmF, m, hm, rfl⟩
        have := hLB (g ++ w) hg.1; have := hLB (w ++ u) hu.1
        simp [List.length_append] at *; omega
    have hYcov : HasCoverageAt F Y (K + 2 * LB + 1) :=
      hasCoverage_of_finite_degree hF hY_bifix hYL hLpos hYdeg.1
    exact ⟨hYfin, maximal_of_hasCoverage hF ⟨hYF, hY_bifix⟩ hYcov, hYdeg⟩

/-! ### Draft 2: When is the degree bound an equality? (§6.3) -/



theorem uniformlyRecurrent_degree_preserved_iff {A : Type*} [Fintype A] {F B : Set (List A)}
    (hF : IsRecurrentFactorial F) (hUR : UniformlyRecurrent F) (hlet : HasLetter F)
    (hBfin : B.Finite) (hBmax : IsMaximalBifixIn F B)
    {d : ℕ} (hBdeg : HasDegree F B d)
    {w : List A} (hw : IsProperInternal B w)
    (_hG1 : (leftQ1 B w).Nonempty) (_hD1 : (rightQ1 B w).Nonempty) :
    let Y := modifiedMove F B w
    (Y.Finite ∧ IsMaximalBifixIn F Y ∧ HasDegree F Y d) ↔
      ¬ (F ⊆ facOf (kleeneStar (leftQ0 B w))) := by
  intro Y
  have hsmt := single_move_theorem_proved hF hlet hBfin hBmax hBdeg hw
  dsimp only at hsmt
  rw [hsmt]
  have hB : IsBifixCode B := hBmax.1.2
  have hstar_eq := leftQ0_star_mul_w_eq_w_mul_rightQ0_star (B := B) w
  rw [← not_not (a := (wD0StarIn F B w).Finite)]; refine not_congr ⟨?_, ?_⟩
  · -- Infinite `w D₀* ∩ F` implies `F ⊆ Fac(G₀*)`!
    intro hinf u huF
    obtain ⟨N, hN⟩ := hUR u huF
    have hlong : ∃ v ∈ wD0StarIn F B w, N + w.length ≤ v.length := by
      by_contra hbdd; push Not at hbdd
      exact hinf ((fin_words_le (N + w.length)).subset fun v hv => (hbdd v hv).le)
    obtain ⟨v, ⟨hvF, m, hm, rfl⟩, hlen⟩ := hlong
    have hmem : w ++ m ∈ {x | ∃ g ∈ kleeneStar (leftQ0 B w), x = g ++ w} := by
      rw [hstar_eq]; exact ⟨m, hm, rfl⟩
    obtain ⟨g, hg, hgw⟩ := hmem
    have hgF : g ∈ F := hF.2.1 (hgw ▸ hvF) ⟨[], w, by simp⟩
    have hglen : N ≤ g.length := by
      have := congrArg List.length hgw; simp at this hlen; omega
    exact ⟨g, hg, hN g hgF hglen⟩
  · -- `F ⊆ Fac(G₀*)` implies `w D₀* ∩ F` is infinite!
    intro hsub hfin
    obtain ⟨K, hK⟩ := maxLen_exists hfin
    obtain ⟨LB, _, hLB⟩ := maxLen_pos_of_maximal_hasLetter hlet hBfin hBmax
    obtain ⟨a₀, ha₀F⟩ := hlet
    -- Construct a word `v ∈ F` of length ≥ K + 2 * LB + w.length + 1!
    have hlong_v : ∀ n : ℕ, ∃ v ∈ F, n ≤ v.length := by
      intro n
      induction n with
      | zero => exact ⟨[], hF.2.1 ha₀F (by simp), Nat.zero_le _⟩
      | succ k ih =>
        obtain ⟨z, hzF, hzk⟩ := ih
        obtain ⟨t, htF⟩ := hF.2.2 hzF ha₀F
        exact ⟨z ++ t ++ [a₀], htF, by simp; omega⟩
    obtain ⟨v, hvF, hvlen⟩ := hlong_v (K + 2 * LB + w.length + 1)
    obtain ⟨_, ⟨L, hL, rfl⟩, p, s, hps⟩ := hsub hvF
    -- Every block in L has length ≤ LB!
    have hL_len : ∀ g ∈ L, g.length ≤ LB := fun g hg => by
      have := hLB (g ++ w) (leftQ0_subset_leftQ w (hL g hg))
      simp at this; omega
    -- Helper: prefix sums of block lengths in L
    let prefLen : ℕ → ℕ := fun k => (L.take k).flatten.length
    have hpref_zero : prefLen 0 = 0 := by simp [prefLen]
    have hpref_all : prefLen L.length = L.flatten.length := by dsimp only [prefLen]; rw [List.take_length]
    have hpref_step : ∀ k < L.length, prefLen (k + 1) ≤ prefLen k + LB := by
      intro k hk
      have h1 : L.take (k + 1) = L.take k ++ [L[k]'hk] := List.take_succ_eq_append_getElem hk
      simp only [prefLen, h1, List.flatten_append, List.flatten_singleton, List.length_append]
      exact Nat.add_le_add_left (hL_len _ (List.getElem_mem hk)) _
    have hpref_mono : ∀ {i j}, i ≤ j → prefLen i ≤ prefLen j := by
      intro i j hij
      induction hij with
      | refl => exact le_rfl
      | @step m _ ih =>
        by_cases hm : m < L.length
        · have h1 : L.take (m + 1) = L.take m ++ [L[m]'hm] := List.take_succ_eq_append_getElem hm
          have hst : prefLen m.succ = prefLen m + (L[m]'hm).length := by
            change (L.take (m + 1)).flatten.length = _
            simp only [prefLen, h1, List.flatten_append, List.flatten_singleton, List.length_append]
          omega
        · have : L.take (m + 1) = L.take m := by
            rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
          simp only [prefLen, this]; exact ih
    -- Pick first boundary `i` with `p.length ≤ prefLen i`
    have hI_ex : ∃ i ≤ L.length, p.length ≤ prefLen i :=
      ⟨L.length, le_rfl, by rw [hpref_all]; have := congrArg List.length hps; rw [List.length_append, List.length_append] at this; omega⟩
    let i := Nat.find hI_ex
    have ⟨hi_le, hpi⟩ := Nat.find_spec hI_ex
    have hpi_ub : prefLen i ≤ p.length + LB := by
      cases hi0 : i with
      | zero => rw [hpref_zero]; omega
      | succ i' =>
        have hlt : prefLen i' < p.length := by
          by_contra hge; push Not at hge
          exact Nat.find_min hI_ex (by omega : i' < i) ⟨by omega, hge⟩
        have hst := hpref_step i' (by omega)
        omega
    -- Pick minimal `j` with `p.length + v.length ≤ prefLen j + w.length`!
    have hJ_ex' : ∃ j ≤ L.length, p.length + v.length ≤ prefLen j + w.length :=
      ⟨L.length, le_rfl, by rw [hpref_all]; have := congrArg List.length hps; rw [List.length_append, List.length_append] at this; omega⟩
    let j := Nat.find hJ_ex'
    have ⟨hj_le, hpj⟩ := Nat.find_spec hJ_ex'
    -- Choose `j₀` so `prefLen j₀ + w.length ≤ p.length + v.length`!
    have hj₀_ex : ∃ j₀ ≤ L.length, p.length + v.length ≤ prefLen j₀ + w.length + LB ∧
        prefLen j₀ + w.length ≤ p.length + v.length := by
      cases hj0 : j with
      | zero =>
        exfalso; have hpj0 := hpj; change p.length + v.length ≤ prefLen j + w.length at hpj0
        rw [hj0, hpref_zero] at hpj0; omega
      | succ j' =>
        have hlt : prefLen j' + w.length < p.length + v.length := by
          by_contra hge; push Not at hge
          have hltj : j' < Nat.find hJ_ex' := by change j' < j; rw [hj0]; omega
          have hj_le' : j'.succ ≤ L.length := by change j ≤ L.length at hj_le; rwa [hj0] at hj_le
          exact Nat.find_min hJ_ex' hltj ⟨by omega, hge⟩
        have hj_le' : j'.succ ≤ L.length := by change j ≤ L.length at hj_le; rwa [hj0] at hj_le
        have hst := hpref_step j' (by omega)
        have hpj0 : p.length + v.length ≤ prefLen (j' + 1) + w.length := by
          change p.length + v.length ≤ prefLen j + w.length at hpj; rwa [hj0] at hpj
        exact ⟨j', by omega, by omega, hlt.le⟩
    obtain ⟨j₀, hj₀_le, hj₀_lb, hj₀_ub⟩ := hj₀_ex
    have hij : i ≤ j₀ := by
      by_contra hgt; push Not at hgt
      have := hpref_mono hgt.le; omega
    -- Intervening block `mid = (L.drop i).take (j₀ - i)` is in `G₀*` and has length > K!
    let mid := (L.drop i).take (j₀ - i)
    let tail := L.drop j₀
    have hL_split : L = L.take i ++ mid ++ tail := by
      have h1 : L = L.take i ++ L.drop i := (List.take_append_drop i L).symm
      have h2 : L.drop i = mid ++ (L.drop i).drop (j₀ - i) := (List.take_append_drop (j₀ - i) _).symm
      have h3 : (L.drop i).drop (j₀ - i) = tail := by
        rw [List.drop_drop]; congr 1; omega
      calc L = L.take i ++ L.drop i := h1
        _ = L.take i ++ (mid ++ tail) := by rw [h2, h3]
        _ = L.take i ++ mid ++ tail := by simp [List.append_assoc]
    have hmid_mem : ∀ g ∈ mid, g ∈ leftQ0 B w := fun g hg =>
      hL g (by rw [hL_split]; simp [hg])
    have htail_mem : ∀ g ∈ tail, g ∈ leftQ0 B w := fun g hg =>
      hL g (by rw [hL_split]; simp [hg])
    have hmid_len : mid.flatten.length = prefLen j₀ - prefLen i := by
      have : L.take j₀ = L.take i ++ mid := by
        have h1 : L.take j₀ = (L.take i ++ mid ++ tail).take j₀ := by rw [← hL_split]
        have hlen_im : (L.take i ++ mid).length = j₀ := by
          simp [mid, List.length_take, List.length_drop]; omega
        rw [h1, List.take_left' hlen_im]
      have hlen := congrArg (fun l => l.flatten.length) this
      simp only [prefLen, List.flatten_append, List.length_append] at hlen ⊢
      omega
    have hmid_gt_K : K < mid.flatten.length := by omega
    have htail_len : w.length ≤ tail.flatten.length := by
      have hlen_f := congrArg (fun l => l.flatten.length) hL_split
      simp only [List.flatten_append, List.length_append] at hlen_f
      have hps_len := congrArg List.length hps
      rw [List.length_append, List.length_append] at hps_len
      have hlen_f' : L.flatten.length = prefLen i + mid.flatten.length + tail.flatten.length := by
        simpa [prefLen] using hlen_f
      omega
    -- Any product of `G₀`-words of length ≥ |w| starts with `w`!
    have htail_pref : w <+: tail.flatten := by
      have hmem_t : tail.flatten ++ w ∈ {x | ∃ g ∈ kleeneStar (leftQ0 B w), x = g ++ w} :=
        ⟨tail.flatten, ⟨tail, htail_mem, rfl⟩, rfl⟩
      rw [hstar_eq] at hmem_t
      obtain ⟨m, _, hmw⟩ := hmem_t
      have hp1 : tail.flatten <+: w ++ m := ⟨w, hmw⟩
      have hp2 : w <+: w ++ m := ⟨m, rfl⟩
      exact List.prefix_of_prefix_length_le hp2 hp1 htail_len
    -- Therefore `mid.flatten ++ w` is a factor of `v` (hence in `F`) and in `G₀* w = w D₀*`!
    have hmw_inf : mid.flatten ++ w <:+: v := by
      have h1 : mid.flatten ++ w <:+: slice L.flatten (prefLen i) (prefLen j₀ + w.length) := by
        have hseq : slice L.flatten (prefLen i) (prefLen j₀ + w.length) = mid.flatten ++ w := by
          have hfl : L.flatten = (L.take i).flatten ++ mid.flatten ++ tail.flatten := by
            have := congrArg List.flatten hL_split
            simpa [List.flatten_append, List.append_assoc] using this
          obtain ⟨r, hr⟩ := htail_pref
          rw [hfl, ← hr]
          have : (L.take i).flatten ++ mid.flatten ++ (w ++ r) =
              (L.take i).flatten ++ (mid.flatten ++ w) ++ r := by simp [List.append_assoc]
          rw [this]
          have hpre_eq : prefLen j₀ + w.length = (L.take i).flatten.length + (mid.flatten ++ w).length := by
            rw [List.length_append]; change prefLen j₀ + w.length = prefLen i + (mid.flatten.length + w.length); omega
          rw [hpre_eq]
          exact slice_of_append (L.take i).flatten (mid.flatten ++ w) r
        rw [hseq]
      have hv_eq : slice L.flatten p.length (p.length + v.length) = v := by
        rw [← hps]; exact slice_of_append p v s
      rw [← hv_eq]
      exact h1.trans (by
        have hsub : slice L.flatten (prefLen i) (prefLen j₀ + w.length) =
            slice (slice L.flatten p.length (p.length + v.length))
              (prefLen i - p.length) (prefLen j₀ + w.length - p.length) := by
          have h_len_p : p.length ≤ prefLen i := hpi
          have h_len_j : prefLen j₀ + w.length ≤ p.length + v.length := hj₀_ub
          rw [slice_slice _ (by omega)]
          congr 1 <;> omega
        have hlen_lf : p.length + v.length ≤ L.flatten.length := by
          have := congrArg List.length hps; rw [List.length_append, List.length_append] at this; omega
        rw [hsub]
        exact slice_isInfix _ (by omega) (by rw [slice_length _ hlen_lf]; omega))
    have hmwF : mid.flatten ++ w ∈ F := hF.2.1 hvF hmw_inf
    have hmw_star : mid.flatten ++ w ∈ wD0StarIn F B w := by
      have hmem' : mid.flatten ++ w ∈ {x | ∃ g ∈ kleeneStar (leftQ0 B w), x = g ++ w} :=
        ⟨mid.flatten, ⟨mid, hmid_mem, rfl⟩, rfl⟩
      rw [hstar_eq] at hmem'
      exact ⟨hmwF, hmem'⟩
    have hK_bd := hK _ hmw_star
    rw [List.length_append] at hK_bd
    omega


/-! ### Containment along any valid move (§6.2) -/

lemma containment_of_validMove {A : Type*} [Fintype A] {F B : Set (List A)}
    (hF : IsRecurrentFactorial F) (hlet : HasLetter F)
    (hBfin : B.Finite) (hBmax : IsMaximalBifixIn F B)
    {d : ℕ} (hBdeg : HasDegree F B d)
    {w : List A} (hw : IsProperInternal B w)
    (hY : (modifiedMove F B w).Finite ∧ IsMaximalBifixIn F (modifiedMove F B w) ∧
      HasDegree F (modifiedMove F B w) d) :
    ∀ x ∈ B, ∃ y ∈ modifiedMove F B w, x <:+: y := by
  have hB : IsBifixCode B := hBmax.1.2
  have hstar_fin : (wD0StarIn F B w).Finite :=
    (single_move_theorem_proved hF hlet hBfin hBmax hBdeg hw).mp hY
  obtain ⟨K, hK⟩ := maxLen_exists hstar_fin
  obtain ⟨LB, hLBpos, hLB⟩ := maxLen_pos_of_maximal_hasLetter hlet hBfin hBmax
  have hBcov : HasCoverageAt F B LB := hasCoverage_of_maximal hF hBmax hLB hLBpos
  obtain ⟨α, hα⟩ := exists_biInfFor hF hlet
  have hw_pos : 0 < w.length := List.length_pos_iff.mpr hw.1
  have hstep_left : ∀ {i : ℤ}, biSlice α i (i + w.length) = w →
      (∃ g ∈ leftQ1 B w, biSlice α (i - g.length) (i + w.length) = g ++ w) ∨
      (∃ i₀ : ℤ, i₀ < i ∧ biSlice α i₀ (i₀ + w.length) = w ∧
        ∃ m ∈ rightQ0 B w, biSlice α i₀ (i + w.length) = w ++ m) := by
    intro i hi
    obtain ⟨h, hh, _⟩ := unique_interval_end_of_coverage hB hα hLB hBcov (i + w.length)
    have hhi : h < i := by
      by_contra hge; push Not at hge
      have hlen_g : (biSlice α h (i + w.length)).length ≤ w.length := by
        have := hh.1; rw [biSlice_length]; omega
      have hsuf : biSlice α h (i + w.length) <:+ w := by
        have := biSlice_suffix α hge hh.1.le; rwa [hi] at this
      obtain ⟨u, huB, hwu, hne⟩ := hw.2.2
      have heq := hB.2.2 _ hh.2 _ huB (hsuf.trans hwu)
      exact hne (eq_of_isSuffix_len_eq hwu (le_antisymm hwu.length_le (by rw [← heq]; exact hlen_g)))
    let g := biSlice α h i
    have hgw : g ++ w ∈ B := by rw [← hi, biSlice_append α hhi.le (by omega)]; exact hh.2
    by_cases h0 : g ∈ leftQ0 B w
    · obtain ⟨m, hm, hgm⟩ := h0
      have hml : m.length = g.length := by
        have := congrArg List.length hgm; simp [List.length_append] at this; omega
      have hslice_w : biSlice α h (h + w.length) = w := by
        have h1 := congrArg (List.take w.length) hgm
        have h2 := biSlice_append α hhi.le (by omega : i ≤ i + w.length)
        rw [hi] at h2
        rw [List.take_left, h2, biSlice_take α (by omega)] at h1
        exact h1
      exact Or.inr ⟨h, hhi, hslice_w, m, ⟨g, hgw, hgm.symm⟩, by
        have h2 := biSlice_append α hhi.le (by omega : i ≤ i + w.length)
        rw [hi] at h2; rw [← h2, hgm]⟩
    · exact Or.inl ⟨g, ⟨hgw, h0⟩, by
        have hgl : g.length = (i - h).toNat := biSlice_length α
        rw [show i - (g.length : ℤ) = h by omega]
        have h2 := biSlice_append α hhi.le (by omega : i ≤ i + w.length)
        rw [hi] at h2; exact h2.symm⟩
  have hstep_right : ∀ {i : ℤ}, biSlice α i (i + w.length) = w →
      (∃ u ∈ rightQ1 B w, biSlice α i (i + w.length + u.length) = w ++ u) ∨
      (∃ i₁ : ℤ, i < i₁ ∧ biSlice α i₁ (i₁ + w.length) = w ∧
        ∃ m ∈ rightQ0 B w, biSlice α i (i₁ + w.length) = w ++ m) := by
    intro i hi
    obtain ⟨l, hl, _⟩ := unique_interval_start_of_coverage hB hα hLB hBcov i
    have hlt_l : i + w.length < l := by
      by_contra hle; push Not at hle
      have hlen_u : (biSlice α i l).length ≤ w.length := by rw [biSlice_length]; omega
      have hpref : biSlice α i l <+: w := by
        have := biSlice_prefix α hl.1.le hle; rwa [hi] at this
      obtain ⟨u, huB, hwu, hne⟩ := hw.2.1
      have heq := hB.1.2 _ hl.2 _ huB (hpref.trans hwu)
      exact hne (eq_of_isPrefix_len_eq hwu (le_antisymm hwu.length_le (by rw [← heq]; exact hlen_u)))
    let u := biSlice α (i + w.length) l
    have hwu : w ++ u ∈ B := by rw [← hi, biSlice_append α (by omega) hlt_l.le]; exact hl.2
    by_cases h0 : u ∈ rightQ0 B w
    · have h0_save := h0
      obtain ⟨g, _, hgm⟩ := h0
      have hgl : g.length = u.length := by
        have := congrArg List.length hgm; simp [List.length_append] at this; omega
      have hslice_w : biSlice α (l - w.length) (l - w.length + w.length) = w := by
        have h1 := congrArg (List.drop g.length) hgm
        have h2 := biSlice_append α (by omega : i ≤ i + w.length) hlt_l.le
        rw [hi] at h2
        have hle_d : i + (g.length : ℤ) ≤ l := by
          have hu_l : u.length = (l - (i + w.length)).toNat := biSlice_length α
          omega
        rw [List.drop_left, h2, biSlice_drop α hle_d] at h1
        have hgl_u : g.length = u.length := hgl
        have ha : i + (g.length : ℤ) = l - w.length := by
          have hu_l : u.length = (l - (i + w.length)).toNat := biSlice_length α
          have hl_ge : i + (w.length : ℤ) ≤ l := hlt_l.le
          omega
        rwa [show l - w.length + w.length = l by omega, ← ha]
      exact Or.inr ⟨l - w.length, by
          have hpos := List.length_pos_iff.mpr (rightQ_ne_nil hB hw (rightQ0_subset_rightQ w h0_save))
          have hu_l : u.length = (l - (i + w.length)).toNat := biSlice_length α
          omega,
        hslice_w, u, h0_save, by
          rw [show l - w.length + w.length = l by omega]
          have h2 := biSlice_append α (by omega : i ≤ i + w.length) hlt_l.le
          rw [hi] at h2; exact h2.symm⟩
    · exact Or.inl ⟨u, ⟨hwu, h0⟩, by
        have hul : u.length = (l - (i + w.length)).toNat := biSlice_length α
        rw [show i + w.length + (u.length : ℤ) = l by omega, ← hi, biSlice_append α (by omega) hlt_l.le]⟩
  have hext_L : ∀ (n : ℕ) (i : ℤ) (m : List A),
      biSlice α i (i + w.length + m.length) = w ++ m → m ∈ kleeneStar (rightQ0 B w) →
      K + 1 - (w ++ m).length ≤ n →
      ∃ (a : ℤ) (g : List A) (m' : List A),
        a < i ∧ (∀ g₀ ∈ leftQ B w, biSlice α (i - g₀.length) (i + w.length) = g₀ ++ w → a ≤ i - g₀.length) ∧
        g ∈ leftQ1 B w ∧ m' ∈ kleeneStar (rightQ0 B w) ∧
        biSlice α a (i + w.length + m.length) = g ++ w ++ m' := by
    intro n
    induction n with
    | zero =>
      intro i m hsm hm hbd
      have hmemF : w ++ m ∈ F := by
        have h := biSlice_mem_of_isBiInfFor hα (h := i) (l := i + (w ++ m).length) (by omega)
        rwa [show i + ((w ++ m).length : ℤ) = i + w.length + m.length by simp [List.length_append]; omega, hsm] at h
      have := hK _ ⟨hmemF, m, hm, rfl⟩; omega
    | succ k ih =>
      intro i m hsm hm hbd
      have hi_w : biSlice α i (i + w.length) = w := by
        have := congrArg (List.take w.length) hsm
        rw [List.take_left, biSlice_take α (by omega)] at this; exact this
      rcases hstep_left hi_w with ⟨g, hg1, hgw⟩ | ⟨i₀, hlt, hi₀_w, m₀, hm₀, hwm₀⟩
      · refine ⟨i - g.length, g, m, by have := List.length_pos_iff.mpr (leftQ_ne_nil hB hw hg1.1); omega,
          fun g₀ hg₀ hgw₀ => by
            have hgl : g.length = (i - (i - g.length)).toNat := by omega
            have h1 : biSlice α (i - g.length) (i + w.length) ∈ B := hgw ▸ hg1.1
            have h2 : biSlice α (i - g₀.length) (i + w.length) ∈ B := hgw₀ ▸ hg₀
            have heq := isInterval_unique_start hB.2 ⟨by have := List.length_pos_iff.mpr (leftQ_ne_nil hB hw hg1.1); omega, h1⟩
              ⟨by have := List.length_pos_iff.mpr (leftQ_ne_nil hB hw hg₀); omega, h2⟩
            exact le_of_eq heq,
          hg1, hm, ?_⟩
        rw [← biSlice_append α (by omega : i - g.length ≤ i) (by omega : i ≤ i + w.length + m.length)]
        have hgs : biSlice α (i - g.length) i = g := by
          have := congrArg (List.take g.length) hgw
          rw [List.take_left, biSlice_take α (by omega)] at this; convert this using 2; omega
        rw [hgs, hsm, List.append_assoc]
      · have hm₀_save := hm₀
        have hpos : 0 < m₀.length := List.length_pos_iff.mpr (rightQ_ne_nil hB hw (rightQ0_subset_rightQ w hm₀_save))
        have hml : i + w.length - i₀ = (w ++ m₀).length := by
          have := congrArg List.length hwm₀; rw [biSlice_length] at this; omega
        have hsm' : biSlice α i₀ (i₀ + w.length + (m₀ ++ m).length) = w ++ (m₀ ++ m) := by
          rw [show i₀ + w.length + (m₀ ++ m).length = i + w.length + m.length by simp [List.length_append] at hml ⊢; omega,
            ← biSlice_append α hlt.le (by omega : i ≤ i + w.length + m.length), hsm]
          have hs_p : biSlice α i₀ i ++ w = w ++ m₀ := by
            have h1 := biSlice_append α hlt.le (by omega : i ≤ i + w.length)
            rw [hi_w, hwm₀] at h1; exact h1
          calc biSlice α i₀ i ++ (w ++ m) = (biSlice α i₀ i ++ w) ++ m := by simp [List.append_assoc]
            _ = (w ++ m₀) ++ m := by rw [hs_p]
            _ = w ++ (m₀ ++ m) := by simp [List.append_assoc]
        have hm' : m₀ ++ m ∈ kleeneStar (rightQ0 B w) :=
          kleeneStar_append ⟨[m₀], by simpa using hm₀, by simp⟩ hm
        obtain ⟨a, g, m', hlt', _, hg1, hm'', heq⟩ := ih i₀ (m₀ ++ m) hsm' hm' (by
          simp [List.length_append] at hbd ⊢; omega)
        refine ⟨a, g, m', lt_trans hlt' hlt, fun g₀ hg₀ hgw₀ => ?_, hg1, hm'', ?_⟩
        ·
          have h1 : biSlice α i₀ (i + w.length) ∈ B := hwm₀ ▸ rightQ0_subset_rightQ w hm₀_save
          have h2 : biSlice α (i - g₀.length) (i + w.length) ∈ B := hgw₀ ▸ hg₀
          have heq_s := isInterval_unique_start hB.2 ⟨by omega, h1⟩
            ⟨by have := List.length_pos_iff.mpr (leftQ_ne_nil hB hw hg₀); omega, h2⟩
          omega
        · rwa [show i₀ + w.length + (m₀ ++ m).length = i + w.length + m.length by
            simp [List.length_append] at hml ⊢; omega] at heq
  have hext_R : ∀ (n : ℕ) (a i : ℤ) (g m : List A),
      a ≤ i → biSlice α a (i + w.length + m.length) = g ++ w ++ m →
      g ∈ leftQ1 B w → m ∈ kleeneStar (rightQ0 B w) →
      K + 1 - (w ++ m).length ≤ n →
      ∃ (b : ℤ) (m' : List A) (u : List A),
        i + w.length + m.length < b ∧
        (∀ u₀ ∈ rightQ B w, biSlice α (i + m.length) (i + m.length + w.length + u₀.length) = w ++ u₀ →
          i + m.length + w.length + u₀.length ≤ b) ∧
        m' ∈ kleeneStar (rightQ0 B w) ∧ u ∈ rightQ1 B w ∧
        biSlice α a b = g ++ w ++ m' ++ u := by
    intro n
    induction n with
    | zero =>
      intro a i g m _ hsm _ hm hbd
      have hlen_t : i + w.length + m.length = a + g.length + (w ++ m).length := by
        have := congrArg List.length hsm; rw [biSlice_length] at this; simp [List.length_append] at this ⊢; omega
      have hmid : biSlice α (a + g.length) (a + g.length + (w ++ m).length) = w ++ m := by
        have h1 := congrArg (List.drop g.length) hsm
        rw [biSlice_drop α (by omega)] at h1
        rw [← hlen_t]; simpa [List.append_assoc, List.drop_left] using h1
      have hmemF : w ++ m ∈ F := by
        have h := biSlice_mem_of_isBiInfFor hα (h := a + g.length) (l := a + g.length + (w ++ m).length) (by omega)
        rwa [hmid] at h
      have := hK _ ⟨hmemF, m, hm, rfl⟩; omega
    | succ k ih =>
      intro a i g m hai hsm hg1 hm hbd
      have hlen_tot : i + w.length + m.length - a = g.length + w.length + m.length := by
        have := congrArg List.length hsm; rw [biSlice_length] at this; simp [List.length_append] at this; omega
      obtain ⟨L, hL, rfl⟩ := hm
      have hmem_s : w ++ L.flatten ∈ {x | ∃ g' ∈ kleeneStar (leftQ0 B w), x = g' ++ w} := by
        rw [leftQ0_star_mul_w_eq_w_mul_rightQ0_star]; exact ⟨L.flatten, ⟨L, hL, rfl⟩, rfl⟩
      obtain ⟨g', _, hg'⟩ := hmem_s
      have hgl_eq : g'.length = L.flatten.length := by
        have := congrArg List.length hg'; rw [List.length_append, List.length_append] at this; omega
      let e := i + L.flatten.length
      have he_w : biSlice α e (e + w.length) = w := by
        have h1 := congrArg (List.drop (g.length + L.flatten.length)) hsm
        rw [biSlice_drop α (by omega)] at h1
        have hrhs : (g ++ w ++ L.flatten).drop (g.length + L.flatten.length) = w := by
          calc (g ++ w ++ L.flatten).drop (g.length + L.flatten.length)
              = (g ++ (w ++ L.flatten)).drop (g.length + L.flatten.length) := by simp [List.append_assoc]
            _ = (g ++ (g' ++ w)).drop (g.length + L.flatten.length) := by rw [hg']
            _ = ((g ++ g') ++ w).drop (g ++ g').length := by simp [List.append_assoc, List.length_append, hgl_eq]
            _ = w := List.drop_left
        rw [hrhs] at h1
        have ha_eq : a + ↑(g.length + L.flatten.length) = e := by omega
        have hb_eq : i + ↑w.length + ↑L.flatten.length = e + ↑w.length := by omega
        rwa [ha_eq, hb_eq] at h1
      rcases hstep_right he_w with ⟨u, hu1, hwu⟩ | ⟨e₁, hlt, _, m₁, hm₁, hwm₁⟩
      · have hupos : 0 < u.length := List.length_pos_iff.mpr (rightQ_ne_nil hB hw hu1.1)
        refine ⟨e + w.length + u.length, L.flatten, u,
          by omega,
          fun u₀ hu₀ hwu₀ => by
            have hu₀pos : 0 < u₀.length := List.length_pos_iff.mpr (rightQ_ne_nil hB hw hu₀)
            have heq := isInterval_unique_end hB.1
              (h := e) (l₁ := e + w.length + u.length) (l₂ := e + w.length + u₀.length)
              ⟨by omega, by rw [hwu]; exact hu1.1⟩
              ⟨by omega, by rw [hwu₀]; exact hu₀⟩
            omega,
          ⟨L, hL, rfl⟩, hu1, ?_⟩
        rw [← biSlice_append α (by omega : a ≤ e + w.length) (by omega : e + w.length ≤ e + w.length + u.length)]
        have hus : biSlice α (e + w.length) (e + w.length + u.length) = u := by
          have := congrArg (List.drop w.length) hwu
          rw [List.drop_left, biSlice_drop α (by omega)] at this; exact this
        have he_eq' : e + (w.length : ℤ) = i + (w.length : ℤ) + (L.flatten.length : ℤ) := by omega
        rw [he_eq'] at hus ⊢
        rw [hus, hsm]
      · have hpos : 0 < m₁.length := List.length_pos_iff.mpr (rightQ_ne_nil hB hw (rightQ0_subset_rightQ w hm₁))
        have hml : e₁ + w.length - e = (w ++ m₁).length := by
          have := congrArg List.length hwm₁; rw [biSlice_length] at this; omega
        have hsm' : biSlice α a (i + w.length + (L.flatten ++ m₁).length) = g ++ w ++ (L.flatten ++ m₁) := by
          have ht1 : biSlice α a (e + w.length) = g ++ w ++ L.flatten := by convert hsm using 2; omega
          have ht2 : biSlice α (e + w.length) (e₁ + w.length) = m₁ := by
            have := congrArg (List.drop w.length) hwm₁
            rw [List.drop_left, biSlice_drop α (by omega)] at this; exact this
          have hgoal_end : i + (w.length : ℤ) + ((L.flatten ++ m₁).length : ℤ) = e₁ + (w.length : ℤ) := by
            rw [List.length_append] at hml ⊢; omega
          rw [hgoal_end, ← biSlice_append α (by omega : a ≤ e + w.length) (by omega), ht1, ht2, List.append_assoc]
        have hm' : L.flatten ++ m₁ ∈ kleeneStar (rightQ0 B w) :=
          kleeneStar_append ⟨L, hL, rfl⟩ ⟨[m₁], by simpa using hm₁, by simp⟩
        obtain ⟨b, m', u, hlt', _, hm'', hu1, heq⟩ := ih a i g (L.flatten ++ m₁) hai hsm' hg1 hm' (by
          simp [List.length_append] at hbd ⊢; omega)
        refine ⟨b, m', u, by rw [List.length_append] at hlt'; omega, fun u₀ hu₀ hwu₀ => ?_, hm'', hu1, heq⟩
        have hu₀pos : 0 < u₀.length := List.length_pos_iff.mpr (rightQ_ne_nil hB hw hu₀)
        have heq_e := isInterval_unique_end hB.1
          (h := e) (l₁ := e₁ + w.length) (l₂ := e + w.length + u₀.length)
          ⟨by omega, by rw [hwm₁]; exact rightQ0_subset_rightQ w hm₁⟩
          ⟨by omega, by rw [hwu₀]; exact hu₀⟩
        simp [List.length_append] at hml hlt' ⊢; omega
  have hadd_in_Y : ∀ {a b : ℤ}, biSlice α a b ∈ addedWords F B w → biSlice α a b ∈ modifiedMove F B w := by
    intro a b hadd
    refine ⟨Or.inr hadd, ?_⟩
    obtain ⟨_, g, hg1, _, ⟨L, hL, rfl⟩, u, hu1, heq⟩ := hadd
    rintro (⟨g', hg', heq'⟩ | ⟨u', hu', heq'⟩)
    · obtain ⟨pre, hpre⟩ := w_mul_kleeneStar_ends_with_w hL
      have hs1 : w ++ u <:+ biSlice α a b := ⟨g ++ pre, by
        rw [heq]; calc g ++ pre ++ (w ++ u) = g ++ (pre ++ w) ++ u := by simp [List.append_assoc]
          _ = g ++ (w ++ L.flatten) ++ u := by rw [hpre]
          _ = g ++ w ++ L.flatten ++ u := by simp [List.append_assoc]⟩
      have hs2 : g' ++ w <:+ biSlice α a b := ⟨[], by simpa using heq'.symm⟩
      rcases le_total (g' ++ w).length (w ++ u).length with hle | hle
      · exact hu1.2 ⟨g', hg', (hB.2.2 _ hg' _ hu1.1 (isSuffix_of_isSuffix_len_le hs2 hs1 hle)).symm⟩
      · exact hu1.2 ⟨g', hg', hB.2.2 _ hu1.1 _ hg' (isSuffix_of_isSuffix_len_le hs1 hs2 hle)⟩
    · have hp1 : g ++ w <+: biSlice α a b := ⟨L.flatten ++ u, by rw [heq]; simp [List.append_assoc]⟩
      have hp2 : w ++ u' <+: biSlice α a b := ⟨[], by simpa using heq'.symm⟩
      rcases le_total (g ++ w).length (w ++ u').length with hle | hle
      · exact hg1.2 ⟨u', hu', hB.1.2 _ hg1.1 _ hu' (List.prefix_of_prefix_length_le hp1 hp2 hle)⟩
      · exact hg1.2 ⟨u', hu', (hB.1.2 _ hu' _ hg1.1 (List.prefix_of_prefix_length_le hp2 hp1 hle)).symm⟩
  intro x hxB
  by_cases hrem : x ∈ removedWords B w
  · obtain ⟨h, l, hhl, hxl⟩ := exists_biSlice_of_mem hα (hBmax.1.1 hxB)
    rcases hrem with ⟨g, hg, hxg⟩ | ⟨u, hu, hxu⟩
    · have hgl : g.length + w.length = (l - h).toNat := by
        have := congrArg List.length (hxl.trans hxg); rw [biSlice_length] at this; simp [List.length_append] at this; omega
      have hwi : biSlice α (h + g.length) (h + g.length + w.length) = w := by
        have := congrArg (List.drop g.length) (hxl.trans hxg)
        rw [List.drop_left, biSlice_drop α (by omega)] at this; convert this using 2; omega
      obtain ⟨a, g', m, hlt_a, hle_a, hg1, hm, hsm⟩ := hext_L (K + 1) (h + g.length) []
        (by simpa using hwi) (kleeneStar_nil _) (by omega)
      have hlen_sm : a + (g'.length : ℤ) + (w.length : ℤ) + (m.length : ℤ) = h + g.length + w.length := by
        have := congrArg List.length hsm; rw [biSlice_length] at this
        simp only [List.length_append, List.length_nil] at this; omega
      have hsm_r : biSlice α a ((a + g'.length) + w.length + m.length) = g' ++ w ++ m := by
        have : (a + (g'.length : ℤ)) + (w.length : ℤ) + (m.length : ℤ) = h + g.length + w.length := hlen_sm
        rw [this]; simpa [List.append_assoc] using hsm
      obtain ⟨b, m', u', hlt_b, _, hm', hu1, hfull⟩ := hext_R (K + 1) a (a + g'.length) g' m
        (by omega) hsm_r hg1 hm (by omega)
      have ha_le : a ≤ h := by
        have h1 := hle_a g hg (by rw [show h + g.length - (g.length : ℤ) = h by omega,
          show h + g.length + w.length = l by omega]; exact hxl.trans hxg)
        omega
      have hl_le : l ≤ b := by omega
      have hmemF : g' ++ w ++ m' ++ u' ∈ F := by
        have hmem := biSlice_mem_of_isBiInfFor hα (h := a) (l := b) (by omega)
        rwa [hfull] at hmem
      exact ⟨biSlice α a b, hadd_in_Y (by rw [hfull]; exact ⟨hmemF, g', hg1, m', hm', u', hu1, rfl⟩),
        by rw [← hxl]; exact biSlice_isInfix α ha_le (by omega : h ≤ l) hl_le⟩
    · have hul : w.length + u.length = (l - h).toNat := by
        have := congrArg List.length (hxl.trans hxu); rw [biSlice_length] at this; simp [List.length_append] at this; omega
      have hwi : biSlice α h (h + w.length) = w := by
        have := congrArg (List.take w.length) (hxl.trans hxu)
        rw [List.take_left, biSlice_take α (by omega)] at this; exact this
      obtain ⟨a, g', m, hlt_a, _, hg1, hm, hsm⟩ := hext_L (K + 1) h []
        (by simpa using hwi) (kleeneStar_nil _) (by omega)
      have hlen_sm : a + (g'.length : ℤ) + (w.length : ℤ) + (m.length : ℤ) = h + w.length := by
        have := congrArg List.length hsm; rw [biSlice_length] at this
        simp only [List.length_append, List.length_nil] at this; omega
      have hsm_r : biSlice α a ((a + g'.length) + w.length + m.length) = g' ++ w ++ m := by
        have : (a + (g'.length : ℤ)) + (w.length : ℤ) + (m.length : ℤ) = h + w.length := hlen_sm
        rw [this]; simpa [List.append_assoc] using hsm
      obtain ⟨b, m', u', _, hle_b, hm', hu1, hfull⟩ := hext_R (K + 1) a (a + g'.length) g' m
        (by omega) hsm_r hg1 hm (by omega)
      have hb_ge : l ≤ b := by
        have he_eq' : a + (g'.length : ℤ) + (m.length : ℤ) = h := by omega
        have h1 := hle_b u hu (by
          rw [he_eq', show h + (w.length : ℤ) + (u.length : ℤ) = l by omega]
          exact hxl.trans hxu)
        omega
      have hmemF : g' ++ w ++ m' ++ u' ∈ F := by
        have hmem := biSlice_mem_of_isBiInfFor hα (h := a) (l := b) (by omega)
        rwa [hfull] at hmem
      exact ⟨biSlice α a b, hadd_in_Y (by rw [hfull]; exact ⟨hmemF, g', hg1, m', hm', u', hu1, rfl⟩),
        by rw [← hxl]; exact biSlice_isInfix α hlt_a.le (by omega : h ≤ l) hb_ge⟩
  · exact ⟨x, ⟨Or.inl (Or.inl hxB), hrem⟩, List.infix_refl x⟩

/-! ### Uniformly recurrent degree-alone characterization (§6.3) -/

lemma parseCount_mono_append_singleton {A : Type*} {Y : Set (List A)}
    (hY : IsBifixCode Y) (v : List A) (a : A) :
    parseCount Y v ≤ parseCount Y (v ++ [a]) := by
  have h1 := parseCount_add_occCount hY v
  have h2 := parseCount_add_occCount hY (v ++ [a])
  have hlen : (v ++ [a]).length = v.length + 1 := by simp
  suffices hocc : occCount Y (v ++ [a]) ≤ occCount Y v + 1 by omega
  have hfin_v := occSpans_finite Y v
  have hfin_va := occSpans_finite Y (v ++ [a])
  let endSet : Set (ℕ × ℕ) := {p ∈ occSpans Y (v ++ [a]) | p.2 = v.length + 1}
  have hsub : occSpans Y (v ++ [a]) ⊆ occSpans Y v ∪ endSet := by
    rintro ⟨i, j⟩ ⟨hij, hjle, hmem⟩
    rw [hlen] at hjle
    by_cases hjeq : j = v.length + 1
    · exact Or.inr ⟨⟨hij, by omega, hmem⟩, hjeq⟩
    · left
      refine ⟨hij, by omega, ?_⟩
      have hslice : slice (v ++ [a]) i j = slice v i j := by
        unfold slice
        rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by rw [List.length_drop]; omega)]
      rwa [← hslice]
  have hfin_end : endSet.Finite := hfin_va.subset fun _ hp => hp.1
  have hend_card : endSet.ncard ≤ 1 := by
    have : Finite endSet := hfin_end.to_subtype
    refine Set.ncard_le_one_iff_subsingleton.mpr ?_
    rintro ⟨i₁, j₁⟩ ⟨⟨h1a, _, hm1⟩, hj1⟩ ⟨i₂, j₂⟩ ⟨⟨h2a, _, hm2⟩, hj2⟩
    have hj_eq : j₁ = j₂ := hj1.trans hj2.symm
    subst hj_eq
    have hs1 : slice (v ++ [a]) i₁ j₁ <:+ v ++ [a] :=
      ⟨(v ++ [a]).take i₁, by
        unfold slice
        rw [show j₁ - i₁ = (v ++ [a]).length - i₁ by omega,
          show (v ++ [a]).length - i₁ = ((v ++ [a]).drop i₁).length by rw [List.length_drop],
          List.take_length, List.take_append_drop]⟩
    have hs2 : slice (v ++ [a]) i₂ j₁ <:+ v ++ [a] :=
      ⟨(v ++ [a]).take i₂, by
        unfold slice
        rw [show j₁ - i₂ = (v ++ [a]).length - i₂ by omega,
          show (v ++ [a]).length - i₂ = ((v ++ [a]).drop i₂).length by rw [List.length_drop],
          List.take_length, List.take_append_drop]⟩
    rcases le_total (slice (v ++ [a]) i₁ j₁).length (slice (v ++ [a]) i₂ j₁).length with hle | hle
    · have heq := hY.2.2 _ hm1 _ hm2 (isSuffix_of_isSuffix_len_le hs1 hs2 hle)
      have hl := congrArg List.length heq
      rw [slice_length _ (by omega), slice_length _ (by omega)] at hl
      ext <;> omega
    · have heq := hY.2.2 _ hm2 _ hm1 (isSuffix_of_isSuffix_len_le hs2 hs1 hle)
      have hl := congrArg List.length heq
      rw [slice_length _ (by omega), slice_length _ (by omega)] at hl
      ext <;> omega
  calc occCount Y (v ++ [a])
      ≤ (occSpans Y v ∪ endSet).ncard := Set.ncard_le_ncard hsub (hfin_v.union hfin_end)
    _ ≤ (occSpans Y v).ncard + endSet.ncard := Set.ncard_union_le _ _
    _ ≤ occCount Y v + 1 := Nat.add_le_add_left hend_card _

lemma parseCount_mono_append {A : Type*} {Y : Set (List A)}
    (hY : IsBifixCode Y) (v s : List A) :
    parseCount Y v ≤ parseCount Y (v ++ s) := by
  induction s generalizing v with
  | nil => simp
  | cons a rest ih =>
    calc parseCount Y v
        ≤ parseCount Y (v ++ [a]) := parseCount_mono_append_singleton hY v a
      _ ≤ parseCount Y (v ++ [a] ++ rest) := ih (v ++ [a])
      _ = parseCount Y (v ++ a :: rest) := by simp [List.append_assoc]

lemma parseCount_mono_cons {A : Type*} {Y : Set (List A)}
    (hY : IsBifixCode Y) (a : A) (v : List A) :
    parseCount Y v ≤ parseCount Y (a :: v) := by
  have h1 := parseCount_add_occCount hY v
  have h2 := parseCount_add_occCount hY (a :: v)
  have hlen : (a :: v).length = v.length + 1 := by simp
  suffices hocc : occCount Y (a :: v) ≤ occCount Y v + 1 by omega
  have hfin_v := occSpans_finite Y v
  have hfin_av := occSpans_finite Y (a :: v)
  let shiftSet : Set (ℕ × ℕ) := (fun p : ℕ × ℕ => (p.1 + 1, p.2 + 1)) '' occSpans Y v
  let startSet : Set (ℕ × ℕ) := {p ∈ occSpans Y (a :: v) | p.1 = 0}
  have hsub : occSpans Y (a :: v) ⊆ shiftSet ∪ startSet := by
    rintro ⟨i, j⟩ ⟨hij, hjle, hmem⟩
    rw [hlen] at hjle
    cases i with
    | zero => exact Or.inr ⟨⟨hij, by omega, hmem⟩, rfl⟩
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        left
        refine ⟨(i', j'), ⟨by omega, by omega, ?_⟩, rfl⟩
        have hslice : slice (a :: v) (i' + 1) (j' + 1) = slice v i' j' := by
          unfold slice
          rw [List.drop_succ_cons, Nat.succ_sub_succ]
        rwa [← hslice]
  have hshift_card : shiftSet.ncard = occCount Y v := by
    refine Set.ncard_image_of_injective _ ?_
    intro p₁ p₂ heq
    have := Prod.mk.inj heq
    ext <;> omega
  have hfin_start : startSet.Finite := hfin_av.subset fun _ hp => hp.1
  have hstart_card : startSet.ncard ≤ 1 := by
    have : Finite startSet := hfin_start.to_subtype
    refine Set.ncard_le_one_iff_subsingleton.mpr ?_
    rintro ⟨i₁, j₁⟩ ⟨⟨h1a, h1b, hm1⟩, hi1⟩ ⟨i₂, j₂⟩ ⟨⟨h2a, h2b, hm2⟩, hi2⟩
    subst hi1; subst hi2
    have hp1 : slice (a :: v) 0 j₁ <+: a :: v := by
      unfold slice; rw [List.drop_zero]; exact List.take_prefix _ _
    have hp2 : slice (a :: v) 0 j₂ <+: a :: v := by
      unfold slice; rw [List.drop_zero]; exact List.take_prefix _ _
    rcases le_total (slice (a :: v) 0 j₁).length (slice (a :: v) 0 j₂).length with hle | hle
    · have heq := hY.1.2 _ hm1 _ hm2 (List.prefix_of_prefix_length_le hp1 hp2 hle)
      have hl := congrArg List.length heq
      rw [slice_length _ h1b, slice_length _ h2b] at hl
      ext <;> omega
    · have heq := hY.1.2 _ hm2 _ hm1 (List.prefix_of_prefix_length_le hp2 hp1 hle)
      have hl := congrArg List.length heq
      rw [slice_length _ h1b, slice_length _ h2b] at hl
      ext <;> omega
  have hfin_shift : shiftSet.Finite := hfin_v.image _
  calc occCount Y (a :: v)
      ≤ (shiftSet ∪ startSet).ncard := Set.ncard_le_ncard hsub (hfin_shift.union hfin_start)
    _ ≤ shiftSet.ncard + startSet.ncard := Set.ncard_union_le _ _
    _ ≤ occCount Y v + 1 := by rw [hshift_card]; exact Nat.add_le_add_left hstart_card _

lemma parseCount_mono_prepend {A : Type*} {Y : Set (List A)}
    (hY : IsBifixCode Y) (p v : List A) :
    parseCount Y v ≤ parseCount Y (p ++ v) := by
  induction p with
  | nil => simp
  | cons a rest ih =>
    calc parseCount Y v
        ≤ parseCount Y (rest ++ v) := ih
      _ ≤ parseCount Y (a :: (rest ++ v)) := parseCount_mono_cons hY a (rest ++ v)
      _ = parseCount Y (a :: rest ++ v) := rfl

lemma parseCount_mono_infix {A : Type*} {Y : Set (List A)}
    (hY : IsBifixCode Y) {u v : List A} (huv : u <:+: v) :
    parseCount Y u ≤ parseCount Y v := by
  obtain ⟨p, s, rfl⟩ := huv
  exact le_trans (parseCount_mono_prepend hY p u) (parseCount_mono_append hY (p ++ u) s)

lemma flanklessCount_pos_of_mem_wD0StarIn {A : Type*} {F B : Set (List A)}
    (hB : IsBifixCode B) {w : List A} (hw : IsProperInternal B w)
    {v : List A} (hv : v ∈ wD0StarIn F B w) :
    1 ≤ flanklessCount B v w := by
  obtain ⟨_, m, ⟨L, hL, rfl⟩, rfl⟩ := hv
  obtain ⟨e, he_len, hfp⟩ := wD0Star_gives_flankless_path hB hw hL
  have hfin : {p : ℕ × ℕ | isFlanklessPath B (w ++ L.flatten) w p}.Finite := by
    refine ((Finset.range ((w ++ L.flatten).length + 1)).product
      (Finset.range ((w ++ L.flatten).length + 1))).finite_toSet.subset ?_
    rintro ⟨a, b⟩ hab
    exact Finset.mem_coe.mpr (Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (le_trans (Nat.le_add_right a w.length) hab.1.1)),
       Finset.mem_range.mpr (Nat.lt_succ_of_le (le_trans (Nat.le_add_right b w.length) hab.2.1.1))⟩)
  have hne : {p : ℕ × ℕ | isFlanklessPath B (w ++ L.flatten) w p}.Nonempty :=
    ⟨(0, e), hfp⟩
  exact (Set.ncard_pos hfin).mpr hne

theorem uniformlyRecurrent_degree_iff {A : Type*} [Fintype A] {F B : Set (List A)}
    (hF : IsRecurrentFactorial F) (hUR : UniformlyRecurrent F) (hlet : HasLetter F)
    (hBfin : B.Finite) (hBmax : IsMaximalBifixIn F B)
    {d : ℕ} (hBdeg : HasDegree F B d)
    {w : List A} (hw : IsProperInternal B w)
    (hG1 : (leftQ1 B w).Nonempty) (hD1 : (rightQ1 B w).Nonempty) :
    let Y := modifiedMove F B w
    (HasDegree F Y d ↔ ¬ (F ⊆ facOf (kleeneStar (leftQ0 B w)))) ∧
    ((Y.Finite ∧ IsMaximalBifixIn F Y ∧ HasDegree F Y d) ↔ HasDegree F Y d) := by
  intro Y
  have hconj := uniformlyRecurrent_degree_preserved_iff hF hUR hlet hBfin hBmax hBdeg hw hG1 hD1
  have hsmt := single_move_theorem_proved hF hlet hBfin hBmax hBdeg hw
  dsimp only at hconj hsmt
  have hdeg_imp : HasDegree F Y d → ¬ (F ⊆ facOf (kleeneStar (leftQ0 B w))) := by
    intro hYdeg hsub
    have hinf : ¬ (wD0StarIn F B w).Finite := by
      intro hfin
      exact hconj.mp (hsmt.mpr hfin) hsub
    obtain ⟨v, hvF, hfv⟩ := hYdeg.2
    obtain ⟨N, hN⟩ := hUR v hvF
    have hlong : ∃ z ∈ wD0StarIn F B w, N ≤ z.length := by
      by_contra hbdd; push Not at hbdd
      exact hinf ((fin_words_le N).subset fun z hz => (hbdd z hz).le)
    obtain ⟨z, hz, hlen⟩ := hlong
    have hvz : v <:+: z := hN z hz.1 hlen
    have hYbi : IsBifixCode Y := isBifixCode_modifiedMove hBmax.1.2 hw
    have hmono : parseCount Y v ≤ parseCount Y z := parseCount_mono_infix hYbi hvz
    rw [hfv] at hmono
    have heq5 : parseCount Y z + flanklessCount B z w = parseCount B z :=
      parseCount_modifiedMove_add_flankless hF.2.1 hBmax.1.2 hw hz.1
    have hq : 1 ≤ flanklessCount B z w := flanklessCount_pos_of_mem_wD0StarIn hBmax.1.2 hw hz
    have hBz : parseCount B z ≤ d := hBdeg.1 z hz.1
    omega
  have hdeg_iff : HasDegree F Y d ↔ ¬ (F ⊆ facOf (kleeneStar (leftQ0 B w))) :=
    ⟨hdeg_imp, fun hnot => (hconj.mpr hnot).2.2⟩
  exact ⟨hdeg_iff, hconj.trans hdeg_iff.symm⟩

end BifixTransformations
