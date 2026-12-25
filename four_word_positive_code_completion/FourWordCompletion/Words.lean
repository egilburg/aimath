module

public import FourWordCompletion.Defs

/-!
# General word lemmas

Parse inversion, lifting of factorizations along letter maps, preimages of codes and of
unique decompositions, and computable enumerations of the cuts of a word.
-/

@[expose] public section

namespace FourWordCompletion

universe u v

variable {A : Type u} {B : Type v}

@[simp] theorem parses_nil (X : Set (List A)) : Parses X [] := fun _ h => by simp at h

@[simp] theorem parses_cons {X : Set (List A)} {x : List A} {xs : List (List A)} :
    Parses X (x :: xs) ↔ x ∈ X ∧ Parses X xs := by
  simp [Parses]

theorem parses_append {X : Set (List A)} {xs ys : List (List A)} :
    Parses X (xs ++ ys) ↔ Parses X xs ∧ Parses X ys := by
  simp only [Parses, List.mem_append]
  constructor
  · intro h; exact ⟨fun x hx => h x (Or.inl hx), fun x hx => h x (Or.inr hx)⟩
  · rintro ⟨h1, h2⟩ x (hx | hx)
    · exact h1 x hx
    · exact h2 x hx

/-- A nonempty word of `X*` starts with a codeword followed by a word of `X*`. -/
theorem star_cases {X : Set (List A)} {x : List A} (hx : x ∈ Star X) :
    x = [] ∨ ∃ u w, u ∈ X ∧ w ∈ Star X ∧ u ++ w = x := by
  obtain ⟨xs, hp, rfl⟩ := hx
  cases xs with
  | nil => exact Or.inl rfl
  | cons y ys =>
    rw [parses_cons] at hp
    exact Or.inr ⟨y, ys.flatten, hp.1, ⟨ys, hp.2, rfl⟩, by simp⟩

/-- A two-parse clash in a code. -/
theorem IsCode.clash {X : Set (List A)} (hX : IsCode X) (xs ys : List (List A))
    (hxs : Parses X xs) (hys : Parses X ys) (he : xs.flatten = ys.flatten) (hne : xs ≠ ys) :
    False :=
  hne (hX.2 xs ys hxs hys he)

theorem IsCode.mono {X Y : Set (List A)} (hY : IsCode Y) (h : X ⊆ Y) : IsCode X :=
  ⟨fun h0 => hY.1 (h h0), fun xs ys hxs hys he =>
    hY.2 xs ys (fun x hx => h (hxs x hx)) (fun y hy => h (hys y hy)) he⟩

/-- Two factorizations of the same word with the same block lengths coincide. -/
theorem eq_of_flatten_eq {xs ys : List (List A)} (he : xs.flatten = ys.flatten)
    (hl : xs.map List.length = ys.map List.length) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys with
    | nil => rfl
    | cons y ys => simp at hl
  | cons x xs ih => cases ys with
    | nil => simp at hl
    | cons y ys =>
      simp only [List.map_cons, List.cons.injEq] at hl
      simp only [List.flatten_cons] at he
      obtain ⟨h1, h2⟩ := List.append_inj he hl.1
      rw [h1, ih h2 hl.2]

theorem triple_eq_of_length {s x p s' x' p' : List A} (he : s ++ x ++ p = s' ++ x' ++ p')
    (hs : s.length = s'.length) (hx : x.length = x'.length) : s = s' ∧ x = x' ∧ p = p' := by
  obtain ⟨h1, h2⟩ := List.append_inj he (by simp [hs, hx])
  obtain ⟨h3, h4⟩ := List.append_inj h1 hs
  exact ⟨h3, h4, h2⟩

/-- Lift a factorization of `map f v` to a factorization of `v` with the same cuts. -/
theorem exists_lift_flatten (f : A → B) :
    ∀ (L : List (List B)) (v : List A), v.map f = L.flatten →
      ∃ L' : List (List A), L'.flatten = v ∧ L'.map (List.map f) = L
  | [], v, h => ⟨[], by simpa using h, rfl⟩
  | l :: L, v, h => by
    rw [List.flatten_cons, List.map_eq_append_iff] at h
    obtain ⟨v₁, v₂, rfl, h₁, h₂⟩ := h
    obtain ⟨L', hL', hm⟩ := exists_lift_flatten f L v₂ h₂
    exact ⟨v₁ :: L', by simp [hL'], by simp [h₁, hm]⟩

/-- Preimage of a language under the letter map `f`. -/
def pre (f : A → B) (X : Set (List B)) : Set (List A) := {w | w.map f ∈ X}

@[simp] theorem mem_pre {f : A → B} {X : Set (List B)} {w : List A} :
    w ∈ pre f X ↔ w.map f ∈ X := Iff.rfl

theorem map_mem_star_of_mem_star_pre {f : A → B} {X : Set (List B)} {x : List A}
    (hx : x ∈ Star (pre f X)) : x.map f ∈ Star X := by
  obtain ⟨xs, hp, rfl⟩ := hx
  exact ⟨xs.map (List.map f), fun y hy => by
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
    exact hp z hz, by simp [List.map_flatten]⟩

theorem mem_star_pre_of_map_mem_star {f : A → B} {X : Set (List B)} {x : List A}
    (hx : x.map f ∈ Star X) : x ∈ Star (pre f X) := by
  obtain ⟨L, hp, he⟩ := hx
  obtain ⟨L', rfl, hm⟩ := exists_lift_flatten f L x he.symm
  refine ⟨L', fun y hy => ?_, rfl⟩
  exact hp _ (hm ▸ List.mem_map_of_mem hy)

theorem mem_star_pre_iff {f : A → B} {X : Set (List B)} {x : List A} :
    x ∈ Star (pre f X) ↔ x.map f ∈ Star X :=
  ⟨map_mem_star_of_mem_star_pre, mem_star_pre_of_map_mem_star⟩

/-- The preimage of a code under any letter map is a code. -/
theorem isCode_pre (f : A → B) {X : Set (List B)} (hX : IsCode X) : IsCode (pre f X) := by
  refine ⟨fun h => hX.1 (by simpa using h), fun xs ys hxs hys he => ?_⟩
  have hxs' : Parses X (xs.map (List.map f)) := fun y hy => by
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy; exact hxs z hz
  have hys' : Parses X (ys.map (List.map f)) := fun y hy => by
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy; exact hys z hz
  have h := hX.2 _ _ hxs' hys' (by simp only [← List.map_flatten, he])
  refine eq_of_flatten_eq he ?_
  have := congrArg (List.map List.length) h
  simpa [List.map_map, Function.comp_def] using this

/-- Unique decomposition pulls back along any letter map. -/
theorem uniqueDecomp_pre (f : A → B) {S X P : Set (List B)} {w : List A}
    (h : UniqueDecomp S X P (w.map f)) : UniqueDecomp (pre f S) (pre f X) (pre f P) w := by
  obtain ⟨⟨s, x, p⟩, ⟨hs, hx, hp, he⟩, hu⟩ := h
  simp only at hs hx hp he
  rw [eq_comm, List.map_eq_append_iff] at he
  obtain ⟨w₁, p₁, rfl, h₁, rfl⟩ := he
  rw [List.map_eq_append_iff] at h₁
  obtain ⟨s₁, x₁, rfl, rfl, rfl⟩ := h₁
  refine ⟨(s₁, x₁, p₁), ⟨hs, mem_star_pre_of_map_mem_star hx, hp, rfl⟩, ?_⟩
  rintro ⟨s', x', p'⟩ ⟨hs', hx', hp', he'⟩
  simp only at hs' hx' hp' he'
  have := hu (s'.map f, x'.map f, p'.map f)
    ⟨hs', map_mem_star_of_mem_star_pre hx', hp', by simp [← he']⟩
  simp only [Prod.mk.injEq] at this
  obtain ⟨h1, h2, -⟩ := this
  obtain ⟨r1, r2, r3⟩ := triple_eq_of_length he'
    (by simpa using congrArg List.length h1) (by simpa using congrArg List.length h2)
  rw [r1, r2, r3]

/-! ## Computable enumeration of cuts -/

/-- All splittings `w = u ++ v`. -/
def splits : List A → List (List A × List A)
  | [] => [([], [])]
  | c :: w => ([], c :: w) :: (splits w).map (fun q => (c :: q.1, q.2))

theorem mem_splits : ∀ {w u v : List A}, (u, v) ∈ splits w ↔ u ++ v = w
  | [], u, v => by simp [splits, List.append_eq_nil_iff]
  | c :: w, u, v => by
    cases u with
    | nil => simp [splits, eq_comm]
    | cons d u =>
      simp only [splits, List.mem_cons, Prod.mk.injEq, reduceCtorEq, false_and, List.mem_map,
        Prod.exists, false_or, List.cons_append, List.cons.injEq]
      constructor
      · rintro ⟨u', v', h, h1, rfl⟩
        obtain ⟨rfl, rfl⟩ := h1
        exact ⟨rfl, mem_splits.mp h⟩
      · rintro ⟨rfl, h⟩
        exact ⟨u, v, mem_splits.mpr h, ⟨rfl, rfl⟩, rfl⟩

theorem splits_nodup : ∀ w : List A, (splits w).Nodup
  | [] => by simp [splits]
  | c :: w => by
    simp only [splits, List.nodup_cons, List.mem_map, Prod.mk.injEq, not_exists, not_and]
    refine ⟨fun q _ h _ => by simp at h, ?_⟩
    refine (splits_nodup w).map_on ?_
    rintro ⟨a1, a2⟩ _ ⟨b1, b2⟩ _ h
    simp only [Prod.mk.injEq, List.cons.injEq, true_and] at h
    rw [h.1, h.2]

/-- All triples `(s, x, p)` with `s ++ x ++ p = w`. -/
def triples (w : List A) : List (List A × List A × List A) :=
  (splits w).flatMap fun q => (splits q.2).map fun r => (q.1, r.1, r.2)

theorem mem_triples {w s x p : List A} : (s, x, p) ∈ triples w ↔ s ++ x ++ p = w := by
  simp only [triples, List.mem_flatMap, List.mem_map, Prod.mk.injEq, Prod.exists]
  constructor
  · rintro ⟨s', r, h1, x', p', h2, rfl, rfl, rfl⟩
    rw [mem_splits] at h1 h2
    rw [← h1, ← h2, List.append_assoc]
  · intro h
    exact ⟨s, x ++ p, mem_splits.mpr (by rw [← h, List.append_assoc]), x, p,
      mem_splits.mpr rfl, rfl, rfl, rfl⟩

theorem triples_nodup (w : List A) : (triples w).Nodup := by
  unfold triples
  rw [List.nodup_flatMap]
  refine ⟨fun q _ => (splits_nodup q.2).map ?_, ?_⟩
  · rintro ⟨a1, a2⟩ ⟨b1, b2⟩ h
    simp only [Prod.mk.injEq] at h
    rw [h.2.1, h.2.2]
  · refine (splits_nodup w).pairwise_of_forall_ne ?_
    rintro ⟨s1, r1⟩ h1 ⟨s2, r2⟩ h2 hne t ht1 ht2
    simp only [List.mem_map, Prod.exists] at ht1 ht2
    obtain ⟨x1, p1, hq1, rfl⟩ := ht1
    obtain ⟨x2, p2, hq2, he⟩ := ht2
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    rw [mem_splits] at h1 h2 hq1 hq2
    apply hne
    have : r1 = r2 := by rw [← hq1, hq2]
    rw [this]

end FourWordCompletion
