module

public import FourWordCompletion.Words

/-!
# The four-word obstruction (Section 2 of the report)

For every code `X ⊇ {aa, aaba, abab, babab}` and arbitrary languages `S, P`, some word of
length at most six fails to have a unique decomposition `s x p` with `s ∈ S`, `x ∈ X*`,
`p ∈ P`. Hence `S × X* × P → A*` is never bijective.

The proof follows the report's steps over the binary alphabet `Bool` (`a = false`,
`b = true`) and is transported to an arbitrary alphabet by pulling the languages back
along the letter map `false ↦ a`, `true ↦ b`.
-/

@[expose] public section

namespace FourWordCompletion

universe u

/-! ## Finite certificates -/

section Certificates

variable {A : Type u} [DecidableEq A]

/-- `hitsBad bad n x` certifies that every factorization of `x` into nonempty blocks uses a
block from `bad` (`n` is fuel, at least the length of `x`). -/
def hitsBad (bad : List (List A)) : Nat → List A → Bool
  | _, [] => false
  | 0, _ :: _ => true
  | n + 1, c :: w => (splits (c :: w)).all fun q =>
      q.1.isEmpty || bad.contains q.1 || hitsBad bad n q.2

theorem not_mem_star_of_hitsBad {X : Set (List A)} {bad : List (List A)}
    (hbad : ∀ u ∈ bad, u ∉ X) (hX0 : [] ∉ X) :
    ∀ (n : Nat) (x : List A), x.length ≤ n → hitsBad bad n x = true → x ∉ Star X
  | _, [], _, h, _ => by simp [hitsBad] at h
  | 0, _ :: _, hl, _, _ => by simp at hl
  | n + 1, c :: w, hl, h, hx => by
    rcases star_cases hx with h0 | ⟨u, v, hu, hv, he⟩
    · exact List.cons_ne_nil c w h0
    · have hmem : (u, v) ∈ splits (c :: w) := mem_splits.mpr he
      have := (List.all_eq_true.mp h) _ hmem
      simp only [Bool.or_eq_true, List.contains_iff_mem] at this
      rcases this with (h1 | h1) | h1
      · exact hX0 (by rw [List.isEmpty_iff.mp h1] at hu; exact hu)
      · exact hbad u h1 hu
      · have hu0 : u ≠ [] := fun h => hX0 (h ▸ hu)
        have hlen : v.length ≤ n := by
          have := congrArg List.length he
          simp only [List.length_append, List.length_cons] at this hl
          have : 0 < u.length := List.length_pos_iff.mpr hu0
          omega
        exact not_mem_star_of_hitsBad hbad hX0 n v hlen h1 hv

/-- Every cut `w = s x p` fails because `s` is known not in `S`, `p` is known not in `P`, or
`x` is certified not in `X*`. -/
def coverFails (nS nP nX : List (List A)) (w : List A) : Bool :=
  (triples w).all fun t => nS.contains t.1 || nP.contains t.2.2 ||
    hitsBad nX t.2.1.length t.2.1

theorem no_decomp_of_coverFails {S X P : Set (List A)} {nS nP nX : List (List A)}
    (hS : ∀ u ∈ nS, u ∉ S) (hP : ∀ u ∈ nP, u ∉ P) (hX : ∀ u ∈ nX, u ∉ X) (hX0 : [] ∉ X)
    {w : List A} (hc : coverFails nS nP nX w = true) (hU : UniqueDecomp S X P w) : False := by
  obtain ⟨⟨s, x, p⟩, ⟨hs, hx, hp, he⟩, -⟩ := hU
  have := (List.all_eq_true.mp hc) (s, x, p) (mem_triples.mpr he)
  simp only [Bool.or_eq_true, List.contains_iff_mem] at this
  rcases this with (h | h) | h
  · exact hS _ h hs
  · exact hP _ h hp
  · exact not_mem_star_of_hitsBad hX hX0 _ _ le_rfl h hx

end Certificates

variable {A : Type u}

/-- Two distinct decompositions contradict uniqueness. -/
theorem UniqueDecomp.clash {S X P : Set (List A)} {w : List A} (hU : UniqueDecomp S X P w)
    {s x p s' x' p' : List A}
    (h1 : s ∈ S ∧ x ∈ Star X ∧ p ∈ P ∧ s ++ x ++ p = w)
    (h2 : s' ∈ S ∧ x' ∈ Star X ∧ p' ∈ P ∧ s' ++ x' ++ p' = w)
    (hne : (s, x, p) ≠ (s', x', p')) : False :=
  hne (hU.unique (y₁ := (s, x, p)) (y₂ := (s', x', p')) h1 h2)

theorem UniqueDecomp.nil_mem {S X P : Set (List A)} (hU : UniqueDecomp S X P []) :
    [] ∈ S ∧ [] ∈ P := by
  obtain ⟨⟨s, x, p⟩, ⟨hs, -, hp, he⟩, -⟩ := hU
  simp only [List.append_eq_nil_iff] at he
  obtain ⟨⟨rfl, -⟩, rfl⟩ := he
  exact ⟨hs, hp⟩

/-! ## The binary obstruction -/

/-- **Binary local obstruction.** With `a = false`, `b = true`: no code containing
`aa, aaba, abab, babab` admits unique decompositions of all words of length at most six. -/
theorem bool_local_obstruction {S X P : Set (List Bool)} (hX : IsCode X)
    (hW : fourWord false true ⊆ X)
    (H : ∀ w : List Bool, w.length ≤ 6 → UniqueDecomp S X P w) : False := by
  have hX0 : [] ∉ X := hX.1
  have haa : [false, false] ∈ X := hW (by simp [fourWord])
  have haaba : [false, false, true, false] ∈ X := hW (by simp [fourWord])
  have habab : [false, true, false, true] ∈ X := hW (by simp [fourWord])
  have hbabab : [true, false, true, false, true] ∈ X := hW (by simp [fourWord])
  obtain ⟨hS0, hP0⟩ := (H [] (by decide)).nil_mem
  have st := @mem_star_of_mem _ X
  have st0 := star_nil X
  -- Unique decipherability excludes `a, b, ab, ba` from `X`.
  have hxa : [false] ∉ X := fun h =>
    hX.clash [[false], [false]] [[false, false]] (by simp [h]) (by simp [haa]) rfl (by decide)
  have hxb : [true] ∉ X := fun h =>
    hX.clash [[true], [false, true, false, true]] [[true, false, true, false, true]]
      (by simp [h, habab]) (by simp [hbabab]) rfl (by decide)
  have hxab : [false, true] ∉ X := fun h =>
    hX.clash [[false, true], [false, true]] [[false, true, false, true]]
      (by simp [h]) (by simp [habab]) rfl (by decide)
  have hxba : [true, false] ∉ X := fun h =>
    hX.clash [[false, false], [true, false]] [[false, false, true, false]]
      (by simp [h, haa]) (by simp [haaba]) rfl (by decide)
  have hnX0 : ∀ u ∈ [[false], [true], [false, true], [true, false]], u ∉ X := by
    simp [hxa, hxb, hxab, hxba]
  -- Step 1.
  have hbS : [true] ∉ S := fun h =>
    (H [true, false, true, false, true] (by decide)).clash
      ⟨h, st habab, hP0, rfl⟩ ⟨hS0, st hbabab, hP0, rfl⟩ (by decide)
  have hbP : [true] ∈ P := by
    by_contra h
    exact no_decomp_of_coverFails (nS := [[true]]) (nP := [[true]]) (by simp [hbS])
      (by simp [h]) hnX0 hX0 (by decide) (H [true] (by decide))
  have hbaP : [true, false] ∉ P := fun h =>
    (H [false, false, true, false] (by decide)).clash
      ⟨hS0, st haa, h, rfl⟩ ⟨hS0, st haaba, hP0, rfl⟩ (by decide)
  have hbaS : [true, false] ∈ S := by
    by_contra h
    exact no_decomp_of_coverFails (nS := [[true], [true, false]]) (nP := [[true, false]])
      (by simp [hbS, h]) (by simp [hbaP]) hnX0 hX0 (by decide) (H [true, false] (by decide))
  -- Step 2.
  have haP : [false] ∈ P := by
    by_contra haP
    have haS : [false] ∈ S := by
      by_contra haS
      exact no_decomp_of_coverFails (nS := [[false]]) (nP := [[false]]) (by simp [haS])
        (by simp [haP]) hnX0 hX0 (by decide) (H [false] (by decide))
    have habaP : [false, true, false] ∉ P := fun h =>
      (H [false, false, true, false] (by decide)).clash
        ⟨haS, st0, h, rfl⟩ ⟨hS0, st haaba, hP0, rfl⟩ (by decide)
    have habaX : [false, true, false] ∉ X := fun h =>
      (H [false, true, false, true] (by decide)).clash
        ⟨hS0, st h, hbP, rfl⟩ ⟨hS0, st habab, hP0, rfl⟩ (by decide)
    have habaS : [false, true, false] ∉ S := fun h =>
      (H [false, true, false, true] (by decide)).clash
        ⟨h, st0, hbP, rfl⟩ ⟨hS0, st habab, hP0, rfl⟩ (by decide)
    exact no_decomp_of_coverFails (nS := [[false, true, false]])
      (nP := [[false], [true, false], [false, true, false]])
      (nX := [[false], [true], [false, true], [true, false], [false, true, false]])
      (by simp [habaS]) (by simp [haP, hbaP, habaP])
      (by simp [hxa, hxb, hxab, hxba, habaX]) hX0 (by decide)
      (H [false, true, false] (by decide))
  -- Step 3.
  have hbabS : [true, false, true] ∉ S := fun h =>
    (H [true, false, true] (by decide)).clash
      ⟨h, st0, hP0, rfl⟩ ⟨hbaS, st0, hbP, rfl⟩ (by decide)
  have hbabX : [true, false, true] ∉ X := fun h =>
    (H [true, false, true] (by decide)).clash
      ⟨hS0, st h, hP0, rfl⟩ ⟨hbaS, st0, hbP, rfl⟩ (by decide)
  have hbabaS : [true, false, true, false] ∉ S := fun h =>
    (H [true, false, true, false, true] (by decide)).clash
      ⟨h, st0, hbP, rfl⟩ ⟨hS0, st hbabab, hP0, rfl⟩ (by decide)
  have hbabaX : [true, false, true, false] ∉ X := fun h =>
    (H [true, false, true, false, true] (by decide)).clash
      ⟨hS0, st h, hbP, rfl⟩ ⟨hS0, st hbabab, hP0, rfl⟩ (by decide)
  have hbabaP : [true, false, true, false] ∈ P := by
    by_contra h
    exact no_decomp_of_coverFails
      (nS := [[true], [true, false, true], [true, false, true, false]])
      (nP := [[true, false], [true, false, true, false]])
      (nX := [[false], [true], [false, true], [true, false], [true, false, true],
        [true, false, true, false]])
      (by simp [hbS, hbabS, hbabaS]) (by simp [hbaP, h])
      (by simp [hxa, hxb, hxab, hxba, hbabX, hbabaX]) hX0 (by decide)
      (H [true, false, true, false] (by decide))
  -- The word `bababa` has two decompositions.
  exact (H [true, false, true, false, true, false] (by decide)).clash
    ⟨hbaS, st0, hbabaP, rfl⟩ ⟨hS0, st hbabab, haP, rfl⟩ (by decide)

/-! ## Arbitrary alphabets -/

/-- The letter map `false ↦ a`, `true ↦ b`. -/
def binEmbed (a b : A) : Bool → A := fun c => if c then b else a

theorem fourWord_subset_pre (a b : A) :
    fourWord false true ⊆ pre (binEmbed a b) (fourWord a b) := by
  intro w hw
  simp only [fourWord, Set.mem_insert_iff, Set.mem_singleton_iff] at hw
  rcases hw with rfl | rfl | rfl | rfl <;> simp [fourWord, binEmbed]

/-- **Local obstruction.** For any code `X ⊇ {aa, aaba, abab, babab}` over any alphabet and
any languages `S, P`, some word of length at most six (over the letters `a, b`) has no
unique decomposition `s x p`. -/
theorem local_obstruction (a b : A) {S X P : Set (List A)} (hX : IsCode X)
    (hW : fourWord a b ⊆ X) :
    ¬ ∀ w : List A, w.length ≤ 6 → UniqueDecomp S X P w := by
  intro H
  refine bool_local_obstruction (S := pre (binEmbed a b) S) (P := pre (binEmbed a b) P)
    (isCode_pre (binEmbed a b) hX) ((fourWord_subset_pre a b).trans fun w hw => hW hw)
    fun w hw => uniqueDecomp_pre (binEmbed a b) (H _ (by simpa using hw))

/-- **Theorem 1, obstruction part.** For every code `X ⊇ {aa, aaba, abab, babab}` and all
languages `S, P` (not necessarily finite), `S × X* × P → A*` is not bijective. -/
theorem not_bijective_concatMap (a b : A) {X : Set (List A)} (hX : IsCode X)
    (hW : fourWord a b ⊆ X) (S P : Set (List A)) :
    ¬ Function.Bijective (concatMap S X P) := by
  rw [bijective_concatMap_iff]
  exact fun H => local_obstruction a b hX hW fun w _ => H w

end FourWordCompletion
