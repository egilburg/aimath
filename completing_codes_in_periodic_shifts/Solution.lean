module

public import PeriodicShiftCodes

@[expose] public section

set_option autoImplicit false

namespace PeriodicShiftCodesPalomar

open PeriodicShiftCodes

private def abEquivFin2 : AB ≃ Fin 2 where
  toFun
    | .a => 0
    | .b => 1
  invFun
    | ⟨0, _⟩ => .a
    | ⟨1, _⟩ => .b
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with ⟨n, hn⟩
    match n, hn with
    | 0, _ => rfl
    | 1, _ => rfl

private theorem map_symm_map {A B : Type*} (e : A ≃ B) (w : List A) :
    (w.map e).map e.symm = w := by
  simp [List.map_map]

private theorem map_map_symm {A B : Type*} (e : A ≃ B) (w : List B) :
    (w.map e.symm).map e = w := by
  simp [List.map_map]

private theorem flatten_map_listMap {A B : Type*} (f : A → B) (ws : List (List A)) :
    (ws.map (List.map f)).flatten = ws.flatten.map f := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp only [List.map_cons, List.flatten_cons, List.map_append, ih]

private theorem map_injective {A B : Type*} (e : A ≃ B) :
    Function.Injective (List.map e) := by
  intro u v h
  have := congrArg (List.map e.symm) h
  rw [map_symm_map, map_symm_map] at this
  exact this

private theorem hasSeqPeriod_comp {A B : Type*} (e : A ≃ B) {f : ℤ → A} {p : ℕ}
    (hp : HasSeqPeriod f p) : HasSeqPeriod (e ∘ f) p :=
  ⟨hp.1, fun n => congrArg e (hp.2 n)⟩

private theorem seqBlock_comp {A B : Type*} (e : A ≃ B) (f : ℤ → A) (start : ℤ) (n : ℕ) :
    seqBlock (e ∘ f) start n = (seqBlock f start n).map e := by
  apply List.ext_getElem (by simp)
  intro i hi₁ hi₂
  simp [seqBlock]

private theorem mem_shiftFact_comp_iff {A B : Type*} (e : A ≃ B) {f : ℤ → A} {w : List B} :
    w ∈ ShiftFact (PeriodicOrbit (e ∘ f)) ↔
      w.map e.symm ∈ ShiftFact (PeriodicOrbit f) := by
  rw [mem_shiftFact_periodicOrbit_iff, mem_shiftFact_periodicOrbit_iff]
  constructor
  · rintro ⟨start, hw⟩
    refine ⟨start, ?_⟩
    rw [List.length_map]
    have h1 := congrArg (List.map e.symm) hw
    rw [seqBlock_comp, map_symm_map] at h1
    exact h1
  · rintro ⟨start, hw⟩
    refine ⟨start, ?_⟩
    have h1 := congrArg (List.map e) hw
    rw [map_map_symm, List.length_map, ← seqBlock_comp] at h1
    exact h1

private theorem isFactor_map_iff {A B : Type*} (e : A ≃ B) {u v : List A} :
    IsFactor (u.map e) (v.map e) ↔ IsFactor u v := by
  constructor
  · rintro ⟨p, s, h⟩
    refine ⟨p.map e.symm, s.map e.symm, ?_⟩
    have h1 := congrArg (List.map e.symm) h
    simpa [List.map_append, map_symm_map] using h1
  · rintro ⟨p, s, rfl⟩
    exact ⟨p.map e, s.map e, by simp [List.map_append]⟩

private theorem unbordered_map_symm {A B : Type*} (e : A ≃ B) {u : List B}
    (hu : Unbordered u) : Unbordered (u.map e.symm) := by
  refine ⟨by simpa using hu.1, fun b hbne hblt ⟨hpre, hsuf⟩ => ?_⟩
  apply hu.2 (b.map e) (by simpa using hbne) (by simpa using hblt)
  constructor
  · rcases hpre with ⟨t, ht⟩
    refine ⟨t.map e, ?_⟩
    have h1 := congrArg (List.map e) ht
    simpa [List.map_append, map_map_symm] using h1
  · rcases hsuf with ⟨p, hp⟩
    refine ⟨p.map e, ?_⟩
    have h1 := congrArg (List.map e) hp
    simpa [List.map_append, map_map_symm] using h1

private theorem isCode_image_map_iff {A B : Type*} (e : A ≃ B) {X : Set (List A)} :
    IsCode (List.map e '' X) ↔ IsCode X := by
  constructor
  · rintro ⟨hne, huniq⟩
    refine ⟨fun x hx => ?_, fun ws₁ ws₂ h₁ h₂ hflat => ?_⟩
    · have h := hne (x.map e) ⟨x, hx, rfl⟩
      simpa using h
    · have heq := huniq (ws₁.map (List.map e)) (ws₂.map (List.map e))
        (by rintro y hy; rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩; exact ⟨x, h₁ x hx, rfl⟩)
        (by rintro y hy; rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩; exact ⟨x, h₂ x hx, rfl⟩)
        (by rw [flatten_map_listMap, flatten_map_listMap, hflat])
      exact List.map_injective_iff.mpr (map_injective e) heq
  · rintro ⟨hne, huniq⟩
    refine ⟨?_, fun ws₁ ws₂ h₁ h₂ hflat => ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      simpa using hne x hx
    · have heq := huniq (ws₁.map (List.map e.symm)) (ws₂.map (List.map e.symm))
        (by
          rintro y hy
          rcases List.mem_map.mp hy with ⟨w, hw, rfl⟩
          rcases h₁ w hw with ⟨x, hx, rfl⟩
          simpa [map_symm_map] using hx)
        (by
          rintro y hy
          rcases List.mem_map.mp hy with ⟨w, hw, rfl⟩
          rcases h₂ w hw with ⟨x, hx, rfl⟩
          simpa [map_symm_map] using hx)
        (by rw [flatten_map_listMap, flatten_map_listMap, hflat])
      exact List.map_injective_iff.mpr (map_injective e.symm) heq

private theorem mem_fact_wordMonoid_image_iff {A B : Type*} (e : A ≃ B) {X : Set (List A)}
    {w : List B} :
    w ∈ Fact (WordMonoid (List.map e '' X)) ↔ w.map e.symm ∈ Fact (WordMonoid X) := by
  constructor
  · rintro ⟨z, ⟨ws, hws, rfl⟩, hfac⟩
    refine ⟨(ws.map (List.map e.symm)).flatten, ⟨ws.map (List.map e.symm), ?_, rfl⟩, ?_⟩
    · rintro y hy
      rcases List.mem_map.mp hy with ⟨u, hu, rfl⟩
      rcases hws u hu with ⟨x, hx, rfl⟩
      simpa [map_symm_map] using hx
    · have hfac' : IsFactor (w.map e.symm) (ws.flatten.map e.symm) :=
        (isFactor_map_iff e.symm).mpr hfac
      rwa [flatten_map_listMap]
  · rintro ⟨z, ⟨ws, hws, rfl⟩, hfac⟩
    refine ⟨(ws.map (List.map e)).flatten, ⟨ws.map (List.map e), ?_, rfl⟩, ?_⟩
    · rintro y hy
      rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
      exact ⟨x, hws x hx, rfl⟩
    · have hfac' : IsFactor ((w.map e.symm).map e) (ws.flatten.map e) :=
        (isFactor_map_iff e).mpr hfac
      rw [map_map_symm] at hfac'
      rwa [flatten_map_listMap]

private theorem completeIn_image_iff {A B : Type*} (e : A ≃ B) {f : ℤ → A} {X : Set (List A)} :
    CompleteIn (PeriodicOrbit (e ∘ f)) (List.map e '' X) ↔ CompleteIn (PeriodicOrbit f) X := by
  constructor
  · intro hc w hw
    have hw' : w.map e ∈ ShiftFact (PeriodicOrbit (e ∘ f)) := by
      rw [mem_shiftFact_comp_iff, map_symm_map]
      exact hw
    have hmem := hc hw'
    rw [mem_fact_wordMonoid_image_iff, map_symm_map] at hmem
    exact hmem
  · intro hc w hw
    rw [mem_fact_wordMonoid_image_iff]
    exact hc ((mem_shiftFact_comp_iff e).mp hw)

/-- **Theorem 1**: Let `S` be the orbit of a periodic sequence over a finite alphabet `A`,
and let `X ⊆ Fact(S) ∩ A⁺` be a code. There is a code `Y` with `X ⊆ Y ⊆ Fact(S) ∩ A⁺`,
complete in `S`, such that `Y \ X` has at most one element. -/
theorem theorem_1_periodic_completion {A : Type*} [Fintype A] {f : ℤ → A} (hf : IsPeriodic f)
    {X : Set (List A)} (hsub : X ⊆ ShiftFact (PeriodicOrbit f) ∩ NonemptyWords A)
    (hX : IsCode X) :
    ∃ Y : Set (List A),
      X ⊆ Y ∧
      Y ⊆ ShiftFact (PeriodicOrbit f) ∩ NonemptyWords A ∧
      IsCode Y ∧
      CompleteIn (PeriodicOrbit f) Y ∧
      (Y \ X).Subsingleton :=
  PeriodicShiftCodes.theorem_1_periodic_completion hf hsub hX

/-- **Theorem 1 (explicit power witness)**: Either `X` is already complete in `PeriodicOrbit f`,
or there exist a least period `p`, an unbordered period word `u = seqBlock f k p`, and `m ≥ 1`
such that `u^m ∈ Fact(S) ∩ A⁺ \ Fact(X*)` and `X ∪ {u^m}` is a code complete in `PeriodicOrbit f`. -/
theorem theorem_1_periodic_completion_explicit {A : Type*} [Fintype A] {f : ℤ → A} (hf : IsPeriodic f)
    {X : Set (List A)} (hsub : X ⊆ ShiftFact (PeriodicOrbit f) ∩ NonemptyWords A)
    (hX : IsCode X) :
    CompleteIn (PeriodicOrbit f) X ∨
      ∃ (p : ℕ) (k : ℤ) (m : ℕ),
        IsLeastPeriod f p ∧
        Unbordered (seqBlock f k p) ∧
        1 ≤ m ∧
        wordPower (seqBlock f k p) m ∈ ShiftFact (PeriodicOrbit f) ∩ NonemptyWords A ∧
        wordPower (seqBlock f k p) m ∉ Fact (WordMonoid X) ∧
        IsCode (insert (wordPower (seqBlock f k p) m) X) ∧
        CompleteIn (PeriodicOrbit f) (insert (wordPower (seqBlock f k p) m) X) :=
  PeriodicShiftCodes.theorem_1_periodic_completion_explicit hf hsub hX

/-- **Theorem 1 (finiteness preservation)**: If `X` is finite, the complete code extension `Y`
with at most one added codeword is also finite. -/
theorem theorem_1_periodic_completion_finite {A : Type*} [Fintype A] {f : ℤ → A} (hf : IsPeriodic f)
    {X : Set (List A)} (hsub : X ⊆ ShiftFact (PeriodicOrbit f) ∩ NonemptyWords A)
    (hX : IsCode X) (hfin : X.Finite) :
    ∃ Y : Set (List A),
      X ⊆ Y ∧
      Y ⊆ ShiftFact (PeriodicOrbit f) ∩ NonemptyWords A ∧
      IsCode Y ∧
      CompleteIn (PeriodicOrbit f) Y ∧
      (Y \ X).Subsingleton ∧
      Y.Finite :=
  PeriodicShiftCodes.theorem_1_periodic_completion_finite hf hsub hX hfin

/-- **Example 2 (Section 2)**: Over the binary alphabet `{0, 1}` (`a = 0`, `b = 1`),
for the alternating sequence `(ab)^ℤ` and `X = {aba}`, every unbordered factor of the orbit
occurs in `aba`, `abab ∉ Fact(X*)` (so `X` is incomplete), and `X ∪ {abab}` is a code
complete in the alternating orbit. -/
theorem example_2_alternating_orbit :
    let alt : ℤ → Fin 2 := fun n => if n % 2 = 0 then 0 else 1
    let X : Set (List (Fin 2)) := {[0, 1, 0]}
    HasSeqPeriod alt 2 ∧
    X ⊆ ShiftFact (PeriodicOrbit alt) ∩ NonemptyWords (Fin 2) ∧
    IsCode X ∧
    (∀ u : List (Fin 2), u ∈ ShiftFact (PeriodicOrbit alt) → Unbordered u →
      IsFactor u [0, 1, 0]) ∧
    [0, 1, 0, 1] ∉ Fact (WordMonoid X) ∧
    ¬ CompleteIn (PeriodicOrbit alt) X ∧
    IsCode (insert [0, 1, 0, 1] X) ∧
    CompleteIn (PeriodicOrbit alt) (insert [0, 1, 0, 1] X) := by
  dsimp only
  have halt : (fun n : ℤ => if n % 2 = 0 then (0 : Fin 2) else 1) = abEquivFin2 ∘ altSeq := by
    funext n
    simp only [Function.comp_apply, altSeq]
    split_ifs <;> rfl
  have hX : ({[0, 1, 0]} : Set (List (Fin 2))) = List.map abEquivFin2 '' ex2Code := by
    ext w
    simp [ex2Code, abEquivFin2]
  have hXins : insert ([0, 1, 0, 1] : List (Fin 2)) {[0, 1, 0]} =
      List.map abEquivFin2 '' insert [AB.a, AB.b, AB.a, AB.b] ex2Code := by
    rw [Set.image_insert_eq, ← hX]; rfl
  rw [halt]
  refine ⟨hasSeqPeriod_comp abEquivFin2 altSeq_hasSeqPeriod, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hX]
    rintro _ ⟨w, hw, rfl⟩
    have hw' := ex2Code_subset hw
    refine ⟨(mem_shiftFact_comp_iff abEquivFin2).mpr (by simpa [map_symm_map] using hw'.1), ?_⟩
    simpa [NonemptyWords] using hw'.2
  · rw [hX]
    exact (isCode_image_map_iff abEquivFin2).mpr example2_isCode
  · intro u huS hu
    have hu' := example2_unbordered_in_aba
      ((mem_shiftFact_comp_iff abEquivFin2).mp huS)
      (unbordered_map_symm abEquivFin2 hu)
    have hfac := (isFactor_map_iff abEquivFin2).mpr hu'
    rw [map_map_symm] at hfac
    exact hfac
  · rw [hX, mem_fact_wordMonoid_image_iff]
    exact example2_abab_not_mem_fact
  · rw [hX, completeIn_image_iff]
    exact example2_not_complete
  · rw [hXins]
    exact (isCode_image_map_iff abEquivFin2).mpr example2_insert_abab_isCode
  · rw [hXins, completeIn_image_iff]
    exact example2_insert_abab_complete

/-- **Section 3 (Overlap rigidity)**: If two occurrences of `z = u^m` (`u` unbordered, `m ≥ 1`)
overlap in a common word `w`, their starting positions differ by `ℓ * |u|` with `ℓ < m` and
their union spells `u^(m + ℓ)`. -/
theorem section_3_overlap_rigidity {A : Type*} {u w p₁ s₁ p₂ s₂ : List A} {m : ℕ}
    (hu : Unbordered u) (hm : 1 ≤ m)
    (h₁ : p₁ ++ wordPower u m ++ s₁ = w)
    (h₂ : p₂ ++ wordPower u m ++ s₂ = w)
    (hij : p₁.length ≤ p₂.length)
    (hov : p₂.length < p₁.length + (wordPower u m).length) :
    ∃ ℓ : ℕ, ℓ < m ∧ p₂.length - p₁.length = ℓ * u.length ∧
      (w.drop p₁.length).take ((p₂.length - p₁.length) + (wordPower u m).length) =
        wordPower u (m + ℓ) :=
  PeriodicShiftCodes.wordPower_overlap_mod hu hm h₁ h₂ hij hov

/-- **Lemma 3**: Let `X` be a code, `u` be unbordered, and `m ≥ 1`.
If `u^m ∉ Fact(X*)`, then `X ∪ {u^m}` is a code. -/
theorem lemma_3_insert_unbordered_power {A : Type*} {X : Set (List A)} {u : List A} {m : ℕ}
    (hX : IsCode X) (hu : Unbordered u) (hm : 1 ≤ m)
    (hnot : wordPower u m ∉ Fact (WordMonoid X)) :
    IsCode (insert (wordPower u m) X) :=
  PeriodicShiftCodes.isCode_insert_wordPower_of_unbordered hX hu hm hnot

/-- **Section 3 (Bordered counterexample)**: Over `{0, 1}` (`a = 0`, `b = 1`), for the orbit of
`(ababa)^ℤ` and `X = {b, bab}`, `X` is a code, `ababa ∉ Fact(X*)`, and adjoining the bordered
shortest period word `ababa` destroys unique decipherability. -/
theorem section_3_bordered_counterexample :
    let p5 : ℤ → Fin 2 := fun n =>
      if n.natMod 5 = 0 ∨ n.natMod 5 = 2 ∨ n.natMod 5 = 4 then 0 else 1
    let X : Set (List (Fin 2)) := {[1], [1, 0, 1]}
    HasSeqPeriod p5 5 ∧
    X ⊆ ShiftFact (PeriodicOrbit p5) ∩ NonemptyWords (Fin 2) ∧
    IsCode X ∧
    [0, 1, 0, 1, 0] ∉ Fact (WordMonoid X) ∧
    ¬ IsCode (insert [0, 1, 0, 1, 0] X) := by
  dsimp only
  have hp5 : (fun n : ℤ => if n.natMod 5 = 0 ∨ n.natMod 5 = 2 ∨ n.natMod 5 = 4 then (0 : Fin 2) else 1) =
      abEquivFin2 ∘ p5Seq := by
    funext n
    simp only [Function.comp_apply, p5Seq]
    split_ifs <;> rfl
  have hX : ({[1], [1, 0, 1]} : Set (List (Fin 2))) = List.map abEquivFin2 '' ex3Code := by
    ext w
    simp [ex3Code, abEquivFin2]
  have hXins : insert ([0, 1, 0, 1, 0] : List (Fin 2)) {[1], [1, 0, 1]} =
      List.map abEquivFin2 '' insert p5Word ex3Code := by
    rw [Set.image_insert_eq, ← hX]; rfl
  rw [hp5]
  refine ⟨hasSeqPeriod_comp abEquivFin2 p5Seq_hasSeqPeriod, ?_, ?_, ?_, ?_⟩
  · rw [hX]
    rintro _ ⟨w, hw, rfl⟩
    have hw' := ex3Code_subset hw
    refine ⟨(mem_shiftFact_comp_iff abEquivFin2).mpr (by simpa [map_symm_map] using hw'.1), ?_⟩
    simpa [NonemptyWords] using hw'.2
  · rw [hX]
    exact (isCode_image_map_iff abEquivFin2).mpr counterexample_isCode
  · rw [hX, mem_fact_wordMonoid_image_iff]
    exact counterexample_ababa_not_mem_fact
  · rw [hXins, isCode_image_map_iff]
    exact counterexample_insert_ababa_not_isCode

/-- **Section 5 (Factor length bound)**: For a finite nonempty incomplete code `X` in a periodic
orbit of least period `p` and maximum codeword length `h = maxWordLength X`, we have `p ≥ 2`
and every factor of the orbit occurring in `Fact(X*)` has length at most `h(p + 1) - 2`. -/
theorem section_5_factor_length_bound {A : Type*} {f : ℤ → A} {p : ℕ}
    (hp : IsLeastPeriod f p)
    {X : Finset (List A)} (hne : X.Nonempty)
    (hsub : (↑X : Set (List A)) ⊆ ShiftFact (PeriodicOrbit f) ∩ NonemptyWords A)
    (hX : IsCode (↑X : Set (List A)))
    (hinc : ¬ CompleteIn (PeriodicOrbit f) (↑X : Set (List A))) :
    2 ≤ p ∧
    ∀ w : List A,
      w ∈ ShiftFact (PeriodicOrbit f) →
      w ∈ Fact (WordMonoid (↑X : Set (List A))) →
      w.length ≤ maxWordLength X * (p + 1) - 2 :=
  ⟨PeriodicShiftCodes.leastPeriod_ge_two_of_incomplete hp hsub hne hinc,
   fun _ hwS hwX => PeriodicShiftCodes.factor_wordMonoid_length_le hp hne hsub hX hinc hwS hwX⟩

/-- **Section 5 (Explicit length bound on the added word)**: For a finite nonempty incomplete
code `X` on a periodic orbit of least period `p` and maximum codeword length `h`, one added
power `u^m` of an unbordered least-period word `u` completes `X` with
`|u^m| ≤ (h + 1)p + h - 2`. -/
theorem section_5_length_bound_completion {A : Type*} [Fintype A] {f : ℤ → A} (hf : IsPeriodic f)
    {X : Finset (List A)} (hne : X.Nonempty)
    (hsub : (↑X : Set (List A)) ⊆ ShiftFact (PeriodicOrbit f) ∩ NonemptyWords A)
    (hX : IsCode (↑X : Set (List A)))
    (hinc : ¬ CompleteIn (PeriodicOrbit f) (↑X : Set (List A))) :
    ∃ (p : ℕ) (k : ℤ) (m : ℕ),
      IsLeastPeriod f p ∧
      2 ≤ p ∧
      Unbordered (seqBlock f k p) ∧
      1 ≤ m ∧
      wordPower (seqBlock f k p) m ∈ ShiftFact (PeriodicOrbit f) ∩ NonemptyWords A ∧
      wordPower (seqBlock f k p) m ∉ Fact (WordMonoid (↑X : Set (List A))) ∧
      IsCode (insert (wordPower (seqBlock f k p) m) (↑X : Set (List A))) ∧
      CompleteIn (PeriodicOrbit f) (insert (wordPower (seqBlock f k p) m) (↑X : Set (List A))) ∧
      (wordPower (seqBlock f k p) m).length ≤ (maxWordLength X + 1) * p + maxWordLength X - 2 :=
  PeriodicShiftCodes.theorem_length_bound_completion hf hne hsub hX hinc

/-- **Corollary 4**: Let `S` be a union of `r` periodic orbits over a finite alphabet `A`.
Every code `X ⊆ Fact(S) ∩ A⁺` has a code extension `Y ⊆ Fact(S) ∩ A⁺` complete in `S`
with at most `r` additional codewords. -/
theorem corollary_4_finite_union_completion {A : Type*} [Fintype A] (r : ℕ) (fs : Fin r → (ℤ → A))
    (hper : ∀ i : Fin r, IsPeriodic (fs i))
    {X : Set (List A)}
    (hsub : X ⊆ ShiftFact (⋃ i, PeriodicOrbit (fs i)) ∩ NonemptyWords A)
    (hX : IsCode X) :
    ∃ Y : Set (List A),
      X ⊆ Y ∧
      Y ⊆ ShiftFact (⋃ i, PeriodicOrbit (fs i)) ∩ NonemptyWords A ∧
      IsCode Y ∧
      CompleteIn (⋃ i, PeriodicOrbit (fs i)) Y ∧
      (Y \ X).Finite ∧
      (Y \ X).ncard ≤ r :=
  PeriodicShiftCodes.corollary_4_finite_union_completion_ncard r fs hper hsub hX

end PeriodicShiftCodesPalomar
