module

public import PeriodicShiftCodes.Lyndon
public import Mathlib.Data.Set.Card

@[expose] public section

/-!
# Completion Theorems (Theorem 1 and Corollary 4)

This module formalizes:
- **Theorem 1** (`theorem_1_periodic_completion` and explicit variant
  `theorem_1_periodic_completion_explicit`):
  Let `S` be the orbit of a periodic sequence over a finite alphabet `A`, and let
  `X ⊆ Fact(S) ∩ A⁺` be a code. Then there is a code `Y` with `X ⊆ Y ⊆ Fact(S) ∩ A⁺`,
  complete in `S`, such that `Y \ X` has at most one element (`(Y \ X).Subsingleton`).
  Moreover, when `X` is incomplete in `S`, the added codeword can be chosen as a power
  `u^m` (`m ≥ 1`) of an unbordered period word `u` of `S`.
- **Corollary 4** (`corollary_4_finite_union_completion` and `Set.ncard` variant):
  Let `S` be a union of `r` periodic orbits. Every code `X ⊆ Fact(S) ∩ A⁺` has an
  extension `Y` complete in `S` with at most `r` additional codewords, all in `Fact(S)`.
-/

set_option autoImplicit false

namespace PeriodicShiftCodes

section Theorem1

variable {A : Type*}

/-- Helper: `wordPower (wordPower u m) n = wordPower u (n * m)`. -/
theorem wordPower_wordPower (u : List A) (m n : ℕ) :
    wordPower (wordPower u m) n = wordPower u (n * m) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [wordPower_succ, ih, Nat.succ_mul, Nat.add_comm, wordPower_add]

theorem completeIn_insert_wordPower_of_periodWord {f : ℤ → A} {p : ℕ}
    (hp : HasSeqPeriod f p) (k : ℤ) {X : Set (List A)} {m : ℕ} (hm : 1 ≤ m) :
    CompleteIn (PeriodicOrbit f) (insert (wordPower (seqBlock f k p) m) X) := by
  intro v hv
  rw [mem_shiftFact_periodicOrbit_iff_factor_wordPower hp k] at hv
  rcases hv with ⟨n, _, hfac⟩
  have hmem : wordPower (seqBlock f k p) (n * m) ∈ WordMonoid (insert (wordPower (seqBlock f k p) m) X) := by
    rw [← wordPower_wordPower]
    exact wordPower_mem_wordMonoid (mem_wordMonoid_of_mem (Set.mem_insert _ _)) n
  have hn_le : n ≤ n * m := Nat.le_mul_of_pos_right n hm
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hn_le
  have hfac2 : IsFactor (wordPower (seqBlock f k p) n) (wordPower (seqBlock f k p) (n * m)) := by
    rw [ht, wordPower_add]
    exact isFactor_append_left _ _
  exact ⟨wordPower (seqBlock f k p) (n * m), hmem, hfac.trans hfac2⟩

/-- **Theorem 1** (explicit witness form): -/
theorem theorem_1_periodic_completion_explicit [Fintype A] {f : ℤ → A} (hf : IsPeriodic f)
    {X : Set (List A)} (_hsub : X ⊆ ShiftFact (PeriodicOrbit f) ∩ NonemptyWords A)
    (hX : IsCode X) :
    CompleteIn (PeriodicOrbit f) X ∨
      ∃ (p : ℕ) (k : ℤ) (m : ℕ),
        IsLeastPeriod f p ∧
        Unbordered (seqBlock f k p) ∧
        1 ≤ m ∧
        wordPower (seqBlock f k p) m ∈ ShiftFact (PeriodicOrbit f) ∩ NonemptyWords A ∧
        wordPower (seqBlock f k p) m ∉ Fact (WordMonoid X) ∧
        IsCode (insert (wordPower (seqBlock f k p) m) X) ∧
        CompleteIn (PeriodicOrbit f) (insert (wordPower (seqBlock f k p) m) X) := by
  by_cases hcomp : CompleteIn (PeriodicOrbit f) X
  · exact Or.inl hcomp
  · right
    have hnot : ∃ w ∈ ShiftFact (PeriodicOrbit f), w ∉ Fact (WordMonoid X) := by
      by_contra hall
      push Not at hall
      exact hcomp hall
    rcases hnot with ⟨w, hw_fact, hw_not⟩
    obtain ⟨p, k, u, hp, rfl, _, hu_unb⟩ := exists_unbordered_least_period_word hf
    rw [mem_shiftFact_periodicOrbit_iff_factor_wordPower hp.1 k] at hw_fact
    rcases hw_fact with ⟨m, hm, hfac⟩
    have hm_not : wordPower (seqBlock f k p) m ∉ Fact (WordMonoid X) := fun hmem =>
      hw_not (mem_fact_of_isFactor hfac hmem)
    have hm_mem : wordPower (seqBlock f k p) m ∈ ShiftFact (PeriodicOrbit f) ∩ NonemptyWords A :=
      ⟨wordPower_seqBlock_mem_shiftFact hp.1 k m, wordPower_ne_nil hu_unb.1 hm⟩
    exact ⟨p, k, m, hp, hu_unb, hm, hm_mem, hm_not,
      isCode_insert_wordPower_of_unbordered hX hu_unb hm hm_not,
      completeIn_insert_wordPower_of_periodWord hp.1 k hm⟩

/-- **Theorem 1** (manuscript statement): -/
theorem theorem_1_periodic_completion [Fintype A] {f : ℤ → A} (hf : IsPeriodic f)
    {X : Set (List A)} (hsub : X ⊆ ShiftFact (PeriodicOrbit f) ∩ NonemptyWords A)
    (hX : IsCode X) :
    ∃ Y : Set (List A),
      X ⊆ Y ∧
      Y ⊆ ShiftFact (PeriodicOrbit f) ∩ NonemptyWords A ∧
      IsCode Y ∧
      CompleteIn (PeriodicOrbit f) Y ∧
      (Y \ X).Subsingleton := by
  rcases theorem_1_periodic_completion_explicit hf hsub hX with hcomp | ⟨p, k, m, _, _, _, hm_mem, _, hcode, hcomp⟩
  · refine ⟨X, Set.Subset.rfl, hsub, hX, hcomp, ?_⟩
    simp
  · refine ⟨insert (wordPower (seqBlock f k p) m) X, Set.subset_insert _ _,
      Set.insert_subset_iff.mpr ⟨hm_mem, hsub⟩, hcode, hcomp, ?_⟩
    intro a ha b hb
    rcases ha with ⟨rfl | haX, hna⟩
    · rcases hb with ⟨rfl | hbX, hnb⟩
      · rfl
      · exact absurd hbX hnb
    · exact absurd haX hna

/-- Note: Theorem 1 preserves finiteness of `X` because `Y` adds at most one word. -/
theorem theorem_1_periodic_completion_finite [Fintype A] {f : ℤ → A} (hf : IsPeriodic f)
    {X : Set (List A)} (hsub : X ⊆ ShiftFact (PeriodicOrbit f) ∩ NonemptyWords A)
    (hX : IsCode X) (hfin : X.Finite) :
    ∃ Y : Set (List A),
      X ⊆ Y ∧
      Y ⊆ ShiftFact (PeriodicOrbit f) ∩ NonemptyWords A ∧
      IsCode Y ∧
      CompleteIn (PeriodicOrbit f) Y ∧
      (Y \ X).Subsingleton ∧
      Y.Finite := by
  rcases theorem_1_periodic_completion_explicit hf hsub hX with hcomp | ⟨p, k, m, _, _, _, hm_mem, _, hcode, hcomp⟩
  · exact ⟨X, Set.Subset.rfl, hsub, hX, hcomp, by simp, hfin⟩
  · refine ⟨insert (wordPower (seqBlock f k p) m) X, Set.subset_insert _ _,
      Set.insert_subset_iff.mpr ⟨hm_mem, hsub⟩, hcode, hcomp, ?_, hfin.insert _⟩
    intro a ha b hb
    rcases ha with ⟨rfl | haX, hna⟩
    · rcases hb with ⟨rfl | hbX, hnb⟩
      · rfl
      · exact absurd hbX hnb
    · exact absurd haX hna

end Theorem1

section Corollary4

variable {A : Type*}

/-- Distributivity of `ShiftFact` over indexed unions of shifts:
`ShiftFact (⋃ i, S i) = ⋃ i, ShiftFact (S i)`. -/
theorem shiftFact_iUnion {ι : Type*} (S : ι → Set (ℤ → A)) :
    ShiftFact (⋃ i, S i) = ⋃ i, ShiftFact (S i) := by
  ext w
  simp only [ShiftFact, Set.mem_ofPred_eq, Set.mem_iUnion]
  exact ⟨fun ⟨g, ⟨i, hg⟩, start, hw⟩ => ⟨i, g, hg, start, hw⟩,
    fun ⟨i, g, hg, start, hw⟩ => ⟨g, ⟨i, hg⟩, start, hw⟩⟩

/-- Completeness in an indexed union `⋃ i, S i` holds iff completeness holds in each `S i`. -/
theorem completeIn_iUnion_iff {ι : Type*} (S : ι → Set (ℤ → A)) (X : Set (List A)) :
    CompleteIn (⋃ i, S i) X ↔ ∀ i, CompleteIn (S i) X := by
  simp [CompleteIn, shiftFact_iUnion, Set.iUnion_subset_iff]

/-- Crucial modularity step in Corollary 4: -/
theorem exists_single_orbit_extension [Fintype A] {f : ℤ → A} (hf : IsPeriodic f)
    {X : Set (List A)} (hX : IsCode X) :
    ∃ Y : Set (List A),
      X ⊆ Y ∧
      (Y \ X) ⊆ ShiftFact (PeriodicOrbit f) ∩ NonemptyWords A ∧
      IsCode Y ∧
      CompleteIn (PeriodicOrbit f) Y ∧
      (Y \ X).Subsingleton := by
  by_cases hcomp : CompleteIn (PeriodicOrbit f) X
  · exact ⟨X, Set.Subset.rfl, by simp, hX, hcomp, by simp⟩
  · have hnot : ∃ w ∈ ShiftFact (PeriodicOrbit f), w ∉ Fact (WordMonoid X) := by
      by_contra hall
      push Not at hall
      exact hcomp hall
    rcases hnot with ⟨w, hw_fact, hw_not⟩
    obtain ⟨p, k, u, hp, rfl, _, hu_unb⟩ := exists_unbordered_least_period_word hf
    rw [mem_shiftFact_periodicOrbit_iff_factor_wordPower hp.1 k] at hw_fact
    rcases hw_fact with ⟨m, hm, hfac⟩
    have hm_not : wordPower (seqBlock f k p) m ∉ Fact (WordMonoid X) := fun hmem =>
      hw_not (mem_fact_of_isFactor hfac hmem)
    have hm_mem : wordPower (seqBlock f k p) m ∈ ShiftFact (PeriodicOrbit f) ∩ NonemptyWords A :=
      ⟨wordPower_seqBlock_mem_shiftFact hp.1 k m, wordPower_ne_nil hu_unb.1 hm⟩
    refine ⟨insert (wordPower (seqBlock f k p) m) X, Set.subset_insert _ _, ?_,
      isCode_insert_wordPower_of_unbordered hX hu_unb hm hm_not,
      completeIn_insert_wordPower_of_periodWord hp.1 k hm, ?_⟩
    · intro x hx
      rcases hx with ⟨rfl | hxX, hnx⟩
      · exact hm_mem
      · exact absurd hxX hnx
    · intro a ha b hb
      rcases ha with ⟨rfl | haX, hna⟩
      · rcases hb with ⟨rfl | hbX, hnb⟩
        · rfl
        · exact absurd hbX hnb
      · exact absurd haX hna

/-- Inductive helper for Corollary 4 over `k : ℕ` periodic sequences `fs : Fin k → (ℤ → A)`:
adds a `Finset (List A)` of cardinality at most `k` consisting of words in `ShiftFact (⋃ i, PeriodicOrbit (fs i)) ∩ NonemptyWords A`. -/
theorem corollary_4_induction [Fintype A] (r : ℕ) (fs : Fin r → (ℤ → A))
    (hper : ∀ i : Fin r, IsPeriodic (fs i))
    {X : Set (List A)} (hX : IsCode X) :
    ∃ F : Finset (List A),
      F.card ≤ r ∧
      (↑F : Set (List A)) ⊆ ShiftFact (⋃ i, PeriodicOrbit (fs i)) ∩ NonemptyWords A ∧
      IsCode (X ∪ (↑F : Set (List A))) ∧
      CompleteIn (⋃ i, PeriodicOrbit (fs i)) (X ∪ (↑F : Set (List A))) := by
  classical
  induction r with
  | zero =>
    refine ⟨∅, by simp, by simp, by simpa using hX, ?_⟩
    rw [completeIn_iUnion_iff]
    intro i
    exact Fin.elim0 i
  | succ r ih =>
    let fs' : Fin r → (ℤ → A) := fun i => fs i.castSucc
    have hper' : ∀ i : Fin r, IsPeriodic (fs' i) := fun i => hper i.castSucc
    obtain ⟨F, hFcard, hFsub, hFcode, hFcomp⟩ := ih fs' hper'
    obtain ⟨Y, hXY, hYdiff, hYcode, hYcomp, hYsub⟩ :=
      exists_single_orbit_extension (hper (Fin.last r)) hFcode
    have hUnionSub : ShiftFact (⋃ i, PeriodicOrbit (fs' i)) ⊆ ShiftFact (⋃ i, PeriodicOrbit (fs i)) := by
      rw [shiftFact_iUnion, shiftFact_iUnion]
      intro w hw
      rw [Set.mem_iUnion] at hw ⊢
      rcases hw with ⟨i, hi⟩
      exact ⟨i.castSucc, hi⟩
    have hLastSub : ShiftFact (PeriodicOrbit (fs (Fin.last r))) ⊆ ShiftFact (⋃ i, PeriodicOrbit (fs i)) := by
      rw [shiftFact_iUnion]
      intro w hw
      exact Set.mem_iUnion.mpr ⟨Fin.last r, hw⟩
    by_cases hYeq : Y \ (X ∪ (↑F : Set (List A))) = ∅
    · have hYeq' : Y = X ∪ (↑F : Set (List A)) := Set.Subset.antisymm (fun x hx => by
        by_contra hnx
        have : x ∈ Y \ (X ∪ (↑F : Set (List A))) := ⟨hx, hnx⟩
        rw [hYeq] at this
        exact this) hXY
      rw [hYeq'] at hYcomp
      refine ⟨F, Nat.le_succ_of_le hFcard, fun w hw => ⟨hUnionSub (hFsub hw).1, (hFsub hw).2⟩, hFcode, ?_⟩
      rw [completeIn_iUnion_iff] at hFcomp ⊢
      intro i
      induction i using Fin.lastCases with
      | last => exact hYcomp
      | cast j => exact hFcomp j
    · obtain ⟨z, hz_diff⟩ := Set.ne_empty_iff_nonempty.mp hYeq
      have hY_ins : Y = insert z (X ∪ (↑F : Set (List A))) := by
        ext w
        constructor
        · intro hw
          by_cases hmem : w ∈ X ∪ (↑F : Set (List A))
          · exact Or.inr hmem
          · exact Or.inl (hYsub ⟨hw, hmem⟩ hz_diff)
        · rintro (rfl | hw)
          · exact hz_diff.1
          · exact hXY hw
      refine ⟨insert z F, ?_, ?_, ?_, ?_⟩
      · calc
          (insert z F).card ≤ F.card + 1 := Finset.card_insert_le z F
          _ ≤ r + 1 := Nat.add_le_add_right hFcard 1
      · intro w hw
        simp only [Finset.coe_insert, Set.mem_insert_iff] at hw
        rcases hw with rfl | hwF
        · have hz_mem := hYdiff hz_diff
          exact ⟨hLastSub hz_mem.1, hz_mem.2⟩
        · exact ⟨hUnionSub (hFsub hwF).1, (hFsub hwF).2⟩
      · have heq_set : X ∪ (↑(insert z F) : Set (List A)) = Y := by
          rw [hY_ins, Finset.coe_insert, Set.union_insert]
        rwa [heq_set]
      · have heq_set : X ∪ (↑(insert z F) : Set (List A)) = Y := by
          rw [hY_ins, Finset.coe_insert, Set.union_insert]
        rw [heq_set, completeIn_iUnion_iff]
        rw [completeIn_iUnion_iff] at hFcomp
        intro i
        induction i using Fin.lastCases with
        | last => exact hYcomp
        | cast j => exact Set.Subset.trans (hFcomp j) (fact_mono (wordMonoid_mono hXY))

/-- **Corollary 4** (manuscript, Finset-witness form): -/
theorem corollary_4_finite_union_completion [Fintype A] (r : ℕ) (fs : Fin r → (ℤ → A))
    (hper : ∀ i : Fin r, IsPeriodic (fs i))
    {X : Set (List A)}
    (hsub : X ⊆ ShiftFact (⋃ i, PeriodicOrbit (fs i)) ∩ NonemptyWords A)
    (hX : IsCode X) :
    ∃ (Y : Set (List A)) (F : Finset (List A)),
      Y = X ∪ (↑F : Set (List A)) ∧
      F.card ≤ r ∧
      X ⊆ Y ∧
      Y ⊆ ShiftFact (⋃ i, PeriodicOrbit (fs i)) ∩ NonemptyWords A ∧
      IsCode Y ∧
      CompleteIn (⋃ i, PeriodicOrbit (fs i)) Y := by
  obtain ⟨F, hcard, hFsub, hcode, hcomp⟩ := corollary_4_induction r fs hper hX
  exact ⟨X ∪ (↑F : Set (List A)), F, rfl, hcard, Set.subset_union_left,
    Set.union_subset hsub hFsub, hcode, hcomp⟩

/-- **Corollary 4** (`Set.ncard` variant matching `(Y \ X).ncard ≤ r`): -/
theorem corollary_4_finite_union_completion_ncard [Fintype A] (r : ℕ) (fs : Fin r → (ℤ → A))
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
      (Y \ X).ncard ≤ r := by
  obtain ⟨Y, F, rfl, hcard, hXY, hYsub, hcode, hcomp⟩ :=
    corollary_4_finite_union_completion r fs hper hsub hX
  have hdiff_sub : (X ∪ (↑F : Set (List A))) \ X ⊆ (↑F : Set (List A)) := by
    intro w hw
    rcases hw with ⟨hwX | hwF, hnwX⟩
    · exact absurd hwX hnwX
    · exact hwF
  have hfin : ((X ∪ (↑F : Set (List A))) \ X).Finite := F.finite_toSet.subset hdiff_sub
  have hncard : ((X ∪ (↑F : Set (List A))) \ X).ncard ≤ r := by
    calc
      ((X ∪ (↑F : Set (List A))) \ X).ncard ≤ (↑F : Set (List A)).ncard :=
        Set.ncard_le_ncard hdiff_sub F.finite_toSet
      _ = F.card := Set.ncard_coe_finset F
      _ ≤ r := hcard
  exact ⟨X ∪ (↑F : Set (List A)), hXY, hYsub, hcode, hcomp, hfin, hncard⟩

end Corollary4

end PeriodicShiftCodes
