module

public import BifixTransformations

@[expose] public section

set_option autoImplicit false

/-!
# Solution: Generating bifix codes in recurrent languages

Proves all 8 Comparator targets of `Challenge.lean` unconditionally from the
`BifixTransformations` library (no `sorry`, no custom axioms).
-/

namespace BifixTransformationsPalomar

open BifixTransformations

/-- **Sections 1-2 (Counting identity, bi-infinite coverage, and strict enclosures)**. -/
theorem counting_and_enclosures {A : Type*} [Fintype A] {F X : Set (List A)}
    (hF : IsRecurrentFactorial F) (hlet : HasLetter F)
    (hfin : X.Finite) (hmax : IsMaximalBifixIn F X)
    {d : ℕ} (hdeg : HasDegree F X d) :
    (∀ v : List A, parseCount X v + occCount X v = v.length + 1) ∧
    (∃ L : ℕ, 0 < L ∧ (∀ x ∈ X, x.length ≤ L) ∧ HasCoverageAt F X L) ∧
    (∃ α : ℤ → A, IsBiInfFor F α ∧
      (∀ z : ℤ, (cellSet X α z).ncard = d) ∧
      (∀ a b : ℤ, a ≤ b → enclCount X α a b + parseCount X (biSlice α a b) = d)) := by
  obtain ⟨L, hLpos, hL⟩ := maxLen_pos_of_maximal_hasLetter hlet hfin hmax
  have hcov : HasCoverageAt F X L := hasCoverage_of_maximal hF hmax hL hLpos
  obtain ⟨α, hα⟩ := exists_biInfFor hF hlet
  have hcell := cellCoverage_eq_degree hmax.1.2 hα hL hcov
  have hcd : (cellSet X α 0).ncard = d := by
    obtain ⟨v₁, hv₁, hf₁⟩ := hcell.2
    obtain ⟨v₂, hv₂, hf₂⟩ := hdeg.2
    have := hdeg.1 v₁ hv₁
    have := hcell.1 v₂ hv₂
    omega
  refine ⟨fun v => parseCount_add_occCount hmax.1.2 v,
    ⟨L, hLpos, hL, hcov⟩,
    ⟨α, hα, fun z => ?_, fun a b hab => enclCount_add_parseCount_eq_degree hmax.1.2 hα hL hcov hdeg hab⟩⟩
  rw [cellSet_ncard_eq hmax.1.2 hα hL hcov z 0, hcd]

/-- **Sections 3-4 (Choosing `w`, no-inversion, assignment tests, context independence,
and exact inverse move)**. -/
theorem inverse_construction_and_tests {A : Type*} [Fintype A] {F X : Set (List A)}
    (hF : IsRecurrentFactorial F) (hlet : HasLetter F)
    (hfin : X.Finite) (hmax : IsMaximalBifixIn F X)
    {d : ℕ} (hdeg : HasDegree F X d)
    (hne : X ≠ uniformLayer F d) :
    ∃ w : List A, IsLongestInternal X w ∧
      parseCount X w < d ∧
      (∃ α : ℤ → A, IsBiInfFor F α ∧
        (∀ i j h₁ l₁ h₂ l₂ : ℤ,
          isInterval X α i j → biSlice α i j = w →
          isInterval X α h₁ l₁ → h₁ < i → j < l₁ →
          isInterval X α h₂ l₂ → h₂ < i → j < l₂ →
          h₁ < h₂ → l₁ < l₂) ∧
        (∀ h l i j : ℤ,
          isInterval X α h l → h < i → j < l →
          isInterval X α i j → biSlice α i j = w →
          (isAssignedCopy X α h l i j ↔ parseCount X (biSlice α h j) = d) ∧
          (isAssignedCopy X α h l i j ↔ parseCount X (biSlice α i l) = parseCount X w + 1))) ∧
      (let B := predecessorSet X d w
       B.Finite ∧
       (∀ p ∈ B, ∃ x ∈ X, p <:+: x) ∧
       IsMaximalBifixIn F B ∧
       HasDegree F B d ∧
       IsProperInternal B w ∧
       modifiedMove F B w = X) := by
  have hne_int := exists_internal_of_ne_uniformLayer hF hlet hfin hmax hdeg hne
  obtain ⟨w, hw⟩ := exists_longestInternal hfin hne_int
  obtain ⟨L, hLpos, hL⟩ := maxLen_pos_of_maximal_hasLetter hlet hfin hmax
  have hcov : HasCoverageAt F X L := hasCoverage_of_maximal hF hmax hL hLpos
  obtain ⟨α, hα⟩ := exists_biInfFor hF hlet
  refine ⟨w, hw, parseCount_internal_lt_degree hmax.1.1 hmax.1.2 hα hL hcov hdeg hw.1,
    ⟨α, hα,
      fun i j h₁ l₁ h₂ l₂ hij hwi he₁ hh₁ hl₁ he₂ hh₂ hl₂ hord =>
        no_inversion_of_longestInternal hmax.1.2 hw hij hwi he₁ hh₁ hl₁ he₂ hh₂ hl₂ hord,
      fun h l i j he hhi hjl hij hwi =>
        ⟨⟨fun ha => ((isAssignedCopy_iff_parseCount_prefix hmax.1.2 hα hL hcov hdeg).mp ha).2.2.2,
          fun hpc => (isAssignedCopy_iff_parseCount_prefix hmax.1.2 hα hL hcov hdeg).mpr ⟨hhi, hjl, hij, hpc⟩⟩,
         isAssignedCopy_iff_parseCount_suffix hmax.1.2 hw hα hL hcov hdeg he hhi hjl hij hwi⟩⟩,
    predecessor_props hF hlet hfin hmax hdeg hw⟩

/-- **Section 6 (Path eq. (5), Single-Move Theorem, containment, `w ∈ B` remark, and
uniformly recurrent degree-preservation iff)**. -/
theorem single_move_theorem {A : Type*} [Fintype A] {F B : Set (List A)}
    (hF : IsRecurrentFactorial F) (hlet : HasLetter F)
    (hBfin : B.Finite) (hBmax : IsMaximalBifixIn F B)
    {d : ℕ} (hBdeg : HasDegree F B d) :
    (∀ w : List A, w ∈ B → modifiedMove F B w = B \ {w}) ∧
    (∀ w : List A, IsProperInternal B w →
      IsBifixCode (modifiedMove F B w) ∧
      (∀ v ∈ F, parseCount (modifiedMove F B w) v + flanklessCount B v w = parseCount B v) ∧
      flanklessCount B w w = 1 ∧
      ({v | ∃ g ∈ kleeneStar (leftQ0 B w), v = g ++ w} =
        {v | ∃ m ∈ kleeneStar (rightQ0 B w), v = w ++ m}) ∧
      ((modifiedMove F B w).Finite ∧ IsMaximalBifixIn F (modifiedMove F B w) ∧
          HasDegree F (modifiedMove F B w) d ↔ (wD0StarIn F B w).Finite) ∧
      (((modifiedMove F B w).Finite ∧ IsMaximalBifixIn F (modifiedMove F B w) ∧
          HasDegree F (modifiedMove F B w) d) →
        ∀ x ∈ B, ∃ y ∈ modifiedMove F B w, x <:+: y) ∧
      (UniformlyRecurrent F → (leftQ1 B w).Nonempty → (rightQ1 B w).Nonempty →
        ((modifiedMove F B w).Finite ∧ IsMaximalBifixIn F (modifiedMove F B w) ∧
          HasDegree F (modifiedMove F B w) d ↔
          ¬ (F ⊆ facOf (kleeneStar (leftQ0 B w)))) ∧
        (HasDegree F (modifiedMove F B w) d ↔
          ¬ (F ⊆ facOf (kleeneStar (leftQ0 B w)))) ∧
        (((modifiedMove F B w).Finite ∧ IsMaximalBifixIn F (modifiedMove F B w) ∧
          HasDegree F (modifiedMove F B w) d) ↔
          HasDegree F (modifiedMove F B w) d))) :=
  ⟨fun _ hwB => (modifiedMove_of_mem hBmax.1.2 hwB).2.2.2.2.2.2,
   fun w hw =>
     ⟨isBifixCode_modifiedMove hBmax.1.2 hw,
      fun _ hvF => parseCount_modifiedMove_add_flankless hF.2.1 hBmax.1.2 hw hvF,
      flanklessCount_w_eq_one hBmax.1.2 hw,
      leftQ0_star_mul_w_eq_w_mul_rightQ0_star w,
      single_move_theorem_proved hF hlet hBfin hBmax hBdeg hw,
      fun hY => containment_of_validMove hF hlet hBfin hBmax hBdeg hw hY,
      fun hUR hG1 hD1 =>
        let hconj := uniformlyRecurrent_degree_preserved_iff hF hUR hlet hBfin hBmax hBdeg hw hG1 hD1
        let hdeg := uniformlyRecurrent_degree_iff hF hUR hlet hBfin hBmax hBdeg hw hG1 hD1
        ⟨hconj, hdeg.1, hdeg.2⟩⟩⟩

/-- **Sections 1 & 7 (Generation Theorem, `F = {[]}` edge case, and quadratic bound on
every valid sequence)**. -/
theorem generation_theorem {A : Type*} [Fintype A] {F T : Set (List A)} {d : ℕ}
    (hF : IsRecurrentFactorial F)
    (hTfin : T.Finite) (hTmax : IsMaximalBifixIn F T) (hTdeg : HasDegree F T d) :
    (¬ HasLetter F → F = {[]} ∧ d = 1 ∧ T = uniformLayer F 1) ∧
    (HasLetter F → 1 ≤ d ∧
      (∃ ws : List (List A),
        ValidMoveChain F d ws (uniformLayer F d) T ∧
        IntermediateWordsIn F (facPlus T) ws (uniformLayer F d) ∧
        ws.length ≤ quadBound hTfin.toFinset) ∧
      (∀ ws : List (List A), ValidMoveChain F d ws (uniformLayer F d) T →
        ws.length ≤ quadBound hTfin.toFinset ∧
        IntermediateWordsIn F (facPlus T) ws (uniformLayer F d))) := by
  have hgen := generation_theorem_proved hF hTfin hTmax hTdeg
  exact ⟨hgen.1, fun hlet =>
    let ⟨hd, hex⟩ := hgen.2 hlet
    ⟨hd, hex, fun _ hws => any_validMoveChain_length_le hF hlet hTfin hTmax hTdeg hws⟩⟩

/-- **Section 7 (Potential bound, factor bound, and polynomial-time target-only algorithm)**. -/
theorem effective_algorithm_and_potential {A : Type*} [Fintype A] [DecidableEq A]
    {F : Set (List A)} (hF : IsRecurrentFactorial F)
    (TL : List (List A)) (hTmax : IsMaximalBifixIn F {x | x ∈ TL})
    {d : ℕ} (hTdeg : HasDegree F {x | x ∈ TL} d) :
    let T := {x | x ∈ TL}
    let ws := targetMoveSeqC TL
    (∀ (_hlet : HasLetter F) (hTfin : T.Finite) (S : Finset (List A)),
      (S : Set (List A)) ⊆ facPlus T → potential S d T ≤ quadBound hTfin.toFinset) ∧
    (∀ S : Finset (List A),
      (S : Set (List A)) ⊆ facPlus T → S.card ≤ totalLen TL * (totalLen TL + 1) / 2) ∧
    degreeC TL = d ∧
    ValidMoveChain F d ws (uniformLayer F d) T ∧
    IntermediateWordsIn F (facPlus T) ws (uniformLayer F d) ∧
    ws.length ≤ quadBoundC TL ∧
    (targetMoveSeqWithCost TL).1 = ws ∧
    (targetMoveSeqWithCost TL).2 ≤ 128 * (totalLen TL + 1) ^ 9 := by
  have hs := targetMoveSeqC_sound hF TL hTmax hTdeg
  have hp := targetMoveSeqWithCost_eq_and_poly TL (fun x hx => hTmax.1.2.1.1 x hx)
  exact ⟨fun hlet hTfin S hS => potential_target_le_quadBound hF hlet hTfin hTmax hTdeg S hS,
    fun S hS => nonempty_factors_card_le TL S hS,
    hs.1, hs.2.1, hs.2.2.1, hs.2.2.2, hp.1, hp.2⟩

/-- **Section 1 (Fibonacci example: why the star matters)**. -/
theorem fibonacci_example :
    let B : Set (List (Fin 2)) := {[0, 0], [0, 1], [1, 0]}
    let T : Set (List (Fin 2)) := {[0], [1, 0, 1], [1, 0, 0, 1]}
    let w : List (Fin 2) := [0]
    IsRecurrentFactorial fibLang ∧
    B.Finite ∧ IsMaximalBifixIn fibLang B ∧ HasDegree fibLang B 2 ∧
    IsProperInternal B w ∧
    leftQ1 B w = {[1]} ∧ rightQ1 B w = {[1]} ∧ rightQ0 B w = {[0]} ∧
    modifiedMove fibLang B w = T ∧
    unstarredMove fibLang B w = {[0], [1, 0, 1]} ∧
    T.Finite ∧ IsMaximalBifixIn fibLang T ∧ HasDegree fibLang T 2 ∧
    (∀ (B' : Set (List (Fin 2))) (w' : List (Fin 2)),
      B'.Finite → IsMaximalBifixIn fibLang B' → HasDegree fibLang B' 2 →
      IsProperInternal B' w' → leftQ0 B' w' = ∅ →
      modifiedMove fibLang B' w' ≠ T) ∧
    (∀ ws : List (List (Fin 2)), ¬ ValidZeroG0Chain fibLang 2 ws B T) :=
  fib_example_proved

/-- **Section 5 (Periodic example with overlapping cuts)**. -/
theorem periodic_overlapping_cuts_example :
    let p : List (Fin 2) := [0, 0, 0, 1]
    let F := periodicLang p
    let X : Set (List (Fin 2)) := {[0, 0], [0, 1, 0, 0, 0, 1], [1, 0, 0, 0, 1, 0]}
    let w : List (Fin 2) := [0, 0]
    let B : Set (List (Fin 2)) := {[0, 1, 0, 0], [0, 0, 0], [0, 0, 1], [1, 0, 0, 0, 1, 0]}
    IsRecurrentFactorial F ∧
    X.Finite ∧ IsMaximalBifixIn F X ∧ HasDegree F X 4 ∧
    IsLongestInternal X w ∧
    isInternalOffset [0, 1, 0, 0, 0, 1] w 2 ∧
    isInternalOffset [0, 1, 0, 0, 0, 1] w 3 ∧
    parseCount X [0, 1, 0, 0] = 4 ∧
    parseCount X [0, 1, 0, 0, 0] = 4 ∧
    (∀ i, isInternalOffset [1, 0, 0, 0, 1, 0] w i →
      parseCount X (List.take (i + w.length) [1, 0, 0, 0, 1, 0]) ≠ 4) ∧
    predecessorSet X 4 w = B ∧
    B.Finite ∧ IsMaximalBifixIn F B ∧ HasDegree F B 4 ∧
    IsProperInternal B w ∧
    modifiedMove F B w = X ∧
    [0, 1, 0, 0, 1] ∉ F :=
  periodic_overlapping_cuts_proved

/-- **Sections 5-6 (Two counterexamples to the unrestricted proposition)**. -/
theorem unrestricted_proposition_counterexamples :
    (let F : Set (List (Fin 2)) := Set.univ
     let B : Set (List (Fin 2)) := {[0, 0], [0, 1], [1, 0], [1, 1]}
     let w : List (Fin 2) := [0]
     let Y : Set (List (Fin 2)) :=
       {[0], [1, 1]} ∪ {v | ∃ m : ℕ, 1 ≤ m ∧ v = 1 :: List.replicate m 0 ++ [1]}
     IsRecurrentFactorial F ∧
     B.Finite ∧ IsMaximalBifixIn F B ∧ HasDegree F B 2 ∧
     IsProperInternal B w ∧
     rightQ0 B w = {[0]} ∧
     modifiedMove F B w = Y ∧
     ¬ Y.Finite) ∧
    (let p : List (Fin 2) := [0, 0, 1]
     let F := periodicLang p
     let B : Set (List (Fin 2)) := {[0, 0, 1], [0, 1, 0, 0], [1, 0]}
     let w : List (Fin 2) := [0]
     let Y : Set (List (Fin 2)) := {[0], [1, 0, 0, 1]}
     IsRecurrentFactorial F ∧
     UniformlyRecurrent F ∧
     (∀ u ∈ F, ∀ v ∈ F, u.length + 2 ≤ v.length → u <:+: v) ∧
     B.Finite ∧ IsMaximalBifixIn F B ∧ HasDegree F B 3 ∧
     IsProperInternal B w ∧
     leftQ0 B w = {[0, 1, 0]} ∧
     leftQ1 B w = {[1]} ∧ rightQ1 B w = {[0, 1]} ∧ rightQ0 B w = {[1, 0, 0]} ∧
     (leftQ1 B w).Nonempty ∧ (rightQ1 B w).Nonempty ∧
     facOf (kleeneStar (leftQ0 B w)) = F ∧
     ¬ (wD0StarIn F B w).Finite ∧
     modifiedMove F B w = Y ∧
     Y.Finite ∧ IsMaximalBifixIn F Y ∧ HasDegree F Y 2 ∧
     (2 : ℕ) < 3) :=
  ⟨counterexample_1_proved, counterexample_2_proved⟩

end BifixTransformationsPalomar
