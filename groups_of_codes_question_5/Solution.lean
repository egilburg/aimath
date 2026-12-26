module

public import GroupsOfCodesQuestion5

@[expose] public section

set_option autoImplicit false

/-!
# Palomar Solution for *Groups of codes: Local degree and the Frobenius question*

Supplies complete, unconditional proofs of all 8 headline declarations from
`Challenge.lean`, using only the standard Lean axioms `propext`, `Quot.sound`,
and `Classical.choice`, with zero `sorry`.
-/

namespace GroupsOfCodesQuestion5Palomar

open GroupsOfCodesQuestion5

/-- **Section 2 (Faithful local action)**: For any finite code `X`, any trim unambiguous
one-root automaton `A` for `X*`, and any idempotent `e` in its transition monoid, the state
space and fixed-point set `Fix(e)` are finite, every `h ∈ H_e` restricts to a unique
permutation on `Fix(e)`, this restriction is faithful on `H_e`, and the induced permutations
`G_e` form a subgroup of `Equiv.Perm (Fix(e))`. -/
theorem local_group_faithful_action {α Q : Type*}
    (X : Finset (List α)) (hcode : IsCode (X : Set (List α)))
    (A : LetterAutomaton α Q) (htrim : IsTrimUnambiguousFor A (X : Set (List α)))
    (e : Q → Q → Prop) (he : IsIdempotent A e) :
    Finite Q ∧
    (fixSet e).Finite ∧
    (∀ h : Q → Q → Prop, InHClass A e h →
      ∃! σ : Equiv.Perm (fixSet e), ∀ p q : fixSet e, h p.1 q.1 ↔ q = σ p) ∧
    (∀ h₁ h₂ : Q → Q → Prop, InHClass A e h₁ → InHClass A e h₂ →
      (∀ p q : fixSet e, h₁ p.1 q.1 ↔ h₂ p.1 q.1) → h₁ = h₂) ∧
    IsLocalPerm A e 1 ∧
    (∀ σ τ, IsLocalPerm A e σ → IsLocalPerm A e τ → IsLocalPerm A e (σ * τ)) ∧
    (∀ σ, IsLocalPerm A e σ → IsLocalPerm A e σ⁻¹) :=
  local_group_faithful_action_thm X hcode A htrim e he

/-- **Theorem A (Question 5b — sharp upper bound)**: For any finite code `X` of cardinality `n`,
any trim unambiguous one-root automaton `A` for `X*`, and any idempotent `e` in its transition
monoid such that `φ⁻¹(H_e)` is not contained in the powers of one word, the local permutation
group `G_e` on `Fix(e)` has degree `|Fix(e)| ≤ max(0, n - 1)`. -/
theorem theorem_A_local_degree_bound {α Q : Type*}
    (X : Finset (List α)) (hcode : IsCode (X : Set (List α)))
    (A : LetterAutomaton α Q) (htrim : IsTrimUnambiguousFor A (X : Set (List α)))
    (e : Q → Q → Prop) (he : IsIdempotent A e) (hnc : IsNonCyclicPreimage A e) :
    (fixSet e).Finite ∧ ((fixSet e).ncard : ℤ) ≤ max 0 ((X.card : ℤ) - 1) :=
  theorem_A_local_degree_bound_thm X hcode A htrim e he hnc

/-- **Theorem A (Question 5b — empty-code failure and binary equality for every `n`)**:
Over the binary alphabet `Fin 2`, the empty code (`n = 0`) attains degree `0 > -1` on its
one-state automaton with non-cyclic `φ⁻¹(H_0)`, and for every `n : ℕ` there exists a finite
binary code `X` of cardinality `n` attaining `|Fix(e)| = max(0, n - 1)` on its flower
automaton with non-cyclic `φ⁻¹(H_e)`. -/
theorem theorem_A_empty_code_and_small_sharpness :
    (∃ e : FlowerState (∅ : Set (List (Fin 2))) → FlowerState (∅ : Set (List (Fin 2))) → Prop,
      IsTrimUnambiguousFor (flowerAutomaton (∅ : Set (List (Fin 2)))) (∅ : Set (List (Fin 2))) ∧
      IsIdempotent (flowerAutomaton (∅ : Set (List (Fin 2)))) e ∧
      IsNonCyclicPreimage (flowerAutomaton (∅ : Set (List (Fin 2)))) e ∧
      (fixSet e).ncard = 0 ∧
      ((fixSet e).ncard : ℤ) > (0 : ℤ) - 1) ∧
    ∀ n : ℕ, ∃ X : Finset (List (Fin 2)),
      IsCode (X : Set (List (Fin 2))) ∧
      X.card = n ∧
      IsTrimUnambiguousFor (flowerAutomaton (X : Set (List (Fin 2)))) (X : Set (List (Fin 2))) ∧
      ∃ e : FlowerState (X : Set (List (Fin 2))) → FlowerState (X : Set (List (Fin 2))) → Prop,
        IsIdempotent (flowerAutomaton (X : Set (List (Fin 2)))) e ∧
        IsNonCyclicPreimage (flowerAutomaton (X : Set (List (Fin 2)))) e ∧
        ((fixSet e).ncard : ℤ) = max 0 ((n : ℤ) - 1) :=
  theorem_A_empty_code_and_small_sharpness_thm

/-- **Section 4 (Explicit binary sharpness family `X_d`)**: For every `d ≥ 2`, the explicit
binary code `X_d = {a, a b^d a} ∪ {b^i a b^(d-i) : 1 ≤ i < d}` is a code of cardinality
`d + 1` that is neither prefix nor suffix, and on its flower automaton there is an idempotent
`e` with non-cyclic `φ⁻¹(H_e)` and `|Fix(e)| = d`. -/
theorem theorem_A_explicit_sharpness_family (d : ℕ) (hd : 2 ≤ d) :
    IsCode (sharpCode d : Set (List (Fin 2))) ∧
    (sharpCode d).card = d + 1 ∧
    ¬ IsPrefixCode (sharpCode d : Set (List (Fin 2))) ∧
    ¬ IsSuffixCode (sharpCode d : Set (List (Fin 2))) ∧
    IsTrimUnambiguousFor
      (flowerAutomaton (sharpCode d : Set (List (Fin 2))))
      (sharpCode d : Set (List (Fin 2))) ∧
    ∃ e,
      IsIdempotent (flowerAutomaton (sharpCode d : Set (List (Fin 2)))) e ∧
      IsNonCyclicPreimage (flowerAutomaton (sharpCode d : Set (List (Fin 2)))) e ∧
      (fixSet e).ncard = d :=
  theorem_A_explicit_sharpness_family_thm d hd

/-- **Section 5 (Flower vs. proper-prefix decoder identification)**: For any finite maximal
prefix code `X` over a finite nonempty alphabet `α`, the flower automaton is trim and
unambiguous for `X*`, no word induces the empty relation, every idempotent has relation rank
`|Fix(e)|`, both minimum-rank flower idempotents and minimum-rank decoder images exist, and
for every minimum-rank idempotent `e` and every minimum image `I`, the local flower group
`G_e` is permutation-isomorphic to the decoder group `G(X)` on `I`. -/
theorem section_5_flower_decoder_identification {α : Type*}
    [Fintype α] [Nonempty α] [DecidableEq α]
    (X : Finset (List α)) (hmax : IsMaximalPrefixCode (X : Set (List α))) :
    IsTrimUnambiguousFor (flowerAutomaton (X : Set (List α))) (X : Set (List α)) ∧
    (∀ w : List α, ∃ p q, pathRel (flowerAutomaton (X : Set (List α))) w p q) ∧
    (∀ e, IsIdempotent (flowerAutomaton (X : Set (List α))) e →
      HasUnambigFactorization e (fixSet e).ncard ∧
      ∀ r, HasUnambigFactorization e r → (fixSet e).ncard ≤ r) ∧
    (∃ e, IsMinRankIdempotent (flowerAutomaton (X : Set (List α))) e) ∧
    (∃ I, IsMinImage X I) ∧
    (∀ e I,
      IsMinRankIdempotent (flowerAutomaton (X : Set (List α))) e →
      IsMinImage X I →
      IsPermIso
        {σ : Equiv.Perm (fixSet e) | IsLocalPerm (flowerAutomaton (X : Set (List α))) e σ}
        {σ : Equiv.Perm I | IsDecoderPerm X I σ}) :=
  section_5_flower_decoder_identification_thm X hmax

/-- **Section 6 (Kraft–McMillan inequality and maximality criterion)**: For any finite code
`X` over a finite nonempty alphabet `α` of size `q`, `∑_{x ∈ X} q^{-|x|} ≤ 1`, and equality
forces `X` to be maximal even among all codes. -/
theorem section_6_kraft_mcmillan_maximality {α : Type*}
    [Fintype α] [Nonempty α] [DecidableEq α]
    (X : Finset (List α)) (hcode : IsCode (X : Set (List α))) :
    (∑ x ∈ X, ((Fintype.card α : ℚ)⁻¹) ^ x.length) ≤ 1 ∧
    ((∑ x ∈ X, ((Fintype.card α : ℚ)⁻¹) ^ x.length) = 1 →
      IsMaximalCode (X : Set (List α))) :=
  section_6_kraft_mcmillan_maximality_thm X hcode

/-- **Theorem B (Question 5c — Frobenius exclusion for degree `d ≥ 4`)**: No finite maximal
prefix code `X` over a finite nonempty alphabet `α` has a Frobenius global group `G(X)` of
degree `d ≥ 4` (equivalently on its proper-prefix decoder or on its flower automaton). In
particular, no finite maximal prefix code has global group permutation-isomorphic to `D_5`
acting on five points. -/
theorem theorem_B_no_frobenius_group_ge_four {α : Type*}
    [Fintype α] [Nonempty α] [DecidableEq α]
    (X : Finset (List α)) (hmax : IsMaximalPrefixCode (X : Set (List α))) :
    (∀ I, IsMinImage X I → 4 ≤ I.card →
      ¬ IsFrobeniusAction {σ : Equiv.Perm I | IsDecoderPerm X I σ}) ∧
    (∀ e, IsMinRankIdempotent (flowerAutomaton (X : Set (List α))) e → 4 ≤ (fixSet e).ncard →
      ¬ IsFrobeniusAction
        {σ : Equiv.Perm (fixSet e) | IsLocalPerm (flowerAutomaton (X : Set (List α))) e σ}) ∧
    (∀ I, IsMinImage X I →
      ¬ IsPermIso {σ : Equiv.Perm I | IsDecoderPerm X I σ} dihedral5Action) :=
  theorem_B_no_frobenius_group_ge_four_thm X hmax

/-- **Section 9 (Sharpness at degree three)**: The explicit 9-word binary code
`{ab, aaa, aaba, aabb, baa, baba, babb, bba, bbb}` is a maximal bifix code (indeed maximal
among all codes) whose global group `G(X)` realizes the Frobenius action of `S_3` on three
points. -/
theorem section_9_degree_three_sharpness :
    degreeThreeBifixCode.card = 9 ∧
    IsBifixCode (degreeThreeBifixCode : Set (List (Fin 2))) ∧
    IsMaximalCode (degreeThreeBifixCode : Set (List (Fin 2))) ∧
    IsMaximalPrefixCode (degreeThreeBifixCode : Set (List (Fin 2))) ∧
    IsMaximalBifixCode (degreeThreeBifixCode : Set (List (Fin 2))) ∧
    ∃ I : Finset (List (Fin 2)),
      IsMinImage degreeThreeBifixCode I ∧
      I.card = 3 ∧
      (∀ σ : Equiv.Perm I, IsDecoderPerm degreeThreeBifixCode I σ) ∧
      IsFrobeniusAction {σ : Equiv.Perm I | IsDecoderPerm degreeThreeBifixCode I σ} :=
  section_9_degree_three_sharpness_thm

end GroupsOfCodesQuestion5Palomar
