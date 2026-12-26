module

public import DeFeliceLetterCode.Defs
public import DeFeliceLetterCode.TwoTermFactor
public import DeFeliceLetterCode.Witness
public import DeFeliceLetterCode.WitnessObstruction
public import DeFeliceLetterCode.LowerBound
public import DeFeliceLetterCode.LargerAlphabets

@[expose] public section

/-!
# De Felice's Problem 3.1 on Factorizing Codes (`DeFeliceLetterCode`)

Complete, self-contained Lean 4 formalization of *A Counterexample to De Felice's Problem
on Factorizing Codes*, including
a from-scratch proof of De Felice's 2000 two-term-factor theorem
(`DeFeliceLetterCode.TwoTermFactor`) and the general sharp minimum `1 + 12(q - 1)` for all
finite alphabets of size `q ≥ 2` without any single-letter codeword hypothesis on the lower
bound (`DeFeliceLetterCode.LowerBound`).

## Public Results Exported
- `thm_main` (Theorem 1 / `thm:main`): for every finite alphabet of size `q ≥ 2`, sharp
  minimum `1 + 12(q - 1)` among all positively factorizing codes (both positive and signed
  substitutions, both orientations), attained for every prescribed letter; plus the unary
  singleton characterization for `q = 1`.
- `thm_sharp_minimum`, `thm_binary_sharp_minimum`, `thm_larger_alphabets`,
  `unary_letter_code_eq_singleton`.
- `lem_unique` / `C₁₃_unique_factorization` (Lemma 2 / `lem:unique`): uniqueness of
  normalized integral factors for the 13-word binary witness `C₁₃`.
- `generatedPos_of_right_factor_one_add_word`, `generatedPos_of_left_factor_one_add_word`,
  `generatedPos_of_factor_card_two` (self-contained proof of De Felice's two-term-factor theorem).
- `generatedPos_of_prefixClosed_left`, `generatedPos_of_suffixClosed_right`,
  `three_by_three_generatedPos`, `general_lt_min_generatedPos` (general lower bound).
- `P₁₃_irreducible`, `S₁₃_irreducible`, `C₁₃_not_comp_step`, `C₁₃_not_substRight_step`,
  `C₁₃_not_substLeft_step`, `C₁₃_not_generatedSigned`, `C₁₃_not_generatedPos`.
-/

set_option autoImplicit false

open BinaryNonfreeFactorization BoundedCodeFactors ReutenauerFactorization

namespace DeFeliceLetterCode

/-- **Lemma 2 (`lem:unique`)**: Alias for `C₁₃_unique_factorization`. -/
abbrev lem_unique := @C₁₃_unique_factorization

/-- The lifted witness over any finite alphabet `B` with distinct `a₀ ≠ b₀` is outside
`GeneratedSigned` (hence outside `GeneratedPos`). -/
theorem liftedWitness_not_generatedSigned {B : Type*} [Fintype B] {a₀ b₀ : B} (hab : a₀ ≠ b₀) :
    ¬ GeneratedSigned (liftedWitness a₀ b₀) :=
  liftedWitness_not_generatedSigned_of hab C₁₃_not_generatedSigned

/-- **Theorem 1 (prescribed-letter minimizing witnesses)**: For every finite alphabet `B` of
size `q ≥ 2` and every prescribed letter `a₀ : B`, there is a finite maximal positively
factorizing code containing `[a₀]` of size `1 + 12(q - 1)` outside both `GeneratedPos` and
`GeneratedSigned`. -/
theorem thm_larger_alphabets {B : Type*} [Fintype B] (hq : 2 ≤ Fintype.card B) (a₀ : B) :
    ∃ C : Set (List B), C.Finite ∧ IsMaximalCode C ∧ PosFactorizing C ∧
      [a₀] ∈ C ∧ C.ncard = 1 + 12 * (Fintype.card B - 1) ∧
      ¬ GeneratedPos C ∧ ¬ GeneratedSigned C :=
  thm_larger_alphabets_of C₁₃_not_generatedSigned hq a₀

/-- **Theorem 1 (general sharp minimum, `q ≥ 2`)**: Over every finite alphabet `A` of size
`q ≥ 2`:
1. for every prescribed letter `a₀ : A`, there exists a finite maximal positively factorizing
   code of size `1 + 12(q - 1)` containing `[a₀]` outside both `GeneratedPos` and
   `GeneratedSigned`; and
2. every finite maximal positively factorizing code `C` (with or without a single-letter
   codeword) with `C.ncard < 1 + 12(q - 1)` lies in both `GeneratedPos` and
   `GeneratedSigned`. -/
theorem thm_sharp_minimum {A : Type*} [Fintype A] (hq : 2 ≤ Fintype.card A) :
    (∀ a₀ : A, ∃ C : Set (List A), C.Finite ∧ IsMaximalCode C ∧ PosFactorizing C ∧
      [a₀] ∈ C ∧ C.ncard = 1 + 12 * (Fintype.card A - 1) ∧
      ¬ GeneratedPos C ∧ ¬ GeneratedSigned C) ∧
    (∀ C : Set (List A), C.Finite → IsMaximalCode C → PosFactorizing C →
      C.ncard < 1 + 12 * (Fintype.card A - 1) → GeneratedPos C ∧ GeneratedSigned C) :=
  ⟨fun a₀ => thm_larger_alphabets hq a₀,
   fun _ hfin hmax hpf hlt =>
     let hpos := general_lt_min_generatedPos hq hfin hmax hpf hlt
     ⟨hpos, Generated.pos_to_signed hpos⟩⟩

/-- **Theorem 1 (binary specialization)**: Over every 2-letter alphabet `A`, there is a
13-word finite maximal positively factorizing code containing a letter outside both
`GeneratedPos` and `GeneratedSigned`, and every such code with fewer than 13 codewords lies
in both `GeneratedPos` and `GeneratedSigned`. -/
theorem thm_binary_sharp_minimum {A : Type*} [Fintype A] (hcard : Fintype.card A = 2) :
    (∃ C : Set (List A), C.Finite ∧ IsMaximalCode C ∧ PosFactorizing C ∧
      (∃ a : A, [a] ∈ C) ∧ C.ncard = 13 ∧ ¬ GeneratedPos C ∧ ¬ GeneratedSigned C) ∧
    (∀ C : Set (List A), C.Finite → IsMaximalCode C → PosFactorizing C →
      (∃ a : A, [a] ∈ C) → C.ncard < 13 → GeneratedPos C ∧ GeneratedSigned C) := by
  constructor
  · have hpos : 0 < Fintype.card A := by omega
    have hne : Nonempty A := Fintype.card_pos_iff.mp hpos
    obtain ⟨a₀⟩ := hne
    obtain ⟨C, hfin, hmax, hpf, ha₀, hnc, hnpos, hnsig⟩ :=
      thm_larger_alphabets (by omega : 2 ≤ Fintype.card A) a₀
    refine ⟨C, hfin, hmax, hpf, ⟨a₀, ha₀⟩, ?_, hnpos, hnsig⟩
    rw [hnc, hcard]
  · intro C hfin hmax hpf hlet hlt
    have hpos : GeneratedPos C := binary_lt13_generatedPos hcard hfin hmax hpf hlet hlt
    exact ⟨hpos, Generated.pos_to_signed hpos⟩

/-- **Theorem 1 (`thm:main`)**: Complete statement across all finite alphabets of
size `q ≥ 2` (exact minimum `1 + 12(q - 1)` for all positively factorizing codes, attained
with any prescribed letter `a₀`, for both positive and signed substitutions in both
orientations) and unary alphabets (`q = 1`). -/
theorem thm_main.{u} :
    (∀ (A : Type u) [Fintype A], 2 ≤ Fintype.card A →
      (∀ a₀ : A, ∃ C : Set (List A), C.Finite ∧ IsMaximalCode C ∧ PosFactorizing C ∧
        [a₀] ∈ C ∧ C.ncard = 1 + 12 * (Fintype.card A - 1) ∧
        ¬ GeneratedPos C ∧ ¬ GeneratedSigned C) ∧
      (∀ C : Set (List A), C.Finite → IsMaximalCode C → PosFactorizing C →
        C.ncard < 1 + 12 * (Fintype.card A - 1) →
        GeneratedPos C ∧ GeneratedSigned C)) ∧
    (∀ (A : Type u) [Fintype A], Fintype.card A = 1 → ∀ a₀ : A, ∀ C : Set (List A),
      IsCode C → [a₀] ∈ C →
        C = {[a₀]} ∧ C.Finite ∧ IsMaximalCode C ∧ PosFactorizing C ∧ GeneratedPos C) :=
  ⟨fun _ _ hq => thm_sharp_minimum hq,
   fun _ _ h1 a₀ _ hC ha => unary_letter_code_eq_singleton h1 a₀ hC ha⟩

end DeFeliceLetterCode
