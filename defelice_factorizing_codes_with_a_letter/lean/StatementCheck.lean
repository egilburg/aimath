import DeFeliceLetterCode

/-! Direct checks of the report's witness and sharpness statements. -/

namespace DeFeliceReportCheck

open DeFeliceLetterCode BinaryNonfreeFactorization BoundedCodeFactors ReutenauerFactorization

universe u

def printedWords : List (List BinLet) :=
  [ [.a], [.a,.a,.b,.a], [.a,.b,.a,.b,.a], [.b,.a,.a,.b,.a], [.b,.b]
  , [.b,.a,.b,.a,.b,.a], [.b,.b,.a,.b,.a], [.b,.b,.b,.a,.a]
  , [.b,.b,.b,.a,.a,.a,.b,.a], [.b,.b,.b,.a,.b]
  , [.b,.b,.b,.a,.a,.b,.a,.b,.a], [.b,.b,.b,.a,.b,.b,.a]
  , [.b,.b,.b,.a,.b,.b,.a,.b,.a] ]

theorem table_witness :
    C₁₃ = {w | w ∈ printedWords} ∧
      C₁₃.Finite ∧ IsMaximalCode C₁₃ ∧ PosFactorizing C₁₃ ∧
      [BinLet.a] ∈ C₁₃ ∧ C₁₃.ncard = 13 ∧
      ¬ Generated true C₁₃ ∧ ¬ Generated false C₁₃ :=
  ⟨C₁₃_eq_words, C₁₃_finite, C₁₃_isMaximalCode, C₁₃_posFactorizing, C₁₃_mem_a,
    C₁₃_ncard, C₁₃_not_generatedPos, C₁₃_not_generatedSigned⟩

theorem general_minimum :
    ∀ (A : Type u) [Fintype A], 2 ≤ Fintype.card A →
      (∀ a : A, ∃ C : Set (List A), C.Finite ∧ IsMaximalCode C ∧ PosFactorizing C ∧ [a] ∈ C ∧
        C.ncard = 1 + 12 * (Fintype.card A - 1) ∧ ¬ Generated true C ∧ ¬ Generated false C) ∧
      (∀ C : Set (List A), C.Finite → IsMaximalCode C → PosFactorizing C →
        C.ncard < 1 + 12 * (Fintype.card A - 1) → Generated true C ∧ Generated false C) := by
  intro A _ h
  exact thm_sharp_minimum h

theorem binary_minimum :
    ∀ (A : Type u) [Fintype A], Fintype.card A = 2 →
      (∃ C : Set (List A), C.Finite ∧ IsMaximalCode C ∧ PosFactorizing C ∧
        (∃ a : A, [a] ∈ C) ∧ C.ncard = 13 ∧ ¬ Generated true C ∧ ¬ Generated false C) ∧
      (∀ C : Set (List A), C.Finite → IsMaximalCode C → PosFactorizing C →
        (∃ a : A, [a] ∈ C) → C.ncard < 13 → Generated true C ∧ Generated false C) := by
  intro A _ h
  exact thm_binary_sharp_minimum h

theorem prescribed_letter :
    ∀ (A : Type u) [Fintype A], 2 ≤ Fintype.card A → ∀ a : A,
      ∃ C : Set (List A), C.Finite ∧ IsMaximalCode C ∧ PosFactorizing C ∧ [a] ∈ C ∧
        C.ncard = 1 + 12 * (Fintype.card A - 1) ∧ ¬ Generated true C ∧ ¬ Generated false C := by
  intro A _ h a
  exact thm_larger_alphabets h a

theorem unary :
    ∀ (A : Type u) [Fintype A], Fintype.card A = 1 → ∀ (a : A) (C : Set (List A)),
      IsCode C → [a] ∈ C → C = {[a]} ∧ C.Finite ∧ IsMaximalCode C ∧
        PosFactorizing C ∧ Generated true C := by
  intro A _ h a C hc ha
  exact unary_letter_code_eq_singleton h a hc ha

theorem unique_integral_factors :
    ∀ (P S : FPS BinLet ℤ), P.IsPoly → S.IsPoly →
      P.coeff [] = 1 → S.coeff [] = 1 →
      FPS.char C₁₃ - 1 = P * (FPS.alpha BinLet - 1) * S → P = P₁₃ ∧ S = S₁₃ := by
  intro P S hp hs h0p h0s heq
  exact C₁₃_unique_factorization ⟨hp, hs, h0p, h0s, heq⟩

set_option pp.funBinderTypes true

#check @table_witness
#print axioms table_witness
#check @general_minimum
#print axioms general_minimum
#check @binary_minimum
#print axioms binary_minimum
#check @prescribed_letter
#print axioms prescribed_letter
#check @unary
#print axioms unary
#check @unique_integral_factors
#print axioms unique_integral_factors

end DeFeliceReportCheck
