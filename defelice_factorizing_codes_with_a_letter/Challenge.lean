module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.List.Infix
public import Mathlib.Data.Set.Card

@[expose] public section

set_option autoImplicit false

/-!
# A Counterexample to De Felice's Problem on Factorizing Codes

This statement file defines the mathematical vocabulary and headline claims of
*A Counterexample to De Felice's Problem on Factorizing Codes* (public revision r5)
using only Mathlib imports. Its 9 theorem bodies are deliberate proof holes for
Comparator. The corresponding proved declarations live in `Solution.lean`.

Note on section numbering: in the rendered PDF, Section 1 is the opening
*Document status and AI disclosure* section, so the mathematical results appear
in Sections 2–5 (Theorem 1 in Section 2, the 13-word binary witness and Lemma 2
in Section 3, De Felice's two-term-factor theorem and the 3 × 3 sharp lower bound
in Section 4, and the larger-alphabet construction and unary boundary in Section 5).
-/

namespace DeFeliceLetterCodePalomar

section WordAndSeriesFoundations

variable {A : Type*}

/-- A set `X` of words is a (uniquely decipherable) code if every word in `X` is nonempty
and every concatenation of words in `X` has a unique factorization into words of `X`. -/
def IsCode (X : Set (List A)) : Prop :=
  (∀ x ∈ X, x ≠ []) ∧
    ∀ ws₁ ws₂ : List (List A),
      (∀ x ∈ ws₁, x ∈ X) → (∀ x ∈ ws₂, x ∈ X) → ws₁.flatten = ws₂.flatten → ws₁ = ws₂

/-- A prefix code is a set of nonempty words in which no codeword is a prefix of another. -/
def IsPrefixCode (X : Set (List A)) : Prop :=
  (∀ x ∈ X, x ≠ []) ∧ ∀ x ∈ X, ∀ y ∈ X, x <+: y → x = y

/-- A suffix code is a set of nonempty words in which no codeword is a suffix of another. -/
def IsSuffixCode (X : Set (List A)) : Prop :=
  (∀ x ∈ X, x ≠ []) ∧ ∀ x ∈ X, ∀ y ∈ X, x <:+ y → x = y

/-- A code `C ⊆ A⁺` is maximal over `A` if no strictly larger code over `A` contains it. -/
def IsMaximalCode (C : Set (List A)) : Prop :=
  IsCode C ∧ ∀ C' : Set (List A), IsCode C' → C ⊆ C' → C' = C

/-- Noncommutative formal power series over alphabet `A` with integer coefficients. -/
abbrev WordSeries (A : Type*) : Type _ :=
  List A → ℤ

/-- Identity series `1` (coefficient `1` at `[]`, `0` elsewhere). -/
def wsOne : WordSeries A :=
  fun w => if w = [] then 1 else 0

/-- Pointwise sum `F + G` of integer formal series. -/
def wsAdd (F G : WordSeries A) : WordSeries A :=
  fun w => F w + G w

/-- Pointwise difference `F - G` of integer formal series. -/
def wsSub (F G : WordSeries A) : WordSeries A :=
  fun w => F w - G w

/-- Characteristic series `char L` of a language `L ⊆ A*`. -/
noncomputable def wsChar (L : Set (List A)) : WordSeries A :=
  by classical exact fun w => if w ∈ L then 1 else 0

/-- Alphabet sum `∑_{a ∈ A} a` (characteristic series of length-`1` words). -/
def wsAlpha (A : Type*) : WordSeries A :=
  fun w => if w.length = 1 then 1 else 0

/-- Single monomial `c · u`. -/
noncomputable def wsSingle (u : List A) (c : ℤ) : WordSeries A :=
  by classical exact fun w => if w = u then c else 0

/-- Cauchy product `(F * G)[w] = ∑_{i = 0}^{|w|} F[w[:i]] * G[w[i:]]`. -/
def wsMul (F G : WordSeries A) : WordSeries A :=
  fun w => ∑ i : Fin (w.length + 1), F (w.take i) * G (w.drop i)

/-- Support `{w | F w ≠ 0}` of a formal series `F`. -/
def wsSupport (F : WordSeries A) : Set (List A) :=
  {w | F w ≠ 0}

/-- A formal series is a polynomial if its support is finite. -/
def IsPoly (F : WordSeries A) : Prop :=
  (wsSupport F).Finite

/-- Concatenation lift of a token word `ws : List T` along a morphism `φ : T → List A`. -/
def wordLift {T A : Type*} (φ : T → List A) (ws : List T) : List A :=
  (ws.map φ).flatten

/-- Normalized integral factorization: polynomials `P, Q ∈ ℤ⟨A⟩` with `P [] = Q [] = 1`
and `char C - 1 = P * (alpha A - 1) * Q`. -/
def IsFactorization (C : Set (List A)) (P Q : WordSeries A) : Prop :=
  IsPoly P ∧ IsPoly Q ∧ P [] = 1 ∧ Q [] = 1 ∧
    wsSub (wsChar C) wsOne = wsMul (wsMul P (wsSub (wsAlpha A) wsOne)) Q

/-- Normalized positive factorization (`P ≥ 0`, `Q ≥ 0`). -/
def IsPosFactorization (C : Set (List A)) (P Q : WordSeries A) : Prop :=
  IsFactorization C P Q ∧ (∀ w, 0 ≤ P w) ∧ (∀ w, 0 ≤ Q w)

/-- `C` admits a normalized positive factorization. -/
def PosFactorizing (C : Set (List A)) : Prop :=
  ∃ P Q, IsPosFactorization C P Q

/-- Parameterized factorization predicate (`posOnly = true` positive, `posOnly = false` integral). -/
def Factorizes (posOnly : Bool) (C : Set (List A)) (P Q : WordSeries A) : Prop :=
  IsFactorization C P Q ∧ (posOnly = true → (∀ w, 0 ≤ P w) ∧ (∀ w, 0 ≤ Q w))

universe u

/-- Inductive closure of finite maximal prefix and suffix codes under composition and
shared-factor substitution in both orientations (`posOnly = true` uses nonnegative shared
factors; `posOnly = false` allows integral shared factors). -/
inductive Generated (posOnly : Bool) : ∀ {A : Type u}, Set (List A) → Prop where
  | basePrefix {A : Type u} {C : Set (List A)} :
      C.Finite → IsMaximalCode C → IsPrefixCode C → Generated posOnly C
  | baseSuffix {A : Type u} {C : Set (List A)} :
      C.Finite → IsMaximalCode C → IsSuffixCode C → Generated posOnly C
  | comp {A T : Type u} (φ : T → List A) (hφ : Function.Injective φ)
      {X : Set (List T)} (hX : Generated posOnly X)
      (hY : Generated posOnly (Set.range φ)) :
      Generated posOnly (wordLift φ '' X)
  | substRight {A : Type u} {C' D : Set (List A)} {w : List A}
      (hw : w ∈ C') (hC' : Generated posOnly C') (hD : Generated posOnly D)
      (hfact : ∃ P' P_D S : WordSeries A,
        Factorizes posOnly C' P' S ∧ Factorizes posOnly D P_D S) :
      Generated posOnly ((C' \ {w}) ∪ (fun d => w ++ d) '' D)
  | substLeft {A : Type u} {C' D : Set (List A)} {w : List A}
      (hw : w ∈ C') (hC' : Generated posOnly C') (hD : Generated posOnly D)
      (hfact : ∃ P S' S_D : WordSeries A,
        Factorizes posOnly C' P S' ∧ Factorizes posOnly D P S_D) :
      Generated posOnly ((C' \ {w}) ∪ (fun d => d ++ w) '' D)

end WordAndSeriesFoundations

section BinaryWitnessDefinitions

/-- Canonical binary alphabet `{a, b}` for the 13-word witness. -/
inductive BinLet : Type
  | a
  | b
  deriving DecidableEq

/-- Left factor `P = 1 + b + b³ a` of the 13-word binary witness. -/
noncomputable def P₁₃ : WordSeries BinLet :=
  wsAdd (wsAdd wsOne (wsSingle [.b] 1)) (wsSingle [.b, .b, .b, .a] 1)

/-- Right factor `S = 1 + ba + aba + baba` of the 13-word binary witness. -/
noncomputable def S₁₃ : WordSeries BinLet :=
  wsAdd
    (wsAdd (wsAdd wsOne (wsSingle [.b, .a] 1)) (wsSingle [.a, .b, .a] 1))
    (wsSingle [.b, .a, .b, .a] 1)

/-- The 13-word binary maximal code `C₁₃` defined by `char C₁₃ = 1 + P₁₃ (a + b - 1) S₁₃`. -/
def C₁₃ : Set (List BinLet) :=
  {w | wsAdd wsOne (wsMul (wsMul P₁₃ (wsSub (wsAlpha BinLet) wsOne)) S₁₃) w = 1}

/-- The 13 printed codewords of `C₁₃` in the table of Section 3, grouped by `b`-count. -/
def C₁₃_words : List (List BinLet) :=
  [ [.a]
  , [.a, .a, .b, .a]
  , [.a, .b, .a, .b, .a]
  , [.b, .a, .a, .b, .a]
  , [.b, .b]
  , [.b, .a, .b, .a, .b, .a]
  , [.b, .b, .a, .b, .a]
  , [.b, .b, .b, .a, .a]
  , [.b, .b, .b, .a, .a, .a, .b, .a]
  , [.b, .b, .b, .a, .b]
  , [.b, .b, .b, .a, .a, .b, .a, .b, .a]
  , [.b, .b, .b, .a, .b, .b, .a]
  , [.b, .b, .b, .a, .b, .b, .a, .b, .a]
  ]

end BinaryWitnessDefinitions

section HeadlineClaims

universe u

/-- **Theorem 1 (`thm:main`, complete statement)**: Over every finite alphabet of size `q ≥ 2`,
the smallest positively factorizing code outside the class generated from prefix and suffix
codes by composition and shared-factor substitution (in both positive and integral regimes,
with both orientations) has `1 + 12(q - 1)` codewords, attained with every prescribed letter,
while every finite maximal positively factorizing code with fewer than `1 + 12(q - 1)` codewords
(with or without a letter codeword) is generated in both regimes. Over a unary alphabet (`q = 1`),
the singleton is the only code containing the letter. -/
theorem theorem_1_main :
    (∀ (A : Type u) [Fintype A], 2 ≤ Fintype.card A →
      (∀ a₀ : A, ∃ C : Set (List A), C.Finite ∧ IsMaximalCode C ∧ PosFactorizing C ∧
        [a₀] ∈ C ∧ C.ncard = 1 + 12 * (Fintype.card A - 1) ∧
        ¬ Generated true C ∧ ¬ Generated false C) ∧
      (∀ C : Set (List A), C.Finite → IsMaximalCode C → PosFactorizing C →
        C.ncard < 1 + 12 * (Fintype.card A - 1) →
        Generated true C ∧ Generated false C)) ∧
    (∀ (A : Type u) [Fintype A], Fintype.card A = 1 → ∀ a₀ : A, ∀ C : Set (List A),
      IsCode C → [a₀] ∈ C →
        C = {[a₀]} ∧ C.Finite ∧ IsMaximalCode C ∧ PosFactorizing C ∧ Generated true C) := by
  sorry

/-- **Theorem 1 (general sharp minimum for `q ≥ 2`)**: Prescribed-letter attainment at
`1 + 12(q - 1)` and universal lower bound below `1 + 12(q - 1)` for all positively factorizing
codes over every finite alphabet of size `q ≥ 2`. -/
theorem theorem_1_sharp_minimum {A : Type u} [Fintype A] (hq : 2 ≤ Fintype.card A) :
    (∀ a₀ : A, ∃ C : Set (List A), C.Finite ∧ IsMaximalCode C ∧ PosFactorizing C ∧
      [a₀] ∈ C ∧ C.ncard = 1 + 12 * (Fintype.card A - 1) ∧
      ¬ Generated true C ∧ ¬ Generated false C) ∧
    (∀ C : Set (List A), C.Finite → IsMaximalCode C → PosFactorizing C →
      C.ncard < 1 + 12 * (Fintype.card A - 1) →
      Generated true C ∧ Generated false C) := by
  sorry

/-- **Theorem 1 (binary specialization, `q = 2`)**: Exact minimum `13` over every 2-letter
alphabet, attained by a letter-containing witness outside both generation regimes. -/
theorem theorem_1_binary_sharp_minimum {A : Type u} [Fintype A] (hcard : Fintype.card A = 2) :
    (∃ C : Set (List A), C.Finite ∧ IsMaximalCode C ∧ PosFactorizing C ∧
      (∃ a : A, [a] ∈ C) ∧ C.ncard = 13 ∧ ¬ Generated true C ∧ ¬ Generated false C) ∧
    (∀ C : Set (List A), C.Finite → IsMaximalCode C → PosFactorizing C →
      (∃ a : A, [a] ∈ C) → C.ncard < 13 → Generated true C ∧ Generated false C) := by
  sorry

/-- **Theorem 1 / Section 5 (prescribed-letter minimizing witness)**: For every finite alphabet
of size `q ≥ 2` and every prescribed letter `a₀`, there is a finite maximal positively
factorizing code of size `1 + 12(q - 1)` containing `[a₀]` that cannot be generated in either
the positive or the integral substitution regime. -/
theorem theorem_1_prescribed_letter {A : Type u} [Fintype A] (hq : 2 ≤ Fintype.card A) (a₀ : A) :
    ∃ C : Set (List A), C.Finite ∧ IsMaximalCode C ∧ PosFactorizing C ∧
      [a₀] ∈ C ∧ C.ncard = 1 + 12 * (Fintype.card A - 1) ∧
      ¬ Generated true C ∧ ¬ Generated false C := by
  sorry

/-- **Theorem 1 / Section 5 (unary case, `q = 1`)**: Over a unary alphabet, any code containing
the sole letter is the singleton code, which is finite, maximal, positively factorizing, and
positively generated. -/
theorem theorem_1_unary {A : Type u} [Fintype A] (hcard : Fintype.card A = 1)
    (a₀ : A) {C : Set (List A)} (hC : IsCode C) (ha : [a₀] ∈ C) :
    C = {[a₀]} ∧ C.Finite ∧ IsMaximalCode C ∧ PosFactorizing C ∧ Generated true C := by
  sorry

/-- **Section 3 (13-word binary witness)**: The displayed 13-word code `C₁₃` matches the printed
table, is finite, maximal, positively factorizing, contains `[a]`, has 13 codewords, is neither
prefix nor suffix, and lies outside both `Generated true` and `Generated false`. -/
theorem binary_witness_13 :
    C₁₃ = {w | w ∈ C₁₃_words} ∧
      C₁₃.Finite ∧ IsMaximalCode C₁₃ ∧ PosFactorizing C₁₃ ∧
      [BinLet.a] ∈ C₁₃ ∧ C₁₃.ncard = 13 ∧
      ¬ IsPrefixCode C₁₃ ∧ ¬ IsSuffixCode C₁₃ ∧
      ¬ Generated true C₁₃ ∧ ¬ Generated false C₁₃ := by
  sorry

/-- **Lemma 2 (`lem:unique`)**: Uniqueness of the normalized integral factors `P₁₃` and `S₁₃`
of the 13-word binary witness `C₁₃`. -/
theorem lemma_2_unique_factors {U V : WordSeries BinLet}
    (hUV : IsFactorization C₁₃ U V) : U = P₁₃ ∧ V = S₁₃ := by
  sorry

/-- **Section 4 (De Felice's two-term-factor theorem)**: Every finite maximal positively
factorizing code whose left or right normalized factor has support size 2 is positively
generated from prefix and suffix codes. -/
theorem two_term_factor_generatedPos {A : Type u} [Fintype A]
    {C : Set (List A)} (hCfin : C.Finite) (hCmax : IsMaximalCode C)
    {P Q : WordSeries A} (hPQ : IsPosFactorization C P Q)
    (hcard2 : (wsSupport P).ncard = 2 ∨ (wsSupport Q).ncard = 2) :
    Generated true C := by
  sorry

/-- **Section 4 (`3 × 3` factor reduction)**: Every finite maximal positively factorizing code
over a finite alphabet of size `q ≥ 2` whose normalized factors each have support size 3 is
positively generated from prefix and suffix codes. -/
theorem three_by_three_generatedPos {A : Type u} [Fintype A] (hq : 2 ≤ Fintype.card A)
    {C : Set (List A)} (hCfin : C.Finite) (hCmax : IsMaximalCode C)
    {P Q : WordSeries A} (hPQ : IsPosFactorization C P Q)
    (hP3 : (wsSupport P).ncard = 3) (hQ3 : (wsSupport Q).ncard = 3) :
    Generated true C := by
  sorry

end HeadlineClaims

end DeFeliceLetterCodePalomar
