module

public import Mathlib.Algebra.FreeMonoid.Basic
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Nat.Choose.Basic

@[expose] public section

set_option autoImplicit false

/-!
# A counterexample to the commutative equivalence conjecture

This statement file defines the mathematical vocabulary, the explicit 307-word
binary code `codeC` constructed from the sets `U`, `H`, `P` and `X = abbb`,
and the headline claims of *A counterexample to the commutative equivalence
conjecture* (public revision r2, 22 December 2026) using only Lean core and
Mathlib imports. Its theorem bodies are deliberate proof holes for Comparator.
The corresponding proved declarations live in `Solution.lean`.
-/

namespace CommutativeEquivalenceCounterexample

/-- The binary alphabet `{a, b}`. -/
inductive Letter : Type
  | a
  | b
  deriving DecidableEq, Repr

instance : Fintype Letter where
  elems := {.a, .b}
  complete := fun x => by cases x <;> simp

/-- Words over the binary alphabet `{a, b}`. -/
abbrev Word : Type := List Letter

/-- A *code* over an alphabet `α` is a set of nonempty words such that any two
finite sequences of its words with the same concatenation are equal. -/
def IsCode {α : Type*} (C : Set (List α)) : Prop :=
  (∀ w ∈ C, w ≠ []) ∧
  ∀ u v : List (List α),
    (∀ w ∈ u, w ∈ C) → (∀ w ∈ v, w ∈ C) → u.flatten = v.flatten → u = v

/-- A code is *maximal* if no strictly larger code over the same alphabet
contains it. -/
def IsMaximalCode {α : Type*} (C : Set (List α)) : Prop :=
  IsCode C ∧ ∀ C' : Set (List α), IsCode C' → C ⊆ C' → C' = C

/-- A set of words is *prefix* if no member is a proper prefix of another. -/
def IsPrefixSet {α : Type*} (B : Set (List α)) : Prop :=
  ∀ u ∈ B, ∀ v ∈ B, u <+: v → u = v

/-- A set of words is *suffix* if no member is a proper suffix of another. -/
def IsSuffixSet {α : Type*} (B : Set (List α)) : Prop :=
  ∀ u ∈ B, ∀ v ∈ B, u <:+ v → u = v

/-- The Kleene star `C*` of a set of words `C`. -/
def KleeneStar {α : Type*} (C : Set (List α)) : Set (List α) :=
  {w | ∃ L : List (List α), (∀ c ∈ L, c ∈ C) ∧ L.flatten = w}

/-- A code `C` is *synchronized* if it admits a synchronizing pair
`(u, v) ∈ C* × C*`: whenever `x ++ u ++ v ++ y ∈ C*`, both `x ++ u ∈ C*`
and `v ++ y ∈ C*`. -/
def IsSynchronized {α : Type*} (C : Set (List α)) : Prop :=
  ∃ u v : List α, u ∈ KleeneStar C ∧ v ∈ KleeneStar C ∧
    ∀ x y : List α, x ++ u ++ v ++ y ∈ KleeneStar C →
      x ++ u ∈ KleeneStar C ∧ v ++ y ∈ KleeneStar C

/-- Two sets of words are *commutatively equivalent* if there is a bijection
between them preserving the number of occurrences of each letter in each word. -/
def CommutativelyEquivalent {α : Type*} [DecidableEq α] (C B : Set (List α)) : Prop :=
  ∃ e : C ≃ B, ∀ w : C, ∀ x : α, (e w : List α).count x = (w : List α).count x

/-- The monomial exponent `a^i b^j` in `Letter →₀ ℕ`. -/
noncomputable def abDeg (i j : ℕ) : Letter →₀ ℕ :=
  Finsupp.single Letter.a i + Finsupp.single Letter.b j

/-- The commutative image `\overline{C} = ∑_{w ∈ C} a^{|w|_a} b^{|w|_b}`
in `ℤ[a, b]`. -/
noncomputable def commPoly (C : Finset Word) : MvPolynomial Letter ℤ :=
  ∑ w ∈ C, MvPolynomial.X Letter.a ^ (w.count Letter.a) *
           MvPolynomial.X Letter.b ^ (w.count Letter.b)

/-- The linear factor `1 - a - b` in `ℤ[a, b]`. -/
noncomputable def oneSubAB : MvPolynomial Letter ℤ :=
  1 - MvPolynomial.X Letter.a - MvPolynomial.X Letter.b

/-- The characteristic polynomial of a finite set of words in the noncommutative
polynomial ring `ℤ⟨a, b⟩ = MonoidAlgebra ℤ (FreeMonoid Letter)`. -/
noncomputable def ncPoly (S : Finset Word) : MonoidAlgebra ℤ (FreeMonoid Letter) :=
  ∑ w ∈ S, MonoidAlgebra.single (FreeMonoid.ofList w) 1

/-- The alphabet sum `A = a + b` in `ℤ⟨a, b⟩`. -/
noncomputable def ncA : MonoidAlgebra ℤ (FreeMonoid Letter) :=
  MonoidAlgebra.single (FreeMonoid.of Letter.a) 1 +
  MonoidAlgebra.single (FreeMonoid.of Letter.b) 1

/-- A finite set `C` admits a *positive factorization* in `ℤ⟨a, b⟩` if
`1 - C = P'(1 - A)Q'` for some `P', Q' ∈ ℤ⟨a, b⟩` with nonnegative coefficients. -/
def HasPositiveFactorization (C : Finset Word) : Prop :=
  ∃ P' Q' : MonoidAlgebra ℤ (FreeMonoid Letter),
    (∀ w, 0 ≤ P'.coeff w) ∧ (∀ w, 0 ≤ Q'.coeff w) ∧
    1 - ncPoly C = P' * (1 - ncA) * Q'

/-- Evaluation assignment `a ↦ valA`, `b ↦ valB` for bivariate polynomials in `Letter`. -/
def abEval {R : Type*} (valA valB : R) : Letter → R
  | .a => valA
  | .b => valB

/-- Concatenation product of two finite sets of words. -/
def wordMulFinset (S T : Finset Word) : Finset Word :=
  S.biUnion fun u => T.image fun v => u ++ v

/-- Iterated concatenation power `S^n` of a finite set of words. -/
def wordPowFinset (S : Finset Word) : ℕ → Finset Word
  | 0 => {[]}
  | n + 1 => wordMulFinset (wordPowFinset S n) S

/-- The word `X = abbb` from Section 3. -/
def wordX : Word := [.a, .b, .b, .b]

/-- The 5-word set `U = {1, a, b, aa, ab}` from Section 3. -/
def setU : Finset Word :=
  { [],
    [.a],
    [.b],
    [.a, .a],
    [.a, .b] }

/-- The 14-word set `H` from Section 3. -/
def setH : Finset Word :=
  { [.b, .a],
    [.b, .b],
    [.a, .a, .b],
    [.a, .b, .a],
    [.a, .b, .b],
    [.b, .b, .a],
    [.b, .b, .b],
    [.a, .a, .b, .b],
    [.a, .b, .b, .a],
    [.a, .b, .b, .b],
    [.b, .a, .a, .b],
    [.a, .a, .a, .b, .b],
    [.a, .b, .a, .a, .b],
    [.a, .a, .a, .a, .b, .b] }

/-- The 17-word set `P` from Section 3. -/
def setP : Finset Word :=
  { [],
    [.b, .a],
    [.b, .b],
    [.a, .a, .b],
    [.b, .a, .b],
    [.b, .a, .a, .a, .a],
    [.b, .a, .a, .a, .b],
    [.b, .b, .a, .a, .b],
    [.b, .b, .b, .a, .b],
    [.a, .a, .b, .b, .a, .b],
    [.b, .a, .b, .a, .a, .b],
    [.b, .a, .b, .b, .a, .b],
    [.b, .a, .a, .a, .a, .b, .a],
    [.b, .a, .a, .a, .a, .a, .a, .b],
    [.b, .b, .a, .a, .b, .b, .a, .b],
    [.b, .a, .a, .a, .a, .b, .a, .a, .a, .b],
    [.b, .a, .a, .a, .a, .b, .a, .b, .a, .b] }

/-- The noncommutative factor `Q = U + (H - 1)X` from equation (1). -/
noncomputable def ncQ : MonoidAlgebra ℤ (FreeMonoid Letter) :=
  ncPoly setU + (ncPoly setH - 1) * MonoidAlgebra.single (FreeMonoid.ofList wordX) 1

/-- The noncommutative polynomial `C = 1 + P(A - 1)Q` from equation (1). -/
noncomputable def ncC : MonoidAlgebra ℤ (FreeMonoid Letter) :=
  1 + ncPoly setP * (ncA - 1) * ncQ

/-- The explicit 307-word set `codeC` defined as the support of `1 + P(A - 1)Q`. -/
noncomputable def codeC : Finset Word :=
  ncC.coeff.support.image FreeMonoid.toList

/-- The commutative polynomial `p = \overline{P}` in `ℤ[a, b]`. -/
noncomputable def polyP : MvPolynomial Letter ℤ :=
  commPoly setP

/-- The commutative polynomial `q = \overline{Q} = \overline{U} + (\overline{H} - 1) a b^3`
in `ℤ[a, b]`. -/
noncomputable def polyQ : MvPolynomial Letter ℤ :=
  commPoly setU + (commPoly setH - 1) * (MvPolynomial.X Letter.a * MvPolynomial.X Letter.b ^ 3)

/-- The nonnegative polynomial representative `(1 + ab(a + b - 1)) * q` agreeing
with `q` on the probability line `a + b = 1` (Section 6, "Letter probabilities"). -/
noncomputable def polyQPos : MvPolynomial Letter ℤ :=
  (1 + MvPolynomial.X Letter.a * MvPolynomial.X Letter.b *
    (MvPolynomial.X Letter.a + MvPolynomial.X Letter.b - 1)) * polyQ

/-- The 39 eligible words of `codeC` with at most five `a`'s and at most four `b`'s
(Section 7, "A finite completion"). -/
noncomputable def codeC39 : Finset Word :=
  codeC.filter fun w => w.count Letter.a ≤ 5 ∧ w.count Letter.b ≤ 4

/-- The 12-word subset `T ⊆ codeC` of words with six `a`'s and nine `b`'s
(Section 7, proof of Corollary 3). -/
noncomputable def setT : Finset Word :=
  codeC.filter fun w => w.count Letter.a = 6 ∧ w.count Letter.b = 9

/-- The amplified family `C_r = (⋃_{i=0}^{r-1} T^i (C \ T)) ∪ T^r C` from
Section 7, Corollary 3. -/
noncomputable def codeCr (r : ℕ) : Finset Word :=
  ((Finset.range r).biUnion fun i => wordMulFinset (wordPowFinset setT i) (codeC \ setT)) ∪
    wordMulFinset (wordPowFinset setT r) codeC

end CommutativeEquivalenceCounterexample

namespace CommutativeEquivalenceCounterexamplePalomar

open CommutativeEquivalenceCounterexample

/-- **Theorem 1 (existential statement)**: There is a finite maximal code `C`
over `{a, b}` with no commutatively equivalent prefix set; it has `307` words,
the longest of length `21`. -/
theorem theorem_1_exists :
    ∃ C : Finset Word,
      IsMaximalCode (C : Set Word) ∧
      (¬ ∃ B : Set Word, IsPrefixSet B ∧ CommutativelyEquivalent (C : Set Word) B) ∧
      C.card = 307 ∧
      (∀ w ∈ C, w.length ≤ 21) ∧
      (∃ w ∈ C, w.length = 21) := by
  sorry

/-- **Theorem 1 (explicit construction from Sections 3–5)**: The noncommutative
polynomial `ncC = 1 + P(A - 1)Q` has coefficients in `{0, 1}`, its support
`codeC` is a finite maximal binary code of `307` words with maximum length `21`,
Kraft sum `1` (`∑ 2^(21 - |w|) = 2^21`), and no commutatively equivalent prefix set. -/
theorem theorem_1_witness :
    (∀ w, ncC.coeff w = 0 ∨ ncC.coeff w = 1) ∧
    ncPoly codeC = ncC ∧
    IsMaximalCode (codeC : Set Word) ∧
    (¬ ∃ B : Set Word, IsPrefixSet B ∧ CommutativelyEquivalent (codeC : Set Word) B) ∧
    codeC.card = 307 ∧
    (∀ w ∈ codeC, w.length ≤ 21) ∧
    (∃ w ∈ codeC, w.length = 21) ∧
    (∑ w ∈ codeC, (2 : ℕ) ^ (21 - w.length) = 2 ^ 21) := by
  sorry

/-- **Section 5 (unique negative quotient coefficient)**: The commutative quotient
`p * q = (1 - \overline{C}) / (1 - a - b)` has coefficient `-1` at `a^5 b^4`, and
every other coefficient is nonnegative. -/
theorem section_5_quotient_negativity :
    oneSubAB * (polyP * polyQ) = 1 - commPoly codeC ∧
    (polyP * polyQ).coeff (abDeg 5 4) = -1 ∧
    ∀ m : Letter →₀ ℕ, m ≠ abDeg 5 4 → 0 ≤ (polyP * polyQ).coeff m := by
  sorry

/-- **Section 6 (code properties)**: `codeC` is neither prefix nor suffix, is
synchronized, and contains the pure-letter codewords `aaa` and `bbbb`. -/
theorem section_6_code_properties :
    ¬ IsPrefixSet (codeC : Set Word) ∧
    ¬ IsSuffixSet (codeC : Set Word) ∧
    IsSynchronized (codeC : Set Word) ∧
    ([Letter.a, Letter.a, Letter.a] : Word) ∈ codeC ∧
    ([Letter.b, Letter.b, Letter.b, Letter.b] : Word) ∈ codeC := by
  sorry

/-- **Theorem 2 (Section 6, complete irreducible factorization)**: In `ℤ[a, b]`,
the quotient `(1 - \overline{C}) / (1 - a - b)` is the product of two
non-associated irreducible polynomials `polyP` and `polyQ`, each of total
degree `10`. -/
theorem theorem_2_irreducible_factors :
    oneSubAB * (polyP * polyQ) = 1 - commPoly codeC ∧
    Irreducible polyP ∧
    Irreducible polyQ ∧
    polyP.totalDegree = 10 ∧
    polyQ.totalDegree = 10 ∧
    ¬ Associated polyP polyQ := by
  sorry

/-- **Section 6 (letter probabilities)**: On `a + b = 1`, the mean codeword
length `(a ∂_a + b ∂_b)\overline{C}` equals `p * q`, and `q` agrees on `a + b = 1`
with the polynomial `polyQPos = (1 + ab(a + b - 1)) * q`, whose coefficients are
all nonnegative. -/
theorem section_6_letter_probabilities :
    (∀ (R : Type) [CommRing R] (a b : R), a + b = 1 →
      (∑ w ∈ codeC, (w.length : R) * a ^ (w.count Letter.a) * b ^ (w.count Letter.b) =
        a * MvPolynomial.aeval (abEval a b) (MvPolynomial.pderiv Letter.a (commPoly codeC)) +
        b * MvPolynomial.aeval (abEval a b) (MvPolynomial.pderiv Letter.b (commPoly codeC))) ∧
      (a * MvPolynomial.aeval (abEval a b) (MvPolynomial.pderiv Letter.a (commPoly codeC)) +
        b * MvPolynomial.aeval (abEval a b) (MvPolynomial.pderiv Letter.b (commPoly codeC)) =
        MvPolynomial.aeval (abEval a b) (polyP * polyQ))) ∧
    (∀ m : Letter →₀ ℕ, 0 ≤ polyQPos.coeff m) ∧
    (∀ (R : Type) [CommRing R] (a b : R), a + b = 1 →
      MvPolynomial.aeval (abEval a b) polyQPos = MvPolynomial.aeval (abEval a b) polyQ) := by
  sorry

/-- **Section 7 (finite completion of the 39 words)**: The 39 eligible words
`codeC39 ⊆ codeC` admit the finite maximal completion `codeC`, require `127`
of the `126 = C(9, 4)` words of composition `(5, 4)`, and no superset of
`codeC39` is commutatively equivalent to a prefix set. -/
theorem section_7_finite_completion_39 :
    codeC39.card = 39 ∧
    (∑ w ∈ codeC39, Nat.choose (9 - w.length) (5 - w.count Letter.a)) = 127 ∧
    Nat.choose 9 4 = 126 ∧
    codeC39 ⊆ codeC ∧
    IsMaximalCode (codeC : Set Word) ∧
    ∀ S : Set Word, (codeC39 : Set Word) ⊆ S →
      ¬ ∃ B : Set Word, IsPrefixSet B ∧ CommutativelyEquivalent S B := by
  sorry

/-- **Section 7 (failure of positive factorization)**: `codeC` admits no
positive factorization `1 - C = P'(1 - A)Q'` in `ℤ⟨a, b⟩`. -/
theorem section_7_no_positive_factorization :
    ¬ HasPositiveFactorization codeC := by
  sorry

/-- **Corollary 3 (exact amplified family)**: For every `r : ℕ`, `codeCr r` is
a finite maximal binary code whose commutative quotient `Qr` has exact negative
coefficients `-(12 ^ i)` at `(5 + 6i, 4 + 9i)` for `0 ≤ i ≤ r`, and no other
negative coefficients. -/
theorem corollary_3_exact_family (r : ℕ) :
    IsMaximalCode (codeCr r : Set Word) ∧
    ∃ Qr : MvPolynomial Letter ℤ,
      oneSubAB * Qr = 1 - commPoly (codeCr r) ∧
      (∀ i ≤ r, Qr.coeff (abDeg (5 + 6 * i) (4 + 9 * i)) = -((12 : ℤ) ^ i)) ∧
      (∀ m : Letter →₀ ℕ, Qr.coeff m < 0 ↔ ∃ i ≤ r, m = abDeg (5 + 6 * i) (4 + 9 * i)) := by
  sorry

/-- **Corollary 3 (unbounded negative coefficients and magnitudes)**: For finite
maximal binary codes, both the number of negative coefficients of the
commutative quotient and their absolute values are unbounded. -/
theorem corollary_3_unbounded_negatives (N : ℕ) :
    ∃ (C : Finset Word) (Q : MvPolynomial Letter ℤ),
      IsMaximalCode (C : Set Word) ∧
      oneSubAB * Q = 1 - commPoly C ∧
      N < (Q.support.filter fun m => Q.coeff m < 0).card ∧
      ∃ m : Letter →₀ ℕ, Q.coeff m < -(N : ℤ) := by
  sorry

end CommutativeEquivalenceCounterexamplePalomar
