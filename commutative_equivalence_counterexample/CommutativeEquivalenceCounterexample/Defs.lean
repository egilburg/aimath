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
# Core definitions for `CommutativeEquivalenceCounterexample`

Verbatim shared mathematical vocabulary and explicit construction from
`Challenge.lean` (Sections 1, 3, 5, 6, 7 of *A counterexample to the commutative
equivalence conjecture*, public r2).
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
