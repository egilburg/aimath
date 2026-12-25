/-
Adapted from Siyuan Li, "A Binary Counterexample to Schützenberger's Factorization
Conjecture", https://github.com/SatoriYoukai/schutzenberger-counterexample at commit
23a117132fbbf41099a13ebc510beecc0a87f773, file lean/Schutzenberger/Definitions.lean.
Copyright (c) 2026 Siyuan Li. Released under the MIT License; the full license text
is in FourWordCompletion/Li/LICENSE-MIT.txt. Modifications: module paths and the
enclosing namespace were renamed (Schutzenberger -> FourWordCompletion.Li), and
Lean module-system headers (`module`, `public import`, `@[expose] public section`)
were added.
-/
module

public import Init

/-!
# Finite maximal codes and the factorization conjecture

A language is a predicate on lists. All quantifiers over words, parses and
extensions are unbounded. In particular maximality allows infinite extensions.
-/

@[expose] public section

namespace FourWordCompletion.Li

universe u

abbrev Word (α : Type u) := List α
abbrev Language (α : Type u) := Word α → Prop

variable {α : Type u}

/-- The language has a finite enumeration. -/
def FiniteLanguage (C : Language α) : Prop :=
  ∃ ws : List (Word α), ∀ w, C w ↔ w ∈ ws

/-- All entries of a sequence of words belong to the language. -/
def Parses (C : Language α) (xs : List (Word α)) : Prop :=
  ∀ x ∈ xs, C x

/-- Kleene star, including the empty sequence. -/
def Star (C : Language α) (w : Word α) : Prop :=
  ∃ xs : List (Word α), Parses C xs ∧ xs.flatten = w

/-- A code consists of nonempty words and admits unique decoding. -/
def IsCode (C : Language α) : Prop :=
  ¬ C [] ∧ ∀ xs ys : List (Word α),
    Parses C xs → Parses C ys → xs.flatten = ys.flatten → xs = ys

/-- No larger code on the same alphabet contains C. -/
def IsMaximal (C : Language α) : Prop :=
  ∀ D : Language α, IsCode D → (∀ w, C w → D w) → ∀ w, D w → C w

def FiniteMaximalCode (C : Language α) : Prop :=
  FiniteLanguage C ∧ IsCode C ∧ IsMaximal C

/-- Membership of a triple in the domain S × C* × P for the word w. -/
def Split (C P S : Language α) (w s x p : Word α) : Prop :=
  S s ∧ Star C x ∧ P p ∧ s ++ x ++ p = w

/-- Every word has exactly one decomposition in the indicated order. -/
def Factorizes (C P S : Language α) : Prop :=
  ∀ w : Word α, ∃ s x p, Split C P S w s x p ∧
    ∀ s' x' p', Split C P S w s' x' p' → s' = s ∧ x' = x ∧ p' = p

def HasFiniteFactorization (C : Language α) : Prop :=
  ∃ P S : Language α, FiniteLanguage P ∧ FiniteLanguage S ∧ Factorizes C P S

/-- Schützenberger's conjecture, on all nonempty finite alphabets. -/
def FactorizationConjecture : Prop :=
  ∀ (α : Type) (_ : Nonempty α) (_ : ∃ xs : List α, ∀ x, x ∈ xs),
    ∀ C : Language α, FiniteMaximalCode C → HasFiniteFactorization C

end FourWordCompletion.Li
