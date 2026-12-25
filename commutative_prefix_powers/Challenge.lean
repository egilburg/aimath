module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Choose.Multinomial

@[expose] public section

set_option autoImplicit false

/-!
# Commutatively prefix powers of finite codes

This statement file defines the mathematical vocabulary and headline claims of
*Commutatively prefix powers of finite codes* (revision r1) using only Mathlib
imports. Its theorem bodies are deliberate proof holes for Comparator.
The corresponding proved declarations live in `Solution.lean`.
-/

namespace CommutativePrefixPowers

/-- A set `X` of words over an alphabet `α` is a *code* if every element of `X` is nonempty
and every word in `X*` has a unique factorization into elements of `X`. -/
def IsCode {α : Type*} (X : Set (List α)) : Prop :=
  (∀ w ∈ X, w ≠ []) ∧
    ∀ l₁ l₂ : List (List α),
      (∀ w ∈ l₁, w ∈ X) → (∀ w ∈ l₂, w ∈ X) → l₁.flatten = l₂.flatten → l₁ = l₂

/-- A set `X` of words over `α` is a *prefix code* if every element is nonempty and no element
is a proper prefix of another. -/
def IsPrefixCode {α : Type*} (X : Set (List α)) : Prop :=
  (∀ w ∈ X, w ≠ []) ∧ ∀ u ∈ X, ∀ v ∈ X, u <+: v → u = v

/-- Two sets of words over `α` are *commutatively equivalent* if there is a bijection between
them preserving the number of occurrences of each letter. -/
def IsCommutativelyEquiv {α : Type*} [DecidableEq α] (X Y : Set (List α)) : Prop :=
  ∃ e : X ≃ Y, ∀ (w : X) (c : α), (e w : List α).count c = (w : List α).count c

/-- A set of words is *commutatively prefix* if it is commutatively equivalent to a prefix
code. -/
def IsCommutativelyPrefix {α : Type*} [DecidableEq α] (X : Set (List α)) : Prop :=
  ∃ Y : Set (List α), IsPrefixCode Y ∧ IsCommutativelyEquiv X Y

/-- The `r`-th power `X^r` of a set of words `X`: the set of products of exactly `r` words
of `X`. -/
def codePow {α : Type*} (X : Set (List α)) (r : ℕ) : Set (List α) :=
  {w | ∃ l : List (List α), l.length = r ∧ (∀ u ∈ l, u ∈ X) ∧ l.flatten = w}

/-- The `r`-th power of a finite set of words as a `Finset`, computed by iterated concatenation. -/
def codePowFinset {α : Type*} [DecidableEq α] (X : Finset (List α)) : ℕ → Finset (List α)
  | 0 => {[]}
  | r + 1 => (X ×ˢ codePowFinset X r).image fun p => p.1 ++ p.2

/-- A code `X` is *complete* if every word over `α` occurs as a factor of some product of
codewords in `X`. -/
def IsCompleteCode {α : Type*} (X : Set (List α)) : Prop :=
  IsCode X ∧
    ∀ w : List α, ∃ (p s : List α) (l : List (List α)),
      (∀ u ∈ l, u ∈ X) ∧ l.flatten = p ++ w ++ s

/-- A code `X` is *maximal* if no strictly larger set of words over `α` is a code. -/
def IsMaximalCode {α : Type*} (X : Set (List α)) : Prop :=
  IsCode X ∧ ∀ Y : Set (List α), IsCode Y → X ⊆ Y → Y = X

/-- The coefficient of the monomial with letter-count vector `v : α → ℕ` in the formal series
`(1 - W) / (1 - ∑_{a ∈ α} a)`: the number of all words with counts `v` minus the sum, over all
`w ∈ W` with letter counts pointwise at most `v`, of the number of continuations of `w` with
counts `v`. -/
def treeExcess {α : Type*} [Fintype α] [DecidableEq α]
    (W : Finset (List α)) (v : α → ℕ) : ℤ :=
  (Nat.multinomial Finset.univ v : ℤ) -
    ∑ w ∈ W.filter (fun w => ∀ c : α, w.count c ≤ v c),
      (Nat.multinomial Finset.univ (fun c => v c - w.count c) : ℤ)

end CommutativePrefixPowers

namespace CommutativePrefixPowersPalomar

open CommutativePrefixPowers

/-- **Theorem 1**: There exists a code `X` of `342` words over `{a, b, z}` (`Fin 3`), of
maximum word length `18`, such that for every integer `r ≥ 1`, no prefix code is commutatively
equivalent to `X^r`. -/
theorem theorem_1_no_commutatively_prefix_power :
    ∃ X : Finset (List (Fin 3)),
      IsCode (X : Set (List (Fin 3))) ∧
      X.card = 342 ∧
      (∀ w ∈ X, w.length ≤ 18) ∧
      (∃ w ∈ X, w.length = 18) ∧
      ∀ r : ℕ, 1 ≤ r → ¬ IsCommutativelyPrefix (codePow (X : Set (List (Fin 3))) r) := by
  sorry

/-- **Section 5 (Prefix-tree criterion)**: Over any finite alphabet `α`, a finite set `W` of
nonempty words is commutatively equivalent to a prefix code if and only if every coefficient
of the formal series `(1 - W) / (1 - ∑_{a ∈ α} a)` is nonnegative. -/
theorem prefix_tree_criterion {α : Type*} [Fintype α] [DecidableEq α]
    (W : Finset (List α)) (hne : ∀ w ∈ W, w ≠ []) :
    IsCommutativelyPrefix (W : Set (List α)) ↔
      ∀ v : α → ℕ, 0 ≤ treeExcess W v := by
  sorry

/-- **Sections 3–6 (Exact obstruction, incompleteness, extension, and supercode persistence)**:
The 342-word ternary code `X` of maximum length `18` is incomplete (indeed `zzabzb` can be
adjoined while preserving unique decipherability), has prefix-tree excess exactly `-1` at
letter counts `(8r - 2, 3r, 1)` for every `r ≥ 1`, and for every code `Z` containing `X` and
every `r ≥ 1`, `Z^r` is not commutatively equivalent to any prefix code. -/
theorem theorem_1_obstruction_and_extensions :
    ∃ X : Finset (List (Fin 3)),
      IsCode (X : Set (List (Fin 3))) ∧
      X.card = 342 ∧
      (∀ w ∈ X, w.length ≤ 18) ∧
      (∃ w ∈ X, w.length = 18) ∧
      ¬ IsCompleteCode (X : Set (List (Fin 3))) ∧
      (let w₀ : List (Fin 3) := [2, 2, 0, 1, 2, 1]
       w₀ ∉ X ∧ IsCode (insert w₀ (X : Set (List (Fin 3))))) ∧
      (∀ r : ℕ, 1 ≤ r →
        treeExcess (codePowFinset X r) ![8 * r - 2, 3 * r, 1] = -1) ∧
      (∀ Z : Set (List (Fin 3)), IsCode Z → (X : Set (List (Fin 3))) ⊆ Z →
        ∀ r : ℕ, 1 ≤ r → ¬ IsCommutativelyPrefix (codePow Z r)) := by
  sorry

/-- **Section 6 (Uniform right part comparison)**: Replacing the exceptional right part `S`
after the empty left word by `R` yields a code `X₀` of `331` words over `{a, b, z}` that is
already commutatively prefix (and hence every positive power `X₀^r` is commutatively prefix). -/
theorem section_6_uniform_right_part_comparison :
    ∃ X₀ : Finset (List (Fin 3)),
      IsCode (X₀ : Set (List (Fin 3))) ∧
      X₀.card = 331 ∧
      IsCommutativelyPrefix (X₀ : Set (List (Fin 3))) ∧
      ∀ r : ℕ, 1 ≤ r → IsCommutativelyPrefix (codePow (X₀ : Set (List (Fin 3))) r) := by
  sorry

/-- **Theorem 2**: There is a finite complete binary code `E` which is not commutatively
prefix, although `E^2` is commutatively prefix. -/
theorem theorem_2_complete_binary_code_square_prefix :
    ∃ E : Finset (List (Fin 2)),
      IsCompleteCode (E : Set (List (Fin 2))) ∧
      ¬ IsCommutativelyPrefix (E : Set (List (Fin 2))) ∧
      IsCommutativelyPrefix (codePow (E : Set (List (Fin 2))) 2) := by
  sorry

/-- **Section 7 (Explicit 307-word complete binary witness)**: There is a binary code `E` of
`307` words and maximum length `21` that is both complete and maximal, satisfies the Kraft
equality `∑_{w ∈ E} 2^(21 - |w|) = 2^21`, has prefix-tree excess `-1` at letter counts
`(5, 4)` (so `E` is not commutatively prefix), and has nonnegative prefix-tree excess at every
count vector for `E^2` (so `E^2` is commutatively prefix). -/
theorem theorem_2_explicit_307_properties :
    ∃ E : Finset (List (Fin 2)),
      IsCompleteCode (E : Set (List (Fin 2))) ∧
      IsMaximalCode (E : Set (List (Fin 2))) ∧
      E.card = 307 ∧
      (∀ w ∈ E, w.length ≤ 21) ∧
      (∃ w ∈ E, w.length = 21) ∧
      (∑ w ∈ E, 2 ^ (21 - w.length) = 2 ^ 21) ∧
      treeExcess E ![5, 4] = -1 ∧
      ¬ IsCommutativelyPrefix (E : Set (List (Fin 2))) ∧
      (∀ v : Fin 2 → ℕ, 0 ≤ treeExcess (codePowFinset E 2) v) ∧
      IsCommutativelyPrefix (codePow (E : Set (List (Fin 2))) 2) := by
  sorry

/-- **Theorem 3**: There is a finite complete code `Z` of `4,213` words on `{a, b, z}` (`Fin 3`),
of maximum length `32`, for which no positive power `Z^r` (`r ≥ 1`) is commutatively prefix;
and there is also a finite complete binary code `W` of `100,993` words on `{x, y}` (`Fin 2`),
of maximum length `64`, for which no positive power `W^r` (`r ≥ 1`) is commutatively prefix.
This disproves de Luca's Conjecture 3 and answers Carpi and D'Alessandro even on two letters. -/
theorem theorem_3_complete_permanent_deficit :
    (∃ Z : Finset (List (Fin 3)),
      IsCompleteCode (Z : Set (List (Fin 3))) ∧
      Z.card = 4213 ∧
      (∀ w ∈ Z, w.length ≤ 32) ∧
      (∃ w ∈ Z, w.length = 32) ∧
      ∀ r : ℕ, 1 ≤ r → ¬ IsCommutativelyPrefix (codePow (Z : Set (List (Fin 3))) r)) ∧
    (∃ W : Finset (List (Fin 2)),
      IsCompleteCode (W : Set (List (Fin 2))) ∧
      W.card = 100993 ∧
      (∀ w ∈ W, w.length ≤ 64) ∧
      (∃ w ∈ W, w.length = 64) ∧
      ∀ r : ℕ, 1 ≤ r → ¬ IsCommutativelyPrefix (codePow (W : Set (List (Fin 2))) r)) := by
  sorry

/-- **Sections 8–9 (Explicit 4,213-word complete ternary witness and permanent deficit)**:
There is a ternary code `Z` of `4,213` words and maximum length `32` that is both complete and
maximal, satisfies the Kraft equality `∑_{w ∈ Z} 3^(32 - |w|) = 3^32`, contains `zz`, has
prefix-tree excess exactly `-1` at letter counts `(8r - 2, 3r, 1)` for every `r ≥ 1`, and has
no commutatively prefix positive power `Z^r`. -/
theorem theorem_3_complete_ternary_properties :
    ∃ Z : Finset (List (Fin 3)),
      IsCompleteCode (Z : Set (List (Fin 3))) ∧
      IsMaximalCode (Z : Set (List (Fin 3))) ∧
      Z.card = 4213 ∧
      (∀ w ∈ Z, w.length ≤ 32) ∧
      (∃ w ∈ Z, w.length = 32) ∧
      (∑ w ∈ Z, 3 ^ (32 - w.length) = 3 ^ 32) ∧
      [2, 2] ∈ Z ∧
      (∀ r : ℕ, 1 ≤ r →
        treeExcess (codePowFinset Z r) ![8 * r - 2, 3 * r, 1] = -1) ∧
      (∀ r : ℕ, 1 ≤ r → ¬ IsCommutativelyPrefix (codePow (Z : Set (List (Fin 3))) r)) := by
  sorry

/-- **Section 10 (Explicit 100,993-word complete binary witness and permanent deficit)**:
There is a binary code `W` of `100,993` words and maximum length `64` that is both complete and
maximal, satisfies the Kraft equality `∑_{w ∈ W} 2^(64 - |w|) = 2^64`, has prefix-tree excess
exactly `-2` at letter counts `(16r - 3, 6r + 1)` for every `r ≥ 1`, and has no commutatively
prefix positive power `W^r`. -/
theorem theorem_3_complete_binary_properties :
    ∃ W : Finset (List (Fin 2)),
      IsCompleteCode (W : Set (List (Fin 2))) ∧
      IsMaximalCode (W : Set (List (Fin 2))) ∧
      W.card = 100993 ∧
      (∀ w ∈ W, w.length ≤ 64) ∧
      (∃ w ∈ W, w.length = 64) ∧
      (∑ w ∈ W, 2 ^ (64 - w.length) = 2 ^ 64) ∧
      (∀ r : ℕ, 1 ≤ r →
        treeExcess (codePowFinset W r) ![16 * r - 3, 6 * r + 1] = -2) ∧
      (∀ r : ℕ, 1 ≤ r → ¬ IsCommutativelyPrefix (codePow (W : Set (List (Fin 2))) r)) := by
  sorry

/-- **Section 10 (Larger alphabets and the unary case)**: Over every finite alphabet `α` of size
at least `2`, there exists a finite complete and maximal code `W` such that no positive power
`W^r` (`r ≥ 1`) is commutatively prefix. Conversely, over a one-letter alphabet (`|α| = 1`),
every finite complete code is a singleton and is already a prefix code. -/
theorem section_10_larger_alphabets_and_unary :
    (∀ (α : Type) [Fintype α] [DecidableEq α], 2 ≤ Fintype.card α →
      ∃ W : Finset (List α),
        IsCompleteCode (W : Set (List α)) ∧
        IsMaximalCode (W : Set (List α)) ∧
        ∀ r : ℕ, 1 ≤ r → ¬ IsCommutativelyPrefix (codePow (W : Set (List α)) r)) ∧
    (∀ (α : Type) [Fintype α] [DecidableEq α], Fintype.card α = 1 →
      ∀ X : Finset (List α), IsCompleteCode (X : Set (List α)) →
        X.card = 1 ∧ IsPrefixCode (X : Set (List α)) ∧
        IsCommutativelyPrefix (X : Set (List α))) := by
  sorry

end CommutativePrefixPowersPalomar
