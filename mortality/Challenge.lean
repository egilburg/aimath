module

public import Mathlib.Algebra.Module.End
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Analysis.Normed.Operator.Mul
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Rat.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Quotient.Basic

@[expose] public section

set_option autoImplicit false

/-!
# Minimum-Rank and Mortality Bounds for Finite Real Matrix Monoids

This statement file defines the mathematical vocabulary and headline claims of
*Minimum-Rank and Mortality Bounds for Finite Real Matrix Monoids* (public
revision r4) using only Mathlib imports. Its theorem bodies are deliberate proof
holes for Comparator. The corresponding proved declarations live in
`Solution.lean`.

Note on section numbering: in the rendered r4 PDF, Section 1 is the opening
*Document status and AI disclosure* section, so the headline results appear as
Theorem 2.1 (and eq. (1)), Theorem 6.1, Theorem 7.1, Proposition 7.2,
Proposition 8.1, and Theorem 9.1 (numbered Theorems 1.1, 5.1, 6.1, 8.1 and
Propositions 6.2, 7.1 in r3).
-/

noncomputable section

open scoped BigOperators

namespace FiniteMonoidMortality

/-- Product of a word of matrices in list order (`[] ↦ 1`). -/
def matrixWord {A ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*} [Semiring R]
    (M : A → Matrix ι ι R) (w : List A) : Matrix ι ι R :=
  (w.map M).prod

/-- The minimum-rank word-length bound `B(n, s) = n * 2^(n - s) + s*(s - 1)/2 - n*(n + 1)/2`. -/
def minimumRankBound (n s : ℕ) : ℕ :=
  n * 2 ^ (n - s) + s * (s - 1) / 2 - n * (n + 1) / 2

/-- The mortality specialization `B(n, 0) = n * 2^n - n*(n + 1)/2`. -/
def improvedMortalityBound (n : ℕ) : ℕ :=
  n * 2 ^ n - n * (n + 1) / 2

/-- The planar order-3 rotation `R = !![-1, -1; 1, 0]` of the classical Černý pair. -/
def mortalityRotation : Matrix (Fin 2) (Fin 2) ℤ := !![-1, -1; 1, 0]

/-- The planar rank-1 projection `P = !![1, 0; 0, 0]`. -/
def mortalityProjection : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; 0, 0]

/-- Two-letter generator family `(false ↦ R, true ↦ P)` attaining planar mortality threshold 4. -/
def mortalityExample : Bool → Matrix (Fin 2) (Fin 2) ℤ
  | false => mortalityRotation
  | true => mortalityProjection

/-- Product of a word of endomorphisms in list order (`[] ↦ 1`). -/
def endWord {K E A : Type*} [Ring K] [AddCommGroup E] [Module K E]
    (T : A → Module.End K E) (w : List A) : Module.End K E :=
  (w.map T).prod

/-- Factor mortality bound `f(d)`: `4` at dimension `2`, `B(d, 0)` otherwise. -/
def factorMortalityBound (d : ℕ) : ℕ :=
  if d = 2 then 4 else improvedMortalityBound d

/-- Subquotient `U / (U ∩ V)` along a flag step. -/
abbrev flagSection {E : Type*} [AddCommGroup E] [Module ℝ E]
    (U V : Submodule ℝ E) := U ⧸ V.comap U.subtype

/-- Block-diagonal generator acting on block `a.1` via `M a.1 a.2` and as identity elsewhere. -/
def blockMortalityDigit {I A R : Type*} [DecidableEq I] [Semiring R]
    (d : I → ℕ) (M : ∀ i, A → Matrix (Fin (d i)) (Fin (d i)) R)
    (a : I × A) : Matrix (Σ i, Fin (d i)) (Σ i, Fin (d i)) R :=
  Matrix.blockDiagonal' (fun i => if a.1 = i then M i a.2 else 1)

/-- Index type for `k1` one-dimensional blocks and `k2` two-dimensional blocks. -/
abbrev smallBlockIndex (k1 k2 : ℕ) := Fin k1 ⊕ Fin k2

/-- Dimension (`1` or `2`) of each block in the sharp small-factor construction. -/
abbrev smallBlockDim {k1 k2 : ℕ} : smallBlockIndex k1 k2 → ℕ
  | .inl _ => 1
  | .inr _ => 2

/-- Local integer generators on each block (`0` on 1D blocks; `mortalityExample` on 2D blocks). -/
def smallBlockDigit {k1 k2 : ℕ} (i : smallBlockIndex k1 k2) :
    Bool → Matrix (Fin (smallBlockDim i)) (Fin (smallBlockDim i)) ℤ :=
  match i with
  | .inl _ => fun _ => 0
  | .inr _ => mortalityExample

/-- Product of a word of continuous `ℝ`-linear operators on `ℂ` in list order. -/
def continuousWord {A : Type*} (T : A → (ℂ →L[ℝ] ℂ)) (w : List A) : ℂ →L[ℝ] ℂ :=
  (w.map T).prod

/-- Straight-line program gate over alphabet `A` (empty word, single letter, or concatenation). -/
inductive WordGate (A : Type*) where
  | empty
  | input (a : A)
  | append (i j : ℕ)
  deriving DecidableEq

/-- Evaluate one gate against already-evaluated tail words `v`. -/
def wordGateEval {A : Type*} (v : List (List A)) : WordGate A → List A
  | .empty => []
  | .input a => [a]
  | .append i j => v.getD i [] ++ v.getD j []

/-- Evaluate all gates of a reverse-stored SLP to their expanded words. -/
def wordProgramEval {A : Type*} : List (WordGate A) → List (List A)
  | [] => []
  | g :: p => let v := wordProgramEval p; wordGateEval v g :: v

/-- Expanded output word of a straight-line program (head gate). -/
def wordProgramRoot {A : Type*} (p : List (WordGate A)) : List A :=
  (wordProgramEval p).getD 0 []

/-- Evaluate one gate directly in a monoid `R`. -/
def wordGateValue {A R : Type*} [Monoid R] (M : A → R) (v : List R) : WordGate A → R
  | .empty => 1
  | .input a => M a
  | .append i j => v.getD i 1 * v.getD j 1

/-- Evaluate all gates of a straight-line program in a monoid `R`. -/
def wordProgramValues {A R : Type*} [Monoid R] (M : A → R) : List (WordGate A) → List R
  | [] => []
  | g :: p => let v := wordProgramValues M p; wordGateValue M v g :: v

/-- Output value of a straight-line program evaluated directly in a monoid `R`. -/
def wordProgramValue {A R : Type*} [Monoid R] (M : A → R) (p : List (WordGate A)) : R :=
  (wordProgramValues M p).getD 0 1

/-- A gate is valid over a tail of length `n` when its relative indices are in bounds. -/
def wordGateValid {A : Type*} (n : ℕ) : WordGate A → Prop
  | .empty => True
  | .input _ => True
  | .append i j => i < n ∧ j < n

/-- A straight-line program is valid when every gate refers only to earlier (tail) gates. -/
def wordProgramValid {A : Type*} : List (WordGate A) → Prop
  | [] => True
  | g :: p => wordGateValid p.length g ∧ wordProgramValid p

/-- Gate-count bound `1 + n * (2 * (1 + n * (n + 1) / 2) + 1) = n^3 + n^2 + 3*n + 1`. -/
def mortalitySLPGateBound (n : ℕ) : ℕ :=
  1 + n * (2 * (1 + n * (n + 1) / 2) + 1)

end FiniteMonoidMortality

namespace FiniteMonoidMortalityPalomar

open FiniteMonoidMortality

/-- **Theorem 2.1 (real minimum rank)**: Every finite real `n × n` matrix monoid has a word
attaining its minimum rank `s` of length at most `B(n, s)`. -/
theorem theorem_minimum_rank_real {A : Type*} {n : ℕ}
    (M : A → Matrix (Fin n) (Fin n) ℝ)
    (hfinite : (Set.range (matrixWord M)).Finite) :
    ∃ w : List A,
      (∀ v : List A, (matrixWord M w).rank ≤ (matrixWord M v).rank) ∧
      w.length ≤ minimumRankBound n (matrixWord M w).rank := by
  sorry

/-- **Theorem 2.1 (rational minimum rank)**: Same minimum-rank bound over `ℚ`. -/
theorem theorem_minimum_rank_rational {A : Type*} {n : ℕ}
    (M : A → Matrix (Fin n) (Fin n) ℚ)
    (hfinite : (Set.range (matrixWord M)).Finite) :
    ∃ w : List A,
      (∀ v : List A, (matrixWord M w).rank ≤ (matrixWord M v).rank) ∧
      w.length ≤ minimumRankBound n (matrixWord M w).rank := by
  sorry

/-- **Theorem 2.1 (real mortality specialization)**: Every mortal finite real `n × n` matrix
monoid has a zero word of length at most `B(n, 0) = n * 2^n - n*(n + 1)/2`. -/
theorem theorem_mortality_real {A : Type*} {n : ℕ}
    (M : A → Matrix (Fin n) (Fin n) ℝ)
    (hfinite : (Set.range (matrixWord M)).Finite)
    (hzero : ∃ z : List A, matrixWord M z = 0) :
    ∃ z : List A, matrixWord M z = 0 ∧ z.length ≤ improvedMortalityBound n := by
  sorry

/-- **Theorem 2.1 (rational mortality specialization)**: Same mortality bound over `ℚ`. -/
theorem theorem_mortality_rational {A : Type*} {n : ℕ}
    (M : A → Matrix (Fin n) (Fin n) ℚ)
    (hfinite : (Set.range (matrixWord M)).Finite)
    (hzero : ∃ z : List A, matrixWord M z = 0) :
    ∃ z : List A, matrixWord M z = 0 ∧ z.length ≤ improvedMortalityBound n := by
  sorry

/-- **Theorem 2.1 boundary values and eq. (1)**: `B(n, n) = 0`, `B(n, 0) = n * 2^n - n*(n+1)/2`,
and for `n ≥ 2` the exact improvement over r2's bound `b(n)` is `2^(n - 2) * (n - 1) * (n - 2)`. -/
theorem theorem_minimum_rank_boundaries_and_r2_comparison (n : ℕ) :
    minimumRankBound n n = 0 ∧
    minimumRankBound n 0 = n * 2 ^ n - n * (n + 1) / 2 ∧
    (2 ≤ n →
      2 ^ (n - 1) + (2 ^ (n - 1) - 1) * (n * (n + 1) / 2) =
        improvedMortalityBound n + 2 ^ (n - 2) * (n - 1) * (n - 2)) := by
  sorry

/-- **Theorem 6.1 (real planar upper bound)**: Every mortal finite monoid of real `2 × 2`
matrices has a zero word of length at most `4`. -/
theorem theorem_plane_upper_real {Alphabet : Type*}
    (M : Alphabet → Matrix (Fin 2) (Fin 2) ℝ)
    (hf : (Set.range (matrixWord M)).Finite)
    (hzero : ∃ w : List Alphabet, matrixWord M w = 0) :
    ∃ w : List Alphabet, matrixWord M w = 0 ∧ w.length ≤ 4 := by
  sorry

/-- **Theorem 6.1 (rational planar upper bound)**: Every mortal finite monoid of rational `2 × 2`
matrices has a zero word of length at most `4`. -/
theorem theorem_plane_upper_rational {Alphabet : Type*}
    (M : Alphabet → Matrix (Fin 2) (Fin 2) ℚ)
    (hf : (Set.range (matrixWord M)).Finite)
    (hzero : ∃ w : List Alphabet, matrixWord M w = 0) :
    ∃ w : List Alphabet, matrixWord M w = 0 ∧ w.length ≤ 4 := by
  sorry

/-- **Theorem 6.1 (planar sharpness)**: The explicit integer pair `(R, P)` generates a finite
monoid with shortest zero word of exact length `4`. -/
theorem theorem_plane_sharp_example :
    (Set.range (matrixWord mortalityExample)).Finite ∧
    (∃ w : List Bool, matrixWord mortalityExample w = 0 ∧ w.length = 4) ∧
    (∀ w : List Bool, matrixWord mortalityExample w = 0 → 4 ≤ w.length) := by
  sorry

/-- **Theorem 7.1 (invariant flag bound)**: Along an invariant flag `0 = V_0, ..., V_n = E`, a
finite mortal monoid has a zero word of length at most `∑_{i < n} f(dim(V_{i+1} / V_i))`. -/
theorem theorem_invariant_flag {E A : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (T : A → Module.End ℝ E) (V : ℕ → Submodule ℝ E)
    (n : ℕ) (hbot : V 0 = ⊥) (htop : V n = ⊤)
    (hV : ∀ a i, i ≤ n → ∀ x ∈ V i, T a x ∈ V i)
    (hf : (Set.range (endWord T)).Finite) (hz : ∃ w, endWord T w = 0) :
    ∃ w : List A, endWord T w = 0 ∧
      w.length ≤ ((List.range n).map (fun i =>
        factorMortalityBound (Module.finrank ℝ (flagSection (V (i + 1)) (V i))))).sum := by
  sorry

/-- **Theorem 7.1 (prescribed small factors)**: With `k1` one-dimensional and `k2`
two-dimensional flag factors, a zero word exists of length at most `k1 + 4 * k2`. -/
theorem theorem_invariant_flag_prescribed_small_factors {E A : Type*}
    [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (T : A → Module.End ℝ E) (V : ℕ → Submodule ℝ E)
    (n k1 k2 : ℕ) (hbot : V 0 = ⊥) (htop : V n = ⊤)
    (hsmall : ∀ i < n, Module.finrank ℝ (flagSection (V (i + 1)) (V i)) = 1 ∨
      Module.finrank ℝ (flagSection (V (i + 1)) (V i)) = 2)
    (hk1 : ((List.range n).map (fun i =>
      Module.finrank ℝ (flagSection (V (i + 1)) (V i)))).count 1 = k1)
    (hk2 : ((List.range n).map (fun i =>
      Module.finrank ℝ (flagSection (V (i + 1)) (V i)))).count 2 = k2)
    (hV : ∀ a i, i ≤ n → ∀ x ∈ V i, T a x ∈ V i)
    (hf : (Set.range (endWord T)).Finite) (hz : ∃ w, endWord T w = 0) :
    ∃ w : List A, endWord T w = 0 ∧ w.length ≤ k1 + 4 * k2 := by
  sorry

/-- **Theorem 7.1 (linear bound for small factors)**: Along a nested invariant flag with
all factor dimensions in `{1, 2}`, a zero word exists of length at most `2 * dim E`. -/
theorem theorem_invariant_flag_linear_small_factors {E A : Type*}
    [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (T : A → Module.End ℝ E) (V : ℕ → Submodule ℝ E)
    (n : ℕ) (hbot : V 0 = ⊥) (htop : V n = ⊤)
    (hmono : ∀ i < n, V i ≤ V (i + 1))
    (hsmall : ∀ i < n, Module.finrank ℝ (flagSection (V (i + 1)) (V i)) = 1 ∨
      Module.finrank ℝ (flagSection (V (i + 1)) (V i)) = 2)
    (hV : ∀ a i, i ≤ n → ∀ x ∈ V i, T a x ∈ V i)
    (hf : (Set.range (endWord T)).Finite) (hz : ∃ w, endWord T w = 0) :
    ∃ w : List A, endWord T w = 0 ∧ w.length ≤ 2 * Module.finrank ℝ E := by
  sorry

/-- **Proposition 7.2 (sharp small-factor integer block systems)**: For every `k1, k2 : ℕ`, the
explicit integer block system has dimension `k1 + 2 * k2`, finite product monoid, and exact
mortality threshold `k1 + 4 * k2`. -/
theorem proposition_sharp_small_blocks (k1 k2 : ℕ) :
    Fintype.card (Σ i : smallBlockIndex k1 k2, Fin (smallBlockDim i)) = k1 + 2 * k2 ∧
    (Set.range (matrixWord (blockMortalityDigit smallBlockDim
      (@smallBlockDigit k1 k2)))).Finite ∧
    (∃ w, matrixWord (blockMortalityDigit smallBlockDim (@smallBlockDigit k1 k2)) w = 0 ∧
      w.length = k1 + 4 * k2) ∧
    (∀ w, matrixWord (blockMortalityDigit smallBlockDim (@smallBlockDigit k1 k2)) w = 0 →
      k1 + 4 * k2 ≤ w.length) := by
  sorry

/-- **Proposition 7.2 (real planar block irreducibility)**: The real action of `R` on `ℝ^2` has
no nontrivial invariant subspace. -/
theorem proposition_planar_block_irreducible (U : Submodule ℝ (Fin 2 → ℝ))
    (hU : ∀ x ∈ U, (mortalityRotation.map (Int.castRingHom ℝ)).mulVec x ∈ U) :
    U = ⊥ ∨ U = ⊤ := by
  sorry

/-- **Proposition 8.1 (boundary for the finiteness hypothesis)**: For every `N : ℕ`, two
real-linear operators on `ℂ ≃ ℝ^2` generate a bounded mortal monoid, each generator has finite
powers, and no word of length at most `N` is zero. -/
theorem proposition_bounded_periodic_no_uniform_bound (N : ℕ) :
    Module.finrank ℝ ℂ = 2 ∧
    ∃ T : Bool → (ℂ →L[ℝ] ℂ),
      Bornology.IsBounded (Set.range (continuousWord T)) ∧
      (∀ a, (Set.range (fun k : ℕ => (T a) ^ k)).Finite) ∧
      (∃ w, continuousWord T w = 0) ∧
      (∀ w, w.length ≤ N → continuousWord T w ≠ 0) := by
  sorry

/-- **Theorem 9.1 (real compressed witness)**: Every finite real `n × n` matrix monoid has a
valid nonempty straight-line program attaining minimum rank `s` with expanded length at most
`B(n, s)` and at most `mortalitySLPGateBound n` gates. -/
theorem theorem_slp_real {A : Type*} {n : ℕ}
    (M : A → Matrix (Fin n) (Fin n) ℝ)
    (hf : (Set.range (matrixWord M)).Finite) :
    ∃ p : List (WordGate A), wordProgramValid p ∧ 0 < p.length ∧
      (∀ v, (matrixWord M (wordProgramRoot p)).rank ≤ (matrixWord M v).rank) ∧
      (wordProgramRoot p).length ≤ minimumRankBound n (matrixWord M (wordProgramRoot p)).rank ∧
      p.length ≤ mortalitySLPGateBound n := by
  sorry

/-- **Theorem 9.1 (rational compressed witness)**: Same SLP existence bound over `ℚ`. -/
theorem theorem_slp_rational {A : Type*} {n : ℕ}
    (M : A → Matrix (Fin n) (Fin n) ℚ)
    (hf : (Set.range (matrixWord M)).Finite) :
    ∃ p : List (WordGate A), wordProgramValid p ∧ 0 < p.length ∧
      (∀ v, (matrixWord M (wordProgramRoot p)).rank ≤ (matrixWord M v).rank) ∧
      (wordProgramRoot p).length ≤ minimumRankBound n (matrixWord M (wordProgramRoot p)).rank ∧
      p.length ≤ mortalitySLPGateBound n := by
  sorry

/-- **Theorem 9.1 (monoid evaluation correctness)**: Evaluating a straight-line program's gates
in any monoid `R` produces the same element as evaluating its expanded root word. -/
theorem theorem_slp_value_correct {A R : Type*} [Monoid R]
    (M : A → R) (p : List (WordGate A)) :
    wordProgramValue M p = ((wordProgramRoot p).map M).prod := by
  sorry

/-- **Theorem 9.1 (exact cubic gate formula)**: `mortalitySLPGateBound n = n^3 + n^2 + 3*n + 1`
(and in particular `≤ n^3 + n^2 + 3*n + 1`). -/
theorem theorem_slp_gate_bound_cubic (n : ℕ) :
    mortalitySLPGateBound n = n ^ 3 + n ^ 2 + 3 * n + 1 := by
  sorry

end FiniteMonoidMortalityPalomar
