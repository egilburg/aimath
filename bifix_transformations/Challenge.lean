module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Set.Finite.Basic

@[expose] public section

set_option autoImplicit false

/-!
# Challenge: Generating bifix codes in recurrent languages

Self-contained Mathlib-only problem statement for the unconditional Lean v4.37.1
formalization of *Generating bifix codes in recurrent languages* (Draft 2, 31 December 2026).
All definitions avoid `String` and `Char` primitives; binary alphabets use `Fin 2`
(`0 = a`, `1 = b`). Deliberate `sorry`s appear only on the 8 Comparator theorem stubs.
-/

namespace BifixTransformations

/-- Half-open slice `v[i..j)` of a finite word `v`. -/
def slice {A : Type*} (v : List A) (i j : ℕ) : List A :=
  (v.drop i).take (j - i)

/-- Half-open slice `α[h..l)` of a bi-infinite word `α : ℤ → A`. -/
def biSlice {A : Type*} (α : ℤ → A) (h l : ℤ) : List A :=
  List.ofFn (fun i : Fin (l - h).toNat => α (h + (i.1 : ℤ)))

/-- `u` occurs strictly inside `v`: `v = p ++ u ++ s` with `p ≠ []` and `s ≠ []`. -/
def IsStrictFactor {A : Type*} (u v : List A) : Prop :=
  ∃ p s : List A, p ≠ [] ∧ s ≠ [] ∧ p ++ u ++ s = v

/-- `F` is factorial: every factor (infix) of a word in `F` lies in `F`. -/
def IsFactorial {A : Type*} (F : Set (List A)) : Prop :=
  ∀ ⦃u v : List A⦄, v ∈ F → u <:+: v → u ∈ F

/-- `F` is recurrent: any two words `u, v ∈ F` admit a bridge `t` with `u ++ t ++ v ∈ F`. -/
def IsRecurrent {A : Type*} (F : Set (List A)) : Prop :=
  ∀ ⦃u v : List A⦄, u ∈ F → v ∈ F → ∃ t : List A, u ++ t ++ v ∈ F

/-- `F` is a nonempty recurrent factorial language. -/
def IsRecurrentFactorial {A : Type*} (F : Set (List A)) : Prop :=
  F.Nonempty ∧ IsFactorial F ∧ IsRecurrent F

/-- `F` is uniformly recurrent: every word of `F` occurs as a factor in every
sufficiently long word of `F`. -/
def UniformlyRecurrent {A : Type*} (F : Set (List A)) : Prop :=
  ∀ u ∈ F, ∃ N : ℕ, ∀ v ∈ F, N ≤ v.length → u <:+: v

/-- Factor closure `Fac(S)` of a set of words `S`. -/
def facOf {A : Type*} (S : Set (List A)) : Set (List A) :=
  {u | ∃ v ∈ S, u <:+: v}

/-- `F` contains at least one letter (equivalently `F ≠ {[]}` for nonempty factorial `F`). -/
def HasLetter {A : Type*} (F : Set (List A)) : Prop :=
  ∃ a : A, [a] ∈ F

/-- A prefix code contains no empty word and no proper prefix pair. -/
def IsPrefixCode {A : Type*} (X : Set (List A)) : Prop :=
  (∀ x ∈ X, x ≠ []) ∧ (∀ x ∈ X, ∀ y ∈ X, x <+: y → x = y)

/-- A suffix code contains no empty word and no proper suffix pair. -/
def IsSuffixCode {A : Type*} (X : Set (List A)) : Prop :=
  (∀ x ∈ X, x ≠ []) ∧ (∀ x ∈ X, ∀ y ∈ X, x <:+ y → x = y)

/-- A bifix code is both a prefix code and a suffix code. -/
def IsBifixCode {A : Type*} (X : Set (List A)) : Prop :=
  IsPrefixCode X ∧ IsSuffixCode X

/-- `X` is a bifix code contained in `F`. -/
def IsBifixCodeIn {A : Type*} (F X : Set (List A)) : Prop :=
  X ⊆ F ∧ IsBifixCode X

/-- `X` is an `F`-maximal bifix code: no nonempty word of `F \ X` can be added. -/
def IsMaximalBifixIn {A : Type*} (F X : Set (List A)) : Prop :=
  IsBifixCodeIn F X ∧
    ∀ w ∈ F, w ≠ [] → IsBifixCode (insert w X) → w ∈ X

/-- All occurrence spans `[i, j)` of words of `X` inside `v` (counting overlaps). -/
def occSpans {A : Type*} (X : Set (List A)) (v : List A) : Set (ℕ × ℕ) :=
  {p | p.1 < p.2 ∧ p.2 ≤ v.length ∧ slice v p.1 p.2 ∈ X}

/-- Number of occurrences `N_X(v)` of words of `X` in `v`, counting overlaps. -/
noncomputable def occCount {A : Type*} (X : Set (List A)) (v : List A) : ℕ :=
  (occSpans X v).ncard

/-- A parse `v = s ++ z.flatten ++ p` with `z ∈ X*`, `s` having no `X`-suffix, and `p` no `X`-prefix. -/
def IsParse {A : Type*} (X : Set (List A)) (v : List A)
    (t : List A × List (List A) × List A) : Prop :=
  t.1 ++ t.2.1.flatten ++ t.2.2 = v ∧
    (∀ x ∈ t.2.1, x ∈ X) ∧
    (∀ x ∈ X, ¬ x <:+ t.1) ∧
    (∀ x ∈ X, ¬ x <+: t.2.2)

/-- Number of parses `f_X(v)` of `v` with respect to `X`. -/
noncomputable def parseCount {A : Type*} (X : Set (List A)) (v : List A) : ℕ :=
  {t | IsParse X v t}.ncard

/-- Prefix cut positions `k ∈ {0, ..., |v|}` whose prefix `v.take k` has no `X`-suffix. -/
def prefixNoCodeSuffix {A : Type*} (X : Set (List A)) (v : List A) : Set ℕ :=
  {k | k ≤ v.length ∧ ∀ x ∈ X, ¬ x <:+ v.take k}

/-- Suffix cut positions `k ∈ {0, ..., |v|}` whose suffix `v.drop k` has no `X`-prefix. -/
def suffixNoCodePrefix {A : Type*} (X : Set (List A)) (v : List A) : Set ℕ :=
  {k | k ≤ v.length ∧ ∀ x ∈ X, ¬ x <+: v.drop k}

/-- `X` has `F`-degree `d`: `d` is the maximum parse count of a word in `F`. -/
def HasDegree {A : Type*} (F X : Set (List A)) (d : ℕ) : Prop :=
  (∀ v ∈ F, parseCount X v ≤ d) ∧ (∃ v ∈ F, parseCount X v = d)

/-- The uniform layer `A^d ∩ F` of words of length `d` in `F`. -/
def uniformLayer {A : Type*} (F : Set (List A)) (d : ℕ) : Set (List A) :=
  {v ∈ F | v.length = d}

/-- `X` has right- and left-coverage on `F` at length `L`: every `v ∈ F` of length `L`
has both an `X`-prefix and an `X`-suffix. -/
def HasCoverageAt {A : Type*} (F X : Set (List A)) (L : ℕ) : Prop :=
  ∀ v ∈ F, v.length = L → (∃ x ∈ X, x <+: v) ∧ (∃ x ∈ X, x <:+ v)

/-- `α : ℤ → A` is a bi-infinite word whose finite factors are precisely `F`. -/
def IsBiInfFor {A : Type*} (F : Set (List A)) (α : ℤ → A) : Prop :=
  ∀ w : List A, w ∈ F ↔ ∃ n : ℤ, biSlice α n (n + (w.length : ℤ)) = w

/-- `[h, l)` is an occurrence of a codeword of `X` on the bi-infinite word `α`. -/
def isInterval {A : Type*} (X : Set (List A)) (α : ℤ → A) (h l : ℤ) : Prop :=
  h < l ∧ biSlice α h l ∈ X

/-- Intervals of `X` on `α` covering the unit cell `[z, z + 1)`. -/
def cellSet {A : Type*} (X : Set (List A)) (α : ℤ → A) (z : ℤ) : Set (ℤ × ℤ) :=
  {p | p.1 ≤ z ∧ z < p.2 ∧ isInterval X α p.1 p.2}

/-- Intervals of `X` on `α` strictly enclosing `[a, b)` (`h < a` and `b < l`). -/
def enclosures {A : Type*} (X : Set (List A)) (α : ℤ → A) (a b : ℤ) : Set (ℤ × ℤ) :=
  {p | p.1 < a ∧ b < p.2 ∧ isInterval X α p.1 p.2}

/-- Strict enclosure count `E_X(a, b)` on `α`. -/
noncomputable def enclCount {A : Type*} (X : Set (List A)) (α : ℤ → A) (a b : ℤ) : ℕ :=
  (enclosures X α a b).ncard

/-- `w` is a proper internal word of `B`: nonempty, a proper prefix of some word of `B`,
and a proper suffix of some (possibly different) word of `B`. -/
def IsProperInternal {A : Type*} (B : Set (List A)) (w : List A) : Prop :=
  w ≠ [] ∧
    (∃ u ∈ B, w <+: u ∧ w ≠ u) ∧
    (∃ v ∈ B, w <:+ v ∧ w ≠ v)

/-- Left quotient `G = B w⁻¹ = {g | g ++ w ∈ B}`. -/
def leftQ {A : Type*} (B : Set (List A)) (w : List A) : Set (List A) :=
  {g | g ++ w ∈ B}

/-- Right quotient `D = w⁻¹ B = {u | w ++ u ∈ B}`. -/
def rightQ {A : Type*} (B : Set (List A)) (w : List A) : Set (List A) :=
  {u | w ++ u ∈ B}

/-- `G₀ = (w D) w⁻¹ = {g | ∃ u ∈ D, g ++ w = w ++ u}`. -/
def leftQ0 {A : Type*} (B : Set (List A)) (w : List A) : Set (List A) :=
  {g | ∃ u ∈ rightQ B w, g ++ w = w ++ u}

/-- `D₀ = w⁻¹ (G w) = {u | ∃ g ∈ G, w ++ u = g ++ w}`. -/
def rightQ0 {A : Type*} (B : Set (List A)) (w : List A) : Set (List A) :=
  {u | ∃ g ∈ leftQ B w, w ++ u = g ++ w}

/-- `G₁ = G \ G₀`. -/
def leftQ1 {A : Type*} (B : Set (List A)) (w : List A) : Set (List A) :=
  leftQ B w \ leftQ0 B w

/-- `D₁ = D \ D₀`. -/
def rightQ1 {A : Type*} (B : Set (List A)) (w : List A) : Set (List A) :=
  rightQ B w \ rightQ0 B w

/-- Kleene star `S*`: finite concatenations of words from `S` (including `[]`). -/
def kleeneStar {A : Type*} (S : Set (List A)) : Set (List A) :=
  {v | ∃ L : List (List A), (∀ x ∈ L, x ∈ S) ∧ L.flatten = v}

/-- The set `w D₀* ∩ F`. -/
def wD0StarIn {A : Type*} (F B : Set (List A)) (w : List A) : Set (List A) :=
  {v ∈ F | ∃ m ∈ kleeneStar (rightQ0 B w), v = w ++ m}

/-- The removed set `G w ∪ w D`. -/
def removedWords {A : Type*} (B : Set (List A)) (w : List A) : Set (List A) :=
  {v | (∃ g ∈ leftQ B w, v = g ++ w) ∨ (∃ u ∈ rightQ B w, v = w ++ u)}

/-- The added starred set `G₁ w D₀* D₁ ∩ F`. -/
def addedWords {A : Type*} (F B : Set (List A)) (w : List A) : Set (List A) :=
  {v ∈ F | ∃ g ∈ leftQ1 B w, ∃ m ∈ kleeneStar (rightQ0 B w),
    ∃ u ∈ rightQ1 B w, v = g ++ w ++ m ++ u}

/-- The modified internal transformation
`M_w(B) = (B ∪ {w} ∪ (G₁ w D₀* D₁ ∩ F)) \ (G w ∪ w D)`. -/
def modifiedMove {A : Type*} (F B : Set (List A)) (w : List A) : Set (List A) :=
  (B ∪ {w} ∪ addedWords F B w) \ removedWords B w

/-- The ordinary (unstarred) internal transformation
`(B ∪ {w} ∪ (G₁ w D₁ ∩ F)) \ (G w ∪ w D)`. -/
def unstarredMove {A : Type*} (F B : Set (List A)) (w : List A) : Set (List A) :=
  (B ∪ {w} ∪ {v ∈ F | ∃ g ∈ leftQ1 B w, ∃ u ∈ rightQ1 B w, v = g ++ w ++ u}) \
    removedWords B w

/-- A single valid move from `B` to `Y` at degree `d` via a proper internal pivot `w`. -/
def ValidMove {A : Type*} (F : Set (List A)) (d : ℕ) (B Y : Set (List A)) : Prop :=
  B.Finite ∧ IsMaximalBifixIn F B ∧ HasDegree F B d ∧
    ∃ w : List A, IsProperInternal B w ∧ Y = modifiedMove F B w ∧
      Y.Finite ∧ IsMaximalBifixIn F Y ∧ HasDegree F Y d

/-- A chain of valid modified internal transformations driven by pivots `ws` from `B` to `Z`
through finite `F`-maximal bifix codes of `F`-degree `d`. -/
inductive ValidMoveChain {A : Type*} (F : Set (List A)) (d : ℕ) :
    List (List A) → Set (List A) → Set (List A) → Prop
  | nil {B : Set (List A)}
      (hfin : B.Finite) (hmax : IsMaximalBifixIn F B) (hdeg : HasDegree F B d) :
      ValidMoveChain F d [] B B
  | cons {w : List A} {ws : List (List A)} {B Y Z : Set (List A)}
      (hfin : B.Finite) (hmax : IsMaximalBifixIn F B) (hdeg : HasDegree F B d)
      (hw : IsProperInternal B w) (hY : Y = modifiedMove F B w)
      (hrest : ValidMoveChain F d ws Y Z) :
      ValidMoveChain F d (w :: ws) B Z

/-- A chain of valid modified internal transformations of `F`-degree `d` in which every
move satisfies `G₀ = (wD)w⁻¹ = ∅`. -/
inductive ValidZeroG0Chain {A : Type*} (F : Set (List A)) (d : ℕ) :
    List (List A) → Set (List A) → Set (List A) → Prop
  | nil {B : Set (List A)}
      (hfin : B.Finite) (hmax : IsMaximalBifixIn F B) (hdeg : HasDegree F B d) :
      ValidZeroG0Chain F d [] B B
  | cons {w : List A} {ws : List (List A)} {B Y Z : Set (List A)}
      (hfin : B.Finite) (hmax : IsMaximalBifixIn F B) (hdeg : HasDegree F B d)
      (hw : IsProperInternal B w) (hG0 : leftQ0 B w = ∅) (hY : Y = modifiedMove F B w)
      (hrest : ValidZeroG0Chain F d ws Y Z) :
      ValidZeroG0Chain F d (w :: ws) B Z

/-- Nonempty factors of words in `T`: `Fac^+(T)`. -/
def facPlus {A : Type*} (T : Set (List A)) : Set (List A) :=
  {v | v ≠ [] ∧ ∃ x ∈ T, v <:+: x}

/-- All intermediate codes along a pivot sequence starting from `B` have words in `S`. -/
inductive IntermediateWordsIn {A : Type*} (F : Set (List A)) (S : Set (List A)) :
    List (List A) → Set (List A) → Prop
  | nil {B : Set (List A)} (hsub : B ⊆ S) :
      IntermediateWordsIn F S [] B
  | cons {w : List A} {ws : List (List A)} {B : Set (List A)}
      (hsub : B ⊆ S) (hrest : IntermediateWordsIn F S ws (modifiedMove F B w)) :
      IntermediateWordsIn F S (w :: ws) B

/-- Quadratic move-count upper bound `∑_{x ∈ T} C(|x| - 1, 2)`. -/
def quadBound {A : Type*} (T : Finset (List A)) : ℕ :=
  ∑ x ∈ T, Nat.choose (x.length - 1) 2

/-- Potential `P(X) = ∑_{v ∈ S} (d - f_X(v))`. -/
noncomputable def potential {A : Type*} (S : Finset (List A)) (d : ℕ) (X : Set (List A)) : ℕ :=
  ∑ v ∈ S, (d - parseCount X v)

/-- Strict internal occurrence offsets `i` of `w` inside `x`: `1 ≤ i`, `i + |w| < |x|`,
and `slice x i (i + |w|) = w`. -/
def isInternalOffset {A : Type*} (x w : List A) (i : ℕ) : Prop :=
  1 ≤ i ∧ i + w.length < x.length ∧ slice x i (i + w.length) = w

/-- The set of strict internal codewords of `X`. -/
def internalCodewords {A : Type*} (X : Set (List A)) : Set (List A) :=
  {w ∈ X | ∃ x ∈ X, IsStrictFactor w x}

/-- `w` is a longest strict internal codeword of `X`. -/
def IsLongestInternal {A : Type*} (X : Set (List A)) (w : List A) : Prop :=
  w ∈ internalCodewords X ∧ ∀ u ∈ internalCodewords X, u.length ≤ w.length

/-- Assignment of an internal copy `[i, j)` of `w` in `[h, l)` to `[h, l)` as its
earliest strict enclosure (the left test `E_X(h, j) = 0`, equivalently `f_X(X[h..j)) = d`). -/
def isAssignedCopy {A : Type*} (X : Set (List A)) (α : ℤ → A) (h l i j : ℤ) : Prop :=
  h < i ∧ j < l ∧ isInterval X α i j ∧ enclCount X α h j = 0

/-- The predecessor code `B` defined purely from `X`, `d`, and `w` by splitting every
`x ∈ X \ {w}` at the internal copies of `w` passing the prefix test `f_X(x[0..i+|w|)) = d`. -/
def predecessorSet {A : Type*} (X : Set (List A)) (d : ℕ) (w : List A) : Set (List A) :=
  {p | ∃ x ∈ X, x ≠ w ∧ ∃ s e : ℕ, s < e ∧ e ≤ x.length ∧ p = slice x s e ∧
    (s = 0 ∨ e = x.length ∨ s + w.length < e) ∧
    (s = 0 ∨ isInternalOffset x w s ∧ parseCount X (x.take (s + w.length)) = d) ∧
    (e = x.length ∨ w.length ≤ e ∧ isInternalOffset x w (e - w.length) ∧
      parseCount X (x.take e) = d) ∧
    (∀ i : ℕ, s < i → i + w.length < e → isInternalOffset x w i →
      parseCount X (x.take (i + w.length)) ≠ d)}

/-! ### Path graph on occurrences of `w` inside a finite word `v` (§6.1) -/

/-- Vertex set of occurrences of `w` inside `v`. -/
def pathVerts {A : Type*} (v w : List A) : Set ℕ :=
  {i | i + w.length ≤ v.length ∧ slice v i (i + w.length) = w}

/-- Directed link `i → i'` corresponding to an occurrence of `w D₀ = G₀ w` in `v`. -/
def pathLink {A : Type*} (B : Set (List A)) (v w : List A) (i i' : ℕ) : Prop :=
  i < i' ∧ i ∈ pathVerts v w ∧ i' ∈ pathVerts v w ∧
    slice v i (i' + w.length) ∈ {u | ∃ m ∈ rightQ0 B w, u = w ++ m}

/-- Left flank at vertex `i`: an occurrence of `G₁ w` in `v` ending at `i + |w|`. -/
def hasLeftFlank {A : Type*} (B : Set (List A)) (v w : List A) (i : ℕ) : Prop :=
  i ∈ pathVerts v w ∧
    ∃ g ∈ leftQ1 B w, g.length ≤ i ∧ slice v (i - g.length) (i + w.length) = g ++ w

/-- Right flank at vertex `i`: an occurrence of `w D₁` in `v` starting at `i`. -/
def hasRightFlank {A : Type*} (B : Set (List A)) (v w : List A) (i : ℕ) : Prop :=
  i ∈ pathVerts v w ∧
    ∃ u ∈ rightQ1 B w, i + w.length + u.length ≤ v.length ∧
      slice v i (i + w.length + u.length) = w ++ u

/-- Number `q(v)` of flankless paths in `v`: pairs `(s, e)` of vertices connected by a
chain of links such that `s` has neither an incoming link nor a left flank, and `e` has
neither an outgoing link nor a right flank. -/
def isFlanklessPath {A : Type*} (B : Set (List A)) (v w : List A) (p : ℕ × ℕ) : Prop :=
  p.1 ∈ pathVerts v w ∧ p.2 ∈ pathVerts v w ∧
    Relation.ReflTransGen (pathLink B v w) p.1 p.2 ∧
    (∀ i₀, ¬ pathLink B v w i₀ p.1) ∧ ¬ hasLeftFlank B v w p.1 ∧
    (∀ i₁, ¬ pathLink B v w p.2 i₁) ∧ ¬ hasRightFlank B v w p.2

/-- Count `q(v)` of flankless paths inside `v`. -/
noncomputable def flanklessCount {A : Type*} (B : Set (List A)) (v w : List A) : ℕ :=
  {p | isFlanklessPath B v w p}.ncard

/-! ### Computable target-only backward algorithm (§7) -/

/-- Computable test whether `u` is a suffix of `v`. -/
def isSuffixB {A : Type*} [DecidableEq A] (u v : List A) : Bool :=
  decide (u <:+ v)

/-- Pure computable choice of a longest word in a list, if nonempty. -/
def maxByLen {A : Type*} : List (List A) → Option (List A)
  | [] => none
  | x :: xs =>
    match maxByLen xs with
    | none => some x
    | some y => if y.length ≤ x.length then some x else some y

/-- Computable parse count `f_X(v)` on a list of codewords `X`: number of prefixes
`v.take k` (`0 ≤ k ≤ |v|`) with no suffix in `X`. -/
def parseCountC {A : Type*} [DecidableEq A] (X : List (List A)) (v : List A) : ℕ :=
  ((List.range (v.length + 1)).filter
    (fun k => X.all (fun x => !isSuffixB x (v.take k)))).length

/-- Computable list of strict internal offsets of `w` inside `x`. -/
def internalOffsetsC {A : Type*} [DecidableEq A] (x w : List A) : List ℕ :=
  (List.range x.length).filter (fun i =>
    decide (1 ≤ i ∧ i + w.length < x.length ∧ slice x i (i + w.length) = w))

/-- Computable test whether `w` occurs strictly inside some word of `X`. -/
def isInternalC {A : Type*} [DecidableEq A] (X : List (List A)) (w : List A) : Bool :=
  X.any (fun x => !(internalOffsetsC x w).isEmpty)

/-- Computable choice of a longest strict internal codeword of `X`, if any. -/
def longestInternalC {A : Type*} [DecidableEq A] (X : List (List A)) : Option (List A) :=
  maxByLen (X.filter (fun w => isInternalC X w))

/-- Computable predecessor step using only the codeword list `X`, degree `d`, and pivot `w`.
No membership queries to `F` are performed. -/
def predecessorC {A : Type*} [DecidableEq A] (X : List (List A)) (d : ℕ) (w : List A) :
    List (List A) :=
  ((X.erase w).flatMap (fun x =>
    let marks := (internalOffsetsC x w).filter (fun i => parseCountC X (x.take (i + w.length)) == d)
    let starts := 0 :: marks
    let ends := marks.map (· + w.length) ++ [x.length]
    (starts.zip ends).map (fun p => slice x p.1 p.2))).eraseDups

/-- Computable degree computation from `T` alone: `1` if `T = []`, else `parseCountC T x`
for a longest word `x ∈ T`. -/
def degreeC {A : Type*} [DecidableEq A] (T : List (List A)) : ℕ :=
  match maxByLen T with
  | none => 1
  | some x => parseCountC T x

/-- Computable backward construction collecting pivots in reverse order from `X` with given fuel. -/
def buildBackwardC {A : Type*} [DecidableEq A] (d : ℕ) :
    ℕ → List (List A) → List (List A)
  | 0, _ => []
  | fuel + 1, X =>
    match longestInternalC X with
    | none => []
    | some w => w :: buildBackwardC d fuel (predecessorC X d w)

/-- Computable quadratic bound on a list of codewords. -/
def quadBoundC {A : Type*} [DecidableEq A] (T : List (List A)) : ℕ :=
  (T.eraseDups.map (fun x => Nat.choose (x.length - 1) 2)).sum

/-- Computable target-only algorithm producing the forward sequence of pivot words
from `A^d ∩ F` to `T`, with zero membership queries to `F`. -/
def targetMoveSeqC {A : Type*} [DecidableEq A] (T : List (List A)) : List (List A) :=
  (buildBackwardC (degreeC T) (quadBoundC T) T.eraseDups).reverse

/-- Total input length `n = ∑_{x ∈ T} |x|` of a list of words. -/
def totalLen {A : Type*} (T : List (List A)) : ℕ :=
  (T.map List.length).sum

/-- Symbol-by-symbol list equality test with explicit comparison cost. -/
def listEqWithCost {A : Type*} [DecidableEq A] : List A → List A → Bool × ℕ
  | [], [] => (true, 1)
  | [], _ :: _ => (false, 1)
  | _ :: _, [] => (false, 1)
  | a :: as, b :: bs =>
    if a = b then
      let r := listEqWithCost as bs
      (r.1, r.2 + 1)
    else (false, 1)

/-- Filter out all occurrences of `w`, tracking symbol-comparison costs. -/
def eraseAllWithCost {A : Type*} [DecidableEq A] (w : List A) :
    List (List A) → List (List A) × ℕ
  | [] => ([], 1)
  | x :: xs =>
    let eq := listEqWithCost x w
    let r := eraseAllWithCost w xs
    if eq.1 then (r.1, eq.2 + r.2 + 1)
    else (x :: r.1, eq.2 + r.2 + 1)

/-- Remove the first occurrence of `w` (matching `List.erase`), tracking comparison costs. -/
def eraseOneWithCost {A : Type*} [DecidableEq A] (w : List A) :
    List (List A) → List (List A) × ℕ
  | [] => ([], 1)
  | x :: xs =>
    let eq := listEqWithCost x w
    if eq.1 then (xs, eq.2 + 1)
    else
      let r := eraseOneWithCost w xs
      (x :: r.1, eq.2 + r.2 + 1)

/-- Duplicate removal keeping first occurrences (matching `List.eraseDups`),
tracking symbol-by-symbol comparison costs. -/
def eraseDupsWithCostAux {A : Type*} [DecidableEq A] :
    ℕ → List (List A) → List (List A) × ℕ
  | 0, _ => ([], 1)
  | _ + 1, [] => ([], 1)
  | fuel + 1, x :: xs =>
    let f := eraseAllWithCost x xs
    let r := eraseDupsWithCostAux fuel f.1
    (x :: r.1, f.2 + r.2 + 1)

/-- Duplicate removal matching `List.eraseDups`, with explicit step cost. -/
def eraseDupsWithCost {A : Type*} [DecidableEq A] (xs : List (List A)) :
    List (List A) × ℕ :=
  eraseDupsWithCostAux xs.length xs

/-- Prefix test with explicit symbol-comparison cost. -/
def isPrefixWithCost {A : Type*} [DecidableEq A] : List A → List A → Bool × ℕ
  | [], _ => (true, 1)
  | _ :: _, [] => (false, 1)
  | a :: as, b :: bs =>
    if a = b then
      let r := isPrefixWithCost as bs
      (r.1, r.2 + 1)
    else (false, 1)

/-- Tail-recursive list reversal with explicit step cost. -/
def reverseAuxWithCost {A : Type*} : List A → List A → ℕ → List A × ℕ
  | [], acc, c => (acc, c + 1)
  | a :: as, acc, c => reverseAuxWithCost as (a :: acc) (c + 1)

/-- List reversal with explicit step cost. -/
def reverseWithCost {A : Type*} (xs : List A) : List A × ℕ :=
  reverseAuxWithCost xs [] 0

/-- Suffix test via reversal and prefix comparison, tracking all symbol steps. -/
def isSuffixWithCost {A : Type*} [DecidableEq A] (u v : List A) : Bool × ℕ :=
  let ru := reverseWithCost u
  let rv := reverseWithCost v
  let p := isPrefixWithCost ru.1 rv.1
  (p.1, ru.2 + rv.2 + p.2 + 1)

/-- Slice `x[i..j)` with explicit traversal/copy cost. -/
def sliceWithCost {A : Type*} (x : List A) (i j : ℕ) : List A × ℕ :=
  (slice x i j, x.length + 1)

/-- Take first `k` elements with explicit traversal/copy cost. -/
def takeWithCost {A : Type*} (v : List A) (k : ℕ) : List A × ℕ :=
  (v.take k, min k v.length + 1)

/-- Check `X.all (fun x => !isSuffixB x p)` with explicit cost. -/
def noCodeSuffixWithCost {A : Type*} [DecidableEq A] :
    List (List A) → List A → Bool × ℕ
  | [], _ => (true, 1)
  | x :: xs, p =>
    let s := isSuffixWithCost x p
    if s.1 then (false, s.2 + 1)
    else
      let r := noCodeSuffixWithCost xs p
      (r.1, s.2 + r.2 + 1)

/-- Count prefixes `v.take k` for `k ∈ ks` with no suffix in `X`, tracking all costs. -/
def parseCountLoopWithCost {A : Type*} [DecidableEq A]
    (X : List (List A)) (v : List A) : List ℕ → ℕ × ℕ
  | [] => (0, 1)
  | k :: ks =>
    let tk := takeWithCost v k
    let nc := noCodeSuffixWithCost X tk.1
    let r := parseCountLoopWithCost X v ks
    ((if nc.1 then 1 else 0) + r.1, tk.2 + nc.2 + r.2 + 1)

/-- Costed `parseCountC` tracking every take, suffix check, and list step. -/
def parseCountWithCost {A : Type*} [DecidableEq A] (X : List (List A)) (v : List A) : ℕ × ℕ :=
  parseCountLoopWithCost X v (List.range (v.length + 1))

/-- Collect strict internal offsets of `w` in `x`, tracking all slice and symbol costs. -/
def internalOffsetsLoopWithCost {A : Type*} [DecidableEq A]
    (x w : List A) : List ℕ → List ℕ × ℕ
  | [] => ([], 1)
  | i :: is =>
    let r := internalOffsetsLoopWithCost x w is
    if 1 ≤ i ∧ i + w.length < x.length then
      let sl := sliceWithCost x i (i + w.length)
      let eq := listEqWithCost sl.1 w
      (if eq.1 then i :: r.1 else r.1, sl.2 + eq.2 + r.2 + 1)
    else (r.1, r.2 + 1)

/-- Costed `internalOffsetsC`. -/
def internalOffsetsWithCost {A : Type*} [DecidableEq A] (x w : List A) : List ℕ × ℕ :=
  internalOffsetsLoopWithCost x w (List.range x.length)

/-- Costed `isInternalC`. -/
def isInternalWithCost {A : Type*} [DecidableEq A] :
    List (List A) → List A → Bool × ℕ
  | [], _ => (false, 1)
  | x :: xs, w =>
    let o := internalOffsetsWithCost x w
    let r := isInternalWithCost xs w
    ((!o.1.isEmpty) || r.1, o.2 + r.2 + 1)

/-- Filter `cand` to words strictly internal in `X`, tracking all costs. -/
def filterInternalWithCost {A : Type*} [DecidableEq A]
    (X : List (List A)) : List (List A) → List (List A) × ℕ
  | [] => ([], 1)
  | w :: ws =>
    let b := isInternalWithCost X w
    let r := filterInternalWithCost X ws
    (if b.1 then w :: r.1 else r.1, b.2 + r.2 + 1)

/-- Longest word selection with explicit length-comparison cost. -/
def maxByLenWithCost {A : Type*} : List (List A) → Option (List A) × ℕ
  | [] => (none, 1)
  | x :: xs =>
    let r := maxByLenWithCost xs
    match r.1 with
    | none => (some x, r.2 + 1)
    | some y => (if y.length ≤ x.length then some x else some y, r.2 + y.length + x.length + 1)

/-- Costed `longestInternalC`. -/
def longestInternalWithCost {A : Type*} [DecidableEq A] (X : List (List A)) :
    Option (List A) × ℕ :=
  let f := filterInternalWithCost X X
  let m := maxByLenWithCost f.1
  (m.1, f.2 + m.2 + 1)

/-- Filter internal offsets passing the prefix parse count test `= d`, tracking all costs. -/
def filterMarksWithCost {A : Type*} [DecidableEq A]
    (X : List (List A)) (d : ℕ) (x w : List A) : List ℕ → List ℕ × ℕ
  | [] => ([], 1)
  | i :: is =>
    let tk := takeWithCost x (i + w.length)
    let pc := parseCountWithCost X tk.1
    let r := filterMarksWithCost X d x w is
    (if pc.1 == d then i :: r.1 else r.1, tk.2 + pc.2 + r.2 + 1)

/-- Slice a word at a list of `(start, end)` spans, tracking all slice costs. -/
def sliceSpansWithCost {A : Type*} (x : List A) : List (ℕ × ℕ) → List (List A) × ℕ
  | [] => ([], 1)
  | p :: ps =>
    let sl := sliceWithCost x p.1 p.2
    let r := sliceSpansWithCost x ps
    (sl.1 :: r.1, sl.2 + r.2 + 1)

/-- Split each word in a list at marked internal copies of `w`, tracking all costs. -/
def splitWordsWithCost {A : Type*} [DecidableEq A]
    (X : List (List A)) (d : ℕ) (w : List A) : List (List A) → List (List A) × ℕ
  | [] => ([], 1)
  | x :: xs =>
    let offs := internalOffsetsWithCost x w
    let marks := filterMarksWithCost X d x w offs.1
    let spans := (0 :: marks.1).zip (marks.1.map (· + w.length) ++ [x.length])
    let pieces := sliceSpansWithCost x spans
    let rest := splitWordsWithCost X d w xs
    (pieces.1 ++ rest.1, offs.2 + marks.2 + spans.length + pieces.2 + rest.2 + 1)

/-- Costed `predecessorC`. -/
def predecessorWithCost {A : Type*} [DecidableEq A]
    (X : List (List A)) (d : ℕ) (w : List A) : List (List A) × ℕ :=
  let er := eraseOneWithCost w X
  let sp := splitWordsWithCost X d w er.1
  let dd := eraseDupsWithCost sp.1
  (dd.1, er.2 + sp.2 + dd.2 + 1)

/-- Costed `degreeC`. -/
def degreeWithCost {A : Type*} [DecidableEq A] (T : List (List A)) : ℕ × ℕ :=
  let m := maxByLenWithCost T
  match m.1 with
  | none => (1, m.2 + 1)
  | some x =>
    let pc := parseCountWithCost T x
    (pc.1, m.2 + pc.2 + 1)

/-- Sum `Nat.choose (x.length - 1) 2` with explicit per-word cost. -/
def quadBoundLoopWithCost {A : Type*} : List (List A) → ℕ × ℕ
  | [] => (0, 1)
  | x :: xs =>
    let r := quadBoundLoopWithCost xs
    (Nat.choose (x.length - 1) 2 + r.1, x.length + r.2 + 1)

/-- Costed `quadBoundC`. -/
def quadBoundWithCost {A : Type*} [DecidableEq A] (T : List (List A)) : ℕ × ℕ :=
  let dd := eraseDupsWithCost T
  let s := quadBoundLoopWithCost dd.1
  (s.1, dd.2 + s.2 + 1)

/-- Costed `buildBackwardC`. -/
def buildBackwardWithCost {A : Type*} [DecidableEq A] (d : ℕ) :
    ℕ → List (List A) → List (List A) × ℕ
  | 0, _ => ([], 1)
  | fuel + 1, X =>
    let li := longestInternalWithCost X
    match li.1 with
    | none => ([], li.2 + 1)
    | some w =>
      let pr := predecessorWithCost X d w
      let rest := buildBackwardWithCost d fuel pr.1
      (w :: rest.1, li.2 + pr.2 + rest.2 + 1)

/-- Faithful costed version of `targetMoveSeqC`, returning `(pivots, steps)` where `steps`
counts all list traversals, slices, prefix/suffix checks, symbol comparisons, duplicate
removal, and reversal across the entire execution. -/
def targetMoveSeqWithCost {A : Type*} [DecidableEq A] (T : List (List A)) :
    List (List A) × ℕ :=
  let dg := degreeWithCost T
  let qb := quadBoundWithCost T
  let dd := eraseDupsWithCost T
  let bb := buildBackwardWithCost dg.1 qb.1 dd.1
  let rv := reverseWithCost bb.1
  (rv.1, dg.2 + qb.2 + dd.2 + bb.2 + rv.2 + 1)

/-! ### Concrete languages for the paper's examples and counterexamples -/

/-- Periodic factor language of `p^ℤ` for a word `p`. -/
def periodicLang {A : Type*} (p : List A) : Set (List A) :=
  {u | ∃ k : ℕ, u <:+: (List.replicate k p).flatten}

/-- Fibonacci substitution `a ↦ ab`, `b ↦ a` on `Fin 2` (`0 = a`, `1 = b`). -/
def fibMorph : Fin 2 → List (Fin 2)
  | 0 => [0, 1]
  | 1 => [0]

/-- `n`-th Fibonacci word (`fibWord 0 = [0]`, `fibWord 1 = [0, 1]`, `fibWord 2 = [0, 1, 0]`, ...). -/
def fibWord : ℕ → List (Fin 2)
  | 0 => [0]
  | n + 1 => (fibWord n).flatMap fibMorph

/-- The Fibonacci factor language over `Fin 2` (`0 = a`, `1 = b`). -/
def fibLang : Set (List (Fin 2)) :=
  {u | ∃ n : ℕ, u <:+: fibWord n}
end BifixTransformations

namespace BifixTransformationsPalomar

open BifixTransformations

/-- **Section 2 (Counting identity, bi-infinite coverage, and strict enclosures)**:
for any finite `F`-maximal bifix code `X` of `F`-degree `d` in a nonempty recurrent
factorial language `F` containing a letter, `f_X(v) = |v| + 1 - N_X(v)`, `X` has
two-sided coverage at its maximum codeword length `L`, a bi-infinite word `α` realizing
precisely the factors of `F` exists, cell coverage equals `d` everywhere on `α`, and
`E_X(a, b) + f_X(α[a..b)) = d` for all `a ≤ b`. -/
theorem counting_and_enclosures {A : Type*} [Fintype A] {F X : Set (List A)}
    (hF : IsRecurrentFactorial F) (hlet : HasLetter F)
    (hfin : X.Finite) (hmax : IsMaximalBifixIn F X)
    {d : ℕ} (hdeg : HasDegree F X d) :
    (∀ v : List A, parseCount X v + occCount X v = v.length + 1) ∧
    (∃ L : ℕ, 0 < L ∧ (∀ x ∈ X, x.length ≤ L) ∧ HasCoverageAt F X L) ∧
    (∃ α : ℤ → A, IsBiInfFor F α ∧
      (∀ z : ℤ, (cellSet X α z).ncard = d) ∧
      (∀ a b : ℤ, a ≤ b → enclCount X α a b + parseCount X (biSlice α a b) = d)) := by
  sorry

/-- **Sections 3-4 (Choosing `w`, no-inversion, assignment tests, context independence,
and exact inverse move)**: for any finite `F`-maximal bifix code `X` of `F`-degree `d`
with `X ≠ A^d ∩ F`, a longest strict internal codeword `w` exists, satisfies `f_X(w) < d`,
exhibits no inversion among strict enclosures, makes the left/right assignment tests
equivalent to `f_X(α[h..j)) = d` and `f_X(α[i..l)) = f_X(w) + 1` (eq. (4)), makes splitting
context-independent, and yields a finite `F`-maximal bifix predecessor `B = predecessorSet X d w`
of `F`-degree `d` whose words are factors of words in `X`, with `w` proper internal in `B`
and `M_w(B) = X`. -/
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
  sorry

/-- **Section 6 (Path eq. (5), Single-Move Theorem, containment, `w ∈ B` remark, and
uniformly recurrent degree-preservation iff)**: for any bifix code `B` and proper internal
`w`, `M_w(B)` is always bifix (even if infinite); for any `v ∈ F`, `f_Y(v) + q(v) = f_B(v)`
and `q(w) = 1` (eq. (5)); for finite `F`-maximal bifix `B` of degree `d`, `M_w(B)` is finite,
`F`-maximal bifix, and of `F`-degree `d` if and only if `w D₀* ∩ F` is finite; along any
valid move every `x ∈ B` is a factor of some `y ∈ M_w(B)`; if `w ∈ B` then `M_w(B) = B \ {w}`;
and for uniformly recurrent `F` with nonempty `G₁` and `D₁`, `G₀* w = w D₀*` and both
finiteness/`F`-maximality/degree `d` and degree `d` alone hold if and only if `F ⊈ Fac(G₀*)`. -/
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
          HasDegree F (modifiedMove F B w) d))) := by
  sorry

/-- **Sections 1 & 7 (Generation Theorem, `F = {[]}` edge case, and quadratic bound on
every valid sequence)**: every finite `F`-maximal bifix code `T` of `F`-degree `d` in a
nonempty recurrent factorial language `F` is generated from `A^d ∩ F` by a finite sequence
of valid modified internal transformations through finite `F`-maximal bifix codes of
`F`-degree `d`, with all intermediate words in `Fac^+(T)` and length at most
`∑_{x ∈ T} C(|x| - 1, 2)` — and *every* valid sequence from `A^d ∩ F` to `T` obeys the
same containment and quadratic length bound. Also covers the `F = {[]}` edge case. -/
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
  sorry

/-- **Section 7 (Potential bound, factor bound, and polynomial-time target-only algorithm)**:
for any finite `F`-maximal bifix code `T` of `F`-degree `d` given as a codeword list `TL`
of total length `n = totalLen TL`, the potential satisfies `P(T) ≤ ∑_{x ∈ T} C(|x| - 1, 2)`,
at most `n(n+1)/2` distinct nonempty factors of words in `TL` occur, `degreeC TL = d`, the
computable target-only procedure `targetMoveSeqC TL` (zero membership queries to `F`) produces
a valid move chain from `A^d ∩ F` to `T` through finite `F`-maximal bifix codes of `F`-degree
`d` with all intermediate words in `Fac^+(T)` and length at most `quadBoundC TL`, and the
faithful step-counting run `targetMoveSeqWithCost TL` produces the exact same pivot list in
at most `128 * (n + 1) ^ 9` steps. -/
theorem effective_algorithm_and_potential {A : Type*} [Fintype A] [DecidableEq A]
    {F : Set (List A)} (hF : IsRecurrentFactorial F)
    (TL : List (List A)) (hTmax : IsMaximalBifixIn F {x | x ∈ TL})
    {d : ℕ} (hTdeg : HasDegree F {x | x ∈ TL} d) :
    let T := {x | x ∈ TL}
    let ws := targetMoveSeqC TL
    (∀ (hlet : HasLetter F) (hTfin : T.Finite) (S : Finset (List A)),
      (S : Set (List A)) ⊆ facPlus T → potential S d T ≤ quadBound hTfin.toFinset) ∧
    (∀ S : Finset (List A),
      (S : Set (List A)) ⊆ facPlus T → S.card ≤ totalLen TL * (totalLen TL + 1) / 2) ∧
    degreeC TL = d ∧
    ValidMoveChain F d ws (uniformLayer F d) T ∧
    IntermediateWordsIn F (facPlus T) ws (uniformLayer F d) ∧
    ws.length ≤ quadBoundC TL ∧
    (targetMoveSeqWithCost TL).1 = ws ∧
    (targetMoveSeqWithCost TL).2 ≤ 128 * (totalLen TL + 1) ^ 9 := by
  sorry

/-- **Section 1 (Fibonacci example: why the star matters)**: in the Fibonacci factor
language over `Fin 2` (`0 = a`, `1 = b`), `B = {aa, ab, ba}` and `w = a` yield
`M_a(B) = {a, bab, baab}` (degree 2), whereas the unstarred move drops `baab`; moreover,
no single valid move with `G₀ = ∅` from *any* finite `fibLang`-maximal bifix code of
degree 2 yields `T`, and no finite sequence of valid moves with `G₀ = ∅` leads from `B`
to `T`. -/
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
    (∀ ws : List (List (Fin 2)), ¬ ValidZeroG0Chain fibLang 2 ws B T) := by
  sorry

/-- **Section 5 (Periodic example with overlapping cuts)**: in `F = Fac((0001)^ℤ)` with
`X = {00, 010001, 100010}` (degree 4) and `w = 00`, the word `010001` has overlapping
internal occurrences at offsets 2 and 3, both with prefix parse count 4 (while internal
occurrences of `00` in `100010` do not have prefix parse count 4), yielding the
predecessor `B = {0100, 000, 001, 100010}` of degree 4 with `M_{00}(B) = X` and `01001 ∉ F`. -/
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
    [0, 1, 0, 0, 1] ∉ F := by
  sorry

/-- **Sections 5-6 (Two counterexamples to the unrestricted proposition)**:
(1) In `F = {a, b}*`, `B = {aa, ab, ba, bb}` and `w = a` give an infinite output
`{a, bb} ∪ {b a^m b | m ≥ 1}`.
(2) In the uniformly recurrent language `F = Fac((aab)^ℤ)` (every factor of length `m`
occurs in every word of length `m + 2`), `B = {aab, abaa, ba}` (degree 3) and `w = a` have
`G₀ = {aba}`, `D₀ = {baa}`, nonempty `G₁ = {b}` and `D₁ = {ab}`, `Fac(G₀*) = F`, infinite
`w D₀* ∩ F`, and finite `F`-maximal bifix output `Y = {a, baab}` of degree `2 < 3`. -/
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
     (2 : ℕ) < 3) := by
  sorry

end BifixTransformationsPalomar
