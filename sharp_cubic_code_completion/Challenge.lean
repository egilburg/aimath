module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Computability.TuringMachine.Computable
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.List.Infix
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Basic

@[expose] public section

set_option autoImplicit false

/-!
# Sharp Order Bounds and a Complexity Transition for Finite Maximal Code Completion

This statement file defines the mathematical vocabulary, `Turing.FinTM2` complexity
classes, explicit encodings, and headline claims of
*Sharp order bounds and a complexity transition for finite maximal code completion*
(public revision r5) using only Mathlib imports. Its theorem bodies are deliberate
proof holes for Comparator. The corresponding proved declarations live in
`Solution.lean`.

Claim coverage:
- **Theorem 1 (`thm:order`)**:
  `theorem_1_order_bound`, `theorem_1_order_bound_cap2`,
  `theorem_1_sharp_cap2_multiword`, `theorem_1_decidable_reconstruct`.
- **Theorem 2 (`thm:single`)**:
  `theorem_2_singleton_classification`, `theorem_2_sharp_at_height_one`.
- **Theorem 3 (`thm:complexity`)**:
  `theorem_3_cap2_inP`, `theorem_3_cap2_reconstruct_polyTime`,
  `theorem_3_varAlphaCap3_npComplete`, `theorem_3_cap3_certificate_bound`.
- **Lemma 4 (`lem:structure`)**:
  `lemma_4_balanced_positivity_and_orientation`.
- **Lemma 5 (`lem:unary-row`)**:
  `lemma_5_unary_row_criterion`.
- **Lemma 6 (`lem:chart`)**:
  `lemma_6_balanced_chart_sound`, `lemma_6_balanced_chart_complete`,
  `lemma_6_worked_chart_example`.
- **Proposition 7 (`prop:runs`)**:
  `proposition_7_runs_cutoff`.
- **Theorem 8 (`thm:cubic-hardness`)**:
  `theorem_8_binary_cap3_npComplete`,
  `theorem_8_binary_cap3_ud_markers23_npComplete`.
- **Complexity Foundations (`FinTM2` Cook–Levin)**:
  `graph3Colorable_npComplete`.
-/

namespace SharpCubicCodeCompletionPalomar

section WordAndSeriesFoundations

variable {A : Type*}

/-- Binary alphabet `{a, b}` with distinguished pure letter `a` and marker `b`. -/
inductive BinLet : Type
  | a
  | b
  deriving DecidableEq, Repr, Inhabited

instance : Fintype BinLet where
  elems := {BinLet.a, BinLet.b}
  complete c := match c with
    | BinLet.a => Finset.mem_insert_self BinLet.a {BinLet.b}
    | BinLet.b => Finset.mem_insert_of_mem (Finset.mem_singleton_self BinLet.b)

/-- A set `X` of words is a (uniquely decipherable) code if every word in `X` is nonempty
and every concatenation of words in `X` has a unique factorization into words of `X`. -/
def IsCode (X : Set (List A)) : Prop :=
  (∀ x ∈ X, x ≠ []) ∧
    ∀ ws₁ ws₂ : List (List A),
      (∀ x ∈ ws₁, x ∈ X) → (∀ x ∈ ws₂, x ∈ X) → ws₁.flatten = ws₂.flatten → ws₁ = ws₂

/-- A code `C ⊆ A⁺` is maximal over `A` if no strictly larger code over `A` contains it. -/
def IsMaximalCode (C : Set (List A)) : Prop :=
  IsCode C ∧ ∀ C' : Set (List A), IsCode C' → C ⊆ C' → C' = C

/-- Noncommutative formal power series over alphabet `A` with integer coefficients. -/
abbrev WordSeries (A : Type*) : Type _ :=
  List A → ℤ

/-- Identity series `1` (coefficient `1` at `[]`, `0` elsewhere). -/
def wsOne : WordSeries A :=
  fun w => if w = [] then 1 else 0

/-- Pointwise difference `F - G` of integer formal series. -/
def wsSub (F G : WordSeries A) : WordSeries A :=
  fun w => F w - G w

/-- Characteristic series `char L` of a language `L ⊆ A*`. -/
noncomputable def wsChar (L : Set (List A)) : WordSeries A :=
  open Classical in fun w => if w ∈ L then 1 else 0

/-- Alphabet sum `∑_{a ∈ A} a` (characteristic series of length-`1` words). -/
def wsAlpha (A : Type*) : WordSeries A :=
  fun w => if w.length = 1 then 1 else 0

/-- Single monomial `c · u`. -/
noncomputable def wsSingle (u : List A) (c : ℤ) : WordSeries A :=
  open Classical in fun w => if w = u then c else 0

/-- Cauchy product `(F * G)[w] = ∑_{i = 0}^{|w|} F[w[:i]] * G[w[i:]]`. -/
def wsMul (F G : WordSeries A) : WordSeries A :=
  fun w => ∑ i : Fin (w.length + 1), F (w.take i) * G (w.drop i)

/-- Support `{w | F w ≠ 0}` of a formal series `F`. -/
def wsSupport (F : WordSeries A) : Set (List A) :=
  {w | F w ≠ 0}

/-- A formal series is a polynomial if its support is finite. -/
def IsPoly (F : WordSeries A) : Prop :=
  (wsSupport F).Finite

end WordAndSeriesFoundations

section MarkerAndCompletionFoundations

variable {A : Type*} [DecidableEq A]

/-- Number of non-`a` letters (markers) in a word `w`. -/
def nonACount (a : A) (w : List A) : ℕ :=
  w.countP (fun c => decide (c ≠ a))

/-- Auxiliary accumulator for computing the longest contiguous run of `a`. -/
def maxARunAux (a : A) : ℕ → ℕ → List A → ℕ
  | cur, best, [] => max best cur
  | cur, best, c :: w =>
    if c = a then maxARunAux a (cur + 1) best w
    else maxARunAux a 0 (max best cur) w

/-- Length of the longest contiguous run of `a` in `w`. -/
def maxARun (a : A) (w : List A) : ℕ :=
  maxARunAux a 0 0 w

/-- Height bound `H = max 1 (sup_{w ∈ X} maxARun a w)`. -/
noncomputable def heightBound (a : A) (X : Set (List A)) : ℕ :=
  max 1 (sSup (insert 0 ((maxARun a) '' X)))

/-- Finite height bound `H = max 1 (max_{w ∈ D} maxARun a w)`. -/
def finHeightBound (a : A) (D : List (List A)) : ℕ :=
  D.foldl (fun acc w => max acc (maxARun a w)) 1

/-- `X` admits a finite maximal code completion over `A` with at most `cap` markers per word. -/
def HasCapCompletion (a : A) (cap : ℕ) (X : Set (List A)) : Prop :=
  ∃ C : Set (List A), C.Finite ∧ IsMaximalCode C ∧ X ⊆ C ∧ ∀ w ∈ C, nonACount a w ≤ cap

/-- `X` admits a cap-`cap` finite maximal completion over `A` containing the pure word `a^n`. -/
def HasCapCompletionOrder (a : A) (cap n : ℕ) (X : Set (List A)) : Prop :=
  ∃ C : Set (List A), C.Finite ∧ IsMaximalCode C ∧ X ⊆ C ∧
    (∀ w ∈ C, nonACount a w ≤ cap) ∧ List.replicate n a ∈ C

/-- Marker-degree layer `r` of a formal power series. -/
def nonALayer (a : A) (F : WordSeries A) (r : ℕ) : WordSeries A :=
  fun w => if nonACount a w = r then F w else 0

/-- Maximum marker degree occurring in the support of a polynomial series (`0` otherwise). -/
noncomputable def nonADeg (a : A) (F : WordSeries A) : ℕ :=
  open Classical in if hF : IsPoly F then hF.toFinset.sup (nonACount a) else 0

/-- Interval factorization `I(X) * J(X) = [n]_X` in `ℤ[X]`. -/
def IsIntervalFact (n : ℕ) (I J : Finset ℕ) : Prop :=
  (I.sum fun i => (Polynomial.X : Polynomial ℤ) ^ i) *
      (J.sum fun j => (Polynomial.X : Polynomial ℤ) ^ j) =
    (Finset.range n).sum fun t => (Polynomial.X : Polynomial ℤ) ^ t

/-- Lifted complement `Y` of `P₀` modulo `n`. -/
def IsLiftedComplement (n : ℕ) (P₀ Y : Finset ℕ) : Prop :=
  P₀.card * Y.card = n ∧
    ∀ y₁ ∈ Y, ∀ p₁ ∈ P₀, ∀ y₂ ∈ Y, ∀ p₂ ∈ P₀,
      (y₁ + p₁) % n = (y₂ + p₂) % n → y₁ = y₂ ∧ p₁ = p₂

/-- Quotient support `{k | ∃ y ∈ Y, ∃ p ∈ P₀, (y + p) % n = k % n ∧ k < y + p}`. -/
def quotientSupport (n : ℕ) (P₀ Y : Finset ℕ) : Finset ℕ :=
  (Y ×ˢ P₀).biUnion fun q =>
    (Finset.range ((q.1 + q.2) / n)).image fun t => (q.1 + q.2) % n + t * n

/-- Unary row polynomial equation `(pi_i + P₁(X) (X - 1)) Q₀(X) = Y(X)`. -/
def UnaryRowEq (Q₀ Y P₁ : Finset ℕ) (pi_i : Bool) : Prop :=
  ((if pi_i then (1 : Polynomial ℤ) else 0) +
      (P₁.sum fun k => (Polynomial.X : Polynomial ℤ) ^ k) * (Polynomial.X - 1)) *
    (Q₀.sum fun q => (Polynomial.X : Polynomial ℤ) ^ q) =
  (Y.sum fun y => (Polynomial.X : Polynomial ℤ) ^ y)

/-- Run-profile specification of a single unary row subproblem. -/
structure UnaryRowSpec where
  order : ℕ
  P₀ : List ℕ
  Q₀ : List ℕ
  pi_i : Bool
  forcedK : List ℕ
  forcedY : List ℕ
  deriving Repr, DecidableEq

/-- Valid solution `(Y, P₁)` to a unary row specification. -/
def IsUnaryRowSolution (spec : UnaryRowSpec) (Y P₁ : Finset ℕ) : Prop :=
  UnaryRowEq spec.Q₀.toFinset Y P₁ spec.pi_i ∧
    (∀ k ∈ spec.forcedK, k ∈ P₁) ∧
    (∀ y ∈ spec.forcedY, y ∈ Y)

/-- Balanced chart data determining an oriented balanced cap-3 completion. -/
structure BalancedChartData (A : Type*) [DecidableEq A] (a : A) where
  order : ℕ
  horder_pos : 1 ≤ order
  P₀ : Finset ℕ
  Q₀ : Finset ℕ
  interval_fact : IsIntervalFact order P₀ Q₀
  T : A → ℕ → Finset ℕ
  V : A → ℕ → Finset ℕ
  T_comp : ∀ {β : A}, β ≠ a → ∀ {j : ℕ}, j ∈ Q₀ → IsLiftedComplement order Q₀ (T β j)
  V_comp : ∀ {β : A}, β ≠ a → ∀ i : ℕ, IsLiftedComplement order P₀ (V β i)
  V_cutoff : ℕ
  V_canonical : ∀ {β : A}, β ≠ a → ∀ i : ℕ, V_cutoff ≤ i → V β i = Q₀
  oneout_fixed : ∀ {β : A}, β ≠ a → ∀ (i : ℕ) {j : ℕ}, j ∈ Q₀ → i ∉ T β j → j ∈ V β i
  order_cond : ∀ {β γ : A}, β ≠ a → γ ≠ a → ∀ {i : ℕ}, i ∉ P₀ → ∀ {j : ℕ}, j ∈ Q₀ →
    ∀ t ∈ T γ j, ∀ v ∈ V β i, ∀ t' ∈ T γ j, ∀ b₀ ∈ Q₀,
      (t + v) % order = (t' + b₀) % order → t' + b₀ ≤ t + v

/-- Left factor row `L_{β, i}`. -/
def bcP1Row {a : A} (bc : BalancedChartData A a) (i : ℕ) (β : A) : Finset ℕ :=
  quotientSupport bc.order bc.P₀ (bc.V β i)

/-- Right factor column `M_{γ, j}`, vanishing outside `Q₀`. -/
def bcQ1Col {a : A} (bc : BalancedChartData A a) (γ : A) (j : ℕ) : Finset ℕ :=
  if j ∈ bc.Q₀ then quotientSupport bc.order bc.Q₀ (bc.T γ j) else ∅

/-- Active right tails `J_{β, i} = {j ∈ Q₀ | i ∈ T_{β, j}}`. -/
def bcJActive {a : A} (bc : BalancedChartData A a) (β : A) (i : ℕ) : Finset ℕ :=
  bc.Q₀.filter fun j => i ∈ bc.T β j

/-- One-marker row `F_{β, i} = V_{β, i} \ (Q₀ \ J_{β, i})`. -/
def bcC1Row {a : A} (bc : BalancedChartData A a) (i : ℕ) (β : A) : Finset ℕ :=
  bc.V β i \ (bc.Q₀ \ bcJActive bc β i)

/-- Two-marker cell predicate `a^i β a^k γ a^j ∈ C`. -/
def bcC2Cell {a : A} (bc : BalancedChartData A a) (i : ℕ) (β : A) (k : ℕ) (γ : A) (j : ℕ) : Prop :=
  j ∈ bc.Q₀ ∧
    ∃ t ∈ bc.T γ j, ∃ v ∈ bc.V β i,
      (t + v) % bc.order = k % bc.order ∧ k < t + v ∧
      (i ∉ bc.P₀ →
        ∃ t' ∈ bc.T γ j, ∃ b₀ ∈ bc.Q₀,
          (t' + b₀) % bc.order = k % bc.order ∧ t' + b₀ ≤ k)

/-- Three-marker cell predicate `a^i β a^k γ a^m δ a^j ∈ C`. -/
def bcC3Cell {a : A} (bc : BalancedChartData A a) (i : ℕ) (β : A) (k : ℕ) (_γ : A) (m : ℕ) (δ : A) (j : ℕ) :
    Prop :=
  k ∈ bcP1Row bc i β ∧ m ∈ bcQ1Col bc δ j

/-- Word membership predicate defined by a `BalancedChartData`. -/
def bcMemWord {a : A} (bc : BalancedChartData A a) (w : List A) : Prop :=
  match nonACount a w with
  | 0 => w = List.replicate bc.order a
  | 1 => ∃ (i : ℕ) (β : A) (j : ℕ),
      β ≠ a ∧ w = List.replicate i a ++ [β] ++ List.replicate j a ∧ j ∈ bcC1Row bc i β
  | 2 => ∃ (i : ℕ) (β : A) (k : ℕ) (γ : A) (j : ℕ),
      β ≠ a ∧ γ ≠ a ∧
      w = List.replicate i a ++ [β] ++ List.replicate k a ++ [γ] ++ List.replicate j a ∧
      bcC2Cell bc i β k γ j
  | 3 => ∃ (i : ℕ) (β : A) (k : ℕ) (γ : A) (m : ℕ) (δ : A) (j : ℕ),
      β ≠ a ∧ γ ≠ a ∧ δ ≠ a ∧
      w = List.replicate i a ++ [β] ++ List.replicate k a ++ [γ] ++
          List.replicate m a ++ [δ] ++ List.replicate j a ∧
      bcC3Cell bc i β k γ m δ j
  | _ + 4 => False

/-- Normalized balanced cubic factorization data for a finite maximal cap-3 code `C`. -/
structure CubicFactorizationData (A : Type*) [Fintype A] [DecidableEq A]
    (a : A) (C : Set (List A)) where
  order : ℕ
  horder_pos : 1 ≤ order
  pure_mem : List.replicate order a ∈ C
  P : Finset (List A)
  Q : Finset (List A)
  hP0 : [] ∈ P
  hQ0 : [] ∈ Q
  factor_eq : wsSub (wsChar C) wsOne =
    wsMul (wsMul (wsChar (P : Set (List A))) (wsSub (wsAlpha A) wsOne))
      (wsChar (Q : Set (List A)))
  deg_sum_le : nonADeg a (wsChar (P : Set (List A))) +
    nonADeg a (wsChar (Q : Set (List A))) ≤ 2
  P₀ : Finset ℕ
  Q₀ : Finset ℕ
  hP₀_iff : ∀ i : ℕ, i ∈ P₀ ↔ List.replicate i a ∈ P
  hQ₀_iff : ∀ j : ℕ, j ∈ Q₀ ↔ List.replicate j a ∈ Q
  interval_fact : IsIntervalFact order P₀ Q₀

/-- Symmetric exceptional singleton profile `a^s β a^s γ a^s β a^s` (`s ≥ 1`, `β, γ ≠ a`). -/
def SymmetricObstruction (a : A) (w : List A) : Prop :=
  ∃ (s : ℕ) (β γ : A), 1 ≤ s ∧ β ≠ a ∧ γ ≠ a ∧
    w = List.replicate s a ++ [β] ++ List.replicate s a ++
      [γ] ++ List.replicate s a ++ [β] ++ List.replicate s a

/-- Run-profile decomposition helper for singleton classification. -/
def wordRunsAux (a : A) (cur : ℕ) : List A → List ℕ × List A
  | [] => ([cur], [])
  | c :: w =>
    if c = a then wordRunsAux a (cur + 1) w
    else
      let p := wordRunsAux a 0 w
      (cur :: p.1, c :: p.2)

/-- Decompose `w` into its list of `a`-run lengths and list of marker letters. -/
def wordRuns (a : A) (w : List A) : List ℕ × List A :=
  wordRunsAux a 0 w

/-- Recognizer for the exceptional singleton shape `a^i β a^j γ a^i β a^j` (`i, j ≥ 1`). -/
def isExceptionalSingleton (a : A) (w : List A) : Option (ℕ × ℕ) :=
  match wordRuns a w with
  | ([i, j, i', j'], [β, _, β']) =>
    if 1 ≤ i ∧ 1 ≤ j ∧ i = i' ∧ j = j' ∧ β = β' then some (i, j) else none
  | _ => none

/-- Worked balanced chart example `{aabb, aabbb, bb}`. -/
def workedChartSet : Set (List BinLet) :=
  {[BinLet.a, BinLet.a, BinLet.b, BinLet.b],
   [BinLet.a, BinLet.a, BinLet.b, BinLet.b, BinLet.b],
   [BinLet.b, BinLet.b]}

end MarkerAndCompletionFoundations

section ComplexityFoundations

/-- A polynomial-time multi-stack Turing machine (`Turing.FinTM2`) computing
`f : List Bool → List Bool`, with finite alphabets on every stack (`∀ k, Fintype (tm.Γ k)`). -/
structure PolyTimeTM (f : List Bool → List Bool) where
  tm : Turing.FinTM2
  stkFin : ∀ k, Fintype (tm.Γ k)
  inEquiv : tm.Γ tm.k₀ ≃ Bool
  outEquiv : tm.Γ tm.k₁ ≃ Bool
  time : Polynomial ℕ
  outputs : ∀ x : List Bool,
    Turing.TM2OutputsInTime tm (x.map inEquiv.invFun)
      (some ((f x).map outEquiv.invFun)) (time.eval x.length)

/-- `f : List Bool → List Bool` is polynomial-time computable by a finite-alphabet `FinTM2`. -/
def IsPolyTimeFn (f : List Bool → List Bool) : Prop :=
  Nonempty (PolyTimeTM f)

/-- Standard self-delimiting binary pairing `⟨x, y⟩`. -/
def encodePair (x y : List Bool) : List Bool :=
  x.flatMap (fun b => [true, b]) ++ [false] ++ y

/-- Auxiliary decoder for `encodePair`. -/
def decodePairAux (acc : List Bool) : List Bool → Option (List Bool × List Bool)
  | true :: b :: rest => decodePairAux (b :: acc) rest
  | false :: rest => some (acc.reverse, rest)
  | _ => none

/-- Decoder for `encodePair`. -/
def decodePair (z : List Bool) : Option (List Bool × List Bool) :=
  decodePairAux [] z

/-- Total first projection on `encodePair`. -/
def pairFst (z : List Bool) : List Bool :=
  (decodePair z).elim [] Prod.fst

/-- Total second projection on `encodePair`. -/
def pairSnd (z : List Bool) : List Bool :=
  (decodePair z).elim [] Prod.snd

/-- Class `P` of polynomial-time decidable languages over `List Bool`. -/
def InP (L : Set (List Bool)) : Prop :=
  ∃ dec : List Bool → Bool, IsPolyTimeFn (fun x => [dec x]) ∧ ∀ x, dec x = true ↔ x ∈ L

/-- Polynomial-time many-one reducibility `L₁ ≤ₚ L₂`. -/
def PolyManyOneReducible (L₁ L₂ : Set (List Bool)) : Prop :=
  ∃ f : List Bool → List Bool, IsPolyTimeFn f ∧ ∀ x, x ∈ L₁ ↔ f x ∈ L₂

/-- Class `NP` of polynomially verifiable languages over `List Bool`. -/
def InNP (L : Set (List Bool)) : Prop :=
  ∃ (V : List Bool → Bool) (p : Polynomial ℕ),
    IsPolyTimeFn (fun z => [V z]) ∧
      ∀ x : List Bool, x ∈ L ↔
        ∃ w : List Bool, w.length ≤ p.eval x.length ∧ V (encodePair x w) = true

/-- Unconditional NP-hardness: every `L' ∈ NP` reduces in polynomial time to `L`. -/
def NPHard (L : Set (List Bool)) : Prop :=
  ∀ L' : Set (List Bool), InNP L' → PolyManyOneReducible L' L

/-- Unconditional NP-completeness: `L ∈ NP` and `L` is NP-hard. -/
def NPComplete (L : Set (List Bool)) : Prop :=
  InNP L ∧ NPHard L

/-- Least-significant-bit-first binary encoding of `ℕ` (`0 ↦ []`). -/
def natToBits : ℕ → List Bool
  | 0 => []
  | n + 1 => decide ((n + 1) % 2 = 1) :: natToBits ((n + 1) / 2)

/-- Self-delimiting binary list encoding. -/
def encodeList : List (List Bool) → List Bool
  | [] => []
  | x :: xs => true :: encodePair x (encodeList xs)

/-- Binary encoding of a word over `ℕ`. -/
def encodeNatWord (w : List ℕ) : List Bool :=
  encodeList (w.map natToBits)

/-- Explicit letter-by-letter binary encoding of a variable-alphabet instance `(A_size, D)`. -/
def encodeVarCodeInst (A_size : ℕ) (D : List (List ℕ)) : List Bool :=
  encodePair (List.replicate A_size true) (encodeList (D.map encodeNatWord))

/-- Lift a `List (List ℕ)` to `Set (List (Fin A_size))`. -/
def natWordListToFinSet (A_size : ℕ) (D : List (List ℕ)) : Set (List (Fin A_size)) :=
  {w : List (Fin A_size) | w.map Fin.val ∈ D}

/-- Map binary alphabet letters to booleans (`a ↦ false`, `b ↦ true`). -/
def binLetToBool : BinLet → Bool
  | BinLet.a => false
  | BinLet.b => true

/-- Binary dictionary encoding (`List (List BinLet) → List Bool`). -/
def encodeBinDict (D : List (List BinLet)) : List Bool :=
  encodeList (D.map fun w => w.map binLetToBool)

/-- A finite simple graph instance with `numVerts` vertices and distinct oriented edges `(u, v)` (`u < v`). -/
structure GraphInst where
  numVerts : ℕ
  edges : List (ℕ × ℕ)
  edges_nodup : edges.Nodup
  edges_wf : ∀ e ∈ edges, e.1 < numVerts ∧ e.2 < numVerts ∧ e.1 < e.2

/-- View a `GraphInst` as a Mathlib `SimpleGraph (Fin G.numVerts)`. -/
def GraphInst.toSimpleGraph (G : GraphInst) : SimpleGraph (Fin G.numVerts) where
  Adj u v := (u.val, v.val) ∈ G.edges ∨ (v.val, u.val) ∈ G.edges
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun u h =>
    Or.elim h
      (fun h1 => Nat.lt_irrefl u.val (G.edges_wf (u.val, u.val) h1).2.2)
      (fun h2 => Nat.lt_irrefl u.val (G.edges_wf (u.val, u.val) h2).2.2)⟩

/-- Explicit binary encoding of a `GraphInst`. -/
def encodeGraph (G : GraphInst) : List Bool :=
  encodePair (List.replicate G.numVerts true)
    (encodeList (G.edges.map fun e => encodePair (natToBits e.1) (natToBits e.2)))

/-- Language of binary encodings of 3-colorable finite simple graphs. -/
def Graph3ColorableLanguage : Set (List Bool) :=
  {x | ∃ G : GraphInst, x = encodeGraph G ∧ (G.toSimpleGraph).Colorable 3}

/-- Variable-alphabet cap-`cap` inclusion language including the trivial empty-alphabet case. -/
def totalCapLanguage (cap : ℕ) : Set (List Bool) :=
  {x | ∃ (q : ℕ) (D : List (List ℕ)),
    (∀ w ∈ D, ∀ c ∈ w, c < q) ∧
    x = encodeVarCodeInst q D ∧
    if hq : q = 0 then D = []
    else HasCapCompletion (⟨0, Nat.pos_of_ne_zero hq⟩ : Fin q) cap (natWordListToFinSet q D)}

/-- Variable-alphabet cap-`cap` inclusion language restricted to nonempty alphabets (`q ≥ 1`). -/
def paperCapLanguage (cap : ℕ) : Set (List Bool) :=
  {x | ∃ (q : ℕ) (hq : 1 ≤ q) (D : List (List ℕ)),
    x = encodeVarCodeInst q D ∧
    (∀ w ∈ D, ∀ c ∈ w, c < q) ∧
    HasCapCompletion (⟨0, hq⟩ : Fin q) cap (natWordListToFinSet q D)}

/-- Binary cap-3 finite maximal code inclusion language without promises. -/
def BinaryCap3Language : Set (List Bool) :=
  {x | ∃ D : List (List BinLet),
    x = encodeBinDict D ∧
    HasCapCompletion BinLet.a 3 ({w | w ∈ D} : Set (List BinLet))}

/-- Binary cap-3 finite maximal code inclusion language restricted to UD dictionaries whose
words all have marker degree in `{2, 3}`. -/
def BinaryCap3UDMarkers23Language : Set (List Bool) :=
  {x | ∃ D : List (List BinLet),
    x = encodeBinDict D ∧
    IsCode ({w | w ∈ D} : Set (List BinLet)) ∧
    (∀ w ∈ D, nonACount BinLet.a w = 2 ∨ nonACount BinLet.a w = 3) ∧
    HasCapCompletion BinLet.a 3 ({w | w ∈ D} : Set (List BinLet))}

end ComplexityFoundations

section HeadlineTheorems

/-- **Theorem 1 (`thm:order`, cap 3)**: Every finite set `X` admitting a finite maximal
cap-3 completion over a finite alphabet `A` admits one of pure order `n` with `1 ≤ n ≤ 2H`. -/
theorem theorem_1_order_bound {A : Type*} [Fintype A] [DecidableEq A] (a : A) {X : Set (List A)}
    (hXfin : X.Finite) (hex : HasCapCompletion a 3 X) :
    ∃ n, 1 ≤ n ∧ n ≤ 2 * heightBound a X ∧ HasCapCompletionOrder a 3 n X := by
  sorry

/-- **Theorem 1 (`thm:order`, cap 2)**: Every finite set `X` admitting a finite maximal
cap-2 completion over a finite alphabet `A` admits one of pure order `n` with `1 ≤ n ≤ 2H`. -/
theorem theorem_1_order_bound_cap2 {A : Type*} [Fintype A] [DecidableEq A] (a : A) {X : Set (List A)}
    (hXfin : X.Finite) (hex : HasCapCompletion a 2 X) :
    ∃ n, 1 ≤ n ∧ n ≤ 2 * heightBound a X ∧ HasCapCompletionOrder a 2 n X := by
  sorry

/-- **Theorem 1 sharpness (cap 2, multiword)**: For every `H ≥ 1`, the binary set
`{a^H bb, bb a^{H-1}}` admits a cap-2 completion of pure order `2H`; for every `H ≥ 2`, it admits
no cap-2 completion of smaller pure order `n < 2H`. -/
theorem theorem_1_sharp_cap2_multiword (H : ℕ) (hH : 1 ≤ H) :
    let X : Set (List BinLet) :=
      {List.replicate H BinLet.a ++ [BinLet.b, BinLet.b],
       [BinLet.b, BinLet.b] ++ List.replicate (H - 1) BinLet.a}
    HasCapCompletionOrder BinLet.a 2 (2 * H) X ∧
    (2 ≤ H → ∀ n < 2 * H, ¬ HasCapCompletionOrder BinLet.a 2 n X) := by
  sorry

/-- **Theorem 1 (`thm:order`, finite witness extraction)**: For every nonempty finite
alphabet `Fin A_size`, every dictionary admitting a finite maximal cap-3 completion yields a
duplicate-free list representing one containing the input. (Note: as a `Prop`-only existential,
this statement does not enforce computability; the computable solvers `solveCap3`,
`solveCap3Alpha`, and `decidable_hasCapCompletion3` live in `Cap3Decidability.lean` and are
audited directly in `Audit.lean`.) -/
theorem theorem_1_decidable_reconstruct (A_size : ℕ) (hA : 1 ≤ A_size) :
    ∃ solver : List (List (Fin A_size)) → Option (List (List (Fin A_size))),
      ∀ D : List (List (Fin A_size)),
        ((solver D).isSome = true ↔
          HasCapCompletion (⟨0, hA⟩ : Fin A_size) 3
            ({w : List (Fin A_size) | w ∈ D} : Set (List (Fin A_size)))) ∧
        (∀ C, solver D = some C →
          C.Nodup ∧
          IsMaximalCode ({w : List (Fin A_size) | w ∈ C} : Set (List (Fin A_size))) ∧
          (∀ w ∈ D, w ∈ C) ∧
          (∀ w ∈ C, nonACount (⟨0, hA⟩ : Fin A_size) w ≤ 3)) := by
  sorry

/-- **Theorem 2 (`thm:single`)**: Complete singleton classification for nonempty words with at
most three markers over any finite alphabet, including the exact obstruction biconditional,
minimum cap four, asymmetric order bounds, and sharp `2H` family for every `H ≥ 1`. -/
theorem theorem_2_singleton_classification {A : Type*} [Fintype A] [DecidableEq A] (a : A)
    {w : List A} (hne : w ≠ []) (hcap : nonACount a w ≤ 3) :
    (¬ HasCapCompletion a 3 {w} ↔ SymmetricObstruction a w) ∧
    (SymmetricObstruction a w → HasCapCompletion a 4 {w}) ∧
    (isExceptionalSingleton a w = none →
      ∃ n, 1 ≤ n ∧ n ≤ heightBound a {w} + 1 ∧ HasCapCompletionOrder a 3 n {w}) ∧
    (∀ i j, i ≠ j → isExceptionalSingleton a w = some (i, j) →
      (∃ n, 1 ≤ n ∧ n ≤ 2 * max i j ∧ HasCapCompletionOrder a 3 n {w}) ∧
      (∀ n, HasCapCompletionOrder a 3 n {w} → i + j + 1 ≤ n)) ∧
    (∀ (β δ : A), β ≠ a → δ ≠ a → ∀ H, 1 ≤ H →
      let u := List.replicate H a ++ [β] ++ List.replicate (H - 1) a ++ [δ] ++
               List.replicate H a ++ [β] ++ List.replicate (H - 1) a
      HasCapCompletionOrder a 3 (2 * H) {u} ∧
      (∀ n < 2 * H, ¬ HasCapCompletionOrder a 3 n {u})) := by
  sorry

/-- **Theorem 2 sharpness at `H = 1`**: The binary word `abbab` has a cap-3 completion of pure
order `2` and none of smaller order. -/
theorem theorem_2_sharp_at_height_one :
    HasCapCompletionOrder BinLet.a 3 2 {[BinLet.a, BinLet.b, BinLet.b, BinLet.a, BinLet.b]} ∧
    (∀ n < 2, ¬ HasCapCompletionOrder BinLet.a 3 n {[BinLet.a, BinLet.b, BinLet.b, BinLet.a, BinLet.b]}) := by
  sorry

/-- **Theorem 3 (`thm:complexity`, cap 2 decision)**: Variable-alphabet cap-2 finite maximal
code inclusion is in `P` both on nonempty alphabets (`paperCapLanguage 2`) and on the total
encoding including the empty alphabet (`totalCapLanguage 2`). -/
theorem theorem_3_cap2_inP :
    InP (paperCapLanguage 2) ∧ InP (totalCapLanguage 2) := by
  sorry

/-- **Theorem 3 (`thm:complexity`, cap 2 reconstruction)**: There is a polynomial-time `FinTM2`
reconstructor deciding variable-alphabet cap-2 completion and outputting a valid finite maximal
cap-2 completion containing `D` with a pure word `a^n` (`1 ≤ n ≤ 2H`) on every YES instance. -/
theorem theorem_3_cap2_reconstruct_polyTime :
    ∃ recon : List Bool → List Bool,
      IsPolyTimeFn recon ∧
      ∀ (A_size : ℕ), 1 ≤ A_size → ∀ (D : List (List ℕ)),
        (∀ w ∈ D, ∀ c ∈ w, c < A_size) →
        let x := encodeVarCodeInst A_size D
        (x ∈ paperCapLanguage 2 ↔ pairFst (recon x) = [true]) ∧
        (x ∈ paperCapLanguage 2 →
          ∃ C : List (List ℕ),
            pairSnd (recon x) = encodeVarCodeInst A_size C ∧
            ({w : List (Fin A_size) | w.map Fin.val ∈ C}).Finite ∧
            IsMaximalCode ({w : List (Fin A_size) | w.map Fin.val ∈ C}) ∧
            (∀ w ∈ D, w ∈ C) ∧
            (∀ w ∈ C, ∀ c ∈ w, c < A_size) ∧
            (∀ w ∈ C, nonACount (0 : ℕ) w ≤ 2) ∧
            ∃ n, 1 ≤ n ∧ n ≤ 2 * finHeightBound 0 D ∧ List.replicate n 0 ∈ C) := by
  sorry

/-- **Theorem 3 (`thm:complexity`, cap 3 NP-completeness)**: Variable-alphabet cap-3 finite
maximal code inclusion is `NP`-complete both on nonempty alphabets (`paperCapLanguage 3`) and
on the total encoding (`totalCapLanguage 3`). -/
theorem theorem_3_varAlphaCap3_npComplete :
    NPComplete (paperCapLanguage 3) ∧ NPComplete (totalCapLanguage 3) := by
  sorry

/-- **Theorem 3 certificate bound (Section 7)**: Any finite set of words over `Fin A_size` with
at most 3 markers and maximum `a`-run at most `R` has cardinality at most
`∑_{j=0}^3 (A_size - 1)^j (R + 1)^{j+1}`. -/
theorem theorem_3_cap3_certificate_bound {A_size : ℕ} (hA : 1 ≤ A_size) (R : ℕ)
    (S : Finset (List (Fin A_size)))
    (hS : ∀ w ∈ S, nonACount (⟨0, hA⟩ : Fin A_size) w ≤ 3 ∧
                   maxARun (⟨0, hA⟩ : Fin A_size) w ≤ R) :
    S.card ≤ ∑ j ∈ Finset.range 4, (A_size - 1) ^ j * (R + 1) ^ (j + 1) := by
  sorry

/-- **Lemma 4 (`lem:structure`)**: Every finite maximal cap-3 code over a finite alphabet admits
a normalized characteristic factorization `C - 1 = P (A - 1) Q` with `nonADeg P + nonADeg Q ≤ 2`
and pure-letter interval factorization `P₀ * Q₀ = [n]`. (Matches library `lem_structure`; the
gap-layer formula `eq_gap_layers` is audited in `Audit.lean`, and reversal/swap orientation for
balanced factorizations appears in `lemma_6_balanced_chart_complete`.) -/
theorem lemma_4_balanced_positivity_and_orientation {A : Type*} [Fintype A] [DecidableEq A]
    (a : A) {C : Set (List A)}
    (hC : IsMaximalCode C) (hCfin : C.Finite) (hcap : ∀ w ∈ C, nonACount a w ≤ 3) :
    Nonempty (CubicFactorizationData A a C) := by
  sorry

/-- **Lemma 5 (`lem:unary-row`)**: Over any interval factorization `(P₀, Q₀)` of order `n ≥ 1`,
existence of a finite-set unary row solution `(Y, P₁)` satisfying `UnaryRowEq` and containing all
forced entries is equivalent to existence of a duplicate-free list solution with bounded `Y`.
(The computable `solveUnaryRow` decision procedure and soundness theorem live in
`UnarySolver.lean` and are audited directly in `Audit.lean`.) -/
theorem lemma_5_unary_row_criterion (spec : UnaryRowSpec) (hn : 1 ≤ spec.order)
    (hPQ : IsIntervalFact spec.order spec.P₀.toFinset spec.Q₀.toFinset) :
    (∃ Y P₁ : List ℕ,
      Y.Nodup ∧ P₁.Nodup ∧ IsUnaryRowSolution spec Y.toFinset P₁.toFinset ∧
      ∀ y ∈ Y, y ≤ max (spec.forcedY.foldl max 0)
        ((if spec.forcedK.isEmpty then 0 else spec.forcedK.foldl max 0 + 1) + spec.order)) ↔
    ∃ Y P₁ : Finset ℕ, IsUnaryRowSolution spec Y P₁ := by
  sorry

/-- **Lemma 6 (`lem:chart`, soundness)**: Every `BalancedChartData` generates an actual finite
maximal cap-3 code containing `a^order` and realizing a cubic factorization with matching
`(order, P₀, Q₀)`. (The exact factor-set equalities `cf.P = bc.toPFinset ∧ cf.Q = bc.toQFinset`
are proved in `BalancedChart.toCubicCompletion` and audited directly in `Audit.lean`.) -/
theorem lemma_6_balanced_chart_sound {A : Type*} [Fintype A] [DecidableEq A] {a : A}
    (bc : BalancedChartData A a) :
    let C : Set (List A) := {w | bcMemWord bc w}
    C.Finite ∧ IsMaximalCode C ∧ (∀ w ∈ C, nonACount a w ≤ 3) ∧
      List.replicate bc.order a ∈ C ∧
      ∃ cf : CubicFactorizationData A a C,
        cf.order = bc.order ∧ cf.P₀ = bc.P₀ ∧ cf.Q₀ = bc.Q₀ := by
  sorry

/-- **Lemma 6 (`lem:chart`, completeness)**: Every balanced normalized cubic factorization
presentation arises (up to word reversal and factor swap) from a `BalancedChartData` with the
same order and pure slice factorization. -/
theorem lemma_6_balanced_chart_complete {A : Type*} [Fintype A] [DecidableEq A] {a : A}
    {C : Set (List A)} (cf : CubicFactorizationData A a C)
    (hd : nonADeg a (wsChar (cf.P : Set (List A))) ≤ 1)
    (he : nonADeg a (wsChar (cf.Q : Set (List A))) ≤ 1) :
    (∃ bc : BalancedChartData A a, bc.order = cf.order ∧ bc.P₀ = cf.P₀ ∧ bc.Q₀ = cf.Q₀ ∧
      ∀ w : List A, w ∈ C ↔ bcMemWord bc w) ∨
    (∃ bc : BalancedChartData A a, bc.order = cf.order ∧ bc.P₀ = cf.Q₀ ∧ bc.Q₀ = cf.P₀ ∧
      ∀ w : List A, w ∈ List.reverse '' C ↔ bcMemWord bc w) := by
  sorry

/-- **Lemma 6 worked example**: `{aabb, aabbb, bb}` admits a cap-3 completion of order `3`,
admits none of order `≤ 2`, admits no cap-2 completion, and forces both factors in any cubic
factorization to have marker degree `1`. -/
theorem lemma_6_worked_chart_example :
    HasCapCompletionOrder BinLet.a 3 3 workedChartSet ∧
    (∀ n ≤ 2, ¬ HasCapCompletionOrder BinLet.a 3 n workedChartSet) ∧
    ¬ HasCapCompletion BinLet.a 2 workedChartSet ∧
    ∀ {C : Set (List BinLet)} (cf : CubicFactorizationData BinLet BinLet.a C),
      workedChartSet ⊆ C →
        nonADeg BinLet.a (wsChar (cf.P : Set (List BinLet))) = 1 ∧
        nonADeg BinLet.a (wsChar (cf.Q : Set (List BinLet))) = 1 := by
  sorry

/-- **Proposition 7 (`prop:runs`)**: Any feasible cap-3 input at pure order `n` has a finite
maximal cap-3 completion at the same order `n` with all `a`-runs at most
`R = 2H + 2n² + 8n + 1` and all word lengths at most `4R + 3`. -/
theorem proposition_7_runs_cutoff {A : Type*} [Fintype A] [DecidableEq A] (a : A)
    {X : Set (List A)} (hXfin : X.Finite) {n : ℕ} (hex : HasCapCompletionOrder a 3 n X) :
    ∃ C : Finset (List A), IsMaximalCode (C : Set (List A)) ∧
      (∀ w ∈ X, w ∈ C) ∧ (∀ w ∈ C, nonACount a w ≤ 3) ∧ List.replicate n a ∈ C ∧
      (∀ w ∈ C, maxARun a w ≤ 2 * heightBound a X + 2 * n ^ 2 + 8 * n + 1) ∧
      (∀ w ∈ C, w.length ≤ 4 * (2 * heightBound a X + 2 * n ^ 2 + 8 * n + 1) + 3) := by
  sorry

/-- **Theorem 8 (`thm:cubic-hardness`, unconditional binary)**: Binary cap-3 finite maximal code
inclusion is `NP`-complete under the `FinTM2` complexity model. -/
theorem theorem_8_binary_cap3_npComplete :
    NPComplete BinaryCap3Language := by
  sorry

/-- **Theorem 8 (`thm:cubic-hardness`, UD `{2, 3}`-marker promise)**: Binary cap-3 inclusion
restricted to uniquely decipherable dictionaries whose words all have 2 or 3 markers is
`NP`-complete via a polynomial-time many-one reduction from `Graph3ColorableLanguage` whose
outputs satisfy the UD and `{2, 3}`-marker promises unconditionally. -/
theorem theorem_8_binary_cap3_ud_markers23_npComplete :
    NPComplete BinaryCap3UDMarkers23Language ∧
    ∃ f : List Bool → List Bool,
      IsPolyTimeFn f ∧
      (∀ x, x ∈ Graph3ColorableLanguage ↔ f x ∈ BinaryCap3UDMarkers23Language) ∧
      (∀ x, ∃ D : List (List BinLet),
        f x = encodeBinDict D ∧
        IsCode ({w | w ∈ D} : Set (List BinLet)) ∧
        (∀ w ∈ D, nonACount BinLet.a w = 2 ∨ nonACount BinLet.a w = 3)) := by
  sorry

/-- **Complexity foundation (Cook–Levin for `FinTM2`)**: Encoded Graph 3-Colorability is
unconditionally `NP`-complete under the finite-alphabet `Turing.FinTM2` verifier model. -/
theorem graph3Colorable_npComplete :
    NPComplete Graph3ColorableLanguage := by
  sorry

end HeadlineTheorems

end SharpCubicCodeCompletionPalomar
