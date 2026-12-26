module

public import SharpCubicCodeCompletion
public import ReviewChecks

@[expose] public section

set_option autoImplicit false

/-!
# Solution for `sharp_cubic_code_completion`

Defines the exact vocabulary of `Challenge.lean` (byte-identical) and proves
all 19 headline declarations listed in `comparator.json` directly from the
ported `SharpCubicCodeCompletion` and `ReviewChecks` libraries, with zero
`sorry` and only the standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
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

section BridgingLemmas

open BinaryNonfreeFactorization BoundedCodeFactors ReutenauerFactorization
open ComplexityFMCInclusion SharpCubicCodeCompletion

private def binLetToAB : BinLet → AB
  | .a => .a
  | .b => .b

private def abToBinLet : AB → BinLet
  | .a => .a
  | .b => .b

private def binLetEquivAB : BinLet ≃ AB where
  toFun := binLetToAB
  invFun := abToBinLet
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl

private lemma isCode_iff_lib {A : Type*} (X : Set (List A)) :
    IsCode X ↔ BinaryNonfreeFactorization.IsCode X := Iff.rfl

private lemma isMaximalCode_iff_lib {A : Type*} (C : Set (List A)) :
    IsMaximalCode C ↔ BoundedCodeFactors.IsMaximalCode C := Iff.rfl

private lemma nonACount_eq {A : Type*} [DecidableEq A] (a : A) (w : List A) :
    nonACount a w = SharpCubicCodeCompletion.nonACount a w := rfl

private lemma maxARunAux_eq {A : Type*} [DecidableEq A] (a : A) (cur best : ℕ) (w : List A) :
    maxARunAux a cur best w = SharpCubicCodeCompletion.maxARunAux a cur best w := by
  induction w generalizing cur best with
  | nil => rfl
  | cons c ws ih =>
    simp only [maxARunAux, SharpCubicCodeCompletion.maxARunAux]
    split_ifs <;> exact ih _ _

private lemma maxARun_eq {A : Type*} [DecidableEq A] (a : A) (w : List A) :
    maxARun a w = SharpCubicCodeCompletion.maxARun a w := by
  simp only [maxARun, SharpCubicCodeCompletion.maxARun, maxARunAux_eq]

private lemma heightBound_eq {A : Type*} [DecidableEq A] (a : A) (X : Set (List A)) :
    heightBound a X = SharpCubicCodeCompletion.heightBound a X := by
  simp only [heightBound, SharpCubicCodeCompletion.heightBound]
  congr 3
  ext n
  simp [maxARun_eq]

private lemma finHeightBound_eq {A : Type*} [DecidableEq A] (a : A) (D : List (List A)) :
    finHeightBound a D = SharpCubicCodeCompletion.finHeightBound a D := by
  simp only [finHeightBound, SharpCubicCodeCompletion.finHeightBound]
  congr 1
  funext acc w
  rw [maxARun_eq]

private lemma wsChar_eq {A : Type*} (L : Set (List A)) :
    wsChar L = (FPS.char L : FPS A ℤ).coeff := by
  funext w
  classical
  change (if w ∈ L then (1 : ℤ) else 0) = (if w ∈ L then (1 : ℤ) else 0)
  rfl

private lemma wsOne_eq {A : Type*} :
    (wsOne : WordSeries A) = (1 : FPS A ℤ).coeff := by
  funext w
  simp [wsOne, ReutenauerFactorization.one_coeff]

private lemma wsSub_eq {A : Type*} (F G : FPS A ℤ) :
    wsSub F.coeff G.coeff = (F - G).coeff := by
  funext w
  rfl

private lemma wsAlpha_eq {A : Type*} :
    wsAlpha A = (FPS.alpha A : FPS A ℤ).coeff := by
  funext w
  simp [wsAlpha, FPS.alpha]

private lemma wsMul_eq {A : Type*} (F G : FPS A ℤ) :
    wsMul F.coeff G.coeff = (F * G).coeff := by
  funext w
  simp only [wsMul, ReutenauerFactorization.mul_coeff]

private lemma nonADeg_eq {A : Type*} [DecidableEq A] (a : A) (F : FPS A ℤ) :
    nonADeg a F.coeff = SharpCubicCodeCompletion.nonADeg a F := by
  classical
  unfold nonADeg SharpCubicCodeCompletion.nonADeg
  have hiff : IsPoly F.coeff ↔ F.IsPoly := Iff.rfl
  by_cases h : F.IsPoly
  · rw [dite_eq_left (hiff.mpr h), dite_eq_left h]
    congr 1
  · rw [dite_eq_right (mt hiff.mp h), dite_eq_right h]

private lemma wordRunsAux_eq {A : Type*} [DecidableEq A] (a : A) (cur : ℕ) (w : List A) :
    wordRunsAux a cur w = SharpCubicCodeCompletion.wordRunsAux a cur w := by
  induction w generalizing cur with
  | nil => rfl
  | cons c ws ih =>
    simp only [wordRunsAux, SharpCubicCodeCompletion.wordRunsAux]
    split_ifs
    · exact ih (cur + 1)
    · rw [ih 0]

private lemma wordRuns_eq {A : Type*} [DecidableEq A] (a : A) (w : List A) :
    wordRuns a w = SharpCubicCodeCompletion.wordRuns a w := by
  simp only [wordRuns, SharpCubicCodeCompletion.wordRuns, wordRunsAux_eq]

private lemma isExceptionalSingleton_eq {A : Type*} [DecidableEq A] (a : A) (w : List A) :
    isExceptionalSingleton a w = SharpCubicCodeCompletion.isExceptionalSingleton a w := by
  simp only [isExceptionalSingleton, SharpCubicCodeCompletion.isExceptionalSingleton, wordRuns_eq]
  cases SharpCubicCodeCompletion.wordRuns a w; rfl

private def toLibSpec (s : UnaryRowSpec) : SharpCubicCodeCompletion.UnaryRowSpec :=
  ⟨s.order, s.P₀, s.Q₀, s.pi_i, s.forcedK, s.forcedY⟩

private def toLibBC {A : Type*} [DecidableEq A] {a : A} (bc : BalancedChartData A a) :
    SharpCubicCodeCompletion.BalancedChart A a where
  order := bc.order
  horder_pos := bc.horder_pos
  P₀ := bc.P₀
  Q₀ := bc.Q₀
  interval_fact := bc.interval_fact
  T := bc.T
  V := bc.V
  T_comp := bc.T_comp
  V_comp := bc.V_comp
  V_cutoff := bc.V_cutoff
  V_canonical := bc.V_canonical
  oneout_fixed := bc.oneout_fixed
  order_cond := bc.order_cond

private def fromLibBC {A : Type*} [DecidableEq A] {a : A}
    (bc : SharpCubicCodeCompletion.BalancedChart A a) : BalancedChartData A a where
  order := bc.order
  horder_pos := bc.horder_pos
  P₀ := bc.P₀
  Q₀ := bc.Q₀
  interval_fact := bc.interval_fact
  T := bc.T
  V := bc.V
  T_comp := bc.T_comp
  V_comp := bc.V_comp
  V_cutoff := bc.V_cutoff
  V_canonical := bc.V_canonical
  oneout_fixed := bc.oneout_fixed
  order_cond := bc.order_cond

private def fromLibCF {A : Type*} [Fintype A] [DecidableEq A] {a : A} {C : Set (List A)}
    (cf : SharpCubicCodeCompletion.CubicFactorization A a C) :
    CubicFactorizationData A a C where
  order := cf.order
  horder_pos := cf.horder_pos
  pure_mem := cf.pure_mem
  P := cf.P
  Q := cf.Q
  hP0 := cf.hP0
  hQ0 := cf.hQ0
  factor_eq := by
    have h := congrArg FPS.coeff cf.factor_eq
    simpa only [wsChar_eq, wsOne_eq, wsSub_eq, wsAlpha_eq, wsMul_eq] using h
  deg_sum_le := by
    simpa only [wsChar_eq, nonADeg_eq] using cf.deg_sum_le
  P₀ := cf.P₀
  Q₀ := cf.Q₀
  hP₀_iff := cf.hP₀_iff
  hQ₀_iff := cf.hQ₀_iff
  interval_fact := cf.interval_fact

private def toLibCF {A : Type*} [Fintype A] [DecidableEq A] {a : A} {C : Set (List A)}
    (cf : CubicFactorizationData A a C) :
    SharpCubicCodeCompletion.CubicFactorization A a C where
  order := cf.order
  horder_pos := cf.horder_pos
  pure_mem := cf.pure_mem
  P := cf.P
  Q := cf.Q
  hP0 := cf.hP0
  hQ0 := cf.hQ0
  factor_eq := by
    ext w
    have h := congrFun cf.factor_eq w
    simpa only [wsChar_eq, wsOne_eq, wsSub_eq, wsAlpha_eq, wsMul_eq] using h
  deg_sum_le := by
    simpa only [wsChar_eq, nonADeg_eq] using cf.deg_sum_le
  P₀ := cf.P₀
  Q₀ := cf.Q₀
  hP₀_iff := cf.hP₀_iff
  hQ₀_iff := cf.hQ₀_iff
  interval_fact := cf.interval_fact

private lemma isPolyTimeFn_eq (f : List Bool → List Bool) :
    IsPolyTimeFn f ↔ ComplexityFMCInclusion.IsPolyTimeFn f := by
  constructor
  · rintro ⟨m⟩
    exact ⟨⟨m.tm, m.stkFin, m.inEquiv, m.outEquiv, m.time, m.outputs⟩⟩
  · rintro ⟨m⟩
    exact ⟨⟨m.tm, m.stkFin, m.inEquiv, m.outEquiv, m.time, m.outputs⟩⟩

private lemma encodePair_eq (x y : List Bool) :
    encodePair x y = ComplexityFMCInclusion.encodePair x y := rfl

private lemma decodePairAux_eq : ∀ (acc z : List Bool),
    decodePairAux acc z = ComplexityFMCInclusion.decodePairAux acc z
  | _, [] => rfl
  | _, false :: _ => rfl
  | _, [true] => rfl
  | acc, true :: b :: rest => decodePairAux_eq (b :: acc) rest

private lemma decodePair_eq (z : List Bool) :
    decodePair z = ComplexityFMCInclusion.decodePair z := by
  simp only [decodePair, ComplexityFMCInclusion.decodePair, decodePairAux_eq]

private lemma pairFst_eq (z : List Bool) :
    pairFst z = ComplexityFMCInclusion.pairFst z := by
  simp only [pairFst, ComplexityFMCInclusion.pairFst, decodePair_eq]

private lemma pairSnd_eq (z : List Bool) :
    pairSnd z = ComplexityFMCInclusion.pairSnd z := by
  simp only [pairSnd, ComplexityFMCInclusion.pairSnd, decodePair_eq]

private lemma inP_eq (L : Set (List Bool)) :
    InP L ↔ ComplexityFMCInclusion.InP L := by
  simp only [InP, ComplexityFMCInclusion.InP, isPolyTimeFn_eq]

private lemma polyManyOneReducible_eq (L₁ L₂ : Set (List Bool)) :
    PolyManyOneReducible L₁ L₂ ↔ ComplexityFMCInclusion.PolyManyOneReducible L₁ L₂ := by
  simp only [PolyManyOneReducible, ComplexityFMCInclusion.PolyManyOneReducible, isPolyTimeFn_eq]

private lemma inNP_eq (L : Set (List Bool)) :
    InNP L ↔ ComplexityFMCInclusion.InNP L := by
  simp only [InNP, ComplexityFMCInclusion.InNP, isPolyTimeFn_eq, encodePair_eq]

private lemma npHard_eq (L : Set (List Bool)) :
    NPHard L ↔ ComplexityFMCInclusion.NPHard L := by
  simp only [NPHard, ComplexityFMCInclusion.NPHard, inNP_eq, polyManyOneReducible_eq]

private lemma npComplete_eq (L : Set (List Bool)) :
    NPComplete L ↔ ComplexityFMCInclusion.NPComplete L := by
  simp only [NPComplete, ComplexityFMCInclusion.NPComplete, inNP_eq, npHard_eq]

private lemma natToBits_eq (n : ℕ) :
    natToBits n = ComplexityFMCInclusion.natToBits n := by
  induction n using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => simp [natToBits, ComplexityFMCInclusion.natToBits]
    | succ m =>
      simp only [natToBits, ComplexityFMCInclusion.natToBits]
      congr 1
      exact ih ((m + 1) / 2) (Nat.div_lt_self (Nat.succ_pos m) (by decide))

private lemma encodeList_eq (xs : List (List Bool)) :
    encodeList xs = ComplexityFMCInclusion.encodeList xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [encodeList, ComplexityFMCInclusion.encodeList, encodePair_eq, ih]

private lemma encodeNatWord_eq (w : List ℕ) :
    encodeNatWord w = ComplexityFMCInclusion.encodeNatWord w := by
  simp only [encodeNatWord, ComplexityFMCInclusion.encodeNatWord, encodeList_eq]
  congr 1
  exact List.map_congr_left fun n _ => natToBits_eq n

private lemma encodeVarCodeInst_eq (q : ℕ) (D : List (List ℕ)) :
    encodeVarCodeInst q D = ComplexityFMCInclusion.encodeVarCodeInst q D := by
  simp only [encodeVarCodeInst, ComplexityFMCInclusion.encodeVarCodeInst,
    encodePair_eq, encodeList_eq]
  congr 2
  exact List.map_congr_left fun w _ => encodeNatWord_eq w

private lemma binLetToBool_eq (c : BinLet) :
    binLetToBool c = ComplexityFMCInclusion.abToBool (binLetEquivAB c) := by
  cases c <;> rfl

private lemma encodeBinDict_eq (D : List (List BinLet)) :
    encodeBinDict D = ComplexityFMCInclusion.encodeBinDict (D.map (List.map binLetEquivAB)) := by
  simp only [encodeBinDict, ComplexityFMCInclusion.encodeBinDict, encodeList_eq, List.map_map]
  congr 1
  refine List.map_congr_left fun w _ => ?_
  change w.map binLetToBool = (w.map binLetEquivAB).map ComplexityFMCInclusion.abToBool
  rw [List.map_map]
  refine List.map_congr_left fun c _ => ?_
  cases c <;> rfl

private lemma nonACount_map_equiv {A B : Type*} [DecidableEq A] [DecidableEq B]
    (e : A ≃ B) (a : A) (w : List A) :
    SharpCubicCodeCompletion.nonACount (e a) (w.map e) = nonACount a w := by
  simp [SharpCubicCodeCompletion.nonACount, nonACount, List.countP_map, Function.comp_def,
    e.injective.eq_iff]

private lemma lift_words {A B : Type*} (f : A → B) {C : Set (List A)} :
    ∀ ws : List (List B), (∀ x ∈ ws, x ∈ (List.map f) '' C) →
      ∃ us : List (List A), us.map (List.map f) = ws ∧ ∀ u ∈ us, u ∈ C
  | [], _ => ⟨[], rfl, by simp⟩
  | w :: ws, hws => by
    obtain ⟨u, hu, rfl⟩ := hws w (by simp)
    obtain ⟨us, hus, husC⟩ := lift_words f ws (fun x hx => hws x (by simp [hx]))
    refine ⟨u :: us, by simp [hus], fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hu
    · exact husC x hx

private lemma isCode_map_equiv {A B : Type*} (e : A ≃ B) (X : Set (List A)) :
    BinaryNonfreeFactorization.IsCode X ↔
      BinaryNonfreeFactorization.IsCode ((List.map e) '' X) := by
  constructor
  · rintro ⟨hne, huniq⟩
    refine ⟨?_, ?_⟩
    · rintro _ ⟨w, hw, rfl⟩
      simpa using hne w hw
    · intro ws₁ ws₂ h₁ h₂ hflat
      obtain ⟨us₁, rfl, hus₁⟩ := lift_words e ws₁ h₁
      obtain ⟨us₂, rfl, hus₂⟩ := lift_words e ws₂ h₂
      have hf : us₁.flatten.map e = us₂.flatten.map e := by
        simpa [List.map_flatten] using hflat
      rw [huniq us₁ us₂ hus₁ hus₂ (List.map_injective_iff.mpr e.injective hf)]
  · rintro ⟨hne, huniq⟩
    refine ⟨?_, ?_⟩
    · intro u hu
      simpa using hne (u.map e) ⟨u, hu, rfl⟩
    · intro us₁ us₂ h₁ h₂ hflat
      have hmap : ∀ us : List (List A), (∀ x ∈ us, x ∈ X) →
          ∀ y ∈ us.map (List.map e), y ∈ (List.map e) '' X := by
        intro us hus y hy
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
        exact ⟨x, hus x hx, rfl⟩
      have hf : (us₁.map (List.map e)).flatten = (us₂.map (List.map e)).flatten := by
        rw [← List.map_flatten, ← List.map_flatten, hflat]
      have heq := huniq (us₁.map (List.map e)) (us₂.map (List.map e))
        (hmap us₁ h₁) (hmap us₂ h₂) hf
      exact List.map_injective_iff.mpr (List.map_injective_iff.mpr e.injective) heq

private lemma isMaximalCode_map_equiv {A B : Type*} (e : A ≃ B) (C : Set (List A)) :
    BoundedCodeFactors.IsMaximalCode C ↔
      BoundedCodeFactors.IsMaximalCode ((List.map e) '' C) := by
  have himg_symm : ∀ S : Set (List B), (List.map e) '' ((List.map e.symm) '' S) = S := by
    intro S; ext w; constructor
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩; simpa [List.map_map] using hv
    · intro hw; exact ⟨w.map e.symm, ⟨w, hw, rfl⟩, by simp [List.map_map]⟩
  have hsymm_img : ∀ S : Set (List A), (List.map e.symm) '' ((List.map e) '' S) = S := by
    intro S; ext u; constructor
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩; simpa [List.map_map] using hv
    · intro hu; exact ⟨u.map e, ⟨u, hu, rfl⟩, by simp [List.map_map]⟩
  constructor
  · rintro ⟨hcode, hmax⟩
    refine ⟨(isCode_map_equiv e C).mp hcode, fun C' hC' hsub' => ?_⟩
    have hDcode : BinaryNonfreeFactorization.IsCode ((List.map e.symm) '' C') :=
      (isCode_map_equiv e.symm C').mp hC'
    have hCD : C ⊆ (List.map e.symm) '' C' := by
      intro u hu; exact ⟨u.map e, hsub' ⟨u, hu, rfl⟩, by simp [List.map_map]⟩
    have hDeq : (List.map e.symm) '' C' = C := hmax _ hDcode hCD
    calc C' = (List.map e) '' ((List.map e.symm) '' C') := (himg_symm C').symm
      _ = (List.map e) '' C := by rw [hDeq]
  · rintro ⟨hcode, hmax⟩
    refine ⟨(isCode_map_equiv e C).mpr hcode, fun C' hC' hsub' => ?_⟩
    have hDcode : BinaryNonfreeFactorization.IsCode ((List.map e) '' C') :=
      (isCode_map_equiv e C').mp hC'
    have hCD : (List.map e) '' C ⊆ (List.map e) '' C' := Set.image_mono hsub'
    have hDeq : (List.map e) '' C' = (List.map e) '' C := hmax _ hDcode hCD
    calc C' = (List.map e.symm) '' ((List.map e) '' C') := (hsymm_img C').symm
      _ = (List.map e.symm) '' ((List.map e) '' C) := by rw [hDeq]
      _ = C := hsymm_img C

private lemma hasCapCompletion_map_equiv {A B : Type*} [DecidableEq A] [DecidableEq B]
    (e : A ≃ B) (a : A) (cap : ℕ) (X : Set (List A)) :
    HasCapCompletion a cap X ↔
      SharpCubicCodeCompletion.HasCapCompletion (e a) cap ((List.map e) '' X) := by
  constructor
  · rintro ⟨C, hfin, hmax, hsub, hbound⟩
    refine ⟨(List.map e) '' C, hfin.image _, (isMaximalCode_map_equiv e C).mp hmax,
      Set.image_mono hsub, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    rw [nonACount_map_equiv e a w]; exact hbound w hw
  · rintro ⟨C, hfin, hmax, hsub, hbound⟩
    have hinv : (List.map e) '' ((List.map e.symm) '' C) = C := by
      ext w; constructor
      · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩; simpa [List.map_map] using hv
      · intro hw; exact ⟨w.map e.symm, ⟨w, hw, rfl⟩, by simp [List.map_map]⟩
    refine ⟨(List.map e.symm) '' C, hfin.image _, ?_, ?_, ?_⟩
    · exact (isMaximalCode_map_equiv e ((List.map e.symm) '' C)).mpr (by rwa [hinv])
    · intro u hu; exact ⟨u.map e, hsub ⟨u, hu, rfl⟩, by simp [List.map_map]⟩
    · rintro _ ⟨w, hw, rfl⟩
      have hcnt : nonACount a (w.map e.symm) = SharpCubicCodeCompletion.nonACount (e a) w := by
        simpa [List.map_map] using (nonACount_map_equiv e a (w.map e.symm)).symm
      rw [hcnt]; exact hbound w hw

private lemma hasCapCompletionOrder_map_equiv {A B : Type*} [DecidableEq A] [DecidableEq B]
    (e : A ≃ B) (a : A) (cap n : ℕ) (X : Set (List A)) :
    HasCapCompletionOrder a cap n X ↔
      SharpCubicCodeCompletion.HasCapCompletionOrder (e a) cap n ((List.map e) '' X) := by
  constructor
  · rintro ⟨C, hfin, hmax, hsub, hbound, hpure⟩
    refine ⟨(List.map e) '' C, hfin.image _, (isMaximalCode_map_equiv e C).mp hmax,
      Set.image_mono hsub, ?_, ?_⟩
    · rintro _ ⟨w, hw, rfl⟩
      rw [nonACount_map_equiv e a w]; exact hbound w hw
    · exact ⟨List.replicate n a, hpure, by simp [List.map_replicate]⟩
  · rintro ⟨C, hfin, hmax, hsub, hbound, hpure⟩
    have hinv : (List.map e) '' ((List.map e.symm) '' C) = C := by
      ext w; constructor
      · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩; simpa [List.map_map] using hv
      · intro hw; exact ⟨w.map e.symm, ⟨w, hw, rfl⟩, by simp [List.map_map]⟩
    refine ⟨(List.map e.symm) '' C, hfin.image _, ?_, ?_, ?_, ?_⟩
    · exact (isMaximalCode_map_equiv e ((List.map e.symm) '' C)).mpr (by rwa [hinv])
    · intro u hu; exact ⟨u.map e, hsub ⟨u, hu, rfl⟩, by simp [List.map_map]⟩
    · rintro _ ⟨w, hw, rfl⟩
      have hcnt : nonACount a (w.map e.symm) = SharpCubicCodeCompletion.nonACount (e a) w := by
        simpa [List.map_map] using (nonACount_map_equiv e a (w.map e.symm)).symm
      rw [hcnt]; exact hbound w hw
    · exact ⟨List.replicate n (e a), hpure, by simp [List.map_replicate]⟩

private lemma map_symm_image_eq (D' : List (List AB)) :
    (List.map binLetEquivAB) ''
        ({w | w ∈ D'.map (List.map binLetEquivAB.symm)} : Set (List BinLet)) =
      ({w | w ∈ D'} : Set (List AB)) := by
  ext w; constructor
  · rintro ⟨_, hu, rfl⟩
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
    simpa [List.map_map] using hv
  · intro hw
    change w ∈ D' at hw
    exact ⟨w.map binLetEquivAB.symm, List.mem_map.mpr ⟨w, hw, rfl⟩, by simp [List.map_map]⟩

private lemma image_eq_map_list (D : List (List BinLet)) :
    (List.map binLetEquivAB) '' ({w | w ∈ D} : Set (List BinLet)) =
      ({w | w ∈ D.map (List.map binLetEquivAB)} : Set (List AB)) := by
  ext w; constructor
  · rintro ⟨u, hu, rfl⟩
    exact List.mem_map.mpr ⟨u, hu, rfl⟩
  · intro hw
    exact List.mem_map.mp hw

private lemma totalCapLanguage_eq (cap : ℕ) :
    totalCapLanguage cap =
      {x | ∃ (A_size : ℕ) (D : List (List ℕ)),
        (∀ w ∈ D, ∀ c ∈ w, c < A_size) ∧
        x = ComplexityFMCInclusion.encodeVarCodeInst A_size D ∧
        if h0 : A_size = 0 then D = []
        else SharpCubicCodeCompletion.HasCapCompletion (⟨0, Nat.pos_of_ne_zero h0⟩ : Fin A_size) cap
          (ComplexityFMCInclusion.natWordListToFinSet A_size D)} := by
  ext x
  simp only [totalCapLanguage, Set.mem_ofPred_eq, encodeVarCodeInst_eq]
  rfl

private lemma paperCapLanguage_eq (cap : ℕ) :
    paperCapLanguage cap = SharpCubicCodeCompletion.Review.paperCapLanguage cap := by
  ext x
  simp only [paperCapLanguage, SharpCubicCodeCompletion.Review.paperCapLanguage,
    Set.mem_ofPred_eq, encodeVarCodeInst_eq]
  rfl

private lemma graph3ColorableLanguage_eq :
    Graph3ColorableLanguage = ComplexityFMCInclusion.Graph3ColorableLanguage := by
  ext x
  simp only [Graph3ColorableLanguage, ComplexityFMCInclusion.Graph3ColorableLanguage,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨G, rfl, hcol⟩
    refine ⟨⟨G.numVerts, G.edges, G.edges_nodup, G.edges_wf⟩, ?_, hcol⟩
    simp only [encodeGraph, ComplexityFMCInclusion.encodeGraph, encodePair_eq, encodeList_eq]
    congr 2
    exact List.map_congr_left fun e _ => by simp [natToBits_eq]
  · rintro ⟨G, rfl, hcol⟩
    refine ⟨⟨G.numVerts, G.edges, G.edges_nodup, G.edges_wf⟩, ?_, hcol⟩
    simp only [encodeGraph, ComplexityFMCInclusion.encodeGraph, encodePair_eq, encodeList_eq]
    congr 2
    exact List.map_congr_left fun e _ => by simp [natToBits_eq]

private lemma binaryCap3Language_eq :
    BinaryCap3Language = SharpCubicCodeCompletion.BinaryCap3FMCInclusion := by
  ext x
  simp only [BinaryCap3Language, SharpCubicCodeCompletion.BinaryCap3FMCInclusion, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨D, rfl, hC⟩
    refine ⟨D.map (List.map binLetEquivAB), encodeBinDict_eq D, ?_⟩
    rw [← image_eq_map_list D]
    exact (hasCapCompletion_map_equiv binLetEquivAB BinLet.a 3 _).mp hC
  · rintro ⟨D', rfl, hC⟩
    refine ⟨D'.map (List.map binLetEquivAB.symm), ?_, ?_⟩
    · rw [encodeBinDict_eq]; simp [List.map_map, Function.comp_def]
    · rw [hasCapCompletion_map_equiv binLetEquivAB BinLet.a 3, map_symm_image_eq D']
      exact hC

private lemma binaryCap3UDMarkers23Language_eq :
    BinaryCap3UDMarkers23Language = SharpCubicCodeCompletion.BinaryCap3UDMarkers23FMCInclusion := by
  ext x
  simp only [BinaryCap3UDMarkers23Language,
    SharpCubicCodeCompletion.BinaryCap3UDMarkers23FMCInclusion, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨D, rfl, hcode, hdeg, hC⟩
    refine ⟨D.map (List.map binLetEquivAB), encodeBinDict_eq D, ?_, ?_, ?_⟩
    · rw [← image_eq_map_list D]; exact (isCode_map_equiv binLetEquivAB _).mp hcode
    · intro w hw
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hw
      have hcnt : SharpCubicCodeCompletion.nonACount AB.a (u.map binLetEquivAB) =
          nonACount BinLet.a u := nonACount_map_equiv binLetEquivAB BinLet.a u
      rw [hcnt]; exact hdeg u hu
    · rw [← image_eq_map_list D]
      exact (hasCapCompletion_map_equiv binLetEquivAB BinLet.a 3 _).mp hC
  · rintro ⟨D', rfl, hcode, hdeg, hC⟩
    refine ⟨D'.map (List.map binLetEquivAB.symm), ?_, ?_, ?_, ?_⟩
    · rw [encodeBinDict_eq]; simp [List.map_map, Function.comp_def]
    · rw [isCode_iff_lib, isCode_map_equiv binLetEquivAB, map_symm_image_eq D']
      exact hcode
    · intro w hw
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hw
      have hcnt : nonACount BinLet.a (u.map binLetEquivAB.symm) =
          SharpCubicCodeCompletion.nonACount AB.a u := by
        have := (nonACount_map_equiv binLetEquivAB BinLet.a (u.map binLetEquivAB.symm)).symm
        have hcomp : (binLetEquivAB ∘ binLetEquivAB.symm : AB → AB) = id := by
          funext c; exact binLetEquivAB.apply_symm_apply c
        change nonACount BinLet.a (u.map binLetEquivAB.symm) =
            SharpCubicCodeCompletion.nonACount (binLetEquivAB BinLet.a)
              ((u.map binLetEquivAB.symm).map binLetEquivAB) at this
        rwa [List.map_map, hcomp, List.map_id] at this
      rw [hcnt]; exact hdeg u hu
    · rw [hasCapCompletion_map_equiv binLetEquivAB BinLet.a 3, map_symm_image_eq D']
      exact hC

private lemma nonADeg_image_eq (S : Finset (List BinLet)) :
    SharpCubicCodeCompletion.nonADeg AB.a
        (FPS.char (((S.image (List.map binLetEquivAB) : Finset (List AB)) : Set (List AB)))) =
      nonADeg BinLet.a (wsChar (S : Set (List BinLet))) := by
  classical
  let mapW : List BinLet → List AB := List.map binLetEquivAB
  rw [wsChar_eq, nonADeg_eq]
  have hpoly₁ : (FPS.char (((S.image mapW : Finset (List AB)) : Set (List AB))) : FPS AB ℤ).IsPoly := by
    refine (S.image mapW).finite_toSet.subset ?_
    intro x hx
    change (FPS.char _ : FPS AB ℤ).coeff x ≠ 0 at hx
    by_contra h; exact hx (by simp [FPS.char, BoundedCodeFactors.wsChar]; intro y hy heq; exact h (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨y, hy, heq⟩)))
  have hpoly₂ : (FPS.char (S : Set (List BinLet)) : FPS BinLet ℤ).IsPoly := by
    refine S.finite_toSet.subset ?_
    intro x hx
    change (FPS.char _ : FPS BinLet ℤ).coeff x ≠ 0 at hx
    by_contra h; exact hx (by simp [FPS.char, BoundedCodeFactors.wsChar, h])
  unfold SharpCubicCodeCompletion.nonADeg
  rw [dite_eq_left hpoly₁, dite_eq_left hpoly₂]
  apply le_antisymm
  · refine Finset.sup_le fun w hw => ?_
    rw [Set.Finite.mem_toFinset] at hw
    change (FPS.char _ : FPS AB ℤ).coeff w ≠ 0 at hw
    have hw' : w ∈ S.image mapW := by
      by_contra h; exact hw (by simp [FPS.char, BoundedCodeFactors.wsChar]; intro y hy heq; exact h (Finset.mem_image.mpr ⟨y, hy, heq⟩))
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw'
    rw [show SharpCubicCodeCompletion.nonACount AB.a (mapW u) =
        SharpCubicCodeCompletion.nonACount BinLet.a u from
      nonACount_map_equiv binLetEquivAB BinLet.a u]
    refine Finset.le_sup (f := SharpCubicCodeCompletion.nonACount BinLet.a) ?_
    rw [Set.Finite.mem_toFinset]
    change (FPS.char _ : FPS BinLet ℤ).coeff u ≠ 0
    simp [FPS.char, BoundedCodeFactors.wsChar, hu]
  · refine Finset.sup_le fun u hu => ?_
    rw [Set.Finite.mem_toFinset] at hu
    change (FPS.char _ : FPS BinLet ℤ).coeff u ≠ 0 at hu
    have hu' : u ∈ S := by
      by_contra h; exact hu (by simp [FPS.char, BoundedCodeFactors.wsChar, h])
    rw [show SharpCubicCodeCompletion.nonACount BinLet.a u =
        SharpCubicCodeCompletion.nonACount AB.a (mapW u) from
      (nonACount_map_equiv binLetEquivAB BinLet.a u).symm]
    refine Finset.le_sup (f := SharpCubicCodeCompletion.nonACount AB.a) ?_
    rw [Set.Finite.mem_toFinset]
    change (FPS.char _ : FPS AB ℤ).coeff (mapW u) ≠ 0
    simp [FPS.char, BoundedCodeFactors.wsChar]; exact ⟨u, hu', rfl⟩

end BridgingLemmas

section HeadlineTheorems

open BinaryNonfreeFactorization ComplexityFMCInclusion SharpCubicCodeCompletion

theorem theorem_1_order_bound {A : Type*} [Fintype A] [DecidableEq A] (a : A) {X : Set (List A)}
    (hXfin : X.Finite) (hex : HasCapCompletion a 3 X) :
    ∃ n, 1 ≤ n ∧ n ≤ 2 * heightBound a X ∧ HasCapCompletionOrder a 3 n X := by
  rw [heightBound_eq]
  exact SharpCubicCodeCompletion.thm_order a hXfin hex

theorem theorem_1_order_bound_cap2 {A : Type*} [Fintype A] [DecidableEq A] (a : A) {X : Set (List A)}
    (hXfin : X.Finite) (hex : HasCapCompletion a 2 X) :
    ∃ n, 1 ≤ n ∧ n ≤ 2 * heightBound a X ∧ HasCapCompletionOrder a 2 n X := by
  rw [heightBound_eq]
  exact SharpCubicCodeCompletion.thm_order_cap2 a hXfin hex

theorem theorem_1_sharp_cap2_multiword (H : ℕ) (hH : 1 ≤ H) :
    let X : Set (List BinLet) :=
      {List.replicate H BinLet.a ++ [BinLet.b, BinLet.b],
       [BinLet.b, BinLet.b] ++ List.replicate (H - 1) BinLet.a}
    HasCapCompletionOrder BinLet.a 2 (2 * H) X ∧
    (2 ≤ H → ∀ n < 2 * H, ¬ HasCapCompletionOrder BinLet.a 2 n X) := by
  dsimp only
  have h := SharpCubicCodeCompletion.sharp_cap2_multiword_order_2H H hH
  dsimp only at h
  have himg : (List.map binLetEquivAB) ''
      ({List.replicate H BinLet.a ++ [BinLet.b, BinLet.b],
        [BinLet.b, BinLet.b] ++ List.replicate (H - 1) BinLet.a} : Set (List BinLet)) =
      {List.replicate H AB.a ++ [AB.b, AB.b],
       [AB.b, AB.b] ++ List.replicate (H - 1) AB.a} := by
    ext w
    simp [List.map_append, List.map_replicate, binLetEquivAB, binLetToAB]
  refine ⟨?_, ?_⟩
  · rw [hasCapCompletionOrder_map_equiv binLetEquivAB BinLet.a 2 (2 * H), himg]
    exact h.1
  · intro hH2 n hn hord
    rw [hasCapCompletionOrder_map_equiv binLetEquivAB BinLet.a 2 n, himg] at hord
    exact h.2 hH2 n hn hord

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
          (∀ w ∈ C, nonACount (⟨0, hA⟩ : Fin A_size) w ≤ 3)) :=
  ⟨SharpCubicCodeCompletion.solveCap3 A_size hA,
   fun D => SharpCubicCodeCompletion.thm_order_decidable_reconstruct A_size hA D⟩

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
  have hrev := SharpCubicCodeCompletion.Review.paper_singleton_classification a w hne hcap
  have hsing := SharpCubicCodeCompletion.thm_single a hne hcap
  refine ⟨hrev.1, hrev.2, ?_, ?_, hsing.2.2.2⟩
  · intro hnon
    rw [isExceptionalSingleton_eq] at hnon
    rw [heightBound_eq]
    exact hsing.1 hnon
  · intro i j hij hex
    rw [isExceptionalSingleton_eq] at hex
    exact hsing.2.2.1 i j hij hex

theorem theorem_2_sharp_at_height_one :
    HasCapCompletionOrder BinLet.a 3 2 {[BinLet.a, BinLet.b, BinLet.b, BinLet.a, BinLet.b]} ∧
    (∀ n < 2, ¬ HasCapCompletionOrder BinLet.a 3 n {[BinLet.a, BinLet.b, BinLet.b, BinLet.a, BinLet.b]}) := by
  have h := SharpCubicCodeCompletion.Review.sharp_at_height_one
  have himg : (List.map binLetEquivAB) ''
      ({[BinLet.a, BinLet.b, BinLet.b, BinLet.a, BinLet.b]} : Set (List BinLet)) =
      {[AB.a, AB.b, AB.b, AB.a, AB.b]} := by
    ext w; simp [binLetEquivAB, binLetToAB]
  refine ⟨?_, ?_⟩
  · rw [hasCapCompletionOrder_map_equiv binLetEquivAB BinLet.a 3 2, himg]; exact h.1
  · intro n hn hord
    rw [hasCapCompletionOrder_map_equiv binLetEquivAB BinLet.a 3 n, himg] at hord
    exact h.2 n hn hord

theorem theorem_3_cap2_inP :
    InP (paperCapLanguage 2) ∧ InP (totalCapLanguage 2) := by
  rw [inP_eq, inP_eq, paperCapLanguage_eq, totalCapLanguage_eq]
  exact ⟨SharpCubicCodeCompletion.Review.paper_cap2_inP, SharpCubicCodeCompletion.cap2_inP⟩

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
  refine ⟨SharpCubicCodeCompletion.tm2Cap2Reconstruct,
    (isPolyTimeFn_eq _).mpr SharpCubicCodeCompletion.cap2_reconstruct_polyTime, ?_⟩
  intro A_size hA D hD
  dsimp only
  have hs := SharpCubicCodeCompletion.cap2_reconstruct_sound A_size hA D hD
  dsimp only at hs
  have hmem_iff : encodeVarCodeInst A_size D ∈ paperCapLanguage 2 ↔
      ComplexityFMCInclusion.encodeVarCodeInst A_size D ∈
        SharpCubicCodeCompletion.VarAlphaCap2FMCInclusion := by
    rw [paperCapLanguage_eq, encodeVarCodeInst_eq]
    constructor
    · rintro ⟨q, hq, D', hx, hD', hC⟩
      obtain ⟨hq_eq, hD_eq⟩ := SharpCubicCodeCompletion.encodeVarCodeInst_injective hx
      subst hq_eq; subst hD_eq
      refine ⟨A_size, D, hD', rfl, ?_⟩
      rw [dite_eq_right (Nat.ne_of_gt hq)]
      exact hC
    · rintro ⟨q, D', hD', hx, hC⟩
      obtain ⟨hq_eq, hD_eq⟩ := SharpCubicCodeCompletion.encodeVarCodeInst_injective hx
      subst hq_eq; subst hD_eq
      rw [dite_eq_right (Nat.ne_of_gt hA)] at hC
      exact ⟨A_size, hA, D, rfl, hD', hC⟩
  refine ⟨?_, ?_⟩
  · rw [hmem_iff, pairFst_eq]
    rw [encodeVarCodeInst_eq A_size D]
    exact hs.1
  · intro hx
    obtain ⟨C, hC_enc, hC_fin, hC_max, hC_sub, hC_bd, hC_cap, hC_ord⟩ := hs.2 (hmem_iff.mp hx)
    refine ⟨C, ?_, hC_fin, hC_max, hC_sub, hC_bd, hC_cap, ?_⟩
    · rw [pairSnd_eq, encodeVarCodeInst_eq A_size D, encodeVarCodeInst_eq A_size C]
      exact hC_enc
    · simpa only [finHeightBound_eq] using hC_ord

theorem theorem_3_varAlphaCap3_npComplete :
    NPComplete (paperCapLanguage 3) ∧ NPComplete (totalCapLanguage 3) := by
  rw [npComplete_eq, npComplete_eq, paperCapLanguage_eq, totalCapLanguage_eq]
  exact ⟨SharpCubicCodeCompletion.Review.paper_cap3_npComplete,
    SharpCubicCodeCompletion.varAlphaCap3_npComplete⟩

theorem theorem_3_cap3_certificate_bound {A_size : ℕ} (hA : 1 ≤ A_size) (R : ℕ)
    (S : Finset (List (Fin A_size)))
    (hS : ∀ w ∈ S, nonACount (⟨0, hA⟩ : Fin A_size) w ≤ 3 ∧
                   maxARun (⟨0, hA⟩ : Fin A_size) w ≤ R) :
    S.card ≤ ∑ j ∈ Finset.range 4, (A_size - 1) ^ j * (R + 1) ^ (j + 1) := by
  apply SharpCubicCodeCompletion.card_cap3_words_le_fin hA R S
  intro w hw
  have h := hS w hw
  rw [nonACount_eq, maxARun_eq] at h
  exact h

theorem lemma_4_balanced_positivity_and_orientation {A : Type*} [Fintype A] [DecidableEq A]
    (a : A) {C : Set (List A)}
    (hC : IsMaximalCode C) (hCfin : C.Finite) (hcap : ∀ w ∈ C, nonACount a w ≤ 3) :
    Nonempty (CubicFactorizationData A a C) := by
  obtain ⟨cf⟩ := SharpCubicCodeCompletion.lem_structure a hC hCfin hcap
  exact ⟨fromLibCF cf⟩

theorem lemma_5_unary_row_criterion (spec : UnaryRowSpec) (hn : 1 ≤ spec.order)
    (hPQ : IsIntervalFact spec.order spec.P₀.toFinset spec.Q₀.toFinset) :
    (∃ Y P₁ : List ℕ,
      Y.Nodup ∧ P₁.Nodup ∧ IsUnaryRowSolution spec Y.toFinset P₁.toFinset ∧
      ∀ y ∈ Y, y ≤ max (spec.forcedY.foldl max 0)
        ((if spec.forcedK.isEmpty then 0 else spec.forcedK.foldl max 0 + 1) + spec.order)) ↔
    ∃ Y P₁ : Finset ℕ, IsUnaryRowSolution spec Y P₁ := by
  constructor
  · rintro ⟨Y, P₁, _, _, hsol, _⟩
    exact ⟨Y.toFinset, P₁.toFinset, hsol⟩
  · intro hex
    have hsome : (SharpCubicCodeCompletion.solveUnaryRow (toLibSpec spec)).isSome = true :=
      (SharpCubicCodeCompletion.lem_unary_row (toLibSpec spec) hn hPQ).mpr hex
    cases hres : SharpCubicCodeCompletion.solveUnaryRow (toLibSpec spec) with
    | none => simp [hres] at hsome
    | some yp =>
      obtain ⟨hYnd, hPnd, hsol, hbd⟩ :=
        SharpCubicCodeCompletion.solveUnaryRow_sound (toLibSpec spec) hn hPQ hres
      exact ⟨yp.1, yp.2, hYnd, hPnd, hsol, hbd⟩

theorem lemma_6_balanced_chart_sound {A : Type*} [Fintype A] [DecidableEq A] {a : A}
    (bc : BalancedChartData A a) :
    let C : Set (List A) := {w | bcMemWord bc w}
    C.Finite ∧ IsMaximalCode C ∧ (∀ w ∈ C, nonACount a w ≤ 3) ∧
      List.replicate bc.order a ∈ C ∧
      ∃ cf : CubicFactorizationData A a C,
        cf.order = bc.order ∧ cf.P₀ = bc.P₀ ∧ cf.Q₀ = bc.Q₀ := by
  dsimp only
  have h := (toLibBC bc).toCubicCompletion
  dsimp only at h
  obtain ⟨hfin, hmax, hcap, hpure, cf, ho, hP0, hQ0, _, _⟩ := h
  exact ⟨hfin, hmax, hcap, hpure, fromLibCF cf, ho, hP0, hQ0⟩

theorem lemma_6_balanced_chart_complete {A : Type*} [Fintype A] [DecidableEq A] {a : A}
    {C : Set (List A)} (cf : CubicFactorizationData A a C)
    (hd : nonADeg a (wsChar (cf.P : Set (List A))) ≤ 1)
    (he : nonADeg a (wsChar (cf.Q : Set (List A))) ≤ 1) :
    (∃ bc : BalancedChartData A a, bc.order = cf.order ∧ bc.P₀ = cf.P₀ ∧ bc.Q₀ = cf.Q₀ ∧
      ∀ w : List A, w ∈ C ↔ bcMemWord bc w) ∨
    (∃ bc : BalancedChartData A a, bc.order = cf.order ∧ bc.P₀ = cf.Q₀ ∧ bc.Q₀ = cf.P₀ ∧
      ∀ w : List A, w ∈ List.reverse '' C ↔ bcMemWord bc w) := by
  rw [wsChar_eq, nonADeg_eq] at hd he
  rcases SharpCubicCodeCompletion.lem_chart (toLibCF cf) hd he with
    ⟨bc, ho, hP0, hQ0, hiff⟩ | ⟨bc, ho, hP0, hQ0, hiff⟩
  · left; exact ⟨fromLibBC bc, ho, hP0, hQ0, hiff⟩
  · right; exact ⟨fromLibBC bc, ho, hP0, hQ0, hiff⟩

theorem lemma_6_worked_chart_example :
    HasCapCompletionOrder BinLet.a 3 3 workedChartSet ∧
    (∀ n ≤ 2, ¬ HasCapCompletionOrder BinLet.a 3 n workedChartSet) ∧
    ¬ HasCapCompletion BinLet.a 2 workedChartSet ∧
    ∀ {C : Set (List BinLet)} (cf : CubicFactorizationData BinLet BinLet.a C),
      workedChartSet ⊆ C →
        nonADeg BinLet.a (wsChar (cf.P : Set (List BinLet))) = 1 ∧
        nonADeg BinLet.a (wsChar (cf.Q : Set (List BinLet))) = 1 := by
  have hw := SharpCubicCodeCompletion.worked_chart_aabb_aabbb_bb
  have himg : (List.map binLetEquivAB) '' workedChartSet =
      SharpCubicCodeCompletion.workedChartSet := by
    ext w
    simp [workedChartSet, SharpCubicCodeCompletion.workedChartSet, binLetEquivAB, binLetToAB]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hasCapCompletionOrder_map_equiv binLetEquivAB BinLet.a 3 3, himg]; exact hw.1
  · intro n hn hord
    rw [hasCapCompletionOrder_map_equiv binLetEquivAB BinLet.a 3 n, himg] at hord
    exact hw.2.1 n hn hord
  · intro hcap
    rw [hasCapCompletion_map_equiv binLetEquivAB BinLet.a 2, himg] at hcap
    exact hw.2.2 hcap
  · intro C cf hsub
    let mapW : List BinLet → List AB := List.map binLetEquivAB
    let C' : Set (List AB) := mapW '' C
    have hmap_inj : Function.Injective mapW := List.map_injective_iff.mpr binLetEquivAB.injective
    let cf' : SharpCubicCodeCompletion.CubicFactorization AB AB.a C' :=
      { order := cf.order
        horder_pos := cf.horder_pos
        pure_mem := ⟨List.replicate cf.order BinLet.a, cf.pure_mem,
          by change (List.replicate cf.order BinLet.a).map binLetEquivAB = List.replicate cf.order AB.a; rw [List.map_replicate]; rfl⟩
        P := cf.P.image mapW
        Q := cf.Q.image mapW
        hP0 := Finset.mem_image.mpr ⟨[], cf.hP0, rfl⟩
        hQ0 := Finset.mem_image.mpr ⟨[], cf.hQ0, rfl⟩
        factor_eq := by
          ext w
          let u : List BinLet := w.map binLetEquivAB.symm
          have hw_eq : w = mapW u := by
            change w = (w.map binLetEquivAB.symm).map binLetEquivAB
            rw [List.map_map]
            have hcomp : (binLetEquivAB ∘ binLetEquivAB.symm : AB → AB) = id := by
              funext c; exact binLetEquivAB.apply_symm_apply c
            rw [hcomp, List.map_id]
          have hcf := congrFun cf.factor_eq u
          have hmemC : w ∈ C' ↔ u ∈ C := by
            rw [hw_eq]; constructor
            · rintro ⟨v, hv, hvu⟩; rwa [← hmap_inj hvu]
            · intro hu; exact ⟨u, hu, rfl⟩
          have hmemP : ∀ x : List AB, x ∈ (cf.P.image mapW : Set (List AB)) ↔
              x.map binLetEquivAB.symm ∈ cf.P := by
            intro x; simp only [Finset.mem_coe, Finset.mem_image]
            constructor
            · rintro ⟨v, hv, rfl⟩; simpa [mapW, List.map_map] using hv
            · intro hx; exact ⟨x.map binLetEquivAB.symm, hx, by
                change (x.map binLetEquivAB.symm).map binLetEquivAB = x
                rw [List.map_map]
                have hc : (binLetEquivAB ∘ binLetEquivAB.symm : AB → AB) = id := by
                  funext c; exact binLetEquivAB.apply_symm_apply c
                rw [hc, List.map_id]⟩
          have hmemQ : ∀ x : List AB, x ∈ (cf.Q.image mapW : Set (List AB)) ↔
              x.map binLetEquivAB.symm ∈ cf.Q := by
            intro x; simp only [Finset.mem_coe, Finset.mem_image]
            constructor
            · rintro ⟨v, hv, rfl⟩; simpa [mapW, List.map_map] using hv
            · intro hx; exact ⟨x.map binLetEquivAB.symm, hx, by
                change (x.map binLetEquivAB.symm).map binLetEquivAB = x
                rw [List.map_map]
                have hc : (binLetEquivAB ∘ binLetEquivAB.symm : AB → AB) = id := by
                  funext c; exact binLetEquivAB.apply_symm_apply c
                rw [hc, List.map_id]⟩
          have hnil : w = [] ↔ u = [] := by simp [u]
          have hLHS : ((ReutenauerFactorization.FPS.char C' : ReutenauerFactorization.FPS AB ℤ) - 1).coeff w =
              wsSub (wsChar C) wsOne u := by
            rw [ReutenauerFactorization.sub_coeff, ReutenauerFactorization.one_coeff]
            simp only [ReutenauerFactorization.FPS.char, BoundedCodeFactors.wsChar,
              wsSub, wsChar, wsOne, hmemC, hnil]
            by_cases hc : u ∈ C <;> simp [hc, hmemC]
          have hRHS : ((ReutenauerFactorization.FPS.char ((cf.P.image mapW : Finset (List AB)) : Set (List AB)) : ReutenauerFactorization.FPS AB ℤ) *
              (ReutenauerFactorization.FPS.alpha AB - 1) *
              (ReutenauerFactorization.FPS.char ((cf.Q.image mapW : Finset (List AB)) : Set (List AB)) : ReutenauerFactorization.FPS AB ℤ)).coeff w =
              wsMul (wsMul (wsChar (cf.P : Set (List BinLet))) (wsSub (wsAlpha BinLet) wsOne))
                (wsChar (cf.Q : Set (List BinLet))) u := by
            have hcharP : ∀ x : List AB,
                (ReutenauerFactorization.FPS.char ((cf.P.image mapW : Finset (List AB)) : Set (List AB)) :
                  ReutenauerFactorization.FPS AB ℤ).coeff x =
                wsChar (cf.P : Set (List BinLet)) (x.map binLetEquivAB.symm) := fun x => by
              simp only [ReutenauerFactorization.FPS.char, BoundedCodeFactors.wsChar, wsChar, hmemP x, Finset.mem_coe]
            have hcharQ : ∀ x : List AB,
                (ReutenauerFactorization.FPS.char ((cf.Q.image mapW : Finset (List AB)) : Set (List AB)) :
                  ReutenauerFactorization.FPS AB ℤ).coeff x =
                wsChar (cf.Q : Set (List BinLet)) (x.map binLetEquivAB.symm) := fun x => by
              simp only [ReutenauerFactorization.FPS.char, BoundedCodeFactors.wsChar, wsChar, hmemQ x, Finset.mem_coe]
            have halpha : ∀ x : List AB,
                (ReutenauerFactorization.FPS.alpha AB - (1 : ReutenauerFactorization.FPS AB ℤ)).coeff x =
                wsSub (wsAlpha BinLet) wsOne (x.map binLetEquivAB.symm) := fun x => by
              rw [ReutenauerFactorization.sub_coeff, ReutenauerFactorization.one_coeff]
              simp only [ReutenauerFactorization.FPS.alpha, wsSub, wsAlpha, wsOne, List.length_map]
              congr 1; simp
            simp only [ReutenauerFactorization.mul_coeff, wsMul, hcharP, hcharQ, halpha,
              u, List.map_take, List.map_drop]
            exact Fintype.sum_equiv (finCongr (by simp)) _ _ (fun i => by dsimp [finCongr]; congr 1; exact Fintype.sum_equiv (finCongr (by simp)) _ _ (fun j => rfl))
          rw [hLHS, hRHS, hcf]
        deg_sum_le := by
          rw [nonADeg_image_eq cf.P, nonADeg_image_eq cf.Q]
          exact cf.deg_sum_le
        P₀ := cf.P₀
        Q₀ := cf.Q₀
        hP₀_iff := fun i => by
          rw [cf.hP₀_iff i]
          simp only [Finset.mem_image]
          constructor
          · intro hi; exact ⟨List.replicate i BinLet.a, hi,
              by simp [mapW, List.map_replicate, binLetEquivAB, binLetToAB]⟩
          · rintro ⟨u, hu, heq⟩
            have : u = List.replicate i BinLet.a := hmap_inj (by
              simpa [mapW, List.map_replicate, binLetEquivAB, binLetToAB] using heq)
            rwa [← this]
        hQ₀_iff := fun j => by
          rw [cf.hQ₀_iff j]
          simp only [Finset.mem_image]
          constructor
          · intro hj; exact ⟨List.replicate j BinLet.a, hj,
              by simp [mapW, List.map_replicate, binLetEquivAB, binLetToAB]⟩
          · rintro ⟨u, hu, heq⟩
            have : u = List.replicate j BinLet.a := hmap_inj (by
              simpa [mapW, List.map_replicate, binLetEquivAB, binLetToAB] using heq)
            rwa [← this]
        interval_fact := cf.interval_fact }
    have hsub' : SharpCubicCodeCompletion.workedChartSet ⊆ C' := by
      rw [← himg]; exact Set.image_mono hsub
    have hres := SharpCubicCodeCompletion.worked_chart_no_unary_cap3 cf' hsub'
    rw [← nonADeg_image_eq cf.P, ← nonADeg_image_eq cf.Q]
    exact hres

theorem proposition_7_runs_cutoff {A : Type*} [Fintype A] [DecidableEq A] (a : A)
    {X : Set (List A)} (hXfin : X.Finite) {n : ℕ} (hex : HasCapCompletionOrder a 3 n X) :
    ∃ C : Finset (List A), IsMaximalCode (C : Set (List A)) ∧
      (∀ w ∈ X, w ∈ C) ∧ (∀ w ∈ C, nonACount a w ≤ 3) ∧ List.replicate n a ∈ C ∧
      (∀ w ∈ C, maxARun a w ≤ 2 * heightBound a X + 2 * n ^ 2 + 8 * n + 1) ∧
      (∀ w ∈ C, w.length ≤ 4 * (2 * heightBound a X + 2 * n ^ 2 + 8 * n + 1) + 3) := by
  simp only [heightBound_eq, maxARun_eq]
  exact SharpCubicCodeCompletion.prop_runs_card_bound a hXfin hex

theorem theorem_8_binary_cap3_npComplete :
    NPComplete BinaryCap3Language := by
  rw [npComplete_eq, binaryCap3Language_eq]
  exact SharpCubicCodeCompletion.binaryCap3_npComplete

theorem theorem_8_binary_cap3_ud_markers23_npComplete :
    NPComplete BinaryCap3UDMarkers23Language ∧
    ∃ f : List Bool → List Bool,
      IsPolyTimeFn f ∧
      (∀ x, x ∈ Graph3ColorableLanguage ↔ f x ∈ BinaryCap3UDMarkers23Language) ∧
      (∀ x, ∃ D : List (List BinLet),
        f x = encodeBinDict D ∧
        IsCode ({w | w ∈ D} : Set (List BinLet)) ∧
        (∀ w ∈ D, nonACount BinLet.a w = 2 ∨ nonACount BinLet.a w = 3)) := by
  obtain ⟨f, hf_poly, hf_iff⟩ := SharpCubicCodeCompletion.graph3Colorable_to_binaryCap3UDMarkers23
  refine ⟨?_, SharpCubicCodeCompletion.graphToCap3Map,
    (isPolyTimeFn_eq _).mpr SharpCubicCodeCompletion.isPolyTimeFn_graphToCap3Map, ?_, ?_⟩
  · rw [npComplete_eq, binaryCap3UDMarkers23Language_eq]
    exact SharpCubicCodeCompletion.binaryCap3UDMarkers23_npComplete
  · intro x
    rw [graph3ColorableLanguage_eq, binaryCap3UDMarkers23Language_eq]
    constructor
    · rintro ⟨G, rfl, hcol⟩
      rw [SharpCubicCodeCompletion.graphToCap3Map_encodeGraph G]
      exact ⟨SharpCubicCodeCompletion.graphToCap3Dict G, rfl,
        SharpCubicCodeCompletion.graphToCap3Dict_isCode G,
        SharpCubicCodeCompletion.graphToCap3Dict_markers G,
        (SharpCubicCodeCompletion.graphToCap3_correct G).mp hcol⟩
    · intro hmem
      by_cases hv : ComplexityFMCInclusion.isValidGraph x = true
      · rcases (ComplexityFMCInclusion.isValidGraph_iff x).mp hv with ⟨G, rfl⟩
        rw [SharpCubicCodeCompletion.graphToCap3Map_encodeGraph G] at hmem
        rcases hmem with ⟨D, hDeq, _, _, hcap⟩
        have hD_eq : D = SharpCubicCodeCompletion.graphToCap3Dict G :=
          ComplexityFMCInclusion.encodeBinDict_inj hDeq.symm
        subst hD_eq
        exact ⟨G, rfl, (SharpCubicCodeCompletion.graphToCap3_correct G).mpr hcap⟩
      · have hmap : SharpCubicCodeCompletion.graphToCap3Map x =
            ComplexityFMCInclusion.encodeBinDict
              (SharpCubicCodeCompletion.graphToCap3Dict SharpCubicCodeCompletion.graphK4) := by
          unfold SharpCubicCodeCompletion.graphToCap3Map
          rw [ite_eq_right hv]
        rw [hmap] at hmem
        rcases hmem with ⟨D, hDeq, _, _, hcap⟩
        have hD_eq : D = SharpCubicCodeCompletion.graphToCap3Dict SharpCubicCodeCompletion.graphK4 :=
          ComplexityFMCInclusion.encodeBinDict_inj hDeq.symm
        subst hD_eq
        have hcol := (SharpCubicCodeCompletion.graphToCap3_correct SharpCubicCodeCompletion.graphK4).mpr hcap
        obtain ⟨c⟩ := hcol
        have hne : ∀ i j : Fin SharpCubicCodeCompletion.graphK4.numVerts,
            i.val < j.val → c i ≠ c j := by
          intro i j hij
          have hadj : SharpCubicCodeCompletion.graphK4.toSimpleGraph.Adj i j := by
            left
            have hi4 : i.val < 4 := i.isLt
            have hj4 : j.val < 4 := j.isLt
            change (i.val, j.val) ∈ [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
            have : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by omega
            have : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 ∨ j.val = 3 := by omega
            rcases ‹i.val = 0 ∨ _› with h1 | h1 | h1 | h1 <;>
              rcases ‹j.val = 0 ∨ _› with h2 | h2 | h2 | h2 <;>
              simp [h1, h2] at hij ⊢
          exact c.valid hadj
        have h01 := hne ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)
        have h02 := hne ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide)
        have h03 := hne ⟨0, by decide⟩ ⟨3, by decide⟩ (by decide)
        have h12 := hne ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide)
        have h13 := hne ⟨1, by decide⟩ ⟨3, by decide⟩ (by decide)
        have h23 := hne ⟨2, by decide⟩ ⟨3, by decide⟩ (by decide)
        omega
  · intro x
    obtain ⟨D', hmap, hcode, hdeg⟩ := SharpCubicCodeCompletion.graphToCap3Map_promises x
    refine ⟨D'.map (List.map binLetEquivAB.symm), ?_, ?_, ?_⟩
    · rw [hmap, encodeBinDict_eq]; simp [List.map_map, Function.comp_def]
    · rw [isCode_iff_lib, isCode_map_equiv binLetEquivAB, map_symm_image_eq D']
      exact hcode
    · intro w hw
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hw
      have hcnt : nonACount BinLet.a (u.map binLetEquivAB.symm) =
          SharpCubicCodeCompletion.nonACount AB.a u := by
        have := (nonACount_map_equiv binLetEquivAB BinLet.a (u.map binLetEquivAB.symm)).symm
        have hcomp : (binLetEquivAB ∘ binLetEquivAB.symm : AB → AB) = id := by
          funext c; exact binLetEquivAB.apply_symm_apply c
        change nonACount BinLet.a (u.map binLetEquivAB.symm) =
            SharpCubicCodeCompletion.nonACount (binLetEquivAB BinLet.a)
              ((u.map binLetEquivAB.symm).map binLetEquivAB) at this
        rwa [List.map_map, hcomp, List.map_id] at this
      rw [hcnt]; exact hdeg u hu

theorem graph3Colorable_npComplete :
    NPComplete Graph3ColorableLanguage := by
  rw [npComplete_eq, graph3ColorableLanguage_eq]
  exact ComplexityFMCInclusion.graph3Colorable_npComplete

end HeadlineTheorems

end SharpCubicCodeCompletionPalomar
