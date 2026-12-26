module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Computability.TuringMachine.Computable
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.List.Infix
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Set.Finite.Basic

@[expose] public section

set_option autoImplicit false

/-!
# The Complexity of Finite Maximal Code Inclusion

This statement file defines the mathematical vocabulary, `Turing.FinTM2` complexity
classes, explicit encodings, and headline claims of
*The Complexity of Finite Maximal Code Inclusion* (public revision r7)
using only Mathlib imports. Its 19 theorem bodies are deliberate proof holes for
Comparator. The corresponding proved declarations live in `Solution.lean`.

Claim coverage:
- **Lemma 1 (`lem:fiber`) & Pins Orientation (`eq:pins`)**:
  `lemma_1_fiber_marker_unique`, `lemma_1_fiber_marker_poly`,
  `lemma_1_fiber_nomarker_unique`, `lemma_1_fiber_nomarker_poly`, `pins_orientation`.
- **Theorem 1 (`thm:unbounded`)**:
  `theorem_1_unbounded_ordinary_hard`, `theorem_1_unbounded_positive_hard`,
  `theorem_1_hardness_with_input_bound`, `theorem_1_fixed_cap_ordinary_np_complete`,
  `theorem_1_fixed_cap_positive_np_complete`, `theorem_1_unbounded_reduction`.
- **Lemma 2 (`lem:lock`)**:
  `lemma_2_binary_locking` (exact factor degrees `deg P = p + 2k - 1`, `deg Q = p + k - 1`,
  and coefficient/code locking to the baseline `(P°, Q°, G)` below the `r`-th `b`-slice).
- **Theorem 2 (`thm:binary`) & Duplicate-Singleton Guards**:
  `theorem_2_binary_samelen_ordinary_np_complete`,
  `theorem_2_binary_samelen_positive_np_complete`,
  `theorem_2_binary_cap_ordinary_np_complete`,
  `theorem_2_binary_cap_positive_np_complete`,
  `theorem_2_binary_guards`.
- **Unconditional Source NP-Completeness (`FinTM2` Cook–Levin)**:
  `nae3sat_npComplete`, `graph3Colorable_npComplete`.
-/

namespace ComplexityFMCInclusionPalomar

section WordAndSeriesFoundations

variable {A : Type*}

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

/-- Pointwise sum `F + G` of integer formal series. -/
def wsAdd (F G : WordSeries A) : WordSeries A :=
  fun w => F w + G w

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

/-- Degree of a polynomial formal power series (`0` if unsupported or infinite). -/
noncomputable def wsDeg (F : WordSeries A) : ℕ :=
  open Classical in if hF : IsPoly F then hF.toFinset.sup List.length else 0

/-- Normalized integral factorization `char C - 1 = P * (alpha A - 1) * Q` with `P [] = Q [] = 1`. -/
def IsFactorization (C : Set (List A)) (P Q : WordSeries A) : Prop :=
  IsPoly P ∧ IsPoly Q ∧ P [] = 1 ∧ Q [] = 1 ∧
    wsSub (wsChar C) wsOne = wsMul (wsMul P (wsSub (wsAlpha A) wsOne)) Q

/-- Geometric polynomial `[n]_X = 1 + X + ⋯ + X^{n-1}` in `ℤ[X]`. -/
noncomputable def geomPoly (n : ℕ) : Polynomial ℤ :=
  ∑ k ∈ Finset.range n, Polynomial.X ^ k

/-- Univariate projection `F_a(X) = ∑_k F[a^k] X^k ∈ ℤ[X]` of a polynomial series `F`. -/
noncomputable def wsEvalUnivariate (a : A) {F : WordSeries A} (_hF : IsPoly F) : Polynomial ℤ :=
  ∑ k ∈ Finset.range (wsDeg F + 1),
    Polynomial.C (F (List.replicate k a)) * Polynomial.X ^ k

/-- Residue pairs `(i mod n, j mod m)` of codewords `u^i h v^j ∈ C`. -/
noncomputable def markerFiberSet (C : Set (List A)) (hCfin : C.Finite)
    (u v h : A) (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) : Finset (Fin n × Fin m) :=
  open Classical in
  let M := hCfin.toFinset.sup List.length
  (((Finset.range (M + 1)) ×ˢ (Finset.range (M + 1))).filter
    (fun ij : ℕ × ℕ => List.replicate ij.1 u ++ [h] ++ List.replicate ij.2 v ∈ C)).image
    (fun ij : ℕ × ℕ => (⟨ij.1 % n, Nat.mod_lt _ hn⟩, ⟨ij.2 % m, Nat.mod_lt _ hm⟩))

/-- Residue pairs `(i mod n, j mod m)` of mixed codewords `u^i v^j ∈ C` (`i, j > 0`)
together with the reserved pair `(0, 0)`. -/
noncomputable def nomarkerFiberSet (C : Set (List A)) (hCfin : C.Finite)
    (u v : A) (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) : Finset (Fin n × Fin m) :=
  open Classical in
  let M := hCfin.toFinset.sup List.length
  insert (⟨0, hn⟩, ⟨0, hm⟩)
    ((((Finset.range (M + 1)) ×ˢ (Finset.range (M + 1))).filter
      (fun ij : ℕ × ℕ => 0 < ij.1 ∧ 0 < ij.2 ∧
        List.replicate ij.1 u ++ List.replicate ij.2 v ∈ C)).image
      (fun ij : ℕ × ℕ => (⟨ij.1 % n, Nat.mod_lt _ hn⟩, ⟨ij.2 % m, Nat.mod_lt _ hm⟩)))

/-- Bivariate characteristic polynomial `F(u, v) = ∑_{(r, s) ∈ F_set} u^r v^s ∈ (ℤ[u])[v]`. -/
noncomputable def fiberBivariate {n m : ℕ} (F_set : Finset (Fin n × Fin m)) :
    Polynomial (Polynomial ℤ) :=
  ∑ p ∈ F_set, Polynomial.C (Polynomial.X ^ p.1.val) * Polynomial.X ^ p.2.val

end WordAndSeriesFoundations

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

/-- Polynomial-time many-one reducibility `L₁ ≤ₚ L₂`. -/
def PolyManyOneReducible (L₁ L₂ : Set (List Bool)) : Prop :=
  ∃ f : List Bool → List Bool, IsPolyTimeFn f ∧ ∀ x, x ∈ L₁ ↔ f x ∈ L₂

/-- Standard self-delimiting binary pairing `⟨x, y⟩`. -/
def encodePair (x y : List Bool) : List Bool :=
  x.flatMap (fun b => [true, b]) ++ [false] ++ y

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

end ComplexityFoundations

section SourceProblems

/-- A not-all-equal 3-SAT instance with `numVars` variables and 3-literal clauses. -/
structure NAE3SATInst where
  numVars : ℕ
  clauses : List ((Fin numVars × Bool) × (Fin numVars × Bool) × (Fin numVars × Bool))

/-- Evaluate a literal `(v, b)` under truth assignment `val`. -/
def evalLit {n : ℕ} (val : Fin n → Bool) (lit : Fin n × Bool) : Bool :=
  if lit.2 then val lit.1 else !(val lit.1)

/-- `Φ` is NAE-satisfiable if some assignment makes no clause all-equal. -/
def NAE3SATInst.Satisfiable (Φ : NAE3SATInst) : Prop :=
  ∃ val : Fin Φ.numVars → Bool,
    ∀ cl ∈ Φ.clauses,
      ¬ (evalLit val cl.1 = evalLit val cl.2.1 ∧ evalLit val cl.2.1 = evalLit val cl.2.2)

/-- Binary encoding of a literal `(v, b)`. -/
def encodeNAELitBits (v : ℕ) (b : Bool) : List Bool :=
  encodePair (natToBits v) [b]

/-- Binary encoding of a 3-literal clause. -/
def encodeNAEClauseBits (cl : (ℕ × Bool) × (ℕ × Bool) × (ℕ × Bool)) : List Bool :=
  encodePair (encodeNAELitBits cl.1.1 cl.1.2)
    (encodePair (encodeNAELitBits cl.2.1.1 cl.2.1.2) (encodeNAELitBits cl.2.2.1 cl.2.2.2))

/-- Explicit binary encoding of a `NAE3SATInst`. -/
def encodeNAE3SAT (Φ : NAE3SATInst) : List Bool :=
  encodePair (List.replicate Φ.numVars true)
    (encodeList (Φ.clauses.map fun cl =>
      encodeNAEClauseBits ((cl.1.1.val, cl.1.2), (cl.2.1.1.val, cl.2.1.2), (cl.2.2.1.val, cl.2.2.2))))

/-- Language of binary encodings of NAE-satisfiable 3-SAT instances. -/
def NAE3SATLanguage : Set (List Bool) :=
  {x | ∃ Φ : NAE3SATInst, x = encodeNAE3SAT Φ ∧ Φ.Satisfiable}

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

end SourceProblems

section VariableAlphabetLanguages

/-- `D ⊆ (Fin A_size)*` has a finite maximal code completion. -/
def HasFMCCompletion (A_size : ℕ) (D : Set (List (Fin A_size))) : Prop :=
  ∃ C : Set (List (Fin A_size)), C.Finite ∧ IsMaximalCode C ∧ D ⊆ C

/-- `D ⊆ (Fin A_size)*` has a finite maximal code completion with positive Reutenauer factorization. -/
def HasPosFMCCompletion (A_size : ℕ) (D : Set (List (Fin A_size))) : Prop :=
  ∃ C : Set (List (Fin A_size)), C.Finite ∧ IsMaximalCode C ∧ D ⊆ C ∧
    ∃ P Q : Finset (List (Fin A_size)), [] ∈ P ∧ [] ∈ Q ∧
      wsSub (wsChar C) wsOne =
        wsMul (wsMul (wsChar (P : Set (List (Fin A_size)))) (wsSub (wsAlpha (Fin A_size)) wsOne))
          (wsChar (Q : Set (List (Fin A_size))))

/-- `D ⊆ (Fin A_size)*` has a finite maximal code completion of word length `≤ L`. -/
def HasFMCCompletionCap (L A_size : ℕ) (D : Set (List (Fin A_size))) : Prop :=
  ∃ C : Set (List (Fin A_size)), C.Finite ∧ IsMaximalCode C ∧ D ⊆ C ∧ ∀ w ∈ C, w.length ≤ L

/-- `D ⊆ (Fin A_size)*` has a positive finite maximal code completion of word length `≤ L`. -/
def HasPosFMCCompletionCap (L A_size : ℕ) (D : Set (List (Fin A_size))) : Prop :=
  ∃ C : Set (List (Fin A_size)), C.Finite ∧ IsMaximalCode C ∧ D ⊆ C ∧ (∀ w ∈ C, w.length ≤ L) ∧
    ∃ P Q : Finset (List (Fin A_size)), [] ∈ P ∧ [] ∈ Q ∧
      wsSub (wsChar C) wsOne =
        wsMul (wsMul (wsChar (P : Set (List (Fin A_size)))) (wsSub (wsAlpha (Fin A_size)) wsOne))
          (wsChar (Q : Set (List (Fin A_size))))

/-- Variable-alphabet ordinary finite maximal code inclusion language. -/
def VarAlphaFMCInclusion : Set (List Bool) :=
  {x | ∃ (A_size : ℕ) (D : List (List ℕ)),
    (∀ w ∈ D, ∀ a ∈ w, a < A_size) ∧
    x = encodeVarCodeInst A_size D ∧
    HasFMCCompletion A_size (natWordListToFinSet A_size D)}

/-- Variable-alphabet positive finite maximal code inclusion language. -/
def VarAlphaPosFMCInclusion : Set (List Bool) :=
  {x | ∃ (A_size : ℕ) (D : List (List ℕ)),
    (∀ w ∈ D, ∀ a ∈ w, a < A_size) ∧
    x = encodeVarCodeInst A_size D ∧
    HasPosFMCCompletion A_size (natWordListToFinSet A_size D)}

/-- Variable-alphabet ordinary finite maximal code inclusion with constant length cap `L`. -/
def VarAlphaFMCInclusionCap (L : ℕ) : Set (List Bool) :=
  {x | ∃ (A_size : ℕ) (D : List (List ℕ)),
    (∀ w ∈ D, ∀ a ∈ w, a < A_size) ∧
    x = encodeVarCodeInst A_size D ∧
    HasFMCCompletionCap L A_size (natWordListToFinSet A_size D)}

/-- Variable-alphabet positive finite maximal code inclusion with constant length cap `L`. -/
def VarAlphaPosFMCInclusionCap (L : ℕ) : Set (List Bool) :=
  {x | ∃ (A_size : ℕ) (D : List (List ℕ)),
    (∀ w ∈ D, ∀ a ∈ w, a < A_size) ∧
    x = encodeVarCodeInst A_size D ∧
    HasPosFMCCompletionCap L A_size (natWordListToFinSet A_size D)}

/-- Encoded variable-alphabet instances whose dictionary is a code with all words of length `≤ 30`. -/
def AdmissibleInput30 : Set (List Bool) :=
  {x | ∃ (q : ℕ) (D : List (List ℕ)),
    x = encodeVarCodeInst q D ∧
    (∀ w ∈ D, ∀ a ∈ w, a < q) ∧
    IsCode (natWordListToFinSet q D) ∧
    ∀ w ∈ natWordListToFinSet q D, w.length ≤ 30}

end VariableAlphabetLanguages

section BinaryAlphabetAndConstructions

/-- Binary alphabet `{a, b}`. -/
inductive BinLet : Type
  | a
  | b
  deriving DecidableEq, Inhabited

instance : Fintype BinLet where
  elems := {.a, .b}
  complete c :=
    BinLet.casesOn c
      (Finset.mem_insert_self _ _)
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))

/-- Encode `BinLet` into `Bool` (`a ↦ false`, `b ↦ true`). -/
def binLetToBool : BinLet → Bool
  | .a => false
  | .b => true

/-- Encode `BinLet` into `Fin 2` (`a ↦ 0`, `b ↦ 1`). -/
def binLetToFin2 : BinLet → Fin 2
  | .a => 0
  | .b => 1

/-- Explicit binary word encoding (`List BinLet → List Bool`). -/
def encodeBinWord (w : List BinLet) : List Bool :=
  w.map binLetToBool

/-- Explicit binary dictionary encoding (`List (List BinLet) → List Bool`). -/
def encodeBinDict (D : List (List BinLet)) : List Bool :=
  encodeList (D.map encodeBinWord)

/-- Set of `List (Fin 2)` words corresponding to a binary dictionary `D : List (List BinLet)`. -/
def binListToFin2Set (D : List (List BinLet)) : Set (List (Fin 2)) :=
  {w | ∃ d ∈ D, d.map binLetToFin2 = w}

/-- Maximum word length in a binary dictionary `D : List (List BinLet)`. -/
def maxLen (D : List (List BinLet)) : ℕ :=
  (D.map List.length).foldr max 0

/-- Binary ordinary finite maximal code inclusion with `L = maxLen D` and `2 ^ maxLen D ≤ |D|^15`. -/
def BinaryFMCInclusionSameLen : Set (List Bool) :=
  {x | ∃ D : List (List BinLet), D ≠ [] ∧ IsCode ({w | w ∈ D} : Set (List BinLet)) ∧
    2 ^ maxLen D ≤ D.toFinset.card ^ 15 ∧ x = encodeBinDict D ∧
    HasFMCCompletionCap (maxLen D) 2 (binListToFin2Set D)}

/-- Binary positive finite maximal code inclusion with `L = maxLen D` and `2 ^ maxLen D ≤ |D|^15`. -/
def BinaryPosFMCInclusionSameLen : Set (List Bool) :=
  {x | ∃ D : List (List BinLet), D ≠ [] ∧ IsCode ({w | w ∈ D} : Set (List BinLet)) ∧
    2 ^ maxLen D ≤ D.toFinset.card ^ 15 ∧ x = encodeBinDict D ∧
    HasPosFMCCompletionCap (maxLen D) 2 (binListToFin2Set D)}

/-- Binary ordinary finite maximal code inclusion with explicit positive cap `L` and `2^L ≤ |D|^15`. -/
def BinaryFMCInclusionCap : Set (List Bool) :=
  {x | ∃ (D : List (List BinLet)) (L : ℕ), D ≠ [] ∧ IsCode ({w | w ∈ D} : Set (List BinLet)) ∧
    1 ≤ L ∧ 2 ^ L ≤ D.toFinset.card ^ 15 ∧ x = encodePair (encodeBinDict D) (natToBits L) ∧
    HasFMCCompletionCap L 2 (binListToFin2Set D)}

/-- Binary positive finite maximal code inclusion with explicit positive cap `L` and `2^L ≤ |D|^15`. -/
def BinaryPosFMCInclusionCap : Set (List Bool) :=
  {x | ∃ (D : List (List BinLet)) (L : ℕ), D ≠ [] ∧ IsCode ({w | w ∈ D} : Set (List BinLet)) ∧
    1 ≤ L ∧ 2 ^ L ≤ D.toFinset.card ^ 15 ∧ x = encodePair (encodeBinDict D) (natToBits L) ∧
    HasPosFMCCompletionCap L 2 (binListToFin2Set D)}

/-- Parameters `(r, p)` for the Section 4 binary reduction (`k = 2 r ≥ 8`, prime `3 k ≤ p < 6 k`). -/
structure BinaryParams where
  r : ℕ
  p : ℕ
  hr : 4 ≤ r
  hp_prime : Nat.Prime p
  hp_lo : 6 * r ≤ p
  hp_hi : p < 12 * r

/-- All binary words of exact length `m` over `BinLet`. -/
def wordsOfLength : ℕ → Finset (List BinLet)
  | 0 => {[]}
  | m + 1 => (wordsOfLength m).image (BinLet.a :: ·) ∪ (wordsOfLength m).image (BinLet.b :: ·)

/-- Maximal binary prefix code `X = {a} ∪ b {a, b}^{k-1}`. -/
def X_set (k : ℕ) : Finset (List BinLet) :=
  insert [BinLet.a] ((wordsOfLength (k - 1)).image (BinLet.b :: ·))

/-- Proper prefixes `E_X` of `X` (`[]` and `b u` with `|u| < k - 1`). -/
def EX_set (k : ℕ) : Finset (List BinLet) :=
  insert [] ((Finset.range (k - 1)).biUnion fun j => (wordsOfLength j).image (BinLet.b :: ·))

/-- Distinguished block `z = b a^{k-1}`. -/
def zWord (k : ℕ) : List BinLet :=
  BinLet.b :: List.replicate (k - 1) BinLet.a

/-- Words of length `len` with exactly `bCount` occurrences of `BinLet.b`. -/
def exactBWords : ℕ → ℕ → List (List BinLet)
  | 0, 0 => [[]]
  | 0, _ + 1 => []
  | len + 1, bCount =>
    (exactBWords len bCount).map (BinLet.a :: ·) ++
      match bCount with
      | 0 => []
      | c + 1 => (exactBWords len c).map (BinLet.b :: ·)

/-- Pool of `2 r`-bit blocks starting and ending in `b` with exactly `r` occurrences of `b`. -/
def tokenPool (r : ℕ) : List (List BinLet) :=
  (exactBWords (2 * r - 2) (r - 2)).map (fun w => BinLet.b :: (w ++ [BinLet.b]))

/-- Separator word `h = a^p z`. -/
def hWord (P : BinaryParams) : List BinLet :=
  List.replicate P.p BinLet.a ++ zWord (2 * P.r)

/-- Helper indexing words `x a^j` and `x a^j z` in `B₀`. -/
def b0Word (P : BinaryParams) : (List BinLet × ℕ) × Bool → List BinLet
  | ((x, j), false) => x ++ List.replicate j BinLet.a
  | ((x, j), true) => x ++ List.replicate j BinLet.a ++ zWord (2 * P.r)

/-- The `X \ {a}`-initial words of `B₀`. -/
def B0_xWords (P : BinaryParams) : Finset (List BinLet) :=
  (((X_set (2 * P.r)).erase [BinLet.a] ×ˢ Finset.range P.p) ×ˢ ({false, true} : Finset Bool)).image
    (b0Word P)

/-- Intermediate block code `B₀ = a^p (1 + z) + (X - a) [p]_a (1 + z) - z`. -/
def B0_set (P : BinaryParams) : Finset (List BinLet) :=
  (insert (List.replicate P.p BinLet.a) (insert (hWord P) (B0_xWords P))).erase (zWord (2 * P.r))

/-- Baseline finite maximal binary code `G = (B₀ \ {h}) ∪ h B₀`. -/
def G_set (P : BinaryParams) : Finset (List BinLet) :=
  (B0_set P).erase (hWord P) ∪ (B0_set P).image (hWord P ++ ·)

/-- Injective, disjoint assignment of vertex and edge blocks from `tokenPool P.r`. -/
structure TokenAssignment (P : BinaryParams) (n m : ℕ) where
  d : Fin n → List BinLet
  e : Fin m → List BinLet
  hd_pool : ∀ v, d v ∈ tokenPool P.r
  he_pool : ∀ i, e i ∈ tokenPool P.r
  hd_inj : Function.Injective d
  he_inj : Function.Injective e
  hde_disj : ∀ v i, d v ≠ e i

/-- Deleted base words `(1 + h) d_v` and `(1 + h) e_i a^j` (`0 ≤ j ≤ 2`). -/
def delWords (P : BinaryParams) {n m : ℕ}
    (d : Fin n → List BinLet) (e : Fin m → List BinLet) : Finset (List BinLet) :=
  (Finset.univ.biUnion fun v : Fin n => {d v, hWord P ++ d v}) ∪
    (Finset.univ.biUnion fun i : Fin m =>
      (Finset.range 3).biUnion fun j =>
        {e i ++ List.replicate j BinLet.a, hWord P ++ e i ++ List.replicate j BinLet.a})

/-- Added graph words `V_v`, `U_i`, `W_i`. -/
def addWords (P : BinaryParams) {n m : ℕ}
    (d : Fin n → List BinLet) (e : Fin m → List BinLet)
    (src dst : Fin m → Fin n) : Finset (List BinLet) :=
  (Finset.univ.image fun v : Fin n =>
      hWord P ++ zWord (2 * P.r) ++ List.replicate (P.p - 3) BinLet.a ++ d v) ∪
    (Finset.univ.image fun i : Fin m =>
      List.replicate (P.p - 3) BinLet.a ++ e i ++ List.replicate P.p BinLet.a ++ d (src i)) ∪
    (Finset.univ.image fun i : Fin m =>
      List.replicate (P.p - 2) BinLet.a ++ e i ++ List.replicate P.p BinLet.a ++ d (dst i))

/-- Binary input dictionary `D(G) = (G \ delWords) ∪ addWords`. -/
def D_bin (P : BinaryParams) {n m : ℕ}
    (d : Fin n → List BinLet) (e : Fin m → List BinLet)
    (src dst : Fin m → Fin n) : Finset (List BinLet) :=
  (G_set P \ delWords P d e) ∪ addWords P d e src dst

/-- Baseline left Reutenauer factor `P° = (1 + h) E_X`. -/
noncomputable def P0_series (P : BinaryParams) : WordSeries BinLet :=
  wsMul (wsAdd wsOne (wsSingle (hWord P) 1)) (wsChar (EX_set (2 * P.r) : Set (List BinLet)))

/-- Baseline right Reutenauer factor `Q° = [p]_a (1 + z)`. -/
noncomputable def Q0_series (P : BinaryParams) : WordSeries BinLet :=
  wsMul (fun w => ∑ j ∈ Finset.range P.p, wsSingle (List.replicate j BinLet.a) 1 w)
    (wsAdd wsOne (wsSingle (zWord (2 * P.r)) 1))

end BinaryAlphabetAndConstructions

section HeadlineStatements

/-- **Lemma 1 (marker uniqueness)**: in any code containing `u^n` and `v^m`, no two codewords
`u^i h v^j` share the same residue pair `(i mod n, j mod m)`. -/
theorem lemma_1_fiber_marker_unique
    {A : Type*} {C : Set (List A)} (hC : IsCode C)
    {u v h : A} (hhu : h ≠ u) (hhv : h ≠ v)
    {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hun : List.replicate n u ∈ C) (hvm : List.replicate m v ∈ C)
    {i₁ j₁ i₂ j₂ : ℕ}
    (hw₁ : List.replicate i₁ u ++ [h] ++ List.replicate j₁ v ∈ C)
    (hw₂ : List.replicate i₂ u ++ [h] ++ List.replicate j₂ v ∈ C)
    (hi : i₁ % n = i₂ % n) (hj : j₁ % m = j₂ % m) :
    i₁ = i₂ ∧ j₁ = j₂ := by
  sorry

/-- **Lemma 1 (marker bivariate congruence)**: for any finite maximal code `C` containing `u^n, v^m`
with normalized integer factorization `C - 1 = P (A - 1) Q`,
`Q_u(u) F(u, v) P_v(v) ≡ [n]_u [m]_v (mod u^n - 1, v^m - 1)`. -/
theorem lemma_1_fiber_marker_poly
    {A : Type*} [Fintype A] [DecidableEq A] {C : Set (List A)}
    (hC : IsMaximalCode C) (hCfin : C.Finite)
    {P Q : WordSeries A} (hfac : IsFactorization C P Q)
    {u v h : A} (hhu : h ≠ u) (hhv : h ≠ v)
    {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hun : List.replicate n u ∈ C) (hvm : List.replicate m v ∈ C) :
    ∃ A_poly B_poly : Polynomial (Polynomial ℤ),
      Polynomial.C (wsEvalUnivariate u hfac.2.1) *
          fiberBivariate (markerFiberSet C hCfin u v h n m hn hm) *
          Polynomial.map Polynomial.C (wsEvalUnivariate v hfac.1) -
        Polynomial.C (geomPoly n) * Polynomial.map Polynomial.C (geomPoly m) =
      Polynomial.C (Polynomial.X ^ n - 1) * A_poly + (Polynomial.X ^ m - 1) * B_poly := by
  sorry

/-- **Lemma 1 (marker-free uniqueness)**: in any code containing `u^n` and `v^m` (`u ≠ v`),
no two mixed codewords `u^i v^j` (`i, j > 0`) share the same residue pair `(i mod n, j mod m)`. -/
theorem lemma_1_fiber_nomarker_unique
    {A : Type*} {C : Set (List A)} (hC : IsCode C)
    {u v : A} (huv : u ≠ v)
    {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hun : List.replicate n u ∈ C) (hvm : List.replicate m v ∈ C)
    {i₁ j₁ i₂ j₂ : ℕ} (hi₁ : 0 < i₁) (hj₁ : 0 < j₁) (hi₂ : 0 < i₂) (hj₂ : 0 < j₂)
    (hw₁ : List.replicate i₁ u ++ List.replicate j₁ v ∈ C)
    (hw₂ : List.replicate i₂ u ++ List.replicate j₂ v ∈ C)
    (hi : i₁ % n = i₂ % n) (hj : j₁ % m = j₂ % m) :
    i₁ = i₂ ∧ j₁ = j₂ := by
  sorry

/-- **Lemma 1 (marker-free bivariate congruence)**: for any finite maximal code `C` containing
`u^n, v^m` (`u ≠ v`) with normalized integer factorization `C - 1 = P (A - 1) Q`, the marker-free
fiber polynomial (including `(0, 0)`) satisfies
`Q_u(u) F(u, v) P_v(v) ≡ [n]_u [m]_v (mod u^n - 1, v^m - 1)`. -/
theorem lemma_1_fiber_nomarker_poly
    {A : Type*} [Fintype A] [DecidableEq A] {C : Set (List A)}
    (hC : IsMaximalCode C) (hCfin : C.Finite)
    {P Q : WordSeries A} (hfac : IsFactorization C P Q)
    {u v : A} (huv : u ≠ v)
    {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hun : List.replicate n u ∈ C) (hvm : List.replicate m v ∈ C) :
    ∃ A_poly B_poly : Polynomial (Polynomial ℤ),
      Polynomial.C (wsEvalUnivariate u hfac.2.1) *
          fiberBivariate (nomarkerFiberSet C hCfin u v n m hn hm) *
          Polynomial.map Polynomial.C (wsEvalUnivariate v hfac.1) -
        Polynomial.C (geomPoly n) * Polynomial.map Polynomial.C (geomPoly m) =
      Polynomial.C (Polynomial.X ^ n - 1) * A_poly + (Polynomial.X ^ m - 1) * B_poly := by
  sorry

/-- **Pin orientation (`eq:pins`)**: the four words `p^2, q^2, pq, p^2 q` force `P_p = 1 + p`,
`Q_p = 1`, `P_q = 1`, `Q_q = 1 + q`. -/
theorem pins_orientation
    {A : Type*} [Fintype A] [DecidableEq A] {C : Set (List A)}
    (hC : IsMaximalCode C) (hCfin : C.Finite)
    {P Q : WordSeries A} (hfac : IsFactorization C P Q)
    {p q : A} (hpq : p ≠ q)
    (hpp : [p, p] ∈ C) (hqq : [q, q] ∈ C) (hpq_mem : [p, q] ∈ C) (hppq : [p, p, q] ∈ C) :
    wsEvalUnivariate p hfac.1 = 1 + Polynomial.X ∧
    wsEvalUnivariate p hfac.2.1 = 1 ∧
    wsEvalUnivariate q hfac.1 = 1 ∧
    wsEvalUnivariate q hfac.2.1 = 1 + Polynomial.X := by
  sorry

/-- **Theorem 1 (unbounded ordinary NP-hardness)**: variable-alphabet ordinary finite maximal
code inclusion is unconditionally NP-hard. -/
theorem theorem_1_unbounded_ordinary_hard :
    NPHard VarAlphaFMCInclusion := by
  sorry

/-- **Theorem 1 (unbounded positive NP-hardness)**: variable-alphabet positive finite maximal
code inclusion is unconditionally NP-hard. -/
theorem theorem_1_unbounded_positive_hard :
    NPHard VarAlphaPosFMCInclusion := by
  sorry

/-- **Theorem 1 (length-30 input restriction)**: both variable-alphabet inclusion languages remain
unconditionally NP-hard when restricted to valid codes with all words of length `≤ 30`. -/
theorem theorem_1_hardness_with_input_bound :
    NPHard (VarAlphaFMCInclusion ∩ AdmissibleInput30) ∧
    NPHard (VarAlphaPosFMCInclusion ∩ AdmissibleInput30) := by
  sorry

/-- **Theorem 1 (fixed output-length cap `L ≥ 61`, ordinary)**: `VarAlphaFMCInclusionCap L`
is unconditionally NP-complete. -/
theorem theorem_1_fixed_cap_ordinary_np_complete (L : ℕ) (hL : 61 ≤ L) :
    NPComplete (VarAlphaFMCInclusionCap L) := by
  sorry

/-- **Theorem 1 (fixed output-length cap `L ≥ 61`, positive)**: `VarAlphaPosFMCInclusionCap L`
is unconditionally NP-complete. -/
theorem theorem_1_fixed_cap_positive_np_complete (L : ℕ) (hL : 61 ≤ L) :
    NPComplete (VarAlphaPosFMCInclusionCap L) := by
  sorry

/-- **Theorem 1 (simultaneous polynomial-time reduction, quartic length-61 positive witness, and
superalphabet exclusion)**: there exists a polynomial-time computable function `f` reducing
`NAE3SATLanguage` simultaneously to all four variable-alphabet inclusion languages, mapping every
`Φ : NAE3SATInst` to a valid code over alphabet size `20 N + 9 M + 2` of word length `≤ 30`,
admitting a positive finite maximal completion of word length `≤ 61` and cardinality
`≤ 20,000,000 * (N + M + 1)^4` when `Φ` is satisfiable, and admitting no finite maximal completion
over any finite superalphabet when `Φ` is unsatisfiable. -/
theorem theorem_1_unbounded_reduction :
    ∃ f : List Bool → List Bool,
      IsPolyTimeFn f ∧
      (∀ x : List Bool,
        (x ∈ NAE3SATLanguage ↔ f x ∈ VarAlphaFMCInclusion) ∧
        (x ∈ NAE3SATLanguage ↔ f x ∈ VarAlphaPosFMCInclusion) ∧
        (∀ L : ℕ, 61 ≤ L →
          (x ∈ NAE3SATLanguage ↔ f x ∈ VarAlphaFMCInclusionCap L) ∧
          (x ∈ NAE3SATLanguage ↔ f x ∈ VarAlphaPosFMCInclusionCap L))) ∧
      (∀ Φ : NAE3SATInst,
        let A_size := 20 * Φ.numVars + 9 * Φ.clauses.length + 2
        ∃ D_list : List (List ℕ),
          f (encodeNAE3SAT Φ) = encodeVarCodeInst A_size D_list ∧
          (∀ w ∈ D_list, ∀ a ∈ w, a < A_size) ∧
          let D := natWordListToFinSet A_size D_list
          IsCode D ∧
          (∀ w ∈ D, w.length ≤ 30) ∧
          (Φ.Satisfiable →
            ∃ (C P Q : Finset (List (Fin A_size))),
              IsMaximalCode (C : Set (List (Fin A_size))) ∧
              [] ∈ P ∧ [] ∈ Q ∧
              wsSub (wsChar (C : Set (List (Fin A_size)))) wsOne =
                wsMul (wsMul (wsChar (P : Set (List (Fin A_size))))
                  (wsSub (wsAlpha (Fin A_size)) wsOne))
                  (wsChar (Q : Set (List (Fin A_size)))) ∧
              D ⊆ (C : Set _) ∧
              (∀ w ∈ C, w.length ≤ 61) ∧
              C.card ≤ 20000000 * (Φ.numVars + Φ.clauses.length + 1) ^ 4) ∧
          (¬ Φ.Satisfiable →
            ∀ {A' : Type} [Fintype A'] (ι : Fin A_size → A'),
              Function.Injective ι →
              ¬ ∃ C' : Set (List A'), C'.Finite ∧ IsMaximalCode C' ∧ List.map ι '' D ⊆ C')) := by
  sorry

/-- **Lemma 2 (`lem:lock`) and forced degrees (`eq:degrees`)**: for any length-`≤ 2p + 3k - 1`
finite maximal completion `C` of `D_bin` with normalized integer factorization
`C - 1 = PF * (a + b - 1) * QF`, one has `deg PF = p + 2k - 1`, `deg QF = p + k - 1`, and on
every binary word `w` with fewer than `r` occurrences of `b`, both factor coefficients and code
membership agree with the baseline `(P°, Q°, G)`. -/
theorem lemma_2_binary_locking {P : BinaryParams} {n m : ℕ}
    {assign : TokenAssignment P n m} {src dst : Fin m → Fin n}
    {C : Set (List BinLet)}
    (hD_sub : (D_bin P assign.d assign.e src dst : Set (List BinLet)) ⊆ C)
    (hC_len : ∀ w ∈ C, w.length ≤ 2 * P.p + 3 * (2 * P.r) - 1)
    {PF QF : WordSeries BinLet} (hfac : IsFactorization C PF QF) :
    wsDeg PF = P.p + 2 * (2 * P.r) - 1 ∧
    wsDeg QF = P.p + (2 * P.r) - 1 ∧
    ∀ w : List BinLet, w.count BinLet.b < P.r →
      PF w = P0_series P w ∧ QF w = Q0_series P w ∧ (w ∈ C ↔ w ∈ G_set P) := by
  sorry

/-- **Theorem 2 (binary same-length ordinary NP-completeness)**: `BinaryFMCInclusionSameLen` is
unconditionally NP-complete. -/
theorem theorem_2_binary_samelen_ordinary_np_complete :
    NPComplete BinaryFMCInclusionSameLen := by
  sorry

/-- **Theorem 2 (binary same-length positive NP-completeness)**: `BinaryPosFMCInclusionSameLen` is
unconditionally NP-complete. -/
theorem theorem_2_binary_samelen_positive_np_complete :
    NPComplete BinaryPosFMCInclusionSameLen := by
  sorry

/-- **Theorem 2 (binary explicit-cap ordinary NP-completeness)**: `BinaryFMCInclusionCap` is
unconditionally NP-complete. -/
theorem theorem_2_binary_cap_ordinary_np_complete :
    NPComplete BinaryFMCInclusionCap := by
  sorry

/-- **Theorem 2 (binary explicit-cap positive NP-completeness)**: `BinaryPosFMCInclusionCap` is
unconditionally NP-complete. -/
theorem theorem_2_binary_cap_positive_np_complete :
    NPComplete BinaryPosFMCInclusionCap := by
  sorry

/-- **Theorem 2 (distinct-codeword logarithmic guard regressions)**: a duplicate-singleton input
`[[a], [a]]` has distinct-word cardinality `|D| = 1` (violating `2^1 ≤ 1^15`) and is excluded from
all four binary inclusion languages. -/
theorem theorem_2_binary_guards :
    encodeBinDict [[BinLet.a], [BinLet.a]] ∉ BinaryFMCInclusionSameLen ∧
    encodeBinDict [[BinLet.a], [BinLet.a]] ∉ BinaryPosFMCInclusionSameLen ∧
    encodePair (encodeBinDict [[BinLet.a], [BinLet.a]]) (natToBits 1) ∉ BinaryFMCInclusionCap ∧
    encodePair (encodeBinDict [[BinLet.a], [BinLet.a]]) (natToBits 1) ∉ BinaryPosFMCInclusionCap := by
  sorry

/-- **Unconditional source NP-completeness (NAE-3SAT)**: `NAE3SATLanguage` is unconditionally
NP-complete under the `FinTM2` Cook–Levin verifier model. -/
theorem nae3sat_npComplete :
    NPComplete NAE3SATLanguage := by
  sorry

/-- **Unconditional source NP-completeness (Graph 3-Colorability)**: `Graph3ColorableLanguage` is
unconditionally NP-complete under the `FinTM2` Cook–Levin verifier model. -/
theorem graph3Colorable_npComplete :
    NPComplete Graph3ColorableLanguage := by
  sorry

end HeadlineStatements

end ComplexityFMCInclusionPalomar
