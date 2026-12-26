module

public import ComplexityFMCInclusion

@[expose] public section

set_option autoImplicit false

/-!
# Solution for `complexity_of_finite_maximal_code_inclusion`

Defines the exact vocabulary of `Challenge.lean` (byte-identical) and proves
all 19 headline declarations listed in `comparator.json` directly from the
ported `ComplexityFMCInclusion` library, with zero `sorry` and only the standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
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

section BridgeToLibrary

private theorem wsChar_eq {A : Type*} (L : Set (List A)) :
    wsChar L = BoundedCodeFactors.wsChar L := by
  funext w
  classical
  simp only [wsChar, BoundedCodeFactors.wsChar]

private theorem wsOne_eq {A : Type*} :
    (wsOne : WordSeries A) = BoundedCodeFactors.wsOne := rfl

private theorem wsAlpha_eq (A : Type*) :
    wsAlpha A = BoundedCodeFactors.wsAlpha A := rfl

private theorem wsSub_eq {A : Type*} (F G : WordSeries A) :
    wsSub F G = BoundedCodeFactors.wsSub F G := rfl

private theorem wsMul_eq {A : Type*} (F G : WordSeries A) :
    wsMul F G = BoundedCodeFactors.wsMul F G := rfl

private theorem wsDeg_eq_fpsDeg {A : Type*} (F : WordSeries A) :
    wsDeg F = ReutenauerFactorization.FPS.deg (⟨F⟩ : ReutenauerFactorization.FPS A ℤ) := by
  classical
  unfold wsDeg ReutenauerFactorization.FPS.deg
  have hiff : IsPoly F ↔ (⟨F⟩ : ReutenauerFactorization.FPS A ℤ).IsPoly := Iff.rfl
  by_cases h : IsPoly F
  · rw [dite_eq_left h, dite_eq_left (hiff.mp h)]
    congr 1
  · rw [dite_eq_right h, dite_eq_right (mt hiff.mpr h)]

private theorem wsEvalUnivariate_eq {A : Type*} (a : A) {F : WordSeries A} (hF : IsPoly F) :
    wsEvalUnivariate a hF = ReutenauerFactorization.wsEvalUnivariate a hF := by
  unfold wsEvalUnivariate ReutenauerFactorization.wsEvalUnivariate
  rw [wsDeg_eq_fpsDeg]

private theorem geomPoly_eq (n : ℕ) :
    geomPoly n = ComplexityFMCInclusion.geomPoly n := rfl

private theorem markerFiberSet_eq {A : Type*} (C : Set (List A)) (hCfin : C.Finite)
    (u v h : A) (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) :
    markerFiberSet C hCfin u v h n m hn hm =
      ComplexityFMCInclusion.markerFiberSet C hCfin u v h n m hn hm := by
  classical
  ext ⟨r, s⟩
  unfold markerFiberSet ComplexityFMCInclusion.markerFiberSet
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_range]

private theorem nomarkerFiberSet_eq {A : Type*} (C : Set (List A)) (hCfin : C.Finite)
    (u v : A) (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) :
    nomarkerFiberSet C hCfin u v n m hn hm =
      ComplexityFMCInclusion.nomarkerFiberSet C hCfin u v n m hn hm := by
  classical
  ext ⟨r, s⟩
  unfold nomarkerFiberSet ComplexityFMCInclusion.nomarkerFiberSet
  simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
    Finset.mem_range]

private theorem fiberBivariate_eq {n m : ℕ} (F_set : Finset (Fin n × Fin m)) :
    fiberBivariate F_set = ComplexityFMCInclusion.fiberBivariate F_set := rfl

private theorem isFactorization_to_lib {A : Type*} {C : Set (List A)} {P Q : WordSeries A}
    (hfac : IsFactorization C P Q) :
    (BoundedCodeFactors.wsSupport P).Finite ∧
    (BoundedCodeFactors.wsSupport Q).Finite ∧
    P [] = 1 ∧ Q [] = 1 ∧
    BoundedCodeFactors.wsSub (BoundedCodeFactors.wsChar C) BoundedCodeFactors.wsOne =
      BoundedCodeFactors.wsMul P
        (BoundedCodeFactors.wsMul (BoundedCodeFactors.wsSub (BoundedCodeFactors.wsAlpha A)
          BoundedCodeFactors.wsOne) Q) := by
  rcases hfac with ⟨hP, hQ, hP0, hQ0, heq⟩
  refine ⟨hP, hQ, hP0, hQ0, ?_⟩
  rw [← wsChar_eq, ← wsOne_eq, ← wsAlpha_eq, ← wsSub_eq, ← wsSub_eq, ← wsMul_eq, ← wsMul_eq]
  rw [heq]
  exact BoundedCodeFactors.wsMul_assoc P (wsSub (wsAlpha A) wsOne) Q

private theorem isPolyTimeFn_iff (f : List Bool → List Bool) :
    IsPolyTimeFn f ↔ ComplexityFMCInclusion.IsPolyTimeFn f := by
  constructor
  · rintro ⟨⟨tm, stkFin, inE, outE, time, outputs⟩⟩
    exact ⟨⟨tm, stkFin, inE, outE, time, outputs⟩⟩
  · rintro ⟨⟨tm, stkFin, inE, outE, time, outputs⟩⟩
    exact ⟨⟨tm, stkFin, inE, outE, time, outputs⟩⟩

private theorem polyManyOneReducible_iff (L₁ L₂ : Set (List Bool)) :
    PolyManyOneReducible L₁ L₂ ↔ ComplexityFMCInclusion.PolyManyOneReducible L₁ L₂ := by
  constructor
  · rintro ⟨f, hf, hiff⟩
    exact ⟨f, (isPolyTimeFn_iff f).mp hf, hiff⟩
  · rintro ⟨f, hf, hiff⟩
    exact ⟨f, (isPolyTimeFn_iff f).mpr hf, hiff⟩

private theorem encodePair_eq (x y : List Bool) :
    encodePair x y = ComplexityFMCInclusion.encodePair x y := rfl

private theorem inNP_iff (L : Set (List Bool)) :
    InNP L ↔ ComplexityFMCInclusion.InNP L := by
  constructor
  · rintro ⟨V, p, hV, hL⟩
    exact ⟨V, p, (isPolyTimeFn_iff _).mp hV, hL⟩
  · rintro ⟨V, p, hV, hL⟩
    exact ⟨V, p, (isPolyTimeFn_iff _).mpr hV, hL⟩

private theorem npHard_iff (L : Set (List Bool)) :
    NPHard L ↔ ComplexityFMCInclusion.NPHard L := by
  constructor
  · intro h L' hL'
    exact (polyManyOneReducible_iff L' L).mp (h L' ((inNP_iff L').mpr hL'))
  · intro h L' hL'
    exact (polyManyOneReducible_iff L' L).mpr (h L' ((inNP_iff L').mp hL'))

private theorem npComplete_iff (L : Set (List Bool)) :
    NPComplete L ↔ ComplexityFMCInclusion.NPComplete L :=
  and_congr (inNP_iff L) (npHard_iff L)

private theorem natToBits_eq (n : ℕ) :
    natToBits n = ComplexityFMCInclusion.natToBits n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => simp [natToBits, ComplexityFMCInclusion.natToBits]
    | succ k =>
      unfold natToBits ComplexityFMCInclusion.natToBits
      rw [ih ((k + 1) / 2) (Nat.div_lt_self (Nat.succ_pos k) (by omega))]

private theorem encodeList_eq (L : List (List Bool)) :
    encodeList L = ComplexityFMCInclusion.encodeList L := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    unfold encodeList ComplexityFMCInclusion.encodeList
    rw [ih]; rfl

private theorem encodeNatWord_eq (w : List ℕ) :
    encodeNatWord w = ComplexityFMCInclusion.encodeNatWord w := by
  unfold encodeNatWord ComplexityFMCInclusion.encodeNatWord
  rw [encodeList_eq]
  congr 1
  exact List.map_congr_left fun a _ => natToBits_eq a

private theorem encodeVarCodeInst_eq (A_size : ℕ) (D : List (List ℕ)) :
    encodeVarCodeInst A_size D = ComplexityFMCInclusion.encodeVarCodeInst A_size D := by
  unfold encodeVarCodeInst ComplexityFMCInclusion.encodeVarCodeInst
  rw [encodePair_eq, encodeList_eq]
  congr 2
  exact List.map_congr_left fun w _ => encodeNatWord_eq w

private def toLibNAE (Φ : NAE3SATInst) : ComplexityFMCInclusion.NAE3SATInst :=
  ⟨Φ.numVars, Φ.clauses⟩

private def ofLibNAE (Φ : ComplexityFMCInclusion.NAE3SATInst) : NAE3SATInst :=
  ⟨Φ.numVars, Φ.clauses⟩

private theorem nae_satisfiable_iff (Φ : NAE3SATInst) :
    Φ.Satisfiable ↔ (toLibNAE Φ).Satisfiable := Iff.rfl

private theorem encodeNAE3SAT_eq (Φ : NAE3SATInst) :
    encodeNAE3SAT Φ = ComplexityFMCInclusion.encodeNAE3SAT (toLibNAE Φ) := by
  unfold encodeNAE3SAT ComplexityFMCInclusion.encodeNAE3SAT toLibNAE
  rw [encodePair_eq, encodeList_eq]
  congr 2
  refine List.map_congr_left fun cl _ => ?_
  unfold encodeNAEClauseBits ComplexityFMCInclusion.encodeNAEClauseBits
    encodeNAELitBits ComplexityFMCInclusion.encodeNAELitBits
  simp only [encodePair_eq, natToBits_eq]

private theorem nae3satLanguage_eq :
    NAE3SATLanguage = ComplexityFMCInclusion.NAE3SATLanguage := by
  ext x
  constructor
  · rintro ⟨Φ, rfl, hsat⟩
    exact ⟨toLibNAE Φ, encodeNAE3SAT_eq Φ, (nae_satisfiable_iff Φ).mp hsat⟩
  · rintro ⟨Φ, rfl, hsat⟩
    exact ⟨ofLibNAE Φ, (encodeNAE3SAT_eq (ofLibNAE Φ)).symm, hsat⟩

private def toLibGraph (G : GraphInst) : ComplexityFMCInclusion.GraphInst :=
  ⟨G.numVerts, G.edges, G.edges_nodup, G.edges_wf⟩

private def ofLibGraph (G : ComplexityFMCInclusion.GraphInst) : GraphInst :=
  ⟨G.numVerts, G.edges, G.edges_nodup, G.edges_wf⟩

private theorem graph_toSimpleGraph_eq (G : GraphInst) :
    G.toSimpleGraph = (toLibGraph G).toSimpleGraph := by
  ext u v; rfl

private theorem encodeGraph_eq (G : GraphInst) :
    encodeGraph G = ComplexityFMCInclusion.encodeGraph (toLibGraph G) := by
  unfold encodeGraph ComplexityFMCInclusion.encodeGraph toLibGraph
  rw [encodePair_eq, encodeList_eq]
  congr 2
  refine List.map_congr_left fun e _ => ?_
  simp only [encodePair_eq, natToBits_eq]

private theorem graph3ColorableLanguage_eq :
    Graph3ColorableLanguage = ComplexityFMCInclusion.Graph3ColorableLanguage := by
  ext x
  constructor
  · rintro ⟨G, rfl, hcol⟩
    refine ⟨toLibGraph G, encodeGraph_eq G, ?_⟩
    rwa [← graph_toSimpleGraph_eq]
  · rintro ⟨G, rfl, hcol⟩
    refine ⟨ofLibGraph G, (encodeGraph_eq (ofLibGraph G)).symm, ?_⟩
    rwa [graph_toSimpleGraph_eq]

private theorem fps_pos_fac_iff {A : Type*} (C : Set (List A)) (P Q : Finset (List A)) :
    wsSub (wsChar C) wsOne =
      wsMul (wsMul (wsChar (P : Set (List A))) (wsSub (wsAlpha A) wsOne))
        (wsChar (Q : Set (List A))) ↔
    (ReutenauerFactorization.FPS.char C : ReutenauerFactorization.FPS A ℤ) - 1 =
      (ReutenauerFactorization.FPS.char (P : Set (List A)) : ReutenauerFactorization.FPS A ℤ) *
        (ReutenauerFactorization.FPS.alpha A - 1) *
        ReutenauerFactorization.FPS.char (Q : Set (List A)) := by
  constructor
  · intro h
    refine ReutenauerFactorization.FPS.ext (funext fun w => ?_)
    have hw := congrFun h w
    simpa only [wsSub, wsChar, wsOne, wsMul, wsAlpha,
      ReutenauerFactorization.sub_coeff, ReutenauerFactorization.FPS.char_coeff,
      ReutenauerFactorization.one_coeff, ReutenauerFactorization.mul_coeff,
      ReutenauerFactorization.FPS.alpha_coeff] using hw
  · intro h
    funext w
    have hw := congrArg (fun F : ReutenauerFactorization.FPS A ℤ => F.coeff w) h
    simpa only [wsSub, wsChar, wsOne, wsMul, wsAlpha,
      ReutenauerFactorization.sub_coeff, ReutenauerFactorization.FPS.char_coeff,
      ReutenauerFactorization.one_coeff, ReutenauerFactorization.mul_coeff,
      ReutenauerFactorization.FPS.alpha_coeff] using hw

private theorem hasFMCCompletion_iff (A_size : ℕ) (D : Set (List (Fin A_size))) :
    HasFMCCompletion A_size D ↔ ComplexityFMCInclusion.HasFMCCompletion A_size D := Iff.rfl

private theorem hasPosFMCCompletion_iff (A_size : ℕ) (D : Set (List (Fin A_size))) :
    HasPosFMCCompletion A_size D ↔ ComplexityFMCInclusion.HasPosFMCCompletion A_size D := by
  unfold HasPosFMCCompletion ComplexityFMCInclusion.HasPosFMCCompletion
  refine exists_congr fun C => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => exists_congr fun P => exists_congr fun Q =>
      and_congr_right fun _ => and_congr_right fun _ => fps_pos_fac_iff C P Q

private theorem hasFMCCompletionCap_iff (L A_size : ℕ) (D : Set (List (Fin A_size))) :
    HasFMCCompletionCap L A_size D ↔ ComplexityFMCInclusion.HasFMCCompletionCap L A_size D := Iff.rfl

private theorem hasPosFMCCompletionCap_iff (L A_size : ℕ) (D : Set (List (Fin A_size))) :
    HasPosFMCCompletionCap L A_size D ↔ ComplexityFMCInclusion.HasPosFMCCompletionCap L A_size D := by
  unfold HasPosFMCCompletionCap ComplexityFMCInclusion.HasPosFMCCompletionCap
  refine exists_congr fun C => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => exists_congr fun P => exists_congr fun Q =>
      and_congr_right fun _ => and_congr_right fun _ => fps_pos_fac_iff C P Q

private theorem varAlphaFMCInclusion_eq :
    VarAlphaFMCInclusion = ComplexityFMCInclusion.VarAlphaFMCInclusion := by
  ext x
  unfold VarAlphaFMCInclusion ComplexityFMCInclusion.VarAlphaFMCInclusion
  simp only [Set.mem_ofPred_eq, encodeVarCodeInst_eq, hasFMCCompletion_iff]
  rfl

private theorem varAlphaPosFMCInclusion_eq :
    VarAlphaPosFMCInclusion = ComplexityFMCInclusion.VarAlphaPosFMCInclusion := by
  ext x
  unfold VarAlphaPosFMCInclusion ComplexityFMCInclusion.VarAlphaPosFMCInclusion
  simp only [Set.mem_ofPred_eq, encodeVarCodeInst_eq, hasPosFMCCompletion_iff]
  rfl

private theorem varAlphaFMCInclusionCap_eq (L : ℕ) :
    VarAlphaFMCInclusionCap L = ComplexityFMCInclusion.VarAlphaFMCInclusionCap L := by
  ext x
  unfold VarAlphaFMCInclusionCap ComplexityFMCInclusion.VarAlphaFMCInclusionCap
  simp only [Set.mem_ofPred_eq, encodeVarCodeInst_eq, hasFMCCompletionCap_iff]
  rfl

private theorem varAlphaPosFMCInclusionCap_eq (L : ℕ) :
    VarAlphaPosFMCInclusionCap L = ComplexityFMCInclusion.VarAlphaPosFMCInclusionCap L := by
  ext x
  unfold VarAlphaPosFMCInclusionCap ComplexityFMCInclusion.VarAlphaPosFMCInclusionCap
  simp only [Set.mem_ofPred_eq, encodeVarCodeInst_eq, hasPosFMCCompletionCap_iff]
  rfl

private def binLetToAB : BinLet → BinaryNonfreeFactorization.AB
  | .a => .a
  | .b => .b

private def abToBinLet : BinaryNonfreeFactorization.AB → BinLet
  | .a => .a
  | .b => .b

private theorem abToBinLet_binLetToAB (x : BinLet) : abToBinLet (binLetToAB x) = x := by
  cases x <;> rfl

private theorem binLetToAB_abToBinLet (x : BinaryNonfreeFactorization.AB) :
    binLetToAB (abToBinLet x) = x := by
  cases x <;> rfl

private def wordToAB (w : List BinLet) : List BinaryNonfreeFactorization.AB :=
  w.map binLetToAB

private def wordFromAB (w : List BinaryNonfreeFactorization.AB) : List BinLet :=
  w.map abToBinLet

private theorem wordFromAB_wordToAB (w : List BinLet) : wordFromAB (wordToAB w) = w := by
  induction w with
  | nil => rfl
  | cons x xs ih => cases x <;> (simp [wordFromAB, wordToAB, binLetToAB, abToBinLet] at ih ⊢; exact ih)

private theorem wordToAB_wordFromAB (w : List BinaryNonfreeFactorization.AB) :
    wordToAB (wordFromAB w) = w := by
  induction w with
  | nil => rfl
  | cons x xs ih => cases x <;> (simp [wordFromAB, wordToAB, binLetToAB, abToBinLet] at ih ⊢; exact ih)

private theorem wordToAB_inj : Function.Injective wordToAB :=
  Function.LeftInverse.injective wordFromAB_wordToAB

private theorem wordFromAB_inj : Function.Injective wordFromAB :=
  Function.LeftInverse.injective wordToAB_wordFromAB

private theorem binLetToBool_eq (x : BinLet) :
    binLetToBool x = ComplexityFMCInclusion.abToBool (binLetToAB x) := by
  cases x <;> rfl

private theorem binLetToFin2_eq (x : BinLet) :
    binLetToFin2 x = ComplexityFMCInclusion.abToFin2 (binLetToAB x) := by
  cases x <;> rfl

private theorem encodeBinWord_eq (w : List BinLet) :
    encodeBinWord w = ComplexityFMCInclusion.encodeBinWord (wordToAB w) := by
  unfold encodeBinWord ComplexityFMCInclusion.encodeBinWord wordToAB
  rw [List.map_map]
  exact List.map_congr_left fun x _ => binLetToBool_eq x

private theorem encodeBinDict_eq (D : List (List BinLet)) :
    encodeBinDict D = ComplexityFMCInclusion.encodeBinDict (D.map wordToAB) := by
  unfold encodeBinDict ComplexityFMCInclusion.encodeBinDict
  rw [encodeList_eq, List.map_map]
  congr 1
  exact List.map_congr_left fun w _ => encodeBinWord_eq w

private theorem maxLen_eq (D : List (List BinLet)) :
    maxLen D = ComplexityFMCInclusion.maxLen (D.map wordToAB) := by
  unfold maxLen ComplexityFMCInclusion.maxLen
  rw [List.map_map]
  congr 1
  exact List.map_congr_left fun w _ => (List.length_map (f := binLetToAB)).symm

private theorem binListToFin2Set_eq (D : List (List BinLet)) :
    binListToFin2Set D = ComplexityFMCInclusion.binListToFin2Set (D.map wordToAB) := by
  ext w
  unfold binListToFin2Set ComplexityFMCInclusion.binListToFin2Set
  simp only [Set.mem_ofPred_eq, List.mem_map]
  constructor
  · rintro ⟨d, hd, rfl⟩
    refine ⟨wordToAB d, ⟨d, hd, rfl⟩, ?_⟩
    unfold wordToAB
    rw [List.map_map]
    exact List.map_congr_left fun x _ => (binLetToFin2_eq x).symm
  · rintro ⟨d', ⟨d, hd, rfl⟩, rfl⟩
    refine ⟨d, hd, ?_⟩
    unfold wordToAB
    rw [List.map_map]
    exact List.map_congr_left fun x _ => binLetToFin2_eq x

private theorem isCode_binDict_iff (D : List (List BinLet)) :
    IsCode ({w | w ∈ D} : Set (List BinLet)) ↔
      BinaryNonfreeFactorization.IsCode ({w | w ∈ D.map wordToAB} : Set (List BinaryNonfreeFactorization.AB)) := by
  constructor
  · rintro ⟨hne, huniq⟩
    refine ⟨?_, ?_⟩
    · intro x hx
      simp only [Set.mem_ofPred_eq, List.mem_map] at hx
      rcases hx with ⟨w, hw, rfl⟩
      intro h0
      exact hne w hw (by simpa [wordToAB] using h0)
    · intro ws₁ ws₂ h1 h2 hflat
      have h1' : ∀ x ∈ ws₁.map wordFromAB, x ∈ ({w | w ∈ D} : Set (List BinLet)) := by
        intro x hx
        rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
        rcases List.mem_map.mp (h1 y hy) with ⟨w, hw, rfl⟩
        simpa [wordFromAB_wordToAB] using hw
      have h2' : ∀ x ∈ ws₂.map wordFromAB, x ∈ ({w | w ∈ D} : Set (List BinLet)) := by
        intro x hx
        rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
        rcases List.mem_map.mp (h2 y hy) with ⟨w, hw, rfl⟩
        simpa [wordFromAB_wordToAB] using hw
      have hflat' : (ws₁.map wordFromAB).flatten = (ws₂.map wordFromAB).flatten := by
        have hfl : ∀ ws : List (List BinaryNonfreeFactorization.AB),
            (ws.map wordFromAB).flatten = wordFromAB ws.flatten := by
          intro ws; induction ws with
          | nil => rfl
          | cons a as ih => simp [wordFromAB, ih]
        rw [hfl, hfl, hflat]
      have heq := huniq _ _ h1' h2' hflat'
      exact List.map_injective_iff.mpr wordFromAB_inj heq
  · rintro ⟨hne, huniq⟩
    refine ⟨?_, ?_⟩
    · intro x hx h0
      exact hne (wordToAB x) (List.mem_map.mpr ⟨x, hx, rfl⟩) (by simp [wordToAB, h0])
    · intro ws₁ ws₂ h1 h2 hflat
      have h1' : ∀ x ∈ ws₁.map wordToAB, x ∈ ({w | w ∈ D.map wordToAB} : Set (List BinaryNonfreeFactorization.AB)) := by
        intro x hx
        rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
        exact List.mem_map.mpr ⟨y, h1 y hy, rfl⟩
      have h2' : ∀ x ∈ ws₂.map wordToAB, x ∈ ({w | w ∈ D.map wordToAB} : Set (List BinaryNonfreeFactorization.AB)) := by
        intro x hx
        rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
        exact List.mem_map.mpr ⟨y, h2 y hy, rfl⟩
      have hflat' : (ws₁.map wordToAB).flatten = (ws₂.map wordToAB).flatten := by
        have hfl : ∀ ws : List (List BinLet),
            (ws.map wordToAB).flatten = wordToAB ws.flatten := by
          intro ws; induction ws with
          | nil => rfl
          | cons a as ih => simp [wordToAB, ih]
        rw [hfl, hfl, hflat]
      exact List.map_injective_iff.mpr wordToAB_inj (huniq _ _ h1' h2' hflat')

private theorem toFinset_card_map_wordToAB (D : List (List BinLet)) :
    (D.map wordToAB).toFinset.card = D.toFinset.card := by
  rw [List.toFinset_map, Finset.card_image_of_injective _ wordToAB_inj]

private theorem binaryFMCInclusionSameLen_eq :
    BinaryFMCInclusionSameLen = ComplexityFMCInclusion.BinaryFMCInclusionSameLen := by
  ext x
  unfold BinaryFMCInclusionSameLen ComplexityFMCInclusion.BinaryFMCInclusionSameLen
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨D, hne, hcode, hcard, rfl, hcomp⟩
    refine ⟨D.map wordToAB, by simp [hne], (isCode_binDict_iff D).mp hcode, ?_,
      encodeBinDict_eq D, ?_⟩
    · rwa [toFinset_card_map_wordToAB, ← maxLen_eq]
    · rwa [← maxLen_eq, ← binListToFin2Set_eq, ← hasFMCCompletionCap_iff]
  · rintro ⟨D', hne, hcode, hcard, rfl, hcomp⟩
    let D := D'.map wordFromAB
    have hmap : D.map wordToAB = D' := by
      simp [D, List.map_map, Function.comp_def, wordToAB_wordFromAB]
    refine ⟨D, by intro h0; apply hne; rw [← hmap, h0]; rfl,
      (isCode_binDict_iff D).mpr (by rwa [hmap]), ?_, ?_, ?_⟩
    · rw [maxLen_eq, ← toFinset_card_map_wordToAB, hmap]; exact hcard
    · rw [encodeBinDict_eq, hmap]
    · rw [hasFMCCompletionCap_iff, maxLen_eq, binListToFin2Set_eq, hmap]; exact hcomp

private theorem binaryPosFMCInclusionSameLen_eq :
    BinaryPosFMCInclusionSameLen = ComplexityFMCInclusion.BinaryPosFMCInclusionSameLen := by
  ext x
  unfold BinaryPosFMCInclusionSameLen ComplexityFMCInclusion.BinaryPosFMCInclusionSameLen
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨D, hne, hcode, hcard, rfl, hcomp⟩
    refine ⟨D.map wordToAB, by simp [hne], (isCode_binDict_iff D).mp hcode, ?_,
      encodeBinDict_eq D, ?_⟩
    · rwa [toFinset_card_map_wordToAB, ← maxLen_eq]
    · rwa [← maxLen_eq, ← binListToFin2Set_eq, ← hasPosFMCCompletionCap_iff]
  · rintro ⟨D', hne, hcode, hcard, rfl, hcomp⟩
    let D := D'.map wordFromAB
    have hmap : D.map wordToAB = D' := by
      simp [D, List.map_map, Function.comp_def, wordToAB_wordFromAB]
    refine ⟨D, by intro h0; apply hne; rw [← hmap, h0]; rfl,
      (isCode_binDict_iff D).mpr (by rwa [hmap]), ?_, ?_, ?_⟩
    · rw [maxLen_eq, ← toFinset_card_map_wordToAB, hmap]; exact hcard
    · rw [encodeBinDict_eq, hmap]
    · rw [hasPosFMCCompletionCap_iff, maxLen_eq, binListToFin2Set_eq, hmap]; exact hcomp

private theorem binaryFMCInclusionCap_eq :
    BinaryFMCInclusionCap = ComplexityFMCInclusion.BinaryFMCInclusionCap := by
  ext x
  unfold BinaryFMCInclusionCap ComplexityFMCInclusion.BinaryFMCInclusionCap
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨D, L, hne, hcode, hL, hcard, rfl, hcomp⟩
    refine ⟨D.map wordToAB, L, by simp [hne], (isCode_binDict_iff D).mp hcode, hL, ?_, ?_, ?_⟩
    · rwa [toFinset_card_map_wordToAB]
    · rw [encodePair_eq, encodeBinDict_eq, natToBits_eq]
    · rwa [← binListToFin2Set_eq, ← hasFMCCompletionCap_iff]
  · rintro ⟨D', L, hne, hcode, hL, hcard, rfl, hcomp⟩
    let D := D'.map wordFromAB
    have hmap : D.map wordToAB = D' := by
      simp [D, List.map_map, Function.comp_def, wordToAB_wordFromAB]
    refine ⟨D, L, by intro h0; apply hne; rw [← hmap, h0]; rfl,
      (isCode_binDict_iff D).mpr (by rwa [hmap]), hL, ?_, ?_, ?_⟩
    · rw [← toFinset_card_map_wordToAB, hmap]; exact hcard
    · rw [encodePair_eq, encodeBinDict_eq, natToBits_eq, hmap]
    · rw [hasFMCCompletionCap_iff, binListToFin2Set_eq, hmap]; exact hcomp

private theorem binaryPosFMCInclusionCap_eq :
    BinaryPosFMCInclusionCap = ComplexityFMCInclusion.BinaryPosFMCInclusionCap := by
  ext x
  unfold BinaryPosFMCInclusionCap ComplexityFMCInclusion.BinaryPosFMCInclusionCap
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨D, L, hne, hcode, hL, hcard, rfl, hcomp⟩
    refine ⟨D.map wordToAB, L, by simp [hne], (isCode_binDict_iff D).mp hcode, hL, ?_, ?_, ?_⟩
    · rwa [toFinset_card_map_wordToAB]
    · rw [encodePair_eq, encodeBinDict_eq, natToBits_eq]
    · rwa [← binListToFin2Set_eq, ← hasPosFMCCompletionCap_iff]
  · rintro ⟨D', L, hne, hcode, hL, hcard, rfl, hcomp⟩
    let D := D'.map wordFromAB
    have hmap : D.map wordToAB = D' := by
      simp [D, List.map_map, Function.comp_def, wordToAB_wordFromAB]
    refine ⟨D, L, by intro h0; apply hne; rw [← hmap, h0]; rfl,
      (isCode_binDict_iff D).mpr (by rwa [hmap]), hL, ?_, ?_, ?_⟩
    · rw [← toFinset_card_map_wordToAB, hmap]; exact hcard
    · rw [encodePair_eq, encodeBinDict_eq, natToBits_eq, hmap]
    · rw [hasPosFMCCompletionCap_iff, binListToFin2Set_eq, hmap]; exact hcomp

private def toLibParams (P : BinaryParams) : ComplexityFMCInclusion.BinaryParams :=
  ⟨P.r, P.p, P.hr, P.hp_prime, P.hp_lo, P.hp_hi⟩

private theorem wordToAB_append (u v : List BinLet) :
    wordToAB (u ++ v) = wordToAB u ++ wordToAB v :=
  List.map_append

private theorem wordToAB_replicate_a (n : ℕ) :
    wordToAB (List.replicate n BinLet.a) = List.replicate n BinaryNonfreeFactorization.AB.a := by
  simp [wordToAB, binLetToAB]

private theorem wordsOfLength_map_wordToAB (m : ℕ) :
    (wordsOfLength m).image wordToAB = ComplexityFMCInclusion.wordsOfLength m := by
  induction m with
  | zero =>
    ext w
    simp [wordsOfLength, ComplexityFMCInclusion.wordsOfLength, wordToAB]
  | succ m ih =>
    ext w
    simp only [wordsOfLength, ComplexityFMCInclusion.wordsOfLength, Finset.image_union,
      Finset.mem_union, Finset.mem_image, ← ih]
    constructor
    · rintro (⟨_, ⟨u, hu, rfl⟩, rfl⟩ | ⟨_, ⟨u, hu, rfl⟩, rfl⟩)
      · left; exact ⟨wordToAB u, ⟨u, hu, rfl⟩, rfl⟩
      · right; exact ⟨wordToAB u, ⟨u, hu, rfl⟩, rfl⟩
    · rintro (⟨_, ⟨u, hu, rfl⟩, rfl⟩ | ⟨_, ⟨u, hu, rfl⟩, rfl⟩)
      · left; exact ⟨BinLet.a :: u, ⟨u, hu, rfl⟩, rfl⟩
      · right; exact ⟨BinLet.b :: u, ⟨u, hu, rfl⟩, rfl⟩

private theorem X_set_map_wordToAB (k : ℕ) :
    (X_set k).image wordToAB = ComplexityFMCInclusion.X_set k := by
  ext w
  simp only [X_set, ComplexityFMCInclusion.X_set, Finset.image_insert, Finset.mem_insert,
    Finset.mem_image, ← wordsOfLength_map_wordToAB]
  constructor
  · rintro (rfl | ⟨_, ⟨u, hu, rfl⟩, rfl⟩)
    · left; rfl
    · right; exact ⟨wordToAB u, ⟨u, hu, rfl⟩, rfl⟩
  · rintro (rfl | ⟨_, ⟨u, hu, rfl⟩, rfl⟩)
    · left; rfl
    · right; exact ⟨BinLet.b :: u, ⟨u, hu, rfl⟩, rfl⟩

private theorem EX_set_map_wordToAB (k : ℕ) :
    (EX_set k).image wordToAB = ComplexityFMCInclusion.EX_set k := by
  ext w
  simp only [EX_set, ComplexityFMCInclusion.EX_set, Finset.image_insert, Finset.mem_insert,
    Finset.mem_image, Finset.mem_biUnion, Finset.mem_range]
  constructor
  · rintro (rfl | ⟨_, ⟨j, hj, u, hu, rfl⟩, rfl⟩)
    · left; rfl
    · right; exact ⟨j, hj, wordToAB u, by rw [← wordsOfLength_map_wordToAB]; exact Finset.mem_image_of_mem _ hu, rfl⟩
  · rintro (rfl | ⟨j, hj, u', hu', rfl⟩)
    · left; rfl
    · rw [← wordsOfLength_map_wordToAB] at hu'
      rcases Finset.mem_image.mp hu' with ⟨u, hu, rfl⟩
      right; exact ⟨BinLet.b :: u, ⟨j, hj, u, hu, rfl⟩, rfl⟩

private theorem zWord_map_wordToAB (k : ℕ) :
    wordToAB (zWord k) = ComplexityFMCInclusion.zWord k := by
  simp [zWord, ComplexityFMCInclusion.zWord, wordToAB, binLetToAB]

private theorem hWord_map_wordToAB (P : BinaryParams) :
    wordToAB (hWord P) = ComplexityFMCInclusion.hWord (toLibParams P) := by
  unfold hWord ComplexityFMCInclusion.hWord
  rw [wordToAB_append, wordToAB_replicate_a, zWord_map_wordToAB]
  rfl

private theorem exactBWords_map_wordToAB (len bCount : ℕ) :
    (exactBWords len bCount).map wordToAB = ComplexityFMCInclusion.exactBWords len bCount := by
  induction len generalizing bCount with
  | zero =>
    cases bCount <;> simp [exactBWords, ComplexityFMCInclusion.exactBWords, wordToAB]
  | succ len ih =>
    cases bCount with
    | zero =>
      simp only [exactBWords, ComplexityFMCInclusion.exactBWords, List.append_nil, List.map_map]
      rw [← ih 0, List.map_map]
      rfl
    | succ c =>
      simp only [exactBWords, ComplexityFMCInclusion.exactBWords, List.map_append, List.map_map]
      rw [← ih (c + 1), ← ih c, List.map_map, List.map_map]
      rfl

private theorem tokenPool_map_wordToAB (r : ℕ) :
    (tokenPool r).map wordToAB = ComplexityFMCInclusion.tokenPool r := by
  unfold tokenPool ComplexityFMCInclusion.tokenPool
  rw [← exactBWords_map_wordToAB, List.map_map, List.map_map]
  refine List.map_congr_left fun w _ => ?_
  simp [wordToAB, binLetToAB]

private theorem b0Word_map_wordToAB (P : BinaryParams) (x : List BinLet) (j : ℕ) (b : Bool) :
    wordToAB (b0Word P ((x, j), b)) = ComplexityFMCInclusion.b0Word (toLibParams P) ((wordToAB x, j), b) := by
  cases b with
  | false =>
    unfold b0Word ComplexityFMCInclusion.b0Word
    rw [wordToAB_append, wordToAB_replicate_a]
  | true =>
    unfold b0Word ComplexityFMCInclusion.b0Word
    rw [wordToAB_append, wordToAB_append, wordToAB_replicate_a, zWord_map_wordToAB]
    rfl

private theorem B0_xWords_map_wordToAB (P : BinaryParams) :
    (B0_xWords P).image wordToAB = ComplexityFMCInclusion.B0_xWords (toLibParams P) := by
  ext w
  simp only [B0_xWords, ComplexityFMCInclusion.B0_xWords, Finset.mem_image, Finset.mem_product,
    Finset.mem_erase, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨_, ⟨⟨⟨x, j⟩, b⟩, ⟨⟨⟨hne, hx⟩, hj⟩, hb⟩, rfl⟩, rfl⟩
    refine ⟨((wordToAB x, j), b), ⟨⟨⟨?_, ?_⟩, hj⟩, hb⟩, (b0Word_map_wordToAB P x j b).symm⟩
    · intro heq; exact hne (wordToAB_inj heq)
    · change wordToAB x ∈ ComplexityFMCInclusion.X_set (2 * P.r)
      rw [← X_set_map_wordToAB]; exact Finset.mem_image_of_mem _ hx
  · rintro ⟨⟨⟨x', j⟩, b⟩, ⟨⟨⟨hne, hx'⟩, hj⟩, hb⟩, rfl⟩
    change x' ∈ ComplexityFMCInclusion.X_set (2 * P.r) at hx'
    rw [← X_set_map_wordToAB] at hx'
    rcases Finset.mem_image.mp hx' with ⟨x, hx, rfl⟩
    exact ⟨b0Word P ((x, j), b), ⟨((x, j), b), ⟨⟨⟨fun h => hne (congrArg wordToAB h), hx⟩, hj⟩, hb⟩, rfl⟩,
      b0Word_map_wordToAB P x j b⟩

private theorem B0_set_map_wordToAB (P : BinaryParams) :
    (B0_set P).image wordToAB = ComplexityFMCInclusion.B0_set (toLibParams P) := by
  ext w
  simp only [B0_set, ComplexityFMCInclusion.B0_set, Finset.mem_image, Finset.mem_erase,
    Finset.mem_insert]
  constructor
  · rintro ⟨u, ⟨hne, hu⟩, rfl⟩
    refine ⟨fun h => hne (wordToAB_inj (by rw [h, zWord_map_wordToAB]; rfl)), ?_⟩
    rcases hu with rfl | rfl | hu
    · left; exact wordToAB_replicate_a P.p
    · right; left; exact hWord_map_wordToAB P
    · right; right; rw [← B0_xWords_map_wordToAB]; exact Finset.mem_image_of_mem _ hu
  · rintro ⟨hne, hu⟩
    rcases hu with rfl | rfl | hu
    · refine ⟨List.replicate P.p BinLet.a, ⟨?_, Or.inl rfl⟩, wordToAB_replicate_a P.p⟩
      intro h; apply hne
      change List.replicate P.p BinaryNonfreeFactorization.AB.a = ComplexityFMCInclusion.zWord (2 * P.r)
      rw [← wordToAB_replicate_a, h, zWord_map_wordToAB]
    · refine ⟨hWord P, ⟨?_, Or.inr (Or.inl rfl)⟩, hWord_map_wordToAB P⟩
      intro h; apply hne
      rw [← hWord_map_wordToAB, h, zWord_map_wordToAB]; rfl
    · rw [← B0_xWords_map_wordToAB] at hu
      rcases Finset.mem_image.mp hu with ⟨u, hu', rfl⟩
      refine ⟨u, ⟨fun h => hne (by rw [h, zWord_map_wordToAB]; rfl), Or.inr (Or.inr hu')⟩, rfl⟩

private theorem G_set_map_wordToAB (P : BinaryParams) :
    (G_set P).image wordToAB = ComplexityFMCInclusion.G_set (toLibParams P) := by
  ext w
  simp only [G_set, ComplexityFMCInclusion.G_set, Finset.image_union, Finset.mem_union,
    Finset.mem_image, Finset.mem_erase]
  constructor
  · rintro (⟨u, ⟨hne, hu⟩, rfl⟩ | ⟨_, ⟨u, hu, rfl⟩, rfl⟩)
    · left
      refine ⟨fun h => hne (wordToAB_inj (by rw [h, hWord_map_wordToAB])), ?_⟩
      rw [← B0_set_map_wordToAB]; exact Finset.mem_image_of_mem _ hu
    · right
      refine ⟨wordToAB u, by rw [← B0_set_map_wordToAB]; exact Finset.mem_image_of_mem _ hu, ?_⟩
      rw [wordToAB_append, hWord_map_wordToAB]
  · rintro (⟨hne, hu⟩ | ⟨u', hu', rfl⟩)
    · rw [← B0_set_map_wordToAB] at hu
      rcases Finset.mem_image.mp hu with ⟨u, hu', rfl⟩
      left; exact ⟨u, ⟨fun h => hne (by rw [h, hWord_map_wordToAB]), hu'⟩, rfl⟩
    · rw [← B0_set_map_wordToAB] at hu'
      rcases Finset.mem_image.mp hu' with ⟨u, hu, rfl⟩
      right; exact ⟨hWord P ++ u, ⟨u, hu, rfl⟩, by rw [wordToAB_append, hWord_map_wordToAB]⟩

private def toLibAssign {P : BinaryParams} {n m : ℕ} (assign : TokenAssignment P n m) :
    ComplexityFMCInclusion.TokenAssignment (toLibParams P) n m where
  d v := wordToAB (assign.d v)
  e i := wordToAB (assign.e i)
  hd_pool v := by
    change wordToAB (assign.d v) ∈ ComplexityFMCInclusion.tokenPool P.r
    rw [← tokenPool_map_wordToAB]
    exact List.mem_map.mpr ⟨assign.d v, assign.hd_pool v, rfl⟩
  he_pool i := by
    change wordToAB (assign.e i) ∈ ComplexityFMCInclusion.tokenPool P.r
    rw [← tokenPool_map_wordToAB]
    exact List.mem_map.mpr ⟨assign.e i, assign.he_pool i, rfl⟩
  hd_inj := wordToAB_inj.comp assign.hd_inj
  he_inj := wordToAB_inj.comp assign.he_inj
  hde_disj v i h := assign.hde_disj v i (wordToAB_inj h)

private theorem delWords_map_wordToAB (P : BinaryParams) {n m : ℕ}
    (d : Fin n → List BinLet) (e : Fin m → List BinLet) :
    (delWords P d e).image wordToAB =
      ComplexityFMCInclusion.delWords (toLibParams P) (fun v => wordToAB (d v)) (fun i => wordToAB (e i)) := by
  ext w
  simp only [delWords, ComplexityFMCInclusion.delWords, Finset.image_union, Finset.mem_union,
    Finset.mem_image, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_range, Finset.mem_insert,
    Finset.mem_singleton, true_and]
  constructor
  · rintro (⟨u, ⟨v, rfl | rfl⟩, rfl⟩ | ⟨u, ⟨i, j, hj, rfl | rfl⟩, rfl⟩)
    · left; exact ⟨v, Or.inl rfl⟩
    · left; exact ⟨v, Or.inr (by rw [wordToAB_append, hWord_map_wordToAB])⟩
    · right; exact ⟨i, j, hj, Or.inl (by rw [wordToAB_append, wordToAB_replicate_a])⟩
    · right; exact ⟨i, j, hj, Or.inr (by rw [wordToAB_append, wordToAB_append, hWord_map_wordToAB, wordToAB_replicate_a])⟩
  · rintro (⟨v, rfl | rfl⟩ | ⟨i, j, hj, rfl | rfl⟩)
    · left; exact ⟨d v, ⟨v, Or.inl rfl⟩, rfl⟩
    · left; exact ⟨hWord P ++ d v, ⟨v, Or.inr rfl⟩, by rw [wordToAB_append, hWord_map_wordToAB]⟩
    · right; exact ⟨e i ++ List.replicate j BinLet.a, ⟨i, j, hj, Or.inl rfl⟩, by rw [wordToAB_append, wordToAB_replicate_a]⟩
    · right; exact ⟨hWord P ++ e i ++ List.replicate j BinLet.a, ⟨i, j, hj, Or.inr rfl⟩,
        by rw [wordToAB_append, wordToAB_append, hWord_map_wordToAB, wordToAB_replicate_a]⟩

private theorem addWords_map_wordToAB (P : BinaryParams) {n m : ℕ}
    (d : Fin n → List BinLet) (e : Fin m → List BinLet) (src dst : Fin m → Fin n) :
    (addWords P d e src dst).image wordToAB =
      ComplexityFMCInclusion.addWords (toLibParams P) (fun v => wordToAB (d v)) (fun i => wordToAB (e i)) src dst := by
  ext w
  simp only [addWords, ComplexityFMCInclusion.addWords, ComplexityFMCInclusion.VWord,
    ComplexityFMCInclusion.UWord, ComplexityFMCInclusion.WWord, Finset.image_union,
    Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ((⟨_, ⟨v, rfl⟩, rfl⟩ | ⟨_, ⟨i, rfl⟩, rfl⟩) | ⟨_, ⟨i, rfl⟩, rfl⟩)
    · left; left; refine ⟨v, ?_⟩
      simp only [wordToAB_append, hWord_map_wordToAB, zWord_map_wordToAB, wordToAB_replicate_a]; rfl
    · left; right; refine ⟨i, ?_⟩
      simp only [wordToAB_append, wordToAB_replicate_a]; rfl
    · right; refine ⟨i, ?_⟩
      simp only [wordToAB_append, wordToAB_replicate_a]; rfl
  · rintro ((⟨v, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    · left; left; refine ⟨_, ⟨v, rfl⟩, ?_⟩
      simp only [wordToAB_append, hWord_map_wordToAB, zWord_map_wordToAB, wordToAB_replicate_a]; rfl
    · left; right; refine ⟨_, ⟨i, rfl⟩, ?_⟩
      simp only [wordToAB_append, wordToAB_replicate_a]; rfl
    · right; refine ⟨_, ⟨i, rfl⟩, ?_⟩
      simp only [wordToAB_append, wordToAB_replicate_a]; rfl

private theorem D_bin_map_wordToAB (P : BinaryParams) {n m : ℕ}
    (d : Fin n → List BinLet) (e : Fin m → List BinLet) (src dst : Fin m → Fin n) :
    (D_bin P d e src dst).image wordToAB =
      ComplexityFMCInclusion.D_bin (toLibParams P) (fun v => wordToAB (d v)) (fun i => wordToAB (e i)) src dst := by
  unfold D_bin ComplexityFMCInclusion.D_bin
  rw [Finset.image_union, Finset.image_sdiff _ _ wordToAB_inj,
    G_set_map_wordToAB, delWords_map_wordToAB, addWords_map_wordToAB]

private def mapSeriesToAB (F : WordSeries BinLet) :
    ReutenauerFactorization.FPS BinaryNonfreeFactorization.AB ℤ :=
  ⟨fun w => F (wordFromAB w)⟩

private theorem mapSeriesToAB_isPoly {F : WordSeries BinLet} (hF : IsPoly F) :
    (mapSeriesToAB F).IsPoly := by
  have hsub : {w | (mapSeriesToAB F).coeff w ≠ 0} ⊆ wordToAB '' wsSupport F := by
    intro w hw
    exact ⟨wordFromAB w, hw, wordToAB_wordFromAB w⟩
  exact (hF.image wordToAB).subset hsub

private theorem mapSeriesToAB_deg (F : WordSeries BinLet) :
    (mapSeriesToAB F).deg = wsDeg F := by
  classical
  unfold ReutenauerFactorization.FPS.deg wsDeg
  have hiff : (mapSeriesToAB F).IsPoly ↔ IsPoly F := by
    constructor
    · intro h
      have hsub : wsSupport F ⊆ wordFromAB '' {w | (mapSeriesToAB F).coeff w ≠ 0} := by
        intro w hw
        refine ⟨wordToAB w, ?_, wordFromAB_wordToAB w⟩
        change F (wordFromAB (wordToAB w)) ≠ 0
        rwa [wordFromAB_wordToAB]
      exact (h.image wordFromAB).subset hsub
    · exact mapSeriesToAB_isPoly
  by_cases h : IsPoly F
  · rw [dite_eq_left (hiff.mpr h), dite_eq_left h]
    have hfin : ReutenauerFactorization.FPS.suppFinset (hiff.mpr h) =
        h.toFinset.image wordToAB := by
      ext w
      simp only [ReutenauerFactorization.FPS.suppFinset, Set.Finite.mem_toFinset,
        Set.mem_ofPred_eq, Finset.mem_image, wsSupport, mapSeriesToAB]
      constructor
      · intro hw; exact ⟨wordFromAB w, hw, wordToAB_wordFromAB w⟩
      · rintro ⟨u, hu, rfl⟩; change F (wordFromAB (wordToAB u)) ≠ 0; rwa [wordFromAB_wordToAB]
    rw [hfin, Finset.sup_image]
    refine Finset.sup_congr rfl fun u _ => ?_
    exact List.length_map (f := binLetToAB)
  · rw [dite_eq_right (mt hiff.mp h), dite_eq_right h]

private theorem mapSeriesToAB_wsMul (F G : WordSeries BinLet) :
    mapSeriesToAB (wsMul F G) = mapSeriesToAB F * mapSeriesToAB G := by
  refine ReutenauerFactorization.FPS.ext (funext fun w => ?_)
  simp only [mapSeriesToAB, wsMul, ReutenauerFactorization.mul_coeff, wordFromAB]
  refine Fintype.sum_equiv (finCongr (congrArg (· + 1) (List.length_map (f := abToBinLet)))) _ _ fun i => ?_
  simp [List.map_take, List.map_drop]

private theorem P0_series_eq_lib (P : BinaryParams) (w : List BinLet) :
    P0_series P w = (ComplexityFMCInclusion.P0_fps (toLibParams P)).coeff (wordToAB w) := by
  have hL : (1 + ReutenauerFactorization.FPS.single (ComplexityFMCInclusion.hWord (toLibParams P)) (1 : ℤ)) =
      mapSeriesToAB (wsAdd wsOne (wsSingle (hWord P) 1)) := by
    refine ReutenauerFactorization.FPS.ext (funext fun u => ?_)
    classical
    simp only [ReutenauerFactorization.add_coeff, ReutenauerFactorization.one_coeff,
      ReutenauerFactorization.FPS.single_coeff, mapSeriesToAB, wsAdd, wsOne, wsSingle]
    have h1 : (u = []) ↔ (wordFromAB u = []) := by simp [wordFromAB]
    have h2 : (u = ComplexityFMCInclusion.hWord (toLibParams P)) ↔ (wordFromAB u = hWord P) := by
      rw [← hWord_map_wordToAB]
      exact ⟨fun h => by rw [h, wordFromAB_wordToAB], fun h => by rw [← h, wordToAB_wordFromAB]⟩
    simp only [h1, h2]; congr 1; (split_ifs <;> rfl)
  have hR : (ReutenauerFactorization.FPS.char (ComplexityFMCInclusion.EX_set (2 * (toLibParams P).r) : Set (List BinaryNonfreeFactorization.AB)) : ReutenauerFactorization.FPS BinaryNonfreeFactorization.AB ℤ) =
      mapSeriesToAB (wsChar (EX_set (2 * P.r) : Set (List BinLet))) := by
    refine ReutenauerFactorization.FPS.ext (funext fun u => ?_)
    classical
    simp only [ReutenauerFactorization.FPS.char_coeff, mapSeriesToAB, wsChar, Finset.mem_coe]
    have hmem : u ∈ ComplexityFMCInclusion.EX_set (2 * (toLibParams P).r) ↔ wordFromAB u ∈ EX_set (2 * P.r) := by
      change u ∈ ComplexityFMCInclusion.EX_set (2 * P.r) ↔ _
      rw [← EX_set_map_wordToAB, Finset.mem_image]
      exact ⟨fun ⟨v, hv, hvu⟩ => by rw [← hvu, wordFromAB_wordToAB]; exact hv,
        fun hu => ⟨wordFromAB u, hu, wordToAB_wordFromAB u⟩⟩
    simp only [hmem]
  unfold ComplexityFMCInclusion.P0_fps P0_series
  rw [hL, hR, ← mapSeriesToAB_wsMul]
  change wsMul _ _ w = wsMul _ _ (wordFromAB (wordToAB w))
  rw [wordFromAB_wordToAB]

private theorem Q0_series_eq_lib (P : BinaryParams) (w : List BinLet) :
    Q0_series P w = (ComplexityFMCInclusion.Q0_fps (toLibParams P)).coeff (wordToAB w) := by
  have hL : (∑ j ∈ Finset.range (toLibParams P).p,
      ReutenauerFactorization.FPS.single (List.replicate j BinaryNonfreeFactorization.AB.a) (1 : ℤ)) =
      mapSeriesToAB (fun u => ∑ j ∈ Finset.range P.p, wsSingle (List.replicate j BinLet.a) 1 u) := by
    refine ReutenauerFactorization.FPS.ext (funext fun u => ?_)
    classical
    simp only [ReutenauerFactorization.sum_coeff, ReutenauerFactorization.FPS.single_coeff,
      mapSeriesToAB, wsSingle]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hrep : (u = List.replicate j BinaryNonfreeFactorization.AB.a) ↔
        (wordFromAB u = List.replicate j BinLet.a) := by
      rw [← wordToAB_replicate_a]
      exact ⟨fun h => by rw [h, wordFromAB_wordToAB], fun h => by rw [← h, wordToAB_wordFromAB]⟩
    simp only [hrep]; split_ifs <;> rfl
  have hR : (1 + ReutenauerFactorization.FPS.single (ComplexityFMCInclusion.zWord (2 * (toLibParams P).r)) (1 : ℤ)) =
      mapSeriesToAB (wsAdd wsOne (wsSingle (zWord (2 * P.r)) 1)) := by
    refine ReutenauerFactorization.FPS.ext (funext fun u => ?_)
    classical
    simp only [ReutenauerFactorization.add_coeff, ReutenauerFactorization.one_coeff,
      ReutenauerFactorization.FPS.single_coeff, mapSeriesToAB, wsAdd, wsOne, wsSingle]
    have h1 : (u = []) ↔ (wordFromAB u = []) := by simp [wordFromAB]
    have h2 : (u = ComplexityFMCInclusion.zWord (2 * (toLibParams P).r)) ↔ (wordFromAB u = zWord (2 * P.r)) := by
      change u = ComplexityFMCInclusion.zWord (2 * P.r) ↔ _
      rw [← zWord_map_wordToAB]
      exact ⟨fun h => by rw [h, wordFromAB_wordToAB], fun h => by rw [← h, wordToAB_wordFromAB]⟩
    simp only [h1, h2]; congr 1; (split_ifs <;> rfl)
  unfold ComplexityFMCInclusion.Q0_fps Q0_series
  rw [hL, hR, ← mapSeriesToAB_wsMul]
  dsimp only [mapSeriesToAB]
  rw [wordFromAB_wordToAB]

private theorem wordToAB_count_b (v : List BinLet) :
    (wordToAB v).count BinaryNonfreeFactorization.AB.b = v.count BinLet.b := by
  induction v with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | a => simp [wordToAB, binLetToAB] at ih ⊢; exact ih
    | b => simp [wordToAB, binLetToAB] at ih ⊢; exact ih

end BridgeToLibrary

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
    i₁ = i₂ ∧ j₁ = j₂ :=
  ComplexityFMCInclusion.lemma_1_fiber_marker_unique hC hhu hhv hn hm hun hvm hw₁ hw₂ hi hj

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
  rcases isFactorization_to_lib hfac with ⟨hPfin, hQfin, hP0, hQ0, heq⟩
  rw [wsEvalUnivariate_eq, wsEvalUnivariate_eq, markerFiberSet_eq, fiberBivariate_eq,
    geomPoly_eq, geomPoly_eq]
  exact ComplexityFMCInclusion.lemma_1_fiber_marker_poly hC hCfin hPfin hQfin hP0 hQ0 heq
    hhu hhv hn hm hun hvm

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
    i₁ = i₂ ∧ j₁ = j₂ :=
  ComplexityFMCInclusion.lemma_1_fiber_nomarker_unique hC huv hn hm hun hvm hi₁ hj₁ hi₂ hj₂
    hw₁ hw₂ hi hj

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
  rcases isFactorization_to_lib hfac with ⟨hPfin, hQfin, hP0, hQ0, heq⟩
  rw [wsEvalUnivariate_eq, wsEvalUnivariate_eq, nomarkerFiberSet_eq, fiberBivariate_eq,
    geomPoly_eq, geomPoly_eq]
  exact ComplexityFMCInclusion.lemma_1_fiber_nomarker_poly hC hCfin hPfin hQfin hP0 hQ0 heq
    huv hn hm hun hvm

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
  rcases isFactorization_to_lib hfac with ⟨hPfin, hQfin, hP0, hQ0, heq⟩
  rw [wsEvalUnivariate_eq, wsEvalUnivariate_eq, wsEvalUnivariate_eq, wsEvalUnivariate_eq]
  exact ComplexityFMCInclusion.pins_orientation hC hCfin hPfin hQfin hP0 hQ0 heq
    hpq hpp hqq hpq_mem hppq

/-- **Theorem 1 (unbounded ordinary NP-hardness)**: variable-alphabet ordinary finite maximal
code inclusion is unconditionally NP-hard. -/
theorem theorem_1_unbounded_ordinary_hard :
    NPHard VarAlphaFMCInclusion := by
  rw [varAlphaFMCInclusion_eq, npHard_iff]
  exact ComplexityFMCInclusion.theorem_1_unbounded_ordinary_hard

/-- **Theorem 1 (unbounded positive NP-hardness)**: variable-alphabet positive finite maximal
code inclusion is unconditionally NP-hard. -/
theorem theorem_1_unbounded_positive_hard :
    NPHard VarAlphaPosFMCInclusion := by
  rw [varAlphaPosFMCInclusion_eq, npHard_iff]
  exact ComplexityFMCInclusion.theorem_1_unbounded_positive_hard

/-- **Theorem 1 (length-30 input restriction)**: both variable-alphabet inclusion languages remain
unconditionally NP-hard when restricted to valid codes with all words of length `≤ 30`. -/
theorem theorem_1_hardness_with_input_bound :
    NPHard (VarAlphaFMCInclusion ∩ AdmissibleInput30) ∧
    NPHard (VarAlphaPosFMCInclusion ∩ AdmissibleInput30) := by
  have hadm : ∀ {x : List Bool}, x ∈ ComplexityFMCInclusion.NAE3SATLanguage →
      ComplexityFMCInclusion.unboundedReductionMap x ∈ AdmissibleInput30 := by
    rintro x ⟨Φ, rfl, _⟩
    have hc := ComplexityFMCInclusion.unboundedReduction_correct Φ
    refine ⟨_, _, ?_, hc.2.2.1, hc.1, hc.2.1⟩
    rw [ComplexityFMCInclusion.unboundedReductionMap_encodeNAE3SAT Φ, encodeVarCodeInst_eq]
  rw [varAlphaFMCInclusion_eq, varAlphaPosFMCInclusion_eq, npHard_iff, npHard_iff]
  refine ⟨ComplexityFMCInclusion.nae3sat_npHard.of_polyManyOneReducible ?_,
    ComplexityFMCInclusion.nae3sat_npHard.of_polyManyOneReducible ?_⟩
  · refine ⟨ComplexityFMCInclusion.unboundedReductionMap,
      ComplexityFMCInclusion.isPolyTimeFn_unboundedReductionMap, fun x => ?_⟩
    exact ⟨fun hx => ⟨(ComplexityFMCInclusion.unboundedReductionMap_mem_varAlphaFMCInclusion_iff x).mp hx,
      hadm hx⟩, fun hx => (ComplexityFMCInclusion.unboundedReductionMap_mem_varAlphaFMCInclusion_iff x).mpr hx.1⟩
  · refine ⟨ComplexityFMCInclusion.unboundedReductionMap,
      ComplexityFMCInclusion.isPolyTimeFn_unboundedReductionMap, fun x => ?_⟩
    exact ⟨fun hx => ⟨(ComplexityFMCInclusion.unboundedReductionMap_mem_varAlphaPosFMCInclusion_iff x).mp hx,
      hadm hx⟩, fun hx => (ComplexityFMCInclusion.unboundedReductionMap_mem_varAlphaPosFMCInclusion_iff x).mpr hx.1⟩

/-- **Theorem 1 (fixed output-length cap `L ≥ 61`, ordinary)**: `VarAlphaFMCInclusionCap L`
is unconditionally NP-complete. -/
theorem theorem_1_fixed_cap_ordinary_np_complete (L : ℕ) (hL : 61 ≤ L) :
    NPComplete (VarAlphaFMCInclusionCap L) := by
  rw [varAlphaFMCInclusionCap_eq, npComplete_iff]
  exact ComplexityFMCInclusion.theorem_1_fixed_cap_ordinary_np_complete L hL

/-- **Theorem 1 (fixed output-length cap `L ≥ 61`, positive)**: `VarAlphaPosFMCInclusionCap L`
is unconditionally NP-complete. -/
theorem theorem_1_fixed_cap_positive_np_complete (L : ℕ) (hL : 61 ≤ L) :
    NPComplete (VarAlphaPosFMCInclusionCap L) := by
  rw [varAlphaPosFMCInclusionCap_eq, npComplete_iff]
  exact ComplexityFMCInclusion.theorem_1_fixed_cap_positive_np_complete L hL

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
  have h1 := ComplexityFMCInclusion.theorem_1_unbounded
  refine ⟨ComplexityFMCInclusion.unboundedReductionMap, (isPolyTimeFn_iff _).mpr h1.2.2.2.2.1, ?_, ?_⟩
  · intro x
    have hx := h1.2.2.2.2.2.1 x
    rw [nae3satLanguage_eq, varAlphaFMCInclusion_eq, varAlphaPosFMCInclusion_eq]
    refine ⟨hx.1, hx.2.1, fun L hL => ?_⟩
    rw [varAlphaFMCInclusionCap_eq, varAlphaPosFMCInclusionCap_eq]
    exact hx.2.2 L hL
  · intro Φ
    have hΦ := h1.2.2.2.2.2.2 (toLibNAE Φ)
    refine ⟨ComplexityFMCInclusion.unboundedDict (toLibNAE Φ), ?_, hΦ.2.2.2.1, hΦ.2.1, hΦ.2.2.1, ?_, ?_⟩
    · rw [encodeNAE3SAT_eq, encodeVarCodeInst_eq]
      exact hΦ.1
    · intro hsat
      rcases hΦ.2.2.2.2.1 ((nae_satisfiable_iff Φ).mp hsat) with
        ⟨C, P, Q, hmax, hP0, hQ0, hfac, hsub, hlen, hcard⟩
      exact ⟨C, P, Q, hmax, hP0, hQ0, (fps_pos_fac_iff _ P Q).mpr hfac, hsub, hlen, hcard⟩
    · intro hunsat
      exact hΦ.2.2.2.2.2 (mt (nae_satisfiable_iff Φ).mpr hunsat)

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
  let C' : Set (List BinaryNonfreeFactorization.AB) := wordToAB '' C
  let PF' := mapSeriesToAB PF
  let QF' := mapSeriesToAB QF
  have hD'_sub : (ComplexityFMCInclusion.D_bin (toLibParams P) (toLibAssign assign).d
      (toLibAssign assign).e src dst : Set (List BinaryNonfreeFactorization.AB)) ⊆ C' := by
    intro w' hw'
    have hw_img : w' ∈ (D_bin P assign.d assign.e src dst).image wordToAB := by
      rw [D_bin_map_wordToAB]
      exact Finset.mem_coe.mp hw'
    rcases Finset.mem_image.mp hw_img with ⟨w, hw, rfl⟩
    exact ⟨w, hD_sub hw, rfl⟩
  have hC'_len : ∀ w' ∈ C', w'.length ≤ 2 * (toLibParams P).p + 3 * (2 * (toLibParams P).r) - 1 := by
    rintro w' ⟨w, hw, rfl⟩
    change (wordToAB w).length ≤ 2 * P.p + 3 * (2 * P.r) - 1
    simpa [wordToAB] using hC_len w hw
  have hPF' : PF'.IsPoly := mapSeriesToAB_isPoly hfac.1
  have hQF' : QF'.IsPoly := mapSeriesToAB_isPoly hfac.2.1
  have hPF'0 : PF'.coeff [] = 1 := hfac.2.2.1
  have hQF'0 : QF'.coeff [] = 1 := hfac.2.2.2.1
  have hfac' : (ReutenauerFactorization.FPS.char C' : ReutenauerFactorization.FPS BinaryNonfreeFactorization.AB ℤ) - 1 =
      PF' * (ReutenauerFactorization.FPS.alpha BinaryNonfreeFactorization.AB - 1) * QF' := by
    have hchar : (ReutenauerFactorization.FPS.char C' : ReutenauerFactorization.FPS BinaryNonfreeFactorization.AB ℤ) - 1 =
        mapSeriesToAB (wsSub (wsChar C) wsOne) := by
      refine ReutenauerFactorization.FPS.ext (funext fun u => ?_)
      classical
      simp only [ReutenauerFactorization.sub_coeff, ReutenauerFactorization.FPS.char_coeff,
        ReutenauerFactorization.one_coeff, mapSeriesToAB, wsSub, wsChar, wsOne]
      have h1 : u ∈ C' ↔ wordFromAB u ∈ C :=
        ⟨fun ⟨v, hv, hvu⟩ => by rw [← hvu, wordFromAB_wordToAB]; exact hv,
          fun hu => ⟨wordFromAB u, hu, wordToAB_wordFromAB u⟩⟩
      have h2 : u = [] ↔ wordFromAB u = [] := by simp [wordFromAB]
      simp only [h1, h2]
    have halpha : (ReutenauerFactorization.FPS.alpha BinaryNonfreeFactorization.AB - 1 :
        ReutenauerFactorization.FPS BinaryNonfreeFactorization.AB ℤ) =
        mapSeriesToAB (wsSub (wsAlpha BinLet) wsOne) := by
      refine ReutenauerFactorization.FPS.ext (funext fun u => ?_)
      simp only [ReutenauerFactorization.sub_coeff, ReutenauerFactorization.FPS.alpha_coeff,
        ReutenauerFactorization.one_coeff, mapSeriesToAB, wsSub, wsAlpha, wsOne, wordFromAB,
        List.length_map, List.map_eq_nil_iff]
    rw [hchar, halpha, ← mapSeriesToAB_wsMul, ← mapSeriesToAB_wsMul, hfac.2.2.2.2]
  have hdegP := ComplexityFMCInclusion.PF_deg_eq hD'_sub hC'_len hPF' hQF' hPF'0 hQF'0 hfac'
  have hdegQ := ComplexityFMCInclusion.QF_deg_eq hD'_sub hC'_len hPF' hQF' hPF'0 hQF'0 hfac'
  have hlock := ComplexityFMCInclusion.binary_locking hD'_sub hC'_len hPF' hQF' hPF'0 hQF'0 hfac'
  refine ⟨by rwa [← mapSeriesToAB_deg], by rwa [← mapSeriesToAB_deg], ?_⟩
  intro w hw
  have hl := hlock (wordToAB w) (by rw [wordToAB_count_b]; exact hw)
  refine ⟨?_, ?_, ?_⟩
  · rw [P0_series_eq_lib, ← hl.1]
    change PF w = PF (wordFromAB (wordToAB w))
    rw [wordFromAB_wordToAB]
  · rw [Q0_series_eq_lib, ← hl.2.1]
    change QF w = QF (wordFromAB (wordToAB w))
    rw [wordFromAB_wordToAB]
  · have hCmem : w ∈ C ↔ wordToAB w ∈ C' :=
      ⟨fun hw => ⟨w, hw, rfl⟩, fun ⟨u, hu, hwu⟩ => by rw [← wordToAB_inj hwu]; exact hu⟩
    have hGmem : w ∈ G_set P ↔ wordToAB w ∈ ComplexityFMCInclusion.G_set (toLibParams P) := by
      rw [← G_set_map_wordToAB, Finset.mem_image]
      exact ⟨fun hw => ⟨w, hw, rfl⟩, fun ⟨u, hu, hwu⟩ => by rw [← wordToAB_inj hwu]; exact hu⟩
    rw [hCmem, hGmem]
    exact hl.2.2

/-- **Theorem 2 (binary same-length ordinary NP-completeness)**: `BinaryFMCInclusionSameLen` is
unconditionally NP-complete. -/
theorem theorem_2_binary_samelen_ordinary_np_complete :
    NPComplete BinaryFMCInclusionSameLen := by
  rw [binaryFMCInclusionSameLen_eq, npComplete_iff]
  exact ComplexityFMCInclusion.theorem_2_binary_samelen_ordinary_np_complete

/-- **Theorem 2 (binary same-length positive NP-completeness)**: `BinaryPosFMCInclusionSameLen` is
unconditionally NP-complete. -/
theorem theorem_2_binary_samelen_positive_np_complete :
    NPComplete BinaryPosFMCInclusionSameLen := by
  rw [binaryPosFMCInclusionSameLen_eq, npComplete_iff]
  exact ComplexityFMCInclusion.theorem_2_binary_samelen_positive_np_complete

/-- **Theorem 2 (binary explicit-cap ordinary NP-completeness)**: `BinaryFMCInclusionCap` is
unconditionally NP-complete. -/
theorem theorem_2_binary_cap_ordinary_np_complete :
    NPComplete BinaryFMCInclusionCap := by
  rw [binaryFMCInclusionCap_eq, npComplete_iff]
  exact ComplexityFMCInclusion.theorem_2_binary_cap_ordinary_np_complete

/-- **Theorem 2 (binary explicit-cap positive NP-completeness)**: `BinaryPosFMCInclusionCap` is
unconditionally NP-complete. -/
theorem theorem_2_binary_cap_positive_np_complete :
    NPComplete BinaryPosFMCInclusionCap := by
  rw [binaryPosFMCInclusionCap_eq, npComplete_iff]
  exact ComplexityFMCInclusion.theorem_2_binary_cap_positive_np_complete

/-- **Theorem 2 (distinct-codeword logarithmic guard regressions)**: a duplicate-singleton input
`[[a], [a]]` has distinct-word cardinality `|D| = 1` (violating `2^1 ≤ 1^15`) and is excluded from
all four binary inclusion languages. -/
theorem theorem_2_binary_guards :
    encodeBinDict [[BinLet.a], [BinLet.a]] ∉ BinaryFMCInclusionSameLen ∧
    encodeBinDict [[BinLet.a], [BinLet.a]] ∉ BinaryPosFMCInclusionSameLen ∧
    encodePair (encodeBinDict [[BinLet.a], [BinLet.a]]) (natToBits 1) ∉ BinaryFMCInclusionCap ∧
    encodePair (encodeBinDict [[BinLet.a], [BinLet.a]]) (natToBits 1) ∉ BinaryPosFMCInclusionCap := by
  have h12 := ComplexityFMCInclusion.duplicate_singleton_not_mem_binaryFMCInclusionSameLen
  have hsame : encodeBinDict [[BinLet.a], [BinLet.a]] =
      ComplexityFMCInclusion.encodeBinDict [[.a], [.a]] := by
    rw [encodeBinDict_eq]; rfl
  have hcap_absurd : ∀ (D : List (List BinaryNonfreeFactorization.AB)) (L : ℕ),
      2 ^ L ≤ D.toFinset.card ^ 15 →
      ComplexityFMCInclusion.encodePair (ComplexityFMCInclusion.encodeBinDict [[.a], [.a]])
        (ComplexityFMCInclusion.natToBits 1) =
      ComplexityFMCInclusion.encodePair (ComplexityFMCInclusion.encodeBinDict D)
        (ComplexityFMCInclusion.natToBits L) → False := by
    intro D L h henc
    obtain ⟨hd, hl⟩ := ComplexityFMCInclusion.encodePair_injective henc
    have hD := ComplexityFMCInclusion.encodeBinDict_inj hd
    have hL : 1 = L := by
      simpa only [ComplexityFMCInclusion.bitsToNat_natToBits] using
        congrArg ComplexityFMCInclusion.bitsToNat hl
    subst D; subst L
    have hcard : (([[BinaryNonfreeFactorization.AB.a], [BinaryNonfreeFactorization.AB.a]] :
        List (List BinaryNonfreeFactorization.AB)).toFinset).card = 1 := by simp
    rw [hcard] at h
    omega
  rw [binaryFMCInclusionSameLen_eq, binaryPosFMCInclusionSameLen_eq,
    binaryFMCInclusionCap_eq, binaryPosFMCInclusionCap_eq, hsame, encodePair_eq, natToBits_eq]
  exact ⟨h12.1, h12.2,
    fun ⟨D, L, _, _, _, h, he, _⟩ => hcap_absurd D L h he,
    fun ⟨D, L, _, _, _, h, he, _⟩ => hcap_absurd D L h he⟩

/-- **Unconditional source NP-completeness (NAE-3SAT)**: `NAE3SATLanguage` is unconditionally
NP-complete under the `FinTM2` Cook–Levin verifier model. -/
theorem nae3sat_npComplete :
    NPComplete NAE3SATLanguage := by
  rw [nae3satLanguage_eq, npComplete_iff]
  exact ComplexityFMCInclusion.nae3sat_npComplete

/-- **Unconditional source NP-completeness (Graph 3-Colorability)**: `Graph3ColorableLanguage` is
unconditionally NP-complete under the `FinTM2` Cook–Levin verifier model. -/
theorem graph3Colorable_npComplete :
    NPComplete Graph3ColorableLanguage := by
  rw [graph3ColorableLanguage_eq, npComplete_iff]
  exact ComplexityFMCInclusion.graph3Colorable_npComplete

end HeadlineStatements

end ComplexityFMCInclusionPalomar
