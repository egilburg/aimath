module

public import Mathlib.Algebra.Ring.Equiv
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.ZMod.QuotientRing
public import Mathlib.RingTheory.Coprime.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Algebra.Ring.Parity
import ReutenauerFactorization
import ShorAndStrongTriangle

/-!
# Solution: Finite Noncompletion of Shor's Code and Sharp Triangle Violations

Unconditional (`sorry`-free) proof module matching `Challenge.lean` exactly,
bridging the standalone `ShorAndStrongTrianglePalomar` definitions to
`ShorAndStrongTriangle` and `ReutenauerFactorization`.
-/

@[expose] public section

namespace ShorAndStrongTrianglePalomar

/-! ### Binary Alphabet, Codes, and Formal Word Series -/

/-- Canonical two-letter alphabet `{a, b}`. -/
inductive AB : Type
  | a
  | b

/-- Number of `b` letters in a binary word. -/
def bCount (w : List AB) : ℕ :=
  match w with
  | [] => 0
  | .a :: ws => bCount ws
  | .b :: ws => bCount ws + 1

/-- Bayonet word `a^i b a^j` over any alphabet with letters `a, b`. -/
def bayonetWord {A : Type*} (a b : A) (i j : ℕ) : List A :=
  List.replicate i a ++ [b] ++ List.replicate j a

/-- A set `X ⊆ A*` is a (uniquely decipherable) code. -/
def IsCode {A : Type*} (X : Set (List A)) : Prop :=
  (∀ x ∈ X, x ≠ []) ∧
    ∀ ws₁ ws₂ : List (List A),
      (∀ x ∈ ws₁, x ∈ X) → (∀ x ∈ ws₂, x ∈ X) → ws₁.flatten = ws₂.flatten → ws₁ = ws₂

/-- A code `C ⊆ A*` is maximal if no strictly larger subset of `A*` is a code. -/
def IsMaximalCode {A : Type*} (C : Set (List A)) : Prop :=
  IsCode C ∧ ∀ C' : Set (List A), IsCode C' → C ⊆ C' → C' = C

/-- Noncommutative formal power series over `A` with integer coefficients. -/
abbrev WordSeries (A : Type*) := List A → ℤ

/-- Multiplicative identity `1 = ε`. -/
def wsOne {A : Type*} : WordSeries A :=
  fun w => match w with | [] => 1 | _ :: _ => 0

/-- Pointwise subtraction `F - G`. -/
def wsSub {A : Type*} (F G : WordSeries A) : WordSeries A :=
  fun w => F w - G w

/-- Characteristic series of a language `L ⊆ A*`. -/
noncomputable def wsChar {A : Type*} (L : Set (List A)) : WordSeries A :=
  fun w => @ite ℤ (w ∈ L) (Classical.propDecidable _) 1 0

/-- Alphabet sum `∑_{a ∈ A} a` (indicator of length-1 words). -/
def wsAlpha (A : Type*) : WordSeries A :=
  fun w => match w with | [_] => 1 | _ => 0

/-- Cauchy product `(F * G)[w] = ∑_{i=0}^{|w|} F[w.take i] * G[w.drop i]`. -/
def wsMul {A : Type*} (F G : WordSeries A) : WordSeries A :=
  fun w => ∑ i : Fin (w.length + 1), F (w.take i) * G (w.drop i)

/-- Support `{w | F w ≠ 0}` of a formal word series. -/
def wsSupport {A : Type*} (F : WordSeries A) : Set (List A) :=
  {w | F w ≠ 0}

/-! ### Bayonet Tables and Complete Bayonet Codes (CBC) -/

/-- A bayonet cell `(i, j)` representing `a^i b a^j`. -/
abbrev Cell := ℕ × ℕ

/-- A binary word encoded as `List Bool` (`false = a`, `true = b`). -/
abbrev Word := List Bool

/-- A unary or mixed bayonet token. -/
inductive Token where
  | unary
  | mixed (p : Cell)

/-- Run of `n` copies of `a` (`false`). -/
def run (n : ℕ) : Word := List.replicate n false

/-- Render a token of order `n` into a binary word. -/
def renderToken (n : ℕ) : Token → Word
  | .unary => run n
  | .mixed (i, j) => run i ++ true :: run j

/-- Mixed bayonet words `a^i b a^j` corresponding to cells in `T`. -/
def mixedWords (T : List Cell) : List Word :=
  T.map (fun p => renderToken 0 (.mixed p))

/-- Complete dictionary `{a^n} ∪ {a^i b a^j | (i, j) ∈ T}`. -/
def dictionary (n : ℕ) (T : List Cell) : List Word :=
  renderToken n .unary :: mixedWords T

/-- Unique decipherability of a literal finite dictionary. -/
def LiteralUD (dict : List Word) : Prop :=
  ∀ xs ys : List Word, (∀ x ∈ xs, x ∈ dict) → (∀ y ∈ ys, y ∈ dict) →
    xs.flatten = ys.flatten → xs = ys

/-- A complete bayonet code (CBC) of order `n` represented by its residue table `T`. -/
def IsCBC (n : ℕ) (T : List Cell) : Prop :=
  0 < n ∧
    (∀ p ∈ T, p.1 < n ∧ p.2 < n) ∧
    (mixedWords T).Nodup ∧ (mixedWords T).length = n ∧
    LiteralUD (dictionary n T)

/-- Literal words of length at most `cutoff` in the dictionary of `(n, T)`. -/
def shortLiteral (n : ℕ) (T : List Cell) (cutoff : ℕ) : List Word :=
  (dictionary n T).filter (fun w => w.length ≤ cutoff)

/-- Short cells in a finite set `T` counted by literal length `i + j + 1 ≤ k`. -/
def shortCells (k : ℕ) (T : Finset Cell) : Finset Cell :=
  T.filter (fun p => p.1 + p.2 + 1 ≤ k)

/-! ### ZMod Gap Joins, Rectangle Partitions, and Closures -/

/-- Map a natural-number cell list to residues modulo `n`. -/
def toZModTable (n : ℕ) (T : List Cell) : Finset (ZMod n × ZMod n) :=
  T.foldr (fun q acc => insert ((q.1 : ZMod n), (q.2 : ZMod n)) acc) ∅

/-- Canonical representative list of a `ZMod n` table. -/
noncomputable def listOfZModTable (n : ℕ) (T : Finset (ZMod n × ZMod n)) : List Cell :=
  T.toList.map (fun p => (p.1.val, p.2.val))

/-- A `Finset (ZMod n × ZMod n)` is a CBC of order `n`. -/
def IsZModCBC (n : ℕ) (T : Finset (ZMod n × ZMod n)) : Prop :=
  IsCBC n (listOfZModTable n T)

/-- Direct-sum additive tiling `A ⊕ B = G` in an additive commutative group. -/
def AddTiling {G : Type*} [AddCommGroup G] (A B : Finset G) : Prop :=
  ∀ g : G, ∃! p : G × G, p.1 ∈ A ∧ p.2 ∈ B ∧ p.1 + p.2 = g

/-- Direct-sum tiling `U ⊕ V = ZMod n`. -/
def ZModTiling (n : ℕ) (U V : Finset (ZMod n)) : Prop :=
  ∀ g : ZMod n, ∃! p : ZMod n × ZMod n, p.1 ∈ U ∧ p.2 ∈ V ∧ p.1 + p.2 = g

/-- Gap join `S *_g T := {(i, j') | ∃ j i', (i, j) ∈ S ∧ (i', j') ∈ T ∧ j + i' = g}`. -/
def gapJoin {n : ℕ} (S T : Finset (ZMod n × ZMod n)) (g : ZMod n) :
    Finset (ZMod n × ZMod n) :=
  ((S ×ˢ T).filter (fun p => p.1.2 + p.2.1 = g)).image (fun p => (p.1.1, p.2.2))

/-- Right-visible tail set `R_c(T) := {j | ∃ i, (i, j) ∈ T ∧ c - i ∈ P}`. -/
def rightVisible {n : ℕ} (P : Finset (ZMod n)) (T : Finset (ZMod n × ZMod n)) (c : ZMod n) :
    Finset (ZMod n) :=
  (T.filter (fun p => c - p.1 ∈ P)).image Prod.snd

/-- Left-visible lead set `L_e(U) := {i | ∃ j, (i, j) ∈ U ∧ e - j ∈ Q}`. -/
def leftVisible {n : ℕ} (Q : Finset (ZMod n)) (U : Finset (ZMod n × ZMod n)) (e : ZMod n) :
    Finset (ZMod n) :=
  (U.filter (fun p => e - p.2 ∈ Q)).image Prod.fst

/-- Rectangle partition: `{(i + P) × (j + Q) | (i, j) ∈ T}` partitions `ZMod n × ZMod n`. -/
def IsRectPartition {n : ℕ} (P Q : Finset (ZMod n)) (T : Finset (ZMod n × ZMod n)) : Prop :=
  ∀ x y : ZMod n, ∃! t : ZMod n × ZMod n, t ∈ T ∧ x - t.1 ∈ P ∧ y - t.2 ∈ Q

/-- Unique representation property for a gap join `gapJoin S U g`. -/
def HasUniqueJoin {n : ℕ} (S U : Finset (ZMod n × ZMod n)) (g : ZMod n) : Prop :=
  ∀ i j₁ j₂ i'₁ i'₂ j' : ZMod n,
    (i, j₁) ∈ S → (i'₁, j') ∈ U → j₁ + i'₁ = g →
    (i, j₂) ∈ S → (i'₂, j') ∈ U → j₂ + i'₂ = g →
    j₁ = j₂ ∧ i'₁ = i'₂

/-- Inductive closure of `toZModTable n T₀` under all gap joins. -/
inductive JoinClosure {n : ℕ} (T₀ : List Cell) : Finset (ZMod n × ZMod n) → Prop where
  | base : JoinClosure T₀ (toZModTable n T₀)
  | join {S U : Finset (ZMod n × ZMod n)} :
      JoinClosure T₀ S → JoinClosure T₀ U → ∀ g : ZMod n, JoinClosure T₀ (gapJoin S U g)

/-- Dilate the trailing (right) coordinate by `u : ℕ`. -/
def dilateRight {n : ℕ} (u : ℕ) (T : Finset (ZMod n × ZMod n)) : Finset (ZMod n × ZMod n) :=
  T.image (fun p => (p.1, (u : ZMod n) * p.2))

/-- Dilate the leading (left) coordinate by `v : ℕ`. -/
def dilateLeft {n : ℕ} (v : ℕ) (T : Finset (ZMod n × ZMod n)) : Finset (ZMod n × ZMod n) :=
  T.image (fun p => ((v : ZMod n) * p.1, p.2))

/-- Cordero closure generated by gap joins and coprime right/left dilations. -/
inductive FullClosure {n : ℕ} (T₀ : List Cell) (P Q : Finset (ZMod n)) :
    Finset (ZMod n × ZMod n) → Prop where
  | ofJoin {T : Finset (ZMod n × ZMod n)} : JoinClosure T₀ T → FullClosure T₀ P Q T
  | join {S U : Finset (ZMod n × ZMod n)} :
      FullClosure T₀ P Q S → FullClosure T₀ P Q U → ∀ g : ZMod n,
        FullClosure T₀ P Q (gapJoin S U g)
  | dilateR {T : Finset (ZMod n × ZMod n)} {u : ℕ} :
      FullClosure T₀ P Q T → Nat.Coprime u P.card → FullClosure T₀ P Q (dilateRight u T)
  | dilateL {T : Finset (ZMod n × ZMod n)} {v : ℕ} :
      FullClosure T₀ P Q T → Nat.Coprime v Q.card → FullClosure T₀ P Q (dilateLeft v T)

/-! ### Parity Decomposition, CRT Splitting, and Obstruction Data -/

/-- Even-residue subset of `U ⊆ ZMod n`. -/
def evenPart {n : ℕ} (U : Finset (ZMod n)) : Finset (ZMod n) :=
  U.filter (fun x => x.val % 2 = 0)

/-- Odd-residue subset of `U ⊆ ZMod n`. -/
def oddPart {n : ℕ} (U : Finset (ZMod n)) : Finset (ZMod n) :=
  U.filter (fun x => x.val % 2 = 1)

/-- A subset of `ZMod n` is parity balanced if its even and odd parts have equal cardinality. -/
def IsParityBalanced {n : ℕ} (U : Finset (ZMod n)) : Prop :=
  (evenPart U).card = (oddPart U).card

/-- Odd part `m / 2^{v_2(m)}` of a natural number `m`. -/
def oddPartNat (m : ℕ) : ℕ := m / 2 ^ (m.factorization 2)

/-- Ring equivalence `ZMod (2^k * r) ≃+* ZMod r × ZMod (2^k)` for odd `r`. -/
noncomputable def crtProdEquiv (k r : ℕ) (hr : Odd r) :
    ZMod (2 ^ k * r) ≃+* ZMod r × ZMod (2 ^ k) :=
  letI : NeZero r := ⟨hr.pos.ne'⟩
  (ZMod.ringEquivCongr (mul_comm (2 ^ k) r)).trans
    (ZMod.chineseRemainder ((Nat.coprime_two_right.mpr hr).pow_right k))

/-- Parity half-slice of `A ⊆ ZMod r × ZMod (2^{q+1})` selected by bit `b`. -/
def halfSlice {r q : ℕ} (b : ℕ) (A : Finset (ZMod r × ZMod (2 ^ (q + 1)))) :
    Finset (ZMod r × ZMod (2 ^ q)) :=
  (A.filter (fun x => x.2.val % 2 = b)).image
    (fun x => (x.1, ((x.2.val / 2 : ℕ) : ZMod (2 ^ q))))

/-- Positive differences of leading exponents in the same column `j`. -/
def leadDiffs (B : Set Cell) : Set ℕ :=
  { d : ℕ | ∃ i₁ i₂ j : ℕ, (i₁, j) ∈ B ∧ (i₂, j) ∈ B ∧ i₁ = i₂ + d ∧ 0 < d }

/-- Positive differences of trailing exponents in the same row `i`. -/
def tailDiffs (B : Set Cell) : Set ℕ :=
  { d : ℕ | ∃ i j₁ j₂ : ℕ, (i, j₁) ∈ B ∧ (i, j₂) ∈ B ∧ j₁ = j₂ + d ∧ 0 < d }

/-- Five-word Shor family for `h ≥ 3`. -/
def shorFive (h : ℕ) : Set Cell :=
  {(0, 0), (3, 0), (2 ^ h, 0), (0, 1), (0, 7)}

/-- Shor's 16-word bayonet code exponent pairs. -/
def shor16List : List Cell :=
  [(0, 0), (0, 1), (0, 7), (0, 13), (0, 14),
   (3, 0), (3, 2), (3, 4), (3, 6),
   (8, 0), (8, 2), (8, 4), (8, 6),
   (11, 0), (11, 1), (11, 2)]

/-- Shared 9 bayonet words common to all 38 `Y`-codes in Cordero's catalogue. -/
def yCommon : List Cell :=
  [(0, 1), (0, 7), (0, 13), (0, 14), (8, 2), (8, 4), (8, 6), (11, 1), (11, 2)]

/-- Exponent-pair lists of all 66 Cordero catalogue codes (`Y1..Y38`, `Z1..Z25`, `P1..P3`). -/
def catalogue66Cells : List (List Cell) :=
  [yCommon ++ [(0, 0), (3, 0), (3, 2), (3, 4), (3, 6), (8, 0), (11, 0)],
   yCommon ++ [(0, 0), (3, 0), (3, 2), (3, 4), (3, 6), (8, 0), (11, 3)],
   yCommon ++ [(0, 0), (3, 0), (3, 4), (3, 6), (3, 10), (8, 0), (11, 0)],
   yCommon ++ [(0, 0), (3, 0), (3, 4), (3, 6), (3, 10), (8, 0), (11, 3)],
   yCommon ++ [(0, 0), (3, 1), (3, 3), (3, 5), (3, 7), (8, 0), (11, 0)],
   yCommon ++ [(0, 0), (3, 1), (3, 3), (3, 5), (3, 7), (8, 0), (11, 3)],
   yCommon ++ [(0, 0), (3, 1), (3, 5), (3, 7), (3, 11), (8, 0), (11, 0)],
   yCommon ++ [(0, 0), (3, 1), (3, 5), (3, 7), (3, 11), (8, 0), (11, 3)],
   yCommon ++ [(0, 0), (3, 2), (3, 4), (3, 6), (3, 8), (8, 0), (11, 0)],
   yCommon ++ [(0, 0), (3, 2), (3, 4), (3, 6), (3, 8), (8, 0), (11, 3)],
   yCommon ++ [(0, 0), (3, 3), (3, 5), (3, 7), (3, 9), (8, 0), (11, 0)],
   yCommon ++ [(0, 0), (3, 3), (3, 5), (3, 7), (3, 9), (8, 0), (11, 3)],
   yCommon ++ [(0, 0), (3, 4), (3, 6), (3, 8), (3, 10), (8, 0), (11, 0)],
   yCommon ++ [(0, 0), (3, 4), (3, 6), (3, 8), (3, 10), (8, 0), (11, 3)],
   yCommon ++ [(0, 0), (3, 5), (3, 7), (3, 9), (3, 11), (8, 0), (11, 0)],
   yCommon ++ [(0, 0), (3, 5), (3, 7), (3, 9), (3, 11), (8, 0), (11, 3)],
   yCommon ++ [(1, 0), (3, 2), (3, 4), (3, 6), (4, 0), (9, 0), (12, 0)],
   yCommon ++ [(1, 0), (3, 4), (3, 6), (3, 10), (4, 0), (9, 0), (12, 0)],
   yCommon ++ [(2, 0), (3, 2), (3, 4), (3, 6), (5, 0), (10, 0), (13, 0)],
   yCommon ++ [(2, 0), (3, 2), (3, 4), (3, 6), (5, 8), (10, 0), (13, 0)],
   yCommon ++ [(2, 0), (3, 4), (3, 6), (3, 10), (5, 0), (10, 0), (13, 0)],
   yCommon ++ [(2, 0), (3, 4), (3, 6), (3, 10), (5, 8), (10, 0), (13, 0)],
   yCommon ++ [(3, 0), (3, 2), (3, 4), (3, 6), (6, 0), (11, 0), (14, 0)],
   yCommon ++ [(3, 0), (3, 2), (3, 4), (3, 6), (6, 0), (11, 3), (14, 0)],
   yCommon ++ [(3, 0), (3, 4), (3, 6), (3, 10), (6, 0), (11, 0), (14, 0)],
   yCommon ++ [(3, 0), (3, 4), (3, 6), (3, 10), (6, 0), (11, 3), (14, 0)],
   yCommon ++ [(3, 1), (3, 3), (3, 5), (3, 7), (6, 0), (11, 0), (14, 0)],
   yCommon ++ [(3, 1), (3, 3), (3, 5), (3, 7), (6, 0), (11, 3), (14, 0)],
   yCommon ++ [(3, 1), (3, 5), (3, 7), (3, 11), (6, 0), (11, 0), (14, 0)],
   yCommon ++ [(3, 1), (3, 5), (3, 7), (3, 11), (6, 0), (11, 3), (14, 0)],
   yCommon ++ [(3, 2), (3, 4), (3, 6), (3, 8), (6, 0), (11, 0), (14, 0)],
   yCommon ++ [(3, 2), (3, 4), (3, 6), (3, 8), (6, 0), (11, 3), (14, 0)],
   yCommon ++ [(3, 3), (3, 5), (3, 7), (3, 9), (6, 0), (11, 0), (14, 0)],
   yCommon ++ [(3, 3), (3, 5), (3, 7), (3, 9), (6, 0), (11, 3), (14, 0)],
   yCommon ++ [(3, 4), (3, 6), (3, 8), (3, 10), (6, 0), (11, 0), (14, 0)],
   yCommon ++ [(3, 4), (3, 6), (3, 8), (3, 10), (6, 0), (11, 3), (14, 0)],
   yCommon ++ [(3, 5), (3, 7), (3, 9), (3, 11), (6, 0), (11, 0), (14, 0)],
   yCommon ++ [(3, 5), (3, 7), (3, 9), (3, 11), (6, 0), (11, 3), (14, 0)],
   [(0, 0), (0, 1), (0, 2), (0, 11), (0, 12), (3, 11), (3, 12), (5, 0), (5, 1), (5, 2), (8, 0), (8, 2), (8, 4), (8, 6), (13, 0), (13, 1), (13, 2)],
   [(0, 0), (0, 1), (0, 2), (0, 11), (0, 12), (3, 11), (3, 12), (5, 0), (5, 1), (5, 2), (8, 1), (8, 3), (8, 5), (8, 7), (13, 0), (13, 1), (13, 2)],
   [(0, 0), (0, 1), (0, 2), (0, 11), (0, 12), (3, 11), (3, 12), (5, 0), (5, 1), (5, 10), (8, 0), (8, 2), (8, 4), (8, 6), (13, 0), (13, 1), (13, 2)],
   [(0, 0), (0, 1), (0, 2), (0, 11), (0, 12), (3, 11), (3, 12), (5, 0), (5, 1), (5, 10), (8, 1), (8, 3), (8, 5), (8, 7), (13, 0), (13, 1), (13, 2)],
   [(0, 0), (0, 1), (0, 10), (0, 11), (0, 12), (3, 11), (3, 12), (5, 0), (5, 1), (5, 2), (8, 0), (8, 2), (8, 4), (8, 6), (13, 0), (13, 1), (13, 2)],
   [(0, 0), (0, 1), (0, 10), (0, 11), (0, 12), (3, 11), (3, 12), (5, 0), (5, 1), (5, 2), (8, 1), (8, 3), (8, 5), (8, 7), (13, 0), (13, 1), (13, 2)],
   [(0, 0), (0, 1), (0, 10), (0, 11), (0, 12), (3, 11), (3, 12), (5, 0), (5, 1), (5, 10), (8, 0), (8, 2), (8, 4), (8, 6), (13, 0), (13, 1), (13, 2)],
   [(0, 0), (0, 1), (0, 10), (0, 11), (0, 12), (3, 11), (3, 12), (5, 0), (5, 1), (5, 10), (8, 1), (8, 3), (8, 5), (8, 7), (13, 0), (13, 1), (13, 2)],
   [(0, 0), (0, 2), (0, 11), (0, 12), (1, 1), (3, 11), (3, 12), (5, 0), (5, 2), (6, 1), (8, 3), (8, 5), (8, 7), (9, 1), (13, 0), (13, 2), (14, 1)],
   [(0, 0), (0, 2), (0, 11), (0, 12), (1, 1), (3, 11), (3, 12), (5, 0), (5, 10), (6, 1), (8, 3), (8, 5), (8, 7), (9, 1), (13, 0), (13, 2), (14, 1)],
   [(0, 1), (0, 2), (0, 3), (0, 12), (0, 13), (3, 11), (3, 12), (5, 0), (5, 1), (5, 2), (8, 0), (8, 2), (8, 4), (8, 6), (13, 0), (13, 1), (13, 2)],
   [(0, 1), (0, 2), (0, 3), (0, 12), (0, 13), (3, 11), (3, 12), (5, 0), (5, 1), (5, 2), (8, 1), (8, 3), (8, 5), (8, 7), (13, 0), (13, 1), (13, 2)],
   [(0, 1), (0, 2), (0, 3), (0, 12), (0, 13), (3, 11), (3, 12), (5, 0), (5, 1), (5, 10), (8, 0), (8, 2), (8, 4), (8, 6), (13, 0), (13, 1), (13, 2)],
   [(0, 1), (0, 2), (0, 3), (0, 12), (0, 13), (3, 11), (3, 12), (5, 0), (5, 1), (5, 10), (8, 1), (8, 3), (8, 5), (8, 7), (13, 0), (13, 1), (13, 2)],
   [(0, 1), (0, 2), (0, 11), (0, 12), (0, 13), (3, 11), (3, 12), (5, 0), (5, 1), (5, 2), (8, 0), (8, 2), (8, 4), (8, 6), (13, 0), (13, 1), (13, 2)],
   [(0, 1), (0, 2), (0, 11), (0, 12), (0, 13), (3, 11), (3, 12), (5, 0), (5, 1), (5, 2), (8, 1), (8, 3), (8, 5), (8, 7), (13, 0), (13, 1), (13, 2)],
   [(0, 1), (0, 2), (0, 11), (0, 12), (0, 13), (3, 11), (3, 12), (5, 0), (5, 1), (5, 10), (8, 0), (8, 2), (8, 4), (8, 6), (13, 0), (13, 1), (13, 2)],
   [(0, 1), (0, 2), (0, 11), (0, 12), (0, 13), (3, 11), (3, 12), (5, 0), (5, 1), (5, 10), (8, 1), (8, 3), (8, 5), (8, 7), (13, 0), (13, 1), (13, 2)],
   [(0, 1), (0, 2), (0, 11), (0, 12), (1, 0), (3, 11), (3, 12), (5, 1), (5, 2), (6, 0), (8, 2), (8, 4), (8, 6), (9, 0), (13, 1), (13, 2), (14, 0)],
   [(0, 1), (0, 2), (0, 11), (0, 12), (1, 0), (3, 11), (3, 12), (5, 1), (5, 10), (6, 0), (8, 2), (8, 4), (8, 6), (9, 0), (13, 1), (13, 2), (14, 0)],
   [(0, 1), (0, 2), (0, 11), (0, 12), (1, 13), (3, 11), (3, 12), (5, 1), (5, 2), (6, 0), (8, 2), (8, 4), (8, 6), (9, 0), (13, 1), (13, 2), (14, 0)],
   [(0, 1), (0, 2), (0, 11), (0, 12), (2, 0), (3, 11), (3, 12), (5, 1), (5, 2), (7, 0), (8, 2), (8, 4), (8, 6), (10, 0), (13, 1), (13, 2), (15, 0)],
   [(0, 1), (0, 2), (0, 11), (0, 12), (2, 0), (3, 11), (3, 12), (5, 1), (5, 10), (7, 0), (8, 2), (8, 4), (8, 6), (10, 0), (13, 1), (13, 2), (15, 0)],
   [(0, 1), (0, 2), (0, 11), (0, 12), (2, 13), (3, 11), (3, 12), (5, 1), (5, 2), (7, 0), (8, 2), (8, 4), (8, 6), (10, 0), (13, 1), (13, 2), (15, 0)],
   [(0, 1), (0, 2), (0, 11), (0, 12), (2, 13), (3, 11), (3, 12), (5, 1), (5, 10), (7, 0), (8, 2), (8, 4), (8, 6), (10, 0), (13, 1), (13, 2), (15, 0)],
   [(0, 1), (0, 2), (0, 3), (0, 12), (0, 13), (3, 12), (3, 13), (5, 1), (5, 2), (5, 11), (8, 0), (8, 2), (8, 4), (8, 6), (13, 1), (13, 2), (13, 3), (16, 0)],
   [(0, 1), (0, 2), (0, 3), (0, 12), (0, 13), (3, 12), (3, 13), (5, 1), (5, 2), (5, 11), (8, 1), (8, 3), (8, 5), (8, 7), (13, 1), (13, 2), (13, 3), (16, 0)],
   [(0, 1), (0, 2), (0, 3), (0, 12), (0, 13), (3, 12), (3, 13), (5, 1), (5, 2), (5, 11), (8, 2), (8, 4), (8, 6), (8, 8), (13, 1), (13, 2), (13, 3), (16, 0)]]

/-! ### Four 13-Word Seeds `X1..X4` -/

/-- Index of the four 13-word bayonet seeds `X1`, `X2`, `X3`, `X4`. -/
inductive Variant where
  | base
  | rowZero
  | columnOne
  | columnTwo

/-- The 13 `(i, j)` exponent pairs of `X1`. -/
def X1Pairs : List Cell :=
  [(0, 0), (0, 2), (0, 8), (0, 10), (1, 8), (1, 10),
   (4, 0), (4, 2), (5, 0), (5, 3), (5, 6), (9, 0), (9, 2)]

/-- The 13 `(i, j)` exponent pairs of sparse `X2`. -/
def X2Pairs : List Cell :=
  [(0, 1), (0, 3), (0, 9), (0, 11), (1, 8), (1, 10),
   (4, 0), (4, 2), (5, 0), (5, 3), (5, 6), (9, 0), (9, 2)]

/-- The 13 `(i, j)` exponent pairs of `X3`. -/
def X3Pairs : List Cell :=
  [(0, 2), (0, 8), (0, 10), (1, 0), (1, 8), (1, 10),
   (4, 2), (5, 0), (5, 3), (5, 6), (6, 0), (9, 2), (10, 0)]

/-- The 13 `(i, j)` exponent pairs of `X4`. -/
def X4Pairs : List Cell :=
  [(0, 2), (0, 8), (0, 10), (1, 8), (1, 10), (2, 0),
   (4, 2), (5, 3), (5, 6), (6, 0), (7, 0), (9, 2), (11, 0)]

/-- Unified indexing of the four 13-word seeds. -/
def xPairs : Variant → List Cell
  | .base => X1Pairs
  | .rowZero => X2Pairs
  | .columnOne => X3Pairs
  | .columnTwo => X4Pairs

/-- Concrete 13-word seed `X2` over `AB = {a, b}`. -/
def X2 : List (List AB) :=
  X2Pairs.map (fun ij => bayonetWord AB.a AB.b ij.1 ij.2)

/-! ### Internal Bridge Lemmas -/

private def abToLib : AB → BinaryNonfreeFactorization.AB
  | .a => .a
  | .b => .b

private def abFromLib : BinaryNonfreeFactorization.AB → AB
  | .a => .a
  | .b => .b

private theorem abToLib_fromLib (x : BinaryNonfreeFactorization.AB) : abToLib (abFromLib x) = x := by
  cases x <;> rfl

private theorem abFromLib_toLib (x : AB) : abFromLib (abToLib x) = x := by
  cases x <;> rfl

private def abEquiv : AB ≃ BinaryNonfreeFactorization.AB where
  toFun := abToLib
  invFun := abFromLib
  left_inv := abFromLib_toLib
  right_inv := abToLib_fromLib

private def wordToLib (w : List AB) : List BinaryNonfreeFactorization.AB :=
  w.map abToLib

private def wordFromLib (w : List BinaryNonfreeFactorization.AB) : List AB :=
  w.map abFromLib

private theorem wordToLib_fromLib (w : List BinaryNonfreeFactorization.AB) : wordToLib (wordFromLib w) = w := by
  simp [wordToLib, wordFromLib, List.map_map, Function.comp_def, abToLib_fromLib]

private theorem wordFromLib_toLib (w : List AB) : wordFromLib (wordToLib w) = w := by
  simp [wordToLib, wordFromLib, List.map_map, Function.comp_def, abFromLib_toLib]

private theorem wordToLib_injective : Function.Injective wordToLib :=
  Function.LeftInverse.injective wordFromLib_toLib

private theorem wordFromLib_injective : Function.Injective wordFromLib :=
  Function.LeftInverse.injective wordToLib_fromLib

private theorem isCode_image_map {α β : Type*} {f : α → β} (hf : Function.Injective f)
    {X : Set (List α)} (hX : IsCode X) : IsCode ((List.map f) '' X) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    simp [hX.1 x hx]
  · intro ws₁ ws₂ h1 h2 hflat
    have lift : ∀ ws : List (List β), (∀ w ∈ ws, w ∈ (List.map f) '' X) →
        ∃ us : List (List α), (∀ u ∈ us, u ∈ X) ∧ us.map (List.map f) = ws := by
      intro ws hws
      induction ws with
      | nil => exact ⟨[], by simp, rfl⟩
      | cons w ws ih =>
        obtain ⟨u, hu, rfl⟩ := hws w (by simp)
        obtain ⟨us, hus, rfl⟩ := ih (fun v hv => hws v (by simp [hv]))
        exact ⟨u :: us, by intro z hz; rcases List.mem_cons.mp hz with rfl | hz; exact hu; exact hus z hz, rfl⟩
    obtain ⟨us₁, hus₁, rfl⟩ := lift ws₁ h1
    obtain ⟨us₂, hus₂, rfl⟩ := lift ws₂ h2
    have hmap : (us₁.flatten).map f = (us₂.flatten).map f := by
      simpa only [List.map_flatten] using hflat
    have heq : us₁.flatten = us₂.flatten := List.map_injective_iff.mpr hf hmap
    rw [hX.2 us₁ us₂ hus₁ hus₂ heq]

private theorem isCode_iff_lib {A : Type*} (X : Set (List A)) :
    IsCode X ↔ BinaryNonfreeFactorization.IsCode X := Iff.rfl

private theorem isMaximalCode_iff_lib {A : Type*} (C : Set (List A)) :
    IsMaximalCode C ↔ BoundedCodeFactors.IsMaximalCode C := Iff.rfl

private theorem isMaximalCode_wordToLib {C : Set (List AB)} (hC : IsMaximalCode C) :
    BoundedCodeFactors.IsMaximalCode (wordToLib '' C) := by
  refine ⟨isCode_image_map abEquiv.injective hC.1, ?_⟩
  intro C' hC' hsub
  have hpre_code : IsCode (wordFromLib '' C') := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨w, hw, rfl⟩; intro hnil; exact hC'.1 w hw (by simpa [wordFromLib] using hnil)
    · intro ws₁ ws₂ h1 h2 hflat
      have hsub_back : ∀ ws : List (List AB), (∀ w ∈ ws, w ∈ wordFromLib '' C') →
          ∃ us : List (List BinaryNonfreeFactorization.AB), (∀ u ∈ us, u ∈ C') ∧ us.map wordFromLib = ws := by
        intro ws hws
        induction ws with
        | nil => exact ⟨[], by simp, rfl⟩
        | cons w ws ih =>
          obtain ⟨u, hu, rfl⟩ := hws w (by simp)
          obtain ⟨us, hus, rfl⟩ := ih (fun v hv => hws v (by simp [hv]))
          exact ⟨u :: us, by intro z hz; rcases List.mem_cons.mp hz with rfl | hz; exact hu; exact hus z hz, rfl⟩
      obtain ⟨us₁, hus₁, rfl⟩ := hsub_back ws₁ h1
      obtain ⟨us₂, hus₂, rfl⟩ := hsub_back ws₂ h2
      have hflat' : us₁.flatten.map abFromLib = us₂.flatten.map abFromLib := by
        have h : (us₁.map (List.map abFromLib)).flatten = (us₂.map (List.map abFromLib)).flatten := hflat
        simpa only [List.map_flatten] using h
      have heq := hC'.2 us₁ us₂ hus₁ hus₂ (List.map_injective_iff.mpr abEquiv.symm.injective hflat')
      rw [heq]
  have hC_sub : C ⊆ wordFromLib '' C' := by
    intro w hw
    exact ⟨wordToLib w, hsub ⟨w, hw, rfl⟩, wordFromLib_toLib w⟩
  have heq : wordFromLib '' C' = C := hC.2 _ hpre_code hC_sub
  ext w
  constructor
  · intro hw
    have : wordFromLib w ∈ C := heq ▸ ⟨w, hw, rfl⟩
    exact ⟨wordFromLib w, this, wordToLib_fromLib w⟩
  · intro hw; exact hsub hw

private theorem bCount_eq_lib (w : List AB) :
    bCount w = ShorAndStrongTriangle.bCount (wordToLib w) := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> simp [bCount, wordToLib, abToLib, ShorAndStrongTriangle.bCount, ih]

private theorem bayonetWord_eq_lib {A : Type*} (a b : A) (i j : ℕ) :
    bayonetWord a b i j = ShorAndStrongTriangle.bayonetWord a b i j := rfl

private theorem wordToLib_bayonet (i j : ℕ) :
    wordToLib (bayonetWord AB.a AB.b i j) =
      ShorAndStrongTriangle.bayonetWord BinaryNonfreeFactorization.AB.a BinaryNonfreeFactorization.AB.b i j := by
  simp [wordToLib, bayonetWord, ShorAndStrongTriangle.bayonetWord, abToLib]

private theorem X2_eq_lib : wordToLib '' {w | w ∈ X2} = {w | w ∈ ShorAndStrongTriangle.X2} := by
  ext w
  simp only [Set.mem_image, Set.mem_ofPred_eq, X2, ShorAndStrongTriangle.X2,
    X2Pairs, ShorAndStrongTriangle.X2Pairs, List.mem_map]
  constructor
  · rintro ⟨_, ⟨ij, hij, rfl⟩, rfl⟩
    exact ⟨ij, hij, (wordToLib_bayonet ij.1 ij.2).symm⟩
  · rintro ⟨ij, hij, rfl⟩
    exact ⟨bayonetWord AB.a AB.b ij.1 ij.2, ⟨ij, hij, rfl⟩, wordToLib_bayonet ij.1 ij.2⟩

private theorem mixedWords_eq_lib (n : ℕ) (T : List Cell) :
    mixedWords T = Bayonet.mixedWords n T := by
  simp [mixedWords, Bayonet.mixedWords, renderToken, Bayonet.renderToken, run, Bayonet.run]

private theorem dictionary_eq_lib (n : ℕ) (T : List Cell) :
    dictionary n T = Bayonet.dictionary n T := by
  simp [dictionary, Bayonet.dictionary, renderToken, Bayonet.renderToken, run, Bayonet.run, mixedWords_eq_lib n T]

private theorem isCBC_iff_lib (n : ℕ) (T : List Cell) :
    IsCBC n T ↔ Bayonet.IsCBC n T := by
  simp only [IsCBC, Bayonet.IsCBC, mixedWords_eq_lib n T, LiteralUD, Bayonet.LiteralUD, dictionary_eq_lib n T]

private theorem shortLiteral_eq_lib (n : ℕ) (T : List Cell) (k : ℕ) :
    shortLiteral n T k = Bayonet.shortLiteral n T k := by
  simp only [shortLiteral, Bayonet.shortLiteral, dictionary_eq_lib n T]

private theorem shortCells_eq_lib (k : ℕ) (T : Finset Cell) :
    shortCells k T = ShorAndStrongTriangle.shortCells k T := rfl

private theorem toZModTable_eq_lib (n : ℕ) (T : List Cell) :
    toZModTable n T = ShorAndStrongTriangle.toZModTable n T := by
  induction T with
  | nil => rfl
  | cons q qs ih =>
    simp only [toZModTable, List.foldr_cons, ShorAndStrongTriangle.toZModTable, List.map_cons,
      List.toFinset_cons]
    exact congrArg (insert ((q.1 : ZMod n), (q.2 : ZMod n))) ih

private theorem listOfZModTable_eq_lib (n : ℕ) (T : Finset (ZMod n × ZMod n)) :
    listOfZModTable n T = ShorAndStrongTriangle.listOfZModTable n T := rfl

private theorem isZModCBC_iff_lib (n : ℕ) (T : Finset (ZMod n × ZMod n)) :
    IsZModCBC n T ↔ ShorAndStrongTriangle.IsZModCBC n T := by
  simp only [IsZModCBC, ShorAndStrongTriangle.IsZModCBC, isCBC_iff_lib, listOfZModTable_eq_lib]

private theorem joinClosure_iff_lib {n : ℕ} {T₀ : List Cell} {T : Finset (ZMod n × ZMod n)} :
    JoinClosure T₀ T ↔ ShorAndStrongTriangle.JoinClosure T₀ T := by
  constructor
  · intro h
    induction h with
    | base => rw [toZModTable_eq_lib]; exact .base
    | join _ _ g ih1 ih2 => exact .join ih1 ih2 g
  · intro h
    induction h with
    | base => rw [← toZModTable_eq_lib]; exact .base
    | join _ _ g ih1 ih2 => exact .join ih1 ih2 g

private theorem fullClosure_iff_lib {n : ℕ} {T₀ : List Cell} {P Q : Finset (ZMod n)}
    {T : Finset (ZMod n × ZMod n)} :
    FullClosure T₀ P Q T ↔ ShorAndStrongTriangle.FullClosure T₀ P Q T := by
  constructor
  · intro h
    induction h with
    | ofJoin hj => exact .ofJoin (joinClosure_iff_lib.mp hj)
    | join _ _ g ih1 ih2 => exact .join ih1 ih2 g
    | dilateR _ hu ih => exact .dilateR ih hu
    | dilateL _ hv ih => exact .dilateL ih hv
  · intro h
    induction h with
    | ofJoin hj => exact .ofJoin (joinClosure_iff_lib.mpr hj)
    | join _ _ g ih1 ih2 => exact .join ih1 ih2 g
    | dilateR _ hu ih => exact .dilateR ih hu
    | dilateL _ hv ih => exact .dilateL ih hv

private theorem crtProdEquiv_eq_lib (k r : ℕ) (hr : Odd r) :
    crtProdEquiv k r hr = ShorAndStrongTriangle.crtProdEquiv k r hr := rfl

private def variantToLib : Variant → Order144.Variant
  | .base => .base
  | .rowZero => .rowZero
  | .columnOne => .columnOne
  | .columnTwo => .columnTwo

private theorem xPairs_eq_lib (v : Variant) :
    xPairs v = ShorAndStrongTriangle.xPairs (variantToLib v) := by
  cases v <;> rfl

private theorem mem_catalogue66_of_mem_cells {cells : List Cell} (hmem : cells ∈ catalogue66Cells) :
    ∃ entry ∈ ShorAndStrongTriangle.catalogue66, entry.2.1 = cells := by
  have hcheck : catalogue66Cells = ShorAndStrongTriangle.catalogue66.map (fun e => e.2.1) := rfl
  rw [hcheck, List.mem_map] at hmem
  exact hmem

private theorem wsChar_eq_lib {A : Type*} (L : Set (List A)) :
    wsChar L = BoundedCodeFactors.wsChar L := by
  funext w
  simp only [wsChar, BoundedCodeFactors.wsChar]

private theorem wsOne_eq_lib {A : Type*} :
    (wsOne : WordSeries A) = BoundedCodeFactors.wsOne := by
  funext w; cases w <;> rfl

private theorem wsAlpha_eq_lib (A : Type*) :
    (wsAlpha A : WordSeries A) = BoundedCodeFactors.wsAlpha A := by
  funext w; cases w with | nil => rfl | cons _ xs => cases xs <;> rfl

/-! ### Target Theorem Proofs -/

theorem lemma_1_necessary {A : Type*} [Fintype A] {C : Set (List A)}
    (hCmax : IsMaximalCode C) (hCfin : C.Finite) {a b : A} (hab : a ≠ b) :
    ∃ n, 0 < n ∧ List.replicate n a ∈ C ∧
      (∀ m : ℕ, 1 ≤ m → List.replicate m a ∈ C → m = n) ∧
      ∃ T, IsCBC n T ∧
        (∀ i j : ℕ, bayonetWord a b i j ∈ C → (i % n, j % n) ∈ T) ∧
        ∀ p ∈ T, ∃! ij : ℕ × ℕ, bayonetWord a b ij.1 ij.2 ∈ C ∧ ij.1 % n = p.1 ∧ ij.2 % n = p.2 := by
  obtain ⟨n, hn, hrep, huniq, T, hCBC, hmem, hpre⟩ :=
    ShorAndStrongTriangle.lemma_1_necessary hCmax hCfin hab
  exact ⟨n, hn, hrep, huniq, T, (isCBC_iff_lib n T).mpr hCBC, hmem, hpre⟩

theorem lemma_2_common_border {n : ℕ} {T₀ : List Cell} (hT₀ : IsCBC n T₀) :
    (∀ {T : Finset (ZMod n × ZMod n)}, JoinClosure T₀ T → IsZModCBC n T ∧ T.card = n) ∧
    (∀ {S U : Finset (ZMod n × ZMod n)},
      JoinClosure T₀ S → JoinClosure T₀ U → ∀ g : ZMod n, HasUniqueJoin S U g) ∧
    ∃ P Q : Finset (ZMod n),
      0 ∈ P ∧ 0 ∈ Q ∧ ZModTiling n P Q ∧
      (∀ {T : Finset (ZMod n × ZMod n)}, JoinClosure T₀ T → IsRectPartition P Q T) ∧
      ∀ {T U : Finset (ZMod n × ZMod n)},
        JoinClosure T₀ T → JoinClosure T₀ U →
        ∀ c e : ZMod n,
          ZModTiling n (rightVisible P T c) (leftVisible Q U e) ∧
          (rightVisible P T c).card = P.card ∧
          (leftVisible Q U e).card = Q.card := by
  obtain ⟨h1, h2, P, Q, h0P, h0Q, htile, hPart, hVis⟩ :=
    ShorAndStrongTriangle.lemma_2_common_border ((isCBC_iff_lib n T₀).mp hT₀)
  refine ⟨fun hT => ?_, fun hS hU g => h2 (joinClosure_iff_lib.mp hS) (joinClosure_iff_lib.mp hU) g,
    P, Q, h0P, h0Q, htile, fun hT => hPart (joinClosure_iff_lib.mp hT),
    fun hT hU c e => hVis (joinClosure_iff_lib.mp hT) (joinClosure_iff_lib.mp hU) c e⟩
  have ⟨hc, hcard⟩ := h1 (joinClosure_iff_lib.mp hT)
  exact ⟨(isZModCBC_iff_lib n _).mpr hc, hcard⟩

theorem cordero_multiplier_closure {n : ℕ} {T₀ : List Cell} (hT₀ : IsCBC n T₀)
    {P Q : Finset (ZMod n)} (h0P : 0 ∈ P) (h0Q : 0 ∈ Q) (htile : ZModTiling n P Q)
    (hPart : ∀ {T : Finset (ZMod n × ZMod n)}, JoinClosure T₀ T → IsRectPartition P Q T)
    (hVis : ∀ {S U : Finset (ZMod n × ZMod n)},
      JoinClosure T₀ S → JoinClosure T₀ U →
      ∀ c e : ZMod n, ZModTiling n (rightVisible P S c) (leftVisible Q U e)) :
    (∀ {T : Finset (ZMod n × ZMod n)}, FullClosure T₀ P Q T → IsRectPartition P Q T ∧ T.card = n) ∧
    (∀ {S U : Finset (ZMod n × ZMod n)},
      FullClosure T₀ P Q S → FullClosure T₀ P Q U →
      ∀ c e : ZMod n,
        ZModTiling n (rightVisible P S c) (leftVisible Q U e) ∧
        (rightVisible P S c).card = P.card ∧
        (leftVisible Q U e).card = Q.card) ∧
    (∀ {S U : Finset (ZMod n × ZMod n)},
      FullClosure T₀ P Q S → FullClosure T₀ P Q U → ∀ g : ZMod n, HasUniqueJoin S U g) ∧
    ∀ {T : Finset (ZMod n × ZMod n)}, FullClosure T₀ P Q T → IsZModCBC n T := by
  obtain ⟨h1, h2, h3, h4⟩ :=
    ShorAndStrongTriangle.cordero_multiplier_closure ((isCBC_iff_lib n T₀).mp hT₀) h0P h0Q htile
      (fun hT => hPart (joinClosure_iff_lib.mpr hT))
      (fun hS hU c e => hVis (joinClosure_iff_lib.mpr hS) (joinClosure_iff_lib.mpr hU) c e)
  exact ⟨fun hT => h1 (fullClosure_iff_lib.mp hT),
    fun hS hU c e => h2 (fullClosure_iff_lib.mp hS) (fullClosure_iff_lib.mp hU) c e,
    fun hS hU g => h3 (fullClosure_iff_lib.mp hS) (fullClosure_iff_lib.mp hU) g,
    fun hT => (isZModCBC_iff_lib n _).mpr (h4 (fullClosure_iff_lib.mp hT))⟩

theorem lemma_3_parity {q r : ℕ} (hr : Odd r) {U V : Finset (ZMod (2 ^ (q + 1) * r))}
    (h : ZModTiling (2 ^ (q + 1) * r) U V) :
    let U' := Finset.image (⇑(crtProdEquiv (q + 1) r hr)) U
    let V' := Finset.image (⇑(crtProdEquiv (q + 1) r hr)) V
    let U₀ := halfSlice 0 U'
    let U₁ := halfSlice 1 U'
    let V₀ := halfSlice 0 V'
    let V₁ := halfSlice 1 V'
    (IsParityBalanced V ∧ ¬IsParityBalanced U ∧
      ∀ h₀ h₁ : ZMod (2 ^ q),
        Disjoint (Finset.image (fun x => (x.1, x.2 + h₀)) U₀) (Finset.image (fun x => (x.1, x.2 + h₁)) U₁) ∧
        AddTiling (Finset.image (fun x => (x.1, x.2 + h₀)) U₀ ∪ Finset.image (fun x => (x.1, x.2 + h₁)) U₁) V₀ ∧
        AddTiling (Finset.image (fun x => (x.1, x.2 + h₀)) U₀ ∪ Finset.image (fun x => (x.1, x.2 + h₁)) U₁) V₁) ∨
    (IsParityBalanced U ∧ ¬IsParityBalanced V ∧
      ∀ h₀ h₁ : ZMod (2 ^ q),
        Disjoint (Finset.image (fun x => (x.1, x.2 + h₀)) V₀) (Finset.image (fun x => (x.1, x.2 + h₁)) V₁) ∧
        AddTiling (Finset.image (fun x => (x.1, x.2 + h₀)) V₀ ∪ Finset.image (fun x => (x.1, x.2 + h₁)) V₁) U₀ ∧
        AddTiling (Finset.image (fun x => (x.1, x.2 + h₀)) V₀ ∪ Finset.image (fun x => (x.1, x.2 + h₁)) V₁) U₁) := by
  exact ShorAndStrongTriangle.lemma_3_parity hr h

theorem theorem_4_no_cbc_completion {B : Set Cell} {δL εL δR εR : ℕ}
    (hδL : Odd δL) (hεL : Even εL) (hεL_pos : 0 < εL)
    (hδR : Odd δR) (hεR : Even εR) (hεR_pos : 0 < εR)
    (hcross₁ : oddPartNat δL = oddPartNat εR)
    (hcross₂ : oddPartNat δR = oddPartNat εL)
    (hδL_mem : δL ∈ leadDiffs B) (hεL_mem : εL ∈ leadDiffs B)
    (hδR_mem : δR ∈ tailDiffs B) (hεR_mem : εR ∈ tailDiffs B)
    {n : ℕ} {T : List Cell} (hCBC : IsCBC n T)
    (hEmbed : ∀ p ∈ B, (p.1 % n, p.2 % n) ∈ T)
    (hInj : ∀ p ∈ B, ∀ q ∈ B, (p.1 % n, p.2 % n) = (q.1 % n, q.2 % n) → p = q) :
    False :=
  ShorAndStrongTriangle.theorem_4_no_cbc_completion hδL hεL hεL_pos hδR hεR hεR_pos
    hcross₁ hcross₂ hδL_mem hεL_mem hδR_mem hεR_mem ((isCBC_iff_lib n T).mp hCBC) hEmbed hInj

theorem theorem_4_no_finite_maximal_completion {B : Set Cell} {δL εL δR εR : ℕ}
    (hδL : Odd δL) (hεL : Even εL) (hεL_pos : 0 < εL)
    (hδR : Odd δR) (hεR : Even εR) (hεR_pos : 0 < εR)
    (hcross₁ : oddPartNat δL = oddPartNat εR)
    (hcross₂ : oddPartNat δR = oddPartNat εL)
    (hδL_mem : δL ∈ leadDiffs B) (hεL_mem : εL ∈ leadDiffs B)
    (hδR_mem : δR ∈ tailDiffs B) (hεR_mem : εR ∈ tailDiffs B)
    {A : Type*} [Fintype A] {a b : A} (hab : a ≠ b)
    {C : Set (List A)} (hCmax : IsMaximalCode C) (hCfin : C.Finite)
    (hsub : ∀ p ∈ B, bayonetWord a b p.1 p.2 ∈ C) :
    False :=
  ShorAndStrongTriangle.theorem_4_no_finite_maximal_completion hδL hεL hεL_pos hδR hεR hεR_pos
    hcross₁ hcross₂ hδL_mem hεL_mem hδR_mem hεR_mem hab hCmax hCfin hsub

theorem corollary_5_shor_family (h : ℕ) (hh : 3 ≤ h)
    {A : Type*} [Fintype A] {a b : A} (hab : a ≠ b)
    {C : Set (List A)} (hCmax : IsMaximalCode C) (hCfin : C.Finite)
    (hsub : ∀ p ∈ shorFive h, bayonetWord a b p.1 p.2 ∈ C) :
    False :=
  ShorAndStrongTriangle.corollary_5_shor_family h hh hab hCmax hCfin hsub

theorem shor16_no_finite_maximal_completion {A : Type*} [Fintype A] {a b : A} (hab : a ≠ b)
    {C : Set (List A)} (hCmax : IsMaximalCode C) (hCfin : C.Finite)
    (hsub : ∀ p ∈ shor16List, bayonetWord a b p.1 p.2 ∈ C) :
    False :=
  ShorAndStrongTriangle.shor16_no_finite_maximal_completion hab hCmax hCfin hsub

theorem all_66_catalogue_codes_uncompletable {A : Type*} [Fintype A] {a b : A} (hab : a ≠ b)
    (cells : List Cell) (hmem : cells ∈ catalogue66Cells)
    {C : Set (List A)} (hCmax : IsMaximalCode C) (hCfin : C.Finite)
    (hsub : ∀ p ∈ cells, bayonetWord a b p.1 p.2 ∈ C) :
    False := by
  obtain ⟨entry, hentry, rfl⟩ := mem_catalogue66_of_mem_cells hmem
  exact ShorAndStrongTriangle.all_66_catalogue_codes_uncompletable hab entry hentry hCmax hCfin hsub

theorem theorem_6_triangle :
    (∀ n ≤ 71, ∀ T : List Cell, IsCBC n T → ∀ k : ℕ, (shortCells k T.toFinset).card ≤ k) ∧
    ((∀ T : List Cell, IsCBC 72 T →
        (∀ k ≤ 30, (shortCells k T.toFinset).card ≤ k) ∧ (shortCells 31 T.toFinset).card ≤ 32) ∧
      ∃ T : List Cell, IsCBC 72 T ∧ (shortCells 31 T.toFinset).card = 32) ∧
    ((∀ T : List Cell, IsCBC 72 T →
        (∀ k : ℕ, (shortCells k T.toFinset).card ≤ k + 2) ∧
        ∀ k ≤ 31, (shortCells k T.toFinset).card ≤ k + 1) ∧
      ∃ T : List Cell, IsCBC 72 T ∧ (shortCells 32 T.toFinset).card = 34) ∧
    ∀ d : ℕ, 1 ≤ d →
      ∃ T : List Cell, IsCBC (72 * d) T ∧
        34 * d ≤ (shortCells (32 * d) T.toFinset).card ∧
        34 * d ≤ (shortLiteral (72 * d) T (32 * d)).length := by
  obtain ⟨h1, ⟨h2a, T2, hT2, hc2⟩, ⟨h3a, T3, hT3, hc3⟩, h4⟩ := ShorAndStrongTriangle.theorem_6_triangle
  refine ⟨fun n hn T hT k => h1 n hn T ((isCBC_iff_lib n T).mp hT) k,
    ⟨fun T hT => h2a T ((isCBC_iff_lib 72 T).mp hT), T2, (isCBC_iff_lib 72 T2).mpr hT2, hc2⟩,
    ⟨fun T hT => h3a T ((isCBC_iff_lib 72 T).mp hT), T3, (isCBC_iff_lib 72 T3).mpr hT3, hc3⟩,
    fun d hd => ?_⟩
  obtain ⟨T, hT, hcs, hlit⟩ := h4 d hd
  exact ⟨T, (isCBC_iff_lib (72 * d) T).mpr hT, hcs, by rwa [shortLiteral_eq_lib]⟩

theorem theorem_6_below_72_shortLiteral {n : ℕ} {T : List Cell}
    (hn : n ≤ 71) (hCBC : IsCBC n T) {k : ℕ} (hk : k < n) :
    (shortLiteral n T k).length ≤ k := by
  rw [shortLiteral_eq_lib]
  exact ShorAndStrongTriangle.theorem_6_below_72_shortLiteral hn ((isCBC_iff_lib n T).mp hCBC) hk

theorem theorem_6_early_72_witness :
    ∃ T : List Cell, IsCBC 72 T ∧
      (shortCells 31 T.toFinset).card = 32 ∧ (shortLiteral 72 T 31).length = 32 := by
  obtain ⟨T, hT, hc, hlit⟩ := ShorAndStrongTriangle.theorem_6_early_72_witness
  exact ⟨T, (isCBC_iff_lib 72 T).mpr hT, hc, by rwa [shortLiteral_eq_lib]⟩

theorem theorem_6_excess_72_sharp :
    (∀ T : List Cell, IsCBC 72 T → ∀ k ≤ 31, (shortCells k T.toFinset).card ≤ k + 1) ∧
    ∃ T : List Cell, IsCBC 72 T ∧
      (shortCells 32 T.toFinset).card = 34 ∧ (shortLiteral 72 T 32).length = 34 := by
  obtain ⟨h1, T, hT, hc, hlit⟩ := ShorAndStrongTriangle.theorem_6_excess_72_sharp
  exact ⟨fun T hT => h1 T ((isCBC_iff_lib 72 T).mp hT),
    T, (isCBC_iff_lib 72 T).mpr hT, hc, by rwa [shortLiteral_eq_lib]⟩

open scoped Classical in
theorem theorem_6_finite_maximal_order_ge_72 {A : Type*} [Fintype A] [DecidableEq A]
    {C : Set (List A)} (hCfin : C.Finite) (hCmax : IsMaximalCode C)
    {a b : A} (hab : a ≠ b) {n : ℕ} (hpure : List.replicate n a ∈ C) {k : ℕ}
    (hviol : k < {w ∈ hCfin.toFinset | ∃ i j : ℕ, w = bayonetWord a b i j ∧ i + j + 1 ≤ k}.card) :
    72 ≤ n :=
  ShorAndStrongTriangle.theorem_6_finite_maximal_order_ge_72 hCfin hCmax hab hpure (by convert hviol using 3; rfl)

theorem theorem_7_144 (v : Variant) :
    (∃ T : List Cell, IsCBC 144 T ∧
      (∀ p ∈ xPairs v, p ∈ T) ∧
      (shortLiteral 144 T 12).length = 13 ∧
      ∀ w : Word, w ∈ shortLiteral 144 T 12 ↔
        w ∈ (xPairs v).map (fun p => renderToken 0 (.mixed p))) ∧
    ∀ n : ℕ, ∀ T : List Cell, IsCBC n T → (∀ p ∈ xPairs v, p ∈ T) → 144 ≤ n := by
  obtain ⟨⟨T, hT, hsub, hlen, hiff⟩, hlow⟩ := ShorAndStrongTriangle.theorem_7_144 (variantToLib v)
  refine ⟨⟨T, (isCBC_iff_lib 144 T).mpr hT, by rwa [xPairs_eq_lib],
      by rwa [shortLiteral_eq_lib], fun w => ?_⟩,
    fun n T hT hsub => hlow n T ((isCBC_iff_lib n T).mp hT) (by rwa [← xPairs_eq_lib])⟩
  rw [shortLiteral_eq_lib, xPairs_eq_lib]
  simpa only [renderToken, run, bayonetWord, ShorAndStrongTriangle.bayonetWord, List.append_assoc, List.singleton_append] using hiff w

theorem theorem_7_max_code_order_ge_144 {A : Type*} [Fintype A] {C : Set (List A)}
    (hCmax : IsMaximalCode C) (hCfin : C.Finite) {a b : A} (hab : a ≠ b) (v : Variant)
    (hsub : ∀ p ∈ xPairs v, bayonetWord a b p.1 p.2 ∈ C) :
    ∃ n : ℕ, 144 ≤ n ∧ List.replicate n a ∈ C ∧
      ∀ m : ℕ, 1 ≤ m → List.replicate m a ∈ C → m = n :=
  ShorAndStrongTriangle.theorem_7_max_code_order_ge_144 hCmax hCfin hab (variantToLib v)
    (by rwa [← xPairs_eq_lib])

theorem X2_max_code_order_ge_144 {C : Set (List AB)}
    (hCmax : IsMaximalCode C) (hCfin : C.Finite) (hsub : {w | w ∈ X2} ⊆ C) :
    ∃ n : ℕ, 144 ≤ n ∧ List.replicate n AB.a ∈ C ∧
      ∀ m : ℕ, 1 ≤ m → List.replicate m AB.a ∈ C → m = n := by
  have hsub' : {w | w ∈ ShorAndStrongTriangle.X2} ⊆ wordToLib '' C := by
    rw [← X2_eq_lib]; exact Set.image_mono hsub
  obtain ⟨n, hn, hrep, huniq⟩ :=
    ShorAndStrongTriangle.X2_max_code_order_ge_144 (isMaximalCode_wordToLib hCmax) (hCfin.image wordToLib) hsub'
  refine ⟨n, hn, ?_, ?_⟩
  · obtain ⟨w, hw, heq⟩ := hrep
    have hmap : wordToLib (List.replicate n AB.a) = List.replicate n BinaryNonfreeFactorization.AB.a := by
      simp [wordToLib, abToLib]
    rwa [wordToLib_injective (heq.trans hmap.symm)] at hw
  · intro m hm hrepm
    refine huniq m hm ⟨List.replicate m AB.a, hrepm, ?_⟩
    simp [wordToLib, abToLib]

theorem theorem_8_cap4 {C : Set (List AB)}
    (hCmax : IsMaximalCode C) (hCfin : C.Finite)
    (hsub : ∀ w ∈ X2, w ∈ C) (hcap : ∀ w ∈ C, bCount w ≤ 4) :
    False := by
  refine ShorAndStrongTriangle.theorem_8_cap4 (isMaximalCode_wordToLib hCmax) (hCfin.image wordToLib) ?_ ?_
  · intro w hw
    have : w ∈ wordToLib '' {u | u ∈ X2} := X2_eq_lib.symm ▸ hw
    obtain ⟨u, hu, rfl⟩ := this
    exact ⟨u, hsub u hu, rfl⟩
  · rintro _ ⟨u, hu, rfl⟩
    rw [← bCount_eq_lib]
    exact hcap u hu

theorem theorem_8_cap4_binary {A : Type*} [DecidableEq A] {a b : A}
    (hab : a ≠ b) (hbin : ∀ x : A, x = a ∨ x = b)
    {C : Set (List A)} (hCmax : IsMaximalCode C) (hCfin : C.Finite)
    (hsub : ∀ ij ∈ X2Pairs, bayonetWord a b ij.1 ij.2 ∈ C)
    (hcap : ∀ w ∈ C, List.count b w ≤ 4) :
    False :=
  ShorAndStrongTriangle.theorem_8_cap4_binary hab hbin hCmax hCfin hsub hcap

theorem reutenauer_factorization {A : Type*} [Fintype A] {C : Set (List A)}
    (hCmax : IsMaximalCode C) (hCfin : C.Finite) :
    ∃ P Q : WordSeries A,
      (wsSupport P).Finite ∧ (wsSupport Q).Finite ∧
      P [] = 1 ∧ Q [] = 1 ∧
      wsSub (wsChar C) wsOne = wsMul P (wsMul (wsSub (wsAlpha A) wsOne) Q) := by
  obtain ⟨P, Q, hP, hQ, hP0, hQ0, hfact⟩ :=
    ReutenauerFactorization.reutenauer_factorization hCmax hCfin
  exact ⟨P, Q, hP, hQ, hP0, hQ0, by rwa [wsChar_eq_lib, wsOne_eq_lib, wsAlpha_eq_lib]⟩

theorem exists_unique_pure_power {A : Type*} [Fintype A] {C : Set (List A)}
    (hCmax : IsMaximalCode C) (hCfin : C.Finite) (a : A) :
    ∃! n : ℕ, 1 ≤ n ∧ List.replicate n a ∈ C :=
  ReutenauerFactorization.exists_unique_pure_power hCmax hCfin a

end ShorAndStrongTrianglePalomar
