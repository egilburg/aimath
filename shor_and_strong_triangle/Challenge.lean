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

/-!
# Challenge: Finite Noncompletion of Shor's Code and Sharp Triangle Violations

Standalone statement module for the Palomar comparator. Contains Mathlib-only
imports, tactic-free definitions, and zero `String`/`Char.ofNat` primitives.
All proofs are omitted (`sorry`); see `Solution.lean` for unconditional proofs.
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

/-! ### Target Theorems (All 8 Numbered Results + Supporting Theorems) -/

/-- **Lemma 1 (`lemma_1_necessary`)**: Every finite maximal code over a finite alphabet
    with distinct letters `a ≠ b` has a unique positive pure power `a^n` and induces a CBC
    of order `n` whose cells have unique literal preimages in the one-`b` layer. -/
theorem lemma_1_necessary {A : Type*} [Fintype A] {C : Set (List A)}
    (hCmax : IsMaximalCode C) (hCfin : C.Finite) {a b : A} (hab : a ≠ b) :
    ∃ n, 0 < n ∧ List.replicate n a ∈ C ∧
      (∀ m : ℕ, 1 ≤ m → List.replicate m a ∈ C → m = n) ∧
      ∃ T, IsCBC n T ∧
        (∀ i j : ℕ, bayonetWord a b i j ∈ C → (i % n, j % n) ∈ T) ∧
        ∀ p ∈ T, ∃! ij : ℕ × ℕ, bayonetWord a b ij.1 ij.2 ∈ C ∧ ij.1 % n = p.1 ∧ ij.2 % n = p.2 :=
  sorry

/-- **Lemma 2 (`lemma_2_common_border`)**: Every table in the gap-join closure of a CBC is a
    complete table partitioned by a common tiling `(P, Q)` with cross-tiling visible sets. -/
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
          (leftVisible Q U e).card = Q.card :=
  sorry

/-- **Cordero Multiplier Closure (`cordero_multiplier_closure`)**: Closing under gap joins
    and coprime right/left dilations preserves rectangle partitions, visible cross-tilings,
    unique joins, and CBC status. -/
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
    ∀ {T : Finset (ZMod n × ZMod n)}, FullClosure T₀ P Q T → IsZModCBC n T :=
  sorry

/-- **Lemma 3 (`lemma_3_parity`)**: In any cyclic tiling of `ZMod (2^{q+1} * r)` with odd `r`,
    exactly one factor is parity balanced and its half-slices tile independently shifted unions
    of the other factor's half-slices. -/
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
        AddTiling (Finset.image (fun x => (x.1, x.2 + h₀)) V₀ ∪ Finset.image (fun x => (x.1, x.2 + h₁)) V₁) U₁) :=
  sorry

/-- **Theorem 4 (`theorem_4_no_cbc_completion`)**: Opposing-parity differences with crossed
    equal odd parts exclude CBC completions at every order. -/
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
  sorry

/-- **Theorem 4 (`theorem_4_no_finite_maximal_completion`)**: Opposing-parity differences with
    crossed equal odd parts exclude finite maximal completions over any finite alphabet. -/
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
  sorry

/-- **Corollary 5 (`corollary_5_shor_family`)**: No five-word Shor family (`h ≥ 3`) admits a
    finite maximal completion over any finite alphabet. -/
theorem corollary_5_shor_family (h : ℕ) (hh : 3 ≤ h)
    {A : Type*} [Fintype A] {a b : A} (hab : a ≠ b)
    {C : Set (List A)} (hCmax : IsMaximalCode C) (hCfin : C.Finite)
    (hsub : ∀ p ∈ shorFive h, bayonetWord a b p.1 p.2 ∈ C) :
    False :=
  sorry

/-- **Corollary 5 (`shor16_no_finite_maximal_completion`)**: Shor's 16-word code admits no
    finite maximal completion over any finite alphabet. -/
theorem shor16_no_finite_maximal_completion {A : Type*} [Fintype A] {a b : A} (hab : a ≠ b)
    {C : Set (List A)} (hCmax : IsMaximalCode C) (hCfin : C.Finite)
    (hsub : ∀ p ∈ shor16List, bayonetWord a b p.1 p.2 ∈ C) :
    False :=
  sorry

/-- **Corollary 5 (`all_66_catalogue_codes_uncompletable`)**: None of the 66 Cordero catalogue
    codes (`Y1..Y38`, `Z1..Z25`, `P1..P3`) admits a finite maximal completion. -/
theorem all_66_catalogue_codes_uncompletable {A : Type*} [Fintype A] {a b : A} (hab : a ≠ b)
    (cells : List Cell) (hmem : cells ∈ catalogue66Cells)
    {C : Set (List A)} (hCmax : IsMaximalCode C) (hCfin : C.Finite)
    (hsub : ∀ p ∈ cells, bayonetWord a b p.1 p.2 ∈ C) :
    False :=
  sorry

/-- **Theorem 6 (`theorem_6_triangle`)**: Complete order-71 triangle bound, first violation
    at order 72 and cutoff 31 (maximum count 32), sharp excess 2 at order 72 and cutoff 32,
    and `72d` scaling family with at least `34d` words through length `32d`. -/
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
        34 * d ≤ (shortLiteral (72 * d) T (32 * d)).length :=
  sorry

/-- **Theorem 6 (`theorem_6_below_72_shortLiteral`)**: Literal short-word triangle bound for
    all CBCs of order `n ≤ 71` and cutoffs `k < n`. -/
theorem theorem_6_below_72_shortLiteral {n : ℕ} {T : List Cell}
    (hn : n ≤ 71) (hCBC : IsCBC n T) {k : ℕ} (hk : k < n) :
    (shortLiteral n T k).length ≤ k :=
  sorry

/-- **Theorem 6 (`theorem_6_early_72_witness`)**: Order-72 CBC attaining 32 short words at
    cutoff 31 (both cell count and literal dictionary count). -/
theorem theorem_6_early_72_witness :
    ∃ T : List Cell, IsCBC 72 T ∧
      (shortCells 31 T.toFinset).card = 32 ∧ (shortLiteral 72 T 31).length = 32 :=
  sorry

/-- **Theorem 6 (`theorem_6_excess_72_sharp`)**: Sharp excess bound at order 72 with literal
    34-word attainment at cutoff 32. -/
theorem theorem_6_excess_72_sharp :
    (∀ T : List Cell, IsCBC 72 T → ∀ k ≤ 31, (shortCells k T.toFinset).card ≤ k + 1) ∧
    ∃ T : List Cell, IsCBC 72 T ∧
      (shortCells 32 T.toFinset).card = 34 ∧ (shortLiteral 72 T 32).length = 34 :=
  sorry

open scoped Classical in
/-- **Theorem 6 (`theorem_6_finite_maximal_order_ge_72`)**: Any finite maximal code violating
    the triangle bound on the one-`b` layer has pure order `n ≥ 72`. -/
theorem theorem_6_finite_maximal_order_ge_72 {A : Type*} [Fintype A] [DecidableEq A]
    {C : Set (List A)} (hCfin : C.Finite) (hCmax : IsMaximalCode C)
    {a b : A} (hab : a ≠ b) {n : ℕ} (hpure : List.replicate n a ∈ C) {k : ℕ}
    (hviol : k < {w ∈ hCfin.toFinset | ∃ i j : ℕ, w = bayonetWord a b i j ∧ i + j + 1 ≤ k}.card) :
    72 ≤ n :=
  sorry

/-- **Theorem 7 (`theorem_7_144`)**: Exact least CBC order 144 for all four 13-word seeds
    `X1..X4`, with exact short-section match through length 12. -/
theorem theorem_7_144 (v : Variant) :
    (∃ T : List Cell, IsCBC 144 T ∧
      (∀ p ∈ xPairs v, p ∈ T) ∧
      (shortLiteral 144 T 12).length = 13 ∧
      ∀ w : Word, w ∈ shortLiteral 144 T 12 ↔
        w ∈ (xPairs v).map (fun p => renderToken 0 (.mixed p))) ∧
    ∀ n : ℕ, ∀ T : List Cell, IsCBC n T → (∀ p ∈ xPairs v, p ∈ T) → 144 ≤ n :=
  sorry

/-- **Theorem 7 (`theorem_7_max_code_order_ge_144`)**: Any finite maximal code containing any
    of the literal seeds `X1..X4` has unique positive pure order `n ≥ 144`. -/
theorem theorem_7_max_code_order_ge_144 {A : Type*} [Fintype A] {C : Set (List A)}
    (hCmax : IsMaximalCode C) (hCfin : C.Finite) {a b : A} (hab : a ≠ b) (v : Variant)
    (hsub : ∀ p ∈ xPairs v, bayonetWord a b p.1 p.2 ∈ C) :
    ∃ n : ℕ, 144 ≤ n ∧ List.replicate n a ∈ C ∧
      ∀ m : ℕ, 1 ≤ m → List.replicate m a ∈ C → m = n :=
  sorry

/-- **Theorem 7 (`X2_max_code_order_ge_144`)**: Binary specialization of the order-144 lower
    bound for sparse `X2`. -/
theorem X2_max_code_order_ge_144 {C : Set (List AB)}
    (hCmax : IsMaximalCode C) (hCfin : C.Finite) (hsub : {w | w ∈ X2} ⊆ C) :
    ∃ n : ℕ, 144 ≤ n ∧ List.replicate n AB.a ∈ C ∧
      ∀ m : ℕ, 1 ≤ m → List.replicate m AB.a ∈ C → m = n :=
  sorry

/-- **Theorem 8 (`theorem_8_cap4`)**: No finite maximal binary code over `AB = {a, b}`
    contains sparse `X2` with every codeword having at most four `b` letters. -/
theorem theorem_8_cap4 {C : Set (List AB)}
    (hCmax : IsMaximalCode C) (hCfin : C.Finite)
    (hsub : ∀ w ∈ X2, w ∈ C) (hcap : ∀ w ∈ C, bCount w ≤ 4) :
    False :=
  sorry

/-- **Theorem 8 (`theorem_8_cap4_binary`)**: Relabelling-invariant exclusion of binary
    finite maximal completions of literal `X2` through marker cap four. -/
theorem theorem_8_cap4_binary {A : Type*} [DecidableEq A] {a b : A}
    (hab : a ≠ b) (hbin : ∀ x : A, x = a ∨ x = b)
    {C : Set (List A)} (hCmax : IsMaximalCode C) (hCfin : C.Finite)
    (hsub : ∀ ij ∈ X2Pairs, bayonetWord a b ij.1 ij.2 ∈ C)
    (hcap : ∀ w ∈ C, List.count b w ≤ 4) :
    False :=
  sorry

/-- **Supporting Factorization (`reutenauer_factorization`)**: Integral polynomial
    factorization `C - 1 = P (A - 1) Q` for every finite maximal code over a finite alphabet. -/
theorem reutenauer_factorization {A : Type*} [Fintype A] {C : Set (List A)}
    (hCmax : IsMaximalCode C) (hCfin : C.Finite) :
    ∃ P Q : WordSeries A,
      (wsSupport P).Finite ∧ (wsSupport Q).Finite ∧
      P [] = 1 ∧ Q [] = 1 ∧
      wsSub (wsChar C) wsOne = wsMul P (wsMul (wsSub (wsAlpha A) wsOne) Q) :=
  sorry

/-- **Supporting Pure Power (`exists_unique_pure_power`)**: Every finite maximal code over a
    finite alphabet contains a unique positive pure power `a^n` for each letter `a`. -/
theorem exists_unique_pure_power {A : Type*} [Fintype A] {C : Set (List A)}
    (hCmax : IsMaximalCode C) (hCfin : C.Finite) (a : A) :
    ∃! n : ℕ, 1 ≤ n ∧ List.replicate n a ∈ C :=
  sorry

end ShorAndStrongTrianglePalomar
