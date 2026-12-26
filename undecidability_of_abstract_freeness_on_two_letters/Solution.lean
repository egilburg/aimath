module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Computability.Reduce
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Rat.Denumerable
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.RingTheory.TwoSidedIdeal.Operations
public import DecidingAbstractFreenessFull

@[expose] public section

set_option autoImplicit false

/-!
# Abstract freeness, finite presentability, and growth in free associative algebras

Solution file proving all 16 headline theorems declared in `Challenge.lean`
directly from the ported `DecidingAbstractFreenessFull` library, with zero
`sorry` and only the standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

Note on section numbering: in the rendered PDF, Section 1 is the opening
*Document status and AI disclosure* section, so the mathematical results appear
in Sections 2–8 and Appendices A–C (manuscript §§1–7 and Appendices A–C).
-/

namespace AbstractFreenessFullPalomar

/-! ### 1. Abstract Freeness, Finite Presentability, and Raw Polynomials -/

def IsFreeRingSubalgebra.{u, v, w} {K : Type u} {A : Type v} [Field K]
    (R : Subalgebra K (FreeAlgebra K A)) : Prop :=
  ∃ (B : Type w), Nonempty (R ≃+* FreeAlgebra K B)

def IsFreeAlgSubalgebra.{u, v, w} {K : Type u} {A : Type v} [CommSemiring K]
    (R : Subalgebra K (FreeAlgebra K A)) : Prop :=
  ∃ (B : Type w), Nonempty (R ≃ₐ[K] FreeAlgebra K B)

def IsFreeFinAlgSubalgebra.{u, v} {K : Type u} {A : Type v} [CommSemiring K]
    (R : Subalgebra K (FreeAlgebra K A)) : Prop :=
  ∃ (n : ℕ), Nonempty (R ≃ₐ[K] FreeAlgebra K (Fin n))

def IsFinitelyPresentedAlg.{u, v} (K : Type u) (R : Type v)
    [CommRing K] [Ring R] [Algebra K R] : Prop :=
  ∃ (n : ℕ) (φ : FreeAlgebra K (Fin n) →ₐ[K] R) (G : Finset (FreeAlgebra K (Fin n))),
    Function.Surjective φ ∧
    TwoSidedIdeal.ker φ.toRingHom = TwoSidedIdeal.span (G : Set (FreeAlgebra K (Fin n)))

abbrev RawPoly (A K : Type*) := List (List A × K)
abbrev RawPolyList (A K : Type*) := List (RawPoly A K)

def RawPoly.mapCoeff {A K₁ K₂ : Type*} (φ : K₁ → K₂) (p : RawPoly A K₁) : RawPoly A K₂ :=
  p.map fun (w, c) => (w, φ c)

def evalWord {K A : Type*} [CommSemiring K] (w : List A) : FreeAlgebra K A :=
  (w.map (FreeAlgebra.ι K)).prod

def evalRawPoly {K A : Type*} [CommSemiring K] (p : RawPoly A K) : FreeAlgebra K A :=
  (p.map fun (w, c) => c • evalWord w).sum

def adjoinRawPolyList {K A : Type*} [CommSemiring K]
    (Y : RawPolyList A K) : Subalgebra K (FreeAlgebra K A) :=
  Algebra.adjoin K (evalRawPoly '' { p | p ∈ Y })

noncomputable def toMA {K A : Type*} [CommSemiring K] :
    FreeAlgebra K A ≃ₐ[K] MonoidAlgebra K (FreeMonoid A) :=
  FreeAlgebra.equivMonoidAlgebraFreeMonoid

noncomputable def coeff {K A : Type*} [CommSemiring K] (w : List A) (f : FreeAlgebra K A) : K :=
  (toMA f).coeff (FreeMonoid.ofList w)

noncomputable def polyDeg {K A : Type*} [CommSemiring K] (f : FreeAlgebra K A) : ℕ :=
  (toMA f).coeff.support.sup fun w : FreeMonoid A => (FreeMonoid.toList w).length

noncomputable def wtDeg {K A : Type*} [CommSemiring K] (wt : List A → ℕ)
    (f : FreeAlgebra K A) : ℕ :=
  (toMA f).coeff.support.sup fun w : FreeMonoid A => wt (FreeMonoid.toList w)

def wordWt {A : Type*} (g : A → ℕ) (w : List A) : ℕ := (w.map g).sum

def genWtA {X Rule : Type*} (d_tape : ℕ) : (X ⊕ Rule) → ℕ
  | Sum.inl _ => d_tape
  | Sum.inr _ => d_tape + 1

def wtA {X Rule : Type*} (d_tape : ℕ) : List (X ⊕ Rule) → ℕ := wordWt (genWtA d_tape)

def IsSyntacticHomog {A K : Type*} (p : RawPoly A K) : Prop :=
  ∃ d : ℕ, ∀ t ∈ p, t.1.length = d

def IsSignedWordPairPoly {A : Type*} (p : RawPoly A ℤ) : Prop :=
  (∃ w : List A, p = [(w, 1)]) ∨
  (∃ w₁ w₂ : List A, w₁.length = w₂.length ∧ p = [(w₁, 1), (w₂, -1)])

def IsLetterOrQuadBinom (n : ℕ) (p : RawPoly ℕ ℤ) : Prop :=
  (∃ x : ℕ, x < n ∧ p = [([x], 1)]) ∨
  (∃ x₁ y₁ x₂ y₂ : ℕ, x₁ < n ∧ y₁ < n ∧ x₂ < n ∧ y₂ < n ∧
    p = [([x₁, y₁], 1), ([x₂, y₂], -1)])

def listVarsLt {α : Type*} (n : ℕ) (p : RawPoly ℕ α) : Prop :=
  ∀ t ∈ p, ∀ x ∈ t.1, x < n

def singleLettersOf (Y : RawPolyList ℕ ℤ) : List ℕ :=
  (Y.filterMap fun p => match p with | [([a], 1)] => some a | _ => none).dedup

/-! ### 2. Effective Fields, Input Subtypes, and Complexity Classes -/

class EffectiveField (K : Type*) [Field K] [DecidableEq K] [Primcodable K] : Prop where
  computable_add : Computable (fun p : K × K => p.1 + p.2)
  computable_neg : Computable (Neg.neg : K → K)
  computable_mul : Computable (fun p : K × K => p.1 * p.2)
  computable_inv : Computable (Inv.inv : K → K)
  computable_eq : ComputablePred (fun p : K × K => p.1 = p.2)

instance instPrimcodableZMod (p : ℕ) [NeZero p] : Primcodable (ZMod p) :=
  Primcodable.ofEquiv (Fin p) (ZMod.finEquiv p).symm.toEquiv

def VarAlphInput (K : Type*) :=
  { p : ℕ × RawPolyList ℕ K // ∀ g ∈ p.2, listVarsLt p.1 g }

def HomogVarAlphInput (K : Type*) :=
  { p : ℕ × RawPolyList ℕ K // ∀ g ∈ p.2, IsSyntacticHomog g ∧ listVarsLt p.1 g }

def HomogVarAlphBoundedDegInput (K : Type*) (d : ℕ) :=
  { p : ℕ × RawPolyList ℕ K //
    ∀ g ∈ p.2, IsSyntacticHomog g ∧ (∀ t ∈ g, (∀ x ∈ t.1, x < p.1) ∧ t.1.length ≤ d) }

def QuadBinomInput :=
  { p : ℕ × RawPolyList ℕ ℤ // ∀ g ∈ p.2, IsLetterOrQuadBinom p.1 g }

def QuadBinomCodim12Input :=
  { x : QuadBinomInput // (singleLettersOf x.1.2).length + 12 = x.1.1 }

def BoundedDegInput (K : Type*) (d : ℕ) :=
  { Y : RawPolyList (Fin 2) K // ∀ g ∈ Y, ∀ t ∈ g, t.1.length ≤ d }

def HomogTwoLetterInput (K : Type*) :=
  { Y : RawPolyList (Fin 2) K // ∀ g ∈ Y, IsSyntacticHomog g }

def HomogBoundedDegInput (K : Type*) (d : ℕ) :=
  { Y : RawPolyList (Fin 2) K // ∀ g ∈ Y, IsSyntacticHomog g ∧ ∀ t ∈ g, t.1.length ≤ d }

def SignedTwoLetterInput :=
  { Y : RawPolyList (Fin 2) ℤ // ∀ g ∈ Y, IsSignedWordPairPoly g }

abbrev FinExtInput (p : ℕ) := List (ZMod p) × RawPolyList (Fin 2) (List (ZMod p))

def BoundedFinExtInput (p d : ℕ) :=
  { x : FinExtInput p // ∀ g ∈ x.2, ∀ t ∈ g, t.1.length ≤ d }

def HomogBoundedFinExtInput (p d : ℕ) :=
  { x : FinExtInput p // ∀ g ∈ x.2, IsSyntacticHomog g ∧ ∀ t ∈ g, t.1.length ≤ d }

@[instance_reducible] noncomputable def mkSubtypeEnc {α : Type*} [Encodable α] (P : α → Prop) : Encodable { x // P x } :=
  letI := Classical.decPred P
  { encode := fun x => Encodable.encode x.1
    decode := fun n => (Encodable.decode (α := α) n).bind fun a =>
      if h : P a then some ⟨a, h⟩ else none
    encodek := fun x => by simp [Encodable.encodek, x.2] }

noncomputable instance instEncodableVarAlphInput (K : Type*) [Primcodable K] : Encodable (VarAlphInput K) :=
  mkSubtypeEnc _
noncomputable instance instEncodableHomogVarAlphInput (K : Type*) [Primcodable K] :
    Encodable (HomogVarAlphInput K) := mkSubtypeEnc _
noncomputable instance instEncodableHomogVarAlphBoundedDegInput (K : Type*) [Primcodable K] (d : ℕ) :
    Encodable (HomogVarAlphBoundedDegInput K d) := mkSubtypeEnc _
noncomputable instance instEncodableQuadBinomInput : Encodable QuadBinomInput := mkSubtypeEnc _
noncomputable instance instEncodableQuadBinomCodim12Input : Encodable QuadBinomCodim12Input := mkSubtypeEnc _
noncomputable instance instEncodableBoundedDegInput (K : Type*) [Primcodable K] (d : ℕ) :
    Encodable (BoundedDegInput K d) := mkSubtypeEnc _
noncomputable instance instEncodableHomogTwoLetterInput (K : Type*) [Primcodable K] :
    Encodable (HomogTwoLetterInput K) := mkSubtypeEnc _
noncomputable instance instEncodableHomogBoundedDegInput (K : Type*) [Primcodable K] (d : ℕ) :
    Encodable (HomogBoundedDegInput K d) := mkSubtypeEnc _
noncomputable instance instEncodableSignedTwoLetterInput : Encodable SignedTwoLetterInput := mkSubtypeEnc _
noncomputable instance instEncodableBoundedFinExtInput (p d : ℕ) [NeZero p] :
    Encodable (BoundedFinExtInput p d) := mkSubtypeEnc _
noncomputable instance instEncodableHomogBoundedFinExtInput (p d : ℕ) [NeZero p] :
    Encodable (HomogBoundedFinExtInput p d) := mkSubtypeEnc _

def liftWordFin {K : Type*} [CommSemiring K] (n : ℕ) (w : List ℕ) : FreeAlgebra K (Fin n) :=
  (w.map fun a => if h : a < n then FreeAlgebra.ι K ⟨a, h⟩ else 0).prod

def evalRawPolyFin {K : Type*} [CommSemiring K] (n : ℕ) (p : RawPoly ℕ K) :
    FreeAlgebra K (Fin n) :=
  (p.map fun (w, c) => c • liftWordFin n w).sum

def adjoinVarAlph {K : Type*} [CommSemiring K] (x : VarAlphInput K) :
    Subalgebra K (FreeAlgebra K (Fin x.1.1)) :=
  Algebra.adjoin K (evalRawPolyFin x.1.1 '' { g | g ∈ x.1.2 })

def adjoinHomogVarAlphBoundedDeg {K : Type*} [CommRing K] {d : ℕ}
    (x : HomogVarAlphBoundedDegInput K d) : Subalgebra K (FreeAlgebra K (Fin x.1.1)) :=
  Algebra.adjoin K (evalRawPolyFin x.1.1 '' { g | g ∈ x.1.2 })

def adjoinQuadBinom (K : Type*) [CommRing K] (x : QuadBinomInput) :
    Subalgebra K (FreeAlgebra K (Fin x.1.1)) :=
  Algebra.adjoin K ((fun g => evalRawPolyFin x.1.1 (g.mapCoeff (Int.cast : ℤ → K))) ''
    { g | g ∈ x.1.2 })

noncomputable def listToPoly {R : Type*} [Semiring R] (cs : List R) : Polynomial R :=
  match cs with
  | [] => 0
  | c :: rest => Polynomial.C c + Polynomial.X * listToPoly rest

def ValidFinExtPoly {p : ℕ} [Fact p.Prime] (q : List (ZMod p)) : Prop :=
  (listToPoly q).Monic ∧ 1 ≤ (listToPoly q).natDegree ∧ Irreducible (listToPoly q)

noncomputable def adjoinFinExt {p : ℕ} [Fact p.Prime] (q : Polynomial (ZMod p))
    [Fact (Irreducible q)] (Y : RawPolyList (Fin 2) (List (ZMod p))) :
    Subalgebra (AdjoinRoot q) (FreeAlgebra (AdjoinRoot q) (Fin 2)) :=
  adjoinRawPolyList (Y.map (RawPoly.mapCoeff fun cs => AdjoinRoot.mk q (listToPoly cs)))

def binaryFixedLenCode (n : ℕ) (i : Fin n) : List (Fin 2) :=
  List.replicate i.1 0 ++ [1] ++ List.replicate (n - 1 - i.1) 0

def encodeWordToBinary (n : ℕ) (w : List ℕ) : Option (List (Fin 2)) :=
  if ∀ a ∈ w, a < n then
    some (w.flatMap fun a => if ha : a < n then binaryFixedLenCode n ⟨a, ha⟩ else [])
  else
    none

def encodeRawPolyToBinary {K : Type*} (n : ℕ) (p : RawPoly ℕ K) : RawPoly (Fin 2) K :=
  p.filterMap fun (w, c) => (encodeWordToBinary n w).map (fun w' => (w', c))

theorem binaryFixedLenCode_len (n : ℕ) (i : Fin n) : (binaryFixedLenCode n i).length = n :=
  Eq.trans List.length_append <|
  Eq.trans (congrArg (· + (List.replicate (n - 1 - i.1) (0 : Fin 2)).length)
    (Eq.trans List.length_append (congrArg₂ (· + ·) List.length_replicate rfl))) <|
  Eq.trans (congrArg ((i.1 + 1) + ·) List.length_replicate) <|
  Eq.trans (Nat.add_right_comm i.1 1 (n - 1 - i.1)) <|
  Eq.trans (congrArg (· + 1) (Nat.add_sub_cancel' (Nat.le_sub_one_of_lt i.2)))
    (Nat.sub_add_cancel (Nat.succ_le_of_lt (Nat.zero_lt_of_lt i.2)))

theorem encodeQuadBinomToSignedTwoLetter_valid (x : QuadBinomInput) :
    ∀ g ∈ x.1.2.map (encodeRawPolyToBinary x.1.1), IsSignedWordPairPoly g := fun _ h =>
  let n := x.1.1
  let f1 (u : ℕ) (hu : u < n) : encodeWordToBinary n [u] = some (binaryFixedLenCode n ⟨u, hu⟩) :=
    (ite_eq_left (fun m (hm : m ∈ [u]) => (List.mem_singleton.mp hm).symm ▸ hu)).trans <|
      congrArg some <| Eq.trans List.flatMap_cons <|
        Eq.trans (congrArg (· ++ _) (dite_eq_left hu)) (List.append_nil _)
  let f2 (u v : ℕ) (hu : u < n) (hv : v < n) :
      encodeWordToBinary n [u, v] = some (binaryFixedLenCode n ⟨u, hu⟩ ++ binaryFixedLenCode n ⟨v, hv⟩) :=
    (ite_eq_left (fun m (hm : m ∈ [u, v]) => (List.mem_cons.mp hm).elim
      (fun e => e.symm ▸ hu) (fun hm' => (List.mem_singleton.mp hm').symm ▸ hv))).trans <|
      congrArg some <| Eq.trans List.flatMap_cons <|
        Eq.trans (congrArg₂ (· ++ ·) (dite_eq_left hu)
          (Eq.trans List.flatMap_cons (Eq.trans (congrArg (· ++ _) (dite_eq_left hv)) (List.append_nil _)))) rfl
  Exists.elim (List.mem_map.mp h) fun g hgp =>
    hgp.2 ▸ (x.2 g hgp.1).elim
      (fun h1 => Exists.elim h1 fun a ha =>
        Or.inl ⟨binaryFixedLenCode n ⟨a, ha.1⟩,
          (congrArg (encodeRawPolyToBinary n) ha.2).trans <|
            List.filterMap_cons_some (congrArg (Option.map (fun w' => (w', (1 : ℤ)))) (f1 a ha.1))⟩)
      (fun h2 => Exists.elim h2 fun a₁ h2 => Exists.elim h2 fun b₁ h2 =>
        Exists.elim h2 fun a₂ h2 => Exists.elim h2 fun b₂ hb =>
          let w₁ := binaryFixedLenCode n ⟨a₁, hb.1⟩ ++ binaryFixedLenCode n ⟨b₁, hb.2.1⟩
          let w₂ := binaryFixedLenCode n ⟨a₂, hb.2.2.1⟩ ++ binaryFixedLenCode n ⟨b₂, hb.2.2.2.1⟩
          Or.inr ⟨w₁, w₂,
            (List.length_append.trans (congrArg₂ (· + ·) (binaryFixedLenCode_len n ⟨a₁, hb.1⟩) (binaryFixedLenCode_len n ⟨b₁, hb.2.1⟩))).trans
              (List.length_append.trans (congrArg₂ (· + ·) (binaryFixedLenCode_len n ⟨a₂, hb.2.2.1⟩) (binaryFixedLenCode_len n ⟨b₂, hb.2.2.2.1⟩))).symm,
            (congrArg (encodeRawPolyToBinary n) hb.2.2.2.2).trans <|
              Eq.trans (List.filterMap_cons_some (congrArg (Option.map (fun w' => (w', (1 : ℤ)))) (f2 a₁ b₁ hb.1 hb.2.1))) <|
              congrArg ((w₁, (1 : ℤ)) :: ·) <|
              List.filterMap_cons_some (congrArg (Option.map (fun w' => (w', (-1 : ℤ)))) (f2 a₂ b₂ hb.2.2.1 hb.2.2.2.1))⟩)

def encodeQuadBinomToSignedTwoLetter (x : QuadBinomInput) : SignedTwoLetterInput :=
  ⟨x.1.2.map (encodeRawPolyToBinary x.1.1), encodeQuadBinomToSignedTwoLetter_valid x⟩

def HasQuadDegAndLinearCodimLeOne {K : Type*} [Field K] (n : ℕ) (Y : RawPolyList ℕ K) : Prop :=
  (∀ g ∈ Y, polyDeg (evalRawPolyFin n g) ≤ 2) ∧
    let U := Submodule.span K
      ((fun g => evalRawPolyFin n g - algebraMap K _ (coeff [] (evalRawPolyFin n g))) ''
        { g | g ∈ Y })
    let V := Submodule.span K (Set.range (FreeAlgebra.ι K : Fin n → FreeAlgebra K (Fin n)))
    n ≤ Module.finrank K (U ⊓ V : Submodule K (FreeAlgebra K (Fin n))) + 1

/-! ### 3. Hilbert Series, Predicates, and Arithmetic Hierarchy -/

def homogSubmodule {K A : Type*} [Field K]
    (R : Subalgebra K (FreeAlgebra K A)) (n : ℕ) : Submodule K R where
  carrier := { r : R | ∀ w : List A, coeff w r.1 ≠ 0 → w.length = n }
  zero_mem' w hw := by simp [coeff, toMA] at hw
  add_mem' {a b} ha hb w hw := by
    by_cases h : coeff w a.1 = 0
    · exact hb w fun h0 => hw (by
        change (toMA (a.1 + b.1)).coeff (FreeMonoid.ofList w) = 0
        rw [map_add, MonoidAlgebra.coeff_add, add_apply]
        exact congrArg₂ (· + ·) h h0 |>.trans (add_zero 0))
    · exact ha w h
  smul_mem' c {a} ha w hw := ha w fun h0 => hw (by
    change (toMA (c • a.1)).coeff (FreeMonoid.ofList w) = 0
    rw [map_smul, MonoidAlgebra.coeff_smul, smul_apply, smul_eq_mul]; exact mul_eq_zero_of_right c h0)

open scoped Classical in
def filteredSubmodule {K A : Type*} [Field K]
    (R : Subalgebra K (FreeAlgebra K A)) (n : ℕ) : Submodule K R where
  carrier := { r : R | polyDeg r.1 ≤ n }
  zero_mem' := by simp [polyDeg, toMA]
  add_mem' {a b} ha hb := by
    have ha' : (toMA a.1).coeff.support.sup (fun w : FreeMonoid A => w.toList.length) ≤ n := ha
    have hb' : (toMA b.1).coeff.support.sup (fun w : FreeMonoid A => w.toList.length) ≤ n := hb
    change (toMA (a.1 + b.1)).coeff.support.sup (fun w : FreeMonoid A => w.toList.length) ≤ n
    rw [map_add]
    exact Finset.sup_le fun w hw => by
      rcases Finset.mem_union.mp (Finsupp.support_add hw) with h₁ | h₂
      · exact (Finset.le_sup (f := fun u : FreeMonoid A => u.toList.length) h₁).trans ha'
      · exact (Finset.le_sup (f := fun u : FreeMonoid A => u.toList.length) h₂).trans hb'
  smul_mem' c {a} ha := by
    have ha' : (toMA a.1).coeff.support.sup (fun w : FreeMonoid A => w.toList.length) ≤ n := ha
    change (toMA (c • a.1)).coeff.support.sup (fun w : FreeMonoid A => w.toList.length) ≤ n
    rw [map_smul]
    exact Finset.sup_le fun w hw =>
      (Finset.le_sup (f := fun u : FreeMonoid A => u.toList.length) (Finsupp.support_smul hw)).trans ha'

noncomputable def hilbertSeries {K A : Type*} [Field K]
    (R : Subalgebra K (FreeAlgebra K A)) : PowerSeries ℚ :=
  PowerSeries.mk fun n => (Module.finrank K (homogSubmodule R n) : ℚ)

noncomputable def filteredHilbertCoeff {K A : Type*} [Field K]
    (R : Subalgebra K (FreeAlgebra K A)) : ℕ → ℕ
  | 0 => Module.finrank K (filteredSubmodule R 0)
  | n + 1 => Module.finrank K (filteredSubmodule R (n + 1)) -
      Module.finrank K (filteredSubmodule R n)

noncomputable def filteredHilbertSeries {K A : Type*} [Field K]
    (R : Subalgebra K (FreeAlgebra K A)) : PowerSeries ℚ :=
  PowerSeries.mk fun n => (filteredHilbertCoeff R n : ℚ)

def IsRationalSeries (F : PowerSeries ℚ) : Prop :=
  ∃ P Q : Polynomial ℚ, Q.coeff 0 ≠ 0 ∧ (Q : PowerSeries ℚ) * F = (P : PowerSeries ℚ)

def IsAlgebraicSeries (F : PowerSeries ℚ) : Prop :=
  ∃ A : Polynomial (Polynomial ℚ),
    A ≠ 0 ∧ Polynomial.aeval F (A.map (Polynomial.coeToPowerSeries.ringHom (R := ℚ))) = 0

noncomputable def wordWeight {K A B : Type*} [CommSemiring K]
    (g : B → FreeAlgebra K A) (ws : List B) : ℕ :=
  (ws.map fun b => polyDeg (g b)).sum

def FreeTwoLetterPred (K : Type*) [Field K] (Y : RawPolyList (Fin 2) K) : Prop :=
  IsFreeFinAlgSubalgebra (adjoinRawPolyList Y)

def FreeBoundedDegPred (K : Type*) [Field K] (d : ℕ) (Y : BoundedDegInput K d) : Prop :=
  IsFreeFinAlgSubalgebra (adjoinRawPolyList Y.1)

def FPTwoLetterHomogPred (K : Type*) [Field K] (Y : HomogTwoLetterInput K) : Prop :=
  IsFinitelyPresentedAlg K (adjoinRawPolyList Y.1)

def FPBoundedDegHomogPred (K : Type*) [Field K] (d : ℕ) (Y : HomogBoundedDegInput K d) : Prop :=
  IsFinitelyPresentedAlg K (adjoinRawPolyList Y.1)

def RatHilbertTwoLetterHomogPred (K : Type*) [Field K] (Y : HomogTwoLetterInput K) : Prop :=
  IsRationalSeries (hilbertSeries (adjoinRawPolyList Y.1))

def AlgHilbertTwoLetterHomogPred (K : Type*) [Field K] (Y : HomogTwoLetterInput K) : Prop :=
  IsAlgebraicSeries (hilbertSeries (adjoinRawPolyList Y.1))

def RatHilbertBoundedDegHomogPred (K : Type*) [Field K] (d : ℕ)
    (Y : HomogBoundedDegInput K d) : Prop :=
  IsRationalSeries (hilbertSeries (adjoinRawPolyList Y.1))

def AlgHilbertBoundedDegHomogPred (K : Type*) [Field K] (d : ℕ)
    (Y : HomogBoundedDegInput K d) : Prop :=
  IsAlgebraicSeries (hilbertSeries (adjoinRawPolyList Y.1))

def FreeFinExtBoundedDegPred (p d : ℕ) [Fact p.Prime] (x : BoundedFinExtInput p d) : Prop :=
  ∃ h : ValidFinExtPoly x.1.1,
    haveI : Fact (Irreducible (listToPoly x.1.1)) := ⟨h.2.2⟩
    IsFreeFinAlgSubalgebra (adjoinFinExt (listToPoly x.1.1) x.1.2)

def FPFinExtHomogBoundedDegPred (p d : ℕ) [Fact p.Prime]
    (x : HomogBoundedFinExtInput p d) : Prop :=
  ∃ h : ValidFinExtPoly x.1.1,
    haveI : Fact (Irreducible (listToPoly x.1.1)) := ⟨h.2.2⟩
    IsFinitelyPresentedAlg (AdjoinRoot (listToPoly x.1.1)) (adjoinFinExt (listToPoly x.1.1) x.1.2)

def RatHilbertFinExtHomogBoundedDegPred (p d : ℕ) [Fact p.Prime]
    (x : HomogBoundedFinExtInput p d) : Prop :=
  ∃ h : ValidFinExtPoly x.1.1,
    haveI : Fact (Irreducible (listToPoly x.1.1)) := ⟨h.2.2⟩
    IsRationalSeries (hilbertSeries (adjoinFinExt (listToPoly x.1.1) x.1.2))

def AlgHilbertFinExtHomogBoundedDegPred (p d : ℕ) [Fact p.Prime]
    (x : HomogBoundedFinExtInput p d) : Prop :=
  ∃ h : ValidFinExtPoly x.1.1,
    haveI : Fact (Irreducible (listToPoly x.1.1)) := ⟨h.2.2⟩
    IsAlgebraicSeries (hilbertSeries (adjoinFinExt (listToPoly x.1.1) x.1.2))

def ComputablePredEnc {α : Type*} [Encodable α] (P : α → Prop) : Prop :=
  ∃ f : ℕ → Bool, Computable f ∧ ∀ x : α, f (Encodable.encode x) = true ↔ P x

def ComputableEnc {α β : Type*} [Encodable α] [Encodable β] (f : α → β) : Prop :=
  ∃ g : ℕ → Option ℕ, Computable g ∧ ∀ x : α, g (Encodable.encode x) = some (Encodable.encode (f x))

def ManyOneRedEnc {α β : Type*} [Encodable α] [Encodable β] (P : α → Prop) (Q : β → Prop) : Prop :=
  ∃ f : α → β, ComputableEnc f ∧ ∀ x : α, P x ↔ Q (f x)

def IsPi01Enc {α : Type*} [Encodable α] (P : α → Prop) : Prop :=
  ∃ R : α → ℕ → Prop,
    ComputablePredEnc (fun p : α × ℕ => R p.1 p.2) ∧ ∀ x, P x ↔ ∀ n : ℕ, R x n

def IsPi01CompleteEnc {α : Type*} [Encodable α] (P : α → Prop) : Prop :=
  IsPi01Enc P ∧ ∀ {β : Type} [Primcodable β] (Q : β → Prop),
    (∃ R : β → ℕ → Prop, ComputablePred (fun p : β × ℕ => R p.1 p.2) ∧ ∀ y, Q y ↔ ∀ n, R y n) →
    ManyOneRedEnc Q P

def IsSigma02Enc {α : Type*} [Encodable α] (P : α → Prop) : Prop :=
  ∃ R : α → ℕ → ℕ → Prop,
    ComputablePredEnc (fun p : α × ℕ × ℕ => R p.1 p.2.1 p.2.2) ∧
    ∀ x, P x ↔ ∃ m : ℕ, ∀ n : ℕ, R x m n

def IsSigma02CompleteEnc {α : Type*} [Encodable α] (P : α → Prop) : Prop :=
  IsSigma02Enc P ∧ ∀ {β : Type} [Primcodable β] (Q : β → Prop),
    (∃ R : β → ℕ → ℕ → Prop, ComputablePred (fun p : β × ℕ × ℕ => R p.1 p.2.1 p.2.2) ∧
      ∀ y, Q y ↔ ∃ m : ℕ, ∀ n : ℕ, R y m n) →
    ManyOneRedEnc Q P

def FinCodeDomain (c : Nat.Partrec.Code) : Prop := Set.Finite { n : ℕ | (c.eval n).Dom }

abbrev BinaryPCPInstance := List (List Bool × List Bool)

def HasBinaryPCPSolution (inst : BinaryPCPInstance) : Prop :=
  ∃ idxs : List (Fin inst.length),
    idxs ≠ [] ∧
    (idxs.flatMap fun i => (inst[i.1]'i.2).1) = (idxs.flatMap fun i => (inst[i.1]'i.2).2) ∧
    (∀ p ∈ inst, p.1 ≠ [] ∧ p.2 ≠ [])

/-! ### 4. Weighted One-Marker Rewrite Systems and One-Marker Paths -/

structure OneMarkerPattern (Alph Z : Type*) where
  markerRight : Bool
  tape : Alph
  marker : Z
  deriving DecidableEq

structure OneMarkerCfg (Alph Z : Type*) where
  left : List Alph
  marker : Z
  right : List Alph
  deriving DecidableEq

structure WeightedRewriteSystem (K : Type*) [Field K]
    (Alph Z RuleIdx : Type*) (r : ℕ) where
  lhs : RuleIdx → OneMarkerPattern Alph Z
  rhs : RuleIdx → OneMarkerPattern Alph Z
  weight : RuleIdx → Matrix (Fin r) (Fin r) K
  weight_invertible : ∀ ρ, IsUnit (weight ρ).det

def WeightedRewriteSystem.source {K : Type*} [Field K] {Alph Z RuleIdx : Type*} {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r)
    (e : List Alph × RuleIdx × List Alph) : OneMarkerCfg Alph Z :=
  let pat := W.lhs e.2.1
  if pat.markerRight then ⟨e.1 ++ [pat.tape], pat.marker, e.2.2⟩
  else ⟨e.1, pat.marker, pat.tape :: e.2.2⟩

def WeightedRewriteSystem.target {K : Type*} [Field K] {Alph Z RuleIdx : Type*} {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r)
    (e : List Alph × RuleIdx × List Alph) : OneMarkerCfg Alph Z :=
  let pat := W.rhs e.2.1
  if pat.markerRight then ⟨e.1 ++ [pat.tape], pat.marker, e.2.2⟩
  else ⟨e.1, pat.marker, pat.tape :: e.2.2⟩

def WeightedRewriteSystem.outdegLeOne {K : Type*} [Field K] {Alph Z RuleIdx : Type*} {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r) : Prop :=
  ∀ {e₁ e₂ : List Alph × RuleIdx × List Alph}, W.source e₁ = W.source e₂ → e₁ = e₂

def WeightedRewriteSystem.IsCycle {K : Type*} [Field K] {Alph Z RuleIdx : Type*} {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r)
    (edges : List (List Alph × RuleIdx × List Alph)) : Prop :=
  ∃ h : edges ≠ [],
    (∀ i (hi : i + 1 < edges.length),
      W.target (edges[i]'(Nat.lt_of_succ_lt hi)) = W.source (edges[i + 1]'hi)) ∧
    W.target (edges.getLast h) = W.source (edges.head h)

def WeightedRewriteSystem.IsSimpleCycle {K : Type*} [Field K] {Alph Z RuleIdx : Type*} {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r)
    (edges : List (List Alph × RuleIdx × List Alph)) : Prop :=
  W.IsCycle edges ∧ (edges.map W.source).Nodup

def WeightedRewriteSystem.IsCoreCycle {K : Type*} [Field K] {Alph Z RuleIdx : Type*} {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r)
    (edges : List (List Alph × RuleIdx × List Alph)) : Prop :=
  W.IsSimpleCycle edges ∧
    (∃ e ∈ edges, e.1 = []) ∧ (∃ e ∈ edges, e.2.2 = [])

def WeightedRewriteSystem.OneCellAcyclic {K : Type*} [Field K] {Alph Z RuleIdx : Type*} {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r) : Prop :=
  ∀ edges : List (List Alph × RuleIdx × List Alph),
    W.IsCycle edges → ∃ e ∈ edges, e.1 ≠ [] ∨ e.2.2 ≠ []

noncomputable def WeightedRewriteSystem.cycleProduct {K : Type*} [Field K]
    {Alph Z RuleIdx : Type*} {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r) :
    List RuleIdx → Matrix (Fin r) (Fin r) K
  | [] => 1
  | ρ :: rest => W.cycleProduct rest * W.weight ρ

noncomputable def WeightedRewriteSystem.diffPoly {K : Type*} [Field K]
    {Alph Z RuleIdx : Type*} {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r) (ρ : RuleIdx) (j : Fin r) :
    FreeAlgebra K (Alph ⊕ (Z × Fin r)) :=
  let lhsP := W.lhs ρ
  let rhsP := W.rhs ρ
  let lhsW := if lhsP.markerRight then
    FreeAlgebra.ι K (Sum.inl lhsP.tape) * FreeAlgebra.ι K (Sum.inr (lhsP.marker, j))
  else FreeAlgebra.ι K (Sum.inr (lhsP.marker, j)) * FreeAlgebra.ι K (Sum.inl lhsP.tape)
  let rhsW (i : Fin r) := if rhsP.markerRight then
    FreeAlgebra.ι K (Sum.inl rhsP.tape) * FreeAlgebra.ι K (Sum.inr (rhsP.marker, i))
  else FreeAlgebra.ι K (Sum.inr (rhsP.marker, i)) * FreeAlgebra.ι K (Sum.inl rhsP.tape)
  lhsW - ∑ i : Fin r, W.weight ρ i j • rhsW i

noncomputable def WeightedRewriteSystem.evalHom {K : Type*} [Field K]
    {Alph Z RuleIdx : Type*} {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r) :
    FreeAlgebra K (Alph ⊕ (RuleIdx × Fin r)) →ₐ[K] FreeAlgebra K (Alph ⊕ (Z × Fin r)) :=
  FreeAlgebra.lift K fun s => match s with
    | Sum.inl a => FreeAlgebra.ι K (Sum.inl a)
    | Sum.inr (ρ, j) => W.diffPoly ρ j

noncomputable def WeightedRewriteSystem.subalgebra {K : Type*} [Field K]
    {Alph Z RuleIdx : Type*} {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r) :
    Subalgebra K (FreeAlgebra K (Alph ⊕ (Z × Fin r))) :=
  Algebra.adjoin K
    (Set.range (fun a : Alph => FreeAlgebra.ι K (Sum.inl a)) ∪
     Set.range (fun p : RuleIdx × Fin r => W.diffPoly p.1 p.2))

noncomputable def coreEigenspace {K Alph Z RuleIdx : Type*} [Field K] {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r)
    (c : List (List Alph × RuleIdx × List Alph)) : Submodule K (Fin r → K) :=
  LinearMap.ker (1 - Matrix.toLin' (W.cycleProduct (c.map fun e => e.2.1)))

def edgeToWord {Alph RuleIdx : Type*} {r : ℕ}
    (e : List Alph × RuleIdx × List Alph) (j : Fin r) :
    List (Alph ⊕ (RuleIdx × Fin r)) :=
  e.1.map Sum.inl ++ [Sum.inr (e.2.1, j)] ++ e.2.2.map Sum.inl

def walkVec {K Alph Z RuleIdx : Type*} [Field K] {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r)
    (c : List (List Alph × RuleIdx × List Alph)) (v : Fin r → K) : ℕ → (Fin r → K)
  | 0 => v
  | t + 1 => match c[t]? with
    | some e => Matrix.mulVec (W.weight e.2.1) (walkVec W c v t)
    | none => walkVec W c v t

noncomputable def cycleElement {K Alph Z RuleIdx : Type*} [Field K] {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r)
    (c : List (List Alph × RuleIdx × List Alph)) (v : Fin r → K) :
    FreeAlgebra K (Alph ⊕ (RuleIdx × Fin r)) :=
  ∑ t : Fin c.length, ∑ j : Fin r,
    walkVec W c v t.1 j • evalWord (edgeToWord (c[t.1]'t.2) j)

noncomputable def cfgRank {Alph Z : Type*} [Fintype Alph] [Fintype Z]
    (cfg : OneMarkerCfg Alph Z) : ℕ :=
  Encodable.encode
    (cfg.left.map (fun a => (Fintype.equivFin Alph a).1),
     (Fintype.equivFin Z cfg.marker).1,
     cfg.right.map (fun a => (Fintype.equivFin Alph a).1))

def WeightedRewriteSystem.IsCanonCore {K Alph Z RuleIdx : Type*} [Field K]
    [Fintype Alph] [Fintype Z] {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r)
    (c : List (List Alph × RuleIdx × List Alph)) : Prop :=
  W.IsCoreCycle c ∧
    ∃ h : c ≠ [], ∀ e ∈ c.tail, cfgRank (W.source (c.head h)) < cfgRank (W.source e)

open scoped Classical in
noncomputable def canonCoreBasisFinset {K Alph Z RuleIdx : Type*} [Field K] {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r)
    (c₀ : List (List Alph × RuleIdx × List Alph)) :
    Finset (FreeAlgebra K (Alph ⊕ (RuleIdx × Fin r))) :=
  Finset.univ.image fun i : Fin (Module.finrank K (coreEigenspace W c₀)) =>
    cycleElement W c₀ ((Module.finBasis K (coreEigenspace W c₀)) i).1

def edgeTapeLen {Alph RuleIdx : Type*} (e : List Alph × RuleIdx × List Alph) : ℕ :=
  e.1.length + 1 + e.2.2.length

def coreTapeLen {Alph RuleIdx : Type*} (c : List (List Alph × RuleIdx × List Alph)) : ℕ :=
  (c.head?.map edgeTapeLen).getD 0

open scoped Classical in
noncomputable def coreCycleCoeff {K Alph Z RuleIdx : Type*} [Field K]
    [Fintype Alph] [Fintype Z] [Fintype RuleIdx]
    {r : ℕ} (W : WeightedRewriteSystem K Alph Z RuleIdx r) (d : ℕ) : ℕ :=
  let S : Set (List (List Alph × RuleIdx × List Alph)) :=
    { c | W.IsCanonCore c ∧ coreTapeLen c + 1 = d }
  if h : S.Finite then ∑ c ∈ h.toFinset, Module.finrank K (coreEigenspace W c) else 0

noncomputable def coreCycleSeries {K Alph Z RuleIdx : Type*} [Field K]
    [Fintype Alph] [Fintype Z] [Fintype RuleIdx]
    {r : ℕ} (W : WeightedRewriteSystem K Alph Z RuleIdx r) : PowerSeries ℚ :=
  PowerSeries.mk fun d => (coreCycleCoeff W d : ℚ)

def fourRuleSystem (K : Type*) [inst : Field K] (r : ℕ) :
    WeightedRewriteSystem K (Fin 2) (Fin 4) (Fin 4) r where
  lhs
    | 0 => ⟨false, 0, 0⟩
    | 1 => ⟨false, 1, 1⟩
    | 2 => ⟨true, 0, 2⟩
    | 3 => ⟨false, 0, 3⟩
  rhs
    | 0 => ⟨true, 0, 1⟩
    | 1 => ⟨false, 1, 2⟩
    | 2 => ⟨false, 0, 3⟩
    | 3 => ⟨false, 0, 0⟩
  weight _ := 1
  weight_invertible _ := (congrArg IsUnit Matrix.det_one).mpr isUnit_one

def markerZ (K X : Type*) [CommSemiring K] : FreeAlgebra K (X ⊕ Unit) :=
  FreeAlgebra.ι K (Sum.inr ())

def leftMarkerSpace (K X : Type*) [Field K] : Submodule K (FreeAlgebra K (X ⊕ Unit)) :=
  Submodule.span K (Set.range fun x : X => FreeAlgebra.ι K (Sum.inl x) * markerZ K X)

def rightMarkerSpace (K X : Type*) [Field K] : Submodule K (FreeAlgebra K (X ⊕ Unit)) :=
  Submodule.span K (Set.range fun x : X => markerZ K X * FreeAlgebra.ι K (Sum.inl x))

noncomputable def oneMarkerSubalgebra {K X : Type*} [Field K]
    (W : Submodule K (FreeAlgebra K (X ⊕ Unit))) (lam : W →ₗ[K] K) :
    Subalgebra K (FreeAlgebra K (X ⊕ Unit)) :=
  Algebra.adjoin K
    (Set.range (fun x : X => FreeAlgebra.ι K (Sum.inl x)) ∪
     Set.range (fun w : W => w.1 + lam w • markerZ K X))

noncomputable def oneMarkerDisplayedEval {K X ι : Type*} [Field K]
    (W : Submodule K (FreeAlgebra K (X ⊕ Unit))) (lam : W →ₗ[K] K)
    (bW : Module.Basis ι K W) :
    FreeAlgebra K (X ⊕ ι) →ₐ[K] oneMarkerSubalgebra W lam :=
  FreeAlgebra.lift K fun g => match g with
    | Sum.inl x => ⟨FreeAlgebra.ι K (Sum.inl x), Algebra.subset_adjoin (Or.inl ⟨x, rfl⟩)⟩
    | Sum.inr j => ⟨(bW j).1 + lam (bW j) • markerZ K X, Algebra.subset_adjoin (Or.inr ⟨bW j, rfl⟩)⟩

noncomputable def binaryCubicEmbed (K : Type*) [CommSemiring K] :
    FreeAlgebra K (Fin 2 ⊕ Unit) →ₐ[K] FreeAlgebra K (Fin 2) :=
  FreeAlgebra.lift K fun a => match a with
    | Sum.inl 0 => FreeAlgebra.ι K 0 * FreeAlgebra.ι K 0
    | Sum.inl 1 => FreeAlgebra.ι K 0 * FreeAlgebra.ι K 1
    | Sum.inr () => FreeAlgebra.ι K 1

def decodeCubicWord : List (Fin 2) → List (Fin 2 ⊕ Unit)
  | 0 :: 0 :: rest => Sum.inl 0 :: decodeCubicWord rest
  | 0 :: 1 :: rest => Sum.inl 1 :: decodeCubicWord rest
  | 1 :: rest => Sum.inr () :: decodeCubicWord rest
  | _ => []

def cubicCode : (Fin 2 ⊕ Unit) → List (Fin 2)
  | Sum.inl 0 => [0, 0]
  | Sum.inl 1 => [0, 1]
  | Sum.inr () => [1]

lemma decodeCubicWord_flatMap (ws : List (Fin 2 ⊕ Unit)) :
    decodeCubicWord (ws.flatMap cubicCode) = ws := by
  induction ws with
  | nil => rfl
  | cons a ws ih =>
    cases a with
    | inl t =>
      fin_cases t <;> simpa [cubicCode, decodeCubicWord] using ih
    | inr u =>
      cases u
      simpa [cubicCode, decodeCubicWord] using ih

lemma binaryCubicEmbed_injective (K : Type*) [CommSemiring K] :
    Function.Injective (binaryCubicEmbed K) := by
  intro f g h
  apply toMA.injective
  ext w
  let encM : FreeMonoid (Fin 2 ⊕ Unit) →* FreeMonoid (Fin 2) :=
    FreeMonoid.lift fun a => FreeMonoid.ofList (cubicCode a)
  have hEnc_toList : ∀ u : FreeMonoid (Fin 2 ⊕ Unit),
      (encM u).toList = u.toList.flatMap cubicCode := by
    rintro ⟨l⟩
    induction l with
    | nil => rfl
    | cons a l ih =>
      change (encM (FreeMonoid.of a * FreeMonoid.ofList l)).toList = _
      rw [map_mul, FreeMonoid.toList_mul, FreeMonoid.lift_eval_of]
      simpa [List.flatMap_cons] using congrArg (cubicCode a ++ ·) ih
  have hEnc_inj : Function.Injective encM := fun u₁ u₂ heq =>
    FreeMonoid.toListEquiv.injective (show u₁.toList = u₂.toList by
      have h1 := congrArg (fun x => decodeCubicWord x.toList) heq
      simpa [hEnc_toList, decodeCubicWord_flatMap] using h1)
  have hmap : ∀ x : FreeAlgebra K (Fin 2 ⊕ Unit),
      toMA (binaryCubicEmbed K x) = MonoidAlgebra.mapDomain encM (toMA x) := by
    intro x
    have hcomp : toMA.toAlgHom.comp (binaryCubicEmbed K) =
        (MonoidAlgebra.mapDomainAlgHom K K encM).comp toMA.toAlgHom := by
      apply FreeAlgebra.hom_ext
      funext a
      cases a with
      | inl t => fin_cases t <;> simp [binaryCubicEmbed, encM, cubicCode, toMA, FreeAlgebra.equivMonoidAlgebraFreeMonoid]
      | inr u => cases u; simp [binaryCubicEmbed, encM, cubicCode, toMA, FreeAlgebra.equivMonoidAlgebraFreeMonoid]
    exact congrArg (fun φ : FreeAlgebra K (Fin 2 ⊕ Unit) →ₐ[K] _ => φ x) hcomp
  have hcoeff := congrArg (fun y => (toMA y).coeff (encM w)) h
  rw [hmap, hmap] at hcoeff
  change Finsupp.mapDomain encM (toMA f).coeff (encM w) = Finsupp.mapDomain encM (toMA g).coeff (encM w) at hcoeff
  have hEval : ∀ (x : FreeMonoid (Fin 2 ⊕ Unit) →₀ K),
      Finsupp.mapDomain encM x (encM w) = x w := fun x => by
    rw [Finsupp.mapDomain_apply, Finsupp.sum]
    by_cases hw : w ∈ x.support
    · rw [Finset.sum_eq_single w]
      · simp
      · intro u _ hne
        exact Finsupp.single_eq_of_ne (fun heq => hne (hEnc_inj heq.symm))
      · intro hnot; exact absurd hw hnot
    · rw [Finset.sum_eq_zero]
      · exact (Finsupp.notMem_support_iff.mp hw).symm
      · intro u hu
        exact Finsupp.single_eq_of_ne (fun heq => hw ((hEnc_inj heq.symm) ▸ hu))
  exact (hEval (toMA f).coeff).symm.trans (hcoeff.trans (hEval (toMA g).coeff))

noncomputable def binaryCubicDisplayedEval {K : Type*} [Field K]
    (W : Submodule K (FreeAlgebra K (Fin 2 ⊕ Unit))) (lam : W →ₗ[K] K)
    {ι : Type*} (bW : Module.Basis ι K W) :
    FreeAlgebra K (Fin 2 ⊕ ι) →ₐ[K]
      Subalgebra.map (binaryCubicEmbed K) (oneMarkerSubalgebra W lam) :=
  (Subalgebra.equivMapOfInjective (oneMarkerSubalgebra W lam) (binaryCubicEmbed K)
    (binaryCubicEmbed_injective K)).toAlgHom.comp (oneMarkerDisplayedEval W lam bW)

/-! ### 5. Bridge Lemmas to `DecidingAbstractFreenessFull` -/

section Bridge

private lemma toLibEff {K : Type*} [Field K] [DecidableEq K] [Primcodable K]
    [h : EffectiveField K] : DecidingAbstractFreenessFull.EffectiveField K where
  computable_add := h.computable_add
  computable_neg := h.computable_neg
  computable_mul := h.computable_mul
  computable_inv := h.computable_inv

private lemma computablePred_of_bool_sol {α : Type*} [Primcodable α] {b : α → Bool}
    (hb : Computable b) {P : α → Prop} (hP : ∀ x, b x = true ↔ P x) : ComputablePred P :=
  ⟨fun x => decidable_of_iff (b x = true) (hP x),
   hb.of_eq fun x => by
     cases hbx : b x
     · exact (@decide_eq_false (P x) (decidable_of_iff (b x = true) (hP x))
         (fun hp => by rw [(hP x).mpr hp] at hbx; cases hbx)).symm
     · exact (@decide_eq_true (P x) (decidable_of_iff (b x = true) (hP x))
         ((hP x).mp hbx)).symm⟩

private lemma computablePred_of_enc {α : Type*} [Primcodable α] {P : α → Prop}
    (h : ComputablePredEnc P) : ComputablePred P := by
  rcases h with ⟨f, hf, hspec⟩
  exact computablePred_of_bool_sol (hf.comp Computable.encode) hspec

private lemma computable_option_map_getD_false {α : Type*} [Primcodable α]
    {b : α → Bool} (hb : Computable b) :
    Computable (fun n : ℕ => ((Encodable.decode (α := α) n).map b).getD false) := by
  have hmap : Computable (fun n : ℕ => (Encodable.decode (α := α) n).map b) :=
    Computable.option_map Computable.decode (hb.comp Computable.snd).to₂
  have hget : Computable (fun o : Option Bool => o.getD false) :=
    (Computable.option_casesOn Computable.id (Computable.const false) Computable.snd.to₂).of_eq
      fun o => by cases o <;> rfl
  exact hget.comp hmap

private lemma computable_option_map_enc {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → β} (hf : Computable f) :
    Computable (fun n : ℕ => (Encodable.decode (α := α) n).map fun x => Encodable.encode (f x)) :=
  Computable.option_map Computable.decode ((Computable.encode.comp hf).comp Computable.snd).to₂

private lemma computablePredEnc_of_pred {α : Type*} [Primcodable α] {P : α → Prop}
    (h : ComputablePred P) : ComputablePredEnc P := by
  rcases h with ⟨d, hd⟩
  have hmap := computable_option_map_getD_false (b := fun x : α => @decide (P x) (d x)) hd
  refine ⟨_, hmap, fun x => ?_⟩
  simp only [Encodable.encodek, Option.map_some, Option.getD_some, decide_eq_true_eq]

private lemma computablePredEnc_subtype_iff {α : Type*} [Primcodable α] {p : α → Prop}
    (pSub : Primcodable { x : α // p x })
    (henc : ∀ x : { x : α // p x }, @Encodable.encode _ pSub.toEncodable x = Encodable.encode x.1)
    {encCh : Encodable { x : α // p x }}
    (hencCh : ∀ x : { x : α // p x }, @Encodable.encode _ encCh x = Encodable.encode x.1)
    {P : { x : α // p x } → Prop} :
    @ComputablePredEnc _ encCh P ↔ @ComputablePred _ pSub P := by
  let _ := pSub
  constructor
  · rintro ⟨f, hf, hspec⟩
    refine computablePred_of_bool_sol (hf.comp (@Computable.encode _ pSub)) fun x => ?_
    rw [henc x, ← hencCh x]
    exact hspec x
  · intro h
    rcases @computablePredEnc_of_pred _ pSub P h with ⟨f, hf, hspec⟩
    refine ⟨f, hf, fun x => ?_⟩
    rw [(hencCh x).trans (henc x).symm]
    exact hspec x

private lemma computableEnc_of_comp_enc {α β : Type*}
    (pα : Primcodable α) (pβ : Primcodable β)
    {encα : Encodable α} {encβ : Encodable β}
    (hα : ∀ x : α, @Encodable.encode _ encα x = @Encodable.encode _ pα.toEncodable x)
    (hβ : ∀ y : β, @Encodable.encode _ encβ y = @Encodable.encode _ pβ.toEncodable y)
    {f : α → β} (hf : @Computable _ _ pα pβ f) : @ComputableEnc α β encα encβ f := by
  refine ⟨_, @computable_option_map_enc _ _ pα pβ f hf, fun x => ?_⟩
  rw [hα x, hβ (f x)]
  simp [@Encodable.encodek _ pα.toEncodable]

private lemma computableEnc_of_comp {α β : Type*} [pα : Primcodable α] [pβ : Primcodable β]
    {f : α → β} (hf : Computable f) : ComputableEnc f :=
  computableEnc_of_comp_enc pα pβ (fun _ => rfl) (fun _ => rfl) hf

private lemma isPi01CompleteEnc_of_lib_enc {α : Type*}
    (pα : Primcodable α)
    {encα : Encodable α}
    (hα : ∀ x : α, @Encodable.encode _ encα x = @Encodable.encode _ pα.toEncodable x)
    {P : α → Prop} (h : @DecidingAbstractFreenessFull.IsPi01Complete α pα P) :
    @IsPi01CompleteEnc α encα P := by
  refine ⟨?_, ?_⟩
  · rcases h.1 with ⟨R, ⟨d, hR⟩, hiff⟩
    have hmap := @computable_option_map_getD_false (α × ℕ) (@Primcodable.prod α ℕ pα inferInstance)
      (fun p => @decide (R p.1 p.2) (d p)) hR
    refine ⟨R, ⟨_, hmap, fun p => ?_⟩, hiff⟩
    have hp : @Encodable.encode (α × ℕ) (by let _ := encα; exact inferInstance) p =
        @Encodable.encode (α × ℕ) (@Primcodable.prod α ℕ pα inferInstance).toEncodable p := by
      change Nat.pair (@Encodable.encode _ encα p.1) (Encodable.encode p.2) =
        Nat.pair (@Encodable.encode _ pα.toEncodable p.1) (Encodable.encode p.2)
      rw [hα p.1]
    rw [hp]
    simp [@Encodable.encodek _ (@Primcodable.prod α ℕ pα inferInstance).toEncodable]
  · intro β _ Q hQ
    rcases h.2 Q hQ with ⟨f, hf, hiff⟩
    exact ⟨f, computableEnc_of_comp_enc inferInstance pα (fun _ => rfl) hα hf, hiff⟩

private lemma isSigma02CompleteEnc_of_lib_enc {α : Type*}
    (pα : Primcodable α)
    {encα : Encodable α}
    (hα : ∀ x : α, @Encodable.encode _ encα x = @Encodable.encode _ pα.toEncodable x)
    {P : α → Prop} (h : @DecidingAbstractFreenessFull.IsSigma02Complete α pα P) :
    @IsSigma02CompleteEnc α encα P := by
  refine ⟨?_, ?_⟩
  · rcases h.1 with ⟨R, ⟨d, hR⟩, hiff⟩
    have hmap := @computable_option_map_getD_false (α × ℕ × ℕ)
      (@Primcodable.prod α (ℕ × ℕ) pα inferInstance)
      (fun p => @decide (R p.1 p.2.1 p.2.2) (d p)) hR
    refine ⟨R, ⟨_, hmap, fun p => ?_⟩, hiff⟩
    have hp : @Encodable.encode (α × ℕ × ℕ) (by let _ := encα; exact inferInstance) p =
        @Encodable.encode (α × ℕ × ℕ) (@Primcodable.prod α (ℕ × ℕ) pα inferInstance).toEncodable p := by
      change Nat.pair (@Encodable.encode _ encα p.1) (Encodable.encode p.2) =
        Nat.pair (@Encodable.encode _ pα.toEncodable p.1) (Encodable.encode p.2)
      rw [hα p.1]
    rw [hp]
    simp [@Encodable.encodek _ (@Primcodable.prod α (ℕ × ℕ) pα inferInstance).toEncodable]
  · intro β _ Q hQ
    rcases h.2 Q hQ with ⟨f, hf, hiff⟩
    exact ⟨f, computableEnc_of_comp_enc inferInstance pα (fun _ => rfl) hα hf, hiff⟩

-- Predicate/definition identity bridges.
private lemma isFreeFin_iff {K A : Type*} [CommSemiring K] (R : Subalgebra K (FreeAlgebra K A)) :
    IsFreeFinAlgSubalgebra R ↔ DecidingAbstractFreenessFull.IsFreeFinAlgSubalgebra R := Iff.rfl

private lemma isFreeAlg_iff.{u, v, w} {K : Type u} {A : Type v} [CommSemiring K]
    (R : Subalgebra K (FreeAlgebra K A)) :
    IsFreeAlgSubalgebra.{u, v, w} R ↔ DecidingAbstractFreenessFull.IsFreeAlgSubalgebra.{u, v, w} R := Iff.rfl

private lemma isFP_iff {K R : Type*} [Field K] [Ring R] [Algebra K R] :
    IsFinitelyPresentedAlg K R ↔ DecidingAbstractFreenessFull.IsFinitelyPresentedAlg K R := by
  constructor
  · rintro ⟨n, φ, G, hsurj, hker⟩; exact ⟨n, φ, hsurj, G, hker⟩
  · rintro ⟨n, φ, hsurj, G, hker⟩; exact ⟨n, φ, G, hsurj, hker⟩

private lemma isRat_iff (F : PowerSeries ℚ) :
    IsRationalSeries F ↔ DecidingAbstractFreenessFull.IsRationalSeries F := Iff.rfl

private lemma isAlg_iff (F : PowerSeries ℚ) :
    IsAlgebraicSeries F ↔ DecidingAbstractFreenessFull.IsAlgebraicSeries F := Iff.rfl

private lemma hasPCP_iff (P : BinaryPCPInstance) :
    HasBinaryPCPSolution P ↔ DecidingAbstractFreenessFull.HasBinaryPCPSolution P := Iff.rfl

private lemma evalWord_eq {K A : Type*} [CommSemiring K] (w : List A) :
    evalWord (K := K) w = DecidingAbstractFreenessFull.evalWord (K := K) w := by
  induction w with
  | nil => rfl
  | cons a rest ih => simp [evalWord, DecidingAbstractFreenessFull.evalWord]

private lemma evalRawPoly_eq {K A : Type*} [CommSemiring K] (p : RawPoly A K) :
    evalRawPoly p = DecidingAbstractFreenessFull.evalRawPoly p := by
  dsimp only [evalRawPoly, DecidingAbstractFreenessFull.evalRawPoly]
  rw [List.map_congr_left fun t _ => congrArg (t.2 • ·) (evalWord_eq t.1)]

private lemma adjoinRawPolyList_eq {K A : Type*} [CommSemiring K] (Y : RawPolyList A K) :
    adjoinRawPolyList Y = DecidingAbstractFreenessFull.adjoinRawPolyList Y := by
  dsimp only [adjoinRawPolyList, DecidingAbstractFreenessFull.adjoinRawPolyList]
  congr 1

private lemma evalRawPolyFin_eq {K : Type*} [CommSemiring K] (n : ℕ) (p : RawPoly ℕ K) :
    evalRawPolyFin n p = DecidingAbstractFreenessFull.evalRawPolyFin n p := rfl

private lemma polyDeg_eq {K A : Type*} [CommSemiring K] (p : FreeAlgebra K A) :
    polyDeg p = DecidingAbstractFreenessFull.polyDeg p := rfl

private lemma rawPolyMapCoeff_eq {α β γ : Type*} (f : β → γ) (p : RawPoly α β) :
    RawPoly.mapCoeff f p = DecidingAbstractFreenessFull.RawPoly.mapCoeff f p := rfl

private lemma homogSubmodule_eq {K A : Type*} [Field K]
    (R : Subalgebra K (FreeAlgebra K A)) (n : ℕ) :
    homogSubmodule R n = DecidingAbstractFreenessFull.homogSubmodule R n := by
  ext r; rfl

private lemma hilbertSeries_eq {K A : Type*} [Field K] (R : Subalgebra K (FreeAlgebra K A)) :
    hilbertSeries R = DecidingAbstractFreenessFull.hilbertSeries R := by
  ext n
  simp only [hilbertSeries, DecidingAbstractFreenessFull.hilbertSeries,
    DecidingAbstractFreenessFull.hilbertCoeff, PowerSeries.coeff_mk]
  exact congrArg Nat.cast (LinearEquiv.finrank_eq (LinearEquiv.ofEq _ _ (homogSubmodule_eq R n)))

private lemma filteredSubmodule_eq {K A : Type*} [Field K]
    (R : Subalgebra K (FreeAlgebra K A)) (n : ℕ) :
    filteredSubmodule R n = DecidingAbstractFreenessFull.filteredSubmodule R n := by
  ext r; rfl

private lemma filteredHilbertSeries_eq {K A : Type*} [Field K]
    (R : Subalgebra K (FreeAlgebra K A)) :
    filteredHilbertSeries R = DecidingAbstractFreenessFull.filteredHilbertSeries R := by
  ext n
  simp only [filteredHilbertSeries, DecidingAbstractFreenessFull.filteredHilbertSeries,
    PowerSeries.coeff_mk, filteredHilbertCoeff, DecidingAbstractFreenessFull.filteredHilbertCoeff]
  cases n with
  | zero =>
    exact congrArg Nat.cast (LinearEquiv.finrank_eq (LinearEquiv.ofEq _ _ (filteredSubmodule_eq R 0)))
  | succ m =>
    have h1 := LinearEquiv.finrank_eq (LinearEquiv.ofEq _ _ (filteredSubmodule_eq R (m + 1)))
    have h0 := LinearEquiv.finrank_eq (LinearEquiv.ofEq _ _ (filteredSubmodule_eq R m))
    exact congrArg Nat.cast (by dsimp only; rw [h1, h0])

private lemma leftMarkerSpace_eq (K X : Type*) [Field K] :
    leftMarkerSpace K X = DecidingAbstractFreenessFull.leftMarkerSpace K X := rfl

private lemma rightMarkerSpace_eq (K X : Type*) [Field K] :
    rightMarkerSpace K X = DecidingAbstractFreenessFull.rightMarkerSpace K X := rfl

private lemma oneMarkerSubalgebra_eq {K X : Type*} [Field K]
    (W : Submodule K (FreeAlgebra K (X ⊕ Unit))) (lam : W →ₗ[K] K) :
    oneMarkerSubalgebra W lam = DecidingAbstractFreenessFull.oneMarkerSubalgebra W lam := rfl

private lemma binaryCubicEmbed_eq (K : Type*) [CommSemiring K] :
    binaryCubicEmbed K = DecidingAbstractFreenessFull.binaryCubicEmbed K := rfl

private lemma markerZ_eq (K X : Type*) [CommSemiring K] :
    markerZ K X = DecidingAbstractFreenessFull.markerZ K X := rfl

private lemma adjoinQuadBinom_eq (K : Type*) [CommRing K] (x : QuadBinomInput) :
    adjoinQuadBinom K x = DecidingAbstractFreenessFull.adjoinQuadBinom K x := rfl

private lemma adjoinVarAlph_eq {K : Type*} [CommSemiring K] (x : VarAlphInput K) :
    adjoinVarAlph x = DecidingAbstractFreenessFull.adjoinVarAlph x := rfl

private lemma adjoinHomogVarAlphBoundedDeg_eq {K : Type*} [CommRing K] {d : ℕ}
    (x : HomogVarAlphBoundedDegInput K d) :
    adjoinHomogVarAlphBoundedDeg x = DecidingAbstractFreenessFull.adjoinHomogVarAlphBoundedDeg x := rfl

private lemma validFinExtPoly_iff {p : ℕ} [Fact p.Prime] (q : List (ZMod p)) :
    ValidFinExtPoly q ↔ DecidingAbstractFreenessFull.ValidFinExtPoly q := by
  simp only [ValidFinExtPoly, DecidingAbstractFreenessFull.ValidFinExtPoly]
  have h : listToPoly q = DecidingAbstractFreenessFull.listToPoly q := by
    induction q with
    | nil => rfl
    | cons c r ih => simp [listToPoly, DecidingAbstractFreenessFull.listToPoly, ih]
  rw [h]

private lemma listToPoly_eq {R : Type*} [Semiring R] (cs : List R) :
    listToPoly cs = DecidingAbstractFreenessFull.listToPoly cs := by
  induction cs with
  | nil => rfl
  | cons c r ih => simp [listToPoly, DecidingAbstractFreenessFull.listToPoly, ih]

private lemma adjoinFinExt_eq {p : ℕ} [Fact p.Prime] (q : Polynomial (ZMod p))
    [Fact (Irreducible q)] (Y : RawPolyList (Fin 2) (List (ZMod p))) :
    adjoinFinExt q Y = DecidingAbstractFreenessFull.adjoinFinExt q Y := by
  dsimp only [adjoinFinExt, DecidingAbstractFreenessFull.adjoinFinExt]
  rw [adjoinRawPolyList_eq]
  have hfn : (RawPoly.mapCoeff (A := Fin 2) fun cs => AdjoinRoot.mk q (listToPoly cs)) =
      (DecidingAbstractFreenessFull.RawPoly.mapCoeff (A := Fin 2) fun cs =>
        AdjoinRoot.mk q (DecidingAbstractFreenessFull.listToPoly cs)) := by
    funext g
    exact List.map_congr_left fun t _ => congrArg (fun x => (t.1, AdjoinRoot.mk q x)) (listToPoly_eq t.2)
  rw [hfn]
  dsimp only [DecidingAbstractFreenessFull.adjoinRawPolyList]
  congr 1; ext f; simp [List.mem_map]

private lemma finExt_pred_congr {p : ℕ} [Fact p.Prime]
    {q₁ q₂ : Polynomial (ZMod p)} (hq : q₁ = q₂)
    (P : ∀ (q : Polynomial (ZMod p)) [Fact (Irreducible q)], Prop) :
    (∀ (h₁ : Irreducible q₁), @P q₁ ⟨h₁⟩) ↔ (∀ (h₂ : Irreducible q₂), @P q₂ ⟨h₂⟩) := by
  subst hq; exact Iff.rfl

private lemma freeFinExt_iff (p d : ℕ) [Fact p.Prime] (x : BoundedFinExtInput p d) :
    FreeFinExtBoundedDegPred p d x ↔ DecidingAbstractFreenessFull.FreeFinExtBoundedDegPred p d x := by
  simp only [FreeFinExtBoundedDegPred, DecidingAbstractFreenessFull.FreeFinExtBoundedDegPred,
    validFinExtPoly_iff]
  have hq : listToPoly x.1.1 = DecidingAbstractFreenessFull.listToPoly x.1.1 := listToPoly_eq x.1.1
  constructor
  · rintro ⟨h, hfree⟩
    have hirr₁ : Irreducible (listToPoly x.1.1) := by rw [hq]; exact h.2.2
    have h1 : ∀ (hi : Irreducible (listToPoly x.1.1)),
        let _ : Fact (Irreducible (listToPoly x.1.1)) := ⟨hi⟩
        DecidingAbstractFreenessFull.IsFreeFinAlgSubalgebra
          (DecidingAbstractFreenessFull.adjoinFinExt (listToPoly x.1.1) x.1.2) := by
      intro hi; let _ : Fact (Irreducible (listToPoly x.1.1)) := ⟨hi⟩
      rw [← adjoinFinExt_eq]; exact hfree
    exact ⟨h, (finExt_pred_congr hq (fun q _ =>
      DecidingAbstractFreenessFull.IsFreeFinAlgSubalgebra (DecidingAbstractFreenessFull.adjoinFinExt q x.1.2))).mp h1 h.2.2⟩
  · rintro ⟨h, hfree⟩
    have hirr₁ : Irreducible (listToPoly x.1.1) := by rw [hq]; exact h.2.2
    have h2 : ∀ (hi : Irreducible (DecidingAbstractFreenessFull.listToPoly x.1.1)),
        let _ : Fact (Irreducible (DecidingAbstractFreenessFull.listToPoly x.1.1)) := ⟨hi⟩
        DecidingAbstractFreenessFull.IsFreeFinAlgSubalgebra
          (DecidingAbstractFreenessFull.adjoinFinExt (DecidingAbstractFreenessFull.listToPoly x.1.1) x.1.2) :=
      fun _ => hfree
    have h1 := (finExt_pred_congr hq (fun q _ =>
      DecidingAbstractFreenessFull.IsFreeFinAlgSubalgebra (DecidingAbstractFreenessFull.adjoinFinExt q x.1.2))).mpr h2 hirr₁
    refine ⟨h, ?_⟩
    let _ : Fact (Irreducible (listToPoly x.1.1)) := ⟨hirr₁⟩
    rw [isFreeFin_iff, adjoinFinExt_eq]; exact h1

private lemma fpFinExt_iff (p d : ℕ) [Fact p.Prime] (x : HomogBoundedFinExtInput p d) :
    FPFinExtHomogBoundedDegPred p d x ↔ DecidingAbstractFreenessFull.FPFinExtHomogBoundedDegPred p d x := by
  simp only [FPFinExtHomogBoundedDegPred, DecidingAbstractFreenessFull.FPFinExtHomogBoundedDegPred,
    validFinExtPoly_iff]
  have hq : listToPoly x.1.1 = DecidingAbstractFreenessFull.listToPoly x.1.1 := listToPoly_eq x.1.1
  constructor
  · rintro ⟨h, hp⟩
    have hirr₁ : Irreducible (listToPoly x.1.1) := by rw [hq]; exact h.2.2
    have h1 : ∀ (hi : Irreducible (listToPoly x.1.1)),
        let _ : Fact (Irreducible (listToPoly x.1.1)) := ⟨hi⟩
        DecidingAbstractFreenessFull.IsFinitelyPresentedAlg (AdjoinRoot (listToPoly x.1.1))
          (DecidingAbstractFreenessFull.adjoinFinExt (listToPoly x.1.1) x.1.2) := by
      intro hi; let _ : Fact (Irreducible (listToPoly x.1.1)) := ⟨hi⟩
      rw [← adjoinFinExt_eq]; exact (isFP_iff).mp hp
    exact ⟨h, (finExt_pred_congr hq (fun q _ =>
      DecidingAbstractFreenessFull.IsFinitelyPresentedAlg (AdjoinRoot q)
        (DecidingAbstractFreenessFull.adjoinFinExt q x.1.2))).mp h1 h.2.2⟩
  · rintro ⟨h, hp⟩
    have hirr₁ : Irreducible (listToPoly x.1.1) := by rw [hq]; exact h.2.2
    have h2 : ∀ (hi : Irreducible (DecidingAbstractFreenessFull.listToPoly x.1.1)),
        let _ : Fact (Irreducible (DecidingAbstractFreenessFull.listToPoly x.1.1)) := ⟨hi⟩
        DecidingAbstractFreenessFull.IsFinitelyPresentedAlg
          (AdjoinRoot (DecidingAbstractFreenessFull.listToPoly x.1.1))
          (DecidingAbstractFreenessFull.adjoinFinExt (DecidingAbstractFreenessFull.listToPoly x.1.1) x.1.2) :=
      fun _ => hp
    have h1 := (finExt_pred_congr hq (fun q _ =>
      DecidingAbstractFreenessFull.IsFinitelyPresentedAlg (AdjoinRoot q)
        (DecidingAbstractFreenessFull.adjoinFinExt q x.1.2))).mpr h2 hirr₁
    refine ⟨h, ?_⟩
    let _ : Fact (Irreducible (listToPoly x.1.1)) := ⟨hirr₁⟩
    rw [isFP_iff, adjoinFinExt_eq]; exact h1

private lemma ratFinExt_iff (p d : ℕ) [Fact p.Prime] (x : HomogBoundedFinExtInput p d) :
    RatHilbertFinExtHomogBoundedDegPred p d x ↔
      DecidingAbstractFreenessFull.RatHilbertFinExtHomogBoundedDegPred p d x := by
  simp only [RatHilbertFinExtHomogBoundedDegPred,
    DecidingAbstractFreenessFull.RatHilbertFinExtHomogBoundedDegPred, validFinExtPoly_iff]
  have hq : listToPoly x.1.1 = DecidingAbstractFreenessFull.listToPoly x.1.1 := listToPoly_eq x.1.1
  constructor
  · rintro ⟨h, hp⟩
    have hirr₁ : Irreducible (listToPoly x.1.1) := by rw [hq]; exact h.2.2
    have h1 : ∀ (hi : Irreducible (listToPoly x.1.1)),
        let _ : Fact (Irreducible (listToPoly x.1.1)) := ⟨hi⟩
        DecidingAbstractFreenessFull.IsRationalSeries
          (DecidingAbstractFreenessFull.hilbertSeries
            (DecidingAbstractFreenessFull.adjoinFinExt (listToPoly x.1.1) x.1.2)) := by
      intro hi; let _ : Fact (Irreducible (listToPoly x.1.1)) := ⟨hi⟩
      rw [← adjoinFinExt_eq]
      exact (isRat_iff _).mp (hilbertSeries_eq (adjoinFinExt (listToPoly x.1.1) x.1.2) ▸ hp)
    exact ⟨h, (finExt_pred_congr hq (fun q _ =>
      DecidingAbstractFreenessFull.IsRationalSeries
        (DecidingAbstractFreenessFull.hilbertSeries (DecidingAbstractFreenessFull.adjoinFinExt q x.1.2)))).mp h1 h.2.2⟩
  · rintro ⟨h, hp⟩
    have hirr₁ : Irreducible (listToPoly x.1.1) := by rw [hq]; exact h.2.2
    have h2 : ∀ (hi : Irreducible (DecidingAbstractFreenessFull.listToPoly x.1.1)),
        let _ : Fact (Irreducible (DecidingAbstractFreenessFull.listToPoly x.1.1)) := ⟨hi⟩
        DecidingAbstractFreenessFull.IsRationalSeries
          (DecidingAbstractFreenessFull.hilbertSeries
            (DecidingAbstractFreenessFull.adjoinFinExt (DecidingAbstractFreenessFull.listToPoly x.1.1) x.1.2)) :=
      fun _ => hp
    have h1 := (finExt_pred_congr hq (fun q _ =>
      DecidingAbstractFreenessFull.IsRationalSeries
        (DecidingAbstractFreenessFull.hilbertSeries (DecidingAbstractFreenessFull.adjoinFinExt q x.1.2)))).mpr h2 hirr₁
    refine ⟨h, ?_⟩
    let _ : Fact (Irreducible (listToPoly x.1.1)) := ⟨hirr₁⟩
    rw [isRat_iff, hilbertSeries_eq, adjoinFinExt_eq]; exact h1

private lemma algFinExt_iff (p d : ℕ) [Fact p.Prime] (x : HomogBoundedFinExtInput p d) :
    AlgHilbertFinExtHomogBoundedDegPred p d x ↔
      DecidingAbstractFreenessFull.AlgHilbertFinExtHomogBoundedDegPred p d x := by
  simp only [AlgHilbertFinExtHomogBoundedDegPred,
    DecidingAbstractFreenessFull.AlgHilbertFinExtHomogBoundedDegPred, validFinExtPoly_iff]
  have hq : listToPoly x.1.1 = DecidingAbstractFreenessFull.listToPoly x.1.1 := listToPoly_eq x.1.1
  constructor
  · rintro ⟨h, hp⟩
    have hirr₁ : Irreducible (listToPoly x.1.1) := by rw [hq]; exact h.2.2
    have h1 : ∀ (hi : Irreducible (listToPoly x.1.1)),
        let _ : Fact (Irreducible (listToPoly x.1.1)) := ⟨hi⟩
        DecidingAbstractFreenessFull.IsAlgebraicSeries
          (DecidingAbstractFreenessFull.hilbertSeries
            (DecidingAbstractFreenessFull.adjoinFinExt (listToPoly x.1.1) x.1.2)) := by
      intro hi; let _ : Fact (Irreducible (listToPoly x.1.1)) := ⟨hi⟩
      rw [← adjoinFinExt_eq]
      exact (isAlg_iff _).mp (hilbertSeries_eq (adjoinFinExt (listToPoly x.1.1) x.1.2) ▸ hp)
    exact ⟨h, (finExt_pred_congr hq (fun q _ =>
      DecidingAbstractFreenessFull.IsAlgebraicSeries
        (DecidingAbstractFreenessFull.hilbertSeries (DecidingAbstractFreenessFull.adjoinFinExt q x.1.2)))).mp h1 h.2.2⟩
  · rintro ⟨h, hp⟩
    have hirr₁ : Irreducible (listToPoly x.1.1) := by rw [hq]; exact h.2.2
    have h2 : ∀ (hi : Irreducible (DecidingAbstractFreenessFull.listToPoly x.1.1)),
        let _ : Fact (Irreducible (DecidingAbstractFreenessFull.listToPoly x.1.1)) := ⟨hi⟩
        DecidingAbstractFreenessFull.IsAlgebraicSeries
          (DecidingAbstractFreenessFull.hilbertSeries
            (DecidingAbstractFreenessFull.adjoinFinExt (DecidingAbstractFreenessFull.listToPoly x.1.1) x.1.2)) :=
      fun _ => hp
    have h1 := (finExt_pred_congr hq (fun q _ =>
      DecidingAbstractFreenessFull.IsAlgebraicSeries
        (DecidingAbstractFreenessFull.hilbertSeries (DecidingAbstractFreenessFull.adjoinFinExt q x.1.2)))).mpr h2 hirr₁
    refine ⟨h, ?_⟩
    let _ : Fact (Irreducible (listToPoly x.1.1)) := ⟨hirr₁⟩
    rw [isAlg_iff, hilbertSeries_eq, adjoinFinExt_eq]; exact h1

private def wrsToLib {K Alph Z RuleIdx : Type*} [Field K] {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r) :
    DecidingAbstractFreenessFull.WeightedRewriteSystem K Alph Z RuleIdx r where
  lhs ρ := ⟨(W.lhs ρ).markerRight, (W.lhs ρ).tape, (W.lhs ρ).marker⟩
  rhs ρ := ⟨(W.rhs ρ).markerRight, (W.rhs ρ).tape, (W.rhs ρ).marker⟩
  weight := W.weight
  weight_invertible := W.weight_invertible

private lemma wrs_subalgebra_eq {K Alph Z RuleIdx : Type*} [Field K] {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r) :
    W.subalgebra = (wrsToLib W).subalgebra := rfl

private lemma wrs_evalHom_eq {K Alph Z RuleIdx : Type*} [Field K] {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r) :
    W.evalHom = (wrsToLib W).evalHom := rfl

private lemma wrs_cycleProduct_eq {K Alph Z RuleIdx : Type*} [Field K] {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r) (l : List RuleIdx) :
    W.cycleProduct l = (wrsToLib W).cycleProduct l := by
  have hgen : ∀ (xs : List RuleIdx) (acc : Matrix (Fin r) (Fin r) K),
      xs.foldl (fun a ρ => W.weight ρ * a) acc = W.cycleProduct xs * acc := by
    intro xs
    induction xs with
    | nil => intro acc; simp [WeightedRewriteSystem.cycleProduct]
    | cons ρ rest ih =>
      intro acc
      simp only [List.foldl_cons, WeightedRewriteSystem.cycleProduct, ih, Matrix.mul_assoc]
  unfold DecidingAbstractFreenessFull.WeightedRewriteSystem.cycleProduct
  change W.cycleProduct l = l.foldl (fun a ρ => W.weight ρ * a) 1
  rw [hgen, Matrix.mul_one]

private lemma wrs_source_eq {K Alph Z RuleIdx : Type*} [Field K] {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r) (e : List Alph × RuleIdx × List Alph) :
    DecidingAbstractFreenessFull.OneMarkerCfg.mk (W.source e).left (W.source e).marker (W.source e).right =
      (wrsToLib W).source e := by
  dsimp only [WeightedRewriteSystem.source, DecidingAbstractFreenessFull.WeightedRewriteSystem.source, wrsToLib]
  by_cases h : (W.lhs e.2.1).markerRight = true <;> simp [h]

private lemma wrs_target_eq {K Alph Z RuleIdx : Type*} [Field K] {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r) (e : List Alph × RuleIdx × List Alph) :
    DecidingAbstractFreenessFull.OneMarkerCfg.mk (W.target e).left (W.target e).marker (W.target e).right =
      (wrsToLib W).target e := by
  dsimp only [WeightedRewriteSystem.target, DecidingAbstractFreenessFull.WeightedRewriteSystem.target, wrsToLib]
  by_cases h : (W.rhs e.2.1).markerRight = true <;> simp [h]

private lemma wrs_outdegLeOne_iff {K Alph Z RuleIdx : Type*} [Field K] {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r) :
    W.outdegLeOne ↔ (wrsToLib W).outdegLeOne := by
  constructor <;> intro h e₁ e₂ he <;> apply h
  · have h' := congrArg (fun c : DecidingAbstractFreenessFull.OneMarkerCfg Alph Z =>
      OneMarkerCfg.mk c.left c.marker c.right) he
    rw [← wrs_source_eq W e₁, ← wrs_source_eq W e₂] at h'
    cases hc₁ : W.source e₁; cases hc₂ : W.source e₂
    rw [hc₁, hc₂] at h'; simpa using h'
  · rw [← wrs_source_eq, ← wrs_source_eq, he]

private lemma cfg_eq_of_lib_mk {Alph Z : Type*} (c₁ c₂ : OneMarkerCfg Alph Z)
    (h : DecidingAbstractFreenessFull.OneMarkerCfg.mk c₁.left c₁.marker c₁.right =
      DecidingAbstractFreenessFull.OneMarkerCfg.mk c₂.left c₂.marker c₂.right) : c₁ = c₂ := by
  cases c₁; cases c₂; cases h; rfl

private lemma wrs_isCycle_iff {K Alph Z RuleIdx : Type*} [Field K] {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r) (edges : List (List Alph × RuleIdx × List Alph)) :
    W.IsCycle edges ↔ (wrsToLib W).IsCycle edges := by
  constructor
  · rintro ⟨hne, hstep, hlast⟩
    refine ⟨hne, List.forall_iff_forall_mem.mpr fun p hp => ?_⟩
    rcases List.mem_iff_getElem.mp hp with ⟨i, hi, rfl⟩
    have hlen_zip : (edges.zip (edges.tail ++ [edges.head hne])).length = edges.length := by
      rw [List.length_zip, List.length_append, List.length_tail, List.length_singleton]
      have := List.length_pos_of_ne_nil hne; omega
    have hi_e : i < edges.length := by omega
    rw [List.getElem_zip]
    by_cases hnext : i + 1 < edges.length
    · have htail : (edges.tail ++ [edges.head hne])[i]'(by
          rw [List.length_append, List.length_tail, List.length_singleton]; omega) =
          edges[i + 1]'hnext := by
        rw [List.getElem_append_left (by rw [List.length_tail]; omega), List.getElem_tail]
      rw [htail, ← wrs_target_eq, ← wrs_source_eq, hstep i hnext]
    · have hi_last : i = edges.length - 1 := by omega
      have htail : (edges.tail ++ [edges.head hne])[i]'(by
          rw [List.length_append, List.length_tail, List.length_singleton]; omega) =
          edges.head hne := by
        rw [List.getElem_append_right (by rw [List.length_tail]; omega)]
        simp [List.length_tail, hi_last]
      rw [htail, ← wrs_target_eq, ← wrs_source_eq]
      have hgl : edges[i]'hi_e = edges.getLast hne := by
        rw [List.getLast_eq_getElem]; congr 1
      rw [hgl, hlast]
  · intro hc
    obtain ⟨hstep, hlast⟩ := DecidingAbstractFreenessFull.isCycle_getElem_pub hc
    refine ⟨hc.1, fun i hi => ?_, ?_⟩
    · apply cfg_eq_of_lib_mk
      rw [wrs_target_eq, wrs_source_eq]
      exact hstep i hi
    · apply cfg_eq_of_lib_mk
      rw [wrs_target_eq, wrs_source_eq, List.getLast_eq_getElem, List.head_eq_getElem]
      exact hlast hc.1

private lemma wrs_isSimpleCycle_iff {K Alph Z RuleIdx : Type*} [Field K] {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r) (edges : List (List Alph × RuleIdx × List Alph)) :
    W.IsSimpleCycle edges ↔ (wrsToLib W).IsSimpleCycle edges := by
  have hmap : edges.map (wrsToLib W).source =
      (edges.map W.source).map (fun c => DecidingAbstractFreenessFull.OneMarkerCfg.mk c.left c.marker c.right) := by
    rw [List.map_map]; exact List.map_congr_left fun e _ => (wrs_source_eq W e).symm
  constructor <;> rintro ⟨hc, hnd⟩
  · exact ⟨(wrs_isCycle_iff W edges).mp hc, hmap ▸ hnd.map fun a b h => cfg_eq_of_lib_mk a b h⟩
  · rw [hmap] at hnd
    exact ⟨(wrs_isCycle_iff W edges).mpr hc, List.Nodup.of_map _ hnd⟩

private lemma wrs_isCoreCycle_iff {K Alph Z RuleIdx : Type*} [Field K] {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r) (edges : List (List Alph × RuleIdx × List Alph)) :
    W.IsCoreCycle edges ↔ (wrsToLib W).IsCoreCycle edges := by
  simp [WeightedRewriteSystem.IsCoreCycle, DecidingAbstractFreenessFull.WeightedRewriteSystem.IsCoreCycle, wrs_isSimpleCycle_iff]

private lemma zip_map_eq {α β : Type*} (f : α → β) (l : List α) (hne : l ≠ []) :
    (l.map f).zip ((l.map f).tail ++ [(l.map f).head (by simp [hne])]) =
      (l.zip (l.tail ++ [l.head hne])).map (fun q => (f q.1, f q.2)) := by
  cases l with
  | nil => contradiction
  | cons a t =>
    simp only [List.map_cons, List.tail_cons, List.head_cons]
    have h1 : (t.map f) ++ [f a] = (t ++ [a]).map f := by simp
    rw [h1]
    have : ∀ (xs ys : List α), (xs.map f).zip (ys.map f) = (xs.zip ys).map (fun q => (f q.1, f q.2)) := by
      intro xs ys
      induction xs generalizing ys with
      | nil => simp
      | cons x xs ih =>
        cases ys with
        | nil => simp
        | cons y ys => simp [ih]
    exact this (a :: t) (t ++ [a])

private lemma wrs_oneCellAcyclic_iff {K Alph Z RuleIdx : Type*} [Field K] {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r) :
    W.OneCellAcyclic ↔ (wrsToLib W).OneCellAcyclic := by
  constructor
  · rintro h ⟨rs, hne, hfor⟩
    let edges : List (List Alph × RuleIdx × List Alph) := rs.map fun ρ => ([], ρ, [])
    have hne' : edges ≠ [] := by simp [edges, hne]
    have hcyc : (wrsToLib W).IsCycle edges := by
      refine ⟨hne', List.forall_iff_forall_mem.mpr fun p hp => ?_⟩
      have hmem := List.forall_iff_forall_mem.mp hfor
      have hzip := zip_map_eq (fun ρ : RuleIdx => (([] : List Alph), ρ, ([] : List Alph))) rs hne
      have hmem_zip : p ∈ (rs.zip (rs.tail ++ [rs.head hne])).map (fun q => (([], q.1, []), ([], q.2, []))) :=
        hzip ▸ hp
      rcases List.mem_map.mp hmem_zip with ⟨q, hq, rfl⟩
      exact hmem q hq
    obtain ⟨e, he, hbad⟩ := h edges ((wrs_isCycle_iff W edges).mpr hcyc)
    rcases List.mem_map.mp he with ⟨ρ, _, rfl⟩
    simp at hbad
  · intro h edges hc
    by_contra hall
    push Not at hall
    have hc' := (wrs_isCycle_iff W edges).mp hc
    let rs := edges.map (fun e => e.2.1)
    have hne : rs ≠ [] := by simp [rs, hc'.1]
    have hEq_edges : edges = rs.map (fun ρ => ([], ρ, [])) := by
      symm
      dsimp only [rs]
      rw [List.map_map]
      calc edges.map (fun e => ([], e.2.1, []))
          = edges.map id := List.map_congr_left fun e he => by
            obtain ⟨hl, hr⟩ := hall e he
            rcases e with ⟨u, ρ, v⟩; dsimp only at hl hr ⊢; subst hl; subst hr; rfl
        _ = edges := List.map_id edges
    apply h
    refine ⟨rs, hne, List.forall_iff_forall_mem.mpr fun q hq => ?_⟩
    have hzip := zip_map_eq (fun ρ : RuleIdx => (([] : List Alph), ρ, ([] : List Alph))) rs hne
    have hmem' : (([], q.1, []), ([], q.2, [])) ∈
        (rs.map fun ρ => ([], ρ, [])).zip
          ((rs.map fun ρ => ([], ρ, [])).tail ++ [(rs.map fun ρ => ([], ρ, [])).head (by simp [hne])]) :=
      hzip.symm ▸ List.mem_map_of_mem hq
    have hmem : (([], q.1, []), ([], q.2, [])) ∈ edges.zip (edges.tail ++ [edges.head hc'.1]) := by
      have : ∀ (l₁ l₂ : List (List Alph × RuleIdx × List Alph)) (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []),
          l₁ = l₂ → l₁.zip (l₁.tail ++ [l₁.head h₁]) = l₂.zip (l₂.tail ++ [l₂.head h₂]) := by
        rintro _ _ _ _ rfl; rfl
      rw [this _ _ hc'.1 (by simp [hne]) hEq_edges]
      exact hmem'
    exact List.forall_iff_forall_mem.mp hc'.2 _ hmem

private lemma wrs_isCanonCore_iff {K Alph Z RuleIdx : Type*} [Field K]
    [Fintype Alph] [Fintype Z] {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r) (c : List (List Alph × RuleIdx × List Alph)) :
    W.IsCanonCore c ↔ (wrsToLib W).IsCanonCore c := by
  simp only [WeightedRewriteSystem.IsCanonCore, DecidingAbstractFreenessFull.WeightedRewriteSystem.IsCanonCore,
    DecidingAbstractFreenessFull.WeightedRewriteSystem.IsMinStart, wrs_isCoreCycle_iff]
  refine and_congr_right fun _ => exists_congr fun h => forall₂_congr fun e _ => ?_
  dsimp only [cfgRank, DecidingAbstractFreenessFull.cfgRank]
  rw [← wrs_source_eq W (c.head h), ← wrs_source_eq W e]

private lemma coreEigenspace_eq {K Alph Z RuleIdx : Type*} [Field K] {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r) (c : List (List Alph × RuleIdx × List Alph)) :
    coreEigenspace W c = DecidingAbstractFreenessFull.coreEigenspace (wrsToLib W) c := by
  simp [coreEigenspace, DecidingAbstractFreenessFull.coreEigenspace, wrs_cycleProduct_eq]

private lemma walkVec_eq {K Alph Z RuleIdx : Type*} [Field K] {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r)
    (c : List (List Alph × RuleIdx × List Alph)) (v : Fin r → K) (t : ℕ) :
    walkVec W c v t = DecidingAbstractFreenessFull.walkVec (wrsToLib W) c v t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    dsimp only [walkVec, DecidingAbstractFreenessFull.walkVec]
    cases hc : c[t]? with
    | none => exact ih
    | some e => simp only [ih, wrsToLib]

private lemma cycleElement_eq {K Alph Z RuleIdx : Type*} [Field K] {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r)
    (c : List (List Alph × RuleIdx × List Alph)) (v : Fin r → K) :
    cycleElement W c v = DecidingAbstractFreenessFull.cycleElement (wrsToLib W) c v := by
  unfold DecidingAbstractFreenessFull.cycleElement DecidingAbstractFreenessFull.cycleFinsupp
    DecidingAbstractFreenessFull.edgeSum
  have hsum : ∀ (S : Finset (Fin c.length)),
      (∑ t ∈ S, Finsupp.single c[t] (DecidingAbstractFreenessFull.walkVec (wrsToLib W) c v ↑t)).sum
        DecidingAbstractFreenessFull.edgeToA₁ =
      ∑ t ∈ S,
        (Finsupp.single c[t] (DecidingAbstractFreenessFull.walkVec (wrsToLib W) c v ↑t)).sum
          DecidingAbstractFreenessFull.edgeToA₁ := by
    intro S
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha,
        Finsupp.sum_add_index' (fun _ => by simp [DecidingAbstractFreenessFull.edgeToA₁])
          (fun _ _ _ => by simp [DecidingAbstractFreenessFull.edgeToA₁, add_smul, Finset.sum_add_distrib]),
        ih]
  rw [hsum Finset.univ]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finsupp.sum_single_index (by simp [DecidingAbstractFreenessFull.edgeToA₁])]
  dsimp only [DecidingAbstractFreenessFull.edgeToA₁]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [walkVec_eq]; rfl

private lemma finBasis_val_eq_of_submod_eq {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {S₁ S₂ : Submodule K V} (heq : S₁ = S₂)
    (i : Fin (Module.finrank K S₁)) :
    ((Module.finBasis K S₁) i).1 =
    ((Module.finBasis K S₂) (Fin.cast (by rw [heq]) i)).1 := by
  subst heq; rfl

private lemma canonCoreBasisFinset_eq {K Alph Z RuleIdx : Type*} [Field K] {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r)
    (c₀ : List (List Alph × RuleIdx × List Alph)) :
    canonCoreBasisFinset W c₀ = DecidingAbstractFreenessFull.canonCoreBasisFinset (wrsToLib W) c₀ := by
  have heq : coreEigenspace W c₀ = DecidingAbstractFreenessFull.coreEigenspace (wrsToLib W) c₀ :=
    coreEigenspace_eq W c₀
  simp only [canonCoreBasisFinset, DecidingAbstractFreenessFull.canonCoreBasisFinset]
  ext g
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩
    refine ⟨Fin.cast (by rw [heq]) i, ?_⟩
    rw [← finBasis_val_eq_of_submod_eq heq i, cycleElement_eq]
  · rintro ⟨j, rfl⟩
    refine ⟨Fin.cast (by rw [heq]) j, ?_⟩
    rw [← finBasis_val_eq_of_submod_eq heq.symm j, cycleElement_eq]

private lemma coreCycleSeries_eq {K Alph Z RuleIdx : Type*} [Field K]
    [Fintype Alph] [Fintype Z] [Fintype RuleIdx] {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r) :
    coreCycleSeries W = DecidingAbstractFreenessFull.coreCycleSeries (wrsToLib W) := by
  ext d
  simp only [coreCycleSeries, DecidingAbstractFreenessFull.coreCycleSeries,
    PowerSeries.coeff_mk, coreCycleCoeff, DecidingAbstractFreenessFull.coreCycleCoeff]
  have hS : { c | W.IsCanonCore c ∧ coreTapeLen c + 1 = d } =
      { c | (wrsToLib W).IsCanonCore c ∧ DecidingAbstractFreenessFull.coreTapeLen c + 1 = d } := by
    ext c
    simp only [Set.mem_ofPred_eq, wrs_isCanonCore_iff]
    refine and_congr_right fun _ => ?_
    have hl : coreTapeLen c = DecidingAbstractFreenessFull.coreTapeLen c := by
      dsimp only [coreTapeLen, DecidingAbstractFreenessFull.coreTapeLen]
      cases c.head? with
      | none => rfl
      | some e => rfl
    rw [hl]
  have hfin := DecidingAbstractFreenessFull.finite_canonCoreCycles_of_deg (wrsToLib W) d
  have hfin' : Set.Finite { c | W.IsCanonCore c ∧ coreTapeLen c + 1 = d } := hS ▸ hfin
  rw [dite_eq_left hfin']
  congr 1
  refine Finset.sum_congr (by ext c; simp [hS]) fun c _ => ?_
  rw [coreEigenspace_eq]

private lemma fourRuleSystem_toLib (K : Type*) [Field K] (r : ℕ) :
    wrsToLib (fourRuleSystem K r) = DecidingAbstractFreenessFull.fourRuleSystem K r := by
  dsimp only [wrsToLib, fourRuleSystem, DecidingAbstractFreenessFull.fourRuleSystem]
  congr 1
  · funext ρ; fin_cases ρ <;> rfl
  · funext ρ; fin_cases ρ <;> rfl

end Bridge

/-! ### 6. Proofs of All 16 Headline Theorems -/

private lemma freeTwoLetterPred_iff {K : Type*} [Field K] (Y : RawPolyList (Fin 2) K) :
    FreeTwoLetterPred K Y ↔ DecidingAbstractFreenessFull.FreeTwoLetterPred K Y := by
  dsimp only [FreeTwoLetterPred, DecidingAbstractFreenessFull.FreeTwoLetterPred]
  rw [adjoinRawPolyList_eq, isFreeFin_iff]
  exact (DecidingAbstractFreenessFull.isFreeAlgSubalgebra_iff_exists_fin_basis
    (DecidingAbstractFreenessFull.evalRawPoly '' { p | p ∈ Y })
    (Y.finite_toSet.image _)).symm

private lemma freeBoundedDegPred_iff {K : Type*} [Field K] (d : ℕ) (Y : BoundedDegInput K d) :
    FreeBoundedDegPred K d Y ↔ DecidingAbstractFreenessFull.FreeBoundedDegPred K d Y := by
  dsimp only [FreeBoundedDegPred, DecidingAbstractFreenessFull.FreeBoundedDegPred]
  rw [adjoinRawPolyList_eq, isFreeFin_iff]
  exact (DecidingAbstractFreenessFull.isFreeAlgSubalgebra_iff_exists_fin_basis
    (DecidingAbstractFreenessFull.evalRawPoly '' { p | p ∈ Y.1 })
    (Y.1.finite_toSet.image _)).symm

private lemma fpTwoLetterHomogPred_iff {K : Type*} [Field K] (Y : HomogTwoLetterInput K) :
    FPTwoLetterHomogPred K Y ↔ DecidingAbstractFreenessFull.FPTwoLetterHomogPred K Y := by
  dsimp only [FPTwoLetterHomogPred, DecidingAbstractFreenessFull.FPTwoLetterHomogPred]
  rw [isFP_iff, adjoinRawPolyList_eq]

private lemma fpBoundedDegHomogPred_iff {K : Type*} [Field K] (d : ℕ) (Y : HomogBoundedDegInput K d) :
    FPBoundedDegHomogPred K d Y ↔ DecidingAbstractFreenessFull.FPBoundedDegHomogPred K d Y := by
  dsimp only [FPBoundedDegHomogPred, DecidingAbstractFreenessFull.FPBoundedDegHomogPred]
  rw [isFP_iff, adjoinRawPolyList_eq]

private lemma ratTwoLetterHomogPred_iff {K : Type*} [Field K] (Y : HomogTwoLetterInput K) :
    RatHilbertTwoLetterHomogPred K Y ↔ DecidingAbstractFreenessFull.RatHilbertTwoLetterHomogPred K Y := by
  simp only [RatHilbertTwoLetterHomogPred, DecidingAbstractFreenessFull.RatHilbertTwoLetterHomogPred,
    adjoinRawPolyList_eq, hilbertSeries_eq, isRat_iff]

private lemma algTwoLetterHomogPred_iff {K : Type*} [Field K] (Y : HomogTwoLetterInput K) :
    AlgHilbertTwoLetterHomogPred K Y ↔ DecidingAbstractFreenessFull.AlgHilbertTwoLetterHomogPred K Y := by
  simp only [AlgHilbertTwoLetterHomogPred, DecidingAbstractFreenessFull.AlgHilbertTwoLetterHomogPred,
    adjoinRawPolyList_eq, hilbertSeries_eq, isAlg_iff]

private lemma ratBoundedDegHomogPred_iff {K : Type*} [Field K] (d : ℕ) (Y : HomogBoundedDegInput K d) :
    RatHilbertBoundedDegHomogPred K d Y ↔ DecidingAbstractFreenessFull.RatHilbertBoundedDegHomogPred K d Y := by
  simp only [RatHilbertBoundedDegHomogPred, DecidingAbstractFreenessFull.RatHilbertBoundedDegHomogPred,
    adjoinRawPolyList_eq, hilbertSeries_eq, isRat_iff]

private lemma algBoundedDegHomogPred_iff {K : Type*} [Field K] (d : ℕ) (Y : HomogBoundedDegInput K d) :
    AlgHilbertBoundedDegHomogPred K d Y ↔ DecidingAbstractFreenessFull.AlgHilbertBoundedDegHomogPred K d Y := by
  simp only [AlgHilbertBoundedDegHomogPred, DecidingAbstractFreenessFull.AlgHilbertBoundedDegHomogPred,
    adjoinRawPolyList_eq, hilbertSeries_eq, isAlg_iff]

theorem freeness_endpoint (K : Type) [Field K] [DecidableEq K] [Primcodable K]
    [EffectiveField K] :
    ¬ ComputablePredEnc (FreeTwoLetterPred K) ∧
    (ComputablePredEnc (fun Y : RawPolyList (Fin 1) K =>
      IsFreeFinAlgSubalgebra (adjoinRawPolyList Y))) ∧
    (∀ (n : ℕ) (Y : Set (FreeAlgebra K (Fin n))), Y.Finite →
      (∀ y ∈ Y, polyDeg y ≤ 1) → IsFreeFinAlgSubalgebra (Algebra.adjoin K Y)) ∧
    (¬ ComputablePredEnc (fun x : QuadBinomCodim12Input =>
      IsFreeFinAlgSubalgebra (adjoinQuadBinom K x.1))) ∧
    (∀ d ≤ 2, ComputablePredEnc (FreeBoundedDegPred K d)) ∧
    (∃ dec : VarAlphInput K → Bool, ComputableEnc dec ∧
      ∀ x, HasQuadDegAndLinearCodimLeOne x.1.1 x.1.2 →
        (dec x = true ↔ IsFreeFinAlgSubalgebra (adjoinVarAlph x))) ∧
    (Infinite K → ∃ d : ℕ, 3 ≤ d ∧ ¬ ComputablePredEnc (FreeBoundedDegPred K d)) := by
  let _ := toLibEff (K := K)
  have : DecidingAbstractFreenessFull.EffectiveField K := toLibEff (K := K)
  obtain ⟨hlow, hhigh⟩ := DecidingAbstractFreenessFull.least_undecidable_degree_ge_three K
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have heq : FreeTwoLetterPred K = DecidingAbstractFreenessFull.FreeTwoLetterPred K :=
      funext fun Y => propext (freeTwoLetterPred_iff Y)
    exact DecidingAbstractFreenessFull.undecidable_free_two_letter K (heq ▸ computablePred_of_enc h)
  · exact computablePredEnc_of_pred (DecidingAbstractFreenessFull.decidable_free_one_letter K)
  · intro n Y hfin hdeg; exact DecidingAbstractFreenessFull.free_of_deg_le_one (A := Fin n) Y hfin hdeg
  · intro h
    exact DecidingAbstractFreenessFull.undecidable_free_varAlph_quadBinom_codim12 K
      ((computablePredEnc_subtype_iff DecidingAbstractFreenessFull.instPrimcodableQuadBinomCodim12Input
          (fun _ => rfl) (fun _ => rfl)).mp h)
  · intro d hd
    have heq : DecidingAbstractFreenessFull.FreeBoundedDegPred K d = FreeBoundedDegPred K d :=
      funext fun Y => propext (freeBoundedDegPred_iff d Y).symm
    have hlow' : @ComputablePred _ (DecidingAbstractFreenessFull.instPrimcodableBoundedDegInput K d)
        (FreeBoundedDegPred K d) := heq ▸ hlow d hd
    exact (computablePredEnc_subtype_iff (DecidingAbstractFreenessFull.instPrimcodableBoundedDegInput K d)
      (fun _ => rfl) (fun _ => rfl)).mpr hlow'
  · obtain ⟨dec, hdec, hiff⟩ := DecidingAbstractFreenessFull.computable_decider_quad_codim_le_one K
    exact ⟨dec, computableEnc_of_comp_enc (DecidingAbstractFreenessFull.instPrimcodableVarAlphInput K)
      inferInstance (fun _ => rfl) (fun _ => rfl) hdec, hiff⟩
  · intro hinf
    obtain ⟨d, hd3, hnd⟩ := hhigh hinf
    refine ⟨d, hd3, fun h => hnd ?_⟩
    have heq : FreeBoundedDegPred K d = DecidingAbstractFreenessFull.FreeBoundedDegPred K d :=
      funext fun Y => propext (freeBoundedDegPred_iff d Y)
    have h' := (computablePredEnc_subtype_iff (DecidingAbstractFreenessFull.instPrimcodableBoundedDegInput K d)
      (fun _ => rfl) (fun _ => rfl)).mp h
    exact heq ▸ h'

theorem fixed_and_varying_fields :
    (∀ d : ℕ, ComputablePredEnc (FreeBoundedDegPred (ZMod 2) d)) ∧
    (∃ d : ℕ, ¬ ComputablePredEnc (FreeFinExtBoundedDegPred 2 d)) := by
  refine ⟨fun d => ?_, ?_⟩
  · have heq : DecidingAbstractFreenessFull.FreeBoundedDegPred (ZMod 2) d =
        FreeBoundedDegPred (ZMod 2) d :=
      funext fun Y => propext (freeBoundedDegPred_iff d Y).symm
    have hdec : @ComputablePred _ (DecidingAbstractFreenessFull.instPrimcodableBoundedDegInput (ZMod 2) d)
        (FreeBoundedDegPred (ZMod 2) d) :=
      heq ▸ DecidingAbstractFreenessFull.decidable_bounded_deg_of_fintype (ZMod 2) d
    exact (computablePredEnc_subtype_iff
      (DecidingAbstractFreenessFull.instPrimcodableBoundedDegInput (ZMod 2) d)
      (fun _ => rfl) (fun _ => rfl)).mpr hdec
  · obtain ⟨d, hnd⟩ := DecidingAbstractFreenessFull.undecidable_uniform_finExt_bounded_deg 2
    refine ⟨d, fun h => hnd ?_⟩
    have h1 := (computablePredEnc_subtype_iff
      (DecidingAbstractFreenessFull.instPrimcodableBoundedFinExtInput 2 d)
      (fun _ => rfl) (fun _ => rfl)).mp h
    exact (show FreeFinExtBoundedDegPred 2 d = DecidingAbstractFreenessFull.FreeFinExtBoundedDegPred 2 d from
      funext fun x => propext (freeFinExt_iff 2 d x)) ▸ h1

theorem pi01_completeness_endpoint
    (K : Type) [Field K] [DecidableEq K] [Primcodable K] [EffectiveField K] :
    IsPi01CompleteEnc (fun x : QuadBinomCodim12Input =>
      IsFreeFinAlgSubalgebra (adjoinQuadBinom K x.1)) ∧
    IsPi01CompleteEnc (fun Y : HomogTwoLetterInput K => FreeTwoLetterPred K Y.1) ∧
    (Infinite K → ∃ d : ℕ, IsPi01CompleteEnc (fun Y : HomogBoundedDegInput K d =>
      FreeBoundedDegPred K d ⟨Y.1, fun g hg t ht => (Y.2 g hg).2 t ht⟩)) ∧
    (∃ d : ℕ, IsPi01CompleteEnc (fun x : HomogBoundedFinExtInput 2 d =>
      FreeFinExtBoundedDegPred 2 d ⟨x.1, fun g hg t ht => (x.2 g hg).2 t ht⟩)) := by
  have : DecidingAbstractFreenessFull.EffectiveField K := toLibEff (K := K)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact isPi01CompleteEnc_of_lib_enc DecidingAbstractFreenessFull.instPrimcodableQuadBinomCodim12Input
      (fun _ => rfl) (DecidingAbstractFreenessFull.pi01_complete_free_varAlph_quadBinom_codim12 K)
  · have hc : @DecidingAbstractFreenessFull.IsPi01Complete (HomogTwoLetterInput K)
        (DecidingAbstractFreenessFull.instPrimcodableHomogTwoLetterInput K)
        (fun Y : HomogTwoLetterInput K => FreeTwoLetterPred K Y.1) :=
      (show (fun Y : DecidingAbstractFreenessFull.HomogTwoLetterInput K =>
          DecidingAbstractFreenessFull.FreeTwoLetterPred K Y.1) =
        (fun Y : HomogTwoLetterInput K => FreeTwoLetterPred K Y.1) from
        funext fun Y => propext (freeTwoLetterPred_iff Y.1).symm) ▸
      DecidingAbstractFreenessFull.pi01_complete_free_two_letter_homog K
    exact isPi01CompleteEnc_of_lib_enc (DecidingAbstractFreenessFull.instPrimcodableHomogTwoLetterInput K)
      (fun _ => rfl) hc
  · intro hinf
    let _ : Infinite K := hinf
    have : Infinite K := hinf
    obtain ⟨d, hcomp⟩ := DecidingAbstractFreenessFull.pi01_complete_free_bounded_deg_infinite K
    have hc : @DecidingAbstractFreenessFull.IsPi01Complete (HomogBoundedDegInput K d)
        (DecidingAbstractFreenessFull.instPrimcodableHomogBoundedDegInput K d)
        (fun Y : HomogBoundedDegInput K d =>
          FreeBoundedDegPred K d ⟨Y.1, fun g hg t ht => (Y.2 g hg).2 t ht⟩) :=
      (show (fun Y : DecidingAbstractFreenessFull.HomogBoundedDegInput K d =>
          DecidingAbstractFreenessFull.FreeBoundedDegPred K d ⟨Y.1, fun g hg t ht => (Y.2 g hg).2 t ht⟩) =
        (fun Y : HomogBoundedDegInput K d =>
          FreeBoundedDegPred K d ⟨Y.1, fun g hg t ht => (Y.2 g hg).2 t ht⟩) from
        funext fun Y => propext (freeBoundedDegPred_iff d _).symm) ▸ hcomp
    exact ⟨d, isPi01CompleteEnc_of_lib_enc (DecidingAbstractFreenessFull.instPrimcodableHomogBoundedDegInput K d)
      (fun _ => rfl) hc⟩
  · obtain ⟨d, hcomp⟩ := DecidingAbstractFreenessFull.pi01_complete_free_uniform_finExt 2
    have hcomp' : @DecidingAbstractFreenessFull.IsPi01Complete (HomogBoundedFinExtInput 2 d)
        (DecidingAbstractFreenessFull.instPrimcodableHomogBoundedFinExtInput 2 d)
        (fun x : HomogBoundedFinExtInput 2 d =>
          FreeFinExtBoundedDegPred 2 d ⟨x.1, fun g hg t ht => (x.2 g hg).2 t ht⟩) :=
      (show (fun x : HomogBoundedFinExtInput 2 d =>
          DecidingAbstractFreenessFull.FreeFinExtBoundedDegPred 2 d ⟨x.1, fun g hg t ht => (x.2 g hg).2 t ht⟩) =
        (fun x : HomogBoundedFinExtInput 2 d =>
          FreeFinExtBoundedDegPred 2 d ⟨x.1, fun g hg t ht => (x.2 g hg).2 t ht⟩) from
        funext fun x => propext (freeFinExt_iff 2 d _).symm) ▸ hcomp
    exact ⟨d, isPi01CompleteEnc_of_lib_enc (DecidingAbstractFreenessFull.instPrimcodableHomogBoundedFinExtInput 2 d)
      (fun _ => rfl) hcomp'⟩

theorem quadratic_growth_endpoint (K : Type) [Field K] [DecidableEq K] [Primcodable K]
    [EffectiveField K] :
    IsSigma02CompleteEnc (fun x : HomogVarAlphBoundedDegInput K 2 =>
      IsFinitelyPresentedAlg K (adjoinHomogVarAlphBoundedDeg x)) ∧
    IsSigma02CompleteEnc (fun x : HomogVarAlphBoundedDegInput K 2 =>
      IsRationalSeries (hilbertSeries (adjoinHomogVarAlphBoundedDeg x))) ∧
    IsSigma02CompleteEnc (fun x : HomogVarAlphBoundedDegInput K 2 =>
      IsAlgebraicSeries (hilbertSeries (adjoinHomogVarAlphBoundedDeg x))) ∧
    (∃ red : Nat.Partrec.Code → QuadBinomInput, ComputableEnc red ∧
      (∀ c, ¬ IsFreeFinAlgSubalgebra (adjoinQuadBinom K (red c))) ∧
      (∀ c, FinCodeDomain c →
        IsFinitelyPresentedAlg K (adjoinQuadBinom K (red c)) ∧
        IsRationalSeries (hilbertSeries (adjoinQuadBinom K (red c)))) ∧
      (∀ c, ¬ FinCodeDomain c →
        ¬ IsFinitelyPresentedAlg K (adjoinQuadBinom K (red c)) ∧
        ¬ IsAlgebraicSeries (hilbertSeries (adjoinQuadBinom K (red c))))) := by
  let _ := toLibEff (K := K)
  obtain ⟨red, hred, hnfree, hpos, hneg⟩ :=
    DecidingAbstractFreenessFull.sigma02_sep_varAlph_quadBinom_nonfree_promised K
  let pV := DecidingAbstractFreenessFull.instPrimcodableHomogVarAlphBoundedDegInput K 2
  refine ⟨?_, ?_, ?_, red,
    computableEnc_of_comp_enc inferInstance DecidingAbstractFreenessFull.instPrimcodableQuadBinomInput
      (fun _ => rfl) (fun _ => rfl) hred,
    fun c => (isFreeFin_iff _).not.mpr (hnfree c), ?_, ?_⟩
  · have hfp : @DecidingAbstractFreenessFull.IsSigma02Complete (HomogVarAlphBoundedDegInput K 2) pV
        (fun x : HomogVarAlphBoundedDegInput K 2 =>
          IsFinitelyPresentedAlg K (adjoinHomogVarAlphBoundedDeg x)) := by
      have h0 := DecidingAbstractFreenessFull.sigma02_complete_fp_varAlph_homog_deg2 K
      exact (show (fun x : HomogVarAlphBoundedDegInput K 2 =>
          DecidingAbstractFreenessFull.IsFinitelyPresentedAlg K
            (DecidingAbstractFreenessFull.adjoinHomogVarAlphBoundedDeg x)) =
        (fun x : HomogVarAlphBoundedDegInput K 2 =>
          IsFinitelyPresentedAlg K (adjoinHomogVarAlphBoundedDeg x)) from
        funext fun x => propext (by rw [adjoinHomogVarAlphBoundedDeg_eq, isFP_iff])) ▸ h0
    exact isSigma02CompleteEnc_of_lib_enc pV (fun _ => rfl) hfp
  · have hrat : @DecidingAbstractFreenessFull.IsSigma02Complete (HomogVarAlphBoundedDegInput K 2) pV
        (fun x : HomogVarAlphBoundedDegInput K 2 =>
          IsRationalSeries (hilbertSeries (adjoinHomogVarAlphBoundedDeg x))) := by
      have h0 := DecidingAbstractFreenessFull.sigma02_complete_ratHilbert_varAlph_homog_deg2 K
      exact (show (fun x : HomogVarAlphBoundedDegInput K 2 =>
          DecidingAbstractFreenessFull.IsRationalSeries
            (DecidingAbstractFreenessFull.hilbertSeries (DecidingAbstractFreenessFull.adjoinHomogVarAlphBoundedDeg x))) =
        (fun x : HomogVarAlphBoundedDegInput K 2 =>
          IsRationalSeries (hilbertSeries (adjoinHomogVarAlphBoundedDeg x))) from
        funext fun x => propext (by rw [adjoinHomogVarAlphBoundedDeg_eq, hilbertSeries_eq, isRat_iff])) ▸ h0
    exact isSigma02CompleteEnc_of_lib_enc pV (fun _ => rfl) hrat
  · have halg : @DecidingAbstractFreenessFull.IsSigma02Complete (HomogVarAlphBoundedDegInput K 2) pV
        (fun x : HomogVarAlphBoundedDegInput K 2 =>
          IsAlgebraicSeries (hilbertSeries (adjoinHomogVarAlphBoundedDeg x))) := by
      have h0 := DecidingAbstractFreenessFull.sigma02_complete_algHilbert_varAlph_homog_deg2 K
      exact (show (fun x : HomogVarAlphBoundedDegInput K 2 =>
          DecidingAbstractFreenessFull.IsAlgebraicSeries
            (DecidingAbstractFreenessFull.hilbertSeries (DecidingAbstractFreenessFull.adjoinHomogVarAlphBoundedDeg x))) =
        (fun x : HomogVarAlphBoundedDegInput K 2 =>
          IsAlgebraicSeries (hilbertSeries (adjoinHomogVarAlphBoundedDeg x))) from
        funext fun x => propext (by rw [adjoinHomogVarAlphBoundedDeg_eq, hilbertSeries_eq, isAlg_iff])) ▸ h0
    exact isSigma02CompleteEnc_of_lib_enc pV (fun _ => rfl) halg
  · intro c hc; obtain ⟨h1, h2⟩ := hpos c hc
    exact ⟨(isFP_iff).mpr h1, by rwa [hilbertSeries_eq, isRat_iff]⟩
  · intro c hc; obtain ⟨h1, h2⟩ := hneg c hc
    exact ⟨(isFP_iff).not.mpr h1, by rwa [hilbertSeries_eq, isAlg_iff]⟩

theorem binary_growth_f2 :
    IsSigma02CompleteEnc (FPTwoLetterHomogPred (ZMod 2)) ∧
    IsSigma02CompleteEnc (RatHilbertTwoLetterHomogPred (ZMod 2)) ∧
    IsSigma02CompleteEnc (AlgHilbertTwoLetterHomogPred (ZMod 2)) ∧
    (∃ red : Nat.Partrec.Code → HomogTwoLetterInput (ZMod 2), ComputableEnc red ∧
      (∀ c, ¬ FreeTwoLetterPred (ZMod 2) (red c).1) ∧
      (∀ c, FinCodeDomain c →
        FPTwoLetterHomogPred (ZMod 2) (red c) ∧
        IsRationalSeries (hilbertSeries (adjoinRawPolyList (red c).1))) ∧
      (∀ c, ¬ FinCodeDomain c →
        ¬ FPTwoLetterHomogPred (ZMod 2) (red c) ∧
        ¬ IsAlgebraicSeries (hilbertSeries (adjoinRawPolyList (red c).1)))) := by
  obtain ⟨red, hred, hnfree, hpos, hneg⟩ :=
    DecidingAbstractFreenessFull.sigma02_sep_two_letter_homog_nonfree_promised (ZMod 2)
  let pH := DecidingAbstractFreenessFull.instPrimcodableHomogTwoLetterInput (ZMod 2)
  refine ⟨?_, ?_, ?_, red,
    computableEnc_of_comp_enc inferInstance pH (fun _ => rfl) (fun _ => rfl) hred,
    fun c => (freeTwoLetterPred_iff _).not.mpr (hnfree c), ?_, ?_⟩
  · have hfp : @DecidingAbstractFreenessFull.IsSigma02Complete (HomogTwoLetterInput (ZMod 2)) pH
        (FPTwoLetterHomogPred (ZMod 2)) :=
      (show DecidingAbstractFreenessFull.FPTwoLetterHomogPred (ZMod 2) = FPTwoLetterHomogPred (ZMod 2) from
        funext fun x => propext (fpTwoLetterHomogPred_iff x).symm) ▸
      DecidingAbstractFreenessFull.sigma02_complete_fp_two_letter_homog (ZMod 2)
    exact isSigma02CompleteEnc_of_lib_enc pH (fun _ => rfl) hfp
  · have hrat : @DecidingAbstractFreenessFull.IsSigma02Complete (HomogTwoLetterInput (ZMod 2)) pH
        (RatHilbertTwoLetterHomogPred (ZMod 2)) :=
      (show DecidingAbstractFreenessFull.RatHilbertTwoLetterHomogPred (ZMod 2) =
          RatHilbertTwoLetterHomogPred (ZMod 2) from
        funext fun x => propext (ratTwoLetterHomogPred_iff x).symm) ▸
      DecidingAbstractFreenessFull.sigma02_complete_ratHilbert_two_letter_homog (ZMod 2)
    exact isSigma02CompleteEnc_of_lib_enc pH (fun _ => rfl) hrat
  · have halg : @DecidingAbstractFreenessFull.IsSigma02Complete (HomogTwoLetterInput (ZMod 2)) pH
        (AlgHilbertTwoLetterHomogPred (ZMod 2)) :=
      (show DecidingAbstractFreenessFull.AlgHilbertTwoLetterHomogPred (ZMod 2) =
          AlgHilbertTwoLetterHomogPred (ZMod 2) from
        funext fun x => propext (algTwoLetterHomogPred_iff x).symm) ▸
      DecidingAbstractFreenessFull.sigma02_complete_algHilbert_two_letter_homog (ZMod 2)
    exact isSigma02CompleteEnc_of_lib_enc pH (fun _ => rfl) halg
  · intro c hc; obtain ⟨h1, h2⟩ := hpos c hc
    exact ⟨(isFP_iff).mpr h1, by rwa [hilbertSeries_eq, isRat_iff]⟩
  · intro c hc; obtain ⟨h1, h2⟩ := hneg c hc
    exact ⟨(isFP_iff).not.mpr h1, by rwa [hilbertSeries_eq, isAlg_iff]⟩

theorem bounded_growth_rat :
    ∃ d : ℕ,
      IsSigma02CompleteEnc (FPBoundedDegHomogPred ℚ d) ∧
      IsSigma02CompleteEnc (RatHilbertBoundedDegHomogPred ℚ d) ∧
      IsSigma02CompleteEnc (AlgHilbertBoundedDegHomogPred ℚ d) ∧
      ∃ red : Nat.Partrec.Code → HomogBoundedDegInput ℚ d, ComputableEnc red ∧
        (∀ c, ¬ FreeTwoLetterPred ℚ (red c).1) ∧
        (∀ c, FinCodeDomain c →
          FPBoundedDegHomogPred ℚ d (red c) ∧
          IsRationalSeries (hilbertSeries (adjoinRawPolyList (red c).1))) ∧
        (∀ c, ¬ FinCodeDomain c →
          ¬ FPBoundedDegHomogPred ℚ d (red c) ∧
          ¬ IsAlgebraicSeries (hilbertSeries (adjoinRawPolyList (red c).1))) := by
  obtain ⟨d, hfp, hrat, halg, red, hred, hnfree, hpos, hneg⟩ :=
    DecidingAbstractFreenessFull.full_theorem_two_bounded_deg_infinite ℚ
  let pB : Primcodable (HomogBoundedDegInput ℚ d) :=
    DecidingAbstractFreenessFull.instPrimcodableHomogBoundedDegInput ℚ d
  refine ⟨d, ?_, ?_, ?_, red,
    computableEnc_of_comp_enc inferInstance pB
      (encα := (Primcodable.ofDenumerable Nat.Partrec.Code).toEncodable)
      (encβ := instEncodableHomogBoundedDegInput ℚ d)
      (fun _ => rfl)
      (fun _ => rfl) hred,
    fun c => (freeTwoLetterPred_iff _).not.mpr (hnfree c), ?_, ?_⟩
  · have hfp' : @DecidingAbstractFreenessFull.IsSigma02Complete (HomogBoundedDegInput ℚ d) pB
        (FPBoundedDegHomogPred ℚ d) :=
      (show DecidingAbstractFreenessFull.FPBoundedDegHomogPred ℚ d = FPBoundedDegHomogPred ℚ d from
        funext fun x => propext (fpBoundedDegHomogPred_iff d x).symm) ▸ hfp
    exact isSigma02CompleteEnc_of_lib_enc pB (encα := instEncodableHomogBoundedDegInput ℚ d) (fun _ => rfl) hfp'
  · have hrat' : @DecidingAbstractFreenessFull.IsSigma02Complete (HomogBoundedDegInput ℚ d) pB
        (RatHilbertBoundedDegHomogPred ℚ d) :=
      (show DecidingAbstractFreenessFull.RatHilbertBoundedDegHomogPred ℚ d =
          RatHilbertBoundedDegHomogPred ℚ d from
        funext fun x => propext (ratBoundedDegHomogPred_iff d x).symm) ▸ hrat
    exact isSigma02CompleteEnc_of_lib_enc pB (encα := instEncodableHomogBoundedDegInput ℚ d) (fun _ => rfl) hrat'
  · have halg' : @DecidingAbstractFreenessFull.IsSigma02Complete (HomogBoundedDegInput ℚ d) pB
        (AlgHilbertBoundedDegHomogPred ℚ d) :=
      (show DecidingAbstractFreenessFull.AlgHilbertBoundedDegHomogPred ℚ d =
          AlgHilbertBoundedDegHomogPred ℚ d from
        funext fun x => propext (algBoundedDegHomogPred_iff d x).symm) ▸ halg
    exact isSigma02CompleteEnc_of_lib_enc pB (encα := instEncodableHomogBoundedDegInput ℚ d) (fun _ => rfl) halg'
  · intro c hc; obtain ⟨h1, h2⟩ := hpos c hc
    exact ⟨(isFP_iff).mpr h1, by rwa [hilbertSeries_eq, isRat_iff]⟩
  · intro c hc; obtain ⟨h1, h2⟩ := hneg c hc
    exact ⟨(isFP_iff).not.mpr h1, by rwa [hilbertSeries_eq, isAlg_iff]⟩

theorem bounded_growth_varying_extensions :
    ∃ d : ℕ,
      IsSigma02CompleteEnc (FPFinExtHomogBoundedDegPred 2 d) ∧
      IsSigma02CompleteEnc (RatHilbertFinExtHomogBoundedDegPred 2 d) ∧
      IsSigma02CompleteEnc (AlgHilbertFinExtHomogBoundedDegPred 2 d) ∧
      ∃ red : Nat.Partrec.Code → HomogBoundedFinExtInput 2 d, ComputableEnc red ∧
        (∀ c, ValidFinExtPoly (red c).1.1) ∧
        (∀ c, ¬ FreeFinExtBoundedDegPred 2 d
          ⟨(red c).1, fun g hg t ht => ((red c).2 g hg).2 t ht⟩) ∧
        (∀ c, FinCodeDomain c →
          FPFinExtHomogBoundedDegPred 2 d (red c) ∧
          RatHilbertFinExtHomogBoundedDegPred 2 d (red c)) ∧
        (∀ c, ¬ FinCodeDomain c →
          ¬ FPFinExtHomogBoundedDegPred 2 d (red c) ∧
          ¬ AlgHilbertFinExtHomogBoundedDegPred 2 d (red c)) := by
  obtain ⟨d, hfp, hrat, halg, red, hred, hval, hnfree, hpos, hneg⟩ :=
    DecidingAbstractFreenessFull.full_theorem_two_uniform_finExt 2
  let pF := DecidingAbstractFreenessFull.instPrimcodableHomogBoundedFinExtInput 2 d
  refine ⟨d, ?_, ?_, ?_, red,
    computableEnc_of_comp_enc inferInstance pF (fun _ => rfl) (fun _ => rfl) hred,
    fun c => (validFinExtPoly_iff _).mpr (hval c),
    fun c => (freeFinExt_iff 2 d _).not.mpr (hnfree c), ?_, ?_⟩
  · have hfp' : @DecidingAbstractFreenessFull.IsSigma02Complete (HomogBoundedFinExtInput 2 d) pF
        (FPFinExtHomogBoundedDegPred 2 d) :=
      (show DecidingAbstractFreenessFull.FPFinExtHomogBoundedDegPred 2 d =
          FPFinExtHomogBoundedDegPred 2 d from
        funext fun x => propext (fpFinExt_iff 2 d x).symm) ▸ hfp
    exact isSigma02CompleteEnc_of_lib_enc pF (fun _ => rfl) hfp'
  · have hrat' : @DecidingAbstractFreenessFull.IsSigma02Complete (HomogBoundedFinExtInput 2 d) pF
        (RatHilbertFinExtHomogBoundedDegPred 2 d) :=
      (show DecidingAbstractFreenessFull.RatHilbertFinExtHomogBoundedDegPred 2 d =
          RatHilbertFinExtHomogBoundedDegPred 2 d from
        funext fun x => propext (ratFinExt_iff 2 d x).symm) ▸ hrat
    exact isSigma02CompleteEnc_of_lib_enc pF (fun _ => rfl) hrat'
  · have halg' : @DecidingAbstractFreenessFull.IsSigma02Complete (HomogBoundedFinExtInput 2 d) pF
        (AlgHilbertFinExtHomogBoundedDegPred 2 d) :=
      (show DecidingAbstractFreenessFull.AlgHilbertFinExtHomogBoundedDegPred 2 d =
          AlgHilbertFinExtHomogBoundedDegPred 2 d from
        funext fun x => propext (algFinExt_iff 2 d x).symm) ▸ halg
    exact isSigma02CompleteEnc_of_lib_enc pF (fun _ => rfl) halg'
  · intro c hc; obtain ⟨h1, h2⟩ := hpos c hc
    exact ⟨(fpFinExt_iff 2 d _).mpr h1, (ratFinExt_iff 2 d _).mpr h2⟩
  · intro c hc; obtain ⟨h1, h2⟩ := hneg c hc
    exact ⟨(fpFinExt_iff 2 d _).not.mpr h1, (algFinExt_iff 2 d _).not.mpr h2⟩

theorem binary_quadratic_growth_f2 :
    (∃ dec : RawPolyList (Fin 2) (ZMod 2) → Bool, ComputableEnc dec ∧
      ∀ Y, (∀ p ∈ Y, polyDeg (evalRawPoly p) ≤ 2) →
        (dec Y = true ↔ IsFinitelyPresentedAlg (ZMod 2) (adjoinRawPolyList Y))) ∧
    (∀ Y : RawPolyList (Fin 2) (ZMod 2), (∀ p ∈ Y, polyDeg (evalRawPoly p) ≤ 2) →
      IsRationalSeries (filteredHilbertSeries (adjoinRawPolyList Y))) := by
  obtain ⟨dec, hdec, hiff⟩ := DecidingAbstractFreenessFull.computable_decider_fp_deg_two_two_letter (ZMod 2)
  refine ⟨⟨dec, computableEnc_of_comp hdec, fun Y hdeg =>
      (hiff Y hdeg).trans (isFP_iff (K := ZMod 2)).symm⟩,
    fun Y hdeg => by
      rw [filteredHilbertSeries_eq, isRat_iff]
      exact DecidingAbstractFreenessFull.rational_filteredHilbert_deg_two_two_letter Y hdeg⟩

theorem binary_quadratic_free_basis_rat (Y : RawPolyList (Fin 2) ℚ)
    (hdeg : ∀ y ∈ Y, polyDeg (evalRawPoly y) ≤ 2)
    (hfree : IsFreeFinAlgSubalgebra (adjoinRawPolyList Y)) :
    let R := adjoinRawPolyList Y
    ∃ (p q : ℕ) (g : Fin (p + q) → FreeAlgebra ℚ (Fin 2)),
      Algebra.adjoin ℚ (Set.range g) = R ∧ Function.Injective (FreeAlgebra.lift ℚ g) ∧
      Nat.card {i : Fin (p + q) // polyDeg (g i) = 1} = p ∧
      Nat.card {i : Fin (p + q) // polyDeg (g i) = 2} = q ∧
      (∀ (f : FreeAlgebra ℚ (Fin (p + q))) (n : ℕ), polyDeg (FreeAlgebra.lift ℚ g f) ≤ n ↔
        ∀ w ∈ (toMA f).coeff.support, wordWeight g (FreeMonoid.toList w) ≤ n) ∧
      filteredHilbertSeries R *
        (1 - (p : PowerSeries ℚ) * PowerSeries.X - (q : PowerSeries ℚ) * PowerSeries.X ^ 2) = 1 := by
  rcases DecidingAbstractFreenessFull.binary_quad_classification_with_free_basis Y hdeg with
    ⟨_, _, p, q, ⟨b⟩⟩ | ⟨hnfree, _⟩ | ⟨hnfree, _⟩
  · obtain ⟨hp, hq⟩ := b.generator_counts
    refine ⟨p, q, b.generators, b.adjoin_eq, b.lift_injective, hp, hq, b.filtration, ?_⟩
    rw [filteredHilbertSeries_eq]; exact b.hilbert_series
  · exact (hnfree hfree).elim
  · exact (hnfree hfree).elim

theorem weighted_cycle_endpoint {Alph Z RuleIdx : Type}
    [Fintype Alph] [Fintype Z] [Fintype RuleIdx]
    [DecidableEq Alph] [DecidableEq Z] [DecidableEq RuleIdx]
    (W : WeightedRewriteSystem ℚ Alph Z RuleIdx 2)
    (hout : W.outdegLeOne) (hcell : W.OneCellAcyclic) :
    (IsFreeAlgSubalgebra.{0, 0, 0} W.subalgebra ↔ Function.Injective W.evalHom) ∧
    (Function.Injective W.evalHom ↔
      ∀ edges : List (List Alph × RuleIdx × List Alph), W.IsSimpleCycle edges →
        (1 - W.cycleProduct (edges.map fun e => e.2.1)).det ≠ 0) := by
  have h := DecidingAbstractFreenessFull.weighted_rewrite_displayed_freeBasis (by decide)
    (wrsToLib W) ((wrs_outdegLeOne_iff W).mp hout) ((wrs_oneCellAcyclic_iff W).mp hcell)
  rw [isFreeAlg_iff, wrs_subalgebra_eq, wrs_evalHom_eq]
  exact ⟨h.1, h.2.trans <| forall_congr' fun edges =>
    imp_congr (wrs_isSimpleCycle_iff W edges).symm (by rw [wrs_cycleProduct_eq])⟩

theorem weighted_presentation_endpoint {Alph Z RuleIdx : Type}
    [Fintype Alph] [Fintype Z] [Fintype RuleIdx]
    [DecidableEq Alph] [DecidableEq Z] [DecidableEq RuleIdx]
    (W : WeightedRewriteSystem ℚ Alph Z RuleIdx 1) (hout : W.outdegLeOne) :
    (TwoSidedIdeal.ker W.evalHom.toRingHom =
      TwoSidedIdeal.span {g | ∃ c, W.IsCanonCore c ∧ g ∈ canonCoreBasisFinset W c}) ∧
    (IsFinitelyPresentedAlg ℚ W.subalgebra ↔
      Set.Finite {c : List (List Alph × RuleIdx × List Alph) |
        W.IsCoreCycle c ∧ (1 - W.cycleProduct (c.map fun e => e.2.1)).det = 0}) ∧
    hilbertSeries W.subalgebra *
      (1 - (Fintype.card Alph : PowerSeries ℚ) * PowerSeries.X -
        (Fintype.card RuleIdx : PowerSeries ℚ) * PowerSeries.X ^ 2 + coreCycleSeries W) = 1 := by
  have hout' := (wrs_outdegLeOne_iff W).mp hout
  refine ⟨?_, ?_, ?_⟩
  · have h := DecidingAbstractFreenessFull.weighted_cycle_canonical_relations (wrsToLib W) hout'
    simpa only [wrs_evalHom_eq, wrs_isCanonCore_iff, canonCoreBasisFinset_eq] using h
  · have h := DecidingAbstractFreenessFull.weighted_fp_iff_finite_nonzero_cycles (K := ℚ) (by decide)
      (wrsToLib W) hout'
    rw [isFP_iff, wrs_subalgebra_eq]
    simpa only [wrs_isCoreCycle_iff, wrs_cycleProduct_eq] using h
  · have h := DecidingAbstractFreenessFull.weighted_reciprocal_hilbertSeries (K := ℚ) (by decide)
      (wrsToLib W) hout'
    rw [hilbertSeries_eq, wrs_subalgebra_eq, coreCycleSeries_eq]
    exact by simpa using h

theorem four_rule_presentation_f2 :
    let W := fourRuleSystem (ZMod 2) 1
    ¬ IsFreeAlgSubalgebra.{0, 0, 0} W.subalgebra ∧
    IsFinitelyPresentedAlg (ZMod 2) W.subalgebra ∧
    (∀ G : Finset (FreeAlgebra (ZMod 2) (Fin 2 ⊕ (Fin 4 × Fin 1))),
      TwoSidedIdeal.ker W.evalHom.toRingHom = TwoSidedIdeal.span (G : Set _) → 1 ≤ G.card) ∧
    (∃ G : Finset (FreeAlgebra (ZMod 2) (Fin 2 ⊕ (Fin 4 × Fin 1))),
      G.card = 1 ∧ TwoSidedIdeal.ker W.evalHom.toRingHom = TwoSidedIdeal.span (G : Set _)) ∧
    hilbertSeries W.subalgebra *
      (1 - 2 * PowerSeries.X - 4 * PowerSeries.X ^ 2 + PowerSeries.X ^ 3) = 1 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := DecidingAbstractFreenessFull.fourRuleExample_properties (ZMod 2)
  dsimp only
  rw [wrs_subalgebra_eq, wrs_evalHom_eq, hilbertSeries_eq, fourRuleSystem_toLib]
  exact ⟨(isFreeAlg_iff _).not.mpr h1, (isFP_iff).mpr h2, h3, h4, h5⟩

theorem one_marker_endpoint
    (W : Submodule ℚ (FreeAlgebra ℚ (Fin 1 ⊕ Unit)))
    (hW : W ≤ leftMarkerSpace ℚ (Fin 1) ⊔ rightMarkerSpace ℚ (Fin 1))
    (lam : W →ₗ[ℚ] ℚ) :
    let R := oneMarkerSubalgebra W lam
    let a := Module.finrank ℚ (W ⊓ leftMarkerSpace ℚ (Fin 1) : Submodule ℚ _)
    let b := Module.finrank ℚ (W ⊓ rightMarkerSpace ℚ (Fin 1) : Submodule ℚ _)
    let q := Module.finrank ℚ W
    let m := q - a - b
    (IsFreeAlgSubalgebra.{0, 0, 0} R ↔ a * b = 0) ∧
    (IsFinitelyPresentedAlg ℚ R ↔ a * b = 0 ∨ m = 0) ∧
    (∀ bW : Module.Basis (Fin q) ℚ W,
      ∃ rel : (Fin a × List (Fin m) × Fin b) → FreeAlgebra ℚ (Fin 1 ⊕ Fin q),
        Function.Injective rel ∧
        TwoSidedIdeal.ker (oneMarkerDisplayedEval W lam bW).toRingHom =
          TwoSidedIdeal.span (Set.range rel) ∧
        (∀ i seq j, wtDeg (wtA 1) (rel (i, seq, j)) = seq.length + 3) ∧
        (∀ k, Nat.card {c : Fin a × List (Fin m) × Fin b | c.2.1.length = k} =
          a * b * m ^ k)) ∧
    filteredHilbertSeries R *
      (1 - PowerSeries.X - (q : PowerSeries ℚ) * PowerSeries.X ^ 2 +
        ((a * b : ℕ) : PowerSeries ℚ) * PowerSeries.X ^ 3 *
          PowerSeries.mk (fun k => (m : ℚ) ^ k)) = 1 := by
  obtain ⟨hfree, _, _, hfp, hrel, hseries, _⟩ :=
    DecidingAbstractFreenessFull.prop6_oneMarker_presentations.{0, 0, 0} W hW lam
  refine ⟨(isFreeAlg_iff _).trans hfree, (isFP_iff).trans hfp, ?_, ?_⟩
  · intro bW
    obtain ⟨_, rel, hinj, hker, hweight, _, _, hcount, _⟩ := hrel bW
    exact ⟨rel, hinj, hker, hweight, hcount⟩
  · rw [filteredHilbertSeries_eq]
    have hcard : (Fintype.card (Fin 1) : PowerSeries ℚ) * PowerSeries.X = PowerSeries.X := by
      rw [Fintype.card_fin, Nat.cast_one, one_mul]
    rw [hcard] at hseries
    exact hseries

theorem binary_cubic_endpoint
    (W : Submodule (ZMod 2) (FreeAlgebra (ZMod 2) (Fin 2 ⊕ Unit)))
    (hW : W ≤ leftMarkerSpace (ZMod 2) (Fin 2) ⊔ rightMarkerSpace (ZMod 2) (Fin 2))
    (lam : W →ₗ[ZMod 2] ZMod 2) :
    let R := Subalgebra.map (binaryCubicEmbed (ZMod 2)) (oneMarkerSubalgebra W lam)
    let a := Module.finrank (ZMod 2) (W ⊓ leftMarkerSpace (ZMod 2) (Fin 2) : Submodule (ZMod 2) _)
    let b := Module.finrank (ZMod 2) (W ⊓ rightMarkerSpace (ZMod 2) (Fin 2) : Submodule (ZMod 2) _)
    let q := Module.finrank (ZMod 2) W
    let m := q - a - b
    let x : FreeAlgebra (ZMod 2) (Fin 2) := FreeAlgebra.ι (ZMod 2) 0
    let y : FreeAlgebra (ZMod 2) (Fin 2) := FreeAlgebra.ι (ZMod 2) 1
    Function.Injective (binaryCubicEmbed (ZMod 2)) ∧
    binaryCubicEmbed (ZMod 2) (FreeAlgebra.ι (ZMod 2) (Sum.inl 0)) = x * x ∧
    binaryCubicEmbed (ZMod 2) (FreeAlgebra.ι (ZMod 2) (Sum.inl 1)) = x * y ∧
    binaryCubicEmbed (ZMod 2) (FreeAlgebra.ι (ZMod 2) (Sum.inr ())) = y ∧
    (∀ t : Fin 2, polyDeg (binaryCubicEmbed (ZMod 2) (FreeAlgebra.ι (ZMod 2) (Sum.inl t))) ≤ 3) ∧
    (∀ w : W, polyDeg (binaryCubicEmbed (ZMod 2) (w.1 + lam w • markerZ (ZMod 2) (Fin 2))) ≤ 3) ∧
    (IsFreeAlgSubalgebra.{0, 0, 0} R ↔ a * b = 0) ∧
    (IsFinitelyPresentedAlg (ZMod 2) R ↔ a * b = 0 ∨ m = 0) ∧
    (∀ bW : Module.Basis (Fin q) (ZMod 2) W,
      ∃ rel : (Fin a × List (Fin m) × Fin b) → FreeAlgebra (ZMod 2) (Fin 2 ⊕ Fin q),
        Function.Injective rel ∧
        TwoSidedIdeal.ker (binaryCubicDisplayedEval W lam bW).toRingHom =
          TwoSidedIdeal.span (Set.range rel) ∧
        (∀ i seq j, wtDeg (wtA 2) (rel (i, seq, j)) = 2 * seq.length + 5) ∧
        (∀ k, Nat.card {c : Fin a × List (Fin m) × Fin b | c.2.1.length = k} =
          a * b * m ^ k)) ∧
    filteredHilbertSeries R *
      ((1 - 2 * PowerSeries.X ^ 2 - (q : PowerSeries ℚ) * PowerSeries.X ^ 3) *
        (1 - (m : PowerSeries ℚ) * PowerSeries.X ^ 2) +
        ((a * b : ℕ) : PowerSeries ℚ) * PowerSeries.X ^ 5) =
      1 - (m : PowerSeries ℚ) * PowerSeries.X ^ 2 := by
  obtain ⟨hinj, hdegTape, hdegRule, hfree, _, _, hfp, hrel, _, hseries⟩ :=
    DecidingAbstractFreenessFull.prop6_binaryCubic_specialization.{0, 0} W hW lam
  refine ⟨hinj,
    DecidingAbstractFreenessFull.binaryCubicEmbed_inl_zero _,
    DecidingAbstractFreenessFull.binaryCubicEmbed_inl_one _,
    DecidingAbstractFreenessFull.binaryCubicEmbed_inr _,
    hdegTape, hdegRule, (isFreeAlg_iff _).trans hfree, (isFP_iff).trans hfp, ?_, ?_⟩
  · intro bW
    obtain ⟨_, rel, hrelInj, hker, hweight, _, _, hcount, _⟩ := hrel bW
    exact ⟨rel, hrelInj, hker, hweight, hcount⟩
  · rw [filteredHilbertSeries_eq]
    exact hseries

private lemma encRawBin_eq {K : Type*} (m : ℕ) (p : RawPoly ℕ K) :
    encodeRawPolyToBinary m p = DecidingAbstractFreenessFull.encodeRawPolyToBinary m p := rfl

private lemma encQB_eq (x : QuadBinomInput) :
    encodeQuadBinomToSignedTwoLetter x = DecidingAbstractFreenessFull.encodeQuadBinomToSignedTwoLetter x := by
  apply Subtype.ext
  dsimp only [encodeQuadBinomToSignedTwoLetter, DecidingAbstractFreenessFull.encodeQuadBinomToSignedTwoLetter]
  exact List.map_congr_left fun p _ => encRawBin_eq x.1.1 p

theorem relation_degree_endpoint :
    ∃ red : BinaryPCPInstance → QuadBinomInput, ComputableEnc red ∧
      (∀ (K : Type) [Field K] (P : BinaryPCPInstance),
        let x := red P
        (IsFreeFinAlgSubalgebra (adjoinQuadBinom K x) ↔ ¬ HasBinaryPCPSolution P) ∧
        (IsFinitelyPresentedAlg K (adjoinQuadBinom K x) ↔ ¬ HasBinaryPCPSolution P)) ∧
      (∀ (len : ℕ → ℕ), Computable len → ∀ (B : ℕ → ℕ), Computable B →
        (¬ ∀ P : BinaryPCPInstance, HasBinaryPCPSolution P →
          let x := red P
          ∃ r : FreeAlgebra (ZMod 2) (Fin x.1.2.length), r ≠ 0 ∧
            polyDeg r ≤ B (len (Encodable.encode x)) ∧
            FreeAlgebra.lift (ZMod 2) (fun i : Fin x.1.2.length =>
              evalRawPolyFin x.1.1 ((x.1.2[i.1]'i.2).mapCoeff (Int.cast : ℤ → ZMod 2))) r = 0) ∧
        (¬ ∀ P : BinaryPCPInstance, HasBinaryPCPSolution P →
          let x := red P
          ∃ r : FreeAlgebra (ZMod 2) (Fin x.1.2.length), r ≠ 0 ∧
            polyDeg r ≤ B (len (Encodable.encode (encodeQuadBinomToSignedTwoLetter x))) ∧
            FreeAlgebra.lift (ZMod 2) (fun i : Fin x.1.2.length =>
              evalRawPoly (encodeRawPolyToBinary x.1.1
                ((x.1.2[i.1]'i.2).mapCoeff (Int.cast : ℤ → ZMod 2)))) r = 0)) := by
  let red : BinaryPCPInstance → QuadBinomInput := DecidingAbstractFreenessFull.pcp12RelationInput
  refine ⟨red,
    computableEnc_of_comp_enc inferInstance DecidingAbstractFreenessFull.instPrimcodableQuadBinomInput
      (fun _ => rfl) (fun _ => rfl) DecidingAbstractFreenessFull.computable_pcp12RelationInput, ?_, ?_⟩
  · intro K _ P
    have heq : DecidingAbstractFreenessFull.adjoinQuadBinom K (red P) =
        DecidingAbstractFreenessFull.adjoinQuadBinom K (DecidingAbstractFreenessFull.pcp12ToQuadBinom P) := by
      dsimp only [red, DecidingAbstractFreenessFull.adjoinQuadBinom,
        DecidingAbstractFreenessFull.pcp12RelationInput,
        DecidingAbstractFreenessFull.pcp12ToQuadBinom]
      congr 1; ext y; simp [List.mem_dedup]
    refine ⟨?_, ?_⟩
    · rw [isFreeFin_iff, adjoinQuadBinom_eq, heq]
      exact (DecidingAbstractFreenessFull.pcp12ToQuadBinom_free_iff K P).trans (hasPCP_iff P).symm.not
    · rw [isFP_iff, adjoinQuadBinom_eq, heq]
      exact (DecidingAbstractFreenessFull.pcp12ToQuadBinom_fp_iff K P).trans (hasPCP_iff P).symm.not
  · intro len hlen B hB
    refine ⟨?_, ?_⟩
    · intro h
      apply DecidingAbstractFreenessFull.no_computable_relation_degree_bound_pcp12 (ZMod 2) (B ∘ len) (hB.comp hlen)
      intro P hP
      exact h P ((hasPCP_iff P).mpr hP)
    · intro h
      apply DecidingAbstractFreenessFull.no_computable_relation_degree_bound_pcp12_binary (ZMod 2) (B ∘ len) (hB.comp hlen)
      intro P hP
      obtain ⟨r, hr, hdeg, heval⟩ := h P ((hasPCP_iff P).mpr hP)
      refine ⟨r, hr, ?_, ?_⟩
      · change polyDeg r ≤ B (len (Encodable.encode (encodeQuadBinomToSignedTwoLetter (red P)))) at hdeg
        rw [encQB_eq] at hdeg
        exact hdeg
      · have hfn : (fun i : Fin (DecidingAbstractFreenessFull.pcp12RelationInput P).1.2.length =>
              DecidingAbstractFreenessFull.evalRawPoly
                (DecidingAbstractFreenessFull.encodeRawPolyToBinary
                  (DecidingAbstractFreenessFull.pcp12RelationInput P).1.1
                  (DecidingAbstractFreenessFull.RawPoly.mapCoeff (Int.cast : ℤ → ZMod 2)
                    (DecidingAbstractFreenessFull.pcp12RelationInput P).1.2[i]))) =
            (fun i : Fin (red P).1.2.length =>
              evalRawPoly (encodeRawPolyToBinary (red P).1.1
                (((red P).1.2[i.1]'i.2).mapCoeff (Int.cast : ℤ → ZMod 2)))) := by
          funext i; rw [evalRawPoly_eq, encRawBin_eq]; rfl
        rw [hfn]; exact heval

theorem pcp12_presentation_endpoint :
    ∃ (redQuad : BinaryPCPInstance → QuadBinomCodim12Input)
      (redBin : BinaryPCPInstance → SignedTwoLetterInput),
      ComputableEnc redQuad ∧ ComputableEnc redBin ∧
      (∀ P, redBin P = encodeQuadBinomToSignedTwoLetter (redQuad P).1) ∧
      (∀ (K : Type*) [Field K] (P : BinaryPCPInstance),
        let Q := adjoinQuadBinom K (redQuad P).1
        let R := adjoinRawPolyList ((redBin P).1.map (RawPoly.mapCoeff (Int.cast : ℤ → K)))
        (IsFreeFinAlgSubalgebra Q ↔ ¬ HasBinaryPCPSolution P) ∧
        (IsFinitelyPresentedAlg K Q ↔ ¬ HasBinaryPCPSolution P) ∧
        (IsFreeFinAlgSubalgebra R ↔ ¬ HasBinaryPCPSolution P) ∧
        (IsFinitelyPresentedAlg K R ↔ ¬ HasBinaryPCPSolution P)) := by
  let redQuad : BinaryPCPInstance → QuadBinomCodim12Input :=
    DecidingAbstractFreenessFull.pcp12ToCodim12
  let redBin : BinaryPCPInstance → SignedTwoLetterInput :=
    DecidingAbstractFreenessFull.pcp12ToSignedTwoLetter
  refine ⟨redQuad, redBin,
    computableEnc_of_comp_enc inferInstance DecidingAbstractFreenessFull.instPrimcodableQuadBinomCodim12Input
      (fun _ => rfl) (fun _ => rfl) DecidingAbstractFreenessFull.computable_pcp12ToCodim12,
    computableEnc_of_comp_enc inferInstance DecidingAbstractFreenessFull.instPrimcodableSignedTwoLetterInput
      (fun _ => rfl) (fun _ => rfl) DecidingAbstractFreenessFull.computable_pcp12ToSignedTwoLetter,
    fun P => (encQB_eq _).symm, ?_⟩
  intro K _ P
  exact ⟨(isFreeFin_iff _).trans ((DecidingAbstractFreenessFull.pcp12ToQuadBinom_free_iff K P).trans (hasPCP_iff P).symm.not),
    (isFP_iff).trans ((DecidingAbstractFreenessFull.pcp12ToQuadBinom_fp_iff K P).trans (hasPCP_iff P).symm.not),
    by
      rw [isFreeFin_iff, adjoinRawPolyList_eq]
      exact (DecidingAbstractFreenessFull.pcp12ToSignedTwoLetter_free_iff K P).trans (hasPCP_iff P).symm.not,
    by
      rw [isFP_iff, adjoinRawPolyList_eq]
      exact (DecidingAbstractFreenessFull.pcp12ToSignedTwoLetter_fp_iff K P).trans (hasPCP_iff P).symm.not⟩

end AbstractFreenessFullPalomar
