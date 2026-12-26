module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Computability.Reduce
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Rat.Denumerable
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.LocalRing.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.RingTheory.TwoSidedIdeal.Operations

@[expose] public section

set_option autoImplicit false

/-!
# Abstract freeness, finite presentability, and growth in free associative algebras

This statement file defines the mathematical vocabulary and headline claims of
*Abstract freeness, finite presentability, and growth in free associative algebras*
(public revision r4) using only Mathlib imports. Its 16 theorem bodies are
deliberate proof holes for Comparator. The corresponding proved declarations
live in `Solution.lean`.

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

/-! ### 5. Headline Theorem Statements (Manuscript §§1–7 & Appendices A–C) -/

/-- Theorem 1 (Abstract freeness): sharp alphabet and degree cutoffs for every
effective field `K`, including the infinite-field fixed-degree lower bound. -/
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
  sorry

/-- Theorem 1(3) over the fixed field `𝔽₂` and across varying finite extensions of `𝔽₂`. -/
theorem fixed_and_varying_fields :
    (∀ d : ℕ, ComputablePredEnc (FreeBoundedDegPred (ZMod 2) d)) ∧
    (∃ d : ℕ, ¬ ComputablePredEnc (FreeFinExtBoundedDegPred 2 d)) := by
  sorry

/-- Section 6 (manuscript §5) Corollary: `Π⁰₁`-completeness of homogeneous
abstract freeness in all four regimes. -/
theorem pi01_completeness_endpoint
    (K : Type) [Field K] [DecidableEq K] [Primcodable K] [EffectiveField K] :
    IsPi01CompleteEnc (fun x : QuadBinomCodim12Input =>
      IsFreeFinAlgSubalgebra (adjoinQuadBinom K x.1)) ∧
    IsPi01CompleteEnc (fun Y : HomogTwoLetterInput K => FreeTwoLetterPred K Y.1) ∧
    (Infinite K → ∃ d : ℕ, IsPi01CompleteEnc (fun Y : HomogBoundedDegInput K d =>
      FreeBoundedDegPred K d ⟨Y.1, fun g hg t ht => (Y.2 g hg).2 t ht⟩)) ∧
    (∃ d : ℕ, IsPi01CompleteEnc (fun x : HomogBoundedFinExtInput 2 d =>
      FreeFinExtBoundedDegPred 2 d ⟨x.1, fun g hg t ht => (x.2 g hg).2 t ht⟩)) := by
  sorry

/-- Theorem 2 in variable alphabets through degree two, including one computable
nonfree-promised reduction separating finite presentability/rationality from
non-FP/transcendence. -/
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
  sorry

/-- Theorem 2 on two letters over `𝔽₂`, without an input degree bound. -/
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
  sorry

/-- Theorem 2 with a common fixed degree bound over `ℚ`. -/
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
  sorry

/-- Theorem 2 with a common fixed degree bound across varying extensions of `𝔽₂`. -/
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
  sorry

/-- Theorem 2's inhomogeneous two-letter degree-two decision and rationality results
over `𝔽₂`. -/
theorem binary_quadratic_growth_f2 :
    (∃ dec : RawPolyList (Fin 2) (ZMod 2) → Bool, ComputableEnc dec ∧
      ∀ Y, (∀ p ∈ Y, polyDeg (evalRawPoly p) ≤ 2) →
        (dec Y = true ↔ IsFinitelyPresentedAlg (ZMod 2) (adjoinRawPolyList Y))) ∧
    (∀ Y : RawPolyList (Fin 2) (ZMod 2), (∀ p ∈ Y, polyDeg (evalRawPoly p) ≤ 2) →
      IsRationalSeries (filteredHilbertSeries (adjoinRawPolyList Y))) := by
  sorry

/-- In the free binary quadratic case over `ℚ`, the filtered Hilbert series counts
the degrees of an actual free generating list adapted to the ambient filtration. -/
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
  sorry

/-- Proposition 3 (weighted cycle criterion) over `ℚ` with a two-dimensional weight space. -/
theorem weighted_cycle_endpoint {Alph Z RuleIdx : Type}
    [Fintype Alph] [Fintype Z] [Fintype RuleIdx]
    [DecidableEq Alph] [DecidableEq Z] [DecidableEq RuleIdx]
    (W : WeightedRewriteSystem ℚ Alph Z RuleIdx 2)
    (hout : W.outdegLeOne) (hcell : W.OneCellAcyclic) :
    (IsFreeAlgSubalgebra.{0, 0, 0} W.subalgebra ↔ Function.Injective W.evalHom) ∧
    (Function.Injective W.evalHom ↔
      ∀ edges : List (List Alph × RuleIdx × List Alph), W.IsSimpleCycle edges →
        (1 - W.cycleProduct (edges.map fun e => e.2.1)).det ≠ 0) := by
  sorry

/-- Proposition 5 (weighted presentation and reciprocal Hilbert series) in scalar
weights over `ℚ`, without a one-cell acyclicity hypothesis. -/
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
  sorry

/-- Proposition 5's four-rule example in characteristic two, including minimality
and the exact reciprocal Hilbert series `1 - 2t - 4t² + t³`. -/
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
  sorry

/-- Proposition 6 (paths with one marker) for one tape letter over `ℚ`. -/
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
  sorry

/-- Proposition 6's binary cubic prefix-code specialization over `𝔽₂`. -/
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
  sorry

/-- Corollary 4 (no computable bound on formal relation degree) for a computable
variable-alphabet quadratic-binomial reduction from binary PCP and its binary
equal-length encoding over `𝔽₂`. -/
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
  sorry

/-- Sections 4 and 7 (manuscript §§3 and 6): computable codim-12 quadratic-binomial
and equal-length signed-two-letter reductions from binary PCP whose algebras are
abstractly free and finitely presentable precisely on unsolvable instances, over
every field `K`. -/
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
  sorry

end AbstractFreenessFullPalomar
