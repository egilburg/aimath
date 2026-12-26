module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Algebra.FreeAlgebra.Cardinality
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Computability.Halting
public import Mathlib.Computability.PartrecCode
public import Mathlib.Computability.RE
public import Mathlib.Computability.Reduce
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Rat.Denumerable
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.RingTheory.TwoSidedIdeal.Operations

@[expose] public section

set_option autoImplicit false

namespace DecidingAbstractFreenessFull

/-! ### 1. Exact BPR Question 9 Freeness & Finite Presentability Predicates -/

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
    [Field K] [Ring R] [Algebra K R] : Prop :=
  ∃ (n : ℕ) (f : FreeAlgebra K (Fin n) →ₐ[K] R),
    Function.Surjective f ∧
    ∃ G : Finset (FreeAlgebra K (Fin n)),
      TwoSidedIdeal.ker f.toRingHom = TwoSidedIdeal.span (G : Set _)

/-! ### 2. Polynomial Representations, Degree, and Homogeneity -/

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

section DegreeAndHomog
open scoped Classical

noncomputable def polyDeg {K A : Type*} [CommSemiring K] (f : FreeAlgebra K A) : ℕ :=
  (FreeAlgebra.equivMonoidAlgebraFreeMonoid f).coeff.support.sup
    (fun w : FreeMonoid A => (FreeMonoid.toList w).length)

def IsHomogeneous {K A : Type*} [CommSemiring K] (f : FreeAlgebra K A) : Prop :=
  ∃ d : ℕ, ∀ w ∈ (FreeAlgebra.equivMonoidAlgebraFreeMonoid f).coeff.support,
    (FreeMonoid.toList w).length = d

end DegreeAndHomog

def IsSyntacticHomog {A K : Type*} (p : RawPoly A K) : Prop :=
  ∃ d : ℕ, ∀ t ∈ p, t.1.length = d

def IsSignedWordPairPoly {A : Type*} (p : RawPoly A ℤ) : Prop :=
  (∃ w : List A, p = [(w, 1)]) ∨
  (∃ w₁ w₂ : List A, w₁.length = w₂.length ∧ p = [(w₁, 1), (w₂, -1)])

def IsLetterOrQuadBinom (n : ℕ) (p : RawPoly ℕ ℤ) : Prop :=
  (∃ x : ℕ, x < n ∧ p = [([x], 1)]) ∨
  (∃ x₁ y₁ x₂ y₂ : ℕ, x₁ < n ∧ y₁ < n ∧ x₂ < n ∧ y₂ < n ∧
    p = [([x₁, y₁], 1), ([x₂, y₂], -1)])

/-! ### 3. Effective Fields & Primcodable Input Types -/

instance instPrimcodableZMod (p : ℕ) [NeZero p] : Primcodable (ZMod p) :=
  Primcodable.ofEquiv (Fin p) (ZMod.finEquiv p).symm.toEquiv

class EffectiveField (K : Type*) [Field K] [DecidableEq K] [Primcodable K] : Prop where
  computable_add : Computable₂ ((· + ·) : K → K → K)
  computable_neg : Computable (Neg.neg : K → K)
  computable_mul : Computable₂ ((· * ·) : K → K → K)
  computable_inv : Computable (Inv.inv : K → K)

def enumK (K : Type*) [Zero K] [Primcodable K] (n : ℕ) : K :=
  (Encodable.decode (α := K) n).getD 0

def VarAlphInput (K : Type*) :=
  { p : ℕ × RawPolyList ℕ K // ∀ g ∈ p.2, ∀ t ∈ g, ∀ x ∈ t.1, x < p.1 }

def HomogVarAlphInput (K : Type*) :=
  { p : ℕ × RawPolyList ℕ K // ∀ g ∈ p.2, IsSyntacticHomog g ∧ ∀ t ∈ g, ∀ x ∈ t.1, x < p.1 }

def QuadBinomInput :=
  { p : ℕ × RawPolyList ℕ ℤ // ∀ g ∈ p.2, IsLetterOrQuadBinom p.1 g }

def BoundedDegInput (K : Type*) (d : ℕ) :=
  { Y : RawPolyList (Fin 2) K // ∀ p ∈ Y, ∀ t ∈ p, t.1.length ≤ d }

def HomogTwoLetterInput (K : Type*) :=
  { Y : RawPolyList (Fin 2) K // ∀ p ∈ Y, IsSyntacticHomog p }

def HomogBoundedDegInput (K : Type*) (d : ℕ) :=
  { Y : RawPolyList (Fin 2) K // ∀ p ∈ Y, IsSyntacticHomog p ∧ ∀ t ∈ p, t.1.length ≤ d }

def SignedTwoLetterInput :=
  { Y : RawPolyList (Fin 2) ℤ // ∀ p ∈ Y, IsSignedWordPairPoly p }

abbrev FinExtInput (p : ℕ) := List (ZMod p) × RawPolyList (Fin 2) (List (ZMod p))

def BoundedFinExtInput (p d : ℕ) :=
  { x : FinExtInput p // ∀ g ∈ x.2, ∀ t ∈ g, t.1.length ≤ d }

def HomogBoundedFinExtInput (p d : ℕ) :=
  { x : FinExtInput p // ∀ g ∈ x.2, IsSyntacticHomog g ∧ ∀ t ∈ g, t.1.length ≤ d }

section InputPrimcodable

lemma isSyntacticHomog_iff_forall {A K : Type*} (p : RawPoly A K) :
    IsSyntacticHomog p ↔
      ∀ t ∈ p, t.1.length = (p.head?.map (fun s => s.1.length)).getD 0 := by
  constructor
  · rintro ⟨d, hd⟩ t ht
    cases p with
    | nil => cases ht
    | cons s ss =>
      simp only [List.head?_cons, Option.map_some, Option.getD_some]
      exact (hd t ht).trans (hd s (by simp)).symm
  · intro h
    cases p with
    | nil => exact ⟨0, fun _ ht => by cases ht⟩
    | cons s ss =>
      refine ⟨s.1.length, fun t ht => ?_⟩
      simpa using h t ht

instance instDecidablePredIsSyntacticHomog {A K : Type*} :
    DecidablePred (IsSyntacticHomog (A := A) (K := K)) :=
  fun p => decidable_of_iff _ (isSyntacticHomog_iff_forall p).symm

theorem primrecPred_isSyntacticHomog {A K : Type*} [Primcodable A] [Primcodable K] :
    PrimrecPred (IsSyntacticHomog (A := A) (K := K)) := by
  refine PrimrecPred.of_eq ?_ (fun p => (isSyntacticHomog_iff_forall p).symm)
  have hrel : PrimrecRel (fun (t : List A × K) (d : ℕ) => t.1.length = d) :=
    Primrec.eq.comp (Primrec.list_length.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd
  have hfor : PrimrecRel (fun (p : RawPoly A K) (d : ℕ) => ∀ t ∈ p, t.1.length = d) :=
    PrimrecRel.forall_mem_list hrel
  have hd : Primrec (fun p : RawPoly A K => (p.head?.map (fun s => s.1.length)).getD 0) :=
    Primrec.option_getD.comp
      (Primrec.option_map Primrec.list_head?
        (Primrec.list_length.comp (Primrec.fst.comp Primrec.snd)).to₂)
      (Primrec.const 0)
  exact hfor.comp Primrec.id hd

def isSignedWordPairBool {A : Type*} (p : RawPoly A ℤ) : Bool :=
  match p with
  | [(_, c)] => decide (c = 1)
  | [(w₁, c₁), (w₂, c₂)] => decide (w₁.length = w₂.length ∧ c₁ = 1 ∧ c₂ = -1)
  | _ => false

lemma isSignedWordPairBool_eq_true_iff {A : Type*} (p : RawPoly A ℤ) :
    isSignedWordPairBool p = true ↔ IsSignedWordPairPoly p := by
  rcases p with _ | ⟨⟨w₁, c₁⟩, _ | ⟨⟨w₂, c₂⟩, _ | ⟨t₃, rest⟩⟩⟩
  · simp [isSignedWordPairBool, IsSignedWordPairPoly]
  · simp [isSignedWordPairBool, IsSignedWordPairPoly]
  · simp only [isSignedWordPairBool, IsSignedWordPairPoly, decide_eq_true_eq,
      List.cons.injEq, Prod.mk.injEq, List.cons_ne_nil, and_false,
      exists_false, false_or, and_true]
    constructor
    · rintro ⟨hlen, rfl, rfl⟩
      exact ⟨w₁, w₂, hlen, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    · rintro ⟨u₁, u₂, hlen, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
      exact ⟨hlen, rfl, rfl⟩
  · simp [isSignedWordPairBool, IsSignedWordPairPoly]

instance instDecidablePredIsSignedWordPairPoly {A : Type*} :
    DecidablePred (IsSignedWordPairPoly (A := A)) :=
  fun p => decidable_of_iff (isSignedWordPairBool p = true) (isSignedWordPairBool_eq_true_iff p)

private lemma isSignedWordPairPoly_iff_list {A : Type*} (p : RawPoly A ℤ) :
    IsSignedWordPairPoly p ↔
      (p.length = 1 ∧ p[0]?.map Prod.snd = some 1) ∨
      (p.length = 2 ∧
        p[0]?.map (fun t => t.1.length) = p[1]?.map (fun t => t.1.length) ∧
        p[0]?.map Prod.snd = some 1 ∧
        p[1]?.map Prod.snd = some (-1)) := by
  rcases p with _ | ⟨⟨w₁, c₁⟩, _ | ⟨⟨w₂, c₂⟩, _ | ⟨t₃, rest⟩⟩⟩
  · simp [IsSignedWordPairPoly]
  · simp [IsSignedWordPairPoly]
  · simp only [IsSignedWordPairPoly, List.length_cons, List.length_nil, Nat.reduceAdd,
      OfNat.ofNat_ne_one, false_and, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.map_some, Option.some.injEq, true_and, false_or, List.cons.injEq,
      Prod.mk.injEq, List.cons_ne_nil, and_false, exists_false, and_true]
    constructor
    · rintro ⟨u₁, u₂, hlen, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
      exact ⟨hlen, rfl, rfl⟩
    · rintro ⟨hlen, rfl, rfl⟩
      exact ⟨w₁, w₂, hlen, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
  · simp [IsSignedWordPairPoly]

theorem primrecPred_isSignedWordPairPoly {A : Type*} [Primcodable A] :
    PrimrecPred (IsSignedWordPairPoly (A := A)) := by
  refine PrimrecPred.of_eq ?_ (fun p => (isSignedWordPairPoly_iff_list p).symm)
  have hlen1 : PrimrecPred (fun p : RawPoly A ℤ => p.length = 1) :=
    Primrec.eq.comp Primrec.list_length (Primrec.const 1)
  have hlen2 : PrimrecPred (fun p : RawPoly A ℤ => p.length = 2) :=
    Primrec.eq.comp Primrec.list_length (Primrec.const 2)
  have hsnd0 : Primrec (fun p : RawPoly A ℤ => p[0]?.map Prod.snd) :=
    (Primrec.option_map₁ Primrec.snd).comp
      (Primrec.list_getElem?.comp Primrec.id (Primrec.const 0))
  have hsnd1 : Primrec (fun p : RawPoly A ℤ => p[1]?.map Prod.snd) :=
    (Primrec.option_map₁ Primrec.snd).comp
      (Primrec.list_getElem?.comp Primrec.id (Primrec.const 1))
  have hwl0 : Primrec (fun p : RawPoly A ℤ => p[0]?.map (fun t => t.1.length)) :=
    (Primrec.option_map₁ (Primrec.list_length.comp Primrec.fst)).comp
      (Primrec.list_getElem?.comp Primrec.id (Primrec.const 0))
  have hwl1 : Primrec (fun p : RawPoly A ℤ => p[1]?.map (fun t => t.1.length)) :=
    (Primrec.option_map₁ (Primrec.list_length.comp Primrec.fst)).comp
      (Primrec.list_getElem?.comp Primrec.id (Primrec.const 1))
  refine PrimrecPred.or ?_ ?_
  · exact PrimrecPred.and hlen1 (Primrec.eq.comp hsnd0 (Primrec.const (some (1 : ℤ))))
  · exact PrimrecPred.and hlen2
      (PrimrecPred.and (Primrec.eq.comp hwl0 hwl1)
        (PrimrecPred.and
          (Primrec.eq.comp hsnd0 (Primrec.const (some (1 : ℤ))))
          (Primrec.eq.comp hsnd1 (Primrec.const (some (-1 : ℤ))))))

def isLetterOrQuadBinomBool (n : ℕ) (p : RawPoly ℕ ℤ) : Bool :=
  match p with
  | [(w, c)] =>
    match w with
    | [x] => decide (x < n ∧ c = 1)
    | _ => false
  | [(w₁, c₁), (w₂, c₂)] =>
    match w₁, w₂ with
    | [x₁, y₁], [x₂, y₂] =>
      decide (x₁ < n ∧ y₁ < n ∧ x₂ < n ∧ y₂ < n ∧ c₁ = 1 ∧ c₂ = -1)
    | _, _ => false
  | _ => false

lemma isLetterOrQuadBinomBool_eq_true_iff (n : ℕ) (p : RawPoly ℕ ℤ) :
    isLetterOrQuadBinomBool n p = true ↔ IsLetterOrQuadBinom n p := by
  rcases p with _ | ⟨⟨w₁, c₁⟩, _ | ⟨⟨w₂, c₂⟩, _ | ⟨t₃, rest⟩⟩⟩
  · simp [isLetterOrQuadBinomBool, IsLetterOrQuadBinom]
  · rcases w₁ with _ | ⟨x, _ | ⟨x', xs⟩⟩
    · simp [isLetterOrQuadBinomBool, IsLetterOrQuadBinom]
    · simp [isLetterOrQuadBinomBool, IsLetterOrQuadBinom]
    · simp [isLetterOrQuadBinomBool, IsLetterOrQuadBinom]
  · rcases w₁ with _ | ⟨x₁, _ | ⟨y₁, _ | ⟨z₁, ws₁⟩⟩⟩ <;>
      rcases w₂ with _ | ⟨x₂, _ | ⟨y₂, _ | ⟨z₂, ws₂⟩⟩⟩ <;>
      simp [isLetterOrQuadBinomBool, IsLetterOrQuadBinom]
  · simp [isLetterOrQuadBinomBool, IsLetterOrQuadBinom]

instance instDecidablePredIsLetterOrQuadBinom (n : ℕ) :
    DecidablePred (IsLetterOrQuadBinom n) :=
  fun p => decidable_of_iff (isLetterOrQuadBinomBool n p = true) (isLetterOrQuadBinomBool_eq_true_iff n p)

private lemma isLetterOrQuadBinom_iff_list (n : ℕ) (p : RawPoly ℕ ℤ) :
    IsLetterOrQuadBinom n p ↔
      (p.length = 1 ∧ ∀ t ∈ p, t.1.length = 1 ∧ (∀ x ∈ t.1, x < n) ∧ t.2 = 1) ∨
      (p.length = 2 ∧
        (∀ t ∈ p, t.1.length = 2 ∧ ∀ x ∈ t.1, x < n) ∧
        p[0]?.map Prod.snd = some 1 ∧
        p[1]?.map Prod.snd = some (-1)) := by
  rcases p with _ | ⟨⟨w₁, c₁⟩, _ | ⟨⟨w₂, c₂⟩, _ | ⟨t₃, rest⟩⟩⟩
  · simp [IsLetterOrQuadBinom]
  · rcases w₁ with _ | ⟨x, _ | ⟨x', xs⟩⟩
    · simp [IsLetterOrQuadBinom]
    · simp [IsLetterOrQuadBinom]
    · simp [IsLetterOrQuadBinom]
  · rcases w₁ with _ | ⟨x₁, _ | ⟨y₁, _ | ⟨z₁, ws₁⟩⟩⟩ <;>
      rcases w₂ with _ | ⟨x₂, _ | ⟨y₂, _ | ⟨z₂, ws₂⟩⟩⟩ <;>
      simp [IsLetterOrQuadBinom, and_assoc]
  · simp [IsLetterOrQuadBinom]

lemma primrecRel_isLetterOrQuadBinom :
    PrimrecRel (fun (p : RawPoly ℕ ℤ) (n : ℕ) => IsLetterOrQuadBinom n p) := by
  refine PrimrecPred.of_eq ?_ (fun q => (isLetterOrQuadBinom_iff_list q.2 q.1).symm)
  have hmemLt : PrimrecPred (fun q : List ℕ × ℕ => ∀ x ∈ q.1, x < q.2) :=
    PrimrecRel.forall_mem_list Primrec.nat_lt
  have hmemLtPair : PrimrecPred (fun q : (List ℕ × ℤ) × ℕ => ∀ x ∈ q.1.1, x < q.2) :=
    PrimrecPred.comp hmemLt (Primrec.pair (Primrec.fst.comp Primrec.fst) Primrec.snd)
  have ht1 : PrimrecRel (fun (t : List ℕ × ℤ) (n : ℕ) =>
      t.1.length = 1 ∧ (∀ x ∈ t.1, x < n) ∧ t.2 = 1) :=
    PrimrecPred.and
      (Primrec.eq.comp (Primrec.list_length.comp (Primrec.fst.comp Primrec.fst)) (Primrec.const 1))
      (PrimrecPred.and hmemLtPair
        (Primrec.eq.comp (Primrec.snd.comp Primrec.fst) (Primrec.const (1 : ℤ))))
  have ht2 : PrimrecRel (fun (t : List ℕ × ℤ) (n : ℕ) =>
      t.1.length = 2 ∧ ∀ x ∈ t.1, x < n) :=
    PrimrecPred.and
      (Primrec.eq.comp (Primrec.list_length.comp (Primrec.fst.comp Primrec.fst)) (Primrec.const 2))
      hmemLtPair
  have hsnd0 : Primrec (fun p : RawPoly ℕ ℤ => p[0]?.map Prod.snd) :=
    (Primrec.option_map₁ Primrec.snd).comp
      (Primrec.list_getElem?.comp Primrec.id (Primrec.const 0))
  have hsnd1 : Primrec (fun p : RawPoly ℕ ℤ => p[1]?.map Prod.snd) :=
    (Primrec.option_map₁ Primrec.snd).comp
      (Primrec.list_getElem?.comp Primrec.id (Primrec.const 1))
  refine PrimrecPred.or ?_ ?_
  · exact PrimrecPred.and
      (Primrec.eq.comp (Primrec.list_length.comp Primrec.fst) (Primrec.const 1))
      (PrimrecRel.forall_mem_list ht1)
  · exact PrimrecPred.and
      (Primrec.eq.comp (Primrec.list_length.comp Primrec.fst) (Primrec.const 2))
      (PrimrecPred.and
        (PrimrecRel.forall_mem_list ht2)
        (PrimrecPred.and
          (Primrec.eq.comp (hsnd0.comp Primrec.fst) (Primrec.const (some (1 : ℤ))))
          (Primrec.eq.comp (hsnd1.comp Primrec.fst) (Primrec.const (some (-1 : ℤ))))))

lemma primrecRel_termVarsLt {K : Type*} [Primcodable K] :
    PrimrecRel (fun (g : RawPoly ℕ K) (n : ℕ) => ∀ t ∈ g, ∀ x ∈ t.1, x < n) := by
  have h1 : PrimrecRel (fun (w : List ℕ) (n : ℕ) => ∀ x ∈ w, x < n) :=
    PrimrecRel.forall_mem_list Primrec.nat_lt
  have h2 : PrimrecRel (fun (t : List ℕ × K) (n : ℕ) => ∀ x ∈ t.1, x < n) :=
    h1.comp (Primrec.fst.comp Primrec.fst) Primrec.snd
  exact PrimrecRel.forall_mem_list h2

instance instPrimcodableVarAlphInput (K : Type*) [Primcodable K] :
    Primcodable (VarAlphInput K) :=
  Primcodable.subtype <|
    (PrimrecRel.forall_mem_list primrecRel_termVarsLt).comp Primrec.snd Primrec.fst

instance instPrimcodableHomogVarAlphInput (K : Type*) [Primcodable K] :
    Primcodable (HomogVarAlphInput K) := by
  have hcomb : PrimrecRel (fun (g : RawPoly ℕ K) (n : ℕ) =>
      IsSyntacticHomog g ∧ ∀ t ∈ g, ∀ x ∈ t.1, x < n) :=
    PrimrecPred.and (primrecPred_isSyntacticHomog.comp Primrec.fst) primrecRel_termVarsLt
  exact Primcodable.subtype <|
    (PrimrecRel.forall_mem_list hcomb).comp Primrec.snd Primrec.fst

instance instPrimcodableQuadBinomInput : Primcodable QuadBinomInput :=
  Primcodable.subtype <|
    (PrimrecRel.forall_mem_list primrecRel_isLetterOrQuadBinom).comp Primrec.snd Primrec.fst

lemma primrecPred_degLe {A K : Type*} [Primcodable A] [Primcodable K] (d : ℕ) :
    PrimrecPred (fun p : RawPoly A K => ∀ t ∈ p, t.1.length ≤ d) :=
  PrimrecPred.forall_mem_list <|
    Primrec.nat_le.comp (Primrec.list_length.comp Primrec.fst) (Primrec.const d)

instance instPrimcodableBoundedDegInput (K : Type*) [Primcodable K] (d : ℕ) :
    Primcodable (BoundedDegInput K d) :=
  Primcodable.subtype <| PrimrecPred.forall_mem_list (primrecPred_degLe d)

instance instPrimcodableHomogTwoLetterInput (K : Type*) [Primcodable K] :
    Primcodable (HomogTwoLetterInput K) :=
  Primcodable.subtype <| PrimrecPred.forall_mem_list primrecPred_isSyntacticHomog

instance instPrimcodableHomogBoundedDegInput (K : Type*) [Primcodable K] (d : ℕ) :
    Primcodable (HomogBoundedDegInput K d) :=
  Primcodable.subtype <|
    PrimrecPred.forall_mem_list
      (PrimrecPred.and primrecPred_isSyntacticHomog (primrecPred_degLe d))

instance instPrimcodableSignedTwoLetterInput : Primcodable SignedTwoLetterInput :=
  Primcodable.subtype <| PrimrecPred.forall_mem_list primrecPred_isSignedWordPairPoly

instance instPrimcodableBoundedFinExtInput (p d : ℕ) [NeZero p] :
    Primcodable (BoundedFinExtInput p d) :=
  Primcodable.subtype <|
    (PrimrecPred.forall_mem_list (primrecPred_degLe d)).comp Primrec.snd

instance instPrimcodableHomogBoundedFinExtInput (p d : ℕ) [NeZero p] :
    Primcodable (HomogBoundedFinExtInput p d) :=
  Primcodable.subtype <|
    (PrimrecPred.forall_mem_list
      (PrimrecPred.and primrecPred_isSyntacticHomog (primrecPred_degLe d))).comp Primrec.snd

end InputPrimcodable

def liftWordFin {K : Type*} [CommSemiring K] (n : ℕ) (w : List ℕ) : FreeAlgebra K (Fin n) :=
  (w.map fun a => if h : a < n then FreeAlgebra.ι K ⟨a, h⟩ else 0).prod

def evalRawPolyFin {K : Type*} [CommSemiring K] (n : ℕ) (p : RawPoly ℕ K) : FreeAlgebra K (Fin n) :=
  (p.map fun (w, c) => c • liftWordFin n w).sum

def adjoinVarAlph {K : Type*} [CommSemiring K] (x : VarAlphInput K) :
    Subalgebra K (FreeAlgebra K (Fin x.1.1)) :=
  Algebra.adjoin K (evalRawPolyFin x.1.1 '' { g | g ∈ x.1.2 })

def adjoinHomogVarAlph {K : Type*} [CommSemiring K] (x : HomogVarAlphInput K) :
    Subalgebra K (FreeAlgebra K (Fin x.1.1)) :=
  Algebra.adjoin K (evalRawPolyFin x.1.1 '' { g | g ∈ x.1.2 })

def adjoinQuadBinom (K : Type*) [CommRing K] (x : QuadBinomInput) :
    Subalgebra K (FreeAlgebra K (Fin x.1.1)) :=
  Algebra.adjoin K
    ((fun g : RawPoly ℕ ℤ => evalRawPolyFin x.1.1 (g.mapCoeff (Int.cast : ℤ → K))) ''
      { g | g ∈ x.1.2 })

def AlgIndepTuple (K : Type*) [CommSemiring K] (x : VarAlphInput K) : Prop :=
  Function.Injective
    (FreeAlgebra.lift K (fun i : Fin x.1.2.length => evalRawPolyFin x.1.1 x.1.2[i]))

noncomputable def listToPoly {R : Type*} [Semiring R] (cs : List R) : Polynomial R :=
  cs.foldr (fun c acc => Polynomial.C c + Polynomial.X * acc) 0

def ValidFinExtPoly {p : ℕ} [Fact p.Prime] (q : List (ZMod p)) : Prop :=
  let P := listToPoly q
  P.Monic ∧ 1 ≤ P.natDegree ∧ Irreducible P

noncomputable def adjoinFinExt {p : ℕ} [Fact p.Prime] (q : Polynomial (ZMod p))
    (Y : RawPolyList (Fin 2) (List (ZMod p))) :
    Subalgebra (AdjoinRoot q) (FreeAlgebra (AdjoinRoot q) (Fin 2)) :=
  Algebra.adjoin (AdjoinRoot q)
    ((fun g : RawPoly (Fin 2) (List (ZMod p)) =>
        evalRawPoly (g.mapCoeff (fun cs => AdjoinRoot.mk q (listToPoly cs)))) ''
      { g | g ∈ Y })

-- Decision predicates
def FreeTwoLetterPred (K : Type*) [Field K] (Y : RawPolyList (Fin 2) K) : Prop :=
  IsFreeAlgSubalgebra.{_, 0, 0} (adjoinRawPolyList Y)

def FreeTwoLetterRingPred (K : Type*) [Field K] (Y : RawPolyList (Fin 2) K) : Prop :=
  IsFreeRingSubalgebra.{_, 0, 0} (adjoinRawPolyList Y)

def FreeBoundedDegPred (K : Type*) [Field K] (d : ℕ) (Y : BoundedDegInput K d) : Prop :=
  IsFreeAlgSubalgebra.{_, 0, 0} (adjoinRawPolyList Y.1)

def FPTwoLetterHomogPred (K : Type*) [Field K] (Y : HomogTwoLetterInput K) : Prop :=
  IsFinitelyPresentedAlg K (adjoinRawPolyList Y.1)

def FPBoundedDegHomogPred (K : Type*) [Field K] (d : ℕ) (Y : HomogBoundedDegInput K d) : Prop :=
  IsFinitelyPresentedAlg K (adjoinRawPolyList Y.1)

def FPVarAlphHomogPred (K : Type*) [Field K] (x : HomogVarAlphInput K) : Prop :=
  IsFinitelyPresentedAlg K (adjoinHomogVarAlph x)

def FreeFinExtBoundedDegPred (p d : ℕ) [Fact p.Prime] (x : BoundedFinExtInput p d) : Prop :=
  ValidFinExtPoly x.1.1 ∧
    IsFreeFinAlgSubalgebra (adjoinFinExt (listToPoly x.1.1) x.1.2)

def FPFinExtHomogBoundedDegPred (p d : ℕ) [Fact p.Prime] (x : HomogBoundedFinExtInput p d) : Prop :=
  ∃ h : ValidFinExtPoly x.1.1,
    haveI : Fact (Irreducible (listToPoly x.1.1)) := ⟨h.2.2⟩
    IsFinitelyPresentedAlg (AdjoinRoot (listToPoly x.1.1))
      (adjoinFinExt (listToPoly x.1.1) x.1.2)

/-! ### 4. Arithmetical Hierarchy (Σ⁰₂), Machines, and Weighted Rewrite Systems -/

def IsSigma02 {α : Type*} [Primcodable α] (P : α → Prop) : Prop :=
  ∃ R : α → ℕ → ℕ → Prop,
    ComputablePred (fun t : α × ℕ × ℕ => R t.1 t.2.1 t.2.2) ∧
    ∀ x, P x ↔ ∃ a : ℕ, ∀ b : ℕ, R x a b

def IsSigma02Hard {α : Type*} [Primcodable α] (P : α → Prop) : Prop :=
  ∀ {β : Type} [Primcodable β] (Q : β → Prop), IsSigma02 Q → Q ≤₀ P

def IsSigma02Complete {α : Type*} [Primcodable α] (P : α → Prop) : Prop :=
  IsSigma02 P ∧ IsSigma02Hard P

def FinCodeDomain (c : Nat.Partrec.Code) : Prop :=
  Set.Finite { n : ℕ | (Nat.Partrec.Code.eval c n).Dom }

abbrev BinaryPCPInstance := List (List Bool × List Bool)

def HasBinaryPCPSolution (inst : BinaryPCPInstance) : Prop :=
  ∃ idxs : List (Fin inst.length),
    idxs ≠ [] ∧
    (idxs.flatMap fun i => (inst[i]).1) = (idxs.flatMap fun i => (inst[i]).2) ∧
    (∀ p ∈ inst, p.1 ≠ [] ∧ p.2 ≠ [])

/-! #### 4.1 One-Sided Turing Machine and Counter Machine Models -/

inductive TMDir where
  | left
  | stay
  | right
  deriving DecidableEq

instance : Fintype TMDir where
  elems := ⟨[TMDir.left, TMDir.stay, TMDir.right], by decide⟩
  complete d := by cases d <;> decide

structure OneSidedTM (Γ₀ : Type) where
  State : Type
  Γ : Type
  [fintypeState : Fintype State]
  [decEqState : DecidableEq State]
  [fintypeΓ : Fintype Γ]
  [decEqΓ : DecidableEq Γ]
  start : State
  accept : State
  blank : Γ
  embed : Γ₀ ↪ Γ
  step : State → Bool → Γ → Option (State × Γ × TMDir)
  no_left_at_zero : ∀ q a q' a' d, step q true a = some (q', a', d) → d ≠ .left
  accept_halts : ∀ b a, step accept b a = none

attribute [instance] OneSidedTM.fintypeState OneSidedTM.decEqState
  OneSidedTM.fintypeΓ OneSidedTM.decEqΓ

structure OneSidedTM.Cfg {Γ₀ : Type} (M : OneSidedTM Γ₀) where
  state : M.State
  head : ℕ
  tape : ℕ → M.Γ

def OneSidedTM.initTape {Γ₀ : Type} (M : OneSidedTM Γ₀) (w : List Γ₀) : ℕ → M.Γ :=
  fun i => if h : i < w.length then M.embed (w[i]) else M.blank

def OneSidedTM.initCfg {Γ₀ : Type} (M : OneSidedTM Γ₀) (w : List Γ₀) : M.Cfg :=
  ⟨M.start, 0, M.initTape w⟩

def OneSidedTM.stepCfg {Γ₀ : Type} (M : OneSidedTM Γ₀) (c : M.Cfg) : Option M.Cfg :=
  match M.step c.state (decide (c.head = 0)) (c.tape c.head) with
  | none => none
  | some (q', a', dir) =>
    let nextHead := match dir with
      | .left => c.head - 1
      | .stay => c.head
      | .right => c.head + 1
    some ⟨q', nextHead, Function.update c.tape c.head a'⟩

def OneSidedTM.runSteps {Γ₀ : Type} (M : OneSidedTM Γ₀) : ℕ → M.Cfg → Option M.Cfg
  | 0, c => some c
  | t + 1, c => (M.stepCfg c).bind (M.runSteps t)

def OneSidedTM.AcceptTime {Γ₀ : Type} (M : OneSidedTM Γ₀) (w : List Γ₀) (T : ℕ) : Prop :=
  ∃ c : M.Cfg, M.runSteps T (M.initCfg w) = some c ∧ c.state = M.accept

def OneSidedTM.Accepts {Γ₀ : Type} (M : OneSidedTM Γ₀) (w : List Γ₀) : Prop :=
  ∃ T : ℕ, M.AcceptTime w T

def OneSidedTM.Halts {Γ₀ : Type} (M : OneSidedTM Γ₀) (w : List Γ₀) : Prop :=
  ∃ T : ℕ, ∃ c : M.Cfg, M.runSteps T (M.initCfg w) = some c ∧ M.stepCfg c = none

inductive CounterInstr (Q : Type) (k : ℕ) where
  | inc (c : Fin k) (next : Q)
  | decJump (c : Fin k) (nz z : Q)
  | accept
  | reject
  deriving DecidableEq

structure CounterMachine (k : ℕ) where
  State : Type
  [fintypeState : Fintype State]
  [decEqState : DecidableEq State]
  start : State
  instr : State → CounterInstr State k

attribute [instance] CounterMachine.fintypeState CounterMachine.decEqState

structure CounterMachine.Cfg {k : ℕ} (M : CounterMachine k) where
  state : M.State
  regs : Fin k → ℕ

def CounterMachine.initCfg {k : ℕ} (M : CounterMachine k) (n : ℕ) : M.Cfg :=
  ⟨M.start, fun i => if i.val = 0 then n else 0⟩

def CounterMachine.stepCfg {k : ℕ} (M : CounterMachine k) (c : M.Cfg) : Option M.Cfg :=
  match M.instr c.state with
  | .inc r next =>
    some ⟨next, Function.update c.regs r (c.regs r + 1)⟩
  | .decJump r nz z =>
    if c.regs r = 0 then
      some ⟨z, c.regs⟩
    else
      some ⟨nz, Function.update c.regs r (c.regs r - 1)⟩
  | .accept => none
  | .reject => none

def CounterMachine.runSteps {k : ℕ} (M : CounterMachine k) : ℕ → M.Cfg → Option M.Cfg
  | 0, c => some c
  | t + 1, c => (M.stepCfg c).bind (M.runSteps t)

def CounterMachine.AcceptTime {k : ℕ} (M : CounterMachine k) (n T : ℕ) : Prop :=
  ∃ c : M.Cfg, M.runSteps T (M.initCfg n) = some c ∧ M.instr c.state = .accept

def CounterMachine.Accepts {k : ℕ} (M : CounterMachine k) (n : ℕ) : Prop :=
  ∃ T : ℕ, M.AcceptTime n T

def CounterMachine.Halts {k : ℕ} (M : CounterMachine k) (n : ℕ) : Prop :=
  ∃ T : ℕ, ∃ c : M.Cfg, M.runSteps T (M.initCfg n) = some c ∧ M.stepCfg c = none

/-! #### 4.2 Weighted One-Marker Rewrite Systems -/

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
    (W : WeightedRewriteSystem K Alph Z RuleIdx r) (e : List Alph × RuleIdx × List Alph) :
    OneMarkerCfg Alph Z :=
  let pat := W.lhs e.2.1
  if pat.markerRight then ⟨e.1 ++ [pat.tape], pat.marker, e.2.2⟩
  else ⟨e.1, pat.marker, pat.tape :: e.2.2⟩

def WeightedRewriteSystem.target {K : Type*} [Field K] {Alph Z RuleIdx : Type*} {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r) (e : List Alph × RuleIdx × List Alph) :
    OneMarkerCfg Alph Z :=
  let pat := W.rhs e.2.1
  if pat.markerRight then ⟨e.1 ++ [pat.tape], pat.marker, e.2.2⟩
  else ⟨e.1, pat.marker, pat.tape :: e.2.2⟩

def WeightedRewriteSystem.outdegLeOne {K : Type*} [Field K] {Alph Z RuleIdx : Type*} {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r) : Prop :=
  Function.Injective W.source

def WeightedRewriteSystem.IsCycle {K : Type*} [Field K] {Alph Z RuleIdx : Type*} {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r) (edges : List (List Alph × RuleIdx × List Alph)) : Prop :=
  ∃ h : edges ≠ [],
    (edges.zip (edges.tail ++ [edges.head h])).Forall (fun p => W.target p.1 = W.source p.2)

def WeightedRewriteSystem.HasCycle {K : Type*} [Field K] {Alph Z RuleIdx : Type*} {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r) : Prop :=
  ∃ edges : List (List Alph × RuleIdx × List Alph), W.IsCycle edges

def WeightedRewriteSystem.IsSimpleCycle {K : Type*} [Field K] {Alph Z RuleIdx : Type*} {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r) (edges : List (List Alph × RuleIdx × List Alph)) : Prop :=
  W.IsCycle edges ∧ (edges.map W.source).Nodup

def WeightedRewriteSystem.IsCoreCycle {K : Type*} [Field K] {Alph Z RuleIdx : Type*} {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r) (edges : List (List Alph × RuleIdx × List Alph)) : Prop :=
  W.IsSimpleCycle edges ∧ (∃ e ∈ edges, e.1 = []) ∧ (∃ e ∈ edges, e.2.2 = [])

def WeightedRewriteSystem.OneCellAcyclic {K : Type*} [Field K] {Alph Z RuleIdx : Type*} {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r) : Prop :=
  ¬ ∃ (edges : List RuleIdx) (h : edges ≠ []),
    (edges.zip (edges.tail ++ [edges.head h])).Forall (fun p =>
      W.target ([], p.1, []) = W.source ([], p.2, []))

noncomputable def WeightedRewriteSystem.cycleProduct {K : Type*} [Field K]
    {Alph Z RuleIdx : Type*} {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r) (edges : List RuleIdx) :
    Matrix (Fin r) (Fin r) K :=
  edges.foldl (fun acc ρ => W.weight ρ * acc) 1

noncomputable def WeightedRewriteSystem.diffPoly {K : Type*} [Field K]
    {Alph Z RuleIdx : Type*} {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r) (ρ : RuleIdx) (j : Fin r) :
    FreeAlgebra K (Alph ⊕ (Z × Fin r)) :=
  let patWord (pat : OneMarkerPattern Alph Z) (i : Fin r) : FreeAlgebra K (Alph ⊕ (Z × Fin r)) :=
    if pat.markerRight then
      FreeAlgebra.ι K (Sum.inl pat.tape) * FreeAlgebra.ι K (Sum.inr (pat.marker, i))
    else
      FreeAlgebra.ι K (Sum.inr (pat.marker, i)) * FreeAlgebra.ι K (Sum.inl pat.tape)
  patWord (W.lhs ρ) j - ∑ i : Fin r, (W.weight ρ i j) • patWord (W.rhs ρ) i

noncomputable def WeightedRewriteSystem.evalHom {K : Type*} [Field K]
    {Alph Z RuleIdx : Type*} {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r) :
    FreeAlgebra K (Alph ⊕ (RuleIdx × Fin r)) →ₐ[K] FreeAlgebra K (Alph ⊕ (Z × Fin r)) :=
  FreeAlgebra.lift K (fun x => match x with
    | Sum.inl a => FreeAlgebra.ι K (Sum.inl a)
    | Sum.inr (ρ, j) => W.diffPoly ρ j)

noncomputable def WeightedRewriteSystem.subalgebra {K : Type*} [Field K]
    {Alph Z RuleIdx : Type*} {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r) :
    Subalgebra K (FreeAlgebra K (Alph ⊕ (Z × Fin r))) :=
  Algebra.adjoin K
    (Set.range (fun a : Alph => FreeAlgebra.ι K (Sum.inl a)) ∪
     Set.range (fun p : RuleIdx × Fin r => W.diffPoly p.1 p.2))

end DecidingAbstractFreenessFull
