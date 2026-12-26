module

public import ComplexityFMCInclusion.TM2PolyCore
public import ComplexityFMCInclusion.BinaryConstruction
public import ComplexityFMCInclusion.Order30Core
public import BoundedCodeFactors.Mass
public import ReutenauerFactorization.Corollaries
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

/-!
# Polynomial-Time Algorithms, Encodings, and `InNP` Verifiers (`ComplexityFMCInclusion`)

Using `ComplexityFMCInclusion.TM2PolyCore` (`Turing.FinTM2` polynomial-time combinators),
this module formalizes:

1. **Standard List / Collection `IsPolyTimeFn` Combinators** (`encodeList`, `decodeList`,
   `listNil`, `listCons`, `listHead`, `listTail`, `listIsEmpty`, `listLength`, `listAppend`,
   `listReverse`, `listMem`, `listSubset`, `listNodup`, `listDedup`, `listMap`, `listAll`,
   `listAny`, `listFilter`, `listFlatten`, `listFlatMap`, `listGetNat`, `listEnum`, `natRange`,
   and binary/unary `ℕ` helpers).
2. **Source NP-Complete Problems & `InNP` Proofs**:
   - `NAE3SATInst`, `NAE3SATLanguage`, and `nae3sat_inNP`.
   - `GraphInst`, `GraphInst.toSimpleGraph`, `Graph3ColorableLanguage`, and `graph3Colorable_inNP`.
3. **Target Finite Maximal Code Inclusion Languages & `InNP` Proofs**:
   - Variable-alphabet languages `VarAlphaFMCInclusion`, `VarAlphaPosFMCInclusion`,
     `VarAlphaFMCInclusionCap L`, `VarAlphaPosFMCInclusionCap L`, with
     `varAlphaFMCInclusionCap_inNP` and `varAlphaPosFMCInclusionCap_inNP`.
   - Binary log-bounded languages `BinaryFMCInclusionSameLen`, `BinaryPosFMCInclusionSameLen`,
     `BinaryFMCInclusionCap`, `BinaryPosFMCInclusionCap`, with `InNP` proofs.
4. **Polynomial-Time Reduction Maps (`IsPolyTimeFn`)**:
   - `unboundedReductionMap` and `isPolyTimeFn_unboundedReductionMap`.
   - `binaryReductionMap`, `isPolyTimeFn_binaryReductionMap`, `binaryReductionCapMap`, and
     `isPolyTimeFn_binaryReductionCapMap`.
-/

set_option autoImplicit false


@[expose] public section

namespace ComplexityFMCInclusion

open BinaryNonfreeFactorization
open ReutenauerFactorization BoundedCodeFactors

/-! ## Section 1: List, Pair, and Number Combinators (`IsPolyTimeFn`) -/

section ListCombinators

/-- Self-delimiting binary encoding of a `List (List Bool)`. -/
def encodeList : List (List Bool) → List Bool
  | [] => []
  | x :: xs => true :: encodePair x (encodeList xs)

@[simp]
theorem encodeList_nil : encodeList [] = [] := rfl

@[simp]
theorem encodeList_cons (x : List Bool) (xs : List (List Bool)) :
    encodeList (x :: xs) = true :: encodePair x (encodeList xs) := rfl

theorem encodeList_append (L₁ L₂ : List (List Bool)) :
    encodeList (L₁ ++ L₂) = encodeList L₁ ++ encodeList L₂ := by
  induction L₁ with
  | nil => simp
  | cons x xs ih =>
    simp only [List.cons_append, encodeList_cons, encodePair, List.append_assoc, ih]

theorem encodeList_length (L : List (List Bool)) :
    (encodeList L).length = (L.map (fun x => 2 * x.length + 2)).sum := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [encodeList_cons, List.length_cons, encodePair_length, ih,
      List.map_cons, List.sum_cons]
    omega

theorem decodePair_snd_length_lt {z a b : List Bool} (h : decodePair z = some (a, b)) :
    b.length < (true :: z).length := by
  have hz := decodePair_eq_some h
  rw [hz]
  simp only [List.length_cons, encodePair_length]
  omega

/-- Exact partial inverse to `encodeList`. -/
def decodeList : List Bool → Option (List (List Bool))
  | [] => some []
  | false :: _ => none
  | true :: rest =>
    match h : decodePair rest with
    | none => none
    | some (x, xsBits) =>
      have _hlt : xsBits.length < (true :: rest).length := decodePair_snd_length_lt h
      (decodeList xsBits).map (x :: ·)
termination_by z => z.length
decreasing_by
  simp only [List.length_cons] at _hlt
  omega

@[simp]
theorem decodeList_nil : decodeList [] = some [] := by
  unfold decodeList; rfl

@[simp]
theorem decodeList_encodeList (L : List (List Bool)) :
    decodeList (encodeList L) = some L := by
  induction L with
  | nil => exact decodeList_nil
  | cons x xs ih =>
    rw [encodeList_cons]
    conv_lhs => unfold decodeList
    split
    · rename_i hnone
      rw [decodePair_encodePair] at hnone
      cases hnone
    · rename_i x' xs' hsome
      rw [decodePair_encodePair] at hsome
      cases hsome
      simp [ih]

theorem encodeList_injective : Function.Injective encodeList := by
  intro L₁ L₂ h
  have hd := congrArg decodeList h
  simpa [decodeList_encodeList] using hd

theorem decodeList_eq_some {z : List Bool} {L : List (List Bool)}
    (h : decodeList z = some L) : z = encodeList L := by
  induction L generalizing z with
  | nil =>
    cases z with
    | nil => rfl
    | cons b rest =>
      cases b
      · unfold decodeList at h; cases h
      · unfold decodeList at h
        split at h
        · cases h
        · simp only [Option.map_eq_some_iff] at h
          rcases h with ⟨_, _, hcon⟩
          cases hcon
  | cons x xs ih =>
    cases z with
    | nil => simp at h
    | cons b rest =>
      cases b
      · unfold decodeList at h; cases h
      · unfold decodeList at h
        split at h
        · cases h
        · rename_i a bs hpair
          simp only [Option.map_eq_some_iff] at h
          rcases h with ⟨L', hL', hcons⟩
          cases hcons
          have hrest := decodePair_eq_some hpair
          have hbs := ih hL'
          rw [encodeList_cons, hrest, hbs]

/-- Empty encoded list. -/
def listNil : List Bool := []

/-- Prepend encoded element `x` to encoded list `xs`. -/
def listCons (x xs : List Bool) : List Bool := true :: encodePair x xs

/-- Head of an encoded list (defaults to `[]` on empty/malformed input). -/
def listHead (z : List Bool) : List Bool := pairFst z.tail

/-- Tail of an encoded list (defaults to `[]` on empty/malformed input). -/
def listTail (z : List Bool) : List Bool := pairSnd z.tail

/-- Emptiness test for an encoded list. -/
def listIsEmpty (z : List Bool) : Bool := z.isEmpty

/-- Concatenation of two encoded lists (`encodeList (L₁ ++ L₂) = listAppend (encodeList L₁) (encodeList L₂)`). -/
def listAppend (z₁ z₂ : List Bool) : List Bool := z₁ ++ z₂

@[simp]
theorem listCons_encodeList (x : List Bool) (xs : List (List Bool)) :
    listCons x (encodeList xs) = encodeList (x :: xs) := rfl

@[simp]
theorem listHead_encodeList_cons (x : List Bool) (xs : List (List Bool)) :
    listHead (encodeList (x :: xs)) = x := by
  simp [listHead]

@[simp]
theorem listTail_encodeList_cons (x : List Bool) (xs : List (List Bool)) :
    listTail (encodeList (x :: xs)) = encodeList xs := by
  simp [listTail]

@[simp]
theorem listIsEmpty_encodeList (L : List (List Bool)) :
    listIsEmpty (encodeList L) = L.isEmpty := by
  cases L <;> simp [listIsEmpty]

@[simp]
theorem listAppend_encodeList (L₁ L₂ : List (List Bool)) :
    listAppend (encodeList L₁) (encodeList L₂) = encodeList (L₁ ++ L₂) :=
  (encodeList_append L₁ L₂).symm

theorem listTail_length_lt {z : List Bool} (hz : z ≠ []) :
    (listTail z).length < z.length := by
  cases z with
  | nil => exact absurd rfl hz
  | cons b rest =>
    simp only [listTail, List.tail_cons, List.length_cons]
    exact Nat.lt_succ_of_le (pairSnd_length_le rest)

theorem listHead_length_lt {z : List Bool} (hz : z ≠ []) :
    (listHead z).length < z.length := by
  cases z with
  | nil => exact absurd rfl hz
  | cons b rest =>
    simp only [listHead, List.tail_cons, List.length_cons]
    exact Nat.lt_succ_of_le (pairFst_length_le rest)

theorem isPolyTimeFn_listNil : IsPolyTimeFn (fun _ : List Bool => listNil) :=
  IsPolyTimeFn.const []

theorem IsPolyTimeFn.listCons {f g : List Bool → List Bool}
    (hf : IsPolyTimeFn f) (hg : IsPolyTimeFn g) :
    IsPolyTimeFn (fun x => listCons (f x) (g x)) :=
  (hf.pair hg).cons true

theorem IsPolyTimeFn.listHead {f : List Bool → List Bool} (hf : IsPolyTimeFn f) :
    IsPolyTimeFn (fun x => listHead (f x)) :=
  hf.tail.comp IsPolyTimeFn.fst

theorem IsPolyTimeFn.listTail {f : List Bool → List Bool} (hf : IsPolyTimeFn f) :
    IsPolyTimeFn (fun x => listTail (f x)) :=
  hf.tail.comp IsPolyTimeFn.snd

theorem IsPolyTimeFn.listIsEmpty {f : List Bool → List Bool} (hf : IsPolyTimeFn f) :
    IsPolyTimeFn (fun x => [listIsEmpty (f x)]) :=
  hf.isEmpty

theorem IsPolyTimeFn.listAppend {f g : List Bool → List Bool}
    (hf : IsPolyTimeFn f) (hg : IsPolyTimeFn g) :
    IsPolyTimeFn (fun x => listAppend (f x) (g x)) :=
  hf.append hg

/-! ### `isValidPair` and `isValidList` -/

def validPairCond (s : List Bool) : Bool :=
  s.headD false && !s.tail.isEmpty

def validPairStep (s : List Bool) : List Bool :=
  s.tail.tail

private theorem validPair_loop_encodePair (a b : List Bool) :
    ∀ (k : ℕ), (encodePair a b).length ≤ k →
      (let r := boundedLoopAux validPairCond validPairStep k (encodePair a b)
       !r.isEmpty && !r.headD true) = true := by
  induction a with
  | nil =>
    intro k _
    have h0 : encodePair [] b = false :: b := rfl
    rw [h0, boundedLoopAux_of_false (by simp [validPairCond])]
    simp
  | cons c cs ih =>
    intro k hk
    rcases Nat.exists_eq_succ_of_ne_zero (by
      simp only [encodePair_length, List.length_cons] at hk; omega : k ≠ 0) with ⟨k', rfl⟩
    have h1 : encodePair (c :: cs) b = true :: c :: encodePair cs b := rfl
    have hc : validPairCond (true :: c :: encodePair cs b) = true := by simp [validPairCond]
    rw [h1, boundedLoopAux, hc]
    simp only [↓reduceIte, validPairStep, List.tail_cons]
    have hk' : (encodePair cs b).length ≤ k' := by
      simp only [encodePair_length, List.length_cons] at hk ⊢; omega
    exact ih k' hk'

private theorem validPair_loop_sound :
    ∀ (s : List Bool) (k : ℕ), s.length ≤ k →
      (let r := boundedLoopAux validPairCond validPairStep k s
       (!r.isEmpty && !r.headD true) = true) →
      ∃ a b, s = encodePair a b
  | [], _, _, h => by
    rw [boundedLoopAux_of_false (by simp [validPairCond])] at h
    simp at h
  | false :: rest, _, _, _ => ⟨[], rest, rfl⟩
  | [true], _, _, h => by
    rw [boundedLoopAux_of_false (by simp [validPairCond])] at h
    simp at h
  | true :: c :: rest, k, hk, h => by
    rcases Nat.exists_eq_succ_of_ne_zero (by simp at hk; omega : k ≠ 0) with ⟨k', rfl⟩
    have hc : validPairCond (true :: c :: rest) = true := by simp [validPairCond]
    rw [boundedLoopAux, hc] at h
    simp only [↓reduceIte, validPairStep, List.tail_cons] at h
    rcases validPair_loop_sound rest k' (by simp at hk; omega) h with ⟨a, b, rfl⟩
    exact ⟨c :: a, b, rfl⟩
termination_by s => s.length

private theorem validPair_loop_term :
    ∀ (k : ℕ) (s : List Bool), s.length ≤ k →
      validPairCond (boundedLoopAux validPairCond validPairStep k s) = false
  | k, s, hk => by
    by_cases hc : validPairCond s = true
    · have hne : s.length ≥ 2 := by
        cases s with
        | nil => simp [validPairCond] at hc
        | cons b rest =>
          cases rest with
          | nil => simp [validPairCond] at hc
          | cons _ _ => simp
      rcases Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0) with ⟨k', rfl⟩
      rw [boundedLoopAux, hc]
      simp only [↓reduceIte]
      apply validPair_loop_term k' (validPairStep s)
      dsimp [validPairStep]; simp only [List.length_tail]; omega
    · have hcf := Bool.eq_false_iff.mpr hc
      rw [boundedLoopAux_of_false hcf]
      exact hcf

private theorem validPair_loop_len :
    ∀ (k : ℕ) (s : List Bool),
      (boundedLoopAux validPairCond validPairStep k s).length ≤ s.length
  | 0, s => by simp [boundedLoopAux]
  | k + 1, s => by
    by_cases hc : validPairCond s = true
    · rw [boundedLoopAux, hc]
      simp only [↓reduceIte]
      have ih := validPair_loop_len k (validPairStep s)
      dsimp [validPairStep] at ih ⊢
      simp only [List.length_tail] at ih
      omega
    · simp [boundedLoopAux, Bool.eq_false_iff.mpr hc]

/-- Check whether `z` is a valid `encodePair x y`. -/
noncomputable def isValidPair (z : List Bool) : Bool :=
  let r := boundedLoopFn validPairCond validPairStep Polynomial.X z
  !r.isEmpty && !r.headD true

theorem isValidPair_iff_exists (z : List Bool) :
    isValidPair z = true ↔ ∃ a b, z = encodePair a b := by
  dsimp [isValidPair, boundedLoopFn]
  simp only [Polynomial.eval_X]
  constructor
  · exact validPair_loop_sound z z.length le_rfl
  · rintro ⟨a, b, rfl⟩
    exact validPair_loop_encodePair a b (encodePair a b).length le_rfl

theorem isValidPair_iff (z : List Bool) :
    isValidPair z = true ↔ (decodePair z).isSome := by
  rw [isValidPair_iff_exists]
  constructor
  · rintro ⟨a, b, rfl⟩; simp
  · intro h
    rw [Option.isSome_iff_exists] at h
    rcases h with ⟨⟨a, b⟩, hab⟩
    exact ⟨a, b, decodePair_eq_some hab⟩

theorem isPolyTimeFn_isValidPair :
    IsPolyTimeFn (fun z => [isValidPair z]) := by
  have hCond : IsPolyTimeFn (fun s => [validPairCond s]) :=
    IsPolyTimeFn.boolAnd (IsPolyTimeFn.id.headD false)
      (IsPolyTimeFn.boolNot IsPolyTimeFn.id.tail.isEmpty)
  have hStep : IsPolyTimeFn validPairStep := IsPolyTimeFn.id.tail.tail
  have hLoop : IsPolyTimeFn (boundedLoopFn validPairCond validPairStep Polynomial.X) :=
    IsPolyTimeFn.boundedLoop hCond hStep Polynomial.X Polynomial.X
      (fun s => by simpa [Polynomial.eval_X] using validPair_loop_term s.length s le_rfl)
      (fun s k _ => by simpa [Polynomial.eval_X] using validPair_loop_len k s)
  exact IsPolyTimeFn.boolAnd (IsPolyTimeFn.boolNot hLoop.isEmpty)
    (IsPolyTimeFn.boolNot (hLoop.headD true))

theorem IsPolyTimeFn.isValidPair {f : List Bool → List Bool} (hf : IsPolyTimeFn f) :
    IsPolyTimeFn (fun x => [isValidPair (f x)]) :=
  hf.comp isPolyTimeFn_isValidPair

noncomputable def validListCond (s : List Bool) : Bool :=
  !s.isEmpty && s.headD false && isValidPair s.tail

def validListStep (s : List Bool) : List Bool :=
  listTail s

private theorem validList_loop_spec :
    ∀ (k : ℕ) (s : List Bool), s.length ≤ k →
      (boundedLoopAux validListCond validListStep k s).isEmpty = (decodeList s).isSome
  | k, s, hk => by
    cases s with
    | nil =>
      rw [boundedLoopAux_of_false (by simp [validListCond])]
      simp
    | cons b rest =>
      cases b with
      | false =>
        rw [boundedLoopAux_of_false (by simp [validListCond])]
        conv_rhs => unfold decodeList
        simp
      | true =>
        by_cases hvp : isValidPair rest = true
        · have hsome : (decodePair rest).isSome = true := (isValidPair_iff rest).mp hvp
          rw [Option.isSome_iff_exists] at hsome
          rcases hsome with ⟨⟨x, xsBits⟩, hpair⟩
          rcases Nat.exists_eq_succ_of_ne_zero (by simp at hk; omega : k ≠ 0) with ⟨k', rfl⟩
          have hc : validListCond (true :: rest) = true := by simp [validListCond, hvp]
          rw [boundedLoopAux, hc]
          simp only [↓reduceIte, validListStep, listTail, List.tail_cons]
          have hsnd : pairSnd rest = xsBits := by simp [pairSnd, hpair]
          rw [hsnd]
          have hlen : xsBits.length < (true :: rest).length := decodePair_snd_length_lt hpair
          have ih := validList_loop_spec k' xsBits (by omega)
          rw [ih]
          conv_rhs => unfold decodeList
          split <;> simp_all
        · have hvpf : isValidPair rest = false := Bool.eq_false_iff.mpr hvp
          have hnone : decodePair rest = none := by
            have := (isValidPair_iff rest).not.mp (by simp [hvpf])
            cases h : decodePair rest
            · rfl
            · simp [h] at this
          rw [boundedLoopAux_of_false (by simp [validListCond, hvpf])]
          conv_rhs => unfold decodeList
          split <;> simp_all

private theorem validList_loop_term :
    ∀ (k : ℕ) (s : List Bool), s.length ≤ k →
      validListCond (boundedLoopAux validListCond validListStep k s) = false
  | k, s, hk => by
    by_cases hc : validListCond s = true
    · have hne : s ≠ [] := by
        intro h0; subst h0; simp [validListCond] at hc
      rcases Nat.exists_eq_succ_of_ne_zero (by
        have := List.length_pos_of_ne_nil hne; omega : k ≠ 0) with ⟨k', rfl⟩
      rw [boundedLoopAux, hc]
      simp only [↓reduceIte]
      apply validList_loop_term k' (validListStep s)
      have hlt := listTail_length_lt hne
      dsimp [validListStep]
      omega
    · have hcf := Bool.eq_false_iff.mpr hc
      rw [boundedLoopAux_of_false hcf]
      exact hcf

private theorem validList_loop_len :
    ∀ (k : ℕ) (s : List Bool),
      (boundedLoopAux validListCond validListStep k s).length ≤ s.length
  | 0, s => by simp [boundedLoopAux]
  | k + 1, s => by
    by_cases hc : validListCond s = true
    · have hne : s ≠ [] := by
        intro h0; subst h0; simp [validListCond] at hc
      rw [boundedLoopAux, hc]
      simp only [↓reduceIte]
      have ih := validList_loop_len k (validListStep s)
      have hlt := listTail_length_lt hne
      dsimp [validListStep] at ih ⊢
      omega
    · simp [boundedLoopAux, Bool.eq_false_iff.mpr hc]

/-- Check whether `z` is a valid `encodeList L`. -/
noncomputable def isValidList (z : List Bool) : Bool :=
  (boundedLoopFn validListCond validListStep Polynomial.X z).isEmpty

theorem isValidList_iff (z : List Bool) :
    isValidList z = true ↔ (decodeList z).isSome := by
  dsimp [isValidList, boundedLoopFn]
  simp only [Polynomial.eval_X]
  rw [validList_loop_spec z.length z le_rfl]

theorem isValidList_iff_exists (z : List Bool) :
    isValidList z = true ↔ ∃ L : List (List Bool), z = encodeList L := by
  rw [isValidList_iff, Option.isSome_iff_exists]
  constructor
  · rintro ⟨L, hL⟩; exact ⟨L, decodeList_eq_some hL⟩
  · rintro ⟨L, rfl⟩; exact ⟨L, decodeList_encodeList L⟩

theorem isPolyTimeFn_isValidList :
    IsPolyTimeFn (fun z => [isValidList z]) := by
  have hCond : IsPolyTimeFn (fun s => [validListCond s]) :=
    IsPolyTimeFn.boolAnd
      (IsPolyTimeFn.boolAnd (IsPolyTimeFn.boolNot IsPolyTimeFn.id.isEmpty)
        (IsPolyTimeFn.id.headD false))
      (IsPolyTimeFn.id.tail.isValidPair)
  have hStep : IsPolyTimeFn validListStep := IsPolyTimeFn.id.listTail
  have hLoop : IsPolyTimeFn (boundedLoopFn validListCond validListStep Polynomial.X) :=
    IsPolyTimeFn.boundedLoop hCond hStep Polynomial.X Polynomial.X
      (fun s => by simpa [Polynomial.eval_X] using validList_loop_term s.length s le_rfl)
      (fun s k _ => by simpa [Polynomial.eval_X] using validList_loop_len k s)
  exact hLoop.isEmpty

theorem IsPolyTimeFn.isValidList {f : List Bool → List Bool} (hf : IsPolyTimeFn f) :
    IsPolyTimeFn (fun x => [isValidList (f x)]) :=
  hf.comp isPolyTimeFn_isValidList

/-! ### `listReverse` -/

def listRevCond (s : List Bool) : Bool := !(pairFst s).isEmpty

def listRevStep (s : List Bool) : List Bool :=
  encodePair (listTail (pairFst s)) (listCons (listHead (pairFst s)) (pairSnd s))

private theorem listRev_step_spec (cur acc : List Bool) (hne : cur ≠ []) :
    (decodePair cur.tail = none →
      listTail cur = [] ∧ listHead cur = [] ∧
      (listCons (listHead cur) acc).length = acc.length + 2) ∧
    (∀ h t, decodePair cur.tail = some (h, t) →
      (listTail cur).length + (listCons (listHead cur) acc).length ≤ cur.length + acc.length) := by
  cases cur with
  | nil => exact absurd rfl hne
  | cons b rest =>
    constructor
    · intro hnone
      simp only [List.tail_cons] at hnone
      simp only [listTail, listHead, listCons, List.tail_cons, pairFst, pairSnd, hnone,
        Option.elim_none, List.length_cons, encodePair_length, List.length_nil, Nat.mul_zero,
        zero_add, true_and]
      omega
    · intro h t hsome
      simp only [List.tail_cons] at hsome
      have hlen : 2 * h.length + 1 + t.length ≤ rest.length := by
        have := decodePair_eq_some hsome
        rw [this, encodePair_length]
      simp only [listTail, listHead, listCons, List.tail_cons, pairFst, pairSnd, hsome,
        Option.elim_some, List.length_cons, encodePair_length]
      omega

private theorem listRev_loop_term :
    ∀ (k : ℕ) (s : List Bool), (pairFst s).length ≤ k →
      listRevCond (boundedLoopAux listRevCond listRevStep k s) = false
  | k, s, hk => by
    by_cases hc : listRevCond s = true
    · have hne : pairFst s ≠ [] := by
        intro h0; simp [listRevCond, h0] at hc
      rcases Nat.exists_eq_succ_of_ne_zero (by
        have := List.length_pos_of_ne_nil hne; omega : k ≠ 0) with ⟨k', rfl⟩
      rw [boundedLoopAux, hc]
      simp only [↓reduceIte]
      apply listRev_loop_term k' (listRevStep s)
      simp only [listRevStep, pairFst_encodePair]
      have hlt := listTail_length_lt hne
      omega
    · have hcf := Bool.eq_false_iff.mpr hc
      rw [boundedLoopAux_of_false hcf]
      exact hcf

private theorem listRev_loop_len :
    ∀ (k : ℕ) (s : List Bool),
      (boundedLoopAux listRevCond listRevStep k s).length ≤
        max s.length (2 * ((pairFst s).length + (pairSnd s).length) + 5)
  | 0, s => by simp [boundedLoopAux]
  | k + 1, s => by
    by_cases hc : listRevCond s = true
    · have hne : pairFst s ≠ [] := by
        intro h0; simp [listRevCond, h0] at hc
      rw [boundedLoopAux, hc]
      simp only [↓reduceIte]
      have hspec := listRev_step_spec (pairFst s) (pairSnd s) hne
      cases hp : decodePair (pairFst s).tail with
      | none =>
        obtain ⟨htail, hhead, _⟩ := hspec.1 hp
        have hs1 : listRevStep s = encodePair [] (listCons [] (pairSnd s)) := by
          simp [listRevStep, htail, hhead]
        have hterm : listRevCond (listRevStep s) = false := by
          simp [listRevCond, hs1]
        rw [boundedLoopAux_of_false hterm, hs1, encodePair_length]
        simp only [listCons, List.length_cons, encodePair_length, List.length_nil,
          Nat.mul_zero, zero_add]
        omega
      | some p =>
        have hsum := hspec.2 p.1 p.2 hp
        have ih := listRev_loop_len k (listRevStep s)
        have hs1_len : (listRevStep s).length ≤ 2 * ((pairFst s).length + (pairSnd s).length) + 5 := by
          simp only [listRevStep, encodePair_length] at hsum ⊢
          omega
        have hs1_sum : (pairFst (listRevStep s)).length + (pairSnd (listRevStep s)).length ≤
            (pairFst s).length + (pairSnd s).length := by
          simp only [listRevStep, pairFst_encodePair, pairSnd_encodePair]
          exact hsum
        omega
    · simp [boundedLoopAux, Bool.eq_false_iff.mpr hc]

private theorem listRev_loop_encodeList (L₁ L₂ : List (List Bool)) :
    ∀ (k : ℕ), (encodeList L₁).length ≤ k →
      pairSnd (boundedLoopAux listRevCond listRevStep k (encodePair (encodeList L₁) (encodeList L₂))) =
        encodeList (L₁.reverse ++ L₂) := by
  induction L₁ generalizing L₂ with
  | nil =>
    intro k _
    rw [encodeList_nil, boundedLoopAux_of_false (by simp [listRevCond])]
    simp
  | cons x xs ih =>
    intro k hk
    rcases Nat.exists_eq_succ_of_ne_zero (by simp at hk; omega : k ≠ 0) with ⟨k', rfl⟩
    have hc : listRevCond (encodePair (encodeList (x :: xs)) (encodeList L₂)) = true := by
      simp [listRevCond]
    rw [boundedLoopAux, hc]
    simp only [↓reduceIte, listRevStep, pairFst_encodePair,
      pairSnd_encodePair, listTail_encodeList_cons, listHead_encodeList_cons, listCons_encodeList]
    have hk' : (encodeList xs).length ≤ k' := by
      simp only [encodeList_cons, List.length_cons, encodePair_length] at hk
      omega
    rw [ih (x :: L₂) k' hk']
    simp

/-- Reverse an encoded list (`listReverse (encodeList L) = encodeList L.reverse`). -/
noncomputable def listReverse (z : List Bool) : List Bool :=
  pairSnd (boundedLoopFn listRevCond listRevStep Polynomial.X (encodePair z []))

@[simp]
theorem listReverse_encodeList (L : List (List Bool)) :
    listReverse (encodeList L) = encodeList L.reverse := by
  have hle : (encodeList L).length ≤ (encodePair (encodeList L) []).length := by
    simp only [encodePair_length, List.length_nil]; omega
  simpa [listReverse, boundedLoopFn, Polynomial.eval_X] using
    listRev_loop_encodeList L [] (encodePair (encodeList L) []).length hle

theorem isPolyTimeFn_listReverse : IsPolyTimeFn listReverse := by
  have hCond : IsPolyTimeFn (fun s => [listRevCond s]) :=
    IsPolyTimeFn.boolNot IsPolyTimeFn.fst.isEmpty
  have hStep : IsPolyTimeFn listRevStep :=
    (IsPolyTimeFn.fst.listTail).pair ((IsPolyTimeFn.fst.listHead).listCons IsPolyTimeFn.snd)
  have hLoop : IsPolyTimeFn (boundedLoopFn listRevCond listRevStep Polynomial.X) := by
    refine IsPolyTimeFn.boundedLoop hCond hStep Polynomial.X (4 * Polynomial.X + 5) ?_ ?_
    · intro s
      simpa [Polynomial.eval_X] using listRev_loop_term s.length s (pairFst_length_le s)
    · intro s k _
      have hb := listRev_loop_len k s
      have h1 := pairFst_length_le s
      have h2 := pairSnd_length_le s
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
      omega
  exact ((IsPolyTimeFn.id.pair (IsPolyTimeFn.const [])).comp hLoop).comp IsPolyTimeFn.snd

theorem IsPolyTimeFn.listReverse {f : List Bool → List Bool} (hf : IsPolyTimeFn f) :
    IsPolyTimeFn (fun x => listReverse (f x)) :=
  hf.comp isPolyTimeFn_listReverse

/-! ### `listMapWithEnv` and `listMap` -/

def listMapRevStep (f : List Bool → List Bool) (s : List Bool) : List Bool :=
  let cur := pairFst s
  let revAcc := pairFst (pairSnd s)
  let env := pairSnd (pairSnd s)
  encodePair (listTail cur) (encodePair (listCons (f (encodePair env (listHead cur))) revAcc) env)

private theorem listMapRev_loop_term (f : List Bool → List Bool) :
    ∀ (k : ℕ) (s : List Bool), (pairFst s).length ≤ k →
      listRevCond (boundedLoopAux listRevCond (listMapRevStep f) k s) = false
  | k, s, hk => by
    by_cases hc : listRevCond s = true
    · have hne : pairFst s ≠ [] := by intro h0; simp [listRevCond, h0] at hc
      rcases Nat.exists_eq_succ_of_ne_zero (by
        have := List.length_pos_of_ne_nil hne; omega : k ≠ 0) with ⟨k', rfl⟩
      rw [boundedLoopAux, hc]
      simp only [↓reduceIte]
      apply listMapRev_loop_term f k' (listMapRevStep f s)
      simp only [listMapRevStep, pairFst_encodePair]
      have hlt := listTail_length_lt hne
      omega
    · have hcf := Bool.eq_false_iff.mpr hc
      rw [boundedLoopAux_of_false hcf]
      exact hcf

private theorem listMapRev_loop_len {f : List Bool → List Bool} (Mf : PolyTimeTM f) :
    ∀ (k : ℕ) (s : List Bool),
      (boundedLoopAux listRevCond (listMapRevStep f) k s).length ≤
        max s.length (2 * (pairFst s).length + 1 +
          (2 * ((pairFst (pairSnd s)).length +
            k * (2 * Mf.lenPoly.eval (2 * (pairSnd (pairSnd s)).length + 1 + (pairFst s).length) + 2)) + 1 +
            (pairSnd (pairSnd s)).length))
  | 0, s => by simp [boundedLoopAux]
  | k + 1, s => by
    by_cases hc : listRevCond s = true
    · have hne : pairFst s ≠ [] := by intro h0; simp [listRevCond, h0] at hc
      rw [boundedLoopAux, hc]
      simp only [↓reduceIte]
      let s₁ := listMapRevStep f s
      have ih := listMapRev_loop_len Mf k s₁
      have hcur : (pairFst s₁).length ≤ (pairFst s).length := by
        dsimp [s₁, listMapRevStep]; simp only [pairFst_encodePair]
        exact (listTail_length_lt hne).le
      have henv : (pairSnd (pairSnd s₁)).length = (pairSnd (pairSnd s)).length := by
        dsimp [s₁, listMapRevStep]; simp only [pairSnd_encodePair]
      have hhead : (listHead (pairFst s)).length ≤ (pairFst s).length :=
        (listHead_length_lt hne).le
      have hf_len : (f (encodePair (pairSnd (pairSnd s)) (listHead (pairFst s)))).length ≤
          Mf.lenPoly.eval (2 * (pairSnd (pairSnd s)).length + 1 + (pairFst s).length) := by
        have hb := Mf.output_length_bound (encodePair (pairSnd (pairSnd s)) (listHead (pairFst s)))
        rw [encodePair_length] at hb
        exact le_trans hb (poly_eval_mono Mf.lenPoly (by omega))
      have hacc : (pairFst (pairSnd s₁)).length ≤
          (pairFst (pairSnd s)).length +
            (2 * Mf.lenPoly.eval (2 * (pairSnd (pairSnd s)).length + 1 + (pairFst s).length) + 2) := by
        dsimp [s₁, listMapRevStep]
        simp only [pairSnd_encodePair, pairFst_encodePair, listCons, List.length_cons, encodePair_length]
        omega
      set B := 2 * Mf.lenPoly.eval (2 * (pairSnd (pairSnd s)).length + 1 + (pairFst s).length) + 2
      have hmono : Mf.lenPoly.eval (2 * (pairSnd (pairSnd s)).length + 1 + (pairFst s₁).length) ≤
          Mf.lenPoly.eval (2 * (pairSnd (pairSnd s)).length + 1 + (pairFst s).length) :=
        poly_eval_mono Mf.lenPoly (by omega)
      rw [henv] at ih
      have hmul := Nat.mul_le_mul_left k (show 2 * Mf.lenPoly.eval (2 * (pairSnd (pairSnd s)).length + 1 +
          (pairFst s₁).length) + 2 ≤ B by dsimp [B]; omega)
      have hs₁_len : s₁.length ≤ 2 * (pairFst s).length + 1 +
          (2 * ((pairFst (pairSnd s)).length + (k + 1) * B) + 1 + (pairSnd (pairSnd s)).length) := by
        dsimp [s₁, listMapRevStep]
        rw [encodePair_length, encodePair_length]
        dsimp [s₁, listMapRevStep] at hcur hacc
        simp only [pairFst_encodePair, pairSnd_encodePair] at hcur hacc
        have h1B : 1 * B ≤ (k + 1) * B := Nat.mul_le_mul_right B (by omega)
        omega
      have h_rhs : 2 * (pairFst s₁).length + 1 +
          (2 * ((pairFst (pairSnd s₁)).length +
            k * (2 * Mf.lenPoly.eval (2 * (pairSnd (pairSnd s)).length + 1 + (pairFst s₁).length) + 2)) + 1 +
            (pairSnd (pairSnd s)).length) ≤
          2 * (pairFst s).length + 1 +
          (2 * ((pairFst (pairSnd s)).length + (k + 1) * B) + 1 + (pairSnd (pairSnd s)).length) := by
        have hmul' : (pairFst (pairSnd s₁)).length +
            k * (2 * Mf.lenPoly.eval (2 * (pairSnd (pairSnd s)).length + 1 + (pairFst s₁).length) + 2) ≤
            (pairFst (pairSnd s)).length + (k + 1) * B := by
          calc
            _ ≤ ((pairFst (pairSnd s)).length + B) + k * B := by omega
            _ = (pairFst (pairSnd s)).length + (k + 1) * B := by ring
        omega
      change (boundedLoopAux listRevCond (listMapRevStep f) k s₁).length ≤ _
      omega
    · simp [boundedLoopAux, Bool.eq_false_iff.mpr hc]

private theorem listMapRev_loop_encodeList (f : List Bool → List Bool) (env : List Bool)
    (L₁ L₂ : List (List Bool)) :
    ∀ (k : ℕ), (encodeList L₁).length ≤ k →
      pairFst (pairSnd (boundedLoopAux listRevCond (listMapRevStep f) k
        (encodePair (encodeList L₁) (encodePair (encodeList L₂) env)))) =
        encodeList (L₁.reverse.map (fun x => f (encodePair env x)) ++ L₂) := by
  induction L₁ generalizing L₂ with
  | nil =>
    intro k _
    rw [encodeList_nil, boundedLoopAux_of_false (by simp [listRevCond])]
    simp
  | cons x xs ih =>
    intro k hk
    rcases Nat.exists_eq_succ_of_ne_zero (by simp at hk; omega : k ≠ 0) with ⟨k', rfl⟩
    have hc : listRevCond (encodePair (encodeList (x :: xs)) (encodePair (encodeList L₂) env)) = true := by
      simp [listRevCond]
    rw [boundedLoopAux, hc]
    simp only [↓reduceIte, listMapRevStep, pairFst_encodePair,
      pairSnd_encodePair, listTail_encodeList_cons, listHead_encodeList_cons, listCons_encodeList]
    have hk' : (encodeList xs).length ≤ k' := by
      simp only [encodeList_cons, List.length_cons, encodePair_length] at hk
      omega
    rw [ih (f (encodePair env x) :: L₂) k' hk']
    simp

/-- Map `f` over an encoded list with environment `env`, given `encodePair env (encodeList L)`. -/
noncomputable def listMapWithEnv (f : List Bool → List Bool) (z : List Bool) : List Bool :=
  listReverse (pairFst (pairSnd (boundedLoopFn listRevCond (listMapRevStep f) Polynomial.X
    (encodePair (pairSnd z) (encodePair [] (pairFst z))))))

@[simp]
theorem listMapWithEnv_encodeList (f : List Bool → List Bool) (env : List Bool) (L : List (List Bool)) :
    listMapWithEnv f (encodePair env (encodeList L)) =
      encodeList (L.map (fun x => f (encodePair env x))) := by
  dsimp [listMapWithEnv, boundedLoopFn]
  have hle : (encodeList L).length ≤
      (encodePair (encodeList L) (encodePair [] env)).length := by
    simp only [encodePair_length]; omega
  simp only [pairSnd_encodePair, pairFst_encodePair, Polynomial.eval_X]
  have hr := listMapRev_loop_encodeList f env L [] _ hle
  simp only [encodeList_nil, List.append_nil] at hr
  rw [hr, listReverse_encodeList]
  simp [List.map_reverse]

/-- Map `f` over an encoded list (`listMap f (encodeList L) = encodeList (L.map f)`). -/
noncomputable def listMap (f : List Bool → List Bool) (z : List Bool) : List Bool :=
  listMapWithEnv (fun p => f (pairSnd p)) (encodePair [] z)

@[simp]
theorem listMap_encodeList (f : List Bool → List Bool) (L : List (List Bool)) :
    listMap f (encodeList L) = encodeList (L.map f) := by
  simp [listMap]

theorem IsPolyTimeFn.listMapWithEnv {f : List Bool → List Bool} (hf : IsPolyTimeFn f) :
    IsPolyTimeFn (listMapWithEnv f) := by
  rcases hf with ⟨Mf⟩
  have hCond : IsPolyTimeFn (fun s => [listRevCond s]) :=
    IsPolyTimeFn.boolNot IsPolyTimeFn.fst.isEmpty
  have hStep : IsPolyTimeFn (listMapRevStep f) := by
    have hcur := IsPolyTimeFn.fst
    have hrev := IsPolyTimeFn.snd.comp IsPolyTimeFn.fst
    have henv := IsPolyTimeFn.snd.comp IsPolyTimeFn.snd
    have hfx := (henv.pair hcur.listHead).comp ⟨Mf⟩
    exact hcur.listTail.pair ((hfx.listCons hrev).pair henv)
  let sizePoly : Polynomial ℕ :=
    2 * Polynomial.X + 1 +
      (2 * (Polynomial.X + Polynomial.X * (2 * Mf.lenPoly.comp (3 * Polynomial.X + 1) + 2)) + 1 + Polynomial.X)
  have hLoop : IsPolyTimeFn (boundedLoopFn listRevCond (listMapRevStep f) Polynomial.X) := by
    refine IsPolyTimeFn.boundedLoop hCond hStep Polynomial.X sizePoly ?_ ?_
    · intro s
      simpa [Polynomial.eval_X] using listMapRev_loop_term f s.length s (pairFst_length_le s)
    · intro s k hk
      simp only [Polynomial.eval_X] at hk
      have hb := listMapRev_loop_len Mf k s
      have h1 : (pairFst s).length ≤ s.length := pairFst_length_le s
      have h2 : (pairFst (pairSnd s)).length ≤ s.length :=
        le_trans (pairFst_length_le _) (pairSnd_length_le s)
      have h3 : (pairSnd (pairSnd s)).length ≤ s.length :=
        le_trans (pairSnd_length_le _) (pairSnd_length_le s)
      have h4 : Mf.lenPoly.eval (2 * (pairSnd (pairSnd s)).length + 1 + (pairFst s).length) ≤
          (Mf.lenPoly.comp (3 * Polynomial.X + 1)).eval s.length := by
        rw [Polynomial.eval_comp]
        refine poly_eval_mono Mf.lenPoly ?_
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
          Polynomial.eval_X, Polynomial.eval_one]
        omega
      have hmul_k : k * (2 * Mf.lenPoly.eval (2 * (pairSnd (pairSnd s)).length + 1 + (pairFst s).length) + 2) ≤
          s.length * (2 * (Mf.lenPoly.comp (3 * Polynomial.X + 1)).eval s.length + 2) :=
        Nat.mul_le_mul hk (by omega)
      dsimp only [sizePoly]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
        Polynomial.eval_X, Polynomial.eval_one]
      omega
  have hInit : IsPolyTimeFn (fun z => encodePair (pairSnd z) (encodePair [] (pairFst z))) :=
    IsPolyTimeFn.snd.pair ((IsPolyTimeFn.const []).pair IsPolyTimeFn.fst)
  exact ((hInit.comp hLoop).comp (IsPolyTimeFn.snd.comp IsPolyTimeFn.fst)).listReverse

theorem IsPolyTimeFn.listMap {f : List Bool → List Bool} (hf : IsPolyTimeFn f) :
    IsPolyTimeFn (listMap f) :=
  ((IsPolyTimeFn.const []).pair IsPolyTimeFn.id).comp
    (IsPolyTimeFn.listMapWithEnv (IsPolyTimeFn.snd.comp hf))

/-! ### `listFilterWithEnv` and `listFilter` -/

def listFilterRevStep (p : List Bool → Bool) (s : List Bool) : List Bool :=
  let cur := pairFst s
  let revAcc := pairFst (pairSnd s)
  let env := pairSnd (pairSnd s)
  let revAcc' := if p (encodePair env (listHead cur)) then listCons (listHead cur) revAcc else revAcc
  encodePair (listTail cur) (encodePair revAcc' env)

private theorem listFilterRev_loop_term (p : List Bool → Bool) :
    ∀ (k : ℕ) (s : List Bool), (pairFst s).length ≤ k →
      listRevCond (boundedLoopAux listRevCond (listFilterRevStep p) k s) = false
  | k, s, hk => by
    by_cases hc : listRevCond s = true
    · have hne : pairFst s ≠ [] := by intro h0; simp [listRevCond, h0] at hc
      rcases Nat.exists_eq_succ_of_ne_zero (by
        have := List.length_pos_of_ne_nil hne; omega : k ≠ 0) with ⟨k', rfl⟩
      rw [boundedLoopAux, hc]
      simp only [↓reduceIte]
      apply listFilterRev_loop_term p k' (listFilterRevStep p s)
      simp only [listFilterRevStep, pairFst_encodePair]
      have hlt := listTail_length_lt hne
      omega
    · have hcf := Bool.eq_false_iff.mpr hc
      rw [boundedLoopAux_of_false hcf]
      exact hcf

private theorem listFilterRev_loop_len (p : List Bool → Bool) :
    ∀ (k : ℕ) (s : List Bool),
      (boundedLoopAux listRevCond (listFilterRevStep p) k s).length ≤
        max s.length (2 * (pairFst s).length + 1 +
          (2 * ((pairFst (pairSnd s)).length + k * (2 * (pairFst s).length + 2)) + 1 +
            (pairSnd (pairSnd s)).length))
  | 0, s => by simp [boundedLoopAux]
  | k + 1, s => by
    by_cases hc : listRevCond s = true
    · have hne : pairFst s ≠ [] := by intro h0; simp [listRevCond, h0] at hc
      rw [boundedLoopAux, hc]
      simp only [↓reduceIte]
      let s₁ := listFilterRevStep p s
      have ih := listFilterRev_loop_len p k s₁
      have hcur : (pairFst s₁).length ≤ (pairFst s).length := by
        dsimp [s₁, listFilterRevStep]; simp only [pairFst_encodePair]
        exact (listTail_length_lt hne).le
      have henv : (pairSnd (pairSnd s₁)).length = (pairSnd (pairSnd s)).length := by
        dsimp [s₁, listFilterRevStep]; simp only [pairSnd_encodePair]
      have hhead : (listHead (pairFst s)).length ≤ (pairFst s).length :=
        (listHead_length_lt hne).le
      have hacc : (pairFst (pairSnd s₁)).length ≤
          (pairFst (pairSnd s)).length + (2 * (pairFst s).length + 2) := by
        dsimp [s₁, listFilterRevStep]
        simp only [pairSnd_encodePair, pairFst_encodePair]
        split_ifs
        · simp only [listCons, List.length_cons, encodePair_length]; omega
        · omega
      have hs₁_len : s₁.length ≤ 2 * (pairFst s).length + 1 +
          (2 * ((pairFst (pairSnd s)).length + (k + 1) * (2 * (pairFst s).length + 2)) + 1 +
            (pairSnd (pairSnd s)).length) := by
        dsimp [s₁, listFilterRevStep]
        rw [encodePair_length, encodePair_length]
        dsimp [s₁, listFilterRevStep] at hcur hacc
        simp only [pairFst_encodePair, pairSnd_encodePair] at hcur hacc
        have h1 : 1 * (2 * (pairFst s).length + 2) ≤ (k + 1) * (2 * (pairFst s).length + 2) :=
          Nat.mul_le_mul_right _ (by omega)
        omega
      rw [henv] at ih
      have hmul : k * (2 * (pairFst s₁).length + 2) ≤ k * (2 * (pairFst s).length + 2) :=
        Nat.mul_le_mul_left k (by omega)
      have h_rhs : 2 * (pairFst s₁).length + 1 +
          (2 * ((pairFst (pairSnd s₁)).length + k * (2 * (pairFst s₁).length + 2)) + 1 +
            (pairSnd (pairSnd s)).length) ≤
          2 * (pairFst s).length + 1 +
          (2 * ((pairFst (pairSnd s)).length + (k + 1) * (2 * (pairFst s).length + 2)) + 1 +
            (pairSnd (pairSnd s)).length) := by
        have hmul' : (pairFst (pairSnd s₁)).length + k * (2 * (pairFst s₁).length + 2) ≤
            (pairFst (pairSnd s)).length + (k + 1) * (2 * (pairFst s).length + 2) := by
          have : (k + 1) * (2 * (pairFst s).length + 2) =
              (2 * (pairFst s).length + 2) + k * (2 * (pairFst s).length + 2) := by ring
          omega
        omega
      change (boundedLoopAux listRevCond (listFilterRevStep p) k s₁).length ≤ _
      omega
    · simp [boundedLoopAux, Bool.eq_false_iff.mpr hc]

private theorem listFilterRev_loop_encodeList (p : List Bool → Bool) (env : List Bool)
    (L₁ L₂ : List (List Bool)) :
    ∀ (k : ℕ), (encodeList L₁).length ≤ k →
      pairFst (pairSnd (boundedLoopAux listRevCond (listFilterRevStep p) k
        (encodePair (encodeList L₁) (encodePair (encodeList L₂) env)))) =
        encodeList (L₁.reverse.filter (fun x => p (encodePair env x)) ++ L₂) := by
  induction L₁ generalizing L₂ with
  | nil =>
    intro k _
    rw [encodeList_nil, boundedLoopAux_of_false (by simp [listRevCond])]
    simp
  | cons x xs ih =>
    intro k hk
    rcases Nat.exists_eq_succ_of_ne_zero (by simp at hk; omega : k ≠ 0) with ⟨k', rfl⟩
    have hc : listRevCond (encodePair (encodeList (x :: xs)) (encodePair (encodeList L₂) env)) = true := by
      simp [listRevCond]
    rw [boundedLoopAux, hc]
    simp only [↓reduceIte, listFilterRevStep, pairFst_encodePair,
      pairSnd_encodePair, listTail_encodeList_cons, listHead_encodeList_cons]
    have hk' : (encodeList xs).length ≤ k' := by
      simp only [encodeList_cons, List.length_cons, encodePair_length] at hk
      omega
    cases hp : p (encodePair env x)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [ih L₂ k' hk']
      simp [hp]
    · simp only [↓reduceIte, listCons_encodeList]
      rw [ih (x :: L₂) k' hk']
      simp [hp]

/-- Filter an encoded list with predicate `p` and environment `env`, given `encodePair env (encodeList L)`. -/
noncomputable def listFilterWithEnv (p : List Bool → Bool) (z : List Bool) : List Bool :=
  listReverse (pairFst (pairSnd (boundedLoopFn listRevCond (listFilterRevStep p) Polynomial.X
    (encodePair (pairSnd z) (encodePair [] (pairFst z))))))

@[simp]
theorem listFilterWithEnv_encodeList (p : List Bool → Bool) (env : List Bool) (L : List (List Bool)) :
    listFilterWithEnv p (encodePair env (encodeList L)) =
      encodeList (L.filter (fun x => p (encodePair env x))) := by
  dsimp [listFilterWithEnv, boundedLoopFn]
  have hle : (encodeList L).length ≤
      (encodePair (encodeList L) (encodePair [] env)).length := by
    simp only [encodePair_length]; omega
  simp only [pairSnd_encodePair, pairFst_encodePair, Polynomial.eval_X]
  have hr := listFilterRev_loop_encodeList p env L [] _ hle
  simp only [encodeList_nil, List.append_nil] at hr
  rw [hr, listReverse_encodeList]
  simp [List.filter_reverse]

/-- Filter an encoded list (`listFilter p (encodeList L) = encodeList (L.filter p)`). -/
noncomputable def listFilter (p : List Bool → Bool) (z : List Bool) : List Bool :=
  listFilterWithEnv (fun q => p (pairSnd q)) (encodePair [] z)

@[simp]
theorem listFilter_encodeList (p : List Bool → Bool) (L : List (List Bool)) :
    listFilter p (encodeList L) = encodeList (L.filter p) := by
  simp [listFilter]

theorem IsPolyTimeFn.listFilterWithEnv {p : List Bool → Bool} (hp : IsPolyTimeFn (fun x => [p x])) :
    IsPolyTimeFn (listFilterWithEnv p) := by
  have hCond : IsPolyTimeFn (fun s => [listRevCond s]) :=
    IsPolyTimeFn.boolNot IsPolyTimeFn.fst.isEmpty
  have hStep : IsPolyTimeFn (listFilterRevStep p) := by
    have hcur := IsPolyTimeFn.fst
    have hrev := IsPolyTimeFn.snd.comp IsPolyTimeFn.fst
    have henv := IsPolyTimeFn.snd.comp IsPolyTimeFn.snd
    have hpx : IsPolyTimeFn (fun s => [p (encodePair (pairSnd (pairSnd s)) (ComplexityFMCInclusion.listHead (pairFst s)))]) :=
      (henv.pair hcur.listHead).comp hp
    have hacc' := IsPolyTimeFn.ite hpx (hcur.listHead.listCons hrev) hrev
    exact hcur.listTail.pair (hacc'.pair henv)
  let sizePoly : Polynomial ℕ :=
    2 * Polynomial.X + 1 +
      (2 * (Polynomial.X + Polynomial.X * (2 * Polynomial.X + 2)) + 1 + Polynomial.X)
  have hLoop : IsPolyTimeFn (boundedLoopFn listRevCond (listFilterRevStep p) Polynomial.X) := by
    refine IsPolyTimeFn.boundedLoop hCond hStep Polynomial.X sizePoly ?_ ?_
    · intro s
      simpa [Polynomial.eval_X] using listFilterRev_loop_term p s.length s (pairFst_length_le s)
    · intro s k hk
      simp only [Polynomial.eval_X] at hk
      have hb := listFilterRev_loop_len p k s
      have h1 : (pairFst s).length ≤ s.length := pairFst_length_le s
      have h2 : (pairFst (pairSnd s)).length ≤ s.length :=
        le_trans (pairFst_length_le _) (pairSnd_length_le s)
      have h3 : (pairSnd (pairSnd s)).length ≤ s.length :=
        le_trans (pairSnd_length_le _) (pairSnd_length_le s)
      have hmul_k : k * (2 * (pairFst s).length + 2) ≤ s.length * (2 * s.length + 2) :=
        Nat.mul_le_mul hk (by omega)
      dsimp only [sizePoly]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X,
        Polynomial.eval_one]
      exact le_trans hb (max_le (by omega) (by omega))
  have hInit : IsPolyTimeFn (fun z => encodePair (pairSnd z) (encodePair [] (pairFst z))) :=
    IsPolyTimeFn.snd.pair ((IsPolyTimeFn.const []).pair IsPolyTimeFn.fst)
  exact ((hInit.comp hLoop).comp (IsPolyTimeFn.snd.comp IsPolyTimeFn.fst)).listReverse

theorem IsPolyTimeFn.listFilter {p : List Bool → Bool} (hp : IsPolyTimeFn (fun x => [p x])) :
    IsPolyTimeFn (listFilter p) :=
  ((IsPolyTimeFn.const []).pair IsPolyTimeFn.id).comp
    (IsPolyTimeFn.listFilterWithEnv (IsPolyTimeFn.snd.comp hp))

/-! ### `listAllWithEnv`, `listAnyWithEnv`, `listMem`, `listSubset`, `listNodup` -/

def listAllCond (p : List Bool → Bool) (s : List Bool) : Bool :=
  !(pairFst s).isEmpty && p (encodePair (pairSnd s) (listHead (pairFst s)))

def listAllStep (s : List Bool) : List Bool :=
  encodePair (listTail (pairFst s)) (pairSnd s)

private theorem listAll_loop_term (p : List Bool → Bool) :
    ∀ (k : ℕ) (s : List Bool), (pairFst s).length ≤ k →
      listAllCond p (boundedLoopAux (listAllCond p) listAllStep k s) = false
  | k, s, hk => by
    by_cases hc : listAllCond p s = true
    · have hne : pairFst s ≠ [] := by
        intro h0; simp [listAllCond, h0] at hc
      rcases Nat.exists_eq_succ_of_ne_zero (by
        have := List.length_pos_of_ne_nil hne; omega : k ≠ 0) with ⟨k', rfl⟩
      rw [boundedLoopAux, hc]
      simp only [↓reduceIte]
      apply listAll_loop_term p k' (listAllStep s)
      simp only [listAllStep, pairFst_encodePair]
      have hlt := listTail_length_lt hne
      omega
    · have hcf := Bool.eq_false_iff.mpr hc
      rw [boundedLoopAux_of_false hcf]
      exact hcf

private theorem listAll_loop_len (p : List Bool → Bool) :
    ∀ (k : ℕ) (s : List Bool),
      (boundedLoopAux (listAllCond p) listAllStep k s).length ≤
        max s.length (2 * (pairFst s).length + 1 + (pairSnd s).length)
  | 0, s => by simp [boundedLoopAux]
  | k + 1, s => by
    by_cases hc : listAllCond p s = true
    · have hne : pairFst s ≠ [] := by intro h0; simp [listAllCond, h0] at hc
      rw [boundedLoopAux, hc]
      simp only [↓reduceIte]
      let s₁ := listAllStep s
      have ih := listAll_loop_len p k s₁
      have hcur : (pairFst s₁).length ≤ (pairFst s).length := by
        dsimp [s₁, listAllStep]; simp only [pairFst_encodePair]; exact (listTail_length_lt hne).le
      have hsnd : (pairSnd s₁).length = (pairSnd s).length := by
        dsimp [s₁, listAllStep]; simp only [pairSnd_encodePair]
      have hlen1 : s₁.length ≤ 2 * (pairFst s).length + 1 + (pairSnd s).length := by
        dsimp [s₁, listAllStep]; rw [encodePair_length]
        dsimp [s₁, listAllStep] at hcur; simp only [pairFst_encodePair] at hcur; omega
      change (boundedLoopAux (listAllCond p) listAllStep k s₁).length ≤ _
      omega
    · simp [boundedLoopAux, Bool.eq_false_iff.mpr hc]

private theorem listAll_loop_encodeList (p : List Bool → Bool) (env : List Bool) (L : List (List Bool)) :
    ∀ (k : ℕ), (encodeList L).length ≤ k →
      (pairFst (boundedLoopAux (listAllCond p) listAllStep k (encodePair (encodeList L) env))).isEmpty =
        L.all (fun x => p (encodePair env x)) := by
  induction L with
  | nil =>
    intro k _
    rw [encodeList_nil, boundedLoopAux_of_false (by simp [listAllCond])]
    simp
  | cons x xs ih =>
    intro k hk
    rcases Nat.exists_eq_succ_of_ne_zero (by simp at hk; omega : k ≠ 0) with ⟨k', rfl⟩
    cases hp : p (encodePair env x)
    · have hcf : listAllCond p (encodePair (encodeList (x :: xs)) env) = false := by
        simp [listAllCond, listHead, hp]
      rw [boundedLoopAux_of_false hcf]
      simp [hp]
    · have hct : listAllCond p (encodePair (encodeList (x :: xs)) env) = true := by
        simp [listAllCond, listHead, hp]
      rw [boundedLoopAux, hct]
      simp only [↓reduceIte, listAllStep, pairFst_encodePair,
        pairSnd_encodePair, listTail_encodeList_cons]
      have hk' : (encodeList xs).length ≤ k' := by
        simp only [encodeList_cons, List.length_cons, encodePair_length] at hk
        omega
      rw [ih k' hk']
      simp [hp]

/-- Universal quantification over an encoded list with environment `env`, given `encodePair env (encodeList L)`. -/
noncomputable def listAllWithEnv (p : List Bool → Bool) (z : List Bool) : Bool :=
  (pairFst (boundedLoopFn (listAllCond p) listAllStep Polynomial.X
    (encodePair (pairSnd z) (pairFst z)))).isEmpty

@[simp]
theorem listAllWithEnv_encodeList (p : List Bool → Bool) (env : List Bool) (L : List (List Bool)) :
    listAllWithEnv p (encodePair env (encodeList L)) =
      L.all (fun x => p (encodePair env x)) := by
  dsimp [listAllWithEnv, boundedLoopFn]
  have hle : (encodeList L).length ≤ (encodePair (encodeList L) env).length := by
    simp only [encodePair_length]; omega
  simp only [pairSnd_encodePair, pairFst_encodePair, Polynomial.eval_X]
  exact listAll_loop_encodeList p env L _ hle

theorem IsPolyTimeFn.listAllWithEnv {p : List Bool → Bool} (hp : IsPolyTimeFn (fun x => [p x])) :
    IsPolyTimeFn (fun z => [listAllWithEnv p z]) := by
  have hCond : IsPolyTimeFn (fun s => [listAllCond p s]) :=
    IsPolyTimeFn.boolAnd (IsPolyTimeFn.boolNot IsPolyTimeFn.fst.isEmpty)
      ((IsPolyTimeFn.snd.pair IsPolyTimeFn.fst.listHead).comp hp)
  have hStep : IsPolyTimeFn listAllStep :=
    IsPolyTimeFn.fst.listTail.pair IsPolyTimeFn.snd
  have hLoop : IsPolyTimeFn (boundedLoopFn (listAllCond p) listAllStep Polynomial.X) := by
    refine IsPolyTimeFn.boundedLoop hCond hStep Polynomial.X (3 * Polynomial.X + 1) ?_ ?_
    · intro s
      simpa [Polynomial.eval_X] using listAll_loop_term p s.length s (pairFst_length_le s)
    · intro s k _
      have hb := listAll_loop_len p k s
      have h1 := pairFst_length_le s
      have h2 := pairSnd_length_le s
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
        Polynomial.eval_X, Polynomial.eval_one]
      omega
  exact ((IsPolyTimeFn.snd.pair IsPolyTimeFn.fst).comp hLoop).comp IsPolyTimeFn.fst.isEmpty

/-- Universal quantification over an encoded list (`listAll p (encodeList L) = L.all p`). -/
noncomputable def listAll (p : List Bool → Bool) (z : List Bool) : Bool :=
  listAllWithEnv (fun q => p (pairSnd q)) (encodePair [] z)

@[simp]
theorem listAll_encodeList (p : List Bool → Bool) (L : List (List Bool)) :
    listAll p (encodeList L) = L.all p := by
  simp [listAll]

theorem IsPolyTimeFn.listAll {p : List Bool → Bool} (hp : IsPolyTimeFn (fun x => [p x])) :
    IsPolyTimeFn (fun z => [listAll p z]) :=
  ((IsPolyTimeFn.const []).pair IsPolyTimeFn.id).comp
    (IsPolyTimeFn.listAllWithEnv (IsPolyTimeFn.snd.comp hp))

/-- Existential quantification over an encoded list with environment `env`. -/
noncomputable def listAnyWithEnv (p : List Bool → Bool) (z : List Bool) : Bool :=
  !(listAllWithEnv (fun q => !(p q)) z)

@[simp]
theorem listAnyWithEnv_encodeList (p : List Bool → Bool) (env : List Bool) (L : List (List Bool)) :
    listAnyWithEnv p (encodePair env (encodeList L)) =
      L.any (fun x => p (encodePair env x)) := by
  simp [listAnyWithEnv, List.any_eq_not_all_not]

theorem IsPolyTimeFn.listAnyWithEnv {p : List Bool → Bool} (hp : IsPolyTimeFn (fun x => [p x])) :
    IsPolyTimeFn (fun z => [listAnyWithEnv p z]) :=
  IsPolyTimeFn.boolNot (IsPolyTimeFn.listAllWithEnv (IsPolyTimeFn.boolNot hp))

/-- Existential quantification over an encoded list (`listAny p (encodeList L) = L.any p`). -/
noncomputable def listAny (p : List Bool → Bool) (z : List Bool) : Bool :=
  listAnyWithEnv (fun q => p (pairSnd q)) (encodePair [] z)

@[simp]
theorem listAny_encodeList (p : List Bool → Bool) (L : List (List Bool)) :
    listAny p (encodeList L) = L.any p := by
  simp [listAny]

theorem IsPolyTimeFn.listAny {p : List Bool → Bool} (hp : IsPolyTimeFn (fun x => [p x])) :
    IsPolyTimeFn (fun z => [listAny p z]) :=
  ((IsPolyTimeFn.const []).pair IsPolyTimeFn.id).comp
    (IsPolyTimeFn.listAnyWithEnv (IsPolyTimeFn.snd.comp hp))

/-- Membership test on encoded lists: `listMem x Lbits`. -/
noncomputable def listMem (x Lbits : List Bool) : Bool :=
  listAnyWithEnv (fun q => pairFst q == pairSnd q) (encodePair x Lbits)

@[simp]
theorem listMem_encodeList (x : List Bool) (L : List (List Bool)) :
    listMem x (encodeList L) = decide (x ∈ L) := by
  simp [listMem, List.any_beq]

theorem isPolyTimeFn_listMem :
    IsPolyTimeFn (fun z => [listMem (pairFst z) (pairSnd z)]) := by
  have hEq : IsPolyTimeFn (fun q => [pairFst q == pairSnd q]) :=
    IsPolyTimeFn.fst.eq IsPolyTimeFn.snd
  exact (IsPolyTimeFn.fst.pair IsPolyTimeFn.snd).comp (IsPolyTimeFn.listAnyWithEnv hEq)

theorem IsPolyTimeFn.listMem {f g : List Bool → List Bool} (hf : IsPolyTimeFn f) (hg : IsPolyTimeFn g) :
    IsPolyTimeFn (fun x => [listMem (f x) (g x)]) := by
  simpa [Function.comp_def, pairFst_encodePair, pairSnd_encodePair] using
    (hf.pair hg).comp isPolyTimeFn_listMem

/-- Subset test on encoded lists: `listSubset z₁ z₂`. -/
noncomputable def listSubset (z₁ z₂ : List Bool) : Bool :=
  listAllWithEnv (fun q => listMem (pairSnd q) (pairFst q)) (encodePair z₂ z₁)

@[simp]
theorem listSubset_encodeList (L₁ L₂ : List (List Bool)) :
    listSubset (encodeList L₁) (encodeList L₂) = decide (L₁ ⊆ L₂) := by
  simp only [listSubset, listAllWithEnv_encodeList, pairFst_encodePair, pairSnd_encodePair,
    listMem_encodeList]
  apply Bool.eq_iff_iff.mpr
  simp [List.all_eq_true, List.subset_def]

theorem isPolyTimeFn_listSubset :
    IsPolyTimeFn (fun z => [listSubset (pairFst z) (pairSnd z)]) := by
  have hMem : IsPolyTimeFn (fun q => [listMem (pairSnd q) (pairFst q)]) :=
    IsPolyTimeFn.snd.listMem IsPolyTimeFn.fst
  exact (IsPolyTimeFn.snd.pair IsPolyTimeFn.fst).comp (IsPolyTimeFn.listAllWithEnv hMem)

theorem IsPolyTimeFn.listSubset {f g : List Bool → List Bool} (hf : IsPolyTimeFn f) (hg : IsPolyTimeFn g) :
    IsPolyTimeFn (fun x => [listSubset (f x) (g x)]) := by
  simpa [Function.comp_def, pairFst_encodePair, pairSnd_encodePair] using
    (hf.pair hg).comp isPolyTimeFn_listSubset

noncomputable def nodupCond (s : List Bool) : Bool :=
  !s.isEmpty && !listMem (listHead s) (listTail s)

def nodupStep (s : List Bool) : List Bool :=
  listTail s

private theorem nodup_loop_term :
    ∀ (k : ℕ) (s : List Bool), s.length ≤ k →
      nodupCond (boundedLoopAux nodupCond nodupStep k s) = false
  | k, s, hk => by
    by_cases hc : nodupCond s = true
    · have hne : s ≠ [] := by intro h0; subst h0; simp [nodupCond] at hc
      rcases Nat.exists_eq_succ_of_ne_zero (by
        have := List.length_pos_of_ne_nil hne; omega : k ≠ 0) with ⟨k', rfl⟩
      rw [boundedLoopAux, hc]
      simp only [↓reduceIte]
      apply nodup_loop_term k' (nodupStep s)
      have hlt := listTail_length_lt hne
      dsimp [nodupStep]
      omega
    · have hcf := Bool.eq_false_iff.mpr hc
      rw [boundedLoopAux_of_false hcf]
      exact hcf

private theorem nodup_loop_len :
    ∀ (k : ℕ) (s : List Bool),
      (boundedLoopAux nodupCond nodupStep k s).length ≤ s.length
  | 0, s => by simp [boundedLoopAux]
  | k + 1, s => by
    by_cases hc : nodupCond s = true
    · have hne : s ≠ [] := by intro h0; subst h0; simp [nodupCond] at hc
      rw [boundedLoopAux, hc]
      simp only [↓reduceIte]
      have ih := nodup_loop_len k (nodupStep s)
      have hlt := listTail_length_lt hne
      dsimp [nodupStep] at ih ⊢
      omega
    · simp [boundedLoopAux, Bool.eq_false_iff.mpr hc]

private theorem nodup_loop_encodeList (L : List (List Bool)) :
    ∀ (k : ℕ), (encodeList L).length ≤ k →
      (boundedLoopAux nodupCond nodupStep k (encodeList L)).isEmpty = decide L.Nodup := by
  induction L with
  | nil =>
    intro k _
    rw [encodeList_nil, boundedLoopAux_of_false (by simp [nodupCond])]
    simp
  | cons x xs ih =>
    intro k hk
    rcases Nat.exists_eq_succ_of_ne_zero (by simp at hk; omega : k ≠ 0) with ⟨k', rfl⟩
    by_cases hmem : x ∈ xs
    · have hcf : nodupCond (encodeList (x :: xs)) = false := by
        simp [nodupCond, listHead, listTail, hmem]
      rw [boundedLoopAux_of_false hcf]
      simp [List.nodup_cons, hmem]
    · have hct : nodupCond (encodeList (x :: xs)) = true := by
        simp [nodupCond, listHead, listTail, hmem]
      rw [boundedLoopAux, hct]
      simp only [↓reduceIte, nodupStep, listTail_encodeList_cons]
      have hk' : (encodeList xs).length ≤ k' := by
        simp only [encodeList_cons, List.length_cons, encodePair_length] at hk
        omega
      rw [ih k' hk']
      simp [List.nodup_cons, hmem]

/-- Duplicate-freeness test on an encoded list (`listNodup (encodeList L) = decide L.Nodup`). -/
noncomputable def listNodup (z : List Bool) : Bool :=
  (boundedLoopFn nodupCond nodupStep Polynomial.X z).isEmpty

@[simp]
theorem listNodup_encodeList (L : List (List Bool)) :
    listNodup (encodeList L) = decide L.Nodup := by
  dsimp [listNodup, boundedLoopFn]
  simp only [Polynomial.eval_X]
  exact nodup_loop_encodeList L (encodeList L).length le_rfl

theorem isPolyTimeFn_listNodup :
    IsPolyTimeFn (fun z => [listNodup z]) := by
  have hCond : IsPolyTimeFn (fun s => [nodupCond s]) :=
    IsPolyTimeFn.boolAnd (IsPolyTimeFn.boolNot IsPolyTimeFn.id.isEmpty)
      (IsPolyTimeFn.boolNot (IsPolyTimeFn.id.listHead.listMem IsPolyTimeFn.id.listTail))
  have hStep : IsPolyTimeFn nodupStep := IsPolyTimeFn.id.listTail
  have hLoop : IsPolyTimeFn (boundedLoopFn nodupCond nodupStep Polynomial.X) :=
    IsPolyTimeFn.boundedLoop hCond hStep Polynomial.X Polynomial.X
      (fun s => by simpa [Polynomial.eval_X] using nodup_loop_term s.length s le_rfl)
      (fun s k _ => by simpa [Polynomial.eval_X] using nodup_loop_len k s)
  exact hLoop.isEmpty

theorem IsPolyTimeFn.listNodup {f : List Bool → List Bool} (hf : IsPolyTimeFn f) :
    IsPolyTimeFn (fun x => [listNodup (f x)]) :=
  hf.comp isPolyTimeFn_listNodup

/-! ### `listDedup`, `listFlatten`, `listFlatMapWithEnv`, `listLength` -/

noncomputable def dedupRevStep (s : List Bool) : List Bool :=
  let cur := pairFst s
  let acc := pairSnd s
  let h := listHead cur
  let acc' := if listMem h acc then acc else listCons h acc
  encodePair (listTail cur) acc'

private theorem dedupRev_loop_term :
    ∀ (k : ℕ) (s : List Bool), (pairFst s).length ≤ k →
      listRevCond (boundedLoopAux listRevCond dedupRevStep k s) = false
  | k, s, hk => by
    by_cases hc : listRevCond s = true
    · have hne : pairFst s ≠ [] := by intro h0; simp [listRevCond, h0] at hc
      rcases Nat.exists_eq_succ_of_ne_zero (by
        have := List.length_pos_of_ne_nil hne; omega : k ≠ 0) with ⟨k', rfl⟩
      rw [boundedLoopAux, hc]
      simp only [↓reduceIte]
      apply dedupRev_loop_term k' (dedupRevStep s)
      simp only [dedupRevStep, pairFst_encodePair]
      have hlt := listTail_length_lt hne
      omega
    · have hcf := Bool.eq_false_iff.mpr hc
      rw [boundedLoopAux_of_false hcf]
      exact hcf

private theorem dedupRev_loop_len :
    ∀ (k : ℕ) (s : List Bool),
      (boundedLoopAux listRevCond dedupRevStep k s).length ≤
        max s.length (2 * ((pairFst s).length + (pairSnd s).length) + 5)
  | 0, s => by simp [boundedLoopAux]
  | k + 1, s => by
    by_cases hc : listRevCond s = true
    · have hne : pairFst s ≠ [] := by intro h0; simp [listRevCond, h0] at hc
      rw [boundedLoopAux, hc]
      simp only [↓reduceIte]
      have hspec := listRev_step_spec (pairFst s) (pairSnd s) hne
      by_cases hmem : listMem (listHead (pairFst s)) (pairSnd s) = true
      · have hs1 : dedupRevStep s = encodePair (listTail (pairFst s)) (pairSnd s) := by
          simp [dedupRevStep, hmem]
        have hlt := listTail_length_lt hne
        have hcur : (pairFst (dedupRevStep s)).length ≤ (pairFst s).length := by
          rw [hs1, pairFst_encodePair]; exact hlt.le
        have hsnd : (pairSnd (dedupRevStep s)).length = (pairSnd s).length := by
          rw [hs1, pairSnd_encodePair]
        have ih := dedupRev_loop_len k (dedupRevStep s)
        have hs1_len : (dedupRevStep s).length ≤ 2 * ((pairFst s).length + (pairSnd s).length) + 5 := by
          rw [hs1, encodePair_length]; omega
        rw [hsnd] at ih
        omega
      · have hmemf : listMem (listHead (pairFst s)) (pairSnd s) = false := Bool.eq_false_iff.mpr hmem
        have hs1 : dedupRevStep s = listRevStep s := by simp [dedupRevStep, listRevStep, hmemf]
        rw [hs1]
        cases hp : decodePair (pairFst s).tail with
        | none =>
          obtain ⟨htail, hhead, _⟩ := hspec.1 hp
          have hs1' : listRevStep s = encodePair [] (listCons [] (pairSnd s)) := by
            simp [listRevStep, htail, hhead]
          have hterm : listRevCond (listRevStep s) = false := by simp [listRevCond, hs1']
          rw [boundedLoopAux_of_false hterm, hs1', encodePair_length]
          simp only [listCons, List.length_cons, encodePair_length, List.length_nil,
            Nat.mul_zero, zero_add]
          omega
        | some p =>
          have hsum := hspec.2 p.1 p.2 hp
          have ih := dedupRev_loop_len k (listRevStep s)
          have hs1_len : (listRevStep s).length ≤ 2 * ((pairFst s).length + (pairSnd s).length) + 5 := by
            simp only [listRevStep, encodePair_length] at hsum ⊢; omega
          have hs1_sum : (pairFst (listRevStep s)).length + (pairSnd (listRevStep s)).length ≤
              (pairFst s).length + (pairSnd s).length := by
            simp only [listRevStep, pairFst_encodePair, pairSnd_encodePair]; exact hsum
          omega
    · simp [boundedLoopAux, Bool.eq_false_iff.mpr hc]

def listDedupAux : List (List Bool) → List (List Bool) → List (List Bool)
  | [], acc => acc
  | x :: xs, acc => listDedupAux xs (if x ∈ acc then acc else x :: acc)

private theorem listDedupAux_nodup (L acc : List (List Bool)) (hacc : acc.Nodup) :
    (listDedupAux L acc).Nodup := by
  induction L generalizing acc with
  | nil => exact hacc
  | cons x xs ih =>
    dsimp [listDedupAux]
    split_ifs with h
    · exact ih acc hacc
    · exact ih (x :: acc) (List.nodup_cons.mpr ⟨h, hacc⟩)

private theorem mem_listDedupAux (L acc : List (List Bool)) (y : List Bool) :
    y ∈ listDedupAux L acc ↔ y ∈ L ∨ y ∈ acc := by
  induction L generalizing acc with
  | nil => simp [listDedupAux]
  | cons x xs ih =>
    dsimp [listDedupAux]
    split_ifs with h
    · rw [ih]; simp only [List.mem_cons]; constructor
      · rintro (h1 | h2)
        · left; right; exact h1
        · right; exact h2
      · rintro ((rfl | h1) | h2)
        · right; exact h
        · left; exact h1
        · right; exact h2
    · rw [ih]; simp only [List.mem_cons]; tauto

private theorem dedupRev_loop_encodeList (L₁ L₂ : List (List Bool)) :
    ∀ (k : ℕ), (encodeList L₁).length ≤ k →
      pairSnd (boundedLoopAux listRevCond dedupRevStep k (encodePair (encodeList L₁) (encodeList L₂))) =
        encodeList (listDedupAux L₁ L₂) := by
  induction L₁ generalizing L₂ with
  | nil =>
    intro k _
    rw [encodeList_nil, boundedLoopAux_of_false (by simp [listRevCond])]
    simp [listDedupAux]
  | cons x xs ih =>
    intro k hk
    rcases Nat.exists_eq_succ_of_ne_zero (by simp at hk; omega : k ≠ 0) with ⟨k', rfl⟩
    have hc : listRevCond (encodePair (encodeList (x :: xs)) (encodeList L₂)) = true := by
      simp [listRevCond]
    rw [boundedLoopAux, hc]
    simp only [↓reduceIte, dedupRevStep, pairFst_encodePair,
      pairSnd_encodePair, listTail_encodeList_cons, listHead_encodeList_cons, listMem_encodeList]
    have hk' : (encodeList xs).length ≤ k' := by
      simp only [encodeList_cons, List.length_cons, encodePair_length] at hk; omega
    dsimp [listDedupAux]
    by_cases hmem : x ∈ L₂
    · simp only [decide_eq_true_eq, hmem, ↓reduceIte]
      exact ih L₂ k' hk'
    · simp only [decide_eq_true_eq, hmem, ↓reduceIte]
      exact ih (x :: L₂) k' hk'

/-- Deduplicate an encoded list while preserving membership (`listDedup (encodeList L)`). -/
noncomputable def listDedup (z : List Bool) : List Bool :=
  listReverse (pairSnd (boundedLoopFn listRevCond dedupRevStep Polynomial.X (encodePair z [])))

theorem listDedup_encodeList_eq (L : List (List Bool)) :
    listDedup (encodeList L) = encodeList (listDedupAux L []).reverse := by
  dsimp [listDedup, boundedLoopFn]
  have hle : (encodeList L).length ≤ (encodePair (encodeList L) []).length := by
    simp only [encodePair_length, List.length_nil]; omega
  simp only [Polynomial.eval_X]
  have hr := dedupRev_loop_encodeList L [] _ hle
  simp only [encodeList_nil] at hr
  rw [hr, listReverse_encodeList]

theorem listDedup_nodup (L : List (List Bool)) :
    (listDedupAux L []).reverse.Nodup :=
  List.nodup_reverse.mpr (listDedupAux_nodup L [] List.nodup_nil)

@[simp]
theorem mem_listDedup_list (L : List (List Bool)) (y : List Bool) :
    y ∈ (listDedupAux L []).reverse ↔ y ∈ L := by
  rw [List.mem_reverse, mem_listDedupAux]
  simp

theorem listDedup_encodeList_length (L : List (List Bool)) :
    (listDedupAux L []).reverse.length = L.toFinset.card := by
  rw [← List.toFinset_card_of_nodup (listDedup_nodup L)]
  congr 1
  ext w
  simp only [List.mem_toFinset, mem_listDedup_list]

theorem listDedup_encodeList_spec (L : List (List Bool)) :
    ∃ L' : List (List Bool),
      decodeList (listDedup (encodeList L)) = some L' ∧
      L'.Nodup ∧
      (∀ w, w ∈ L' ↔ w ∈ L) ∧
      L'.length = L.toFinset.card :=
  ⟨(listDedupAux L []).reverse,
    by rw [listDedup_encodeList_eq, decodeList_encodeList],
    listDedup_nodup L,
    mem_listDedup_list L,
    listDedup_encodeList_length L⟩

theorem isPolyTimeFn_listDedup : IsPolyTimeFn listDedup := by
  have hCond : IsPolyTimeFn (fun s => [listRevCond s]) :=
    IsPolyTimeFn.boolNot IsPolyTimeFn.fst.isEmpty
  have hStep : IsPolyTimeFn dedupRevStep := by
    have hh := IsPolyTimeFn.fst.listHead
    have hMem : IsPolyTimeFn (fun s => [listMem (listHead (pairFst s)) (pairSnd s)]) :=
      hh.listMem IsPolyTimeFn.snd
    have hacc' := IsPolyTimeFn.ite hMem IsPolyTimeFn.snd (hh.listCons IsPolyTimeFn.snd)
    exact IsPolyTimeFn.fst.listTail.pair hacc'
  have hLoop : IsPolyTimeFn (boundedLoopFn listRevCond dedupRevStep Polynomial.X) := by
    refine IsPolyTimeFn.boundedLoop hCond hStep Polynomial.X (4 * Polynomial.X + 5) ?_ ?_
    · intro s
      simpa [Polynomial.eval_X] using dedupRev_loop_term s.length s (pairFst_length_le s)
    · intro s k _
      have hb := dedupRev_loop_len k s
      have h1 := pairFst_length_le s
      have h2 := pairSnd_length_le s
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
      omega
  exact ((IsPolyTimeFn.id.pair (IsPolyTimeFn.const [])).comp hLoop).comp
    IsPolyTimeFn.snd |>.listReverse

theorem IsPolyTimeFn.listDedup {f : List Bool → List Bool} (hf : IsPolyTimeFn f) :
    IsPolyTimeFn (fun x => listDedup (f x)) :=
  hf.comp isPolyTimeFn_listDedup

def flattenRevStep (s : List Bool) : List Bool :=
  let cur := pairFst s
  let acc := pairSnd s
  encodePair (listTail cur) (listHead cur ++ acc)

private theorem flattenRev_loop_term :
    ∀ (k : ℕ) (s : List Bool), (pairFst s).length ≤ k →
      listRevCond (boundedLoopAux listRevCond flattenRevStep k s) = false
  | k, s, hk => by
    by_cases hc : listRevCond s = true
    · have hne : pairFst s ≠ [] := by intro h0; simp [listRevCond, h0] at hc
      rcases Nat.exists_eq_succ_of_ne_zero (by
        have := List.length_pos_of_ne_nil hne; omega : k ≠ 0) with ⟨k', rfl⟩
      rw [boundedLoopAux, hc]
      simp only [↓reduceIte]
      apply flattenRev_loop_term k' (flattenRevStep s)
      simp only [flattenRevStep, pairFst_encodePair]
      have hlt := listTail_length_lt hne
      omega
    · have hcf := Bool.eq_false_iff.mpr hc
      rw [boundedLoopAux_of_false hcf]
      exact hcf

private theorem flattenRev_loop_len :
    ∀ (k : ℕ) (s : List Bool),
      (boundedLoopAux listRevCond flattenRevStep k s).length ≤
        max s.length (2 * ((pairFst s).length + (pairSnd s).length) + 1)
  | 0, s => by simp [boundedLoopAux]
  | k + 1, s => by
    by_cases hc : listRevCond s = true
    · have hne : pairFst s ≠ [] := by intro h0; simp [listRevCond, h0] at hc
      rw [boundedLoopAux, hc]
      simp only [↓reduceIte]
      have hsum : (listTail (pairFst s)).length + (listHead (pairFst s) ++ pairSnd s).length ≤
          (pairFst s).length + (pairSnd s).length := by
        cases hcur : pairFst s with
        | nil => exact absurd hcur hne
        | cons b rest =>
          simp only [listTail, listHead, List.tail_cons, List.length_append, List.length_cons]
          cases hp : decodePair rest with
          | none => simp [pairFst, pairSnd, hp]
          | some p =>
            have hlen : 2 * p.1.length + 1 + p.2.length ≤ rest.length := by
              have := decodePair_eq_some hp; rw [this, encodePair_length]
            simp [pairFst, pairSnd, hp]; omega
      let s₁ := flattenRevStep s
      have ih := flattenRev_loop_len k s₁
      have hs1_len : s₁.length ≤ 2 * ((pairFst s).length + (pairSnd s).length) + 1 := by
        dsimp [s₁, flattenRevStep]; rw [encodePair_length]; omega
      have hs1_sum : (pairFst s₁).length + (pairSnd s₁).length ≤
          (pairFst s).length + (pairSnd s).length := by
        dsimp [s₁, flattenRevStep]; simp only [pairFst_encodePair, pairSnd_encodePair]; exact hsum
      change (boundedLoopAux listRevCond flattenRevStep k s₁).length ≤ _
      omega
    · simp [boundedLoopAux, Bool.eq_false_iff.mpr hc]

private theorem flattenRev_loop_encodeList (L₁ : List (List Bool)) (acc : List Bool) :
    ∀ (k : ℕ), (encodeList L₁).length ≤ k →
      pairSnd (boundedLoopAux listRevCond flattenRevStep k (encodePair (encodeList L₁) acc)) =
        L₁.reverse.flatten ++ acc := by
  induction L₁ generalizing acc with
  | nil =>
    intro k _
    rw [encodeList_nil, boundedLoopAux_of_false (by simp [listRevCond])]
    simp
  | cons x xs ih =>
    intro k hk
    rcases Nat.exists_eq_succ_of_ne_zero (by simp at hk; omega : k ≠ 0) with ⟨k', rfl⟩
    have hc : listRevCond (encodePair (encodeList (x :: xs)) acc) = true := by
      simp [listRevCond]
    rw [boundedLoopAux, hc]
    simp only [↓reduceIte, flattenRevStep, pairFst_encodePair,
      pairSnd_encodePair, listTail_encodeList_cons, listHead_encodeList_cons]
    have hk' : (encodeList xs).length ≤ k' := by
      simp only [encodeList_cons, List.length_cons, encodePair_length] at hk; omega
    rw [ih (x ++ acc) k' hk']
    simp [List.append_assoc]

/-- Flatten an encoded list of encoded lists (`listFlatten (encodeList (LL.map encodeList)) = encodeList LL.flatten`). -/
noncomputable def listFlatten (z : List Bool) : List Bool :=
  pairSnd (boundedLoopFn listRevCond flattenRevStep Polynomial.X (encodePair (listReverse z) []))

@[simp]
theorem listFlatten_encodeList (LL : List (List (List Bool))) :
    listFlatten (encodeList (LL.map encodeList)) = encodeList LL.flatten := by
  dsimp [listFlatten, boundedLoopFn]
  rw [listReverse_encodeList, ← List.map_reverse]
  have hle : (encodeList (LL.reverse.map encodeList)).length ≤
      (encodePair (encodeList (LL.reverse.map encodeList)) []).length := by
    simp only [encodePair_length, List.length_nil]; omega
  simp only [Polynomial.eval_X]
  rw [flattenRev_loop_encodeList (LL.reverse.map encodeList) [] _ hle]
  simp only [List.map_reverse, List.reverse_reverse, List.append_nil]
  clear hle
  induction LL with
  | nil => simp
  | cons L Ls ih => simp [encodeList_append, ih]

theorem isPolyTimeFn_listFlatten : IsPolyTimeFn listFlatten := by
  have hCond : IsPolyTimeFn (fun s => [listRevCond s]) :=
    IsPolyTimeFn.boolNot IsPolyTimeFn.fst.isEmpty
  have hStep : IsPolyTimeFn flattenRevStep :=
    IsPolyTimeFn.fst.listTail.pair (IsPolyTimeFn.fst.listHead.append IsPolyTimeFn.snd)
  have hLoop : IsPolyTimeFn (boundedLoopFn listRevCond flattenRevStep Polynomial.X) := by
    refine IsPolyTimeFn.boundedLoop hCond hStep Polynomial.X (4 * Polynomial.X + 1) ?_ ?_
    · intro s
      simpa [Polynomial.eval_X] using flattenRev_loop_term s.length s (pairFst_length_le s)
    · intro s k _
      have hb := flattenRev_loop_len k s
      have h1 := pairFst_length_le s
      have h2 := pairSnd_length_le s
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
        Polynomial.eval_X, Polynomial.eval_one]
      omega
  exact ((IsPolyTimeFn.id.listReverse.pair (IsPolyTimeFn.const [])).comp hLoop).comp IsPolyTimeFn.snd

theorem IsPolyTimeFn.listFlatten {f : List Bool → List Bool} (hf : IsPolyTimeFn f) :
    IsPolyTimeFn (fun x => listFlatten (f x)) :=
  hf.comp isPolyTimeFn_listFlatten

/-- `flatMap` over an encoded list with environment `env`, given `encodePair env (encodeList L)`
where `f` returns an `encodeList`. -/
noncomputable def listFlatMapWithEnv (f : List Bool → List Bool) (z : List Bool) : List Bool :=
  listFlatten (listMapWithEnv f z)

@[simp]
theorem listFlatMapWithEnv_encodeList (f : List Bool → List (List Bool)) (env : List Bool)
    (L : List (List Bool)) :
    listFlatMapWithEnv (fun q => encodeList (f q)) (encodePair env (encodeList L)) =
      encodeList (L.flatMap (fun x => f (encodePair env x))) := by
  simp only [listFlatMapWithEnv, listMapWithEnv_encodeList]
  have hm : List.map (fun x => encodeList (f (encodePair env x))) L =
      List.map encodeList (List.map (fun x => f (encodePair env x)) L) := by
    simp [List.map_map, Function.comp_def]
  rw [hm, listFlatten_encodeList]
  rfl

theorem IsPolyTimeFn.listFlatMapWithEnv {f : List Bool → List Bool} (hf : IsPolyTimeFn f) :
    IsPolyTimeFn (listFlatMapWithEnv f) :=
  (IsPolyTimeFn.listMapWithEnv hf).listFlatten

/-- `flatMap` over an encoded list where `f` returns an `encodeList`. -/
noncomputable def listFlatMap (f : List Bool → List Bool) (z : List Bool) : List Bool :=
  listFlatten (listMap f z)

@[simp]
theorem listFlatMap_encodeList (f : List Bool → List (List Bool)) (L : List (List Bool)) :
    listFlatMap (fun x => encodeList (f x)) (encodeList L) = encodeList (L.flatMap f) := by
  simp only [listFlatMap, listMap_encodeList]
  have hm : List.map (fun x => encodeList (f x)) L = List.map encodeList (List.map f L) := by
    simp [List.map_map, Function.comp_def]
  rw [hm, listFlatten_encodeList]
  rfl

theorem IsPolyTimeFn.listFlatMap {f : List Bool → List Bool} (hf : IsPolyTimeFn f) :
    IsPolyTimeFn (listFlatMap f) :=
  hf.listMap.listFlatten

/-! ### `listLength` (unary & binary), `listGetNat`, `listEnum`, `natRange`, and `ℕ` helpers -/

def lenStep (s : List Bool) : List Bool :=
  encodePair (listTail (pairFst s)) (true :: pairSnd s)

private theorem len_loop_term :
    ∀ (k : ℕ) (s : List Bool), (pairFst s).length ≤ k →
      listRevCond (boundedLoopAux listRevCond lenStep k s) = false
  | k, s, hk => by
    by_cases hc : listRevCond s = true
    · have hne : pairFst s ≠ [] := by intro h0; simp [listRevCond, h0] at hc
      rcases Nat.exists_eq_succ_of_ne_zero (by
        have := List.length_pos_of_ne_nil hne; omega : k ≠ 0) with ⟨k', rfl⟩
      rw [boundedLoopAux, hc]
      simp only [↓reduceIte]
      apply len_loop_term k' (lenStep s)
      simp only [lenStep, pairFst_encodePair]
      have hlt := listTail_length_lt hne
      omega
    · have hcf := Bool.eq_false_iff.mpr hc
      rw [boundedLoopAux_of_false hcf]
      exact hcf

private theorem len_loop_len :
    ∀ (k : ℕ) (s : List Bool),
      (boundedLoopAux listRevCond lenStep k s).length ≤
        max s.length (2 * ((pairFst s).length + (pairSnd s).length) + 1)
  | 0, s => by simp [boundedLoopAux]
  | k + 1, s => by
    by_cases hc : listRevCond s = true
    · have hne : pairFst s ≠ [] := by intro h0; simp [listRevCond, h0] at hc
      rw [boundedLoopAux, hc]
      simp only [↓reduceIte]
      have hlt := listTail_length_lt hne
      have hsum : (listTail (pairFst s)).length + (true :: pairSnd s).length ≤
          (pairFst s).length + (pairSnd s).length := by
        simp only [List.length_cons]; omega
      let s₁ := lenStep s
      have ih := len_loop_len k s₁
      have hs1_len : s₁.length ≤ 2 * ((pairFst s).length + (pairSnd s).length) + 1 := by
        dsimp [s₁, lenStep]; rw [encodePair_length]; omega
      have hs1_sum : (pairFst s₁).length + (pairSnd s₁).length ≤
          (pairFst s).length + (pairSnd s).length := by
        dsimp [s₁, lenStep]; simp only [pairFst_encodePair, pairSnd_encodePair]; exact hsum
      change (boundedLoopAux listRevCond lenStep k s₁).length ≤ _
      omega
    · simp [boundedLoopAux, Bool.eq_false_iff.mpr hc]

private theorem len_loop_encodeList (L : List (List Bool)) (m : ℕ) :
    ∀ (k : ℕ), (encodeList L).length ≤ k →
      pairSnd (boundedLoopAux listRevCond lenStep k
        (encodePair (encodeList L) (List.replicate m true))) =
        List.replicate (L.length + m) true := by
  induction L generalizing m with
  | nil =>
    intro k _
    rw [encodeList_nil, boundedLoopAux_of_false (by simp [listRevCond])]
    simp
  | cons x xs ih =>
    intro k hk
    rcases Nat.exists_eq_succ_of_ne_zero (by simp at hk; omega : k ≠ 0) with ⟨k', rfl⟩
    have hc : listRevCond (encodePair (encodeList (x :: xs)) (List.replicate m true)) = true := by
      simp [listRevCond]
    rw [boundedLoopAux, hc]
    simp only [↓reduceIte, lenStep, pairFst_encodePair,
      pairSnd_encodePair, listTail_encodeList_cons]
    have hk' : (encodeList xs).length ≤ k' := by
      simp only [encodeList_cons, List.length_cons, encodePair_length] at hk; omega
    have hm : true :: List.replicate m true = List.replicate (m + 1) true := by
      rw [List.replicate_succ]
    rw [hm, ih (m + 1) k' hk']
    congr 1; simp only [List.length_cons]; omega

/-- Unary length of an encoded list (`listLengthUnary (encodeList L) = List.replicate L.length true`). -/
noncomputable def listLengthUnary (z : List Bool) : List Bool :=
  pairSnd (boundedLoopFn listRevCond lenStep Polynomial.X (encodePair z []))

@[simp]
theorem listLengthUnary_encodeList (L : List (List Bool)) :
    listLengthUnary (encodeList L) = List.replicate L.length true := by
  dsimp [listLengthUnary, boundedLoopFn]
  have hle : (encodeList L).length ≤ (encodePair (encodeList L) []).length := by
    simp only [encodePair_length, List.length_nil]; omega
  simp only [Polynomial.eval_X]
  simpa using len_loop_encodeList L 0 _ hle

@[simp]
theorem listLengthUnary_listDedup_encodeList (L : List (List Bool)) :
    listLengthUnary (listDedup (encodeList L)) = List.replicate L.toFinset.card true := by
  rw [listDedup_encodeList_eq, listLengthUnary_encodeList, listDedup_encodeList_length]

theorem isPolyTimeFn_listLengthUnary : IsPolyTimeFn listLengthUnary := by
  have hCond : IsPolyTimeFn (fun s => [listRevCond s]) :=
    IsPolyTimeFn.boolNot IsPolyTimeFn.fst.isEmpty
  have hStep : IsPolyTimeFn lenStep :=
    IsPolyTimeFn.fst.listTail.pair (IsPolyTimeFn.snd.cons true)
  have hLoop : IsPolyTimeFn (boundedLoopFn listRevCond lenStep Polynomial.X) := by
    refine IsPolyTimeFn.boundedLoop hCond hStep Polynomial.X (4 * Polynomial.X + 1) ?_ ?_
    · intro s
      simpa [Polynomial.eval_X] using len_loop_term s.length s (pairFst_length_le s)
    · intro s k _
      have hb := len_loop_len k s
      have h1 := pairFst_length_le s
      have h2 := pairSnd_length_le s
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
        Polynomial.eval_X, Polynomial.eval_one]
      omega
  exact ((IsPolyTimeFn.id.pair (IsPolyTimeFn.const [])).comp hLoop).comp IsPolyTimeFn.snd

theorem IsPolyTimeFn.listLengthUnary {f : List Bool → List Bool} (hf : IsPolyTimeFn f) :
    IsPolyTimeFn (fun x => listLengthUnary (f x)) :=
  hf.comp isPolyTimeFn_listLengthUnary

def unaryToNatStep (s : List Bool) : List Bool :=
  encodePair (pairFst s).tail (natToBits (bitsToNat (pairSnd s) + 1))

private theorem unaryToNat_loop_term :
    ∀ (k : ℕ) (s : List Bool), (pairFst s).length ≤ k →
      listRevCond (boundedLoopAux listRevCond unaryToNatStep k s) = false
  | k, s, hk => by
    by_cases hc : listRevCond s = true
    · have hne : pairFst s ≠ [] := by intro h0; simp [listRevCond, h0] at hc
      rcases Nat.exists_eq_succ_of_ne_zero (by
        have := List.length_pos_of_ne_nil hne; omega : k ≠ 0) with ⟨k', rfl⟩
      rw [boundedLoopAux, hc]
      simp only [↓reduceIte]
      apply unaryToNat_loop_term k' (unaryToNatStep s)
      simp only [unaryToNatStep, pairFst_encodePair, List.length_tail]
      have := List.length_pos_of_ne_nil hne; omega
    · have hcf := Bool.eq_false_iff.mpr hc
      rw [boundedLoopAux_of_false hcf]
      exact hcf

private theorem natToBits_add_one_length_le (b : List Bool) :
    (natToBits (bitsToNat b + 1)).length ≤ b.length + 1 := by
  apply natToBits_length_le
  have hb := bitsToNat_lt_two_pow b
  rw [pow_succ']
  have h1 : 1 ≤ 2 ^ b.length := Nat.one_le_pow _ 2 (by omega)
  omega

theorem unaryToNat_loop_len :
    ∀ (k : ℕ) (s : List Bool),
      (boundedLoopAux listRevCond unaryToNatStep k s).length ≤
        max s.length (2 * (pairFst s).length + 1 + ((pairSnd s).length + k))
  | 0, s => by simp [boundedLoopAux]
  | k + 1, s => by
    by_cases hc : listRevCond s = true
    · have hne : pairFst s ≠ [] := by intro h0; simp [listRevCond, h0] at hc
      rw [boundedLoopAux, hc]
      simp only [↓reduceIte]
      let s₁ := unaryToNatStep s
      have ih := unaryToNat_loop_len k s₁
      have hcur : (pairFst s₁).length ≤ (pairFst s).length := by
        dsimp [s₁, unaryToNatStep]; simp only [pairFst_encodePair, List.length_tail]; omega
      have hsnd : (pairSnd s₁).length ≤ (pairSnd s).length + 1 := by
        dsimp [s₁, unaryToNatStep]; simp only [pairSnd_encodePair]
        exact natToBits_add_one_length_le (pairSnd s)
      have hs₁_len : s₁.length ≤ 2 * (pairFst s).length + 1 + ((pairSnd s).length + (k + 1)) := by
        dsimp [s₁, unaryToNatStep]; rw [encodePair_length]
        have := natToBits_add_one_length_le (pairSnd s)
        simp only [List.length_tail]; omega
      change (boundedLoopAux listRevCond unaryToNatStep k s₁).length ≤ _
      omega
    · simp [boundedLoopAux, Bool.eq_false_iff.mpr hc]

private theorem unaryToNat_loop_spec :
    ∀ (n m : ℕ) (k : ℕ), n ≤ k →
      pairSnd (boundedLoopAux listRevCond unaryToNatStep k
        (encodePair (List.replicate n true) (natToBits m))) = natToBits (m + n)
  | 0, m, k, _ => by
    rw [List.replicate_zero, boundedLoopAux_of_false (by simp [listRevCond])]
    simp
  | n + 1, m, k, hk => by
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0) with ⟨k', rfl⟩
    have hc : listRevCond (encodePair (List.replicate (n + 1) true) (natToBits m)) = true := by
      simp [listRevCond, List.replicate_succ]
    rw [boundedLoopAux, hc]
    simp only [↓reduceIte, unaryToNatStep, pairFst_encodePair,
      pairSnd_encodePair, List.replicate_succ, List.tail_cons, bitsToNat_natToBits]
    rw [unaryToNat_loop_spec n (m + 1) k' (by omega)]
    ring_nf

/-- Convert unary `u` (`List.replicate n true`) to `natToBits n`. -/
noncomputable def unaryToNat (u : List Bool) : List Bool :=
  pairSnd (boundedLoopFn listRevCond unaryToNatStep Polynomial.X (encodePair u []))

@[simp]
theorem unaryToNat_replicate (n : ℕ) :
    unaryToNat (List.replicate n true) = natToBits n := by
  dsimp [unaryToNat, boundedLoopFn]
  have hle : n ≤ (encodePair (List.replicate n true) []).length := by
    simp only [encodePair_length, List.length_replicate]; omega
  simp only [Polynomial.eval_X]
  have h := unaryToNat_loop_spec n 0 (encodePair (List.replicate n true) []).length hle
  simpa [natToBits] using h

theorem isPolyTimeFn_unaryToNat : IsPolyTimeFn unaryToNat := by
  have hCond : IsPolyTimeFn (fun s => [listRevCond s]) :=
    IsPolyTimeFn.boolNot IsPolyTimeFn.fst.isEmpty
  have hStep : IsPolyTimeFn unaryToNatStep := by
    have h1 := IsPolyTimeFn.snd.natAdd (IsPolyTimeFn.const [true])
    have h1' : IsPolyTimeFn (fun s => natToBits (bitsToNat (pairSnd s) + 1)) := by
      convert h1 using 3; simp [bitsToNat]
    exact IsPolyTimeFn.fst.tail.pair h1'
  have hLoop : IsPolyTimeFn (boundedLoopFn listRevCond unaryToNatStep Polynomial.X) := by
    refine IsPolyTimeFn.boundedLoop hCond hStep Polynomial.X (4 * Polynomial.X + 1) ?_ ?_
    · intro s
      simpa [Polynomial.eval_X] using unaryToNat_loop_term s.length s (pairFst_length_le s)
    · intro s k hk
      simp only [Polynomial.eval_X] at hk
      have hb := unaryToNat_loop_len k s
      have h1 := pairFst_length_le s
      have h2 := pairSnd_length_le s
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
        Polynomial.eval_X, Polynomial.eval_one]
      omega
  exact ((IsPolyTimeFn.id.pair (IsPolyTimeFn.const [])).comp hLoop).comp IsPolyTimeFn.snd

theorem IsPolyTimeFn.unaryToNat {f : List Bool → List Bool} (hf : IsPolyTimeFn f) :
    IsPolyTimeFn (fun x => unaryToNat (f x)) :=
  hf.comp isPolyTimeFn_unaryToNat

/-- Binary length of an encoded list (`listLength (encodeList L) = natToBits L.length`). -/
noncomputable def listLength (z : List Bool) : List Bool :=
  unaryToNat (listLengthUnary z)

@[simp]
theorem listLength_encodeList (L : List (List Bool)) :
    listLength (encodeList L) = natToBits L.length := by
  simp [listLength]

@[simp]
theorem listLength_listDedup_encodeList (L : List (List Bool)) :
    listLength (listDedup (encodeList L)) = natToBits L.toFinset.card := by
  rw [listDedup_encodeList_eq, listLength_encodeList, listDedup_encodeList_length]

theorem isPolyTimeFn_listLength : IsPolyTimeFn listLength :=
  isPolyTimeFn_listLengthUnary.unaryToNat

theorem IsPolyTimeFn.listLength {f : List Bool → List Bool} (hf : IsPolyTimeFn f) :
    IsPolyTimeFn (fun x => listLength (f x)) :=
  hf.comp isPolyTimeFn_listLength

/-- Check whether `u` is all `true` (`u = List.replicate u.length true`). -/
def isAllTrue (u : List Bool) : Bool :=
  u == List.replicate u.length true

theorem isAllTrue_iff (u : List Bool) :
    isAllTrue u = true ↔ u = List.replicate u.length true := by
  simp [isAllTrue]

theorem isPolyTimeFn_isAllTrue : IsPolyTimeFn (fun u => [isAllTrue u]) :=
  IsPolyTimeFn.id.eq isPolyTimeFn_unaryX

theorem IsPolyTimeFn.isAllTrue {f : List Bool → List Bool} (hf : IsPolyTimeFn f) :
    IsPolyTimeFn (fun x => [isAllTrue (f x)]) :=
  hf.comp isPolyTimeFn_isAllTrue

/-- Check whether a bit-list `u` is canonical (no trailing `false`), i.e., `natToBits (bitsToNat u) = u`. -/
def isCanonicalBits (u : List Bool) : Bool :=
  u.isEmpty || u.reverse.headD false

private theorem natToBits_nonempty_last {n : ℕ} (hn : 0 < n) :
    (natToBits n).reverse.headD false = true := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    cases n with
    | zero => omega
    | succ m =>
      rw [natToBits]
      by_cases hm : (m + 1) / 2 = 0
      · have hm0 : m = 0 := by omega
        subst hm0
        simp [natToBits]
      · have hlt : (m + 1) / 2 < m + 1 := by omega
        have ih' := ih ((m + 1) / 2) hlt (Nat.pos_of_ne_zero hm)
        rw [List.reverse_cons]
        have hne : (natToBits ((m + 1) / 2)).reverse ≠ [] := by
          intro h0
          have h0' : natToBits ((m + 1) / 2) = [] := by
            have := congrArg List.reverse h0; simpa using this
          have := congrArg bitsToNat h0'
          rw [bitsToNat_natToBits] at this
          simp [bitsToNat] at this
          omega
        cases hr : (natToBits ((m + 1) / 2)).reverse with
        | nil => exact absurd hr hne
        | cons b bs =>
          rw [hr] at ih'
          simpa using ih'

private theorem eq_natToBits_of_last_true :
    ∀ u : List Bool, (u = [] ∨ u.reverse.headD false = true) → natToBits (bitsToNat u) = u
  | [], _ => by simp [bitsToNat, natToBits]
  | b :: bs, h => by
    have hbs : bs = [] ∨ bs.reverse.headD false = true := by
      rcases h with h0 | h1
      · cases h0
      · rw [List.reverse_cons] at h1
        cases hr : bs.reverse with
        | nil =>
          left
          have := congrArg List.reverse hr
          simpa using this
        | cons c cs =>
          right
          rw [hr] at h1
          simpa using h1
    have ih := eq_natToBits_of_last_true bs hbs
    have hpos : 0 < bitsToNat (b :: bs) := by
      rcases hbs with rfl | hlast
      · rcases h with h0 | h1
        · cases h0
        · simp at h1
          subst h1
          simp [bitsToNat]
      · have hbs_ne : bs ≠ [] := by
          intro h0; subst h0; simp at hlast
        have hbs_pos : 0 < bitsToNat bs := by
          by_contra h0
          have h0' : bitsToNat bs = 0 := by omega
          rw [h0'] at ih
          simp [natToBits] at ih
          exact hbs_ne ih
        simp [bitsToNat]
        omega
    have hsucc : ∃ m, bitsToNat (b :: bs) = m + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
    rcases hsucc with ⟨m, hm⟩
    have hdiv : bitsToNat (b :: bs) / 2 = bitsToNat bs := by
      cases b
      · simp [bitsToNat]
      · simp [bitsToNat]; omega
    have hmod : bitsToNat (b :: bs) % 2 = if b then 1 else 0 := by
      cases b
      · simp [bitsToNat]
      · simp [bitsToNat]
    rw [hm, natToBits, ← hm, hdiv, ih, hmod]
    cases b <;> simp

theorem isCanonicalBits_iff (u : List Bool) :
    isCanonicalBits u = true ↔ natToBits (bitsToNat u) = u := by
  constructor
  · intro h
    simp only [isCanonicalBits, Bool.or_eq_true, List.isEmpty_iff] at h
    exact eq_natToBits_of_last_true u h
  · intro h
    rw [← h]
    cases hn : bitsToNat u with
    | zero => simp [isCanonicalBits, natToBits]
    | succ m =>
      simp only [isCanonicalBits, Bool.or_eq_true]
      right
      exact natToBits_nonempty_last (Nat.succ_pos m)

theorem isPolyTimeFn_isCanonicalBits : IsPolyTimeFn (fun u => [isCanonicalBits u]) :=
  IsPolyTimeFn.boolOr IsPolyTimeFn.id.isEmpty (IsPolyTimeFn.id.reverse.headD false)

theorem IsPolyTimeFn.isCanonicalBits {f : List Bool → List Bool} (hf : IsPolyTimeFn f) :
    IsPolyTimeFn (fun x => [isCanonicalBits (f x)]) :=
  hf.comp isPolyTimeFn_isCanonicalBits

/-! ### `natRange` (on unary `n`), `listGetNat`, and `listEnum` -/

def natRangeRevStep (s : List Bool) : List Bool :=
  let u := pairFst s
  let kBits := pairFst (pairSnd s)
  let revAcc := pairSnd (pairSnd s)
  encodePair u.tail (encodePair (natToBits (bitsToNat kBits + 1)) (listCons kBits revAcc))

private theorem natRangeRev_loop_term :
    ∀ (k : ℕ) (s : List Bool), (pairFst s).length ≤ k →
      listRevCond (boundedLoopAux listRevCond natRangeRevStep k s) = false
  | k, s, hk => by
    by_cases hc : listRevCond s = true
    · have hne : pairFst s ≠ [] := by intro h0; simp [listRevCond, h0] at hc
      rcases Nat.exists_eq_succ_of_ne_zero (by
        have := List.length_pos_of_ne_nil hne; omega : k ≠ 0) with ⟨k', rfl⟩
      rw [boundedLoopAux, hc]
      simp only [↓reduceIte]
      apply natRangeRev_loop_term k' (natRangeRevStep s)
      simp only [natRangeRevStep, pairFst_encodePair, List.length_tail]
      have := List.length_pos_of_ne_nil hne; omega
    · have hcf := Bool.eq_false_iff.mpr hc
      rw [boundedLoopAux_of_false hcf]
      exact hcf

private theorem natRangeRev_loop_len :
    ∀ (k : ℕ) (s : List Bool),
      (boundedLoopAux listRevCond natRangeRevStep k s).length ≤
        max s.length (2 * (pairFst s).length + 1 +
          (2 * ((pairFst (pairSnd s)).length + k) + 1 +
            ((pairSnd (pairSnd s)).length + k * (2 * ((pairFst (pairSnd s)).length + k) + 2))))
  | 0, s => by simp [boundedLoopAux]
  | k + 1, s => by
    by_cases hc : listRevCond s = true
    · have hne : pairFst s ≠ [] := by intro h0; simp [listRevCond, h0] at hc
      rw [boundedLoopAux, hc]
      simp only [↓reduceIte]
      let s₁ := natRangeRevStep s
      have ih := natRangeRev_loop_len k s₁
      have hcur : (pairFst s₁).length ≤ (pairFst s).length := by
        dsimp [s₁, natRangeRevStep]; simp only [pairFst_encodePair, List.length_tail]; omega
      have hkbits : (pairFst (pairSnd s₁)).length ≤ (pairFst (pairSnd s)).length + 1 := by
        dsimp [s₁, natRangeRevStep]; simp only [pairSnd_encodePair, pairFst_encodePair]
        exact natToBits_add_one_length_le _
      have hacc : (pairSnd (pairSnd s₁)).length ≤
          (pairSnd (pairSnd s)).length + (2 * (pairFst (pairSnd s)).length + 2) := by
        dsimp [s₁, natRangeRevStep]; simp only [pairSnd_encodePair, listCons, List.length_cons, encodePair_length]
        omega
      have hs₁_len : s₁.length ≤ 2 * (pairFst s).length + 1 +
          (2 * ((pairFst (pairSnd s)).length + (k + 1)) + 1 +
            ((pairSnd (pairSnd s)).length + (k + 1) * (2 * ((pairFst (pairSnd s)).length + (k + 1)) + 2))) := by
        dsimp [s₁, natRangeRevStep]; rw [encodePair_length, encodePair_length]
        dsimp [s₁, natRangeRevStep] at hcur hkbits hacc
        simp only [pairFst_encodePair, pairSnd_encodePair] at hcur hkbits hacc
        have hmul1 : 1 * (2 * ((pairFst (pairSnd s)).length + (k + 1)) + 2) ≤
            (k + 1) * (2 * ((pairFst (pairSnd s)).length + (k + 1)) + 2) :=
          Nat.mul_le_mul_right _ (by omega)
        nlinarith
      have h_rhs :
          2 * (pairFst s₁).length + 1 +
            (2 * ((pairFst (pairSnd s₁)).length + k) + 1 +
              ((pairSnd (pairSnd s₁)).length + k * (2 * ((pairFst (pairSnd s₁)).length + k) + 2))) ≤
          2 * (pairFst s).length + 1 +
            (2 * ((pairFst (pairSnd s)).length + (k + 1)) + 1 +
              ((pairSnd (pairSnd s)).length + (k + 1) * (2 * ((pairFst (pairSnd s)).length + (k + 1)) + 2))) := by
        have hmul : k * (2 * ((pairFst (pairSnd s₁)).length + k) + 2) ≤
            k * (2 * ((pairFst (pairSnd s)).length + (k + 1)) + 2) :=
          Nat.mul_le_mul_left k (by omega)
        have hadd : (pairSnd (pairSnd s₁)).length + k * (2 * ((pairFst (pairSnd s₁)).length + k) + 2) ≤
            (pairSnd (pairSnd s)).length + (k + 1) * (2 * ((pairFst (pairSnd s)).length + (k + 1)) + 2) := by
          nlinarith
        omega
      change (boundedLoopAux listRevCond natRangeRevStep k s₁).length ≤ _
      omega
    · simp [boundedLoopAux, Bool.eq_false_iff.mpr hc]

private theorem natRangeRev_loop_spec :
    ∀ (n m : ℕ) (acc : List (List Bool)) (k : ℕ), n ≤ k →
      pairSnd (pairSnd (boundedLoopAux listRevCond natRangeRevStep k
        (encodePair (List.replicate n true) (encodePair (natToBits m) (encodeList acc))))) =
        encodeList (((List.range n).map (fun i => natToBits (m + i))).reverse ++ acc)
  | 0, m, acc, k, _ => by
    rw [List.replicate_zero, boundedLoopAux_of_false (by simp [listRevCond])]
    simp
  | n + 1, m, acc, k, hk => by
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0) with ⟨k', rfl⟩
    have hc : listRevCond (encodePair (List.replicate (n + 1) true) (encodePair (natToBits m) (encodeList acc))) = true := by
      simp [listRevCond, List.replicate_succ]
    rw [boundedLoopAux, hc]
    simp only [↓reduceIte, natRangeRevStep, pairFst_encodePair,
      pairSnd_encodePair, List.replicate_succ, List.tail_cons, bitsToNat_natToBits,
      listCons_encodeList]
    rw [natRangeRev_loop_spec n (m + 1) (natToBits m :: acc) k' (by omega)]
    rw [List.range_succ_eq_map, List.map_cons, List.reverse_cons]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    congr 3
    rw [List.map_map]
    refine List.map_congr_left fun i _ => ?_
    simp only [Function.comp_def]
    congr 1; omega

/-- Generate `encodeList ((List.range n).map natToBits)` from unary `n` (`List.replicate n true`). -/
noncomputable def natRange (u : List Bool) : List Bool :=
  listReverse (pairSnd (pairSnd (boundedLoopFn listRevCond natRangeRevStep Polynomial.X
    (encodePair u (encodePair [] [])))))

@[simp]
theorem natRange_replicate (n : ℕ) :
    natRange (List.replicate n true) = encodeList ((List.range n).map natToBits) := by
  dsimp [natRange, boundedLoopFn]
  have hle : n ≤ (encodePair (List.replicate n true) (encodePair [] [])).length := by
    simp only [encodePair_length, List.length_replicate]; omega
  simp only [Polynomial.eval_X]
  have hr := natRangeRev_loop_spec n 0 [] (encodePair (List.replicate n true) (encodePair [] [])).length hle
  simp only [natToBits, zero_add, encodeList_nil, List.append_nil] at hr
  rw [hr, listReverse_encodeList, List.reverse_reverse]

theorem isPolyTimeFn_natRange : IsPolyTimeFn natRange := by
  have hCond : IsPolyTimeFn (fun s => [listRevCond s]) :=
    IsPolyTimeFn.boolNot IsPolyTimeFn.fst.isEmpty
  have hStep : IsPolyTimeFn natRangeRevStep := by
    have hk := IsPolyTimeFn.snd.comp IsPolyTimeFn.fst
    have hk1 : IsPolyTimeFn (fun s => natToBits (bitsToNat (pairFst (pairSnd s)) + 1)) := by
      have h := hk.natAdd (IsPolyTimeFn.const [true])
      convert h using 3; simp [bitsToNat]
    have hacc := IsPolyTimeFn.snd.comp IsPolyTimeFn.snd
    exact IsPolyTimeFn.fst.tail.pair (hk1.pair (hk.listCons hacc))
  let sizePoly : Polynomial ℕ :=
    2 * Polynomial.X + 1 +
      (2 * (Polynomial.X + Polynomial.X) + 1 +
        (Polynomial.X + Polynomial.X * (2 * (Polynomial.X + Polynomial.X) + 2)))
  have hLoop : IsPolyTimeFn (boundedLoopFn listRevCond natRangeRevStep Polynomial.X) := by
    refine IsPolyTimeFn.boundedLoop hCond hStep Polynomial.X sizePoly ?_ ?_
    · intro s
      simpa [Polynomial.eval_X] using natRangeRev_loop_term s.length s (pairFst_length_le s)
    · intro s k hk
      simp only [Polynomial.eval_X] at hk
      have hb := natRangeRev_loop_len k s
      have h1 := pairFst_length_le s
      have h2 := pairFst_length_le (pairSnd s) |>.trans (pairSnd_length_le s)
      have h3 := pairSnd_length_le (pairSnd s) |>.trans (pairSnd_length_le s)
      have hmul : k * (2 * ((pairFst (pairSnd s)).length + k) + 2) ≤
          s.length * (2 * (s.length + s.length) + 2) :=
        Nat.mul_le_mul hk (by omega)
      dsimp only [sizePoly]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X,
        Polynomial.eval_one]
      exact le_trans hb (max_le (by omega) (by omega))
  have hInit : IsPolyTimeFn (fun u => encodePair u (encodePair [] [])) :=
    IsPolyTimeFn.id.pair (IsPolyTimeFn.const (encodePair [] []))
  exact ((hInit.comp hLoop).comp (IsPolyTimeFn.snd.comp IsPolyTimeFn.snd)).listReverse

theorem IsPolyTimeFn.natRange {f : List Bool → List Bool} (hf : IsPolyTimeFn f) :
    IsPolyTimeFn (fun x => natRange (f x)) :=
  hf.comp isPolyTimeFn_natRange

/-! ### `listGetNat` and `listEnum` -/

def listGetStep (s : List Bool) : List Bool :=
  let cur := pairFst s
  let cnt := pairFst (pairSnd s)
  let tgt := pairFst (pairSnd (pairSnd s))
  let res := pairSnd (pairSnd (pairSnd s))
  let res' := if bitsToNat cnt == bitsToNat tgt then listHead cur else res
  encodePair (listTail cur) (encodePair (natToBits (bitsToNat cnt + 1)) (encodePair tgt res'))

private theorem listGet_loop_term :
    ∀ (k : ℕ) (s : List Bool), (pairFst s).length ≤ k →
      listRevCond (boundedLoopAux listRevCond listGetStep k s) = false
  | k, s, hk => by
    by_cases hc : listRevCond s = true
    · have hne : pairFst s ≠ [] := by intro h0; simp [listRevCond, h0] at hc
      rcases Nat.exists_eq_succ_of_ne_zero (by
        have := List.length_pos_of_ne_nil hne; omega : k ≠ 0) with ⟨k', rfl⟩
      rw [boundedLoopAux, hc]
      simp only [↓reduceIte]
      apply listGet_loop_term k' (listGetStep s)
      simp only [listGetStep, pairFst_encodePair]
      have hlt := listTail_length_lt hne
      omega
    · have hcf := Bool.eq_false_iff.mpr hc
      rw [boundedLoopAux_of_false hcf]
      exact hcf

private theorem listGet_loop_len :
    ∀ (k : ℕ) (s : List Bool),
      (boundedLoopAux listRevCond listGetStep k s).length ≤
        max s.length (2 * (pairFst s).length + 1 +
          (2 * ((pairFst (pairSnd s)).length + k) + 1 +
            (2 * (pairFst (pairSnd (pairSnd s))).length + 1 +
              max (pairSnd (pairSnd (pairSnd s))).length (pairFst s).length)))
  | 0, s => by simp [boundedLoopAux]
  | k + 1, s => by
    by_cases hc : listRevCond s = true
    · have hne : pairFst s ≠ [] := by intro h0; simp [listRevCond, h0] at hc
      rw [boundedLoopAux, hc]
      simp only [↓reduceIte]
      let s₁ := listGetStep s
      have ih := listGet_loop_len k s₁
      have hcur : (pairFst s₁).length ≤ (pairFst s).length := by
        dsimp [s₁, listGetStep]; simp only [pairFst_encodePair]
        exact (listTail_length_lt hne).le
      have hcnt : (pairFst (pairSnd s₁)).length ≤ (pairFst (pairSnd s)).length + 1 := by
        dsimp [s₁, listGetStep]; simp only [pairSnd_encodePair, pairFst_encodePair]
        exact natToBits_add_one_length_le _
      have htgt : (pairFst (pairSnd (pairSnd s₁))).length = (pairFst (pairSnd (pairSnd s))).length := by
        dsimp [s₁, listGetStep]; simp only [pairSnd_encodePair, pairFst_encodePair]
      have hhead : (listHead (pairFst s)).length ≤ (pairFst s).length :=
        (listHead_length_lt hne).le
      have hres : (pairSnd (pairSnd (pairSnd s₁))).length ≤
          max (pairSnd (pairSnd (pairSnd s))).length (pairFst s).length := by
        dsimp [s₁, listGetStep]; simp only [pairSnd_encodePair]
        split_ifs <;> omega
      have hmax : max (pairSnd (pairSnd (pairSnd s₁))).length (pairFst s₁).length ≤
          max (pairSnd (pairSnd (pairSnd s))).length (pairFst s).length :=
        max_le hres (le_trans hcur (le_max_right _ _))
      have hs₁_len : s₁.length ≤ 2 * (pairFst s).length + 1 +
          (2 * ((pairFst (pairSnd s)).length + (k + 1)) + 1 +
            (2 * (pairFst (pairSnd (pairSnd s))).length + 1 +
              max (pairSnd (pairSnd (pairSnd s))).length (pairFst s).length)) := by
        dsimp [s₁, listGetStep]
        rw [encodePair_length, encodePair_length, encodePair_length]
        dsimp [s₁, listGetStep] at hcur hcnt htgt hres
        simp only [pairFst_encodePair, pairSnd_encodePair] at hcur hcnt htgt hres
        omega
      rw [htgt] at ih
      change (boundedLoopAux listRevCond listGetStep k s₁).length ≤ _
      omega
    · simp [boundedLoopAux, Bool.eq_false_iff.mpr hc]

private theorem listGet_loop_spec :
    ∀ (L : List (List Bool)) (m i : ℕ) (res : List Bool) (k : ℕ),
      (encodeList L).length ≤ k → m + L.length ≤ i ∨ i < m →
      pairSnd (pairSnd (pairSnd (boundedLoopAux listRevCond listGetStep k
        (encodePair (encodeList L) (encodePair (natToBits m) (encodePair (natToBits i) res)))))) = res
  | [], _, _, res, _, _, _ => by
    rw [encodeList_nil, boundedLoopAux_of_false (by simp [listRevCond])]
    simp
  | x :: xs, m, i, res, k, hk, hcond => by
    rcases Nat.exists_eq_succ_of_ne_zero (by simp at hk; omega : k ≠ 0) with ⟨k', rfl⟩
    have hc : listRevCond (encodePair (encodeList (x :: xs))
        (encodePair (natToBits m) (encodePair (natToBits i) res))) = true := by
      simp [listRevCond]
    rw [boundedLoopAux, hc]
    simp only [↓reduceIte, listGetStep, pairFst_encodePair,
      pairSnd_encodePair, listTail_encodeList_cons, listHead_encodeList_cons, bitsToNat_natToBits]
    have hne : (m == i) = false := by
      simp only [beq_eq_false_iff_ne]
      simp only [List.length_cons] at hcond
      omega
    rw [hne]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hk' : (encodeList xs).length ≤ k' := by
      simp only [encodeList_cons, List.length_cons, encodePair_length] at hk; omega
    exact listGet_loop_spec xs (m + 1) i res k' hk' (by
      simp only [List.length_cons] at hcond; omega)

private theorem listGet_loop_found :
    ∀ (L : List (List Bool)) (m i : ℕ) (res : List Bool) (k : ℕ),
      (encodeList L).length ≤ k → ∀ (h1 : m ≤ i) (h2 : i < m + L.length),
      pairSnd (pairSnd (pairSnd (boundedLoopAux listRevCond listGetStep k
        (encodePair (encodeList L) (encodePair (natToBits m) (encodePair (natToBits i) res)))))) =
        L[i - m]'(by omega)
  | [], m, i, res, k, _, h1, h2 => by simp at h2; omega
  | x :: xs, m, i, res, k, hk, h1, h2 => by
    rcases Nat.exists_eq_succ_of_ne_zero (by simp at hk; omega : k ≠ 0) with ⟨k', rfl⟩
    have hc : listRevCond (encodePair (encodeList (x :: xs))
        (encodePair (natToBits m) (encodePair (natToBits i) res))) = true := by
      simp [listRevCond]
    rw [boundedLoopAux, hc]
    simp only [↓reduceIte, listGetStep, pairFst_encodePair,
      pairSnd_encodePair, listTail_encodeList_cons, listHead_encodeList_cons, bitsToNat_natToBits]
    have hk' : (encodeList xs).length ≤ k' := by
      simp only [encodeList_cons, List.length_cons, encodePair_length] at hk; omega
    by_cases hmi : m = i
    · subst hmi
      simp only [beq_self_eq_true, ↓reduceIte, Nat.sub_self, List.getElem_cons_zero]
      exact listGet_loop_spec xs (m + 1) m x k' hk' (Or.inr (by omega))
    · have hne : (m == i) = false := beq_false_of_ne hmi
      rw [hne]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hidx : i - m = (i - (m + 1)) + 1 := by omega
      simp only [List.length_cons] at h2
      have ih := listGet_loop_found xs (m + 1) i res k' hk' (by omega) (by omega)
      rw [ih]
      calc
        xs[i - (m + 1)]'(by omega) = (x :: xs)[(i - (m + 1)) + 1]'(by simp; omega) := rfl
        _ = (x :: xs)[i - m]'(by simp; omega) := by congr 1; omega

/-- Retrieve the `i`-th element of an encoded list (`listGetNat (encodeList L) (natToBits i)`). -/
noncomputable def listGetNat (Lbits idxBits : List Bool) : List Bool :=
  pairSnd (pairSnd (pairSnd (boundedLoopFn listRevCond listGetStep Polynomial.X
    (encodePair Lbits (encodePair [] (encodePair idxBits []))))))

theorem listGetNat_encodeList (L : List (List Bool)) {i : ℕ} (hi : i < L.length) :
    listGetNat (encodeList L) (natToBits i) = L[i] := by
  dsimp [listGetNat, boundedLoopFn]
  have hle : (encodeList L).length ≤
      (encodePair (encodeList L) (encodePair [] (encodePair (natToBits i) []))).length := by
    simp only [encodePair_length]; omega
  simp only [Polynomial.eval_X]
  simpa [natToBits] using listGet_loop_found L 0 i [] _ hle (Nat.zero_le i) (by simpa using hi)

theorem isPolyTimeFn_listGetNat :
    IsPolyTimeFn (fun z => listGetNat (pairFst z) (pairSnd z)) := by
  have hCond : IsPolyTimeFn (fun s => [listRevCond s]) :=
    IsPolyTimeFn.boolNot IsPolyTimeFn.fst.isEmpty
  have hStep : IsPolyTimeFn listGetStep := by
    have hcur := IsPolyTimeFn.fst
    have hcnt := IsPolyTimeFn.snd.comp IsPolyTimeFn.fst
    have htgt := (IsPolyTimeFn.snd.comp IsPolyTimeFn.snd).comp IsPolyTimeFn.fst
    have hres := (IsPolyTimeFn.snd.comp IsPolyTimeFn.snd).comp IsPolyTimeFn.snd
    have hcnt1 : IsPolyTimeFn (fun s => natToBits (bitsToNat (pairFst (pairSnd s)) + 1)) := by
      have h := hcnt.natAdd (IsPolyTimeFn.const [true])
      convert h using 3; simp [bitsToNat]
    have hEq : IsPolyTimeFn (fun s => [bitsToNat (pairFst (pairSnd s)) ==
        bitsToNat (pairFst (pairSnd (pairSnd s)))]) :=
      hcnt.natEq htgt
    have hres' := IsPolyTimeFn.ite hEq hcur.listHead hres
    exact hcur.listTail.pair (hcnt1.pair (htgt.pair hres'))
  let sizePoly : Polynomial ℕ :=
    2 * Polynomial.X + 1 +
      (2 * (Polynomial.X + Polynomial.X) + 1 +
        (2 * Polynomial.X + 1 + Polynomial.X))
  have hLoop : IsPolyTimeFn (boundedLoopFn listRevCond listGetStep Polynomial.X) := by
    refine IsPolyTimeFn.boundedLoop hCond hStep Polynomial.X sizePoly ?_ ?_
    · intro s
      simpa [Polynomial.eval_X] using listGet_loop_term s.length s (pairFst_length_le s)
    · intro s k hk
      simp only [Polynomial.eval_X] at hk
      have hb := listGet_loop_len k s
      have h1 := pairFst_length_le s
      have h2 := pairFst_length_le (pairSnd s) |>.trans (pairSnd_length_le s)
      have h3 := pairFst_length_le (pairSnd (pairSnd s)) |>.trans
        ((pairSnd_length_le (pairSnd s)).trans (pairSnd_length_le s))
      have h4 := pairSnd_length_le (pairSnd (pairSnd s)) |>.trans
        ((pairSnd_length_le (pairSnd s)).trans (pairSnd_length_le s))
      have hmax : max (pairSnd (pairSnd (pairSnd s))).length (pairFst s).length ≤ s.length :=
        max_le h4 h1
      dsimp only [sizePoly]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X,
        Polynomial.eval_one]
      omega
  have hInit : IsPolyTimeFn (fun z => encodePair (pairFst z) (encodePair [] (encodePair (pairSnd z) []))) :=
    IsPolyTimeFn.fst.pair ((IsPolyTimeFn.const []).pair (IsPolyTimeFn.snd.pair (IsPolyTimeFn.const [])))
  exact (hInit.comp hLoop).comp (IsPolyTimeFn.snd.comp (IsPolyTimeFn.snd.comp IsPolyTimeFn.snd))

theorem IsPolyTimeFn.listGetNat {f g : List Bool → List Bool} (hf : IsPolyTimeFn f) (hg : IsPolyTimeFn g) :
    IsPolyTimeFn (fun x => listGetNat (f x) (g x)) := by
  simpa [Function.comp_def, pairFst_encodePair, pairSnd_encodePair] using
    (hf.pair hg).comp isPolyTimeFn_listGetNat

def enumFromList {α : Type*} (idx : ℕ) : List α → List (ℕ × α)
  | [] => []
  | a :: rest => (idx, a) :: enumFromList (idx + 1) rest

def listEnumRevStep (s : List Bool) : List Bool :=
  let cur := pairFst s
  let cnt := pairFst (pairSnd s)
  let revAcc := pairSnd (pairSnd s)
  encodePair (listTail cur)
    (encodePair (natToBits (bitsToNat cnt + 1)) (listCons (encodePair cnt (listHead cur)) revAcc))

private theorem listEnumRev_loop_term :
    ∀ (k : ℕ) (s : List Bool), (pairFst s).length ≤ k →
      listRevCond (boundedLoopAux listRevCond listEnumRevStep k s) = false
  | k, s, hk => by
    by_cases hc : listRevCond s = true
    · have hne : pairFst s ≠ [] := by intro h0; simp [listRevCond, h0] at hc
      rcases Nat.exists_eq_succ_of_ne_zero (by
        have := List.length_pos_of_ne_nil hne; omega : k ≠ 0) with ⟨k', rfl⟩
      rw [boundedLoopAux, hc]
      simp only [↓reduceIte]
      apply listEnumRev_loop_term k' (listEnumRevStep s)
      simp only [listEnumRevStep, pairFst_encodePair]
      have hlt := listTail_length_lt hne
      omega
    · have hcf := Bool.eq_false_iff.mpr hc
      rw [boundedLoopAux_of_false hcf]
      exact hcf

private theorem listEnumRev_loop_len :
    ∀ (k : ℕ) (s : List Bool),
      (boundedLoopAux listRevCond listEnumRevStep k s).length ≤
        max s.length (2 * (pairFst s).length + 1 +
          (2 * ((pairFst (pairSnd s)).length + k) + 1 +
            ((pairSnd (pairSnd s)).length +
              k * (4 * ((pairFst (pairSnd s)).length + k) + 2 * (pairFst s).length + 4))))
  | 0, s => by simp [boundedLoopAux]
  | k + 1, s => by
    by_cases hc : listRevCond s = true
    · have hne : pairFst s ≠ [] := by intro h0; simp [listRevCond, h0] at hc
      rw [boundedLoopAux, hc]
      simp only [↓reduceIte]
      let s₁ := listEnumRevStep s
      have ih := listEnumRev_loop_len k s₁
      have hcur : (pairFst s₁).length ≤ (pairFst s).length := by
        dsimp [s₁, listEnumRevStep]; simp only [pairFst_encodePair]
        exact (listTail_length_lt hne).le
      have hcnt : (pairFst (pairSnd s₁)).length ≤ (pairFst (pairSnd s)).length + 1 := by
        dsimp [s₁, listEnumRevStep]; simp only [pairSnd_encodePair, pairFst_encodePair]
        exact natToBits_add_one_length_le _
      have hhead : (listHead (pairFst s)).length ≤ (pairFst s).length :=
        (listHead_length_lt hne).le
      have hacc : (pairSnd (pairSnd s₁)).length ≤
          (pairSnd (pairSnd s)).length + (4 * (pairFst (pairSnd s)).length + 2 * (pairFst s).length + 4) := by
        dsimp [s₁, listEnumRevStep]
        simp only [pairSnd_encodePair, listCons, List.length_cons, encodePair_length]
        omega
      have hs₁_len : s₁.length ≤ 2 * (pairFst s).length + 1 +
          (2 * ((pairFst (pairSnd s)).length + (k + 1)) + 1 +
            ((pairSnd (pairSnd s)).length +
              (k + 1) * (4 * ((pairFst (pairSnd s)).length + (k + 1)) + 2 * (pairFst s).length + 4))) := by
        dsimp [s₁, listEnumRevStep]; rw [encodePair_length, encodePair_length]
        dsimp [s₁, listEnumRevStep] at hcur hcnt hacc
        simp only [pairFst_encodePair, pairSnd_encodePair] at hcur hcnt hacc
        have hmul1 : 1 * (4 * ((pairFst (pairSnd s)).length + (k + 1)) + 2 * (pairFst s).length + 4) ≤
            (k + 1) * (4 * ((pairFst (pairSnd s)).length + (k + 1)) + 2 * (pairFst s).length + 4) :=
          Nat.mul_le_mul_right _ (by omega)
        nlinarith
      have h_rhs :
          2 * (pairFst s₁).length + 1 +
            (2 * ((pairFst (pairSnd s₁)).length + k) + 1 +
              ((pairSnd (pairSnd s₁)).length +
                k * (4 * ((pairFst (pairSnd s₁)).length + k) + 2 * (pairFst s₁).length + 4))) ≤
          2 * (pairFst s).length + 1 +
            (2 * ((pairFst (pairSnd s)).length + (k + 1)) + 1 +
              ((pairSnd (pairSnd s)).length +
                (k + 1) * (4 * ((pairFst (pairSnd s)).length + (k + 1)) + 2 * (pairFst s).length + 4))) := by
        have hmul : k * (4 * ((pairFst (pairSnd s₁)).length + k) + 2 * (pairFst s₁).length + 4) ≤
            k * (4 * ((pairFst (pairSnd s)).length + (k + 1)) + 2 * (pairFst s).length + 4) :=
          Nat.mul_le_mul_left k (by omega)
        have hadd : (pairSnd (pairSnd s₁)).length +
              k * (4 * ((pairFst (pairSnd s₁)).length + k) + 2 * (pairFst s₁).length + 4) ≤
            (pairSnd (pairSnd s)).length +
              (k + 1) * (4 * ((pairFst (pairSnd s)).length + (k + 1)) + 2 * (pairFst s).length + 4) := by
          nlinarith
        omega
      change (boundedLoopAux listRevCond listEnumRevStep k s₁).length ≤ _
      omega
    · simp [boundedLoopAux, Bool.eq_false_iff.mpr hc]

private theorem listEnumRev_loop_spec :
    ∀ (L : List (List Bool)) (m : ℕ) (acc : List (List Bool)) (k : ℕ),
      (encodeList L).length ≤ k →
      pairSnd (pairSnd (boundedLoopAux listRevCond listEnumRevStep k
        (encodePair (encodeList L) (encodePair (natToBits m) (encodeList acc))))) =
        encodeList (((enumFromList m L).map (fun p => encodePair (natToBits p.1) p.2)).reverse ++ acc)
  | [], _, acc, _, _ => by
    rw [encodeList_nil, boundedLoopAux_of_false (by simp [listRevCond])]
    simp [enumFromList]
  | x :: xs, m, acc, k, hk => by
    rcases Nat.exists_eq_succ_of_ne_zero (by simp at hk; omega : k ≠ 0) with ⟨k', rfl⟩
    have hc : listRevCond (encodePair (encodeList (x :: xs))
        (encodePair (natToBits m) (encodeList acc))) = true := by
      simp [listRevCond]
    rw [boundedLoopAux, hc]
    simp only [↓reduceIte, listEnumRevStep, pairFst_encodePair,
      pairSnd_encodePair, listTail_encodeList_cons, listHead_encodeList_cons,
      bitsToNat_natToBits, listCons_encodeList]
    have hk' : (encodeList xs).length ≤ k' := by
      simp only [encodeList_cons, List.length_cons, encodePair_length] at hk; omega
    rw [listEnumRev_loop_spec xs (m + 1) (encodePair (natToBits m) x :: acc) k' hk']
    simp [enumFromList]

/-- Enumerate an encoded list with `natToBits` indices: `(i, x) ↦ encodePair (natToBits i) x`. -/
noncomputable def listEnum (z : List Bool) : List Bool :=
  listReverse (pairSnd (pairSnd (boundedLoopFn listRevCond listEnumRevStep Polynomial.X
    (encodePair z (encodePair [] [])))))

@[simp]
theorem listEnum_encodeList (L : List (List Bool)) :
    listEnum (encodeList L) =
      encodeList ((enumFromList 0 L).map fun p => encodePair (natToBits p.1) p.2) := by
  dsimp [listEnum, boundedLoopFn]
  have hle : (encodeList L).length ≤ (encodePair (encodeList L) (encodePair [] [])).length := by
    simp only [encodePair_length]; omega
  simp only [Polynomial.eval_X]
  have hr := listEnumRev_loop_spec L 0 [] _ hle
  simp only [natToBits, encodeList_nil, List.append_nil] at hr
  rw [hr, listReverse_encodeList, List.reverse_reverse]

theorem isPolyTimeFn_listEnum : IsPolyTimeFn listEnum := by
  have hCond : IsPolyTimeFn (fun s => [listRevCond s]) :=
    IsPolyTimeFn.boolNot IsPolyTimeFn.fst.isEmpty
  have hStep : IsPolyTimeFn listEnumRevStep := by
    have hcur := IsPolyTimeFn.fst
    have hcnt := IsPolyTimeFn.snd.comp IsPolyTimeFn.fst
    have hacc := IsPolyTimeFn.snd.comp IsPolyTimeFn.snd
    have hcnt1 : IsPolyTimeFn (fun s => natToBits (bitsToNat (pairFst (pairSnd s)) + 1)) := by
      have h := hcnt.natAdd (IsPolyTimeFn.const [true])
      convert h using 3; simp [bitsToNat]
    exact hcur.listTail.pair (hcnt1.pair ((hcnt.pair hcur.listHead).listCons hacc))
  let sizePoly : Polynomial ℕ :=
    2 * Polynomial.X + 1 +
      (2 * (Polynomial.X + Polynomial.X) + 1 +
        (Polynomial.X + Polynomial.X * (4 * (Polynomial.X + Polynomial.X) + 2 * Polynomial.X + 4)))
  have hLoop : IsPolyTimeFn (boundedLoopFn listRevCond listEnumRevStep Polynomial.X) := by
    refine IsPolyTimeFn.boundedLoop hCond hStep Polynomial.X sizePoly ?_ ?_
    · intro s
      simpa [Polynomial.eval_X] using listEnumRev_loop_term s.length s (pairFst_length_le s)
    · intro s k hk
      simp only [Polynomial.eval_X] at hk
      have hb := listEnumRev_loop_len k s
      have h1 := pairFst_length_le s
      have h2 := pairFst_length_le (pairSnd s) |>.trans (pairSnd_length_le s)
      have h3 := pairSnd_length_le (pairSnd s) |>.trans (pairSnd_length_le s)
      have hmul : k * (4 * ((pairFst (pairSnd s)).length + k) + 2 * (pairFst s).length + 4) ≤
          s.length * (4 * (s.length + s.length) + 2 * s.length + 4) :=
        Nat.mul_le_mul hk (by omega)
      dsimp only [sizePoly]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X,
        Polynomial.eval_one]
      exact le_trans hb (max_le (by omega) (by omega))
  have hInit : IsPolyTimeFn (fun z => encodePair z (encodePair [] [])) :=
    IsPolyTimeFn.id.pair (IsPolyTimeFn.const (encodePair [] []))
  exact ((hInit.comp hLoop).comp (IsPolyTimeFn.snd.comp IsPolyTimeFn.snd)).listReverse

theorem IsPolyTimeFn.listEnum {f : List Bool → List Bool} (hf : IsPolyTimeFn f) :
    IsPolyTimeFn (fun x => listEnum (f x)) :=
  hf.comp isPolyTimeFn_listEnum

end ListCombinators

/-! ## Section 2: Source NP-Complete Problems (`NAE3SAT` and `Graph3Colorable`) -/

section SourceProblems

/-! ### NAE-3SAT -/

/-- An instance of Not-All-Equal 3-SAT with `numVars` variables and a list of 3-literal clauses.
Each literal `(v, b)` represents `x_v` if `b = true` and `¬x_v` if `b = false`. -/
structure NAE3SATInst where
  numVars : ℕ
  clauses : List ((Fin numVars × Bool) × (Fin numVars × Bool) × (Fin numVars × Bool))

/-- Evaluate a literal `(v, b)` under truth assignment `val`. -/
def evalLit {n : ℕ} (val : Fin n → Bool) (lit : Fin n × Bool) : Bool :=
  if lit.2 then val lit.1 else !(val lit.1)

/-- `Φ` is NAE-satisfiable if there exists a truth assignment under which no clause has all three
literals evaluating to the same truth value. -/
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

/-- Explicit binary encoding of a `NAE3SATInst`, with `numVars` in unary and `clauses` via `encodeList`. -/
def encodeNAE3SAT (Φ : NAE3SATInst) : List Bool :=
  encodePair (List.replicate Φ.numVars true)
    (encodeList (Φ.clauses.map fun cl =>
      encodeNAEClauseBits ((cl.1.1.val, cl.1.2), (cl.2.1.1.val, cl.2.1.2), (cl.2.2.1.val, cl.2.2.2))))

/-- Language of binary encodings of NAE-satisfiable 3-SAT instances. -/
def NAE3SATLanguage : Set (List Bool) :=
  { x | ∃ Φ : NAE3SATInst, x = encodeNAE3SAT Φ ∧ Φ.Satisfiable }

private theorem encodeNAELitBits_inj {v₁ v₂ : ℕ} {b₁ b₂ : Bool}
    (h : encodeNAELitBits v₁ b₁ = encodeNAELitBits v₂ b₂) : v₁ = v₂ ∧ b₁ = b₂ := by
  have hp := encodePair_injective h
  have hv := congrArg bitsToNat hp.1
  simp only [bitsToNat_natToBits] at hv
  have hb := List.cons.inj hp.2
  exact ⟨hv, hb.1⟩

private theorem encodeNAEClauseBits_inj {c₁ c₂ : (ℕ × Bool) × (ℕ × Bool) × (ℕ × Bool)}
    (h : encodeNAEClauseBits c₁ = encodeNAEClauseBits c₂) : c₁ = c₂ := by
  have h1 := encodePair_injective h
  have h2 := encodePair_injective h1.2
  have hl1 := encodeNAELitBits_inj h1.1
  have hl2 := encodeNAELitBits_inj h2.1
  have hl3 := encodeNAELitBits_inj h2.2
  rcases c₁ with ⟨⟨v1, b1⟩, ⟨v2, b2⟩, ⟨v3, b3⟩⟩
  rcases c₂ with ⟨⟨w1, d1⟩, ⟨w2, d2⟩, ⟨w3, d3⟩⟩
  simp_all

theorem encodeNAE3SAT_injective : Function.Injective encodeNAE3SAT := by
  intro Φ₁ Φ₂ h
  have hp := encodePair_injective h
  have hn : Φ₁.numVars = Φ₂.numVars := by
    have := congrArg List.length hp.1
    simpa using this
  rcases Φ₁ with ⟨n₁, cls₁⟩
  rcases Φ₂ with ⟨n₂, cls₂⟩
  dsimp at hn
  subst hn
  have hcls := encodeList_injective hp.2
  have hmap : cls₁ = cls₂ := by
    refine List.map_injective_iff.mpr (fun a b hab => ?_) hcls
    have heq := encodeNAEClauseBits_inj hab
    rcases a with ⟨⟨⟨v1, hv1⟩, b1⟩, ⟨⟨v2, hv2⟩, b2⟩, ⟨⟨v3, hv3⟩, b3⟩⟩
    rcases b with ⟨⟨⟨w1, hw1⟩, d1⟩, ⟨⟨w2, hw2⟩, d2⟩, ⟨⟨w3, hw3⟩, d3⟩⟩
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    rfl
  subst hmap
  rfl

noncomputable def isValidNAELit (q : List Bool) : Bool :=
  let nBits := pairFst q
  let lit := pairSnd q
  isValidPair lit &&
    !(pairSnd lit).isEmpty && (pairSnd lit).tail.isEmpty &&
    isCanonicalBits (pairFst lit) &&
    decide (bitsToNat (natToBits (bitsToNat (pairFst lit) + 1)) ≤ bitsToNat nBits)

private theorem isValidNAELit_iff (n : ℕ) (litBits : List Bool) :
    isValidNAELit (encodePair (natToBits n) litBits) = true ↔
      ∃ v < n, ∃ b : Bool, litBits = encodeNAELitBits v b := by
  dsimp [isValidNAELit]
  simp only [pairFst_encodePair, pairSnd_encodePair, Bool.and_eq_true, decide_eq_true_eq,
    bitsToNat_natToBits]
  constructor
  · rintro ⟨⟨⟨⟨hvp, hne⟩, htail⟩, hcan⟩, hle⟩
    rcases (isValidPair_iff_exists litBits).mp hvp with ⟨vBits, bBits, rfl⟩
    simp only [pairFst_encodePair, pairSnd_encodePair] at hne htail hcan hle
    cases bBits with
    | nil => simp at hne
    | cons b brest =>
      cases brest with
      | cons _ _ => simp at htail
      | nil =>
        have hv : natToBits (bitsToNat vBits) = vBits := (isCanonicalBits_iff vBits).mp hcan
        refine ⟨bitsToNat vBits, by omega, b, ?_⟩
        simp [encodeNAELitBits, hv]
  · rintro ⟨v, hv, b, rfl⟩
    refine ⟨⟨⟨⟨(isValidPair_iff_exists _).mpr ⟨natToBits v, [b], rfl⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · simp [encodeNAELitBits]
    · simp [encodeNAELitBits]
    · simp only [encodeNAELitBits, pairFst_encodePair]
      exact (isCanonicalBits_iff _).mpr (by simp [bitsToNat_natToBits])
    · simp only [encodeNAELitBits, pairFst_encodePair, bitsToNat_natToBits]
      omega

private theorem isPolyTimeFn_isValidNAELit :
    IsPolyTimeFn (fun q => [isValidNAELit q]) := by
  have hn := IsPolyTimeFn.fst
  have hlit := IsPolyTimeFn.snd
  have h1 := hlit.isValidPair
  have h2 := IsPolyTimeFn.boolNot (hlit.comp IsPolyTimeFn.snd).isEmpty
  have h3 := (hlit.comp IsPolyTimeFn.snd).tail.isEmpty
  have h4 := (hlit.comp IsPolyTimeFn.fst).isCanonicalBits
  have hAdd1 : IsPolyTimeFn (fun q => natToBits (bitsToNat (pairFst (pairSnd q)) + 1)) := by
    have h := (hlit.comp IsPolyTimeFn.fst).natAdd (IsPolyTimeFn.const [true])
    convert h using 3; simp [bitsToNat]
  have h5 := hAdd1.natLe hn
  exact IsPolyTimeFn.boolAnd (IsPolyTimeFn.boolAnd (IsPolyTimeFn.boolAnd (IsPolyTimeFn.boolAnd h1 h2) h3) h4) h5

noncomputable def isValidNAEClause (q : List Bool) : Bool :=
  let nBits := pairFst q
  let cl := pairSnd q
  isValidPair cl &&
    isValidPair (pairSnd cl) &&
    isValidNAELit (encodePair nBits (pairFst cl)) &&
    isValidNAELit (encodePair nBits (pairFst (pairSnd cl))) &&
    isValidNAELit (encodePair nBits (pairSnd (pairSnd cl)))

private theorem isValidNAEClause_iff (n : ℕ) (clBits : List Bool) :
    isValidNAEClause (encodePair (natToBits n) clBits) = true ↔
      ∃ l₁ l₂ l₃ : Fin n × Bool,
        clBits = encodeNAEClauseBits ((l₁.1.val, l₁.2), (l₂.1.val, l₂.2), (l₃.1.val, l₃.2)) := by
  dsimp [isValidNAEClause]
  simp only [pairFst_encodePair, pairSnd_encodePair, Bool.and_eq_true]
  constructor
  · rintro ⟨⟨⟨⟨hvp1, hvp2⟩, hl1⟩, hl2⟩, hl3⟩
    rcases (isValidPair_iff_exists clBits).mp hvp1 with ⟨b1, rest, rfl⟩
    simp only [pairFst_encodePair, pairSnd_encodePair] at hvp2 hl1 hl2 hl3
    rcases (isValidPair_iff_exists rest).mp hvp2 with ⟨b2, b3, rfl⟩
    simp only [pairFst_encodePair, pairSnd_encodePair] at hl1 hl2 hl3
    rcases (isValidNAELit_iff n b1).mp hl1 with ⟨v1, hv1, d1, rfl⟩
    rcases (isValidNAELit_iff n b2).mp hl2 with ⟨v2, hv2, d2, rfl⟩
    rcases (isValidNAELit_iff n b3).mp hl3 with ⟨v3, hv3, d3, rfl⟩
    exact ⟨(⟨v1, hv1⟩, d1), (⟨v2, hv2⟩, d2), (⟨v3, hv3⟩, d3), rfl⟩
  · rintro ⟨⟨⟨v1, hv1⟩, d1⟩, ⟨⟨v2, hv2⟩, d2⟩, ⟨⟨v3, hv3⟩, d3⟩, rfl⟩
    have hvp1 : isValidPair (encodeNAEClauseBits ((v1, d1), (v2, d2), (v3, d3))) = true :=
      (isValidPair_iff_exists _).mpr ⟨_, _, rfl⟩
    have hvp2 : isValidPair (pairSnd (encodeNAEClauseBits ((v1, d1), (v2, d2), (v3, d3)))) = true := by
      simp only [encodeNAEClauseBits, pairSnd_encodePair]
      exact (isValidPair_iff_exists _).mpr ⟨_, _, rfl⟩
    refine ⟨⟨⟨⟨hvp1, hvp2⟩, ?_⟩, ?_⟩, ?_⟩
    · simp only [encodeNAEClauseBits, pairFst_encodePair]
      exact (isValidNAELit_iff n _).mpr ⟨v1, hv1, d1, rfl⟩
    · simp only [encodeNAEClauseBits, pairSnd_encodePair, pairFst_encodePair]
      exact (isValidNAELit_iff n _).mpr ⟨v2, hv2, d2, rfl⟩
    · simp only [encodeNAEClauseBits, pairSnd_encodePair]
      exact (isValidNAELit_iff n _).mpr ⟨v3, hv3, d3, rfl⟩

private theorem isPolyTimeFn_isValidNAEClause :
    IsPolyTimeFn (fun q => [isValidNAEClause q]) := by
  have hn := IsPolyTimeFn.fst
  have hcl := IsPolyTimeFn.snd
  have h1 := hcl.isValidPair
  have h2 := (hcl.comp IsPolyTimeFn.snd).isValidPair
  have h3 := (hn.pair (hcl.comp IsPolyTimeFn.fst)).comp isPolyTimeFn_isValidNAELit
  have h4 := (hn.pair ((hcl.comp IsPolyTimeFn.snd).comp IsPolyTimeFn.fst)).comp isPolyTimeFn_isValidNAELit
  have h5 := (hn.pair ((hcl.comp IsPolyTimeFn.snd).comp IsPolyTimeFn.snd)).comp isPolyTimeFn_isValidNAELit
  exact IsPolyTimeFn.boolAnd (IsPolyTimeFn.boolAnd (IsPolyTimeFn.boolAnd (IsPolyTimeFn.boolAnd h1 h2) h3) h4) h5

/-- Polynomial-time syntactic validity checker for `encodeNAE3SAT`. -/
noncomputable def isValidNAE3SAT (x : List Bool) : Bool :=
  isValidPair x &&
    isAllTrue (pairFst x) &&
    isValidList (pairSnd x) &&
    listAllWithEnv isValidNAEClause (encodePair (unaryToNat (pairFst x)) (pairSnd x))

theorem isValidNAE3SAT_iff (x : List Bool) :
    isValidNAE3SAT x = true ↔ ∃ Φ : NAE3SATInst, x = encodeNAE3SAT Φ := by
  dsimp [isValidNAE3SAT]
  simp only [Bool.and_eq_true]
  constructor
  · rintro ⟨⟨⟨hvp, hall⟩, hvl⟩, hcls⟩
    rcases (isValidPair_iff_exists x).mp hvp with ⟨uVars, clsBits, rfl⟩
    simp only [pairFst_encodePair, pairSnd_encodePair] at hall hvl hcls
    have hu : uVars = List.replicate uVars.length true := (isAllTrue_iff uVars).mp hall
    rcases (isValidList_iff_exists clsBits).mp hvl with ⟨L, rfl⟩
    rw [hu, unaryToNat_replicate, listAllWithEnv_encodeList, List.all_eq_true] at hcls
    have hL : ∀ b ∈ L, ∃ l₁ l₂ l₃ : Fin uVars.length × Bool,
        b = encodeNAEClauseBits ((l₁.1.val, l₁.2), (l₂.1.val, l₂.2), (l₃.1.val, l₃.2)) :=
      fun b hb => (isValidNAEClause_iff uVars.length b).mp (hcls b hb)
    have hcls_ex : ∃ cls : List ((Fin uVars.length × Bool) × (Fin uVars.length × Bool) × (Fin uVars.length × Bool)),
        L = cls.map (fun cl =>
          encodeNAEClauseBits ((cl.1.1.val, cl.1.2), (cl.2.1.1.val, cl.2.1.2), (cl.2.2.1.val, cl.2.2.2))) := by
      clear hvp hall hvl hcls hu
      induction L with
      | nil => exact ⟨[], rfl⟩
      | cons b bs ih =>
        rcases hL b (by simp) with ⟨l₁, l₂, l₃, rfl⟩
        rcases ih (fun c hc => hL c (by simp [hc])) with ⟨cls, rfl⟩
        exact ⟨(l₁, l₂, l₃) :: cls, rfl⟩
    rcases hcls_ex with ⟨cls, rfl⟩
    refine ⟨⟨uVars.length, cls⟩, ?_⟩
    simp only [encodeNAE3SAT, ← hu]
  · rintro ⟨Φ, rfl⟩
    refine ⟨⟨⟨(isValidPair_iff_exists _).mpr ⟨_, _, rfl⟩, ?_⟩, ?_⟩, ?_⟩
    · simp only [encodeNAE3SAT, pairFst_encodePair]; exact (isAllTrue_iff _).mpr (by simp)
    · simp only [encodeNAE3SAT, pairSnd_encodePair]; exact (isValidList_iff_exists _).mpr ⟨_, rfl⟩
    · simp only [encodeNAE3SAT, pairFst_encodePair, pairSnd_encodePair, unaryToNat_replicate,
        listAllWithEnv_encodeList, List.all_eq_true, List.mem_map]
      rintro _ ⟨⟨l₁, l₂, l₃⟩, _, rfl⟩
      exact (isValidNAEClause_iff Φ.numVars _).mpr ⟨l₁, l₂, l₃, rfl⟩

theorem isPolyTimeFn_isValidNAE3SAT :
    IsPolyTimeFn (fun x => [isValidNAE3SAT x]) := by
  have h1 := IsPolyTimeFn.id.isValidPair
  have h2 := IsPolyTimeFn.fst.isAllTrue
  have h3 := IsPolyTimeFn.snd.isValidList
  have h4 := ((IsPolyTimeFn.fst.unaryToNat).pair IsPolyTimeFn.snd).comp
    (IsPolyTimeFn.listAllWithEnv isPolyTimeFn_isValidNAEClause)
  exact IsPolyTimeFn.boolAnd (IsPolyTimeFn.boolAnd (IsPolyTimeFn.boolAnd h1 h2) h3) h4

private theorem IsPolyTimeFn.bitEq {c₁ c₂ : List Bool → Bool}
    (h₁ : IsPolyTimeFn (fun x => [c₁ x])) (h₂ : IsPolyTimeFn (fun x => [c₂ x])) :
    IsPolyTimeFn (fun x => [c₁ x == c₂ x]) := by
  have h := h₁.eq h₂
  convert h using 3
  simp

noncomputable def evalNAELitFromWitness (w litBits : List Bool) : Bool :=
  let v := pairFst litBits
  let b := (pairSnd litBits).headD false
  let valV := (listGetNat w v).headD false
  b == valV

private theorem evalNAELitFromWitness_spec {n : ℕ} (val : Fin n → Bool) (lit : Fin n × Bool) :
    evalNAELitFromWitness
        (encodeList (List.ofFn fun i : Fin n => [val i]))
        (encodeNAELitBits lit.1.val lit.2) = evalLit val lit := by
  dsimp [evalNAELitFromWitness, encodeNAELitBits]
  simp only [pairFst_encodePair, pairSnd_encodePair, List.headD_cons]
  rw [listGetNat_encodeList (List.ofFn fun i : Fin n => [val i]) (by simp)]
  simp only [List.getElem_ofFn, List.headD_cons, evalLit]
  cases lit.2 <;> cases val lit.1 <;> rfl

noncomputable def checkNAEClauseWithWitness (q : List Bool) : Bool :=
  let w := pairFst q
  let cl := pairSnd q
  let e1 := evalNAELitFromWitness w (pairFst cl)
  let e2 := evalNAELitFromWitness w (pairFst (pairSnd cl))
  let e3 := evalNAELitFromWitness w (pairSnd (pairSnd cl))
  !((e1 == e2) && (e2 == e3))

private theorem isPolyTimeFn_evalNAELitFromWitness :
    IsPolyTimeFn (fun q => [evalNAELitFromWitness (pairFst q) (pairSnd q)]) := by
  have hw := IsPolyTimeFn.fst
  have hlit := IsPolyTimeFn.snd
  have hb := (hlit.comp IsPolyTimeFn.snd).headD false
  have hval := (hw.listGetNat (hlit.comp IsPolyTimeFn.fst)).headD false
  exact IsPolyTimeFn.bitEq hb hval

private theorem isPolyTimeFn_checkNAEClauseWithWitness :
    IsPolyTimeFn (fun q => [checkNAEClauseWithWitness q]) := by
  have hw := IsPolyTimeFn.fst
  have hcl := IsPolyTimeFn.snd
  have he1 : IsPolyTimeFn (fun q => [evalNAELitFromWitness (pairFst q) (pairFst (pairSnd q))]) := by
    simpa [Function.comp_def, pairFst_encodePair, pairSnd_encodePair] using
      (hw.pair (hcl.comp IsPolyTimeFn.fst)).comp isPolyTimeFn_evalNAELitFromWitness
  have he2 : IsPolyTimeFn (fun q => [evalNAELitFromWitness (pairFst q) (pairFst (pairSnd (pairSnd q)))]) := by
    simpa [Function.comp_def, pairFst_encodePair, pairSnd_encodePair] using
      (hw.pair ((hcl.comp IsPolyTimeFn.snd).comp IsPolyTimeFn.fst)).comp isPolyTimeFn_evalNAELitFromWitness
  have he3 : IsPolyTimeFn (fun q => [evalNAELitFromWitness (pairFst q) (pairSnd (pairSnd (pairSnd q)))]) := by
    simpa [Function.comp_def, pairFst_encodePair, pairSnd_encodePair] using
      (hw.pair ((hcl.comp IsPolyTimeFn.snd).comp IsPolyTimeFn.snd)).comp isPolyTimeFn_evalNAELitFromWitness
  exact IsPolyTimeFn.boolNot (IsPolyTimeFn.boolAnd (IsPolyTimeFn.bitEq he1 he2) (IsPolyTimeFn.bitEq he2 he3))

/-- Polynomial-time NP verifier for `NAE3SATLanguage` on `encodePair x w`. -/
noncomputable def nae3satVerifier (z : List Bool) : Bool :=
  let x := pairFst z
  let w := pairSnd z
  isValidNAE3SAT x &&
    isValidList w &&
    decide (bitsToNat (listLength w) = bitsToNat (unaryToNat (pairFst x))) &&
    listAll (fun b => !b.isEmpty && b.tail.isEmpty) w &&
    listAllWithEnv checkNAEClauseWithWitness (encodePair w (pairSnd x))

private theorem ofFn_singleton_encodeList_length {n : ℕ} (val : Fin n → Bool) :
    (encodeList (List.ofFn fun i : Fin n => [val i])).length = 4 * n := by
  rw [encodeList_length]
  have hmap : List.map (fun x => 2 * x.length + 2) (List.ofFn fun i : Fin n => [val i]) =
      List.replicate n 4 := by
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp at hi1 hi2 ⊢
  rw [hmap, List.sum_replicate, smul_eq_mul]
  ring

theorem nae3sat_inNP : InNP NAE3SATLanguage := by
  have hV : IsPolyTimeFn (fun z => [nae3satVerifier z]) := by
    have hx := IsPolyTimeFn.fst
    have hw := IsPolyTimeFn.snd
    have h1 := hx.comp isPolyTimeFn_isValidNAE3SAT
    have h2 := hw.isValidList
    have h3 : IsPolyTimeFn (fun z => [decide (bitsToNat (listLength (pairSnd z)) =
        bitsToNat (unaryToNat (pairFst (pairFst z))))]) := by
      have h := hw.listLength.natEq (hx.comp IsPolyTimeFn.fst |>.unaryToNat)
      convert h using 3; simp
    have h4 := hw.comp (IsPolyTimeFn.listAll
      (IsPolyTimeFn.boolAnd (IsPolyTimeFn.boolNot IsPolyTimeFn.id.isEmpty) IsPolyTimeFn.id.tail.isEmpty))
    have h5 := (hw.pair (hx.comp IsPolyTimeFn.snd)).comp
      (IsPolyTimeFn.listAllWithEnv isPolyTimeFn_checkNAEClauseWithWitness)
    exact IsPolyTimeFn.boolAnd
      (IsPolyTimeFn.boolAnd (IsPolyTimeFn.boolAnd (IsPolyTimeFn.boolAnd h1 h2) h3) h4) h5
  refine ⟨nae3satVerifier, 4 * Polynomial.X, hV, fun x => ?_⟩
  constructor
  · rintro ⟨Φ, rfl, ⟨val, hval⟩⟩
    let w := encodeList (List.ofFn fun i : Fin Φ.numVars => [val i])
    refine ⟨w, ?_, ?_⟩
    · have hwlen : w.length = 4 * Φ.numVars := ofFn_singleton_encodeList_length val
      have hxlen : Φ.numVars ≤ (encodeNAE3SAT Φ).length := by
        simp only [encodeNAE3SAT, encodePair_length, List.length_replicate]; omega
      simp only [Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
      omega
    · dsimp [nae3satVerifier, w]
      simp only [pairFst_encodePair, pairSnd_encodePair, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨⟨⟨⟨(isValidNAE3SAT_iff _).mpr ⟨Φ, rfl⟩,
          (isValidList_iff_exists _).mpr ⟨_, rfl⟩⟩, ?_⟩, ?_⟩, ?_⟩
      · simp [encodeNAE3SAT, unaryToNat_replicate, listLength_encodeList]
      · simp only [listAll_encodeList, List.all_eq_true, List.mem_ofFn, Bool.and_eq_true,
          Bool.not_eq_true']
        rintro _ ⟨i, rfl⟩; simp
      · simp only [encodeNAE3SAT, pairSnd_encodePair, listAllWithEnv_encodeList, List.all_eq_true,
          List.mem_map]
        rintro _ ⟨cl, hcl, rfl⟩
        dsimp [checkNAEClauseWithWitness]
        simp only [encodeNAEClauseBits, pairFst_encodePair, pairSnd_encodePair]
        rw [evalNAELitFromWitness_spec, evalNAELitFromWitness_spec, evalNAELitFromWitness_spec]
        have hna := hval cl hcl
        rw [not_and_or] at hna
        simpa using hna
  · rintro ⟨w, _, hw⟩
    dsimp [nae3satVerifier] at hw
    simp only [pairFst_encodePair, pairSnd_encodePair, Bool.and_eq_true, decide_eq_true_eq] at hw
    rcases hw with ⟨⟨⟨⟨hvx, hvw⟩, hlen⟩, hbits⟩, hcls⟩
    rcases (isValidNAE3SAT_iff x).mp hvx with ⟨Φ, rfl⟩
    rcases (isValidList_iff_exists w).mp hvw with ⟨W, rfl⟩
    simp only [encodeNAE3SAT, pairFst_encodePair, listLength_encodeList,
      unaryToNat_replicate, bitsToNat_natToBits] at hlen
    simp only [listAll_encodeList, List.all_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hbits
    let val : Fin Φ.numVars → Bool := fun i => (W[i.val]'(by omega)).headD false
    refine ⟨Φ, rfl, ⟨val, fun cl hcl => ?_⟩⟩
    have hW_eq : W = List.ofFn (fun i : Fin Φ.numVars => [val i]) := by
      apply List.ext_getElem
      · simp [hlen]
      · intro i hi1 hi2
        have hbi := hbits W[i] (List.getElem_mem hi1)
        cases hWi : W[i] with
        | nil => simp [hWi] at hbi
        | cons bit rest =>
          cases rest with
          | cons _ _ => simp [hWi] at hbi
          | nil =>
            simp only [List.getElem_ofFn]
            have hval_i : val ⟨i, by omega⟩ = bit := by
              simp [val, hWi]
            rw [hval_i]
    rw [hW_eq] at hcls
    simp only [encodeNAE3SAT, pairSnd_encodePair, listAllWithEnv_encodeList, List.all_eq_true,
      List.mem_map] at hcls
    have hcl_ok := hcls _ ⟨cl, hcl, rfl⟩
    dsimp [checkNAEClauseWithWitness] at hcl_ok
    simp only [encodeNAEClauseBits, pairFst_encodePair, pairSnd_encodePair] at hcl_ok
    rw [evalNAELitFromWitness_spec, evalNAELitFromWitness_spec, evalNAELitFromWitness_spec] at hcl_ok
    simp only [Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne] at hcl_ok
    rintro ⟨h1, h2⟩
    rcases hcl_ok with h1' | h2'
    · exact h1' h1
    · exact h2' h2

/-! ### Simple Graph 3-Colorability -/

/-- A finite simple graph encoded explicitly via `numVerts` and a `Nodup` list of ordered edges. -/
structure GraphInst where
  numVerts : ℕ
  edges : List (ℕ × ℕ)
  edges_nodup : edges.Nodup
  edges_wf : ∀ e ∈ edges, e.1 < numVerts ∧ e.2 < numVerts ∧ e.1 < e.2

/-- View a `GraphInst` as a Mathlib `SimpleGraph (Fin G.numVerts)`. -/
def GraphInst.toSimpleGraph (G : GraphInst) : SimpleGraph (Fin G.numVerts) where
  Adj u v := (u.val, v.val) ∈ G.edges ∨ (v.val, u.val) ∈ G.edges
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by
    rcases h with h | h <;> have hwf := G.edges_wf _ h <;> omega⟩

theorem GraphInst.colorable_three_iff (G : GraphInst) :
    (G.toSimpleGraph).Colorable 3 ↔
      ∃ χ : Fin G.numVerts → Fin 3,
        ∀ e ∈ G.edges, ∀ (h₁ : e.1 < G.numVerts) (h₂ : e.2 < G.numVerts),
          χ ⟨e.1, h₁⟩ ≠ χ ⟨e.2, h₂⟩ := by
  constructor
  · rintro ⟨C⟩
    refine ⟨C, fun e he h₁ h₂ => ?_⟩
    exact C.valid (Or.inl he)
  · rintro ⟨χ, hχ⟩
    refine ⟨SimpleGraph.Coloring.mk χ (fun {u v} huv => ?_)⟩
    rcases huv with huv | hvu
    · exact hχ (u.val, v.val) huv u.isLt v.isLt
    · exact (hχ (v.val, u.val) hvu v.isLt u.isLt).symm

/-- Explicit binary encoding of a `GraphInst`, with `numVerts` in unary and `edges` via `encodeList`. -/
def encodeGraph (G : GraphInst) : List Bool :=
  encodePair (List.replicate G.numVerts true)
    (encodeList (G.edges.map fun e => encodePair (natToBits e.1) (natToBits e.2)))

/-- Language of binary encodings of 3-colorable finite simple graphs. -/
def Graph3ColorableLanguage : Set (List Bool) :=
  { x | ∃ G : GraphInst, x = encodeGraph G ∧ (G.toSimpleGraph).Colorable 3 }

private theorem encodeEdge_inj {e₁ e₂ : ℕ × ℕ}
    (h : encodePair (natToBits e₁.1) (natToBits e₁.2) =
      encodePair (natToBits e₂.1) (natToBits e₂.2)) : e₁ = e₂ := by
  have hp := encodePair_injective h
  have h1 := congrArg bitsToNat hp.1
  have h2 := congrArg bitsToNat hp.2
  simp only [bitsToNat_natToBits] at h1 h2
  ext <;> assumption

noncomputable def isValidEdge (q : List Bool) : Bool :=
  let nBits := pairFst q
  let eBits := pairSnd q
  isValidPair eBits &&
    isCanonicalBits (pairFst eBits) &&
    isCanonicalBits (pairSnd eBits) &&
    decide (bitsToNat (natToBits (bitsToNat (pairFst eBits) + 1)) ≤ bitsToNat (pairSnd eBits)) &&
    decide (bitsToNat (natToBits (bitsToNat (pairSnd eBits) + 1)) ≤ bitsToNat nBits)

private theorem isValidEdge_iff (n : ℕ) (eBits : List Bool) :
    isValidEdge (encodePair (natToBits n) eBits) = true ↔
      ∃ u v : ℕ, u < n ∧ v < n ∧ u < v ∧ eBits = encodePair (natToBits u) (natToBits v) := by
  dsimp [isValidEdge]
  simp only [pairFst_encodePair, pairSnd_encodePair, Bool.and_eq_true, decide_eq_true_eq,
    bitsToNat_natToBits]
  constructor
  · rintro ⟨⟨⟨⟨hvp, hc1⟩, hc2⟩, huv⟩, hvn⟩
    rcases (isValidPair_iff_exists eBits).mp hvp with ⟨uBits, vBits, rfl⟩
    simp only [pairFst_encodePair, pairSnd_encodePair] at hc1 hc2 huv hvn
    have hu := (isCanonicalBits_iff uBits).mp hc1
    have hv := (isCanonicalBits_iff vBits).mp hc2
    refine ⟨bitsToNat uBits, bitsToNat vBits, by omega, by omega, by omega, ?_⟩
    rw [hu, hv]
  · rintro ⟨u, v, _, hvn, huv, rfl⟩
    refine ⟨⟨⟨⟨(isValidPair_iff_exists _).mpr ⟨_, _, rfl⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · simp only [pairFst_encodePair]; exact (isCanonicalBits_iff _).mpr (by simp [bitsToNat_natToBits])
    · simp only [pairSnd_encodePair]; exact (isCanonicalBits_iff _).mpr (by simp [bitsToNat_natToBits])
    · simp only [pairFst_encodePair, pairSnd_encodePair, bitsToNat_natToBits]; omega
    · simp only [pairSnd_encodePair, bitsToNat_natToBits]; omega

private theorem isPolyTimeFn_isValidEdge :
    IsPolyTimeFn (fun q => [isValidEdge q]) := by
  have hn := IsPolyTimeFn.fst
  have he := IsPolyTimeFn.snd
  have h1 := he.isValidPair
  have h2 := (he.comp IsPolyTimeFn.fst).isCanonicalBits
  have h3 := (he.comp IsPolyTimeFn.snd).isCanonicalBits
  have hAddU : IsPolyTimeFn (fun q => natToBits (bitsToNat (pairFst (pairSnd q)) + 1)) := by
    have h := (he.comp IsPolyTimeFn.fst).natAdd (IsPolyTimeFn.const [true])
    convert h using 3; simp [bitsToNat]
  have hAddV : IsPolyTimeFn (fun q => natToBits (bitsToNat (pairSnd (pairSnd q)) + 1)) := by
    have h := (he.comp IsPolyTimeFn.snd).natAdd (IsPolyTimeFn.const [true])
    convert h using 3; simp [bitsToNat]
  have h4 := hAddU.natLe (he.comp IsPolyTimeFn.snd)
  have h5 := hAddV.natLe hn
  exact IsPolyTimeFn.boolAnd (IsPolyTimeFn.boolAnd (IsPolyTimeFn.boolAnd (IsPolyTimeFn.boolAnd h1 h2) h3) h4) h5

/-- Polynomial-time syntactic validity checker for `encodeGraph`. -/
noncomputable def isValidGraph (x : List Bool) : Bool :=
  isValidPair x &&
    isAllTrue (pairFst x) &&
    isValidList (pairSnd x) &&
    listNodup (pairSnd x) &&
    listAllWithEnv isValidEdge (encodePair (unaryToNat (pairFst x)) (pairSnd x))

theorem isValidGraph_iff (x : List Bool) :
    isValidGraph x = true ↔ ∃ G : GraphInst, x = encodeGraph G := by
  dsimp [isValidGraph]
  simp only [Bool.and_eq_true]
  constructor
  · rintro ⟨⟨⟨⟨hvp, hall⟩, hvl⟩, hnd⟩, hedges⟩
    rcases (isValidPair_iff_exists x).mp hvp with ⟨uVerts, eBits, rfl⟩
    simp only [pairFst_encodePair, pairSnd_encodePair] at hall hvl hnd hedges
    have hu : uVerts = List.replicate uVerts.length true := (isAllTrue_iff uVerts).mp hall
    rcases (isValidList_iff_exists eBits).mp hvl with ⟨L, rfl⟩
    rw [listNodup_encodeList, decide_eq_true_eq] at hnd
    rw [hu, unaryToNat_replicate, listAllWithEnv_encodeList, List.all_eq_true] at hedges
    have hL : ∀ b ∈ L, ∃ u v : ℕ, u < uVerts.length ∧ v < uVerts.length ∧ u < v ∧
        b = encodePair (natToBits u) (natToBits v) :=
      fun b hb => (isValidEdge_iff uVerts.length b).mp (hedges b hb)
    have hE_ex : ∃ E : List (ℕ × ℕ),
        (∀ e ∈ E, e.1 < uVerts.length ∧ e.2 < uVerts.length ∧ e.1 < e.2) ∧
        L = E.map (fun e => encodePair (natToBits e.1) (natToBits e.2)) := by
      clear hvp hall hvl hnd hedges hu
      induction L with
      | nil => exact ⟨[], by simp, rfl⟩
      | cons b bs ih =>
        rcases hL b (by simp) with ⟨u, v, hu1, hv1, huv, rfl⟩
        rcases ih (fun c hc => hL c (by simp [hc])) with ⟨E, hEwf, rfl⟩
        refine ⟨(u, v) :: E, fun e he => ?_, rfl⟩
        simp only [List.mem_cons] at he
        rcases he with rfl | he
        · exact ⟨hu1, hv1, huv⟩
        · exact hEwf e he
    rcases hE_ex with ⟨E, hEwf, rfl⟩
    have hEnodup : E.Nodup :=
      List.Nodup.of_map (f := fun e : ℕ × ℕ => encodePair (natToBits e.1) (natToBits e.2)) hnd
    refine ⟨⟨uVerts.length, E, hEnodup, hEwf⟩, ?_⟩
    simp only [encodeGraph, ← hu]
  · rintro ⟨G, rfl⟩
    refine ⟨⟨⟨⟨(isValidPair_iff_exists _).mpr ⟨_, _, rfl⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · simp only [encodeGraph, pairFst_encodePair]; exact (isAllTrue_iff _).mpr (by simp)
    · simp only [encodeGraph, pairSnd_encodePair]; exact (isValidList_iff_exists _).mpr ⟨_, rfl⟩
    · simp only [encodeGraph, pairSnd_encodePair, listNodup_encodeList, decide_eq_true_eq]
      exact G.edges_nodup.map (fun _ _ heq => encodeEdge_inj heq)
    · simp only [encodeGraph, pairFst_encodePair, pairSnd_encodePair, unaryToNat_replicate,
        listAllWithEnv_encodeList, List.all_eq_true, List.mem_map]
      rintro _ ⟨e, he, rfl⟩
      have hwf := G.edges_wf e he
      exact (isValidEdge_iff G.numVerts _).mpr ⟨e.1, e.2, hwf.1, hwf.2.1, hwf.2.2, rfl⟩

theorem isPolyTimeFn_isValidGraph :
    IsPolyTimeFn (fun x => [isValidGraph x]) := by
  have h1 := IsPolyTimeFn.id.isValidPair
  have h2 := IsPolyTimeFn.fst.isAllTrue
  have h3 := IsPolyTimeFn.snd.isValidList
  have h4 := IsPolyTimeFn.snd.listNodup
  have h5 := ((IsPolyTimeFn.fst.unaryToNat).pair IsPolyTimeFn.snd).comp
    (IsPolyTimeFn.listAllWithEnv isPolyTimeFn_isValidEdge)
  exact IsPolyTimeFn.boolAnd (IsPolyTimeFn.boolAnd (IsPolyTimeFn.boolAnd (IsPolyTimeFn.boolAnd h1 h2) h3) h4) h5

noncomputable def checkEdgeColor (q : List Bool) : Bool :=
  let w := pairFst q
  let e := pairSnd q
  !(listGetNat w (pairFst e) == listGetNat w (pairSnd e))

private theorem isPolyTimeFn_checkEdgeColor :
    IsPolyTimeFn (fun q => [checkEdgeColor q]) := by
  have hw := IsPolyTimeFn.fst
  have he := IsPolyTimeFn.snd
  exact IsPolyTimeFn.boolNot ((hw.listGetNat (he.comp IsPolyTimeFn.fst)).eq
    (hw.listGetNat (he.comp IsPolyTimeFn.snd)))

/-- Polynomial-time NP verifier for `Graph3ColorableLanguage` on `encodePair x w`. -/
noncomputable def graph3ColorableVerifier (z : List Bool) : Bool :=
  let x := pairFst z
  let w := pairSnd z
  isValidGraph x &&
    isValidList w &&
    decide (bitsToNat (listLength w) = bitsToNat (unaryToNat (pairFst x))) &&
    listAll (fun c => isCanonicalBits c &&
      decide (bitsToNat (natToBits (bitsToNat c + 1)) ≤ bitsToNat (natToBits 3))) w &&
    listAllWithEnv checkEdgeColor (encodePair w (pairSnd x))

private theorem ofFn_color_encodeList_length {n : ℕ} (χ : Fin n → Fin 3) :
    (encodeList (List.ofFn fun v : Fin n => natToBits (χ v).val)).length ≤ 6 * n := by
  rw [encodeList_length]
  calc
    (List.map (fun w => 2 * w.length + 2)
        (List.ofFn fun v : Fin n => natToBits (χ v).val)).sum
        = (List.ofFn fun v : Fin n => 2 * (natToBits (χ v).val).length + 2).sum := by
      simp [List.map_ofFn, Function.comp_def]
    _ ≤ (List.ofFn fun _ : Fin n => 6).sum := by
      rw [List.sum_ofFn, List.sum_ofFn]
      refine Finset.sum_le_sum fun v _ => ?_
      have hv : (χ v).val < 2 ^ 2 := by have := (χ v).isLt; omega
      have hl := natToBits_length_le 2 (χ v).val hv
      omega
    _ = 6 * n := by simp [mul_comm]

theorem graph3Colorable_inNP : InNP Graph3ColorableLanguage := by
  have hV : IsPolyTimeFn (fun z => [graph3ColorableVerifier z]) := by
    have hx := IsPolyTimeFn.fst
    have hw := IsPolyTimeFn.snd
    have h1 := hx.comp isPolyTimeFn_isValidGraph
    have h2 := hw.isValidList
    have h3 : IsPolyTimeFn (fun z => [decide (bitsToNat (listLength (pairSnd z)) =
        bitsToNat (unaryToNat (pairFst (pairFst z))))]) := by
      have h := hw.listLength.natEq (hx.comp IsPolyTimeFn.fst |>.unaryToNat)
      convert h using 3; simp
    have hColorOk : IsPolyTimeFn (fun c => [isCanonicalBits c &&
        decide (bitsToNat (natToBits (bitsToNat c + 1)) ≤ bitsToNat (natToBits 3))]) := by
      have hc1 := IsPolyTimeFn.id.isCanonicalBits
      have hAdd1 : IsPolyTimeFn (fun c => natToBits (bitsToNat c + 1)) := by
        have h := IsPolyTimeFn.id.natAdd (IsPolyTimeFn.const [true])
        convert h using 3; simp [bitsToNat]
      have hc2 := hAdd1.natLe (IsPolyTimeFn.const (natToBits 3))
      exact IsPolyTimeFn.boolAnd hc1 hc2
    have h4 := hw.comp (IsPolyTimeFn.listAll hColorOk)
    have h5 := (hw.pair (hx.comp IsPolyTimeFn.snd)).comp
      (IsPolyTimeFn.listAllWithEnv isPolyTimeFn_checkEdgeColor)
    exact IsPolyTimeFn.boolAnd
      (IsPolyTimeFn.boolAnd (IsPolyTimeFn.boolAnd (IsPolyTimeFn.boolAnd h1 h2) h3) h4) h5
  refine ⟨graph3ColorableVerifier, 6 * Polynomial.X, hV, fun x => ?_⟩
  constructor
  · rintro ⟨G, rfl, hcol⟩
    obtain ⟨χ, hχ⟩ := (G.colorable_three_iff).mp hcol
    let w := encodeList (List.ofFn fun v : Fin G.numVerts => natToBits (χ v).val)
    refine ⟨w, ?_, ?_⟩
    · have hwlen : w.length ≤ 6 * G.numVerts := ofFn_color_encodeList_length χ
      have hxlen : G.numVerts ≤ (encodeGraph G).length := by
        simp only [encodeGraph, encodePair_length, List.length_replicate]; omega
      simp only [Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
      omega
    · dsimp [graph3ColorableVerifier, w]
      simp only [pairFst_encodePair, pairSnd_encodePair, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨⟨⟨⟨(isValidGraph_iff _).mpr ⟨G, rfl⟩,
          (isValidList_iff_exists _).mpr ⟨_, rfl⟩⟩, ?_⟩, ?_⟩, ?_⟩
      · simp [encodeGraph, unaryToNat_replicate, listLength_encodeList]
      · simp only [listAll_encodeList, List.all_eq_true, List.mem_ofFn, Bool.and_eq_true,
          decide_eq_true_eq, bitsToNat_natToBits]
        rintro _ ⟨v, rfl⟩
        exact ⟨(isCanonicalBits_iff _).mpr (by simp [bitsToNat_natToBits]),
          by simp only [bitsToNat_natToBits]; have := (χ v).isLt; omega⟩
      · simp only [encodeGraph, pairSnd_encodePair, listAllWithEnv_encodeList, List.all_eq_true,
          List.mem_map]
        rintro _ ⟨e, he, rfl⟩
        have hwf := G.edges_wf e he
        dsimp [checkEdgeColor]
        simp only [pairFst_encodePair, pairSnd_encodePair, Bool.not_eq_true', beq_eq_false_iff_ne]
        rw [listGetNat_encodeList _ (by simp [hwf.1]), listGetNat_encodeList _ (by simp [hwf.2.1])]
        simp only [List.getElem_ofFn]
        intro heq
        have hval := congrArg bitsToNat heq
        simp only [bitsToNat_natToBits] at hval
        exact hχ e he hwf.1 hwf.2.1 (Fin.ext hval)
  · rintro ⟨w, _, hw⟩
    dsimp [graph3ColorableVerifier] at hw
    simp only [pairFst_encodePair, pairSnd_encodePair, Bool.and_eq_true, decide_eq_true_eq] at hw
    rcases hw with ⟨⟨⟨⟨hvx, hvw⟩, hlen⟩, hcols⟩, hedges⟩
    rcases (isValidGraph_iff x).mp hvx with ⟨G, rfl⟩
    rcases (isValidList_iff_exists w).mp hvw with ⟨W, rfl⟩
    simp only [encodeGraph, pairFst_encodePair, listLength_encodeList,
      unaryToNat_replicate, bitsToNat_natToBits] at hlen
    simp only [listAll_encodeList, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      bitsToNat_natToBits] at hcols
    let χ : Fin G.numVerts → Fin 3 := fun v =>
      ⟨bitsToNat (W[v.val]'(by omega)), (hcols _ (List.getElem_mem (by omega))).2⟩
    refine ⟨G, rfl, (G.colorable_three_iff).mpr ⟨χ, fun e he h1 h2 heq => ?_⟩⟩
    simp only [encodeGraph, pairSnd_encodePair, listAllWithEnv_encodeList, List.all_eq_true,
      List.mem_map] at hedges
    have hok := hedges _ ⟨e, he, rfl⟩
    dsimp [checkEdgeColor] at hok
    simp only [pairFst_encodePair, pairSnd_encodePair, Bool.not_eq_true', beq_eq_false_iff_ne] at hok
    rw [listGetNat_encodeList W (by omega), listGetNat_encodeList W (by omega)] at hok
    have hcan1 := (isCanonicalBits_iff _).mp (hcols _ (List.getElem_mem (by omega : e.1 < W.length))).1
    have hcan2 := (isCanonicalBits_iff _).mp (hcols _ (List.getElem_mem (by omega : e.2 < W.length))).1
    have hval : bitsToNat W[e.1] = bitsToNat W[e.2] := congrArg Fin.val heq
    apply hok
    rw [← hcan1, ← hcan2, hval]

end SourceProblems

/-! ## Section 3A: Shared Verifier Helpers (`wordDrop`, `pow2Unary`, `sardinasPattersonIsCode`, Kraft) -/

section TargetHelpers

open scoped ENNReal
open Computability

/-! ### `listCountWithEnv` and `listFilterWithEnv` output length bound -/

/-- Count elements of an encoded list satisfying `p (encodePair env x)`, returning `natToBits count`. -/
noncomputable def listCountWithEnv (p : List Bool → Bool) (z : List Bool) : List Bool :=
  listLength (listFilterWithEnv p z)

@[simp]
theorem listCountWithEnv_encodeList (p : List Bool → Bool) (env : List Bool) (L : List (List Bool)) :
    listCountWithEnv p (encodePair env (encodeList L)) =
      natToBits (L.countP (fun x => p (encodePair env x))) := by
  simp only [listCountWithEnv, listFilterWithEnv_encodeList, listLength_encodeList,
    List.countP_eq_length_filter]

theorem IsPolyTimeFn.listCountWithEnv {p : List Bool → Bool} (hp : IsPolyTimeFn (fun x => [p x])) :
    IsPolyTimeFn (listCountWithEnv p) :=
  (IsPolyTimeFn.listFilterWithEnv hp).listLength

theorem encodeList_filter_length_le (p : List Bool → Bool) (L : List (List Bool)) :
    (encodeList (L.filter p)).length ≤ (encodeList L).length := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.filter_cons]
    by_cases hx : p x = true
    · simp only [hx, ↓reduceIte, encodeList_cons, List.length_cons, encodePair_length]
      omega
    · have hxf : p x = false := Bool.eq_false_iff.mpr hx
      simp only [hxf, Bool.false_eq_true, ↓reduceIte, encodeList_cons, List.length_cons,
        encodePair_length]
      omega

noncomputable def natAdd (a b : List Bool) : List Bool :=
  natToBits (bitsToNat a + bitsToNat b)

noncomputable def natMul (a b : List Bool) : List Bool :=
  natToBits (bitsToNat a * bitsToNat b)

theorem isCanonicalBits_natAdd (a b : List Bool) : isCanonicalBits (natAdd a b) = true :=
  (isCanonicalBits_iff _).mpr (by simp [natAdd, bitsToNat_natToBits])

@[simp]
theorem bitsToNat_natAdd (a b : List Bool) : bitsToNat (natAdd a b) = bitsToNat a + bitsToNat b := by
  simp [natAdd, bitsToNat_natToBits]

@[simp]
theorem natAdd_bits (a b : List Bool) : natAdd a b = natToBits (bitsToNat a + bitsToNat b) := rfl

@[simp]
theorem natMul_bits (a b : List Bool) : natMul a b = natToBits (bitsToNat a * bitsToNat b) := rfl

/-! ### `isWordPrefix` and `wordDrop` -/

def wordPrefCond (s : List Bool) : Bool :=
  !(pairFst s).isEmpty && !(pairSnd s).isEmpty &&
    ((pairFst s).headD false == (pairSnd s).headD false)

def wordPrefStep (s : List Bool) : List Bool :=
  encodePair (pairFst s).tail (pairSnd s).tail

private theorem wordPref_loop_term :
    ∀ (k : ℕ) (s : List Bool), (pairFst s).length ≤ k →
      wordPrefCond (boundedLoopAux wordPrefCond wordPrefStep k s) = false
  | k, s, hk => by
    by_cases hc : wordPrefCond s = true
    · have hne : pairFst s ≠ [] := by
        intro h0; simp [wordPrefCond, h0] at hc
      rcases Nat.exists_eq_succ_of_ne_zero (by
        have := List.length_pos_of_ne_nil hne; omega : k ≠ 0) with ⟨k', rfl⟩
      rw [boundedLoopAux, hc]
      simp only [↓reduceIte]
      apply wordPref_loop_term k' (wordPrefStep s)
      simp only [wordPrefStep, pairFst_encodePair, List.length_tail]
      have := List.length_pos_of_ne_nil hne; omega
    · have hcf := Bool.eq_false_iff.mpr hc
      rw [boundedLoopAux_of_false hcf]
      exact hcf

private theorem wordPref_loop_len :
    ∀ (k : ℕ) (s : List Bool),
      (boundedLoopAux wordPrefCond wordPrefStep k s).length ≤ s.length
  | 0, s => by simp [boundedLoopAux]
  | k + 1, s => by
    by_cases hc : wordPrefCond s = true
    · have hne1 : pairFst s ≠ [] := by intro h0; simp [wordPrefCond, h0] at hc
      have hne2 : pairSnd s ≠ [] := by intro h0; simp [wordPrefCond, h0] at hc
      rw [boundedLoopAux, hc]
      simp only [↓reduceIte]
      have ih := wordPref_loop_len k (wordPrefStep s)
      have hs1 : (wordPrefStep s).length ≤ s.length := by
        cases hp : decodePair s with
        | none => simp [wordPrefCond, pairFst, hp] at hc
        | some p =>
          have hsp := decodePair_eq_some hp
          have hpf : pairFst s = p.1 := by simp [pairFst, hp]
          have hps : pairSnd s = p.2 := by simp [pairSnd, hp]
          have hp1 : 0 < p.1.length := by rw [← hpf]; exact List.length_pos_of_ne_nil hne1
          have hp2 : 0 < p.2.length := by rw [← hps]; exact List.length_pos_of_ne_nil hne2
          dsimp [wordPrefStep]
          rw [hpf, hps, hsp, encodePair_length, encodePair_length]
          simp only [List.length_tail]
          omega
      exact le_trans ih hs1
    · simp [boundedLoopAux, Bool.eq_false_iff.mpr hc]

private theorem wordPref_loop_spec :
    ∀ (u v : List Bool) (k : ℕ), u.length ≤ k →
      let res := boundedLoopAux wordPrefCond wordPrefStep k (encodePair u v)
      (pairFst res).isEmpty = u.isPrefixOf v ∧
        (u <+: v → pairSnd res = v.drop u.length)
  | [], v, k, _ => by
    have hc : wordPrefCond (encodePair [] v) = false := by simp [wordPrefCond]
    rw [boundedLoopAux_of_false hc]
    simp
  | a :: u, [], k, _ => by
    have hc : wordPrefCond (encodePair (a :: u) []) = false := by simp [wordPrefCond]
    rw [boundedLoopAux_of_false hc]
    simp
  | a :: u, b :: v, k, hk => by
    rcases Nat.exists_eq_succ_of_ne_zero (by simp at hk; omega : k ≠ 0) with ⟨k', rfl⟩
    by_cases hab : a = b
    · subst hab
      have hc : wordPrefCond (encodePair (a :: u) (a :: v)) = true := by
        simp [wordPrefCond]
      rw [boundedLoopAux, hc]
      simp only [↓reduceIte, wordPrefStep, pairFst_encodePair, pairSnd_encodePair, List.tail_cons]
      have ih := wordPref_loop_spec u v k' (by simp at hk; omega)
      refine ⟨?_, ?_⟩
      · simpa [List.isPrefixOf] using ih.1
      · intro hpref
        have hpref' : u <+: v := by
          rcases hpref with ⟨t, ht⟩
          exact ⟨t, by simpa using ht⟩
        simpa using ih.2 hpref'
    · have hc : wordPrefCond (encodePair (a :: u) (b :: v)) = false := by
        simp [wordPrefCond, hab]
      rw [boundedLoopAux_of_false hc]
      simp only [pairFst_encodePair, List.isEmpty_cons, List.isPrefixOf_cons_cons]
      refine ⟨by simp [hab], fun hpref => ?_⟩
      rcases hpref with ⟨t, ht⟩
      simp only [List.cons_append, List.cons.injEq] at ht
      exact False.elim (hab ht.1)

noncomputable def wordPrefLoop (z : List Bool) : List Bool :=
  boundedLoopFn wordPrefCond wordPrefStep Polynomial.X z

/-- Decide `u.isPrefixOf v` given `encodePair u v`. -/
noncomputable def isWordPrefix (z : List Bool) : Bool :=
  (pairFst (wordPrefLoop z)).isEmpty

/-- Compute `v.drop u.length` (when `u <+: v`) given `encodePair u v`. -/
noncomputable def wordDrop (z : List Bool) : List Bool :=
  pairSnd (wordPrefLoop z)

@[simp]
theorem isWordPrefix_encodePair (u v : List Bool) :
    isWordPrefix (encodePair u v) = u.isPrefixOf v := by
  dsimp [isWordPrefix, wordPrefLoop, boundedLoopFn]
  have hle : u.length ≤ (encodePair u v).length := by simp [encodePair_length]; omega
  simpa [Polynomial.eval_X] using (wordPref_loop_spec u v _ hle).1

theorem wordDrop_encodePair {u v : List Bool} (h : u <+: v) :
    wordDrop (encodePair u v) = v.drop u.length := by
  dsimp [wordDrop, wordPrefLoop, boundedLoopFn]
  have hle : u.length ≤ (encodePair u v).length := by simp [encodePair_length]; omega
  simpa [Polynomial.eval_X] using (wordPref_loop_spec u v _ hle).2 h

theorem isPolyTimeFn_wordPrefLoop : IsPolyTimeFn wordPrefLoop := by
  have hHeadEq : IsPolyTimeFn (fun s => [(pairFst s).headD false == (pairSnd s).headD false]) := by
    have h := (IsPolyTimeFn.fst.headD false).eq (IsPolyTimeFn.snd.headD false)
    convert h using 3
    cases (pairFst _).headD false <;> cases (pairSnd _).headD false <;> rfl
  have hCond : IsPolyTimeFn (fun s => [wordPrefCond s]) :=
    IsPolyTimeFn.boolAnd
      (IsPolyTimeFn.boolAnd (IsPolyTimeFn.boolNot IsPolyTimeFn.fst.isEmpty)
        (IsPolyTimeFn.boolNot IsPolyTimeFn.snd.isEmpty))
      hHeadEq
  have hStep : IsPolyTimeFn wordPrefStep :=
    IsPolyTimeFn.fst.tail.pair IsPolyTimeFn.snd.tail
  refine IsPolyTimeFn.boundedLoop hCond hStep Polynomial.X Polynomial.X ?_ ?_
  · intro s
    simpa [Polynomial.eval_X] using wordPref_loop_term s.length s (pairFst_length_le s)
  · intro s k _
    simpa [Polynomial.eval_X] using wordPref_loop_len k s

theorem isPolyTimeFn_isWordPrefix : IsPolyTimeFn (fun z => [isWordPrefix z]) :=
  IsPolyTimeFn.isEmpty (isPolyTimeFn_wordPrefLoop.comp IsPolyTimeFn.fst)

theorem IsPolyTimeFn.isWordPrefix {f g : List Bool → List Bool}
    (hf : IsPolyTimeFn f) (hg : IsPolyTimeFn g) :
    IsPolyTimeFn (fun x => [ComplexityFMCInclusion.isWordPrefix (encodePair (f x) (g x))]) :=
  (hf.pair hg).comp isPolyTimeFn_isWordPrefix

theorem isPolyTimeFn_wordDrop : IsPolyTimeFn wordDrop :=
  isPolyTimeFn_wordPrefLoop.comp IsPolyTimeFn.snd

theorem IsPolyTimeFn.wordDrop {f g : List Bool → List Bool}
    (hf : IsPolyTimeFn f) (hg : IsPolyTimeFn g) :
    IsPolyTimeFn (fun x => ComplexityFMCInclusion.wordDrop (encodePair (f x) (g x))) :=
  (hf.pair hg).comp isPolyTimeFn_wordDrop

/-! ### `bitsLength`, `natMax`, `listSumNat`, `natToUnaryBounded`, `pow2Unary` -/

/-- Binary length `natToBits w.length` of a bit-list `w`. -/
noncomputable def bitsLength (w : List Bool) : List Bool :=
  unaryToNat (List.replicate w.length true)

@[simp]
theorem bitsLength_eq (w : List Bool) : bitsLength w = natToBits w.length := by
  simp [bitsLength]

theorem isPolyTimeFn_bitsLength : IsPolyTimeFn bitsLength :=
  isPolyTimeFn_unaryX.unaryToNat

theorem IsPolyTimeFn.bitsLength {f : List Bool → List Bool} (hf : IsPolyTimeFn f) :
    IsPolyTimeFn (fun x => bitsLength (f x)) :=
  hf.comp isPolyTimeFn_bitsLength

/-- Maximum of two binary natural numbers. -/
noncomputable def natMax (a b : List Bool) : List Bool :=
  if decide (bitsToNat a ≤ bitsToNat b) then b else a

theorem natMax_canonical {a b : List Bool} :
    bitsToNat (natMax a b) = max (bitsToNat a) (bitsToNat b) := by
  dsimp [natMax]
  split_ifs with h
  · simp only [decide_eq_true_eq] at h
    exact (max_eq_right h).symm
  · simp only [decide_eq_true_eq] at h
    exact (max_eq_left (by omega)).symm

theorem IsPolyTimeFn.natMax {f g : List Bool → List Bool} (hf : IsPolyTimeFn f) (hg : IsPolyTimeFn g) :
    IsPolyTimeFn (fun x => ComplexityFMCInclusion.natMax (f x) (g x)) :=
  IsPolyTimeFn.ite (hf.natLe hg) hg hf

theorem natToBits_add_length_le (a b : List Bool) :
    (natToBits (bitsToNat a + bitsToNat b)).length ≤ max a.length b.length + 1 := by
  apply natToBits_length_le
  have ha := bitsToNat_lt_two_pow a
  have hb := bitsToNat_lt_two_pow b
  have h1 : 2 ^ a.length ≤ 2 ^ max a.length b.length :=
    Nat.pow_le_pow_right (by omega) (le_max_left _ _)
  have h2 : 2 ^ b.length ≤ 2 ^ max a.length b.length :=
    Nat.pow_le_pow_right (by omega) (le_max_right _ _)
  rw [pow_succ']
  omega

def listSumStep (s : List Bool) : List Bool :=
  encodePair (listTail (pairFst s)) (natToBits (bitsToNat (pairSnd s) + bitsToNat (listHead (pairFst s))))

private theorem listSum_loop_term :
    ∀ (k : ℕ) (s : List Bool), (pairFst s).length ≤ k →
      listRevCond (boundedLoopAux listRevCond listSumStep k s) = false
  | k, s, hk => by
    by_cases hc : listRevCond s = true
    · have hne : pairFst s ≠ [] := by intro h0; simp [listRevCond, h0] at hc
      rcases Nat.exists_eq_succ_of_ne_zero (by
        have := List.length_pos_of_ne_nil hne; omega : k ≠ 0) with ⟨k', rfl⟩
      rw [boundedLoopAux, hc]
      simp only [↓reduceIte]
      apply listSum_loop_term k' (listSumStep s)
      simp only [listSumStep, pairFst_encodePair]
      have hlt := listTail_length_lt hne
      omega
    · have hcf := Bool.eq_false_iff.mpr hc
      rw [boundedLoopAux_of_false hcf]
      exact hcf

private theorem listSum_loop_len :
    ∀ (k : ℕ) (s : List Bool),
      (boundedLoopAux listRevCond listSumStep k s).length ≤
        max s.length (2 * (pairFst s).length + 1 + (max (pairSnd s).length (pairFst s).length + k))
  | 0, s => by simp [boundedLoopAux]
  | k + 1, s => by
    by_cases hc : listRevCond s = true
    · have hne : pairFst s ≠ [] := by intro h0; simp [listRevCond, h0] at hc
      rw [boundedLoopAux, hc]
      simp only [↓reduceIte]
      let s₁ := listSumStep s
      have ih := listSum_loop_len k s₁
      have hcur : (pairFst s₁).length ≤ (pairFst s).length := by
        dsimp [s₁, listSumStep]; simp only [pairFst_encodePair]
        exact (listTail_length_lt hne).le
      have hhead : (listHead (pairFst s)).length ≤ (pairFst s).length :=
        (listHead_length_lt hne).le
      have hacc : (pairSnd s₁).length ≤ max (pairSnd s).length (pairFst s).length + 1 := by
        dsimp [s₁, listSumStep]; simp only [pairSnd_encodePair]
        have := natToBits_add_length_le (pairSnd s) (listHead (pairFst s))
        omega
      have hs₁_len : s₁.length ≤ 2 * (pairFst s).length + 1 +
          (max (pairSnd s).length (pairFst s).length + (k + 1)) := by
        dsimp [s₁, listSumStep]; rw [encodePair_length]
        dsimp [s₁, listSumStep] at hcur hacc
        simp only [pairFst_encodePair, pairSnd_encodePair] at hcur hacc
        omega
      have hmax : max (pairSnd s₁).length (pairFst s₁).length + k ≤
          max (pairSnd s).length (pairFst s).length + (k + 1) := by
        omega
      change (boundedLoopAux listRevCond listSumStep k s₁).length ≤ _
      omega
    · simp [boundedLoopAux, Bool.eq_false_iff.mpr hc]

private theorem listSum_loop_encodeList (L : List (List Bool)) (acc : ℕ) :
    ∀ (k : ℕ), (encodeList L).length ≤ k →
      pairSnd (boundedLoopAux listRevCond listSumStep k
        (encodePair (encodeList L) (natToBits acc))) =
        natToBits (acc + (L.map bitsToNat).sum) := by
  induction L generalizing acc with
  | nil =>
    intro k _
    rw [encodeList_nil, boundedLoopAux_of_false (by simp [listRevCond])]
    simp
  | cons x xs ih =>
    intro k hk
    rcases Nat.exists_eq_succ_of_ne_zero (by simp at hk; omega : k ≠ 0) with ⟨k', rfl⟩
    have hc : listRevCond (encodePair (encodeList (x :: xs)) (natToBits acc)) = true := by
      simp [listRevCond]
    rw [boundedLoopAux, hc]
    simp only [↓reduceIte, listSumStep, pairFst_encodePair, pairSnd_encodePair,
      listTail_encodeList_cons, listHead_encodeList_cons, bitsToNat_natToBits]
    have hk' : (encodeList xs).length ≤ k' := by
      simp only [encodeList_cons, List.length_cons, encodePair_length] at hk; omega
    rw [ih (acc + bitsToNat x) k' hk']
    simp only [List.map_cons, List.sum_cons, Nat.add_assoc]

/-- Sum a list of binary natural numbers (`listSumNat (encodeList L) = natToBits (L.map bitsToNat).sum`). -/
noncomputable def listSumNat (z : List Bool) : List Bool :=
  pairSnd (boundedLoopFn listRevCond listSumStep Polynomial.X (encodePair z []))

@[simp]
theorem listSumNat_encodeList (L : List (List Bool)) :
    listSumNat (encodeList L) = natToBits (L.map bitsToNat).sum := by
  dsimp [listSumNat, boundedLoopFn]
  have hle : (encodeList L).length ≤ (encodePair (encodeList L) []).length := by
    simp only [encodePair_length, List.length_nil]; omega
  simp only [Polynomial.eval_X]
  have hr := listSum_loop_encodeList L 0 _ hle
  simpa [natToBits] using hr

theorem isPolyTimeFn_listSumNat : IsPolyTimeFn listSumNat := by
  have hCond : IsPolyTimeFn (fun s => [listRevCond s]) :=
    IsPolyTimeFn.boolNot IsPolyTimeFn.fst.isEmpty
  have hStep : IsPolyTimeFn listSumStep :=
    IsPolyTimeFn.fst.listTail.pair (IsPolyTimeFn.snd.natAdd IsPolyTimeFn.fst.listHead)
  have hLoop : IsPolyTimeFn (boundedLoopFn listRevCond listSumStep Polynomial.X) := by
    refine IsPolyTimeFn.boundedLoop hCond hStep Polynomial.X (4 * Polynomial.X + 1) ?_ ?_
    · intro s
      simpa [Polynomial.eval_X] using listSum_loop_term s.length s (pairFst_length_le s)
    · intro s k hk
      simp only [Polynomial.eval_X] at hk
      have hb := listSum_loop_len k s
      have h1 := pairFst_length_le s
      have h2 := pairSnd_length_le s
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
        Polynomial.eval_X, Polynomial.eval_one]
      omega
  exact ((IsPolyTimeFn.id.pair (IsPolyTimeFn.const [])).comp hLoop).comp IsPolyTimeFn.snd

theorem IsPolyTimeFn.listSumNat {f : List Bool → List Bool} (hf : IsPolyTimeFn f) :
    IsPolyTimeFn (fun x => listSumNat (f x)) :=
  hf.comp isPolyTimeFn_listSumNat

def natToUnaryCond (s : List Bool) : Bool :=
  !(pairFst s).isEmpty &&
    !(decide (bitsToNat (pairFst (pairSnd s)) ≤ bitsToNat (pairFst (pairSnd (pairSnd s)))))

def natToUnaryStep (s : List Bool) : List Bool :=
  let rem := pairFst s
  let kBits := pairFst (pairSnd s)
  let cBits := pairFst (pairSnd (pairSnd s))
  let acc := pairSnd (pairSnd (pairSnd s))
  encodePair rem.tail (encodePair kBits (encodePair (natToBits (bitsToNat cBits + 1)) (true :: acc)))

private theorem natToUnary_loop_term :
    ∀ (k : ℕ) (s : List Bool), (pairFst s).length ≤ k →
      natToUnaryCond (boundedLoopAux natToUnaryCond natToUnaryStep k s) = false
  | k, s, hk => by
    by_cases hc : natToUnaryCond s = true
    · have hne : pairFst s ≠ [] := by intro h0; simp [natToUnaryCond, h0] at hc
      rcases Nat.exists_eq_succ_of_ne_zero (by
        have := List.length_pos_of_ne_nil hne; omega : k ≠ 0) with ⟨k', rfl⟩
      rw [boundedLoopAux, hc]
      simp only [↓reduceIte]
      apply natToUnary_loop_term k' (natToUnaryStep s)
      simp only [natToUnaryStep, pairFst_encodePair, List.length_tail]
      have := List.length_pos_of_ne_nil hne; omega
    · have hcf := Bool.eq_false_iff.mpr hc
      rw [boundedLoopAux_of_false hcf]
      exact hcf

private theorem natToUnary_loop_len :
    ∀ (k : ℕ) (s : List Bool),
      (boundedLoopAux natToUnaryCond natToUnaryStep k s).length ≤
        max s.length (2 * (pairFst s).length + 1 +
          (2 * (pairFst (pairSnd s)).length + 1 +
            (2 * ((pairFst (pairSnd (pairSnd s))).length + k) + 1 +
              ((pairSnd (pairSnd (pairSnd s))).length + k))))
  | 0, s => by simp [boundedLoopAux]
  | k + 1, s => by
    by_cases hc : natToUnaryCond s = true
    · have hne : pairFst s ≠ [] := by intro h0; simp [natToUnaryCond, h0] at hc
      rw [boundedLoopAux, hc]
      simp only [↓reduceIte]
      let s₁ := natToUnaryStep s
      have ih := natToUnary_loop_len k s₁
      have hrem : (pairFst s₁).length ≤ (pairFst s).length := by
        dsimp [s₁, natToUnaryStep]; simp only [pairFst_encodePair, List.length_tail]; omega
      have hkbits : (pairFst (pairSnd s₁)).length = (pairFst (pairSnd s)).length := by
        dsimp [s₁, natToUnaryStep]; simp only [pairSnd_encodePair, pairFst_encodePair]
      have hcbits : (pairFst (pairSnd (pairSnd s₁))).length ≤
          (pairFst (pairSnd (pairSnd s))).length + 1 := by
        dsimp [s₁, natToUnaryStep]; simp only [pairSnd_encodePair, pairFst_encodePair]
        exact natToBits_add_one_length_le _
      have hacc : (pairSnd (pairSnd (pairSnd s₁))).length =
          (pairSnd (pairSnd (pairSnd s))).length + 1 := by
        dsimp [s₁, natToUnaryStep]; simp only [pairSnd_encodePair, List.length_cons]
      have hs₁_len : s₁.length ≤ 2 * (pairFst s).length + 1 +
          (2 * (pairFst (pairSnd s)).length + 1 +
            (2 * ((pairFst (pairSnd (pairSnd s))).length + (k + 1)) + 1 +
              ((pairSnd (pairSnd (pairSnd s))).length + (k + 1)))) := by
        dsimp [s₁, natToUnaryStep]; rw [encodePair_length, encodePair_length, encodePair_length]
        dsimp [s₁, natToUnaryStep] at hrem hkbits hcbits hacc
        simp only [pairFst_encodePair, pairSnd_encodePair] at hrem hkbits hcbits hacc
        omega
      rw [hkbits] at ih
      change (boundedLoopAux natToUnaryCond natToUnaryStep k s₁).length ≤ _
      omega
    · simp [boundedLoopAux, Bool.eq_false_iff.mpr hc]

private theorem natToUnary_loop_spec :
    ∀ (b m : ℕ) (kBits : List Bool) (k : ℕ), b ≤ k → m ≤ bitsToNat kBits →
      pairSnd (pairSnd (pairSnd (boundedLoopAux natToUnaryCond natToUnaryStep k
        (encodePair (List.replicate b true)
          (encodePair kBits (encodePair (natToBits m) (List.replicate m true))))))) =
        List.replicate (min (b + m) (bitsToNat kBits)) true
  | 0, m, kBits, k, _, hm => by
    have hc : natToUnaryCond (encodePair (List.replicate 0 true)
        (encodePair kBits (encodePair (natToBits m) (List.replicate m true)))) = false := by
      simp [natToUnaryCond]
    rw [boundedLoopAux_of_false hc]
    simp only [pairSnd_encodePair, Nat.zero_add, Nat.min_eq_left hm]
  | b + 1, m, kBits, k, hbk, hm => by
    by_cases hlt : m < bitsToNat kBits
    · rcases Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0) with ⟨k', rfl⟩
      have hc : natToUnaryCond (encodePair (List.replicate (b + 1) true)
          (encodePair kBits (encodePair (natToBits m) (List.replicate m true)))) = true := by
        simp [natToUnaryCond, List.replicate_succ, bitsToNat_natToBits]
        omega
      rw [boundedLoopAux, hc]
      simp only [↓reduceIte, natToUnaryStep, pairFst_encodePair, pairSnd_encodePair,
        List.replicate_succ, List.tail_cons, bitsToNat_natToBits]
      have hrep : true :: List.replicate m true = List.replicate (m + 1) true := by
        simp [List.replicate_succ]
      rw [hrep]
      rw [natToUnary_loop_spec b (m + 1) kBits k' (by omega) (by omega)]
      congr 1; omega
    · have hc : natToUnaryCond (encodePair (List.replicate (b + 1) true)
          (encodePair kBits (encodePair (natToBits m) (List.replicate m true)))) = false := by
        simp [natToUnaryCond, List.replicate_succ, bitsToNat_natToBits]
        omega
      rw [boundedLoopAux_of_false hc]
      simp only [pairSnd_encodePair]
      have heq : m = bitsToNat kBits := by omega
      subst heq
      congr 1; omega

/-- Given `encodePair B_unary kBits`, return `List.replicate (min B_unary.length (bitsToNat kBits)) true`. -/
noncomputable def natToUnaryBounded (z : List Bool) : List Bool :=
  pairSnd (pairSnd (pairSnd (boundedLoopFn natToUnaryCond natToUnaryStep Polynomial.X
    (encodePair (List.replicate (pairFst z).length true)
      (encodePair (pairSnd z) (encodePair [] []))))))

@[simp]
theorem natToUnaryBounded_encodePair (B kBits : List Bool) :
    natToUnaryBounded (encodePair B kBits) =
      List.replicate (min B.length (bitsToNat kBits)) true := by
  dsimp [natToUnaryBounded, boundedLoopFn]
  have hle : B.length ≤ (encodePair (List.replicate B.length true)
      (encodePair kBits (encodePair [] []))).length := by
    simp only [encodePair_length, List.length_replicate]; omega
  simp only [pairFst_encodePair, pairSnd_encodePair, Polynomial.eval_X]
  have hr := natToUnary_loop_spec B.length 0 kBits _ (by simpa using hle) (Nat.zero_le _)
  simpa [natToBits] using hr

theorem isPolyTimeFn_natToUnaryBounded : IsPolyTimeFn natToUnaryBounded := by
  have hCond : IsPolyTimeFn (fun s => [natToUnaryCond s]) :=
    IsPolyTimeFn.boolAnd (IsPolyTimeFn.boolNot IsPolyTimeFn.fst.isEmpty)
      (IsPolyTimeFn.boolNot
        ((IsPolyTimeFn.snd.comp IsPolyTimeFn.fst).natLe
          (IsPolyTimeFn.snd.comp (IsPolyTimeFn.snd.comp IsPolyTimeFn.fst))))
  have hStep : IsPolyTimeFn natToUnaryStep := by
    have hrem := IsPolyTimeFn.fst
    have hk := IsPolyTimeFn.snd.comp IsPolyTimeFn.fst
    have hc := IsPolyTimeFn.snd.comp (IsPolyTimeFn.snd.comp IsPolyTimeFn.fst)
    have hacc := IsPolyTimeFn.snd.comp (IsPolyTimeFn.snd.comp IsPolyTimeFn.snd)
    have hc1 : IsPolyTimeFn (fun s => natToBits (bitsToNat (pairFst (pairSnd (pairSnd s))) + 1)) := by
      have h := hc.natAdd (IsPolyTimeFn.const [true])
      convert h using 3; simp [bitsToNat]
    exact hrem.tail.pair (hk.pair (hc1.pair (hacc.cons true)))
  have hLoop : IsPolyTimeFn (boundedLoopFn natToUnaryCond natToUnaryStep Polynomial.X) := by
    refine IsPolyTimeFn.boundedLoop hCond hStep Polynomial.X (10 * Polynomial.X + 3) ?_ ?_
    · intro s
      simpa [Polynomial.eval_X] using natToUnary_loop_term s.length s (pairFst_length_le s)
    · intro s k hk
      simp only [Polynomial.eval_X] at hk
      have hb := natToUnary_loop_len k s
      have h1 := pairFst_length_le s
      have h2 := pairFst_length_le (pairSnd s) |>.trans (pairSnd_length_le s)
      have h3 := pairFst_length_le (pairSnd (pairSnd s)) |>.trans
        ((pairSnd_length_le (pairSnd s)).trans (pairSnd_length_le s))
      have h4 := pairSnd_length_le (pairSnd (pairSnd s)) |>.trans
        ((pairSnd_length_le (pairSnd s)).trans (pairSnd_length_le s))
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
        Polynomial.eval_X]
      omega
  have hInit : IsPolyTimeFn (fun z => encodePair (List.replicate (pairFst z).length true)
      (encodePair (pairSnd z) (encodePair [] []))) :=
    (IsPolyTimeFn.fst.comp isPolyTimeFn_unaryX).pair
      (IsPolyTimeFn.snd.pair (IsPolyTimeFn.const (encodePair [] [])))
  exact ((hInit.comp hLoop).comp IsPolyTimeFn.snd).comp (IsPolyTimeFn.snd.comp IsPolyTimeFn.snd)

theorem IsPolyTimeFn.natToUnaryBounded {f g : List Bool → List Bool}
    (hf : IsPolyTimeFn f) (hg : IsPolyTimeFn g) :
    IsPolyTimeFn (fun x => ComplexityFMCInclusion.natToUnaryBounded (encodePair (f x) (g x))) :=
  (hf.pair hg).comp isPolyTimeFn_natToUnaryBounded

def pow2UnaryStep (s : List Bool) : List Bool :=
  encodePair (pairFst s).tail (false :: pairSnd s)

private theorem pow2Unary_loop_term :
    ∀ (k : ℕ) (s : List Bool), (pairFst s).length ≤ k →
      listRevCond (boundedLoopAux listRevCond pow2UnaryStep k s) = false
  | k, s, hk => by
    by_cases hc : listRevCond s = true
    · have hne : pairFst s ≠ [] := by intro h0; simp [listRevCond, h0] at hc
      rcases Nat.exists_eq_succ_of_ne_zero (by
        have := List.length_pos_of_ne_nil hne; omega : k ≠ 0) with ⟨k', rfl⟩
      rw [boundedLoopAux, hc]
      simp only [↓reduceIte]
      apply pow2Unary_loop_term k' (pow2UnaryStep s)
      simp only [pow2UnaryStep, pairFst_encodePair, List.length_tail]
      have := List.length_pos_of_ne_nil hne; omega
    · have hcf := Bool.eq_false_iff.mpr hc
      rw [boundedLoopAux_of_false hcf]
      exact hcf

private theorem pow2Unary_loop_len :
    ∀ (k : ℕ) (s : List Bool),
      (boundedLoopAux listRevCond pow2UnaryStep k s).length ≤
        max s.length (2 * ((pairFst s).length + (pairSnd s).length) + 1)
  | 0, s => by simp [boundedLoopAux]
  | k + 1, s => by
    by_cases hc : listRevCond s = true
    · have hne : pairFst s ≠ [] := by intro h0; simp [listRevCond, h0] at hc
      rw [boundedLoopAux, hc]
      simp only [↓reduceIte]
      have ih := pow2Unary_loop_len k (pow2UnaryStep s)
      have hsum : (pairFst (pow2UnaryStep s)).length + (pairSnd (pow2UnaryStep s)).length ≤
          (pairFst s).length + (pairSnd s).length := by
        dsimp [pow2UnaryStep]; simp only [pairFst_encodePair, pairSnd_encodePair,
          List.length_tail, List.length_cons]
        have := List.length_pos_of_ne_nil hne; omega
      have hs1 : (pow2UnaryStep s).length ≤
          2 * ((pairFst s).length + (pairSnd s).length) + 1 := by
        dsimp [pow2UnaryStep]; rw [encodePair_length]
        simp only [List.length_tail, List.length_cons]
        have := List.length_pos_of_ne_nil hne; omega
      omega
    · simp [boundedLoopAux, Bool.eq_false_iff.mpr hc]

private theorem replicate_append_singleton {α : Type*} (a : α) :
    ∀ n : ℕ, List.replicate n a ++ [a] = a :: List.replicate n a
  | 0 => rfl
  | n + 1 => by simp [List.replicate_succ, replicate_append_singleton a n]

private theorem pow2Unary_loop_spec :
    ∀ (n : ℕ) (acc : List Bool) (k : ℕ), n ≤ k →
      pairSnd (boundedLoopAux listRevCond pow2UnaryStep k
        (encodePair (List.replicate n true) acc)) =
        List.replicate n false ++ acc
  | 0, acc, k, _ => by
    rw [List.replicate_zero, boundedLoopAux_of_false (by simp [listRevCond])]
    simp
  | n + 1, acc, k, hk => by
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0) with ⟨k', rfl⟩
    have hc : listRevCond (encodePair (List.replicate (n + 1) true) acc) = true := by
      simp [listRevCond, List.replicate_succ]
    rw [boundedLoopAux, hc]
    simp only [↓reduceIte, pow2UnaryStep, pairFst_encodePair, pairSnd_encodePair,
      List.replicate_succ, List.tail_cons]
    rw [pow2Unary_loop_spec n (false :: acc) k' (by omega),
      ← List.singleton_append, ← List.append_assoc, replicate_append_singleton, List.cons_append]

theorem natToBits_two_pow : ∀ k : ℕ, natToBits (2 ^ k) = List.replicate k false ++ [true]
  | 0 => by
    rw [pow_zero, natToBits.eq_def]
    dsimp
    rw [natToBits.eq_def]
    simp
  | k + 1 => by
    have ih := natToBits_two_pow k
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
    have hpos : 2 ^ (k + 1) ≠ 0 := by positivity
    have hmod_eq : 2 ^ (k + 1) % 2 = 0 := by rw [hpow]; omega
    have hdiv_eq : 2 ^ (k + 1) / 2 = 2 ^ k := by rw [hpow]; omega
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos
    rw [hm, natToBits.eq_def]
    dsimp
    have hm1 : m + 1 = 2 ^ (k + 1) := hm.symm
    rw [hm1, hmod_eq, hdiv_eq, ih]
    simp [List.replicate_succ]

/-- Compute `natToBits (2 ^ u.length)` from any `u : List Bool`. -/
noncomputable def pow2Unary (u : List Bool) : List Bool :=
  pairSnd (boundedLoopFn listRevCond pow2UnaryStep Polynomial.X
    (encodePair (List.replicate u.length true) [true]))

@[simp]
theorem pow2Unary_eq (u : List Bool) : pow2Unary u = natToBits (2 ^ u.length) := by
  dsimp [pow2Unary, boundedLoopFn]
  have hle : u.length ≤ (encodePair (List.replicate u.length true) [true]).length := by
    simp only [encodePair_length, List.length_replicate, List.length_cons, List.length_nil]; omega
  simp only [Polynomial.eval_X]
  rw [pow2Unary_loop_spec u.length [true] _ hle, ← natToBits_two_pow]

theorem isPolyTimeFn_pow2Unary : IsPolyTimeFn pow2Unary := by
  have hCond : IsPolyTimeFn (fun s => [listRevCond s]) :=
    IsPolyTimeFn.boolNot IsPolyTimeFn.fst.isEmpty
  have hStep : IsPolyTimeFn pow2UnaryStep :=
    IsPolyTimeFn.fst.tail.pair (IsPolyTimeFn.snd.cons false)
  have hLoop : IsPolyTimeFn (boundedLoopFn listRevCond pow2UnaryStep Polynomial.X) := by
    refine IsPolyTimeFn.boundedLoop hCond hStep Polynomial.X (4 * Polynomial.X + 1) ?_ ?_
    · intro s
      simpa [Polynomial.eval_X] using pow2Unary_loop_term s.length s (pairFst_length_le s)
    · intro s k _
      have hb := pow2Unary_loop_len k s
      have h1 := pairFst_length_le s
      have h2 := pairSnd_length_le s
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
        Polynomial.eval_X, Polynomial.eval_one]
      omega
  have hInit : IsPolyTimeFn (fun u => encodePair (List.replicate u.length true) [true]) :=
    isPolyTimeFn_unaryX.pair (IsPolyTimeFn.const [true])
  exact (hInit.comp hLoop).comp IsPolyTimeFn.snd

theorem IsPolyTimeFn.pow2Unary {f : List Bool → List Bool} (hf : IsPolyTimeFn f) :
    IsPolyTimeFn (fun x => pow2Unary (f x)) :=
  hf.comp isPolyTimeFn_pow2Unary

/-- Constant-exponent power `natToBits (bitsToNat a ^ k)`. -/
noncomputable def natPowConst : ℕ → List Bool → List Bool
  | 0, _ => [true]
  | k + 1, a => natToBits (bitsToNat (natPowConst k a) * bitsToNat a)

@[simp]
theorem natPowConst_bits (k : ℕ) (a : List Bool) :
    natPowConst k a = natToBits (bitsToNat a ^ k) := by
  induction k with
  | zero => simp [natPowConst]; rw [natToBits.eq_def]; simp [natToBits.eq_def]
  | succ k ih =>
    simp only [natPowConst, ih, bitsToNat_natToBits, pow_succ]

theorem IsPolyTimeFn.natPowConst (k : ℕ) {f : List Bool → List Bool} (hf : IsPolyTimeFn f) :
    IsPolyTimeFn (fun x => ComplexityFMCInclusion.natPowConst k (f x)) := by
  induction k with
  | zero => exact IsPolyTimeFn.const [true]
  | succ k ih => exact ih.natMul hf

noncomputable def powACompAux (L : ℕ) : ℕ → List Bool → List Bool → List Bool
  | 0, a, _ => natPowConst L a
  | k + 1, a, wLenBits =>
    if decide (bitsToNat wLenBits = k + 1) then natPowConst (L - (k + 1)) a
    else powACompAux L k a wLenBits

theorem powACompAux_eq (L : ℕ) :
    ∀ k a wLenBits, bitsToNat wLenBits ≤ k →
      powACompAux L k a wLenBits = natToBits (bitsToNat a ^ (L - bitsToNat wLenBits))
  | 0, a, wLenBits, hk => by
    have h0 : bitsToNat wLenBits = 0 := by omega
    simp [powACompAux, h0]
  | k + 1, a, wLenBits, hk => by
    dsimp [powACompAux]
    by_cases heq : bitsToNat wLenBits = k + 1
    · simp [heq]
    · simp only [decide_eq_true_eq, heq, ↓reduceIte]
      exact powACompAux_eq L k a wLenBits (by omega)

theorem IsPolyTimeFn.powACompAux (L k : ℕ) {fa fw : List Bool → List Bool}
    (hfa : IsPolyTimeFn fa) (hfw : IsPolyTimeFn fw) :
    IsPolyTimeFn (fun x => ComplexityFMCInclusion.powACompAux L k (fa x) (fw x)) := by
  induction k with
  | zero => exact hfa.natPowConst L
  | succ k ih =>
    have hcond : IsPolyTimeFn (fun x => [decide (bitsToNat (fw x) = k + 1)]) := by
      have h := hfw.natEq (IsPolyTimeFn.const (natToBits (k + 1)))
      convert h using 3
      simp [bitsToNat_natToBits]
    exact IsPolyTimeFn.ite hcond (hfa.natPowConst (L - (k + 1))) ih

/-- Compute `natToBits (bitsToNat a ^ (L - bitsToNat wLenBits))` when `bitsToNat wLenBits ≤ L`. -/
noncomputable def powAComp (L : ℕ) (a wLenBits : List Bool) : List Bool :=
  powACompAux L L a wLenBits

theorem powAComp_eq (L : ℕ) (a wLenBits : List Bool) (h : bitsToNat wLenBits ≤ L) :
    powAComp L a wLenBits = natToBits (bitsToNat a ^ (L - bitsToNat wLenBits)) :=
  powACompAux_eq L L a wLenBits h

theorem IsPolyTimeFn.powAComp (L : ℕ) {fa fw : List Bool → List Bool}
    (hfa : IsPolyTimeFn fa) (hfw : IsPolyTimeFn fw) :
    IsPolyTimeFn (fun x => ComplexityFMCInclusion.powAComp L (fa x) (fw x)) :=
  IsPolyTimeFn.powACompAux L L hfa hfw

/-! ### `nonemptyProperSuffixes`, `allProperSuffixes`, and `sardinasPattersonIsCode` -/

def propSufStep (s : List Bool) : List Bool :=
  let cur := pairFst s
  let acc := pairSnd s
  encodePair cur.tail (listCons cur acc)

private theorem propSuf_loop_term :
    ∀ (k : ℕ) (s : List Bool), (pairFst s).length ≤ k →
      listRevCond (boundedLoopAux listRevCond propSufStep k s) = false
  | k, s, hk => by
    by_cases hc : listRevCond s = true
    · have hne : pairFst s ≠ [] := by intro h0; simp [listRevCond, h0] at hc
      rcases Nat.exists_eq_succ_of_ne_zero (by
        have := List.length_pos_of_ne_nil hne; omega : k ≠ 0) with ⟨k', rfl⟩
      rw [boundedLoopAux, hc]
      simp only [↓reduceIte]
      apply propSuf_loop_term k' (propSufStep s)
      simp only [propSufStep, pairFst_encodePair, List.length_tail]
      have := List.length_pos_of_ne_nil hne; omega
    · have hcf := Bool.eq_false_iff.mpr hc
      rw [boundedLoopAux_of_false hcf]
      exact hcf

private theorem propSuf_loop_len :
    ∀ (k : ℕ) (s : List Bool),
      (boundedLoopAux listRevCond propSufStep k s).length ≤
        max s.length (2 * (pairFst s).length + 1 +
          ((pairSnd s).length + k * (2 * (pairFst s).length + 2)))
  | 0, s => by simp [boundedLoopAux]
  | k + 1, s => by
    by_cases hc : listRevCond s = true
    · have hne : pairFst s ≠ [] := by intro h0; simp [listRevCond, h0] at hc
      rw [boundedLoopAux, hc]
      simp only [↓reduceIte]
      let s₁ := propSufStep s
      have ih := propSuf_loop_len k s₁
      have hcur : (pairFst s₁).length ≤ (pairFst s).length := by
        dsimp [s₁, propSufStep]; simp only [pairFst_encodePair, List.length_tail]; omega
      have hacc : (pairSnd s₁).length ≤ (pairSnd s).length + (2 * (pairFst s).length + 2) := by
        dsimp [s₁, propSufStep]; simp only [pairSnd_encodePair, listCons, List.length_cons,
          encodePair_length]
        omega
      have hs₁_len : s₁.length ≤ 2 * (pairFst s).length + 1 +
          ((pairSnd s).length + (k + 1) * (2 * (pairFst s).length + 2)) := by
        dsimp [s₁, propSufStep]; rw [encodePair_length]
        dsimp [s₁, propSufStep] at hcur hacc
        simp only [pairFst_encodePair, pairSnd_encodePair] at hcur hacc
        have hmul1 : 1 * (2 * (pairFst s).length + 2) ≤
            (k + 1) * (2 * (pairFst s).length + 2) :=
          Nat.mul_le_mul_right _ (by omega)
        nlinarith
      have hmul : k * (2 * (pairFst s₁).length + 2) ≤ k * (2 * (pairFst s).length + 2) :=
        Nat.mul_le_mul_left k (by omega)
      have hadd : (pairSnd s₁).length + k * (2 * (pairFst s₁).length + 2) ≤
          (pairSnd s).length + (k + 1) * (2 * (pairFst s).length + 2) := by
        nlinarith
      change (boundedLoopAux listRevCond propSufStep k s₁).length ≤ _
      omega
    · simp [boundedLoopAux, Bool.eq_false_iff.mpr hc]

def nonemptySufList : List Bool → List (List Bool)
  | [] => []
  | b :: bs => (b :: bs) :: nonemptySufList bs

private theorem mem_nonemptySufList (w r : List Bool) :
    r ∈ nonemptySufList w ↔ r ≠ [] ∧ r <:+ w := by
  induction w with
  | nil => simp [nonemptySufList]
  | cons a w ih =>
    simp only [nonemptySufList, List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨hne, hsuf⟩)
      · exact ⟨by simp, List.suffix_refl _⟩
      · exact ⟨hne, hsuf.trans (List.suffix_cons a w)⟩
    · rintro ⟨hne, p, hp⟩
      cases p with
      | nil => left; simp only [List.nil_append] at hp; exact hp
      | cons c p' =>
        right
        simp only [List.cons_append, List.cons.injEq] at hp
        exact ⟨hne, p', hp.2⟩

private theorem nonemptySufList_length (w : List Bool) :
    (nonemptySufList w).length = w.length := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [nonemptySufList, ih]

private theorem propSuf_loop_spec :
    ∀ (w : List Bool) (L : List (List Bool)) (k : ℕ), w.length ≤ k →
      pairSnd (boundedLoopAux listRevCond propSufStep k (encodePair w (encodeList L))) =
        encodeList ((nonemptySufList w).reverse ++ L)
  | [], L, k, _ => by
    rw [boundedLoopAux_of_false (by simp [listRevCond])]
    simp [nonemptySufList]
  | a :: w, L, k, hk => by
    rcases Nat.exists_eq_succ_of_ne_zero (by simp at hk; omega : k ≠ 0) with ⟨k', rfl⟩
    have hc : listRevCond (encodePair (a :: w) (encodeList L)) = true := by
      simp [listRevCond]
    rw [boundedLoopAux, hc]
    simp only [↓reduceIte, propSufStep, pairFst_encodePair, pairSnd_encodePair,
      List.tail_cons, listCons_encodeList]
    rw [propSuf_loop_spec w ((a :: w) :: L) k' (by simp at hk; omega)]
    simp [nonemptySufList]

/-- All nonempty proper suffixes of `w` (`nonemptyProperSuffixes w`). -/
noncomputable def nonemptyProperSuffixes (w : List Bool) : List Bool :=
  listReverse (pairSnd (boundedLoopFn listRevCond propSufStep Polynomial.X (encodePair w.tail [])))

theorem nonemptyProperSuffixes_eq (w : List Bool) :
    nonemptyProperSuffixes w = encodeList (nonemptySufList w.tail) := by
  dsimp [nonemptyProperSuffixes, boundedLoopFn]
  have hle : w.tail.length ≤ (encodePair w.tail []).length := by
    simp only [encodePair_length, List.length_nil]; omega
  simp only [Polynomial.eval_X]
  have hr := propSuf_loop_spec w.tail [] _ hle
  simp only [encodeList_nil, List.append_nil] at hr
  rw [hr, listReverse_encodeList, List.reverse_reverse]

theorem mem_nonemptySufList_tail (w r : List Bool) :
    r ∈ nonemptySufList w.tail ↔ r ≠ [] ∧ ∃ p : List Bool, p ≠ [] ∧ p ++ r = w := by
  cases w with
  | nil => simp [nonemptySufList]
  | cons a w =>
    simp only [List.tail_cons, mem_nonemptySufList]
    constructor
    · rintro ⟨hne, p, hp⟩
      exact ⟨hne, a :: p, by simp, by simpa using hp⟩
    · rintro ⟨hne, p, hpne, hp⟩
      cases p with
      | nil => exact absurd rfl hpne
      | cons b p' =>
        simp only [List.cons_append, List.cons.injEq] at hp
        exact ⟨hne, p', hp.2⟩

theorem isPolyTimeFn_nonemptyProperSuffixes : IsPolyTimeFn nonemptyProperSuffixes := by
  have hCond : IsPolyTimeFn (fun s => [listRevCond s]) :=
    IsPolyTimeFn.boolNot IsPolyTimeFn.fst.isEmpty
  have hStep : IsPolyTimeFn propSufStep :=
    IsPolyTimeFn.fst.tail.pair (IsPolyTimeFn.fst.listCons IsPolyTimeFn.snd)
  have hLoop : IsPolyTimeFn (boundedLoopFn listRevCond propSufStep Polynomial.X) := by
    refine IsPolyTimeFn.boundedLoop hCond hStep Polynomial.X
        (2 * Polynomial.X * Polynomial.X + 5 * Polynomial.X + 1) ?_ ?_
    · intro s
      simpa [Polynomial.eval_X] using propSuf_loop_term s.length s (pairFst_length_le s)
    · intro s k hk
      simp only [Polynomial.eval_X] at hk
      have hb := propSuf_loop_len k s
      have h1 := pairFst_length_le s
      have h2 := pairSnd_length_le s
      have hmul : k * (2 * (pairFst s).length + 2) ≤ s.length * (2 * s.length + 2) :=
        Nat.mul_le_mul hk (by omega)
      have hsq : s.length * (2 * s.length + 2) = 2 * (s.length * s.length) + 2 * s.length := by ring
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
        Polynomial.eval_X, Polynomial.eval_one]
      have hmul2 : 2 * s.length * s.length = 2 * (s.length * s.length) := Nat.mul_assoc 2 _ _
      rw [hmul2]
      exact le_trans hb (max_le (by omega) (by omega))
  exact ((IsPolyTimeFn.id.tail.pair (IsPolyTimeFn.const [])).comp hLoop).comp
    IsPolyTimeFn.snd |>.listReverse

private theorem listDedupAux_length_le :
    ∀ (raw acc : List (List Bool)), (listDedupAux raw acc).length ≤ raw.length + acc.length
  | [], acc => by simp [listDedupAux]
  | x :: xs, acc => by
    dsimp [listDedupAux]
    have h1 : (x :: xs).length = xs.length + 1 := rfl
    have h2 : (x :: acc).length = acc.length + 1 := rfl
    split_ifs
    · have ih := listDedupAux_length_le xs acc
      omega
    · have ih := listDedupAux_length_le xs (x :: acc)
      omega

/-- Deduplicated list of all nonempty proper suffixes of words in `encodeList L`. -/
noncomputable def allProperSuffixes (z : List Bool) : List Bool :=
  listDedup (listFlatMap nonemptyProperSuffixes z)

theorem allProperSuffixes_encodeList (L : List (List Bool)) :
    ∃ S : List (List Bool),
      allProperSuffixes (encodeList L) = encodeList S ∧
      S.Nodup ∧
      (∀ r, r ∈ S ↔ r ≠ [] ∧ ∃ c ∈ L, ∃ p : List Bool, p ≠ [] ∧ p ++ r = c) ∧
      S.length ≤ (encodeList L).length := by
  let raw := L.flatMap (fun c => nonemptySufList c.tail)
  let S := (listDedupAux raw []).reverse
  refine ⟨S, ?_, listDedup_nodup raw, ?_, ?_⟩
  · dsimp only [allProperSuffixes, S]
    have hfm : listFlatMap nonemptyProperSuffixes (encodeList L) = encodeList raw := by
      change listFlatMap (fun w => nonemptyProperSuffixes w) (encodeList L) = encodeList raw
      have h1 : (fun w => nonemptyProperSuffixes w) =
          (fun w => encodeList (nonemptySufList w.tail)) :=
        funext nonemptyProperSuffixes_eq
      rw [h1, listFlatMap_encodeList]
    rw [hfm, listDedup_encodeList_eq]
  · intro r
    simp only [S, mem_listDedup_list, raw, List.mem_flatMap, mem_nonemptySufList_tail]
    constructor
    · rintro ⟨c, hc, hne, p, hpne, hp⟩; exact ⟨hne, c, hc, p, hpne, hp⟩
    · rintro ⟨hne, c, hc, p, hpne, hp⟩; exact ⟨c, hc, hne, p, hpne, hp⟩
  · have hcard : S.length ≤ raw.length := by
      dsimp [S]
      rw [List.length_reverse]
      simpa using listDedupAux_length_le raw []
    have hraw_len : raw.length ≤ (encodeList L).length := by
      dsimp [raw]
      rw [List.length_flatMap, encodeList_length]
      clear S hcard raw
      induction L with
      | nil => simp
      | cons c cs ih =>
        simp only [List.map_cons, nonemptySufList_length, List.sum_cons, List.length_tail] at ih ⊢
        omega
    omega

theorem isPolyTimeFn_allProperSuffixes : IsPolyTimeFn allProperSuffixes :=
  isPolyTimeFn_nonemptyProperSuffixes.listFlatMap.listDedup

noncomputable def spReachStep (z R r : List Bool) : Bool :=
  listMem r R ||
  listAnyWithEnv (fun q =>
    let z' := pairFst (pairFst q)
    let r' := pairSnd (pairFst q)
    let r0 := pairSnd q
    listAnyWithEnv (fun q2 =>
      let r0' := pairFst (pairFst q2)
      let r'' := pairSnd (pairFst q2)
      let c := pairSnd q2
      (isWordPrefix (encodePair r0' c) && (wordDrop (encodePair r0' c) == r'')) ||
      (isWordPrefix (encodePair c r0') && (wordDrop (encodePair c r0') == r''))
    ) (encodePair (encodePair r0 r') z')
  ) (encodePair (encodePair z r) R)

noncomputable def spInitPred (q : List Bool) : Bool :=
  let z' := pairFst q
  let r := pairSnd q
  listAnyWithEnv (fun q2 =>
    let z'' := pairFst (pairFst q2)
    let r' := pairSnd (pairFst q2)
    let c1 := pairSnd q2
    listAnyWithEnv (fun q3 =>
      let c1' := pairFst (pairFst q3)
      let r'' := pairSnd (pairFst q3)
      let c2 := pairSnd q3
      isWordPrefix (encodePair c1' c2) && (wordDrop (encodePair c1' c2) == r'')
    ) (encodePair (encodePair c1 r') z'')
  ) (encodePair (encodePair z' r) z')

def spLoopCond (s : List Bool) : Bool :=
  !(pairFst s).isEmpty

noncomputable def spReachPred (q : List Bool) : Bool :=
  spReachStep (pairFst (pairFst q)) (pairSnd (pairFst q)) (pairSnd q)

noncomputable def spGuard (S R : List Bool) : Bool :=
  isValidList S && isValidList R && decide (R.length ≤ S.length)

noncomputable def spLoopStepClean (s : List Bool) : List Bool :=
  let rem := pairFst s
  let z := pairFst (pairFst (pairSnd s))
  let S := pairSnd (pairFst (pairSnd s))
  let R := pairSnd (pairSnd s)
  let R' :=
    if spGuard S R then
      listFilterWithEnv spReachPred (encodePair (encodePair z R) S)
    else []
  encodePair rem.tail (encodePair (encodePair z S) R')

private theorem spLoop_term :
    ∀ (k : ℕ) (s : List Bool), (pairFst s).length ≤ k →
      spLoopCond (boundedLoopAux spLoopCond spLoopStepClean k s) = false
  | k, s, hk => by
    by_cases hc : spLoopCond s = true
    · have hne : pairFst s ≠ [] := by intro h0; simp [spLoopCond, h0] at hc
      rcases Nat.exists_eq_succ_of_ne_zero (by
        have := List.length_pos_of_ne_nil hne; omega : k ≠ 0) with ⟨k', rfl⟩
      rw [boundedLoopAux, hc]
      simp only [↓reduceIte]
      apply spLoop_term k' (spLoopStepClean s)
      simp only [spLoopStepClean, pairFst_encodePair, List.length_tail]
      have := List.length_pos_of_ne_nil hne; omega
    · have hcf := Bool.eq_false_iff.mpr hc
      rw [boundedLoopAux_of_false hcf]
      exact hcf

private theorem spLoopStepClean_R_length_le (s : List Bool) :
    (pairSnd (pairSnd (spLoopStepClean s))).length ≤ (pairSnd (pairFst (pairSnd s))).length := by
  dsimp [spLoopStepClean]
  simp only [pairSnd_encodePair]
  split_ifs with hg
  · dsimp [spGuard] at hg
    simp only [Bool.and_eq_true] at hg
    rcases (isValidList_iff_exists _).mp hg.1.1 with ⟨S_list, hS⟩
    rw [hS, listFilterWithEnv_encodeList]
    exact encodeList_filter_length_le _ _
  · simp

private theorem spLoop_len :
    ∀ (k : ℕ) (s : List Bool),
      (boundedLoopAux spLoopCond spLoopStepClean k s).length ≤
        max s.length (2 * (pairFst s).length + 1 +
          (2 * (2 * (pairFst (pairFst (pairSnd s))).length + 1 +
            (pairSnd (pairFst (pairSnd s))).length) + 1 +
              (pairSnd (pairFst (pairSnd s))).length))
  | 0, s => by simp [boundedLoopAux]
  | k + 1, s => by
    by_cases hc : spLoopCond s = true
    · have hne : pairFst s ≠ [] := by intro h0; simp [spLoopCond, h0] at hc
      rw [boundedLoopAux, hc]
      simp only [↓reduceIte]
      let s₁ := spLoopStepClean s
      have ih := spLoop_len k s₁
      have hrem : (pairFst s₁).length ≤ (pairFst s).length := by
        dsimp [s₁, spLoopStepClean]; simp only [pairFst_encodePair, List.length_tail]; omega
      have hz : (pairFst (pairFst (pairSnd s₁))).length = (pairFst (pairFst (pairSnd s))).length := by
        dsimp [s₁, spLoopStepClean]; simp only [pairSnd_encodePair, pairFst_encodePair]
      have hS : (pairSnd (pairFst (pairSnd s₁))).length = (pairSnd (pairFst (pairSnd s))).length := by
        dsimp [s₁, spLoopStepClean]; simp only [pairSnd_encodePair, pairFst_encodePair]
      have hR : (pairSnd (pairSnd s₁)).length ≤ (pairSnd (pairFst (pairSnd s))).length :=
        spLoopStepClean_R_length_le s
      have hs₁_len : s₁.length ≤ 2 * (pairFst s).length + 1 +
          (2 * (2 * (pairFst (pairFst (pairSnd s))).length + 1 +
            (pairSnd (pairFst (pairSnd s))).length) + 1 +
              (pairSnd (pairFst (pairSnd s))).length) := by
        dsimp [s₁, spLoopStepClean]; rw [encodePair_length, encodePair_length, encodePair_length]
        dsimp [s₁, spLoopStepClean] at hrem hz hS hR
        simp only [pairFst_encodePair, pairSnd_encodePair] at hrem hz hS hR
        omega
      rw [hz, hS] at ih
      change (boundedLoopAux spLoopCond spLoopStepClean k s₁).length ≤ _
      omega
    · simp [boundedLoopAux, Bool.eq_false_iff.mpr hc]

/-- Sardinas–Patterson code checker on `encodeList L` (`true` iff `IsCode (L.toFinset : Set (List Bool))`). -/
noncomputable def sardinasPattersonIsCode (z : List Bool) : Bool :=
  if listMem [] z then false
  else
    let S := allProperSuffixes z
    let R0 := listFilterWithEnv spInitPred (encodePair z S)
    let res := boundedLoopFn spLoopCond spLoopStepClean Polynomial.X
      (encodePair z (encodePair (encodePair z S) R0))
    let Rfin := pairSnd (pairSnd res)
    !(listAnyWithEnv (fun q => listMem (pairSnd q) (pairFst q)) (encodePair z Rfin))

theorem isPolyTimeFn_sardinasPattersonIsCode :
    IsPolyTimeFn (fun z => [sardinasPattersonIsCode z]) := by
  have hmemNil : IsPolyTimeFn (fun z => [listMem [] z]) :=
    (IsPolyTimeFn.const []).listMem IsPolyTimeFn.id
  have hInner3 : IsPolyTimeFn (fun q3 =>
      [isWordPrefix (encodePair (pairFst (pairFst q3)) (pairSnd q3)) &&
        (wordDrop (encodePair (pairFst (pairFst q3)) (pairSnd q3)) == pairSnd (pairFst q3))]) := by
    have hc1 := IsPolyTimeFn.fst.comp IsPolyTimeFn.fst
    have hr := IsPolyTimeFn.fst.comp IsPolyTimeFn.snd
    have hc2 := IsPolyTimeFn.snd
    exact IsPolyTimeFn.boolAnd (hc1.isWordPrefix hc2) ((hc1.wordDrop hc2).eq hr)
  have hInner2 : IsPolyTimeFn (fun q2 =>
      [listAnyWithEnv (fun q3 =>
        isWordPrefix (encodePair (pairFst (pairFst q3)) (pairSnd q3)) &&
          (wordDrop (encodePair (pairFst (pairFst q3)) (pairSnd q3)) == pairSnd (pairFst q3)))
        (encodePair (encodePair (pairSnd q2) (pairSnd (pairFst q2))) (pairFst (pairFst q2)))]) :=
    ((IsPolyTimeFn.snd.pair (IsPolyTimeFn.fst.comp IsPolyTimeFn.snd)).pair
      (IsPolyTimeFn.fst.comp IsPolyTimeFn.fst)).comp (IsPolyTimeFn.listAnyWithEnv hInner3)
  have hInitPred : IsPolyTimeFn (fun q => [spInitPred q]) :=
    ((IsPolyTimeFn.fst.pair IsPolyTimeFn.snd).pair IsPolyTimeFn.fst).comp
      (IsPolyTimeFn.listAnyWithEnv hInner2)
  have hR0 : IsPolyTimeFn (fun z => listFilterWithEnv spInitPred (encodePair z (allProperSuffixes z))) :=
    (IsPolyTimeFn.id.pair isPolyTimeFn_allProperSuffixes).comp (IsPolyTimeFn.listFilterWithEnv hInitPred)
  have hReach : IsPolyTimeFn (fun q => [spReachPred q]) := by
    have hz := IsPolyTimeFn.fst.comp IsPolyTimeFn.fst
    have hR := IsPolyTimeFn.fst.comp IsPolyTimeFn.snd
    have hr := IsPolyTimeFn.snd
    have hmem := hr.listMem hR
    have hAny2 : IsPolyTimeFn (fun q2 =>
        [(isWordPrefix (encodePair (pairFst (pairFst q2)) (pairSnd q2)) &&
            (wordDrop (encodePair (pairFst (pairFst q2)) (pairSnd q2)) == pairSnd (pairFst q2))) ||
          (isWordPrefix (encodePair (pairSnd q2) (pairFst (pairFst q2))) &&
            (wordDrop (encodePair (pairSnd q2) (pairFst (pairFst q2))) == pairSnd (pairFst q2)))]) := by
      have hr0 := IsPolyTimeFn.fst.comp IsPolyTimeFn.fst
      have hr'' := IsPolyTimeFn.fst.comp IsPolyTimeFn.snd
      have hc := IsPolyTimeFn.snd
      exact IsPolyTimeFn.boolOr
        (IsPolyTimeFn.boolAnd (hr0.isWordPrefix hc) ((hr0.wordDrop hc).eq hr''))
        (IsPolyTimeFn.boolAnd (hc.isWordPrefix hr0) ((hc.wordDrop hr0).eq hr''))
    have hAny1 : IsPolyTimeFn (fun q => [listAnyWithEnv (fun q2 =>
        (isWordPrefix (encodePair (pairFst (pairFst q2)) (pairSnd q2)) &&
            (wordDrop (encodePair (pairFst (pairFst q2)) (pairSnd q2)) == pairSnd (pairFst q2))) ||
          (isWordPrefix (encodePair (pairSnd q2) (pairFst (pairFst q2))) &&
            (wordDrop (encodePair (pairSnd q2) (pairFst (pairFst q2))) == pairSnd (pairFst q2))))
        (encodePair (encodePair (pairSnd q) (pairSnd (pairFst q))) (pairFst (pairFst q)))]) :=
      ((IsPolyTimeFn.snd.pair (IsPolyTimeFn.fst.comp IsPolyTimeFn.snd)).pair
        (IsPolyTimeFn.fst.comp IsPolyTimeFn.fst)).comp (IsPolyTimeFn.listAnyWithEnv hAny2)
    exact IsPolyTimeFn.boolOr hmem (((hz.pair hr).pair hR).comp (IsPolyTimeFn.listAnyWithEnv hAny1))
  have hCond : IsPolyTimeFn (fun s => [spLoopCond s]) :=
    IsPolyTimeFn.boolNot IsPolyTimeFn.fst.isEmpty
  have hStep : IsPolyTimeFn spLoopStepClean := by
    have hrem := IsPolyTimeFn.fst
    have hz := (IsPolyTimeFn.snd.comp IsPolyTimeFn.fst).comp IsPolyTimeFn.fst
    have hS := (IsPolyTimeFn.snd.comp IsPolyTimeFn.fst).comp IsPolyTimeFn.snd
    have hR := IsPolyTimeFn.snd.comp IsPolyTimeFn.snd
    have hGuard : IsPolyTimeFn (fun s =>
        [spGuard (pairSnd (pairFst (pairSnd s))) (pairSnd (pairSnd s))]) :=
      IsPolyTimeFn.boolAnd (IsPolyTimeFn.boolAnd hS.isValidList hR.isValidList) (hR.lenLe hS)
    have hFilt := ((hz.pair hR).pair hS).comp (IsPolyTimeFn.listFilterWithEnv hReach)
    exact hrem.tail.pair ((hz.pair hS).pair (IsPolyTimeFn.ite hGuard hFilt (IsPolyTimeFn.const [])))
  have hLoop : IsPolyTimeFn (boundedLoopFn spLoopCond spLoopStepClean Polynomial.X) := by
    refine IsPolyTimeFn.boundedLoop hCond hStep Polynomial.X (9 * Polynomial.X + 4) ?_ ?_
    · intro s
      simpa [Polynomial.eval_X] using spLoop_len_term_helper s
    · intro s k _
      have hb := spLoop_len k s
      have h1 := pairFst_length_le s
      have h2 := pairFst_length_le (pairFst (pairSnd s)) |>.trans
        ((pairFst_length_le (pairSnd s)).trans (pairSnd_length_le s))
      have h3 := pairSnd_length_le (pairFst (pairSnd s)) |>.trans
        ((pairFst_length_le (pairSnd s)).trans (pairSnd_length_le s))
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
        Polynomial.eval_X]
      omega
  have hRfin : IsPolyTimeFn (fun z => pairSnd (pairSnd (boundedLoopFn spLoopCond spLoopStepClean Polynomial.X
      (encodePair z (encodePair (encodePair z (allProperSuffixes z))
        (listFilterWithEnv spInitPred (encodePair z (allProperSuffixes z)))))))) :=
    (((IsPolyTimeFn.id.pair ((IsPolyTimeFn.id.pair isPolyTimeFn_allProperSuffixes).pair hR0)).comp
      hLoop).comp IsPolyTimeFn.snd).comp IsPolyTimeFn.snd
  have hFinalCheck : IsPolyTimeFn (fun z =>
      [!(listAnyWithEnv (fun q => listMem (pairSnd q) (pairFst q))
        (encodePair z (pairSnd (pairSnd (boundedLoopFn spLoopCond spLoopStepClean Polynomial.X
          (encodePair z (encodePair (encodePair z (allProperSuffixes z))
            (listFilterWithEnv spInitPred (encodePair z (allProperSuffixes z))))))))))]) :=
    IsPolyTimeFn.boolNot ((IsPolyTimeFn.id.pair hRfin).comp
      (IsPolyTimeFn.listAnyWithEnv (IsPolyTimeFn.snd.listMem IsPolyTimeFn.fst)))
  have hite := IsPolyTimeFn.ite hmemNil (IsPolyTimeFn.const [false]) hFinalCheck
  convert hite using 2
  rename_i z
  dsimp [sardinasPattersonIsCode]
  split_ifs <;> rfl
where
  spLoop_len_term_helper (s : List Bool) :
      spLoopCond (boundedLoopAux spLoopCond spLoopStepClean (Polynomial.eval s.length Polynomial.X) s) = false := by
    simpa [Polynomial.eval_X] using spLoop_term s.length s (pairFst_length_le s)

theorem IsPolyTimeFn.sardinasPattersonIsCode {f : List Bool → List Bool} (hf : IsPolyTimeFn f) :
    IsPolyTimeFn (fun x => [ComplexityFMCInclusion.sardinasPattersonIsCode (f x)]) :=
  hf.comp isPolyTimeFn_sardinasPattersonIsCode

noncomputable def spStepList (L S R : List (List Bool)) : List (List Bool) :=
  S.filter (fun r =>
    r ∈ R || R.any (fun r0 => L.any (fun c => (r0 ++ r == c) || (c ++ r == r0))))

private theorem spReachPred_spec (L R : List (List Bool)) (r : List Bool) :
    spReachPred (encodePair (encodePair (encodeList L) (encodeList R)) r) =
      (r ∈ R || R.any (fun r0 => L.any (fun c => (r0 ++ r == c) || (c ++ r == r0)))) := by
  dsimp [spReachPred, spReachStep]
  simp only [pairFst_encodePair, pairSnd_encodePair, listMem_encodeList, listAnyWithEnv_encodeList,
    isWordPrefix_encodePair]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨r0, hr0, c, hc, h⟩
    refine ⟨r0, hr0, c, hc, ?_⟩
    rcases h with ⟨hp, hd⟩ | ⟨hp, hd⟩
    · left
      have hpref : r0 <+: c := List.isPrefixOf_iff_prefix.mp hp
      rw [wordDrop_encodePair hpref] at hd
      rcases hpref with ⟨t, ht⟩
      have hdrop : c.drop r0.length = t := by rw [← ht]; simp
      rw [hdrop] at hd
      rw [← ht, hd]
    · right
      have hpref : c <+: r0 := List.isPrefixOf_iff_prefix.mp hp
      rw [wordDrop_encodePair hpref] at hd
      rcases hpref with ⟨t, ht⟩
      have hdrop : r0.drop c.length = t := by rw [← ht]; simp
      rw [hdrop] at hd
      rw [← ht, hd]
  · rintro ⟨r0, hr0, c, hc, h⟩
    refine ⟨r0, hr0, c, hc, ?_⟩
    rcases h with h | h
    · left
      have hpref : r0 <+: c := ⟨r, h⟩
      refine ⟨List.isPrefixOf_iff_prefix.mpr hpref, ?_⟩
      rw [wordDrop_encodePair hpref, ← h]
      simp
    · right
      have hpref : c <+: r0 := ⟨r, h⟩
      refine ⟨List.isPrefixOf_iff_prefix.mpr hpref, ?_⟩
      rw [wordDrop_encodePair hpref, ← h]
      simp

private theorem spLoop_encodeList_rem (L S : List (List Bool)) :
    ∀ (rem : List Bool) (R : List (List Bool)) (k : ℕ), rem.length ≤ k →
      (encodeList R).length ≤ (encodeList S).length →
      pairSnd (pairSnd (boundedLoopAux spLoopCond spLoopStepClean k
        (encodePair rem
          (encodePair (encodePair (encodeList L) (encodeList S)) (encodeList R))))) =
        encodeList ((spStepList L S)^[rem.length] R)
  | [], R, k, _, _ => by
    rw [boundedLoopAux_of_false (by simp [spLoopCond])]
    simp
  | b :: rem, R, k, hk, hRlen => by
    rcases Nat.exists_eq_succ_of_ne_zero (by simp at hk; omega : k ≠ 0) with ⟨k', rfl⟩
    have hc : spLoopCond (encodePair (b :: rem)
        (encodePair (encodePair (encodeList L) (encodeList S)) (encodeList R))) = true := by
      simp [spLoopCond]
    rw [boundedLoopAux, hc]
    simp only [↓reduceIte, spLoopStepClean, pairFst_encodePair, pairSnd_encodePair, List.tail_cons]
    have hg' : spGuard (encodeList S) (encodeList R) = true := by
      dsimp [spGuard]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨(isValidList_iff_exists _).mpr ⟨S, rfl⟩,
        (isValidList_iff_exists _).mpr ⟨R, rfl⟩⟩, hRlen⟩
    rw [ite_eq_left hg', listFilterWithEnv_encodeList]
    have hfilt : S.filter (fun r => spReachPred (encodePair (encodePair (encodeList L) (encodeList R)) r)) =
        spStepList L S R :=
      List.filter_congr fun r _ => spReachPred_spec L R r
    rw [hfilt]
    have hR' : (encodeList (spStepList L S R)).length ≤ (encodeList S).length :=
      encodeList_filter_length_le _ _
    rw [spLoop_encodeList_rem L S rem (spStepList L S R) k' (by simp at hk; omega) hR']
    simp [List.length_cons, Function.iterate_succ_apply]

theorem sardinasPattersonIsCode_iff_isCode (L : List (List Bool)) :
    sardinasPattersonIsCode (encodeList L) = true ↔
      IsCode ({w : List Bool | w ∈ L} : Set (List Bool)) := by
  classical
  let C : Set (List Bool) := {w | w ∈ L}
  obtain ⟨S, hS_eq, hS_nodup, hS_mem, hS_len⟩ := allProperSuffixes_encodeList L
  let R0 : List (List Bool) := S.filter (fun r => L.any (fun c1 => L.any (fun c2 => c1 ++ r == c2)))
  let m : ℕ := (encodeList L).length
  let Rfin : List (List Bool) := (spStepList L S)^[m] R0
  have hR0_eq : listFilterWithEnv spInitPred
      (encodePair (encodeList L) (allProperSuffixes (encodeList L))) = encodeList R0 := by
    rw [hS_eq, listFilterWithEnv_encodeList]
    congr 1; dsimp [R0]; congr 1; funext r
    dsimp [spInitPred]
    simp only [pairFst_encodePair, pairSnd_encodePair, listAnyWithEnv_encodeList,
      isWordPrefix_encodePair]
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
    constructor
    · rintro ⟨c1, hc1, c2, hc2, hp, hd⟩
      have hpref : c1 <+: c2 := List.isPrefixOf_iff_prefix.mp hp
      rw [wordDrop_encodePair hpref] at hd
      rcases hpref with ⟨t, ht⟩
      have hdrop : c2.drop c1.length = t := by rw [← ht]; simp
      rw [hdrop] at hd
      exact ⟨c1, hc1, c2, hc2, by rw [← ht, hd]⟩
    · rintro ⟨c1, hc1, c2, hc2, heq⟩
      have hpref : c1 <+: c2 := ⟨r, heq⟩
      refine ⟨c1, hc1, c2, hc2, List.isPrefixOf_iff_prefix.mpr hpref, ?_⟩
      rw [wordDrop_encodePair hpref, ← heq]
      simp
  have hsp_eq : sardinasPattersonIsCode (encodeList L) =
      if [] ∈ L then false else !(Rfin.any (fun r => decide (r ∈ L))) := by
    dsimp [sardinasPattersonIsCode]
    simp only [listMem_encodeList, decide_eq_true_eq]
    split_ifs with hnil
    · rfl
    · unfold boundedLoopFn
      simp only [Polynomial.eval_X]
      rw [hR0_eq, hS_eq]
      have hle : (encodeList L).length ≤ (encodePair (encodeList L)
          (encodePair (encodePair (encodeList L) (encodeList S)) (encodeList R0))).length := by
        simp only [encodePair_length]; omega
      have hR0_len : (encodeList R0).length ≤ (encodeList S).length := encodeList_filter_length_le _ _
      rw [spLoop_encodeList_rem L S (encodeList L) R0 _ hle hR0_len]
      simp only [listAnyWithEnv_encodeList, pairSnd_encodePair, pairFst_encodePair, listMem_encodeList]
      rfl
  rw [hsp_eq]
  have hS_sub_R : ∀ k, (spStepList L S)^[k] R0 ⊆ S := by
    intro k
    cases k with
    | zero => exact fun r hr => (List.mem_filter.mp hr).1
    | succ k =>
      rw [Function.iterate_succ_apply']
      intro r hr
      exact (List.mem_filter.mp hr).1
  have hR_mono : ∀ k r, r ∈ (spStepList L S)^[k] R0 → r ∈ (spStepList L S)^[k + 1] R0 := by
    intro k r hr
    rw [Function.iterate_succ_apply']
    have hrS : r ∈ S := hS_sub_R k hr
    dsimp [spStepList]
    rw [List.mem_filter]
    exact ⟨hrS, by simp [hr]⟩
  have hR_mono_le : ∀ j k, j ≤ k → ∀ r, r ∈ (spStepList L S)^[j] R0 → r ∈ (spStepList L S)^[k] R0 := by
    intro j k hjk r hr
    induction hjk with
    | refl => exact hr
    | step _ ih => exact hR_mono _ r ih
  constructor
  · intro hsp
    have hnil : [] ∉ L := by
      intro h0
      rw [ite_eq_left h0] at hsp
      cases hsp
    have hno_L : ∀ r ∈ Rfin, r ∉ L := by
      simp only [hnil, ↓reduceIte, Bool.not_eq_true', List.any_eq_false, decide_eq_true_eq] at hsp
      exact hsp
    have hfixed : spStepList L S Rfin ⊆ Rfin := by
      by_contra hnot
      have hex : ∃ r, r ∈ spStepList L S Rfin ∧ r ∉ Rfin := by
        by_contra hno
        apply hnot
        intro r hr
        by_contra hr'
        exact hno ⟨r, hr, hr'⟩
      have hstrict : ∀ j ≤ m, ((spStepList L S)^[j] R0).toFinset ⊂
          ((spStepList L S)^[j + 1] R0).toFinset := by
        intro j hj
        have hsub : ((spStepList L S)^[j] R0).toFinset ⊆ ((spStepList L S)^[j + 1] R0).toFinset := by
          intro x hx; rw [List.mem_toFinset] at hx ⊢; exact hR_mono j x hx
        rw [Finset.ssubset_iff_of_subset hsub]
        by_contra heq_step
        push Not at heq_step
        have hstep_sub : spStepList L S ((spStepList L S)^[j] R0) ⊆ (spStepList L S)^[j] R0 := by
          intro x hx
          have : x ∈ ((spStepList L S)^[j + 1] R0).toFinset := by
            rw [List.mem_toFinset, Function.iterate_succ_apply']; exact hx
          exact List.mem_toFinset.mp (heq_step x this)
        have hstab : ∀ d, (spStepList L S)^[j + d] R0 ⊆ (spStepList L S)^[j] R0 := by
          intro d
          induction d with
          | zero => exact List.Subset.refl _
          | succ d ihd =>
            rw [← Nat.add_assoc, Function.iterate_succ_apply']
            intro x hx
            dsimp [spStepList] at hx
            rw [List.mem_filter] at hx
            have hx' : x ∈ spStepList L S ((spStepList L S)^[j] R0) := by
              dsimp [spStepList]; rw [List.mem_filter]
              refine ⟨hx.1, ?_⟩
              simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq, decide_eq_true_eq] at hx ⊢
              rcases hx.2 with h1 | ⟨r0, hr0, c, hc, h2⟩
              · left; exact ihd h1
              · right; exact ⟨r0, ihd hr0, c, hc, h2⟩
            exact hstep_sub hx'
        have hm_sub : Rfin ⊆ (spStepList L S)^[j] R0 := by
          dsimp [Rfin]
          have : m = j + (m - j) := by omega
          rw [this]; exact hstab (m - j)
        have hfin_eq : spStepList L S Rfin ⊆ Rfin := by
          intro x hx
          dsimp [spStepList] at hx
          rw [List.mem_filter] at hx
          have hx' : x ∈ spStepList L S ((spStepList L S)^[j] R0) := by
            dsimp [spStepList]; rw [List.mem_filter]
            refine ⟨hx.1, ?_⟩
            simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq, decide_eq_true_eq] at hx ⊢
            rcases hx.2 with h1 | ⟨r0, hr0, c, hc, h2⟩
            · left; exact hm_sub h1
            · right; exact ⟨r0, hm_sub hr0, c, hc, h2⟩
          exact hR_mono_le j m hj x (hstep_sub hx')
        rcases hex with ⟨r, hr1, hr2⟩
        exact hr2 (hfin_eq hr1)
      have hcard_lb : ∀ j ≤ m + 1, j ≤ ((spStepList L S)^[j] R0).toFinset.card := by
        intro j hj
        induction j with
        | zero => simp
        | succ j ih =>
          have hlt := Finset.card_lt_card (hstrict j (by omega))
          have := ih (by omega)
          omega
      have hm1 := hcard_lb (m + 1) (le_refl _)
      have hsubS : ((spStepList L S)^[m + 1] R0).toFinset ⊆ S.toFinset := by
        intro x hx; rw [List.mem_toFinset] at hx ⊢; exact hS_sub_R (m + 1) hx
      have hleS := Finset.card_le_card hsubS
      have hS_card : S.toFinset.card ≤ S.length := List.toFinset_card_le S
      omega
    refine ⟨fun x hx => fun h0 => hnil (h0 ▸ hx), ?_⟩
    by_contra hbad
    push Not at hbad
    let P : ℕ → Prop := fun n => ∃ xs ys : List (List Bool),
      xs.length + ys.length = n ∧ (∀ x ∈ xs, x ∈ L) ∧ (∀ y ∈ ys, y ∈ L) ∧
        xs.flatten = ys.flatten ∧ xs ≠ ys
    have hP : ∃ n, P n := by
      rcases hbad with ⟨xs, ys, h1, h2, hflat, hne⟩
      exact ⟨xs.length + ys.length, xs, ys, rfl, h1, h2, hflat, hne⟩
    let nmin := Nat.find hP
    obtain ⟨xs, ys, hlen, hxs, hys, hflat, hne⟩ := Nat.find_spec hP
    have hmin : ∀ xs' ys' : List (List Bool),
        (∀ x ∈ xs', x ∈ L) → (∀ y ∈ ys', y ∈ L) →
        xs'.flatten = ys'.flatten → xs' ≠ ys' → nmin ≤ xs'.length + ys'.length :=
      fun xs' ys' h1 h2 hf hn => Nat.find_min' hP ⟨xs', ys', rfl, h1, h2, hf, hn⟩
    have hres_contra : ∀ (k : ℕ) (xs' ys' : List (List Bool)) (r : List Bool),
        xs'.length + ys'.length = k →
        (∀ x ∈ xs', x ∈ L) → (∀ y ∈ ys', y ∈ L) →
        r ∈ Rfin → xs'.flatten = r ++ ys'.flatten → False := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro xs' ys' r hk hxs' hys' hr hflat'
        have hr_ne : r ≠ [] := ((hS_mem r).mp (hS_sub_R m hr)).1
        cases xs' with
        | nil =>
          simp only [List.flatten_nil] at hflat'
          have : r = [] := (List.append_eq_nil_iff.mp hflat'.symm).1
          exact hr_ne this
        | cons c xs'' =>
          simp only [List.flatten_cons] at hflat'
          have hcL : c ∈ L := hxs' c (by simp)
          have hxs'' : ∀ x ∈ xs'', x ∈ L := fun x hx => hxs' x (by simp [hx])
          rcases lt_trichotomy c.length r.length with hlt | heq | hgt
          · rcases List.append_eq_append_iff.mp hflat' with ⟨t, ht1, ht2⟩ | ⟨t, ht1, ht2⟩
            · have ht_ne : t ≠ [] := by
                intro h0; subst h0; have := congrArg List.length ht1; simp at this; omega
              have hrS : r ∈ S := hS_sub_R m hr
              obtain ⟨_, w, hwL, p, hpne, hpw⟩ := (hS_mem r).mp hrS
              have htS : t ∈ S := (hS_mem t).mpr ⟨ht_ne, w, hwL, p ++ c, by simp [hpne], by
                rw [List.append_assoc, ← ht1, hpw]⟩
              have htR : t ∈ Rfin := by
                apply hfixed
                dsimp [spStepList]
                rw [List.mem_filter]
                refine ⟨htS, ?_⟩
                simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq]
                right
                exact ⟨r, hr, c, hcL, Or.inr ht1.symm⟩
              simp only [List.length_cons] at hk
              exact ih (xs''.length + ys'.length) (by omega) xs'' ys' t rfl hxs'' hys' htR ht2
            · have hclen := congrArg List.length ht1; simp at hclen; omega
          · have hcr : c = r := by
              have htake := congrArg (List.take c.length) hflat'
              simpa [heq] using htake
            exact hno_L r hr (hcr ▸ hcL)
          · rcases List.append_eq_append_iff.mp hflat' with ⟨t, ht1, ht2⟩ | ⟨t, ht1, ht2⟩
            · have hclen := congrArg List.length ht1; simp at hclen; omega
            · have ht_ne : t ≠ [] := by
                intro h0; subst h0; have := congrArg List.length ht1; simp at this; omega
              have htS : t ∈ S := (hS_mem t).mpr ⟨ht_ne, c, hcL, r, hr_ne, ht1.symm⟩
              have htR : t ∈ Rfin := by
                apply hfixed
                dsimp [spStepList]
                rw [List.mem_filter]
                refine ⟨htS, ?_⟩
                simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq]
                right
                exact ⟨r, hr, c, hcL, Or.inl ht1.symm⟩
              simp only [List.length_cons] at hk
              exact ih (ys'.length + xs''.length) (by omega) ys' xs'' t rfl hys' hxs'' htR ht2
    cases xs with
    | nil =>
      cases ys with
      | nil => exact hne rfl
      | cons y ys' =>
        simp only [List.flatten_nil, List.flatten_cons] at hflat
        have hy0 : y = [] := (List.append_eq_nil_iff.mp hflat.symm).1
        exact hnil (hy0 ▸ hys y (by simp))
    | cons x xs' =>
      cases ys with
      | nil =>
        simp only [List.flatten_cons, List.flatten_nil] at hflat
        have hx0 : x = [] := (List.append_eq_nil_iff.mp hflat).1
        exact hnil (hx0 ▸ hxs x (by simp))
      | cons y ys' =>
        by_cases hxy : x = y
        · subst hxy
          simp only [List.flatten_cons] at hflat
          have htail := List.append_cancel_left hflat
          have hne' : xs' ≠ ys' := fun h => hne (congrArg (List.cons x) h)
          have hle := hmin xs' ys' (fun z hz => hxs z (by simp [hz]))
            (fun z hz => hys z (by simp [hz])) htail hne'
          simp only [List.length_cons] at hlen; omega
        · simp only [List.flatten_cons] at hflat
          have hxL : x ∈ L := hxs x (by simp)
          have hyL : y ∈ L := hys y (by simp)
          have hx_ne : x ≠ [] := fun h0 => hnil (h0 ▸ hxL)
          have hy_ne : y ≠ [] := fun h0 => hnil (h0 ▸ hyL)
          have hxs' : ∀ z ∈ xs', z ∈ L := fun z hz => hxs z (by simp [hz])
          have hys' : ∀ z ∈ ys', z ∈ L := fun z hz => hys z (by simp [hz])
          rcases List.append_eq_append_iff.mp hflat with ⟨r, hr1, hr2⟩ | ⟨r, hr1, hr2⟩
          · have hr_ne : r ≠ [] := by
              intro h0; subst h0; exact hxy (by simpa using hr1.symm)
            have hrS : r ∈ S := (hS_mem r).mpr ⟨hr_ne, y, hyL, x, hx_ne, hr1.symm⟩
            have hrR0 : r ∈ R0 := by
              dsimp [R0]; rw [List.mem_filter]
              refine ⟨hrS, ?_⟩
              simp only [List.any_eq_true, beq_iff_eq]
              exact ⟨x, hxL, y, hyL, hr1.symm⟩
            exact hres_contra (xs'.length + ys'.length) xs' ys' r rfl hxs' hys'
              (hR_mono_le 0 m (Nat.zero_le _) r hrR0) hr2
          · have hr_ne : r ≠ [] := by
              intro h0; subst h0; exact hxy (by simpa using hr1)
            have hrS : r ∈ S := (hS_mem r).mpr ⟨hr_ne, x, hxL, y, hy_ne, hr1.symm⟩
            have hrR0 : r ∈ R0 := by
              dsimp [R0]; rw [List.mem_filter]
              refine ⟨hrS, ?_⟩
              simp only [List.any_eq_true, beq_iff_eq]
              exact ⟨y, hyL, x, hxL, hr1.symm⟩
            exact hres_contra (ys'.length + xs'.length) ys' xs' r rfl hys' hxs'
              (hR_mono_le 0 m (Nat.zero_le _) r hrR0) hr2
  · intro hcode
    have hnil : [] ∉ L := fun h0 => hcode.ne_nil h0 rfl
    simp only [hnil, ↓reduceIte, Bool.not_eq_true', List.any_eq_false, decide_eq_true_eq]
    have hinv : ∀ k r, r ∈ (spStepList L S)^[k] R0 →
        ∃ xs ys : List (List Bool),
          (∀ x ∈ xs, x ∈ L) ∧ (∀ y ∈ ys, y ∈ L) ∧
          xs ≠ [] ∧ ys ≠ [] ∧ xs.head? ≠ ys.head? ∧ xs.flatten ++ r = ys.flatten := by
      intro k
      induction k with
      | zero =>
        intro r hr
        dsimp [R0] at hr
        rw [List.mem_filter] at hr
        have hr_ne : r ≠ [] := ((hS_mem r).mp hr.1).1
        simp only [List.any_eq_true, beq_iff_eq] at hr
        rcases hr.2 with ⟨c1, hc1, c2, hc2, h12⟩
        have hc_ne : c1 ≠ c2 := by
          intro h0; subst h0
          have := congrArg List.length h12
          simp only [List.length_append] at this
          have := List.length_pos_of_ne_nil hr_ne
          omega
        exact ⟨[c1], [c2], fun z hz => by simp only [List.mem_singleton] at hz; subst hz; exact hc1,
          fun z hz => by simp only [List.mem_singleton] at hz; subst hz; exact hc2,
          by simp, by simp, by simpa using hc_ne, by simpa using h12⟩
      | succ k ih =>
        intro r hr
        rw [Function.iterate_succ_apply'] at hr
        dsimp [spStepList] at hr
        rw [List.mem_filter] at hr
        simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq, decide_eq_true_eq] at hr
        rcases hr.2 with hr_old | ⟨r0, hr0, c, hc, hstep⟩
        · exact ih r hr_old
        · obtain ⟨xs, ys, hxs, hys, hxs_ne, hys_ne, hhd, hflat⟩ := ih r0 hr0
          rcases hstep with h1 | h2
          · refine ⟨ys, xs ++ [c], hys, fun z hz => ?_, hys_ne, by simp, ?_, ?_⟩
            · rcases List.mem_append.mp hz with hz | hz
              · exact hxs z hz
              · simp only [List.mem_singleton] at hz; exact hz ▸ hc
            · cases xs with
              | nil => exact absurd rfl hxs_ne
              | cons x xs' => simpa [Ne.symm] using Ne.symm hhd
            · rw [List.flatten_append, List.flatten_singleton, ← h1, ← List.append_assoc, hflat]
          · refine ⟨xs ++ [c], ys, fun z hz => ?_, hys, by simp, hys_ne, ?_, ?_⟩
            · rcases List.mem_append.mp hz with hz | hz
              · exact hxs z hz
              · simp only [List.mem_singleton] at hz; exact hz ▸ hc
            · cases xs with
              | nil => exact absurd rfl hxs_ne
              | cons x xs' => simpa using hhd
            · rw [List.flatten_append, List.flatten_singleton, List.append_assoc, h2, hflat]
    intro r hr hrL
    obtain ⟨xs, ys, hxs, hys, hxs_ne, _, hhd, hflat⟩ := hinv m r hr
    have hxs' : ∀ z ∈ xs ++ [r], z ∈ C := by
      intro z hz
      rcases List.mem_append.mp hz with hz | hz
      · exact hxs z hz
      · simp only [List.mem_singleton] at hz; exact hz ▸ hrL
    have heq_list := hcode.unique hxs' hys (by simpa [List.flatten_append] using hflat)
    have hhd_eq := congrArg List.head? heq_list
    cases xs with
    | nil => exact absurd rfl hxs_ne
    | cons x xs' => simp only [List.cons_append, List.head?_cons] at hhd_eq; exact hhd hhd_eq

/-! ### Injective Monoid Homomorphism for Variable-Alphabet Words & Kraft Equivalence -/

theorem isCode_image_of_monoidHom_inj {A B : Type*} (φ : List A → List B)
    (h_inj : Function.Injective φ) (h_nil : φ [] = [])
    (h_app : ∀ u v, φ (u ++ v) = φ u ++ φ v) (C : Set (List A)) :
    IsCode (φ '' C) ↔ IsCode C := by
  have h_flat : ∀ ws : List (List A), (ws.map φ).flatten = φ ws.flatten := by
    intro ws
    induction ws with
    | nil => simp [h_nil]
    | cons w ws ih => simp [h_app, ih]
  constructor
  · intro hC
    refine ⟨?_, ?_⟩
    · intro x hx h0
      subst h0
      exact hC.ne_nil ⟨[], hx, h_nil⟩ rfl
    · intro ws₁ ws₂ h₁ h₂ hflat
      have hm := hC.unique (ws₁ := ws₁.map φ) (ws₂ := ws₂.map φ)
        (fun _ h => by rcases List.mem_map.mp h with ⟨w, hw, rfl⟩; exact ⟨w, h₁ w hw, rfl⟩)
        (fun _ h => by rcases List.mem_map.mp h with ⟨w, hw, rfl⟩; exact ⟨w, h₂ w hw, rfl⟩)
        (by rw [h_flat, h_flat, hflat])
      exact List.map_injective_iff.mpr h_inj hm
  · intro hC
    refine ⟨?_, ?_⟩
    · rintro _ ⟨w, hw, rfl⟩ h0
      have hw0 : w = [] := h_inj (h0.trans h_nil.symm)
      exact hC.ne_nil hw hw0
    · intro ws₁ ws₂ h₁ h₂ hflat
      have hlift : ∀ ws : List (List B), (∀ y ∈ ws, y ∈ φ '' C) →
          ∃ ws' : List (List A), (∀ x ∈ ws', x ∈ C) ∧ ws'.map φ = ws := by
        intro ws hws
        induction ws with
        | nil => exact ⟨[], by simp, rfl⟩
        | cons y ys ih =>
          obtain ⟨x, hx, rfl⟩ := hws y (by simp)
          obtain ⟨ys', hys', heq⟩ := ih (fun z hz => hws z (by simp [hz]))
          exact ⟨x :: ys', fun z hz => by
            rcases List.mem_cons.mp hz with rfl | hz
            · exact hx
            · exact hys' z hz, by simp [heq]⟩
      obtain ⟨ws₁', h₁', rfl⟩ := hlift ws₁ h₁
      obtain ⟨ws₂', h₂', rfl⟩ := hlift ws₂ h₂
      have heq_flat : ws₁'.flatten = ws₂'.flatten := h_inj (by rw [← h_flat, ← h_flat, hflat])
      rw [hC.unique h₁' h₂' heq_flat]

theorem natToBits_injective : Function.Injective natToBits := by
  intro a b h
  simpa [bitsToNat_natToBits] using congrArg bitsToNat h

/-- Bit-encoding of a `List ℕ` word as `encodeList (w.map natToBits)`. -/
def encodeNatWord (w : List ℕ) : List Bool :=
  encodeList (w.map natToBits)

@[simp]
theorem encodeNatWord_nil : encodeNatWord [] = [] := rfl

theorem encodeNatWord_append (u v : List ℕ) :
    encodeNatWord (u ++ v) = encodeNatWord u ++ encodeNatWord v := by
  simp [encodeNatWord, encodeList_append]

theorem encodeNatWord_inj : Function.Injective encodeNatWord := by
  intro u v h
  have h1 := congrArg decodeList h
  simp only [encodeNatWord, decodeList_encodeList, Option.some.injEq] at h1
  exact List.map_injective_iff.mpr natToBits_injective h1

/-- Embed `Fin A_size → ℕ` into `encodeNatWord`. -/
def encodeFinWord {A_size : ℕ} (w : List (Fin A_size)) : List Bool :=
  encodeNatWord (w.map Fin.val)

@[simp]
theorem encodeFinWord_nil {A_size : ℕ} : encodeFinWord ([] : List (Fin A_size)) = [] := rfl

theorem encodeFinWord_append {A_size : ℕ} (u v : List (Fin A_size)) :
    encodeFinWord (u ++ v) = encodeFinWord u ++ encodeFinWord v := by
  simp [encodeFinWord, encodeNatWord_append]

theorem encodeFinWord_inj {A_size : ℕ} : Function.Injective (@encodeFinWord A_size) := by
  intro u v h
  have h1 := encodeNatWord_inj h
  exact List.map_injective_iff.mpr Fin.val_injective h1

/-- Uniform Bernoulli mass of a finite code equals `1` iff the code is maximal. -/
theorem langMass_eq_one_of_finite_isMaximalCode {A : Type*} [Fintype A] [Nonempty A]
    {C : Set (List A)} (hfin : C.Finite) (hmax : IsMaximalCode C) :
    langMass C = 1 := by
  apply langMass_eq_one_of_isCode_wordMonoid_top hmax.isCode
  by_contra hne_top
  have hfin_mass : HasFiniteMass (WordMonoid C) := lt_top_iff_ne_top.mpr hne_top
  have hreg_C : Language.IsRegular C := isRegular_finite hfin
  have hreg_star : Language.IsRegular (WordMonoid C) := by
    have hreg_star_L := isRegular_kstar (L := (C : Language A)) hreg_C
    rw [← wordMonoid_eq_kstar (C : Language A)] at hreg_star_L
    exact hreg_star_L
  obtain ⟨v, hv_ne, hno_fac⟩ := isThin_of_isRegular_hasFiniteMass hreg_star hfin_mass
  obtain ⟨w, hw_mem, hw_fac⟩ := hmax.factor_complete v
  exact hno_fac w hw_mem hw_fac

theorem langMass_finset_eq {A : Type*} [Fintype A] [Nonempty A]
    (C : Finset (List A)) :
    langMass (C : Set (List A)) = ∑ w ∈ C, wordMass w := by
  classical
  dsimp [langMass]
  rw [tsum_eq_sum (s := C)]
  · refine Finset.sum_congr rfl fun w hw => by simp [hw]
  · intro w hw
    simp [hw]

theorem kraftSum_eq_pow_mul_langMass {A : Type*} [Fintype A] [Nonempty A]
    (C : Finset (List A)) (L : ℕ) (hlen : ∀ w ∈ C, w.length ≤ L) :
    ((∑ w ∈ C, (Fintype.card A) ^ (L - w.length) : ℕ) : ℝ≥0∞) =
      (Fintype.card A : ℝ≥0∞) ^ L * langMass (C : Set (List A)) := by
  rw [langMass_finset_eq, Finset.mul_sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun w hw => ?_
  have hwL : w.length ≤ L := hlen w hw
  have hcard_pos : (0 : ℝ≥0∞) < Fintype.card A := by
    exact_mod_cast Fintype.card_pos (α := A)
  have hcard_ne_top : (Fintype.card A : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  dsimp [wordMass]
  rw [← ENNReal.inv_pow, Nat.cast_pow]
  have hsub : L = (L - w.length) + w.length := (Nat.sub_add_cancel hwL).symm
  conv_rhs => rw [hsub, pow_add]
  have hpow_ne0 : (Fintype.card A : ℝ≥0∞) ^ w.length ≠ 0 := pow_ne_zero _ hcard_pos.ne'
  have hpow_ne_top : (Fintype.card A : ℝ≥0∞) ^ w.length ≠ ⊤ := ENNReal.pow_ne_top hcard_ne_top
  rw [mul_assoc, ENNReal.mul_inv_cancel hpow_ne0 hpow_ne_top, mul_one]

theorem isMaximalCode_iff_kraftSum {A : Type*} [Fintype A] [Nonempty A]
    (C : Finset (List A)) (L : ℕ) (hlen : ∀ w ∈ C, w.length ≤ L) :
    IsMaximalCode (C : Set (List A)) ↔
      IsCode (C : Set (List A)) ∧
        ∑ w ∈ C, (Fintype.card A) ^ (L - w.length) = (Fintype.card A) ^ L := by
  have hcard_pos : (0 : ℝ≥0∞) < Fintype.card A := by
    exact_mod_cast Fintype.card_pos (α := A)
  have hcard_ne_top : (Fintype.card A : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hpow_ne0 : (Fintype.card A : ℝ≥0∞) ^ L ≠ 0 := pow_ne_zero _ hcard_pos.ne'
  have hpow_ne_top : (Fintype.card A : ℝ≥0∞) ^ L ≠ ⊤ := ENNReal.pow_ne_top hcard_ne_top
  constructor
  · intro hmax
    refine ⟨hmax.isCode, ?_⟩
    have hm1 := langMass_eq_one_of_finite_isMaximalCode C.finite_toSet hmax
    have hk := kraftSum_eq_pow_mul_langMass C L hlen
    rw [hm1, mul_one] at hk
    exact_mod_cast hk
  · rintro ⟨hcode, hsum⟩
    apply isMaximalCode_of_isCode_langMass_eq_one hcode
    have hk := kraftSum_eq_pow_mul_langMass C L hlen
    have hsum' : ((∑ w ∈ C, (Fintype.card A) ^ (L - w.length) : ℕ) : ℝ≥0∞) =
        (Fintype.card A : ℝ≥0∞) ^ L * 1 := by
      rw [hsum, Nat.cast_pow, mul_one]
    rw [hk] at hsum'
    exact (ENNReal.mul_right_inj hpow_ne0 hpow_ne_top).mp hsum'

theorem finset_card_le_pow_of_isCode {A : Type*} [Fintype A] [Nonempty A]
    (C : Finset (List A)) (L : ℕ) (hcode : IsCode (C : Set (List A)))
    (hlen : ∀ w ∈ C, w.length ≤ L) :
    C.card ≤ (Fintype.card A) ^ L := by
  have hle1 : langMass (C : Set (List A)) ≤ 1 := kraft_mcmillan hcode
  have hk := kraftSum_eq_pow_mul_langMass C L hlen
  have hle_enn : ((∑ w ∈ C, (Fintype.card A) ^ (L - w.length) : ℕ) : ℝ≥0∞) ≤
      (Fintype.card A : ℝ≥0∞) ^ L := by
    rw [hk]
    calc
      (Fintype.card A : ℝ≥0∞) ^ L * langMass (C : Set (List A))
        ≤ (Fintype.card A : ℝ≥0∞) ^ L * 1 := mul_le_mul_of_nonneg_left hle1 (by simp)
      _ = (Fintype.card A : ℝ≥0∞) ^ L := mul_one _
  have hle_nat : ∑ w ∈ C, (Fintype.card A) ^ (L - w.length) ≤ (Fintype.card A) ^ L := by
    exact_mod_cast hle_enn
  have hcard_le_sum : C.card ≤ ∑ w ∈ C, (Fintype.card A) ^ (L - w.length) := by
    calc
      C.card = ∑ _w ∈ C, 1 := by simp
      _ ≤ ∑ w ∈ C, (Fintype.card A) ^ (L - w.length) :=
        Finset.sum_le_sum fun w _ => Nat.one_le_pow _ _ Fintype.card_pos
  exact hcard_le_sum.trans hle_nat

theorem finset_card_lt_two_pow_of_len_lt {P : Finset (List Bool)} {L : ℕ}
    (hlen : ∀ w ∈ P, w.length < L) :
    P.card < 2 ^ L := by
  classical
  have hsub : P ⊆ (Finset.range L).biUnion fun k =>
      (Finset.univ : Finset (Fin k → Bool)).map ⟨List.ofFn, List.ofFn_injective⟩ := by
    intro w hw
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_map, Finset.mem_univ,
      Function.Embedding.coeFn_mk, true_and]
    exact ⟨w.length, hlen w hw, fun i => w[i], by simp [List.ofFn_getElem]⟩
  have hcard := Finset.card_le_card hsub
  have hbound : ((Finset.range L).biUnion fun k =>
      (Finset.univ : Finset (Fin k → Bool)).map ⟨List.ofFn, List.ofFn_injective⟩).card ≤
      ∑ k ∈ Finset.range L, 2 ^ k := by
    refine (Finset.card_biUnion_le).trans ?_
    refine Finset.sum_le_sum fun k _ => ?_
    simp [Finset.card_map]
  have hgeom : ∑ k ∈ Finset.range L, 2 ^ k < 2 ^ L := by
    clear P hlen hsub hcard hbound
    induction L with
    | zero => simp
    | succ L ih =>
      rw [Finset.sum_range_succ, pow_succ']
      omega
  omega

end TargetHelpers

end ComplexityFMCInclusion
