import BoundedCodeFactors.Counterexample
import Mathlib.Computability.TuringMachine.Computable

/-!
# Polynomial-Time Decidability of the Endpoint Counterexample (Theorem 1 Effectivity)

This module closes the polynomial-time decidability clause of **Theorem 1**
(*Bounded nondense factorizations of maximal codes*, r2, pp. 1, 6):
- Non-vacuous complexity predicate `IsPolyTimeDecidable L` defined via Mathlib's
  `Turing.TM2ComputableInPolyTime` with identity input encoding `id`, boolean output encoding
  `fun b => [b]`, and genuine finite stack alphabets `∀ k, Fintype (M.tm.Γ k)` on every stack.
- Executable decision procedure `decEndpointBinary : List Bin → Bool` with characterization
  `decEndpointBinary_iff : decEndpointBinary w = true ↔ w ∈ endpointBinaryCode`:
  1. Prefix-code binary decoding `decodeHMap` in `O(n)` steps (`decodeHMap_iff`).
  2. Binary-mask decoding `toBitsLSB` and unary-counter clique verification `checkCliqueBits`
     matching `shortlexEncode` / `shortlexDecode` (`checkTaggedI_iff`, `checkTaggedJ_iff`).
  3. Literal split testing for `langMul taggedJ taggedI` (`checkLangMulJI_iff`) and `Src8.a`-split
     acceptance (`checkEndpointSource_iff`).
- Verified structured stack-program compiler `Prog K Γ σ → FinTM2` (`Prog.Label`, `Prog.compile`,
  `Spec`) with compositional Hoare-style time/correctness rules (`Spec.act`, `Spec.weaken`,
  `Spec.seq`, `Spec.ite`, `Spec.while`).
- Explicit finite multi-stack machine `endpointFinTM2` (`StkId`, `StkAlpha`, `Reg`, `mainProg`)
  deciding `decEndpointBinary w` within `C * (w.length + 1) ^ 6` steps, establishing
  `endpointBinaryCode_isPolyTimeDecidable` and the full Theorem 1 bundle `theorem_1_complete`.
-/

set_option autoImplicit false

namespace BoundedCodeFactors

open Turing BoundedCodeFactors.WordBasis

section ComplexityDef

/-- A language `L ⊆ A*` over a finite alphabet `A` is polynomial-time decidable if there is a
deterministic multi-stack Turing machine (`Turing.TM2ComputableInPolyTime`) with finite alphabet
on every stack (`∀ k, Fintype (M.tm.Γ k)`), identity input encoding `id : List A → List A`, and
boolean output encoding `fun b => [b]`, deciding membership `w ∈ L` within `P.eval w.length` steps
for a fixed polynomial `P : Polynomial ℕ`. -/
def IsPolyTimeDecidable {A : Type} [Fintype A] (L : Set (List A)) : Prop :=
  ∃ (dec : List A → Bool)
    (M : Turing.TM2ComputableInPolyTime (id : List A → List A) (fun b : Bool => [b]) dec)
    (_ : ∀ k, Fintype (M.tm.Γ k)),
    ∀ w : List A, dec w = true ↔ w ∈ L

end ComplexityDef

section FunctionalSpec

/-- Run-length DFA decoding of `hMap : List Src8 → List Bin`. -/
def decodeHMapAux : Fin 7 → List Src8 → List Bin → Option (List Src8)
  | 0, acc, [] => some acc.reverse
  | _, _, [] => none
  | ones, acc, false :: rest =>
      let x : Src8 := match ones.val with
        | 0 => .b0
        | 1 => .b1
        | 2 => .c
        | 3 => .d
        | 4 => .e
        | 5 => .f
        | _ => .a
      decodeHMapAux 0 (x :: acc) rest
  | ones, acc, true :: rest =>
      if ones == 6 then
        decodeHMapAux 0 (.g :: acc) rest
      else
        decodeHMapAux ⟨(ones.val + 1) % 7, Nat.mod_lt _ (by omega)⟩ acc rest

/-- Deterministic linear-time inverse to `hMap`. -/
def decodeHMap (w : List Bin) : Option (List Src8) :=
  decodeHMapAux 0 [] w

/-- Least-significant-bit-first binary expansion of `n : ℕ` (`0 ↦ []`). -/
def toBitsLSB : ℕ → List Bool
  | 0 => []
  | n + 1 => decide ((n + 1) % 2 = 1) :: toBitsLSB ((n + 1) / 2)
termination_by n => n

/-- If `x` is a strict prefix of `y`, return the nonempty suffix `d` with `x ++ d = y`. -/
def strictPrefixTail {α : Type*} [DecidableEq α] : List α → List α → Option (List α)
  | [], y => if y.isEmpty then none else some y
  | _ :: _, [] => none
  | a :: xs, b :: ys => if a = b then strictPrefixTail xs ys else none

/-- Decidable red predicate on nonempty binary words (`head? == getLast?`). -/
def isRedBool (w : List Bool) : Bool :=
  w.head? == w.getLast?

/-- Check whether `bits` encodes a nonempty clique (red suffix clique if `revWords ∧ targetRed`,
blue prefix clique if `¬revWords ∧ ¬targetRed`) containing `word`. -/
def checkCliqueBits (revWords targetRed : Bool) (word bits : List Bool) : Bool :=
  let targetWord := if revWords then word.reverse else word
  let decodeW := fun idx =>
    let w := shortlexDecode idx
    if revWords then w.reverse else w
  !bits.isEmpty &&
    (List.range bits.length).any (fun idx₁ =>
      bits[idx₁]! && (decodeW idx₁ == targetWord)) &&
    (List.range bits.length).all (fun idx₁ =>
      !bits[idx₁]! ||
        (List.range bits.length).all (fun idx₂ =>
          !bits[idx₂]! ||
            match strictPrefixTail (decodeW idx₁) (decodeW idx₂) with
            | none => true
            | some d => isRedBool d == targetRed))

private def parseSigmaRevAux (acc : List Bool) : List Src8 → Option (List Bool × List Src8)
  | .b0 :: rest => parseSigmaRevAux (false :: acc) rest
  | .b1 :: rest => parseSigmaRevAux (true :: acc) rest
  | rest => some (acc, rest)

private def countRepeatSrc (cTarget : Src8) (acc : ℕ) : List Src8 → Option ℕ
  | [] => some acc
  | x :: rest => if x == cTarget then countRepeatSrc cTarget (acc + 1) rest else none

private def parseSigmaFwdAux (acc : List Bool) : List Src8 → Option (List Bool)
  | [] => some acc.reverse
  | .b0 :: rest => parseSigmaFwdAux (false :: acc) rest
  | .b1 :: rest => parseSigmaFwdAux (true :: acc) rest
  | _ => none

private def splitLeadingRepeat (cTarget : Src8) (acc : ℕ) : List Src8 → ℕ × List Src8
  | x :: rest => if x == cTarget then splitLeadingRepeat cTarget (acc + 1) rest else (acc, x :: rest)
  | [] => (acc, [])

/-- Decider for `taggedI`. -/
def checkTaggedI : List Src8 → Bool
  | [] => true
  | x =>
    match parseSigmaRevAux [] x with
    | some (iRev, .d :: rest) =>
      match countRepeatSrc .c 0 rest with
      | some (m + 1) => checkCliqueBits true true iRev.reverse (toBitsLSB m)
      | _ => false
    | _ => false

/-- Decider for `taggedJ`. -/
def checkTaggedJ : List Src8 → Bool
  | [] => true
  | x =>
    match splitLeadingRepeat .e 0 x with
    | (m + 1, .f :: rest) =>
      match parseSigmaFwdAux [] rest with
      | some j => checkCliqueBits false false j (toBitsLSB m)
      | none => false
    | _ => false

/-- Decider for `langMul taggedJ taggedI` by literal cuts. -/
def checkLangMulJI (seg : List Src8) : Bool :=
  (List.range (seg.length + 1)).any (fun k =>
    checkTaggedJ (seg.take k) && checkTaggedI (seg.drop k))

/-- Split a `Src8`-word at the first occurrence of `Src8.a`. -/
def splitFirstA : List Src8 → Option (List Src8 × List Src8)
  | [] => none
  | .a :: rest => some ([], rest)
  | x :: rest => (splitFirstA rest).map (fun p => (x :: p.1, p.2))

private theorem splitFirstA_snd_length_lt {u seg rest : List Src8}
    (h : splitFirstA u = some (seg, rest)) : rest.length < u.length := by
  induction u generalizing seg rest with
  | nil => simp [splitFirstA] at h
  | cons x xs ih =>
    cases x <;> simp only [splitFirstA] at h
    case a =>
      obtain ⟨rfl, rfl⟩ := Option.some.inj h
      simp
    all_goals
      rcases Option.map_eq_some_iff.mp h with ⟨p, hp, hpeq⟩
      have hrest : p.2 = rest := congrArg Prod.snd hpeq
      rw [← hrest]
      have hlt := ih hp
      simp only [List.length_cons]
      omega

/-- Check interior segments (`UnmarkedWords \ langMul taggedJ taggedI`) and final segment (`taggedJ`). -/
def checkInteriorAndEnd (rest : List Src8) : Bool :=
  match h : splitFirstA rest with
  | none => checkTaggedJ rest
  | some (seg, rest') =>
    have _hlt : rest'.length < rest.length := splitFirstA_snd_length_lt h
    !checkLangMulJI seg && checkInteriorAndEnd rest'
termination_by rest.length

/-- Decider for `endpointSourceCode`. -/
def checkEndpointSource (u : List Src8) : Bool :=
  match splitFirstA u with
  | none => false
  | some (seg₀, rest) => checkTaggedI seg₀ && checkInteriorAndEnd rest

/-- Executable decider for `endpointBinaryCode`. -/
def decEndpointBinary (w : List Bin) : Bool :=
  match decodeHMap w with
  | none => false
  | some u => checkEndpointSource u

/-! ### Proof hints for `FunctionalSpec` lemmas
- `decodeHMap_iff`: proved below via `hMap acc.reverse ++ List.replicate ones.val true ++ w = hMap out`.
- `toBitsLSB` / `checkTaggedI_iff` / `checkTaggedJ_iff`:
  let `maskSet (bits : List Bool) : Finset (List Bool) := ((Finset.range bits.length).filter (fun i => bits[i]!)).image shortlexDecode`.
  Prove `∑ x ∈ maskSet (toBitsLSB M), 2 ^ shortlexEncode x = M` by strong induction on `M`, so
  `cliqueIndex (maskSet (toBitsLSB M)) = M + 1`. By `cliqueIndex_injective`, any clique `S` with
  `cliqueIndex S = m + 1` must equal `maskSet (toBitsLSB m)`. Use `strictPrefixTail_iff` and
  `List.reverse` symmetry of `isRedBool` (`isRedBool d.reverse = isRedBool d`).
- `checkLangMulJI_iff`: `p ++ q = seg` iff `∃ k ≤ seg.length, p = seg.take k ∧ q = seg.drop k`.
- `checkEndpointSource_iff`: prove `checkInteriorAndEnd rest = true ↔ ∃ m j, m ∈ WordMonoid ... ∧ j ∈ taggedJ ∧ rest = m ++ j`
  by induction on `rest.length` using `splitFirstA`.
-/

private theorem hMap_cons (x : Src8) (xs : List Src8) : hMap (x :: xs) = hDict x ++ hMap xs :=
  rfl

private theorem decodeHMapAux_sound :
    ∀ (w : List Bin) (k : Fin 7) (acc u : List Src8),
      decodeHMapAux k acc w = some u →
      hMap acc.reverse ++ List.replicate k.val true ++ w = hMap u := by
  intro w
  induction w with
  | nil =>
    intro k acc u h
    fin_cases k <;> simp [decodeHMapAux] at h
    subst h
    simp
  | cons b rest ih =>
    intro k acc u h
    cases b with
    | false =>
      fin_cases k <;> simp only [decodeHMapAux] at h <;>
      · have ih' := ih 0 _ u h
        simp only [Fin.val_zero, List.replicate_zero, List.append_nil, List.reverse_cons,
          hMap_append, hMap_cons, hMap_nil] at ih'
        simpa [hDict, List.append_assoc] using ih'
    | true =>
      fin_cases k <;> simp only [decodeHMapAux] at h
      case _ =>
        have ih' := ih 1 acc u h
        simpa [List.replicate_succ, List.append_assoc] using ih'
      case _ =>
        have ih' := ih 2 acc u h
        simpa [List.replicate_succ, List.append_assoc] using ih'
      case _ =>
        have ih' := ih 3 acc u h
        simpa [List.replicate_succ, List.append_assoc] using ih'
      case _ =>
        have ih' := ih 4 acc u h
        simpa [List.replicate_succ, List.append_assoc] using ih'
      case _ =>
        have ih' := ih 5 acc u h
        simpa [List.replicate_succ, List.append_assoc] using ih'
      case _ =>
        have ih' := ih 6 acc u h
        simpa [List.replicate_succ, List.append_assoc] using ih'
      case _ =>
        have ih' := ih 0 (.g :: acc) u h
        simp only [Fin.val_zero, List.replicate_zero, List.append_nil, List.reverse_cons,
          hMap_append, hMap_cons, hMap_nil] at ih'
        simpa [hDict, List.append_assoc] using ih'

private theorem decodeHMapAux_hDict (x : Src8) (acc : List Src8) (r : List Bin) :
    decodeHMapAux 0 acc (hDict x ++ r) = decodeHMapAux 0 (x :: acc) r := by
  cases x <;> rfl

private theorem decodeHMapAux_hMap (u acc : List Src8) (r : List Bin) :
    decodeHMapAux 0 acc (hMap u ++ r) = decodeHMapAux 0 (u.reverse ++ acc) r := by
  induction u generalizing acc with
  | nil => simp [hMap_nil]
  | cons x xs ih =>
    rw [hMap_cons, List.append_assoc, decodeHMapAux_hDict, ih]
    simp [List.append_assoc]

theorem decodeHMap_iff (w : List Bin) (u : List Src8) :
    decodeHMap w = some u ↔ hMap u = w := by
  constructor
  · intro h
    have hs := decodeHMapAux_sound w 0 [] u h
    simpa [hMap_nil] using hs.symm
  · intro h
    subst h
    unfold decodeHMap
    have hm := decodeHMapAux_hMap u [] []
    simp only [List.append_nil] at hm
    rw [hm]
    simp [decodeHMapAux]

theorem strictPrefixTail_iff {α : Type*} [DecidableEq α] (x y d : List α) :
    strictPrefixTail x y = some d ↔ x ++ d = y ∧ d ≠ [] := by
  induction x generalizing y with
  | nil =>
    simp only [strictPrefixTail, List.nil_append]
    cases y with
    | nil => simp
    | cons a ys =>
      constructor
      · intro h
        have hd : a :: ys = d := Option.some.inj h
        exact ⟨hd.symm, by simp [← hd]⟩
      · rintro ⟨rfl, _⟩
        rfl
  | cons a xs ih =>
    cases y with
    | nil => simp [strictPrefixTail]
    | cons b ys =>
      simp only [strictPrefixTail]
      split_ifs with hab
      · subst hab
        simpa [List.cons_append] using ih ys
      · constructor
        · intro h; cases h
        · rintro ⟨h, _⟩
          simp only [List.cons_append, List.cons.injEq] at h
          exact hab h.1

private def bitsVal : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * bitsVal bs

private theorem bitsVal_toBitsLSB (n : ℕ) : bitsVal (toBitsLSB n) = n := by
  refine Nat.strongRecOn n (fun n ih => ?_)
  cases n with
  | zero => simp [toBitsLSB, bitsVal]
  | succ m =>
    rw [toBitsLSB, bitsVal, ih ((m + 1) / 2) (by omega)]
    by_cases hmod : (m + 1) % 2 = 1
    · simp [hmod]; omega
    · simp [hmod]; omega

private theorem toBitsLSB_reverse_head_true (n : ℕ) (hn : 1 ≤ n) :
    ∃ w : List Bool, (toBitsLSB n).reverse = true :: w := by
  refine Nat.strongRecOn n (fun n ih hn => ?_) hn
  match n with
  | 0 => omega
  | 1 => exact ⟨[], by simp [toBitsLSB]⟩
  | m + 2 =>
    obtain ⟨w', hw'⟩ := ih ((m + 2) / 2) (by omega) (by omega)
    refine ⟨w' ++ [decide ((m + 2) % 2 = 1)], ?_⟩
    rw [toBitsLSB, List.reverse_cons, hw', List.cons_append]

private theorem foldl_shortlex_eq_bitsVal (w : List Bool) :
    w.foldl (fun acc b => 2 * acc + if b then 1 else 0) 1 = bitsVal (true :: w).reverse := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w b ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
    have hrev : (true :: (w ++ [b])).reverse = b :: (true :: w).reverse := by simp
    rw [hrev, bitsVal]
    omega

theorem toBitsLSB_reverse_succ (k : ℕ) :
    (toBitsLSB (k + 1)).reverse = true :: shortlexDecode k := by
  obtain ⟨w, hw⟩ := toBitsLSB_reverse_head_true (k + 1) (Nat.succ_pos k)
  have hrev : toBitsLSB (k + 1) = (true :: w).reverse := by
    rw [← List.reverse_reverse (toBitsLSB (k + 1)), hw]
  have hval : w.foldl (fun acc b => 2 * acc + if b then 1 else 0) 1 = k + 1 := by
    rw [foldl_shortlex_eq_bitsVal, ← hrev, bitsVal_toBitsLSB]
  have henc : shortlexEncode w = k := by
    change w.foldl (fun acc b => 2 * acc + if b then 1 else 0) 1 - 1 = k
    omega
  rw [hw, ← henc, shortlexDecode_shortlexEncode]

private noncomputable def bitIndices (bits : List Bool) : Finset ℕ :=
  (Finset.range bits.length).filter (fun i => bits[i]! = true)

private noncomputable def maskSet (bits : List Bool) : Finset (List Bool) :=
  (bitIndices bits).image shortlexDecode

private theorem mem_bitIndices_iff {bits : List Bool} {i : ℕ} :
    i ∈ bitIndices bits ↔ i < bits.length ∧ bits[i]! = true := by
  simp [bitIndices]

private theorem mem_maskSet_iff {bits : List Bool} {w : List Bool} :
    w ∈ maskSet bits ↔ ∃ i < bits.length, bits[i]! = true ∧ shortlexDecode i = w := by
  simp only [maskSet, Finset.mem_image, mem_bitIndices_iff]
  exact ⟨fun ⟨i, ⟨hi1, hi2⟩, hi3⟩ => ⟨i, hi1, hi2, hi3⟩,
    fun ⟨i, hi1, hi2, hi3⟩ => ⟨i, ⟨hi1, hi2⟩, hi3⟩⟩

private theorem bitIndices_cons (b : Bool) (rest : List Bool) :
    bitIndices (b :: rest) =
      (if b then {0} else ∅) ∪ (bitIndices rest).image (· + 1) := by
  ext k
  cases k with
  | zero =>
    cases b <;> simp [mem_bitIndices_iff]
  | succ k =>
    cases b <;> simp [mem_bitIndices_iff]

private theorem sum_pow_bitIndices_toBitsLSB (M : ℕ) :
    ∑ k ∈ bitIndices (toBitsLSB M), 2 ^ k = M := by
  refine Nat.strongRecOn M (fun M ih => ?_)
  cases M with
  | zero => simp [toBitsLSB, bitIndices]
  | succ n =>
    rw [toBitsLSB, bitIndices_cons]
    have hdisj : Disjoint (if decide ((n + 1) % 2 = 1) then ({0} : Finset ℕ) else ∅)
        ((bitIndices (toBitsLSB ((n + 1) / 2))).image (· + 1)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_image] at hx2
      rcases hx2 with ⟨y, _, rfl⟩
      split_ifs at hx1 <;> simp at hx1
    rw [Finset.sum_union hdisj, Finset.sum_image (fun a _ b _ h => by omega)]
    have hih : ∑ k ∈ bitIndices (toBitsLSB ((n + 1) / 2)), 2 ^ k = (n + 1) / 2 :=
      ih ((n + 1) / 2) (by omega)
    have hshift : ∑ x ∈ bitIndices (toBitsLSB ((n + 1) / 2)), 2 ^ (x + 1) =
        2 * ∑ x ∈ bitIndices (toBitsLSB ((n + 1) / 2)), 2 ^ x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [pow_succ']
    rw [hshift, hih]
    by_cases hmod : (n + 1) % 2 = 1
    · simp [hmod]; omega
    · simp [hmod]; omega

private theorem cliqueIndex_maskSet_toBitsLSB (M : ℕ) :
    cliqueIndex (maskSet (toBitsLSB M)) = M + 1 := by
  unfold cliqueIndex maskSet
  have hinj : ∀ a ∈ bitIndices (toBitsLSB M), ∀ b ∈ bitIndices (toBitsLSB M),
      shortlexDecode a = shortlexDecode b → a = b := by
    intro a _ b _ hab
    have := congrArg shortlexEncode hab
    simpa [shortlexEncode_shortlexDecode] using this
  rw [Finset.sum_image hinj]
  have hpow : ∑ x ∈ bitIndices (toBitsLSB M), 2 ^ shortlexEncode (shortlexDecode x) =
      ∑ x ∈ bitIndices (toBitsLSB M), 2 ^ x :=
    Finset.sum_congr rfl fun x _ => by rw [shortlexEncode_shortlexDecode]
  rw [hpow, sum_pow_bitIndices_toBitsLSB]

private theorem isRedBool_eq_isRed (d : List Bool) : isRedBool d = isRed d := rfl

private theorem isRed_reverse (d : List Bool) : isRed d.reverse = isRed d := by
  simp only [isRed, List.head?_reverse, List.getLast?_reverse]
  cases d.getLast? with
  | none => cases d.head? <;> rfl
  | some b₁ =>
    cases d.head? with
    | none => rfl
    | some b₂ => cases b₁ <;> cases b₂ <;> rfl

private theorem toBitsLSB_nonempty_of_pos {m : ℕ} (hm : 0 < m) : (toBitsLSB m).isEmpty = false := by
  cases m with
  | zero => omega
  | succ k => simp [toBitsLSB]

private theorem checkCliqueBits_true_true_iff (i : List Bool) (m : ℕ) :
    checkCliqueBits true true i (toBitsLSB m) = true ↔
      IsRedSuffixClique (maskSet (toBitsLSB m)) ∧ i ∈ maskSet (toBitsLSB m) ∧ 0 < m := by
  unfold checkCliqueBits
  simp only [↓reduceIte, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true, List.all_eq_true,
    List.mem_range, Bool.or_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨hne, ⟨idx₁, hidx₁, hbit₁, hdec₁⟩⟩, hall⟩
    have hm_pos : 0 < m := by
      cases m with
      | zero => simp [toBitsLSB] at hne
      | succ k => omega
    have hi_mem : i ∈ maskSet (toBitsLSB m) := by
      rw [mem_maskSet_iff]
      refine ⟨idx₁, hidx₁, hbit₁, List.reverse_injective hdec₁⟩
    refine ⟨⟨⟨i, hi_mem⟩, ?_⟩, hi_mem, hm_pos⟩
    intro w₁ hw₁ w₂ hw₂ d hdne hdw
    rw [mem_maskSet_iff] at hw₁ hw₂
    rcases hw₁ with ⟨j₁, hj₁, hbitj₁, rfl⟩
    rcases hw₂ with ⟨j₂, hj₂, hbitj₂, rfl⟩
    rcases hall j₁ hj₁ with hj1f | hall2
    · simp [hbitj₁] at hj1f
    · rcases hall2 j₂ hj₂ with hj2f | hmatch
      · simp [hbitj₂] at hj2f
      · have hrev_eq : (shortlexDecode j₁).reverse ++ d.reverse = (shortlexDecode j₂).reverse := by
          have := congrArg List.reverse hdw
          simpa using this
        have hst : strictPrefixTail (shortlexDecode j₁).reverse (shortlexDecode j₂).reverse =
            some d.reverse :=
          (strictPrefixTail_iff _ _ _).mpr ⟨hrev_eq, by simp [hdne]⟩
        rw [hst] at hmatch
        simpa [isRedBool_eq_isRed, isRed_reverse] using hmatch
  · rintro ⟨hclique, hi_mem, hm_pos⟩
    refine ⟨⟨toBitsLSB_nonempty_of_pos hm_pos, ?_⟩, ?_⟩
    · rw [mem_maskSet_iff] at hi_mem
      rcases hi_mem with ⟨idx₁, hidx₁, hbit₁, hdec₁⟩
      exact ⟨idx₁, hidx₁, hbit₁, congrArg List.reverse hdec₁⟩
    · intro j₁ hj₁
      by_cases h1 : (toBitsLSB m)[j₁]! = false
      · left; exact h1
      · right
        intro j₂ hj₂
        by_cases h2 : (toBitsLSB m)[j₂]! = false
        · left; exact h2
        · right
          have hb1 : (toBitsLSB m)[j₁]! = true := by cases h : (toBitsLSB m)[j₁]! <;> simp_all
          have hb2 : (toBitsLSB m)[j₂]! = true := by cases h : (toBitsLSB m)[j₂]! <;> simp_all
          cases hst : strictPrefixTail (shortlexDecode j₁).reverse (shortlexDecode j₂).reverse with
          | none => rfl
          | some d =>
            obtain ⟨hpref, hdne⟩ := (strictPrefixTail_iff _ _ _).mp hst
            have hdw : d.reverse ++ shortlexDecode j₁ = shortlexDecode j₂ := by
              have := congrArg List.reverse hpref
              simpa using this
            have hw1 : shortlexDecode j₁ ∈ maskSet (toBitsLSB m) :=
              mem_maskSet_iff.mpr ⟨j₁, hj₁, hb1, rfl⟩
            have hw2 : shortlexDecode j₂ ∈ maskSet (toBitsLSB m) :=
              mem_maskSet_iff.mpr ⟨j₂, hj₂, hb2, rfl⟩
            have hred := hclique.2 _ hw1 _ hw2 d.reverse (by simp [hdne]) hdw
            simpa [isRedBool_eq_isRed, isRed_reverse] using hred

private theorem checkCliqueBits_false_false_iff (j : List Bool) (m : ℕ) :
    checkCliqueBits false false j (toBitsLSB m) = true ↔
      IsBluePrefixClique (maskSet (toBitsLSB m)) ∧ j ∈ maskSet (toBitsLSB m) ∧ 0 < m := by
  unfold checkCliqueBits
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true',
    List.any_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨hne, ⟨idx₁, hidx₁, hbit₁, hdec₁⟩⟩, hall⟩
    have hm_pos : 0 < m := by
      cases m with
      | zero => simp [toBitsLSB] at hne
      | succ k => omega
    have hj_mem : j ∈ maskSet (toBitsLSB m) :=
      mem_maskSet_iff.mpr ⟨idx₁, hidx₁, hbit₁, hdec₁⟩
    refine ⟨⟨⟨j, hj_mem⟩, ?_⟩, hj_mem, hm_pos⟩
    intro w₁ hw₁ w₂ hw₂ d hdne hdw
    rw [mem_maskSet_iff] at hw₁ hw₂
    rcases hw₁ with ⟨j₁, hj₁, hbitj₁, rfl⟩
    rcases hw₂ with ⟨j₂, hj₂, hbitj₂, rfl⟩
    rcases hall j₁ hj₁ with hj1f | hall2
    · simp [hbitj₁] at hj1f
    · rcases hall2 j₂ hj₂ with hj2f | hmatch
      · simp [hbitj₂] at hj2f
      · have hst : strictPrefixTail (shortlexDecode j₁) (shortlexDecode j₂) = some d :=
          (strictPrefixTail_iff _ _ _).mpr ⟨hdw, hdne⟩
        rw [hst] at hmatch
        simpa [isRedBool_eq_isRed] using hmatch
  · rintro ⟨hclique, hj_mem, hm_pos⟩
    refine ⟨⟨toBitsLSB_nonempty_of_pos hm_pos, ?_⟩, ?_⟩
    · rw [mem_maskSet_iff] at hj_mem
      rcases hj_mem with ⟨idx₁, hidx₁, hbit₁, hdec₁⟩
      exact ⟨idx₁, hidx₁, hbit₁, hdec₁⟩
    · intro j₁ hj₁
      by_cases h1 : (toBitsLSB m)[j₁]! = false
      · left; exact h1
      · right
        intro j₂ hj₂
        by_cases h2 : (toBitsLSB m)[j₂]! = false
        · left; exact h2
        · right
          have hb1 : (toBitsLSB m)[j₁]! = true := by cases h : (toBitsLSB m)[j₁]! <;> simp_all
          have hb2 : (toBitsLSB m)[j₂]! = true := by cases h : (toBitsLSB m)[j₂]! <;> simp_all
          cases hst : strictPrefixTail (shortlexDecode j₁) (shortlexDecode j₂) with
          | none => rfl
          | some d =>
            obtain ⟨hpref, hdne⟩ := (strictPrefixTail_iff _ _ _).mp hst
            have hw1 : shortlexDecode j₁ ∈ maskSet (toBitsLSB m) :=
              mem_maskSet_iff.mpr ⟨j₁, hj₁, hb1, rfl⟩
            have hw2 : shortlexDecode j₂ ∈ maskSet (toBitsLSB m) :=
              mem_maskSet_iff.mpr ⟨j₂, hj₂, hb2, rfl⟩
            have hblue := hclique.2 _ hw1 _ hw2 d hdne hpref
            simpa [isRedBool_eq_isRed] using hblue

private theorem parseSigmaRevAux_eq (x rest : List Src8) (bacc iRev : List Bool)
    (h : parseSigmaRevAux bacc x = some (iRev, rest)) :
    ∃ i : List Bool, iRev = i.reverse ++ bacc ∧ x = liftSigma i ++ rest := by
  induction x generalizing bacc with
  | nil =>
    simp only [parseSigmaRevAux, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨[], by simp⟩
  | cons ch xs ih =>
    cases ch
    · simp only [parseSigmaRevAux] at h
      rcases ih (false :: bacc) h with ⟨i, rfl, rfl⟩
      exact ⟨false :: i, by simp [List.append_assoc], rfl⟩
    · simp only [parseSigmaRevAux] at h
      rcases ih (true :: bacc) h with ⟨i, rfl, rfl⟩
      exact ⟨true :: i, by simp [List.append_assoc], rfl⟩
    all_goals
      simp only [parseSigmaRevAux, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨[], by simp⟩

private theorem parseSigmaRevAux_liftSigma (i : List Bool) (bacc : List Bool) (t : List Src8) :
    parseSigmaRevAux bacc (liftSigma i ++ .d :: t) = some (i.reverse ++ bacc, .d :: t) := by
  induction i generalizing bacc with
  | nil => rfl
  | cons b bs ih =>
    have hmap : liftSigma (b :: bs) ++ .d :: t = sigmaToSrc8 b :: (liftSigma bs ++ .d :: t) := rfl
    rw [hmap]
    cases b
    · simp only [sigmaToSrc8, parseSigmaRevAux]
      rw [ih]
      simp [List.append_assoc]
    · simp only [sigmaToSrc8, parseSigmaRevAux]
      rw [ih]
      simp [List.append_assoc]

private theorem countRepeatSrc_iff (cTarget : Src8) (acc n : ℕ) (rest : List Src8) :
    countRepeatSrc cTarget acc rest = some n ↔
      ∃ k, n = acc + k ∧ rest = List.replicate k cTarget := by
  induction rest generalizing acc with
  | nil =>
    simp only [countRepeatSrc, Option.some.injEq]
    constructor
    · rintro rfl; exact ⟨0, by simp⟩
    · rintro ⟨k, hk, hrep⟩
      have hk0 : k = 0 := by simpa using (congrArg List.length hrep).symm
      omega
  | cons ch xs ih =>
    simp only [countRepeatSrc]
    by_cases ha : ch = cTarget
    · subst ha
      simp only [beq_self_eq_true, ↓reduceIte, ih (acc + 1)]
      constructor
      · rintro ⟨k, rfl, rfl⟩; exact ⟨k + 1, by omega, rfl⟩
      · rintro ⟨k, rfl, hrep⟩
        cases k with
        | zero => simp at hrep
        | succ k' =>
          simp only [List.replicate_succ, List.cons.injEq] at hrep
          exact ⟨k', by omega, hrep.2⟩
    · have hbeq : (ch == cTarget) = false := beq_false_of_ne ha
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_iff, not_exists, not_and]
      intro k _ hrep
      cases k with
      | zero => simp at hrep
      | succ k' =>
        simp only [List.replicate_succ, List.cons.injEq] at hrep
        exact ha hrep.1

private theorem splitLeadingRepeat_eq (cTarget : Src8) (acc : ℕ) (x : List Src8)
    (n : ℕ) (r : List Src8) (h : splitLeadingRepeat cTarget acc x = (n, r)) :
    ∃ k, n = acc + k ∧ x = List.replicate k cTarget ++ r ∧ r.head? ≠ some cTarget := by
  induction x generalizing acc with
  | nil =>
    simp only [splitLeadingRepeat, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨0, by simp⟩
  | cons ch xs ih =>
    simp only [splitLeadingRepeat] at h
    by_cases ha : ch = cTarget
    · subst ha
      simp only [beq_self_eq_true, ↓reduceIte] at h
      rcases ih (acc + 1) h with ⟨k, rfl, rfl, hr⟩
      exact ⟨k + 1, by omega, by simp [List.replicate_succ], hr⟩
    · have hbeq : (ch == cTarget) = false := beq_false_of_ne ha
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨0, by simp, rfl, by simp [ha]⟩

private theorem splitLeadingRepeat_replicate (cTarget : Src8) (acc k : ℕ) (r : List Src8)
    (hr : r.head? ≠ some cTarget) :
    splitLeadingRepeat cTarget acc (List.replicate k cTarget ++ r) = (acc + k, r) := by
  induction k generalizing acc with
  | zero =>
    cases r with
    | nil => rfl
    | cons ch xs =>
      have ha : ch ≠ cTarget := by simpa using hr
      simp [splitLeadingRepeat, ha]
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append, splitLeadingRepeat, beq_self_eq_true,
      ↓reduceIte, ih (acc + 1)]
    congr 1
    omega

private theorem parseSigmaFwdAux_iff (rest : List Src8) (bacc j : List Bool) :
    parseSigmaFwdAux bacc rest = some j ↔
      ∃ j' : List Bool, j = bacc.reverse ++ j' ∧ rest = liftSigma j' := by
  induction rest generalizing bacc with
  | nil =>
    simp only [parseSigmaFwdAux, Option.some.injEq]
    constructor
    · rintro rfl; exact ⟨[], by simp⟩
    · rintro ⟨j', rfl, hnil⟩
      cases j' with
      | nil => simp
      | cons b _ => cases b <;> simp [liftSigma, sigmaToSrc8] at hnil
  | cons ch xs ih =>
    cases ch
    · simp only [parseSigmaFwdAux, ih (false :: bacc)]
      constructor
      · rintro ⟨j', rfl, rfl⟩
        exact ⟨false :: j', by simp [List.append_assoc], rfl⟩
      · rintro ⟨j', rfl, hmap⟩
        cases j' with
        | nil => simp [liftSigma] at hmap
        | cons b bs =>
          cases b <;> simp [liftSigma, sigmaToSrc8] at hmap
          exact ⟨bs, by simp [List.append_assoc], hmap⟩
    · simp only [parseSigmaFwdAux, ih (true :: bacc)]
      constructor
      · rintro ⟨j', rfl, rfl⟩
        exact ⟨true :: j', by simp [List.append_assoc], rfl⟩
      · rintro ⟨j', rfl, hmap⟩
        cases j' with
        | nil => simp [liftSigma] at hmap
        | cons b bs =>
          cases b <;> simp [liftSigma, sigmaToSrc8] at hmap
          exact ⟨bs, by simp [List.append_assoc], hmap⟩
    all_goals
      simp only [parseSigmaFwdAux, reduceCtorEq, false_iff, not_exists, not_and]
      intro j' _ hmap
      cases j' with
      | nil => simp [liftSigma] at hmap
      | cons b bs => cases b <;> simp [liftSigma, sigmaToSrc8] at hmap

theorem checkTaggedI_iff (x : List Src8) :
    checkTaggedI x = true ↔ x ∈ taggedI := by
  cases x with
  | nil =>
    simp [checkTaggedI, taggedI]
  | cons ch xs =>
    unfold checkTaggedI
    dsimp only
    constructor
    · intro h
      cases hp : parseSigmaRevAux [] (ch :: xs) with
      | none => simp [hp] at h
      | some p =>
        rcases p with ⟨iRev, rest⟩
        cases rest with
        | nil => simp [hp] at h
        | cons r rs =>
          cases r <;> simp [hp] at h
          case d =>
            cases hc : countRepeatSrc .c 0 rs with
            | none => simp [hc] at h
            | some n =>
              cases n with
              | zero => simp [hc] at h
              | succ m =>
                simp only [hc] at h
                obtain ⟨i, hiRev, hx⟩ := parseSigmaRevAux_eq (ch :: xs) (.d :: rs) [] iRev hp
                have hi : iRev.reverse = i := by simp [hiRev]
                rw [hi] at h
                obtain ⟨hclique, himem, _⟩ := (checkCliqueBits_true_true_iff i m).mp h
                obtain ⟨k, hk, hrs⟩ := (countRepeatSrc_iff .c 0 (m + 1) rs).mp hc
                have hkm : k = m + 1 := by omega
                subst hkm
                right
                refine ⟨maskSet (toBitsLSB m), i, hclique, himem, ?_⟩
                rw [cliqueIndex_maskSet_toBitsLSB, hx, hrs]
                simp [List.append_assoc]
    · rintro (hnil | ⟨S, i, hS, hi, hxeq⟩)
      · simp at hnil
      · have hp := parseSigmaRevAux_liftSigma i [] (List.replicate (cliqueIndex S) .c)
        have hxeq' : ch :: xs = liftSigma i ++ .d :: List.replicate (cliqueIndex S) .c := by
          simpa [List.append_assoc] using hxeq
        rw [hxeq', hp]
        dsimp only
        have hc : countRepeatSrc .c 0 (List.replicate (cliqueIndex S) .c) =
            some (cliqueIndex S) :=
          (countRepeatSrc_iff .c 0 (cliqueIndex S) _).mpr ⟨cliqueIndex S, by omega, rfl⟩
        rw [hc]
        have hsum_pos : 0 < ∑ y ∈ S, 2 ^ shortlexEncode y := by
          rcases hS.1 with ⟨w, hw⟩
          exact lt_of_lt_of_le (Nat.pow_pos (by omega))
            (Finset.single_le_sum (fun z _ => Nat.zero_le (2 ^ shortlexEncode z)) hw)
        set m := ∑ y ∈ S, 2 ^ shortlexEncode y
        have hidx : cliqueIndex S = m + 1 := rfl
        rw [hidx]
        dsimp only
        have hmask : maskSet (toBitsLSB m) = S :=
          cliqueIndex_injective (cliqueIndex_maskSet_toBitsLSB m)
        have hrev : (i.reverse ++ ([] : List Bool)).reverse = i := by simp
        rw [hrev]
        exact (checkCliqueBits_true_true_iff i m).mpr ⟨hmask ▸ hS, hmask ▸ hi, hsum_pos⟩

theorem checkTaggedJ_iff (x : List Src8) :
    checkTaggedJ x = true ↔ x ∈ taggedJ := by
  cases x with
  | nil =>
    simp [checkTaggedJ, taggedJ]
  | cons ch xs =>
    unfold checkTaggedJ
    dsimp only
    constructor
    · intro h
      cases hs : splitLeadingRepeat .e 0 (ch :: xs) with
      | mk n rest =>
        cases n with
        | zero => simp [hs] at h
        | succ m =>
          cases rest with
          | nil => simp [hs] at h
          | cons r rs =>
            cases r <;> simp [hs] at h
            case f =>
              cases hp : parseSigmaFwdAux [] rs with
              | none => simp [hp] at h
              | some j =>
                simp only [hp] at h
                obtain ⟨hclique, hjmem, _⟩ := (checkCliqueBits_false_false_iff j m).mp h
                obtain ⟨k, hk, hx, _⟩ := splitLeadingRepeat_eq .e 0 (ch :: xs) (m + 1) (.f :: rs) hs
                have hkm : k = m + 1 := by omega
                subst hkm
                obtain ⟨j', hj', hrs⟩ := (parseSigmaFwdAux_iff rs [] j).mp hp
                have hjj' : j = j' := by simpa using hj'
                subst hjj'
                right
                refine ⟨maskSet (toBitsLSB m), j, hclique, hjmem, ?_⟩
                rw [cliqueIndex_maskSet_toBitsLSB, hx, hrs]
                simp [List.append_assoc]
    · rintro (hnil | ⟨T, j, hT, hj, hxeq⟩)
      · simp at hnil
      · have hxeq' : ch :: xs = List.replicate (cliqueIndex T) .e ++ .f :: liftSigma j := by
          simpa [List.append_assoc] using hxeq
        have hs := splitLeadingRepeat_replicate .e 0 (cliqueIndex T) (.f :: liftSigma j)
          (by simp)
        rw [Nat.zero_add] at hs
        rw [hxeq', hs]
        have hsum_pos : 0 < ∑ y ∈ T, 2 ^ shortlexEncode y := by
          rcases hT.1 with ⟨w, hw⟩
          exact lt_of_lt_of_le (Nat.pow_pos (by omega))
            (Finset.single_le_sum (fun z _ => Nat.zero_le (2 ^ shortlexEncode z)) hw)
        set m := ∑ y ∈ T, 2 ^ shortlexEncode y
        have hidx : cliqueIndex T = m + 1 := rfl
        rw [hidx]
        dsimp only
        have hp : parseSigmaFwdAux [] (liftSigma j) = some j :=
          (parseSigmaFwdAux_iff (liftSigma j) [] j).mpr ⟨j, by simp, rfl⟩
        rw [hp]
        dsimp only
        have hmask : maskSet (toBitsLSB m) = T :=
          cliqueIndex_injective (cliqueIndex_maskSet_toBitsLSB m)
        exact (checkCliqueBits_false_false_iff j m).mpr ⟨hmask ▸ hT, hmask ▸ hj, hsum_pos⟩

theorem checkLangMulJI_iff (seg : List Src8) :
    checkLangMulJI seg = true ↔ seg ∈ langMul taggedJ taggedI := by
  unfold checkLangMulJI
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, checkTaggedJ_iff, checkTaggedI_iff]
  constructor
  · rintro ⟨k, _, hJ, hI⟩
    exact ⟨seg.take k, hJ, seg.drop k, hI, List.take_append_drop k seg⟩
  · rintro ⟨u, hu, v, hv, rfl⟩
    refine ⟨u.length, by simp, ?_, ?_⟩
    · simpa [List.take_left] using hu
    · simpa [List.drop_left] using hv

private theorem mem_unmarkedWords_iff_not_mem_a {w : List Src8} :
    w ∈ UnmarkedWords ↔ Src8.a ∉ w := by
  simp only [UnmarkedWords, Set.mem_ofPred_eq]
  constructor
  · intro h ha
    have := h .a ha
    simp [isUnmarkedLetter] at this
  · intro h x hx
    have hne : x ≠ .a := fun heq => h (heq ▸ hx)
    cases x <;> simp_all [isUnmarkedLetter]

private theorem splitFirstA_none_iff (u : List Src8) :
    splitFirstA u = none ↔ Src8.a ∉ u := by
  induction u with
  | nil => simp [splitFirstA]
  | cons x xs ih =>
    cases x <;> simp [splitFirstA, ih]

private theorem splitFirstA_some {u seg rest : List Src8}
    (h : splitFirstA u = some (seg, rest)) :
    Src8.a ∉ seg ∧ u = seg ++ [.a] ++ rest := by
  induction u generalizing seg rest with
  | nil => simp [splitFirstA] at h
  | cons x xs ih =>
    cases x <;> simp only [splitFirstA] at h
    case a =>
      obtain ⟨rfl, rfl⟩ := Option.some.inj h
      simp
    all_goals
      rcases Option.map_eq_some_iff.mp h with ⟨p, hp, hpeq⟩
      obtain ⟨rfl, rfl⟩ := hpeq
      obtain ⟨hnota, heq⟩ := ih hp
      exact ⟨by simp [hnota], by simp [heq]⟩

private theorem first_a_unique {s₁ s₂ r₁ r₂ : List Src8}
    (h₁ : Src8.a ∉ s₁) (h₂ : Src8.a ∉ s₂)
    (heq : s₁ ++ [.a] ++ r₁ = s₂ ++ [.a] ++ r₂) :
    s₁ = s₂ ∧ r₁ = r₂ := by
  have hlen : s₁.length = s₂.length := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hget : (s₁ ++ [.a] ++ r₁)[s₁.length]? = (s₂ ++ [.a] ++ r₂)[s₁.length]? :=
        congrArg (·[s₁.length]?) heq
      have hL : (s₁ ++ [.a] ++ r₁)[s₁.length]? = some Src8.a := by
        simp [List.append_assoc]
      have hR : (s₂ ++ [.a] ++ r₂)[s₁.length]? = some s₂[s₁.length] := by
        simp [List.append_assoc, List.getElem?_append_left hlt]
      rw [hL, hR, Option.some.injEq] at hget
      exact h₂ (hget ▸ List.getElem_mem hlt)
    · have hget : (s₁ ++ [.a] ++ r₁)[s₂.length]? = (s₂ ++ [.a] ++ r₂)[s₂.length]? :=
        congrArg (·[s₂.length]?) heq
      have hL : (s₁ ++ [.a] ++ r₁)[s₂.length]? = some s₁[s₂.length] := by
        simp [List.append_assoc, List.getElem?_append_left hgt]
      have hR : (s₂ ++ [.a] ++ r₂)[s₂.length]? = some Src8.a := by
        simp [List.append_assoc]
      rw [hL, hR, Option.some.injEq] at hget
      exact h₁ (hget.symm ▸ List.getElem_mem hgt)
  have heq' : s₁ ++ (.a :: r₁) = s₂ ++ (.a :: r₂) := by
    simpa [List.append_assoc] using heq
  obtain ⟨hs, hr⟩ := List.append_inj heq' hlen
  exact ⟨hs, by simpa using hr⟩

private theorem mem_wordMonoid_gap_a_cases {m : List Src8}
    (hm : m ∈ WordMonoid (langMul (interiorGap taggedI taggedJ) {[Src8.a]})) :
    m = [] ∨ ∃ g ∈ interiorGap taggedI taggedJ, ∃ m' ∈ WordMonoid (langMul (interiorGap taggedI taggedJ) {[Src8.a]}),
      m = g ++ [.a] ++ m' := by
  rcases hm with ⟨ws, hws, rfl⟩
  cases ws with
  | nil => left; rfl
  | cons w rest =>
    right
    have hw := hws w (by simp)
    rcases hw with ⟨g, hg, a_w, ha_w, rfl⟩
    rw [Set.mem_singleton_iff] at ha_w
    subst ha_w
    refine ⟨g, hg, rest.flatten, ⟨rest, fun z hz => hws z (by simp [hz]), rfl⟩, by simp⟩

private theorem checkInteriorAndEnd_iff (rest : List Src8) :
    checkInteriorAndEnd rest = true ↔
      rest ∈ langMul (WordMonoid (langMul (interiorGap taggedI taggedJ) {[Src8.a]})) taggedJ := by
  induction hn : rest.length using Nat.strong_induction_on generalizing rest with
  | _ n ih =>
    subst hn
    rw [checkInteriorAndEnd]
    split
    next hs =>
      have hnota : Src8.a ∉ rest := (splitFirstA_none_iff rest).mp hs
      rw [checkTaggedJ_iff]
      constructor
      · intro hj
        exact ⟨[], nil_mem_wordMonoid _, rest, hj, by simp⟩
      · rintro ⟨m, hm, j, hj, rfl⟩
        rcases mem_wordMonoid_gap_a_cases hm with rfl | ⟨g, _, m', _, rfl⟩
        · simpa using hj
        · exfalso; apply hnota; simp
    next seg rest' hs =>
      obtain ⟨hseg_na, hrest_eq⟩ := splitFirstA_some hs
      have hlt : rest'.length < rest.length := splitFirstA_snd_length_lt hs
      simp only [Bool.and_eq_true, Bool.not_eq_true']
      rw [ih rest'.length hlt rest' rfl]
      constructor
      · rintro ⟨hnotji, hrest'⟩
        have hji : seg ∉ langMul taggedJ taggedI := by
          intro hmem
          have := (checkLangMulJI_iff seg).mpr hmem
          simp [hnotji] at this
        have hseg_gap : seg ∈ interiorGap taggedI taggedJ :=
          ⟨mem_unmarkedWords_iff_not_mem_a.mpr hseg_na, hji⟩
        rcases hrest' with ⟨m', hm', j, hj, rfl⟩
        have hm : seg ++ [.a] ++ m' ∈
            WordMonoid (langMul (interiorGap taggedI taggedJ) {[Src8.a]}) := by
          have h1 : seg ++ [.a] ∈ langMul (interiorGap taggedI taggedJ) {[Src8.a]} :=
            ⟨seg, hseg_gap, [.a], rfl, rfl⟩
          exact append_mem_wordMonoid (mem_wordMonoid_of_mem h1) hm'
        refine ⟨seg ++ [.a] ++ m', hm, j, hj, ?_⟩
        rw [hrest_eq]; simp [List.append_assoc]
      · rintro ⟨m, hm, j, hj, hmjeq⟩
        rcases mem_wordMonoid_gap_a_cases hm with rfl | ⟨g, hg, m', hm', rfl⟩
        · exfalso
          have hja : Src8.a ∉ j := mem_unmarkedWords_iff_not_mem_a.mp (taggedJ_subset_unmarked hj)
          apply hja
          change [] ++ j = rest at hmjeq
          rw [List.nil_append] at hmjeq
          rw [hmjeq, hrest_eq]
          simp
        · have hg_na : Src8.a ∉ g := mem_unmarkedWords_iff_not_mem_a.mp hg.1
          have heq_cat : seg ++ [.a] ++ rest' = g ++ [.a] ++ (m' ++ j) := by
            rw [← hrest_eq, ← hmjeq]
            simp [List.append_assoc]
          obtain ⟨rfl, htail⟩ := first_a_unique hseg_na hg_na heq_cat
          refine ⟨?_, m', hm', j, hj, htail.symm⟩
          have hnotji : seg ∉ langMul taggedJ taggedI := hg.2
          by_contra htrue
          have hbool : checkLangMulJI seg = true := by
            cases hc : checkLangMulJI seg <;> simp_all
          exact hnotji ((checkLangMulJI_iff seg).mp hbool)

theorem checkEndpointSource_iff (u : List Src8) :
    checkEndpointSource u = true ↔ u ∈ endpointSourceCode := by
  unfold checkEndpointSource endpointSourceCode taggedSourceCode
  cases hs : splitFirstA u with
  | none =>
    have hnota : Src8.a ∉ u := (splitFirstA_none_iff u).mp hs
    simp only [Bool.false_eq_true, false_iff]
    rintro ⟨i, _, _, ⟨a_w, ha_w, t, _, rfl⟩, rfl⟩
    rw [Set.mem_singleton_iff] at ha_w
    subst ha_w
    apply hnota
    simp
  | some p =>
    rcases p with ⟨seg₀, rest⟩
    obtain ⟨hseg₀_na, hu_eq⟩ := splitFirstA_some hs
    simp only [Bool.and_eq_true, checkTaggedI_iff, checkInteriorAndEnd_iff]
    constructor
    · rintro ⟨hi, hrest⟩
      refine ⟨seg₀, hi, [.a] ++ rest, ⟨[.a], rfl, rest, hrest, rfl⟩, ?_⟩
      rw [hu_eq]; simp [List.append_assoc]
    · rintro ⟨i, hi, _, ⟨a_w, ha_w, t, ht, rfl⟩, heq⟩
      rw [Set.mem_singleton_iff] at ha_w
      subst ha_w
      have hi_na : Src8.a ∉ i := mem_unmarkedWords_iff_not_mem_a.mp (taggedI_subset_unmarked hi)
      have heq_cat : seg₀ ++ [.a] ++ rest = i ++ [.a] ++ t := by
        rw [← hu_eq, ← heq]
        simp [List.append_assoc]
      obtain ⟨rfl, rfl⟩ := first_a_unique hseg₀_na hi_na heq_cat
      exact ⟨hi, ht⟩


/-- Soundness and completeness of `decEndpointBinary` for `endpointBinaryCode`. -/
theorem decEndpointBinary_iff (w : List Bin) :
    decEndpointBinary w = true ↔ w ∈ endpointBinaryCode := by
  unfold decEndpointBinary
  cases h : decodeHMap w with
  | none =>
    simp only [Bool.false_eq_true, false_iff]
    rintro ⟨u, _, hu⟩
    have hdec := (decodeHMap_iff w u).mpr hu
    rw [h] at hdec
    cases hdec
  | some u =>
    have hu : hMap u = w := (decodeHMap_iff w u).mp h
    rw [checkEndpointSource_iff]
    constructor
    · intro hsrc
      exact ⟨u, hsrc, hu⟩
    · rintro ⟨u', hu', hu'w⟩
      have heq : u' = u := hMap_injective (hu'w.trans hu.symm)
      rwa [← heq]

end FunctionalSpec

section StructuredTM2Compiler

/-- Straight-line and finite-branching atomic action executed within one `TM2.step`. -/
inductive Act (K : Type) (Γ : K → Type) (σ : Type) : Type
  | nop
  | push (k : K) (f : σ → Γ k)
  | peek (k : K) (f : σ → Option (Γ k) → σ)
  | pop (k : K) (f : σ → Option (Γ k) → σ)
  | load (f : σ → σ)
  | seq (a b : Act K Γ σ)
  | ite (c : σ → Bool) (a b : Act K Γ σ)

/-- State component of a `TM2.Cfg` (registers plus all stack contents). -/
structure TMState (K : Type) (Γ : K → Type) (σ : Type) where
  var : σ
  stk : ∀ k, List (Γ k)

/-- Functional semantics of an atomic action `Act`. -/
def Act.eval {K : Type} [DecidableEq K] {Γ : K → Type} {σ : Type} :
    Act K Γ σ → TMState K Γ σ → TMState K Γ σ
  | .nop, s => s
  | .push k f, s => ⟨s.var, Function.update s.stk k (f s.var :: s.stk k)⟩
  | .peek k f, s => ⟨f s.var (s.stk k).head?, s.stk⟩
  | .pop k f, s => ⟨f s.var (s.stk k).head?, Function.update s.stk k (s.stk k).tail⟩
  | .load f, s => ⟨f s.var, s.stk⟩
  | .seq a b, s => b.eval (a.eval s)
  | .ite c a b, s => if c s.var then a.eval s else b.eval s

/-- Compile an atomic action into a `TM2.Stmt` followed by continuation `cont`. -/
def Act.toStmt {K : Type} {Γ : K → Type} {Λ σ : Type} :
    Act K Γ σ → Turing.TM2.Stmt Γ Λ σ → Turing.TM2.Stmt Γ Λ σ
  | .nop, cont => cont
  | .push k f, cont => .push k f cont
  | .peek k f, cont => .peek k f cont
  | .pop k f, cont => .pop k f cont
  | .load f, cont => .load f cont
  | .seq a b, cont => a.toStmt (b.toStmt cont)
  | .ite c a b, cont => .branch c (a.toStmt cont) (b.toStmt cont)

theorem Act.stepAux_toStmt {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (a : Act K Γ σ) (cont : Turing.TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) :
    Turing.TM2.stepAux (a.toStmt cont) v S =
      Turing.TM2.stepAux cont (a.eval ⟨v, S⟩).var (a.eval ⟨v, S⟩).stk := by
  induction a generalizing cont v S with
  | nop => rfl
  | push _ _ => rfl
  | peek _ _ => rfl
  | pop _ _ => rfl
  | load _ => rfl
  | seq a b iha ihb =>
    simp only [Act.toStmt, Act.eval]
    rw [iha, ihb]
  | ite c a b iha ihb =>
    simp only [Act.toStmt, Act.eval, Turing.TM2.stepAux]
    cases hc : c v
    · simp [ihb]
    · simp [iha]

/-- Structured imperative multi-stack programs compiling directly to finite `TM2`. -/
inductive Prog (K : Type) (Γ : K → Type) (σ : Type) : Type
  | act (a : Act K Γ σ)
  | seq (p q : Prog K Γ σ)
  | ite (c : σ → Bool) (p q : Prog K Γ σ)
  | while (c : σ → Bool) (body : Prog K Γ σ)

/-- Finite label space generated structurally from a `Prog`. -/
def Prog.Label {K : Type} {Γ : K → Type} {σ : Type} : Prog K Γ σ → Type
  | .act _ => Unit
  | .seq p q => p.Label ⊕ q.Label
  | .ite _ p q => Option (p.Label ⊕ q.Label)
  | .while _ body => Option body.Label

instance Prog.Label.fintype {K : Type} {Γ : K → Type} {σ : Type} :
    ∀ p : Prog K Γ σ, Fintype p.Label
  | .act _ => inferInstanceAs (Fintype Unit)
  | .seq p q =>
    letI := Prog.Label.fintype p
    letI := Prog.Label.fintype q
    inferInstanceAs (Fintype (p.Label ⊕ q.Label))
  | .ite _ p q =>
    letI := Prog.Label.fintype p
    letI := Prog.Label.fintype q
    inferInstanceAs (Fintype (Option (p.Label ⊕ q.Label)))
  | .while _ body =>
    letI := Prog.Label.fintype body
    inferInstanceAs (Fintype (Option body.Label))

instance Prog.Label.decidableEq {K : Type} {Γ : K → Type} {σ : Type} :
    ∀ p : Prog K Γ σ, DecidableEq p.Label
  | .act _ => inferInstanceAs (DecidableEq Unit)
  | .seq p q =>
    letI := Prog.Label.decidableEq p
    letI := Prog.Label.decidableEq q
    inferInstanceAs (DecidableEq (p.Label ⊕ q.Label))
  | .ite _ p q =>
    letI := Prog.Label.decidableEq p
    letI := Prog.Label.decidableEq q
    inferInstanceAs (DecidableEq (Option (p.Label ⊕ q.Label)))
  | .while _ body =>
    letI := Prog.Label.decidableEq body
    inferInstanceAs (DecidableEq (Option body.Label))

/-- Entry label of a `Prog`. -/
def Prog.start {K : Type} {Γ : K → Type} {σ : Type} : (p : Prog K Γ σ) → p.Label
  | .act _ => ()
  | .seq p _ => Sum.inl p.start
  | .ite _ _ _ => none
  | .while _ _ => none

/-- Compile a `Prog` into `TM2.Stmt`s under embedding `emb : p.Label → Λ` and exit label `next`. -/
def Prog.compile {K : Type} {Γ : K → Type} {σ Λ : Type} :
    (p : Prog K Γ σ) → (p.Label → Λ) → Λ → p.Label → Turing.TM2.Stmt Γ Λ σ
  | .act a, _, next, () => a.toStmt (.goto fun _ => next)
  | .seq p q, emb, _next, Sum.inl l => p.compile (emb ∘ Sum.inl) (emb (Sum.inr q.start)) l
  | .seq _p q, emb, next, Sum.inr l => q.compile (emb ∘ Sum.inr) next l
  | .ite c p q, emb, _, none =>
      .branch c
        (.goto fun _ => emb (some (Sum.inl p.start)))
        (.goto fun _ => emb (some (Sum.inr q.start)))
  | .ite _ p _q, emb, next, some (Sum.inl l) => p.compile (emb ∘ some ∘ Sum.inl) next l
  | .ite _ _p q, emb, next, some (Sum.inr l) => q.compile (emb ∘ some ∘ Sum.inr) next l
  | .while c body, emb, next, none =>
      .branch c
        (.goto fun _ => emb (some body.start))
        (.goto fun _ => next)
  | .while _ body, emb, _, some l => body.compile (emb ∘ some) (emb none) l

/-- Predicate that a `TM2` transition table `m` realizes `p` at embedding `emb` with exit `next`. -/
def Compiles {K : Type} {Γ : K → Type} {σ Λ : Type}
    (m : Λ → Turing.TM2.Stmt Γ Λ σ) (p : Prog K Γ σ) (emb : p.Label → Λ) (next : Λ) : Prop :=
  ∀ l : p.Label, m (emb l) = p.compile emb next l

/-- Outcome of executing a compiled `Prog` starting at `start` and ending at `next`. -/
structure SpecOut {K : Type} [DecidableEq K] {Γ : K → Type} {σ : Type}
    {Λ : Type} (m : Λ → Turing.TM2.Stmt Γ Λ σ) (start next : Λ)
    (s : TMState K Γ σ) (post : TMState K Γ σ → TMState K Γ σ → Prop) (bound : ℕ) : Type where
  final : TMState K Γ σ
  ok : post s final
  eval : StateTransition.EvalsToInTime (Turing.TM2.step m)
    ⟨some start, s.var, s.stk⟩ (some ⟨some next, final.var, final.stk⟩) bound

/-- Constructive Hoare/runtime specification for a structured program `p`. -/
structure Spec {K : Type} [DecidableEq K] {Γ : K → Type} {σ : Type}
    (p : Prog K Γ σ) (pre : TMState K Γ σ → Prop)
    (post : TMState K Γ σ → TMState K Γ σ → Prop) (bound : TMState K Γ σ → ℕ) : Type 1 where
  run : ∀ {Λ : Type} (m : Λ → Turing.TM2.Stmt Γ Λ σ) (emb : p.Label → Λ) (next : Λ),
    Compiles m p emb next →
    ∀ s : TMState K Γ σ, pre s → SpecOut m (emb p.start) next s post (bound s)

private def evalsToInTime_step {α : Type*} {f : α → Option α} {a b : α} (h : f a = some b) :
    StateTransition.EvalsToInTime f a (some b) 1 :=
  ⟨⟨1, by change Option.bind (some a) f = some b; exact h⟩, le_rfl⟩

private def evalsToInTime_mono {α : Type*} {f : α → Option α} {a : α} {b : Option α}
    {m₁ m₂ : ℕ} (hle : m₁ ≤ m₂) (h : StateTransition.EvalsToInTime f a b m₁) :
    StateTransition.EvalsToInTime f a b m₂ :=
  ⟨h.toEvalsTo, le_trans h.steps_le_m hle⟩

def Spec.act {K : Type} [DecidableEq K] {Γ : K → Type} {σ : Type}
    (a : Act K Γ σ) :
    Spec (.act a) (fun _ => True) (fun s s' => s' = a.eval s) (fun _ => 1) :=
  ⟨fun m emb next hcomp s _ =>
    ⟨a.eval s, rfl, evalsToInTime_step (by
      simp only [Turing.TM2.step, Prog.start, hcomp (), Prog.compile, Act.stepAux_toStmt,
        Turing.TM2.stepAux])⟩⟩

def Spec.weaken {K : Type} [DecidableEq K] {Γ : K → Type} {σ : Type}
    {p : Prog K Γ σ} {pre₁ pre₂ : TMState K Γ σ → Prop}
    {post₁ post₂ : TMState K Γ σ → TMState K Γ σ → Prop} {b₁ b₂ : TMState K Γ σ → ℕ}
    (hp : Spec p pre₁ post₁ b₁)
    (hpre : ∀ s, pre₂ s → pre₁ s)
    (hpost : ∀ s s', pre₂ s → post₁ s s' → post₂ s s')
    (hb : ∀ s, pre₂ s → b₁ s ≤ b₂ s) :
    Spec p pre₂ post₂ b₂ :=
  ⟨fun m emb next hcomp s hs =>
    let r := hp.run m emb next hcomp s (hpre s hs)
    ⟨r.final, hpost s r.final hs r.ok, evalsToInTime_mono (hb s hs) r.eval⟩⟩

def Spec.seq {K : Type} [DecidableEq K] {Γ : K → Type} {σ : Type}
    {p q : Prog K Γ σ} {pre₁ pre₂ : TMState K Γ σ → Prop}
    {post₁ post₂ : TMState K Γ σ → TMState K Γ σ → Prop}
    {b₁ b₂ totalTime : TMState K Γ σ → ℕ}
    (hp : Spec p pre₁ post₁ b₁)
    (hq : Spec q pre₂ post₂ b₂)
    (hmid : ∀ s s', pre₁ s → post₁ s s' → pre₂ s')
    (hb : ∀ s s', pre₁ s → post₁ s s' → b₁ s + b₂ s' ≤ totalTime s) :
    Spec (.seq p q) pre₁ (fun s s'' => ∃ s', post₁ s s' ∧ post₂ s' s'') totalTime :=
  ⟨fun m emb next hcomp s hs =>
    let hcomp₁ : Compiles m p (emb ∘ Sum.inl) (emb (Sum.inr q.start)) := fun l => hcomp (Sum.inl l)
    let hcomp₂ : Compiles m q (emb ∘ Sum.inr) next := fun l => hcomp (Sum.inr l)
    let r₁ := hp.run m (emb ∘ Sum.inl) (emb (Sum.inr q.start)) hcomp₁ s hs
    let r₂ := hq.run m (emb ∘ Sum.inr) next hcomp₂ r₁.final (hmid s r₁.final hs r₁.ok)
    let ht := StateTransition.EvalsToInTime.trans (Turing.TM2.step m) (b₁ s) (b₂ r₁.final)
      ⟨some (emb (Sum.inl p.start)), s.var, s.stk⟩
      ⟨some (emb (Sum.inr q.start)), r₁.final.var, r₁.final.stk⟩
      (some ⟨some next, r₂.final.var, r₂.final.stk⟩) r₁.eval r₂.eval
    let hle := hb s r₁.final hs r₁.ok
    ⟨r₂.final, ⟨r₁.final, r₁.ok, r₂.ok⟩, evalsToInTime_mono (m₂ := totalTime s) (by omega) ht⟩⟩

def Spec.ite {K : Type} [DecidableEq K] {Γ : K → Type} {σ : Type}
    {c : σ → Bool} {p q : Prog K Γ σ} {pre : TMState K Γ σ → Prop}
    {post₁ post₂ : TMState K Γ σ → TMState K Γ σ → Prop} {b₁ b₂ : TMState K Γ σ → ℕ}
    (hp : Spec p (fun s => pre s ∧ c s.var = true) post₁ b₁)
    (hq : Spec q (fun s => pre s ∧ c s.var = false) post₂ b₂) :
    Spec (.ite c p q) pre
      (fun s s' => if c s.var then post₁ s s' else post₂ s s')
      (fun s => 1 + if c s.var then b₁ s else b₂ s) := by
  refine ⟨fun {Λ} m emb next hcomp s hs => ?_⟩
  have hcomp₁ : Compiles m p (emb ∘ some ∘ Sum.inl) next :=
    fun l => hcomp (some (Sum.inl l))
  have hcomp₂ : Compiles m q (emb ∘ some ∘ Sum.inr) next :=
    fun l => hcomp (some (Sum.inr l))
  cases hc : c s.var
  · have hstep : Turing.TM2.step m ⟨some (emb none), s.var, s.stk⟩ =
        some ⟨some (emb (some (Sum.inr q.start))), s.var, s.stk⟩ := by
      simp [Turing.TM2.step, hcomp none, Prog.compile, Turing.TM2.stepAux, hc]
    have h1 := evalsToInTime_step hstep
    let r := hq.run m (emb ∘ some ∘ Sum.inr) next hcomp₂ s ⟨hs, hc⟩
    have ht := StateTransition.EvalsToInTime.trans (Turing.TM2.step m) 1 (b₂ s)
      ⟨some (emb none), s.var, s.stk⟩
      ⟨some (emb (some (Sum.inr q.start))), s.var, s.stk⟩
      (some ⟨some next, r.final.var, r.final.stk⟩) h1 r.eval
    refine ⟨r.final, by simpa [hc] using r.ok, ?_⟩
    simpa [Prog.start, hc, Nat.add_comm] using ht
  · have hstep : Turing.TM2.step m ⟨some (emb none), s.var, s.stk⟩ =
        some ⟨some (emb (some (Sum.inl p.start))), s.var, s.stk⟩ := by
      simp [Turing.TM2.step, hcomp none, Prog.compile, Turing.TM2.stepAux, hc]
    have h1 := evalsToInTime_step hstep
    let r := hp.run m (emb ∘ some ∘ Sum.inl) next hcomp₁ s ⟨hs, hc⟩
    have ht := StateTransition.EvalsToInTime.trans (Turing.TM2.step m) 1 (b₁ s)
      ⟨some (emb none), s.var, s.stk⟩
      ⟨some (emb (some (Sum.inl p.start))), s.var, s.stk⟩
      (some ⟨some next, r.final.var, r.final.stk⟩) h1 r.eval
    refine ⟨r.final, by simpa [hc] using r.ok, ?_⟩
    simpa [Prog.start, hc, Nat.add_comm] using ht

noncomputable def Spec.while {K : Type} [DecidableEq K] {Γ : K → Type} {σ : Type}
    {c : σ → Bool} {body : Prog K Γ σ}
    (inv : TMState K Γ σ → Prop) (μ : TMState K Γ σ → ℕ)
    (stepRel post : TMState K Γ σ → TMState K Γ σ → Prop)
    (bodyTime totalTime : TMState K Γ σ → ℕ)
    (hbody : Spec body (fun s => inv s ∧ c s.var = true) stepRel bodyTime)
    (hstep : ∀ s s', inv s → c s.var = true → stepRel s s' →
      inv s' ∧ μ s' < μ s ∧ (∀ s'', post s' s'' → post s s'') ∧
        1 + bodyTime s + totalTime s' ≤ totalTime s)
    (hexit : ∀ s, inv s → c s.var = false → post s s ∧ 1 ≤ totalTime s) :
    Spec (.while c body) inv post totalTime := by
  refine ⟨fun {Λ} m emb next hcomp => ?_⟩
  have hcompB : Compiles m body (emb ∘ some) (emb none) := fun l => hcomp (some l)
  let Motive : ℕ → Type := fun n =>
    ∀ (s : TMState K Γ σ), inv s → μ s = n →
      SpecOut m (emb none) next s post (totalTime s)
  have hmain : ∀ n, Motive n := by
    intro n
    refine Nat.strongRecOn n (fun n ih s hs hμ => ?_)
    cases hc : c s.var
    · obtain ⟨hpost, hle⟩ := hexit s hs hc
      refine ⟨s, hpost, evalsToInTime_mono (m₂ := totalTime s) hle (evalsToInTime_step ?_)⟩
      simp [Turing.TM2.step, hcomp none, Prog.compile, Turing.TM2.stepAux, hc]
    · let r₁ := hbody.run m (emb ∘ some) (emb none) hcompB s ⟨hs, hc⟩
      obtain ⟨hinv', hlt, htrans, hbound⟩ := hstep s r₁.final hs hc r₁.ok
      let r₂ := ih (μ r₁.final) (hμ ▸ hlt) r₁.final hinv' rfl
      have hbr : Turing.TM2.step m ⟨some (emb none), s.var, s.stk⟩ =
          some ⟨some (emb (some body.start)), s.var, s.stk⟩ := by
        simp [Turing.TM2.step, hcomp none, Prog.compile, Turing.TM2.stepAux, hc]
      have h1 := evalsToInTime_step hbr
      have h12 := StateTransition.EvalsToInTime.trans (Turing.TM2.step m) 1 (bodyTime s)
        ⟨some (emb none), s.var, s.stk⟩
        ⟨some (emb (some body.start)), s.var, s.stk⟩
        (some ⟨some (emb none), r₁.final.var, r₁.final.stk⟩) h1 r₁.eval
      have h123 := StateTransition.EvalsToInTime.trans (Turing.TM2.step m)
        (bodyTime s + 1) (totalTime r₁.final)
        ⟨some (emb none), s.var, s.stk⟩
        ⟨some (emb none), r₁.final.var, r₁.final.stk⟩
        (some ⟨some next, r₂.final.var, r₂.final.stk⟩) h12 r₂.eval
      exact ⟨r₂.final, htrans r₂.final r₂.ok,
        evalsToInTime_mono (m₂ := totalTime s) (by omega) h123⟩
  intro s hs
  exact hmain (μ s) s hs rfl

end StructuredTM2Compiler

section EndpointTM2Machine

/-- Stacks holding `Bool` values (input/output, bitmasks, decoded `Σ`-words, unary counters). -/
inductive BoolStk : Type
  | inp
  | out
  | word
  | maskCtr
  | maskBits
  | maskBits1
  | maskBits2
  | idx1
  | idx2
  | w1
  | w2
  | boolAux1
  | boolAux2
  deriving DecidableEq, Inhabited

instance : Fintype BoolStk where
  elems :=
    {.inp, .out, .word, .maskCtr, .maskBits, .maskBits1, .maskBits2,
      .idx1, .idx2, .w1, .w2, .boolAux1, .boolAux2}
  complete x := by cases x <;> simp

/-- Stacks holding `Src8` source symbols. -/
inductive SrcStk : Type
  | src
  | srcAux
  | seg
  | segWork
  | jiPrefixRev
  deriving DecidableEq, Inhabited

instance : Fintype SrcStk where
  elems := {.src, .srcAux, .seg, .segWork, .jiPrefixRev}
  complete x := by cases x <;> simp

/-- Stack index type of the endpoint `FinTM2`. -/
abbrev StkId : Type := BoolStk ⊕ SrcStk

/-- Stack element alphabet `Γ : StkId → Type`, finite for every stack. -/
abbrev StkAlpha : StkId → Type
  | .inl _ => Bool
  | .inr _ => Src8

instance instFintypeStkAlpha (k : StkId) : Fintype (StkAlpha k) := by
  cases k <;> dsimp [StkAlpha] <;> infer_instance

instance instDecidableEqStkAlpha (k : StkId) : DecidableEq (StkAlpha k) := by
  cases k <;> dsimp [StkAlpha] <;> infer_instance

/-- Finite register memory `σ` of the endpoint `FinTM2`, with non-aliasing flags across call levels. -/
structure Reg : Type where
  dfa          : Fin 7 := 0
  curBool      : Option Bool := none
  curBool2     : Option Bool := none
  curSrc       : Option Src8 := none
  flagHMap     : Bool := false
  flagParity   : Bool := false
  flagEq       : Bool := false
  flagBit      : Bool := false
  flagFound    : Bool := false
  flagOk       : Bool := false
  flagI        : Bool := false
  flagJ        : Bool := false
  flagJI       : Bool := false
  flagLoopJI   : Bool := false
  flagEnd      : Bool := false
  flagLoopMain : Bool := false
  flagFinal    : Bool := false
  firstBit     : Bool := false
  lastBit      : Bool := false
  deriving DecidableEq, Inhabited

private abbrev RegRep : Type :=
  (Fin 7 × Option Bool × Option Bool × Option Src8) ×
  (Bool × Bool × Bool × Bool × Bool) ×
  (Bool × Bool × Bool × Bool × Bool) ×
  (Bool × Bool × Bool × Bool × Bool)

private def regEquiv : Reg ≃ RegRep where
  toFun r :=
    ((r.dfa, r.curBool, r.curBool2, r.curSrc),
     (r.flagHMap, r.flagParity, r.flagEq, r.flagBit, r.flagFound),
     (r.flagOk, r.flagI, r.flagJ, r.flagJI, r.flagLoopJI),
     (r.flagEnd, r.flagLoopMain, r.flagFinal, r.firstBit, r.lastBit))
  invFun x :=
    ⟨x.1.1, x.1.2.1, x.1.2.2.1, x.1.2.2.2,
     x.2.1.1, x.2.1.2.1, x.2.1.2.2.1, x.2.1.2.2.2.1, x.2.1.2.2.2.2,
     x.2.2.1.1, x.2.2.1.2.1, x.2.2.1.2.2.1, x.2.2.1.2.2.2.1, x.2.2.1.2.2.2.2,
     x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1, x.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2⟩
  left_inv r := by cases r; rfl
  right_inv x := by
    rcases x with ⟨⟨a, b, c, d⟩, ⟨e, f, g, h, i⟩, ⟨j, k, l, m, n⟩, ⟨o, p, q, s, t⟩⟩
    rfl

instance : Fintype Reg :=
  Fintype.ofEquiv _ regEquiv.symm

private abbrev EpAct := Act StkId StkAlpha Reg
private abbrev EpProg := Prog StkId StkAlpha Reg

private def pushB (k : BoolStk) (f : Reg → Bool) : EpAct := .push (.inl k) f
private def peekB (k : BoolStk) (f : Reg → Option Bool → Reg) : EpAct := .peek (.inl k) f
private def popB (k : BoolStk) (f : Reg → Option Bool → Reg) : EpAct := .pop (.inl k) f
private def pushS (k : SrcStk) (f : Reg → Src8) : EpAct := .push (.inr k) f
private def peekS (k : SrcStk) (f : Reg → Option Src8 → Reg) : EpAct := .peek (.inr k) f
private def popS (k : SrcStk) (f : Reg → Option Src8 → Reg) : EpAct := .pop (.inr k) f

/-- Pop every element from a `BoolStk`. -/
def clearB (k : BoolStk) : EpProg :=
  .seq (.act (popB k fun r x => { r with curBool := x }))
    (.while (fun r => r.curBool.isSome)
      (.act (popB k fun r x => { r with curBool := x })))

/-- Pop every element from a `SrcStk`. -/
def clearS (k : SrcStk) : EpProg :=
  .seq (.act (popS k fun r x => { r with curSrc := x }))
    (.while (fun r => r.curSrc.isSome)
      (.act (popS k fun r x => { r with curSrc := x })))

/-- Reverse-move all booleans from `kSrc` onto `dst`. -/
def moveRevB (kSrc dst : BoolStk) : EpProg :=
  .seq (.act (popB kSrc fun r x => { r with curBool := x }))
    (.while (fun r => r.curBool.isSome)
      (.act (.seq (pushB dst fun r => r.curBool.getD false)
        (popB kSrc fun r x => { r with curBool := x }))))

/-- Reverse-move all `Src8` symbols from `kSrc` onto `dst`. -/
def moveRevS (kSrc dst : SrcStk) : EpProg :=
  .seq (.act (popS kSrc fun r x => { r with curSrc := x }))
    (.while (fun r => r.curSrc.isSome)
      (.act (.seq (pushS dst fun r => r.curSrc.getD .b0)
        (popS kSrc fun r x => { r with curSrc := x }))))

/-- Non-destructively copy `kSrc` onto `dst` (preserving `kSrc` and clearing scratch `aux`). -/
def copyB (kSrc dst aux : BoolStk) : EpProg :=
  .seq (moveRevB kSrc aux)
    (.seq (.act (popB aux fun r x => { r with curBool := x }))
      (.while (fun r => r.curBool.isSome)
        (.act (.seq (pushB kSrc fun r => r.curBool.getD false)
          (.seq (pushB dst fun r => r.curBool.getD false)
            (popB aux fun r x => { r with curBool := x }))))))

/-- Non-destructively copy `kSrc` onto `dst` (preserving `kSrc` and clearing scratch `aux`). -/
def copyS (kSrc dst aux : SrcStk) : EpProg :=
  .seq (moveRevS kSrc aux)
    (.seq (.act (popS aux fun r x => { r with curSrc := x }))
      (.while (fun r => r.curSrc.isSome)
        (.act (.seq (pushS kSrc fun r => r.curSrc.getD .b0)
          (.seq (pushS dst fun r => r.curSrc.getD .b0)
            (popS aux fun r x => { r with curSrc := x }))))))

/-- Reverse a `BoolStk` in place using two empty scratch stacks. -/
def reverseB (k aux1 aux2 : BoolStk) : EpProg :=
  .seq (moveRevB k aux1) (.seq (moveRevB aux1 aux2) (moveRevB aux2 k))

/-- Convert `M` unary `true` marks on `ctr` into `(toBitsLSB M).reverse` on `outRev`. -/
def unaryToBinaryProg (ctr outRev tmp : BoolStk) : EpProg :=
  .seq (.act (peekB ctr fun r x => { r with curBool := x }))
    (.while (fun r => r.curBool.isSome)
      (.seq (.act (.seq (.load fun r => { r with flagParity := false })
              (popB ctr fun r x => { r with curBool := x })))
        (.seq (.while (fun r => r.curBool.isSome)
                (.act (.seq (.load fun r => { r with flagParity := !r.flagParity })
                  (.seq (.ite (fun r => !r.flagParity) (pushB tmp fun _ => true) .nop)
                    (popB ctr fun r x => { r with curBool := x })))))
          (.seq (.act (pushB outRev fun r => r.flagParity))
            (.seq (moveRevB tmp ctr)
              (.act (peekB ctr fun r x => { r with curBool := x })))))))

/-- Decode unary index `idx` on `idxStk` into `shortlexDecode idx` (or its reverse) on `dstStk`. -/
def decodeWProg (idxStk dstStk : BoolStk) (revOut : Bool) : EpProg :=
  let base :=
    .seq (copyB idxStk .boolAux1 .boolAux2)
      (.seq (.act (pushB .boolAux1 fun _ => true))
        (.seq (unaryToBinaryProg .boolAux1 dstStk .boolAux2)
          (.act (popB dstStk fun r _ => r))))
  if revOut then .seq base (reverseB dstStk .boolAux1 .boolAux2) else base

/-- Non-destructively test `stk a == stk b`, storing the result in `flagEq`. -/
def eqBoolStkProg (a b aux1 aux2 : BoolStk) : EpProg :=
  .seq (.act (.seq (peekB a fun r x => { r with curBool := x })
          (.seq (peekB b fun r x => { r with curBool2 := x })
            (.load fun r => { r with flagEq := true }))))
    (.seq (.while (fun r => r.curBool.isSome && r.curBool2.isSome && (r.curBool == r.curBool2))
            (.act (.seq (popB a fun r _ => r)
              (.seq (pushB aux1 fun r => r.curBool.getD false)
                (.seq (popB b fun r _ => r)
                  (.seq (pushB aux2 fun r => r.curBool2.getD false)
                    (.seq (peekB a fun r x => { r with curBool := x })
                      (peekB b fun r x => { r with curBool2 := x }))))))))
      (.seq (.act (.load fun r => { r with flagEq := r.curBool.isNone && r.curBool2.isNone }))
        (.seq (moveRevB aux1 a) (moveRevB aux2 b))))

/-- Check whether `.w1` is a strict prefix of `.w2` with remainder `d` satisfying
`isRedBool d == targetRed`, updating `flagOk := flagOk && ok`, preserving `.w1`, clearing `.w2`. -/
def strictPrefixRedProg (targetRed : Bool) : EpProg :=
  .seq (.act (.seq (peekB .w1 fun r x => { r with curBool := x })
          (peekB .w2 fun r x => { r with curBool2 := x })))
    (.seq (.while (fun r => r.curBool.isSome && r.curBool2.isSome && (r.curBool == r.curBool2))
            (.act (.seq (popB .w1 fun r _ => r)
              (.seq (pushB .boolAux1 fun r => r.curBool.getD false)
                (.seq (popB .w2 fun r _ => r)
                  (.seq (peekB .w1 fun r x => { r with curBool := x })
                    (peekB .w2 fun r x => { r with curBool2 := x })))))))
      (.seq (.ite (fun r => r.curBool.isNone && r.curBool2.isSome)
              (.seq (.act (.seq (popB .w2 fun r x => { r with curBool := x })
                      (.load fun r =>
                        let b := r.curBool.getD false
                        { r with firstBit := b, lastBit := b })))
                (.seq (.act (popB .w2 fun r x => { r with curBool := x }))
                  (.seq (.while (fun r => r.curBool.isSome)
                          (.act (.seq (.load fun r => { r with lastBit := r.curBool.getD false })
                            (popB .w2 fun r x => { r with curBool := x }))))
                    (.act (.load fun r =>
                      { r with flagOk := r.flagOk && ((r.firstBit == r.lastBit) == targetRed) })))))
              (clearB .w2))
        (moveRevB .boolAux1 .w1)))

/-- Run `checkCliqueBits revWords targetRed` on `.word` and `.maskBits`, clearing both. -/
def checkCliqueProg (revWords targetRed : Bool) : EpProg :=
  .seq (copyB .maskBits .maskBits1 .boolAux1)
    (.seq (.act (.load fun r => { r with flagFound := false, flagOk := true }))
      (.seq (.act (peekB .maskBits1 fun r x => { r with curBool := x }))
        (.seq (.while (fun r => r.curBool.isSome)
                (.seq (.act (popB .maskBits1 fun r x => { r with flagBit := x == some true }))
                  (.seq (.ite (fun r => r.flagBit)
                          (.seq (decodeWProg .idx1 .w1 revWords)
                            (.seq (eqBoolStkProg .w1 .word .boolAux1 .boolAux2)
                              (.seq (.act (.load fun r =>
                                      { r with flagFound := r.flagFound || r.flagEq }))
                                (.seq (copyB .maskBits .maskBits2 .boolAux1)
                                  (.seq (.act (peekB .maskBits2 fun r x => { r with curBool := x }))
                                    (.seq (.while (fun r => r.curBool.isSome)
                                            (.seq (.act (popB .maskBits2 fun r x =>
                                                    { r with flagBit := x == some true }))
                                              (.seq (.ite (fun r => r.flagBit)
                                                      (.seq (decodeWProg .idx2 .w2 revWords)
                                                        (strictPrefixRedProg targetRed))
                                                      (.act .nop))
                                                (.seq (.act (pushB .idx2 fun _ => true))
                                                  (.act (peekB .maskBits2 fun r x =>
                                                    { r with curBool := x }))))))
                                      (.seq (clearB .idx2) (clearB .w1))))))))
                          (.act .nop))
                    (.seq (.act (pushB .idx1 fun _ => true))
                      (.act (peekB .maskBits1 fun r x => { r with curBool := x }))))))
          (.seq (clearB .idx1) (.seq (clearB .maskBits) (clearB .word))))))

/-- Check `taggedI` on `.segWork`, storing result in `flagI` and clearing `.segWork`. -/
def checkTaggedIProg : EpProg :=
  .seq (.act (peekS .segWork fun r x => { r with curSrc := x }))
    (.ite (fun r => r.curSrc.isNone)
      (.act (.load fun r => { r with flagI := true }))
      (.seq (.while (fun r => r.curSrc == some .b0 || r.curSrc == some .b1)
              (.act (.seq (popS .segWork fun r x => { r with curSrc := x })
                (.seq (pushB .word fun r => r.curSrc == some .b1)
                  (peekS .segWork fun r x => { r with curSrc := x })))))
        (.seq (.act (popS .segWork fun r x => { r with curSrc := x }))
          (.ite (fun r => r.curSrc == some .d)
            (.seq (.act (peekS .segWork fun r x => { r with curSrc := x }))
              (.seq (.while (fun r => r.curSrc == some .c)
                      (.act (.seq (popS .segWork fun r _ => r)
                        (.seq (pushB .maskCtr fun _ => true)
                          (peekS .segWork fun r x => { r with curSrc := x })))))
                (.seq (.act (popB .maskCtr fun r x => { r with curBool := x }))
                  (.ite (fun r => r.curBool.isSome && r.curSrc.isNone)
                    (.seq (unaryToBinaryProg .maskCtr .boolAux1 .boolAux2)
                      (.seq (moveRevB .boolAux1 .maskBits)
                        (.seq (checkCliqueProg true true)
                          (.act (.load fun r => { r with flagI := r.flagFound && r.flagOk })))))
                    (.seq (clearS .segWork)
                      (.seq (clearB .maskCtr)
                        (.seq (clearB .word)
                          (.act (.load fun r => { r with flagI := false })))))))))
            (.seq (clearS .segWork)
              (.seq (clearB .word)
                (.act (.load fun r => { r with flagI := false }))))))))

/-- Check `taggedJ` on `.segWork`, storing result in `flagJ` and clearing `.segWork`. -/
def checkTaggedJProg : EpProg :=
  .seq (.act (peekS .segWork fun r x => { r with curSrc := x }))
    (.ite (fun r => r.curSrc.isNone)
      (.act (.load fun r => { r with flagJ := true }))
      (.seq (.while (fun r => r.curSrc == some .e)
              (.act (.seq (popS .segWork fun r _ => r)
                (.seq (pushB .maskCtr fun _ => true)
                  (peekS .segWork fun r x => { r with curSrc := x })))))
        (.seq (.act (.seq (popB .maskCtr fun r x => { r with curBool := x })
                (popS .segWork fun r x => { r with curSrc := x })))
          (.ite (fun r => r.curBool.isSome && (r.curSrc == some .f))
            (.seq (.act (peekS .segWork fun r x => { r with curSrc := x }))
              (.seq (.while (fun r => r.curSrc == some .b0 || r.curSrc == some .b1)
                      (.act (.seq (popS .segWork fun r x => { r with curSrc := x })
                        (.seq (pushB .boolAux1 fun r => r.curSrc == some .b1)
                          (peekS .segWork fun r x => { r with curSrc := x })))))
                (.ite (fun r => r.curSrc.isNone)
                  (.seq (moveRevB .boolAux1 .word)
                    (.seq (unaryToBinaryProg .maskCtr .boolAux1 .boolAux2)
                      (.seq (moveRevB .boolAux1 .maskBits)
                        (.seq (checkCliqueProg false false)
                          (.act (.load fun r => { r with flagJ := r.flagFound && r.flagOk }))))))
                  (.seq (clearS .segWork)
                    (.seq (clearB .boolAux1)
                      (.seq (clearB .maskCtr)
                        (.act (.load fun r => { r with flagJ := false }))))))))
            (.seq (clearS .segWork)
              (.seq (clearB .maskCtr)
                (.act (.load fun r => { r with flagJ := false }))))))))

/-- Copy reversed prefix from `.jiPrefixRev` onto `.segWork` in forward order, preserving `.jiPrefixRev`. -/
private def copyPrefixFromRevProg : EpProg :=
  .seq (.act (popS .jiPrefixRev fun r x => { r with curSrc := x }))
    (.seq (.while (fun r => r.curSrc.isSome)
            (.act (.seq (pushS .srcAux fun r => r.curSrc.getD .b0)
              (.seq (pushS .segWork fun r => r.curSrc.getD .b0)
                (popS .jiPrefixRev fun r x => { r with curSrc := x })))))
      (moveRevS .srcAux .jiPrefixRev))

/-- Check `langMul taggedJ taggedI` on `.seg`, storing result in `flagJI` and clearing `.seg`. -/
def checkLangMulJIProg : EpProg :=
  .seq (.act (.load fun r => { r with flagJI := false, flagLoopJI := true }))
    (.seq (.while (fun r => r.flagLoopJI)
            (.seq copyPrefixFromRevProg
              (.seq checkTaggedJProg
                (.seq (.ite (fun r => r.flagJ)
                        (.seq (copyS .seg .segWork .srcAux)
                          (.seq checkTaggedIProg
                            (.act (.load fun r => { r with flagJI := r.flagI }))))
                        (.act .nop))
                  (.ite (fun r => r.flagJI)
                    (.act (.load fun r => { r with flagLoopJI := false }))
                    (.seq (.act (popS .seg fun r x => { r with curSrc := x }))
                      (.ite (fun r => r.curSrc.isSome)
                        (.act (pushS .jiPrefixRev fun r => r.curSrc.getD .b0))
                        (.act (.load fun r => { r with flagLoopJI := false })))))))))
      (.seq (clearS .seg) (clearS .jiPrefixRev)))

/-- Decode `.inp` via `decodeHMap` onto `.src`, clearing `.inp` and setting `flagHMap`. -/
def decodeHMapProg : EpProg :=
  .seq (.act (.load fun r => { r with dfa := 0, flagHMap := true }))
    (.seq (.act (popB .inp fun r x => { r with curBool := x }))
      (.seq (.while (fun r => r.curBool.isSome)
              (.act (.seq (.ite (fun r => r.curBool == some true)
                      (.ite (fun r => r.dfa == 6)
                        (.seq (pushS .srcAux fun _ => .g)
                          (.load fun r => { r with dfa := 0 }))
                        (.load fun r =>
                          { r with dfa := ⟨(r.dfa.val + 1) % 7, Nat.mod_lt _ (by omega)⟩ }))
                      (.seq (pushS .srcAux fun r =>
                              match r.dfa.val with
                              | 0 => .b0
                              | 1 => .b1
                              | 2 => .c
                              | 3 => .d
                              | 4 => .e
                              | 5 => .f
                              | _ => .a)
                        (.load fun r => { r with dfa := 0 })))
                (popB .inp fun r x => { r with curBool := x }))))
        (.ite (fun r => r.dfa == 0)
          (.seq (moveRevS .srcAux .src)
            (.act (.load fun r => { r with flagHMap := true })))
          (.seq (clearS .srcAux)
            (.act (.load fun r => { r with flagHMap := false }))))))

/-- Pop symbols from `.src` onto `.seg` up to the next `.a` (consuming `.a`), or to end of `.src`
setting `flagEnd := true`. -/
def readSegUntilAProg : EpProg :=
  .seq (.act (peekS .src fun r x => { r with curSrc := x }))
    (.seq (.while (fun r => r.curSrc.isSome && (r.curSrc != some .a))
            (.act (.seq (popS .src fun r x => { r with curSrc := x })
              (.seq (pushS .srcAux fun r => r.curSrc.getD .b0)
                (peekS .src fun r x => { r with curSrc := x })))))
      (.seq (moveRevS .srcAux .seg)
        (.seq (.act (popS .src fun r x => { r with curSrc := x }))
          (.act (.load fun r => { r with flagEnd := !(r.curSrc == some .a) })))))

/-- Main program deciding `endpointBinaryCode`, leaving `[decEndpointBinary w]` on `.out`,
all other stacks empty, and registers reset to `default`. -/
def mainProg : EpProg :=
  .seq decodeHMapProg
    (.seq (.ite (fun r => !r.flagHMap)
            (.act (.load fun r => { r with flagFinal := false }))
            (.seq readSegUntilAProg
              (.ite (fun r => r.flagEnd)
                (.seq (clearS .seg)
                  (.act (.load fun r => { r with flagFinal := false })))
                (.seq (.seq (moveRevS .seg .srcAux) (moveRevS .srcAux .segWork))
                  (.seq checkTaggedIProg
                    (.ite (fun r => !r.flagI)
                      (.seq (clearS .src)
                        (.act (.load fun r => { r with flagFinal := false })))
                      (.seq (.act (.load fun r => { r with flagFinal := true, flagLoopMain := true }))
                        (.while (fun r => r.flagLoopMain)
                          (.seq readSegUntilAProg
                            (.ite (fun r => r.flagEnd)
                              (.seq (.seq (moveRevS .seg .srcAux) (moveRevS .srcAux .segWork))
                                (.seq checkTaggedJProg
                                  (.act (.load fun r =>
                                    { r with flagFinal := r.flagJ, flagLoopMain := false }))))
                              (.seq checkLangMulJIProg
                                (.ite (fun r => r.flagJI)
                                  (.seq (clearS .src)
                                    (.act (.load fun r =>
                                      { r with flagFinal := false, flagLoopMain := false })))
                                  (.act .nop)))))))))))))
      (.seq (.act (pushB .out fun r => r.flagFinal))
        (.act (.load fun _ => default))))

/-- Bundled Mathlib `FinTM2` realizing `mainProg` with finite alphabets on every stack. -/
def endpointFinTM2 : Turing.FinTM2 where
  K := StkId
  kDecidableEq := inferInstance
  kFin := inferInstance
  k₀ := .inl .inp
  k₁ := .inl .out
  Γ := StkAlpha
  Λ := Option mainProg.Label
  main := some mainProg.start
  ΛFin := inferInstance
  σ := Reg
  initialState := default
  σFin := inferInstance
  Γk₀Fin := inferInstance
  m l := match l with
    | none => .halt
    | some lbl => mainProg.compile some none lbl

end EndpointTM2Machine

section VerificationAndPolyBound

private abbrev EpState := TMState StkId StkAlpha Reg

private abbrev bstk (s : EpState) (k : BoolStk) : List Bool := s.stk (.inl k)
private abbrev sstk (s : EpState) (k : SrcStk) : List Src8 := s.stk (.inr k)

theorem mainProg_compiles :
    Compiles endpointFinTM2.m mainProg some none :=
  fun _ => rfl

/-- Step-count polynomial for `endpointFinTM2`: `4096 * (X + 1) ^ 6`. -/
noncomputable def endpointTimePoly : Polynomial ℕ :=
  Polynomial.C 4096 * (Polynomial.X + 1) ^ 6

/-! ### Proof hints for TM2 subroutine specifications
Each subroutine specification below is constructed via `Spec.act`, `Spec.seq`,
`Spec.ite`, `Spec.while`, and `Spec.weaken`:
- `clearB_spec` / `clearS_spec`: `Spec.while` with invariant `cur = none → stk k = []` and
  measure `(s.stk k).length + if cur.isSome then 1 else 0`, body `1` step.
- `moveRevB_spec` / `moveRevS_spec`: `Spec.while` with invariant preserving
  `(stk src).reverse ++ stk dst` (plus `cur :: ...`), total time `2 + 3 * (stk src).length`.
- `copyB_spec` / `copyS_spec` / `reverseB_spec`: direct `Spec.seq` of `moveRev` loops.
- `unaryToBinary_spec`: outer `Spec.while` with invariant `bstk s ctr = replicate m true` and
  `(toBitsLSB m).reverse ++ bstk s outRev = (toBitsLSB M₀).reverse`, measure `m`, inner halving
  `Spec.while` computing `m / 2` and parity `m % 2 == 1`, and step bound `8 * (m + 1) ^ 2`
  satisfying `8 * (m / 2 + 1) ^ 2 + (8 + 5 * m) ≤ 8 * (m + 1) ^ 2` for `m ≥ 1`.
- `decodeW_spec`, `eqBoolStk_spec`, `strictPrefixRed_spec`, `checkClique_spec`: direct `Spec.seq` /
  `Spec.while` on `maskBits1` (`idx1` from `0` to `L - 1`) and `maskBits2` (`idx2` from `0` to `L - 1`),
  matching `checkCliqueBits` in `O((L + |word| + 1) ^ 4)` steps.
- `checkTaggedIProg_spec`, `checkTaggedJProg_spec`, `checkLangMulJIProg_spec`: direct `Spec.seq` /
  `Spec.while` preserving higher-level flags (`flagFinal`, `flagLoopMain`).
- `mainProg_outputs_in_poly_time`: instantiate `Spec` for `mainProg` on `endpointFinTM2` with
  `emb := some`, `next := none`, compose with 1 final `TM2.step` at `none` (`TM2.Stmt.halt`),
  and compare `C * (w.length + 1) ^ 6` against `endpointTimePoly.eval w.length`.
-/

private theorem popB_curBool_eval (k : BoolStk) (s : EpState) :
    (popB k fun r x => { r with curBool := x }).eval s =
      ⟨{ s.var with curBool := (bstk s k).head? },
        Function.update s.stk (.inl k) (bstk s k).tail⟩ :=
  rfl

noncomputable def clearB_spec (k : BoolStk) :
    Spec (clearB k)
      (fun _ => True)
      (fun s s' =>
        bstk s' k = [] ∧
        (∀ j, j ≠ (.inl k) → s'.stk j = s.stk j) ∧
        s'.var = { s.var with curBool := none })
      (fun s => 2 + 2 * (bstk s k).length) := by
  let inv : EpState → Prop := fun s => s.var.curBool = none → bstk s k = []
  let μ : EpState → ℕ := fun s => (bstk s k).length + if s.var.curBool.isSome then 1 else 0
  let postLoop : EpState → EpState → Prop := fun s s' =>
    bstk s' k = [] ∧
    (∀ j, j ≠ (.inl k) → s'.stk j = s.stk j) ∧
    s'.var = { s.var with curBool := none }
  refine Spec.weaken
    (Spec.seq (Spec.act (popB k fun r x => { r with curBool := x }))
      (Spec.while inv μ
        (fun s s' => s' = (popB k fun r x => { r with curBool := x }).eval s)
        postLoop
        (fun _ => 1)
        (fun s => 1 + 2 * μ s)
        (Spec.weaken (Spec.act _) (fun _ _ => trivial) (fun _ _ _ h => h) (fun _ _ => le_rfl))
        ?_ ?_)
      ?_ ?_)
    (fun _ hs => hs) ?_ (fun _ _ => le_rfl)
  · intro s s' _ hc heq
    subst heq
    rw [popB_curBool_eval]
    have hsome : s.var.curBool.isSome = true := hc
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hnone
      dsimp [bstk] at hnone ⊢
      rw [Function.update_self]
      cases hstk : s.stk (.inl k) with
      | nil => rfl
      | cons a as => simp [hstk] at hnone
    · dsimp [μ, bstk]
      rw [Function.update_self, hsome]
      cases hstk : s.stk (.inl k) <;> simp
    · intro s'' ⟨hk, hother, hvar⟩
      refine ⟨hk, fun j hj => ?_, ?_⟩
      · exact (hother j hj).trans (Function.update_of_ne hj _ _)
      · rw [hvar]
    · dsimp [μ, bstk]
      rw [Function.update_self, hsome]
      cases hstk : s.stk (.inl k)
      · simp
      · simp; omega
  · intro s hinv hc
    have hnone : s.var.curBool = none := by
      cases hcb : s.var.curBool <;> simp_all
    refine ⟨⟨hinv hnone, fun _ _ => rfl, ?_⟩, by omega⟩
    cases hvar : s.var
    simp only [hvar] at hnone
    subst hnone
    rfl
  · intro s s₁ _ heq
    subst heq
    rw [popB_curBool_eval]
    intro hnone
    dsimp [bstk] at hnone ⊢
    rw [Function.update_self]
    cases hstk : s.stk (.inl k) with
    | nil => rfl
    | cons a as => simp [hstk] at hnone
  · intro s s₁ _ heq
    subst heq
    rw [popB_curBool_eval]
    dsimp [μ, bstk]
    rw [Function.update_self]
    cases hstk : s.stk (.inl k)
    · simp
    · simp; omega
  · intro s s'' _ ⟨s₁, hs₁, hk, hother, hvar⟩
    subst hs₁
    rw [popB_curBool_eval] at hother hvar
    refine ⟨hk, fun j hj => ?_, ?_⟩
    · exact (hother j hj).trans (Function.update_of_ne hj _ _)
    · rw [hvar]

private def computableWhile {K : Type} [DecidableEq K] {Γ : K → Type} {σ : Type}
    {c : σ → Bool} {body : Prog K Γ σ}
    (inv : TMState K Γ σ → Prop) (μ : TMState K Γ σ → ℕ)
    (stepRel post : TMState K Γ σ → TMState K Γ σ → Prop)
    (bodyTime totalTime : TMState K Γ σ → ℕ)
    (hbody : Spec body (fun s => inv s ∧ c s.var = true) stepRel bodyTime)
    (hstep : ∀ s s', inv s → c s.var = true → stepRel s s' →
      inv s' ∧ μ s' < μ s ∧ (∀ s'', post s' s'' → post s s'') ∧
        1 + bodyTime s + totalTime s' ≤ totalTime s)
    (hexit : ∀ s, inv s → c s.var = false → post s s ∧ 1 ≤ totalTime s) :
    Spec (.while c body) inv post totalTime :=
  ⟨fun {Λ} m emb next hcomp =>
    let hcompB : Compiles m body (emb ∘ some) (emb none) := fun l => hcomp (some l)
    let rec go : ∀ n : ℕ, ∀ s : TMState K Γ σ, inv s → μ s ≤ n →
        SpecOut m (emb none) next s post (totalTime s)
      | 0, s, hs, hμ =>
        match hc : c s.var with
        | false =>
          let ⟨hpost, hle⟩ := hexit s hs hc
          ⟨s, hpost, evalsToInTime_mono (m₂ := totalTime s) hle (evalsToInTime_step (by
            simp [Turing.TM2.step, hcomp none, Prog.compile, Turing.TM2.stepAux, hc]))⟩
        | true =>
          let r₁ := hbody.run m (emb ∘ some) (emb none) hcompB s ⟨hs, hc⟩
          let ⟨_, hlt, _, _⟩ := hstep s r₁.final hs hc r₁.ok
          False.elim (by omega)
      | n + 1, s, hs, hμ =>
        match hc : c s.var with
        | false =>
          let ⟨hpost, hle⟩ := hexit s hs hc
          ⟨s, hpost, evalsToInTime_mono (m₂ := totalTime s) hle (evalsToInTime_step (by
            simp [Turing.TM2.step, hcomp none, Prog.compile, Turing.TM2.stepAux, hc]))⟩
        | true =>
          let r₁ := hbody.run m (emb ∘ some) (emb none) hcompB s ⟨hs, hc⟩
          let ⟨hinv', hlt, htrans, hbound⟩ := hstep s r₁.final hs hc r₁.ok
          let r₂ := go n r₁.final hinv' (by omega)
          let hbr : Turing.TM2.step m ⟨some (emb none), s.var, s.stk⟩ =
              some ⟨some (emb (some body.start)), s.var, s.stk⟩ := by
            simp [Turing.TM2.step, hcomp none, Prog.compile, Turing.TM2.stepAux, hc]
          let h1 := evalsToInTime_step hbr
          let h12 := StateTransition.EvalsToInTime.trans (Turing.TM2.step m) 1 (bodyTime s)
            ⟨some (emb none), s.var, s.stk⟩
            ⟨some (emb (some body.start)), s.var, s.stk⟩
            (some ⟨some (emb none), r₁.final.var, r₁.final.stk⟩) h1 r₁.eval
          let h123 := StateTransition.EvalsToInTime.trans (Turing.TM2.step m)
            (bodyTime s + 1) (totalTime r₁.final)
            ⟨some (emb none), s.var, s.stk⟩
            ⟨some (emb none), r₁.final.var, r₁.final.stk⟩
            (some ⟨some next, r₂.final.var, r₂.final.stk⟩) h12 r₂.eval
          ⟨r₂.final, htrans r₂.final r₂.ok, evalsToInTime_mono (m₂ := totalTime s) (by omega) h123⟩
    fun s hs => go (μ s) s hs le_rfl⟩

private theorem popS_curSrc_eval (k : SrcStk) (s : EpState) :
    (popS k fun r x => { r with curSrc := x }).eval s =
      ⟨{ s.var with curSrc := (sstk s k).head? },
        Function.update s.stk (.inr k) (sstk s k).tail⟩ :=
  rfl

def clearS_spec (k : SrcStk) :
    Spec (clearS k)
      (fun _ => True)
      (fun s s' =>
        sstk s' k = [] ∧
        (∀ j, j ≠ (.inr k) → s'.stk j = s.stk j) ∧
        s'.var = { s.var with curSrc := none })
      (fun s => 2 + 2 * (sstk s k).length) := by
  let inv : EpState → Prop := fun s => s.var.curSrc = none → sstk s k = []
  let μ : EpState → ℕ := fun s => (sstk s k).length + if s.var.curSrc.isSome then 1 else 0
  let postLoop : EpState → EpState → Prop := fun s s' =>
    sstk s' k = [] ∧
    (∀ j, j ≠ (.inr k) → s'.stk j = s.stk j) ∧
    s'.var = { s.var with curSrc := none }
  refine Spec.weaken
    (Spec.seq (Spec.act (popS k fun r x => { r with curSrc := x }))
      (computableWhile inv μ
        (fun s s' => s' = (popS k fun r x => { r with curSrc := x }).eval s)
        postLoop
        (fun _ => 1)
        (fun s => 1 + 2 * μ s)
        (Spec.weaken (Spec.act _) (fun _ _ => trivial) (fun _ _ _ h => h) (fun _ _ => le_rfl))
        ?_ ?_)
      ?_ ?_)
    (fun _ hs => hs) ?_ (fun _ _ => le_rfl)
  · intro s s' _ hc heq
    subst heq
    rw [popS_curSrc_eval]
    have hsome : s.var.curSrc.isSome = true := hc
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hnone
      dsimp [sstk] at hnone ⊢
      rw [Function.update_self]
      cases hstk : s.stk (.inr k) with
      | nil => rfl
      | cons hd tl => simp [hstk] at hnone
    · dsimp [μ, sstk]
      rw [Function.update_self, hsome]
      cases hstk : s.stk (.inr k) <;> simp
    · intro s'' ⟨hk, hother, hvar⟩
      refine ⟨hk, fun j hj => ?_, ?_⟩
      · exact (hother j hj).trans (Function.update_of_ne hj _ _)
      · rw [hvar]
    · dsimp [μ, sstk]
      rw [Function.update_self, hsome]
      cases hstk : s.stk (.inr k)
      · simp
      · simp; omega
  · intro s hinv hc
    have hnone : s.var.curSrc = none := by
      cases hcb : s.var.curSrc <;> simp_all
    refine ⟨⟨hinv hnone, fun _ _ => rfl, ?_⟩, by omega⟩
    cases hvar : s.var
    simp only [hvar] at hnone
    subst hnone
    rfl
  · intro s s₁ _ heq
    subst heq
    rw [popS_curSrc_eval]
    intro hnone
    dsimp [sstk] at hnone ⊢
    rw [Function.update_self]
    cases hstk : s.stk (.inr k) with
    | nil => rfl
    | cons hd tl => simp [hstk] at hnone
  · intro s s₁ _ heq
    subst heq
    rw [popS_curSrc_eval]
    dsimp [μ, sstk]
    rw [Function.update_self]
    cases hstk : s.stk (.inr k)
    · simp
    · simp; omega
  · intro s s'' _ ⟨s₁, hs₁, hk, hother, hvar⟩
    subst hs₁
    rw [popS_curSrc_eval] at hother hvar
    refine ⟨hk, fun j hj => ?_, ?_⟩
    · exact (hother j hj).trans (Function.update_of_ne hj _ _)
    · rw [hvar]

private theorem step_moveRevB_eval (kSrc dst : BoolStk) (hne : kSrc ≠ dst) (s : EpState) :
    ((Act.seq (pushB dst fun r => r.curBool.getD false)
      (popB kSrc fun r x => { r with curBool := x })).eval s) =
      ⟨{ s.var with curBool := (bstk s kSrc).head? },
        Function.update
          (Function.update s.stk (.inl dst) (s.var.curBool.getD false :: bstk s dst))
          (.inl kSrc) (bstk s kSrc).tail⟩ := by
  have hne_stk : (Sum.inl kSrc : StkId) ≠ .inl dst := fun h => hne (Sum.inl.inj h)
  simp only [Act.eval, pushB, popB, bstk, Function.update_of_ne hne_stk]

private theorem step_moveRevS_eval (kSrc dst : SrcStk) (hne : kSrc ≠ dst) (s : EpState) :
    ((Act.seq (pushS dst fun r => r.curSrc.getD .b0)
      (popS kSrc fun r x => { r with curSrc := x })).eval s) =
      ⟨{ s.var with curSrc := (sstk s kSrc).head? },
        Function.update
          (Function.update s.stk (.inr dst) (s.var.curSrc.getD .b0 :: sstk s dst))
          (.inr kSrc) (sstk s kSrc).tail⟩ := by
  have hne_stk : (Sum.inr kSrc : StkId) ≠ .inr dst := fun h => hne (Sum.inr.inj h)
  simp only [Act.eval, pushS, popS, sstk, Function.update_of_ne hne_stk]

def moveRevB_spec (kSrc dst : BoolStk) (hne : kSrc ≠ dst) :
    Spec (moveRevB kSrc dst)
      (fun _ => True)
      (fun s s' =>
        bstk s' kSrc = [] ∧
        bstk s' dst = (bstk s kSrc).reverse ++ bstk s dst ∧
        (∀ j, j ≠ .inl kSrc → j ≠ .inl dst → s'.stk j = s.stk j) ∧
        s'.var = { s.var with curBool := none })
      (fun s => 2 + 3 * (bstk s kSrc).length) := by
  have hne_stk : (Sum.inl kSrc : StkId) ≠ .inl dst := fun h => hne (Sum.inl.inj h)
  let inv : EpState → Prop := fun s => s.var.curBool = none → bstk s kSrc = []
  let μ : EpState → ℕ := fun s => (bstk s kSrc).length + if s.var.curBool.isSome then 1 else 0
  let postLoop : EpState → EpState → Prop := fun s s' =>
    bstk s' kSrc = [] ∧
    bstk s' dst = (bstk s kSrc).reverse ++ (s.var.curBool.toList ++ bstk s dst) ∧
    (∀ j, j ≠ .inl kSrc → j ≠ .inl dst → s'.stk j = s.stk j) ∧
    s'.var = { s.var with curBool := none }
  let bodyAct : EpAct := .seq (pushB dst fun r => r.curBool.getD false)
    (popB kSrc fun r x => { r with curBool := x })
  refine Spec.weaken
    (Spec.seq (Spec.act (popB kSrc fun r x => { r with curBool := x }))
      (computableWhile inv μ (fun s s' => s' = bodyAct.eval s) postLoop
        (fun _ => 1) (fun s => 1 + 2 * μ s)
        (Spec.weaken (Spec.act _) (fun _ _ => trivial) (fun _ _ _ h => h) (fun _ _ => le_rfl))
        ?_ ?_)
      ?_ ?_)
    (fun _ hs => hs) ?_ (fun _ _ => le_rfl)
  · intro s s' _ hc heq
    subst heq
    rw [step_moveRevB_eval kSrc dst hne]
    have hsome : s.var.curBool.isSome = true := hc
    obtain ⟨b, hb⟩ : ∃ b, s.var.curBool = some b := Option.isSome_iff_exists.mp hsome
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hnone
      dsimp [bstk] at hnone ⊢
      rw [Function.update_self]
      cases hstk : s.stk (.inl kSrc) with
      | nil => rfl
      | cons hd tl => simp [hstk] at hnone
    · dsimp [μ, bstk]
      rw [Function.update_self, hsome]
      cases hstk : s.stk (.inl kSrc) <;> simp
    · intro s'' ⟨hk, hdst, hother, hvar⟩
      refine ⟨hk, ?_, fun j hj1 hj2 => ?_, ?_⟩
      · rw [hdst]
        dsimp [bstk]
        rw [Function.update_self, Function.update_of_ne hne_stk.symm, Function.update_self, hb]
        cases hstk : s.stk (.inl kSrc) with
        | nil => simp
        | cons hd tl => simp [List.append_assoc]
      · exact (hother j hj1 hj2).trans
          ((Function.update_of_ne hj1 _ _).trans (Function.update_of_ne hj2 _ _))
      · rw [hvar]
    · dsimp [μ, bstk]
      rw [Function.update_self, hsome]
      cases hstk : s.stk (.inl kSrc)
      · simp
      · simp; omega
  · intro s hinv hc
    have hnone : s.var.curBool = none := by cases hcb : s.var.curBool <;> simp_all
    refine ⟨⟨hinv hnone, ?_, fun _ _ _ => rfl, ?_⟩, by omega⟩
    · simp [hinv hnone, hnone]
    · cases hvar : s.var
      simp only [hvar] at hnone
      subst hnone
      rfl
  · intro s s₁ _ heq
    subst heq
    rw [popB_curBool_eval]
    intro hnone
    dsimp [bstk] at hnone ⊢
    rw [Function.update_self]
    cases hstk : s.stk (.inl kSrc) with
    | nil => rfl
    | cons hd tl => simp [hstk] at hnone
  · intro s s₁ _ heq
    subst heq
    rw [popB_curBool_eval]
    dsimp [μ, bstk]
    rw [Function.update_self]
    cases hstk : s.stk (.inl kSrc)
    · simp
    · simp; omega
  · intro s s'' _ ⟨s₁, hs₁, hk, hdst, hother, hvar⟩
    subst hs₁
    rw [popB_curBool_eval] at hdst hother hvar
    refine ⟨hk, ?_, fun j hj1 hj2 => ?_, ?_⟩
    · rw [hdst]
      dsimp [bstk]
      rw [Function.update_self, Function.update_of_ne hne_stk.symm]
      cases hstk : s.stk (.inl kSrc) with
      | nil => simp
      | cons hd tl => simp [List.append_assoc]
    · exact (hother j hj1 hj2).trans (Function.update_of_ne hj1 _ _)
    · rw [hvar]

def moveRevS_spec (kSrc dst : SrcStk) (hne : kSrc ≠ dst) :
    Spec (moveRevS kSrc dst)
      (fun _ => True)
      (fun s s' =>
        sstk s' kSrc = [] ∧
        sstk s' dst = (sstk s kSrc).reverse ++ sstk s dst ∧
        (∀ j, j ≠ .inr kSrc → j ≠ .inr dst → s'.stk j = s.stk j) ∧
        s'.var = { s.var with curSrc := none })
      (fun s => 2 + 3 * (sstk s kSrc).length) := by
  have hne_stk : (Sum.inr kSrc : StkId) ≠ .inr dst := fun h => hne (Sum.inr.inj h)
  let inv : EpState → Prop := fun s => s.var.curSrc = none → sstk s kSrc = []
  let μ : EpState → ℕ := fun s => (sstk s kSrc).length + if s.var.curSrc.isSome then 1 else 0
  let postLoop : EpState → EpState → Prop := fun s s' =>
    sstk s' kSrc = [] ∧
    sstk s' dst = (sstk s kSrc).reverse ++ (s.var.curSrc.toList ++ sstk s dst) ∧
    (∀ j, j ≠ .inr kSrc → j ≠ .inr dst → s'.stk j = s.stk j) ∧
    s'.var = { s.var with curSrc := none }
  let bodyAct : EpAct := .seq (pushS dst fun r => r.curSrc.getD .b0)
    (popS kSrc fun r x => { r with curSrc := x })
  refine Spec.weaken
    (Spec.seq (Spec.act (popS kSrc fun r x => { r with curSrc := x }))
      (computableWhile inv μ (fun s s' => s' = bodyAct.eval s) postLoop
        (fun _ => 1) (fun s => 1 + 2 * μ s)
        (Spec.weaken (Spec.act _) (fun _ _ => trivial) (fun _ _ _ h => h) (fun _ _ => le_rfl))
        ?_ ?_)
      ?_ ?_)
    (fun _ hs => hs) ?_ (fun _ _ => le_rfl)
  · intro s s' _ hc heq
    subst heq
    rw [step_moveRevS_eval kSrc dst hne]
    have hsome : s.var.curSrc.isSome = true := hc
    obtain ⟨ch, hch⟩ : ∃ ch, s.var.curSrc = some ch := Option.isSome_iff_exists.mp hsome
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hnone
      dsimp [sstk] at hnone ⊢
      rw [Function.update_self]
      cases hstk : s.stk (.inr kSrc) with
      | nil => rfl
      | cons hd tl => simp [hstk] at hnone
    · dsimp [μ, sstk]
      rw [Function.update_self, hsome]
      cases hstk : s.stk (.inr kSrc) <;> simp
    · intro s'' ⟨hk, hdst, hother, hvar⟩
      refine ⟨hk, ?_, fun j hj1 hj2 => ?_, ?_⟩
      · rw [hdst]
        dsimp [sstk]
        rw [Function.update_self, Function.update_of_ne hne_stk.symm, Function.update_self, hch]
        cases hstk : s.stk (.inr kSrc) with
        | nil => simp
        | cons hd tl => simp [List.append_assoc]
      · exact (hother j hj1 hj2).trans
          ((Function.update_of_ne hj1 _ _).trans (Function.update_of_ne hj2 _ _))
      · rw [hvar]
    · dsimp [μ, sstk]
      rw [Function.update_self, hsome]
      cases hstk : s.stk (.inr kSrc)
      · simp
      · simp; omega
  · intro s hinv hc
    have hnone : s.var.curSrc = none := by cases hcb : s.var.curSrc <;> simp_all
    refine ⟨⟨hinv hnone, ?_, fun _ _ _ => rfl, ?_⟩, by omega⟩
    · simp [hinv hnone, hnone]
    · cases hvar : s.var
      simp only [hvar] at hnone
      subst hnone
      rfl
  · intro s s₁ _ heq
    subst heq
    rw [popS_curSrc_eval]
    intro hnone
    dsimp [sstk] at hnone ⊢
    rw [Function.update_self]
    cases hstk : s.stk (.inr kSrc) with
    | nil => rfl
    | cons hd tl => simp [hstk] at hnone
  · intro s s₁ _ heq
    subst heq
    rw [popS_curSrc_eval]
    dsimp [μ, sstk]
    rw [Function.update_self]
    cases hstk : s.stk (.inr kSrc)
    · simp
    · simp; omega
  · intro s s'' _ ⟨s₁, hs₁, hk, hdst, hother, hvar⟩
    subst hs₁
    rw [popS_curSrc_eval] at hdst hother hvar
    refine ⟨hk, ?_, fun j hj1 hj2 => ?_, ?_⟩
    · rw [hdst]
      dsimp [sstk]
      rw [Function.update_self, Function.update_of_ne hne_stk.symm]
      cases hstk : s.stk (.inr kSrc) with
      | nil => simp
      | cons hd tl => simp [List.append_assoc]
    · exact (hother j hj1 hj2).trans (Function.update_of_ne hj1 _ _)
    · rw [hvar]

private theorem step_copyB_eval (kSrc dst aux : BoolStk) (h1 : kSrc ≠ dst) (h2 : kSrc ≠ aux)
    (h3 : dst ≠ aux) (s : EpState) :
    ((Act.seq (pushB kSrc fun r => r.curBool.getD false)
      (.seq (pushB dst fun r => r.curBool.getD false)
        (popB aux fun r x => { r with curBool := x }))).eval s) =
      ⟨{ s.var with curBool := (bstk s aux).head? },
        Function.update
          (Function.update
            (Function.update s.stk (.inl kSrc) (s.var.curBool.getD false :: bstk s kSrc))
            (.inl dst) (s.var.curBool.getD false :: bstk s dst))
          (.inl aux) (bstk s aux).tail⟩ := by
  have h1s : (Sum.inl dst : StkId) ≠ .inl kSrc := fun h => h1.symm (Sum.inl.inj h)
  have h2s : (Sum.inl aux : StkId) ≠ .inl kSrc := fun h => h2.symm (Sum.inl.inj h)
  have h3s : (Sum.inl aux : StkId) ≠ .inl dst := fun h => h3.symm (Sum.inl.inj h)
  simp only [Act.eval, pushB, popB, bstk, Function.update_of_ne h1s, Function.update_of_ne h3s,
    Function.update_of_ne h2s]

private theorem step_copyS_eval (kSrc dst aux : SrcStk) (h1 : kSrc ≠ dst) (h2 : kSrc ≠ aux)
    (h3 : dst ≠ aux) (s : EpState) :
    ((Act.seq (pushS kSrc fun r => r.curSrc.getD .b0)
      (.seq (pushS dst fun r => r.curSrc.getD .b0)
        (popS aux fun r x => { r with curSrc := x }))).eval s) =
      ⟨{ s.var with curSrc := (sstk s aux).head? },
        Function.update
          (Function.update
            (Function.update s.stk (.inr kSrc) (s.var.curSrc.getD .b0 :: sstk s kSrc))
            (.inr dst) (s.var.curSrc.getD .b0 :: sstk s dst))
          (.inr aux) (sstk s aux).tail⟩ := by
  have h1s : (Sum.inr dst : StkId) ≠ .inr kSrc := fun h => h1.symm (Sum.inr.inj h)
  have h2s : (Sum.inr aux : StkId) ≠ .inr kSrc := fun h => h2.symm (Sum.inr.inj h)
  have h3s : (Sum.inr aux : StkId) ≠ .inr dst := fun h => h3.symm (Sum.inr.inj h)
  simp only [Act.eval, pushS, popS, sstk, Function.update_of_ne h1s, Function.update_of_ne h3s,
    Function.update_of_ne h2s]

def copyB_spec (kSrc dst aux : BoolStk) (h1 : kSrc ≠ dst) (h2 : kSrc ≠ aux) (h3 : dst ≠ aux) :
    Spec (copyB kSrc dst aux)
      (fun s => bstk s aux = [])
      (fun s s' =>
        bstk s' kSrc = bstk s kSrc ∧
        bstk s' dst = bstk s kSrc ++ bstk s dst ∧
        bstk s' aux = [] ∧
        (∀ j, j ≠ .inl kSrc → j ≠ .inl dst → j ≠ .inl aux → s'.stk j = s.stk j) ∧
        s'.var = { s.var with curBool := none })
      (fun s => 4 + 6 * (bstk s kSrc).length) := by
  have h1s : (Sum.inl kSrc : StkId) ≠ .inl dst := fun h => h1 (Sum.inl.inj h)
  have h2s : (Sum.inl kSrc : StkId) ≠ .inl aux := fun h => h2 (Sum.inl.inj h)
  have h3s : (Sum.inl dst : StkId) ≠ .inl aux := fun h => h3 (Sum.inl.inj h)
  let inv : EpState → Prop := fun s => s.var.curBool = none → bstk s aux = []
  let μ : EpState → ℕ := fun s => (bstk s aux).length + if s.var.curBool.isSome then 1 else 0
  let postLoop : EpState → EpState → Prop := fun s s' =>
    bstk s' aux = [] ∧
    bstk s' kSrc = (bstk s aux).reverse ++ (s.var.curBool.toList ++ bstk s kSrc) ∧
    bstk s' dst = (bstk s aux).reverse ++ (s.var.curBool.toList ++ bstk s dst) ∧
    (∀ j, j ≠ .inl kSrc → j ≠ .inl dst → j ≠ .inl aux → s'.stk j = s.stk j) ∧
    s'.var = { s.var with curBool := none }
  let bodyAct : EpAct := .seq (pushB kSrc fun r => r.curBool.getD false)
    (.seq (pushB dst fun r => r.curBool.getD false)
      (popB aux fun r x => { r with curBool := x }))
  let restProg : EpProg :=
    .seq (.act (popB aux fun r x => { r with curBool := x }))
      (.while (fun r => r.curBool.isSome) (.act bodyAct))
  have hrest : Spec restProg
      (fun _ => True)
      (fun s s' =>
        bstk s' aux = [] ∧
        bstk s' kSrc = (bstk s aux).reverse ++ bstk s kSrc ∧
        bstk s' dst = (bstk s aux).reverse ++ bstk s dst ∧
        (∀ j, j ≠ .inl kSrc → j ≠ .inl dst → j ≠ .inl aux → s'.stk j = s.stk j) ∧
        s'.var = { s.var with curBool := none })
      (fun s => 2 + 2 * (bstk s aux).length) := by
    refine Spec.weaken
      (Spec.seq (Spec.act (popB aux fun r x => { r with curBool := x }))
        (computableWhile inv μ (fun s s' => s' = bodyAct.eval s) postLoop
          (fun _ => 1) (fun s => 1 + 2 * μ s)
          (Spec.weaken (Spec.act _) (fun _ _ => trivial) (fun _ _ _ h => h) (fun _ _ => le_rfl))
          ?_ ?_)
        ?_ ?_)
      (fun _ hs => hs) ?_ (fun _ _ => le_rfl)
    · intro s s' _ hc heq
      subst heq
      rw [step_copyB_eval kSrc dst aux h1 h2 h3]
      have hsome : s.var.curBool.isSome = true := hc
      obtain ⟨b, hb⟩ : ∃ b, s.var.curBool = some b := Option.isSome_iff_exists.mp hsome
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro hnone
        dsimp [bstk] at hnone ⊢
        rw [Function.update_self]
        cases hstk : s.stk (.inl aux) with
        | nil => rfl
        | cons hd tl => simp [hstk] at hnone
      · dsimp [μ, bstk]
        rw [Function.update_self, hsome]
        cases hstk : s.stk (.inl aux) <;> simp
      · intro s'' ⟨haux, hk, hdst, hother, hvar⟩
        refine ⟨haux, ?_, ?_, fun j hj1 hj2 hj3 => ?_, ?_⟩
        · rw [hk]
          dsimp [bstk]
          rw [Function.update_self, Function.update_of_ne h2s, Function.update_of_ne h1s,
            Function.update_self, hb]
          cases hstk : s.stk (.inl aux) with
          | nil => simp
          | cons hd tl => simp [List.append_assoc]
        · rw [hdst]
          dsimp [bstk]
          rw [Function.update_self, Function.update_of_ne h3s, Function.update_self, hb]
          cases hstk : s.stk (.inl aux) with
          | nil => simp
          | cons hd tl => simp [List.append_assoc]
        · exact (hother j hj1 hj2 hj3).trans
            ((Function.update_of_ne hj3 _ _).trans
              ((Function.update_of_ne hj2 _ _).trans (Function.update_of_ne hj1 _ _)))
        · rw [hvar]
      · dsimp [μ, bstk]
        rw [Function.update_self, hsome]
        cases hstk : s.stk (.inl aux)
        · simp
        · simp; omega
    · intro s hinv hc
      have hnone : s.var.curBool = none := by cases hcb : s.var.curBool <;> simp_all
      refine ⟨⟨hinv hnone, ?_, ?_, fun _ _ _ _ => rfl, ?_⟩, by omega⟩
      · simp [hinv hnone, hnone]
      · simp [hinv hnone, hnone]
      · cases hvar : s.var
        simp only [hvar] at hnone
        subst hnone
        rfl
    · intro s s₁ _ heq
      subst heq
      rw [popB_curBool_eval]
      intro hnone
      dsimp [bstk] at hnone ⊢
      rw [Function.update_self]
      cases hstk : s.stk (.inl aux) with
      | nil => rfl
      | cons hd tl => simp [hstk] at hnone
    · intro s s₁ _ heq
      subst heq
      rw [popB_curBool_eval]
      dsimp [μ, bstk]
      rw [Function.update_self]
      cases hstk : s.stk (.inl aux)
      · simp
      · simp; omega
    · intro s s'' _ ⟨s₁, hs₁, haux, hk, hdst, hother, hvar⟩
      subst hs₁
      rw [popB_curBool_eval] at hk hdst hother hvar
      refine ⟨haux, ?_, ?_, fun j hj1 hj2 hj3 => ?_, ?_⟩
      · rw [hk]
        dsimp [bstk]
        rw [Function.update_self, Function.update_of_ne h2s]
        cases hstk : s.stk (.inl aux) with
        | nil => simp
        | cons hd tl => simp [List.append_assoc]
      · rw [hdst]
        dsimp [bstk]
        rw [Function.update_self, Function.update_of_ne h3s]
        cases hstk : s.stk (.inl aux) with
        | nil => simp
        | cons hd tl => simp [List.append_assoc]
      · exact (hother j hj1 hj2 hj3).trans (Function.update_of_ne hj3 _ _)
      · rw [hvar]
  have hm1 : Spec (moveRevB kSrc aux)
      (fun s => bstk s aux = [])
      (fun s s' =>
        bstk s' kSrc = [] ∧
        bstk s' aux = (bstk s kSrc).reverse ∧
        (∀ j, j ≠ .inl kSrc → j ≠ .inl aux → s'.stk j = s.stk j) ∧
        s'.var = { s.var with curBool := none })
      (fun s => 2 + 3 * (bstk s kSrc).length) :=
    Spec.weaken (moveRevB_spec kSrc aux h2)
      (fun _ _ => trivial)
      (fun _ _ haux ⟨hk1, haux1, hother1, hvar1⟩ =>
        ⟨hk1, by simpa [haux] using haux1, hother1, hvar1⟩)
      (fun _ _ => le_rfl)
  refine Spec.weaken
    (Spec.seq hm1 hrest (fun _ _ _ _ => trivial) ?_)
    (fun _ hs => hs) ?_ (fun _ _ => le_rfl)
  · intro s s₁ _ ⟨_, haux1, _, _⟩
    have hlen : (bstk s₁ aux).length = (bstk s kSrc).length := by
      rw [haux1, List.length_reverse]
    rw [hlen]
    omega
  · intro s s₂ _ ⟨s₁, ⟨hk1, haux1, hother1, hvar1⟩, haux2, hk2, hdst2, hother2, hvar2⟩
    have hdst1 : bstk s₁ dst = bstk s dst := hother1 (.inl dst) h1s.symm h3s
    have hrev : (bstk s₁ aux).reverse = bstk s kSrc := by
      rw [haux1, List.reverse_reverse]
    refine ⟨?_, ?_, haux2, fun j hj1 hj2 hj3 => ?_, ?_⟩
    · rw [hk2, hrev, hk1, List.append_nil]
    · rw [hdst2, hrev, hdst1]
    · exact (hother2 j hj1 hj2 hj3).trans (hother1 j hj1 hj3)
    · rw [hvar2, hvar1]

def copyS_spec (kSrc dst aux : SrcStk) (h1 : kSrc ≠ dst) (h2 : kSrc ≠ aux) (h3 : dst ≠ aux) :
    Spec (copyS kSrc dst aux)
      (fun s => sstk s aux = [])
      (fun s s' =>
        sstk s' kSrc = sstk s kSrc ∧
        sstk s' dst = sstk s kSrc ++ sstk s dst ∧
        sstk s' aux = [] ∧
        (∀ j, j ≠ .inr kSrc → j ≠ .inr dst → j ≠ .inr aux → s'.stk j = s.stk j) ∧
        s'.var = { s.var with curSrc := none })
      (fun s => 4 + 6 * (sstk s kSrc).length) := by
  have h1s : (Sum.inr kSrc : StkId) ≠ .inr dst := fun h => h1 (Sum.inr.inj h)
  have h2s : (Sum.inr kSrc : StkId) ≠ .inr aux := fun h => h2 (Sum.inr.inj h)
  have h3s : (Sum.inr dst : StkId) ≠ .inr aux := fun h => h3 (Sum.inr.inj h)
  let inv : EpState → Prop := fun s => s.var.curSrc = none → sstk s aux = []
  let μ : EpState → ℕ := fun s => (sstk s aux).length + if s.var.curSrc.isSome then 1 else 0
  let postLoop : EpState → EpState → Prop := fun s s' =>
    sstk s' aux = [] ∧
    sstk s' kSrc = (sstk s aux).reverse ++ (s.var.curSrc.toList ++ sstk s kSrc) ∧
    sstk s' dst = (sstk s aux).reverse ++ (s.var.curSrc.toList ++ sstk s dst) ∧
    (∀ j, j ≠ .inr kSrc → j ≠ .inr dst → j ≠ .inr aux → s'.stk j = s.stk j) ∧
    s'.var = { s.var with curSrc := none }
  let bodyAct : EpAct := .seq (pushS kSrc fun r => r.curSrc.getD .b0)
    (.seq (pushS dst fun r => r.curSrc.getD .b0)
      (popS aux fun r x => { r with curSrc := x }))
  let restProg : EpProg :=
    .seq (.act (popS aux fun r x => { r with curSrc := x }))
      (.while (fun r => r.curSrc.isSome) (.act bodyAct))
  have hrest : Spec restProg
      (fun _ => True)
      (fun s s' =>
        sstk s' aux = [] ∧
        sstk s' kSrc = (sstk s aux).reverse ++ sstk s kSrc ∧
        sstk s' dst = (sstk s aux).reverse ++ sstk s dst ∧
        (∀ j, j ≠ .inr kSrc → j ≠ .inr dst → j ≠ .inr aux → s'.stk j = s.stk j) ∧
        s'.var = { s.var with curSrc := none })
      (fun s => 2 + 2 * (sstk s aux).length) := by
    refine Spec.weaken
      (Spec.seq (Spec.act (popS aux fun r x => { r with curSrc := x }))
        (computableWhile inv μ (fun s s' => s' = bodyAct.eval s) postLoop
          (fun _ => 1) (fun s => 1 + 2 * μ s)
          (Spec.weaken (Spec.act _) (fun _ _ => trivial) (fun _ _ _ h => h) (fun _ _ => le_rfl))
          ?_ ?_)
        ?_ ?_)
      (fun _ hs => hs) ?_ (fun _ _ => le_rfl)
    · intro s s' _ hc heq
      subst heq
      rw [step_copyS_eval kSrc dst aux h1 h2 h3]
      have hsome : s.var.curSrc.isSome = true := hc
      obtain ⟨ch, hch⟩ : ∃ ch, s.var.curSrc = some ch := Option.isSome_iff_exists.mp hsome
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro hnone
        dsimp [sstk] at hnone ⊢
        rw [Function.update_self]
        cases hstk : s.stk (.inr aux) with
        | nil => rfl
        | cons hd tl => simp [hstk] at hnone
      · dsimp [μ, sstk]
        rw [Function.update_self, hsome]
        cases hstk : s.stk (.inr aux) <;> simp
      · intro s'' ⟨haux, hk, hdst, hother, hvar⟩
        refine ⟨haux, ?_, ?_, fun j hj1 hj2 hj3 => ?_, ?_⟩
        · rw [hk]
          dsimp [sstk]
          rw [Function.update_self, Function.update_of_ne h2s, Function.update_of_ne h1s,
            Function.update_self, hch]
          cases hstk : s.stk (.inr aux) with
          | nil => simp
          | cons hd tl => simp [List.append_assoc]
        · rw [hdst]
          dsimp [sstk]
          rw [Function.update_self, Function.update_of_ne h3s, Function.update_self, hch]
          cases hstk : s.stk (.inr aux) with
          | nil => simp
          | cons hd tl => simp [List.append_assoc]
        · exact (hother j hj1 hj2 hj3).trans
            ((Function.update_of_ne hj3 _ _).trans
              ((Function.update_of_ne hj2 _ _).trans (Function.update_of_ne hj1 _ _)))
        · rw [hvar]
      · dsimp [μ, sstk]
        rw [Function.update_self, hsome]
        cases hstk : s.stk (.inr aux)
        · simp
        · simp; omega
    · intro s hinv hc
      have hnone : s.var.curSrc = none := by cases hcb : s.var.curSrc <;> simp_all
      refine ⟨⟨hinv hnone, ?_, ?_, fun _ _ _ _ => rfl, ?_⟩, by omega⟩
      · simp [hinv hnone, hnone]
      · simp [hinv hnone, hnone]
      · cases hvar : s.var
        simp only [hvar] at hnone
        subst hnone
        rfl
    · intro s s₁ _ heq
      subst heq
      rw [popS_curSrc_eval]
      intro hnone
      dsimp [sstk] at hnone ⊢
      rw [Function.update_self]
      cases hstk : s.stk (.inr aux) with
      | nil => rfl
      | cons hd tl => simp [hstk] at hnone
    · intro s s₁ _ heq
      subst heq
      rw [popS_curSrc_eval]
      dsimp [μ, sstk]
      rw [Function.update_self]
      cases hstk : s.stk (.inr aux)
      · simp
      · simp; omega
    · intro s s'' _ ⟨s₁, hs₁, haux, hk, hdst, hother, hvar⟩
      subst hs₁
      rw [popS_curSrc_eval] at hk hdst hother hvar
      refine ⟨haux, ?_, ?_, fun j hj1 hj2 hj3 => ?_, ?_⟩
      · rw [hk]
        dsimp [sstk]
        rw [Function.update_self, Function.update_of_ne h2s]
        cases hstk : s.stk (.inr aux) with
        | nil => simp
        | cons hd tl => simp [List.append_assoc]
      · rw [hdst]
        dsimp [sstk]
        rw [Function.update_self, Function.update_of_ne h3s]
        cases hstk : s.stk (.inr aux) with
        | nil => simp
        | cons hd tl => simp [List.append_assoc]
      · exact (hother j hj1 hj2 hj3).trans (Function.update_of_ne hj3 _ _)
      · rw [hvar]
  have hm1 : Spec (moveRevS kSrc aux)
      (fun s => sstk s aux = [])
      (fun s s' =>
        sstk s' kSrc = [] ∧
        sstk s' aux = (sstk s kSrc).reverse ∧
        (∀ j, j ≠ .inr kSrc → j ≠ .inr aux → s'.stk j = s.stk j) ∧
        s'.var = { s.var with curSrc := none })
      (fun s => 2 + 3 * (sstk s kSrc).length) :=
    Spec.weaken (moveRevS_spec kSrc aux h2)
      (fun _ _ => trivial)
      (fun _ _ haux ⟨hk1, haux1, hother1, hvar1⟩ =>
        ⟨hk1, by simpa [haux] using haux1, hother1, hvar1⟩)
      (fun _ _ => le_rfl)
  refine Spec.weaken
    (Spec.seq hm1 hrest (fun _ _ _ _ => trivial) ?_)
    (fun _ hs => hs) ?_ (fun _ _ => le_rfl)
  · intro s s₁ _ ⟨_, haux1, _, _⟩
    have hlen : (sstk s₁ aux).length = (sstk s kSrc).length := by
      rw [haux1, List.length_reverse]
    rw [hlen]
    omega
  · intro s s₂ _ ⟨s₁, ⟨hk1, haux1, hother1, hvar1⟩, haux2, hk2, hdst2, hother2, hvar2⟩
    have hdst1 : sstk s₁ dst = sstk s dst := hother1 (.inr dst) h1s.symm h3s
    have hrev : (sstk s₁ aux).reverse = sstk s kSrc := by
      rw [haux1, List.reverse_reverse]
    refine ⟨?_, ?_, haux2, fun j hj1 hj2 hj3 => ?_, ?_⟩
    · rw [hk2, hrev, hk1, List.append_nil]
    · rw [hdst2, hrev, hdst1]
    · exact (hother2 j hj1 hj2 hj3).trans (hother1 j hj1 hj3)
    · rw [hvar2, hvar1]

private def Spec.iteBounds {K : Type} [DecidableEq K] {Γ : K → Type} {σ : Type}
    {c : σ → Bool} {p q : Prog K Γ σ} {pre : TMState K Γ σ → Prop}
    {post₁ post₂ : TMState K Γ σ → TMState K Γ σ → Prop} {b₁ b₂ : TMState K Γ σ → ℕ}
    (hp : Spec p (fun s => pre s ∧ c s.var = true) post₁ b₁)
    (hq : Spec q (fun s => pre s ∧ c s.var = false) post₂ b₂)
    (post : TMState K Γ σ → TMState K Γ σ → Prop)
    (b : TMState K Γ σ → ℕ)
    (hpost1 : ∀ s s', pre s → c s.var = true → post₁ s s' → post s s')
    (hpost2 : ∀ s s', pre s → c s.var = false → post₂ s s' → post s s')
    (hb1 : ∀ s, pre s → c s.var = true → 1 + b₁ s ≤ b s)
    (hb2 : ∀ s, pre s → c s.var = false → 1 + b₂ s ≤ b s) :
    Spec (.ite c p q) pre post b :=
  Spec.weaken (Spec.ite hp hq)
    (fun _ hs => hs)
    (fun s s' hs h => by
      cases hc : c s.var
      · rw [if_neg (by simp [hc])] at h
        exact hpost2 s s' hs hc h
      · rw [if_pos hc] at h
        exact hpost1 s s' hs hc h)
    (fun s hs => by
      cases hc : c s.var
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact hb2 s hs hc
      · simp only [↓reduceIte]
        exact hb1 s hs hc)

private theorem head?_toList_append_tail {α : Type*} (l : List α) :
    l.head?.toList ++ l.tail = l := by
  cases l <;> rfl

private theorem length_le_hMap (u : List Src8) : u.length ≤ (hMap u).length := by
  induction u with
  | nil => simp
  | cons x xs ih =>
    rw [hMap_cons, List.length_append, List.length_cons]
    have hx : 1 ≤ (hDict x).length := by cases x <;> simp [hDict]
    omega

private theorem toBitsLSB_length_le (n : ℕ) : (toBitsLSB n).length ≤ n := by
  refine Nat.strongRecOn n (fun n ih => ?_)
  cases n with
  | zero => simp [toBitsLSB]
  | succ m =>
    rw [toBitsLSB, List.length_cons]
    have h := ih ((m + 1) / 2) (by omega)
    omega

def reverseB_spec (k aux1 aux2 : BoolStk) (h1 : k ≠ aux1) (h2 : k ≠ aux2) (h3 : aux1 ≠ aux2) :
    Spec (reverseB k aux1 aux2)
      (fun s => bstk s aux1 = [] ∧ bstk s aux2 = [])
      (fun s s' =>
        bstk s' k = (bstk s k).reverse ∧
        bstk s' aux1 = [] ∧
        bstk s' aux2 = [] ∧
        (∀ j, j ≠ .inl k → j ≠ .inl aux1 → j ≠ .inl aux2 → s'.stk j = s.stk j) ∧
        s'.var = { s.var with curBool := none })
      (fun s => 6 + 9 * (bstk s k).length) := by
  have h1s : (Sum.inl k : StkId) ≠ .inl aux1 := fun h => h1 (Sum.inl.inj h)
  have h2s : (Sum.inl k : StkId) ≠ .inl aux2 := fun h => h2 (Sum.inl.inj h)
  have h3s : (Sum.inl aux1 : StkId) ≠ .inl aux2 := fun h => h3 (Sum.inl.inj h)
  have hm1 : Spec (moveRevB k aux1)
      (fun s => bstk s aux1 = [] ∧ bstk s aux2 = [])
      (fun s s' =>
        bstk s' k = [] ∧
        bstk s' aux1 = (bstk s k).reverse ++ bstk s aux1 ∧
        (∀ j, j ≠ .inl k → j ≠ .inl aux1 → s'.stk j = s.stk j) ∧
        s'.var = { s.var with curBool := none })
      (fun s => 2 + 3 * (bstk s k).length) :=
    Spec.weaken (moveRevB_spec k aux1 h1) (fun _ _ => trivial) (fun _ _ _ h => h) (fun _ _ => le_rfl)
  have hm2 := moveRevB_spec aux1 aux2 h3
  have hm3 := moveRevB_spec aux2 k h2.symm
  have hm23 : Spec (.seq (moveRevB aux1 aux2) (moveRevB aux2 k))
      (fun s => bstk s k = [] ∧ bstk s aux2 = [])
      (fun s s' =>
        bstk s' k = (bstk s aux1) ∧
        bstk s' aux1 = [] ∧
        bstk s' aux2 = [] ∧
        (∀ j, j ≠ .inl k → j ≠ .inl aux1 → j ≠ .inl aux2 → s'.stk j = s.stk j) ∧
        s'.var = { s.var with curBool := none })
      (fun s => 4 + 6 * (bstk s aux1).length) := by
    have hm2' : Spec (moveRevB aux1 aux2)
        (fun s => bstk s k = [] ∧ bstk s aux2 = [])
        (fun s s' =>
          bstk s' aux1 = [] ∧
          bstk s' aux2 = (bstk s aux1).reverse ++ bstk s aux2 ∧
          (∀ j, j ≠ .inl aux1 → j ≠ .inl aux2 → s'.stk j = s.stk j) ∧
          s'.var = { s.var with curBool := none })
        (fun s => 2 + 3 * (bstk s aux1).length) :=
      Spec.weaken hm2 (fun _ _ => trivial) (fun _ _ _ h => h) (fun _ _ => le_rfl)
    refine Spec.weaken
      (Spec.seq hm2' hm3 (fun _ _ _ _ => trivial)
        (totalTime := fun s => 4 + 6 * (bstk s aux1).length + 3 * (bstk s aux2).length) ?_)
      (fun _ hs => hs) ?_ (fun s ⟨_, haux2⟩ => by simp [haux2])
    · intro s s₁ _ ⟨_, haux2', _, _⟩
      have hlen : (bstk s₁ aux2).length = (bstk s aux1).length + (bstk s aux2).length := by
        rw [haux2', List.length_append, List.length_reverse]
      rw [hlen]
      omega
    · intro s s₂ ⟨hk, haux2⟩ ⟨s₁, ⟨haux1', haux2', hother1, hvar1⟩, haux2'', hk'', hother2, hvar2⟩
      have hk1 : bstk s₁ k = [] := by
        calc bstk s₁ k = bstk s k := hother1 (.inl k) h1s h2s
          _ = [] := hk
      have haux1'' : bstk s₂ aux1 = [] := by
        calc bstk s₂ aux1 = bstk s₁ aux1 := hother2 (.inl aux1) h3s h1s.symm
          _ = [] := haux1'
      refine ⟨?_, haux1'', haux2'', fun j hj1 hj2 hj3 => ?_, ?_⟩
      · rw [hk'', haux2', haux2, hk1, List.append_nil, List.append_nil, List.reverse_reverse]
      · exact (hother2 j hj3 hj1).trans (hother1 j hj2 hj3)
      · rw [hvar2, hvar1]
  refine Spec.weaken
    (Spec.seq hm1 hm23 (totalTime := fun s => 6 + 9 * (bstk s k).length + 6 * (bstk s aux1).length) ?_ ?_)
    (fun _ hs => hs) ?_ (fun s ⟨haux1, _⟩ => by simp [haux1])
  · intro s s₁ ⟨_, haux2⟩ ⟨hk1, _, hother1, _⟩
    exact ⟨hk1, (hother1 (.inl aux2) h2s.symm h3s.symm).trans haux2⟩
  · intro s s₁ _ ⟨_, haux1', _, _⟩
    have hlen : (bstk s₁ aux1).length = (bstk s k).length + (bstk s aux1).length := by
      rw [haux1', List.length_append, List.length_reverse]
    rw [hlen]
    omega
  · intro s s₂ ⟨haux1, _⟩ ⟨s₁, ⟨_, haux1', hother1, hvar1⟩, hk2, haux1'', haux2'', hother2, hvar2⟩
    refine ⟨?_, haux1'', haux2'', fun j hj1 hj2 hj3 => ?_, ?_⟩
    · rw [hk2, haux1', haux1, List.append_nil]
    · exact (hother2 j hj1 hj2 hj3).trans (hother1 j hj1 hj2)
    · rw [hvar2, hvar1]

private theorem step_unaryInner_eval (ctr tmp : BoolStk) (hct : ctr ≠ tmp) (s : EpState) :
    ((Act.seq (.load fun r => { r with flagParity := !r.flagParity })
      (.seq (.ite (fun r => !r.flagParity) (pushB tmp fun _ => true) .nop)
        (popB ctr fun r x => { r with curBool := x }))).eval s) =
      ⟨{ s.var with flagParity := !s.var.flagParity, curBool := (bstk s ctr).head? },
        Function.update
          (if s.var.flagParity then Function.update s.stk (.inl tmp) (true :: bstk s tmp) else s.stk)
          (.inl ctr) (bstk s ctr).tail⟩ := by
  have hne : (Sum.inl tmp : StkId) ≠ .inl ctr := fun h => hct.symm (Sum.inl.inj h)
  cases hp : s.var.flagParity
  · simp [Act.eval, popB, bstk, hp]
  · simp only [Act.eval, pushB, popB, hp, Bool.not_true, Bool.not_false, ↓reduceIte]
    dsimp only [bstk]
    rw [Function.update_of_ne hne.symm]

private def unaryToBinary_spec_full (ctr outRev tmp : BoolStk)
    (h1 : ctr ≠ outRev) (h2 : ctr ≠ tmp) (h3 : outRev ≠ tmp) :
    Spec (unaryToBinaryProg ctr outRev tmp)
      (fun s => (∃ m, bstk s ctr = List.replicate m true) ∧
        bstk s tmp = [])
      (fun s s' =>
        bstk s' ctr = [] ∧
        bstk s' tmp = [] ∧
        bstk s' outRev = (toBitsLSB (bstk s ctr).length).reverse ++ bstk s outRev ∧
        (∀ j, j ≠ .inl ctr → j ≠ .inl outRev → j ≠ .inl tmp → s'.stk j = s.stk j) ∧
        ∃ p, s'.var = { s.var with curBool := none, flagParity := p })
      (fun s => 8 * ((bstk s ctr).length + 1) ^ 2) := by
  have h1s : (Sum.inl ctr : StkId) ≠ .inl outRev := fun h => h1 (Sum.inl.inj h)
  have h2s : (Sum.inl ctr : StkId) ≠ .inl tmp := fun h => h2 (Sum.inl.inj h)
  have h3s : (Sum.inl outRev : StkId) ≠ .inl tmp := fun h => h3 (Sum.inl.inj h)
  let innerAct : EpAct :=
    .seq (.load fun r => { r with flagParity := !r.flagParity })
      (.seq (.ite (fun r => !r.flagParity) (pushB tmp fun _ => true) .nop)
        (popB ctr fun r x => { r with curBool := x }))
  let innerInv : EpState → Prop := fun s =>
    (∃ k, bstk s ctr = List.replicate k true) ∧
    (∃ t, bstk s tmp = List.replicate t true) ∧
    (s.var.curBool = none → bstk s ctr = [])
  let μInner : EpState → ℕ := fun s =>
    (bstk s ctr).length + if s.var.curBool.isSome then 1 else 0
  let NInner : EpState → ℕ := fun s =>
    2 * (bstk s tmp).length + (if s.var.flagParity then 1 else 0) +
      (bstk s ctr).length + (if s.var.curBool.isSome then 1 else 0)
  let postInner : EpState → EpState → Prop := fun s s' =>
    bstk s' ctr = [] ∧
    bstk s' tmp = List.replicate (NInner s / 2) true ∧
    s'.var.flagParity = decide (NInner s % 2 = 1) ∧
    (∀ j, j ≠ .inl ctr → j ≠ .inl tmp → s'.stk j = s.stk j) ∧
    s'.var = { s.var with curBool := none, flagParity := s'.var.flagParity }
  have hInner : Spec (.while (fun r => r.curBool.isSome) (.act innerAct))
      innerInv postInner (fun s => 1 + 2 * μInner s) := by
    refine computableWhile innerInv μInner (fun s s' => s' = innerAct.eval s) postInner
      (fun _ => 1) (fun s => 1 + 2 * μInner s)
      (Spec.weaken (Spec.act _) (fun _ _ => trivial) (fun _ _ _ h => h) (fun _ _ => le_rfl))
      ?_ ?_
    · intro s s' ⟨⟨k, hk⟩, ⟨t, ht⟩, hnone⟩ hc heq
      subst heq
      rw [step_unaryInner_eval ctr tmp h2]
      have hsome : s.var.curBool.isSome = true := hc
      let s_next : EpState :=
        ⟨{ s.var with flagParity := !s.var.flagParity, curBool := (bstk s ctr).head? },
          Function.update
            (if s.var.flagParity then Function.update s.stk (.inl tmp) (true :: bstk s tmp) else s.stk)
            (.inl ctr) (bstk s ctr).tail⟩
      have hN_eq : NInner s_next = NInner s := by
        dsimp [s_next, NInner, bstk]
        rw [Function.update_self]
        cases hfp : s.var.flagParity
        · simp only [Bool.false_eq_true, ↓reduceIte, hsome]
          rw [Function.update_of_ne h2s.symm]
          cases hstk : s.stk (.inl ctr) with
          | nil => simp
          | cons _ _ => simp; omega
        · simp only [↓reduceIte, hsome]
          rw [Function.update_of_ne h2s.symm, Function.update_self]
          cases hstk : s.stk (.inl ctr) with
          | nil => simp; omega
          | cons _ _ => simp; omega
      have hμ_bound : μInner s_next + 1 = μInner s := by
        dsimp [s_next, μInner, bstk]
        rw [Function.update_self, hsome]
        cases hstk : s.stk (.inl ctr) <;> simp
      have htime_bound : 1 + 1 + (1 + 2 * μInner s_next) ≤ 1 + 2 * μInner s := by
        rw [← hμ_bound]; omega
      refine ⟨⟨?_, ?_, ?_⟩, Nat.lt_of_succ_le hμ_bound.le, ?_, htime_bound⟩
      · refine ⟨k - 1, ?_⟩
        dsimp [s_next, bstk]
        rw [Function.update_self]
        dsimp [bstk] at hk
        rw [hk]
        cases k <;> simp
      · cases hfp : s.var.flagParity
        · refine ⟨t, ?_⟩
          dsimp [s_next, bstk]
          rw [Function.update_of_ne h2s.symm]
          exact ht
        · refine ⟨t + 1, ?_⟩
          dsimp [s_next, bstk]
          rw [Function.update_of_ne h2s.symm, Function.update_self]
          dsimp [bstk] at ht
          rw [ht, List.replicate_succ]
      · intro hhead
        dsimp [s_next, bstk] at hhead ⊢
        rw [Function.update_self]
        cases hstk : s.stk (.inl ctr) with
        | nil => rfl
        | cons a as => simp [hstk] at hhead
      · intro s'' ⟨hctr'', htmp'', hfp'', hother'', hvar''⟩
        refine ⟨hctr'', ?_, ?_, fun j hj1 hj2 => ?_, ?_⟩
        · rw [htmp'', hN_eq]
        · rw [hfp'', hN_eq]
        · refine (hother'' j hj1 hj2).trans ?_
          dsimp [s_next]
          rw [Function.update_of_ne hj1]
          by_cases hfp : s.var.flagParity
          · rw [if_pos hfp, Function.update_of_ne hj2]
          · rw [if_neg hfp]
        · rw [hvar'']
    · intro s ⟨_, ⟨t, ht⟩, hnone⟩ hc
      have hcb : s.var.curBool = none := by cases h : s.var.curBool <;> simp_all
      have hctr : bstk s ctr = [] := hnone hcb
      have hN : NInner s = 2 * t + if s.var.flagParity then 1 else 0 := by
        simp [NInner, hctr, ht, hcb]
      refine ⟨⟨hctr, ?_, ?_, fun _ _ _ => rfl, ?_⟩, by omega⟩
      · rw [hN, ht]
        cases s.var.flagParity
        · simp
        · simp; omega
      · rw [hN]
        cases s.var.flagParity <;> simp
      · cases hvar : s.var
        simp only [hvar] at hcb
        subst hcb
        rfl
  let outerBody : EpProg :=
    .seq (.act (.seq (.load fun r => { r with flagParity := false })
            (popB ctr fun r x => { r with curBool := x })))
      (.seq (.while (fun r => r.curBool.isSome) (.act innerAct))
        (.seq (.act (pushB outRev fun r => r.flagParity))
          (.seq (moveRevB tmp ctr)
            (.act (peekB ctr fun r x => { r with curBool := x })))))
  let outerInv : EpState → Prop := fun s =>
    (∃ m, bstk s ctr = List.replicate m true) ∧
    bstk s tmp = [] ∧
    s.var.curBool = (bstk s ctr).head?
  let outerPost : EpState → EpState → Prop := fun s s' =>
    bstk s' ctr = [] ∧
    bstk s' tmp = [] ∧
    bstk s' outRev = (toBitsLSB (bstk s ctr).length).reverse ++ bstk s outRev ∧
    (∀ j, j ≠ .inl ctr → j ≠ .inl outRev → j ≠ .inl tmp → s'.stk j = s.stk j) ∧
    ∃ p, s'.var = { s.var with curBool := none, flagParity := p }
  have hOuterBody : Spec outerBody
      (fun s => outerInv s ∧ s.var.curBool.isSome = true)
      (fun s s' =>
        1 ≤ (bstk s ctr).length ∧
        bstk s' ctr = List.replicate ((bstk s ctr).length / 2) true ∧
        bstk s' tmp = [] ∧
        bstk s' outRev = decide ((bstk s ctr).length % 2 = 1) :: bstk s outRev ∧
        s'.var.curBool = (bstk s' ctr).head? ∧
        (∀ j, j ≠ .inl ctr → j ≠ .inl outRev → j ≠ .inl tmp → s'.stk j = s.stk j) ∧
        ∃ p, s'.var = { s.var with curBool := (bstk s' ctr).head?, flagParity := p })
      (fun s => 6 + 2 * (bstk s ctr).length + 3 * ((bstk s ctr).length / 2)) := by
    have hInit : Spec (.act (.seq (.load fun r => { r with flagParity := false })
          (popB ctr fun r x => { r with curBool := x })))
        (fun s => outerInv s ∧ s.var.curBool.isSome = true)
        (fun s s₁ =>
          1 ≤ (bstk s ctr).length ∧
          bstk s₁ ctr = List.replicate ((bstk s ctr).length - 1) true ∧
          bstk s₁ tmp = [] ∧
          bstk s₁ outRev = bstk s outRev ∧
          s₁.var = { s.var with flagParity := false, curBool := some true } ∧
          (∀ j, j ≠ .inl ctr → s₁.stk j = s.stk j))
        (fun _ => 1) := by
      refine Spec.weaken (Spec.act _) (fun _ _ => trivial) ?_ (fun _ _ => le_rfl)
      rintro s s₁ ⟨⟨⟨m, hm⟩, htmp, hcb⟩, hsome⟩ heq
      subst heq
      cases m with
      | zero =>
        simp [hm] at hcb
        simp [hcb] at hsome
      | succ m' =>
        have hlen : (bstk s ctr).length = m' + 1 := by simp [hm]
        refine ⟨by omega, ?_, ?_, ?_, ?_, ?_⟩
        · dsimp [bstk, Act.eval, popB] at hm ⊢
          rw [Function.update_self, hm]
          simp
        · dsimp [bstk, Act.eval, popB] at htmp ⊢
          rw [Function.update_of_ne h2s.symm, htmp]
        · dsimp [bstk, Act.eval, popB]
          rw [Function.update_of_ne h1s.symm]
        · dsimp [Act.eval, popB, bstk] at hm ⊢
          rw [hm]
          rfl
        · intro j hj
          dsimp [Act.eval, popB]
          rw [Function.update_of_ne hj]
    have hTail1 : Spec (.seq (.act (pushB outRev fun r => r.flagParity))
        (.seq (moveRevB tmp ctr)
          (.act (peekB ctr fun r x => { r with curBool := x }))))
        (fun s => bstk s ctr = [])
        (fun s s' =>
          bstk s' ctr = (bstk s tmp).reverse ∧
          bstk s' tmp = [] ∧
          bstk s' outRev = s.var.flagParity :: bstk s outRev ∧
          (∀ j, j ≠ .inl ctr → j ≠ .inl outRev → j ≠ .inl tmp → s'.stk j = s.stk j) ∧
          s'.var = { s.var with curBool := ((bstk s tmp).reverse).head? })
        (fun s => 4 + 3 * (bstk s tmp).length) := by
      have hm : Spec (moveRevB tmp ctr)
          (fun s => bstk s ctr = [])
          (fun s s' =>
            bstk s ctr = [] ∧
            bstk s' tmp = [] ∧
            bstk s' ctr = (bstk s tmp).reverse ++ bstk s ctr ∧
            (∀ j, j ≠ .inl tmp → j ≠ .inl ctr → s'.stk j = s.stk j) ∧
            s'.var = { s.var with curBool := none })
          (fun s => 2 + 3 * (bstk s tmp).length) :=
        Spec.weaken (moveRevB_spec tmp ctr h2.symm)
          (fun _ _ => trivial) (fun _ _ h hpost => ⟨h, hpost⟩) (fun _ _ => le_rfl)
      have hmt := Spec.seq hm (Spec.act (peekB ctr fun r x => { r with curBool := x }))
        (fun _ _ _ _ => trivial) (totalTime := fun s => 3 + 3 * (bstk s tmp).length)
        (fun _ _ _ _ => by omega)
      have hPush : Spec (.act (pushB outRev fun r => r.flagParity))
          (fun s => bstk s ctr = [])
          (fun s s' => bstk s ctr = [] ∧ s' = (pushB outRev fun r => r.flagParity).eval s)
          (fun _ => 1) :=
        Spec.weaken (Spec.act _) (fun _ _ => trivial) (fun _ _ h hs' => ⟨h, hs'⟩) (fun _ _ => le_rfl)
      refine Spec.weaken
        (Spec.seq hPush hmt
          (fun _ s₁ _ ⟨hctr, hs₁⟩ => by
            subst hs₁
            dsimp [bstk, Act.eval, pushB] at hctr ⊢
            rw [Function.update_of_ne h1s, hctr])
          (totalTime := fun s => 4 + 3 * (bstk s tmp).length) ?_)
        (fun _ h => h) ?_ (fun _ _ => le_rfl)
      · intro s s₁ _ ⟨_, hs₁⟩
        subst hs₁
        have htmp_eq : bstk (Act.eval (pushB outRev fun r => r.flagParity) s) tmp = bstk s tmp := by
          dsimp [bstk, Act.eval, pushB]
          rw [Function.update_of_ne h3s.symm]
        rw [htmp_eq]
        omega
      · intro s s₃ _ ⟨s₁, ⟨_, hs₁⟩, s₂, ⟨hs₁ctr, htmp₂, hctr₂, hother₂, hvar₂⟩, hs₃⟩
        subst hs₁ hs₃
        have hs₁tmp : bstk ((pushB outRev fun r => r.flagParity).eval s) tmp = bstk s tmp := by
          dsimp [bstk, Act.eval, pushB]; rw [Function.update_of_ne h3s.symm]
        have hs₁out : bstk ((pushB outRev fun r => r.flagParity).eval s) outRev =
            s.var.flagParity :: bstk s outRev := by
          dsimp [bstk, Act.eval, pushB]; rw [Function.update_self]
        have hctr₂' : bstk s₂ ctr = (bstk s tmp).reverse := by
          rw [hctr₂, hs₁ctr, hs₁tmp, List.append_nil]
        have hout₂' : bstk s₂ outRev = s.var.flagParity :: bstk s outRev := by
          dsimp [bstk] at hs₁out ⊢
          rw [hother₂ (.inl outRev) h3s h1s.symm, hs₁out]
        refine ⟨hctr₂', htmp₂, hout₂', fun j hj1 hj2 hj3 => ?_, ?_⟩
        · dsimp [Act.eval, peekB]
          rw [hother₂ j hj3 hj1]
          exact Function.update_of_ne hj2 _ _
        · dsimp [Act.eval, peekB]
          change { s₂.var with curBool := (bstk s₂ ctr).head? } = _
          rw [hctr₂', hvar₂]
          rfl
    have hAfterInit := Spec.seq hInner hTail1
      (fun _ _ _ ⟨hctr', _, _, _, _⟩ => hctr')
      (totalTime := fun s => 5 + 2 * μInner s + 3 * (NInner s / 2))
      (fun s s' _ ⟨_, htmp', _, _, _⟩ => by
        rw [htmp', List.length_replicate]
        omega)
    refine Spec.weaken (Spec.seq hInit hAfterInit ?_ ?_) (fun _ hs => hs) ?_ (fun _ _ => le_rfl)
    · intro s s₁ _ ⟨_, hctr₁, htmp₁, _, hvar₁, _⟩
      refine ⟨⟨_, hctr₁⟩, ⟨0, by simpa using htmp₁⟩, ?_⟩
      simp [hvar₁]
    · intro s s₁ _ ⟨hlen, hctr₁, htmp₁, _, hvar₁, _⟩
      have hμ₁ : μInner s₁ = (bstk s ctr).length := by
        simp only [μInner, hctr₁, hvar₁, List.length_replicate, Option.isSome_some, ↓reduceIte]
        omega
      have hN₁ : NInner s₁ = (bstk s ctr).length := by
        simp only [NInner, htmp₁, hvar₁, hctr₁, List.length_nil, Bool.false_eq_true, ↓reduceIte,
          List.length_replicate, Option.isSome_some]
        omega
      rw [hμ₁, hN₁]
      omega
    · intro s s₃ _ ⟨s₁, ⟨hlen, hctr₁, htmp₁, hout₁, hvar₁, hother₁⟩,
          s₂, ⟨_, htmp₂, hfp₂, hother₂, hvar₂⟩, hctr₃, htmp₃, hout₃, hother₃, hvar₃⟩
      have hN₁ : NInner s₁ = (bstk s ctr).length := by
        simp only [NInner, htmp₁, hvar₁, hctr₁, List.length_nil, Bool.false_eq_true, ↓reduceIte,
          List.length_replicate, Option.isSome_some]
        omega
      have htmp₂' : bstk s₂ tmp = List.replicate ((bstk s ctr).length / 2) true := by
        rwa [hN₁] at htmp₂
      have hfp₂' : s₂.var.flagParity = decide ((bstk s ctr).length % 2 = 1) := by
        rwa [hN₁] at hfp₂
      have hctr₃' : bstk s₃ ctr = List.replicate ((bstk s ctr).length / 2) true := by
        rw [hctr₃, htmp₂', List.reverse_replicate]
      have hout₂' : bstk s₂ outRev = bstk s outRev :=
        (hother₂ (.inl outRev) h1s.symm h3s).trans hout₁
      refine ⟨hlen, hctr₃', htmp₃, ?_, ?_, fun j hj1 hj2 hj3 => ?_, ?_⟩
      · rw [hout₃, hfp₂', hout₂']
      · dsimp [bstk] at hctr₃' ⊢
        rw [hvar₃, htmp₂', List.reverse_replicate, hctr₃']
      · exact (hother₃ j hj1 hj2 hj3).trans ((hother₂ j hj1 hj3).trans (hother₁ j hj1))
      · refine ⟨s₂.var.flagParity, ?_⟩
        rw [hvar₃, htmp₂', List.reverse_replicate, hvar₂, hvar₁, hctr₃']
  have hOuterLoop : Spec (.while (fun r => r.curBool.isSome) outerBody)
      outerInv outerPost (fun s => 8 * ((bstk s ctr).length + 1) ^ 2 - 1) := by
    refine computableWhile outerInv (fun s => (bstk s ctr).length)
      (fun s s' =>
        1 ≤ (bstk s ctr).length ∧
        bstk s' ctr = List.replicate ((bstk s ctr).length / 2) true ∧
        bstk s' tmp = [] ∧
        bstk s' outRev = decide ((bstk s ctr).length % 2 = 1) :: bstk s outRev ∧
        s'.var.curBool = (bstk s' ctr).head? ∧
        (∀ j, j ≠ .inl ctr → j ≠ .inl outRev → j ≠ .inl tmp → s'.stk j = s.stk j) ∧
        ∃ p, s'.var = { s.var with curBool := (bstk s' ctr).head?, flagParity := p })
      outerPost
      (fun s => 6 + 2 * (bstk s ctr).length + 3 * ((bstk s ctr).length / 2))
      (fun s => 8 * ((bstk s ctr).length + 1) ^ 2 - 1)
      hOuterBody ?_ ?_
    · intro s s' _ _ ⟨hlen, hctr', htmp', hout', hcb', hother', p, hvar'⟩
      have hlen' : (bstk s' ctr).length = (bstk s ctr).length / 2 := by rw [hctr', List.length_replicate]
      refine ⟨⟨⟨_, hctr'⟩, htmp', hcb'⟩, ?_, ?_, ?_⟩
      · rw [hlen']; omega
      · intro s'' ⟨hctr'', htmp'', hout'', hother'', q, hvar''⟩
        refine ⟨hctr'', htmp'', ?_, fun j hj1 hj2 hj3 => ?_, ⟨q, ?_⟩⟩
        · rw [hout'', hlen', hout']
          obtain ⟨m', hm'⟩ : ∃ m', (bstk s ctr).length = m' + 1 := ⟨(bstk s ctr).length - 1, by omega⟩
          rw [hm', toBitsLSB, List.reverse_cons, List.append_assoc, List.singleton_append]
        · exact (hother'' j hj1 hj2 hj3).trans (hother' j hj1 hj2 hj3)
        · rw [hvar'', hvar']
      · rw [hlen']
        set m := (bstk s ctr).length
        set q := m / 2
        have hq : 2 * q ≤ m := by omega
        have h1m : 1 ≤ m := hlen
        have hineq : 7 + 2 * m + 3 * q + 8 * (q + 1) ^ 2 ≤ 8 * (m + 1) ^ 2 := by
          zify [hq, h1m]
          nlinarith
        have h8pos : 1 ≤ 8 * (q + 1) ^ 2 := by nlinarith
        omega
    · intro s ⟨⟨m, hm⟩, htmp, hcb⟩ hc
      have hcb_none : s.var.curBool = none := by cases h : s.var.curBool <;> simp_all
      have hm0 : m = 0 := by
        cases m with
        | zero => rfl
        | succ m' =>
          rw [hm, List.replicate_succ] at hcb
          simp [hcb_none] at hcb
      subst hm0
      have hctr0 : bstk s ctr = [] := by simpa using hm
      refine ⟨⟨hctr0, htmp, ?_, fun _ _ _ _ => rfl, ⟨s.var.flagParity, ?_⟩⟩, ?_⟩
      · simp [hctr0, toBitsLSB]
      · cases hvar : s.var
        simp only [hvar] at hcb_none
        subst hcb_none
        rfl
      · simp [hctr0]
  have hStart : Spec (.act (peekB ctr fun r x => { r with curBool := x }))
      (fun s => (∃ m, bstk s ctr = List.replicate m true) ∧ bstk s tmp = [])
      (fun s s' => s' = (peekB ctr fun r x => { r with curBool := x }).eval s)
      (fun _ => 1) :=
    Spec.weaken (Spec.act _) (fun _ _ => trivial) (fun _ _ _ h => h) (fun _ _ => le_rfl)
  refine Spec.weaken
    (Spec.seq hStart hOuterLoop
      (fun _ s₁ ⟨hm, htmp⟩ hs₁ => by subst hs₁; exact ⟨hm, htmp, rfl⟩)
      (totalTime := fun s => 8 * ((bstk s ctr).length + 1) ^ 2)
      (fun s s₁ _ hs₁ => by
        subst hs₁
        have hpos : 1 ≤ 8 * ((bstk s ctr).length + 1) ^ 2 := by nlinarith [Nat.zero_le (bstk s ctr).length]
        have hctr_eq : bstk ((peekB ctr fun r x => { r with curBool := x }).eval s) ctr = bstk s ctr := rfl
        rw [hctr_eq]
        omega))
    (fun _ hs => hs)
    (fun s s₂ _ ⟨s₁, hs₁, hctr₂, htmp₂, hout₂, hother₂, p, hvar₂⟩ => by
      subst hs₁
      refine ⟨hctr₂, htmp₂, hout₂, hother₂, ⟨p, ?_⟩⟩
      rw [hvar₂]
      rfl)
    (fun _ _ => le_rfl)

def unaryToBinary_spec (ctr outRev tmp : BoolStk)
    (h1 : ctr ≠ outRev) (h2 : ctr ≠ tmp) (h3 : outRev ≠ tmp) :
    Spec (unaryToBinaryProg ctr outRev tmp)
      (fun s => (∃ m, bstk s ctr = List.replicate m true) ∧
        bstk s outRev = [] ∧ bstk s tmp = [])
      (fun s s' =>
        bstk s' ctr = [] ∧
        bstk s' tmp = [] ∧
        bstk s' outRev = (toBitsLSB (bstk s ctr).length).reverse ∧
        (∀ j, j ≠ .inl ctr → j ≠ .inl outRev → j ≠ .inl tmp → s'.stk j = s.stk j) ∧
        s'.var.flagFound = s.var.flagFound ∧
        s'.var.flagOk = s.var.flagOk ∧
        s'.var.flagI = s.var.flagI ∧
        s'.var.flagJ = s.var.flagJ ∧
        s'.var.flagLoopMain = s.var.flagLoopMain ∧
        s'.var.flagFinal = s.var.flagFinal ∧
        s'.var.flagLoopJI = s.var.flagLoopJI ∧
        s'.var.flagJI = s.var.flagJI)
      (fun s => 8 * ((bstk s ctr).length + 1) ^ 2) :=
  Spec.weaken (unaryToBinary_spec_full ctr outRev tmp h1 h2 h3)
    (fun _ ⟨hm, _, htmp⟩ => ⟨hm, htmp⟩)
    (fun _ s' ⟨_, hout, _⟩ ⟨hctr', htmp', hout', hother', _, hvar'⟩ =>
      ⟨hctr', htmp', by simpa [hout] using hout', hother',
        by simp [hvar'], by simp [hvar'], by simp [hvar'], by simp [hvar'],
        by simp [hvar'], by simp [hvar'], by simp [hvar'], by simp [hvar']⟩)
    (fun _ _ => le_rfl)

private def nextDfa (d : Fin 7) : Fin 7 :=
  ⟨(d.val + 1) % 7, Nat.mod_lt _ (by omega)⟩

private def decodeHMapChar (d : Fin 7) : Src8 :=
  match d.val with
  | 0 => .b0
  | 1 => .b1
  | 2 => .c
  | 3 => .d
  | 4 => .e
  | 5 => .f
  | _ => .a

private theorem decodeHMapAux_nil_ne_zero (d : Fin 7) (hd : d ≠ 0) (acc : List Src8) :
    decodeHMapAux d acc [] = none := by
  fin_cases d
  · exact absurd rfl hd
  all_goals rfl

private theorem decodeHMapAux_step (d : Fin 7) (acc : List Src8) (b : Bool) (rest : List Bin) :
    decodeHMapAux d acc (b :: rest) =
      match b with
      | true =>
        if d == 6 then decodeHMapAux 0 (.g :: acc) rest
        else decodeHMapAux (nextDfa d) acc rest
      | false => decodeHMapAux 0 (decodeHMapChar d :: acc) rest := by
  fin_cases d <;> cases b <;> rfl

private theorem step_decodeHMap_eval (s : EpState) (b : Bool) (hb : s.var.curBool = some b) :
    ((Act.seq (.ite (fun r => r.curBool == some true)
        (.ite (fun r => r.dfa == 6)
          (.seq (pushS .srcAux fun _ => .g)
            (.load fun r => { r with dfa := 0 }))
          (.load fun r =>
            { r with dfa := ⟨(r.dfa.val + 1) % 7, Nat.mod_lt _ (by omega)⟩ }))
        (.seq (pushS .srcAux fun r =>
                match r.dfa.val with
                | 0 => .b0
                | 1 => .b1
                | 2 => .c
                | 3 => .d
                | 4 => .e
                | 5 => .f
                | _ => .a)
          (.load fun r => { r with dfa := 0 })))
      (popB .inp fun r x => { r with curBool := x })).eval s) =
    match b with
    | true =>
      if s.var.dfa == 6 then
        ⟨{ s.var with dfa := 0, curBool := (bstk s .inp).head? },
          Function.update (Function.update s.stk (.inr .srcAux) (.g :: sstk s .srcAux))
            (.inl .inp) (bstk s .inp).tail⟩
      else
        ⟨{ s.var with dfa := nextDfa s.var.dfa, curBool := (bstk s .inp).head? },
          Function.update s.stk (.inl .inp) (bstk s .inp).tail⟩
    | false =>
      ⟨{ s.var with dfa := 0, curBool := (bstk s .inp).head? },
        Function.update
          (Function.update s.stk (.inr .srcAux) (decodeHMapChar s.var.dfa :: sstk s .srcAux))
          (.inl .inp) (bstk s .inp).tail⟩ := by
  cases b
  · simp [Act.eval, hb, pushS, popB, sstk, bstk, decodeHMapChar]
  · by_cases h6 : s.var.dfa == 6
    · simp [Act.eval, hb, h6, pushS, popB, sstk, bstk]
    · simp [Act.eval, hb, h6, popB, bstk, nextDfa]

private def decodeHMapProg_spec_full :
    Spec decodeHMapProg
      (fun s => sstk s .src = [] ∧ sstk s .srcAux = [])
      (fun s s' =>
        bstk s' .inp = [] ∧
        sstk s' .srcAux = [] ∧
        (∀ k : BoolStk, k ≠ .inp → bstk s' k = bstk s k) ∧
        (∀ k : SrcStk, k ≠ .src → k ≠ .srcAux → sstk s' k = sstk s k) ∧
        (match decodeHMap (bstk s .inp) with
        | none => s'.var.flagHMap = false ∧ sstk s' .src = []
        | some u => s'.var.flagHMap = true ∧ sstk s' .src = u) ∧
        ∃ d cs, s'.var = { s.var with dfa := d, curBool := none, curSrc := cs, flagHMap := s'.var.flagHMap })
      (fun s => 16 * ((bstk s .inp).length + 1)) := by
  let bodyAct : EpAct :=
    .seq (.ite (fun r => r.curBool == some true)
      (.ite (fun r => r.dfa == 6)
        (.seq (pushS .srcAux fun _ => .g)
          (.load fun r => { r with dfa := 0 }))
        (.load fun r =>
          { r with dfa := ⟨(r.dfa.val + 1) % 7, Nat.mod_lt _ (by omega)⟩ }))
      (.seq (pushS .srcAux fun r =>
              match r.dfa.val with
              | 0 => .b0
              | 1 => .b1
              | 2 => .c
              | 3 => .d
              | 4 => .e
              | 5 => .f
              | _ => .a)
        (.load fun r => { r with dfa := 0 })))
      (popB .inp fun r x => { r with curBool := x })
  let rem : EpState → List Bin := fun s => s.var.curBool.toList ++ bstk s .inp
  let loopInv : EpState → Prop := fun s =>
    s.var.curBool = none → bstk s .inp = []
  let μ : EpState → ℕ := fun s => (bstk s .inp).length + if s.var.curBool.isSome then 1 else 0
  let postLoop : EpState → EpState → Prop := fun s s' =>
    bstk s' .inp = [] ∧
    s'.var.curBool = none ∧
    decodeHMapAux s'.var.dfa (sstk s' .srcAux) [] =
      decodeHMapAux s.var.dfa (sstk s .srcAux) (rem s) ∧
    (sstk s' .srcAux).length ≤ (sstk s .srcAux).length + μ s ∧
    (∀ j, j ≠ .inl .inp → j ≠ .inr .srcAux → s'.stk j = s.stk j) ∧
    ∃ d, s'.var = { s.var with dfa := d, curBool := none }
  have hLoop : Spec (.while (fun r => r.curBool.isSome) (.act bodyAct))
      loopInv postLoop (fun s => 1 + 2 * μ s) := by
    refine computableWhile loopInv μ (fun s s' => s' = bodyAct.eval s) postLoop
      (fun _ => 1) (fun s => 1 + 2 * μ s)
      (Spec.weaken (Spec.act _) (fun _ _ => trivial) (fun _ _ _ h => h) (fun _ _ => le_rfl))
      ?_ ?_
    · intro s s' _ hc heq
      subst heq
      have hsome : s.var.curBool.isSome = true := hc
      obtain ⟨b, hb⟩ : ∃ b, s.var.curBool = some b := Option.isSome_iff_exists.mp hsome
      have heval := step_decodeHMap_eval s b hb
      change bodyAct.eval s = _ at heval
      rw [heval]
      have hrem_b : rem s = b :: bstk s .inp := by simp [rem, hb]
      cases b with
      | false =>
        dsimp only
        let s_next : EpState :=
          ⟨{ s.var with dfa := 0, curBool := (bstk s .inp).head? },
            Function.update
              (Function.update s.stk (.inr .srcAux) (decodeHMapChar s.var.dfa :: sstk s .srcAux))
              (.inl .inp) (bstk s .inp).tail⟩
        have hμ : μ s_next + 1 = μ s := by
          dsimp [s_next, μ, bstk]
          rw [Function.update_self, hsome]
          cases hstk : s.stk (.inl .inp) <;> simp
        have hlen_aux : (sstk s_next .srcAux).length = (sstk s .srcAux).length + 1 := by
          dsimp [s_next, sstk]
          rw [Function.update_of_ne (by simp), Function.update_self, List.length_cons]
        have hrem' : rem s_next = bstk s .inp := by
          dsimp [s_next, rem, bstk]
          rw [Function.update_self]
          exact head?_toList_append_tail (s.stk (.inl .inp))
        have hbound : 1 + 1 + (1 + 2 * μ s_next) ≤ 1 + 2 * μ s := by
          rw [← hμ]; omega
        refine ⟨?_, Nat.lt_of_succ_le hμ.le, ?_, hbound⟩
        · intro hhead
          dsimp [s_next, bstk] at hhead ⊢
          rw [Function.update_self]
          cases hstk : s.stk (.inl .inp) with
          | nil => rfl
          | cons a as => simp [hstk] at hhead
        · intro s'' ⟨hinp'', hcb'', hdec'', hlen'', hother'', d, hvar''⟩
          have hs_dfa : s_next.var.dfa = 0 := rfl
          have hs_aux : sstk s_next .srcAux = decodeHMapChar s.var.dfa :: sstk s .srcAux := by
            dsimp [s_next, sstk]; rw [Function.update_of_ne (by simp), Function.update_self]
          have hlen_sub : (sstk s_next .srcAux).length + μ s_next ≤ (sstk s .srcAux).length + μ s := by
            rw [← hμ, hlen_aux]; omega
          refine ⟨hinp'', hcb'', ?_, le_trans hlen'' hlen_sub, fun j hj1 hj2 => ?_, ⟨d, ?_⟩⟩
          · rw [hdec'', hrem', hrem_b, decodeHMapAux_step, hs_dfa, hs_aux]
          · exact (hother'' j hj1 hj2).trans
              ((Function.update_of_ne hj1 _ _).trans (Function.update_of_ne hj2 _ _))
          · rw [hvar'']
      | true =>
        by_cases h6 : s.var.dfa == 6
        · dsimp only
          rw [if_pos h6]
          let s_next : EpState :=
            ⟨{ s.var with dfa := 0, curBool := (bstk s .inp).head? },
              Function.update (Function.update s.stk (.inr .srcAux) (.g :: sstk s .srcAux))
                (.inl .inp) (bstk s .inp).tail⟩
          have hμ : μ s_next + 1 = μ s := by
            dsimp [s_next, μ, bstk]
            rw [Function.update_self, hsome]
            cases hstk : s.stk (.inl .inp) <;> simp
          have hlen_aux : (sstk s_next .srcAux).length = (sstk s .srcAux).length + 1 := by
            dsimp [s_next, sstk]
            rw [Function.update_of_ne (by simp), Function.update_self, List.length_cons]
          have hrem' : rem s_next = bstk s .inp := by
            dsimp [s_next, rem, bstk]
            rw [Function.update_self]
            exact head?_toList_append_tail (s.stk (.inl .inp))
          have hbound : 1 + 1 + (1 + 2 * μ s_next) ≤ 1 + 2 * μ s := by
            rw [← hμ]; omega
          refine ⟨?_, Nat.lt_of_succ_le hμ.le, ?_, hbound⟩
          · intro hhead
            dsimp [s_next, bstk] at hhead ⊢
            rw [Function.update_self]
            cases hstk : s.stk (.inl .inp) with
            | nil => rfl
            | cons a as => simp [hstk] at hhead
          · intro s'' ⟨hinp'', hcb'', hdec'', hlen'', hother'', d, hvar''⟩
            have hs_dfa : s_next.var.dfa = 0 := rfl
            have hs_aux : sstk s_next .srcAux = .g :: sstk s .srcAux := by
              dsimp [s_next, sstk]; rw [Function.update_of_ne (by simp), Function.update_self]
            have hlen_sub : (sstk s_next .srcAux).length + μ s_next ≤ (sstk s .srcAux).length + μ s := by
              rw [← hμ, hlen_aux]; omega
            refine ⟨hinp'', hcb'', ?_, le_trans hlen'' hlen_sub, fun j hj1 hj2 => ?_, ⟨d, ?_⟩⟩
            · rw [hdec'', hrem', hrem_b, decodeHMapAux_step, if_pos h6, hs_dfa, hs_aux]
            · exact (hother'' j hj1 hj2).trans
                ((Function.update_of_ne hj1 _ _).trans (Function.update_of_ne hj2 _ _))
            · rw [hvar'']
        · dsimp only
          rw [if_neg h6]
          let s_next : EpState :=
            ⟨{ s.var with dfa := nextDfa s.var.dfa, curBool := (bstk s .inp).head? },
              Function.update s.stk (.inl .inp) (bstk s .inp).tail⟩
          have hμ : μ s_next + 1 = μ s := by
            dsimp [s_next, μ, bstk]
            rw [Function.update_self, hsome]
            cases hstk : s.stk (.inl .inp) <;> simp
          have hlen_aux : (sstk s_next .srcAux).length = (sstk s .srcAux).length := by
            dsimp [s_next, sstk]
            rw [Function.update_of_ne (by simp)]
          have hrem' : rem s_next = bstk s .inp := by
            dsimp [s_next, rem, bstk]
            rw [Function.update_self]
            exact head?_toList_append_tail (s.stk (.inl .inp))
          have hbound : 1 + 1 + (1 + 2 * μ s_next) ≤ 1 + 2 * μ s := by
            rw [← hμ]; omega
          refine ⟨?_, Nat.lt_of_succ_le hμ.le, ?_, hbound⟩
          · intro hhead
            dsimp [s_next, bstk] at hhead ⊢
            rw [Function.update_self]
            cases hstk : s.stk (.inl .inp) with
            | nil => rfl
            | cons a as => simp [hstk] at hhead
          · intro s'' ⟨hinp'', hcb'', hdec'', hlen'', hother'', d, hvar''⟩
            have hs_dfa : s_next.var.dfa = nextDfa s.var.dfa := rfl
            have hs_aux : sstk s_next .srcAux = sstk s .srcAux := by
              dsimp [s_next, sstk]; rw [Function.update_of_ne (by simp)]
            have hlen_sub : (sstk s_next .srcAux).length + μ s_next ≤ (sstk s .srcAux).length + μ s := by
              rw [← hμ, hlen_aux]; omega
            refine ⟨hinp'', hcb'', ?_, le_trans hlen'' hlen_sub, fun j hj1 hj2 => ?_, ⟨d, ?_⟩⟩
            · rw [hdec'', hrem', hrem_b, decodeHMapAux_step, if_neg h6, hs_dfa, hs_aux]
            · exact (hother'' j hj1 hj2).trans (Function.update_of_ne hj1 _ _)
            · rw [hvar'']
    · intro s hinv hc
      have hcb : s.var.curBool = none := by cases h : s.var.curBool <;> simp_all
      have hinp : bstk s .inp = [] := hinv hcb
      have hrem : rem s = [] := by simp [rem, hcb, hinp]
      refine ⟨⟨hinp, hcb, by rw [hrem], by omega, fun _ _ _ => rfl, ⟨s.var.dfa, ?_⟩⟩, by omega⟩
      cases hvar : s.var
      simp only [hvar] at hcb
      subst hcb
      rfl
  let postTail : EpState → EpState → Prop := fun s₁ s₂ =>
    bstk s₂ .inp = bstk s₁ .inp ∧
    sstk s₂ .srcAux = [] ∧
    (∀ k : BoolStk, k ≠ .inp → bstk s₂ k = bstk s₁ k) ∧
    (∀ k : SrcStk, k ≠ .src → k ≠ .srcAux → sstk s₂ k = sstk s₁ k) ∧
    (if s₁.var.dfa == 0 then
      s₂.var.flagHMap = true ∧ sstk s₂ .src = (sstk s₁ .srcAux).reverse ++ sstk s₁ .src
    else
      s₂.var.flagHMap = false ∧ sstk s₂ .src = sstk s₁ .src) ∧
    ∃ cs, s₂.var = { s₁.var with curSrc := cs, flagHMap := s₂.var.flagHMap }
  have hTail : Spec (.ite (fun r => r.dfa == 0)
        (.seq (moveRevS .srcAux .src) (.act (.load fun r => { r with flagHMap := true })))
        (.seq (clearS .srcAux) (.act (.load fun r => { r with flagHMap := false }))))
      (fun _ => True) postTail (fun s₁ => 4 + 3 * (sstk s₁ .srcAux).length) := by
    refine Spec.iteBounds
      (Spec.weaken
        (Spec.seq (moveRevS_spec .srcAux .src (by decide))
          (Spec.act (.load fun r => { r with flagHMap := true }))
          (fun _ _ _ _ => trivial) (totalTime := fun s₁ => 3 + 3 * (sstk s₁ .srcAux).length)
          (fun _ _ _ _ => by omega))
        (fun _ h => h.1) (fun _ _ _ h => h) (fun _ _ => le_rfl))
      (Spec.weaken
        (Spec.seq (clearS_spec .srcAux)
          (Spec.act (.load fun r => { r with flagHMap := false }))
          (fun _ _ _ _ => trivial) (totalTime := fun s₁ => 3 + 2 * (sstk s₁ .srcAux).length)
          (fun _ _ _ _ => by omega))
        (fun _ h => h.1) (fun _ _ _ h => h) (fun _ _ => le_rfl))
      postTail (fun s₁ => 4 + 3 * (sstk s₁ .srcAux).length)
      ?_ ?_ (fun _ _ _ => by omega) (fun _ _ _ => by omega)
    · intro s₁ s₃ _ hdfa ⟨s₂, ⟨haux₂, hsrc₂, hother₂, hvar₂⟩, hs₃⟩
      subst hs₃
      dsimp [Act.eval]
      refine ⟨hother₂ (.inl .inp) (by simp) (by simp), haux₂,
        fun k hk => hother₂ (.inl k) (by simp) (by simp),
        fun k hk1 hk2 => hother₂ (.inr k) (by simp [hk2]) (by simp [hk1]),
        ?_, ⟨none, ?_⟩⟩
      · simp only [hdfa, ↓reduceIte, true_and]
        exact hsrc₂
      · rw [hvar₂]
    · intro s₁ s₃ _ hdfa ⟨s₂, ⟨haux₂, hother₂, hvar₂⟩, hs₃⟩
      subst hs₃
      dsimp [Act.eval]
      refine ⟨hother₂ (.inl .inp) (by simp), haux₂,
        fun k hk => hother₂ (.inl k) (by simp),
        fun k hk1 hk2 => hother₂ (.inr k) (by simp [hk2]),
        ?_, ⟨none, ?_⟩⟩
      · simp only [hdfa, Bool.false_eq_true, ↓reduceIte, true_and]
        exact hother₂ (.inr .src) (by simp)
      · rw [hvar₂]
  have hLoopTail := Spec.seq hLoop hTail (fun _ _ _ _ => trivial)
    (totalTime := fun s₁ => 5 + 3 * (sstk s₁ .srcAux).length + 5 * μ s₁)
    (fun s₁ s₂ _ ⟨_, _, _, hlen, _, _⟩ => by omega)
  have hAfterLoad := Spec.seq (Spec.act (popB .inp fun r x => { r with curBool := x })) hLoopTail
    (fun s s₁ _ hs₁ => by
      subst hs₁
      intro hhead
      dsimp [bstk, Act.eval, popB] at hhead ⊢
      rw [Function.update_self]
      cases hstk : s.stk (.inl .inp) with
      | nil => rfl
      | cons a as => simp [hstk] at hhead)
    (totalTime := fun s => 6 + 3 * (sstk s .srcAux).length + 5 * (bstk s .inp).length)
    (fun s s₁ _ hs₁ => by
      subst hs₁
      have hμ₁ : μ ((popB .inp fun r x => { r with curBool := x }).eval s) = (bstk s .inp).length := by
        dsimp [μ, Act.eval, popB, bstk]
        rw [Function.update_self]
        cases hstk : s.stk (.inl .inp) <;> simp
      have haux₁ : sstk ((popB .inp fun r x => { r with curBool := x }).eval s) .srcAux =
          sstk s .srcAux := by
        dsimp [sstk, Act.eval, popB]
        rw [Function.update_of_ne (by simp)]
      rw [hμ₁, haux₁]
      omega)
  refine Spec.weaken
    (Spec.seq (Spec.act (.load fun r : Reg => { r with dfa := 0, flagHMap := true })) hAfterLoad
      (fun _ _ _ _ => trivial)
      (totalTime := fun s => 7 + 3 * (sstk s .srcAux).length + 5 * (bstk s .inp).length)
      (fun s s₁ _ hs₁ => by
        subst hs₁
        change 1 + (6 + 3 * (sstk s .srcAux).length + 5 * (bstk s .inp).length) ≤ _
        omega))
    (fun _ _ => trivial)
    ?_
    (fun s ⟨_, haux₀⟩ => by simp only [haux₀, List.length_nil, Nat.mul_zero, Nat.add_zero]; omega)
  intro s s₄ ⟨hsrc₀, haux₀⟩ ⟨s₀, hs₀, s₁, hs₁, s₂, ⟨hinp₂, hcb₂, hdec₂, _, hother₂, d₂, hvar₂⟩,
      hinp₃, haux₃, hBool₃, hSrc₃, hmatch₃, cs₃, hvar₃⟩
  have hother₁ : ∀ j, j ≠ .inl .inp → s₁.stk j = s.stk j := by
    intro j hj
    rw [hs₁, hs₀]
    dsimp [Act.eval, popB]
    rw [Function.update_of_ne hj]
  have hsrc₂ : sstk s₂ .src = [] := by
    calc sstk s₂ .src = sstk s₁ .src := hother₂ (.inr .src) (by simp) (by simp)
      _ = sstk s .src := hother₁ (.inr .src) (by simp)
      _ = [] := hsrc₀
  have hrem₁ : rem s₁ = bstk s .inp := by
    rw [hs₁, hs₀]
    dsimp [rem, bstk, Act.eval, popB]
    rw [Function.update_self]
    exact head?_toList_append_tail (s.stk (.inl .inp))
  have haux₁ : sstk s₁ .srcAux = [] := by
    calc sstk s₁ .srcAux = sstk s .srcAux := hother₁ (.inr .srcAux) (by simp)
      _ = [] := haux₀
  have hdfa₁ : s₁.var.dfa = 0 := by
    rw [hs₁, hs₀]; rfl
  have hdec_eq : decodeHMapAux s₂.var.dfa (sstk s₂ .srcAux) [] = decodeHMap (bstk s .inp) := by
    rw [hdec₂, hrem₁, haux₁, hdfa₁]
    rfl
  refine ⟨?_, haux₃, fun k hk => ?_, fun k hk1 hk2 => ?_, ?_, ⟨d₂, cs₃, ?_⟩⟩
  · rw [hinp₃, hinp₂]
  · exact (hBool₃ k hk).trans ((hother₂ (.inl k) (by simp [hk]) (by simp)).trans
      (hother₁ (.inl k) (by simp [hk])))
  · exact (hSrc₃ k hk1 hk2).trans ((hother₂ (.inr k) (by simp) (by simp [hk2])).trans
      (hother₁ (.inr k) (by simp)))
  · by_cases hdfa : s₂.var.dfa == 0
    · have hd0 : s₂.var.dfa = 0 := by simpa using hdfa
      rw [if_pos hdfa] at hmatch₃
      rw [← hdec_eq, hd0, decodeHMapAux]
      refine ⟨hmatch₃.1, ?_⟩
      rw [hmatch₃.2, hsrc₂, List.append_nil]
    · have hd0 : s₂.var.dfa ≠ 0 := by simpa using hdfa
      rw [if_neg hdfa] at hmatch₃
      rw [← hdec_eq, decodeHMapAux_nil_ne_zero s₂.var.dfa hd0]
      refine ⟨hmatch₃.1, ?_⟩
      rw [hmatch₃.2, hsrc₂]
  · rw [hvar₃, hvar₂, hs₁, hs₀]
    rfl

def decodeHMapProg_spec :
    Spec decodeHMapProg
      (fun s => sstk s .src = [] ∧ sstk s .srcAux = [])
      (fun s s' =>
        bstk s' .inp = [] ∧
        sstk s' .srcAux = [] ∧
        (∀ k : BoolStk, k ≠ .inp → bstk s' k = bstk s k) ∧
        (∀ k : SrcStk, k ≠ .src → k ≠ .srcAux → sstk s' k = sstk s k) ∧
        match decodeHMap (bstk s .inp) with
        | none => s'.var.flagHMap = false ∧ sstk s' .src = []
        | some u => s'.var.flagHMap = true ∧ sstk s' .src = u)
      (fun s => 16 * ((bstk s .inp).length + 1)) :=
  Spec.weaken decodeHMapProg_spec_full
    (fun _ hs => hs)
    (fun _ _ _ ⟨hinp, haux, hB, hS, hmatch, _⟩ => ⟨hinp, haux, hB, hS, hmatch⟩)
    (fun _ _ => le_rfl)

private theorem shortlexDecode_length_le (k : ℕ) : (shortlexDecode k).length ≤ k := by
  have hlen : (toBitsLSB (k + 1)).length = (shortlexDecode k).length + 1 := by
    have h := congrArg List.length (toBitsLSB_reverse_succ k)
    simpa using h
  have hle := toBitsLSB_length_le (k + 1)
  omega

private def decodeWProg_spec (idxStk dstStk : BoolStk) (revOut : Bool)
    (h1 : idxStk ≠ dstStk) (h2 : idxStk ≠ .boolAux1) (h3 : idxStk ≠ .boolAux2)
    (h4 : dstStk ≠ .boolAux1) (h5 : dstStk ≠ .boolAux2) :
    Spec (decodeWProg idxStk dstStk revOut)
      (fun s => (∃ k, bstk s idxStk = List.replicate k true) ∧
        bstk s dstStk = [] ∧ bstk s .boolAux1 = [] ∧ bstk s .boolAux2 = [])
      (fun s s' =>
        bstk s' dstStk =
          (if revOut then (shortlexDecode (bstk s idxStk).length).reverse
           else shortlexDecode (bstk s idxStk).length) ∧
        (bstk s' dstStk).length ≤ (bstk s idxStk).length ∧
        bstk s' .boolAux1 = [] ∧
        bstk s' .boolAux2 = [] ∧
        (∀ j, j ≠ .inl dstStk → j ≠ .inl .boolAux1 → j ≠ .inl .boolAux2 → s'.stk j = s.stk j) ∧
        ∃ p, s'.var = { s.var with curBool := none, flagParity := p })
      (fun s => 16 * ((bstk s idxStk).length + 2) ^ 2) := by
  have h1s : (Sum.inl idxStk : StkId) ≠ .inl dstStk := fun h => h1 (Sum.inl.inj h)
  have h2s : (Sum.inl idxStk : StkId) ≠ .inl .boolAux1 := fun h => h2 (Sum.inl.inj h)
  have h3s : (Sum.inl idxStk : StkId) ≠ .inl .boolAux2 := fun h => h3 (Sum.inl.inj h)
  have h4s : (Sum.inl dstStk : StkId) ≠ .inl .boolAux1 := fun h => h4 (Sum.inl.inj h)
  have h5s : (Sum.inl dstStk : StkId) ≠ .inl .boolAux2 := fun h => h5 (Sum.inl.inj h)
  have h12s : (Sum.inl .boolAux1 : StkId) ≠ .inl .boolAux2 := by decide
  let base : EpProg :=
    .seq (copyB idxStk .boolAux1 .boolAux2)
      (.seq (.act (pushB .boolAux1 fun _ => true))
        (.seq (unaryToBinaryProg .boolAux1 dstStk .boolAux2)
          (.act (popB dstStk fun r _ => r))))
  have hbase : Spec base
      (fun s => (∃ k, bstk s idxStk = List.replicate k true) ∧
        bstk s dstStk = [] ∧ bstk s .boolAux1 = [] ∧ bstk s .boolAux2 = [])
      (fun s s' =>
        bstk s' dstStk = shortlexDecode (bstk s idxStk).length ∧
        (bstk s' dstStk).length ≤ (bstk s idxStk).length ∧
        bstk s' .boolAux1 = [] ∧
        bstk s' .boolAux2 = [] ∧
        (∀ j, j ≠ .inl dstStk → j ≠ .inl .boolAux1 → j ≠ .inl .boolAux2 → s'.stk j = s.stk j) ∧
        ∃ p, s'.var = { s.var with curBool := none, flagParity := p })
      (fun s => 6 + 6 * (bstk s idxStk).length + 8 * ((bstk s idxStk).length + 2) ^ 2) := by
    have hu : Spec (.seq (unaryToBinaryProg .boolAux1 dstStk .boolAux2) (.act (popB dstStk fun r _ => r)))
        (fun s => (∃ m, bstk s .boolAux1 = List.replicate m true ∧ 1 ≤ m) ∧
          bstk s dstStk = [] ∧ bstk s .boolAux2 = [])
        (fun s s' =>
          bstk s' .boolAux1 = [] ∧
          bstk s' .boolAux2 = [] ∧
          bstk s' dstStk = shortlexDecode ((bstk s .boolAux1).length - 1) ∧
          (∀ j, j ≠ .inl .boolAux1 → j ≠ .inl dstStk → j ≠ .inl .boolAux2 → s'.stk j = s.stk j) ∧
          ∃ p, s'.var = { s.var with curBool := none, flagParity := p })
        (fun s => 1 + 8 * ((bstk s .boolAux1).length + 1) ^ 2) := by
      have hut : Spec (unaryToBinaryProg .boolAux1 dstStk .boolAux2)
          (fun s => (∃ m, bstk s .boolAux1 = List.replicate m true ∧ 1 ≤ m) ∧
            bstk s dstStk = [] ∧ bstk s .boolAux2 = [])
          (fun s s' =>
            bstk s .boolAux1 = List.replicate (bstk s .boolAux1).length true ∧
            1 ≤ (bstk s .boolAux1).length ∧
            bstk s dstStk = [] ∧
            bstk s' .boolAux1 = [] ∧
            bstk s' .boolAux2 = [] ∧
            bstk s' dstStk = (toBitsLSB (bstk s .boolAux1).length).reverse ++ bstk s dstStk ∧
            (∀ j, j ≠ .inl .boolAux1 → j ≠ .inl dstStk → j ≠ .inl .boolAux2 → s'.stk j = s.stk j) ∧
            ∃ p, s'.var = { s.var with curBool := none, flagParity := p })
          (fun s => 8 * ((bstk s .boolAux1).length + 1) ^ 2) :=
        Spec.weaken (unaryToBinary_spec_full .boolAux1 dstStk .boolAux2 h4.symm (by decide) h5)
          (fun _ ⟨⟨m, hm, _⟩, _, hba2⟩ => ⟨⟨m, hm⟩, hba2⟩)
          (fun s s' ⟨⟨m, hm, hm1⟩, hdst, _⟩ ⟨hba1', hba2', hdst', hother', p, hvar'⟩ =>
            ⟨by rw [hm, List.length_replicate], by simp only [hm, List.length_replicate]; exact hm1,
              hdst, hba1', hba2', hdst', hother', p, hvar'⟩)
          (fun _ _ => le_rfl)
      refine Spec.weaken
        (Spec.seq hut (Spec.act (popB dstStk fun r _ => r)) (fun _ _ _ _ => trivial)
          (totalTime := fun s => 1 + 8 * ((bstk s .boolAux1).length + 1) ^ 2)
          (fun _ _ _ _ => by omega))
        (fun _ hs => hs)
        (fun s s₂ _ ⟨s₁, ⟨hm, hm1, hdst₀, hba1', hba2', hdst', hother', p, hvar'⟩, hs₂⟩ => by
          subst hs₂
          have hlen1 : (bstk s .boolAux1).length = (bstk s .boolAux1).length - 1 + 1 := by omega
          have hdst₁ : bstk s₁ dstStk = true :: shortlexDecode ((bstk s .boolAux1).length - 1) := by
            rw [hdst', hdst₀, List.append_nil]
            conv_lhs => rw [hlen1]
            exact toBitsLSB_reverse_succ _
          refine ⟨?_, ?_, ?_, fun j hj1 hj2 hj3 => ?_, ⟨p, ?_⟩⟩
          · dsimp [bstk, Act.eval, popB]; rw [Function.update_of_ne h4s.symm]; exact hba1'
          · dsimp [bstk, Act.eval, popB]; rw [Function.update_of_ne h5s.symm]; exact hba2'
          · dsimp [bstk, Act.eval, popB]; rw [Function.update_self]; change (bstk s₁ dstStk).tail = _; rw [hdst₁]; rfl
          · dsimp [Act.eval, popB]; rw [Function.update_of_ne hj2, hother' j hj1 hj2 hj3]
          · exact hvar')
        (fun _ _ => le_rfl)
    have hpu : Spec (.seq (.act (pushB .boolAux1 fun _ => true))
          (.seq (unaryToBinaryProg .boolAux1 dstStk .boolAux2) (.act (popB dstStk fun r _ => r))))
        (fun s => (∃ k, bstk s .boolAux1 = List.replicate k true) ∧
          bstk s dstStk = [] ∧ bstk s .boolAux2 = [])
        (fun s s' =>
          bstk s' .boolAux1 = [] ∧
          bstk s' .boolAux2 = [] ∧
          bstk s' dstStk = shortlexDecode (bstk s .boolAux1).length ∧
          (∀ j, j ≠ .inl .boolAux1 → j ≠ .inl dstStk → j ≠ .inl .boolAux2 → s'.stk j = s.stk j) ∧
          ∃ p, s'.var = { s.var with curBool := none, flagParity := p })
        (fun s => 2 + 8 * ((bstk s .boolAux1).length + 2) ^ 2) := by
      have hp : Spec (.act (pushB .boolAux1 fun _ => true))
          (fun s => (∃ k, bstk s .boolAux1 = List.replicate k true) ∧
            bstk s dstStk = [] ∧ bstk s .boolAux2 = [])
          (fun s s' => (∃ k, bstk s .boolAux1 = List.replicate k true) ∧
            bstk s dstStk = [] ∧ bstk s .boolAux2 = [] ∧
            s' = (pushB .boolAux1 fun _ => true).eval s)
          (fun _ => 1) :=
        Spec.weaken (Spec.act _) (fun _ _ => trivial) (fun _ _ h hs' => ⟨h.1, h.2.1, h.2.2, hs'⟩)
          (fun _ _ => le_rfl)
      refine Spec.weaken
        (Spec.seq hp hu
          (fun s s₁ _ ⟨⟨k, hk⟩, hdst₀, hba2₀, hs₁⟩ => by
            subst hs₁
            refine ⟨⟨k + 1, ?_, by omega⟩, ?_, ?_⟩
            · dsimp [bstk, Act.eval, pushB]; rw [Function.update_self]; dsimp [bstk] at hk; rw [hk, List.replicate_succ]
            · dsimp [bstk, Act.eval, pushB]; rw [Function.update_of_ne h4s]; exact hdst₀
            · dsimp [bstk, Act.eval, pushB]; rw [Function.update_of_ne (by decide)]; exact hba2₀)
          (totalTime := fun s => 2 + 8 * ((bstk s .boolAux1).length + 2) ^ 2)
          (fun s s₁ _ ⟨_, _, _, hs₁⟩ => by
            subst hs₁
            have hlen1 : (bstk ((pushB .boolAux1 fun _ => true).eval s) .boolAux1).length =
                (bstk s .boolAux1).length + 1 := by
              dsimp [bstk, Act.eval, pushB]; rw [Function.update_self, List.length_cons]
            rw [hlen1, Nat.add_assoc]; omega))
        (fun _ hs => hs)
        (fun s s₂ _ ⟨s₁, ⟨_, _, _, hs₁⟩, hba1₂, hba2₂, hdst₂, hother₂, p, hvar₂⟩ => by
          subst hs₁
          have hlen1 : (bstk ((pushB .boolAux1 fun _ => true).eval s) .boolAux1).length - 1 =
              (bstk s .boolAux1).length := by
            dsimp [bstk, Act.eval, pushB]; rw [Function.update_self, List.length_cons]; omega
          rw [hlen1] at hdst₂
          refine ⟨hba1₂, hba2₂, hdst₂, fun j hj1 hj2 hj3 => ?_, ⟨p, hvar₂⟩⟩
          rw [hother₂ j hj1 hj2 hj3]
          dsimp [Act.eval, pushB]
          exact Function.update_of_ne hj1 _ _)
        (fun _ _ => le_rfl)
    have hc : Spec (copyB idxStk .boolAux1 .boolAux2)
        (fun s => (∃ k, bstk s idxStk = List.replicate k true) ∧
          bstk s dstStk = [] ∧ bstk s .boolAux1 = [] ∧ bstk s .boolAux2 = [])
        (fun s s' =>
          (∃ k, bstk s idxStk = List.replicate k true) ∧
          bstk s dstStk = [] ∧ bstk s .boolAux1 = [] ∧ bstk s .boolAux2 = [] ∧
          bstk s' idxStk = bstk s idxStk ∧
          bstk s' .boolAux1 = bstk s idxStk ++ bstk s .boolAux1 ∧
          bstk s' .boolAux2 = [] ∧
          (∀ j, j ≠ .inl idxStk → j ≠ .inl .boolAux1 → j ≠ .inl .boolAux2 → s'.stk j = s.stk j) ∧
          s'.var = { s.var with curBool := none })
        (fun s => 4 + 6 * (bstk s idxStk).length) :=
      Spec.weaken (copyB_spec idxStk .boolAux1 .boolAux2 h2 h3 (by decide))
        (fun _ h => h.2.2.2) (fun _ _ h hpost => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, hpost⟩)
        (fun _ _ => le_rfl)
    refine Spec.weaken
      (Spec.seq hc hpu
        (fun s s₁ _ ⟨⟨k, hk⟩, hdst₀, hba1₀, _, _, hba1₁, hba2₁, hother₁, _⟩ =>
          ⟨⟨k, by rw [hba1₁, hba1₀, List.append_nil, hk]⟩,
           by change s₁.stk (.inl dstStk) = []; rw [hother₁ (.inl dstStk) h1s.symm h4s h5s]; exact hdst₀,
           hba2₁⟩)
        (totalTime := fun s => 6 + 6 * (bstk s idxStk).length + 8 * ((bstk s idxStk).length + 2) ^ 2)
        (fun s s₁ _ ⟨_, _, hba1₀, _, _, hba1₁, _, _, _⟩ => by
          rw [hba1₁, hba1₀, List.append_nil]; omega))
      (fun _ hs => hs)
      (fun s s₂ _ ⟨s₁, ⟨_, _, hba1₀, _, hidx₁, hba1₁, hba2₁, hother₁, hvar₁⟩,
          hba1₂, hba2₂, hdst₂, hother₂, p, hvar₂⟩ => by
        have hba1₁' : bstk s₁ .boolAux1 = bstk s idxStk := by
          rw [hba1₁, hba1₀, List.append_nil]
        rw [hba1₁'] at hdst₂
        refine ⟨hdst₂, ?_, hba1₂, hba2₂, fun j hj1 hj2 hj3 => ?_, ⟨p, ?_⟩⟩
        · rw [hdst₂]; exact shortlexDecode_length_le _
        · by_cases hji : j = .inl idxStk
          · subst hji; rw [hother₂ (.inl idxStk) h2s h1s h3s]; exact hidx₁
          · exact (hother₂ j hj2 hj1 hj3).trans (hother₁ j hji hj2 hj3)
        · rw [hvar₂, hvar₁])
      (fun _ _ => le_rfl)
  by_cases hrev : revOut = true
  · subst hrev
    change Spec (.seq base (reverseB dstStk .boolAux1 .boolAux2)) _ _ _
    have hrevSpec := reverseB_spec dstStk .boolAux1 .boolAux2 h4 h5 (by decide)
    refine Spec.weaken
      (Spec.seq hbase hrevSpec
        (fun _ _ _ ⟨_, _, hba1, hba2, _, _⟩ => ⟨hba1, hba2⟩)
        (totalTime := fun s => 16 * ((bstk s idxStk).length + 2) ^ 2)
        (fun s s₁ _ ⟨_, hlen₁, _, _, _, _⟩ => by
          have hsq : 12 + 15 * (bstk s idxStk).length + 8 * ((bstk s idxStk).length + 2) ^ 2 ≤
              16 * ((bstk s idxStk).length + 2) ^ 2 := by
            nlinarith [Nat.zero_le (bstk s idxStk).length]
          omega))
      (fun _ hs => hs)
      (fun s s₂ _ ⟨s₁, ⟨hdst₁, hlen₁, _, _, hother₁, p, hvar₁⟩,
          hdst₂, hba1₂, hba2₂, hother₂, hvar₂⟩ => by
        simp only [↓reduceIte]
        refine ⟨?_, ?_, hba1₂, hba2₂, fun j hj1 hj2 hj3 => ?_, ⟨p, ?_⟩⟩
        · rw [hdst₂, hdst₁]
        · rw [hdst₂, List.length_reverse]; exact hlen₁
        · exact (hother₂ j hj1 hj2 hj3).trans (hother₁ j hj1 hj2 hj3)
        · rw [hvar₂, hvar₁])
      (fun _ _ => le_rfl)
  · have hrf : revOut = false := by cases revOut <;> simp_all
    subst hrf
    change Spec base _ _ _
    refine Spec.weaken hbase (fun _ hs => hs)
      (fun s s' _ ⟨hdst', hlen', hba1', hba2', hother', p, hvar'⟩ => by
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact ⟨hdst', hlen', hba1', hba2', hother', ⟨p, hvar'⟩⟩)
      (fun s _ => by nlinarith [Nat.zero_le (bstk s idxStk).length])

private theorem step_eqBoolStk_eval (a b aux1 aux2 : BoolStk)
    (hab : a ≠ b) (ha1 : a ≠ aux1) (ha2 : a ≠ aux2)
    (hb1 : b ≠ aux1) (hb2 : b ≠ aux2) (h12 : aux1 ≠ aux2)
    (s : EpState) (x y : Bool) (hx : s.var.curBool = some x) (hy : s.var.curBool2 = some y) :
    ((Act.seq (popB a fun r _ => r)
      (.seq (pushB aux1 fun r => r.curBool.getD false)
        (.seq (popB b fun r _ => r)
          (.seq (pushB aux2 fun r => r.curBool2.getD false)
            (.seq (peekB a fun r z => { r with curBool := z })
              (peekB b fun r z => { r with curBool2 := z })))))).eval s) =
      ⟨{ s.var with curBool := (bstk s a).tail.head?, curBool2 := (bstk s b).tail.head? },
        Function.update
          (Function.update
            (Function.update
              (Function.update s.stk (.inl a) (bstk s a).tail)
              (.inl aux1) (x :: bstk s aux1))
            (.inl b) (bstk s b).tail)
          (.inl aux2) (y :: bstk s aux2)⟩ := by
  have habs : (Sum.inl a : StkId) ≠ .inl b := fun h => hab (Sum.inl.inj h)
  have ha1s : (Sum.inl a : StkId) ≠ .inl aux1 := fun h => ha1 (Sum.inl.inj h)
  have ha2s : (Sum.inl a : StkId) ≠ .inl aux2 := fun h => ha2 (Sum.inl.inj h)
  have hb1s : (Sum.inl b : StkId) ≠ .inl aux1 := fun h => hb1 (Sum.inl.inj h)
  have hb2s : (Sum.inl b : StkId) ≠ .inl aux2 := fun h => hb2 (Sum.inl.inj h)
  have h12s : (Sum.inl aux1 : StkId) ≠ .inl aux2 := fun h => h12 (Sum.inl.inj h)
  dsimp only [Act.eval, popB, pushB, peekB, bstk]
  rw [hx, hy]
  dsimp only [Option.getD]
  rw [Function.update_of_ne ha1s.symm,
    Function.update_of_ne hb1s, Function.update_of_ne habs.symm,
    Function.update_of_ne hb2s.symm, Function.update_of_ne h12s.symm, Function.update_of_ne ha2s.symm,
    Function.update_of_ne ha2s, Function.update_of_ne habs, Function.update_of_ne ha1s, Function.update_self,
    Function.update_of_ne hb2s, Function.update_self]

private def eqBoolStkProg_spec (a b aux1 aux2 : BoolStk)
    (hab : a ≠ b) (ha1 : a ≠ aux1) (ha2 : a ≠ aux2)
    (hb1 : b ≠ aux1) (hb2 : b ≠ aux2) (h12 : aux1 ≠ aux2) :
    Spec (eqBoolStkProg a b aux1 aux2)
      (fun s => bstk s aux1 = [] ∧ bstk s aux2 = [])
      (fun s s' =>
        bstk s' aux1 = [] ∧
        bstk s' aux2 = [] ∧
        (∀ j, j ≠ .inl aux1 → j ≠ .inl aux2 → s'.stk j = s.stk j) ∧
        ∃ cb2, s'.var =
          { s.var with curBool := none, curBool2 := cb2, flagEq := decide (bstk s a = bstk s b) })
      (fun s => 8 + 8 * (bstk s a).length) := by
  have habs : (Sum.inl a : StkId) ≠ .inl b := fun h => hab (Sum.inl.inj h)
  have ha1s : (Sum.inl a : StkId) ≠ .inl aux1 := fun h => ha1 (Sum.inl.inj h)
  have ha2s : (Sum.inl a : StkId) ≠ .inl aux2 := fun h => ha2 (Sum.inl.inj h)
  have hb1s : (Sum.inl b : StkId) ≠ .inl aux1 := fun h => hb1 (Sum.inl.inj h)
  have hb2s : (Sum.inl b : StkId) ≠ .inl aux2 := fun h => hb2 (Sum.inl.inj h)
  have h12s : (Sum.inl aux1 : StkId) ≠ .inl aux2 := fun h => h12 (Sum.inl.inj h)
  let cond : Reg → Bool := fun r => r.curBool.isSome && r.curBool2.isSome && (r.curBool == r.curBool2)
  let bodyAct : EpAct :=
    .seq (popB a fun r _ => r)
      (.seq (pushB aux1 fun r => r.curBool.getD false)
        (.seq (popB b fun r _ => r)
          (.seq (pushB aux2 fun r => r.curBool2.getD false)
            (.seq (peekB a fun r z => { r with curBool := z })
              (peekB b fun r z => { r with curBool2 := z })))))
  let loopInv : EpState → Prop := fun s =>
    s.var.curBool = (bstk s a).head? ∧
    s.var.curBool2 = (bstk s b).head? ∧
    bstk s aux1 = bstk s aux2
  let postLoop : EpState → EpState → Prop := fun s s' =>
    bstk s' aux1 = bstk s' aux2 ∧
    (bstk s' aux1).reverse ++ bstk s' a = (bstk s aux1).reverse ++ bstk s a ∧
    (bstk s' aux2).reverse ++ bstk s' b = (bstk s aux2).reverse ++ bstk s b ∧
    (bstk s' aux1).length ≤ (bstk s aux1).length + (bstk s a).length ∧
    (s'.var.curBool.isNone && s'.var.curBool2.isNone) =
      decide ((bstk s aux1).reverse ++ bstk s a = (bstk s aux2).reverse ++ bstk s b) ∧
    (∀ j, j ≠ .inl a → j ≠ .inl b → j ≠ .inl aux1 → j ≠ .inl aux2 → s'.stk j = s.stk j) ∧
    ∃ cb cb2, s'.var = { s.var with curBool := cb, curBool2 := cb2 }
  have hLoop : Spec (.while cond (.act bodyAct)) loopInv postLoop
      (fun s => 1 + 2 * (bstk s a).length) := by
    refine computableWhile loopInv (fun s => (bstk s a).length)
      (fun s s' => s' = bodyAct.eval s) postLoop
      (fun _ => 1) (fun s => 1 + 2 * (bstk s a).length)
      (Spec.weaken (Spec.act _) (fun _ _ => trivial) (fun _ _ _ h => h) (fun _ _ => le_rfl))
      ?_ ?_
    · intro s s' ⟨hcb, hcb2, haux⟩ hc heq
      subst heq
      simp only [cond, Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨⟨hc1, hc2⟩, hc3⟩ := hc
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hc1
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hc2
      have hxy : x = y := by
        rw [hx, hy] at hc3
        exact Option.some.inj hc3
      subst hxy
      have hne_a : bstk s a ≠ [] := by
        intro hemp; rw [hemp] at hcb; rw [hcb] at hx; simp at hx
      have hne_b : bstk s b ≠ [] := by
        intro hemp; rw [hemp] at hcb2; rw [hcb2] at hy; simp at hy
      have ha_cons : bstk s a = x :: (bstk s a).tail := by
        cases h : bstk s a with
        | nil => contradiction
        | cons hd tl => rw [h] at hcb; rw [hcb] at hx; cases Option.some.inj hx; rfl
      have hb_cons : bstk s b = x :: (bstk s b).tail := by
        cases h : bstk s b with
        | nil => contradiction
        | cons hd tl => rw [h] at hcb2; rw [hcb2] at hy; cases Option.some.inj hy; rfl
      have heval := step_eqBoolStk_eval a b aux1 aux2 hab ha1 ha2 hb1 hb2 h12 s x x hx hy
      change bodyAct.eval s = _ at heval
      rw [heval]
      let s_next : EpState :=
        ⟨{ s.var with curBool := (bstk s a).tail.head?, curBool2 := (bstk s b).tail.head? },
          Function.update
            (Function.update
              (Function.update
                (Function.update s.stk (.inl a) (bstk s a).tail)
                (.inl aux1) (x :: bstk s aux1))
              (.inl b) (bstk s b).tail)
            (.inl aux2) (x :: bstk s aux2)⟩
      have ha' : bstk s_next a = (bstk s a).tail := by
        dsimp [s_next, bstk]
        rw [Function.update_of_ne ha2s, Function.update_of_ne habs,
          Function.update_of_ne ha1s, Function.update_self]
      have hb' : bstk s_next b = (bstk s b).tail := by
        dsimp [s_next, bstk]
        rw [Function.update_of_ne hb2s, Function.update_self]
      have haux1' : bstk s_next aux1 = x :: bstk s aux1 := by
        dsimp [s_next, bstk]
        rw [Function.update_of_ne h12s, Function.update_of_ne hb1s.symm, Function.update_self]
      have haux2' : bstk s_next aux2 = x :: bstk s aux2 := by
        dsimp [s_next, bstk]; rw [Function.update_self]
      have hlen_lt : (bstk s_next a).length + 1 = (bstk s a).length := by
        rw [ha', ha_cons]; simp
      have htime : 1 + 1 + (1 + 2 * (bstk s_next a).length) ≤ 1 + 2 * (bstk s a).length := by
        rw [← hlen_lt]; omega
      refine ⟨⟨?_, ?_, ?_⟩, Nat.lt_of_succ_le hlen_lt.le, ?_, htime⟩
      · rw [ha']
      · rw [hb']
      · rw [haux1', haux2', haux]
      · intro s'' ⟨haux'', ha'', hb'', hlen'', heq'', hother'', cb, cb2, hvar''⟩
        have hlen_sub : (bstk s_next aux1).length + (bstk s_next a).length ≤
            (bstk s aux1).length + (bstk s a).length := by
          rw [haux1', List.length_cons, ← hlen_lt]; omega
        have hcat_a : (bstk s_next aux1).reverse ++ bstk s_next a =
            (bstk s aux1).reverse ++ bstk s a := by
          rw [haux1', ha', List.reverse_cons, List.append_assoc, List.singleton_append, ← ha_cons]
        have hcat_b : (bstk s_next aux2).reverse ++ bstk s_next b =
            (bstk s aux2).reverse ++ bstk s b := by
          rw [haux2', hb', List.reverse_cons, List.append_assoc, List.singleton_append, ← hb_cons]
        refine ⟨haux'', ?_, ?_, le_trans hlen'' hlen_sub, ?_, fun j hj1 hj2 hj3 hj4 => ?_, ⟨cb, cb2, ?_⟩⟩
        · rw [ha'', hcat_a]
        · rw [hb'', hcat_b]
        · rw [heq'', hcat_a, hcat_b]
        · exact (hother'' j hj1 hj2 hj3 hj4).trans
            ((Function.update_of_ne hj4 _ _).trans
              ((Function.update_of_ne hj2 _ _).trans
                ((Function.update_of_ne hj3 _ _).trans (Function.update_of_ne hj1 _ _))))
        · rw [hvar'']
    · intro s ⟨hcb, hcb2, haux⟩ hc
      have heq_dec : (s.var.curBool.isNone && s.var.curBool2.isNone) =
          decide ((bstk s aux1).reverse ++ bstk s a = (bstk s aux2).reverse ++ bstk s b) := by
        cases ha_s : bstk s a with
        | nil =>
          cases hb_s : bstk s b with
          | nil => simp [ha_s, hb_s, hcb, hcb2, haux]
          | cons y ys => simp [ha_s, hb_s, hcb, hcb2, haux]
        | cons x xs =>
          cases hb_s : bstk s b with
          | nil => simp [ha_s, hb_s, hcb, hcb2, haux]
          | cons y ys =>
            have hneq : x ≠ y := by
              intro hxy
              subst hxy
              have : cond s.var = true := by simp [cond, hcb, hcb2, ha_s, hb_s]
              rw [hc] at this; cases this
            simp only [ha_s, hb_s] at hcb hcb2
            simp [hcb, hcb2, haux, hneq]
      refine ⟨⟨haux, rfl, rfl, by omega, heq_dec, fun _ _ _ _ _ => rfl,
        ⟨s.var.curBool, s.var.curBool2, rfl⟩⟩, by omega⟩
  have hRest : Spec (.seq (.act (.load fun r => { r with flagEq := r.curBool.isNone && r.curBool2.isNone }))
        (.seq (moveRevB aux1 a) (moveRevB aux2 b)))
      (fun _ => True)
      (fun s s' =>
        bstk s' aux1 = [] ∧
        bstk s' aux2 = [] ∧
        bstk s' a = (bstk s aux1).reverse ++ bstk s a ∧
        bstk s' b = (bstk s aux2).reverse ++ bstk s b ∧
        (∀ j, j ≠ .inl a → j ≠ .inl b → j ≠ .inl aux1 → j ≠ .inl aux2 → s'.stk j = s.stk j) ∧
        s'.var = { s.var with curBool := none, flagEq := s.var.curBool.isNone && s.var.curBool2.isNone })
      (fun s => 5 + 3 * (bstk s aux1).length + 3 * (bstk s aux2).length) := by
    have hm12 : Spec (.seq (moveRevB aux1 a) (moveRevB aux2 b))
        (fun _ => True)
        (fun s s' =>
          bstk s' aux1 = [] ∧
          bstk s' aux2 = [] ∧
          bstk s' a = (bstk s aux1).reverse ++ bstk s a ∧
          bstk s' b = (bstk s aux2).reverse ++ bstk s b ∧
          (∀ j, j ≠ .inl a → j ≠ .inl b → j ≠ .inl aux1 → j ≠ .inl aux2 → s'.stk j = s.stk j) ∧
          s'.var = { s.var with curBool := none })
        (fun s => 4 + 3 * (bstk s aux1).length + 3 * (bstk s aux2).length) := by
      refine Spec.weaken
        (Spec.seq (moveRevB_spec aux1 a ha1.symm) (moveRevB_spec aux2 b hb2.symm)
          (fun _ _ _ _ => trivial)
          (totalTime := fun s => 4 + 3 * (bstk s aux1).length + 3 * (bstk s aux2).length)
          (fun s s₁ _ ⟨_, _, hother₁, _⟩ => by
            have haux2₁ : bstk s₁ aux2 = bstk s aux2 := by
              change s₁.stk (.inl aux2) = s.stk (.inl aux2)
              exact hother₁ (.inl aux2) h12s.symm ha2s.symm
            rw [haux2₁]; omega))
        (fun _ hs => hs)
        (fun s s₂ _ ⟨s₁, ⟨haux1₁, ha₁, hother₁, hvar₁⟩, haux2₂, hb₂, hother₂, hvar₂⟩ => by
          have haux1₂ : bstk s₂ aux1 = [] := by
            calc bstk s₂ aux1 = bstk s₁ aux1 := hother₂ (.inl aux1) h12s hb1s.symm
              _ = [] := haux1₁
          have ha₂ : bstk s₂ a = (bstk s aux1).reverse ++ bstk s a := by
            calc bstk s₂ a = bstk s₁ a := hother₂ (.inl a) ha2s habs
              _ = (bstk s aux1).reverse ++ bstk s a := ha₁
          have haux2₁ : bstk s₁ aux2 = bstk s aux2 := hother₁ (.inl aux2) h12s.symm ha2s.symm
          have hb₁ : bstk s₁ b = bstk s b := hother₁ (.inl b) hb1s habs.symm
          refine ⟨haux1₂, haux2₂, ha₂, ?_, fun j hj1 hj2 hj3 hj4 => ?_, ?_⟩
          · rw [hb₂, haux2₁, hb₁]
          · exact (hother₂ j hj4 hj2).trans (hother₁ j hj3 hj1)
          · rw [hvar₂, hvar₁])
        (fun _ _ => le_rfl)
    have hLoad : Spec (.act (.load fun r : Reg => { r with flagEq := r.curBool.isNone && r.curBool2.isNone }))
        (fun _ => True)
        (fun s s' => s' = (Act.load fun r : Reg => { r with flagEq := r.curBool.isNone && r.curBool2.isNone }).eval s)
        (fun _ => 1) :=
      Spec.weaken (Spec.act (K := StkId) (Γ := StkAlpha) _) (fun _ _ => trivial) (fun _ _ _ h => h) (fun _ _ => le_rfl)
    refine Spec.weaken
      (Spec.seq hLoad hm12 (fun _ _ _ _ => trivial)
        (totalTime := fun s => 5 + 3 * (bstk s aux1).length + 3 * (bstk s aux2).length)
        (fun s s₁ _ hs₁ => by subst hs₁; dsimp [bstk, Act.eval]; omega))
      (fun _ hs => hs)
      (fun s s₂ _ ⟨s₁, hs₁, haux1, haux2, ha, hb, hother, hvar⟩ => by
        subst hs₁
        exact ⟨haux1, haux2, ha, hb, hother, hvar⟩)
      (fun _ _ => le_rfl)
  have hLoopRest := Spec.seq hLoop hRest (fun _ _ _ _ => trivial)
    (totalTime := fun s => 6 + 6 * (bstk s aux1).length + 8 * (bstk s a).length)
    (fun s s₁ ⟨_, _, haux⟩ ⟨haux', _, _, hlen', _, _, _, _⟩ => by
      have haux2' : (bstk s₁ aux2).length = (bstk s₁ aux1).length := by rw [haux']
      rw [haux2']
      omega)
  have hInit : Spec (.act (.seq (peekB a fun r x => { r with curBool := x })
        (.seq (peekB b fun r x => { r with curBool2 := x })
          (.load fun r => { r with flagEq := true }))))
      (fun s => bstk s aux1 = [] ∧ bstk s aux2 = [])
      (fun s s' => s' = (Act.seq (peekB a fun r x => { r with curBool := x })
        (.seq (peekB b fun r x => { r with curBool2 := x })
          (.load fun r => { r with flagEq := true }))).eval s)
      (fun _ => 1) :=
    Spec.weaken (Spec.act _) (fun _ _ => trivial) (fun _ _ _ h => h) (fun _ _ => le_rfl)
  refine Spec.weaken
    (Spec.seq hInit hLoopRest
      (fun s s₁ ⟨haux1, haux2⟩ hs₁ => by
        subst hs₁
        refine ⟨rfl, rfl, ?_⟩
        change bstk s aux1 = bstk s aux2
        rw [haux1, haux2])
      (totalTime := fun s => 7 + 6 * (bstk s aux1).length + 8 * (bstk s a).length)
      (fun s s₁ _ hs₁ => by
        subst hs₁
        dsimp [bstk, Act.eval, peekB]
        omega))
    (fun _ hs => hs)
    (fun s s₃ ⟨haux1₀, haux2₀⟩ ⟨s₁, hs₁, s₂, ⟨_, ha₂, hb₂, _, heq₂, hother₂, cb₂, cb2₂, hvar₂⟩,
        haux1₃, haux2₃, ha₃, hb₃, hother₃, hvar₃⟩ => by
      subst hs₁
      simp only [Act.eval, peekB, bstk] at ha₂ hb₂ heq₂ hother₂ hvar₂
      dsimp [bstk] at haux1₀ haux2₀ ha₃ hb₃
      have hcat_eq : decide ((s.stk (.inl aux1)).reverse ++ s.stk (.inl a) =
            (s.stk (.inl aux2)).reverse ++ s.stk (.inl b)) =
          decide (bstk s a = bstk s b) := by
        rw [haux1₀, haux2₀]; rfl
      have hfeq : (s₂.var.curBool.isNone && s₂.var.curBool2.isNone) = decide (bstk s a = bstk s b) := by
        rw [heq₂, hcat_eq]
      refine ⟨haux1₃, haux2₃, fun j hj3 hj4 => ?_, ⟨cb2₂, ?_⟩⟩
      · by_cases hja : j = .inl a
        · subst hja; rw [ha₃, ha₂, haux1₀]; simp
        · by_cases hjb : j = .inl b
          · subst hjb; rw [hb₃, hb₂, haux2₀]; simp
          · rw [hother₃ j hja hjb hj3 hj4, hother₂ j hja hjb hj3 hj4]
      · rw [hvar₃, hfeq, hvar₂])
    (fun s ⟨haux1₀, _⟩ => by simp [haux1₀])

private def getLastOr (b : Bool) : List Bool → Bool
  | [] => b
  | x :: xs => (x :: xs).getLast (List.cons_ne_nil _ _)

private theorem getLastOr_cons (a b : Bool) (l : List Bool) :
    getLastOr a (b :: l) = getLastOr b l := by
  cases l <;> rfl

private theorem getLast?_eq_some_getLastOr (b : Bool) (l : List Bool) :
    (b :: l).getLast? = some (getLastOr b l) := by
  induction l generalizing b with
  | nil => rfl
  | cons x xs ih =>
    change (x :: xs).getLast? = some (getLastOr b (x :: xs))
    rw [ih x, getLastOr_cons]

private theorem isRedBool_cons (b : Bool) (l : List Bool) :
    isRedBool (b :: l) = (b == getLastOr b l) := by
  simp [isRedBool, getLast?_eq_some_getLastOr]

private noncomputable def strictPrefixRedProg_spec (targetRed : Bool) :
    Spec (strictPrefixRedProg targetRed)
      (fun s => bstk s .boolAux1 = [])
      (fun s s' =>
        bstk s' .w1 = bstk s .w1 ∧
        bstk s' .w2 = [] ∧
        bstk s' .boolAux1 = [] ∧
        (∀ j, j ≠ .inl .w1 → j ≠ .inl .w2 → j ≠ .inl .boolAux1 → s'.stk j = s.stk j) ∧
        ∃ cb2 fb lb, s'.var =
          { s.var with
            curBool := none, curBool2 := cb2, firstBit := fb, lastBit := lb,
            flagOk := s.var.flagOk &&
              match strictPrefixTail (bstk s .w1) (bstk s .w2) with
              | none => true
              | some d => isRedBool d == targetRed })
      (fun s => 10 + 5 * (bstk s .w1).length + 2 * (bstk s .w2).length) := by
  let cond1 : Reg → Bool := fun r => r.curBool.isSome && r.curBool2.isSome && (r.curBool == r.curBool2)
  let body1 : EpAct :=
    .seq (popB .w1 fun r _ => r)
      (.seq (pushB .boolAux1 fun r => r.curBool.getD false)
        (.seq (popB .w2 fun r _ => r)
          (.seq (peekB .w1 fun r x => { r with curBool := x })
            (peekB .w2 fun r x => { r with curBool2 := x }))))
  let inv1 : EpState → Prop := fun s =>
    s.var.curBool = (bstk s .w1).head? ∧ s.var.curBool2 = (bstk s .w2).head?
  let post1 : EpState → EpState → Prop := fun s s' =>
    (bstk s' .boolAux1).reverse ++ bstk s' .w1 = (bstk s .boolAux1).reverse ++ bstk s .w1 ∧
    (bstk s' .boolAux1).reverse ++ bstk s' .w2 = (bstk s .boolAux1).reverse ++ bstk s .w2 ∧
    s'.var.curBool = (bstk s' .w1).head? ∧
    s'.var.curBool2 = (bstk s' .w2).head? ∧
    cond1 s'.var = false ∧
    (bstk s' .boolAux1).length ≤ (bstk s .boolAux1).length + (bstk s .w1).length ∧
    (bstk s' .w2).length ≤ (bstk s .w2).length ∧
    (∀ j, j ≠ .inl .w1 → j ≠ .inl .w2 → j ≠ .inl .boolAux1 → s'.stk j = s.stk j) ∧
    ∃ cb cb2, s'.var = { s.var with curBool := cb, curBool2 := cb2 }
  have hLoop1 : Spec (.while cond1 (.act body1)) inv1 post1
      (fun s => 1 + 2 * (bstk s .w1).length) := by
    refine computableWhile inv1 (fun s => (bstk s .w1).length)
      (fun s s' => s' = body1.eval s) post1
      (fun _ => 1) (fun s => 1 + 2 * (bstk s .w1).length)
      (Spec.weaken (Spec.act _) (fun _ _ => trivial) (fun _ _ _ h => h) (fun _ _ => le_rfl))
      ?_ ?_
    · intro s s' ⟨hcb, hcb2⟩ hc heq
      subst heq
      simp only [cond1, Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨⟨hc1, hc2⟩, hc3⟩ := hc
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hc1
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hc2
      have hxy : x = y := by
        rw [hx, hy] at hc3
        exact Option.some.inj hc3
      subst hxy
      have hw1_cons : bstk s .w1 = x :: (bstk s .w1).tail := by
        cases h : bstk s .w1 with
        | nil => rw [h] at hcb; rw [hcb] at hx; simp at hx
        | cons hd tl => rw [h] at hcb; rw [hcb] at hx; cases Option.some.inj hx; rfl
      have hw2_cons : bstk s .w2 = x :: (bstk s .w2).tail := by
        cases h : bstk s .w2 with
        | nil => rw [h] at hcb2; rw [hcb2] at hy; simp at hy
        | cons hd tl => rw [h] at hcb2; rw [hcb2] at hy; cases Option.some.inj hy; rfl
      have heval : body1.eval s =
          ⟨{ s.var with curBool := (bstk s .w1).tail.head?, curBool2 := (bstk s .w2).tail.head? },
            Function.update
              (Function.update
                (Function.update s.stk (.inl .w1) (bstk s .w1).tail)
                (.inl .boolAux1) (x :: bstk s .boolAux1))
              (.inl .w2) (bstk s .w2).tail⟩ := by
        simp [body1, Act.eval, popB, pushB, peekB, hx, bstk]
      rw [heval]
      let s_next : EpState :=
        ⟨{ s.var with curBool := (bstk s .w1).tail.head?, curBool2 := (bstk s .w2).tail.head? },
          Function.update
            (Function.update
              (Function.update s.stk (.inl .w1) (bstk s .w1).tail)
              (.inl .boolAux1) (x :: bstk s .boolAux1))
            (.inl .w2) (bstk s .w2).tail⟩
      have hw1' : bstk s_next .w1 = (bstk s .w1).tail := by
        dsimp [s_next, bstk]
        rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide), Function.update_self]
      have hw2' : bstk s_next .w2 = (bstk s .w2).tail := by
        dsimp [s_next, bstk]; rw [Function.update_self]
      have hba1' : bstk s_next .boolAux1 = x :: bstk s .boolAux1 := by
        dsimp [s_next, bstk]; rw [Function.update_of_ne (by decide), Function.update_self]
      have hlen1 : (bstk s_next .w1).length + 1 = (bstk s .w1).length := by
        rw [hw1', hw1_cons]; simp
      have hlen2 : (bstk s_next .w2).length + 1 = (bstk s .w2).length := by
        rw [hw2', hw2_cons]; simp
      have htime : 1 + 1 + (1 + 2 * (bstk s_next .w1).length) ≤ 1 + 2 * (bstk s .w1).length := by
        rw [← hlen1]; omega
      refine ⟨⟨by rw [hw1'], by rw [hw2']⟩, Nat.lt_of_succ_le hlen1.le, ?_, htime⟩
      · intro s'' ⟨hw1'', hw2'', hcb'', hcb2'', hcond'', hlen1'', hlen2'', hother'', cb, cb2, hvar''⟩
        have hcat1 : (bstk s_next .boolAux1).reverse ++ bstk s_next .w1 =
            (bstk s .boolAux1).reverse ++ bstk s .w1 := by
          rw [hba1', hw1', List.reverse_cons, List.append_assoc, List.singleton_append, ← hw1_cons]
        have hcat2 : (bstk s_next .boolAux1).reverse ++ bstk s_next .w2 =
            (bstk s .boolAux1).reverse ++ bstk s .w2 := by
          rw [hba1', hw2', List.reverse_cons, List.append_assoc, List.singleton_append, ← hw2_cons]
        have hlen1_sub : (bstk s_next .boolAux1).length + (bstk s_next .w1).length ≤
            (bstk s .boolAux1).length + (bstk s .w1).length := by
          rw [hba1', List.length_cons, ← hlen1]; omega
        refine ⟨?_, ?_, hcb'', hcb2'', hcond'', le_trans hlen1'' hlen1_sub,
          le_trans hlen2'' (Nat.le_of_lt (Nat.lt_of_succ_le hlen2.le)), fun j hj1 hj2 hj3 => ?_, ⟨cb, cb2, ?_⟩⟩
        · rw [hw1'', hcat1]
        · rw [hw2'', hcat2]
        · exact (hother'' j hj1 hj2 hj3).trans
            ((Function.update_of_ne hj2 _ _).trans
              ((Function.update_of_ne hj3 _ _).trans (Function.update_of_ne hj1 _ _)))
        · rw [hvar'']
    · intro s ⟨hcb, hcb2⟩ hc
      exact ⟨⟨rfl, rfl, hcb, hcb2, hc, by omega, le_rfl, fun _ _ _ _ => rfl,
        ⟨s.var.curBool, s.var.curBool2, rfl⟩⟩, by omega⟩
  let loop2Act : EpAct :=
    .seq (.load fun r => { r with lastBit := r.curBool.getD false })
      (popB .w2 fun r x => { r with curBool := x })
  let inv2 : EpState → Prop := fun s => s.var.curBool = none → bstk s .w2 = []
  let μ2 : EpState → ℕ := fun s => (bstk s .w2).length + if s.var.curBool.isSome then 1 else 0
  let post2 : EpState → EpState → Prop := fun s s' =>
    bstk s' .w2 = [] ∧
    s'.var.lastBit = getLastOr s.var.lastBit (s.var.curBool.toList ++ bstk s .w2) ∧
    (∀ j, j ≠ .inl .w2 → s'.stk j = s.stk j) ∧
    s'.var = { s.var with curBool := none, lastBit := s'.var.lastBit }
  have hLoop2 : Spec (.while (fun r => r.curBool.isSome) (.act loop2Act))
      inv2 post2 (fun s => 1 + 2 * μ2 s) := by
    refine computableWhile inv2 μ2 (fun s s' => s' = loop2Act.eval s) post2
      (fun _ => 1) (fun s => 1 + 2 * μ2 s)
      (Spec.weaken (Spec.act _) (fun _ _ => trivial) (fun _ _ _ h => h) (fun _ _ => le_rfl))
      ?_ ?_
    · intro s s' _ hc heq
      subst heq
      have hsome : s.var.curBool.isSome = true := hc
      obtain ⟨c, hc_eq⟩ := Option.isSome_iff_exists.mp hsome
      have heval : loop2Act.eval s =
          ⟨{ s.var with lastBit := c, curBool := (bstk s .w2).head? },
            Function.update s.stk (.inl .w2) (bstk s .w2).tail⟩ := by
        simp [loop2Act, Act.eval, popB, hc_eq, bstk]
      rw [heval]
      let s_next : EpState :=
        ⟨{ s.var with lastBit := c, curBool := (bstk s .w2).head? },
          Function.update s.stk (.inl .w2) (bstk s .w2).tail⟩
      have hμ : μ2 s_next + 1 = μ2 s := by
        dsimp [s_next, μ2, bstk]; rw [Function.update_self, hsome]
        cases hstk : s.stk (.inl .w2) <;> simp
      have htime : 1 + 1 + (1 + 2 * μ2 s_next) ≤ 1 + 2 * μ2 s := by rw [← hμ]; omega
      refine ⟨?_, Nat.lt_of_succ_le hμ.le, ?_, htime⟩
      · intro hhead
        dsimp [s_next, bstk] at hhead ⊢; rw [Function.update_self]
        cases hstk : s.stk (.inl .w2) with
        | nil => rfl
        | cons a as => simp [hstk] at hhead
      · intro s'' ⟨hw2'', hlb'', hother'', hvar''⟩
        have hlast : getLastOr s_next.var.lastBit (s_next.var.curBool.toList ++ bstk s_next .w2) =
            getLastOr s.var.lastBit (s.var.curBool.toList ++ bstk s .w2) := by
          dsimp [s_next, bstk]
          rw [Function.update_self, head?_toList_append_tail, hc_eq]
          simp [getLastOr_cons]
        refine ⟨hw2'', by rw [hlb'', hlast], fun j hj => ?_, ?_⟩
        · exact (hother'' j hj).trans (Function.update_of_ne hj _ _)
        · rw [hvar'']
    · intro s hinv hc
      have hcb : s.var.curBool = none := by cases h : s.var.curBool <;> simp_all
      have hw2 : bstk s .w2 = [] := hinv hcb
      refine ⟨⟨hw2, by simp [hcb, hw2, getLastOr], fun _ _ => rfl, ?_⟩, by omega⟩
      cases hvar : s.var; simp only [hvar] at hcb; subst hcb; rfl
  let thenProg : EpProg :=
    .seq (.act (.seq (popB .w2 fun r x => { r with curBool := x })
            (.load fun r =>
              let b := r.curBool.getD false
              { r with firstBit := b, lastBit := b })))
      (.seq (.act (popB .w2 fun r x => { r with curBool := x }))
        (.seq (.while (fun r => r.curBool.isSome) (.act loop2Act))
          (.act (.load fun r =>
            { r with flagOk := r.flagOk && ((r.firstBit == r.lastBit) == targetRed) }))))
  have hThen : Spec thenProg
      (fun s => (s.var.curBool.isNone && s.var.curBool2.isSome) = true ∧
        s.var.curBool2 = (bstk s .w2).head?)
      (fun s s' =>
        bstk s' .w2 = [] ∧
        (∀ j, j ≠ .inl .w2 → s'.stk j = s.stk j) ∧
        ∃ fb lb, s'.var =
          { s.var with
            curBool := none, firstBit := fb, lastBit := lb,
            flagOk := s.var.flagOk && (isRedBool (bstk s .w2) == targetRed) })
      (fun s => 2 + 2 * (bstk s .w2).length) := by
    have hAfterPop : Spec (.seq (.act (popB .w2 fun r x => { r with curBool := x }))
        (.seq (.while (fun r => r.curBool.isSome) (.act loop2Act))
          (.act (.load fun r =>
            { r with flagOk := r.flagOk && ((r.firstBit == r.lastBit) == targetRed) }))))
        (fun _ => True)
        (fun s s' =>
          bstk s' .w2 = [] ∧
          (∀ j, j ≠ .inl .w2 → s'.stk j = s.stk j) ∧
          ∃ lb, s'.var =
            { s.var with
              curBool := none, lastBit := lb,
              flagOk := s.var.flagOk && ((s.var.firstBit == getLastOr s.var.lastBit (bstk s .w2)) == targetRed) })
        (fun s => 3 + 2 * (bstk s .w2).length) := by
      have hwl := Spec.seq hLoop2
        (Spec.act (.load fun r => { r with flagOk := r.flagOk && ((r.firstBit == r.lastBit) == targetRed) }))
        (fun _ _ _ _ => trivial)
        (totalTime := fun s => 2 + 2 * μ2 s)
        (fun _ _ _ _ => by omega)
      refine Spec.weaken
        (Spec.seq (Spec.act (popB .w2 fun r x => { r with curBool := x })) hwl
          (fun s s₁ _ hs₁ => by
            subst hs₁
            intro hhead
            dsimp [bstk, Act.eval, popB] at hhead ⊢
            rw [Function.update_self]
            cases hstk : s.stk (.inl .w2) with
            | nil => rfl
            | cons a as => simp [hstk] at hhead)
          (totalTime := fun s => 3 + 2 * (bstk s .w2).length)
          (fun s s₁ _ hs₁ => by
            subst hs₁
            have hμ₁ : μ2 ((popB .w2 fun r x => { r with curBool := x }).eval s) = (bstk s .w2).length := by
              dsimp [μ2, Act.eval, popB, bstk]
              rw [Function.update_self]
              cases hstk : s.stk (.inl .w2) <;> simp
            rw [hμ₁]; omega))
        (fun _ hs => hs)
        (fun s s₃ _ ⟨s₁, hs₁, s₂, ⟨hw2₂, hlb₂, hother₂, hvar₂⟩, hs₃⟩ => by
          subst hs₁ hs₃
          have hcat : ((popB .w2 fun r x => { r with curBool := x }).eval s).var.curBool.toList ++
              bstk ((popB .w2 fun r x => { r with curBool := x }).eval s) .w2 = bstk s .w2 := by
            dsimp [Act.eval, popB, bstk]; rw [Function.update_self]
            exact head?_toList_append_tail (s.stk (.inl .w2))
          rw [hcat] at hlb₂
          refine ⟨hw2₂, fun j hj => ?_, ⟨s₂.var.lastBit, ?_⟩⟩
          · dsimp [Act.eval, popB] at hother₂ ⊢
            rw [hother₂ j hj]; exact Function.update_of_ne hj _ _
          · dsimp [Act.eval, popB] at hvar₂ ⊢
            rw [hvar₂, hlb₂]
            rfl)
        (fun _ _ => le_rfl)
    have hFirst : Spec (.act (.seq (popB .w2 fun r x => { r with curBool := x })
          (.load fun r =>
            let b := r.curBool.getD false
            { r with firstBit := b, lastBit := b })))
        (fun s => (s.var.curBool.isNone && s.var.curBool2.isSome) = true ∧
          s.var.curBool2 = (bstk s .w2).head?)
        (fun s s₁ =>
          ∃ b₀ rem, bstk s .w2 = b₀ :: rem ∧ bstk s₁ .w2 = rem ∧
            (∀ j, j ≠ .inl .w2 → s₁.stk j = s.stk j) ∧
            s₁.var = { s.var with curBool := some b₀, firstBit := b₀, lastBit := b₀ })
        (fun _ => 1) := by
      refine Spec.weaken (Spec.act _) (fun _ _ => trivial) ?_ (fun _ _ => le_rfl)
      rintro s s₁ ⟨hc, hcb2⟩ heq
      subst heq
      have hsome2 : s.var.curBool2.isSome = true := by
        simp only [Bool.and_eq_true] at hc
        exact hc.2
      cases hw2 : bstk s .w2 with
      | nil => rw [hw2] at hcb2; rw [hcb2] at hsome2; simp at hsome2
      | cons b₀ rem =>
        refine ⟨b₀, rem, rfl, ?_, fun j hj => ?_, ?_⟩
        · dsimp [bstk, Act.eval, popB]; rw [Function.update_self]; change (bstk s .w2).tail = rem; rw [hw2]; rfl
        · dsimp [Act.eval, popB]; rw [Function.update_of_ne hj]
        · dsimp [Act.eval, popB]
          have hw2' : s.stk (.inl .w2) = b₀ :: rem := hw2
          rw [hw2']; rfl
    refine Spec.weaken
      (Spec.seq hFirst hAfterPop (fun _ _ _ _ => trivial)
        (totalTime := fun s => 2 + 2 * (bstk s .w2).length)
        (fun s s₁ _ ⟨b₀, rem, hw2, hw2₁, _, _⟩ => by
          rw [hw2₁, hw2, List.length_cons]; omega))
      (fun _ hs => hs)
      (fun s s₂ _ ⟨s₁, ⟨b₀, rem, hw2, hw2₁, hother₁, hvar₁⟩, hw2₂, hother₂, lb, hvar₂⟩ => by
        refine ⟨hw2₂, fun j hj => (hother₂ j hj).trans (hother₁ j hj), ⟨b₀, lb, ?_⟩⟩
        rw [hvar₂, hw2₁, hvar₁, hw2, isRedBool_cons])
      (fun _ _ => le_rfl)
  let iteProg : EpProg :=
    .ite (fun r => r.curBool.isNone && r.curBool2.isSome) thenProg (clearB .w2)
  have hIte : Spec iteProg
      (fun s => inv1 s ∧ cond1 s.var = false)
      (fun s s' =>
        bstk s' .w2 = [] ∧
        (∀ j, j ≠ .inl .w2 → s'.stk j = s.stk j) ∧
        ∃ cb fb lb, s'.var =
          { s.var with
            curBool := cb, firstBit := fb, lastBit := lb,
            flagOk := s.var.flagOk &&
              (if s.var.curBool.isNone && s.var.curBool2.isSome then
                isRedBool (bstk s .w2) == targetRed
              else true) })
      (fun s => 3 + 2 * (bstk s .w2).length) := by
    refine Spec.iteBounds
      (Spec.weaken hThen (fun s (h : (inv1 s ∧ cond1 s.var = false) ∧
          (s.var.curBool.isNone && s.var.curBool2.isSome) = true) => ⟨h.2, h.1.1.2⟩)
        (fun _ _ _ h => h) (fun _ _ => le_rfl))
      (Spec.weaken (clearB_spec .w2) (fun _ _ => trivial) (fun _ _ _ h => h) (fun _ _ => le_rfl))
      _ (fun s => 3 + 2 * (bstk s .w2).length)
      ?_ ?_ (fun _ _ _ => by omega) (fun _ _ _ => by omega)
    · intro s s' _ hc ⟨hw2', hother', fb, lb, hvar'⟩
      simp only [hc, ↓reduceIte]
      exact ⟨hw2', hother', none, fb, lb, hvar'⟩
    · intro s s' _ hc ⟨hw2', hother', hvar'⟩
      simp only [hc, Bool.false_eq_true, ↓reduceIte, Bool.and_true]
      exact ⟨hw2', hother', none, s.var.firstBit, s.var.lastBit, hvar'⟩
  have hAfterInit := Spec.seq hLoop1
    (Spec.seq hIte (moveRevB_spec .boolAux1 .w1 (by decide))
      (fun _ _ _ _ => trivial)
      (totalTime := fun s => 5 + 2 * (bstk s .w2).length + 3 * (bstk s .boolAux1).length)
      (fun s s₁ _ ⟨_, hother₁, _⟩ => by
        have hba1₁ : bstk s₁ .boolAux1 = bstk s .boolAux1 := by
          change s₁.stk (.inl .boolAux1) = s.stk (.inl .boolAux1)
          exact hother₁ (.inl .boolAux1) (by decide)
        rw [hba1₁]; omega))
    (fun _ _ _ ⟨_, _, hcb, hcb2, hcond, _⟩ => ⟨⟨hcb, hcb2⟩, hcond⟩)
    (totalTime := fun s => 6 + 5 * (bstk s .w1).length + 3 * (bstk s .boolAux1).length +
      2 * (bstk s .w2).length)
    (fun s s₁ _ ⟨_, _, _, _, _, hlen1, hlen2, _⟩ => by omega)
  have hInit : Spec (.act (.seq (peekB .w1 fun r x => { r with curBool := x })
        (peekB .w2 fun r x => { r with curBool2 := x })))
      (fun s => bstk s .boolAux1 = [])
      (fun s s' => s' = (Act.seq (peekB .w1 fun r x => { r with curBool := x })
        (peekB .w2 fun r x => { r with curBool2 := x })).eval s)
      (fun _ => 1) :=
    Spec.weaken (Spec.act _) (fun _ _ => trivial) (fun _ _ _ h => h) (fun _ _ => le_rfl)
  refine Spec.weaken
    (Spec.seq hInit hAfterInit
      (fun _ s₁ _ hs₁ => by subst hs₁; exact ⟨rfl, rfl⟩)
      (totalTime := fun s => 7 + 5 * (bstk s .w1).length + 3 * (bstk s .boolAux1).length +
        2 * (bstk s .w2).length)
      (fun s s₁ _ hs₁ => by subst hs₁; dsimp [bstk, Act.eval, peekB]; omega))
    (fun _ hs => hs)
    (fun s s₄ hba1₀ ⟨s₁, hs₁, s₂, ⟨hw1₂, hw2₂, hcb₂, hcb2₂, hcond₂, _, _, hother₂, cb₀, cb2₀, hvar₂⟩,
        s₃, ⟨hw2₃, hother₃, cb₃, fb₃, lb₃, hvar₃⟩, hba1₄, hw1₄, hother₄, hvar₄⟩ => by
      subst hs₁
      simp only [Act.eval, peekB] at hw1₂ hw2₂ hvar₂
      have hw1₃ : bstk s₃ .w1 = bstk s₂ .w1 := hother₃ (.inl .w1) (by decide)
      have hba1₃ : bstk s₃ .boolAux1 = bstk s₂ .boolAux1 := hother₃ (.inl .boolAux1) (by decide)
      have hw1_eq : bstk s₄ .w1 = bstk s .w1 := by
        rw [hw1₄, hba1₃, hw1₃, hw1₂, hba1₀]; simp
      have hw2_eq : bstk s₄ .w2 = [] :=
        (hother₄ (.inl .w2) (by decide) (by decide)).trans hw2₃
      have hmatch : (if s₂.var.curBool.isNone && s₂.var.curBool2.isSome then
            isRedBool (bstk s₂ .w2) == targetRed else true) =
          match strictPrefixTail (bstk s .w1) (bstk s .w2) with
          | none => true
          | some d => isRedBool d == targetRed := by
        have hcat1 : (bstk s₂ .boolAux1).reverse ++ bstk s₂ .w1 = bstk s .w1 := by
          rw [hw1₂, hba1₀]; simp
        have hcat2 : (bstk s₂ .boolAux1).reverse ++ bstk s₂ .w2 = bstk s .w2 := by
          rw [hw2₂, hba1₀]; simp
        by_cases hbr : s₂.var.curBool.isNone && s₂.var.curBool2.isSome
        · rw [if_pos hbr]
          have hsp : s₂.var.curBool = none ∧ s₂.var.curBool2.isSome = true := by
            simpa [Bool.and_eq_true] using hbr
          have hw1_nil : bstk s₂ .w1 = [] := by
            cases h : bstk s₂ .w1 with
            | nil => rfl
            | cons _ _ => rw [h] at hcb₂; rw [hcb₂] at hsp; simp at hsp
          have hw2_ne : bstk s₂ .w2 ≠ [] := by
            intro hemp; rw [hemp] at hcb2₂; rw [hcb2₂] at hsp; simp at hsp
          have hst : strictPrefixTail (bstk s .w1) (bstk s .w2) = some (bstk s₂ .w2) := by
            rw [strictPrefixTail_iff]
            refine ⟨?_, hw2_ne⟩
            rw [← hcat1, hw1_nil, List.append_nil, hcat2]
          rw [hst]
        · rw [if_neg hbr]
          cases hst : strictPrefixTail (bstk s .w1) (bstk s .w2) with
          | none => rfl
          | some d =>
            exfalso
            obtain ⟨hpref, hdne⟩ := (strictPrefixTail_iff _ _ _).mp hst
            have hrem_eq : bstk s₂ .w1 ++ d = bstk s₂ .w2 := by
              have hfull : (bstk s₂ .boolAux1).reverse ++ (bstk s₂ .w1 ++ d) =
                  (bstk s₂ .boolAux1).reverse ++ bstk s₂ .w2 := by
                rw [← List.append_assoc, hcat1, hpref, hcat2]
              exact List.append_cancel_left hfull
            cases hw1_c : bstk s₂ .w1 with
            | nil =>
              rw [hw1_c, List.nil_append] at hrem_eq
              have hw2_ne : bstk s₂ .w2 ≠ [] := by rw [← hrem_eq]; exact hdne
              have : (s₂.var.curBool.isNone && s₂.var.curBool2.isSome) = true := by
                cases hw2_c : bstk s₂ .w2 with
                | nil => contradiction
                | cons y ys => simp [hcb₂, hcb2₂, hw1_c, hw2_c]
              exact absurd this hbr
            | cons a as =>
              rw [hw1_c, List.cons_append] at hrem_eq
              have : cond1 s₂.var = true := by
                simp [cond1, hcb₂, hcb2₂, hw1_c, ← hrem_eq]
              rw [this] at hcond₂; contradiction
      refine ⟨hw1_eq, hw2_eq, hba1₄, fun j hj1 hj2 hj3 => ?_, ⟨cb2₀, fb₃, lb₃, ?_⟩⟩
      · exact (hother₄ j hj3 hj1).trans ((hother₃ j hj2).trans (hother₂ j hj1 hj2 hj3))
      · rw [hvar₄, hvar₃, hmatch, hvar₂])
    (fun s hba1₀ => by simp [hba1₀])

private theorem list_beq_eq_decide {α : Type*} [DecidableEq α] (a b : List α) :
    (a == b) = decide (a = b) := by
  by_cases h : a = b <;> simp [h]

private def checkCliqueBitsRaw (revWords targetRed : Bool) (targetWord bits : List Bool) : Bool :=
  let decodeW := fun idx =>
    let w := shortlexDecode idx
    if revWords then w.reverse else w
  !bits.isEmpty &&
    (List.range bits.length).any (fun idx₁ =>
      bits[idx₁]! && (decodeW idx₁ == targetWord)) &&
    (List.range bits.length).all (fun idx₁ =>
      !bits[idx₁]! ||
        (List.range bits.length).all (fun idx₂ =>
          !bits[idx₂]! ||
            match strictPrefixTail (decodeW idx₁) (decodeW idx₂) with
            | none => true
            | some d => isRedBool d == targetRed))

private theorem checkCliqueBits_eq_raw (revWords targetRed : Bool) (word bits : List Bool) :
    checkCliqueBits revWords targetRed word bits =
      checkCliqueBitsRaw revWords targetRed (if revWords then word.reverse else word) bits :=
  rfl

private theorem drop_cons_of_head?_some {α : Type*} [Inhabited α] (l : List α) (k : ℕ)
    (h : (l.drop k).head?.isSome = true) :
    k < l.length ∧ l.drop k = l[k]! :: l.drop (k + 1) := by
  induction k generalizing l with
  | zero =>
    cases l with
    | nil => simp at h
    | cons a tl => simp
  | succ k ih =>
    cases l with
    | nil => simp at h
    | cons a tl =>
      simp only [List.drop_succ_cons] at h ⊢
      obtain ⟨hk, hd⟩ := ih tl h
      exact ⟨Nat.succ_lt_succ hk, by simpa using hd⟩

private theorem all_range_sub_cons (B k : ℕ) (hk : k < B) (p : ℕ → Bool) :
    (List.range (B - k)).all (fun t => p (k + t)) =
      (p k && (List.range (B - (k + 1))).all (fun t => p (k + 1 + t))) := by
  have hsub : B - k = (B - (k + 1)) + 1 := by omega
  rw [hsub, List.range_succ_eq_map]
  simp only [List.all_cons, List.all_map, Function.comp_def, Nat.add_zero]
  congr 2
  funext t
  congr 1; omega

private theorem any_range_sub_cons (B k : ℕ) (hk : k < B) (p : ℕ → Bool) :
    (List.range (B - k)).any (fun t => p (k + t)) =
      (p k || (List.range (B - (k + 1))).any (fun t => p (k + 1 + t))) := by
  have hsub : B - k = (B - (k + 1)) + 1 := by omega
  rw [hsub, List.range_succ_eq_map]
  simp only [List.any_cons, List.any_map, Function.comp_def, Nat.add_zero]
  congr 2
  funext t
  congr 1; omega

private noncomputable def checkCliqueProg_spec (revWords targetRed : Bool) :
    Spec (checkCliqueProg revWords targetRed)
      (fun s => bstk s .maskBits1 = [] ∧ bstk s .maskBits2 = [] ∧
        bstk s .idx1 = [] ∧ bstk s .idx2 = [] ∧
        bstk s .w1 = [] ∧ bstk s .w2 = [] ∧
        bstk s .boolAux1 = [] ∧ bstk s .boolAux2 = [])
      (fun s s' =>
        (s'.var.flagFound && s'.var.flagOk) =
          checkCliqueBitsRaw revWords targetRed (bstk s .word) (bstk s .maskBits) ∧
        bstk s' .word = [] ∧ bstk s' .maskBits = [] ∧
        bstk s' .maskBits1 = [] ∧ bstk s' .maskBits2 = [] ∧
        bstk s' .idx1 = [] ∧ bstk s' .idx2 = [] ∧
        bstk s' .w1 = [] ∧ bstk s' .w2 = [] ∧
        bstk s' .boolAux1 = [] ∧ bstk s' .boolAux2 = [] ∧
        (∀ j, j ≠ .inl .word → j ≠ .inl .maskBits → j ≠ .inl .maskBits1 →
          j ≠ .inl .maskBits2 → j ≠ .inl .idx1 → j ≠ .inl .idx2 →
          j ≠ .inl .w1 → j ≠ .inl .w2 → j ≠ .inl .boolAux1 → j ≠ .inl .boolAux2 →
          s'.stk j = s.stk j) ∧
        s'.var.flagI = s.var.flagI ∧
        s'.var.flagJ = s.var.flagJ ∧
        s'.var.flagJI = s.var.flagJI ∧
        s'.var.flagLoopJI = s.var.flagLoopJI ∧
        s'.var.flagEnd = s.var.flagEnd ∧
        s'.var.flagLoopMain = s.var.flagLoopMain ∧
        s'.var.flagFinal = s.var.flagFinal ∧
        s'.var.flagHMap = s.var.flagHMap ∧
        s'.var.curSrc = s.var.curSrc)
      (fun s => 64 * ((bstk s .maskBits).length + 1) ^ 4 + 2 * (bstk s .word).length) := by
  let decodeW : ℕ → List Bool := fun idx =>
    let w := shortlexDecode idx
    if revWords then w.reverse else w
  let pred2 : List Bool → ℕ → ℕ → Bool := fun bits k₁ idx₂ =>
    !bits[idx₂]! ||
      match strictPrefixTail (decodeW k₁) (decodeW idx₂) with
      | none => true
      | some d => isRedBool d == targetRed
  let innerCond : Reg → Bool := fun r => r.curBool.isSome
  let innerIte : EpProg :=
    .ite (fun r => r.flagBit)
      (.seq (decodeWProg .idx2 .w2 revWords) (strictPrefixRedProg targetRed))
      (.act .nop)
  let innerBody : EpProg :=
    .seq (.act (popB .maskBits2 fun r x => { r with flagBit := x == some true }))
      (.seq innerIte
        (.seq (.act (pushB .idx2 fun _ => true))
          (.act (peekB .maskBits2 fun r x => { r with curBool := x }))))
  let innerInv (bits : List Bool) : EpState → Prop := fun s =>
    bstk s .w1 = decodeW (bstk s .idx1).length ∧
    (bstk s .w1).length ≤ bits.length ∧
    (bstk s .idx1).length < bits.length ∧
    bstk s .w2 = [] ∧ bstk s .boolAux1 = [] ∧ bstk s .boolAux2 = [] ∧
    bstk s .maskBits2 = bits.drop (bstk s .idx2).length ∧
    (bstk s .idx2).length ≤ bits.length ∧
    (∃ k₂, bstk s .idx2 = List.replicate k₂ true) ∧
    s.var.curBool = (bstk s .maskBits2).head?
  let innerPost (bits : List Bool) : EpState → EpState → Prop := fun s s' =>
    bstk s' .w2 = [] ∧ bstk s' .boolAux1 = [] ∧ bstk s' .boolAux2 = [] ∧
    bstk s' .maskBits2 = [] ∧
    bstk s' .idx2 = List.replicate bits.length true ∧
    (∀ j, j ≠ .inl .w2 → j ≠ .inl .boolAux1 → j ≠ .inl .boolAux2 →
      j ≠ .inl .maskBits2 → j ≠ .inl .idx2 → s'.stk j = s.stk j) ∧
    ∃ cb cb2 fbit fp fb lb, s'.var =
      { s.var with
        curBool := cb, curBool2 := cb2, flagBit := fbit, flagParity := fp,
        firstBit := fb, lastBit := lb,
        flagOk := (s.var.flagOk &&
          (List.range (bits.length - (bstk s .idx2).length)).all (fun t =>
            pred2 bits (bstk s .idx1).length ((bstk s .idx2).length + t))) }
  have hInnerBody (bits : List Bool) :
      Spec innerBody
        (fun s => innerInv bits s ∧ innerCond s.var = true)
        (fun s s' =>
          (bstk s .idx2).length < bits.length ∧
          bstk s' .w2 = [] ∧ bstk s' .boolAux1 = [] ∧ bstk s' .boolAux2 = [] ∧
          bstk s' .maskBits2 = bits.drop ((bstk s .idx2).length + 1) ∧
          bstk s' .idx2 = List.replicate ((bstk s .idx2).length + 1) true ∧
          s'.var.curBool = (bstk s' .maskBits2).head? ∧
          (∀ j, j ≠ .inl .w2 → j ≠ .inl .boolAux1 → j ≠ .inl .boolAux2 →
            j ≠ .inl .maskBits2 → j ≠ .inl .idx2 → s'.stk j = s.stk j) ∧
          ∃ cb cb2 fbit fp fb lb, s'.var =
            { s.var with
              curBool := cb, curBool2 := cb2, flagBit := fbit, flagParity := fp,
              firstBit := fb, lastBit := lb,
              flagOk := s.var.flagOk && pred2 bits (bstk s .idx1).length (bstk s .idx2).length })
        (fun _ => 23 * (bits.length + 1) ^ 2) := by
    have hPop : Spec (.act (popB .maskBits2 fun r x => { r with flagBit := x == some true }))
        (fun s => innerInv bits s ∧ innerCond s.var = true)
        (fun s s₁ =>
          innerInv bits s ∧
          (bstk s .idx2).length < bits.length ∧
          s₁ = (popB .maskBits2 fun r x => { r with flagBit := x == some true }).eval s)
        (fun _ => 1) :=
      Spec.weaken (Spec.act _) (fun _ _ => trivial)
        (fun s _ ⟨hinv, hcond⟩ hs₁ => by
          have hsome : ((bits.drop (bstk s .idx2).length).head?).isSome = true := by
            simpa [innerCond, hinv.2.2.2.2.2.2.2.2.2, hinv.2.2.2.2.2.2.1] using hcond
          exact ⟨hinv, (drop_cons_of_head?_some bits (bstk s .idx2).length hsome).1, hs₁⟩)
        (fun _ _ => le_rfl)
    have hDecSpr : Spec (.seq (decodeWProg .idx2 .w2 revWords) (strictPrefixRedProg targetRed))
        (fun s => (∃ k₂, bstk s .idx2 = List.replicate k₂ true) ∧
          bstk s .idx2 = List.replicate (bstk s .idx2).length true ∧
          (bstk s .idx2).length < bits.length ∧
          (bstk s .w1).length ≤ bits.length ∧
          bstk s .w1 = decodeW (bstk s .idx1).length ∧
          bstk s .w2 = [] ∧ bstk s .boolAux1 = [] ∧ bstk s .boolAux2 = [])
        (fun s s' =>
          bstk s' .w2 = [] ∧ bstk s' .boolAux1 = [] ∧ bstk s' .boolAux2 = [] ∧
          (∀ j, j ≠ .inl .w2 → j ≠ .inl .boolAux1 → j ≠ .inl .boolAux2 → s'.stk j = s.stk j) ∧
          ∃ cb cb2 fp fb lb, s'.var =
            { s.var with
              curBool := cb, curBool2 := cb2, flagParity := fp, firstBit := fb, lastBit := lb,
              flagOk := s.var.flagOk &&
                match strictPrefixTail (decodeW (bstk s .idx1).length) (decodeW (bstk s .idx2).length) with
                | none => true
                | some d => isRedBool d == targetRed })
        (fun _ => 10 + 7 * bits.length + 16 * (bits.length + 1) ^ 2) := by
      have hd : Spec (decodeWProg .idx2 .w2 revWords)
          (fun s => (∃ k₂, bstk s .idx2 = List.replicate k₂ true) ∧
            bstk s .idx2 = List.replicate (bstk s .idx2).length true ∧
            (bstk s .idx2).length < bits.length ∧
            (bstk s .w1).length ≤ bits.length ∧
            bstk s .w1 = decodeW (bstk s .idx1).length ∧
            bstk s .w2 = [] ∧ bstk s .boolAux1 = [] ∧ bstk s .boolAux2 = [])
          (fun s s₁ =>
            bstk s .idx2 = List.replicate (bstk s .idx2).length true ∧
            (bstk s .idx2).length < bits.length ∧
            (bstk s .w1).length ≤ bits.length ∧
            bstk s .w1 = decodeW (bstk s .idx1).length ∧
            bstk s₁ .w2 = decodeW (bstk s .idx2).length ∧
            (bstk s₁ .w2).length ≤ (bstk s .idx2).length ∧
            bstk s₁ .boolAux1 = [] ∧
            bstk s₁ .boolAux2 = [] ∧
            (∀ j, j ≠ .inl .w2 → j ≠ .inl .boolAux1 → j ≠ .inl .boolAux2 → s₁.stk j = s.stk j) ∧
            ∃ p, s₁.var = { s.var with curBool := none, flagParity := p })
          (fun s => 16 * ((bstk s .idx2).length + 2) ^ 2) :=
        Spec.weaken (decodeWProg_spec .idx2 .w2 revWords
            (by decide) (by decide) (by decide) (by decide) (by decide))
          (fun _ ⟨hk, _, _, _, _, hw2, hba1, hba2⟩ => ⟨hk, hw2, hba1, hba2⟩)
          (fun s s₁ ⟨_, hrep, hlt, hw1len, hw1, _, _, _⟩ ⟨hw2, hw2len, hba1, hba2, hother, p, hvar⟩ =>
            ⟨hrep, hlt, hw1len, hw1, hw2, hw2len, hba1, hba2, hother, p, hvar⟩)
          (fun _ _ => le_rfl)
      have hs : Spec (strictPrefixRedProg targetRed)
          (fun s =>
            bstk s .idx2 = List.replicate (bstk s .idx2).length true ∧
            (bstk s .idx2).length < bits.length ∧
            (bstk s .w1).length ≤ bits.length ∧
            bstk s .w1 = decodeW (bstk s .idx1).length ∧
            bstk s .w2 = decodeW (bstk s .idx2).length ∧
            (bstk s .w2).length ≤ (bstk s .idx2).length ∧
            bstk s .boolAux1 = [] ∧
            bstk s .boolAux2 = [])
          (fun s s' =>
            bstk s .w1 = decodeW (bstk s .idx1).length ∧
            bstk s .w2 = decodeW (bstk s .idx2).length ∧
            (bstk s .w2).length ≤ (bstk s .idx2).length ∧
            bstk s .boolAux2 = [] ∧
            bstk s' .w1 = bstk s .w1 ∧
            bstk s' .w2 = [] ∧
            bstk s' .boolAux1 = [] ∧
            (∀ j, j ≠ .inl .w1 → j ≠ .inl .w2 → j ≠ .inl .boolAux1 → s'.stk j = s.stk j) ∧
            ∃ cb2 fb lb, s'.var =
              { s.var with
                curBool := none, curBool2 := cb2, firstBit := fb, lastBit := lb,
                flagOk := s.var.flagOk &&
                  match strictPrefixTail (bstk s .w1) (bstk s .w2) with
                  | none => true
                  | some d => isRedBool d == targetRed })
          (fun s => 10 + 5 * (bstk s .w1).length + 2 * (bstk s .w2).length) :=
        Spec.weaken (strictPrefixRedProg_spec targetRed)
          (fun _ ⟨_, _, _, _, _, _, hba1, _⟩ => hba1)
          (fun s s' ⟨_, _, _, hw1, hw2, hw2len, _, hba2⟩ ⟨hw1', hw2', hba1', hother, cb2, fb, lb, hvar⟩ =>
            ⟨hw1, hw2, hw2len, hba2, hw1', hw2', hba1', hother, cb2, fb, lb, hvar⟩)
          (fun _ _ => le_rfl)
      refine Spec.weaken
        (Spec.seq hd hs
          (fun s s₁ ⟨_, _, _, _, _, _, _, _⟩ ⟨hrep, hlt, hw1len, hw1, hw2, hw2len, hba1, hba2, hother, _, _⟩ => by
            have hidx2 : bstk s₁ .idx2 = bstk s .idx2 := by
              change s₁.stk (.inl .idx2) = s.stk (.inl .idx2)
              exact hother (.inl .idx2) (by decide) (by decide) (by decide)
            have hidx1 : bstk s₁ .idx1 = bstk s .idx1 := by
              change s₁.stk (.inl .idx1) = s.stk (.inl .idx1)
              exact hother (.inl .idx1) (by decide) (by decide) (by decide)
            have hw1' : bstk s₁ .w1 = bstk s .w1 := by
              change s₁.stk (.inl .w1) = s.stk (.inl .w1)
              exact hother (.inl .w1) (by decide) (by decide) (by decide)
            rw [hidx2, hidx1, hw1']
            exact ⟨hrep, hlt, hw1len, hw1, hw2, hw2len, hba1, hba2⟩)
          (totalTime := fun _ => 10 + 7 * bits.length + 16 * (bits.length + 1) ^ 2)
          (fun s s₁ ⟨_, _, hlt, hw1len, _, _, _, _⟩ ⟨_, _, _, _, _, hw2len, _, _, hother, _, _⟩ => by
            have hw1_1 : bstk s₁ .w1 = bstk s .w1 := hother (.inl .w1) (by decide) (by decide) (by decide)
            have hw2_le : (bstk s₁ .w2).length ≤ (bstk s .idx2).length := hw2len
            have h1 : 16 * ((bstk s .idx2).length + 2) ^ 2 ≤ 16 * (bits.length + 1) ^ 2 := by nlinarith
            rw [hw1_1]
            omega))
        (fun _ hs0 => hs0)
        (fun s s₂ _ ⟨s₁, ⟨_, _, _, hw1_s, hw2, _, _, hba2, hother1, p, hvar1⟩,
            ⟨_, _, _, _, hw1₂, hw2₂, hba1₂, hother2, cb2, fb, lb, hvar2⟩⟩ => by
          have hw1_1 : bstk s₁ .w1 = decodeW (bstk s .idx1).length := by
            change s₁.stk (.inl .w1) = decodeW (bstk s .idx1).length
            rw [hother1 (.inl .w1) (by decide) (by decide) (by decide)]
            exact hw1_s
          refine ⟨hw2₂, hba1₂, ?_, fun j hj1 hj2 hj3 => ?_, ⟨none, cb2, p, fb, lb, ?_⟩⟩
          · change s₂.stk (.inl .boolAux2) = []
            rw [hother2 (.inl .boolAux2) (by decide) (by decide) (by decide)]
            exact hba2
          · by_cases hjw1 : j = .inl .w1
            · subst hjw1
              exact hw1₂.trans (hother1 (.inl .w1) (by decide) (by decide) (by decide))
            · exact (hother2 j hjw1 hj1 hj2).trans (hother1 j hj1 hj2 hj3)
          · rw [hvar2, hvar1, hw1_1, hw2])
        (fun _ _ => le_rfl)
    have hIte : Spec innerIte
        (fun s => (∃ k₂, bstk s .idx2 = List.replicate k₂ true) ∧
          bstk s .idx2 = List.replicate (bstk s .idx2).length true ∧
          (bstk s .idx2).length < bits.length ∧
          (bstk s .w1).length ≤ bits.length ∧
          bstk s .w1 = decodeW (bstk s .idx1).length ∧
          bstk s .w2 = [] ∧ bstk s .boolAux1 = [] ∧ bstk s .boolAux2 = [] ∧
          s.var.flagBit = bits[(bstk s .idx2).length]!)
        (fun s s' =>
          bstk s' .w2 = [] ∧ bstk s' .boolAux1 = [] ∧ bstk s' .boolAux2 = [] ∧
          (∀ j, j ≠ .inl .w2 → j ≠ .inl .boolAux1 → j ≠ .inl .boolAux2 → s'.stk j = s.stk j) ∧
          ∃ cb cb2 fp fb lb, s'.var =
            { s.var with
              curBool := cb, curBool2 := cb2, flagParity := fp, firstBit := fb, lastBit := lb,
              flagOk := s.var.flagOk && pred2 bits (bstk s .idx1).length (bstk s .idx2).length })
        (fun _ => 11 + 7 * bits.length + 16 * (bits.length + 1) ^ 2) := by
      refine Spec.iteBounds
        (Spec.weaken hDecSpr
          (fun _ ⟨h, _⟩ => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
            h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1⟩)
          (fun s s' ⟨⟨_, _, _, _, _, _, _, _, hfb⟩, hc⟩ ⟨hw2, hba1, hba2, hother, cb, cb2, fp, fb, lb, hvar⟩ => by
            have hbit : bits[(bstk s .idx2).length]! = true := by rw [← hfb]; exact hc
            refine ⟨hw2, hba1, hba2, hother, cb, cb2, fp, fb, lb, ?_⟩
            simp only [pred2, hbit, Bool.not_true, Bool.false_or]
            exact hvar)
          (fun _ _ => le_rfl))
        (Spec.weaken (Spec.act .nop) (fun _ _ => trivial)
          (fun s s' ⟨⟨_, _, _, _, _, hw2, hba1, hba2, hfb⟩, hnc⟩ heq => by
            rw [heq]; dsimp [Act.eval]
            have hbit : bits[(bstk s .idx2).length]! = false := by
              cases h : bits[(bstk s .idx2).length]!
              · rfl
              · rw [h] at hfb; rw [hfb] at hnc; simp at hnc
            refine ⟨hw2, hba1, hba2, fun _ _ _ _ => rfl, s.var.curBool, s.var.curBool2, s.var.flagParity,
              s.var.firstBit, s.var.lastBit, ?_⟩
            simp only [pred2, hbit, Bool.not_false, Bool.true_or, Bool.and_true])
          (fun _ _ => le_rfl))
        _ (fun _ => 11 + 7 * bits.length + 16 * (bits.length + 1) ^ 2)
        (fun _ _ _ _ h => h)
        (fun _ _ _ _ h => h)
        (fun _ _ _ => by omega)
        (fun _ _ _ => by omega)
    have hTail : Spec (.seq (.act (pushB .idx2 fun _ => true))
          (.act (peekB .maskBits2 fun r x => { r with curBool := x })))
        (fun _ => True)
        (fun s s' => s' =
          ⟨{ s.var with curBool := (bstk s .maskBits2).head? },
            Function.update s.stk (.inl .idx2) (true :: bstk s .idx2)⟩)
        (fun _ => 2) := by
      refine Spec.weaken
        (Spec.seq (Spec.act (pushB .idx2 fun _ => true))
          (Spec.act (peekB .maskBits2 fun r x => { r with curBool := x }))
          (fun _ _ _ _ => trivial)
          (totalTime := fun _ => 2)
          (fun _ _ _ _ => le_rfl))
        (fun _ _ => trivial)
        (fun s s₂ _ ⟨s₁, hs₁, hs₂⟩ => by
          subst hs₂; subst hs₁
          simp [Act.eval, pushB, peekB, bstk])
        (fun _ _ => le_rfl)
    have hIteTail : Spec (.seq innerIte
          (.seq (.act (pushB .idx2 fun _ => true))
            (.act (peekB .maskBits2 fun r x => { r with curBool := x }))))
        (fun s => (∃ k₂, bstk s .idx2 = List.replicate k₂ true) ∧
          bstk s .idx2 = List.replicate (bstk s .idx2).length true ∧
          (bstk s .idx2).length < bits.length ∧
          (bstk s .w1).length ≤ bits.length ∧
          bstk s .w1 = decodeW (bstk s .idx1).length ∧
          bstk s .w2 = [] ∧ bstk s .boolAux1 = [] ∧ bstk s .boolAux2 = [] ∧
          s.var.flagBit = bits[(bstk s .idx2).length]!)
        (fun s s' =>
          bstk s' .w2 = [] ∧ bstk s' .boolAux1 = [] ∧ bstk s' .boolAux2 = [] ∧
          bstk s' .idx2 = List.replicate ((bstk s .idx2).length + 1) true ∧
          bstk s' .maskBits2 = bstk s .maskBits2 ∧
          s'.var.curBool = (bstk s .maskBits2).head? ∧
          (∀ j, j ≠ .inl .w2 → j ≠ .inl .boolAux1 → j ≠ .inl .boolAux2 →
            j ≠ .inl .maskBits2 → j ≠ .inl .idx2 → s'.stk j = s.stk j) ∧
          ∃ cb cb2 fp fb lb, s'.var =
            { s.var with
              curBool := cb, curBool2 := cb2, flagParity := fp, firstBit := fb, lastBit := lb,
              flagOk := s.var.flagOk && pred2 bits (bstk s .idx1).length (bstk s .idx2).length })
        (fun _ => 13 + 7 * bits.length + 16 * (bits.length + 1) ^ 2) := by
      refine Spec.weaken
        (Spec.seq hIte hTail (fun _ _ _ _ => trivial)
          (totalTime := fun _ => 13 + 7 * bits.length + 16 * (bits.length + 1) ^ 2)
          (fun _ _ _ _ => by omega))
        (fun _ hs => hs)
        (fun s s₂ ⟨_, hrep, _, _, _, _, _, _, _⟩ ⟨s₁, ⟨hw2, hba1, hba2, hother1, cb, cb2, fp, fb, lb, hvar1⟩, hs₂⟩ => by
          subst hs₂
          have hidx_eq : bstk s₁ .idx2 = List.replicate (bstk s .idx2).length true := by
            change s₁.stk (.inl .idx2) = _
            rw [hother1 (.inl .idx2) (by decide) (by decide) (by decide)]
            exact hrep
          have hmb_eq : bstk s₁ .maskBits2 = bstk s .maskBits2 := by
            change s₁.stk (.inl .maskBits2) = s.stk (.inl .maskBits2)
            exact hother1 (.inl .maskBits2) (by decide) (by decide) (by decide)
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun j hj1 hj2 hj3 hj4 hj5 => ?_,
            ⟨(bstk s .maskBits2).head?, cb2, fp, fb, lb, ?_⟩⟩
          · dsimp [bstk]; rw [Function.update_of_ne (by decide : (Sum.inl .w2 : StkId) ≠ .inl .idx2)]; exact hw2
          · dsimp [bstk]; rw [Function.update_of_ne (by decide : (Sum.inl .boolAux1 : StkId) ≠ .inl .idx2)]; exact hba1
          · dsimp [bstk]; rw [Function.update_of_ne (by decide : (Sum.inl .boolAux2 : StkId) ≠ .inl .idx2)]; exact hba2
          · change true :: bstk s₁ .idx2 = List.replicate ((bstk s .idx2).length + 1) true
            rw [hidx_eq, List.replicate_succ]
          · dsimp [bstk]; rw [Function.update_of_ne (by decide : (Sum.inl .maskBits2 : StkId) ≠ .inl .idx2)]; exact hmb_eq
          · rw [hmb_eq]
          · dsimp only; rw [Function.update_of_ne hj5, hother1 j hj1 hj2 hj3]
          · rw [hvar1, hmb_eq])
        (fun _ _ => le_rfl)
    refine Spec.weaken
      (Spec.seq hPop hIteTail
        (fun s s₁ _ ⟨hinv, hlt, hs₁⟩ => by
          subst hs₁
          obtain ⟨hw1, hw1len, _, hw2, hba1, hba2, hmb, _, ⟨k₂, hidx2⟩, _⟩ := hinv
          have hrep : bstk s .idx2 = List.replicate (bstk s .idx2).length true := by
            rw [hidx2, List.length_replicate]
          have hmb_cons : bstk s .maskBits2 =
              bits[(bstk s .idx2).length]! :: bits.drop ((bstk s .idx2).length + 1) := by
            rw [hmb]
            have hdrop_ne : (bits.drop (bstk s .idx2).length) ≠ [] := by
              intro hemp
              have := congrArg List.length hemp
              simp only [List.length_drop, List.length_nil] at this
              omega
            exact (drop_cons_of_head?_some bits (bstk s .idx2).length (by
              cases h : bits.drop (bstk s .idx2).length with
              | nil => exact absurd h hdrop_ne
              | cons _ _ => rfl)).2
          refine ⟨⟨k₂, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · dsimp [bstk, Act.eval, popB]; rw [Function.update_of_ne (by decide : (Sum.inl .idx2 : StkId) ≠ .inl .maskBits2)]; exact hidx2
          · dsimp [bstk, Act.eval, popB]; rw [Function.update_of_ne (by decide : (Sum.inl .idx2 : StkId) ≠ .inl .maskBits2)]; exact hrep
          · dsimp [bstk, Act.eval, popB]; rw [Function.update_of_ne (by decide : (Sum.inl .idx2 : StkId) ≠ .inl .maskBits2)]; exact hlt
          · dsimp [bstk, Act.eval, popB]; rw [Function.update_of_ne (by decide : (Sum.inl .w1 : StkId) ≠ .inl .maskBits2)]; exact hw1len
          · dsimp [bstk, Act.eval, popB]
            rw [Function.update_of_ne (by decide : (Sum.inl .w1 : StkId) ≠ .inl .maskBits2),
              Function.update_of_ne (by decide : (Sum.inl .idx1 : StkId) ≠ .inl .maskBits2)]; exact hw1
          · dsimp [bstk, Act.eval, popB]; rw [Function.update_of_ne (by decide : (Sum.inl .w2 : StkId) ≠ .inl .maskBits2)]; exact hw2
          · dsimp [bstk, Act.eval, popB]; rw [Function.update_of_ne (by decide : (Sum.inl .boolAux1 : StkId) ≠ .inl .maskBits2)]; exact hba1
          · dsimp [bstk, Act.eval, popB]; rw [Function.update_of_ne (by decide : (Sum.inl .boolAux2 : StkId) ≠ .inl .maskBits2)]; exact hba2
          · dsimp [Act.eval, popB, bstk]
            rw [Function.update_of_ne (by decide : (Sum.inl .idx2 : StkId) ≠ .inl .maskBits2)]
            have hmb_head : (bstk s .maskBits2).head? = some (bits[(bstk s .idx2).length]!) := by
              rw [hmb_cons]; rfl
            rw [hmb_head]
            cases (bits[(bstk s .idx2).length]!) <;> rfl)
        (totalTime := fun _ => 23 * (bits.length + 1) ^ 2)
        (fun s _ _ ⟨_, hlt, _⟩ => by
          have hb : 1 ≤ bits.length := Nat.lt_of_le_of_lt (Nat.zero_le _) hlt
          nlinarith))
      (fun _ hs => hs)
      (fun s s₂ _ ⟨s₁, ⟨hinv, hlt, hs₁⟩, ⟨hw2, hba1, hba2, hidx2', hmb2', hcb', hother2, cb, cb2, fp, fb, lb, hvar2⟩⟩ => by
        subst hs₁
        obtain ⟨_, _, _, _, _, _, hmb, _, _, _⟩ := hinv
        have hdrop_ne : bits.drop (bstk s .idx2).length ≠ [] := by
          intro hemp
          have := congrArg List.length hemp
          simp only [List.length_drop, List.length_nil] at this
          omega
        have hmb_cons := (drop_cons_of_head?_some bits (bstk s .idx2).length (by
          cases h : bits.drop (bstk s .idx2).length with
          | nil => exact absurd h hdrop_ne
          | cons _ _ => rfl)).2
        have hs₁_idx2 : (bstk ((popB .maskBits2 fun r x => { r with flagBit := x == some true }).eval s) .idx2).length =
            (bstk s .idx2).length := by
          dsimp [bstk, Act.eval, popB]
          rw [Function.update_of_ne (by decide : (Sum.inl .idx2 : StkId) ≠ .inl .maskBits2)]
        have hs₁_idx1 : (bstk ((popB .maskBits2 fun r x => { r with flagBit := x == some true }).eval s) .idx1).length =
            (bstk s .idx1).length := by
          dsimp [bstk, Act.eval, popB]
          rw [Function.update_of_ne (by decide : (Sum.inl .idx1 : StkId) ≠ .inl .maskBits2)]
        have hs₁_mb2 : bstk ((popB .maskBits2 fun r x => { r with flagBit := x == some true }).eval s) .maskBits2 =
            bits.drop ((bstk s .idx2).length + 1) := by
          dsimp [bstk, Act.eval, popB]
          rw [Function.update_self]
          change (bstk s .maskBits2).tail = _
          rw [hmb, hmb_cons]; rfl
        rw [hs₁_idx2, hs₁_idx1] at hvar2
        rw [hs₁_idx2] at hidx2'
        rw [hs₁_mb2] at hmb2' hcb'
        refine ⟨hlt, hw2, hba1, hba2, hmb2', hidx2', by rw [hcb', hmb2'], fun j hj1 hj2 hj3 hj4 hj5 => ?_,
          ⟨cb, cb2, (s.stk (.inl .maskBits2)).head? == some true, fp, fb, lb, ?_⟩⟩
        · rw [hother2 j hj1 hj2 hj3 hj4 hj5]
          dsimp [Act.eval, popB]
          exact Function.update_of_ne hj4 _ _
        · rw [hvar2]; rfl)
      (fun _ _ => le_rfl)
  let μInner : EpState → ℕ := fun s =>
    (bstk s .maskBits2).length + if s.var.curBool.isSome then 1 else 0
  have hInnerLoop (bits : List Bool) :
      Spec (.while innerCond innerBody) (innerInv bits) (innerPost bits)
        (fun s => 1 + 24 * (bits.length + 1) ^ 2 * μInner s) := by
    refine computableWhile (innerInv bits) μInner
      (fun s s' =>
        (bstk s .idx2).length < bits.length ∧
        bstk s' .w2 = [] ∧ bstk s' .boolAux1 = [] ∧ bstk s' .boolAux2 = [] ∧
        bstk s' .maskBits2 = bits.drop ((bstk s .idx2).length + 1) ∧
        bstk s' .idx2 = List.replicate ((bstk s .idx2).length + 1) true ∧
        s'.var.curBool = (bstk s' .maskBits2).head? ∧
        (∀ j, j ≠ .inl .w2 → j ≠ .inl .boolAux1 → j ≠ .inl .boolAux2 →
          j ≠ .inl .maskBits2 → j ≠ .inl .idx2 → s'.stk j = s.stk j) ∧
        ∃ cb cb2 fbit fp fb lb, s'.var =
          { s.var with
            curBool := cb, curBool2 := cb2, flagBit := fbit, flagParity := fp,
            firstBit := fb, lastBit := lb,
            flagOk := s.var.flagOk && pred2 bits (bstk s .idx1).length (bstk s .idx2).length })
      (innerPost bits)
      (fun _ => 23 * (bits.length + 1) ^ 2)
      (fun s => 1 + 24 * (bits.length + 1) ^ 2 * μInner s)
      (hInnerBody bits)
      ?_ ?_
    · intro s s' ⟨hw1, hw1len, hk1, _, _, _, hmb, _, _, _⟩ hc
        ⟨hlt, hw2', hba1', hba2', hmb', hidx2', hcb', hother', cb, cb2, fbit, fp, fb, lb, hvar'⟩
      have hidx_len' : (bstk s' .idx2).length = (bstk s .idx2).length + 1 := by
        rw [hidx2', List.length_replicate]
      have hidx1_eq : bstk s' .idx1 = bstk s .idx1 := by
        change s'.stk (.inl .idx1) = s.stk (.inl .idx1)
        exact hother' (.inl .idx1) (by decide) (by decide) (by decide) (by decide) (by decide)
      have hinv' : innerInv bits s' := by
        refine ⟨?_, ?_, ?_, hw2', hba1', hba2', ?_, ?_, ⟨(bstk s .idx2).length + 1, hidx2'⟩, hcb'⟩
        · change s'.stk (.inl .w1) = decodeW (bstk s' .idx1).length
          rw [hother' (.inl .w1) (by decide) (by decide) (by decide) (by decide) (by decide), hidx1_eq]
          exact hw1
        · change (s'.stk (.inl .w1)).length ≤ bits.length
          rw [hother' (.inl .w1) (by decide) (by decide) (by decide) (by decide) (by decide)]
          exact hw1len
        · rw [hidx1_eq]; exact hk1
        · rw [hidx_len']; exact hmb'
        · rw [hidx_len']; exact hlt
      have hdrop_s : (bstk s .maskBits2).length = bits.length - (bstk s .idx2).length := by
        rw [hmb, List.length_drop]
      have hdrop_s' : (bstk s' .maskBits2).length = bits.length - ((bstk s .idx2).length + 1) := by
        rw [hmb', List.length_drop]
      have hsome : s.var.curBool.isSome = true := hc
      have hμ_lt : μInner s' < μInner s := by
        dsimp [μInner]
        rw [hdrop_s, hdrop_s', hsome]
        cases s'.var.curBool.isSome <;> simp <;> omega
      have hpost : ∀ s'', innerPost bits s' s'' → innerPost bits s s'' := by
        intro s'' ⟨hw2'', hba1'', hba2'', hmb'', hidx2'', hother'', cb'', cb2'', fbit'', fp'', fb'', lb'', hvar''⟩
        refine ⟨hw2'', hba1'', hba2'', hmb'', hidx2'', fun j hj1 hj2 hj3 hj4 hj5 => ?_,
          ⟨cb'', cb2'', fbit'', fp'', fb'', lb'', ?_⟩⟩
        · exact (hother'' j hj1 hj2 hj3 hj4 hj5).trans (hother' j hj1 hj2 hj3 hj4 hj5)
        · rw [hvar'', hvar', hidx_len', hidx1_eq]
          dsimp only
          rw [Bool.and_assoc, ← all_range_sub_cons bits.length (bstk s .idx2).length hlt (pred2 bits (bstk s .idx1).length)]
      have hb : 1 ≤ bits.length := Nat.lt_of_le_of_lt (Nat.zero_le _) hlt
      have hμ_le : μInner s' + 1 ≤ μInner s := hμ_lt
      have htime : 1 + 23 * (bits.length + 1) ^ 2 + (1 + 24 * (bits.length + 1) ^ 2 * μInner s') ≤
          1 + 24 * (bits.length + 1) ^ 2 * μInner s := by
        have hsq : 1 + 23 * (bits.length + 1) ^ 2 + 1 ≤ 24 * (bits.length + 1) ^ 2 := by nlinarith
        nlinarith
      exact ⟨hinv', hμ_lt, hpost, htime⟩
    · intro s ⟨_, _, _, hw2, hba1, hba2, hmb, hle, ⟨k₂, hidx2⟩, hcb⟩ hnc
      have hnone : s.var.curBool = none := by
        cases h : s.var.curBool <;> simp [innerCond, h] at hnc ⊢
      have hmb_nil : bstk s .maskBits2 = [] := by
        rw [hnone] at hcb
        cases h : bstk s .maskBits2 with
        | nil => rfl
        | cons _ _ => rw [h] at hcb; simp at hcb
      have hidx_eq : (bstk s .idx2).length = bits.length := by
        have := congrArg List.length hmb
        rw [hmb_nil, List.length_nil, List.length_drop] at this
        omega
      refine ⟨⟨hw2, hba1, hba2, hmb_nil, ?_, fun _ _ _ _ _ _ => rfl,
          ⟨s.var.curBool, s.var.curBool2, s.var.flagBit, s.var.flagParity, s.var.firstBit, s.var.lastBit, ?_⟩⟩,
        by omega⟩
      · rw [hidx2] at hidx_eq ⊢
        simpa [List.length_replicate] using congrArg (fun n => List.replicate n true) hidx_eq
      · rw [hidx_eq, Nat.sub_self, List.range_zero, List.all_nil, Bool.and_true]
  let thenOuter : EpProg :=
    .seq (decodeWProg .idx1 .w1 revWords)
      (.seq (eqBoolStkProg .w1 .word .boolAux1 .boolAux2)
        (.seq (.act (.load fun r => { r with flagFound := r.flagFound || r.flagEq }))
          (.seq (copyB .maskBits .maskBits2 .boolAux1)
            (.seq (.act (peekB .maskBits2 fun r x => { r with curBool := x }))
              (.seq (.while innerCond innerBody)
                (.seq (clearB .idx2) (clearB .w1)))))))
  have hThenOuter (bits : List Bool) :
      Spec thenOuter
        (fun s => (bstk s .idx1).length < bits.length ∧
          (∃ k₁, bstk s .idx1 = List.replicate k₁ true) ∧
          bstk s .maskBits = bits ∧
          bstk s .w1 = [] ∧ bstk s .w2 = [] ∧
          bstk s .maskBits2 = [] ∧ bstk s .idx2 = [] ∧
          bstk s .boolAux1 = [] ∧ bstk s .boolAux2 = [])
        (fun s s' =>
          bstk s' .w1 = [] ∧ bstk s' .w2 = [] ∧
          bstk s' .maskBits2 = [] ∧ bstk s' .idx2 = [] ∧
          bstk s' .boolAux1 = [] ∧ bstk s' .boolAux2 = [] ∧
          (∀ j, j ≠ .inl .w1 → j ≠ .inl .w2 → j ≠ .inl .maskBits2 → j ≠ .inl .idx2 →
            j ≠ .inl .boolAux1 → j ≠ .inl .boolAux2 → s'.stk j = s.stk j) ∧
          ∃ cb cb2 fbit feq fp fb lb, s'.var =
            { s.var with
              curBool := cb, curBool2 := cb2, flagBit := fbit, flagEq := feq,
              flagParity := fp, firstBit := fb, lastBit := lb,
              flagFound := s.var.flagFound || decide (decodeW (bstk s .idx1).length = bstk s .word),
              flagOk := s.var.flagOk && (List.range bits.length).all (fun idx₂ =>
                pred2 bits (bstk s .idx1).length idx₂) })
        (fun _ => 19 + 18 * bits.length + 16 * (bits.length + 1) ^ 2 + 24 * (bits.length + 1) ^ 3) := by
    have hClears : Spec (.seq (clearB .idx2) (clearB .w1))
        (fun _ => True)
        (fun s s' =>
          bstk s' .idx2 = [] ∧ bstk s' .w1 = [] ∧
          (∀ j, j ≠ .inl .idx2 → j ≠ .inl .w1 → s'.stk j = s.stk j) ∧
          ∃ cb, s'.var = { s.var with curBool := cb })
        (fun s => 4 + 2 * (bstk s .idx2).length + 2 * (bstk s .w1).length) := by
      refine Spec.weaken
        (Spec.seq (clearB_spec .idx2) (clearB_spec .w1)
          (fun _ _ _ _ => trivial)
          (totalTime := fun s => 4 + 2 * (bstk s .idx2).length + 2 * (bstk s .w1).length)
          (fun s s₁ _ ⟨_, hother1, _⟩ => by
            have hw1 : bstk s₁ .w1 = bstk s .w1 := hother1 (.inl .w1) (by decide)
            rw [hw1]; omega))
        (fun _ _ => trivial)
        (fun s s₂ _ ⟨s₁, ⟨hidx1, hother1, hvar1⟩, ⟨hw1_2, hother2, hvar2⟩⟩ => by
          refine ⟨?_, hw1_2, fun j hj1 hj2 => ?_, ⟨none, ?_⟩⟩
          · change s₂.stk (.inl .idx2) = []
            rw [hother2 (.inl .idx2) (by decide)]; exact hidx1
          · exact (hother2 j hj2).trans (hother1 j hj1)
          · rw [hvar2, hvar1])
        (fun _ _ => le_rfl)
    have hLoopClears : Spec (.seq (.while innerCond innerBody) (.seq (clearB .idx2) (clearB .w1)))
        (innerInv bits)
        (fun s s' =>
          bstk s' .w1 = [] ∧ bstk s' .w2 = [] ∧
          bstk s' .maskBits2 = [] ∧ bstk s' .idx2 = [] ∧
          bstk s' .boolAux1 = [] ∧ bstk s' .boolAux2 = [] ∧
          (∀ j, j ≠ .inl .w1 → j ≠ .inl .w2 → j ≠ .inl .maskBits2 → j ≠ .inl .idx2 →
            j ≠ .inl .boolAux1 → j ≠ .inl .boolAux2 → s'.stk j = s.stk j) ∧
          ∃ cb cb2 fbit fp fb lb, s'.var =
            { s.var with
              curBool := cb, curBool2 := cb2, flagBit := fbit, flagParity := fp,
              firstBit := fb, lastBit := lb,
              flagOk := s.var.flagOk && (List.range (bits.length - (bstk s .idx2).length)).all (fun t =>
                pred2 bits (bstk s .idx1).length ((bstk s .idx2).length + t)) })
        (fun s => 5 + 4 * bits.length + 24 * (bits.length + 1) ^ 2 * μInner s) := by
      refine Spec.weaken
        (Spec.seq (hInnerLoop bits) hClears
          (fun _ _ _ _ => trivial)
          (totalTime := fun s => 5 + 4 * bits.length + 24 * (bits.length + 1) ^ 2 * μInner s)
          (fun s s₁ ⟨_, hw1len, _, _, _, _, _, _, _, _⟩ ⟨_, _, _, _, hidx2_1, hother1, _⟩ => by
            have hw1_1 : bstk s₁ .w1 = bstk s .w1 :=
              hother1 (.inl .w1) (by decide) (by decide) (by decide) (by decide) (by decide)
            have hidx_len : (bstk s₁ .idx2).length = bits.length := by
              rw [hidx2_1, List.length_replicate]
            rw [hidx_len, hw1_1]
            omega))
        (fun _ hs => hs)
        (fun s s₂ _ ⟨s₁, ⟨hw2_1, hba1_1, hba2_1, hmb2_1, _, hother1, cb1, cb2_1, fbit1, fp1, fb1, lb1, hvar1⟩,
            ⟨hidx2_2, hw1_2, hother2, cb2, hvar2⟩⟩ => by
          refine ⟨hw1_2, ?_, ?_, hidx2_2, ?_, ?_, fun j hj1 hj2 hj3 hj4 hj5 hj6 => ?_,
            ⟨cb2, cb2_1, fbit1, fp1, fb1, lb1, ?_⟩⟩
          · change s₂.stk (.inl .w2) = []; rw [hother2 (.inl .w2) (by decide) (by decide)]; exact hw2_1
          · change s₂.stk (.inl .maskBits2) = []; rw [hother2 (.inl .maskBits2) (by decide) (by decide)]; exact hmb2_1
          · change s₂.stk (.inl .boolAux1) = []; rw [hother2 (.inl .boolAux1) (by decide) (by decide)]; exact hba1_1
          · change s₂.stk (.inl .boolAux2) = []; rw [hother2 (.inl .boolAux2) (by decide) (by decide)]; exact hba2_1
          · exact (hother2 j hj4 hj1).trans (hother1 j hj2 hj5 hj6 hj3 hj4)
          · rw [hvar2, hvar1])
        (fun _ _ => le_rfl)
    have hPeekLoop : Spec (.seq (.act (peekB .maskBits2 fun r x => { r with curBool := x }))
          (.seq (.while innerCond innerBody) (.seq (clearB .idx2) (clearB .w1))))
        (fun s => bstk s .w1 = decodeW (bstk s .idx1).length ∧
          (bstk s .w1).length ≤ bits.length ∧
          (bstk s .idx1).length < bits.length ∧
          bstk s .w2 = [] ∧ bstk s .boolAux1 = [] ∧ bstk s .boolAux2 = [] ∧
          bstk s .maskBits2 = bits ∧ bstk s .idx2 = [])
        (fun s s' =>
          bstk s' .w1 = [] ∧ bstk s' .w2 = [] ∧
          bstk s' .maskBits2 = [] ∧ bstk s' .idx2 = [] ∧
          bstk s' .boolAux1 = [] ∧ bstk s' .boolAux2 = [] ∧
          (∀ j, j ≠ .inl .w1 → j ≠ .inl .w2 → j ≠ .inl .maskBits2 → j ≠ .inl .idx2 →
            j ≠ .inl .boolAux1 → j ≠ .inl .boolAux2 → s'.stk j = s.stk j) ∧
          ∃ cb cb2 fbit fp fb lb, s'.var =
            { s.var with
              curBool := cb, curBool2 := cb2, flagBit := fbit, flagParity := fp,
              firstBit := fb, lastBit := lb,
              flagOk := s.var.flagOk && (List.range bits.length).all (fun idx₂ =>
                pred2 bits (bstk s .idx1).length idx₂) })
        (fun _ => 6 + 4 * bits.length + 24 * (bits.length + 1) ^ 3) := by
      have hPeek2Act : Spec (.act (peekB .maskBits2 fun r x => { r with curBool := x }))
          (fun s => bstk s .w1 = decodeW (bstk s .idx1).length ∧
            (bstk s .w1).length ≤ bits.length ∧
            (bstk s .idx1).length < bits.length ∧
            bstk s .w2 = [] ∧ bstk s .boolAux1 = [] ∧ bstk s .boolAux2 = [] ∧
            bstk s .maskBits2 = bits ∧ bstk s .idx2 = [])
          (fun s s' => s' = (peekB .maskBits2 fun r x => { r with curBool := x }).eval s)
          (fun _ => 1) :=
        Spec.weaken (Spec.act _) (fun _ _ => trivial) (fun _ _ _ h => h) (fun _ _ => le_rfl)
      refine Spec.weaken
        (Spec.seq hPeek2Act hLoopClears
          (fun s s₁ ⟨hw1, hw1len, hk1, hw2, hba1, hba2, hmb, hidx2⟩ hs₁ => by
            subst hs₁
            refine ⟨hw1, hw1len, hk1, hw2, hba1, hba2, ?_, ?_, ⟨0, hidx2⟩, rfl⟩
            · change bstk s .maskBits2 = bits.drop (bstk s .idx2).length
              rw [hidx2, hmb]; rfl
            · change (bstk s .idx2).length ≤ bits.length
              rw [hidx2]; simp)
          (totalTime := fun _ => 6 + 4 * bits.length + 24 * (bits.length + 1) ^ 3)
          (fun s s₁ ⟨_, _, _, _, _, _, hmb, _⟩ hs₁ => by
            subst hs₁
            have hμ : μInner ((peekB .maskBits2 fun r x => { r with curBool := x }).eval s) ≤ bits.length + 1 := by
              have hmb' : bstk ((peekB .maskBits2 fun r x => { r with curBool := x }).eval s) .maskBits2 = bits := hmb
              have hcb' : ((peekB .maskBits2 fun r x => { r with curBool := x }).eval s).var.curBool = bits.head? := by
                change (bstk s .maskBits2).head? = bits.head?; rw [hmb]
              dsimp only [μInner]
              rw [hmb', hcb']
              cases bits <;> simp
            have hmul : 24 * (bits.length + 1) ^ 2 * μInner ((peekB .maskBits2 fun r x => { r with curBool := x }).eval s) ≤
                24 * (bits.length + 1) ^ 3 := by
              calc 24 * (bits.length + 1) ^ 2 * _ ≤ 24 * (bits.length + 1) ^ 2 * (bits.length + 1) :=
                    Nat.mul_le_mul_left _ hμ
                _ = 24 * (bits.length + 1) ^ 3 := by ring
            omega))
        (fun _ hs => hs)
        (fun s s₂ ⟨_, _, _, _, _, _, _, hidx2⟩ ⟨s₁, hs₁, ⟨hw1', hw2', hmb2', hidx2', hba1', hba2', hother,
            cb, cb2, fbit, fp, fb, lb, hvar⟩⟩ => by
          subst hs₁
          have hidx_len0 : (bstk ((peekB .maskBits2 fun r x => { r with curBool := x }).eval s) .idx2).length = 0 := by
            change (bstk s .idx2).length = 0
            rw [hidx2]; rfl
          refine ⟨hw1', hw2', hmb2', hidx2', hba1', hba2', hother, ⟨cb, cb2, fbit, fp, fb, lb, ?_⟩⟩
          rw [hvar, hidx_len0]
          simp [Act.eval, peekB, bstk])
        (fun _ _ => le_rfl)
    have hCopyPeek : Spec (.seq (copyB .maskBits .maskBits2 .boolAux1)
          (.seq (.act (peekB .maskBits2 fun r x => { r with curBool := x }))
            (.seq (.while innerCond innerBody) (.seq (clearB .idx2) (clearB .w1)))))
        (fun s => bstk s .w1 = decodeW (bstk s .idx1).length ∧
          (bstk s .w1).length ≤ bits.length ∧
          (bstk s .idx1).length < bits.length ∧
          bstk s .maskBits = bits ∧
          bstk s .w2 = [] ∧ bstk s .boolAux1 = [] ∧ bstk s .boolAux2 = [] ∧
          bstk s .maskBits2 = [] ∧ bstk s .idx2 = [])
        (fun s s' =>
          bstk s' .w1 = [] ∧ bstk s' .w2 = [] ∧
          bstk s' .maskBits2 = [] ∧ bstk s' .idx2 = [] ∧
          bstk s' .boolAux1 = [] ∧ bstk s' .boolAux2 = [] ∧
          (∀ j, j ≠ .inl .w1 → j ≠ .inl .w2 → j ≠ .inl .maskBits2 → j ≠ .inl .idx2 →
            j ≠ .inl .boolAux1 → j ≠ .inl .boolAux2 → s'.stk j = s.stk j) ∧
          ∃ cb cb2 fbit fp fb lb, s'.var =
            { s.var with
              curBool := cb, curBool2 := cb2, flagBit := fbit, flagParity := fp,
              firstBit := fb, lastBit := lb,
              flagOk := s.var.flagOk && (List.range bits.length).all (fun idx₂ =>
                pred2 bits (bstk s .idx1).length idx₂) })
        (fun _ => 10 + 10 * bits.length + 24 * (bits.length + 1) ^ 3) := by
      have hCopy : Spec (copyB .maskBits .maskBits2 .boolAux1)
          (fun s => bstk s .w1 = decodeW (bstk s .idx1).length ∧
            (bstk s .w1).length ≤ bits.length ∧
            (bstk s .idx1).length < bits.length ∧
            bstk s .maskBits = bits ∧
            bstk s .w2 = [] ∧ bstk s .boolAux1 = [] ∧ bstk s .boolAux2 = [] ∧
            bstk s .maskBits2 = [] ∧ bstk s .idx2 = [])
          (fun s s₁ =>
            (bstk s .w1 = decodeW (bstk s .idx1).length ∧
              (bstk s .w1).length ≤ bits.length ∧
              (bstk s .idx1).length < bits.length ∧
              bstk s .maskBits = bits ∧
              bstk s .w2 = [] ∧ bstk s .boolAux1 = [] ∧ bstk s .boolAux2 = [] ∧
              bstk s .maskBits2 = [] ∧ bstk s .idx2 = []) ∧
            bstk s₁ .maskBits = bstk s .maskBits ∧
            bstk s₁ .maskBits2 = bstk s .maskBits ++ bstk s .maskBits2 ∧
            bstk s₁ .boolAux1 = [] ∧
            (∀ j, j ≠ .inl .maskBits → j ≠ .inl .maskBits2 → j ≠ .inl .boolAux1 → s₁.stk j = s.stk j) ∧
            s₁.var = { s.var with curBool := none })
          (fun s => 4 + 6 * (bstk s .maskBits).length) :=
        Spec.weaken (copyB_spec .maskBits .maskBits2 .boolAux1 (by decide) (by decide) (by decide))
          (fun _ hs => hs.2.2.2.2.2.1)
          (fun _ _ hs hpost => ⟨hs, hpost⟩)
          (fun _ _ => le_rfl)
      refine Spec.weaken
        (Spec.seq hCopy hPeekLoop
          (fun s s₁ _ ⟨⟨hw1, hw1len, hk1, hmb, hw2, _, hba2, hmb2, hidx2⟩,
              ⟨_, hmb2₁, hba1₁, hother1, _⟩⟩ => by
            have hidx1_1 : bstk s₁ .idx1 = bstk s .idx1 := by
              change s₁.stk (.inl .idx1) = s.stk (.inl .idx1)
              exact hother1 (.inl .idx1) (by decide) (by decide) (by decide)
            refine ⟨?_, ?_, ?_, ?_, hba1₁, ?_, ?_, ?_⟩
            · change s₁.stk (.inl .w1) = decodeW (bstk s₁ .idx1).length
              rw [hother1 (.inl .w1) (by decide) (by decide) (by decide), hidx1_1]; exact hw1
            · change (s₁.stk (.inl .w1)).length ≤ bits.length
              rw [hother1 (.inl .w1) (by decide) (by decide) (by decide)]; exact hw1len
            · rw [hidx1_1]; exact hk1
            · change s₁.stk (.inl .w2) = []; rw [hother1 (.inl .w2) (by decide) (by decide) (by decide)]; exact hw2
            · change s₁.stk (.inl .boolAux2) = []; rw [hother1 (.inl .boolAux2) (by decide) (by decide) (by decide)]; exact hba2
            · rw [hmb2₁, hmb, hmb2, List.append_nil]
            · change s₁.stk (.inl .idx2) = []; rw [hother1 (.inl .idx2) (by decide) (by decide) (by decide)]; exact hidx2)
          (totalTime := fun _ => 10 + 10 * bits.length + 24 * (bits.length + 1) ^ 3)
          (fun s _ ⟨_, _, _, hmb, _, _, _, _, _⟩ _ => by rw [hmb]; omega))
        (fun _ hs => hs)
        (fun s s₂ _ ⟨s₁, ⟨_, ⟨hmb₁, _, _, hother1, hvar1⟩⟩,
            ⟨hw1', hw2', hmb2', hidx2', hba1', hba2', hother2, cb, cb2, fbit, fp, fb, lb, hvar2⟩⟩ => by
          have hidx1_eq : bstk s₁ .idx1 = bstk s .idx1 := by
            change s₁.stk (.inl .idx1) = s.stk (.inl .idx1)
            exact hother1 (.inl .idx1) (by decide) (by decide) (by decide)
          refine ⟨hw1', hw2', hmb2', hidx2', hba1', hba2', fun j hj1 hj2 hj3 hj4 hj5 hj6 => ?_,
            ⟨cb, cb2, fbit, fp, fb, lb, ?_⟩⟩
          · by_cases hjm : j = .inl .maskBits
            · subst hjm
              have hmb2_1 : bstk s₂ .maskBits = bstk s₁ .maskBits :=
                hother2 (.inl .maskBits) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
              exact hmb2_1.trans hmb₁
            · exact (hother2 j hj1 hj2 hj3 hj4 hj5 hj6).trans (hother1 j hjm hj3 hj5)
          · rw [hvar2, hvar1, hidx1_eq])
        (fun _ _ => le_rfl)
    have hLoadCopy : Spec (.seq (.act (.load fun r => { r with flagFound := r.flagFound || r.flagEq }))
          (.seq (copyB .maskBits .maskBits2 .boolAux1)
            (.seq (.act (peekB .maskBits2 fun r x => { r with curBool := x }))
              (.seq (.while innerCond innerBody) (.seq (clearB .idx2) (clearB .w1))))))
        (fun s => bstk s .w1 = decodeW (bstk s .idx1).length ∧
          (bstk s .w1).length ≤ bits.length ∧
          (bstk s .idx1).length < bits.length ∧
          bstk s .maskBits = bits ∧
          bstk s .w2 = [] ∧ bstk s .boolAux1 = [] ∧ bstk s .boolAux2 = [] ∧
          bstk s .maskBits2 = [] ∧ bstk s .idx2 = [])
        (fun s s' =>
          bstk s' .w1 = [] ∧ bstk s' .w2 = [] ∧
          bstk s' .maskBits2 = [] ∧ bstk s' .idx2 = [] ∧
          bstk s' .boolAux1 = [] ∧ bstk s' .boolAux2 = [] ∧
          (∀ j, j ≠ .inl .w1 → j ≠ .inl .w2 → j ≠ .inl .maskBits2 → j ≠ .inl .idx2 →
            j ≠ .inl .boolAux1 → j ≠ .inl .boolAux2 → s'.stk j = s.stk j) ∧
          ∃ cb cb2 fbit fp fb lb, s'.var =
            { s.var with
              curBool := cb, curBool2 := cb2, flagBit := fbit, flagParity := fp,
              firstBit := fb, lastBit := lb,
              flagFound := s.var.flagFound || s.var.flagEq,
              flagOk := s.var.flagOk && (List.range bits.length).all (fun idx₂ =>
                pred2 bits (bstk s .idx1).length idx₂) })
        (fun _ => 11 + 10 * bits.length + 24 * (bits.length + 1) ^ 3) := by
      have hLoadFound : Spec (.act (.load fun r : Reg => { r with flagFound := r.flagFound || r.flagEq }))
          (fun s => bstk s .w1 = decodeW (bstk s .idx1).length ∧
            (bstk s .w1).length ≤ bits.length ∧
            (bstk s .idx1).length < bits.length ∧
            bstk s .maskBits = bits ∧
            bstk s .w2 = [] ∧ bstk s .boolAux1 = [] ∧ bstk s .boolAux2 = [] ∧
            bstk s .maskBits2 = [] ∧ bstk s .idx2 = [])
          (fun s s' => s' = (Act.load fun r : Reg => { r with flagFound := r.flagFound || r.flagEq }).eval s)
          (fun _ => 1) :=
        Spec.weaken (Spec.act _) (fun _ _ => trivial) (fun _ _ _ h => h) (fun _ _ => le_rfl)
      refine Spec.weaken
        (Spec.seq hLoadFound hCopyPeek
          (fun _ _ hs hs₁ => by subst hs₁; exact hs)
          (totalTime := fun _ => 11 + 10 * bits.length + 24 * (bits.length + 1) ^ 3)
          (fun _ _ _ _ => by omega))
        (fun _ hs => hs)
        (fun s s₂ _ ⟨s₁, hs₁, ⟨hw1', hw2', hmb2', hidx2', hba1', hba2', hother, cb, cb2, fbit, fp, fb, lb, hvar⟩⟩ => by
          subst hs₁
          exact ⟨hw1', hw2', hmb2', hidx2', hba1', hba2', hother, ⟨cb, cb2, fbit, fp, fb, lb, hvar⟩⟩)
        (fun _ _ => le_rfl)
    have hEqLoad : Spec (.seq (eqBoolStkProg .w1 .word .boolAux1 .boolAux2)
          (.seq (.act (.load fun r => { r with flagFound := r.flagFound || r.flagEq }))
            (.seq (copyB .maskBits .maskBits2 .boolAux1)
              (.seq (.act (peekB .maskBits2 fun r x => { r with curBool := x }))
                (.seq (.while innerCond innerBody) (.seq (clearB .idx2) (clearB .w1)))))))
        (fun s => bstk s .w1 = decodeW (bstk s .idx1).length ∧
          (bstk s .w1).length ≤ bits.length ∧
          (bstk s .idx1).length < bits.length ∧
          bstk s .maskBits = bits ∧
          bstk s .w2 = [] ∧ bstk s .boolAux1 = [] ∧ bstk s .boolAux2 = [] ∧
          bstk s .maskBits2 = [] ∧ bstk s .idx2 = [])
        (fun s s' =>
          bstk s' .w1 = [] ∧ bstk s' .w2 = [] ∧
          bstk s' .maskBits2 = [] ∧ bstk s' .idx2 = [] ∧
          bstk s' .boolAux1 = [] ∧ bstk s' .boolAux2 = [] ∧
          (∀ j, j ≠ .inl .w1 → j ≠ .inl .w2 → j ≠ .inl .maskBits2 → j ≠ .inl .idx2 →
            j ≠ .inl .boolAux1 → j ≠ .inl .boolAux2 → s'.stk j = s.stk j) ∧
          ∃ cb cb2 fbit feq fp fb lb, s'.var =
            { s.var with
              curBool := cb, curBool2 := cb2, flagBit := fbit, flagEq := feq,
              flagParity := fp, firstBit := fb, lastBit := lb,
              flagFound := s.var.flagFound || decide (decodeW (bstk s .idx1).length = bstk s .word),
              flagOk := s.var.flagOk && (List.range bits.length).all (fun idx₂ =>
                pred2 bits (bstk s .idx1).length idx₂) })
        (fun _ => 19 + 18 * bits.length + 24 * (bits.length + 1) ^ 3) := by
      have heq : Spec (eqBoolStkProg .w1 .word .boolAux1 .boolAux2)
          (fun s => bstk s .w1 = decodeW (bstk s .idx1).length ∧
            (bstk s .w1).length ≤ bits.length ∧
            (bstk s .idx1).length < bits.length ∧
            bstk s .maskBits = bits ∧
            bstk s .w2 = [] ∧ bstk s .boolAux1 = [] ∧ bstk s .boolAux2 = [] ∧
            bstk s .maskBits2 = [] ∧ bstk s .idx2 = [])
          (fun s s₁ =>
            (bstk s .w1 = decodeW (bstk s .idx1).length ∧
              (bstk s .w1).length ≤ bits.length ∧
              (bstk s .idx1).length < bits.length ∧
              bstk s .maskBits = bits ∧
              bstk s .w2 = [] ∧ bstk s .boolAux1 = [] ∧ bstk s .boolAux2 = [] ∧
              bstk s .maskBits2 = [] ∧ bstk s .idx2 = []) ∧
            bstk s₁ .boolAux1 = [] ∧
            bstk s₁ .boolAux2 = [] ∧
            (∀ j, j ≠ .inl .boolAux1 → j ≠ .inl .boolAux2 → s₁.stk j = s.stk j) ∧
            ∃ cb2, s₁.var =
              { s.var with curBool := none, curBool2 := cb2, flagEq := decide (bstk s .w1 = bstk s .word) })
          (fun s => 8 + 8 * (bstk s .w1).length) :=
        Spec.weaken (eqBoolStkProg_spec .w1 .word .boolAux1 .boolAux2
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          (fun _ hs => ⟨hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1⟩)
          (fun _ _ hs hpost => ⟨hs, hpost⟩)
          (fun _ _ => le_rfl)
      refine Spec.weaken
        (Spec.seq heq hLoadCopy
          (fun s s₁ _ ⟨⟨hw1, hw1len, hk1, hmb, hw2, _, _, hmb2, hidx2⟩, ⟨hba1₁, hba2₁, hother1, _⟩⟩ => by
            have hidx1_1 : bstk s₁ .idx1 = bstk s .idx1 := by
              change s₁.stk (.inl .idx1) = s.stk (.inl .idx1)
              exact hother1 (.inl .idx1) (by decide) (by decide)
            refine ⟨?_, ?_, ?_, ?_, ?_, hba1₁, hba2₁, ?_, ?_⟩
            · change s₁.stk (.inl .w1) = decodeW (bstk s₁ .idx1).length
              rw [hother1 (.inl .w1) (by decide) (by decide), hidx1_1]; exact hw1
            · change (s₁.stk (.inl .w1)).length ≤ bits.length
              rw [hother1 (.inl .w1) (by decide) (by decide)]; exact hw1len
            · rw [hidx1_1]; exact hk1
            · change s₁.stk (.inl .maskBits) = bits; rw [hother1 (.inl .maskBits) (by decide) (by decide)]; exact hmb
            · change s₁.stk (.inl .w2) = []; rw [hother1 (.inl .w2) (by decide) (by decide)]; exact hw2
            · change s₁.stk (.inl .maskBits2) = []; rw [hother1 (.inl .maskBits2) (by decide) (by decide)]; exact hmb2
            · change s₁.stk (.inl .idx2) = []; rw [hother1 (.inl .idx2) (by decide) (by decide)]; exact hidx2)
          (totalTime := fun _ => 19 + 18 * bits.length + 24 * (bits.length + 1) ^ 3)
          (fun s _ ⟨_, hw1len, _, _, _, _, _, _, _⟩ _ => by omega))
        (fun _ hs => hs)
        (fun s s₂ _ ⟨s₁, ⟨⟨hw1, _, _, _, _, _, _, _, _⟩, ⟨_, _, hother1, cb2₁, hvar1⟩⟩,
            ⟨hw1', hw2', hmb2', hidx2', hba1', hba2', hother2, cb, cb2, fbit, fp, fb, lb, hvar2⟩⟩ => by
          have hidx1_eq : bstk s₁ .idx1 = bstk s .idx1 := by
            change s₁.stk (.inl .idx1) = s.stk (.inl .idx1)
            exact hother1 (.inl .idx1) (by decide) (by decide)
          have hword_eq : bstk s₁ .word = bstk s .word := by
            change s₁.stk (.inl .word) = s.stk (.inl .word)
            exact hother1 (.inl .word) (by decide) (by decide)
          refine ⟨hw1', hw2', hmb2', hidx2', hba1', hba2', fun j hj1 hj2 hj3 hj4 hj5 hj6 => ?_,
            ⟨cb, cb2, fbit, decide (bstk s .w1 = bstk s .word), fp, fb, lb, ?_⟩⟩
          · exact (hother2 j hj1 hj2 hj3 hj4 hj5 hj6).trans (hother1 j hj5 hj6)
          · rw [hvar2, hvar1, hidx1_eq, hw1])
        (fun _ _ => le_rfl)
    have hdec : Spec (decodeWProg .idx1 .w1 revWords)
        (fun s => (bstk s .idx1).length < bits.length ∧
          (∃ k₁, bstk s .idx1 = List.replicate k₁ true) ∧
          bstk s .maskBits = bits ∧
          bstk s .w1 = [] ∧ bstk s .w2 = [] ∧
          bstk s .maskBits2 = [] ∧ bstk s .idx2 = [] ∧
          bstk s .boolAux1 = [] ∧ bstk s .boolAux2 = [])
        (fun s s₁ =>
          ((bstk s .idx1).length < bits.length ∧
            (∃ k₁, bstk s .idx1 = List.replicate k₁ true) ∧
            bstk s .maskBits = bits ∧
            bstk s .w1 = [] ∧ bstk s .w2 = [] ∧
            bstk s .maskBits2 = [] ∧ bstk s .idx2 = [] ∧
            bstk s .boolAux1 = [] ∧ bstk s .boolAux2 = []) ∧
          bstk s₁ .w1 = decodeW (bstk s .idx1).length ∧
          (bstk s₁ .w1).length ≤ (bstk s .idx1).length ∧
          bstk s₁ .boolAux1 = [] ∧
          bstk s₁ .boolAux2 = [] ∧
          (∀ j, j ≠ .inl .w1 → j ≠ .inl .boolAux1 → j ≠ .inl .boolAux2 → s₁.stk j = s.stk j) ∧
          ∃ p, s₁.var = { s.var with curBool := none, flagParity := p })
        (fun s => 16 * ((bstk s .idx1).length + 2) ^ 2) :=
      Spec.weaken (decodeWProg_spec .idx1 .w1 revWords
          (by decide) (by decide) (by decide) (by decide) (by decide))
        (fun _ ⟨_, hk1, _, hw1, _, _, _, hba1, hba2⟩ => ⟨hk1, hw1, hba1, hba2⟩)
        (fun _ _ hs hpost => ⟨hs, hpost⟩)
        (fun _ _ => le_rfl)
    refine Spec.weaken
      (Spec.seq hdec hEqLoad
        (fun s s₁ _ ⟨⟨hlt, _, hmb, _, hw2, hmb2, hidx2, _, _⟩,
            ⟨hw1₁, hw1len₁, hba1₁, hba2₁, hother1, _⟩⟩ => by
          have hidx1_1 : bstk s₁ .idx1 = bstk s .idx1 := by
            change s₁.stk (.inl .idx1) = s.stk (.inl .idx1)
            exact hother1 (.inl .idx1) (by decide) (by decide) (by decide)
          refine ⟨?_, ?_, ?_, ?_, ?_, hba1₁, hba2₁, ?_, ?_⟩
          · rw [hidx1_1]; exact hw1₁
          · exact le_trans hw1len₁ (Nat.le_of_lt hlt)
          · rw [hidx1_1]; exact hlt
          · change s₁.stk (.inl .maskBits) = bits; rw [hother1 (.inl .maskBits) (by decide) (by decide) (by decide)]; exact hmb
          · change s₁.stk (.inl .w2) = []; rw [hother1 (.inl .w2) (by decide) (by decide) (by decide)]; exact hw2
          · change s₁.stk (.inl .maskBits2) = []; rw [hother1 (.inl .maskBits2) (by decide) (by decide) (by decide)]; exact hmb2
          · change s₁.stk (.inl .idx2) = []; rw [hother1 (.inl .idx2) (by decide) (by decide) (by decide)]; exact hidx2)
        (totalTime := fun _ => 19 + 18 * bits.length + 16 * (bits.length + 1) ^ 2 + 24 * (bits.length + 1) ^ 3)
        (fun s _ ⟨hlt, _, _, _, _, _, _, _, _⟩ _ => by
          have h1 : 16 * ((bstk s .idx1).length + 2) ^ 2 ≤ 16 * (bits.length + 1) ^ 2 := by nlinarith
          omega))
      (fun _ hs => hs)
      (fun s s₂ _ ⟨s₁, ⟨_, ⟨_, _, _, _, hother1, p, hvar1⟩⟩,
          ⟨hw1', hw2', hmb2', hidx2', hba1', hba2', hother2, cb, cb2, fbit, feq, fp, fb, lb, hvar2⟩⟩ => by
        have hidx1_eq : bstk s₁ .idx1 = bstk s .idx1 := by
          change s₁.stk (.inl .idx1) = s.stk (.inl .idx1)
          exact hother1 (.inl .idx1) (by decide) (by decide) (by decide)
        have hword_eq : bstk s₁ .word = bstk s .word := by
          change s₁.stk (.inl .word) = s.stk (.inl .word)
          exact hother1 (.inl .word) (by decide) (by decide) (by decide)
        refine ⟨hw1', hw2', hmb2', hidx2', hba1', hba2', fun j hj1 hj2 hj3 hj4 hj5 hj6 => ?_,
          ⟨cb, cb2, fbit, feq, fp, fb, lb, ?_⟩⟩
        · exact (hother2 j hj1 hj2 hj3 hj4 hj5 hj6).trans (hother1 j hj1 hj5 hj6)
        · rw [hvar2, hvar1, hidx1_eq, hword_eq])
      (fun _ _ => le_rfl)
  let outerCond : Reg → Bool := fun r => r.curBool.isSome
  let outerIte : EpProg := .ite (fun r => r.flagBit) thenOuter (.act .nop)
  let outerBody : EpProg :=
    .seq (.act (popB .maskBits1 fun r x => { r with flagBit := x == some true }))
      (.seq outerIte
        (.seq (.act (pushB .idx1 fun _ => true))
          (.act (peekB .maskBits1 fun r x => { r with curBool := x }))))
  let outerInv (bits : List Bool) : EpState → Prop := fun s =>
    bstk s .maskBits = bits ∧
    bstk s .maskBits1 = bits.drop (bstk s .idx1).length ∧
    (bstk s .idx1).length ≤ bits.length ∧
    (∃ k₁, bstk s .idx1 = List.replicate k₁ true) ∧
    s.var.curBool = (bstk s .maskBits1).head? ∧
    bstk s .w1 = [] ∧ bstk s .w2 = [] ∧
    bstk s .maskBits2 = [] ∧ bstk s .idx2 = [] ∧
    bstk s .boolAux1 = [] ∧ bstk s .boolAux2 = []
  let pred1F (bits targetWord : List Bool) (idx₁ : ℕ) : Bool :=
    bits[idx₁]! && decide (decodeW idx₁ = targetWord)
  let pred1O (bits : List Bool) (idx₁ : ℕ) : Bool :=
    !bits[idx₁]! || (List.range bits.length).all (fun idx₂ => pred2 bits idx₁ idx₂)
  let outerPost (bits : List Bool) : EpState → EpState → Prop := fun s s' =>
    bstk s' .maskBits1 = [] ∧
    bstk s' .idx1 = List.replicate bits.length true ∧
    bstk s' .w1 = [] ∧ bstk s' .w2 = [] ∧
    bstk s' .maskBits2 = [] ∧ bstk s' .idx2 = [] ∧
    bstk s' .boolAux1 = [] ∧ bstk s' .boolAux2 = [] ∧
    (∀ j, j ≠ .inl .maskBits1 → j ≠ .inl .idx1 → j ≠ .inl .w1 → j ≠ .inl .w2 →
      j ≠ .inl .maskBits2 → j ≠ .inl .idx2 → j ≠ .inl .boolAux1 → j ≠ .inl .boolAux2 →
      s'.stk j = s.stk j) ∧
    ∃ cb cb2 fbit feq fp fb lb, s'.var =
      { s.var with
        curBool := cb, curBool2 := cb2, flagBit := fbit, flagEq := feq,
        flagParity := fp, firstBit := fb, lastBit := lb,
        flagFound := (s.var.flagFound ||
          (List.range (bits.length - (bstk s .idx1).length)).any (fun t =>
            pred1F bits (bstk s .word) ((bstk s .idx1).length + t))),
        flagOk := (s.var.flagOk &&
          (List.range (bits.length - (bstk s .idx1).length)).all (fun t =>
            pred1O bits ((bstk s .idx1).length + t))) }
  have hOuterBody (bits : List Bool) :
      Spec outerBody
        (fun s => outerInv bits s ∧ outerCond s.var = true)
        (fun s s' =>
          (bstk s .idx1).length < bits.length ∧
          bstk s' .maskBits1 = bits.drop ((bstk s .idx1).length + 1) ∧
          bstk s' .idx1 = List.replicate ((bstk s .idx1).length + 1) true ∧
          s'.var.curBool = (bstk s' .maskBits1).head? ∧
          bstk s' .w1 = [] ∧ bstk s' .w2 = [] ∧
          bstk s' .maskBits2 = [] ∧ bstk s' .idx2 = [] ∧
          bstk s' .boolAux1 = [] ∧ bstk s' .boolAux2 = [] ∧
          (∀ j, j ≠ .inl .maskBits1 → j ≠ .inl .idx1 → j ≠ .inl .w1 → j ≠ .inl .w2 →
            j ≠ .inl .maskBits2 → j ≠ .inl .idx2 → j ≠ .inl .boolAux1 → j ≠ .inl .boolAux2 →
            s'.stk j = s.stk j) ∧
          ∃ cb cb2 fbit feq fp fb lb, s'.var =
            { s.var with
              curBool := cb, curBool2 := cb2, flagBit := fbit, flagEq := feq,
              flagParity := fp, firstBit := fb, lastBit := lb,
              flagFound := s.var.flagFound || pred1F bits (bstk s .word) (bstk s .idx1).length,
              flagOk := s.var.flagOk && pred1O bits (bstk s .idx1).length })
        (fun _ => 39 * (bits.length + 1) ^ 3) := by
    have hPop : Spec (.act (popB .maskBits1 fun r x => { r with flagBit := x == some true }))
        (fun s => outerInv bits s ∧ outerCond s.var = true)
        (fun s s₁ =>
          outerInv bits s ∧
          (bstk s .idx1).length < bits.length ∧
          s₁ = (popB .maskBits1 fun r x => { r with flagBit := x == some true }).eval s)
        (fun _ => 1) :=
      Spec.weaken (Spec.act _) (fun _ _ => trivial)
        (fun s _ ⟨hinv, hcond⟩ hs₁ => by
          have hsome : ((bits.drop (bstk s .idx1).length).head?).isSome = true := by
            simpa [outerCond, hinv.2.2.2.2.1, hinv.2.1] using hcond
          exact ⟨hinv, (drop_cons_of_head?_some bits (bstk s .idx1).length hsome).1, hs₁⟩)
        (fun _ _ => le_rfl)
    have hIte : Spec outerIte
        (fun s => (bstk s .idx1).length < bits.length ∧
          (∃ k₁, bstk s .idx1 = List.replicate k₁ true) ∧
          bstk s .maskBits = bits ∧
          bstk s .w1 = [] ∧ bstk s .w2 = [] ∧
          bstk s .maskBits2 = [] ∧ bstk s .idx2 = [] ∧
          bstk s .boolAux1 = [] ∧ bstk s .boolAux2 = [] ∧
          s.var.flagBit = bits[(bstk s .idx1).length]!)
        (fun s s' =>
          bstk s' .w1 = [] ∧ bstk s' .w2 = [] ∧
          bstk s' .maskBits2 = [] ∧ bstk s' .idx2 = [] ∧
          bstk s' .boolAux1 = [] ∧ bstk s' .boolAux2 = [] ∧
          (∀ j, j ≠ .inl .w1 → j ≠ .inl .w2 → j ≠ .inl .maskBits2 → j ≠ .inl .idx2 →
            j ≠ .inl .boolAux1 → j ≠ .inl .boolAux2 → s'.stk j = s.stk j) ∧
          ∃ cb cb2 fbit feq fp fb lb, s'.var =
            { s.var with
              curBool := cb, curBool2 := cb2, flagBit := fbit, flagEq := feq,
              flagParity := fp, firstBit := fb, lastBit := lb,
              flagFound := s.var.flagFound || pred1F bits (bstk s .word) (bstk s .idx1).length,
              flagOk := s.var.flagOk && pred1O bits (bstk s .idx1).length })
        (fun _ => 20 + 18 * bits.length + 16 * (bits.length + 1) ^ 2 + 24 * (bits.length + 1) ^ 3) := by
      refine Spec.iteBounds
        (Spec.weaken (hThenOuter bits)
          (fun _ ⟨h, _⟩ => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
            h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1⟩)
          (fun s s' ⟨⟨_, _, _, _, _, _, _, _, _, hfb⟩, hc⟩
              ⟨hw1', hw2', hmb2', hidx2', hba1', hba2', hother, cb, cb2, fbit, feq, fp, fb, lb, hvar⟩ => by
            have hbit : bits[(bstk s .idx1).length]! = true := by rw [← hfb]; exact hc
            refine ⟨hw1', hw2', hmb2', hidx2', hba1', hba2', hother, cb, cb2, fbit, feq, fp, fb, lb, ?_⟩
            dsimp only [pred1F, pred1O]
            rw [hbit]
            simp only [Bool.true_and, Bool.not_true, Bool.false_or]
            exact hvar)
          (fun _ _ => le_rfl))
        (Spec.weaken (Spec.act .nop) (fun _ _ => trivial)
          (fun s s' ⟨⟨_, _, _, hw1, hw2, hmb2, hidx2, hba1, hba2, hfb⟩, hnc⟩ heq => by
            rw [heq]; dsimp [Act.eval]
            have hbit : bits[(bstk s .idx1).length]! = false := by
              cases h : bits[(bstk s .idx1).length]!
              · rfl
              · rw [h] at hfb; rw [hfb] at hnc; simp at hnc
            refine ⟨hw1, hw2, hmb2, hidx2, hba1, hba2, fun _ _ _ _ _ _ _ => rfl,
              s.var.curBool, s.var.curBool2, s.var.flagBit, s.var.flagEq, s.var.flagParity,
              s.var.firstBit, s.var.lastBit, ?_⟩
            simp only [pred1F, pred1O, hbit, Bool.false_and, Bool.or_false,
              Bool.not_false, Bool.true_or, Bool.and_true])
          (fun _ _ => le_rfl))
        _ (fun _ => 20 + 18 * bits.length + 16 * (bits.length + 1) ^ 2 + 24 * (bits.length + 1) ^ 3)
        (fun _ _ _ _ h => h)
        (fun _ _ _ _ h => h)
        (fun _ _ _ => by omega)
        (fun _ _ _ => by omega)
    have hTail : Spec (.seq (.act (pushB .idx1 fun _ => true))
          (.act (peekB .maskBits1 fun r x => { r with curBool := x })))
        (fun _ => True)
        (fun s s' => s' =
          ⟨{ s.var with curBool := (bstk s .maskBits1).head? },
            Function.update s.stk (.inl .idx1) (true :: bstk s .idx1)⟩)
        (fun _ => 2) := by
      refine Spec.weaken
        (Spec.seq (Spec.act (pushB .idx1 fun _ => true))
          (Spec.act (peekB .maskBits1 fun r x => { r with curBool := x }))
          (fun _ _ _ _ => trivial) (totalTime := fun _ => 2) (fun _ _ _ _ => le_rfl))
        (fun _ _ => trivial)
        (fun s s₂ _ ⟨s₁, hs₁, hs₂⟩ => by
          subst hs₂; subst hs₁
          simp [Act.eval, pushB, peekB, bstk])
        (fun _ _ => le_rfl)
    have hIteTail : Spec (.seq outerIte
          (.seq (.act (pushB .idx1 fun _ => true))
            (.act (peekB .maskBits1 fun r x => { r with curBool := x }))))
        (fun s => (bstk s .idx1).length < bits.length ∧
          (∃ k₁, bstk s .idx1 = List.replicate k₁ true) ∧
          bstk s .maskBits = bits ∧
          bstk s .w1 = [] ∧ bstk s .w2 = [] ∧
          bstk s .maskBits2 = [] ∧ bstk s .idx2 = [] ∧
          bstk s .boolAux1 = [] ∧ bstk s .boolAux2 = [] ∧
          s.var.flagBit = bits[(bstk s .idx1).length]!)
        (fun s s' =>
          bstk s' .maskBits1 = bstk s .maskBits1 ∧
          bstk s' .idx1 = List.replicate ((bstk s .idx1).length + 1) true ∧
          s'.var.curBool = (bstk s .maskBits1).head? ∧
          bstk s' .w1 = [] ∧ bstk s' .w2 = [] ∧
          bstk s' .maskBits2 = [] ∧ bstk s' .idx2 = [] ∧
          bstk s' .boolAux1 = [] ∧ bstk s' .boolAux2 = [] ∧
          (∀ j, j ≠ .inl .maskBits1 → j ≠ .inl .idx1 → j ≠ .inl .w1 → j ≠ .inl .w2 →
            j ≠ .inl .maskBits2 → j ≠ .inl .idx2 → j ≠ .inl .boolAux1 → j ≠ .inl .boolAux2 →
            s'.stk j = s.stk j) ∧
          ∃ cb cb2 fbit feq fp fb lb, s'.var =
            { s.var with
              curBool := cb, curBool2 := cb2, flagBit := fbit, flagEq := feq,
              flagParity := fp, firstBit := fb, lastBit := lb,
              flagFound := s.var.flagFound || pred1F bits (bstk s .word) (bstk s .idx1).length,
              flagOk := s.var.flagOk && pred1O bits (bstk s .idx1).length })
        (fun _ => 22 + 18 * bits.length + 16 * (bits.length + 1) ^ 2 + 24 * (bits.length + 1) ^ 3) := by
      refine Spec.weaken
        (Spec.seq hIte hTail (fun _ _ _ _ => trivial)
          (totalTime := fun _ => 22 + 18 * bits.length + 16 * (bits.length + 1) ^ 2 + 24 * (bits.length + 1) ^ 3)
          (fun _ _ _ _ => by omega))
        (fun _ hs => hs)
        (fun s s₂ ⟨_, ⟨k₁, hk1⟩, _, _, _, _, _, _, _, _⟩
            ⟨s₁, ⟨hw1', hw2', hmb2', hidx2', hba1', hba2', hother1, cb, cb2, fbit, feq, fp, fb, lb, hvar1⟩, hs₂⟩ => by
          subst hs₂
          have hmb1_eq : bstk s₁ .maskBits1 = bstk s .maskBits1 := by
            change s₁.stk (.inl .maskBits1) = s.stk (.inl .maskBits1)
            exact hother1 (.inl .maskBits1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          have hs_idx1 : bstk s₁ .idx1 = bstk s .idx1 := by
            change s₁.stk (.inl .idx1) = s.stk (.inl .idx1)
            exact hother1 (.inl .idx1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          have hidx1_eq : bstk s₁ .idx1 = List.replicate (bstk s .idx1).length true := by
            rw [hs_idx1, hk1, List.length_replicate]
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun j hj1 hj2 hj3 hj4 hj5 hj6 hj7 hj8 => ?_,
            ⟨(bstk s .maskBits1).head?, cb2, fbit, feq, fp, fb, lb, ?_⟩⟩
          · dsimp [bstk]; rw [Function.update_of_ne (by decide : (Sum.inl .maskBits1 : StkId) ≠ .inl .idx1)]; exact hmb1_eq
          · change true :: bstk s₁ .idx1 = List.replicate ((bstk s .idx1).length + 1) true
            rw [hidx1_eq, List.replicate_succ]
          · rw [hmb1_eq]
          · dsimp [bstk]; rw [Function.update_of_ne (by decide : (Sum.inl .w1 : StkId) ≠ .inl .idx1)]; exact hw1'
          · dsimp [bstk]; rw [Function.update_of_ne (by decide : (Sum.inl .w2 : StkId) ≠ .inl .idx1)]; exact hw2'
          · dsimp [bstk]; rw [Function.update_of_ne (by decide : (Sum.inl .maskBits2 : StkId) ≠ .inl .idx1)]; exact hmb2'
          · dsimp [bstk]; rw [Function.update_of_ne (by decide : (Sum.inl .idx2 : StkId) ≠ .inl .idx1)]; exact hidx2'
          · dsimp [bstk]; rw [Function.update_of_ne (by decide : (Sum.inl .boolAux1 : StkId) ≠ .inl .idx1)]; exact hba1'
          · dsimp [bstk]; rw [Function.update_of_ne (by decide : (Sum.inl .boolAux2 : StkId) ≠ .inl .idx1)]; exact hba2'
          · dsimp only; rw [Function.update_of_ne hj2, hother1 j hj3 hj4 hj5 hj6 hj7 hj8]
          · rw [hvar1, hmb1_eq])
        (fun _ _ => le_rfl)
    refine Spec.weaken
      (Spec.seq hPop hIteTail
        (fun s s₁ _ ⟨hinv, hlt, hs₁⟩ => by
          subst hs₁
          obtain ⟨hmb, hmb1, _, ⟨k₁, hidx1⟩, _, hw1, hw2, hmb2, hidx2, hba1, hba2⟩ := hinv
          have hdrop_ne : bits.drop (bstk s .idx1).length ≠ [] := by
            intro hemp
            have := congrArg List.length hemp
            simp only [List.length_drop, List.length_nil] at this
            omega
          have hmb1_cons := (drop_cons_of_head?_some bits (bstk s .idx1).length (by
            cases h : bits.drop (bstk s .idx1).length with
            | nil => exact absurd h hdrop_ne
            | cons _ _ => rfl)).2
          refine ⟨?_, ⟨k₁, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · dsimp [bstk, Act.eval, popB]; rw [Function.update_of_ne (by decide : (Sum.inl .idx1 : StkId) ≠ .inl .maskBits1)]; exact hlt
          · dsimp [bstk, Act.eval, popB]; rw [Function.update_of_ne (by decide : (Sum.inl .idx1 : StkId) ≠ .inl .maskBits1)]; exact hidx1
          · dsimp [bstk, Act.eval, popB]; rw [Function.update_of_ne (by decide : (Sum.inl .maskBits : StkId) ≠ .inl .maskBits1)]; exact hmb
          · dsimp [bstk, Act.eval, popB]; rw [Function.update_of_ne (by decide : (Sum.inl .w1 : StkId) ≠ .inl .maskBits1)]; exact hw1
          · dsimp [bstk, Act.eval, popB]; rw [Function.update_of_ne (by decide : (Sum.inl .w2 : StkId) ≠ .inl .maskBits1)]; exact hw2
          · dsimp [bstk, Act.eval, popB]; rw [Function.update_of_ne (by decide : (Sum.inl .maskBits2 : StkId) ≠ .inl .maskBits1)]; exact hmb2
          · dsimp [bstk, Act.eval, popB]; rw [Function.update_of_ne (by decide : (Sum.inl .idx2 : StkId) ≠ .inl .maskBits1)]; exact hidx2
          · dsimp [bstk, Act.eval, popB]; rw [Function.update_of_ne (by decide : (Sum.inl .boolAux1 : StkId) ≠ .inl .maskBits1)]; exact hba1
          · dsimp [bstk, Act.eval, popB]; rw [Function.update_of_ne (by decide : (Sum.inl .boolAux2 : StkId) ≠ .inl .maskBits1)]; exact hba2
          · dsimp [Act.eval, popB, bstk]
            rw [Function.update_of_ne (by decide : (Sum.inl .idx1 : StkId) ≠ .inl .maskBits1)]
            have hmb1_head : (bstk s .maskBits1).head? = some (bits[(bstk s .idx1).length]!) := by
              rw [hmb1, hmb1_cons]; rfl
            rw [hmb1_head]
            cases (bits[(bstk s .idx1).length]!) <;> rfl)
        (totalTime := fun _ => 39 * (bits.length + 1) ^ 3)
        (fun s _ _ ⟨_, hlt, _⟩ => by
          have hb : 1 ≤ bits.length := Nat.lt_of_le_of_lt (Nat.zero_le _) hlt
          nlinarith))
      (fun _ hs => hs)
      (fun s s₂ _ ⟨s₁, ⟨hinv, hlt, hs₁⟩, ⟨hmb1', hidx1', hcb', hw1', hw2', hmb2', hidx2', hba1', hba2', hother2,
          cb, cb2, fbit, feq, fp, fb, lb, hvar2⟩⟩ => by
        subst hs₁
        obtain ⟨_, hmb1, _, _, _, _, _, _, _, _, _⟩ := hinv
        have hdrop_ne : bits.drop (bstk s .idx1).length ≠ [] := by
          intro hemp
          have := congrArg List.length hemp
          simp only [List.length_drop, List.length_nil] at this
          omega
        have hmb1_cons := (drop_cons_of_head?_some bits (bstk s .idx1).length (by
          cases h : bits.drop (bstk s .idx1).length with
          | nil => exact absurd h hdrop_ne
          | cons _ _ => rfl)).2
        have hs₁_idx1 : (bstk ((popB .maskBits1 fun r x => { r with flagBit := x == some true }).eval s) .idx1).length =
            (bstk s .idx1).length := by
          dsimp [bstk, Act.eval, popB]; rw [Function.update_of_ne (by decide : (Sum.inl .idx1 : StkId) ≠ .inl .maskBits1)]
        have hs₁_word : (bstk ((popB .maskBits1 fun r x => { r with flagBit := x == some true }).eval s) .word) =
            bstk s .word := by
          dsimp [bstk, Act.eval, popB]; rw [Function.update_of_ne (by decide : (Sum.inl .word : StkId) ≠ .inl .maskBits1)]
        have hs₁_mb1 : bstk ((popB .maskBits1 fun r x => { r with flagBit := x == some true }).eval s) .maskBits1 =
            bits.drop ((bstk s .idx1).length + 1) := by
          dsimp [bstk, Act.eval, popB]; rw [Function.update_self]; change (bstk s .maskBits1).tail = _; rw [hmb1, hmb1_cons]; rfl
        rw [hs₁_idx1] at hidx1' hvar2
        rw [hs₁_word] at hvar2
        rw [hs₁_mb1] at hmb1' hcb'
        refine ⟨hlt, hmb1', hidx1', by rw [hcb', hmb1'], hw1', hw2', hmb2', hidx2', hba1', hba2',
          fun j hj1 hj2 hj3 hj4 hj5 hj6 hj7 hj8 => ?_,
          ⟨cb, cb2, fbit, feq, fp, fb, lb, ?_⟩⟩
        · rw [hother2 j hj1 hj2 hj3 hj4 hj5 hj6 hj7 hj8]
          dsimp [Act.eval, popB]; exact Function.update_of_ne hj1 _ _
        · rw [hvar2]; rfl)
      (fun _ _ => le_rfl)
  let μOuter : EpState → ℕ := fun s =>
    (bstk s .maskBits1).length + if s.var.curBool.isSome then 1 else 0
  have hOuterLoop (bits : List Bool) :
      Spec (.while outerCond outerBody) (outerInv bits) (outerPost bits)
        (fun s => 1 + 40 * (bits.length + 1) ^ 3 * μOuter s) := by
    refine computableWhile (outerInv bits) μOuter
      (fun s s' =>
        (bstk s .idx1).length < bits.length ∧
        bstk s' .maskBits1 = bits.drop ((bstk s .idx1).length + 1) ∧
        bstk s' .idx1 = List.replicate ((bstk s .idx1).length + 1) true ∧
        s'.var.curBool = (bstk s' .maskBits1).head? ∧
        bstk s' .w1 = [] ∧ bstk s' .w2 = [] ∧
        bstk s' .maskBits2 = [] ∧ bstk s' .idx2 = [] ∧
        bstk s' .boolAux1 = [] ∧ bstk s' .boolAux2 = [] ∧
        (∀ j, j ≠ .inl .maskBits1 → j ≠ .inl .idx1 → j ≠ .inl .w1 → j ≠ .inl .w2 →
          j ≠ .inl .maskBits2 → j ≠ .inl .idx2 → j ≠ .inl .boolAux1 → j ≠ .inl .boolAux2 →
          s'.stk j = s.stk j) ∧
        ∃ cb cb2 fbit feq fp fb lb, s'.var =
          { s.var with
            curBool := cb, curBool2 := cb2, flagBit := fbit, flagEq := feq,
            flagParity := fp, firstBit := fb, lastBit := lb,
            flagFound := s.var.flagFound || pred1F bits (bstk s .word) (bstk s .idx1).length,
            flagOk := s.var.flagOk && pred1O bits (bstk s .idx1).length })
      (outerPost bits)
      (fun _ => 39 * (bits.length + 1) ^ 3)
      (fun s => 1 + 40 * (bits.length + 1) ^ 3 * μOuter s)
      (hOuterBody bits)
      ?_ ?_
    · intro s s' ⟨hmb, hmb1, _, _, _, _, _, _, _, _, _⟩ hc
        ⟨hlt, hmb1', hidx1', hcb', hw1', hw2', hmb2', hidx2', hba1', hba2', hother',
          cb, cb2, fbit, feq, fp, fb, lb, hvar'⟩
      have hidx_len' : (bstk s' .idx1).length = (bstk s .idx1).length + 1 := by
        rw [hidx1', List.length_replicate]
      have hmb_eq : bstk s' .maskBits = bits := by
        change s'.stk (.inl .maskBits) = bits
        rw [hother' (.inl .maskBits) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
        exact hmb
      have hword_eq : bstk s' .word = bstk s .word := by
        change s'.stk (.inl .word) = s.stk (.inl .word)
        exact hother' (.inl .word) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      have hinv' : outerInv bits s' := by
        refine ⟨hmb_eq, ?_, ?_, ⟨(bstk s .idx1).length + 1, hidx1'⟩, hcb', hw1', hw2', hmb2', hidx2', hba1', hba2'⟩
        · rw [hidx_len']; exact hmb1'
        · rw [hidx_len']; exact hlt
      have hdrop_s : (bstk s .maskBits1).length = bits.length - (bstk s .idx1).length := by
        rw [hmb1, List.length_drop]
      have hdrop_s' : (bstk s' .maskBits1).length = bits.length - ((bstk s .idx1).length + 1) := by
        rw [hmb1', List.length_drop]
      have hsome : s.var.curBool.isSome = true := hc
      have hμ_lt : μOuter s' < μOuter s := by
        dsimp [μOuter]
        rw [hdrop_s, hdrop_s', hsome]
        cases s'.var.curBool.isSome <;> simp <;> omega
      have hpost : ∀ s'', outerPost bits s' s'' → outerPost bits s s'' := by
        intro s'' ⟨hmb1'', hidx1'', hw1'', hw2'', hmb2'', hidx2'', hba1'', hba2'', hother'',
            cb'', cb2'', fbit'', feq'', fp'', fb'', lb'', hvar''⟩
        refine ⟨hmb1'', hidx1'', hw1'', hw2'', hmb2'', hidx2'', hba1'', hba2'',
          fun j hj1 hj2 hj3 hj4 hj5 hj6 hj7 hj8 => ?_,
          ⟨cb'', cb2'', fbit'', feq'', fp'', fb'', lb'', ?_⟩⟩
        · exact (hother'' j hj1 hj2 hj3 hj4 hj5 hj6 hj7 hj8).trans
            (hother' j hj1 hj2 hj3 hj4 hj5 hj6 hj7 hj8)
        · rw [hvar'', hvar', hidx_len', hword_eq]
          dsimp only
          rw [Bool.or_assoc, ← any_range_sub_cons bits.length (bstk s .idx1).length hlt (pred1F bits (bstk s .word))]
          rw [Bool.and_assoc, ← all_range_sub_cons bits.length (bstk s .idx1).length hlt (pred1O bits)]
      have hb : 1 ≤ bits.length := Nat.lt_of_le_of_lt (Nat.zero_le _) hlt
      have hμ_le : μOuter s' + 1 ≤ μOuter s := hμ_lt
      have htime : 1 + 39 * (bits.length + 1) ^ 3 + (1 + 40 * (bits.length + 1) ^ 3 * μOuter s') ≤
          1 + 40 * (bits.length + 1) ^ 3 * μOuter s := by
        have hpow : 2 ≤ (bits.length + 1) ^ 3 :=
          Nat.le_trans (by omega : 2 ≤ bits.length + 1) (Nat.le_self_pow (by decide) _)
        have hcube : 1 + 39 * (bits.length + 1) ^ 3 + 1 ≤ 40 * (bits.length + 1) ^ 3 := by omega
        nlinarith
      exact ⟨hinv', hμ_lt, hpost, htime⟩
    · intro s ⟨_, hmb1, _, ⟨k₁, hidx1⟩, hcb, hw1, hw2, hmb2, hidx2, hba1, hba2⟩ hnc
      have hnone : s.var.curBool = none := by
        cases h : s.var.curBool <;> simp [outerCond, h] at hnc ⊢
      have hmb1_nil : bstk s .maskBits1 = [] := by
        rw [hnone] at hcb
        cases h : bstk s .maskBits1 with
        | nil => rfl
        | cons _ _ => rw [h] at hcb; simp at hcb
      have hidx_eq : (bstk s .idx1).length = bits.length := by
        have := congrArg List.length hmb1
        rw [hmb1_nil, List.length_nil, List.length_drop] at this
        omega
      refine ⟨⟨hmb1_nil, ?_, hw1, hw2, hmb2, hidx2, hba1, hba2, fun _ _ _ _ _ _ _ _ _ => rfl,
          ⟨s.var.curBool, s.var.curBool2, s.var.flagBit, s.var.flagEq, s.var.flagParity,
            s.var.firstBit, s.var.lastBit, ?_⟩⟩,
        by omega⟩
      · rw [hidx1] at hidx_eq ⊢
        simpa [List.length_replicate] using congrArg (fun n => List.replicate n true) hidx_eq
      · rw [hidx_eq, Nat.sub_self, List.range_zero, List.any_nil, List.all_nil, Bool.or_false,
          Bool.and_true]
  -- Compose full checkCliqueProg: copyB -> load -> peekB -> while -> clearB .idx1 -> clearB .maskBits -> clearB .word
  have hClears3 : Spec (.seq (clearB .idx1) (.seq (clearB .maskBits) (clearB .word)))
      (fun _ => True)
      (fun s s' =>
        bstk s' .idx1 = [] ∧ bstk s' .maskBits = [] ∧ bstk s' .word = [] ∧
        (∀ j, j ≠ .inl .idx1 → j ≠ .inl .maskBits → j ≠ .inl .word → s'.stk j = s.stk j) ∧
        ∃ cb, s'.var = { s.var with curBool := cb })
      (fun s => 6 + 2 * (bstk s .idx1).length + 2 * (bstk s .maskBits).length + 2 * (bstk s .word).length) := by
    have hc2 : Spec (.seq (clearB .maskBits) (clearB .word))
        (fun _ => True)
        (fun s s' =>
          bstk s' .maskBits = [] ∧ bstk s' .word = [] ∧
          (∀ j, j ≠ .inl .maskBits → j ≠ .inl .word → s'.stk j = s.stk j) ∧
          ∃ cb, s'.var = { s.var with curBool := cb })
        (fun s => 4 + 2 * (bstk s .maskBits).length + 2 * (bstk s .word).length) := by
      refine Spec.weaken
        (Spec.seq (clearB_spec .maskBits) (clearB_spec .word)
          (fun _ _ _ _ => trivial)
          (totalTime := fun s => 4 + 2 * (bstk s .maskBits).length + 2 * (bstk s .word).length)
          (fun s s₁ _ ⟨_, hother1, _⟩ => by
            have hw : bstk s₁ .word = bstk s .word := hother1 (.inl .word) (by decide)
            rw [hw]; omega))
        (fun _ _ => trivial)
        (fun s s₂ _ ⟨s₁, ⟨hmb1, hother1, hvar1⟩, ⟨hw2, hother2, hvar2⟩⟩ => by
          refine ⟨?_, hw2, fun j hj1 hj2 => ?_, ⟨none, ?_⟩⟩
          · change s₂.stk (.inl .maskBits) = []; rw [hother2 (.inl .maskBits) (by decide)]; exact hmb1
          · exact (hother2 j hj2).trans (hother1 j hj1)
          · rw [hvar2, hvar1])
        (fun _ _ => le_rfl)
    refine Spec.weaken
      (Spec.seq (clearB_spec .idx1) hc2
        (fun _ _ _ _ => trivial)
        (totalTime := fun s => 6 + 2 * (bstk s .idx1).length + 2 * (bstk s .maskBits).length + 2 * (bstk s .word).length)
        (fun s s₁ _ ⟨_, hother1, _⟩ => by
          have hmb : bstk s₁ .maskBits = bstk s .maskBits := hother1 (.inl .maskBits) (by decide)
          have hw : bstk s₁ .word = bstk s .word := hother1 (.inl .word) (by decide)
          rw [hmb, hw]; omega))
      (fun _ _ => trivial)
      (fun s s₂ _ ⟨s₁, ⟨hidx1, hother1, hvar1⟩, ⟨hmb2, hw2, hother2, cb, hvar2⟩⟩ => by
        refine ⟨?_, hmb2, hw2, fun j hj1 hj2 hj3 => ?_, ⟨cb, ?_⟩⟩
        · change s₂.stk (.inl .idx1) = []; rw [hother2 (.inl .idx1) (by decide) (by decide)]; exact hidx1
        · exact (hother2 j hj2 hj3).trans (hother1 j hj1)
        · rw [hvar2, hvar1])
      (fun _ _ => le_rfl)
  -- Fix `bits := bstk s₀ .maskBits` by wrapping outer stages parameterized on `bits`
  let tailWithLoop (bits : List Bool) : EpProg :=
    .seq (.while outerCond outerBody)
      (.seq (clearB .idx1) (.seq (clearB .maskBits) (clearB .word)))
  have hTailWithLoop (bits : List Bool) :
      Spec (tailWithLoop bits)
        (fun s => outerInv bits s)
        (fun s s' =>
          bstk s' .word = [] ∧ bstk s' .maskBits = [] ∧
          bstk s' .maskBits1 = [] ∧ bstk s' .maskBits2 = [] ∧
          bstk s' .idx1 = [] ∧ bstk s' .idx2 = [] ∧
          bstk s' .w1 = [] ∧ bstk s' .w2 = [] ∧
          bstk s' .boolAux1 = [] ∧ bstk s' .boolAux2 = [] ∧
          (∀ j, j ≠ .inl .word → j ≠ .inl .maskBits → j ≠ .inl .maskBits1 →
            j ≠ .inl .maskBits2 → j ≠ .inl .idx1 → j ≠ .inl .idx2 →
            j ≠ .inl .w1 → j ≠ .inl .w2 → j ≠ .inl .boolAux1 → j ≠ .inl .boolAux2 →
            s'.stk j = s.stk j) ∧
          ∃ cb cb2 fbit feq fp fb lb, s'.var =
            { s.var with
              curBool := cb, curBool2 := cb2, flagBit := fbit, flagEq := feq,
              flagParity := fp, firstBit := fb, lastBit := lb,
              flagFound := (s.var.flagFound ||
                (List.range (bits.length - (bstk s .idx1).length)).any (fun t =>
                  pred1F bits (bstk s .word) ((bstk s .idx1).length + t))),
              flagOk := (s.var.flagOk &&
                (List.range (bits.length - (bstk s .idx1).length)).all (fun t =>
                  pred1O bits ((bstk s .idx1).length + t))) })
        (fun s => 7 + 4 * bits.length + 2 * (bstk s .word).length + 40 * (bits.length + 1) ^ 3 * μOuter s) := by
    refine Spec.weaken
      (Spec.seq (hOuterLoop bits) hClears3
        (fun _ _ _ _ => trivial)
        (totalTime := fun s => 7 + 4 * bits.length + 2 * (bstk s .word).length + 40 * (bits.length + 1) ^ 3 * μOuter s)
        (fun s s₁ ⟨hmb, _, _, _, _, _, _, _, _, _, _⟩
            ⟨_, hidx1, _, _, _, _, _, _, hother1, _⟩ => by
          have hmb_eq : bstk s₁ .maskBits = bits := by
            change s₁.stk (.inl .maskBits) = bits
            rw [hother1 (.inl .maskBits) (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide)]; exact hmb
          have hw_eq : bstk s₁ .word = bstk s .word := by
            change s₁.stk (.inl .word) = s.stk (.inl .word)
            exact hother1 (.inl .word) (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide)
          have hidx_len : (bstk s₁ .idx1).length = bits.length := by rw [hidx1, List.length_replicate]
          rw [hidx_len, hmb_eq, hw_eq]
          omega))
      (fun _ hs => hs)
      (fun s s₂ _ ⟨s₁, ⟨hmb1_1, _, hw1_1, hw2_1, hmb2_1, hidx2_1, hba1_1, hba2_1, hother1,
          cb1, cb2_1, fbit1, feq1, fp1, fb1, lb1, hvar1⟩,
          ⟨hidx1_2, hmb_2, hw_2, hother2, cb2, hvar2⟩⟩ => by
        refine ⟨hw_2, hmb_2, ?_, ?_, hidx1_2, ?_, ?_, ?_, ?_, ?_,
          fun j hj1 hj2 hj3 hj4 hj5 hj6 hj7 hj8 hj9 hj10 => ?_,
          ⟨cb2, cb2_1, fbit1, feq1, fp1, fb1, lb1, ?_⟩⟩
        · change s₂.stk (.inl .maskBits1) = []; rw [hother2 (.inl .maskBits1) (by decide) (by decide) (by decide)]; exact hmb1_1
        · change s₂.stk (.inl .maskBits2) = []; rw [hother2 (.inl .maskBits2) (by decide) (by decide) (by decide)]; exact hmb2_1
        · change s₂.stk (.inl .idx2) = []; rw [hother2 (.inl .idx2) (by decide) (by decide) (by decide)]; exact hidx2_1
        · change s₂.stk (.inl .w1) = []; rw [hother2 (.inl .w1) (by decide) (by decide) (by decide)]; exact hw1_1
        · change s₂.stk (.inl .w2) = []; rw [hother2 (.inl .w2) (by decide) (by decide) (by decide)]; exact hw2_1
        · change s₂.stk (.inl .boolAux1) = []; rw [hother2 (.inl .boolAux1) (by decide) (by decide) (by decide)]; exact hba1_1
        · change s₂.stk (.inl .boolAux2) = []; rw [hother2 (.inl .boolAux2) (by decide) (by decide) (by decide)]; exact hba2_1
        · exact (hother2 j hj5 hj2 hj1).trans (hother1 j hj3 hj5 hj7 hj8 hj4 hj6 hj9 hj10)
        · rw [hvar2, hvar1])
      (fun _ _ => le_rfl)
  -- Finally compose copyB -> load -> peekB -> tailWithLoop
  have hFinalFor (bits : List Bool) :
      Spec (checkCliqueProg revWords targetRed)
        (fun s => bstk s .maskBits = bits ∧
          bstk s .maskBits1 = [] ∧ bstk s .maskBits2 = [] ∧
          bstk s .idx1 = [] ∧ bstk s .idx2 = [] ∧
          bstk s .w1 = [] ∧ bstk s .w2 = [] ∧
          bstk s .boolAux1 = [] ∧ bstk s .boolAux2 = [])
        (fun s s' =>
          (s'.var.flagFound && s'.var.flagOk) =
            checkCliqueBitsRaw revWords targetRed (bstk s .word) (bstk s .maskBits) ∧
          bstk s' .word = [] ∧ bstk s' .maskBits = [] ∧
          bstk s' .maskBits1 = [] ∧ bstk s' .maskBits2 = [] ∧
          bstk s' .idx1 = [] ∧ bstk s' .idx2 = [] ∧
          bstk s' .w1 = [] ∧ bstk s' .w2 = [] ∧
          bstk s' .boolAux1 = [] ∧ bstk s' .boolAux2 = [] ∧
          (∀ j, j ≠ .inl .word → j ≠ .inl .maskBits → j ≠ .inl .maskBits1 →
            j ≠ .inl .maskBits2 → j ≠ .inl .idx1 → j ≠ .inl .idx2 →
            j ≠ .inl .w1 → j ≠ .inl .w2 → j ≠ .inl .boolAux1 → j ≠ .inl .boolAux2 →
            s'.stk j = s.stk j) ∧
          s'.var.flagI = s.var.flagI ∧
          s'.var.flagJ = s.var.flagJ ∧
          s'.var.flagJI = s.var.flagJI ∧
          s'.var.flagLoopJI = s.var.flagLoopJI ∧
          s'.var.flagEnd = s.var.flagEnd ∧
          s'.var.flagLoopMain = s.var.flagLoopMain ∧
          s'.var.flagFinal = s.var.flagFinal ∧
          s'.var.flagHMap = s.var.flagHMap ∧
          s'.var.curSrc = s.var.curSrc)
        (fun s => 64 * ((bstk s .maskBits).length + 1) ^ 4 + 2 * (bstk s .word).length) := by
    have hPeekTail : Spec (.seq (.act (peekB .maskBits1 fun r x => { r with curBool := x }))
          (tailWithLoop bits))
        (fun s => bstk s .maskBits = bits ∧ bstk s .maskBits1 = bits ∧
          bstk s .idx1 = [] ∧ bstk s .w1 = [] ∧ bstk s .w2 = [] ∧
          bstk s .maskBits2 = [] ∧ bstk s .idx2 = [] ∧
          bstk s .boolAux1 = [] ∧ bstk s .boolAux2 = [])
        (fun s s' =>
          bstk s' .word = [] ∧ bstk s' .maskBits = [] ∧
          bstk s' .maskBits1 = [] ∧ bstk s' .maskBits2 = [] ∧
          bstk s' .idx1 = [] ∧ bstk s' .idx2 = [] ∧
          bstk s' .w1 = [] ∧ bstk s' .w2 = [] ∧
          bstk s' .boolAux1 = [] ∧ bstk s' .boolAux2 = [] ∧
          (∀ j, j ≠ .inl .word → j ≠ .inl .maskBits → j ≠ .inl .maskBits1 →
            j ≠ .inl .maskBits2 → j ≠ .inl .idx1 → j ≠ .inl .idx2 →
            j ≠ .inl .w1 → j ≠ .inl .w2 → j ≠ .inl .boolAux1 → j ≠ .inl .boolAux2 →
            s'.stk j = s.stk j) ∧
          ∃ cb cb2 fbit feq fp fb lb, s'.var =
            { s.var with
              curBool := cb, curBool2 := cb2, flagBit := fbit, flagEq := feq,
              flagParity := fp, firstBit := fb, lastBit := lb,
              flagFound := s.var.flagFound || (List.range bits.length).any (fun t => pred1F bits (bstk s .word) t),
              flagOk := s.var.flagOk && (List.range bits.length).all (fun t => pred1O bits t) })
        (fun s => 8 + 4 * bits.length + 2 * (bstk s .word).length + 40 * (bits.length + 1) ^ 4) := by
      have hPeek1Act : Spec (.act (peekB .maskBits1 fun r x => { r with curBool := x }))
          (fun s => bstk s .maskBits = bits ∧ bstk s .maskBits1 = bits ∧
            bstk s .idx1 = [] ∧ bstk s .w1 = [] ∧ bstk s .w2 = [] ∧
            bstk s .maskBits2 = [] ∧ bstk s .idx2 = [] ∧
            bstk s .boolAux1 = [] ∧ bstk s .boolAux2 = [])
          (fun s s' => s' = (peekB .maskBits1 fun r x => { r with curBool := x }).eval s)
          (fun _ => 1) :=
        Spec.weaken (Spec.act _) (fun _ _ => trivial) (fun _ _ _ h => h) (fun _ _ => le_rfl)
      refine Spec.weaken
        (Spec.seq hPeek1Act (hTailWithLoop bits)
          (fun s s₁ ⟨hmb, hmb1, hidx1, hw1, hw2, hmb2, hidx2, hba1, hba2⟩ hs₁ => by
            subst hs₁
            refine ⟨hmb, ?_, ?_, ⟨0, hidx1⟩, rfl, hw1, hw2, hmb2, hidx2, hba1, hba2⟩
            · change bstk s .maskBits1 = bits.drop (bstk s .idx1).length
              rw [hidx1, hmb1]; rfl
            · change (bstk s .idx1).length ≤ bits.length
              rw [hidx1]; simp)
          (totalTime := fun s => 8 + 4 * bits.length + 2 * (bstk s .word).length + 40 * (bits.length + 1) ^ 4)
          (fun s s₁ ⟨_, hmb1, _, _, _, _, _, _, _⟩ hs₁ => by
            subst hs₁
            have hμ : μOuter ((peekB .maskBits1 fun r x => { r with curBool := x }).eval s) ≤ bits.length + 1 := by
              have hmb1' : bstk ((peekB .maskBits1 fun r x => { r with curBool := x }).eval s) .maskBits1 = bits := hmb1
              have hcb' : ((peekB .maskBits1 fun r x => { r with curBool := x }).eval s).var.curBool = bits.head? := by
                change (bstk s .maskBits1).head? = bits.head?; rw [hmb1]
              dsimp only [μOuter]
              rw [hmb1', hcb']
              cases bits <;> simp
            have hmul : 40 * (bits.length + 1) ^ 3 *
                  μOuter ((peekB .maskBits1 fun r x => { r with curBool := x }).eval s) ≤
                40 * (bits.length + 1) ^ 4 := by
              calc 40 * (bits.length + 1) ^ 3 * _ ≤ 40 * (bits.length + 1) ^ 3 * (bits.length + 1) :=
                    Nat.mul_le_mul_left _ hμ
                _ = 40 * (bits.length + 1) ^ 4 := by ring
            have hw_eq : (bstk ((peekB .maskBits1 fun r x => { r with curBool := x }).eval s) .word).length =
                (bstk s .word).length := rfl
            rw [hw_eq]
            omega))
        (fun _ hs => hs)
        (fun s s₂ ⟨_, _, hidx1, _, _, _, _, _, _⟩
            ⟨s₁, hs₁, ⟨hw', hmb', hmb1', hmb2', hidx1', hidx2', hw1', hw2', hba1', hba2', hother,
              cb, cb2, fbit, feq, fp, fb, lb, hvar⟩⟩ => by
          subst hs₁
          have hidx0 : (bstk ((peekB .maskBits1 fun r x => { r with curBool := x }).eval s) .idx1).length = 0 := by
            change (bstk s .idx1).length = 0
            rw [hidx1]; rfl
          refine ⟨hw', hmb', hmb1', hmb2', hidx1', hidx2', hw1', hw2', hba1', hba2', hother,
            ⟨cb, cb2, fbit, feq, fp, fb, lb, ?_⟩⟩
          rw [hvar, hidx0]
          simp [Act.eval, peekB, bstk])
        (fun _ _ => le_rfl)
    have hLoadTail : Spec (.seq (.act (.load fun r => { r with flagFound := false, flagOk := true }))
          (.seq (.act (peekB .maskBits1 fun r x => { r with curBool := x }))
            (tailWithLoop bits)))
        (fun s => bstk s .maskBits = bits ∧ bstk s .maskBits1 = bits ∧
          bstk s .idx1 = [] ∧ bstk s .w1 = [] ∧ bstk s .w2 = [] ∧
          bstk s .maskBits2 = [] ∧ bstk s .idx2 = [] ∧
          bstk s .boolAux1 = [] ∧ bstk s .boolAux2 = [])
        (fun s s' =>
          bstk s' .word = [] ∧ bstk s' .maskBits = [] ∧
          bstk s' .maskBits1 = [] ∧ bstk s' .maskBits2 = [] ∧
          bstk s' .idx1 = [] ∧ bstk s' .idx2 = [] ∧
          bstk s' .w1 = [] ∧ bstk s' .w2 = [] ∧
          bstk s' .boolAux1 = [] ∧ bstk s' .boolAux2 = [] ∧
          (∀ j, j ≠ .inl .word → j ≠ .inl .maskBits → j ≠ .inl .maskBits1 →
            j ≠ .inl .maskBits2 → j ≠ .inl .idx1 → j ≠ .inl .idx2 →
            j ≠ .inl .w1 → j ≠ .inl .w2 → j ≠ .inl .boolAux1 → j ≠ .inl .boolAux2 →
            s'.stk j = s.stk j) ∧
          ∃ cb cb2 fbit feq fp fb lb, s'.var =
            { s.var with
              curBool := cb, curBool2 := cb2, flagBit := fbit, flagEq := feq,
              flagParity := fp, firstBit := fb, lastBit := lb,
              flagFound := (List.range bits.length).any (fun t => pred1F bits (bstk s .word) t),
              flagOk := (List.range bits.length).all (fun t => pred1O bits t) })
        (fun s => 9 + 4 * bits.length + 2 * (bstk s .word).length + 40 * (bits.length + 1) ^ 4) := by
      have hLoadInit : Spec (.act (.load fun r : Reg => { r with flagFound := false, flagOk := true }))
          (fun s => bstk s .maskBits = bits ∧ bstk s .maskBits1 = bits ∧
            bstk s .idx1 = [] ∧ bstk s .w1 = [] ∧ bstk s .w2 = [] ∧
            bstk s .maskBits2 = [] ∧ bstk s .idx2 = [] ∧
            bstk s .boolAux1 = [] ∧ bstk s .boolAux2 = [])
          (fun s s' => s' = (Act.load fun r : Reg => { r with flagFound := false, flagOk := true }).eval s)
          (fun _ => 1) :=
        Spec.weaken (Spec.act _) (fun _ _ => trivial) (fun _ _ _ h => h) (fun _ _ => le_rfl)
      refine Spec.weaken
        (Spec.seq hLoadInit hPeekTail
          (fun _ _ hs hs₁ => by subst hs₁; exact hs)
          (totalTime := fun s => 9 + 4 * bits.length + 2 * (bstk s .word).length + 40 * (bits.length + 1) ^ 4)
          (fun _ _ _ hs₁ => by subst hs₁; dsimp [bstk, Act.eval]; omega))
        (fun _ hs => hs)
        (fun s s₂ _ ⟨s₁, hs₁, ⟨hw', hmb', hmb1', hmb2', hidx1', hidx2', hw1', hw2', hba1', hba2', hother,
            cb, cb2, fbit, feq, fp, fb, lb, hvar⟩⟩ => by
          subst hs₁
          refine ⟨hw', hmb', hmb1', hmb2', hidx1', hidx2', hw1', hw2', hba1', hba2', hother,
            ⟨cb, cb2, fbit, feq, fp, fb, lb, ?_⟩⟩
          rw [hvar]; simp [Act.eval, bstk])
        (fun _ _ => le_rfl)
    have hCopy : Spec (copyB .maskBits .maskBits1 .boolAux1)
        (fun s => bstk s .maskBits = bits ∧
          bstk s .maskBits1 = [] ∧ bstk s .maskBits2 = [] ∧
          bstk s .idx1 = [] ∧ bstk s .idx2 = [] ∧
          bstk s .w1 = [] ∧ bstk s .w2 = [] ∧
          bstk s .boolAux1 = [] ∧ bstk s .boolAux2 = [])
        (fun s s₁ =>
          (bstk s .maskBits = bits ∧
            bstk s .maskBits1 = [] ∧ bstk s .maskBits2 = [] ∧
            bstk s .idx1 = [] ∧ bstk s .idx2 = [] ∧
            bstk s .w1 = [] ∧ bstk s .w2 = [] ∧
            bstk s .boolAux1 = [] ∧ bstk s .boolAux2 = []) ∧
          bstk s₁ .maskBits = bstk s .maskBits ∧
          bstk s₁ .maskBits1 = bstk s .maskBits ++ bstk s .maskBits1 ∧
          bstk s₁ .boolAux1 = [] ∧
          (∀ j, j ≠ .inl .maskBits → j ≠ .inl .maskBits1 → j ≠ .inl .boolAux1 → s₁.stk j = s.stk j) ∧
          s₁.var = { s.var with curBool := none })
        (fun s => 4 + 6 * (bstk s .maskBits).length) :=
      Spec.weaken (copyB_spec .maskBits .maskBits1 .boolAux1 (by decide) (by decide) (by decide))
        (fun _ hs => hs.2.2.2.2.2.2.2.1)
        (fun _ _ hs hpost => ⟨hs, hpost⟩)
        (fun _ _ => le_rfl)
    refine Spec.weaken
      (Spec.seq hCopy hLoadTail
        (fun s s₁ _ ⟨⟨hmb, hmb1, hmb2, hidx1, hidx2, hw1, hw2, _, hba2⟩,
            ⟨hmb₁, hmb1₁, hba1₁, hother1, _⟩⟩ => by
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hba1₁, ?_⟩
          · rw [hmb₁]; exact hmb
          · rw [hmb1₁, hmb, hmb1, List.append_nil]
          · change s₁.stk (.inl .idx1) = []; rw [hother1 (.inl .idx1) (by decide) (by decide) (by decide)]; exact hidx1
          · change s₁.stk (.inl .w1) = []; rw [hother1 (.inl .w1) (by decide) (by decide) (by decide)]; exact hw1
          · change s₁.stk (.inl .w2) = []; rw [hother1 (.inl .w2) (by decide) (by decide) (by decide)]; exact hw2
          · change s₁.stk (.inl .maskBits2) = []; rw [hother1 (.inl .maskBits2) (by decide) (by decide) (by decide)]; exact hmb2
          · change s₁.stk (.inl .idx2) = []; rw [hother1 (.inl .idx2) (by decide) (by decide) (by decide)]; exact hidx2
          · change s₁.stk (.inl .boolAux2) = []; rw [hother1 (.inl .boolAux2) (by decide) (by decide) (by decide)]; exact hba2)
        (totalTime := fun s => 64 * ((bstk s .maskBits).length + 1) ^ 4 + 2 * (bstk s .word).length)
        (fun s s₁ _ ⟨⟨hmb, _, _, _, _, _, _, _, _⟩, ⟨_, _, _, hother1, _⟩⟩ => by
          have hw_eq : bstk s₁ .word = bstk s .word := by
            change s₁.stk (.inl .word) = s.stk (.inl .word)
            exact hother1 (.inl .word) (by decide) (by decide) (by decide)
          rw [hw_eq, hmb]
          have hpow : bits.length + 1 ≤ (bits.length + 1) ^ 4 := Nat.le_self_pow (by decide) _
          omega))
      (fun _ hs => hs)
      (fun s s₂ _ ⟨s₁, ⟨⟨hmb, _, _, _, _, _, _, _, _⟩, ⟨_, _, _, hother1, hvar1⟩⟩,
          ⟨hw', hmb', hmb1', hmb2', hidx1', hidx2', hw1', hw2', hba1', hba2', hother2,
            cb, cb2, fbit, feq, fp, fb, lb, hvar2⟩⟩ => by
        have hword_eq : bstk s₁ .word = bstk s .word := by
          change s₁.stk (.inl .word) = s.stk (.inl .word)
          exact hother1 (.inl .word) (by decide) (by decide) (by decide)
        refine ⟨?_, hw', hmb', hmb1', hmb2', hidx1', hidx2', hw1', hw2', hba1', hba2',
          fun j hj1 hj2 hj3 hj4 hj5 hj6 hj7 hj8 hj9 hj10 => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hvar2, hmb, hword_eq]
          dsimp only
          by_cases hbits : bits = []
          · subst hbits; simp [checkCliqueBitsRaw]
          · simp [checkCliqueBitsRaw, hbits, pred1F, pred1O, pred2, decodeW, Bool.and_assoc, list_beq_eq_decide]
        · exact (hother2 j hj1 hj2 hj3 hj4 hj5 hj6 hj7 hj8 hj9 hj10).trans (hother1 j hj2 hj3 hj9)
        · rw [hvar2, hvar1]
        · rw [hvar2, hvar1]
        · rw [hvar2, hvar1]
        · rw [hvar2, hvar1]
        · rw [hvar2, hvar1]
        · rw [hvar2, hvar1]
        · rw [hvar2, hvar1]
        · rw [hvar2, hvar1]
        · rw [hvar2, hvar1])
      (fun _ _ => le_rfl)
  exact ⟨fun m emb next hcomp s hs => (hFinalFor (bstk s .maskBits)).run m emb next hcomp s ⟨rfl, hs⟩⟩

private theorem parseSigmaRevAux_stop (acc : List Bool) (l : List Src8)
    (h0 : l.head? ≠ some .b0) (h1 : l.head? ≠ some .b1) :
    parseSigmaRevAux acc l = some (acc, l) := by
  cases l with
  | nil => rfl
  | cons x _ =>
    cases x
    · exact absurd rfl h0
    · exact absurd rfl h1
    all_goals rfl

private theorem splitLeadingRepeat_stop (cTarget : Src8) (n : ℕ) (l : List Src8)
    (hc : l.head? ≠ some cTarget) :
    splitLeadingRepeat cTarget n l = (n, l) := by
  cases l with
  | nil => rfl
  | cons x _ =>
    have hne : (x == cTarget) = false := by
      cases h : x == cTarget with
      | false => rfl
      | true =>
        exfalso; apply hc
        simp only [List.head?, beq_iff_eq.mp h]
    simp [splitLeadingRepeat, hne]

private theorem countRepeatSrc_eq_of_split (cTarget : Src8) (n : ℕ) (l : List Src8) :
    countRepeatSrc cTarget n l =
      let p := splitLeadingRepeat cTarget n l
      if p.2.isEmpty then some p.1 else none := by
  induction l generalizing n with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : x == cTarget
    · simp only [countRepeatSrc, splitLeadingRepeat, h, ↓reduceIte]
      exact ih (n + 1)
    · have hf : (x == cTarget) = false := Bool.eq_false_iff.mpr h
      simp [countRepeatSrc, splitLeadingRepeat, hf]

private theorem parseSigmaFwdAux_eq_of_rev (acc : List Bool) (l : List Src8) :
    parseSigmaFwdAux acc l =
      match parseSigmaRevAux acc l with
      | some (acc', []) => some acc'.reverse
      | _ => none := by
  induction l generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    cases x
    · simpa [parseSigmaFwdAux, parseSigmaRevAux] using ih (false :: acc)
    · simpa [parseSigmaFwdAux, parseSigmaRevAux] using ih (true :: acc)
    all_goals rfl

private theorem step_parseSigmaBody_eval (dst : BoolStk) (s : EpState) (x : Src8) (xs : List Src8)
    (hx : sstk s .segWork = x :: xs) :
    (Act.seq (popS .segWork fun r y => { r with curSrc := y })
      (.seq (pushB dst fun r => r.curSrc == some .b1)
        (peekS .segWork fun r y => { r with curSrc := y }))).eval s =
      ⟨{ s.var with curSrc := xs.head? },
        Function.update
          (Function.update s.stk (.inr .segWork) xs)
          (.inl dst) ((x == .b1) :: bstk s dst)⟩ := by
  dsimp only [sstk] at hx
  dsimp only [Act.eval, popS, pushB, peekS, sstk, bstk]
  rw [hx]
  have hne : (Sum.inr .segWork : StkId) ≠ .inl dst := by simp
  rw [Function.update_of_ne hne]
  cases x <;> rfl

private def parseSigmaProg_spec (dst : BoolStk) :
    Spec (.while (fun r => r.curSrc == some .b0 || r.curSrc == some .b1)
        (.act (.seq (popS .segWork fun r x => { r with curSrc := x })
          (.seq (pushB dst fun r => r.curSrc == some .b1)
            (peekS .segWork fun r x => { r with curSrc := x })))))
      (fun s => s.var.curSrc = (sstk s .segWork).head?)
      (fun s s' =>
        parseSigmaRevAux (bstk s' dst) (sstk s' .segWork) =
          parseSigmaRevAux (bstk s dst) (sstk s .segWork) ∧
        (sstk s' .segWork).head? ≠ some .b0 ∧
        (sstk s' .segWork).head? ≠ some .b1 ∧
        (bstk s' dst).length + (sstk s' .segWork).length =
          (bstk s dst).length + (sstk s .segWork).length ∧
        s'.var.curSrc = (sstk s' .segWork).head? ∧
        (∀ j, j ≠ .inr .segWork → j ≠ .inl dst → s'.stk j = s.stk j) ∧
        s'.var = { s.var with curSrc := s'.var.curSrc })
      (fun s => 1 + 2 * (sstk s .segWork).length) := by
  let cond : Reg → Bool := fun r => r.curSrc == some .b0 || r.curSrc == some .b1
  let bodyAct : EpAct :=
    .seq (popS .segWork fun r x => { r with curSrc := x })
      (.seq (pushB dst fun r => r.curSrc == some .b1)
        (peekS .segWork fun r x => { r with curSrc := x }))
  let inv : EpState → Prop := fun s => s.var.curSrc = (sstk s .segWork).head?
  let μ : EpState → ℕ := fun s => (sstk s .segWork).length
  let post : EpState → EpState → Prop := fun s s' =>
    parseSigmaRevAux (bstk s' dst) (sstk s' .segWork) =
      parseSigmaRevAux (bstk s dst) (sstk s .segWork) ∧
    (sstk s' .segWork).head? ≠ some .b0 ∧
    (sstk s' .segWork).head? ≠ some .b1 ∧
    (bstk s' dst).length + (sstk s' .segWork).length =
      (bstk s dst).length + (sstk s .segWork).length ∧
    s'.var.curSrc = (sstk s' .segWork).head? ∧
    (∀ j, j ≠ .inr .segWork → j ≠ .inl dst → s'.stk j = s.stk j) ∧
    s'.var = { s.var with curSrc := s'.var.curSrc }
  refine computableWhile inv μ (fun s s' => s' = bodyAct.eval s) post
    (fun _ => 1) (fun s => 1 + 2 * μ s)
    (Spec.weaken (Spec.act bodyAct) (fun _ _ => trivial) (fun _ _ _ h => h) (fun _ _ => le_rfl))
    ?_ ?_
  · intro s s' hinv hc heq
    subst heq
    cases hseg : sstk s .segWork with
    | nil =>
      dsimp only [inv] at hinv
      rw [hseg] at hinv; simp [hinv] at hc
    | cons x xs =>
      have hinv_eq : s.var.curSrc = some x := by simpa [inv, hseg] using hinv
      have hxb : x = .b0 ∨ x = .b1 := by
        cases x <;> simp [hinv_eq] at hc ⊢
      have heval := step_parseSigmaBody_eval dst s x xs hseg
      have hseg' : sstk (bodyAct.eval s) .segWork = xs := by
        dsimp [bodyAct]; rw [heval]
        dsimp [sstk]
        rw [Function.update_of_ne (by simp), Function.update_self]
      have hdst' : bstk (bodyAct.eval s) dst = (x == .b1) :: bstk s dst := by
        dsimp [bodyAct]; rw [heval]
        dsimp [bstk]; rw [Function.update_self]
      have hinv' : inv (bodyAct.eval s) := by
        dsimp [inv, sstk]; rw [heval]; dsimp only
        rw [Function.update_of_ne (by simp), Function.update_self]
      have hμ : μ (bodyAct.eval s) < μ s := by
        dsimp [μ]; rw [hseg', hseg]; simp
      have hpost : ∀ s'', post (bodyAct.eval s) s'' → post s s'' := by
        intro s'' ⟨hp'', h0'', h1'', hlen'', hcur'', hother'', hvar''⟩
        refine ⟨?_, h0'', h1'', ?_, hcur'', fun j hj1 hj2 => ?_, ?_⟩
        · rw [hp'', hdst', hseg', hseg]
          rcases hxb with rfl | rfl <;> rfl
        · rw [hlen'', hdst', hseg', hseg]; simp; omega
        · refine (hother'' j hj1 hj2).trans ?_
          dsimp [bodyAct]; rw [heval]
          dsimp only; rw [Function.update_of_ne hj2, Function.update_of_ne hj1]
        · rw [hvar'']; dsimp [bodyAct]; rw [heval]
      have htime : 1 + 1 + (1 + 2 * μ (bodyAct.eval s)) ≤ 1 + 2 * μ s := by
        dsimp [μ]; rw [hseg', hseg]; simp; omega
      exact ⟨hinv', hμ, hpost, htime⟩
  · intro s hinv hnc
    have h0 : (sstk s .segWork).head? ≠ some .b0 := by
      intro h; rw [← hinv] at h; simp [h] at hnc
    have h1 : (sstk s .segWork).head? ≠ some .b1 := by
      intro h; rw [← hinv] at h; simp [h] at hnc
    exact ⟨⟨rfl, h0, h1, rfl, hinv, fun _ _ _ => rfl, by cases s.var; rfl⟩, by omega⟩

private theorem step_countRepeatBody_eval (s : EpState) (x : Src8) (xs : List Src8)
    (hx : sstk s .segWork = x :: xs) :
    (Act.seq (popS .segWork fun r _ => r)
      (.seq (pushB .maskCtr fun _ => true)
        (peekS .segWork fun r y => { r with curSrc := y }))).eval s =
      ⟨{ s.var with curSrc := xs.head? },
        Function.update
          (Function.update s.stk (.inr .segWork) xs)
          (.inl .maskCtr) (true :: bstk s .maskCtr)⟩ := by
  dsimp only [sstk] at hx
  dsimp only [Act.eval, popS, pushB, peekS, sstk, bstk]
  rw [hx]
  have hne : (Sum.inr .segWork : StkId) ≠ .inl .maskCtr := by decide
  rw [Function.update_of_ne hne]
  rfl

private def countRepeatProg_spec (cTarget : Src8) :
    Spec (.while (fun r => r.curSrc == some cTarget)
        (.act (.seq (popS .segWork fun r _ => r)
          (.seq (pushB .maskCtr fun _ => true)
            (peekS .segWork fun r x => { r with curSrc := x })))))
      (fun s => s.var.curSrc = (sstk s .segWork).head? ∧
        ∃ k, bstk s .maskCtr = List.replicate k true)
      (fun s s' =>
        splitLeadingRepeat cTarget (bstk s' .maskCtr).length (sstk s' .segWork) =
          splitLeadingRepeat cTarget (bstk s .maskCtr).length (sstk s .segWork) ∧
        (sstk s' .segWork).head? ≠ some cTarget ∧
        (∃ k', bstk s' .maskCtr = List.replicate k' true) ∧
        (bstk s' .maskCtr).length + (sstk s' .segWork).length =
          (bstk s .maskCtr).length + (sstk s .segWork).length ∧
        s'.var.curSrc = (sstk s' .segWork).head? ∧
        (∀ j, j ≠ .inr .segWork → j ≠ .inl .maskCtr → s'.stk j = s.stk j) ∧
        s'.var = { s.var with curSrc := s'.var.curSrc })
      (fun s => 1 + 2 * (sstk s .segWork).length) := by
  let cond : Reg → Bool := fun r => r.curSrc == some cTarget
  let bodyAct : EpAct :=
    .seq (popS .segWork fun r _ => r)
      (.seq (pushB .maskCtr fun _ => true)
        (peekS .segWork fun r x => { r with curSrc := x }))
  let inv : EpState → Prop := fun s =>
    s.var.curSrc = (sstk s .segWork).head? ∧ ∃ k, bstk s .maskCtr = List.replicate k true
  let μ : EpState → ℕ := fun s => (sstk s .segWork).length
  let post : EpState → EpState → Prop := fun s s' =>
    splitLeadingRepeat cTarget (bstk s' .maskCtr).length (sstk s' .segWork) =
      splitLeadingRepeat cTarget (bstk s .maskCtr).length (sstk s .segWork) ∧
    (sstk s' .segWork).head? ≠ some cTarget ∧
    (∃ k', bstk s' .maskCtr = List.replicate k' true) ∧
    (bstk s' .maskCtr).length + (sstk s' .segWork).length =
      (bstk s .maskCtr).length + (sstk s .segWork).length ∧
    s'.var.curSrc = (sstk s' .segWork).head? ∧
    (∀ j, j ≠ .inr .segWork → j ≠ .inl .maskCtr → s'.stk j = s.stk j) ∧
    s'.var = { s.var with curSrc := s'.var.curSrc }
  refine computableWhile inv μ (fun s s' => s' = bodyAct.eval s) post
    (fun _ => 1) (fun s => 1 + 2 * μ s)
    (Spec.weaken (Spec.act bodyAct) (fun _ _ => trivial) (fun _ _ _ h => h) (fun _ _ => le_rfl))
    ?_ ?_
  · intro s s' ⟨hcur, k, hk⟩ hc heq
    subst heq
    cases hseg : sstk s .segWork with
    | nil => rw [hseg] at hcur; rw [hcur] at hc; simp at hc
    | cons x xs =>
      have hxeq : x = cTarget := by
        simp [hcur, hseg] at hc
        exact hc
      subst hxeq
      have heval := step_countRepeatBody_eval s x xs hseg
      have hseg' : sstk (bodyAct.eval s) .segWork = xs := by
        dsimp [bodyAct]; rw [heval]; dsimp [sstk]
        rw [Function.update_of_ne (by decide : (Sum.inr .segWork : StkId) ≠ .inl .maskCtr), Function.update_self]
      have hmc' : bstk (bodyAct.eval s) .maskCtr = true :: bstk s .maskCtr := by
        dsimp [bodyAct]; rw [heval]; dsimp [bstk]; rw [Function.update_self]
      have hinv' : inv (bodyAct.eval s) := by
        refine ⟨?_, k + 1, ?_⟩
        · dsimp [inv, sstk]; rw [heval]; dsimp only
          rw [Function.update_of_ne (by decide : (Sum.inr .segWork : StkId) ≠ .inl .maskCtr), Function.update_self]
        · rw [hmc', hk, List.replicate_succ]
      have hμ : μ (bodyAct.eval s) < μ s := by
        dsimp [μ]; rw [hseg', hseg]; simp
      have hpost : ∀ s'', post (bodyAct.eval s) s'' → post s s'' := by
        intro s'' ⟨hsp'', hne'', hk'', hlen'', hcur'', hother'', hvar''⟩
        refine ⟨?_, hne'', hk'', ?_, hcur'', fun j hj1 hj2 => ?_, ?_⟩
        · rw [hsp'', hmc', hseg', hseg]
          simp [splitLeadingRepeat, List.length_cons]
        · rw [hlen'', hmc', hseg', hseg]; simp; omega
        · refine (hother'' j hj1 hj2).trans ?_
          dsimp [bodyAct]; rw [heval]
          dsimp only; rw [Function.update_of_ne hj2, Function.update_of_ne hj1]
        · rw [hvar'']; dsimp [bodyAct]; rw [heval]
      have htime : 1 + 1 + (1 + 2 * μ (bodyAct.eval s)) ≤ 1 + 2 * μ s := by
        dsimp [μ]; rw [hseg', hseg]; simp; omega
      exact ⟨hinv', hμ, hpost, htime⟩
  · intro s ⟨hcur, k, hk⟩ hnc
    have hne : (sstk s .segWork).head? ≠ some cTarget := by
      intro h; rw [← hcur] at h; simp [h] at hnc
    exact ⟨⟨rfl, hne, ⟨k, hk⟩, rfl, hcur, fun _ _ _ => rfl, by cases s.var; rfl⟩, by omega⟩

private def taggedPre (s : EpState) : Prop :=
  bstk s .word = [] ∧ bstk s .maskCtr = [] ∧
  bstk s .maskBits = [] ∧ bstk s .maskBits1 = [] ∧
  bstk s .maskBits2 = [] ∧ bstk s .idx1 = [] ∧
  bstk s .idx2 = [] ∧ bstk s .w1 = [] ∧ bstk s .w2 = [] ∧
  bstk s .boolAux1 = [] ∧ bstk s .boolAux2 = [] ∧
  sstk s .srcAux = []

private def taggedFrame (s s' : EpState) : Prop :=
  sstk s' .segWork = [] ∧
  (∀ k : BoolStk, k ≠ .inp → k ≠ .out → bstk s' k = []) ∧
  bstk s' .inp = bstk s .inp ∧
  bstk s' .out = bstk s .out ∧
  (∀ k : SrcStk, k ≠ .segWork → sstk s' k = sstk s k)

private theorem taggedFrame_of_stk (s s' : EpState) (_ : taggedPre s)
    (hsw : sstk s' .segWork = [])
    (hw : bstk s' .word = []) (hmc : bstk s' .maskCtr = [])
    (hmb : bstk s' .maskBits = []) (hmb1 : bstk s' .maskBits1 = [])
    (hmb2 : bstk s' .maskBits2 = []) (hi1 : bstk s' .idx1 = [])
    (hi2 : bstk s' .idx2 = []) (hw1 : bstk s' .w1 = []) (hw2 : bstk s' .w2 = [])
    (hba1 : bstk s' .boolAux1 = []) (hba2 : bstk s' .boolAux2 = [])
    (hother : ∀ j : StkId, j ≠ .inr .segWork → j ≠ .inl .word → j ≠ .inl .maskCtr →
      j ≠ .inl .maskBits → j ≠ .inl .maskBits1 → j ≠ .inl .maskBits2 →
      j ≠ .inl .idx1 → j ≠ .inl .idx2 → j ≠ .inl .w1 → j ≠ .inl .w2 →
      j ≠ .inl .boolAux1 → j ≠ .inl .boolAux2 → s'.stk j = s.stk j) :
    taggedFrame s s' := by
  refine ⟨hsw, ?_, ?_, ?_, ?_⟩
  · intro k hk1 hk2
    cases k <;> simp_all
  · exact hother (.inl .inp) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact hother (.inl .out) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro k hk
    exact hother (.inr k) (fun h => hk (Sum.inr.inj h)) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)

private noncomputable def checkTaggedIProg_spec_full :
    Spec checkTaggedIProg
      taggedPre
      (fun s s' =>
        s'.var.flagI = checkTaggedI (sstk s .segWork) ∧
        s'.var.flagLoopMain = s.var.flagLoopMain ∧
        s'.var.flagFinal = s.var.flagFinal ∧
        s'.var.flagLoopJI = s.var.flagLoopJI ∧
        s'.var.flagJI = s.var.flagJI ∧
        s'.var.flagJ = s.var.flagJ ∧
        s'.var.flagEnd = s.var.flagEnd ∧
        s'.var.flagHMap = s.var.flagHMap ∧
        taggedFrame s s')
      (fun s => 256 * ((sstk s .segWork).length + 1) ^ 4) := by
  have hFor (x₀ : List Src8) :
      Spec checkTaggedIProg
        (fun s => sstk s .segWork = x₀ ∧ taggedPre s)
        (fun s s' =>
          s'.var.flagI = checkTaggedI (sstk s .segWork) ∧
          s'.var.flagLoopMain = s.var.flagLoopMain ∧
          s'.var.flagFinal = s.var.flagFinal ∧
          s'.var.flagLoopJI = s.var.flagLoopJI ∧
          s'.var.flagJI = s.var.flagJI ∧
          s'.var.flagJ = s.var.flagJ ∧
          s'.var.flagEnd = s.var.flagEnd ∧
          s'.var.flagHMap = s.var.flagHMap ∧
          taggedFrame s s')
        (fun _ => 256 * (x₀.length + 1) ^ 4) := by
    let N := x₀.length
    have hpow1 : 1 ≤ (N + 1) ^ 4 := Nat.one_le_pow _ _ (by omega)
    have hpowN : N + 1 ≤ (N + 1) ^ 4 := Nat.le_self_pow (by decide) _
    have hpow2 : (N + 1) ^ 2 ≤ (N + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
    -- Innermost true branch: unaryToBinary -> moveRevB -> checkCliqueProg -> load flagI
    let innerThen : EpProg :=
      .seq (unaryToBinaryProg .maskCtr .boolAux1 .boolAux2)
        (.seq (moveRevB .boolAux1 .maskBits)
          (.seq (checkCliqueProg true true)
            (.act (.load fun r => { r with flagI := r.flagFound && r.flagOk }))))
    have hInnerThen :
        Spec innerThen
          (fun s => (∃ m, bstk s .maskCtr = List.replicate m true) ∧
            (bstk s .maskCtr).length ≤ N ∧ (bstk s .word).length ≤ N ∧
            bstk s .maskBits = [] ∧ bstk s .maskBits1 = [] ∧
            bstk s .maskBits2 = [] ∧ bstk s .idx1 = [] ∧
            bstk s .idx2 = [] ∧ bstk s .w1 = [] ∧ bstk s .w2 = [] ∧
            bstk s .boolAux1 = [] ∧ bstk s .boolAux2 = [] ∧
            sstk s .segWork = [])
          (fun s s' =>
            s'.var.flagI = checkCliqueBits true true (bstk s .word).reverse (toBitsLSB (bstk s .maskCtr).length) ∧
            s'.var.flagLoopMain = s.var.flagLoopMain ∧
            s'.var.flagFinal = s.var.flagFinal ∧
            s'.var.flagLoopJI = s.var.flagLoopJI ∧
            s'.var.flagJI = s.var.flagJI ∧
            s'.var.flagJ = s.var.flagJ ∧
            s'.var.flagEnd = s.var.flagEnd ∧
            s'.var.flagHMap = s.var.flagHMap ∧
            sstk s' .segWork = [] ∧
            bstk s' .word = [] ∧ bstk s' .maskCtr = [] ∧
            bstk s' .maskBits = [] ∧ bstk s' .maskBits1 = [] ∧
            bstk s' .maskBits2 = [] ∧ bstk s' .idx1 = [] ∧
            bstk s' .idx2 = [] ∧ bstk s' .w1 = [] ∧ bstk s' .w2 = [] ∧
            bstk s' .boolAux1 = [] ∧ bstk s' .boolAux2 = [] ∧
            (∀ j : StkId, j ≠ .inr .segWork → j ≠ .inl .word → j ≠ .inl .maskCtr →
              j ≠ .inl .maskBits → j ≠ .inl .maskBits1 → j ≠ .inl .maskBits2 →
              j ≠ .inl .idx1 → j ≠ .inl .idx2 → j ≠ .inl .w1 → j ≠ .inl .w2 →
              j ≠ .inl .boolAux1 → j ≠ .inl .boolAux2 → s'.stk j = s.stk j))
          (fun _ => 80 * (N + 1) ^ 4) := by
      have hCliqueLoad :
          Spec (.seq (checkCliqueProg true true) (.act (.load fun r => { r with flagI := r.flagFound && r.flagOk })))
            (fun s => bstk s .maskBits1 = [] ∧ bstk s .maskBits2 = [] ∧
              bstk s .idx1 = [] ∧ bstk s .idx2 = [] ∧
              bstk s .w1 = [] ∧ bstk s .w2 = [] ∧
              bstk s .boolAux1 = [] ∧ bstk s .boolAux2 = [])
            (fun s s' =>
              s'.var.flagI = checkCliqueBitsRaw true true (bstk s .word) (bstk s .maskBits) ∧
              s'.var.flagLoopMain = s.var.flagLoopMain ∧
              s'.var.flagFinal = s.var.flagFinal ∧
              s'.var.flagLoopJI = s.var.flagLoopJI ∧
              s'.var.flagJI = s.var.flagJI ∧
              s'.var.flagJ = s.var.flagJ ∧
              s'.var.flagEnd = s.var.flagEnd ∧
              s'.var.flagHMap = s.var.flagHMap ∧
              bstk s' .word = [] ∧ bstk s' .maskBits = [] ∧
              bstk s' .maskBits1 = [] ∧ bstk s' .maskBits2 = [] ∧
              bstk s' .idx1 = [] ∧ bstk s' .idx2 = [] ∧
              bstk s' .w1 = [] ∧ bstk s' .w2 = [] ∧
              bstk s' .boolAux1 = [] ∧ bstk s' .boolAux2 = [] ∧
              (∀ j : StkId, j ≠ .inl .word → j ≠ .inl .maskBits → j ≠ .inl .maskBits1 →
                j ≠ .inl .maskBits2 → j ≠ .inl .idx1 → j ≠ .inl .idx2 →
                j ≠ .inl .w1 → j ≠ .inl .w2 → j ≠ .inl .boolAux1 → j ≠ .inl .boolAux2 →
                s'.stk j = s.stk j))
            (fun s => 1 + 64 * ((bstk s .maskBits).length + 1) ^ 4 + 2 * (bstk s .word).length) := by
        refine Spec.weaken
          (Spec.seq (checkCliqueProg_spec true true)
            (Spec.act (.load fun r : Reg => { r with flagI := r.flagFound && r.flagOk }))
            (fun _ _ _ _ => trivial)
            (totalTime := fun s => 1 + 64 * ((bstk s .maskBits).length + 1) ^ 4 + 2 * (bstk s .word).length)
            (fun _ _ _ _ => by omega))
          (fun _ hs => hs)
          (fun s s₂ _ ⟨s₁, ⟨hchk, hw, hmb, hmb1, hmb2, hi1, hi2, hw1, hw2, hba1, hba2, hother,
              _, hfj, hfji, hflji, hfe, hflm, hff, hfh, _⟩, hs₂⟩ => by
            subst hs₂
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hw, hmb, hmb1, hmb2, hi1, hi2, hw1, hw2, hba1, hba2, hother⟩
            · dsimp [Act.eval]; exact hchk
            · dsimp [Act.eval]; exact hflm
            · dsimp [Act.eval]; exact hff
            · dsimp [Act.eval]; exact hflji
            · dsimp [Act.eval]; exact hfji
            · dsimp [Act.eval]; exact hfj
            · dsimp [Act.eval]; exact hfe
            · dsimp [Act.eval]; exact hfh)
          (fun _ _ => le_rfl)
      have hMoveClique :
          Spec (.seq (moveRevB .boolAux1 .maskBits)
              (.seq (checkCliqueProg true true) (.act (.load fun r => { r with flagI := r.flagFound && r.flagOk }))))
            (fun s => bstk s .maskBits = [] ∧ bstk s .maskBits1 = [] ∧
              bstk s .maskBits2 = [] ∧ bstk s .idx1 = [] ∧
              bstk s .idx2 = [] ∧ bstk s .w1 = [] ∧ bstk s .w2 = [] ∧
              bstk s .boolAux2 = [])
            (fun s s' =>
              s'.var.flagI = checkCliqueBitsRaw true true (bstk s .word) (bstk s .boolAux1).reverse ∧
              s'.var.flagLoopMain = s.var.flagLoopMain ∧
              s'.var.flagFinal = s.var.flagFinal ∧
              s'.var.flagLoopJI = s.var.flagLoopJI ∧
              s'.var.flagJI = s.var.flagJI ∧
              s'.var.flagJ = s.var.flagJ ∧
              s'.var.flagEnd = s.var.flagEnd ∧
              s'.var.flagHMap = s.var.flagHMap ∧
              bstk s' .word = [] ∧ bstk s' .maskBits = [] ∧
              bstk s' .maskBits1 = [] ∧ bstk s' .maskBits2 = [] ∧
              bstk s' .idx1 = [] ∧ bstk s' .idx2 = [] ∧
              bstk s' .w1 = [] ∧ bstk s' .w2 = [] ∧
              bstk s' .boolAux1 = [] ∧ bstk s' .boolAux2 = [] ∧
              (∀ j : StkId, j ≠ .inl .word → j ≠ .inl .maskBits → j ≠ .inl .maskBits1 →
                j ≠ .inl .maskBits2 → j ≠ .inl .idx1 → j ≠ .inl .idx2 →
                j ≠ .inl .w1 → j ≠ .inl .w2 → j ≠ .inl .boolAux1 → j ≠ .inl .boolAux2 →
                s'.stk j = s.stk j))
            (fun s => 3 + 3 * (bstk s .boolAux1).length +
              64 * ((bstk s .boolAux1).length + 1) ^ 4 + 2 * (bstk s .word).length) := by
        have hm : Spec (moveRevB .boolAux1 .maskBits)
            (fun s => bstk s .maskBits = [] ∧ bstk s .maskBits1 = [] ∧
              bstk s .maskBits2 = [] ∧ bstk s .idx1 = [] ∧
              bstk s .idx2 = [] ∧ bstk s .w1 = [] ∧ bstk s .w2 = [] ∧
              bstk s .boolAux2 = [])
            (fun s s₁ =>
              (bstk s .maskBits = [] ∧ bstk s .maskBits1 = [] ∧
                bstk s .maskBits2 = [] ∧ bstk s .idx1 = [] ∧
                bstk s .idx2 = [] ∧ bstk s .w1 = [] ∧ bstk s .w2 = [] ∧
                bstk s .boolAux2 = []) ∧
              bstk s₁ .boolAux1 = [] ∧
              bstk s₁ .maskBits = (bstk s .boolAux1).reverse ++ bstk s .maskBits ∧
              (∀ j, j ≠ .inl .boolAux1 → j ≠ .inl .maskBits → s₁.stk j = s.stk j) ∧
              s₁.var = { s.var with curBool := none })
            (fun s => 2 + 3 * (bstk s .boolAux1).length) :=
          Spec.weaken (moveRevB_spec .boolAux1 .maskBits (by decide))
            (fun _ _ => trivial) (fun _ _ hs hpost => ⟨hs, hpost⟩) (fun _ _ => le_rfl)
        refine Spec.weaken
          (Spec.seq hm hCliqueLoad
            (fun s s₁ _ ⟨⟨_, hmb1, hmb2, hi1, hi2, hw1, hw2, hba2⟩, ⟨hba1₁, _, hother1, _⟩⟩ => by
              refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hba1₁, ?_⟩
              · change s₁.stk (.inl .maskBits1) = []; rw [hother1 (.inl .maskBits1) (by decide) (by decide)]; exact hmb1
              · change s₁.stk (.inl .maskBits2) = []; rw [hother1 (.inl .maskBits2) (by decide) (by decide)]; exact hmb2
              · change s₁.stk (.inl .idx1) = []; rw [hother1 (.inl .idx1) (by decide) (by decide)]; exact hi1
              · change s₁.stk (.inl .idx2) = []; rw [hother1 (.inl .idx2) (by decide) (by decide)]; exact hi2
              · change s₁.stk (.inl .w1) = []; rw [hother1 (.inl .w1) (by decide) (by decide)]; exact hw1
              · change s₁.stk (.inl .w2) = []; rw [hother1 (.inl .w2) (by decide) (by decide)]; exact hw2
              · change s₁.stk (.inl .boolAux2) = []; rw [hother1 (.inl .boolAux2) (by decide) (by decide)]; exact hba2)
            (totalTime := fun s => 3 + 3 * (bstk s .boolAux1).length +
              64 * ((bstk s .boolAux1).length + 1) ^ 4 + 2 * (bstk s .word).length)
            (fun s s₁ _ ⟨⟨hmb, _, _, _, _, _, _, _⟩, ⟨_, hmb₁, hother1, _⟩⟩ => by
              have hmb_len : (bstk s₁ .maskBits).length = (bstk s .boolAux1).length := by
                rw [hmb₁, hmb, List.append_nil, List.length_reverse]
              have hw_len : (bstk s₁ .word).length = (bstk s .word).length := by
                change (s₁.stk (.inl .word)).length = (s.stk (.inl .word)).length
                rw [hother1 (.inl .word) (by decide) (by decide)]
              rw [hmb_len, hw_len]; omega))
          (fun _ hs => hs)
          (fun s s₂ _ ⟨s₁, ⟨⟨hmb, _, _, _, _, _, _, _⟩, ⟨_, hmb₁, hother1, hvar1⟩⟩,
              ⟨hfi, hflm, hff, hflji, hfji, hfj, hfe, hfh, hw, hmb₂, hmb1, hmb2, hi1, hi2, hw1, hw2, hba1, hba2, hother2⟩⟩ => by
            have hw_eq : bstk s₁ .word = bstk s .word := by
              change s₁.stk (.inl .word) = s.stk (.inl .word)
              exact hother1 (.inl .word) (by decide) (by decide)
            have hmb₁' : bstk s₁ .maskBits = (bstk s .boolAux1).reverse := by
              rw [hmb₁, hmb, List.append_nil]
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hw, hmb₂, hmb1, hmb2, hi1, hi2, hw1, hw2, hba1, hba2,
              fun j hj1 hj2 hj3 hj4 hj5 hj6 hj7 hj8 hj9 hj10 => ?_⟩
            · rw [hfi, hw_eq, hmb₁']
            · rw [hflm, hvar1]
            · rw [hff, hvar1]
            · rw [hflji, hvar1]
            · rw [hfji, hvar1]
            · rw [hfj, hvar1]
            · rw [hfe, hvar1]
            · rw [hfh, hvar1]
            · exact (hother2 j hj1 hj2 hj3 hj4 hj5 hj6 hj7 hj8 hj9 hj10).trans (hother1 j hj9 hj2))
          (fun _ _ => le_rfl)
      have hu : Spec (unaryToBinaryProg .maskCtr .boolAux1 .boolAux2)
          (fun s => (∃ m, bstk s .maskCtr = List.replicate m true) ∧
            (bstk s .maskCtr).length ≤ N ∧ (bstk s .word).length ≤ N ∧
            bstk s .maskBits = [] ∧ bstk s .maskBits1 = [] ∧
            bstk s .maskBits2 = [] ∧ bstk s .idx1 = [] ∧
            bstk s .idx2 = [] ∧ bstk s .w1 = [] ∧ bstk s .w2 = [] ∧
            bstk s .boolAux1 = [] ∧ bstk s .boolAux2 = [] ∧
            sstk s .segWork = [])
          (fun s s₁ =>
            ((∃ m, bstk s .maskCtr = List.replicate m true) ∧
              (bstk s .maskCtr).length ≤ N ∧ (bstk s .word).length ≤ N ∧
              bstk s .maskBits = [] ∧ bstk s .maskBits1 = [] ∧
              bstk s .maskBits2 = [] ∧ bstk s .idx1 = [] ∧
              bstk s .idx2 = [] ∧ bstk s .w1 = [] ∧ bstk s .w2 = [] ∧
              bstk s .boolAux1 = [] ∧ bstk s .boolAux2 = [] ∧
              sstk s .segWork = []) ∧
            bstk s₁ .maskCtr = [] ∧ bstk s₁ .boolAux2 = [] ∧
            bstk s₁ .boolAux1 = (toBitsLSB (bstk s .maskCtr).length).reverse ++ bstk s .boolAux1 ∧
            (∀ j, j ≠ .inl .maskCtr → j ≠ .inl .boolAux1 → j ≠ .inl .boolAux2 → s₁.stk j = s.stk j) ∧
            ∃ p, s₁.var = { s.var with curBool := none, flagParity := p })
          (fun s => 8 * ((bstk s .maskCtr).length + 1) ^ 2) :=
        Spec.weaken (unaryToBinary_spec_full .maskCtr .boolAux1 .boolAux2 (by decide) (by decide) (by decide))
          (fun _ hs => ⟨hs.1, hs.2.2.2.2.2.2.2.2.2.2.2.1⟩)
          (fun _ _ hs hpost => ⟨hs, hpost⟩) (fun _ _ => le_rfl)
      refine Spec.weaken
        (Spec.seq hu hMoveClique
          (fun s s₁ _ ⟨⟨_, _, _, hmb, hmb1, hmb2, hi1, hi2, hw1, hw2, _, _, _⟩, ⟨_, hba2₁, _, hother1, _⟩⟩ => by
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hba2₁⟩
            · change s₁.stk (.inl .maskBits) = []; rw [hother1 (.inl .maskBits) (by decide) (by decide) (by decide)]; exact hmb
            · change s₁.stk (.inl .maskBits1) = []; rw [hother1 (.inl .maskBits1) (by decide) (by decide) (by decide)]; exact hmb1
            · change s₁.stk (.inl .maskBits2) = []; rw [hother1 (.inl .maskBits2) (by decide) (by decide) (by decide)]; exact hmb2
            · change s₁.stk (.inl .idx1) = []; rw [hother1 (.inl .idx1) (by decide) (by decide) (by decide)]; exact hi1
            · change s₁.stk (.inl .idx2) = []; rw [hother1 (.inl .idx2) (by decide) (by decide) (by decide)]; exact hi2
            · change s₁.stk (.inl .w1) = []; rw [hother1 (.inl .w1) (by decide) (by decide) (by decide)]; exact hw1
            · change s₁.stk (.inl .w2) = []; rw [hother1 (.inl .w2) (by decide) (by decide) (by decide)]; exact hw2)
          (totalTime := fun _ => 80 * (N + 1) ^ 4)
          (fun s s₁ _ ⟨⟨_, hmle, hwle, _, _, _, _, _, _, _, hba1₀, _, _⟩, ⟨_, _, hba1₁, hother1, _⟩⟩ => by
            have hba1_len : (bstk s₁ .boolAux1).length ≤ (bstk s .maskCtr).length := by
              rw [hba1₁, hba1₀, List.append_nil, List.length_reverse]
              exact toBitsLSB_length_le _
            have hw_len : (bstk s₁ .word).length ≤ N := by
              have hw_eq : bstk s₁ .word = bstk s .word := by
                change s₁.stk (.inl .word) = s.stk (.inl .word)
                exact hother1 (.inl .word) (by decide) (by decide) (by decide)
              rw [hw_eq]; exact hwle
            have hba1_pow : ((bstk s₁ .boolAux1).length + 1) ^ 4 ≤ (N + 1) ^ 4 :=
              Nat.pow_le_pow_left (by omega) 4
            have hmc_pow : ((bstk s .maskCtr).length + 1) ^ 2 ≤ (N + 1) ^ 2 :=
              Nat.pow_le_pow_left (by omega) 2
            omega))
        (fun _ hs => hs)
        (fun s s₂ _ ⟨s₁, ⟨⟨_, _, _, _, _, _, _, _, _, _, hba1₀, _, hsw₀⟩, ⟨hmc₁, _, hba1₁, hother1, _, hvar1⟩⟩,
            ⟨hfi, hflm, hff, hflji, hfji, hfj, hfe, hfh, hw, hmb, hmb1, hmb2, hi1, hi2, hw1, hw2, hba1, hba2, hother2⟩⟩ => by
          have hw_eq : bstk s₁ .word = bstk s .word := by
            change s₁.stk (.inl .word) = s.stk (.inl .word)
            exact hother1 (.inl .word) (by decide) (by decide) (by decide)
          have hba1₁' : (bstk s₁ .boolAux1).reverse = toBitsLSB (bstk s .maskCtr).length := by
            rw [hba1₁, hba1₀, List.append_nil, List.reverse_reverse]
          have hmc_eq : bstk s₂ .maskCtr = [] := by
            change s₂.stk (.inl .maskCtr) = []
            rw [hother2 (.inl .maskCtr) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide)]
            exact hmc₁
          have hsw_eq : sstk s₂ .segWork = [] := by
            change s₂.stk (.inr .segWork) = []
            rw [hother2 (.inr .segWork) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide),
              hother1 (.inr .segWork) (by decide) (by decide) (by decide)]
            exact hsw₀
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hsw_eq, hw, hmc_eq, hmb, hmb1, hmb2, hi1, hi2, hw1, hw2, hba1, hba2,
            fun j hj0 hj1 hj2 hj3 hj4 hj5 hj6 hj7 hj8 hj9 hj10 hj11 => ?_⟩
          · rw [hfi, hw_eq, hba1₁', checkCliqueBits_eq_raw]; simp
          · rw [hflm, hvar1]
          · rw [hff, hvar1]
          · rw [hflji, hvar1]
          · rw [hfji, hvar1]
          · rw [hfj, hvar1]
          · rw [hfe, hvar1]
          · rw [hfh, hvar1]
          · exact (hother2 j hj1 hj3 hj4 hj5 hj6 hj7 hj8 hj9 hj10 hj11).trans (hother1 j hj2 hj10 hj11))
        (fun _ _ => le_rfl)
    -- Innermost false branch: clearS .segWork -> clearB .maskCtr -> clearB .word -> load flagI := false
    let innerElse : EpProg :=
      .seq (clearS .segWork) (.seq (clearB .maskCtr) (.seq (clearB .word) (.act (.load fun r => { r with flagI := false }))))
    have hInnerElse :
        Spec innerElse
          (fun s => (sstk s .segWork).length ≤ N ∧ (bstk s .maskCtr).length ≤ N ∧ (bstk s .word).length ≤ N ∧
            bstk s .maskBits = [] ∧ bstk s .maskBits1 = [] ∧
            bstk s .maskBits2 = [] ∧ bstk s .idx1 = [] ∧
            bstk s .idx2 = [] ∧ bstk s .w1 = [] ∧ bstk s .w2 = [] ∧
            bstk s .boolAux1 = [] ∧ bstk s .boolAux2 = [])
          (fun s s' =>
            s'.var.flagI = false ∧
            s'.var.flagLoopMain = s.var.flagLoopMain ∧
            s'.var.flagFinal = s.var.flagFinal ∧
            s'.var.flagLoopJI = s.var.flagLoopJI ∧
            s'.var.flagJI = s.var.flagJI ∧
            s'.var.flagJ = s.var.flagJ ∧
            s'.var.flagEnd = s.var.flagEnd ∧
            s'.var.flagHMap = s.var.flagHMap ∧
            sstk s' .segWork = [] ∧
            bstk s' .word = [] ∧ bstk s' .maskCtr = [] ∧
            bstk s' .maskBits = [] ∧ bstk s' .maskBits1 = [] ∧
            bstk s' .maskBits2 = [] ∧ bstk s' .idx1 = [] ∧
            bstk s' .idx2 = [] ∧ bstk s' .w1 = [] ∧ bstk s' .w2 = [] ∧
            bstk s' .boolAux1 = [] ∧ bstk s' .boolAux2 = [] ∧
            (∀ j : StkId, j ≠ .inr .segWork → j ≠ .inl .word → j ≠ .inl .maskCtr →
              j ≠ .inl .maskBits → j ≠ .inl .maskBits1 → j ≠ .inl .maskBits2 →
              j ≠ .inl .idx1 → j ≠ .inl .idx2 → j ≠ .inl .w1 → j ≠ .inl .w2 →
              j ≠ .inl .boolAux1 → j ≠ .inl .boolAux2 → s'.stk j = s.stk j))
          (fun _ => 7 + 6 * N) := by
      have hbw : Spec (.seq (clearB .word) (.act (.load fun r => { r with flagI := false })))
          (fun _ => True)
          (fun s s' =>
            s'.var.flagI = false ∧
            s'.var.flagLoopMain = s.var.flagLoopMain ∧
            s'.var.flagFinal = s.var.flagFinal ∧
            s'.var.flagLoopJI = s.var.flagLoopJI ∧
            s'.var.flagJI = s.var.flagJI ∧
            s'.var.flagJ = s.var.flagJ ∧
            s'.var.flagEnd = s.var.flagEnd ∧
            s'.var.flagHMap = s.var.flagHMap ∧
            bstk s' .word = [] ∧
            (∀ j : StkId, j ≠ .inl .word → s'.stk j = s.stk j))
          (fun s => 3 + 2 * (bstk s .word).length) := by
        refine Spec.weaken
          (Spec.seq (clearB_spec .word) (Spec.act (.load fun r : Reg => { r with flagI := false }))
            (fun _ _ _ _ => trivial)
            (totalTime := fun s => 3 + 2 * (bstk s .word).length)
            (fun _ _ _ _ => by omega))
          (fun _ _ => trivial)
          (fun s s₂ _ ⟨s₁, ⟨hw1, hother1, hvar1⟩, hs₂⟩ => by
            subst hs₂
            refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hw1, hother1⟩
            all_goals (dsimp [Act.eval]; rw [hvar1]))
          (fun _ _ => le_rfl)
      have hcbw : Spec (.seq (clearB .maskCtr) (.seq (clearB .word) (.act (.load fun r => { r with flagI := false }))))
          (fun _ => True)
          (fun s s' =>
            s'.var.flagI = false ∧
            s'.var.flagLoopMain = s.var.flagLoopMain ∧
            s'.var.flagFinal = s.var.flagFinal ∧
            s'.var.flagLoopJI = s.var.flagLoopJI ∧
            s'.var.flagJI = s.var.flagJI ∧
            s'.var.flagJ = s.var.flagJ ∧
            s'.var.flagEnd = s.var.flagEnd ∧
            s'.var.flagHMap = s.var.flagHMap ∧
            bstk s' .maskCtr = [] ∧ bstk s' .word = [] ∧
            (∀ j : StkId, j ≠ .inl .maskCtr → j ≠ .inl .word → s'.stk j = s.stk j))
          (fun s => 5 + 2 * (bstk s .maskCtr).length + 2 * (bstk s .word).length) := by
        refine Spec.weaken
          (Spec.seq (clearB_spec .maskCtr) hbw (fun _ _ _ _ => trivial)
            (totalTime := fun s => 5 + 2 * (bstk s .maskCtr).length + 2 * (bstk s .word).length)
            (fun s s₁ _ ⟨_, hother1, _⟩ => by
              have hw : bstk s₁ .word = bstk s .word := hother1 (.inl .word) (by decide)
              rw [hw]; omega))
          (fun _ _ => trivial)
          (fun s s₂ _ ⟨s₁, ⟨hmc1, hother1, hvar1⟩, ⟨hfi, hflm, hff, hflji, hfji, hfj, hfe, hfh, hw2, hother2⟩⟩ => by
            have hmc2 : bstk s₂ .maskCtr = [] := by
              change s₂.stk (.inl .maskCtr) = []; rw [hother2 (.inl .maskCtr) (by decide)]; exact hmc1
            refine ⟨hfi, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hmc2, hw2, fun j hj1 hj2 => (hother2 j hj2).trans (hother1 j hj1)⟩
            · rw [hflm, hvar1]
            · rw [hff, hvar1]
            · rw [hflji, hvar1]
            · rw [hfji, hvar1]
            · rw [hfj, hvar1]
            · rw [hfe, hvar1]
            · rw [hfh, hvar1])
          (fun _ _ => le_rfl)
      let innerElsePre : EpState → Prop := fun s =>
        (sstk s .segWork).length ≤ N ∧ (bstk s .maskCtr).length ≤ N ∧ (bstk s .word).length ≤ N ∧
        bstk s .maskBits = [] ∧ bstk s .maskBits1 = [] ∧
        bstk s .maskBits2 = [] ∧ bstk s .idx1 = [] ∧
        bstk s .idx2 = [] ∧ bstk s .w1 = [] ∧ bstk s .w2 = [] ∧
        bstk s .boolAux1 = [] ∧ bstk s .boolAux2 = []
      have hcsw : Spec (clearS .segWork)
          innerElsePre
          (fun s s₁ =>
            innerElsePre s ∧
            sstk s₁ .segWork = [] ∧
            (∀ j : StkId, j ≠ .inr .segWork → s₁.stk j = s.stk j) ∧
            s₁.var = { s.var with curSrc := none })
          (fun s => 2 + 2 * (sstk s .segWork).length) :=
        Spec.weaken (clearS_spec .segWork) (fun _ _ => trivial)
          (fun _ _ hs hpost => ⟨hs, hpost⟩) (fun _ _ => le_rfl)
      refine Spec.weaken
        (Spec.seq hcsw hcbw (fun _ _ _ _ => trivial)
          (totalTime := fun _ => 7 + 6 * N)
          (fun s s₁ ⟨hswlen, hmclen, hwlen, _⟩ ⟨_, _, hother1, _⟩ => by
            have hmc_eq : bstk s₁ .maskCtr = bstk s .maskCtr := hother1 (.inl .maskCtr) (by decide)
            have hw_eq : bstk s₁ .word = bstk s .word := hother1 (.inl .word) (by decide)
            rw [hmc_eq, hw_eq]; omega))
        (fun _ hs => hs)
        (fun s s₂ ⟨_, _, _, hmb, hmb1, hmb2, hi1, hi2, hw1, hw2, hba1, hba2⟩
            ⟨s₁, ⟨_, hsw1, hother1, hvar1⟩, ⟨hfi, hflm, hff, hflji, hfji, hfj, hfe, hfh, hmc2, hw_2, hother2⟩⟩ => by
          have hsw2 : sstk s₂ .segWork = [] := by
            change s₂.stk (.inr .segWork) = []; rw [hother2 (.inr .segWork) (by decide) (by decide)]; exact hsw1
          have hframe : ∀ j : StkId, j ≠ .inr .segWork → j ≠ .inl .word → j ≠ .inl .maskCtr →
              j ≠ .inl .maskBits → j ≠ .inl .maskBits1 → j ≠ .inl .maskBits2 →
              j ≠ .inl .idx1 → j ≠ .inl .idx2 → j ≠ .inl .w1 → j ≠ .inl .w2 →
              j ≠ .inl .boolAux1 → j ≠ .inl .boolAux2 → s₂.stk j = s.stk j :=
            fun j hj0 hj1 hj2 _ _ _ _ _ _ _ _ _ => (hother2 j hj2 hj1).trans (hother1 j hj0)
          refine ⟨hfi, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hsw2, hw_2, hmc2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hframe⟩
          · rw [hflm, hvar1]
          · rw [hff, hvar1]
          · rw [hflji, hvar1]
          · rw [hfji, hvar1]
          · rw [hfj, hvar1]
          · rw [hfe, hvar1]
          · rw [hfh, hvar1]
          · change s₂.stk (.inl .maskBits) = []; rw [hother2 _ (by decide) (by decide), hother1 _ (by decide)]; exact hmb
          · change s₂.stk (.inl .maskBits1) = []; rw [hother2 _ (by decide) (by decide), hother1 _ (by decide)]; exact hmb1
          · change s₂.stk (.inl .maskBits2) = []; rw [hother2 _ (by decide) (by decide), hother1 _ (by decide)]; exact hmb2
          · change s₂.stk (.inl .idx1) = []; rw [hother2 _ (by decide) (by decide), hother1 _ (by decide)]; exact hi1
          · change s₂.stk (.inl .idx2) = []; rw [hother2 _ (by decide) (by decide), hother1 _ (by decide)]; exact hi2
          · change s₂.stk (.inl .w1) = []; rw [hother2 _ (by decide) (by decide), hother1 _ (by decide)]; exact hw1
          · change s₂.stk (.inl .w2) = []; rw [hother2 _ (by decide) (by decide), hother1 _ (by decide)]; exact hw2
          · change s₂.stk (.inl .boolAux1) = []; rw [hother2 _ (by decide) (by decide), hother1 _ (by decide)]; exact hba1
          · change s₂.stk (.inl .boolAux2) = []; rw [hother2 _ (by decide) (by decide), hother1 _ (by decide)]; exact hba2)
        (fun _ _ => le_rfl)
    -- `.d` true branch: peekS -> countRepeat .c -> popB .maskCtr -> ite (curBool.isSome && curSrc.isNone)
    let thenDProg : EpProg :=
      .seq (.act (peekS .segWork fun r x => { r with curSrc := x }))
        (.seq (.while (fun r => r.curSrc == some .c)
                (.act (.seq (popS .segWork fun r _ => r)
                  (.seq (pushB .maskCtr fun _ => true)
                    (peekS .segWork fun r x => { r with curSrc := x })))))
          (.seq (.act (popB .maskCtr fun r x => { r with curBool := x }))
            (.ite (fun r => r.curBool.isSome && r.curSrc.isNone) innerThen innerElse)))
    have hThenD :
        Spec thenDProg
          (fun s => (bstk s .word).length ≤ N ∧ (sstk s .segWork).length ≤ N ∧
            bstk s .maskCtr = [] ∧
            bstk s .maskBits = [] ∧ bstk s .maskBits1 = [] ∧
            bstk s .maskBits2 = [] ∧ bstk s .idx1 = [] ∧
            bstk s .idx2 = [] ∧ bstk s .w1 = [] ∧ bstk s .w2 = [] ∧
            bstk s .boolAux1 = [] ∧ bstk s .boolAux2 = [])
          (fun s s' =>
            (match countRepeatSrc .c 0 (sstk s .segWork) with
            | some (m + 1) => s'.var.flagI = checkCliqueBits true true (bstk s .word).reverse (toBitsLSB m)
            | _ => s'.var.flagI = false) ∧
            s'.var.flagLoopMain = s.var.flagLoopMain ∧
            s'.var.flagFinal = s.var.flagFinal ∧
            s'.var.flagLoopJI = s.var.flagLoopJI ∧
            s'.var.flagJI = s.var.flagJI ∧
            s'.var.flagJ = s.var.flagJ ∧
            s'.var.flagEnd = s.var.flagEnd ∧
            s'.var.flagHMap = s.var.flagHMap ∧
            sstk s' .segWork = [] ∧
            bstk s' .word = [] ∧ bstk s' .maskCtr = [] ∧
            bstk s' .maskBits = [] ∧ bstk s' .maskBits1 = [] ∧
            bstk s' .maskBits2 = [] ∧ bstk s' .idx1 = [] ∧
            bstk s' .idx2 = [] ∧ bstk s' .w1 = [] ∧ bstk s' .w2 = [] ∧
            bstk s' .boolAux1 = [] ∧ bstk s' .boolAux2 = [] ∧
            (∀ j : StkId, j ≠ .inr .segWork → j ≠ .inl .word → j ≠ .inl .maskCtr →
              j ≠ .inl .maskBits → j ≠ .inl .maskBits1 → j ≠ .inl .maskBits2 →
              j ≠ .inl .idx1 → j ≠ .inl .idx2 → j ≠ .inl .w1 → j ≠ .inl .w2 →
              j ≠ .inl .boolAux1 → j ≠ .inl .boolAux2 → s'.stk j = s.stk j))
          (fun _ => 90 * (N + 1) ^ 4) := by
      let afterCountPre : EpState → Prop := fun s =>
        (∃ k, bstk s .maskCtr = List.replicate k true) ∧
        (bstk s .maskCtr).length + (sstk s .segWork).length ≤ N ∧
        (bstk s .word).length ≤ N ∧
        s.var.curSrc = (sstk s .segWork).head? ∧
        (sstk s .segWork).head? ≠ some .c ∧
        bstk s .maskBits = [] ∧ bstk s .maskBits1 = [] ∧
        bstk s .maskBits2 = [] ∧ bstk s .idx1 = [] ∧
        bstk s .idx2 = [] ∧ bstk s .w1 = [] ∧ bstk s .w2 = [] ∧
        bstk s .boolAux1 = [] ∧ bstk s .boolAux2 = []
      have hPopIte :
          Spec (.seq (.act (popB .maskCtr fun r x => { r with curBool := x }))
              (.ite (fun r => r.curBool.isSome && r.curSrc.isNone) innerThen innerElse))
            afterCountPre
            (fun s s' =>
              (match countRepeatSrc .c (bstk s .maskCtr).length (sstk s .segWork) with
              | some (m + 1) => s'.var.flagI = checkCliqueBits true true (bstk s .word).reverse (toBitsLSB m)
              | _ => s'.var.flagI = false) ∧
              s'.var.flagLoopMain = s.var.flagLoopMain ∧
              s'.var.flagFinal = s.var.flagFinal ∧
              s'.var.flagLoopJI = s.var.flagLoopJI ∧
              s'.var.flagJI = s.var.flagJI ∧
              s'.var.flagJ = s.var.flagJ ∧
              s'.var.flagEnd = s.var.flagEnd ∧
              s'.var.flagHMap = s.var.flagHMap ∧
              sstk s' .segWork = [] ∧
              bstk s' .word = [] ∧ bstk s' .maskCtr = [] ∧
              bstk s' .maskBits = [] ∧ bstk s' .maskBits1 = [] ∧
              bstk s' .maskBits2 = [] ∧ bstk s' .idx1 = [] ∧
              bstk s' .idx2 = [] ∧ bstk s' .w1 = [] ∧ bstk s' .w2 = [] ∧
              bstk s' .boolAux1 = [] ∧ bstk s' .boolAux2 = [] ∧
              (∀ j : StkId, j ≠ .inr .segWork → j ≠ .inl .word → j ≠ .inl .maskCtr →
                j ≠ .inl .maskBits → j ≠ .inl .maskBits1 → j ≠ .inl .maskBits2 →
                j ≠ .inl .idx1 → j ≠ .inl .idx2 → j ≠ .inl .w1 → j ≠ .inl .w2 →
                j ≠ .inl .boolAux1 → j ≠ .inl .boolAux2 → s'.stk j = s.stk j))
            (fun _ => 82 * (N + 1) ^ 4) := by
        let itePre2 : EpState → Prop := fun s =>
          (∃ m, bstk s .maskCtr = List.replicate m true) ∧
          (bstk s .maskCtr).length ≤ N ∧ (sstk s .segWork).length ≤ N ∧ (bstk s .word).length ≤ N ∧
          s.var.curSrc = (sstk s .segWork).head? ∧
          bstk s .maskBits = [] ∧ bstk s .maskBits1 = [] ∧
          bstk s .maskBits2 = [] ∧ bstk s .idx1 = [] ∧
          bstk s .idx2 = [] ∧ bstk s .w1 = [] ∧ bstk s .w2 = [] ∧
          bstk s .boolAux1 = [] ∧ bstk s .boolAux2 = []
        have hIte2 : Spec (.ite (fun r => r.curBool.isSome && r.curSrc.isNone) innerThen innerElse)
            itePre2
            (fun s s' =>
              (if s.var.curBool.isSome && s.var.curSrc.isNone then
                s'.var.flagI = checkCliqueBits true true (bstk s .word).reverse (toBitsLSB (bstk s .maskCtr).length)
              else s'.var.flagI = false) ∧
              s'.var.flagLoopMain = s.var.flagLoopMain ∧
              s'.var.flagFinal = s.var.flagFinal ∧
              s'.var.flagLoopJI = s.var.flagLoopJI ∧
              s'.var.flagJI = s.var.flagJI ∧
              s'.var.flagJ = s.var.flagJ ∧
              s'.var.flagEnd = s.var.flagEnd ∧
              s'.var.flagHMap = s.var.flagHMap ∧
              sstk s' .segWork = [] ∧
              bstk s' .word = [] ∧ bstk s' .maskCtr = [] ∧
              bstk s' .maskBits = [] ∧ bstk s' .maskBits1 = [] ∧
              bstk s' .maskBits2 = [] ∧ bstk s' .idx1 = [] ∧
              bstk s' .idx2 = [] ∧ bstk s' .w1 = [] ∧ bstk s' .w2 = [] ∧
              bstk s' .boolAux1 = [] ∧ bstk s' .boolAux2 = [] ∧
              (∀ j : StkId, j ≠ .inr .segWork → j ≠ .inl .word → j ≠ .inl .maskCtr →
                j ≠ .inl .maskBits → j ≠ .inl .maskBits1 → j ≠ .inl .maskBits2 →
                j ≠ .inl .idx1 → j ≠ .inl .idx2 → j ≠ .inl .w1 → j ≠ .inl .w2 →
                j ≠ .inl .boolAux1 → j ≠ .inl .boolAux2 → s'.stk j = s.stk j))
            (fun _ => 81 * (N + 1) ^ 4) := by
          refine Spec.iteBounds
            (pre := itePre2)
            (Spec.weaken hInnerThen
              (fun _ ⟨⟨hm, hmle, _, hwle, hcur, hmb, hmb1, hmb2, hi1, hi2, hw1, hw2, hba1, hba2⟩, hc⟩ => by
                have hnone : ∀ s : EpState, s.var.curSrc = (sstk s .segWork).head? →
                    (s.var.curBool.isSome && s.var.curSrc.isNone) = true → sstk s .segWork = [] := by
                  intro s hcs hcond
                  cases hs : sstk s .segWork with
                  | nil => rfl
                  | cons _ _ => simp [hcs, hs] at hcond
                exact ⟨hm, hmle, hwle, hmb, hmb1, hmb2, hi1, hi2, hw1, hw2, hba1, hba2, hnone _ hcur hc⟩)
              (fun _ _ _ h => h) (fun _ _ => le_rfl))
            (Spec.weaken hInnerElse
              (fun _ ⟨⟨_, hmle, hswle, hwle, _, hmb, hmb1, hmb2, hi1, hi2, hw1, hw2, hba1, hba2⟩, _⟩ =>
                ⟨hswle, hmle, hwle, hmb, hmb1, hmb2, hi1, hi2, hw1, hw2, hba1, hba2⟩)
              (fun _ _ _ h => h) (fun _ _ => le_rfl))
            _ (fun _ => 81 * (N + 1) ^ 4)
            (fun _ _ _ hc ⟨h1, h2⟩ => ⟨by simp [hc, h1], h2⟩)
            (fun _ _ _ hnc ⟨h1, h2⟩ => ⟨by simp [hnc, h1], h2⟩)
            (fun _ _ _ => by omega)
            (fun _ _ _ => by omega)
        have hPopB : Spec (.act (popB .maskCtr fun r x => { r with curBool := x }))
            afterCountPre
            (fun s s₁ =>
              s₁ = (popB .maskCtr fun r x => { r with curBool := x }).eval s ∧ afterCountPre s)
            (fun _ => 1) :=
          Spec.weaken (Spec.act (K := StkId) (Γ := StkAlpha) _) (fun _ _ => trivial)
            (fun _ _ hs heq => ⟨heq, hs⟩) (fun _ _ => le_rfl)
        refine Spec.weaken
          (Spec.seq hPopB hIte2
            (fun s s₁ _ ⟨hs₁, ⟨k, hk⟩, hsum, hwle, hcur, _, hmb, hmb1, hmb2, hi1, hi2, hw1, hw2, hba1, hba2⟩ => by
              subst hs₁
              refine ⟨⟨k - 1, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
              · have hk' : s.stk (.inl .maskCtr) = List.replicate k true := hk
                dsimp [bstk, Act.eval, popB]; rw [Function.update_self, hk']; cases k <;> simp
              · have hk' : s.stk (.inl .maskCtr) = List.replicate k true := hk
                dsimp only [bstk, sstk] at hsum
                dsimp [bstk, Act.eval, popB]; rw [Function.update_self, hk']; rw [hk'] at hsum; simp at hsum ⊢; omega
              · change (sstk s .segWork).length ≤ N; omega
              · exact hwle
              · dsimp [Act.eval, popB, sstk]; rw [Function.update_of_ne (by decide)]; exact hcur
              · exact hmb
              · exact hmb1
              · exact hmb2
              · exact hi1
              · exact hi2
              · exact hw1
              · exact hw2
              · exact hba1
              · exact hba2)
            (totalTime := fun _ => 82 * (N + 1) ^ 4)
            (fun _ _ _ _ => by omega))
          (fun _ hs => hs)
          (fun s s₂ ⟨⟨k, hk⟩, _, _, hcur, hne, _, _, _, _, _, _, _, _, _⟩
              ⟨s₁, ⟨hs₁, _⟩, ⟨hif, hflm, hff, hflji, hfji, hfj, hfe, hfh, hsw, hw, hmc, hmb, hmb1, hmb2, hi1, hi2, hw1, hw2, hba1, hba2, hother⟩⟩ => by
            have hcb₁ : s₁.var.curBool = (bstk s .maskCtr).head? := by rw [hs₁]; rfl
            have hcs₁ : s₁.var.curSrc = (sstk s .segWork).head? := by rw [hs₁]; exact hcur
            have hword₁ : bstk s₁ .word = bstk s .word := by
              rw [hs₁]; dsimp [bstk, Act.eval, popB]; rw [Function.update_of_ne (by decide)]
            have hmc₁_len : (bstk s₁ .maskCtr).length = k - 1 := by
              have hk' : s.stk (.inl .maskCtr) = List.replicate k true := hk
              rw [hs₁]; dsimp [bstk, Act.eval, popB]; rw [Function.update_self, hk']; cases k <;> simp
            have hmc_len : (bstk s .maskCtr).length = k := by rw [hk, List.length_replicate]
            have hcnt : countRepeatSrc .c (bstk s .maskCtr).length (sstk s .segWork) =
                if (sstk s .segWork).isEmpty then some k else none := by
              rw [countRepeatSrc_eq_of_split, splitLeadingRepeat_stop .c _ _ hne, hmc_len]
            have hflag_eq :
                (match countRepeatSrc .c (bstk s .maskCtr).length (sstk s .segWork) with
                | some (m + 1) => s₂.var.flagI = checkCliqueBits true true (bstk s .word).reverse (toBitsLSB m)
                | _ => s₂.var.flagI = false) := by
              cases k with
              | zero =>
                have hk0 : bstk s .maskCtr = [] := hk
                have hcond_f : (s₁.var.curBool.isSome && s₁.var.curSrc.isNone) = false := by
                  simp [hcb₁, hk0]
                rw [hcond_f, if_neg Bool.false_ne_true] at hif
                rw [hcnt]
                cases (sstk s .segWork).isEmpty <;> simpa using hif
              | succ k' =>
                have hkpos : bstk s .maskCtr = true :: List.replicate k' true := hk
                have hcb_true : s₁.var.curBool = some true := by simp [hcb₁, hkpos]
                cases hsw_s : sstk s .segWork with
                | nil =>
                  have hcond_t : (s₁.var.curBool.isSome && s₁.var.curSrc.isNone) = true := by
                    simp [hcb_true, hcs₁, hsw_s]
                  rw [hcond_t, if_pos rfl] at hif
                  rw [hword₁, hmc₁_len] at hif
                  have hk'_eq : k' + 1 - 1 = k' := by omega
                  rw [hk'_eq] at hif
                  rw [hsw_s] at hcnt
                  rw [hcnt]
                  simpa using hif
                | cons x xs =>
                  have hcond_f : (s₁.var.curBool.isSome && s₁.var.curSrc.isNone) = false := by
                    simp [hcb_true, hcs₁, hsw_s]
                  rw [hcond_f, if_neg Bool.false_ne_true] at hif
                  rw [hsw_s] at hcnt
                  rw [hcnt]
                  simpa using hif
            refine ⟨hflag_eq, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hsw, hw, hmc, hmb, hmb1, hmb2, hi1, hi2, hw1, hw2, hba1, hba2,
              fun j hj0 hj1 hj2 hj3 hj4 hj5 hj6 hj7 hj8 hj9 hj10 hj11 => ?_⟩
            · rw [hflm, hs₁]; rfl
            · rw [hff, hs₁]; rfl
            · rw [hflji, hs₁]; rfl
            · rw [hfji, hs₁]; rfl
            · rw [hfj, hs₁]; rfl
            · rw [hfe, hs₁]; rfl
            · rw [hfh, hs₁]; rfl
            · refine (hother j hj0 hj1 hj2 hj3 hj4 hj5 hj6 hj7 hj8 hj9 hj10 hj11).trans ?_
              rw [hs₁]; dsimp [Act.eval, popB]; rw [Function.update_of_ne hj2])
          (fun _ _ => le_rfl)
      have hCountPopIte :
          Spec (.seq (.while (fun r => r.curSrc == some .c)
                  (.act (.seq (popS .segWork fun r _ => r)
                    (.seq (pushB .maskCtr fun _ => true)
                      (peekS .segWork fun r x => { r with curSrc := x })))))
                (.seq (.act (popB .maskCtr fun r x => { r with curBool := x }))
                  (.ite (fun r => r.curBool.isSome && r.curSrc.isNone) innerThen innerElse)))
            (fun s => s.var.curSrc = (sstk s .segWork).head? ∧
              (bstk s .word).length ≤ N ∧ (sstk s .segWork).length ≤ N ∧
              bstk s .maskCtr = [] ∧
              bstk s .maskBits = [] ∧ bstk s .maskBits1 = [] ∧
              bstk s .maskBits2 = [] ∧ bstk s .idx1 = [] ∧
              bstk s .idx2 = [] ∧ bstk s .w1 = [] ∧ bstk s .w2 = [] ∧
              bstk s .boolAux1 = [] ∧ bstk s .boolAux2 = [])
            (fun s s' =>
              (match countRepeatSrc .c 0 (sstk s .segWork) with
              | some (m + 1) => s'.var.flagI = checkCliqueBits true true (bstk s .word).reverse (toBitsLSB m)
              | _ => s'.var.flagI = false) ∧
              s'.var.flagLoopMain = s.var.flagLoopMain ∧
              s'.var.flagFinal = s.var.flagFinal ∧
              s'.var.flagLoopJI = s.var.flagLoopJI ∧
              s'.var.flagJI = s.var.flagJI ∧
              s'.var.flagJ = s.var.flagJ ∧
              s'.var.flagEnd = s.var.flagEnd ∧
              s'.var.flagHMap = s.var.flagHMap ∧
              sstk s' .segWork = [] ∧
              bstk s' .word = [] ∧ bstk s' .maskCtr = [] ∧
              bstk s' .maskBits = [] ∧ bstk s' .maskBits1 = [] ∧
              bstk s' .maskBits2 = [] ∧ bstk s' .idx1 = [] ∧
              bstk s' .idx2 = [] ∧ bstk s' .w1 = [] ∧ bstk s' .w2 = [] ∧
              bstk s' .boolAux1 = [] ∧ bstk s' .boolAux2 = [] ∧
              (∀ j : StkId, j ≠ .inr .segWork → j ≠ .inl .word → j ≠ .inl .maskCtr →
                j ≠ .inl .maskBits → j ≠ .inl .maskBits1 → j ≠ .inl .maskBits2 →
                j ≠ .inl .idx1 → j ≠ .inl .idx2 → j ≠ .inl .w1 → j ≠ .inl .w2 →
                j ≠ .inl .boolAux1 → j ≠ .inl .boolAux2 → s'.stk j = s.stk j))
            (fun _ => 85 * (N + 1) ^ 4) := by
        have hCnt :
            Spec (.while (fun r => r.curSrc == some .c)
                (.act (.seq (popS .segWork fun r _ => r)
                  (.seq (pushB .maskCtr fun _ => true)
                    (peekS .segWork fun r x => { r with curSrc := x })))))
              (fun s => s.var.curSrc = (sstk s .segWork).head? ∧
                (bstk s .word).length ≤ N ∧ (sstk s .segWork).length ≤ N ∧
                bstk s .maskCtr = [] ∧
                bstk s .maskBits = [] ∧ bstk s .maskBits1 = [] ∧
                bstk s .maskBits2 = [] ∧ bstk s .idx1 = [] ∧
                bstk s .idx2 = [] ∧ bstk s .w1 = [] ∧ bstk s .w2 = [] ∧
                bstk s .boolAux1 = [] ∧ bstk s .boolAux2 = [])
              (fun s s₁ =>
                ((bstk s .word).length ≤ N ∧ (sstk s .segWork).length ≤ N ∧
                  bstk s .maskCtr = [] ∧
                  bstk s .maskBits = [] ∧ bstk s .maskBits1 = [] ∧
                  bstk s .maskBits2 = [] ∧ bstk s .idx1 = [] ∧
                  bstk s .idx2 = [] ∧ bstk s .w1 = [] ∧ bstk s .w2 = [] ∧
                  bstk s .boolAux1 = [] ∧ bstk s .boolAux2 = []) ∧
                splitLeadingRepeat .c (bstk s₁ .maskCtr).length (sstk s₁ .segWork) =
                  splitLeadingRepeat .c (bstk s .maskCtr).length (sstk s .segWork) ∧
                (sstk s₁ .segWork).head? ≠ some .c ∧
                (∃ k', bstk s₁ .maskCtr = List.replicate k' true) ∧
                (bstk s₁ .maskCtr).length + (sstk s₁ .segWork).length =
                  (bstk s .maskCtr).length + (sstk s .segWork).length ∧
                s₁.var.curSrc = (sstk s₁ .segWork).head? ∧
                (∀ j, j ≠ .inr .segWork → j ≠ .inl .maskCtr → s₁.stk j = s.stk j) ∧
                s₁.var = { s.var with curSrc := s₁.var.curSrc })
              (fun s => 1 + 2 * (sstk s .segWork).length) :=
          Spec.weaken (countRepeatProg_spec .c)
            (fun s ⟨hcur, _, _, hmc, _⟩ => ⟨hcur, 0, by simp [hmc]⟩)
            (fun _ _ hs hpost => ⟨hs.2, hpost⟩)
            (fun _ _ => le_rfl)
        refine Spec.weaken
          (Spec.seq hCnt hPopIte
            (fun s s₁ _ ⟨⟨hwle, hswle, hmc₀, hmb₀, hmb1₀, hmb2₀, hi1₀, hi2₀, hw1₀, hw2₀, hba1₀, hba2₀⟩,
                _, hne₁, hk₁, hlen₁, hcur₁, hother₁, _⟩ => by
              have hmc_len₀ : (bstk s .maskCtr).length = 0 := by rw [hmc₀, List.length_nil]
              refine ⟨hk₁, ?_, ?_, hcur₁, hne₁, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
              · rw [hlen₁, hmc_len₀]; omega
              · change (s₁.stk (.inl .word)).length ≤ N
                rw [hother₁ (.inl .word) (by decide) (by decide)]; exact hwle
              · change s₁.stk (.inl .maskBits) = []; rw [hother₁ (.inl .maskBits) (by decide) (by decide)]; exact hmb₀
              · change s₁.stk (.inl .maskBits1) = []; rw [hother₁ (.inl .maskBits1) (by decide) (by decide)]; exact hmb1₀
              · change s₁.stk (.inl .maskBits2) = []; rw [hother₁ (.inl .maskBits2) (by decide) (by decide)]; exact hmb2₀
              · change s₁.stk (.inl .idx1) = []; rw [hother₁ (.inl .idx1) (by decide) (by decide)]; exact hi1₀
              · change s₁.stk (.inl .idx2) = []; rw [hother₁ (.inl .idx2) (by decide) (by decide)]; exact hi2₀
              · change s₁.stk (.inl .w1) = []; rw [hother₁ (.inl .w1) (by decide) (by decide)]; exact hw1₀
              · change s₁.stk (.inl .w2) = []; rw [hother₁ (.inl .w2) (by decide) (by decide)]; exact hw2₀
              · change s₁.stk (.inl .boolAux1) = []; rw [hother₁ (.inl .boolAux1) (by decide) (by decide)]; exact hba1₀
              · change s₁.stk (.inl .boolAux2) = []; rw [hother₁ (.inl .boolAux2) (by decide) (by decide)]; exact hba2₀)
            (totalTime := fun _ => 85 * (N + 1) ^ 4)
            (fun s _ ⟨_, _, hswle, _⟩ _ => by omega))
          (fun _ hs => hs)
          (fun s s₂ _ ⟨s₁, ⟨⟨_, _, hmc₀, _⟩, hsp₁, _, _, _, _, hother₁, hvar₁⟩,
              ⟨hmatch₁, hflm, hff, hflji, hfji, hfj, hfe, hfh, hsw, hw, hmc, hmb, hmb1, hmb2, hi1, hi2, hw1, hw2, hba1, hba2, hother₂⟩⟩ => by
            have hmc_len₀ : (bstk s .maskCtr).length = 0 := by rw [hmc₀, List.length_nil]
            have hcnt_eq : countRepeatSrc .c (bstk s₁ .maskCtr).length (sstk s₁ .segWork) =
                countRepeatSrc .c 0 (sstk s .segWork) := by
              rw [countRepeatSrc_eq_of_split, countRepeatSrc_eq_of_split, hsp₁, hmc_len₀]
            have hw₁_eq : bstk s₁ .word = bstk s .word := hother₁ (.inl .word) (by decide) (by decide)
            rw [hcnt_eq, hw₁_eq] at hmatch₁
            refine ⟨hmatch₁, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hsw, hw, hmc, hmb, hmb1, hmb2, hi1, hi2, hw1, hw2, hba1, hba2,
              fun j hj0 hj1 hj2 hj3 hj4 hj5 hj6 hj7 hj8 hj9 hj10 hj11 =>
                (hother₂ j hj0 hj1 hj2 hj3 hj4 hj5 hj6 hj7 hj8 hj9 hj10 hj11).trans (hother₁ j hj0 hj2)⟩
            · rw [hflm, hvar₁]
            · rw [hff, hvar₁]
            · rw [hflji, hvar₁]
            · rw [hfji, hvar₁]
            · rw [hfj, hvar₁]
            · rw [hfe, hvar₁]
            · rw [hfh, hvar₁])
          (fun _ _ => le_rfl)
      have hPeek : Spec (.act (peekS .segWork fun r x => { r with curSrc := x }))
          (fun s => (bstk s .word).length ≤ N ∧ (sstk s .segWork).length ≤ N ∧
            bstk s .maskCtr = [] ∧
            bstk s .maskBits = [] ∧ bstk s .maskBits1 = [] ∧
            bstk s .maskBits2 = [] ∧ bstk s .idx1 = [] ∧
            bstk s .idx2 = [] ∧ bstk s .w1 = [] ∧ bstk s .w2 = [] ∧
            bstk s .boolAux1 = [] ∧ bstk s .boolAux2 = [])
          (fun s s₁ => s₁ = (peekS .segWork fun r x => { r with curSrc := x }).eval s ∧
            (bstk s .word).length ≤ N ∧ (sstk s .segWork).length ≤ N ∧
            bstk s .maskCtr = [] ∧
            bstk s .maskBits = [] ∧ bstk s .maskBits1 = [] ∧
            bstk s .maskBits2 = [] ∧ bstk s .idx1 = [] ∧
            bstk s .idx2 = [] ∧ bstk s .w1 = [] ∧ bstk s .w2 = [] ∧
            bstk s .boolAux1 = [] ∧ bstk s .boolAux2 = [])
          (fun _ => 1) :=
        Spec.weaken (Spec.act (K := StkId) (Γ := StkAlpha) _) (fun _ _ => trivial)
          (fun _ _ hs heq => ⟨heq, hs⟩) (fun _ _ => le_rfl)
      refine Spec.weaken
        (Spec.seq hPeek hCountPopIte
          (fun _ s₁ _ ⟨hs₁, hwle, hswle, hmc, hmb, hmb1, hmb2, hi1, hi2, hw1, hw2, hba1, hba2⟩ => by
            subst hs₁
            exact ⟨rfl, hwle, hswle, hmc, hmb, hmb1, hmb2, hi1, hi2, hw1, hw2, hba1, hba2⟩)
          (totalTime := fun _ => 90 * (N + 1) ^ 4)
          (fun _ _ _ _ => by omega))
        (fun _ hs => hs)
        (fun s s₂ _ ⟨s₁, ⟨hs₁, _⟩, ⟨hmatch, hflm, hff, hflji, hfji, hfj, hfe, hfh, hsw, hw, hmc, hmb, hmb1, hmb2, hi1, hi2, hw1, hw2, hba1, hba2, hother⟩⟩ => by
          subst hs₁
          exact ⟨hmatch, hflm, hff, hflji, hfji, hfj, hfe, hfh, hsw, hw, hmc, hmb, hmb1, hmb2, hi1, hi2, hw1, hw2, hba1, hba2, hother⟩)
        (fun _ _ => le_rfl)
    -- `.d` false branch: clearS .segWork -> clearB .word -> load flagI := false
    let elseDProg : EpProg :=
      .seq (clearS .segWork) (.seq (clearB .word) (.act (.load fun r => { r with flagI := false })))
    have hElseD :
        Spec elseDProg
          (fun s => (bstk s .word).length ≤ N ∧ (sstk s .segWork).length ≤ N ∧
            bstk s .maskCtr = [] ∧
            bstk s .maskBits = [] ∧ bstk s .maskBits1 = [] ∧
            bstk s .maskBits2 = [] ∧ bstk s .idx1 = [] ∧
            bstk s .idx2 = [] ∧ bstk s .w1 = [] ∧ bstk s .w2 = [] ∧
            bstk s .boolAux1 = [] ∧ bstk s .boolAux2 = [])
          (fun s s' =>
            s'.var.flagI = false ∧
            s'.var.flagLoopMain = s.var.flagLoopMain ∧
            s'.var.flagFinal = s.var.flagFinal ∧
            s'.var.flagLoopJI = s.var.flagLoopJI ∧
            s'.var.flagJI = s.var.flagJI ∧
            s'.var.flagJ = s.var.flagJ ∧
            s'.var.flagEnd = s.var.flagEnd ∧
            s'.var.flagHMap = s.var.flagHMap ∧
            sstk s' .segWork = [] ∧
            bstk s' .word = [] ∧ bstk s' .maskCtr = [] ∧
            bstk s' .maskBits = [] ∧ bstk s' .maskBits1 = [] ∧
            bstk s' .maskBits2 = [] ∧ bstk s' .idx1 = [] ∧
            bstk s' .idx2 = [] ∧ bstk s' .w1 = [] ∧ bstk s' .w2 = [] ∧
            bstk s' .boolAux1 = [] ∧ bstk s' .boolAux2 = [] ∧
            (∀ j : StkId, j ≠ .inr .segWork → j ≠ .inl .word → j ≠ .inl .maskCtr →
              j ≠ .inl .maskBits → j ≠ .inl .maskBits1 → j ≠ .inl .maskBits2 →
              j ≠ .inl .idx1 → j ≠ .inl .idx2 → j ≠ .inl .w1 → j ≠ .inl .w2 →
              j ≠ .inl .boolAux1 → j ≠ .inl .boolAux2 → s'.stk j = s.stk j))
          (fun _ => 90 * (N + 1) ^ 4) := by
      have hbw : Spec (.seq (clearB .word) (.act (.load fun r => { r with flagI := false })))
          (fun _ => True)
          (fun s s' =>
            s'.var.flagI = false ∧
            s'.var.flagLoopMain = s.var.flagLoopMain ∧
            s'.var.flagFinal = s.var.flagFinal ∧
            s'.var.flagLoopJI = s.var.flagLoopJI ∧
            s'.var.flagJI = s.var.flagJI ∧
            s'.var.flagJ = s.var.flagJ ∧
            s'.var.flagEnd = s.var.flagEnd ∧
            s'.var.flagHMap = s.var.flagHMap ∧
            bstk s' .word = [] ∧
            (∀ j : StkId, j ≠ .inl .word → s'.stk j = s.stk j))
          (fun s => 3 + 2 * (bstk s .word).length) := by
        refine Spec.weaken
          (Spec.seq (clearB_spec .word) (Spec.act (.load fun r : Reg => { r with flagI := false }))
            (fun _ _ _ _ => trivial)
            (totalTime := fun s => 3 + 2 * (bstk s .word).length)
            (fun _ _ _ _ => by omega))
          (fun _ _ => trivial)
          (fun s s₂ _ ⟨s₁, ⟨hw1, hother1, hvar1⟩, hs₂⟩ => by
            subst hs₂
            refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hw1, hother1⟩
            all_goals (dsimp [Act.eval]; rw [hvar1]))
          (fun _ _ => le_rfl)
      let elseDPre : EpState → Prop := fun s =>
        (bstk s .word).length ≤ N ∧ (sstk s .segWork).length ≤ N ∧
        bstk s .maskCtr = [] ∧
        bstk s .maskBits = [] ∧ bstk s .maskBits1 = [] ∧
        bstk s .maskBits2 = [] ∧ bstk s .idx1 = [] ∧
        bstk s .idx2 = [] ∧ bstk s .w1 = [] ∧ bstk s .w2 = [] ∧
        bstk s .boolAux1 = [] ∧ bstk s .boolAux2 = []
      have hcsw : Spec (clearS .segWork)
          elseDPre
          (fun s s₁ =>
            elseDPre s ∧
            sstk s₁ .segWork = [] ∧
            (∀ j : StkId, j ≠ .inr .segWork → s₁.stk j = s.stk j) ∧
            s₁.var = { s.var with curSrc := none })
          (fun s => 2 + 2 * (sstk s .segWork).length) :=
        Spec.weaken (clearS_spec .segWork) (fun _ _ => trivial)
          (fun _ _ hs hpost => ⟨hs, hpost⟩) (fun _ _ => le_rfl)
      refine Spec.weaken
        (Spec.seq hcsw hbw (fun _ _ _ _ => trivial)
          (totalTime := fun _ => 90 * (N + 1) ^ 4)
          (fun s s₁ ⟨hwle, hswle, _⟩ ⟨_, _, hother1, _⟩ => by
            have hw_eq : bstk s₁ .word = bstk s .word := hother1 (.inl .word) (by decide)
            rw [hw_eq]; omega))
        (fun _ hs => hs)
        (fun s s₂ ⟨_, _, hmc, hmb, hmb1, hmb2, hi1, hi2, hw1, hw2, hba1, hba2⟩
            ⟨s₁, ⟨_, hsw1, hother1, hvar1⟩, ⟨hfi, hflm, hff, hflji, hfji, hfj, hfe, hfh, hw_2, hother2⟩⟩ => by
          have hsw2 : sstk s₂ .segWork = [] := by
            change s₂.stk (.inr .segWork) = []; rw [hother2 (.inr .segWork) (by decide)]; exact hsw1
          have hframe : ∀ j : StkId, j ≠ .inr .segWork → j ≠ .inl .word → j ≠ .inl .maskCtr →
              j ≠ .inl .maskBits → j ≠ .inl .maskBits1 → j ≠ .inl .maskBits2 →
              j ≠ .inl .idx1 → j ≠ .inl .idx2 → j ≠ .inl .w1 → j ≠ .inl .w2 →
              j ≠ .inl .boolAux1 → j ≠ .inl .boolAux2 → s₂.stk j = s.stk j :=
            fun j hj0 hj1 _ _ _ _ _ _ _ _ _ _ => (hother2 j hj1).trans (hother1 j hj0)
          refine ⟨hfi, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hsw2, hw_2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hframe⟩
          · rw [hflm, hvar1]
          · rw [hff, hvar1]
          · rw [hflji, hvar1]
          · rw [hfji, hvar1]
          · rw [hfj, hvar1]
          · rw [hfe, hvar1]
          · rw [hfh, hvar1]
          · change s₂.stk (.inl .maskCtr) = []; rw [hother2 _ (by decide), hother1 _ (by decide)]; exact hmc
          · change s₂.stk (.inl .maskBits) = []; rw [hother2 _ (by decide), hother1 _ (by decide)]; exact hmb
          · change s₂.stk (.inl .maskBits1) = []; rw [hother2 _ (by decide), hother1 _ (by decide)]; exact hmb1
          · change s₂.stk (.inl .maskBits2) = []; rw [hother2 _ (by decide), hother1 _ (by decide)]; exact hmb2
          · change s₂.stk (.inl .idx1) = []; rw [hother2 _ (by decide), hother1 _ (by decide)]; exact hi1
          · change s₂.stk (.inl .idx2) = []; rw [hother2 _ (by decide), hother1 _ (by decide)]; exact hi2
          · change s₂.stk (.inl .w1) = []; rw [hother2 _ (by decide), hother1 _ (by decide)]; exact hw1
          · change s₂.stk (.inl .w2) = []; rw [hother2 _ (by decide), hother1 _ (by decide)]; exact hw2
          · change s₂.stk (.inl .boolAux1) = []; rw [hother2 _ (by decide), hother1 _ (by decide)]; exact hba1
          · change s₂.stk (.inl .boolAux2) = []; rw [hother2 _ (by decide), hother1 _ (by decide)]; exact hba2)
        (fun _ _ => le_rfl)
    let iteDPre : EpState → Prop := fun s =>
      (bstk s .word).length ≤ N ∧ (sstk s .segWork).length ≤ N ∧
      bstk s .maskCtr = [] ∧
      bstk s .maskBits = [] ∧ bstk s .maskBits1 = [] ∧
      bstk s .maskBits2 = [] ∧ bstk s .idx1 = [] ∧
      bstk s .idx2 = [] ∧ bstk s .w1 = [] ∧ bstk s .w2 = [] ∧
      bstk s .boolAux1 = [] ∧ bstk s .boolAux2 = []
    have hIteD : Spec (.ite (fun r => r.curSrc == some .d) thenDProg elseDProg)
        iteDPre
        (fun s s' =>
          (if s.var.curSrc == some .d then
            match countRepeatSrc .c 0 (sstk s .segWork) with
            | some (m + 1) => s'.var.flagI = checkCliqueBits true true (bstk s .word).reverse (toBitsLSB m)
            | _ => s'.var.flagI = false
          else s'.var.flagI = false) ∧
          s'.var.flagLoopMain = s.var.flagLoopMain ∧
          s'.var.flagFinal = s.var.flagFinal ∧
          s'.var.flagLoopJI = s.var.flagLoopJI ∧
          s'.var.flagJI = s.var.flagJI ∧
          s'.var.flagJ = s.var.flagJ ∧
          s'.var.flagEnd = s.var.flagEnd ∧
          s'.var.flagHMap = s.var.flagHMap ∧
          sstk s' .segWork = [] ∧
          bstk s' .word = [] ∧ bstk s' .maskCtr = [] ∧
          bstk s' .maskBits = [] ∧ bstk s' .maskBits1 = [] ∧
          bstk s' .maskBits2 = [] ∧ bstk s' .idx1 = [] ∧
          bstk s' .idx2 = [] ∧ bstk s' .w1 = [] ∧ bstk s' .w2 = [] ∧
          bstk s' .boolAux1 = [] ∧ bstk s' .boolAux2 = [] ∧
          (∀ j : StkId, j ≠ .inr .segWork → j ≠ .inl .word → j ≠ .inl .maskCtr →
            j ≠ .inl .maskBits → j ≠ .inl .maskBits1 → j ≠ .inl .maskBits2 →
            j ≠ .inl .idx1 → j ≠ .inl .idx2 → j ≠ .inl .w1 → j ≠ .inl .w2 →
            j ≠ .inl .boolAux1 → j ≠ .inl .boolAux2 → s'.stk j = s.stk j))
        (fun _ => 91 * (N + 1) ^ 4) :=
      Spec.iteBounds
        (pre := iteDPre)
        (Spec.weaken hThenD (fun _ h => h.1) (fun _ _ _ h => h) (fun _ _ => le_rfl))
        (Spec.weaken hElseD (fun _ h => h.1) (fun _ _ _ h => h) (fun _ _ => le_rfl))
        _ (fun _ => 91 * (N + 1) ^ 4)
        (fun _ _ _ hc ⟨h1, h2⟩ => ⟨by simp [hc, h1], h2⟩)
        (fun _ _ _ hnc ⟨h1, h2⟩ => ⟨by simp [hnc, h1], h2⟩)
        (fun _ _ _ => by omega)
        (fun _ _ _ => by omega)
    let afterParsePre : EpState → Prop := fun s =>
      x₀ ≠ [] ∧
      (bstk s .word).length + (sstk s .segWork).length = N ∧
      (sstk s .segWork).head? ≠ some .b0 ∧
      (sstk s .segWork).head? ≠ some .b1 ∧
      parseSigmaRevAux (bstk s .word) (sstk s .segWork) = parseSigmaRevAux [] x₀ ∧
      bstk s .maskCtr = [] ∧
      bstk s .maskBits = [] ∧ bstk s .maskBits1 = [] ∧
      bstk s .maskBits2 = [] ∧ bstk s .idx1 = [] ∧
      bstk s .idx2 = [] ∧ bstk s .w1 = [] ∧ bstk s .w2 = [] ∧
      bstk s .boolAux1 = [] ∧ bstk s .boolAux2 = []
    have hPopD :
        Spec (.seq (.act (popS .segWork fun r x => { r with curSrc := x }))
            (.ite (fun r => r.curSrc == some .d) thenDProg elseDProg))
          afterParsePre
          (fun s s' =>
            s'.var.flagI = checkTaggedI x₀ ∧
            s'.var.flagLoopMain = s.var.flagLoopMain ∧
            s'.var.flagFinal = s.var.flagFinal ∧
            s'.var.flagLoopJI = s.var.flagLoopJI ∧
            s'.var.flagJI = s.var.flagJI ∧
            s'.var.flagJ = s.var.flagJ ∧
            s'.var.flagEnd = s.var.flagEnd ∧
            s'.var.flagHMap = s.var.flagHMap ∧
            sstk s' .segWork = [] ∧
            bstk s' .word = [] ∧ bstk s' .maskCtr = [] ∧
            bstk s' .maskBits = [] ∧ bstk s' .maskBits1 = [] ∧
            bstk s' .maskBits2 = [] ∧ bstk s' .idx1 = [] ∧
            bstk s' .idx2 = [] ∧ bstk s' .w1 = [] ∧ bstk s' .w2 = [] ∧
            bstk s' .boolAux1 = [] ∧ bstk s' .boolAux2 = [] ∧
            (∀ j : StkId, j ≠ .inr .segWork → j ≠ .inl .word → j ≠ .inl .maskCtr →
              j ≠ .inl .maskBits → j ≠ .inl .maskBits1 → j ≠ .inl .maskBits2 →
              j ≠ .inl .idx1 → j ≠ .inl .idx2 → j ≠ .inl .w1 → j ≠ .inl .w2 →
              j ≠ .inl .boolAux1 → j ≠ .inl .boolAux2 → s'.stk j = s.stk j))
          (fun _ => 92 * (N + 1) ^ 4) := by
      have hPopS : Spec (.act (popS .segWork fun r x => { r with curSrc := x }))
          afterParsePre
          (fun s s₁ => s₁ = (popS .segWork fun r x => { r with curSrc := x }).eval s ∧ afterParsePre s)
          (fun _ => 1) :=
        Spec.weaken (Spec.act (K := StkId) (Γ := StkAlpha) _) (fun _ _ => trivial)
          (fun _ _ hs heq => ⟨heq, hs⟩) (fun _ _ => le_rfl)
      refine Spec.weaken
        (Spec.seq hPopS hIteD
          (fun s s₁ _ ⟨hs₁, _, hsum, _, _, _, hmc, hmb, hmb1, hmb2, hi1, hi2, hw1, hw2, hba1, hba2⟩ => by
            subst hs₁
            refine ⟨?_, ?_, hmc, hmb, hmb1, hmb2, hi1, hi2, hw1, hw2, hba1, hba2⟩
            · change (bstk s .word).length ≤ N; omega
            · dsimp only [sstk] at hsum
              dsimp [sstk, Act.eval, popS]; rw [Function.update_self]
              cases hsw_c : s.stk (.inr .segWork) <;> simp [hsw_c] at hsum ⊢ ; omega)
          (totalTime := fun _ => 92 * (N + 1) ^ 4)
          (fun _ _ _ _ => by omega))
        (fun _ hs => hs)
        (fun s s₂ ⟨hxne, _, h0, h1, hparse, _⟩
            ⟨s₁, ⟨hs₁, _⟩, ⟨hif, hflm, hff, hflji, hfji, hfj, hfe, hfh, hsw, hw, hmc, hmb, hmb1, hmb2, hi1, hi2, hw1, hw2, hba1, hba2, hother⟩⟩ => by
          have htag : checkTaggedI x₀ =
              match parseSigmaRevAux [] x₀ with
              | some (iRev, .d :: rest) =>
                match countRepeatSrc .c 0 rest with
                | some (m + 1) => checkCliqueBits true true iRev.reverse (toBitsLSB m)
                | _ => false
              | _ => false := by
            cases hx₀ : x₀ with
            | nil => exact absurd hx₀ hxne
            | cons _ _ => rfl
          have hword₁ : bstk s₁ .word = bstk s .word := by
            rw [hs₁]; dsimp [bstk, Act.eval, popS]; rw [Function.update_of_ne (by decide)]
          have hfi : s₂.var.flagI = checkTaggedI x₀ := by
            cases hsw_s : sstk s .segWork with
            | nil =>
              have hparse_eq : parseSigmaRevAux [] x₀ = some (bstk s .word, []) := by
                rw [← hparse, hsw_s]; rfl
              have hcs₁ : s₁.var.curSrc = none := by
                dsimp only [sstk] at hsw_s
                rw [hs₁]; dsimp [Act.eval, popS]; rw [hsw_s]; rfl
              rw [hcs₁] at hif
              change s₂.var.flagI = false at hif
              rw [htag, hparse_eq, hif]
            | cons y rest =>
              have hy0 : (y :: rest).head? ≠ some .b0 := by simpa [hsw_s] using h0
              have hy1 : (y :: rest).head? ≠ some .b1 := by simpa [hsw_s] using h1
              have hparse_eq : parseSigmaRevAux [] x₀ = some (bstk s .word, y :: rest) := by
                rw [← hparse, hsw_s]; exact parseSigmaRevAux_stop _ _ hy0 hy1
              have hcs₁ : s₁.var.curSrc = some y := by
                dsimp only [sstk] at hsw_s
                rw [hs₁]; dsimp [Act.eval, popS]; rw [hsw_s]; rfl
              have hsw₁ : sstk s₁ .segWork = rest := by
                dsimp only [sstk] at hsw_s
                rw [hs₁]; dsimp [sstk, Act.eval, popS]; rw [Function.update_self, hsw_s]; rfl
              rw [hcs₁] at hif
              cases y with
              | d =>
                simp only [beq_self_eq_true, ↓reduceIte] at hif
                rw [hsw₁, hword₁] at hif
                rw [htag, hparse_eq]; dsimp only
                cases hcnt : countRepeatSrc .c 0 rest with
                | none => simp [hcnt] at hif ⊢; exact hif
                | some v =>
                  cases v with
                  | zero => simp [hcnt] at hif ⊢; exact hif
                  | succ m => simp [hcnt] at hif ⊢; exact hif
              | b0 | b1 | a | c | e | f | g =>
                rw [htag, hparse_eq]
                change s₂.var.flagI = false at hif
                exact hif
          refine ⟨hfi, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hsw, hw, hmc, hmb, hmb1, hmb2, hi1, hi2, hw1, hw2, hba1, hba2,
            fun j hj0 hj1 hj2 hj3 hj4 hj5 hj6 hj7 hj8 hj9 hj10 hj11 => ?_⟩
          · rw [hflm, hs₁]; rfl
          · rw [hff, hs₁]; rfl
          · rw [hflji, hs₁]; rfl
          · rw [hfji, hs₁]; rfl
          · rw [hfj, hs₁]; rfl
          · rw [hfe, hs₁]; rfl
          · rw [hfh, hs₁]; rfl
          · refine (hother j hj0 hj1 hj2 hj3 hj4 hj5 hj6 hj7 hj8 hj9 hj10 hj11).trans ?_
            rw [hs₁]; dsimp [Act.eval, popS]; rw [Function.update_of_ne hj0])
        (fun _ _ => le_rfl)
    let nonEmptyProg : EpProg :=
      .seq (.while (fun r => r.curSrc == some .b0 || r.curSrc == some .b1)
              (.act (.seq (popS .segWork fun r x => { r with curSrc := x })
                (.seq (pushB .word fun r => r.curSrc == some .b1)
                  (peekS .segWork fun r x => { r with curSrc := x })))))
        (.seq (.act (popS .segWork fun r x => { r with curSrc := x }))
          (.ite (fun r => r.curSrc == some .d) thenDProg elseDProg))
    have hNonEmpty :
        Spec nonEmptyProg
          (fun s => sstk s .segWork = x₀ ∧ x₀ ≠ [] ∧ s.var.curSrc = (sstk s .segWork).head? ∧ taggedPre s)
          (fun s s' =>
            s'.var.flagI = checkTaggedI (sstk s .segWork) ∧
            s'.var.flagLoopMain = s.var.flagLoopMain ∧
            s'.var.flagFinal = s.var.flagFinal ∧
            s'.var.flagLoopJI = s.var.flagLoopJI ∧
            s'.var.flagJI = s.var.flagJI ∧
            s'.var.flagJ = s.var.flagJ ∧
            s'.var.flagEnd = s.var.flagEnd ∧
            s'.var.flagHMap = s.var.flagHMap ∧
            taggedFrame s s')
          (fun _ => 250 * (N + 1) ^ 4) := by
      have hp :
          Spec (.while (fun r => r.curSrc == some .b0 || r.curSrc == some .b1)
                (.act (.seq (popS .segWork fun r x => { r with curSrc := x })
                  (.seq (pushB .word fun r => r.curSrc == some .b1)
                    (peekS .segWork fun r x => { r with curSrc := x })))))
            (fun s => sstk s .segWork = x₀ ∧ x₀ ≠ [] ∧ s.var.curSrc = (sstk s .segWork).head? ∧ taggedPre s)
            (fun s s₁ =>
              (sstk s .segWork = x₀ ∧ x₀ ≠ [] ∧ s.var.curSrc = (sstk s .segWork).head? ∧ taggedPre s) ∧
              parseSigmaRevAux (bstk s₁ .word) (sstk s₁ .segWork) =
                parseSigmaRevAux (bstk s .word) (sstk s .segWork) ∧
              (sstk s₁ .segWork).head? ≠ some .b0 ∧
              (sstk s₁ .segWork).head? ≠ some .b1 ∧
              (bstk s₁ .word).length + (sstk s₁ .segWork).length =
                (bstk s .word).length + (sstk s .segWork).length ∧
              s₁.var.curSrc = (sstk s₁ .segWork).head? ∧
              (∀ j, j ≠ .inr .segWork → j ≠ .inl .word → s₁.stk j = s.stk j) ∧
              s₁.var = { s.var with curSrc := s₁.var.curSrc })
            (fun s => 1 + 2 * (sstk s .segWork).length) :=
        Spec.weaken (parseSigmaProg_spec .word)
          (fun _ hs => hs.2.2.1)
          (fun _ _ hs hpost => ⟨hs, hpost⟩)
          (fun _ _ => le_rfl)
      refine Spec.weaken
        (Spec.seq hp hPopD
          (fun s s₁ _ ⟨⟨hx, hxne, _, hw₀, hmc₀, hmb₀, hmb1₀, hmb2₀, hi1₀, hi2₀, hw1₀, hw2₀, hba1₀, hba2₀, _⟩,
              ⟨hparse₁, h0₁, h1₁, hsum₁, _, hother₁, _⟩⟩ => by
            have hword_len₀ : (bstk s .word).length = 0 := by rw [hw₀, List.length_nil]
            refine ⟨hxne, ?_, h0₁, h1₁, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · rw [hsum₁, hword_len₀, hx]; omega
            · rw [hparse₁, hw₀, hx]
            all_goals
              first
              | (change s₁.stk (.inl .maskCtr) = []; rw [hother₁ _ (by decide) (by decide)]; exact hmc₀)
              | (change s₁.stk (.inl .maskBits) = []; rw [hother₁ _ (by decide) (by decide)]; exact hmb₀)
              | (change s₁.stk (.inl .maskBits1) = []; rw [hother₁ _ (by decide) (by decide)]; exact hmb1₀)
              | (change s₁.stk (.inl .maskBits2) = []; rw [hother₁ _ (by decide) (by decide)]; exact hmb2₀)
              | (change s₁.stk (.inl .idx1) = []; rw [hother₁ _ (by decide) (by decide)]; exact hi1₀)
              | (change s₁.stk (.inl .idx2) = []; rw [hother₁ _ (by decide) (by decide)]; exact hi2₀)
              | (change s₁.stk (.inl .w1) = []; rw [hother₁ _ (by decide) (by decide)]; exact hw1₀)
              | (change s₁.stk (.inl .w2) = []; rw [hother₁ _ (by decide) (by decide)]; exact hw2₀)
              | (change s₁.stk (.inl .boolAux1) = []; rw [hother₁ _ (by decide) (by decide)]; exact hba1₀)
              | (change s₁.stk (.inl .boolAux2) = []; rw [hother₁ _ (by decide) (by decide)]; exact hba2₀))
          (totalTime := fun _ => 250 * (N + 1) ^ 4)
          (fun _ _ ⟨hx, _⟩ _ => by
            have hxlen : x₀.length = N := rfl
            rw [hx, hxlen]; omega))
        (fun _ hs => hs)
        (fun s s₂ ⟨hx, _, _, hpre⟩
            ⟨s₁, ⟨_, _, _, _, _, _, hother₁, hvar₁⟩,
              ⟨hfi, hflm, hff, hflji, hfji, hfj, hfe, hfh, hsw, hw, hmc, hmb, hmb1, hmb2, hi1, hi2, hw1, hw2, hba1, hba2, hother₂⟩⟩ => by
          have hframe : taggedFrame s s₂ := by
            refine taggedFrame_of_stk s s₂ hpre hsw hw hmc hmb hmb1 hmb2 hi1 hi2 hw1 hw2 hba1 hba2 ?_
            intro j hj0 hj1 hj2 hj3 hj4 hj5 hj6 hj7 hj8 hj9 hj10 hj11
            exact (hother₂ j hj0 hj1 hj2 hj3 hj4 hj5 hj6 hj7 hj8 hj9 hj10 hj11).trans (hother₁ j hj0 hj1)
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hframe⟩
          · rw [hfi, hx]
          · rw [hflm, hvar₁]
          · rw [hff, hvar₁]
          · rw [hflji, hvar₁]
          · rw [hfji, hvar₁]
          · rw [hfj, hvar₁]
          · rw [hfe, hvar₁]
          · rw [hfh, hvar₁])
        (fun _ _ => le_rfl)
    have hNil :
        Spec (.act (.load fun r : Reg => { r with flagI := true }))
          (fun s => sstk s .segWork = x₀ ∧ s.var.curSrc.isNone = true ∧ s.var.curSrc = (sstk s .segWork).head? ∧ taggedPre s)
          (fun s s' =>
            s'.var.flagI = checkTaggedI (sstk s .segWork) ∧
            s'.var.flagLoopMain = s.var.flagLoopMain ∧
            s'.var.flagFinal = s.var.flagFinal ∧
            s'.var.flagLoopJI = s.var.flagLoopJI ∧
            s'.var.flagJI = s.var.flagJI ∧
            s'.var.flagJ = s.var.flagJ ∧
            s'.var.flagEnd = s.var.flagEnd ∧
            s'.var.flagHMap = s.var.flagHMap ∧
            taggedFrame s s')
          (fun _ => 250 * (N + 1) ^ 4) := by
      refine Spec.weaken (Spec.act (K := StkId) (Γ := StkAlpha) _)
        (fun _ _ => trivial)
        (fun s s' ⟨_, hnone, hcur, hpre⟩ hs' => by
          subst hs'
          have hsw_nil : sstk s .segWork = [] := by
            cases h : sstk s .segWork with
            | nil => rfl
            | cons _ _ => simp [hcur, h] at hnone
          refine ⟨by rw [hsw_nil]; rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
          refine taggedFrame_of_stk s _ hpre hsw_nil hpre.1 hpre.2.1 hpre.2.2.1 hpre.2.2.2.1 hpre.2.2.2.2.1
            hpre.2.2.2.2.2.1 hpre.2.2.2.2.2.2.1 hpre.2.2.2.2.2.2.2.1 hpre.2.2.2.2.2.2.2.2.1
            hpre.2.2.2.2.2.2.2.2.2.1 hpre.2.2.2.2.2.2.2.2.2.2.1 (fun _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl))
        (fun _ _ => by omega)
    have hOuterIte :
        Spec (.ite (fun r => r.curSrc.isNone)
            (.act (.load fun r => { r with flagI := true }))
            nonEmptyProg)
          (fun s => sstk s .segWork = x₀ ∧ s.var.curSrc = (sstk s .segWork).head? ∧ taggedPre s)
          (fun s s' =>
            s'.var.flagI = checkTaggedI (sstk s .segWork) ∧
            s'.var.flagLoopMain = s.var.flagLoopMain ∧
            s'.var.flagFinal = s.var.flagFinal ∧
            s'.var.flagLoopJI = s.var.flagLoopJI ∧
            s'.var.flagJI = s.var.flagJI ∧
            s'.var.flagJ = s.var.flagJ ∧
            s'.var.flagEnd = s.var.flagEnd ∧
            s'.var.flagHMap = s.var.flagHMap ∧
            taggedFrame s s')
          (fun _ => 251 * (N + 1) ^ 4) := by
      refine Spec.iteBounds
        (pre := fun s => sstk s .segWork = x₀ ∧ s.var.curSrc = (sstk s .segWork).head? ∧ taggedPre s)
        (Spec.weaken hNil (fun _ ⟨⟨hx, hcur, hpre⟩, hc⟩ => ⟨hx, hc, hcur, hpre⟩)
          (fun _ _ _ h => h) (fun _ _ => le_rfl))
        (Spec.weaken hNonEmpty (fun _ ⟨⟨hx, hcur, hpre⟩, hnc⟩ => by
          have hxne : x₀ ≠ [] := by
            intro h0
            rw [h0] at hx; rw [hx] at hcur; simp [hcur] at hnc
          exact ⟨hx, hxne, hcur, hpre⟩)
          (fun _ _ _ h => h) (fun _ _ => le_rfl))
        _
        (fun _ => 251 * (N + 1) ^ 4)
        (fun _ _ _ _ h => h)
        (fun _ _ _ _ h => h)
        (fun _ _ _ => by omega)
        (fun _ _ _ => by omega)
    have hPeekOuter : Spec (.act (peekS .segWork fun r x => { r with curSrc := x }))
        (fun s => sstk s .segWork = x₀ ∧ taggedPre s)
        (fun s s₁ => s₁ = (peekS .segWork fun r x => { r with curSrc := x }).eval s ∧ sstk s .segWork = x₀ ∧ taggedPre s)
        (fun _ => 1) :=
      Spec.weaken (Spec.act (K := StkId) (Γ := StkAlpha) _) (fun _ _ => trivial)
        (fun _ _ hs heq => ⟨heq, hs⟩) (fun _ _ => le_rfl)
    refine Spec.weaken
      (Spec.seq hPeekOuter hOuterIte
        (fun _ s₁ _ ⟨hs₁, hx, hpre⟩ => by
          subst hs₁
          exact ⟨hx, rfl, hpre⟩)
        (totalTime := fun _ => 256 * (N + 1) ^ 4)
        (fun _ _ _ _ => by omega))
      (fun _ hs => hs)
      (fun s s₂ _ ⟨s₁, ⟨hs₁, _⟩, ⟨hfi, hflm, hff, hflji, hfji, hfj, hfe, hfh, hframe⟩⟩ => by
        subst hs₁
        exact ⟨hfi, hflm, hff, hflji, hfji, hfj, hfe, hfh, hframe⟩)
      (fun _ _ => le_rfl)
  exact ⟨fun m emb next hcomp s hs => (hFor (sstk s .segWork)).run m emb next hcomp s ⟨rfl, hs⟩⟩

noncomputable def checkTaggedIProg_spec :
    Spec checkTaggedIProg
      (fun s => bstk s .word = [] ∧ bstk s .maskCtr = [] ∧
        bstk s .maskBits = [] ∧ bstk s .maskBits1 = [] ∧
        bstk s .maskBits2 = [] ∧ bstk s .idx1 = [] ∧
        bstk s .idx2 = [] ∧ bstk s .w1 = [] ∧ bstk s .w2 = [] ∧
        bstk s .boolAux1 = [] ∧ bstk s .boolAux2 = [] ∧
        sstk s .srcAux = [])
      (fun s s' =>
        s'.var.flagI = checkTaggedI (sstk s .segWork) ∧
        s'.var.flagLoopMain = s.var.flagLoopMain ∧
        s'.var.flagFinal = s.var.flagFinal ∧
        s'.var.flagLoopJI = s.var.flagLoopJI ∧
        s'.var.flagJI = s.var.flagJI ∧
        s'.var.flagJ = s.var.flagJ ∧
        sstk s' .segWork = [] ∧
        (∀ k : BoolStk, k ≠ .inp → k ≠ .out → bstk s' k = []) ∧
        bstk s' .inp = bstk s .inp ∧
        bstk s' .out = bstk s .out ∧
        (∀ k : SrcStk, k ≠ .segWork → sstk s' k = sstk s k))
      (fun s => 256 * ((sstk s .segWork).length + 1) ^ 4) :=
  Spec.weaken checkTaggedIProg_spec_full
    (fun _ hs => hs)
    (fun _ _ _ ⟨hfi, hflm, hff, hflji, hfji, hfj, _, _, hframe⟩ =>
      ⟨hfi, hflm, hff, hflji, hfji, hfj, hframe⟩)
    (fun _ _ => le_rfl)

private noncomputable def checkTaggedJProg_spec_full :
    Spec checkTaggedJProg
      taggedPre
      (fun s s' =>
        s'.var.flagJ = checkTaggedJ (sstk s .segWork) ∧
        s'.var.flagLoopMain = s.var.flagLoopMain ∧
        s'.var.flagFinal = s.var.flagFinal ∧
        s'.var.flagLoopJI = s.var.flagLoopJI ∧
        s'.var.flagJI = s.var.flagJI ∧
        s'.var.flagI = s.var.flagI ∧
        s'.var.flagEnd = s.var.flagEnd ∧
        s'.var.flagHMap = s.var.flagHMap ∧
        taggedFrame s s')
      (fun s => 256 * ((sstk s .segWork).length + 1) ^ 4) := by
  have hFor (x₀ : List Src8) :
      Spec checkTaggedJProg
        (fun s => sstk s .segWork = x₀ ∧ taggedPre s)
        (fun s s' =>
          s'.var.flagJ = checkTaggedJ (sstk s .segWork) ∧
          s'.var.flagLoopMain = s.var.flagLoopMain ∧
          s'.var.flagFinal = s.var.flagFinal ∧
          s'.var.flagLoopJI = s.var.flagLoopJI ∧
          s'.var.flagJI = s.var.flagJI ∧
          s'.var.flagI = s.var.flagI ∧
          s'.var.flagEnd = s.var.flagEnd ∧
          s'.var.flagHMap = s.var.flagHMap ∧
          taggedFrame s s')
        (fun _ => 256 * (x₀.length + 1) ^ 4) := by
    let N := x₀.length
    have hpow1 : 1 ≤ (N + 1) ^ 4 := Nat.one_le_pow _ _ (by omega)
    have hpowN : N + 1 ≤ (N + 1) ^ 4 := Nat.le_self_pow (by decide) _
    have hpow2 : (N + 1) ^ 2 ≤ (N + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
    -- Innermost true branch: moveRevB .boolAux1 .word -> unaryToBinary -> moveRevB .boolAux1 .maskBits -> checkClique false false -> load flagJ
    let innerThenJ : EpProg :=
      .seq (moveRevB .boolAux1 .word)
        (.seq (unaryToBinaryProg .maskCtr .boolAux1 .boolAux2)
          (.seq (moveRevB .boolAux1 .maskBits)
            (.seq (checkCliqueProg false false)
              (.act (.load fun r => { r with flagJ := r.flagFound && r.flagOk })))))
    have hInnerThenJ :
        Spec innerThenJ
          (fun s => (∃ m, bstk s .maskCtr = List.replicate m true) ∧
            (bstk s .maskCtr).length ≤ N ∧ (bstk s .boolAux1).length ≤ N ∧
            bstk s .word = [] ∧
            bstk s .maskBits = [] ∧ bstk s .maskBits1 = [] ∧
            bstk s .maskBits2 = [] ∧ bstk s .idx1 = [] ∧
            bstk s .idx2 = [] ∧ bstk s .w1 = [] ∧ bstk s .w2 = [] ∧
            bstk s .boolAux2 = [] ∧
            sstk s .segWork = [])
          (fun s s' =>
            s'.var.flagJ = checkCliqueBits false false (bstk s .boolAux1).reverse (toBitsLSB (bstk s .maskCtr).length) ∧
            s'.var.flagLoopMain = s.var.flagLoopMain ∧
            s'.var.flagFinal = s.var.flagFinal ∧
            s'.var.flagLoopJI = s.var.flagLoopJI ∧
            s'.var.flagJI = s.var.flagJI ∧
            s'.var.flagI = s.var.flagI ∧
            s'.var.flagEnd = s.var.flagEnd ∧
            s'.var.flagHMap = s.var.flagHMap ∧
            sstk s' .segWork = [] ∧
            bstk s' .word = [] ∧ bstk s' .maskCtr = [] ∧
            bstk s' .maskBits = [] ∧ bstk s' .maskBits1 = [] ∧
            bstk s' .maskBits2 = [] ∧ bstk s' .idx1 = [] ∧
            bstk s' .idx2 = [] ∧ bstk s' .w1 = [] ∧ bstk s' .w2 = [] ∧
            bstk s' .boolAux1 = [] ∧ bstk s' .boolAux2 = [] ∧
            (∀ j : StkId, j ≠ .inr .segWork → j ≠ .inl .word → j ≠ .inl .maskCtr →
              j ≠ .inl .maskBits → j ≠ .inl .maskBits1 → j ≠ .inl .maskBits2 →
              j ≠ .inl .idx1 → j ≠ .inl .idx2 → j ≠ .inl .w1 → j ≠ .inl .w2 →
              j ≠ .inl .boolAux1 → j ≠ .inl .boolAux2 → s'.stk j = s.stk j))
          (fun _ => 84 * (N + 1) ^ 4) := by
      have hCliqueLoadJ :
          Spec (.seq (checkCliqueProg false false) (.act (.load fun r => { r with flagJ := r.flagFound && r.flagOk })))
            (fun s => bstk s .maskBits1 = [] ∧ bstk s .maskBits2 = [] ∧
              bstk s .idx1 = [] ∧ bstk s .idx2 = [] ∧
              bstk s .w1 = [] ∧ bstk s .w2 = [] ∧
              bstk s .boolAux1 = [] ∧ bstk s .boolAux2 = [])
            (fun s s' =>
              s'.var.flagJ = checkCliqueBitsRaw false false (bstk s .word) (bstk s .maskBits) ∧
              s'.var.flagLoopMain = s.var.flagLoopMain ∧
              s'.var.flagFinal = s.var.flagFinal ∧
              s'.var.flagLoopJI = s.var.flagLoopJI ∧
              s'.var.flagJI = s.var.flagJI ∧
              s'.var.flagI = s.var.flagI ∧
              s'.var.flagEnd = s.var.flagEnd ∧
              s'.var.flagHMap = s.var.flagHMap ∧
              bstk s' .word = [] ∧ bstk s' .maskBits = [] ∧
              bstk s' .maskBits1 = [] ∧ bstk s' .maskBits2 = [] ∧
              bstk s' .idx1 = [] ∧ bstk s' .idx2 = [] ∧
              bstk s' .w1 = [] ∧ bstk s' .w2 = [] ∧
              bstk s' .boolAux1 = [] ∧ bstk s' .boolAux2 = [] ∧
              (∀ j : StkId, j ≠ .inl .word → j ≠ .inl .maskBits → j ≠ .inl .maskBits1 →
                j ≠ .inl .maskBits2 → j ≠ .inl .idx1 → j ≠ .inl .idx2 →
                j ≠ .inl .w1 → j ≠ .inl .w2 → j ≠ .inl .boolAux1 → j ≠ .inl .boolAux2 →
                s'.stk j = s.stk j))
            (fun s => 1 + 64 * ((bstk s .maskBits).length + 1) ^ 4 + 2 * (bstk s .word).length) := by
        refine Spec.weaken
          (Spec.seq (checkCliqueProg_spec false false)
            (Spec.act (K := StkId) (Γ := StkAlpha) _)
            (fun _ _ _ _ => trivial)
            (totalTime := fun s => 1 + 64 * ((bstk s .maskBits).length + 1) ^ 4 + 2 * (bstk s .word).length)
            (fun _ _ _ _ => by omega))
          (fun _ hs => hs)
          (fun s s₂ _ ⟨s₁, ⟨hchk, hw, hmb, hmb1, hmb2, hi1, hi2, hw1, hw2, hba1, hba2, hother, hfi, hfj, hfji, hflji, hfe, hflm, hff, hfh, _⟩, hs₂⟩ => by
            subst hs₂
            refine ⟨hchk, hflm, hff, hflji, hfji, hfi, hfe, hfh, hw, hmb, hmb1, hmb2, hi1, hi2, hw1, hw2, hba1, hba2, hother⟩)
          (fun _ _ => le_rfl)
      have hMoveCliqueJ :
          Spec (.seq (moveRevB .boolAux1 .maskBits)
              (.seq (checkCliqueProg false false) (.act (.load fun r => { r with flagJ := r.flagFound && r.flagOk }))))
            (fun s => bstk s .maskBits = [] ∧ bstk s .maskBits1 = [] ∧
              bstk s .maskBits2 = [] ∧ bstk s .idx1 = [] ∧
              bstk s .idx2 = [] ∧ bstk s .w1 = [] ∧ bstk s .w2 = [] ∧
              bstk s .boolAux2 = [])
            (fun s s' =>
              s'.var.flagJ = checkCliqueBitsRaw false false (bstk s .word) (bstk s .boolAux1).reverse ∧
              s'.var.flagLoopMain = s.var.flagLoopMain ∧
              s'.var.flagFinal = s.var.flagFinal ∧
              s'.var.flagLoopJI = s.var.flagLoopJI ∧
              s'.var.flagJI = s.var.flagJI ∧
              s'.var.flagI = s.var.flagI ∧
              s'.var.flagEnd = s.var.flagEnd ∧
              s'.var.flagHMap = s.var.flagHMap ∧
              bstk s' .word = [] ∧ bstk s' .maskBits = [] ∧
              bstk s' .maskBits1 = [] ∧ bstk s' .maskBits2 = [] ∧
              bstk s' .idx1 = [] ∧ bstk s' .idx2 = [] ∧
              bstk s' .w1 = [] ∧ bstk s' .w2 = [] ∧
              bstk s' .boolAux1 = [] ∧ bstk s' .boolAux2 = [] ∧
              (∀ j : StkId, j ≠ .inl .word → j ≠ .inl .maskBits → j ≠ .inl .maskBits1 →
                j ≠ .inl .maskBits2 → j ≠ .inl .idx1 → j ≠ .inl .idx2 →
                j ≠ .inl .w1 → j ≠ .inl .w2 → j ≠ .inl .boolAux1 → j ≠ .inl .boolAux2 →
                s'.stk j = s.stk j))
            (fun s => 2 + 3 * (bstk s .boolAux1).length +
              (1 + 64 * ((bstk s .boolAux1).length + 1) ^ 4 + 2 * (bstk s .word).length)) := by
        have hm : Spec (moveRevB .boolAux1 .maskBits)
            (fun s => bstk s .maskBits = [] ∧ bstk s .maskBits1 = [] ∧
              bstk s .maskBits2 = [] ∧ bstk s .idx1 = [] ∧
              bstk s .idx2 = [] ∧ bstk s .w1 = [] ∧ bstk s .w2 = [] ∧
              bstk s .boolAux2 = [])
            (fun s s₁ =>
              (bstk s .maskBits = [] ∧ bstk s .maskBits1 = [] ∧
                bstk s .maskBits2 = [] ∧ bstk s .idx1 = [] ∧
                bstk s .idx2 = [] ∧ bstk s .w1 = [] ∧ bstk s .w2 = [] ∧
                bstk s .boolAux2 = []) ∧
              bstk s₁ .boolAux1 = [] ∧
              bstk s₁ .maskBits = (bstk s .boolAux1).reverse ++ bstk s .maskBits ∧
              (∀ j, j ≠ .inl .boolAux1 → j ≠ .inl .maskBits → s₁.stk j = s.stk j) ∧
              s₁.var = { s.var with curBool := none })
            (fun s => 2 + 3 * (bstk s .boolAux1).length) :=
          Spec.weaken (moveRevB_spec .boolAux1 .maskBits (by decide))
            (fun _ _ => trivial)
            (fun _ _ hs hpost => ⟨hs, hpost⟩) (fun _ _ => le_rfl)
        refine Spec.weaken
          (Spec.seq hm hCliqueLoadJ
            (fun s s₁ _ ⟨⟨_, hmb1, hmb2, hi1, hi2, hw1, hw2, hba2⟩, hba1₁, _, hother1, _⟩ => by
              refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hba1₁, ?_⟩
              · change s₁.stk (.inl .maskBits1) = []; rw [hother1 (.inl .maskBits1) (by decide) (by decide)]; exact hmb1
              · change s₁.stk (.inl .maskBits2) = []; rw [hother1 (.inl .maskBits2) (by decide) (by decide)]; exact hmb2
              · change s₁.stk (.inl .idx1) = []; rw [hother1 (.inl .idx1) (by decide) (by decide)]; exact hi1
              · change s₁.stk (.inl .idx2) = []; rw [hother1 (.inl .idx2) (by decide) (by decide)]; exact hi2
              · change s₁.stk (.inl .w1) = []; rw [hother1 (.inl .w1) (by decide) (by decide)]; exact hw1
              · change s₁.stk (.inl .w2) = []; rw [hother1 (.inl .w2) (by decide) (by decide)]; exact hw2
              · change s₁.stk (.inl .boolAux2) = []; rw [hother1 (.inl .boolAux2) (by decide) (by decide)]; exact hba2)
            (totalTime := fun s => 2 + 3 * (bstk s .boolAux1).length +
              (1 + 64 * ((bstk s .boolAux1).length + 1) ^ 4 + 2 * (bstk s .word).length))
            (fun s s₁ _ ⟨⟨hmb₀, _⟩, _, hmb₁, hother1, _⟩ => by
              have hmb_len : (bstk s₁ .maskBits).length = (bstk s .boolAux1).length := by
                rw [hmb₁, hmb₀, List.append_nil, List.length_reverse]
              have hw_eq : bstk s₁ .word = bstk s .word := hother1 (.inl .word) (by decide) (by decide)
              rw [hmb_len, hw_eq]))
          (fun _ hs => hs)
          (fun s s₂ _ ⟨s₁, ⟨⟨hmb₀, _⟩, _, hmb₁, hother1, hvar1⟩,
              ⟨hfj, hflm, hff, hflji, hfji, hfi, hfe, hfh, hw, hmb, hmb1, hmb2, hi1, hi2, hw1, hw2, hba1, hba2, hother2⟩⟩ => by
            have hmb₁' : bstk s₁ .maskBits = (bstk s .boolAux1).reverse := by
              rw [hmb₁, hmb₀, List.append_nil]
            have hw_eq : bstk s₁ .word = bstk s .word := hother1 (.inl .word) (by decide) (by decide)
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hw, hmb, hmb1, hmb2, hi1, hi2, hw1, hw2, hba1, hba2,
              fun j hj1 hj2 hj3 hj4 hj5 hj6 hj7 hj8 hj9 hj10 => (hother2 j hj1 hj2 hj3 hj4 hj5 hj6 hj7 hj8 hj9 hj10).trans (hother1 j hj9 hj2)⟩
            · rw [hfj, hw_eq, hmb₁']
            · rw [hflm, hvar1]
            · rw [hff, hvar1]
            · rw [hflji, hvar1]
            · rw [hfji, hvar1]
            · rw [hfi, hvar1]
            · rw [hfe, hvar1]
            · rw [hfh, hvar1])
          (fun _ _ => le_rfl)
      have hUnaryMoveCliqueJ :
          Spec (.seq (unaryToBinaryProg .maskCtr .boolAux1 .boolAux2)
              (.seq (moveRevB .boolAux1 .maskBits)
                (.seq (checkCliqueProg false false)
                  (.act (.load fun r => { r with flagJ := r.flagFound && r.flagOk })))))
            (fun s => (∃ m, bstk s .maskCtr = List.replicate m true) ∧
              (bstk s .maskCtr).length ≤ N ∧ (bstk s .word).length ≤ N ∧
              bstk s .maskBits = [] ∧ bstk s .maskBits1 = [] ∧
              bstk s .maskBits2 = [] ∧ bstk s .idx1 = [] ∧
              bstk s .idx2 = [] ∧ bstk s .w1 = [] ∧ bstk s .w2 = [] ∧
              bstk s .boolAux1 = [] ∧ bstk s .boolAux2 = [] ∧
              sstk s .segWork = [])
            (fun s s' =>
              s'.var.flagJ = checkCliqueBits false false (bstk s .word) (toBitsLSB (bstk s .maskCtr).length) ∧
              s'.var.flagLoopMain = s.var.flagLoopMain ∧
              s'.var.flagFinal = s.var.flagFinal ∧
              s'.var.flagLoopJI = s.var.flagLoopJI ∧
              s'.var.flagJI = s.var.flagJI ∧
              s'.var.flagI = s.var.flagI ∧
              s'.var.flagEnd = s.var.flagEnd ∧
              s'.var.flagHMap = s.var.flagHMap ∧
              sstk s' .segWork = [] ∧
              bstk s' .word = [] ∧ bstk s' .maskCtr = [] ∧
              bstk s' .maskBits = [] ∧ bstk s' .maskBits1 = [] ∧
              bstk s' .maskBits2 = [] ∧ bstk s' .idx1 = [] ∧
              bstk s' .idx2 = [] ∧ bstk s' .w1 = [] ∧ bstk s' .w2 = [] ∧
              bstk s' .boolAux1 = [] ∧ bstk s' .boolAux2 = [] ∧
              (∀ j : StkId, j ≠ .inr .segWork → j ≠ .inl .word → j ≠ .inl .maskCtr →
                j ≠ .inl .maskBits → j ≠ .inl .maskBits1 → j ≠ .inl .maskBits2 →
                j ≠ .inl .idx1 → j ≠ .inl .idx2 → j ≠ .inl .w1 → j ≠ .inl .w2 →
                j ≠ .inl .boolAux1 → j ≠ .inl .boolAux2 → s'.stk j = s.stk j))
            (fun _ => 80 * (N + 1) ^ 4) := by
        have hu : Spec (unaryToBinaryProg .maskCtr .boolAux1 .boolAux2)
            (fun s => (∃ m, bstk s .maskCtr = List.replicate m true) ∧
              (bstk s .maskCtr).length ≤ N ∧ (bstk s .word).length ≤ N ∧
              bstk s .maskBits = [] ∧ bstk s .maskBits1 = [] ∧
              bstk s .maskBits2 = [] ∧ bstk s .idx1 = [] ∧
              bstk s .idx2 = [] ∧ bstk s .w1 = [] ∧ bstk s .w2 = [] ∧
              bstk s .boolAux1 = [] ∧ bstk s .boolAux2 = [] ∧
              sstk s .segWork = [])
            (fun s s₁ =>
              ((∃ m, bstk s .maskCtr = List.replicate m true) ∧
                (bstk s .maskCtr).length ≤ N ∧ (bstk s .word).length ≤ N ∧
                bstk s .maskBits = [] ∧ bstk s .maskBits1 = [] ∧
                bstk s .maskBits2 = [] ∧ bstk s .idx1 = [] ∧
                bstk s .idx2 = [] ∧ bstk s .w1 = [] ∧ bstk s .w2 = [] ∧
                bstk s .boolAux1 = [] ∧ bstk s .boolAux2 = [] ∧
                sstk s .segWork = []) ∧
              bstk s₁ .maskCtr = [] ∧ bstk s₁ .boolAux2 = [] ∧
              bstk s₁ .boolAux1 = (toBitsLSB (bstk s .maskCtr).length).reverse ++ bstk s .boolAux1 ∧
              (∀ j, j ≠ .inl .maskCtr → j ≠ .inl .boolAux1 → j ≠ .inl .boolAux2 → s₁.stk j = s.stk j) ∧
              ∃ p, s₁.var = { s.var with curBool := none, flagParity := p })
            (fun s => 8 * ((bstk s .maskCtr).length + 1) ^ 2) :=
          Spec.weaken (unaryToBinary_spec_full .maskCtr .boolAux1 .boolAux2 (by decide) (by decide) (by decide))
            (fun _ hs => ⟨hs.1, hs.2.2.2.2.2.2.2.2.2.2.2.1⟩)
            (fun _ _ hs hpost => ⟨hs, hpost⟩) (fun _ _ => le_rfl)
        refine Spec.weaken
          (Spec.seq hu hMoveCliqueJ
            (fun s s₁ _ ⟨⟨_, _, _, hmb, hmb1, hmb2, hi1, hi2, hw1, hw2, _, _, _⟩, ⟨_, hba2₁, _, hother1, _⟩⟩ => by
              refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hba2₁⟩
              · change s₁.stk (.inl .maskBits) = []; rw [hother1 (.inl .maskBits) (by decide) (by decide) (by decide)]; exact hmb
              · change s₁.stk (.inl .maskBits1) = []; rw [hother1 (.inl .maskBits1) (by decide) (by decide) (by decide)]; exact hmb1
              · change s₁.stk (.inl .maskBits2) = []; rw [hother1 (.inl .maskBits2) (by decide) (by decide) (by decide)]; exact hmb2
              · change s₁.stk (.inl .idx1) = []; rw [hother1 (.inl .idx1) (by decide) (by decide) (by decide)]; exact hi1
              · change s₁.stk (.inl .idx2) = []; rw [hother1 (.inl .idx2) (by decide) (by decide) (by decide)]; exact hi2
              · change s₁.stk (.inl .w1) = []; rw [hother1 (.inl .w1) (by decide) (by decide) (by decide)]; exact hw1
              · change s₁.stk (.inl .w2) = []; rw [hother1 (.inl .w2) (by decide) (by decide) (by decide)]; exact hw2)
            (totalTime := fun _ => 80 * (N + 1) ^ 4)
            (fun s s₁ _ ⟨⟨_, hmle, hwle, _, _, _, _, _, _, _, hba1₀, _, _⟩, ⟨_, _, hba1₁, hother1, _⟩⟩ => by
              have hba1_len : (bstk s₁ .boolAux1).length ≤ (bstk s .maskCtr).length := by
                rw [hba1₁, hba1₀, List.append_nil, List.length_reverse]
                exact toBitsLSB_length_le _
              have hw_len : (bstk s₁ .word).length ≤ N := by
                have hw_eq : bstk s₁ .word = bstk s .word := hother1 (.inl .word) (by decide) (by decide) (by decide)
                rw [hw_eq]; exact hwle
              have hba1_pow : ((bstk s₁ .boolAux1).length + 1) ^ 4 ≤ (N + 1) ^ 4 :=
                Nat.pow_le_pow_left (by omega) 4
              have hmc_pow : ((bstk s .maskCtr).length + 1) ^ 2 ≤ (N + 1) ^ 2 :=
                Nat.pow_le_pow_left (by omega) 2
              omega))
          (fun _ hs => hs)
          (fun s s₂ _ ⟨s₁, ⟨⟨_, _, _, _, _, _, _, _, _, _, hba1₀, _, hsw₀⟩, ⟨hmc₁, _, hba1₁, hother1, _, hvar1⟩⟩,
              ⟨hfj, hflm, hff, hflji, hfji, hfi, hfe, hfh, hw, hmb, hmb1, hmb2, hi1, hi2, hw1, hw2, hba1, hba2, hother2⟩⟩ => by
            have hw_eq : bstk s₁ .word = bstk s .word := hother1 (.inl .word) (by decide) (by decide) (by decide)
            have hba1₁' : (bstk s₁ .boolAux1).reverse = toBitsLSB (bstk s .maskCtr).length := by
              rw [hba1₁, hba1₀, List.append_nil, List.reverse_reverse]
            have hmc_eq : bstk s₂ .maskCtr = [] := by
              change s₂.stk (.inl .maskCtr) = []
              rw [hother2 (.inl .maskCtr) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide)]
              exact hmc₁
            have hsw_eq : sstk s₂ .segWork = [] := by
              change s₂.stk (.inr .segWork) = []
              rw [hother2 (.inr .segWork) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide),
                hother1 (.inr .segWork) (by decide) (by decide) (by decide)]
              exact hsw₀
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hsw_eq, hw, hmc_eq, hmb, hmb1, hmb2, hi1, hi2, hw1, hw2, hba1, hba2,
              fun j hj0 hj1 hj2 hj3 hj4 hj5 hj6 hj7 hj8 hj9 hj10 hj11 => ?_⟩
            · rw [hfj, hw_eq, hba1₁', checkCliqueBits_eq_raw]; simp
            · rw [hflm, hvar1]
            · rw [hff, hvar1]
            · rw [hflji, hvar1]
            · rw [hfji, hvar1]
            · rw [hfi, hvar1]
            · rw [hfe, hvar1]
            · rw [hfh, hvar1]
            · exact (hother2 j hj1 hj3 hj4 hj5 hj6 hj7 hj8 hj9 hj10 hj11).trans (hother1 j hj2 hj10 hj11))
          (fun _ _ => le_rfl)
      have hmWord : Spec (moveRevB .boolAux1 .word)
          (fun s => (∃ m, bstk s .maskCtr = List.replicate m true) ∧
            (bstk s .maskCtr).length ≤ N ∧ (bstk s .boolAux1).length ≤ N ∧
            bstk s .word = [] ∧
            bstk s .maskBits = [] ∧ bstk s .maskBits1 = [] ∧
            bstk s .maskBits2 = [] ∧ bstk s .idx1 = [] ∧
            bstk s .idx2 = [] ∧ bstk s .w1 = [] ∧ bstk s .w2 = [] ∧
            bstk s .boolAux2 = [] ∧
            sstk s .segWork = [])
          (fun s s₁ =>
            ((∃ m, bstk s .maskCtr = List.replicate m true) ∧
              (bstk s .maskCtr).length ≤ N ∧ (bstk s .boolAux1).length ≤ N ∧
              bstk s .word = [] ∧
              bstk s .maskBits = [] ∧ bstk s .maskBits1 = [] ∧
              bstk s .maskBits2 = [] ∧ bstk s .idx1 = [] ∧
              bstk s .idx2 = [] ∧ bstk s .w1 = [] ∧ bstk s .w2 = [] ∧
              bstk s .boolAux2 = [] ∧
              sstk s .segWork = []) ∧
            bstk s₁ .boolAux1 = [] ∧
            bstk s₁ .word = (bstk s .boolAux1).reverse ++ bstk s .word ∧
            (∀ j, j ≠ .inl .boolAux1 → j ≠ .inl .word → s₁.stk j = s.stk j) ∧
            s₁.var = { s.var with curBool := none })
          (fun s => 2 + 3 * (bstk s .boolAux1).length) :=
        Spec.weaken (moveRevB_spec .boolAux1 .word (by decide))
          (fun _ _ => trivial)
          (fun _ _ hs hpost => ⟨hs, hpost⟩) (fun _ _ => le_rfl)
      refine Spec.weaken
        (Spec.seq hmWord hUnaryMoveCliqueJ
          (fun s s₁ _ ⟨⟨hm, hmle, hba1le, hw₀, hmb, hmb1, hmb2, hi1, hi2, hw1, hw2, hba2, hsw⟩, hba1₁, hw₁, hother1, _⟩ => by
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hba1₁, ?_, ?_⟩
            · obtain ⟨m, hm'⟩ := hm
              refine ⟨m, ?_⟩
              change s₁.stk (.inl .maskCtr) = List.replicate m true
              rw [hother1 (.inl .maskCtr) (by decide) (by decide)]; exact hm'
            · change (s₁.stk (.inl .maskCtr)).length ≤ N
              rw [hother1 (.inl .maskCtr) (by decide) (by decide)]; exact hmle
            · rw [hw₁, hw₀, List.append_nil, List.length_reverse]; exact hba1le
            all_goals
              first
              | (change s₁.stk (.inl .maskBits) = []; rw [hother1 (.inl .maskBits) (by decide) (by decide)]; exact hmb)
              | (change s₁.stk (.inl .maskBits1) = []; rw [hother1 (.inl .maskBits1) (by decide) (by decide)]; exact hmb1)
              | (change s₁.stk (.inl .maskBits2) = []; rw [hother1 (.inl .maskBits2) (by decide) (by decide)]; exact hmb2)
              | (change s₁.stk (.inl .idx1) = []; rw [hother1 (.inl .idx1) (by decide) (by decide)]; exact hi1)
              | (change s₁.stk (.inl .idx2) = []; rw [hother1 (.inl .idx2) (by decide) (by decide)]; exact hi2)
              | (change s₁.stk (.inl .w1) = []; rw [hother1 (.inl .w1) (by decide) (by decide)]; exact hw1)
              | (change s₁.stk (.inl .w2) = []; rw [hother1 (.inl .w2) (by decide) (by decide)]; exact hw2)
              | (change s₁.stk (.inl .boolAux2) = []; rw [hother1 (.inl .boolAux2) (by decide) (by decide)]; exact hba2)
              | (change s₁.stk (.inr .segWork) = []; rw [hother1 (.inr .segWork) (by decide) (by decide)]; exact hsw))
          (totalTime := fun _ => 84 * (N + 1) ^ 4)
          (fun _ _ ⟨_, _, hba1le, _⟩ _ => by omega))
        (fun _ hs => hs)
        (fun s s₂ _ ⟨s₁, ⟨⟨_, _, _, hw₀, _⟩, _, hw₁, hother1, hvar1⟩,
            ⟨hfj, hflm, hff, hflji, hfji, hfi, hfe, hfh, hsw, hw, hmc, hmb, hmb1, hmb2, hi1, hi2, hw1, hw2, hba1, hba2, hother2⟩⟩ => by
          have hw₁' : bstk s₁ .word = (bstk s .boolAux1).reverse := by
            rw [hw₁, hw₀, List.append_nil]
          have hmc₁ : bstk s₁ .maskCtr = bstk s .maskCtr := hother1 (.inl .maskCtr) (by decide) (by decide)
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hsw, hw, hmc, hmb, hmb1, hmb2, hi1, hi2, hw1, hw2, hba1, hba2,
            fun j hj0 hj1 hj2 hj3 hj4 hj5 hj6 hj7 hj8 hj9 hj10 hj11 =>
              (hother2 j hj0 hj1 hj2 hj3 hj4 hj5 hj6 hj7 hj8 hj9 hj10 hj11).trans (hother1 j hj10 hj1)⟩
          · rw [hfj, hw₁', hmc₁]
          · rw [hflm, hvar1]
          · rw [hff, hvar1]
          · rw [hflji, hvar1]
          · rw [hfji, hvar1]
          · rw [hfi, hvar1]
          · rw [hfe, hvar1]
          · rw [hfh, hvar1])
        (fun _ _ => le_rfl)
    -- Innermost false branch: clearS .segWork -> clearB .boolAux1 -> clearB .maskCtr -> load flagJ := false
    let innerElseJ : EpProg :=
      .seq (clearS .segWork)
        (.seq (clearB .boolAux1)
          (.seq (clearB .maskCtr) (.act (.load fun r => { r with flagJ := false }))))
    have hInnerElseJ :
        Spec innerElseJ
          (fun s => (sstk s .segWork).length ≤ N ∧ (bstk s .boolAux1).length ≤ N ∧ (bstk s .maskCtr).length ≤ N ∧
            bstk s .word = [] ∧
            bstk s .maskBits = [] ∧ bstk s .maskBits1 = [] ∧
            bstk s .maskBits2 = [] ∧ bstk s .idx1 = [] ∧
            bstk s .idx2 = [] ∧ bstk s .w1 = [] ∧ bstk s .w2 = [] ∧
            bstk s .boolAux2 = [])
          (fun s s' =>
            s'.var.flagJ = false ∧
            s'.var.flagLoopMain = s.var.flagLoopMain ∧
            s'.var.flagFinal = s.var.flagFinal ∧
            s'.var.flagLoopJI = s.var.flagLoopJI ∧
            s'.var.flagJI = s.var.flagJI ∧
            s'.var.flagI = s.var.flagI ∧
            s'.var.flagEnd = s.var.flagEnd ∧
            s'.var.flagHMap = s.var.flagHMap ∧
            sstk s' .segWork = [] ∧
            bstk s' .word = [] ∧ bstk s' .maskCtr = [] ∧
            bstk s' .maskBits = [] ∧ bstk s' .maskBits1 = [] ∧
            bstk s' .maskBits2 = [] ∧ bstk s' .idx1 = [] ∧
            bstk s' .idx2 = [] ∧ bstk s' .w1 = [] ∧ bstk s' .w2 = [] ∧
            bstk s' .boolAux1 = [] ∧ bstk s' .boolAux2 = [] ∧
            (∀ j : StkId, j ≠ .inr .segWork → j ≠ .inl .word → j ≠ .inl .maskCtr →
              j ≠ .inl .maskBits → j ≠ .inl .maskBits1 → j ≠ .inl .maskBits2 →
              j ≠ .inl .idx1 → j ≠ .inl .idx2 → j ≠ .inl .w1 → j ≠ .inl .w2 →
              j ≠ .inl .boolAux1 → j ≠ .inl .boolAux2 → s'.stk j = s.stk j))
          (fun _ => 84 * (N + 1) ^ 4) := by
      have hmcLoad : Spec (.seq (clearB .maskCtr) (.act (.load fun r => { r with flagJ := false })))
          (fun _ => True)
          (fun s s' =>
            s'.var.flagJ = false ∧
            s'.var.flagLoopMain = s.var.flagLoopMain ∧
            s'.var.flagFinal = s.var.flagFinal ∧
            s'.var.flagLoopJI = s.var.flagLoopJI ∧
            s'.var.flagJI = s.var.flagJI ∧
            s'.var.flagI = s.var.flagI ∧
            s'.var.flagEnd = s.var.flagEnd ∧
            s'.var.flagHMap = s.var.flagHMap ∧
            bstk s' .maskCtr = [] ∧
            (∀ j : StkId, j ≠ .inl .maskCtr → s'.stk j = s.stk j))
          (fun s => 3 + 2 * (bstk s .maskCtr).length) :=
        Spec.weaken
          (Spec.seq (clearB_spec .maskCtr) (Spec.act (K := StkId) (Γ := StkAlpha) _)
            (fun _ _ _ _ => trivial)
            (totalTime := fun s => 3 + 2 * (bstk s .maskCtr).length)
            (fun _ _ _ _ => by omega))
          (fun _ _ => trivial)
          (fun s s₂ _ ⟨s₁, ⟨hmc1, hother1, hvar1⟩, hs₂⟩ => by
            subst hs₂
            refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hmc1, hother1⟩
            all_goals (dsimp [Act.eval]; rw [hvar1]))
          (fun _ _ => le_rfl)
      have hba1mc : Spec (.seq (clearB .boolAux1) (.seq (clearB .maskCtr) (.act (.load fun r => { r with flagJ := false }))))
          (fun _ => True)
          (fun s s' =>
            s'.var.flagJ = false ∧
            s'.var.flagLoopMain = s.var.flagLoopMain ∧
            s'.var.flagFinal = s.var.flagFinal ∧
            s'.var.flagLoopJI = s.var.flagLoopJI ∧
            s'.var.flagJI = s.var.flagJI ∧
            s'.var.flagI = s.var.flagI ∧
            s'.var.flagEnd = s.var.flagEnd ∧
            s'.var.flagHMap = s.var.flagHMap ∧
            bstk s' .boolAux1 = [] ∧ bstk s' .maskCtr = [] ∧
            (∀ j : StkId, j ≠ .inl .boolAux1 → j ≠ .inl .maskCtr → s'.stk j = s.stk j))
          (fun s => 5 + 2 * (bstk s .boolAux1).length + 2 * (bstk s .maskCtr).length) :=
        Spec.weaken
          (Spec.seq (clearB_spec .boolAux1) hmcLoad (fun _ _ _ _ => trivial)
            (totalTime := fun s => 5 + 2 * (bstk s .boolAux1).length + 2 * (bstk s .maskCtr).length)
            (fun s s₁ _ ⟨_, hother1, _⟩ => by
              have hmc_eq : bstk s₁ .maskCtr = bstk s .maskCtr := hother1 (.inl .maskCtr) (by decide)
              rw [hmc_eq]; omega))
          (fun _ _ => trivial)
          (fun s s₂ _ ⟨s₁, ⟨hba1₁, hother1, hvar1⟩, ⟨hfj, hflm, hff, hflji, hfji, hfi, hfe, hfh, hmc2, hother2⟩⟩ => by
            have hba1₂ : bstk s₂ .boolAux1 = [] := by
              change s₂.stk (.inl .boolAux1) = []; rw [hother2 (.inl .boolAux1) (by decide)]; exact hba1₁
            refine ⟨hfj, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hba1₂, hmc2, fun j hj1 hj2 => (hother2 j hj2).trans (hother1 j hj1)⟩
            · rw [hflm, hvar1]
            · rw [hff, hvar1]
            · rw [hflji, hvar1]
            · rw [hfji, hvar1]
            · rw [hfi, hvar1]
            · rw [hfe, hvar1]
            · rw [hfh, hvar1])
          (fun _ _ => le_rfl)
      let innerElseJPre : EpState → Prop := fun s =>
        (sstk s .segWork).length ≤ N ∧ (bstk s .boolAux1).length ≤ N ∧ (bstk s .maskCtr).length ≤ N ∧
        bstk s .word = [] ∧
        bstk s .maskBits = [] ∧ bstk s .maskBits1 = [] ∧
        bstk s .maskBits2 = [] ∧ bstk s .idx1 = [] ∧
        bstk s .idx2 = [] ∧ bstk s .w1 = [] ∧ bstk s .w2 = [] ∧
        bstk s .boolAux2 = []
      have hcsw : Spec (clearS .segWork)
          innerElseJPre
          (fun s s₁ =>
            innerElseJPre s ∧
            sstk s₁ .segWork = [] ∧
            (∀ j : StkId, j ≠ .inr .segWork → s₁.stk j = s.stk j) ∧
            s₁.var = { s.var with curSrc := none })
          (fun s => 2 + 2 * (sstk s .segWork).length) :=
        Spec.weaken (clearS_spec .segWork) (fun _ _ => trivial)
          (fun _ _ hs hpost => ⟨hs, hpost⟩) (fun _ _ => le_rfl)
      refine Spec.weaken
        (Spec.seq hcsw hba1mc (fun _ _ _ _ => trivial)
          (totalTime := fun _ => 84 * (N + 1) ^ 4)
          (fun s s₁ ⟨hswle, hba1le, hmcle, _⟩ ⟨_, _, hother1, _⟩ => by
            have hba1_eq : bstk s₁ .boolAux1 = bstk s .boolAux1 := hother1 (.inl .boolAux1) (by decide)
            have hmc_eq : bstk s₁ .maskCtr = bstk s .maskCtr := hother1 (.inl .maskCtr) (by decide)
            rw [hba1_eq, hmc_eq]; omega))
        (fun _ hs => hs)
        (fun s s₂ ⟨_, _, _, hw₀, hmb, hmb1, hmb2, hi1, hi2, hw1, hw2, hba2⟩
            ⟨s₁, ⟨_, hsw1, hother1, hvar1⟩, ⟨hfj, hflm, hff, hflji, hfji, hfi, hfe, hfh, hba1₂, hmc2, hother2⟩⟩ => by
          have hsw2 : sstk s₂ .segWork = [] := by
            change s₂.stk (.inr .segWork) = []; rw [hother2 (.inr .segWork) (by decide) (by decide)]; exact hsw1
          have hframe : ∀ j : StkId, j ≠ .inr .segWork → j ≠ .inl .word → j ≠ .inl .maskCtr →
              j ≠ .inl .maskBits → j ≠ .inl .maskBits1 → j ≠ .inl .maskBits2 →
              j ≠ .inl .idx1 → j ≠ .inl .idx2 → j ≠ .inl .w1 → j ≠ .inl .w2 →
              j ≠ .inl .boolAux1 → j ≠ .inl .boolAux2 → s₂.stk j = s.stk j :=
            fun j hj0 _ hj2 _ _ _ _ _ _ _ hj10 _ => (hother2 j hj10 hj2).trans (hother1 j hj0)
          refine ⟨hfj, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hsw2, ?_, hmc2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hba1₂, ?_, hframe⟩
          · rw [hflm, hvar1]
          · rw [hff, hvar1]
          · rw [hflji, hvar1]
          · rw [hfji, hvar1]
          · rw [hfi, hvar1]
          · rw [hfe, hvar1]
          · rw [hfh, hvar1]
          · change s₂.stk (.inl .word) = []; rw [hother2 _ (by decide) (by decide), hother1 _ (by decide)]; exact hw₀
          · change s₂.stk (.inl .maskBits) = []; rw [hother2 _ (by decide) (by decide), hother1 _ (by decide)]; exact hmb
          · change s₂.stk (.inl .maskBits1) = []; rw [hother2 _ (by decide) (by decide), hother1 _ (by decide)]; exact hmb1
          · change s₂.stk (.inl .maskBits2) = []; rw [hother2 _ (by decide) (by decide), hother1 _ (by decide)]; exact hmb2
          · change s₂.stk (.inl .idx1) = []; rw [hother2 _ (by decide) (by decide), hother1 _ (by decide)]; exact hi1
          · change s₂.stk (.inl .idx2) = []; rw [hother2 _ (by decide) (by decide), hother1 _ (by decide)]; exact hi2
          · change s₂.stk (.inl .w1) = []; rw [hother2 _ (by decide) (by decide), hother1 _ (by decide)]; exact hw1
          · change s₂.stk (.inl .w2) = []; rw [hother2 _ (by decide) (by decide), hother1 _ (by decide)]; exact hw2
          · change s₂.stk (.inl .boolAux2) = []; rw [hother2 _ (by decide) (by decide), hother1 _ (by decide)]; exact hba2)
        (fun _ _ => le_rfl)
    let iteInnerJPre : EpState → Prop := fun s =>
      (∃ m, bstk s .maskCtr = List.replicate m true) ∧
      (bstk s .maskCtr).length ≤ N ∧ (sstk s .segWork).length ≤ N ∧ (bstk s .boolAux1).length ≤ N ∧
      s.var.curSrc = (sstk s .segWork).head? ∧
      bstk s .word = [] ∧ bstk s .maskBits = [] ∧ bstk s .maskBits1 = [] ∧
      bstk s .maskBits2 = [] ∧ bstk s .idx1 = [] ∧
      bstk s .idx2 = [] ∧ bstk s .w1 = [] ∧ bstk s .w2 = [] ∧
      bstk s .boolAux2 = []
    have hIteInnerJ : Spec (.ite (fun r => r.curSrc.isNone) innerThenJ innerElseJ)
        iteInnerJPre
        (fun s s' =>
          (if s.var.curSrc.isNone then
            s'.var.flagJ = checkCliqueBits false false (bstk s .boolAux1).reverse (toBitsLSB (bstk s .maskCtr).length)
          else s'.var.flagJ = false) ∧
          s'.var.flagLoopMain = s.var.flagLoopMain ∧
          s'.var.flagFinal = s.var.flagFinal ∧
          s'.var.flagLoopJI = s.var.flagLoopJI ∧
          s'.var.flagJI = s.var.flagJI ∧
          s'.var.flagI = s.var.flagI ∧
          s'.var.flagEnd = s.var.flagEnd ∧
          s'.var.flagHMap = s.var.flagHMap ∧
          sstk s' .segWork = [] ∧
          bstk s' .word = [] ∧ bstk s' .maskCtr = [] ∧
          bstk s' .maskBits = [] ∧ bstk s' .maskBits1 = [] ∧
          bstk s' .maskBits2 = [] ∧ bstk s' .idx1 = [] ∧
          bstk s' .idx2 = [] ∧ bstk s' .w1 = [] ∧ bstk s' .w2 = [] ∧
          bstk s' .boolAux1 = [] ∧ bstk s' .boolAux2 = [] ∧
          (∀ j : StkId, j ≠ .inr .segWork → j ≠ .inl .word → j ≠ .inl .maskCtr →
            j ≠ .inl .maskBits → j ≠ .inl .maskBits1 → j ≠ .inl .maskBits2 →
            j ≠ .inl .idx1 → j ≠ .inl .idx2 → j ≠ .inl .w1 → j ≠ .inl .w2 →
            j ≠ .inl .boolAux1 → j ≠ .inl .boolAux2 → s'.stk j = s.stk j))
        (fun _ => 85 * (N + 1) ^ 4) :=
      Spec.iteBounds
        (pre := iteInnerJPre)
        (Spec.weaken hInnerThenJ
          (fun s ⟨⟨hm, hmle, _, hba1le, hcur, hw₀, hmb, hmb1, hmb2, hi1, hi2, hw1, hw2, hba2⟩, hc⟩ => by
            have hsw : sstk s .segWork = [] := by
              cases h : sstk s .segWork with
              | nil => rfl
              | cons _ _ => simp [hcur, h] at hc
            exact ⟨hm, hmle, hba1le, hw₀, hmb, hmb1, hmb2, hi1, hi2, hw1, hw2, hba2, hsw⟩)
          (fun _ _ _ h => h) (fun _ _ => le_rfl))
        (Spec.weaken hInnerElseJ
          (fun _ ⟨⟨_, hmle, hswle, hba1le, _, hw₀, hmb, hmb1, hmb2, hi1, hi2, hw1, hw2, hba2⟩, _⟩ =>
            ⟨hswle, hba1le, hmle, hw₀, hmb, hmb1, hmb2, hi1, hi2, hw1, hw2, hba2⟩)
          (fun _ _ _ h => h) (fun _ _ => le_rfl))
        _
        (fun _ => 85 * (N + 1) ^ 4)
        (fun _ _ _ hc ⟨h1, h2⟩ => ⟨by simp [hc, h1], h2⟩)
        (fun _ _ _ hnc ⟨h1, h2⟩ => ⟨by simp [hnc, h1], h2⟩)
        (fun _ _ _ => by omega)
        (fun _ _ _ => by omega)
    -- `.f` true branch: peekS -> parseSigma .boolAux1 -> ite curSrc.isNone
    let thenFProg : EpProg :=
      .seq (.act (peekS .segWork fun r x => { r with curSrc := x }))
        (.seq (.while (fun r => r.curSrc == some .b0 || r.curSrc == some .b1)
                (.act (.seq (popS .segWork fun r x => { r with curSrc := x })
                  (.seq (pushB .boolAux1 fun r => r.curSrc == some .b1)
                    (peekS .segWork fun r x => { r with curSrc := x })))))
          (.ite (fun r => r.curSrc.isNone) innerThenJ innerElseJ))
    have hThenF :
        Spec thenFProg
          (fun s => (∃ m, bstk s .maskCtr = List.replicate m true) ∧
            (bstk s .maskCtr).length ≤ N ∧ (sstk s .segWork).length ≤ N ∧
            bstk s .word = [] ∧ bstk s .maskBits = [] ∧ bstk s .maskBits1 = [] ∧
            bstk s .maskBits2 = [] ∧ bstk s .idx1 = [] ∧
            bstk s .idx2 = [] ∧ bstk s .w1 = [] ∧ bstk s .w2 = [] ∧
            bstk s .boolAux1 = [] ∧ bstk s .boolAux2 = [])
          (fun s s' =>
            (match parseSigmaFwdAux [] (sstk s .segWork) with
            | some j => s'.var.flagJ = checkCliqueBits false false j (toBitsLSB (bstk s .maskCtr).length)
            | none => s'.var.flagJ = false) ∧
            s'.var.flagLoopMain = s.var.flagLoopMain ∧
            s'.var.flagFinal = s.var.flagFinal ∧
            s'.var.flagLoopJI = s.var.flagLoopJI ∧
            s'.var.flagJI = s.var.flagJI ∧
            s'.var.flagI = s.var.flagI ∧
            s'.var.flagEnd = s.var.flagEnd ∧
            s'.var.flagHMap = s.var.flagHMap ∧
            sstk s' .segWork = [] ∧
            bstk s' .word = [] ∧ bstk s' .maskCtr = [] ∧
            bstk s' .maskBits = [] ∧ bstk s' .maskBits1 = [] ∧
            bstk s' .maskBits2 = [] ∧ bstk s' .idx1 = [] ∧
            bstk s' .idx2 = [] ∧ bstk s' .w1 = [] ∧ bstk s' .w2 = [] ∧
            bstk s' .boolAux1 = [] ∧ bstk s' .boolAux2 = [] ∧
            (∀ j : StkId, j ≠ .inr .segWork → j ≠ .inl .word → j ≠ .inl .maskCtr →
              j ≠ .inl .maskBits → j ≠ .inl .maskBits1 → j ≠ .inl .maskBits2 →
              j ≠ .inl .idx1 → j ≠ .inl .idx2 → j ≠ .inl .w1 → j ≠ .inl .w2 →
              j ≠ .inl .boolAux1 → j ≠ .inl .boolAux2 → s'.stk j = s.stk j))
          (fun _ => 90 * (N + 1) ^ 4) := by
      have hParseIteJ :
          Spec (.seq (.while (fun r => r.curSrc == some .b0 || r.curSrc == some .b1)
                  (.act (.seq (popS .segWork fun r x => { r with curSrc := x })
                    (.seq (pushB .boolAux1 fun r => r.curSrc == some .b1)
                      (peekS .segWork fun r x => { r with curSrc := x })))))
                (.ite (fun r => r.curSrc.isNone) innerThenJ innerElseJ))
            (fun s => s.var.curSrc = (sstk s .segWork).head? ∧
              (∃ m, bstk s .maskCtr = List.replicate m true) ∧
              (bstk s .maskCtr).length ≤ N ∧ (sstk s .segWork).length ≤ N ∧
              bstk s .word = [] ∧ bstk s .maskBits = [] ∧ bstk s .maskBits1 = [] ∧
              bstk s .maskBits2 = [] ∧ bstk s .idx1 = [] ∧
              bstk s .idx2 = [] ∧ bstk s .w1 = [] ∧ bstk s .w2 = [] ∧
              bstk s .boolAux1 = [] ∧ bstk s .boolAux2 = [])
            (fun s s' =>
              (match parseSigmaFwdAux [] (sstk s .segWork) with
              | some j => s'.var.flagJ = checkCliqueBits false false j (toBitsLSB (bstk s .maskCtr).length)
              | none => s'.var.flagJ = false) ∧
              s'.var.flagLoopMain = s.var.flagLoopMain ∧
              s'.var.flagFinal = s.var.flagFinal ∧
              s'.var.flagLoopJI = s.var.flagLoopJI ∧
              s'.var.flagJI = s.var.flagJI ∧
              s'.var.flagI = s.var.flagI ∧
              s'.var.flagEnd = s.var.flagEnd ∧
              s'.var.flagHMap = s.var.flagHMap ∧
              sstk s' .segWork = [] ∧
              bstk s' .word = [] ∧ bstk s' .maskCtr = [] ∧
              bstk s' .maskBits = [] ∧ bstk s' .maskBits1 = [] ∧
              bstk s' .maskBits2 = [] ∧ bstk s' .idx1 = [] ∧
              bstk s' .idx2 = [] ∧ bstk s' .w1 = [] ∧ bstk s' .w2 = [] ∧
              bstk s' .boolAux1 = [] ∧ bstk s' .boolAux2 = [] ∧
              (∀ j : StkId, j ≠ .inr .segWork → j ≠ .inl .word → j ≠ .inl .maskCtr →
                j ≠ .inl .maskBits → j ≠ .inl .maskBits1 → j ≠ .inl .maskBits2 →
                j ≠ .inl .idx1 → j ≠ .inl .idx2 → j ≠ .inl .w1 → j ≠ .inl .w2 →
                j ≠ .inl .boolAux1 → j ≠ .inl .boolAux2 → s'.stk j = s.stk j))
            (fun _ => 89 * (N + 1) ^ 4) := by
        have hp : Spec (.while (fun r => r.curSrc == some .b0 || r.curSrc == some .b1)
              (.act (.seq (popS .segWork fun r x => { r with curSrc := x })
                (.seq (pushB .boolAux1 fun r => r.curSrc == some .b1)
                  (peekS .segWork fun r x => { r with curSrc := x })))))
            (fun s => s.var.curSrc = (sstk s .segWork).head? ∧
              (∃ m, bstk s .maskCtr = List.replicate m true) ∧
              (bstk s .maskCtr).length ≤ N ∧ (sstk s .segWork).length ≤ N ∧
              bstk s .word = [] ∧ bstk s .maskBits = [] ∧ bstk s .maskBits1 = [] ∧
              bstk s .maskBits2 = [] ∧ bstk s .idx1 = [] ∧
              bstk s .idx2 = [] ∧ bstk s .w1 = [] ∧ bstk s .w2 = [] ∧
              bstk s .boolAux1 = [] ∧ bstk s .boolAux2 = [])
            (fun s s₁ =>
              ((∃ m, bstk s .maskCtr = List.replicate m true) ∧
                (bstk s .maskCtr).length ≤ N ∧ (sstk s .segWork).length ≤ N ∧
                bstk s .word = [] ∧ bstk s .maskBits = [] ∧ bstk s .maskBits1 = [] ∧
                bstk s .maskBits2 = [] ∧ bstk s .idx1 = [] ∧
                bstk s .idx2 = [] ∧ bstk s .w1 = [] ∧ bstk s .w2 = [] ∧
                bstk s .boolAux1 = [] ∧ bstk s .boolAux2 = []) ∧
              parseSigmaRevAux (bstk s₁ .boolAux1) (sstk s₁ .segWork) =
                parseSigmaRevAux (bstk s .boolAux1) (sstk s .segWork) ∧
              (sstk s₁ .segWork).head? ≠ some .b0 ∧
              (sstk s₁ .segWork).head? ≠ some .b1 ∧
              (bstk s₁ .boolAux1).length + (sstk s₁ .segWork).length =
                (bstk s .boolAux1).length + (sstk s .segWork).length ∧
              s₁.var.curSrc = (sstk s₁ .segWork).head? ∧
              (∀ j, j ≠ .inr .segWork → j ≠ .inl .boolAux1 → s₁.stk j = s.stk j) ∧
              s₁.var = { s.var with curSrc := s₁.var.curSrc })
            (fun s => 1 + 2 * (sstk s .segWork).length) :=
          Spec.weaken (parseSigmaProg_spec .boolAux1)
            (fun _ hs => hs.1) (fun _ _ hs hpost => ⟨hs.2, hpost⟩) (fun _ _ => le_rfl)
        refine Spec.weaken
          (Spec.seq hp hIteInnerJ
            (fun s s₁ _ ⟨⟨hm, hmle, hswle, hw₀, hmb, hmb1, hmb2, hi1, hi2, hw1, hw2, hba1₀, hba2₀⟩,
                _, _, _, hlen₁, hcur₁, hother₁, _⟩ => by
              have hba1_len₀ : (bstk s .boolAux1).length = 0 := by rw [hba1₀, List.length_nil]
              refine ⟨?_, ?_, ?_, ?_, hcur₁, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
              · obtain ⟨m, hm'⟩ := hm
                refine ⟨m, ?_⟩
                change s₁.stk (.inl .maskCtr) = List.replicate m true
                rw [hother₁ (.inl .maskCtr) (by decide) (by decide)]; exact hm'
              · change (s₁.stk (.inl .maskCtr)).length ≤ N
                rw [hother₁ (.inl .maskCtr) (by decide) (by decide)]; exact hmle
              · rw [hba1_len₀, Nat.zero_add] at hlen₁; omega
              · rw [hba1_len₀, Nat.zero_add] at hlen₁; omega
              all_goals
                first
                | (change s₁.stk (.inl .word) = []; rw [hother₁ (.inl .word) (by decide) (by decide)]; exact hw₀)
                | (change s₁.stk (.inl .maskBits) = []; rw [hother₁ (.inl .maskBits) (by decide) (by decide)]; exact hmb)
                | (change s₁.stk (.inl .maskBits1) = []; rw [hother₁ (.inl .maskBits1) (by decide) (by decide)]; exact hmb1)
                | (change s₁.stk (.inl .maskBits2) = []; rw [hother₁ (.inl .maskBits2) (by decide) (by decide)]; exact hmb2)
                | (change s₁.stk (.inl .idx1) = []; rw [hother₁ (.inl .idx1) (by decide) (by decide)]; exact hi1)
                | (change s₁.stk (.inl .idx2) = []; rw [hother₁ (.inl .idx2) (by decide) (by decide)]; exact hi2)
                | (change s₁.stk (.inl .w1) = []; rw [hother₁ (.inl .w1) (by decide) (by decide)]; exact hw1)
                | (change s₁.stk (.inl .w2) = []; rw [hother₁ (.inl .w2) (by decide) (by decide)]; exact hw2)
                | (change s₁.stk (.inl .boolAux2) = []; rw [hother₁ (.inl .boolAux2) (by decide) (by decide)]; exact hba2₀))
            (totalTime := fun _ => 89 * (N + 1) ^ 4)
            (fun _ _ ⟨_, _, _, hswle, _⟩ _ => by omega))
          (fun _ hs => hs)
          (fun s s₂ _ ⟨s₁, ⟨⟨_, _, _, _, _, _, _, _, _, _, _, hba1₀, _⟩, hparse₁, h0₁, h1₁, _, hcur₁, hother₁, hvar₁⟩,
              ⟨hif, hflm, hff, hflji, hfji, hfi, hfe, hfh, hsw, hw, hmc, hmb, hmb1, hmb2, hi1, hi2, hw1, hw2, hba1, hba2, hother₂⟩⟩ => by
            have hmc₁ : bstk s₁ .maskCtr = bstk s .maskCtr := hother₁ (.inl .maskCtr) (by decide) (by decide)
            have hfwd :
                (match parseSigmaFwdAux [] (sstk s .segWork) with
                | some j => s₂.var.flagJ = checkCliqueBits false false j (toBitsLSB (bstk s .maskCtr).length)
                | none => s₂.var.flagJ = false) := by
              rw [parseSigmaFwdAux_eq_of_rev]
              cases hsw₁ : sstk s₁ .segWork with
              | nil =>
                have hc_t : s₁.var.curSrc.isNone = true := by simp [hcur₁, hsw₁]
                rw [hc_t, if_pos rfl] at hif
                have hparse_s : parseSigmaRevAux [] (sstk s .segWork) = some (bstk s₁ .boolAux1, []) := by
                  rw [← hba1₀, ← hparse₁, hsw₁]; rfl
                rw [hparse_s]; dsimp only; rw [← hmc₁]; exact hif
              | cons y rest =>
                have hc_f : s₁.var.curSrc.isNone = false := by simp [hcur₁, hsw₁]
                rw [hc_f, if_neg Bool.false_ne_true] at hif
                have hy0 : (y :: rest).head? ≠ some .b0 := by simpa [hsw₁] using h0₁
                have hy1 : (y :: rest).head? ≠ some .b1 := by simpa [hsw₁] using h1₁
                have hparse_s : parseSigmaRevAux [] (sstk s .segWork) = some (bstk s₁ .boolAux1, y :: rest) := by
                  rw [← hba1₀, ← hparse₁, hsw₁]; exact parseSigmaRevAux_stop _ _ hy0 hy1
                rw [hparse_s]; dsimp only; exact hif
            refine ⟨hfwd, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hsw, hw, hmc, hmb, hmb1, hmb2, hi1, hi2, hw1, hw2, hba1, hba2,
              fun j hj0 hj1 hj2 hj3 hj4 hj5 hj6 hj7 hj8 hj9 hj10 hj11 =>
                (hother₂ j hj0 hj1 hj2 hj3 hj4 hj5 hj6 hj7 hj8 hj9 hj10 hj11).trans (hother₁ j hj0 hj10)⟩
            · rw [hflm, hvar₁]
            · rw [hff, hvar₁]
            · rw [hflji, hvar₁]
            · rw [hfji, hvar₁]
            · rw [hfi, hvar₁]
            · rw [hfe, hvar₁]
            · rw [hfh, hvar₁])
          (fun _ _ => le_rfl)
      have hPeekF : Spec (.act (peekS .segWork fun r x => { r with curSrc := x }))
          (fun s => (∃ m, bstk s .maskCtr = List.replicate m true) ∧
            (bstk s .maskCtr).length ≤ N ∧ (sstk s .segWork).length ≤ N ∧
            bstk s .word = [] ∧ bstk s .maskBits = [] ∧ bstk s .maskBits1 = [] ∧
            bstk s .maskBits2 = [] ∧ bstk s .idx1 = [] ∧
            bstk s .idx2 = [] ∧ bstk s .w1 = [] ∧ bstk s .w2 = [] ∧
            bstk s .boolAux1 = [] ∧ bstk s .boolAux2 = [])
          (fun s s₁ => s₁ = (peekS .segWork fun r x => { r with curSrc := x }).eval s ∧
            (∃ m, bstk s .maskCtr = List.replicate m true) ∧
            (bstk s .maskCtr).length ≤ N ∧ (sstk s .segWork).length ≤ N ∧
            bstk s .word = [] ∧ bstk s .maskBits = [] ∧ bstk s .maskBits1 = [] ∧
            bstk s .maskBits2 = [] ∧ bstk s .idx1 = [] ∧
            bstk s .idx2 = [] ∧ bstk s .w1 = [] ∧ bstk s .w2 = [] ∧
            bstk s .boolAux1 = [] ∧ bstk s .boolAux2 = [])
          (fun _ => 1) :=
        Spec.weaken (Spec.act (K := StkId) (Γ := StkAlpha) _) (fun _ _ => trivial)
          (fun _ _ hs heq => ⟨heq, hs⟩) (fun _ _ => le_rfl)
      refine Spec.weaken
        (Spec.seq hPeekF hParseIteJ
          (fun _ s₁ _ ⟨hs₁, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ => by
            subst hs₁
            exact ⟨rfl, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩)
          (totalTime := fun _ => 90 * (N + 1) ^ 4)
          (fun _ _ _ _ => by omega))
        (fun _ hs => hs)
        (fun s s₂ _ ⟨s₁, ⟨hs₁, _⟩, ⟨hmatch, hflm, hff, hflji, hfji, hfi, hfe, hfh, hsw, hw, hmc, hmb, hmb1, hmb2, hi1, hi2, hw1, hw2, hba1, hba2, hother⟩⟩ => by
          subst hs₁
          exact ⟨hmatch, hflm, hff, hflji, hfji, hfi, hfe, hfh, hsw, hw, hmc, hmb, hmb1, hmb2, hi1, hi2, hw1, hw2, hba1, hba2, hother⟩)
        (fun _ _ => le_rfl)
    -- `.f` false branch: clearS .segWork -> clearB .maskCtr -> load flagJ := false
    let elseFProg : EpProg :=
      .seq (clearS .segWork) (.seq (clearB .maskCtr) (.act (.load fun r => { r with flagJ := false })))
    have hElseF :
        Spec elseFProg
          (fun s => (∃ m, bstk s .maskCtr = List.replicate m true) ∧
            (bstk s .maskCtr).length ≤ N ∧ (sstk s .segWork).length ≤ N ∧
            bstk s .word = [] ∧ bstk s .maskBits = [] ∧ bstk s .maskBits1 = [] ∧
            bstk s .maskBits2 = [] ∧ bstk s .idx1 = [] ∧
            bstk s .idx2 = [] ∧ bstk s .w1 = [] ∧ bstk s .w2 = [] ∧
            bstk s .boolAux1 = [] ∧ bstk s .boolAux2 = [])
          (fun s s' =>
            s'.var.flagJ = false ∧
            s'.var.flagLoopMain = s.var.flagLoopMain ∧
            s'.var.flagFinal = s.var.flagFinal ∧
            s'.var.flagLoopJI = s.var.flagLoopJI ∧
            s'.var.flagJI = s.var.flagJI ∧
            s'.var.flagI = s.var.flagI ∧
            s'.var.flagEnd = s.var.flagEnd ∧
            s'.var.flagHMap = s.var.flagHMap ∧
            sstk s' .segWork = [] ∧
            bstk s' .word = [] ∧ bstk s' .maskCtr = [] ∧
            bstk s' .maskBits = [] ∧ bstk s' .maskBits1 = [] ∧
            bstk s' .maskBits2 = [] ∧ bstk s' .idx1 = [] ∧
            bstk s' .idx2 = [] ∧ bstk s' .w1 = [] ∧ bstk s' .w2 = [] ∧
            bstk s' .boolAux1 = [] ∧ bstk s' .boolAux2 = [] ∧
            (∀ j : StkId, j ≠ .inr .segWork → j ≠ .inl .word → j ≠ .inl .maskCtr →
              j ≠ .inl .maskBits → j ≠ .inl .maskBits1 → j ≠ .inl .maskBits2 →
              j ≠ .inl .idx1 → j ≠ .inl .idx2 → j ≠ .inl .w1 → j ≠ .inl .w2 →
              j ≠ .inl .boolAux1 → j ≠ .inl .boolAux2 → s'.stk j = s.stk j))
          (fun _ => 90 * (N + 1) ^ 4) := by
      have hmcLoad : Spec (.seq (clearB .maskCtr) (.act (.load fun r => { r with flagJ := false })))
          (fun _ => True)
          (fun s s' =>
            s'.var.flagJ = false ∧
            s'.var.flagLoopMain = s.var.flagLoopMain ∧
            s'.var.flagFinal = s.var.flagFinal ∧
            s'.var.flagLoopJI = s.var.flagLoopJI ∧
            s'.var.flagJI = s.var.flagJI ∧
            s'.var.flagI = s.var.flagI ∧
            s'.var.flagEnd = s.var.flagEnd ∧
            s'.var.flagHMap = s.var.flagHMap ∧
            bstk s' .maskCtr = [] ∧
            (∀ j : StkId, j ≠ .inl .maskCtr → s'.stk j = s.stk j))
          (fun s => 3 + 2 * (bstk s .maskCtr).length) :=
        Spec.weaken
          (Spec.seq (clearB_spec .maskCtr) (Spec.act (K := StkId) (Γ := StkAlpha) _)
            (fun _ _ _ _ => trivial)
            (totalTime := fun s => 3 + 2 * (bstk s .maskCtr).length)
            (fun _ _ _ _ => by omega))
          (fun _ _ => trivial)
          (fun s s₂ _ ⟨s₁, ⟨hmc1, hother1, hvar1⟩, hs₂⟩ => by
            subst hs₂
            refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hmc1, hother1⟩
            all_goals (dsimp [Act.eval]; rw [hvar1]))
          (fun _ _ => le_rfl)
      let elseFPre : EpState → Prop := fun s =>
        (∃ m, bstk s .maskCtr = List.replicate m true) ∧
        (bstk s .maskCtr).length ≤ N ∧ (sstk s .segWork).length ≤ N ∧
        bstk s .word = [] ∧ bstk s .maskBits = [] ∧ bstk s .maskBits1 = [] ∧
        bstk s .maskBits2 = [] ∧ bstk s .idx1 = [] ∧
        bstk s .idx2 = [] ∧ bstk s .w1 = [] ∧ bstk s .w2 = [] ∧
        bstk s .boolAux1 = [] ∧ bstk s .boolAux2 = []
      have hcsw : Spec (clearS .segWork)
          elseFPre
          (fun s s₁ =>
            elseFPre s ∧
            sstk s₁ .segWork = [] ∧
            (∀ j : StkId, j ≠ .inr .segWork → s₁.stk j = s.stk j) ∧
            s₁.var = { s.var with curSrc := none })
          (fun s => 2 + 2 * (sstk s .segWork).length) :=
        Spec.weaken (clearS_spec .segWork) (fun _ _ => trivial)
          (fun _ _ hs hpost => ⟨hs, hpost⟩) (fun _ _ => le_rfl)
      refine Spec.weaken
        (Spec.seq hcsw hmcLoad (fun _ _ _ _ => trivial)
          (totalTime := fun _ => 90 * (N + 1) ^ 4)
          (fun s s₁ ⟨_, hmcle, hswle, _⟩ ⟨_, _, hother1, _⟩ => by
            have hmc_eq : bstk s₁ .maskCtr = bstk s .maskCtr := hother1 (.inl .maskCtr) (by decide)
            rw [hmc_eq]; omega))
        (fun _ hs => hs)
        (fun s s₂ ⟨_, _, _, hw₀, hmb, hmb1, hmb2, hi1, hi2, hw1, hw2, hba1, hba2⟩
            ⟨s₁, ⟨_, hsw1, hother1, hvar1⟩, ⟨hfj, hflm, hff, hflji, hfji, hfi, hfe, hfh, hmc2, hother2⟩⟩ => by
          have hsw2 : sstk s₂ .segWork = [] := by
            change s₂.stk (.inr .segWork) = []; rw [hother2 (.inr .segWork) (by decide)]; exact hsw1
          have hframe : ∀ j : StkId, j ≠ .inr .segWork → j ≠ .inl .word → j ≠ .inl .maskCtr →
              j ≠ .inl .maskBits → j ≠ .inl .maskBits1 → j ≠ .inl .maskBits2 →
              j ≠ .inl .idx1 → j ≠ .inl .idx2 → j ≠ .inl .w1 → j ≠ .inl .w2 →
              j ≠ .inl .boolAux1 → j ≠ .inl .boolAux2 → s₂.stk j = s.stk j :=
            fun j hj0 _ hj2 _ _ _ _ _ _ _ _ _ => (hother2 j hj2).trans (hother1 j hj0)
          refine ⟨hfj, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hsw2, ?_, hmc2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hframe⟩
          · rw [hflm, hvar1]
          · rw [hff, hvar1]
          · rw [hflji, hvar1]
          · rw [hfji, hvar1]
          · rw [hfi, hvar1]
          · rw [hfe, hvar1]
          · rw [hfh, hvar1]
          · change s₂.stk (.inl .word) = []; rw [hother2 _ (by decide), hother1 _ (by decide)]; exact hw₀
          · change s₂.stk (.inl .maskBits) = []; rw [hother2 _ (by decide), hother1 _ (by decide)]; exact hmb
          · change s₂.stk (.inl .maskBits1) = []; rw [hother2 _ (by decide), hother1 _ (by decide)]; exact hmb1
          · change s₂.stk (.inl .maskBits2) = []; rw [hother2 _ (by decide), hother1 _ (by decide)]; exact hmb2
          · change s₂.stk (.inl .idx1) = []; rw [hother2 _ (by decide), hother1 _ (by decide)]; exact hi1
          · change s₂.stk (.inl .idx2) = []; rw [hother2 _ (by decide), hother1 _ (by decide)]; exact hi2
          · change s₂.stk (.inl .w1) = []; rw [hother2 _ (by decide), hother1 _ (by decide)]; exact hw1
          · change s₂.stk (.inl .w2) = []; rw [hother2 _ (by decide), hother1 _ (by decide)]; exact hw2
          · change s₂.stk (.inl .boolAux1) = []; rw [hother2 _ (by decide), hother1 _ (by decide)]; exact hba1
          · change s₂.stk (.inl .boolAux2) = []; rw [hother2 _ (by decide), hother1 _ (by decide)]; exact hba2)
        (fun _ _ => le_rfl)
    let iteFPre : EpState → Prop := fun s =>
      (∃ m, bstk s .maskCtr = List.replicate m true) ∧
      (bstk s .maskCtr).length ≤ N ∧ (sstk s .segWork).length ≤ N ∧
      bstk s .word = [] ∧ bstk s .maskBits = [] ∧ bstk s .maskBits1 = [] ∧
      bstk s .maskBits2 = [] ∧ bstk s .idx1 = [] ∧
      bstk s .idx2 = [] ∧ bstk s .w1 = [] ∧ bstk s .w2 = [] ∧
      bstk s .boolAux1 = [] ∧ bstk s .boolAux2 = []
    have hIteF : Spec (.ite (fun r => r.curBool.isSome && (r.curSrc == some .f)) thenFProg elseFProg)
        iteFPre
        (fun s s' =>
          (if s.var.curBool.isSome && (s.var.curSrc == some .f) then
            match parseSigmaFwdAux [] (sstk s .segWork) with
            | some j => s'.var.flagJ = checkCliqueBits false false j (toBitsLSB (bstk s .maskCtr).length)
            | none => s'.var.flagJ = false
          else s'.var.flagJ = false) ∧
          s'.var.flagLoopMain = s.var.flagLoopMain ∧
          s'.var.flagFinal = s.var.flagFinal ∧
          s'.var.flagLoopJI = s.var.flagLoopJI ∧
          s'.var.flagJI = s.var.flagJI ∧
          s'.var.flagI = s.var.flagI ∧
          s'.var.flagEnd = s.var.flagEnd ∧
          s'.var.flagHMap = s.var.flagHMap ∧
          sstk s' .segWork = [] ∧
          bstk s' .word = [] ∧ bstk s' .maskCtr = [] ∧
          bstk s' .maskBits = [] ∧ bstk s' .maskBits1 = [] ∧
          bstk s' .maskBits2 = [] ∧ bstk s' .idx1 = [] ∧
          bstk s' .idx2 = [] ∧ bstk s' .w1 = [] ∧ bstk s' .w2 = [] ∧
          bstk s' .boolAux1 = [] ∧ bstk s' .boolAux2 = [] ∧
          (∀ j : StkId, j ≠ .inr .segWork → j ≠ .inl .word → j ≠ .inl .maskCtr →
            j ≠ .inl .maskBits → j ≠ .inl .maskBits1 → j ≠ .inl .maskBits2 →
            j ≠ .inl .idx1 → j ≠ .inl .idx2 → j ≠ .inl .w1 → j ≠ .inl .w2 →
            j ≠ .inl .boolAux1 → j ≠ .inl .boolAux2 → s'.stk j = s.stk j))
        (fun _ => 91 * (N + 1) ^ 4) :=
      Spec.iteBounds
        (pre := iteFPre)
        (Spec.weaken hThenF (fun _ h => h.1) (fun _ _ _ h => h) (fun _ _ => le_rfl))
        (Spec.weaken hElseF (fun _ h => h.1) (fun _ _ _ h => h) (fun _ _ => le_rfl))
        _
        (fun _ => 91 * (N + 1) ^ 4)
        (fun _ _ _ hc ⟨h1, h2⟩ => ⟨by simp [hc, h1], h2⟩)
        (fun _ _ _ hnc ⟨h1, h2⟩ => ⟨by simp [hnc, h1], h2⟩)
        (fun _ _ _ => by omega)
        (fun _ _ _ => by omega)
    let afterCountJPre : EpState → Prop := fun s =>
      x₀ ≠ [] ∧
      (∃ k, bstk s .maskCtr = List.replicate k true) ∧
      (bstk s .maskCtr).length + (sstk s .segWork).length = N ∧
      (sstk s .segWork).head? ≠ some .e ∧
      splitLeadingRepeat .e (bstk s .maskCtr).length (sstk s .segWork) = splitLeadingRepeat .e 0 x₀ ∧
      bstk s .word = [] ∧ bstk s .maskBits = [] ∧ bstk s .maskBits1 = [] ∧
      bstk s .maskBits2 = [] ∧ bstk s .idx1 = [] ∧
      bstk s .idx2 = [] ∧ bstk s .w1 = [] ∧ bstk s .w2 = [] ∧
      bstk s .boolAux1 = [] ∧ bstk s .boolAux2 = []
    have hPopBothIte :
        Spec (.seq (.act (.seq (popB .maskCtr fun r x => { r with curBool := x })
                (popS .segWork fun r x => { r with curSrc := x })))
              (.ite (fun r => r.curBool.isSome && (r.curSrc == some .f)) thenFProg elseFProg))
          afterCountJPre
          (fun s s' =>
            s'.var.flagJ = checkTaggedJ x₀ ∧
            s'.var.flagLoopMain = s.var.flagLoopMain ∧
            s'.var.flagFinal = s.var.flagFinal ∧
            s'.var.flagLoopJI = s.var.flagLoopJI ∧
            s'.var.flagJI = s.var.flagJI ∧
            s'.var.flagI = s.var.flagI ∧
            s'.var.flagEnd = s.var.flagEnd ∧
            s'.var.flagHMap = s.var.flagHMap ∧
            sstk s' .segWork = [] ∧
            bstk s' .word = [] ∧ bstk s' .maskCtr = [] ∧
            bstk s' .maskBits = [] ∧ bstk s' .maskBits1 = [] ∧
            bstk s' .maskBits2 = [] ∧ bstk s' .idx1 = [] ∧
            bstk s' .idx2 = [] ∧ bstk s' .w1 = [] ∧ bstk s' .w2 = [] ∧
            bstk s' .boolAux1 = [] ∧ bstk s' .boolAux2 = [] ∧
            (∀ j : StkId, j ≠ .inr .segWork → j ≠ .inl .word → j ≠ .inl .maskCtr →
              j ≠ .inl .maskBits → j ≠ .inl .maskBits1 → j ≠ .inl .maskBits2 →
              j ≠ .inl .idx1 → j ≠ .inl .idx2 → j ≠ .inl .w1 → j ≠ .inl .w2 →
              j ≠ .inl .boolAux1 → j ≠ .inl .boolAux2 → s'.stk j = s.stk j))
          (fun _ => 92 * (N + 1) ^ 4) := by
      have hPopBoth : Spec (.act (.seq (popB .maskCtr fun r x => { r with curBool := x })
              (popS .segWork fun r x => { r with curSrc := x })))
          afterCountJPre
          (fun s s₁ => s₁ = (Act.seq (popB .maskCtr fun r x => { r with curBool := x })
              (popS .segWork fun r x => { r with curSrc := x })).eval s ∧ afterCountJPre s)
          (fun _ => 1) :=
        Spec.weaken (Spec.act (K := StkId) (Γ := StkAlpha) _) (fun _ _ => trivial)
          (fun _ _ hs heq => ⟨heq, hs⟩) (fun _ _ => le_rfl)
      refine Spec.weaken
        (Spec.seq hPopBoth hIteF
          (fun s s₁ _ ⟨hs₁, _, ⟨k, hk⟩, hsum, _, _, hw₀, hmb, hmb1, hmb2, hi1, hi2, hw1, hw2, hba1, hba2⟩ => by
            subst hs₁
            refine ⟨⟨k - 1, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · have hk' : s.stk (.inl .maskCtr) = List.replicate k true := hk
              dsimp [bstk, Act.eval, popB, popS]
              rw [Function.update_of_ne (by decide), Function.update_self, hk']
              cases k <;> simp
            · have hk' : s.stk (.inl .maskCtr) = List.replicate k true := hk
              dsimp only [bstk, sstk] at hsum
              dsimp [bstk, Act.eval, popB, popS]
              rw [Function.update_of_ne (by decide), Function.update_self, hk']
              rw [hk'] at hsum; simp at hsum ⊢; omega
            · dsimp only [bstk, sstk] at hsum
              dsimp [sstk, Act.eval, popB, popS]
              rw [Function.update_self]
              cases hsw_c : s.stk (.inr .segWork) <;> simp [hsw_c] at hsum ⊢ ; omega
            all_goals
              first
              | (dsimp [bstk, Act.eval, popB, popS]; rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]; assumption))
          (totalTime := fun _ => 92 * (N + 1) ^ 4)
          (fun _ _ _ _ => by omega))
        (fun _ hs => hs)
        (fun s s₂ ⟨hxne, ⟨k, hk⟩, hsum, hne, hsp, _⟩
            ⟨s₁, ⟨hs₁, _⟩, ⟨hif, hflm, hff, hflji, hfji, hfi, hfe, hfh, hsw, hw, hmc, hmb, hmb1, hmb2, hi1, hi2, hw1, hw2, hba1, hba2, hother⟩⟩ => by
          have htag : checkTaggedJ x₀ =
              match splitLeadingRepeat .e 0 x₀ with
              | (m + 1, .f :: rest) =>
                match parseSigmaFwdAux [] rest with
                | some j => checkCliqueBits false false j (toBitsLSB m)
                | none => false
              | _ => false := by
            cases hx₀ : x₀ with
            | nil => exact absurd hx₀ hxne
            | cons _ _ => rfl
          have hmc_len : (bstk s .maskCtr).length = k := by rw [hk, List.length_replicate]
          have hsp_eq : splitLeadingRepeat .e 0 x₀ = (k, sstk s .segWork) := by
            rw [← hsp, splitLeadingRepeat_stop .e _ _ hne, hmc_len]
          have hcb₁ : s₁.var.curBool = (bstk s .maskCtr).head? := by
            rw [hs₁]; dsimp [Act.eval, popB, popS]
          have hcs₁ : s₁.var.curSrc = (sstk s .segWork).head? := by
            rw [hs₁]; dsimp [Act.eval, popB, popS]
            have hne_stk : (Sum.inr .segWork : StkId) ≠ .inl .maskCtr := by decide
            change ((Function.update s.stk (.inl .maskCtr) (bstk s .maskCtr).tail) (.inr .segWork)).head? = _
            rw [Function.update_of_ne hne_stk]
          have hmc₁ : (bstk s₁ .maskCtr).length = k - 1 := by
            have hk' : s.stk (.inl .maskCtr) = List.replicate k true := hk
            rw [hs₁]; dsimp [bstk, Act.eval, popB, popS]
            rw [Function.update_of_ne (by decide), Function.update_self, hk']
            cases k <;> simp
          have hsw₁ : sstk s₁ .segWork = (sstk s .segWork).tail := by
            rw [hs₁]; dsimp [sstk, Act.eval, popB, popS]
            rw [Function.update_self, Function.update_of_ne (by decide)]
          have hfj : s₂.var.flagJ = checkTaggedJ x₀ := by
            cases k with
            | zero =>
              have hk0 : bstk s .maskCtr = [] := hk
              have hcond_f : (s₁.var.curBool.isSome && (s₁.var.curSrc == some .f)) = false := by
                simp [hcb₁, hk0]
              rw [hcond_f, if_neg Bool.false_ne_true] at hif
              rw [htag, hsp_eq, hif]
            | succ m =>
              have hcb_t : s₁.var.curBool = some true := by simp [hcb₁, hk, List.replicate_succ]
              cases hsw_s : sstk s .segWork with
              | nil =>
                have hcond_f : (s₁.var.curBool.isSome && (s₁.var.curSrc == some .f)) = false := by
                  simp [hcb_t, hcs₁, hsw_s]
                rw [hcond_f, if_neg Bool.false_ne_true] at hif
                rw [htag, hsp_eq, hsw_s, hif]
              | cons y rest =>
                cases y with
                | f =>
                  have hcond_t : (s₁.var.curBool.isSome && (s₁.var.curSrc == some .f)) = true := by
                    simp [hcb_t, hcs₁, hsw_s]
                  rw [hcond_t, if_pos rfl] at hif
                  have hm_eq : (bstk s₁ .maskCtr).length = m := by rw [hmc₁]; omega
                  have hrest_eq : sstk s₁ .segWork = rest := by rw [hsw₁, hsw_s]; rfl
                  rw [hm_eq, hrest_eq] at hif
                  rw [htag, hsp_eq, hsw_s]; dsimp only
                  cases hp : parseSigmaFwdAux [] rest with
                  | none => simp [hp] at hif ⊢; exact hif
                  | some j => simp [hp] at hif ⊢; exact hif
                | b0 | b1 | a | c | d | e | g =>
                  have hcond_f : (s₁.var.curBool.isSome && (s₁.var.curSrc == some .f)) = false := by
                    simp [hcb_t, hcs₁, hsw_s]
                  rw [hcond_f, if_neg Bool.false_ne_true] at hif
                  rw [htag, hsp_eq, hsw_s]
                  change s₂.var.flagJ = false at hif
                  exact hif
          refine ⟨hfj, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hsw, hw, hmc, hmb, hmb1, hmb2, hi1, hi2, hw1, hw2, hba1, hba2,
            fun j hj0 hj1 hj2 hj3 hj4 hj5 hj6 hj7 hj8 hj9 hj10 hj11 => ?_⟩
          · rw [hflm, hs₁]; rfl
          · rw [hff, hs₁]; rfl
          · rw [hflji, hs₁]; rfl
          · rw [hfji, hs₁]; rfl
          · rw [hfi, hs₁]; rfl
          · rw [hfe, hs₁]; rfl
          · rw [hfh, hs₁]; rfl
          · refine (hother j hj0 hj1 hj2 hj3 hj4 hj5 hj6 hj7 hj8 hj9 hj10 hj11).trans ?_
            rw [hs₁]; dsimp [Act.eval, popB, popS]
            rw [Function.update_of_ne hj0, Function.update_of_ne hj2])
        (fun _ _ => le_rfl)
    let nonEmptyProgJ : EpProg :=
      .seq (.while (fun r => r.curSrc == some .e)
              (.act (.seq (popS .segWork fun r _ => r)
                (.seq (pushB .maskCtr fun _ => true)
                  (peekS .segWork fun r x => { r with curSrc := x })))))
        (.seq (.act (.seq (popB .maskCtr fun r x => { r with curBool := x })
                (popS .segWork fun r x => { r with curSrc := x })))
          (.ite (fun r => r.curBool.isSome && (r.curSrc == some .f)) thenFProg elseFProg))
    have hNonEmptyJ :
        Spec nonEmptyProgJ
          (fun s => sstk s .segWork = x₀ ∧ x₀ ≠ [] ∧ s.var.curSrc = (sstk s .segWork).head? ∧ taggedPre s)
          (fun s s' =>
            s'.var.flagJ = checkTaggedJ (sstk s .segWork) ∧
            s'.var.flagLoopMain = s.var.flagLoopMain ∧
            s'.var.flagFinal = s.var.flagFinal ∧
            s'.var.flagLoopJI = s.var.flagLoopJI ∧
            s'.var.flagJI = s.var.flagJI ∧
            s'.var.flagI = s.var.flagI ∧
            s'.var.flagEnd = s.var.flagEnd ∧
            s'.var.flagHMap = s.var.flagHMap ∧
            taggedFrame s s')
          (fun _ => 250 * (N + 1) ^ 4) := by
      have hcE : Spec (.while (fun r => r.curSrc == some .e)
            (.act (.seq (popS .segWork fun r _ => r)
              (.seq (pushB .maskCtr fun _ => true)
                (peekS .segWork fun r x => { r with curSrc := x })))))
          (fun s => sstk s .segWork = x₀ ∧ x₀ ≠ [] ∧ s.var.curSrc = (sstk s .segWork).head? ∧ taggedPre s)
          (fun s s₁ =>
            (sstk s .segWork = x₀ ∧ x₀ ≠ [] ∧ taggedPre s) ∧
            splitLeadingRepeat .e (bstk s₁ .maskCtr).length (sstk s₁ .segWork) =
              splitLeadingRepeat .e (bstk s .maskCtr).length (sstk s .segWork) ∧
            (sstk s₁ .segWork).head? ≠ some .e ∧
            (∃ k', bstk s₁ .maskCtr = List.replicate k' true) ∧
            (bstk s₁ .maskCtr).length + (sstk s₁ .segWork).length =
              (bstk s .maskCtr).length + (sstk s .segWork).length ∧
            s₁.var.curSrc = (sstk s₁ .segWork).head? ∧
            (∀ j, j ≠ .inr .segWork → j ≠ .inl .maskCtr → s₁.stk j = s.stk j) ∧
            s₁.var = { s.var with curSrc := s₁.var.curSrc })
          (fun s => 1 + 2 * (sstk s .segWork).length) :=
        Spec.weaken (countRepeatProg_spec .e)
          (fun s ⟨_, _, hcur, hpre⟩ => ⟨hcur, 0, by simp [hpre.2.1]⟩)
          (fun _ _ ⟨hx, hxne, _, hpre⟩ hpost => ⟨⟨hx, hxne, hpre⟩, hpost⟩)
          (fun _ _ => le_rfl)
      refine Spec.weaken
        (Spec.seq hcE hPopBothIte
          (fun s s₁ _ ⟨⟨hx, hxne, hw₀, hmc₀, hmb₀, hmb1₀, hmb2₀, hi1₀, hi2₀, hw1₀, hw2₀, hba1₀, hba2₀, _⟩,
              hsp₁, hne₁, hk₁, hlen₁, _, hother₁, _⟩ => by
            have hmc_len₀ : (bstk s .maskCtr).length = 0 := by rw [hmc₀, List.length_nil]
            refine ⟨hxne, hk₁, ?_, hne₁, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · rw [hlen₁, hmc_len₀, hx]; omega
            · rw [hsp₁, hmc_len₀, hx]
            all_goals
              first
              | (change s₁.stk (.inl .word) = []; rw [hother₁ _ (by decide) (by decide)]; exact hw₀)
              | (change s₁.stk (.inl .maskBits) = []; rw [hother₁ _ (by decide) (by decide)]; exact hmb₀)
              | (change s₁.stk (.inl .maskBits1) = []; rw [hother₁ _ (by decide) (by decide)]; exact hmb1₀)
              | (change s₁.stk (.inl .maskBits2) = []; rw [hother₁ _ (by decide) (by decide)]; exact hmb2₀)
              | (change s₁.stk (.inl .idx1) = []; rw [hother₁ _ (by decide) (by decide)]; exact hi1₀)
              | (change s₁.stk (.inl .idx2) = []; rw [hother₁ _ (by decide) (by decide)]; exact hi2₀)
              | (change s₁.stk (.inl .w1) = []; rw [hother₁ _ (by decide) (by decide)]; exact hw1₀)
              | (change s₁.stk (.inl .w2) = []; rw [hother₁ _ (by decide) (by decide)]; exact hw2₀)
              | (change s₁.stk (.inl .boolAux1) = []; rw [hother₁ _ (by decide) (by decide)]; exact hba1₀)
              | (change s₁.stk (.inl .boolAux2) = []; rw [hother₁ _ (by decide) (by decide)]; exact hba2₀))
          (totalTime := fun _ => 250 * (N + 1) ^ 4)
          (fun _ _ ⟨hx, _⟩ _ => by
            have hxlen : x₀.length = N := rfl
            rw [hx, hxlen]; omega))
        (fun _ hs => hs)
        (fun s s₂ ⟨hx, _, _, hpre⟩
            ⟨s₁, ⟨_, _, _, _, _, _, hother₁, hvar₁⟩,
              ⟨hfj, hflm, hff, hflji, hfji, hfi, hfe, hfh, hsw, hw, hmc, hmb, hmb1, hmb2, hi1, hi2, hw1, hw2, hba1, hba2, hother₂⟩⟩ => by
          have hframe : taggedFrame s s₂ := by
            refine taggedFrame_of_stk s s₂ hpre hsw hw hmc hmb hmb1 hmb2 hi1 hi2 hw1 hw2 hba1 hba2 ?_
            intro j hj0 hj1 hj2 hj3 hj4 hj5 hj6 hj7 hj8 hj9 hj10 hj11
            exact (hother₂ j hj0 hj1 hj2 hj3 hj4 hj5 hj6 hj7 hj8 hj9 hj10 hj11).trans (hother₁ j hj0 hj2)
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hframe⟩
          · rw [hfj, hx]
          · rw [hflm, hvar₁]
          · rw [hff, hvar₁]
          · rw [hflji, hvar₁]
          · rw [hfji, hvar₁]
          · rw [hfi, hvar₁]
          · rw [hfe, hvar₁]
          · rw [hfh, hvar₁])
        (fun _ _ => le_rfl)
    have hNilJ :
        Spec (.act (.load fun r : Reg => { r with flagJ := true }))
          (fun s => sstk s .segWork = x₀ ∧ s.var.curSrc.isNone = true ∧ s.var.curSrc = (sstk s .segWork).head? ∧ taggedPre s)
          (fun s s' =>
            s'.var.flagJ = checkTaggedJ (sstk s .segWork) ∧
            s'.var.flagLoopMain = s.var.flagLoopMain ∧
            s'.var.flagFinal = s.var.flagFinal ∧
            s'.var.flagLoopJI = s.var.flagLoopJI ∧
            s'.var.flagJI = s.var.flagJI ∧
            s'.var.flagI = s.var.flagI ∧
            s'.var.flagEnd = s.var.flagEnd ∧
            s'.var.flagHMap = s.var.flagHMap ∧
            taggedFrame s s')
          (fun _ => 250 * (N + 1) ^ 4) :=
      Spec.weaken (Spec.act (K := StkId) (Γ := StkAlpha) _)
        (fun _ _ => trivial)
        (fun s s' ⟨_, hnone, hcur, hpre⟩ hs' => by
          subst hs'
          have hsw_nil : sstk s .segWork = [] := by
            cases h : sstk s .segWork with
            | nil => rfl
            | cons _ _ => simp [hcur, h] at hnone
          refine ⟨by rw [hsw_nil]; rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
          refine taggedFrame_of_stk s _ hpre hsw_nil hpre.1 hpre.2.1 hpre.2.2.1 hpre.2.2.2.1 hpre.2.2.2.2.1
            hpre.2.2.2.2.2.1 hpre.2.2.2.2.2.2.1 hpre.2.2.2.2.2.2.2.1 hpre.2.2.2.2.2.2.2.2.1
            hpre.2.2.2.2.2.2.2.2.2.1 hpre.2.2.2.2.2.2.2.2.2.2.1 (fun _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl))
        (fun _ _ => by omega)
    have hOuterIteJ :
        Spec (.ite (fun r => r.curSrc.isNone)
            (.act (.load fun r => { r with flagJ := true }))
            nonEmptyProgJ)
          (fun s => sstk s .segWork = x₀ ∧ s.var.curSrc = (sstk s .segWork).head? ∧ taggedPre s)
          (fun s s' =>
            s'.var.flagJ = checkTaggedJ (sstk s .segWork) ∧
            s'.var.flagLoopMain = s.var.flagLoopMain ∧
            s'.var.flagFinal = s.var.flagFinal ∧
            s'.var.flagLoopJI = s.var.flagLoopJI ∧
            s'.var.flagJI = s.var.flagJI ∧
            s'.var.flagI = s.var.flagI ∧
            s'.var.flagEnd = s.var.flagEnd ∧
            s'.var.flagHMap = s.var.flagHMap ∧
            taggedFrame s s')
          (fun _ => 251 * (N + 1) ^ 4) :=
      Spec.iteBounds
        (pre := fun s => sstk s .segWork = x₀ ∧ s.var.curSrc = (sstk s .segWork).head? ∧ taggedPre s)
        (Spec.weaken hNilJ (fun _ ⟨⟨hx, hcur, hpre⟩, hc⟩ => ⟨hx, hc, hcur, hpre⟩)
          (fun _ _ _ h => h) (fun _ _ => le_rfl))
        (Spec.weaken hNonEmptyJ (fun _ ⟨⟨hx, hcur, hpre⟩, hnc⟩ => by
          have hxne : x₀ ≠ [] := by
            intro h0
            rw [h0] at hx; rw [hx] at hcur; simp [hcur] at hnc
          exact ⟨hx, hxne, hcur, hpre⟩)
          (fun _ _ _ h => h) (fun _ _ => le_rfl))
        _
        (fun _ => 251 * (N + 1) ^ 4)
        (fun _ _ _ _ h => h)
        (fun _ _ _ _ h => h)
        (fun _ _ _ => by omega)
        (fun _ _ _ => by omega)
    have hPeekOuterJ : Spec (.act (peekS .segWork fun r x => { r with curSrc := x }))
        (fun s => sstk s .segWork = x₀ ∧ taggedPre s)
        (fun s s₁ => s₁ = (peekS .segWork fun r x => { r with curSrc := x }).eval s ∧ sstk s .segWork = x₀ ∧ taggedPre s)
        (fun _ => 1) :=
      Spec.weaken (Spec.act (K := StkId) (Γ := StkAlpha) _) (fun _ _ => trivial)
        (fun _ _ hs heq => ⟨heq, hs⟩) (fun _ _ => le_rfl)
    refine Spec.weaken
      (Spec.seq hPeekOuterJ hOuterIteJ
        (fun _ s₁ _ ⟨hs₁, hx, hpre⟩ => by
          subst hs₁
          exact ⟨hx, rfl, hpre⟩)
        (totalTime := fun _ => 256 * (N + 1) ^ 4)
        (fun _ _ _ _ => by omega))
      (fun _ hs => hs)
      (fun s s₂ _ ⟨s₁, ⟨hs₁, _⟩, ⟨hfj, hflm, hff, hflji, hfji, hfi, hfe, hfh, hframe⟩⟩ => by
        subst hs₁
        exact ⟨hfj, hflm, hff, hflji, hfji, hfi, hfe, hfh, hframe⟩)
      (fun _ _ => le_rfl)
  exact ⟨fun m emb next hcomp s hs => (hFor (sstk s .segWork)).run m emb next hcomp s ⟨rfl, hs⟩⟩

noncomputable def checkTaggedJProg_spec :
    Spec checkTaggedJProg
      (fun s => bstk s .word = [] ∧ bstk s .maskCtr = [] ∧
        bstk s .maskBits = [] ∧ bstk s .maskBits1 = [] ∧
        bstk s .maskBits2 = [] ∧ bstk s .idx1 = [] ∧
        bstk s .idx2 = [] ∧ bstk s .w1 = [] ∧ bstk s .w2 = [] ∧
        bstk s .boolAux1 = [] ∧ bstk s .boolAux2 = [] ∧
        sstk s .srcAux = [])
      (fun s s' =>
        s'.var.flagJ = checkTaggedJ (sstk s .segWork) ∧
        s'.var.flagLoopMain = s.var.flagLoopMain ∧
        s'.var.flagFinal = s.var.flagFinal ∧
        s'.var.flagLoopJI = s.var.flagLoopJI ∧
        s'.var.flagJI = s.var.flagJI ∧
        s'.var.flagI = s.var.flagI ∧
        sstk s' .segWork = [] ∧
        (∀ k : BoolStk, k ≠ .inp → k ≠ .out → bstk s' k = []) ∧
        bstk s' .inp = bstk s .inp ∧
        bstk s' .out = bstk s .out ∧
        (∀ k : SrcStk, k ≠ .segWork → sstk s' k = sstk s k))
      (fun s => 256 * ((sstk s .segWork).length + 1) ^ 4) :=
  Spec.weaken checkTaggedJProg_spec_full
    (fun _ hs => hs)
    (fun _ _ _ ⟨hfj, hflm, hff, hflji, hfji, hfi, _, _, hframe⟩ =>
      ⟨hfj, hflm, hff, hflji, hfji, hfi, hframe⟩)
    (fun _ _ => le_rfl)

private theorem any_range_succ_eq (n : ℕ) (p : ℕ → Bool) :
    (List.range (n + 1)).any p = ((List.range n).any p || p n) := by
  rw [List.range_succ, List.any_append]
  simp

private theorem step_copyPrefixBody_eval (s : EpState) (ch : Src8) (hc : s.var.curSrc = some ch) :
    (Act.seq (pushS .srcAux fun r => r.curSrc.getD .b0)
      (.seq (pushS .segWork fun r => r.curSrc.getD .b0)
        (popS .jiPrefixRev fun r x => { r with curSrc := x }))).eval s =
      ⟨{ s.var with curSrc := (sstk s .jiPrefixRev).head? },
        Function.update
          (Function.update
            (Function.update s.stk (.inr .srcAux) (ch :: sstk s .srcAux))
            (.inr .segWork) (ch :: sstk s .segWork))
          (.inr .jiPrefixRev) (sstk s .jiPrefixRev).tail⟩ := by
  dsimp only [Act.eval, pushS, popS, sstk]
  rw [hc, Option.getD_some]
  have h1 : (Sum.inr .segWork : StkId) ≠ .inr .srcAux := by decide
  have h2 : (Sum.inr .jiPrefixRev : StkId) ≠ .inr .srcAux := by decide
  have h3 : (Sum.inr .jiPrefixRev : StkId) ≠ .inr .segWork := by decide
  rw [Function.update_of_ne h1, Function.update_of_ne h3, Function.update_of_ne h2]

private noncomputable def copyPrefixFromRevProg_spec :
    Spec copyPrefixFromRevProg
      (fun s => sstk s .srcAux = [] ∧ sstk s .segWork = [])
      (fun s s' =>
        sstk s' .jiPrefixRev = sstk s .jiPrefixRev ∧
        sstk s' .segWork = (sstk s .jiPrefixRev).reverse ∧
        sstk s' .srcAux = [] ∧
        (∀ j : StkId, j ≠ .inr .jiPrefixRev → j ≠ .inr .segWork → j ≠ .inr .srcAux → s'.stk j = s.stk j) ∧
        s'.var = { s.var with curSrc := none })
      (fun s => 4 + 5 * (sstk s .jiPrefixRev).length) := by
  have hFor (origRev : List Src8) :
      Spec copyPrefixFromRevProg
        (fun s => sstk s .jiPrefixRev = origRev ∧ sstk s .srcAux = [] ∧ sstk s .segWork = [])
        (fun s s' =>
          sstk s' .jiPrefixRev = sstk s .jiPrefixRev ∧
          sstk s' .segWork = (sstk s .jiPrefixRev).reverse ∧
          sstk s' .srcAux = [] ∧
          (∀ j : StkId, j ≠ .inr .jiPrefixRev → j ≠ .inr .segWork → j ≠ .inr .srcAux → s'.stk j = s.stk j) ∧
          s'.var = { s.var with curSrc := none })
        (fun _ => 4 + 5 * origRev.length) := by
    let cond : Reg → Bool := fun r => r.curSrc.isSome
    let bodyAct : EpAct :=
      .seq (pushS .srcAux fun r => r.curSrc.getD .b0)
        (.seq (pushS .segWork fun r => r.curSrc.getD .b0)
          (popS .jiPrefixRev fun r x => { r with curSrc := x }))
    let inv : EpState → Prop := fun s =>
      (sstk s .srcAux).reverse ++ (s.var.curSrc.toList ++ sstk s .jiPrefixRev) = origRev ∧
      sstk s .segWork = sstk s .srcAux ∧
      (s.var.curSrc = none → sstk s .jiPrefixRev = [])
    let μ : EpState → ℕ := fun s =>
      (sstk s .jiPrefixRev).length + if s.var.curSrc.isSome then 1 else 0
    let loopPost : EpState → EpState → Prop := fun s s' =>
      (sstk s' .srcAux).reverse = origRev ∧
      sstk s' .segWork = sstk s' .srcAux ∧
      sstk s' .jiPrefixRev = [] ∧
      s'.var.curSrc = none ∧
      (∀ j : StkId, j ≠ .inr .jiPrefixRev → j ≠ .inr .segWork → j ≠ .inr .srcAux → s'.stk j = s.stk j) ∧
      s'.var = { s.var with curSrc := none }
    have hLoop :
        Spec (.while cond (.act bodyAct)) inv loopPost (fun s => 1 + 2 * μ s) := by
      refine computableWhile inv μ (fun s s' => s' = bodyAct.eval s) loopPost
        (fun _ => 1) (fun s => 1 + 2 * μ s)
        (Spec.weaken (Spec.act (K := StkId) (Γ := StkAlpha) bodyAct)
          (fun _ _ => trivial) (fun _ _ _ h => h) (fun _ _ => le_rfl))
        ?_ ?_
      · intro s s' ⟨hsplit, heqStk, _⟩ hc heq
        subst heq
        have hcs_some : ∃ ch, s.var.curSrc = some ch := by
          cases h : s.var.curSrc with
          | none => simp [cond, h] at hc
          | some ch => exact ⟨ch, rfl⟩
        rcases hcs_some with ⟨ch, hcs⟩
        have heval := step_copyPrefixBody_eval s ch hcs
        have haux' : sstk (bodyAct.eval s) .srcAux = ch :: sstk s .srcAux := by
          dsimp [bodyAct]; rw [heval]; dsimp [sstk]
          rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide), Function.update_self]
        have hsw' : sstk (bodyAct.eval s) .segWork = ch :: sstk s .segWork := by
          dsimp [bodyAct]; rw [heval]; dsimp [sstk]
          rw [Function.update_of_ne (by decide), Function.update_self]
        have hji' : sstk (bodyAct.eval s) .jiPrefixRev = (sstk s .jiPrefixRev).tail := by
          dsimp [bodyAct]; rw [heval]; dsimp [sstk]
          rw [Function.update_self]
        have hcs' : (bodyAct.eval s).var.curSrc = (sstk s .jiPrefixRev).head? := by
          dsimp [bodyAct]; rw [heval]
        have hinv' : inv (bodyAct.eval s) := by
          refine ⟨?_, ?_, ?_⟩
          · rw [haux', hcs', hji', List.reverse_cons, List.append_assoc,
              List.singleton_append, head?_toList_append_tail]
            simpa [hcs] using hsplit
          · rw [hsw', haux', heqStk]
          · intro hnone
            rw [hcs'] at hnone
            cases hji : sstk s .jiPrefixRev with
            | nil => rw [hji', hji]; rfl
            | cons _ _ => simp [hji] at hnone
        have hμ : μ (bodyAct.eval s) < μ s := by
          dsimp [μ]; rw [hji', hcs', hcs]
          cases sstk s .jiPrefixRev <;> simp
        have hpost : ∀ s'', loopPost (bodyAct.eval s) s'' → loopPost s s'' := by
          intro s'' ⟨hrev'', hsw'', hji'', hcs'', hother'', hvar''⟩
          refine ⟨hrev'', hsw'', hji'', hcs'', fun j hj1 hj2 hj3 => ?_, ?_⟩
          · refine (hother'' j hj1 hj2 hj3).trans ?_
            dsimp [bodyAct]; rw [heval]; dsimp only
            rw [Function.update_of_ne hj1, Function.update_of_ne hj2, Function.update_of_ne hj3]
          · rw [hvar'']; dsimp [bodyAct]; rw [heval]
        exact ⟨hinv', hμ, hpost, by omega⟩
      · intro s ⟨hsplit, heqStk, hnil⟩ hnc
        have hcs_none : s.var.curSrc = none := by
          cases h : s.var.curSrc with
          | none => rfl
          | some _ => simp [cond, h] at hnc
        have hji_nil : sstk s .jiPrefixRev = [] := hnil hcs_none
        have hrev : (sstk s .srcAux).reverse = origRev := by
          simpa [hcs_none, hji_nil] using hsplit
        exact ⟨⟨hrev, heqStk, hji_nil, hcs_none, fun _ _ _ _ => rfl,
          by rw [← hcs_none]⟩, by omega⟩
    have hLoopMove :
        Spec (.seq (.while cond (.act bodyAct)) (moveRevS .srcAux .jiPrefixRev))
          inv
          (fun s s' =>
            sstk s' .jiPrefixRev = origRev ∧
            sstk s' .segWork = origRev.reverse ∧
            sstk s' .srcAux = [] ∧
            (∀ j : StkId, j ≠ .inr .jiPrefixRev → j ≠ .inr .segWork → j ≠ .inr .srcAux → s'.stk j = s.stk j) ∧
            s'.var = { s.var with curSrc := none })
          (fun s => 3 + 5 * origRev.length) := by
      have hm : Spec (moveRevS .srcAux .jiPrefixRev)
          (fun _ => True)
          (fun s s' =>
            sstk s' .srcAux = [] ∧
            sstk s' .jiPrefixRev = (sstk s .srcAux).reverse ++ sstk s .jiPrefixRev ∧
            (∀ j, j ≠ .inr .srcAux → j ≠ .inr .jiPrefixRev → s'.stk j = s.stk j) ∧
            s'.var = { s.var with curSrc := none })
          (fun s => 2 + 3 * (sstk s .srcAux).length) :=
        moveRevS_spec .srcAux .jiPrefixRev (by decide)
      refine Spec.weaken
        (Spec.seq hLoop hm (fun _ _ _ _ => trivial)
          (totalTime := fun _ => 3 + 5 * origRev.length)
          (fun s s₁ ⟨hsplit₀, _, _⟩ ⟨hrev₁, _, _, _, _, _⟩ => by
            have haux_len : (sstk s₁ .srcAux).length = origRev.length := by
              rw [← List.length_reverse, hrev₁]
            have hji_len : (sstk s .jiPrefixRev).length + (if s.var.curSrc.isSome then 1 else 0) ≤ origRev.length := by
              have hlen_sp := congrArg List.length hsplit₀
              simp only [List.length_append] at hlen_sp
              cases hc : s.var.curSrc with
              | none => simp [hc] at hlen_sp ⊢; omega
              | some _ => simp [hc] at hlen_sp ⊢; omega
            dsimp only [μ]
            rw [haux_len]
            omega))
        (fun _ hs => hs)
        (fun s s₂ _ ⟨s₁, ⟨hrev₁, hsw₁, hji₁, _, hother₁, hvar₁⟩, ⟨haux₂, hji₂, hother₂, hvar₂⟩⟩ => by
          refine ⟨?_, ?_, haux₂, fun j hj1 hj2 hj3 => (hother₂ j hj3 hj1).trans (hother₁ j hj1 hj2 hj3), ?_⟩
          · rw [hji₂, hrev₁, hji₁, List.append_nil]
          · have hsw_eq : sstk s₂ .segWork = sstk s₁ .segWork := hother₂ (.inr .segWork) (by decide) (by decide)
            rw [hsw_eq, hsw₁, ← List.reverse_reverse (sstk s₁ .srcAux), hrev₁]
          · rw [hvar₂, hvar₁])
        (fun _ _ => le_rfl)
    have hPop : Spec (.act (popS .jiPrefixRev fun r x => { r with curSrc := x }))
        (fun s => sstk s .jiPrefixRev = origRev ∧ sstk s .srcAux = [] ∧ sstk s .segWork = [])
        (fun s s₁ => s₁ = (popS .jiPrefixRev fun r x => { r with curSrc := x }).eval s ∧
          sstk s .jiPrefixRev = origRev ∧ sstk s .srcAux = [] ∧ sstk s .segWork = [])
        (fun _ => 1) :=
      Spec.weaken (Spec.act (K := StkId) (Γ := StkAlpha) _) (fun _ _ => trivial)
        (fun _ _ hs heq => ⟨heq, hs⟩) (fun _ _ => le_rfl)
    refine Spec.weaken
      (Spec.seq hPop hLoopMove
        (fun s s₁ _ ⟨hs₁, horig, haux₀, hsw₀⟩ => by
          subst hs₁
          have haux₁ : sstk ((popS .jiPrefixRev fun r x => { r with curSrc := x }).eval s) .srcAux = [] := by
            dsimp [sstk, Act.eval, popS]; rw [Function.update_of_ne (by decide)]; exact haux₀
          have hsw₁ : sstk ((popS .jiPrefixRev fun r x => { r with curSrc := x }).eval s) .segWork = [] := by
            dsimp [sstk, Act.eval, popS]; rw [Function.update_of_ne (by decide)]; exact hsw₀
          refine ⟨?_, ?_, ?_⟩
          · rw [haux₁, List.reverse_nil, List.nil_append]
            dsimp only [sstk] at horig
            dsimp [sstk, Act.eval, popS]; rw [Function.update_self, horig, head?_toList_append_tail]
          · rw [hsw₁, haux₁]
          · intro hnone
            dsimp only [sstk] at horig
            dsimp [Act.eval, popS] at hnone
            rw [horig] at hnone
            dsimp [sstk, Act.eval, popS]; rw [Function.update_self, horig]
            cases origRev with
            | nil => rfl
            | cons _ _ => simp at hnone)
        (totalTime := fun _ => 4 + 5 * origRev.length)
        (fun _ _ _ _ => by omega))
      (fun _ hs => hs)
      (fun s s₂ ⟨horig, _, _⟩ ⟨s₁, ⟨hs₁, _⟩, ⟨hji₂, hsw₂, haux₂, hother₂, hvar₂⟩⟩ => by
        subst hs₁
        refine ⟨?_, ?_, haux₂, fun j hj1 hj2 hj3 => ?_, ?_⟩
        · rw [hji₂, horig]
        · rw [hsw₂, horig]
        · exact (hother₂ j hj1 hj2 hj3).trans (by dsimp [Act.eval, popS]; rw [Function.update_of_ne hj1])
        · rw [hvar₂]; rfl)
      (fun _ _ => le_rfl)
  exact ⟨fun m emb next hcomp s hs => (hFor (sstk s .jiPrefixRev)).run m emb next hcomp s ⟨rfl, hs⟩⟩

noncomputable def checkLangMulJIProg_spec :
    Spec checkLangMulJIProg
      (fun s => bstk s .word = [] ∧ bstk s .maskCtr = [] ∧
        bstk s .maskBits = [] ∧ bstk s .maskBits1 = [] ∧
        bstk s .maskBits2 = [] ∧ bstk s .idx1 = [] ∧
        bstk s .idx2 = [] ∧ bstk s .w1 = [] ∧ bstk s .w2 = [] ∧
        bstk s .boolAux1 = [] ∧ bstk s .boolAux2 = [] ∧
        sstk s .srcAux = [] ∧ sstk s .segWork = [] ∧
        sstk s .jiPrefixRev = [])
      (fun s s' =>
        s'.var.flagJI = checkLangMulJI (sstk s .seg) ∧
        s'.var.flagLoopMain = s.var.flagLoopMain ∧
        s'.var.flagFinal = s.var.flagFinal ∧
        sstk s' .seg = [] ∧
        sstk s' .jiPrefixRev = [] ∧
        sstk s' .segWork = [] ∧
        sstk s' .srcAux = [] ∧
        (∀ k : BoolStk, k ≠ .inp → k ≠ .out → bstk s' k = []) ∧
        bstk s' .inp = bstk s .inp ∧
        bstk s' .out = bstk s .out ∧
        sstk s' .src = sstk s .src)
      (fun s => 1024 * ((sstk s .seg).length + 1) ^ 5) := by
  have hFor (seg₀ : List Src8) (binp₀ bout₀ : List Bool) (ssrc₀ : List Src8) (flm₀ ff₀ : Bool) :
      Spec checkLangMulJIProg
        (fun s =>
          sstk s .seg = seg₀ ∧
          bstk s .inp = binp₀ ∧
          bstk s .out = bout₀ ∧
          sstk s .src = ssrc₀ ∧
          s.var.flagLoopMain = flm₀ ∧
          s.var.flagFinal = ff₀ ∧
          bstk s .word = [] ∧ bstk s .maskCtr = [] ∧
          bstk s .maskBits = [] ∧ bstk s .maskBits1 = [] ∧
          bstk s .maskBits2 = [] ∧ bstk s .idx1 = [] ∧
          bstk s .idx2 = [] ∧ bstk s .w1 = [] ∧ bstk s .w2 = [] ∧
          bstk s .boolAux1 = [] ∧ bstk s .boolAux2 = [] ∧
          sstk s .srcAux = [] ∧ sstk s .segWork = [] ∧
          sstk s .jiPrefixRev = [])
        (fun s s' =>
          s'.var.flagJI = checkLangMulJI (sstk s .seg) ∧
          s'.var.flagLoopMain = s.var.flagLoopMain ∧
          s'.var.flagFinal = s.var.flagFinal ∧
          sstk s' .seg = [] ∧
          sstk s' .jiPrefixRev = [] ∧
          sstk s' .segWork = [] ∧
          sstk s' .srcAux = [] ∧
          (∀ k : BoolStk, k ≠ .inp → k ≠ .out → bstk s' k = []) ∧
          bstk s' .inp = bstk s .inp ∧
          bstk s' .out = bstk s .out ∧
          sstk s' .src = sstk s .src)
        (fun _ => 1024 * (seg₀.length + 1) ^ 5) := by
    let N := seg₀.length
    have hpow1 : 1 ≤ (N + 1) ^ 4 := Nat.one_le_pow _ _ (by omega)
    have hpowN : N + 1 ≤ (N + 1) ^ 4 := Nat.le_self_pow (by decide) _
    let pred : ℕ → Bool := fun i => checkTaggedJ (seg₀.take i) && checkTaggedI (seg₀.drop i)
    let invJI : EpState → Prop := fun s =>
      (sstk s .jiPrefixRev).reverse ++ sstk s .seg = seg₀ ∧
      sstk s .srcAux = [] ∧ sstk s .segWork = [] ∧
      taggedPre s ∧
      s.var.flagLoopMain = flm₀ ∧
      s.var.flagFinal = ff₀ ∧
      sstk s .src = ssrc₀ ∧
      bstk s .inp = binp₀ ∧
      bstk s .out = bout₀ ∧
      (if s.var.flagLoopJI then
        s.var.flagJI = false ∧
        (List.range (sstk s .jiPrefixRev).length).any pred = false
      else
        s.var.flagJI = checkLangMulJI seg₀)
    let bodyJI : EpProg :=
      .seq copyPrefixFromRevProg
        (.seq checkTaggedJProg
          (.seq (.ite (fun r => r.flagJ)
                  (.seq (copyS .seg .segWork .srcAux)
                    (.seq checkTaggedIProg
                      (.act (.load fun r => { r with flagJI := r.flagI }))))
                  (.act .nop))
            (.ite (fun r => r.flagJI)
              (.act (.load fun r => { r with flagLoopJI := false }))
              (.seq (.act (popS .seg fun r x => { r with curSrc := x }))
                (.ite (fun r => r.curSrc.isSome)
                  (.act (pushS .jiPrefixRev fun r => r.curSrc.getD .b0))
                  (.act (.load fun r => { r with flagLoopJI := false })))))))
    let bodyPost : EpState → EpState → Prop := fun _ s' => invJI s'
    let μJI : EpState → ℕ := fun s => (sstk s .seg).length + if s.var.flagLoopJI then 1 else 0
    let bodyB : ℕ := 550 * (N + 1) ^ 4
    let stepPost : EpState → EpState → Prop := fun s s' =>
      invJI s' ∧ μJI s' < μJI s
    have hBodyJI :
        Spec bodyJI
          (fun s => invJI s ∧ s.var.flagLoopJI = true)
          stepPost
          (fun _ => bodyB) := by
      let mid3Pre : EpState → Prop := fun s =>
        (sstk s .jiPrefixRev).reverse ++ sstk s .seg = seg₀ ∧
        sstk s .srcAux = [] ∧ sstk s .segWork = [] ∧
        taggedPre s ∧
        s.var.flagLoopMain = flm₀ ∧
        s.var.flagFinal = ff₀ ∧
        sstk s .src = ssrc₀ ∧
        bstk s .inp = binp₀ ∧
        bstk s .out = bout₀ ∧
        s.var.flagLoopJI = true ∧
        s.var.flagJI = pred (sstk s .jiPrefixRev).length ∧
        (List.range (sstk s .jiPrefixRev).length).any pred = false
      have hTail :
          Spec (.ite (fun r => r.flagJI)
              (.act (.load fun r => { r with flagLoopJI := false }))
              (.seq (.act (popS .seg fun r x => { r with curSrc := x }))
                (.ite (fun r => r.curSrc.isSome)
                  (.act (pushS .jiPrefixRev fun r => r.curSrc.getD .b0))
                  (.act (.load fun r => { r with flagLoopJI := false })))))
            mid3Pre
            (fun s s' => invJI s' ∧ μJI s' < μJI s)
            (fun _ => 6) := by
        let falseTailPre : EpState → Prop := fun s => mid3Pre s ∧ s.var.flagJI = false
        have hPopTail :
            Spec (.seq (.act (popS .seg fun r x => { r with curSrc := x }))
                (.ite (fun r => r.curSrc.isSome)
                  (.act (pushS .jiPrefixRev fun r => r.curSrc.getD .b0))
                  (.act (.load fun r => { r with flagLoopJI := false }))))
              falseTailPre
              (fun s s' => invJI s' ∧ μJI s' < μJI s)
              (fun _ => 4) := by
          let afterPopPre : EpState → Prop := fun s =>
            ∃ segPrev : List Src8,
              (sstk s .jiPrefixRev).reverse ++ segPrev = seg₀ ∧
              s.var.curSrc = segPrev.head? ∧
              sstk s .seg = segPrev.tail ∧
              sstk s .srcAux = [] ∧ sstk s .segWork = [] ∧
              taggedPre s ∧
              s.var.flagLoopMain = flm₀ ∧
              s.var.flagFinal = ff₀ ∧
              sstk s .src = ssrc₀ ∧
              bstk s .inp = binp₀ ∧
              bstk s .out = bout₀ ∧
              s.var.flagLoopJI = true ∧
              s.var.flagJI = false ∧
              (List.range ((sstk s .jiPrefixRev).length + 1)).any pred = false
          have hItePush :
              Spec (.ite (fun r => r.curSrc.isSome)
                  (.act (pushS .jiPrefixRev fun r => r.curSrc.getD .b0))
                  (.act (.load fun r => { r with flagLoopJI := false })))
                afterPopPre
                (fun s s' => invJI s' ∧
                  (sstk s' .seg).length + (if s'.var.flagLoopJI then 1 else 0) <
                    (sstk s .seg).length + (if s.var.curSrc.isSome then 1 else 0) + (if s.var.flagLoopJI then 1 else 0))
                (fun _ => 2) := by
            refine Spec.iteBounds
              (pre := afterPopPre)
              (Spec.weaken (Spec.act (K := StkId) (Γ := StkAlpha) _)
                (fun _ _ => trivial)
                (fun s s' ⟨⟨segPrev, hsplitP, hcurP, hsegP, hauxP, hswP, hpreP, hflmP, hffP, hsrcP, hinpP, houtP, hfljiP, hfjiP, hanyP⟩, hsome⟩ heq => by
                  subst heq
                  cases segPrev with
                  | nil => simp [hcurP] at hsome
                  | cons x xs =>
                    have hcur_x : s.var.curSrc = some x := hcurP
                    have hseg_xs : sstk s .seg = xs := hsegP
                    have hinv' : invJI ((pushS .jiPrefixRev fun r => r.curSrc.getD .b0).eval s) := by
                      refine ⟨?_, ?_, ?_, ?_, hflmP, hffP, ?_, ?_, ?_, ?_⟩
                      · dsimp [sstk, Act.eval, pushS]; rw [Function.update_self, Function.update_of_ne (by decide), hcur_x, Option.getD_some, List.reverse_cons, List.append_assoc, List.singleton_append]
                        simpa [hseg_xs] using hsplitP
                      · dsimp [sstk, Act.eval, pushS]; rw [Function.update_of_ne (by decide)]; exact hauxP
                      · dsimp [sstk, Act.eval, pushS]; rw [Function.update_of_ne (by decide)]; exact hswP
                      · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                        all_goals
                          first
                          | (dsimp [bstk, Act.eval, pushS]; rw [Function.update_of_ne (by decide)]; exact hpreP.1)
                          | (dsimp [bstk, Act.eval, pushS]; rw [Function.update_of_ne (by decide)]; exact hpreP.2.1)
                          | (dsimp [bstk, Act.eval, pushS]; rw [Function.update_of_ne (by decide)]; exact hpreP.2.2.1)
                          | (dsimp [bstk, Act.eval, pushS]; rw [Function.update_of_ne (by decide)]; exact hpreP.2.2.2.1)
                          | (dsimp [bstk, Act.eval, pushS]; rw [Function.update_of_ne (by decide)]; exact hpreP.2.2.2.2.1)
                          | (dsimp [bstk, Act.eval, pushS]; rw [Function.update_of_ne (by decide)]; exact hpreP.2.2.2.2.2.1)
                          | (dsimp [bstk, Act.eval, pushS]; rw [Function.update_of_ne (by decide)]; exact hpreP.2.2.2.2.2.2.1)
                          | (dsimp [bstk, Act.eval, pushS]; rw [Function.update_of_ne (by decide)]; exact hpreP.2.2.2.2.2.2.2.1)
                          | (dsimp [bstk, Act.eval, pushS]; rw [Function.update_of_ne (by decide)]; exact hpreP.2.2.2.2.2.2.2.2.1)
                          | (dsimp [bstk, Act.eval, pushS]; rw [Function.update_of_ne (by decide)]; exact hpreP.2.2.2.2.2.2.2.2.2.1)
                          | (dsimp [bstk, Act.eval, pushS]; rw [Function.update_of_ne (by decide)]; exact hpreP.2.2.2.2.2.2.2.2.2.2.1)
                          | (dsimp [sstk, Act.eval, pushS]; rw [Function.update_of_ne (by decide)]; exact hpreP.2.2.2.2.2.2.2.2.2.2.2)
                      · dsimp [sstk, Act.eval, pushS]; rw [Function.update_of_ne (by decide)]; exact hsrcP
                      · dsimp [bstk, Act.eval, pushS]; rw [Function.update_of_ne (by decide)]; exact hinpP
                      · dsimp [bstk, Act.eval, pushS]; rw [Function.update_of_ne (by decide)]; exact houtP
                      · dsimp [Act.eval, pushS]
                        simp only [hfljiP, ↓reduceIte]
                        refine ⟨hfjiP, ?_⟩
                        dsimp [sstk]; rw [Function.update_self, List.length_cons]
                        exact hanyP
                    refine ⟨hinv', ?_⟩
                    dsimp [sstk, Act.eval, pushS]
                    rw [Function.update_of_ne (by decide)]
                    simp [hfljiP, hsome])
                (fun _ _ => le_rfl))
              (Spec.weaken (Spec.act (K := StkId) (Γ := StkAlpha) _)
                (fun _ _ => trivial)
                (fun s s' ⟨⟨segPrev, hsplitP, hcurP, hsegP, hauxP, hswP, hpreP, hflmP, hffP, hsrcP, hinpP, houtP, hfljiP, hfjiP, hanyP⟩, hnone⟩ heq => by
                  subst heq
                  cases segPrev with
                  | cons _ _ => simp [hcurP] at hnone
                  | nil =>
                    have hseg_nil : sstk s .seg = [] := hsegP
                    have hk_eq : (sstk s .jiPrefixRev).length = seg₀.length := by
                      have := congrArg List.length hsplitP
                      simp at this; exact this
                    have hchk_f : checkLangMulJI seg₀ = false := by
                      change (List.range (seg₀.length + 1)).any pred = false
                      rw [← hk_eq]; exact hanyP
                    refine ⟨⟨by change (sstk s .jiPrefixRev).reverse ++ sstk s .seg = seg₀; simpa [hseg_nil] using hsplitP,
                      hauxP, hswP, hpreP, hflmP, hffP, hsrcP, hinpP, houtP, ?_⟩, ?_⟩
                    · simp [Act.eval, hfjiP, hchk_f]
                    · dsimp [sstk, Act.eval]; simp [hfljiP, hseg_nil])
                (fun _ _ => le_rfl))
              _ (fun _ => 2)
              (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
              (fun _ _ _ => by omega) (fun _ _ _ => by omega)
          have hPopS : Spec (.act (popS .seg fun r x => { r with curSrc := x }))
              falseTailPre
              (fun s s₁ => s₁ = (popS .seg fun r x => { r with curSrc := x }).eval s ∧ falseTailPre s)
              (fun _ => 1) :=
            Spec.weaken (Spec.act (K := StkId) (Γ := StkAlpha) _) (fun _ _ => trivial)
              (fun _ _ hs heq => ⟨heq, hs⟩) (fun _ _ => le_rfl)
          refine Spec.weaken
            (Spec.seq hPopS hItePush
              (fun s s₁ _ ⟨hs₁, ⟨hsplit, haux, hsw, hpre, hflm, hff, hsrc, hinp, hout, hflji, hfjipred, hany⟩, hfji⟩ => by
                subst hs₁
                have hany1 : (List.range ((sstk s .jiPrefixRev).length + 1)).any pred = false := by
                  rw [any_range_succ_eq, hany, ← hfjipred, hfji]; rfl
                refine ⟨sstk s .seg, ?_, rfl, ?_, ?_, ?_, ?_, hflm, hff, ?_, ?_, ?_, hflji, hfji, ?_⟩
                · dsimp [sstk, Act.eval, popS]; rw [Function.update_of_ne (by decide)]; exact hsplit
                · dsimp [sstk, Act.eval, popS]; rw [Function.update_self]
                · dsimp [sstk, Act.eval, popS]; rw [Function.update_of_ne (by decide)]; exact haux
                · dsimp [sstk, Act.eval, popS]; rw [Function.update_of_ne (by decide)]; exact hsw
                · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                  all_goals
                    first
                    | (dsimp [bstk, Act.eval, popS]; rw [Function.update_of_ne (by decide)]; exact hpre.1)
                    | (dsimp [bstk, Act.eval, popS]; rw [Function.update_of_ne (by decide)]; exact hpre.2.1)
                    | (dsimp [bstk, Act.eval, popS]; rw [Function.update_of_ne (by decide)]; exact hpre.2.2.1)
                    | (dsimp [bstk, Act.eval, popS]; rw [Function.update_of_ne (by decide)]; exact hpre.2.2.2.1)
                    | (dsimp [bstk, Act.eval, popS]; rw [Function.update_of_ne (by decide)]; exact hpre.2.2.2.2.1)
                    | (dsimp [bstk, Act.eval, popS]; rw [Function.update_of_ne (by decide)]; exact hpre.2.2.2.2.2.1)
                    | (dsimp [bstk, Act.eval, popS]; rw [Function.update_of_ne (by decide)]; exact hpre.2.2.2.2.2.2.1)
                    | (dsimp [bstk, Act.eval, popS]; rw [Function.update_of_ne (by decide)]; exact hpre.2.2.2.2.2.2.2.1)
                    | (dsimp [bstk, Act.eval, popS]; rw [Function.update_of_ne (by decide)]; exact hpre.2.2.2.2.2.2.2.2.1)
                    | (dsimp [bstk, Act.eval, popS]; rw [Function.update_of_ne (by decide)]; exact hpre.2.2.2.2.2.2.2.2.2.1)
                    | (dsimp [bstk, Act.eval, popS]; rw [Function.update_of_ne (by decide)]; exact hpre.2.2.2.2.2.2.2.2.2.2.1)
                    | (dsimp [sstk, Act.eval, popS]; rw [Function.update_of_ne (by decide)]; exact hpre.2.2.2.2.2.2.2.2.2.2.2)
                · dsimp [sstk, Act.eval, popS]; rw [Function.update_of_ne (by decide)]; exact hsrc
                · dsimp [bstk, Act.eval, popS]; rw [Function.update_of_ne (by decide)]; exact hinp
                · dsimp [bstk, Act.eval, popS]; rw [Function.update_of_ne (by decide)]; exact hout
                · dsimp [sstk, Act.eval, popS]; rw [Function.update_of_ne (by decide)]; exact hany1)
              (totalTime := fun _ => 4)
              (fun _ _ _ _ => by omega))
            (fun _ hs => hs)
            (fun s s₂ hs ⟨s₁, ⟨hs₁, _⟩, ⟨hinv₂, hμ₂⟩⟩ => by
              subst hs₁
              refine ⟨hinv₂, ?_⟩
              dsimp only [μJI]
              dsimp [sstk, Act.eval, popS] at hμ₂ ⊢
              rw [Function.update_self] at hμ₂
              have hfl : s.var.flagLoopJI = true := hs.1.2.2.2.2.2.2.2.2.2.1
              cases hsw_s : sstk s .seg with
              | nil =>
                dsimp only [sstk] at hsw_s
                simp [hsw_s, hfl] at hμ₂ ⊢
                exact hμ₂
              | cons _ _ =>
                dsimp only [sstk] at hsw_s
                simp [hsw_s, hfl] at hμ₂ ⊢
                omega)
            (fun _ _ => le_rfl)
        refine Spec.iteBounds
          (pre := mid3Pre)
          (Spec.weaken (Spec.act (K := StkId) (Γ := StkAlpha) _)
            (fun _ _ => trivial)
            (fun s s' ⟨⟨hsplit, haux, hsw, hpre, hflm, hff, hsrc, hinp, hout, hflji, hfjipred, _⟩, hji⟩ heq => by
              subst heq
              have hk_le : (sstk s .jiPrefixRev).length ≤ N := by
                have := congrArg List.length hsplit
                simp only [List.length_append, List.length_reverse] at this
                dsimp only [N]; omega
              have hpred_t : pred (sstk s .jiPrefixRev).length = true := by rw [← hfjipred, hji]
              have hchk_t : checkLangMulJI seg₀ = true := by
                change (List.range (seg₀.length + 1)).any pred = true
                exact List.any_eq_true.mpr ⟨_, List.mem_range.mpr (by dsimp only [N] at hk_le; omega), hpred_t⟩
              refine ⟨⟨hsplit, haux, hsw, hpre, hflm, hff, hsrc, hinp, hout, ?_⟩, ?_⟩
              · simp [Act.eval, hji, hchk_t]
              · simp [μJI, Act.eval, hflji])
            (fun _ _ => le_rfl))
          hPopTail
          _ (fun _ => 6)
          (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
          (fun _ _ _ => by omega) (fun _ _ _ => by omega)
      -- Step 3: ite flagJ (copyS ;; checkTaggedI ;; load flagJI := flagI) nop
      let step3Pre : EpState → Prop := fun s =>
        (sstk s .jiPrefixRev).reverse ++ sstk s .seg = seg₀ ∧
        sstk s .srcAux = [] ∧ sstk s .segWork = [] ∧
        taggedPre s ∧
        s.var.flagLoopMain = flm₀ ∧
        s.var.flagFinal = ff₀ ∧
        sstk s .src = ssrc₀ ∧
        bstk s .inp = binp₀ ∧
        bstk s .out = bout₀ ∧
        s.var.flagLoopJI = true ∧
        s.var.flagJI = false ∧
        s.var.flagJ = checkTaggedJ (seg₀.take (sstk s .jiPrefixRev).length) ∧
        (List.range (sstk s .jiPrefixRev).length).any pred = false
      have hStep3 :
          Spec (.ite (fun r => r.flagJ)
              (.seq (copyS .seg .segWork .srcAux)
                (.seq checkTaggedIProg
                  (.act (.load fun r => { r with flagJI := r.flagI }))))
              (.act .nop))
            step3Pre
            (fun s s' => mid3Pre s' ∧ sstk s' .seg = sstk s .seg)
            (fun _ => 264 * (N + 1) ^ 4) := by
        let thenJPre : EpState → Prop := fun s => step3Pre s ∧ s.var.flagJ = true
        let checkLoadPre : EpState → Prop := fun s =>
          taggedPre s ∧ (sstk s .segWork).length ≤ N ∧ s.var.flagLoopJI = true ∧
          s.var.flagLoopMain = flm₀ ∧ s.var.flagFinal = ff₀ ∧
          checkTaggedJ (seg₀.take (sstk s .jiPrefixRev).length) = true ∧
          sstk s .src = ssrc₀ ∧ bstk s .inp = binp₀ ∧ bstk s .out = bout₀ ∧
          (sstk s .jiPrefixRev).reverse ++ sstk s .seg = seg₀ ∧
          sstk s .srcAux = [] ∧ sstk s .segWork = seg₀.drop (sstk s .jiPrefixRev).length ∧
          (List.range (sstk s .jiPrefixRev).length).any pred = false
        have hCheckLoad :
            Spec (.seq checkTaggedIProg (.act (.load fun r => { r with flagJI := r.flagI })))
              checkLoadPre
              (fun s s' => mid3Pre s' ∧ sstk s' .seg = sstk s .seg)
              (fun _ => 257 * (N + 1) ^ 4) := by
          have hi : Spec checkTaggedIProg
              checkLoadPre
              (fun s s₁ =>
                checkLoadPre s ∧
                s₁.var.flagI = checkTaggedI (sstk s .segWork) ∧
                s₁.var.flagLoopMain = s.var.flagLoopMain ∧
                s₁.var.flagFinal = s.var.flagFinal ∧
                s₁.var.flagLoopJI = s.var.flagLoopJI ∧
                s₁.var.flagJI = s.var.flagJI ∧
                s₁.var.flagJ = s.var.flagJ ∧
                s₁.var.flagEnd = s.var.flagEnd ∧
                s₁.var.flagHMap = s.var.flagHMap ∧
                taggedFrame s s₁)
              (fun s => 256 * ((sstk s .segWork).length + 1) ^ 4) :=
            Spec.weaken checkTaggedIProg_spec_full
              (fun _ hs => hs.1) (fun _ _ hs hpost => ⟨hs, hpost⟩) (fun _ _ => le_rfl)
          refine Spec.weaken
            (Spec.seq hi (Spec.act (K := StkId) (Γ := StkAlpha) _)
              (fun _ _ _ _ => trivial)
              (totalTime := fun _ => 257 * (N + 1) ^ 4)
              (fun s _ ⟨_, hlen, _⟩ _ => by
                have hpow : ((sstk s .segWork).length + 1) ^ 4 ≤ (N + 1) ^ 4 :=
                  Nat.pow_le_pow_left (by omega) 4
                omega))
            (fun _ hs => hs)
            (fun s s₂ _ ⟨s₁, ⟨⟨_, _, hflji, hflm, hff, hjt, hsrc, hinp, hout, hsplit, haux, hdrop, hany⟩,
                hfi₁, hflm₁, hff₁, hflji₁, _, _, _, _, ⟨hsw₁, hbools₁, hinp₁, hout₁, hsrcs₁⟩⟩, hs₂⟩ => by
              subst hs₂
              have hji₁ : sstk s₁ .jiPrefixRev = sstk s .jiPrefixRev := hsrcs₁ .jiPrefixRev (by decide)
              have hseg₁ : sstk s₁ .seg = sstk s .seg := hsrcs₁ .seg (by decide)
              have haux₁ : sstk s₁ .srcAux = sstk s .srcAux := hsrcs₁ .srcAux (by decide)
              have hsrc₁ : sstk s₁ .src = sstk s .src := hsrcs₁ .src (by decide)
              have hpre₁ : taggedPre s₁ := by
                refine ⟨hbools₁ _ (by decide) (by decide), hbools₁ _ (by decide) (by decide),
                  hbools₁ _ (by decide) (by decide), hbools₁ _ (by decide) (by decide),
                  hbools₁ _ (by decide) (by decide), hbools₁ _ (by decide) (by decide),
                  hbools₁ _ (by decide) (by decide), hbools₁ _ (by decide) (by decide),
                  hbools₁ _ (by decide) (by decide), hbools₁ _ (by decide) (by decide),
                  hbools₁ _ (by decide) (by decide), by rw [haux₁, haux]⟩
              have hpred_eq : pred (sstk s .jiPrefixRev).length = checkTaggedI (sstk s .segWork) := by
                dsimp only [pred]
                rw [hjt, Bool.true_and, hdrop]
              refine ⟨⟨by change (sstk s₁ .jiPrefixRev).reverse ++ sstk s₁ .seg = seg₀; rw [hji₁, hseg₁]; exact hsplit,
                by change sstk s₁ .srcAux = []; rw [haux₁, haux],
                hsw₁, hpre₁, hflm₁.trans hflm, hff₁.trans hff,
                by change sstk s₁ .src = ssrc₀; rw [hsrc₁, hsrc],
                hinp₁.trans hinp, hout₁.trans hout, hflji₁.trans hflji,
                by change s₁.var.flagI = pred (sstk s₁ .jiPrefixRev).length; rw [hji₁, hfi₁, hpred_eq],
                by change (List.range (sstk s₁ .jiPrefixRev).length).any pred = false; rw [hji₁]; exact hany⟩,
                by change sstk s₁ .seg = sstk s .seg; exact hseg₁⟩)
            (fun _ _ => le_rfl)
        have hCopyS :
            Spec (copyS .seg .segWork .srcAux)
              thenJPre
              (fun s s₁ =>
                thenJPre s ∧
                sstk s₁ .seg = sstk s .seg ∧
                sstk s₁ .segWork = sstk s .seg ++ sstk s .segWork ∧
                sstk s₁ .srcAux = [] ∧
                (∀ j, j ≠ .inr .seg → j ≠ .inr .segWork → j ≠ .inr .srcAux → s₁.stk j = s.stk j) ∧
                s₁.var = { s.var with curSrc := none })
              (fun s => 4 + 6 * (sstk s .seg).length) :=
          Spec.weaken (copyS_spec .seg .segWork .srcAux (by decide) (by decide) (by decide))
            (fun _ ⟨⟨_, haux, _⟩, _⟩ => haux)
            (fun _ _ hs hpost => ⟨hs, hpost⟩)
            (fun _ _ => le_rfl)
        have hCopyCheckLoad :
            Spec (.seq (copyS .seg .segWork .srcAux)
                (.seq checkTaggedIProg (.act (.load fun r => { r with flagJI := r.flagI }))))
              thenJPre
              (fun s s' => mid3Pre s' ∧ sstk s' .seg = sstk s .seg)
              (fun _ => 263 * (N + 1) ^ 4) := by
          refine Spec.weaken
            (Spec.seq hCopyS hCheckLoad
              (fun s s₁ _ ⟨⟨⟨hsplit, _, hsw, hpre, hflm, hff, hsrc, hinp, hout, hflji, _, hfj_eq, hany⟩, hfj⟩,
                  hseg₁, hsw₁, haux₁, hother₁, hvar₁⟩ => by
                have hji₁ : sstk s₁ .jiPrefixRev = sstk s .jiPrefixRev :=
                  hother₁ (.inr .jiPrefixRev) (by decide) (by decide) (by decide)
                have hsrc₁ : sstk s₁ .src = sstk s .src :=
                  hother₁ (.inr .src) (by decide) (by decide) (by decide)
                have hinp₁ : bstk s₁ .inp = bstk s .inp :=
                  hother₁ (.inl .inp) (by decide) (by decide) (by decide)
                have hout₁ : bstk s₁ .out = bstk s .out :=
                  hother₁ (.inl .out) (by decide) (by decide) (by decide)
                have hlen_seg : (sstk s .seg).length ≤ N := by
                  have h := congrArg List.length hsplit
                  simp only [List.length_append, List.length_reverse] at h
                  dsimp only [N]; omega
                have hdrop0 : seg₀.drop (sstk s .jiPrefixRev).length = sstk s .seg := by
                  have hl : (sstk s .jiPrefixRev).length = (sstk s .jiPrefixRev).reverse.length :=
                    List.length_reverse.symm
                  rw [← hsplit, hl]
                  exact List.drop_left
                refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, haux₁⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, haux₁, ?_, ?_⟩
                · change s₁.stk (.inl .word) = []; rw [hother₁ (.inl .word) (by decide) (by decide) (by decide)]; exact hpre.1
                · change s₁.stk (.inl .maskCtr) = []; rw [hother₁ (.inl .maskCtr) (by decide) (by decide) (by decide)]; exact hpre.2.1
                · change s₁.stk (.inl .maskBits) = []; rw [hother₁ (.inl .maskBits) (by decide) (by decide) (by decide)]; exact hpre.2.2.1
                · change s₁.stk (.inl .maskBits1) = []; rw [hother₁ (.inl .maskBits1) (by decide) (by decide) (by decide)]; exact hpre.2.2.2.1
                · change s₁.stk (.inl .maskBits2) = []; rw [hother₁ (.inl .maskBits2) (by decide) (by decide) (by decide)]; exact hpre.2.2.2.2.1
                · change s₁.stk (.inl .idx1) = []; rw [hother₁ (.inl .idx1) (by decide) (by decide) (by decide)]; exact hpre.2.2.2.2.2.1
                · change s₁.stk (.inl .idx2) = []; rw [hother₁ (.inl .idx2) (by decide) (by decide) (by decide)]; exact hpre.2.2.2.2.2.2.1
                · change s₁.stk (.inl .w1) = []; rw [hother₁ (.inl .w1) (by decide) (by decide) (by decide)]; exact hpre.2.2.2.2.2.2.2.1
                · change s₁.stk (.inl .w2) = []; rw [hother₁ (.inl .w2) (by decide) (by decide) (by decide)]; exact hpre.2.2.2.2.2.2.2.2.1
                · change s₁.stk (.inl .boolAux1) = []; rw [hother₁ (.inl .boolAux1) (by decide) (by decide) (by decide)]; exact hpre.2.2.2.2.2.2.2.2.2.1
                · change s₁.stk (.inl .boolAux2) = []; rw [hother₁ (.inl .boolAux2) (by decide) (by decide) (by decide)]; exact hpre.2.2.2.2.2.2.2.2.2.2.1
                · rw [hsw₁, hsw, List.append_nil]; exact hlen_seg
                · rw [hvar₁]; exact hflji
                · rw [hvar₁]; exact hflm
                · rw [hvar₁]; exact hff
                · rw [hji₁, ← hfj_eq, hfj]
                · rw [hsrc₁, hsrc]
                · rw [hinp₁, hinp]
                · rw [hout₁, hout]
                · rw [hji₁, hseg₁]; exact hsplit
                · rw [hsw₁, hsw, List.append_nil, hji₁, hdrop0]
                · rw [hji₁]; exact hany)
              (totalTime := fun _ => 263 * (N + 1) ^ 4)
              (fun s _ ⟨⟨hsplit, _⟩, _⟩ _ => by
                have hlen_seg : (sstk s .seg).length ≤ N := by
                  have h := congrArg List.length hsplit
                  simp only [List.length_append, List.length_reverse] at h
                  dsimp only [N]; omega
                omega))
            (fun _ hs => hs)
            (fun _ _ _ ⟨_, ⟨_, hseg₁, _⟩, hs₂⟩ => ⟨hs₂.1, hs₂.2.trans hseg₁⟩)
            (fun _ _ => le_rfl)
        refine Spec.iteBounds
          (pre := step3Pre)
          hCopyCheckLoad
          (Spec.weaken (Spec.act .nop)
            (fun _ _ => trivial)
            (fun s s' ⟨⟨hsplit, haux, hsw, hpre, hflm, hff, hsrc, hinp, hout, hflji, hfji, hfj_eq, hany⟩, hfj⟩ heq => by
              rw [heq]
              have hpred_f : pred (sstk s .jiPrefixRev).length = false := by
                dsimp only [pred]
                rw [← hfj_eq, hfj]; rfl
              refine ⟨⟨hsplit, haux, hsw, hpre, hflm, hff, hsrc, hinp, hout, hflji,
                by dsimp [Act.eval]; rw [hfji, hpred_f], hany⟩, rfl⟩)
            (fun _ _ => le_rfl))
          _ (fun _ => 264 * (N + 1) ^ 4)
          (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
          (fun _ _ _ => by omega) (fun _ _ _ => by omega)
      have hStep34 :
          Spec (.seq (.ite (fun r => r.flagJ)
                (.seq (copyS .seg .segWork .srcAux)
                  (.seq checkTaggedIProg
                    (.act (.load fun r => { r with flagJI := r.flagI }))))
                (.act .nop))
              (.ite (fun r => r.flagJI)
                (.act (.load fun r => { r with flagLoopJI := false }))
                (.seq (.act (popS .seg fun r x => { r with curSrc := x }))
                  (.ite (fun r => r.curSrc.isSome)
                    (.act (pushS .jiPrefixRev fun r => r.curSrc.getD .b0))
                    (.act (.load fun r => { r with flagLoopJI := false }))))))
            step3Pre
            stepPost
            (fun _ => 270 * (N + 1) ^ 4) :=
        Spec.weaken
          (Spec.seq hStep3 hTail (fun _ _ _ h => h.1) (totalTime := fun _ => 270 * (N + 1) ^ 4)
            (fun _ _ _ _ => by omega))
          (fun _ hs => hs)
          (fun s s₂ hs ⟨s₁, ⟨hmid₁, hseg₁⟩, ⟨hinv₂, hμ₂⟩⟩ => by
            refine ⟨hinv₂, ?_⟩
            have hμ_eq : μJI s₁ = μJI s := by
              dsimp only [μJI]
              rw [hseg₁, hmid₁.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.1]
            exact lt_of_lt_of_eq hμ₂ hμ_eq)
          (fun _ _ => le_rfl)
      let step2Pre : EpState → Prop := fun s =>
        (sstk s .jiPrefixRev).reverse ++ sstk s .seg = seg₀ ∧
        sstk s .srcAux = [] ∧
        sstk s .segWork = (sstk s .jiPrefixRev).reverse ∧
        taggedPre s ∧
        s.var.flagLoopMain = flm₀ ∧
        s.var.flagFinal = ff₀ ∧
        sstk s .src = ssrc₀ ∧
        bstk s .inp = binp₀ ∧
        bstk s .out = bout₀ ∧
        s.var.flagLoopJI = true ∧
        s.var.flagJI = false ∧
        (List.range (sstk s .jiPrefixRev).length).any pred = false
      have hStep234 :
          Spec (.seq checkTaggedJProg
              (.seq (.ite (fun r => r.flagJ)
                  (.seq (copyS .seg .segWork .srcAux)
                    (.seq checkTaggedIProg
                      (.act (.load fun r => { r with flagJI := r.flagI }))))
                  (.act .nop))
                (.ite (fun r => r.flagJI)
                  (.act (.load fun r => { r with flagLoopJI := false }))
                  (.seq (.act (popS .seg fun r x => { r with curSrc := x }))
                    (.ite (fun r => r.curSrc.isSome)
                      (.act (pushS .jiPrefixRev fun r => r.curSrc.getD .b0))
                      (.act (.load fun r => { r with flagLoopJI := false })))))))
            step2Pre
            stepPost
            (fun _ => 526 * (N + 1) ^ 4) := by
        have hj : Spec checkTaggedJProg step2Pre
            (fun s s₁ =>
              step2Pre s ∧
              s₁.var.flagJ = checkTaggedJ (sstk s .segWork) ∧
              s₁.var.flagLoopMain = s.var.flagLoopMain ∧
              s₁.var.flagFinal = s.var.flagFinal ∧
              s₁.var.flagLoopJI = s.var.flagLoopJI ∧
              s₁.var.flagJI = s.var.flagJI ∧
              s₁.var.flagI = s.var.flagI ∧
              s₁.var.flagEnd = s.var.flagEnd ∧
              s₁.var.flagHMap = s.var.flagHMap ∧
              taggedFrame s s₁)
            (fun s => 256 * ((sstk s .segWork).length + 1) ^ 4) :=
          Spec.weaken checkTaggedJProg_spec_full
            (fun _ hs => hs.2.2.2.1) (fun _ _ hs hpost => ⟨hs, hpost⟩) (fun _ _ => le_rfl)
        refine Spec.weaken
          (Spec.seq hj hStep34
            (fun s s₁ _ ⟨⟨hsplit, _, hsw, _, hflm, hff, hsrc, hinp, hout, hflji, hfji, hany⟩,
                hfj₁, hflm₁, hff₁, hflji₁, hfji₁, _, _, _, ⟨hsw₁, hbools₁, hinp₁, hout₁, hsrcs₁⟩⟩ => by
              have hji₁ : sstk s₁ .jiPrefixRev = sstk s .jiPrefixRev := hsrcs₁ .jiPrefixRev (by decide)
              have hseg₁ : sstk s₁ .seg = sstk s .seg := hsrcs₁ .seg (by decide)
              have haux₁ : sstk s₁ .srcAux = [] := by
                have := hsrcs₁ .srcAux (by decide)
                rw [this]; exact ‹sstk s .srcAux = []›
              have hpre₁ : taggedPre s₁ :=
                ⟨hbools₁ _ (by decide) (by decide), hbools₁ _ (by decide) (by decide),
                 hbools₁ _ (by decide) (by decide), hbools₁ _ (by decide) (by decide),
                 hbools₁ _ (by decide) (by decide), hbools₁ _ (by decide) (by decide),
                 hbools₁ _ (by decide) (by decide), hbools₁ _ (by decide) (by decide),
                 hbools₁ _ (by decide) (by decide), hbools₁ _ (by decide) (by decide),
                 hbools₁ _ (by decide) (by decide), haux₁⟩
              have htake0 : sstk s .segWork = seg₀.take (sstk s .jiPrefixRev).length := by
                have hl : (sstk s .jiPrefixRev).length = (sstk s .jiPrefixRev).reverse.length :=
                  List.length_reverse.symm
                rw [hsw, ← hsplit, hl]
                exact List.take_left.symm
              refine ⟨by rw [hji₁, hseg₁]; exact hsplit, haux₁, hsw₁, hpre₁,
                hflm₁.trans hflm, hff₁.trans hff,
                by rw [hsrcs₁ .src (by decide), hsrc],
                hinp₁.trans hinp, hout₁.trans hout,
                hflji₁.trans hflji, hfji₁.trans hfji,
                by rw [hfj₁, htake0, hji₁],
                by rw [hji₁]; exact hany⟩)
            (totalTime := fun _ => 526 * (N + 1) ^ 4)
            (fun s _ ⟨hsplit, _, hsw, _⟩ _ => by
              have hji_le : (sstk s .jiPrefixRev).length ≤ N := by
                have h := congrArg List.length hsplit
                simp only [List.length_append, List.length_reverse] at h
                dsimp only [N]; omega
              have hsw_le : (sstk s .segWork).length ≤ N := by
                rw [hsw, List.length_reverse]; exact hji_le
              have hpow : ((sstk s .segWork).length + 1) ^ 4 ≤ (N + 1) ^ 4 :=
                Nat.pow_le_pow_left (by omega) 4
              omega))
          (fun _ hs => hs)
          (fun s s₂ _ ⟨s₁, ⟨_, _, _, _, hflji₁, _, _, _, _, ⟨_, _, _, _, hsrcs₁⟩⟩, ⟨hinv₂, hμ₂⟩⟩ => by
            refine ⟨hinv₂, ?_⟩
            have hμ_eq : μJI s₁ = μJI s := by
              dsimp only [μJI]
              rw [hsrcs₁ .seg (by decide), hflji₁]
            exact lt_of_lt_of_eq hμ₂ hμ_eq)
          (fun _ _ => le_rfl)
      have hcp :
          Spec copyPrefixFromRevProg
            (fun s => invJI s ∧ s.var.flagLoopJI = true)
            (fun s s₁ =>
              (invJI s ∧ s.var.flagLoopJI = true) ∧
              sstk s₁ .jiPrefixRev = sstk s .jiPrefixRev ∧
              sstk s₁ .segWork = (sstk s .jiPrefixRev).reverse ∧
              sstk s₁ .srcAux = [] ∧
              (∀ j, j ≠ .inr .jiPrefixRev → j ≠ .inr .segWork → j ≠ .inr .srcAux → s₁.stk j = s.stk j) ∧
              s₁.var = { s.var with curSrc := none })
            (fun s => 4 + 5 * (sstk s .jiPrefixRev).length) :=
        Spec.weaken copyPrefixFromRevProg_spec
          (fun _ ⟨⟨_, haux, hsw, _⟩, _⟩ => ⟨haux, hsw⟩)
          (fun _ _ hs hpost => ⟨hs, hpost⟩)
          (fun _ _ => le_rfl)
      exact Spec.weaken
        (Spec.seq hcp hStep234
          (fun s s₁ _ ⟨⟨⟨hsplit, _, _, hpre, hflm, hff, hsrc, hinp, hout, hif⟩, hflji⟩,
              hji₁, hsw₁, haux₁, hother₁, hvar₁⟩ => by
            simp only [hflji, ↓reduceIte] at hif
            obtain ⟨hfji, hany⟩ := hif
            have hpre₁ : taggedPre s₁ := by
              refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, haux₁⟩
              · change s₁.stk (.inl .word) = []; rw [hother₁ (.inl .word) (by decide) (by decide) (by decide)]; exact hpre.1
              · change s₁.stk (.inl .maskCtr) = []; rw [hother₁ (.inl .maskCtr) (by decide) (by decide) (by decide)]; exact hpre.2.1
              · change s₁.stk (.inl .maskBits) = []; rw [hother₁ (.inl .maskBits) (by decide) (by decide) (by decide)]; exact hpre.2.2.1
              · change s₁.stk (.inl .maskBits1) = []; rw [hother₁ (.inl .maskBits1) (by decide) (by decide) (by decide)]; exact hpre.2.2.2.1
              · change s₁.stk (.inl .maskBits2) = []; rw [hother₁ (.inl .maskBits2) (by decide) (by decide) (by decide)]; exact hpre.2.2.2.2.1
              · change s₁.stk (.inl .idx1) = []; rw [hother₁ (.inl .idx1) (by decide) (by decide) (by decide)]; exact hpre.2.2.2.2.2.1
              · change s₁.stk (.inl .idx2) = []; rw [hother₁ (.inl .idx2) (by decide) (by decide) (by decide)]; exact hpre.2.2.2.2.2.2.1
              · change s₁.stk (.inl .w1) = []; rw [hother₁ (.inl .w1) (by decide) (by decide) (by decide)]; exact hpre.2.2.2.2.2.2.2.1
              · change s₁.stk (.inl .w2) = []; rw [hother₁ (.inl .w2) (by decide) (by decide) (by decide)]; exact hpre.2.2.2.2.2.2.2.2.1
              · change s₁.stk (.inl .boolAux1) = []; rw [hother₁ (.inl .boolAux1) (by decide) (by decide) (by decide)]; exact hpre.2.2.2.2.2.2.2.2.2.1
              · change s₁.stk (.inl .boolAux2) = []; rw [hother₁ (.inl .boolAux2) (by decide) (by decide) (by decide)]; exact hpre.2.2.2.2.2.2.2.2.2.2.1
            refine ⟨by change (sstk s₁ .jiPrefixRev).reverse ++ s₁.stk (.inr .seg) = seg₀; rw [hji₁, hother₁ (.inr .seg) (by decide) (by decide) (by decide)]; exact hsplit,
              haux₁, by rw [hsw₁, hji₁], hpre₁,
              by rw [hvar₁]; exact hflm,
              by rw [hvar₁]; exact hff,
              by change s₁.stk (.inr .src) = ssrc₀; rw [hother₁ (.inr .src) (by decide) (by decide) (by decide)]; exact hsrc,
              by change s₁.stk (.inl .inp) = binp₀; rw [hother₁ (.inl .inp) (by decide) (by decide) (by decide)]; exact hinp,
              by change s₁.stk (.inl .out) = bout₀; rw [hother₁ (.inl .out) (by decide) (by decide) (by decide)]; exact hout,
              by rw [hvar₁]; exact hflji,
              by rw [hvar₁]; exact hfji,
              by rw [hji₁]; exact hany⟩)
          (totalTime := fun _ => bodyB)
          (fun s _ ⟨⟨hsplit, _⟩, _⟩ _ => by
            have hji_le : (sstk s .jiPrefixRev).length ≤ N := by
              have h := congrArg List.length hsplit
              simp only [List.length_append, List.length_reverse] at h
              dsimp only [N]; omega
            dsimp only [bodyB]; omega))
        (fun _ hs => hs)
        (fun s s₂ _ ⟨s₁, ⟨_, _, _, _, hother₁, hvar₁⟩, ⟨hinv₂, hμ₂⟩⟩ => by
          refine ⟨hinv₂, ?_⟩
          have hμ_eq : μJI s₁ = μJI s := by
            dsimp only [μJI, sstk]
            rw [hother₁ (.inr .seg) (by decide) (by decide) (by decide), hvar₁]
          exact lt_of_lt_of_eq hμ₂ hμ_eq)
        (fun _ _ => le_rfl)
    have hWhileJI :
        Spec (.while (fun r => r.flagLoopJI) bodyJI)
          invJI
          (fun _ s' => invJI s' ∧ s'.var.flagLoopJI = false)
          (fun s => 1 + (bodyB + 1) * μJI s) :=
      Spec.while invJI μJI stepPost (fun _ s' => invJI s' ∧ s'.var.flagLoopJI = false)
        (fun _ => bodyB) (fun s => 1 + (bodyB + 1) * μJI s)
        hBodyJI
        (fun s s' _ _ ⟨hinv', hμ⟩ => by
          refine ⟨hinv', hμ, fun _ h => h, ?_⟩
          have hmul : (bodyB + 1) * μJI s' + (bodyB + 1) ≤ (bodyB + 1) * μJI s := by
            rw [← Nat.mul_succ]
            exact Nat.mul_le_mul_left _ hμ
          omega)
        (fun s hinv hc => ⟨⟨hinv, hc⟩, by omega⟩)
    have hClear :
        Spec (.seq (clearS .seg) (clearS .jiPrefixRev))
          (fun s => invJI s ∧ s.var.flagLoopJI = false)
          (fun _ s' =>
            s'.var.flagJI = checkLangMulJI seg₀ ∧
            s'.var.flagLoopMain = flm₀ ∧
            s'.var.flagFinal = ff₀ ∧
            sstk s' .seg = [] ∧
            sstk s' .jiPrefixRev = [] ∧
            sstk s' .segWork = [] ∧
            sstk s' .srcAux = [] ∧
            (∀ k : BoolStk, k ≠ .inp → k ≠ .out → bstk s' k = []) ∧
            bstk s' .inp = binp₀ ∧
            bstk s' .out = bout₀ ∧
            sstk s' .src = ssrc₀)
      (fun _ => 4 + 4 * N) :=
      let clearPre : EpState → Prop := fun s => invJI s ∧ s.var.flagLoopJI = false
      have hcSeg :
          Spec (clearS .seg)
            clearPre
            (fun s s' =>
              clearPre s ∧
              sstk s' .seg = [] ∧
              (∀ j, j ≠ (.inr .seg) → s'.stk j = s.stk j) ∧
              s'.var = { s.var with curSrc := none })
            (fun s => 2 + 2 * (sstk s .seg).length) :=
        Spec.weaken (clearS_spec .seg) (fun _ _ => trivial) (fun _ _ hs h => ⟨hs, h⟩) (fun _ _ => le_rfl)
      Spec.weaken
        (Spec.seq hcSeg (clearS_spec .jiPrefixRev)
          (fun _ _ _ _ => trivial)
          (totalTime := fun _ => 4 + 4 * N)
          (fun s s₁ ⟨⟨hsplit, _⟩, _⟩ ⟨_, _, hother₁, _⟩ => by
            have hlen_sp := congrArg List.length hsplit
            simp only [List.length_append, List.length_reverse] at hlen_sp
            have hji₁ : sstk s₁ .jiPrefixRev = sstk s .jiPrefixRev :=
              hother₁ (.inr .jiPrefixRev) (by decide)
            rw [hji₁]
            dsimp only [N]; omega))
        (fun _ hs => hs)
        (fun s s₂ ⟨⟨hsplit, haux, hsw, hpre, hflm, hff, hsrc, hinp, hout, hif⟩, hflji⟩
            ⟨s₁, ⟨_, hseg₁, hother₁, hvar₁⟩, ⟨hji₂, hother₂, hvar₂⟩⟩ => by
          simp [hflji] at hif
          refine ⟨by rw [hvar₂, hvar₁]; exact hif,
            by rw [hvar₂, hvar₁]; exact hflm,
            by rw [hvar₂, hvar₁]; exact hff,
            by change s₂.stk (.inr .seg) = []; rw [hother₂ (.inr .seg) (by decide)]; exact hseg₁,
            hji₂,
            by change s₂.stk (.inr .segWork) = []; rw [hother₂ (.inr .segWork) (by decide), hother₁ (.inr .segWork) (by decide)]; exact hsw,
            by change s₂.stk (.inr .srcAux) = []; rw [hother₂ (.inr .srcAux) (by decide), hother₁ (.inr .srcAux) (by decide)]; exact haux,
            fun k hk1 hk2 => by
              change s₂.stk (.inl k) = []
              rw [hother₂ (.inl k) (by simp), hother₁ (.inl k) (by simp)]
              cases k <;> simp_all [taggedPre, bstk],
            by change s₂.stk (.inl .inp) = binp₀; rw [hother₂ (.inl .inp) (by simp), hother₁ (.inl .inp) (by simp)]; exact hinp,
            by change s₂.stk (.inl .out) = bout₀; rw [hother₂ (.inl .out) (by simp), hother₁ (.inl .out) (by simp)]; exact hout,
            by change s₂.stk (.inr .src) = ssrc₀; rw [hother₂ (.inr .src) (by decide), hother₁ (.inr .src) (by decide)]; exact hsrc⟩)
        (fun _ _ => le_rfl)
    have hWhileClear :
        Spec (.seq (.while (fun r => r.flagLoopJI) bodyJI) (.seq (clearS .seg) (clearS .jiPrefixRev)))
          invJI
          (fun _ s' =>
            s'.var.flagJI = checkLangMulJI seg₀ ∧
            s'.var.flagLoopMain = flm₀ ∧
            s'.var.flagFinal = ff₀ ∧
            sstk s' .seg = [] ∧
            sstk s' .jiPrefixRev = [] ∧
            sstk s' .segWork = [] ∧
            sstk s' .srcAux = [] ∧
            (∀ k : BoolStk, k ≠ .inp → k ≠ .out → bstk s' k = []) ∧
            bstk s' .inp = binp₀ ∧
            bstk s' .out = bout₀ ∧
            sstk s' .src = ssrc₀)
          (fun s => (1 + (bodyB + 1) * μJI s) + (4 + 4 * N)) :=
      Spec.weaken
        (Spec.seq hWhileJI hClear
          (fun _ _ _ h => h)
          (totalTime := fun s => (1 + (bodyB + 1) * μJI s) + (4 + 4 * N))
          (fun _ _ _ _ => le_rfl))
        (fun _ hs => hs)
        (fun _ _ _ ⟨_, _, h⟩ => h)
        (fun _ _ => le_rfl)
    let initPre : EpState → Prop := fun s =>
      sstk s .seg = seg₀ ∧ bstk s .inp = binp₀ ∧ bstk s .out = bout₀ ∧
      sstk s .src = ssrc₀ ∧ s.var.flagLoopMain = flm₀ ∧ s.var.flagFinal = ff₀ ∧
      bstk s .word = [] ∧ bstk s .maskCtr = [] ∧
      bstk s .maskBits = [] ∧ bstk s .maskBits1 = [] ∧
      bstk s .maskBits2 = [] ∧ bstk s .idx1 = [] ∧
      bstk s .idx2 = [] ∧ bstk s .w1 = [] ∧ bstk s .w2 = [] ∧
      bstk s .boolAux1 = [] ∧ bstk s .boolAux2 = [] ∧
      sstk s .srcAux = [] ∧ sstk s .segWork = [] ∧
      sstk s .jiPrefixRev = []
    have hInit :
        Spec (.act (.load fun r => { r with flagJI := false, flagLoopJI := true }))
          initPre
          (fun s s₁ =>
            s₁ = (Act.load (K := StkId) (Γ := StkAlpha)
              fun r => { r with flagJI := false, flagLoopJI := true }).eval s ∧ initPre s)
          (fun _ => 1) :=
      Spec.weaken (Spec.act (K := StkId) (Γ := StkAlpha) _) (fun _ _ => trivial)
        (fun _ _ hs heq => ⟨heq, hs⟩) (fun _ _ => le_rfl)
    refine Spec.weaken
      (Spec.seq hInit hWhileClear
        (fun s s₁ _ ⟨hs₁, hseg₀, hinp₀, hout₀, hsrc₀, hflm₀, hff₀, hw₀, hmc₀, hmb₀, hmb1₀, hmb2₀,
            hi1₀, hi2₀, hw1₀, hw2₀, hba1₀, hba2₀, haux₀, hsw₀, hji₀⟩ => by
          subst hs₁
          refine ⟨by change (sstk s .jiPrefixRev).reverse ++ sstk s .seg = seg₀; rw [hji₀, hseg₀]; rfl,
            haux₀, hsw₀,
            ⟨hw₀, hmc₀, hmb₀, hmb1₀, hmb2₀, hi1₀, hi2₀, hw1₀, hw2₀, hba1₀, hba2₀, haux₀⟩,
            hflm₀, hff₀, hsrc₀, hinp₀, hout₀, ?_⟩
          dsimp [Act.eval, sstk]
          dsimp only [sstk] at hji₀
          refine ⟨rfl, ?_⟩
          rw [hji₀]
          rfl)
        (totalTime := fun _ => 1024 * (seg₀.length + 1) ^ 5)
        (fun s s₁ ⟨hseg₀, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hji₀⟩ ⟨hs₁, _⟩ => by
          subst hs₁
          have hμ₁ : μJI ((Act.load (K := StkId) (Γ := StkAlpha)
              fun r => { r with flagJI := false, flagLoopJI := true }).eval s) = N + 1 := by
            dsimp only [μJI, sstk, Act.eval]
            dsimp only [sstk] at hseg₀
            rw [hseg₀]; simp [N]
          rw [hμ₁]
          have h1 : (bodyB + 1) * (N + 1) ≤ (551 * (N + 1) ^ 4) * (N + 1) :=
            Nat.mul_le_mul_right _ (by dsimp only [bodyB]; omega)
          have h2 : (551 * (N + 1) ^ 4) * (N + 1) = 551 * (N + 1) ^ 5 := by
            rw [Nat.mul_assoc, ← Nat.pow_succ]
          have hpow5 : N + 1 ≤ (N + 1) ^ 5 := Nat.le_self_pow (by decide) _
          dsimp only [N] at *
          omega))
      (fun _ ⟨hseg₀, hinp₀, hout₀, hsrc₀, hflm₀, hff₀, hw₀, hmc₀, hmb₀, hmb1₀, hmb2₀,
          hi1₀, hi2₀, hw1₀, hw2₀, hba1₀, hba2₀, haux₀, hsw₀, hji₀⟩ =>
        ⟨hseg₀, hinp₀, hout₀, hsrc₀, hflm₀, hff₀, hw₀, hmc₀, hmb₀, hmb1₀, hmb2₀,
          hi1₀, hi2₀, hw1₀, hw2₀, hba1₀, hba2₀, haux₀, hsw₀, hji₀⟩)
      (fun s s' ⟨hseg₀, hinp₀, hout₀, hsrc₀, hflm₀, hff₀, _⟩
          ⟨_, _, hji_eq, hflm_eq, hff_eq, hseg', hji', hsw', haux', hbool', hinp', hout', hsrc'⟩ =>
        ⟨by rw [hji_eq, hseg₀], by rw [hflm_eq, hflm₀], by rw [hff_eq, hff₀],
          hseg', hji', hsw', haux', hbool',
          by rw [hinp', hinp₀], by rw [hout', hout₀], by rw [hsrc', hsrc₀]⟩)
      (fun _ _ => le_rfl)
  exact ⟨fun m emb next hcomp s ⟨hw, hmc, hmb, hmb1, hmb2, hi1, hi2, hw1, hw2, hba1, hba2, haux, hsw, hji⟩ =>
    (hFor (sstk s .seg) (bstk s .inp) (bstk s .out) (sstk s .src)
      s.var.flagLoopMain s.var.flagFinal).run m emb next hcomp s
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, hw, hmc, hmb, hmb1, hmb2, hi1, hi2, hw1, hw2, hba1, hba2, haux, hsw, hji⟩⟩

private theorem decodeHMapAux_length_le :
    ∀ (w : List Bin) (k : Fin 7) (acc u : List Src8),
      decodeHMapAux k acc w = some u → u.length ≤ acc.length + w.length := by
  intro w
  induction w with
  | nil =>
    intro k acc u h
    fin_cases k <;> simp [decodeHMapAux] at h
    subst h
    simp
  | cons b rest ih =>
    intro k acc u h
    cases b with
    | false =>
      rw [decodeHMapAux_step] at h
      dsimp only at h
      have ih' := ih 0 (decodeHMapChar k :: acc) u h
      simp only [List.length_cons] at ih' ⊢
      omega
    | true =>
      rw [decodeHMapAux_step] at h
      dsimp only at h
      by_cases h6 : (k == 6) = true
      · rw [if_pos h6] at h
        have ih' := ih 0 (.g :: acc) u h
        simp only [List.length_cons] at ih' ⊢
        omega
      · rw [if_neg h6] at h
        have ih' := ih (nextDfa k) acc u h
        simp only [List.length_cons] at ih' ⊢
        omega

private theorem decodeHMap_length_le {w : List Bin} {u : List Src8}
    (h : decodeHMap w = some u) : u.length ≤ w.length := by
  simpa using decodeHMapAux_length_le w 0 [] u h

private theorem splitFirstA_append_a (seg rest : List Src8) (hna : Src8.a ∉ seg) :
    splitFirstA (seg ++ .a :: rest) = some (seg, rest) := by
  induction seg with
  | nil => simp [splitFirstA]
  | cons x xs ih =>
    simp only [List.mem_cons, not_or] at hna
    have hxs : splitFirstA (xs ++ .a :: rest) = some (xs, rest) := ih hna.2
    cases x with
    | a => exact absurd rfl hna.1
    | _ => simp [splitFirstA, hxs]

private theorem checkInteriorAndEnd_eq_none {rest : List Src8}
    (h : splitFirstA rest = none) :
    checkInteriorAndEnd rest = checkTaggedJ rest := by
  conv_lhs => unfold checkInteriorAndEnd
  split
  · rfl
  · next heq => rw [h] at heq; cases heq

private theorem checkInteriorAndEnd_eq_some {rest seg rest' : List Src8}
    (h : splitFirstA rest = some (seg, rest')) :
    checkInteriorAndEnd rest = (!checkLangMulJI seg && checkInteriorAndEnd rest') := by
  conv_lhs => unfold checkInteriorAndEnd
  split
  · next heq => rw [h] at heq; cases heq
  · next heq =>
    rw [h] at heq
    rcases Option.some.inj heq with ⟨rfl, rfl⟩
    rfl

private theorem step_readSegBody_eval (s : EpState) (x : Src8) (xs : List Src8)
    (hx : sstk s .src = x :: xs) :
    (Act.seq (popS .src fun r x => { r with curSrc := x })
      (.seq (pushS .srcAux fun r => r.curSrc.getD .b0)
        (peekS .src fun r x => { r with curSrc := x }))).eval s =
      ⟨{ s.var with curSrc := xs.head? },
        Function.update
          (Function.update s.stk (.inr .src) xs)
          (.inr .srcAux) (x :: sstk s .srcAux)⟩ := by
  dsimp only [Act.eval, popS, pushS, peekS, sstk] at hx ⊢
  rw [hx, List.head?_cons, List.tail_cons, Option.getD_some,
    Function.update_of_ne (by decide : (Sum.inr .srcAux : StkId) ≠ .inr .src),
    Function.update_of_ne (by decide : (Sum.inr .src : StkId) ≠ .inr .srcAux),
    Function.update_self]

private def readSegUntilAProg_spec :
    Spec readSegUntilAProg
      (fun s => sstk s .srcAux = [] ∧ sstk s .seg = [])
      (fun s s' =>
        sstk s' .srcAux = [] ∧
        (∀ j : StkId, j ≠ .inr .src → j ≠ .inr .srcAux → j ≠ .inr .seg → s'.stk j = s.stk j) ∧
        (∃ cs, s'.var = { s.var with curSrc := cs, flagEnd := s'.var.flagEnd }) ∧
        match splitFirstA (sstk s .src) with
        | none => s'.var.flagEnd = true ∧ sstk s' .seg = sstk s .src ∧ sstk s' .src = []
        | some (seg, rest) => s'.var.flagEnd = false ∧ sstk s' .seg = seg ∧ sstk s' .src = rest)
      (fun s => 6 + 5 * (sstk s .src).length) := by
  have hFor (origSrc : List Src8) :
      Spec readSegUntilAProg
        (fun s => sstk s .src = origSrc ∧ sstk s .srcAux = [] ∧ sstk s .seg = [])
        (fun s s' =>
          sstk s' .srcAux = [] ∧
          (∀ j : StkId, j ≠ .inr .src → j ≠ .inr .srcAux → j ≠ .inr .seg → s'.stk j = s.stk j) ∧
          (∃ cs, s'.var = { s.var with curSrc := cs, flagEnd := s'.var.flagEnd }) ∧
          match splitFirstA origSrc with
          | none => s'.var.flagEnd = true ∧ sstk s' .seg = origSrc ∧ sstk s' .src = []
          | some (seg, rest) => s'.var.flagEnd = false ∧ sstk s' .seg = seg ∧ sstk s' .src = rest)
        (fun _ => 6 + 5 * origSrc.length) := by
    let cond : Reg → Bool := fun r => r.curSrc.isSome && (r.curSrc != some .a)
    let bodyAct : EpAct :=
      .seq (popS .src fun r x => { r with curSrc := x })
        (.seq (pushS .srcAux fun r => r.curSrc.getD .b0)
          (peekS .src fun r x => { r with curSrc := x }))
    let inv : EpState → Prop := fun s =>
      s.var.curSrc = (sstk s .src).head? ∧
      (sstk s .srcAux).reverse ++ sstk s .src = origSrc ∧
      Src8.a ∉ sstk s .srcAux ∧
      sstk s .seg = []
    let μ : EpState → ℕ := fun s => (sstk s .src).length
    let loopPost : EpState → EpState → Prop := fun s s' =>
      (sstk s' .srcAux).reverse ++ sstk s' .src = origSrc ∧
      Src8.a ∉ sstk s' .srcAux ∧
      sstk s' .seg = [] ∧
      (sstk s' .src = [] ∨ ∃ rest, sstk s' .src = .a :: rest) ∧
      (∀ j : StkId, j ≠ .inr .src → j ≠ .inr .srcAux → s'.stk j = s.stk j) ∧
      ∃ cs, s'.var = { s.var with curSrc := cs }
    have hLoop :
        Spec (.while cond (.act bodyAct)) inv loopPost (fun s => 1 + 2 * μ s) := by
      refine computableWhile inv μ (fun s s' => s' = bodyAct.eval s) loopPost
        (fun _ => 1) (fun s => 1 + 2 * μ s)
        (Spec.weaken (Spec.act (K := StkId) (Γ := StkAlpha) bodyAct)
          (fun _ _ => trivial) (fun _ _ _ h => h) (fun _ _ => le_rfl))
        ?_ ?_
      · intro s s' ⟨hcur, hsplit, hna, hseg⟩ hc heq
        subst heq
        cases hsrc : sstk s .src with
        | nil => rw [hsrc] at hcur; simp [cond, hcur] at hc
        | cons x xs =>
          have hne_a : x ≠ .a := by
            intro hxa
            rw [hsrc, hxa] at hcur
            simp [cond, hcur] at hc
          have heval := step_readSegBody_eval s x xs hsrc
          have hsrc' : sstk (bodyAct.eval s) .src = xs := by
            dsimp [bodyAct]; rw [heval]; dsimp [sstk]
            rw [Function.update_of_ne (by decide), Function.update_self]
          have haux' : sstk (bodyAct.eval s) .srcAux = x :: sstk s .srcAux := by
            dsimp [bodyAct]; rw [heval]; dsimp [sstk]; rw [Function.update_self]
          have hseg' : sstk (bodyAct.eval s) .seg = [] := by
            dsimp [bodyAct]; rw [heval]; dsimp [sstk]
            rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
            exact hseg
          have hcur' : (bodyAct.eval s).var.curSrc = (sstk (bodyAct.eval s) .src).head? := by
            rw [hsrc']; dsimp [bodyAct]; rw [heval]
          have hinv' : inv (bodyAct.eval s) := by
            refine ⟨hcur', ?_, ?_, hseg'⟩
            · rw [haux', hsrc', List.reverse_cons, List.append_assoc, List.singleton_append]
              simpa [hsrc] using hsplit
            · rw [haux', List.mem_cons]
              rintro (h | hm)
              · exact hne_a h.symm
              · exact hna hm
          have hμ : μ (bodyAct.eval s) < μ s := by
            dsimp [μ]; rw [hsrc', hsrc]; simp
          have hpost : ∀ s'', loopPost (bodyAct.eval s) s'' → loopPost s s'' := by
            intro s'' ⟨hsp'', hna'', hseg'', hcase'', hother'', cs'', hvar''⟩
            refine ⟨hsp'', hna'', hseg'', hcase'', fun j hj1 hj2 => ?_, cs'', ?_⟩
            · refine (hother'' j hj1 hj2).trans ?_
              dsimp [bodyAct]; rw [heval]; dsimp only
              rw [Function.update_of_ne hj2, Function.update_of_ne hj1]
            · rw [hvar'']; dsimp [bodyAct]; rw [heval]
          have htime : 1 + 1 + (1 + 2 * μ (bodyAct.eval s)) ≤ 1 + 2 * μ s := by
            dsimp [μ]; rw [hsrc', hsrc]; simp; omega
          exact ⟨hinv', hμ, hpost, htime⟩
      · intro s ⟨hcur, hsplit, hna, hseg⟩ hnc
        have hcase : sstk s .src = [] ∨ ∃ rest, sstk s .src = .a :: rest := by
          cases hsrc : sstk s .src with
          | nil => exact Or.inl rfl
          | cons x xs =>
            rw [hsrc] at hcur
            have hxa : x = .a := by
              cases x <;> simp [cond, hcur] at hnc ⊢
            exact Or.inr ⟨xs, by rw [hxa]⟩
        exact ⟨⟨hsplit, hna, hseg, hcase, fun _ _ _ => rfl, s.var.curSrc, by cases s.var; rfl⟩, by omega⟩
    let tailPre : EpState → Prop := fun s =>
      (sstk s .srcAux).reverse ++ sstk s .src = origSrc ∧
      Src8.a ∉ sstk s .srcAux ∧
      sstk s .seg = [] ∧
      (sstk s .src = [] ∨ ∃ rest, sstk s .src = .a :: rest)
    have hPopFlag :
        Spec (.seq (.act (popS .src fun r x => { r with curSrc := x }))
            (.act (.load fun r => { r with flagEnd := !(r.curSrc == some .a) })))
          (fun _ => True)
          (fun s s' =>
            sstk s' .src = (sstk s .src).tail ∧
            (∀ j, j ≠ .inr .src → s'.stk j = s.stk j) ∧
            s'.var = { s.var with
              curSrc := (sstk s .src).head?
              flagEnd := !((sstk s .src).head? == some .a) })
          (fun _ => 2) :=
      Spec.weaken
        (Spec.seq (Spec.act (K := StkId) (Γ := StkAlpha) _) (Spec.act (K := StkId) (Γ := StkAlpha) _)
          (fun _ _ _ _ => trivial) (totalTime := fun _ => 2) (fun _ _ _ _ => le_rfl))
        (fun _ hs => hs)
        (fun s s₂ _ ⟨s₁, hs₁, hs₂⟩ => by
          subst hs₁ hs₂
          refine ⟨by dsimp [sstk, Act.eval, popS]; rw [Function.update_self],
            fun j hj => by dsimp [Act.eval, popS]; rw [Function.update_of_ne hj],
            rfl⟩)
        (fun _ _ => le_rfl)
    have hMovePopFlag :
        Spec (.seq (moveRevS .srcAux .seg)
            (.seq (.act (popS .src fun r x => { r with curSrc := x }))
              (.act (.load fun r => { r with flagEnd := !(r.curSrc == some .a) }))))
          tailPre
          (fun s s' =>
            sstk s' .srcAux = [] ∧
            (∀ j : StkId, j ≠ .inr .src → j ≠ .inr .srcAux → j ≠ .inr .seg → s'.stk j = s.stk j) ∧
            (∃ cs, s'.var = { s.var with curSrc := cs, flagEnd := s'.var.flagEnd }) ∧
            match splitFirstA origSrc with
            | none => s'.var.flagEnd = true ∧ sstk s' .seg = origSrc ∧ sstk s' .src = []
            | some (seg, rest) => s'.var.flagEnd = false ∧ sstk s' .seg = seg ∧ sstk s' .src = rest)
          (fun s => 4 + 3 * (sstk s .srcAux).length) := by
      have hm :
          Spec (moveRevS .srcAux .seg)
            tailPre
            (fun s s₁ =>
              tailPre s ∧
              sstk s₁ .srcAux = [] ∧
              sstk s₁ .seg = (sstk s .srcAux).reverse ++ sstk s .seg ∧
              (∀ j, j ≠ .inr .srcAux → j ≠ .inr .seg → s₁.stk j = s.stk j) ∧
              s₁.var = { s.var with curSrc := none })
            (fun s => 2 + 3 * (sstk s .srcAux).length) :=
        Spec.weaken (moveRevS_spec .srcAux .seg (by decide))
          (fun _ _ => trivial) (fun _ _ hs hpost => ⟨hs, hpost⟩) (fun _ _ => le_rfl)
      refine Spec.weaken
        (Spec.seq hm hPopFlag (fun _ _ _ _ => trivial)
          (totalTime := fun s => 4 + 3 * (sstk s .srcAux).length)
          (fun _ _ _ _ => by omega))
        (fun _ hs => hs)
        (fun s s₂ _ ⟨s₁, ⟨⟨hsplit, hna, hseg₀, hcase⟩, haux₁, hseg₁, hother₁, hvar₁⟩,
            ⟨hsrc₂, hother₂, hvar₂⟩⟩ => by
          have hsrc₁ : sstk s₁ .src = sstk s .src := hother₁ (.inr .src) (by decide) (by decide)
          have haux₂ : sstk s₂ .srcAux = [] := by
            change s₂.stk (.inr .srcAux) = []
            rw [hother₂ (.inr .srcAux) (by decide)]; exact haux₁
          have hseg₂ : sstk s₂ .seg = (sstk s .srcAux).reverse := by
            change s₂.stk (.inr .seg) = (sstk s .srcAux).reverse
            rw [hother₂ (.inr .seg) (by decide)]
            simpa [hseg₀] using hseg₁
          have hna_rev : Src8.a ∉ (sstk s .srcAux).reverse := by
            simpa [List.mem_reverse] using hna
          refine ⟨haux₂, fun j hj1 hj2 hj3 => (hother₂ j hj1).trans (hother₁ j hj2 hj3),
            ⟨s₂.var.curSrc, by rw [hvar₂, hvar₁]⟩, ?_⟩
          rcases hcase with hnil | ⟨rest, ha⟩
          · have horig : origSrc = (sstk s .srcAux).reverse := by simpa [hnil] using hsplit.symm
            have hsf : splitFirstA origSrc = none :=
              (splitFirstA_none_iff origSrc).mpr (by rw [horig]; exact hna_rev)
            rw [hsf]
            refine ⟨by rw [hvar₂, hsrc₁, hnil]; rfl, by rw [hseg₂, horig], by rw [hsrc₂, hsrc₁, hnil]; rfl⟩
          · have horig : origSrc = (sstk s .srcAux).reverse ++ .a :: rest := by
              rw [← hsplit, ha]
            have hsf : splitFirstA origSrc = some ((sstk s .srcAux).reverse, rest) := by
              rw [horig]; exact splitFirstA_append_a _ _ hna_rev
            rw [hsf]
            refine ⟨by rw [hvar₂, hsrc₁, ha]; rfl, hseg₂, by rw [hsrc₂, hsrc₁, ha]; rfl⟩)
        (fun _ _ => le_rfl)
    have hLoopTail :
        Spec (.seq (.while cond (.act bodyAct))
            (.seq (moveRevS .srcAux .seg)
              (.seq (.act (popS .src fun r x => { r with curSrc := x }))
                (.act (.load fun r => { r with flagEnd := !(r.curSrc == some .a) })))))
          inv
          (fun s s' =>
            sstk s' .srcAux = [] ∧
            (∀ j : StkId, j ≠ .inr .src → j ≠ .inr .srcAux → j ≠ .inr .seg → s'.stk j = s.stk j) ∧
            (∃ cs, s'.var = { s.var with curSrc := cs, flagEnd := s'.var.flagEnd }) ∧
            match splitFirstA origSrc with
            | none => s'.var.flagEnd = true ∧ sstk s' .seg = origSrc ∧ sstk s' .src = []
            | some (seg, rest) => s'.var.flagEnd = false ∧ sstk s' .seg = seg ∧ sstk s' .src = rest)
          (fun _ => 5 + 5 * origSrc.length) :=
      Spec.weaken
        (Spec.seq hLoop hMovePopFlag
          (fun _ _ _ ⟨hsp, hna, hseg, hcase, _⟩ => ⟨hsp, hna, hseg, hcase⟩)
          (totalTime := fun _ => 5 + 5 * origSrc.length)
          (fun s s₁ ⟨_, hsplit, _⟩ ⟨hsp₁, _⟩ => by
            have h1 := congrArg List.length hsplit
            have h2 := congrArg List.length hsp₁
            simp only [List.length_append, List.length_reverse] at h1 h2
            dsimp only [μ]; omega))
        (fun _ hs => hs)
        (fun s s₂ _ ⟨s₁, ⟨_, _, _, _, hother₁, cs₁, hvar₁⟩, ⟨haux₂, hother₂, ⟨cs₂, hvar₂⟩, hmatch⟩⟩ =>
          ⟨haux₂, fun j hj1 hj2 hj3 => (hother₂ j hj1 hj2 hj3).trans (hother₁ j hj1 hj2),
           ⟨cs₂, by rw [hvar₂, hvar₁]⟩, hmatch⟩)
        (fun _ _ => le_rfl)
    have hPeek :
        Spec (.act (peekS .src fun r x => { r with curSrc := x }))
          (fun s => sstk s .src = origSrc ∧ sstk s .srcAux = [] ∧ sstk s .seg = [])
          (fun s s₁ =>
            s₁ = (peekS .src fun r x => { r with curSrc := x }).eval s ∧
            sstk s .src = origSrc ∧ sstk s .srcAux = [] ∧ sstk s .seg = [])
          (fun _ => 1) :=
      Spec.weaken (Spec.act (K := StkId) (Γ := StkAlpha) _) (fun _ _ => trivial)
        (fun _ _ hs heq => ⟨heq, hs⟩) (fun _ _ => le_rfl)
    refine Spec.weaken
      (Spec.seq hPeek hLoopTail
        (fun s s₁ _ ⟨hs₁, hsrc₀, haux₀, hseg₀⟩ => by
          subst hs₁
          refine ⟨rfl, ?_, ?_, hseg₀⟩
          · change (sstk s .srcAux).reverse ++ sstk s .src = origSrc
            rw [haux₀, hsrc₀]; rfl
          · change Src8.a ∉ sstk s .srcAux
            rw [haux₀]; simp)
        (totalTime := fun _ => 6 + 5 * origSrc.length)
        (fun _ _ _ _ => by omega))
      (fun _ hs => hs)
      (fun s s₂ _ ⟨s₁, ⟨hs₁, _⟩, ⟨haux₂, hother₂, ⟨cs₂, hvar₂⟩, hmatch⟩⟩ => by
        subst hs₁
        exact ⟨haux₂, hother₂, ⟨cs₂, by rw [hvar₂]; rfl⟩, hmatch⟩)
      (fun _ _ => le_rfl)
  exact ⟨fun m emb next hcomp s hs =>
    let r := (hFor (sstk s .src)).run m emb next hcomp s ⟨rfl, hs⟩
    ⟨r.final, r.ok, r.eval⟩⟩

private def moveSegToWorkProg_spec :
    Spec (.seq (moveRevS .seg .srcAux) (moveRevS .srcAux .segWork))
      (fun s => sstk s .srcAux = [] ∧ sstk s .segWork = [])
      (fun s s' =>
        sstk s' .seg = [] ∧
        sstk s' .srcAux = [] ∧
        sstk s' .segWork = sstk s .seg ∧
        (∀ j : StkId, j ≠ .inr .seg → j ≠ .inr .srcAux → j ≠ .inr .segWork → s'.stk j = s.stk j) ∧
        s'.var = { s.var with curSrc := none })
      (fun s => 4 + 6 * (sstk s .seg).length) := by
  have hm1 :
      Spec (moveRevS .seg .srcAux)
        (fun s => sstk s .srcAux = [] ∧ sstk s .segWork = [])
        (fun s s₁ =>
          (sstk s .srcAux = [] ∧ sstk s .segWork = []) ∧
          sstk s₁ .seg = [] ∧
          sstk s₁ .srcAux = (sstk s .seg).reverse ++ sstk s .srcAux ∧
          (∀ j, j ≠ .inr .seg → j ≠ .inr .srcAux → s₁.stk j = s.stk j) ∧
          s₁.var = { s.var with curSrc := none })
        (fun s => 2 + 3 * (sstk s .seg).length) :=
    Spec.weaken (moveRevS_spec .seg .srcAux (by decide))
      (fun _ _ => trivial) (fun _ _ hs hpost => ⟨hs, hpost⟩) (fun _ _ => le_rfl)
  refine Spec.weaken
    (Spec.seq hm1 (moveRevS_spec .srcAux .segWork (by decide))
      (fun _ _ _ _ => trivial)
      (totalTime := fun s => 4 + 6 * (sstk s .seg).length)
      (fun s s₁ ⟨haux₀, _⟩ ⟨_, _, haux₁, _⟩ => by
        rw [haux₁, haux₀, List.append_nil, List.length_reverse]; omega))
    (fun _ hs => hs)
    (fun s s₂ ⟨haux₀, hsw₀⟩ ⟨s₁, ⟨_, hseg₁, haux₁, hother₁, hvar₁⟩, ⟨haux₂, hsw₂, hother₂, hvar₂⟩⟩ => by
      have hsw₁ : sstk s₁ .segWork = [] := by
        change s₁.stk (.inr .segWork) = []
        rw [hother₁ (.inr .segWork) (by decide) (by decide)]; exact hsw₀
      refine ⟨by change s₂.stk (.inr .seg) = []; rw [hother₂ (.inr .seg) (by decide) (by decide)]; exact hseg₁,
        haux₂, ?_, fun j hj1 hj2 hj3 => (hother₂ j hj2 hj3).trans (hother₁ j hj1 hj2), ?_⟩
      · rw [hsw₂, haux₁, haux₀, List.append_nil, List.reverse_reverse, hsw₁, List.append_nil]
      · rw [hvar₂, hvar₁])
    (fun _ _ => le_rfl)

private def mainCleanStk (s : EpState) : Prop :=
  taggedPre s ∧ bstk s .inp = [] ∧ bstk s .out = [] ∧
  sstk s .seg = [] ∧ sstk s .segWork = [] ∧ sstk s .jiPrefixRev = []

private theorem mainCleanStk_eq_nil {s : EpState} (h : mainCleanStk s) (k : StkId)
    (hk : k ≠ .inr .src) : s.stk k = [] := by
  rcases h with ⟨hpre, hinp, hout, hseg, hsw, hji⟩
  rcases k with bk | sk
  · cases bk <;> simp_all [taggedPre, bstk]
  · cases sk <;> simp_all [taggedPre, sstk]

private noncomputable def mainLoopProg_spec (target : Bool) (M : ℕ) :
    Spec (.while (fun r => r.flagLoopMain)
        (.seq readSegUntilAProg
          (.ite (fun r => r.flagEnd)
            (.seq (.seq (moveRevS .seg .srcAux) (moveRevS .srcAux .segWork))
              (.seq checkTaggedJProg
                (.act (.load fun r => { r with flagFinal := r.flagJ, flagLoopMain := false }))))
            (.seq checkLangMulJIProg
              (.ite (fun r => r.flagJI)
                (.seq (clearS .src)
                  (.act (.load fun r => { r with flagFinal := false, flagLoopMain := false })))
                (.act .nop))))))
      (fun s =>
        mainCleanStk s ∧ (sstk s .src).length ≤ M ∧
        if s.var.flagLoopMain then
          s.var.flagFinal = true ∧ checkInteriorAndEnd (sstk s .src) = target
        else
          sstk s .src = [] ∧ s.var.flagFinal = target)
      (fun _ s' => mainCleanStk s' ∧ sstk s' .src = [] ∧ s'.var.flagFinal = target)
      (fun s => 1 + (1050 * (M + 1) ^ 5 + 1) * ((sstk s .src).length + if s.var.flagLoopMain then 1 else 0)) := by
  have hpow1 : 1 ≤ (M + 1) ^ 5 := Nat.one_le_pow _ _ (by omega)
  have hpowM : M + 1 ≤ (M + 1) ^ 5 := Nat.le_self_pow (by decide) _
  have hpow45 : (M + 1) ^ 4 ≤ (M + 1) ^ 5 := Nat.pow_le_pow_right (by omega) (by decide)
  let invMain : EpState → Prop := fun s =>
    mainCleanStk s ∧ (sstk s .src).length ≤ M ∧
    if s.var.flagLoopMain then
      s.var.flagFinal = true ∧ checkInteriorAndEnd (sstk s .src) = target
    else
      sstk s .src = [] ∧ s.var.flagFinal = target
  let μMain : EpState → ℕ := fun s =>
    (sstk s .src).length + if s.var.flagLoopMain then 1 else 0
  let bodyMain : EpProg :=
    .seq readSegUntilAProg
      (.ite (fun r => r.flagEnd)
        (.seq (.seq (moveRevS .seg .srcAux) (moveRevS .srcAux .segWork))
          (.seq checkTaggedJProg
            (.act (.load fun r => { r with flagFinal := r.flagJ, flagLoopMain := false }))))
        (.seq checkLangMulJIProg
          (.ite (fun r => r.flagJI)
            (.seq (clearS .src)
              (.act (.load fun r => { r with flagFinal := false, flagLoopMain := false })))
            (.act .nop))))
  let bodyB : ℕ := 1050 * (M + 1) ^ 5
  have hBodyMain :
      Spec bodyMain
        (fun s => invMain s ∧ s.var.flagLoopMain = true)
        (fun s s' => invMain s' ∧ μMain s' < μMain s)
        (fun _ => bodyB) := by
    have hFor (origμ : ℕ) :
        Spec bodyMain
          (fun s => invMain s ∧ s.var.flagLoopMain = true ∧ μMain s = origμ)
          (fun _ s' => invMain s' ∧ μMain s' < origμ)
          (fun _ => bodyB) := by
      let afterReadPre : EpState → Prop := fun s =>
        taggedPre s ∧ bstk s .inp = [] ∧ bstk s .out = [] ∧
        sstk s .segWork = [] ∧ sstk s .jiPrefixRev = [] ∧
        s.var.flagLoopMain = true ∧ s.var.flagFinal = true ∧
        (sstk s .seg).length ≤ M ∧ (sstk s .src).length ≤ M ∧
        if s.var.flagEnd then
          sstk s .src = [] ∧ checkTaggedJ (sstk s .seg) = target ∧ 0 < origμ
        else
          (!checkLangMulJI (sstk s .seg) && checkInteriorAndEnd (sstk s .src)) = target ∧
          (sstk s .src).length + 1 < origμ
      have hTrueEnd :
          Spec (.seq (.seq (moveRevS .seg .srcAux) (moveRevS .srcAux .segWork))
              (.seq checkTaggedJProg
                (.act (.load fun r => { r with flagFinal := r.flagJ, flagLoopMain := false }))))
            (fun s => afterReadPre s ∧ s.var.flagEnd = true)
            (fun _ s' => invMain s' ∧ μMain s' < origμ)
            (fun _ => 265 * (M + 1) ^ 5) := by
        let afterMovePre : EpState → Prop := fun s =>
          taggedPre s ∧ bstk s .inp = [] ∧ bstk s .out = [] ∧
          sstk s .seg = [] ∧ sstk s .jiPrefixRev = [] ∧ sstk s .src = [] ∧
          checkTaggedJ (sstk s .segWork) = target ∧ (sstk s .segWork).length ≤ M ∧ 0 < origμ
        have hCheckLoadJ :
            Spec (.seq checkTaggedJProg
                (.act (.load fun r => { r with flagFinal := r.flagJ, flagLoopMain := false })))
              afterMovePre
              (fun _ s' => invMain s' ∧ μMain s' < origμ)
              (fun _ => 257 * (M + 1) ^ 5) := by
          have hj : Spec checkTaggedJProg afterMovePre
              (fun s s₁ =>
                afterMovePre s ∧
                s₁.var.flagJ = checkTaggedJ (sstk s .segWork) ∧
                s₁.var.flagLoopMain = s.var.flagLoopMain ∧
                s₁.var.flagFinal = s.var.flagFinal ∧
                s₁.var.flagLoopJI = s.var.flagLoopJI ∧
                s₁.var.flagJI = s.var.flagJI ∧
                s₁.var.flagI = s.var.flagI ∧
                s₁.var.flagEnd = s.var.flagEnd ∧
                s₁.var.flagHMap = s.var.flagHMap ∧
                taggedFrame s s₁)
              (fun s => 256 * ((sstk s .segWork).length + 1) ^ 4) :=
            Spec.weaken checkTaggedJProg_spec_full
              (fun _ hs => hs.1) (fun _ _ hs hpost => ⟨hs, hpost⟩) (fun _ _ => le_rfl)
          refine Spec.weaken
            (Spec.seq hj (Spec.act (K := StkId) (Γ := StkAlpha) _)
              (fun _ _ _ _ => trivial)
              (totalTime := fun _ => 257 * (M + 1) ^ 5)
              (fun s _ ⟨_, _, _, _, _, _, _, hlen, _⟩ _ => by
                have hpow : ((sstk s .segWork).length + 1) ^ 4 ≤ (M + 1) ^ 4 :=
                  Nat.pow_le_pow_left (by omega) 4
                omega))
            (fun _ hs => hs)
            (fun s s₂ _ ⟨s₁, ⟨⟨_, _, _, hseg, hji, hsrc, hchk, _, horig⟩,
                hfj₁, _, _, _, _, _, _, _, ⟨hsw₁, hbools₁, hinp₁, hout₁, hsrcs₁⟩⟩, hs₂⟩ => by
              subst hs₂
              have hpre₁ : taggedPre s₁ :=
                ⟨hbools₁ _ (by decide) (by decide), hbools₁ _ (by decide) (by decide),
                 hbools₁ _ (by decide) (by decide), hbools₁ _ (by decide) (by decide),
                 hbools₁ _ (by decide) (by decide), hbools₁ _ (by decide) (by decide),
                 hbools₁ _ (by decide) (by decide), hbools₁ _ (by decide) (by decide),
                 hbools₁ _ (by decide) (by decide), hbools₁ _ (by decide) (by decide),
                 hbools₁ _ (by decide) (by decide), by rw [hsrcs₁ .srcAux (by decide), ‹taggedPre s›.2.2.2.2.2.2.2.2.2.2.2]⟩
              have hnil₁ : sstk s₁ .src = [] := by
                rw [hsrcs₁ .src (by decide), hsrc]
              have hclean₂ : mainCleanStk ((Act.load (K := StkId) (Γ := StkAlpha) fun r => { r with flagFinal := r.flagJ, flagLoopMain := false }).eval s₁) :=
                ⟨hpre₁, hinp₁.trans ‹bstk s .inp = []›, hout₁.trans ‹bstk s .out = []›,
                 by change sstk s₁ .seg = []; rw [hsrcs₁ .seg (by decide), hseg],
                 hsw₁,
                 by change sstk s₁ .jiPrefixRev = []; rw [hsrcs₁ .jiPrefixRev (by decide), hji]⟩
              refine ⟨⟨hclean₂, by change (sstk s₁ .src).length ≤ M; rw [hnil₁]; simp, ?_⟩, ?_⟩
              · dsimp [Act.eval]
                exact ⟨hnil₁, hfj₁.trans hchk⟩
              · dsimp only [μMain, Act.eval]; rw [if_neg Bool.false_ne_true]
                change (sstk s₁ .src).length + 0 < origμ
                rw [hnil₁]; simp [horig])
            (fun _ _ => le_rfl)
        have hMove2 :
            Spec (.seq (moveRevS .seg .srcAux) (moveRevS .srcAux .segWork))
              (fun s => afterReadPre s ∧ s.var.flagEnd = true)
              (fun s s₁ => (afterReadPre s ∧ s.var.flagEnd = true) ∧
                sstk s₁ .seg = [] ∧ sstk s₁ .srcAux = [] ∧ sstk s₁ .segWork = sstk s .seg ∧
                (∀ j : StkId, j ≠ .inr .seg → j ≠ .inr .srcAux → j ≠ .inr .segWork → s₁.stk j = s.stk j) ∧
                s₁.var = { s.var with curSrc := none })
              (fun s => 4 + 6 * (sstk s .seg).length) :=
          Spec.weaken moveSegToWorkProg_spec
            (fun _ ⟨⟨hpre, _, _, hsw, _⟩, _⟩ => ⟨hpre.2.2.2.2.2.2.2.2.2.2.2, hsw⟩)
            (fun _ _ hs hpost => ⟨hs, hpost⟩)
            (fun _ _ => le_rfl)
        refine Spec.weaken
          (Spec.seq hMove2 hCheckLoadJ
            (fun s s₁ _ ⟨⟨⟨hpre, hinp, hout, _, hji, _, _, hseg_le, _, hif⟩, hfe⟩,
                _, haux₁, hsw₁, hother₁, _⟩ => by
              simp [hfe] at hif
              rcases hif with ⟨hsrc, hchk, horig⟩
              have hpre₁ : taggedPre s₁ := by
                refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, haux₁⟩
                · change s₁.stk (.inl .word) = []; rw [hother₁ (.inl .word) (by decide) (by decide) (by decide)]; exact hpre.1
                · change s₁.stk (.inl .maskCtr) = []; rw [hother₁ (.inl .maskCtr) (by decide) (by decide) (by decide)]; exact hpre.2.1
                · change s₁.stk (.inl .maskBits) = []; rw [hother₁ (.inl .maskBits) (by decide) (by decide) (by decide)]; exact hpre.2.2.1
                · change s₁.stk (.inl .maskBits1) = []; rw [hother₁ (.inl .maskBits1) (by decide) (by decide) (by decide)]; exact hpre.2.2.2.1
                · change s₁.stk (.inl .maskBits2) = []; rw [hother₁ (.inl .maskBits2) (by decide) (by decide) (by decide)]; exact hpre.2.2.2.2.1
                · change s₁.stk (.inl .idx1) = []; rw [hother₁ (.inl .idx1) (by decide) (by decide) (by decide)]; exact hpre.2.2.2.2.2.1
                · change s₁.stk (.inl .idx2) = []; rw [hother₁ (.inl .idx2) (by decide) (by decide) (by decide)]; exact hpre.2.2.2.2.2.2.1
                · change s₁.stk (.inl .w1) = []; rw [hother₁ (.inl .w1) (by decide) (by decide) (by decide)]; exact hpre.2.2.2.2.2.2.2.1
                · change s₁.stk (.inl .w2) = []; rw [hother₁ (.inl .w2) (by decide) (by decide) (by decide)]; exact hpre.2.2.2.2.2.2.2.2.1
                · change s₁.stk (.inl .boolAux1) = []; rw [hother₁ (.inl .boolAux1) (by decide) (by decide) (by decide)]; exact hpre.2.2.2.2.2.2.2.2.2.1
                · change s₁.stk (.inl .boolAux2) = []; rw [hother₁ (.inl .boolAux2) (by decide) (by decide) (by decide)]; exact hpre.2.2.2.2.2.2.2.2.2.2.1
              refine ⟨hpre₁,
                by change s₁.stk (.inl .inp) = []; rw [hother₁ (.inl .inp) (by decide) (by decide) (by decide)]; exact hinp,
                by change s₁.stk (.inl .out) = []; rw [hother₁ (.inl .out) (by decide) (by decide) (by decide)]; exact hout,
                by assumption,
                by change s₁.stk (.inr .jiPrefixRev) = []; rw [hother₁ (.inr .jiPrefixRev) (by decide) (by decide) (by decide)]; exact hji,
                by change s₁.stk (.inr .src) = []; rw [hother₁ (.inr .src) (by decide) (by decide) (by decide)]; exact hsrc,
                by rw [hsw₁]; exact hchk, by rw [hsw₁]; exact hseg_le, horig⟩)
            (totalTime := fun _ => 265 * (M + 1) ^ 5)
            (fun s _ ⟨⟨_, _, _, _, _, _, _, hseg_le, _⟩, _⟩ _ => by omega))
          (fun _ hs => hs)
          (fun _ _ _ ⟨_, _, h⟩ => h)
          (fun _ _ => le_rfl)
      have hFalseCont :
          Spec (.seq checkLangMulJIProg
              (.ite (fun r => r.flagJI)
                (.seq (clearS .src)
                  (.act (.load fun r => { r with flagFinal := false, flagLoopMain := false })))
                (.act .nop)))
            (fun s => afterReadPre s ∧ s.var.flagEnd = false)
            (fun _ s' => invMain s' ∧ μMain s' < origμ)
            (fun _ => 1028 * (M + 1) ^ 5) := by
        let afterJIPre : EpState → Prop := fun s =>
          mainCleanStk s ∧ (sstk s .src).length ≤ M ∧
          s.var.flagLoopMain = true ∧ s.var.flagFinal = true ∧
          (!s.var.flagJI && checkInteriorAndEnd (sstk s .src)) = target ∧
          (sstk s .src).length + 1 < origμ
        have hClearLoad :
            Spec (.seq (clearS .src)
                (.act (.load fun r => { r with flagFinal := false, flagLoopMain := false })))
              (fun s => afterJIPre s ∧ s.var.flagJI = true)
              (fun _ s' => invMain s' ∧ μMain s' < origμ)
              (fun _ => 3 + 2 * M) := by
          have hcSrc :
              Spec (clearS .src)
                (fun s => afterJIPre s ∧ s.var.flagJI = true)
                (fun s s₁ => (afterJIPre s ∧ s.var.flagJI = true) ∧
                  sstk s₁ .src = [] ∧
                  (∀ j, j ≠ .inr .src → s₁.stk j = s.stk j) ∧
                  s₁.var = { s.var with curSrc := none })
                (fun s => 2 + 2 * (sstk s .src).length) :=
            Spec.weaken (clearS_spec .src) (fun _ _ => trivial) (fun _ _ hs h => ⟨hs, h⟩) (fun _ _ => le_rfl)
          refine Spec.weaken
            (Spec.seq hcSrc (Spec.act (K := StkId) (Γ := StkAlpha) _)
              (fun _ _ _ _ => trivial)
              (totalTime := fun _ => 3 + 2 * M)
              (fun s _ ⟨⟨_, hlen, _⟩, _⟩ _ => by omega))
            (fun _ hs => hs)
            (fun s s₂ _ ⟨s₁, ⟨⟨⟨⟨hpre, hinp, hout, hseg, hsw, hji⟩, _, _, _, heq, horig⟩, hji_t⟩,
                hsrc₁, hother₁, _⟩, hs₂⟩ => by
              subst hs₂
              have hpre₁ : taggedPre s₁ :=
                ⟨by change s₁.stk (.inl .word) = []; rw [hother₁ (.inl .word) (by decide)]; exact hpre.1,
                 by change s₁.stk (.inl .maskCtr) = []; rw [hother₁ (.inl .maskCtr) (by decide)]; exact hpre.2.1,
                 by change s₁.stk (.inl .maskBits) = []; rw [hother₁ (.inl .maskBits) (by decide)]; exact hpre.2.2.1,
                 by change s₁.stk (.inl .maskBits1) = []; rw [hother₁ (.inl .maskBits1) (by decide)]; exact hpre.2.2.2.1,
                 by change s₁.stk (.inl .maskBits2) = []; rw [hother₁ (.inl .maskBits2) (by decide)]; exact hpre.2.2.2.2.1,
                 by change s₁.stk (.inl .idx1) = []; rw [hother₁ (.inl .idx1) (by decide)]; exact hpre.2.2.2.2.2.1,
                 by change s₁.stk (.inl .idx2) = []; rw [hother₁ (.inl .idx2) (by decide)]; exact hpre.2.2.2.2.2.2.1,
                 by change s₁.stk (.inl .w1) = []; rw [hother₁ (.inl .w1) (by decide)]; exact hpre.2.2.2.2.2.2.2.1,
                 by change s₁.stk (.inl .w2) = []; rw [hother₁ (.inl .w2) (by decide)]; exact hpre.2.2.2.2.2.2.2.2.1,
                 by change s₁.stk (.inl .boolAux1) = []; rw [hother₁ (.inl .boolAux1) (by decide)]; exact hpre.2.2.2.2.2.2.2.2.2.1,
                 by change s₁.stk (.inl .boolAux2) = []; rw [hother₁ (.inl .boolAux2) (by decide)]; exact hpre.2.2.2.2.2.2.2.2.2.2.1,
                 by change s₁.stk (.inr .srcAux) = []; rw [hother₁ (.inr .srcAux) (by decide)]; exact hpre.2.2.2.2.2.2.2.2.2.2.2⟩
              have hclean₁ : mainCleanStk s₁ :=
                ⟨hpre₁,
                 by change s₁.stk (.inl .inp) = []; rw [hother₁ (.inl .inp) (by decide)]; exact hinp,
                 by change s₁.stk (.inl .out) = []; rw [hother₁ (.inl .out) (by decide)]; exact hout,
                 by change s₁.stk (.inr .seg) = []; rw [hother₁ (.inr .seg) (by decide)]; exact hseg,
                 by change s₁.stk (.inr .segWork) = []; rw [hother₁ (.inr .segWork) (by decide)]; exact hsw,
                 by change s₁.stk (.inr .jiPrefixRev) = []; rw [hother₁ (.inr .jiPrefixRev) (by decide)]; exact hji⟩
              have hft : false = target := by simp [hji_t] at heq; exact heq.symm
              refine ⟨⟨hclean₁, by change (sstk s₁ .src).length ≤ M; rw [hsrc₁]; simp, ?_⟩, ?_⟩
              · change if false = true then _ else sstk s₁ .src = [] ∧ false = target
                rw [if_neg Bool.false_ne_true]
                exact ⟨hsrc₁, hft⟩
              · dsimp only [μMain, Act.eval]
                change (sstk s₁ .src).length + (if false = true then 1 else 0) < origμ
                rw [hsrc₁]; simp; omega)
            (fun _ _ => le_rfl)
        have hIteJI :
            Spec (.ite (fun r => r.flagJI)
                (.seq (clearS .src)
                  (.act (.load fun r => { r with flagFinal := false, flagLoopMain := false })))
                (.act .nop))
              afterJIPre
              (fun _ s' => invMain s' ∧ μMain s' < origμ)
              (fun _ => 4 + 2 * M) :=
          Spec.iteBounds
            (pre := afterJIPre)
            hClearLoad
            (Spec.weaken (Spec.act .nop)
              (fun _ _ => trivial)
              (fun s s' ⟨⟨hclean, hlen, hflm, hff, heq, horig⟩, hji_f⟩ heq_s => by
                change s' = s at heq_s; subst s'
                have hcie : checkInteriorAndEnd (sstk s .src) = target := by
                  simp [hji_f] at heq; exact heq
                refine ⟨⟨hclean, hlen, ?_⟩, by dsimp [μMain]; rw [if_pos hflm]; exact horig⟩
                rw [if_pos hflm]; exact ⟨hff, hcie⟩)
              (fun _ _ => le_rfl))
            _ (fun _ => 4 + 2 * M)
            (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
            (fun _ _ _ => by omega) (fun _ _ _ => by omega)
        have hCheckJI :
            Spec checkLangMulJIProg
              (fun s => afterReadPre s ∧ s.var.flagEnd = false)
              (fun s s₁ => (afterReadPre s ∧ s.var.flagEnd = false) ∧
                s₁.var.flagJI = checkLangMulJI (sstk s .seg) ∧
                s₁.var.flagLoopMain = s.var.flagLoopMain ∧
                s₁.var.flagFinal = s.var.flagFinal ∧
                sstk s₁ .seg = [] ∧ sstk s₁ .jiPrefixRev = [] ∧
                sstk s₁ .segWork = [] ∧ sstk s₁ .srcAux = [] ∧
                (∀ k : BoolStk, k ≠ .inp → k ≠ .out → bstk s₁ k = []) ∧
                bstk s₁ .inp = bstk s .inp ∧ bstk s₁ .out = bstk s .out ∧ sstk s₁ .src = sstk s .src)
              (fun s => 1024 * ((sstk s .seg).length + 1) ^ 5) :=
          Spec.weaken checkLangMulJIProg_spec
            (fun _ ⟨⟨hpre, _, _, hsw, hji, _⟩, _⟩ =>
              ⟨hpre.1, hpre.2.1, hpre.2.2.1, hpre.2.2.2.1, hpre.2.2.2.2.1,
               hpre.2.2.2.2.2.1, hpre.2.2.2.2.2.2.1, hpre.2.2.2.2.2.2.2.1,
               hpre.2.2.2.2.2.2.2.2.1, hpre.2.2.2.2.2.2.2.2.2.1,
               hpre.2.2.2.2.2.2.2.2.2.2.1, hpre.2.2.2.2.2.2.2.2.2.2.2, hsw, hji⟩)
            (fun _ _ hs hpost => ⟨hs, hpost⟩)
            (fun _ _ => le_rfl)
        refine Spec.weaken
          (Spec.seq hCheckJI hIteJI
            (fun s s₁ _ ⟨⟨⟨_, hinp, hout, _, _, hflm, hff, _, hsrc_le, hif⟩, hfe⟩,
                hfji₁, hflm₁, hff₁, hseg₁, hji₁, hsw₁, haux₁, hbools₁, hinp₁, hout₁, hsrc₁⟩ => by
              simp [hfe] at hif
              have hpre₁ : taggedPre s₁ :=
                ⟨hbools₁ _ (by decide) (by decide), hbools₁ _ (by decide) (by decide),
                 hbools₁ _ (by decide) (by decide), hbools₁ _ (by decide) (by decide),
                 hbools₁ _ (by decide) (by decide), hbools₁ _ (by decide) (by decide),
                 hbools₁ _ (by decide) (by decide), hbools₁ _ (by decide) (by decide),
                 hbools₁ _ (by decide) (by decide), hbools₁ _ (by decide) (by decide),
                 hbools₁ _ (by decide) (by decide), haux₁⟩
              refine ⟨⟨hpre₁, hinp₁.trans hinp, hout₁.trans hout, hseg₁, hsw₁, hji₁⟩,
                by rw [hsrc₁]; exact hsrc_le, hflm₁.trans hflm, hff₁.trans hff,
                by rw [hfji₁, hsrc₁]; exact hif.1, by rw [hsrc₁]; exact hif.2⟩)
            (totalTime := fun _ => 1028 * (M + 1) ^ 5)
            (fun s _ ⟨⟨_, _, _, _, _, _, _, hseg_le, _⟩, _⟩ _ => by
              have hpow : ((sstk s .seg).length + 1) ^ 5 ≤ (M + 1) ^ 5 :=
                Nat.pow_le_pow_left (by omega) 5
              omega))
          (fun _ hs => hs)
          (fun _ _ _ ⟨_, _, h⟩ => h)
          (fun _ _ => le_rfl)
      have hStepIte :
          Spec (.ite (fun r => r.flagEnd)
              (.seq (.seq (moveRevS .seg .srcAux) (moveRevS .srcAux .segWork))
                (.seq checkTaggedJProg
                  (.act (.load fun r => { r with flagFinal := r.flagJ, flagLoopMain := false }))))
              (.seq checkLangMulJIProg
                (.ite (fun r => r.flagJI)
                  (.seq (clearS .src)
                    (.act (.load fun r => { r with flagFinal := false, flagLoopMain := false })))
                  (.act .nop))))
            afterReadPre
            (fun _ s' => invMain s' ∧ μMain s' < origμ)
            (fun _ => 1029 * (M + 1) ^ 5) :=
        Spec.iteBounds
          (pre := afterReadPre)
          hTrueEnd
          hFalseCont
          _ (fun _ => 1029 * (M + 1) ^ 5)
          (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
          (fun _ _ _ => by omega) (fun _ _ _ => by omega)
      have hRead :
          Spec readSegUntilAProg
            (fun s => invMain s ∧ s.var.flagLoopMain = true ∧ μMain s = origμ)
            (fun s s₁ => (invMain s ∧ s.var.flagLoopMain = true ∧ μMain s = origμ) ∧
              sstk s₁ .srcAux = [] ∧
              (∀ j : StkId, j ≠ .inr .src → j ≠ .inr .srcAux → j ≠ .inr .seg → s₁.stk j = s.stk j) ∧
              (∃ cs, s₁.var = { s.var with curSrc := cs, flagEnd := s₁.var.flagEnd }) ∧
              match splitFirstA (sstk s .src) with
              | none => s₁.var.flagEnd = true ∧ sstk s₁ .seg = sstk s .src ∧ sstk s₁ .src = []
              | some (seg, rest) => s₁.var.flagEnd = false ∧ sstk s₁ .seg = seg ∧ sstk s₁ .src = rest)
            (fun s => 6 + 5 * (sstk s .src).length) :=
        Spec.weaken readSegUntilAProg_spec
          (fun _ ⟨⟨hclean, _⟩, _⟩ => ⟨hclean.1.2.2.2.2.2.2.2.2.2.2.2, hclean.2.2.2.1⟩)
          (fun _ _ hs hpost => ⟨hs, hpost⟩)
          (fun _ _ => le_rfl)
      refine Spec.weaken
        (Spec.seq hRead hStepIte
          (fun s s₁ _ ⟨⟨⟨⟨hpre, hinp, hout, _, hsw, hji⟩, hsrc_le, hif⟩, hflm, hμ⟩,
              haux₁, hother₁, ⟨_, hvar₁⟩, hmatch⟩ => by
            simp [hflm] at hif
            rcases hif with ⟨hff, hcie⟩
            have hpre₁ : taggedPre s₁ :=
              ⟨by change s₁.stk (.inl .word) = []; rw [hother₁ (.inl .word) (by decide) (by decide) (by decide)]; exact hpre.1,
               by change s₁.stk (.inl .maskCtr) = []; rw [hother₁ (.inl .maskCtr) (by decide) (by decide) (by decide)]; exact hpre.2.1,
               by change s₁.stk (.inl .maskBits) = []; rw [hother₁ (.inl .maskBits) (by decide) (by decide) (by decide)]; exact hpre.2.2.1,
               by change s₁.stk (.inl .maskBits1) = []; rw [hother₁ (.inl .maskBits1) (by decide) (by decide) (by decide)]; exact hpre.2.2.2.1,
               by change s₁.stk (.inl .maskBits2) = []; rw [hother₁ (.inl .maskBits2) (by decide) (by decide) (by decide)]; exact hpre.2.2.2.2.1,
               by change s₁.stk (.inl .idx1) = []; rw [hother₁ (.inl .idx1) (by decide) (by decide) (by decide)]; exact hpre.2.2.2.2.2.1,
               by change s₁.stk (.inl .idx2) = []; rw [hother₁ (.inl .idx2) (by decide) (by decide) (by decide)]; exact hpre.2.2.2.2.2.2.1,
               by change s₁.stk (.inl .w1) = []; rw [hother₁ (.inl .w1) (by decide) (by decide) (by decide)]; exact hpre.2.2.2.2.2.2.2.1,
               by change s₁.stk (.inl .w2) = []; rw [hother₁ (.inl .w2) (by decide) (by decide) (by decide)]; exact hpre.2.2.2.2.2.2.2.2.1,
               by change s₁.stk (.inl .boolAux1) = []; rw [hother₁ (.inl .boolAux1) (by decide) (by decide) (by decide)]; exact hpre.2.2.2.2.2.2.2.2.2.1,
               by change s₁.stk (.inl .boolAux2) = []; rw [hother₁ (.inl .boolAux2) (by decide) (by decide) (by decide)]; exact hpre.2.2.2.2.2.2.2.2.2.2.1,
               haux₁⟩
            refine ⟨hpre₁,
              by change s₁.stk (.inl .inp) = []; rw [hother₁ (.inl .inp) (by decide) (by decide) (by decide)]; exact hinp,
              by change s₁.stk (.inl .out) = []; rw [hother₁ (.inl .out) (by decide) (by decide) (by decide)]; exact hout,
              by change s₁.stk (.inr .segWork) = []; rw [hother₁ (.inr .segWork) (by decide) (by decide) (by decide)]; exact hsw,
              by change s₁.stk (.inr .jiPrefixRev) = []; rw [hother₁ (.inr .jiPrefixRev) (by decide) (by decide) (by decide)]; exact hji,
              by rw [hvar₁]; exact hflm, by rw [hvar₁]; exact hff, ?_⟩
            cases hsf : splitFirstA (sstk s .src) with
            | none =>
              rw [hsf] at hmatch
              rcases hmatch with ⟨hfe₁, hseg₁, hsrc₁⟩
              have hμ_pos : 0 < origμ := by
                rw [← hμ]; dsimp [μMain]; rw [if_pos hflm]; omega
              have hchk : checkTaggedJ (sstk s₁ .seg) = target := by
                rw [hseg₁, ← checkInteriorAndEnd_eq_none hsf, hcie]
              refine ⟨by rw [hseg₁]; exact hsrc_le, by rw [hsrc₁]; simp, ?_⟩
              simp [hfe₁, hsrc₁, hchk, hμ_pos]
            | some p =>
              rcases p with ⟨seg, rest'⟩
              rw [hsf] at hmatch
              rcases hmatch with ⟨hfe₁, hseg₁, hsrc₁⟩
              have hsplit_eq : sstk s .src = seg ++ [.a] ++ rest' := (splitFirstA_some hsf).2
              have hlt : rest'.length < (sstk s .src).length := splitFirstA_snd_length_lt hsf
              have hseg_le : seg.length ≤ M := by
                have := congrArg List.length hsplit_eq; simp at this; omega
              have hrest_le : rest'.length ≤ M := by omega
              have hlt_μ : rest'.length + 1 < origμ := by
                rw [← hμ]; dsimp [μMain]; rw [if_pos hflm]; omega
              have hcie' : (!checkLangMulJI seg && checkInteriorAndEnd rest') = target := by
                rw [← checkInteriorAndEnd_eq_some hsf, hcie]
              refine ⟨by rw [hseg₁]; exact hseg_le, by rw [hsrc₁]; exact hrest_le, ?_⟩
              simp [hfe₁, hseg₁, hsrc₁, hcie', hlt_μ])
          (totalTime := fun _ => bodyB)
          (fun _ _ ⟨⟨_, hsrc_le, _⟩, _⟩ _ => by
            dsimp only [bodyB]; omega))
        (fun _ hs => hs)
        (fun _ _ _ ⟨_, _, h⟩ => h)
        (fun _ _ => le_rfl)
    exact ⟨fun m emb next hcomp s hs =>
      let ⟨rf, hok, heval⟩ := (hFor (μMain s)).run m emb next hcomp s ⟨hs.1, hs.2, rfl⟩
      ⟨rf, hok, heval⟩⟩
  exact Spec.while invMain μMain (fun s s' => invMain s' ∧ μMain s' < μMain s)
    (fun _ s' => mainCleanStk s' ∧ sstk s' .src = [] ∧ s'.var.flagFinal = target)
    (fun _ => bodyB) (fun s => 1 + (bodyB + 1) * μMain s)
    hBodyMain
    (fun s s' _ _ ⟨hinv', hμ⟩ => by
      refine ⟨hinv', hμ, fun _ h => h, ?_⟩
      have hmul : (bodyB + 1) * μMain s' + (bodyB + 1) ≤ (bodyB + 1) * μMain s := by
        rw [← Nat.mul_succ]
        exact Nat.mul_le_mul_left _ hμ
      omega)
    (fun s ⟨hclean, _, hif⟩ hc => by
      simp [hc] at hif
      exact ⟨⟨hclean, hif.1, hif.2⟩, by omega⟩)

private noncomputable def mainProg_spec (w : List Bin) :
    Spec mainProg
      (fun s => bstk s .inp = w ∧ ∀ k : StkId, k ≠ .inl .inp → s.stk k = [])
      (fun _ s' =>
        s'.var = default ∧
        bstk s' .out = [decEndpointBinary w] ∧
        ∀ k : StkId, k ≠ .inl .out → s'.stk k = [])
      (fun _ => 4095 * (w.length + 1) ^ 6) := by
  let M : ℕ := w.length
  have hpow1 : 1 ≤ (M + 1) ^ 6 := Nat.one_le_pow _ _ (by omega)
  have hpowM : M + 1 ≤ (M + 1) ^ 6 := Nat.le_self_pow (by decide) _
  have hpow46 : (M + 1) ^ 4 ≤ (M + 1) ^ 6 := Nat.pow_le_pow_right (by omega) (by decide)
  let afterDecodePre : EpState → Prop := fun s =>
    mainCleanStk s ∧ (sstk s .src).length ≤ M ∧
    match decodeHMap w with
    | none => s.var.flagHMap = false ∧ sstk s .src = []
    | some u => s.var.flagHMap = true ∧ sstk s .src = u
  let afterMidPre : EpState → Prop := fun s =>
    mainCleanStk s ∧ sstk s .src = [] ∧ s.var.flagFinal = decEndpointBinary w
  let bodyMain : EpProg :=
    .seq readSegUntilAProg
      (.ite (fun r => r.flagEnd)
        (.seq (.seq (moveRevS .seg .srcAux) (moveRevS .srcAux .segWork))
          (.seq checkTaggedJProg
            (.act (.load fun r => { r with flagFinal := r.flagJ, flagLoopMain := false }))))
        (.seq checkLangMulJIProg
          (.ite (fun r => r.flagJI)
            (.seq (clearS .src)
              (.act (.load fun r => { r with flagFinal := false, flagLoopMain := false })))
            (.act .nop))))
  let middleIte : EpProg :=
    .ite (fun r => !r.flagHMap)
      (.act (.load fun r => { r with flagFinal := false }))
      (.seq readSegUntilAProg
        (.ite (fun r => r.flagEnd)
          (.seq (clearS .seg)
            (.act (.load fun r => { r with flagFinal := false })))
          (.seq (.seq (moveRevS .seg .srcAux) (moveRevS .srcAux .segWork))
            (.seq checkTaggedIProg
              (.ite (fun r => !r.flagI)
                (.seq (clearS .src)
                  (.act (.load fun r => { r with flagFinal := false })))
                (.seq (.act (.load fun r => { r with flagFinal := true, flagLoopMain := true }))
                  (.while (fun r => r.flagLoopMain) bodyMain)))))))
  have hMid : Spec middleIte afterDecodePre (fun _ s' => afterMidPre s') (fun _ => 2048 * (M + 1) ^ 6) := by
    let hasU : EpState → Prop := fun s =>
      mainCleanStk s ∧ (sstk s .src).length ≤ M ∧ decodeHMap w = some (sstk s .src)
    let afterReadU : EpState → Prop := fun s =>
      taggedPre s ∧ bstk s .inp = [] ∧ bstk s .out = [] ∧
      sstk s .segWork = [] ∧ sstk s .jiPrefixRev = [] ∧
      (sstk s .seg).length ≤ M ∧ (sstk s .src).length ≤ M ∧
      if s.var.flagEnd then
        sstk s .src = [] ∧ decEndpointBinary w = false
      else
        decEndpointBinary w = (checkTaggedI (sstk s .seg) && checkInteriorAndEnd (sstk s .src))
    have hClearEnd :
        Spec (.seq (clearS .seg) (.act (.load fun r => { r with flagFinal := false })))
          (fun s => afterReadU s ∧ s.var.flagEnd = true)
          (fun _ s' => afterMidPre s')
          (fun _ => 3 + 2 * M) := by
      have hcSeg :
          Spec (clearS .seg)
            (fun s => afterReadU s ∧ s.var.flagEnd = true)
            (fun s s₁ => (afterReadU s ∧ s.var.flagEnd = true) ∧
              sstk s₁ .seg = [] ∧
              (∀ j, j ≠ .inr .seg → s₁.stk j = s.stk j) ∧
              s₁.var = { s.var with curSrc := none })
            (fun s => 2 + 2 * (sstk s .seg).length) :=
        Spec.weaken (clearS_spec .seg) (fun _ _ => trivial) (fun _ _ hs h => ⟨hs, h⟩) (fun _ _ => le_rfl)
      refine Spec.weaken
        (Spec.seq hcSeg (Spec.act (K := StkId) (Γ := StkAlpha) _)
          (fun _ _ _ _ => trivial)
          (totalTime := fun _ => 3 + 2 * M)
          (fun s _ ⟨⟨_, _, _, _, _, hseg_le, _⟩, _⟩ _ => by omega))
        (fun _ hs => hs)
        (fun s s₂ _ ⟨s₁, ⟨⟨⟨hpre, hinp, hout, hsw, hji, _, _, hif⟩, hfe⟩,
            hseg₁, hother₁, _⟩, hs₂⟩ => by
          subst hs₂
          simp [hfe] at hif
          rcases hif with ⟨hsrc, hdec⟩
          have hpre₁ : taggedPre s₁ :=
            ⟨by change s₁.stk (.inl .word) = []; rw [hother₁ (.inl .word) (by decide)]; exact hpre.1,
             by change s₁.stk (.inl .maskCtr) = []; rw [hother₁ (.inl .maskCtr) (by decide)]; exact hpre.2.1,
             by change s₁.stk (.inl .maskBits) = []; rw [hother₁ (.inl .maskBits) (by decide)]; exact hpre.2.2.1,
             by change s₁.stk (.inl .maskBits1) = []; rw [hother₁ (.inl .maskBits1) (by decide)]; exact hpre.2.2.2.1,
             by change s₁.stk (.inl .maskBits2) = []; rw [hother₁ (.inl .maskBits2) (by decide)]; exact hpre.2.2.2.2.1,
             by change s₁.stk (.inl .idx1) = []; rw [hother₁ (.inl .idx1) (by decide)]; exact hpre.2.2.2.2.2.1,
             by change s₁.stk (.inl .idx2) = []; rw [hother₁ (.inl .idx2) (by decide)]; exact hpre.2.2.2.2.2.2.1,
             by change s₁.stk (.inl .w1) = []; rw [hother₁ (.inl .w1) (by decide)]; exact hpre.2.2.2.2.2.2.2.1,
             by change s₁.stk (.inl .w2) = []; rw [hother₁ (.inl .w2) (by decide)]; exact hpre.2.2.2.2.2.2.2.2.1,
             by change s₁.stk (.inl .boolAux1) = []; rw [hother₁ (.inl .boolAux1) (by decide)]; exact hpre.2.2.2.2.2.2.2.2.2.1,
             by change s₁.stk (.inl .boolAux2) = []; rw [hother₁ (.inl .boolAux2) (by decide)]; exact hpre.2.2.2.2.2.2.2.2.2.2.1,
             by change s₁.stk (.inr .srcAux) = []; rw [hother₁ (.inr .srcAux) (by decide)]; exact hpre.2.2.2.2.2.2.2.2.2.2.2⟩
          have hclean₁ : mainCleanStk s₁ :=
            ⟨hpre₁,
             by change s₁.stk (.inl .inp) = []; rw [hother₁ (.inl .inp) (by decide)]; exact hinp,
             by change s₁.stk (.inl .out) = []; rw [hother₁ (.inl .out) (by decide)]; exact hout,
             hseg₁,
             by change s₁.stk (.inr .segWork) = []; rw [hother₁ (.inr .segWork) (by decide)]; exact hsw,
             by change s₁.stk (.inr .jiPrefixRev) = []; rw [hother₁ (.inr .jiPrefixRev) (by decide)]; exact hji⟩
          refine ⟨hclean₁,
            by change s₁.stk (.inr .src) = []; rw [hother₁ (.inr .src) (by decide)]; exact hsrc,
            by dsimp [Act.eval]; rw [hdec]⟩)
        (fun _ _ => le_rfl)
    have hHasSeg0 :
        Spec (.seq (.seq (moveRevS .seg .srcAux) (moveRevS .srcAux .segWork))
            (.seq checkTaggedIProg
              (.ite (fun r => !r.flagI)
                (.seq (clearS .src)
                  (.act (.load fun r => { r with flagFinal := false })))
                (.seq (.act (.load fun r => { r with flagFinal := true, flagLoopMain := true }))
                  (.while (fun r => r.flagLoopMain) bodyMain)))))
          (fun s => afterReadU s ∧ s.var.flagEnd = false)
          (fun _ s' => afterMidPre s')
          (fun _ => 2000 * (M + 1) ^ 6) := by
      let afterCheckIPre : EpState → Prop := fun s =>
        mainCleanStk s ∧ (sstk s .src).length ≤ M ∧
        decEndpointBinary w = (s.var.flagI && checkInteriorAndEnd (sstk s .src))
      have hClearSrcI :
          Spec (.seq (clearS .src) (.act (.load fun r => { r with flagFinal := false })))
            (fun s => afterCheckIPre s ∧ (!s.var.flagI) = true)
            (fun _ s' => afterMidPre s')
            (fun _ => 3 + 2 * M) := by
        have hcSrc :
            Spec (clearS .src)
              (fun s => afterCheckIPre s ∧ (!s.var.flagI) = true)
              (fun s s₁ => (afterCheckIPre s ∧ (!s.var.flagI) = true) ∧
                sstk s₁ .src = [] ∧
                (∀ j, j ≠ .inr .src → s₁.stk j = s.stk j) ∧
                s₁.var = { s.var with curSrc := none })
              (fun s => 2 + 2 * (sstk s .src).length) :=
          Spec.weaken (clearS_spec .src) (fun _ _ => trivial) (fun _ _ hs h => ⟨hs, h⟩) (fun _ _ => le_rfl)
        refine Spec.weaken
          (Spec.seq hcSrc (Spec.act (K := StkId) (Γ := StkAlpha) _)
            (fun _ _ _ _ => trivial)
            (totalTime := fun _ => 3 + 2 * M)
            (fun s _ ⟨⟨_, hsrc_le, _⟩, _⟩ _ => by omega))
          (fun _ hs => hs)
          (fun s s₂ _ ⟨s₁, ⟨⟨⟨⟨hpre, hinp, hout, hseg, hsw, hji⟩, _, hdec⟩, hni⟩,
              hsrc₁, hother₁, _⟩, hs₂⟩ => by
            subst hs₂
            have hfi_f : s.var.flagI = false := by cases h : s.var.flagI <;> simp [h] at hni ⊢
            have hpre₁ : taggedPre s₁ :=
              ⟨by change s₁.stk (.inl .word) = []; rw [hother₁ (.inl .word) (by decide)]; exact hpre.1,
               by change s₁.stk (.inl .maskCtr) = []; rw [hother₁ (.inl .maskCtr) (by decide)]; exact hpre.2.1,
               by change s₁.stk (.inl .maskBits) = []; rw [hother₁ (.inl .maskBits) (by decide)]; exact hpre.2.2.1,
               by change s₁.stk (.inl .maskBits1) = []; rw [hother₁ (.inl .maskBits1) (by decide)]; exact hpre.2.2.2.1,
               by change s₁.stk (.inl .maskBits2) = []; rw [hother₁ (.inl .maskBits2) (by decide)]; exact hpre.2.2.2.2.1,
               by change s₁.stk (.inl .idx1) = []; rw [hother₁ (.inl .idx1) (by decide)]; exact hpre.2.2.2.2.2.1,
               by change s₁.stk (.inl .idx2) = []; rw [hother₁ (.inl .idx2) (by decide)]; exact hpre.2.2.2.2.2.2.1,
               by change s₁.stk (.inl .w1) = []; rw [hother₁ (.inl .w1) (by decide)]; exact hpre.2.2.2.2.2.2.2.1,
               by change s₁.stk (.inl .w2) = []; rw [hother₁ (.inl .w2) (by decide)]; exact hpre.2.2.2.2.2.2.2.2.1,
               by change s₁.stk (.inl .boolAux1) = []; rw [hother₁ (.inl .boolAux1) (by decide)]; exact hpre.2.2.2.2.2.2.2.2.2.1,
               by change s₁.stk (.inl .boolAux2) = []; rw [hother₁ (.inl .boolAux2) (by decide)]; exact hpre.2.2.2.2.2.2.2.2.2.2.1,
               by change s₁.stk (.inr .srcAux) = []; rw [hother₁ (.inr .srcAux) (by decide)]; exact hpre.2.2.2.2.2.2.2.2.2.2.2⟩
            have hclean₁ : mainCleanStk s₁ :=
              ⟨hpre₁,
               by change s₁.stk (.inl .inp) = []; rw [hother₁ (.inl .inp) (by decide)]; exact hinp,
               by change s₁.stk (.inl .out) = []; rw [hother₁ (.inl .out) (by decide)]; exact hout,
               by change s₁.stk (.inr .seg) = []; rw [hother₁ (.inr .seg) (by decide)]; exact hseg,
               by change s₁.stk (.inr .segWork) = []; rw [hother₁ (.inr .segWork) (by decide)]; exact hsw,
               by change s₁.stk (.inr .jiPrefixRev) = []; rw [hother₁ (.inr .jiPrefixRev) (by decide)]; exact hji⟩
            refine ⟨hclean₁, hsrc₁, by simp [Act.eval, hdec, hfi_f]⟩)
          (fun _ _ => le_rfl)
      have hRunLoop :
          Spec (.seq (.act (.load fun r => { r with flagFinal := true, flagLoopMain := true }))
              (.while (fun r => r.flagLoopMain) bodyMain))
            (fun s => afterCheckIPre s ∧ (!s.var.flagI) = false)
            (fun _ s' => afterMidPre s')
            (fun _ => 1054 * (M + 1) ^ 6) := by
        have hLoadMain :
            Spec (.act (.load fun r => { r with flagFinal := true, flagLoopMain := true }))
              (fun s => afterCheckIPre s ∧ (!s.var.flagI) = false)
              (fun s s₁ => s₁ = (Act.load (K := StkId) (Γ := StkAlpha)
                  fun r => { r with flagFinal := true, flagLoopMain := true }).eval s ∧
                afterCheckIPre s ∧ (!s.var.flagI) = false)
              (fun _ => 1) :=
          Spec.weaken (Spec.act (K := StkId) (Γ := StkAlpha) _) (fun _ _ => trivial)
            (fun _ _ hs heq => ⟨heq, hs⟩) (fun _ _ => le_rfl)
        exact Spec.weaken
          (Spec.seq hLoadMain (mainLoopProg_spec (decEndpointBinary w) M)
            (fun s s₁ _ ⟨hs₁, ⟨hclean, hsrc_le, hdec⟩, hni⟩ => by
              subst hs₁
              have hfi_t : s.var.flagI = true := by cases h : s.var.flagI <;> simp [h] at hni ⊢
              refine ⟨hclean, hsrc_le, ?_⟩
              simp [Act.eval, hdec, hfi_t])
            (totalTime := fun _ => 1054 * (M + 1) ^ 6)
            (fun s s₁ ⟨⟨_, hsrc_le, _⟩, _⟩ ⟨hs₁, _⟩ => by
              subst hs₁
              have hpow15 : 1 ≤ (M + 1) ^ 5 := Nat.one_le_pow _ _ (by omega)
              have hle : (sstk s .src).length + 1 ≤ M + 1 := by omega
              have hmul : (1050 * (M + 1) ^ 5 + 1) * ((sstk s .src).length + 1) ≤
                  (1051 * (M + 1) ^ 5) * (M + 1) :=
                Nat.mul_le_mul (by omega) hle
              have hpow : (1051 * (M + 1) ^ 5) * (M + 1) = 1051 * (M + 1) ^ 6 := by
                rw [Nat.mul_assoc, ← Nat.pow_succ]
              dsimp only [Act.eval]
              change 1 + (1 + (1050 * (M + 1) ^ 5 + 1) * ((sstk s .src).length + if true = true then 1 else 0)) ≤ 1054 * (M + 1) ^ 6
              rw [if_pos rfl]
              omega))
          (fun _ hs => hs)
          (fun _ _ _ ⟨_, _, h⟩ => h)
          (fun _ _ => le_rfl)
      have hIteFlagI :
          Spec (.ite (fun r => !r.flagI)
              (.seq (clearS .src) (.act (.load fun r => { r with flagFinal := false })))
              (.seq (.act (.load fun r => { r with flagFinal := true, flagLoopMain := true }))
                (.while (fun r => r.flagLoopMain) bodyMain)))
            afterCheckIPre
            (fun _ s' => afterMidPre s')
            (fun _ => 1055 * (M + 1) ^ 6) :=
        Spec.iteBounds
          (pre := afterCheckIPre)
          hClearSrcI
          hRunLoop
          _ (fun _ => 1055 * (M + 1) ^ 6)
          (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
          (fun _ _ _ => by omega) (fun _ _ _ => by omega)
      let afterMoveIPre : EpState → Prop := fun s =>
        taggedPre s ∧ bstk s .inp = [] ∧ bstk s .out = [] ∧
        sstk s .seg = [] ∧ sstk s .jiPrefixRev = [] ∧
        (sstk s .segWork).length ≤ M ∧ (sstk s .src).length ≤ M ∧
        decEndpointBinary w = (checkTaggedI (sstk s .segWork) && checkInteriorAndEnd (sstk s .src))
      have hCheckIte :
          Spec (.seq checkTaggedIProg
              (.ite (fun r => !r.flagI)
                (.seq (clearS .src) (.act (.load fun r => { r with flagFinal := false })))
                (.seq (.act (.load fun r => { r with flagFinal := true, flagLoopMain := true }))
                  (.while (fun r => r.flagLoopMain) bodyMain))))
            afterMoveIPre
            (fun _ s' => afterMidPre s')
            (fun _ => 1320 * (M + 1) ^ 6) := by
        have hi : Spec checkTaggedIProg afterMoveIPre
            (fun s s₁ =>
              afterMoveIPre s ∧
              s₁.var.flagI = checkTaggedI (sstk s .segWork) ∧
              s₁.var.flagLoopMain = s.var.flagLoopMain ∧
              s₁.var.flagFinal = s.var.flagFinal ∧
              s₁.var.flagLoopJI = s.var.flagLoopJI ∧
              s₁.var.flagJI = s.var.flagJI ∧
              s₁.var.flagJ = s.var.flagJ ∧
              s₁.var.flagEnd = s.var.flagEnd ∧
              s₁.var.flagHMap = s.var.flagHMap ∧
              taggedFrame s s₁)
            (fun s => 256 * ((sstk s .segWork).length + 1) ^ 4) :=
          Spec.weaken checkTaggedIProg_spec_full
            (fun _ hs => hs.1) (fun _ _ hs hpost => ⟨hs, hpost⟩) (fun _ _ => le_rfl)
        refine Spec.weaken
          (Spec.seq hi hIteFlagI
            (fun s s₁ _ ⟨⟨hpre, hinp, hout, hseg, hji, _, hsrc_le, hdec⟩,
                hfi₁, _, _, _, _, _, _, _, ⟨hsw₁, hbools₁, hinp₁, hout₁, hsrcs₁⟩⟩ => by
              have hpre₁ : taggedPre s₁ :=
                ⟨hbools₁ _ (by decide) (by decide), hbools₁ _ (by decide) (by decide),
                 hbools₁ _ (by decide) (by decide), hbools₁ _ (by decide) (by decide),
                 hbools₁ _ (by decide) (by decide), hbools₁ _ (by decide) (by decide),
                 hbools₁ _ (by decide) (by decide), hbools₁ _ (by decide) (by decide),
                 hbools₁ _ (by decide) (by decide), hbools₁ _ (by decide) (by decide),
                 hbools₁ _ (by decide) (by decide), by rw [hsrcs₁ .srcAux (by decide), hpre.2.2.2.2.2.2.2.2.2.2.2]⟩
              have hclean₁ : mainCleanStk s₁ :=
                ⟨hpre₁, hinp₁.trans hinp, hout₁.trans hout,
                 by rw [hsrcs₁ .seg (by decide), hseg],
                 hsw₁,
                 by rw [hsrcs₁ .jiPrefixRev (by decide), hji]⟩
              refine ⟨hclean₁, by rw [hsrcs₁ .src (by decide)]; exact hsrc_le,
                by rw [hfi₁, hsrcs₁ .src (by decide)]; exact hdec⟩)
            (totalTime := fun _ => 1320 * (M + 1) ^ 6)
            (fun s _ ⟨_, _, _, _, _, hsw_le, _⟩ _ => by
              have hpow : ((sstk s .segWork).length + 1) ^ 4 ≤ (M + 1) ^ 4 :=
                Nat.pow_le_pow_left (by omega) 4
              omega))
          (fun _ hs => hs)
          (fun _ _ _ ⟨_, _, h⟩ => h)
          (fun _ _ => le_rfl)
      have hMoveI :
          Spec (.seq (moveRevS .seg .srcAux) (moveRevS .srcAux .segWork))
            (fun s => afterReadU s ∧ s.var.flagEnd = false)
            (fun s s₁ => (afterReadU s ∧ s.var.flagEnd = false) ∧
              sstk s₁ .seg = [] ∧ sstk s₁ .srcAux = [] ∧ sstk s₁ .segWork = sstk s .seg ∧
              (∀ j : StkId, j ≠ .inr .seg → j ≠ .inr .srcAux → j ≠ .inr .segWork → s₁.stk j = s.stk j) ∧
              s₁.var = { s.var with curSrc := none })
            (fun s => 4 + 6 * (sstk s .seg).length) :=
        Spec.weaken moveSegToWorkProg_spec
          (fun _ ⟨⟨hpre, _, _, hsw, _⟩, _⟩ => ⟨hpre.2.2.2.2.2.2.2.2.2.2.2, hsw⟩)
          (fun _ _ hs hpost => ⟨hs, hpost⟩)
          (fun _ _ => le_rfl)
      refine Spec.weaken
        (Spec.seq hMoveI hCheckIte
          (fun s s₁ _ ⟨⟨⟨hpre, hinp, hout, _, hji, hseg_le, hsrc_le, hif⟩, hfe⟩,
              hseg₁, haux₁, hsw₁, hother₁, _⟩ => by
            simp [hfe] at hif
            have hpre₁ : taggedPre s₁ := by
              refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, haux₁⟩
              · change s₁.stk (.inl .word) = []; rw [hother₁ (.inl .word) (by decide) (by decide) (by decide)]; exact hpre.1
              · change s₁.stk (.inl .maskCtr) = []; rw [hother₁ (.inl .maskCtr) (by decide) (by decide) (by decide)]; exact hpre.2.1
              · change s₁.stk (.inl .maskBits) = []; rw [hother₁ (.inl .maskBits) (by decide) (by decide) (by decide)]; exact hpre.2.2.1
              · change s₁.stk (.inl .maskBits1) = []; rw [hother₁ (.inl .maskBits1) (by decide) (by decide) (by decide)]; exact hpre.2.2.2.1
              · change s₁.stk (.inl .maskBits2) = []; rw [hother₁ (.inl .maskBits2) (by decide) (by decide) (by decide)]; exact hpre.2.2.2.2.1
              · change s₁.stk (.inl .idx1) = []; rw [hother₁ (.inl .idx1) (by decide) (by decide) (by decide)]; exact hpre.2.2.2.2.2.1
              · change s₁.stk (.inl .idx2) = []; rw [hother₁ (.inl .idx2) (by decide) (by decide) (by decide)]; exact hpre.2.2.2.2.2.2.1
              · change s₁.stk (.inl .w1) = []; rw [hother₁ (.inl .w1) (by decide) (by decide) (by decide)]; exact hpre.2.2.2.2.2.2.2.1
              · change s₁.stk (.inl .w2) = []; rw [hother₁ (.inl .w2) (by decide) (by decide) (by decide)]; exact hpre.2.2.2.2.2.2.2.2.1
              · change s₁.stk (.inl .boolAux1) = []; rw [hother₁ (.inl .boolAux1) (by decide) (by decide) (by decide)]; exact hpre.2.2.2.2.2.2.2.2.2.1
              · change s₁.stk (.inl .boolAux2) = []; rw [hother₁ (.inl .boolAux2) (by decide) (by decide) (by decide)]; exact hpre.2.2.2.2.2.2.2.2.2.2.1
            have hsrc₁ : sstk s₁ .src = sstk s .src := hother₁ (.inr .src) (by decide) (by decide) (by decide)
            refine ⟨hpre₁,
              by change s₁.stk (.inl .inp) = []; rw [hother₁ (.inl .inp) (by decide) (by decide) (by decide)]; exact hinp,
              by change s₁.stk (.inl .out) = []; rw [hother₁ (.inl .out) (by decide) (by decide) (by decide)]; exact hout,
              hseg₁,
              by change s₁.stk (.inr .jiPrefixRev) = []; rw [hother₁ (.inr .jiPrefixRev) (by decide) (by decide) (by decide)]; exact hji,
              by rw [hsw₁]; exact hseg_le, by rw [hsrc₁]; exact hsrc_le,
              by rw [hsw₁, hsrc₁]; exact hif⟩)
          (totalTime := fun _ => 2000 * (M + 1) ^ 6)
          (fun s _ ⟨⟨_, _, _, _, _, hseg_le, _⟩, _⟩ _ => by omega))
        (fun _ hs => hs)
        (fun _ _ _ ⟨_, _, h⟩ => h)
        (fun _ _ => le_rfl)
    have hIteEnd :
        Spec (.ite (fun r => r.flagEnd)
            (.seq (clearS .seg) (.act (.load fun r => { r with flagFinal := false })))
            (.seq (.seq (moveRevS .seg .srcAux) (moveRevS .srcAux .segWork))
              (.seq checkTaggedIProg
                (.ite (fun r => !r.flagI)
                  (.seq (clearS .src) (.act (.load fun r => { r with flagFinal := false })))
                  (.seq (.act (.load fun r => { r with flagFinal := true, flagLoopMain := true }))
                    (.while (fun r => r.flagLoopMain) bodyMain))))))
          afterReadU
          (fun _ s' => afterMidPre s')
          (fun _ => 2001 * (M + 1) ^ 6) :=
      Spec.iteBounds
        (pre := afterReadU)
        hClearEnd
        hHasSeg0
        _ (fun _ => 2001 * (M + 1) ^ 6)
        (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
        (fun _ _ _ => by omega) (fun _ _ _ => by omega)
    have hReadU :
        Spec readSegUntilAProg
          hasU
          (fun s s₁ => hasU s ∧
            sstk s₁ .srcAux = [] ∧
            (∀ j : StkId, j ≠ .inr .src → j ≠ .inr .srcAux → j ≠ .inr .seg → s₁.stk j = s.stk j) ∧
            (∃ cs, s₁.var = { s.var with curSrc := cs, flagEnd := s₁.var.flagEnd }) ∧
            match splitFirstA (sstk s .src) with
            | none => s₁.var.flagEnd = true ∧ sstk s₁ .seg = sstk s .src ∧ sstk s₁ .src = []
            | some (seg, rest) => s₁.var.flagEnd = false ∧ sstk s₁ .seg = seg ∧ sstk s₁ .src = rest)
          (fun s => 6 + 5 * (sstk s .src).length) :=
      Spec.weaken readSegUntilAProg_spec
        (fun _ ⟨hclean, _⟩ => ⟨hclean.1.2.2.2.2.2.2.2.2.2.2.2, hclean.2.2.2.1⟩)
        (fun _ _ hs hpost => ⟨hs, hpost⟩)
        (fun _ _ => le_rfl)
    have hFalseHMap :
        Spec (.seq readSegUntilAProg
            (.ite (fun r => r.flagEnd)
              (.seq (clearS .seg) (.act (.load fun r => { r with flagFinal := false })))
              (.seq (.seq (moveRevS .seg .srcAux) (moveRevS .srcAux .segWork))
                (.seq checkTaggedIProg
                  (.ite (fun r => !r.flagI)
                    (.seq (clearS .src) (.act (.load fun r => { r with flagFinal := false })))
                    (.seq (.act (.load fun r => { r with flagFinal := true, flagLoopMain := true }))
                      (.while (fun r => r.flagLoopMain) bodyMain)))))))
          hasU
          (fun _ s' => afterMidPre s')
          (fun _ => 2040 * (M + 1) ^ 6) :=
      Spec.weaken
        (Spec.seq hReadU hIteEnd
          (fun s s₁ _ ⟨⟨⟨hpre, hinp, hout, _, hsw, hji⟩, hsrc_le, hdec⟩,
              haux₁, hother₁, _, hmatch⟩ => by
            have hdec_eq : decEndpointBinary w = checkEndpointSource (sstk s .src) := by
              unfold decEndpointBinary
              rw [hdec]
            have hpre₁ : taggedPre s₁ :=
              ⟨by change s₁.stk (.inl .word) = []; rw [hother₁ (.inl .word) (by decide) (by decide) (by decide)]; exact hpre.1,
               by change s₁.stk (.inl .maskCtr) = []; rw [hother₁ (.inl .maskCtr) (by decide) (by decide) (by decide)]; exact hpre.2.1,
               by change s₁.stk (.inl .maskBits) = []; rw [hother₁ (.inl .maskBits) (by decide) (by decide) (by decide)]; exact hpre.2.2.1,
               by change s₁.stk (.inl .maskBits1) = []; rw [hother₁ (.inl .maskBits1) (by decide) (by decide) (by decide)]; exact hpre.2.2.2.1,
               by change s₁.stk (.inl .maskBits2) = []; rw [hother₁ (.inl .maskBits2) (by decide) (by decide) (by decide)]; exact hpre.2.2.2.2.1,
               by change s₁.stk (.inl .idx1) = []; rw [hother₁ (.inl .idx1) (by decide) (by decide) (by decide)]; exact hpre.2.2.2.2.2.1,
               by change s₁.stk (.inl .idx2) = []; rw [hother₁ (.inl .idx2) (by decide) (by decide) (by decide)]; exact hpre.2.2.2.2.2.2.1,
               by change s₁.stk (.inl .w1) = []; rw [hother₁ (.inl .w1) (by decide) (by decide) (by decide)]; exact hpre.2.2.2.2.2.2.2.1,
               by change s₁.stk (.inl .w2) = []; rw [hother₁ (.inl .w2) (by decide) (by decide) (by decide)]; exact hpre.2.2.2.2.2.2.2.2.1,
               by change s₁.stk (.inl .boolAux1) = []; rw [hother₁ (.inl .boolAux1) (by decide) (by decide) (by decide)]; exact hpre.2.2.2.2.2.2.2.2.2.1,
               by change s₁.stk (.inl .boolAux2) = []; rw [hother₁ (.inl .boolAux2) (by decide) (by decide) (by decide)]; exact hpre.2.2.2.2.2.2.2.2.2.2.1,
               haux₁⟩
            refine ⟨hpre₁,
              by change s₁.stk (.inl .inp) = []; rw [hother₁ (.inl .inp) (by decide) (by decide) (by decide)]; exact hinp,
              by change s₁.stk (.inl .out) = []; rw [hother₁ (.inl .out) (by decide) (by decide) (by decide)]; exact hout,
              by change s₁.stk (.inr .segWork) = []; rw [hother₁ (.inr .segWork) (by decide) (by decide) (by decide)]; exact hsw,
              by change s₁.stk (.inr .jiPrefixRev) = []; rw [hother₁ (.inr .jiPrefixRev) (by decide) (by decide) (by decide)]; exact hji,
              ?_⟩
            cases hsf : splitFirstA (sstk s .src) with
            | none =>
              rw [hsf] at hmatch
              rcases hmatch with ⟨hfe₁, hseg₁, hsrc₁⟩
              have hdec_f : decEndpointBinary w = false := by
                rw [hdec_eq]; unfold checkEndpointSource; rw [hsf]
              refine ⟨by rw [hseg₁]; exact hsrc_le, by rw [hsrc₁]; simp, ?_⟩
              simp [hfe₁, hsrc₁, hdec_f]
            | some p =>
              rcases p with ⟨seg, rest'⟩
              rw [hsf] at hmatch
              rcases hmatch with ⟨hfe₁, hseg₁, hsrc₁⟩
              have hsplit_eq : sstk s .src = seg ++ [.a] ++ rest' := (splitFirstA_some hsf).2
              have hlen_sp := congrArg List.length hsplit_eq
              simp only [List.length_append, List.length_singleton] at hlen_sp
              have hdec_t : decEndpointBinary w = (checkTaggedI seg && checkInteriorAndEnd rest') := by
                rw [hdec_eq]; unfold checkEndpointSource; rw [hsf]
              refine ⟨by rw [hseg₁]; omega, by rw [hsrc₁]; omega, ?_⟩
              simp [hfe₁, hseg₁, hsrc₁, hdec_t])
          (totalTime := fun _ => 2040 * (M + 1) ^ 6)
          (fun _ _ ⟨_, hsrc_le, _⟩ _ => by omega))
        (fun _ hs => hs)
        (fun _ _ _ ⟨_, _, h⟩ => h)
        (fun _ _ => le_rfl)
    refine Spec.iteBounds
      (pre := afterDecodePre)
      (Spec.weaken (Spec.act (K := StkId) (Γ := StkAlpha) _)
        (fun _ _ => trivial)
        (fun s s' ⟨⟨hclean, _, hmatch⟩, hc⟩ heq => by
          subst heq
          have hfh : s.var.flagHMap = false := by
            cases h : s.var.flagHMap <;> simp [h] at hc ⊢
          cases hdec : decodeHMap w with
          | none =>
            rw [hdec] at hmatch
            have hdec_f : decEndpointBinary w = false := by simp [decEndpointBinary, hdec]
            exact ⟨hclean, hmatch.2, by dsimp [Act.eval]; rw [hdec_f]⟩
          | some u =>
            rw [hdec] at hmatch
            rw [hmatch.1] at hfh
            cases hfh)
        (fun _ _ => le_rfl))
      (Spec.weaken hFalseHMap
        (fun s ⟨⟨hclean, hlen, hmatch⟩, hnc⟩ => by
          have hfh : s.var.flagHMap = true := by
            cases h : s.var.flagHMap <;> simp [h] at hnc ⊢
          cases hdec : decodeHMap w with
          | none =>
            rw [hdec] at hmatch
            rw [hmatch.1] at hfh
            cases hfh
          | some u =>
            rw [hdec] at hmatch
            exact ⟨hclean, hlen, by rw [hmatch.2]; exact hdec⟩)
        (fun _ _ _ h => h)
        (fun _ _ => le_rfl))
      _ (fun _ => 2048 * (M + 1) ^ 6)
      (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
      (fun _ _ _ => by omega) (fun _ _ _ => by omega)
  have hMidOut :
      Spec (.seq middleIte
          (.seq (.act (pushB .out fun r => r.flagFinal))
            (.act (.load fun _ => default))))
        afterDecodePre
        (fun _ s' =>
          s'.var = default ∧
          bstk s' .out = [decEndpointBinary w] ∧
          ∀ k : StkId, k ≠ .inl .out → s'.stk k = [])
        (fun _ => 2052 * (M + 1) ^ 6) := by
    have hOutHalt :
        Spec (.seq (.act (pushB .out fun r => r.flagFinal)) (.act (.load fun _ => default)))
          afterMidPre
          (fun _ s' =>
            s'.var = default ∧
            bstk s' .out = [decEndpointBinary w] ∧
            ∀ k : StkId, k ≠ .inl .out → s'.stk k = [])
          (fun _ => 2) :=
      have hPushOut :
          Spec (.act (pushB .out fun r => r.flagFinal))
            afterMidPre
            (fun s s₁ => s₁ = (pushB .out fun r => r.flagFinal).eval s ∧ afterMidPre s)
            (fun _ => 1) :=
        Spec.weaken (Spec.act (K := StkId) (Γ := StkAlpha) _) (fun _ _ => trivial)
          (fun _ _ hs heq => ⟨heq, hs⟩) (fun _ _ => le_rfl)
      Spec.weaken
        (Spec.seq hPushOut (Spec.act (K := StkId) (Γ := StkAlpha) _)
          (fun _ _ _ _ => trivial) (totalTime := fun _ => 2) (fun _ _ _ _ => le_rfl))
        (fun _ hs => hs)
        (fun s s₂ _ ⟨s₁, ⟨hs₁, hclean, hsrc, hff⟩, hs₂⟩ => by
          subst hs₁ hs₂
          have hstk_nil : ∀ k : StkId, s.stk k = [] := by
            intro k
            by_cases hk : k = .inr .src
            · subst hk; exact hsrc
            · exact mainCleanStk_eq_nil hclean k hk
          refine ⟨rfl, ?_, ?_⟩
          · dsimp [bstk, Act.eval, pushB]
            rw [Function.update_self, hstk_nil (.inl .out), hff]
          · intro k hk
            dsimp [Act.eval, pushB]
            rw [Function.update_of_ne hk, hstk_nil k])
        (fun _ _ => le_rfl)
    exact Spec.weaken
      (Spec.seq hMid hOutHalt (fun _ _ _ h => h)
        (totalTime := fun _ => 2052 * (M + 1) ^ 6)
        (fun _ _ _ _ => by omega))
      (fun _ hs => hs)
      (fun _ _ _ ⟨_, _, h⟩ => h)
      (fun _ _ => le_rfl)
  let initMainPre : EpState → Prop := fun s =>
    bstk s .inp = w ∧ ∀ k : StkId, k ≠ .inl .inp → s.stk k = []
  have hDec :
      Spec decodeHMapProg
        initMainPre
        (fun s s₁ =>
          initMainPre s ∧
          bstk s₁ .inp = [] ∧
          sstk s₁ .srcAux = [] ∧
          (∀ k : BoolStk, k ≠ .inp → bstk s₁ k = bstk s k) ∧
          (∀ k : SrcStk, k ≠ .src → k ≠ .srcAux → sstk s₁ k = sstk s k) ∧
          match decodeHMap (bstk s .inp) with
          | none => s₁.var.flagHMap = false ∧ sstk s₁ .src = []
          | some u => s₁.var.flagHMap = true ∧ sstk s₁ .src = u)
        (fun s => 16 * ((bstk s .inp).length + 1)) :=
    Spec.weaken decodeHMapProg_spec
      (fun _ ⟨_, hother⟩ => ⟨hother (.inr .src) (by decide), hother (.inr .srcAux) (by decide)⟩)
      (fun _ _ hs hpost => ⟨hs, hpost⟩)
      (fun _ _ => le_rfl)
  exact Spec.weaken
    (Spec.seq hDec hMidOut
      (fun s s₁ _ ⟨⟨hinp₀, hother₀⟩, hinp₁, haux₁, hB₁, hS₁, hmatch₁⟩ => by
        have hpre₁ : taggedPre s₁ :=
          ⟨by rw [hB₁ .word (by decide)]; exact hother₀ (.inl .word) (by decide),
           by rw [hB₁ .maskCtr (by decide)]; exact hother₀ (.inl .maskCtr) (by decide),
           by rw [hB₁ .maskBits (by decide)]; exact hother₀ (.inl .maskBits) (by decide),
           by rw [hB₁ .maskBits1 (by decide)]; exact hother₀ (.inl .maskBits1) (by decide),
           by rw [hB₁ .maskBits2 (by decide)]; exact hother₀ (.inl .maskBits2) (by decide),
           by rw [hB₁ .idx1 (by decide)]; exact hother₀ (.inl .idx1) (by decide),
           by rw [hB₁ .idx2 (by decide)]; exact hother₀ (.inl .idx2) (by decide),
           by rw [hB₁ .w1 (by decide)]; exact hother₀ (.inl .w1) (by decide),
           by rw [hB₁ .w2 (by decide)]; exact hother₀ (.inl .w2) (by decide),
           by rw [hB₁ .boolAux1 (by decide)]; exact hother₀ (.inl .boolAux1) (by decide),
           by rw [hB₁ .boolAux2 (by decide)]; exact hother₀ (.inl .boolAux2) (by decide),
           haux₁⟩
        have hclean₁ : mainCleanStk s₁ :=
          ⟨hpre₁, hinp₁,
           by rw [hB₁ .out (by decide)]; exact hother₀ (.inl .out) (by decide),
           by rw [hS₁ .seg (by decide) (by decide)]; exact hother₀ (.inr .seg) (by decide),
           by rw [hS₁ .segWork (by decide) (by decide)]; exact hother₀ (.inr .segWork) (by decide),
           by rw [hS₁ .jiPrefixRev (by decide) (by decide)]; exact hother₀ (.inr .jiPrefixRev) (by decide)⟩
        rw [hinp₀] at hmatch₁
        cases hdec : decodeHMap w with
        | none =>
          have hnil : sstk s₁ .src = [] := by rw [hdec] at hmatch₁; exact hmatch₁.2
          refine ⟨hclean₁, by rw [hnil]; simp, hmatch₁⟩
        | some u =>
          have hsrc : sstk s₁ .src = u := by rw [hdec] at hmatch₁; exact hmatch₁.2
          have hlen := decodeHMap_length_le hdec
          refine ⟨hclean₁, by rw [hsrc]; exact hlen, hmatch₁⟩)
      (totalTime := fun _ => 4095 * (w.length + 1) ^ 6)
      (fun s _ ⟨hinp₀, _⟩ _ => by
        rw [hinp₀]
        dsimp only [M] at hpow1 hpowM ⊢
        omega))
    (fun _ hs => hs)
    (fun _ _ _ ⟨_, _, h⟩ => h)
    (fun _ _ => le_rfl)

/-- Main correctness and polynomial step bound for `mainProg` starting from `(initList endpointFinTM2 w)`. -/
noncomputable def mainProg_outputs_in_poly_time (w : List Bin) :
    Turing.TM2OutputsInTime endpointFinTM2 w (some [decEndpointBinary w])
      (endpointTimePoly.eval w.length) := by
  let s₀ : EpState :=
    ⟨(Turing.initList endpointFinTM2 w).var, (Turing.initList endpointFinTM2 w).stk⟩
  have hs₀ : bstk s₀ .inp = w ∧ ∀ k : StkId, k ≠ .inl .inp → s₀.stk k = [] := by
    refine ⟨?_, ?_⟩
    · change (Turing.initList endpointFinTM2 w).stk endpointFinTM2.k₀ = w
      dsimp only [Turing.initList]
      rw [dif_pos rfl]
      rfl
    · intro k hk
      have hk0 : k ≠ endpointFinTM2.k₀ := hk
      dsimp only [s₀, Turing.initList]
      exact dif_neg hk0
  obtain ⟨rf, ⟨hvar, hout, hother⟩, heval⟩ :=
    (mainProg_spec w).run endpointFinTM2.m some none mainProg_compiles s₀ hs₀
  have hstk : rf.stk = (Turing.haltList endpointFinTM2 [decEndpointBinary w]).stk := by
    funext k
    by_cases hk : k = .inl .out
    · subst hk
      change rf.stk endpointFinTM2.k₁ =
        (Turing.haltList endpointFinTM2 [decEndpointBinary w]).stk endpointFinTM2.k₁
      dsimp only [Turing.haltList]
      rw [dif_pos rfl]
      exact hout
    · have hk1 : (k : endpointFinTM2.K) ≠ endpointFinTM2.k₁ := hk
      have hrhs : (Turing.haltList endpointFinTM2 [decEndpointBinary w]).stk (k : endpointFinTM2.K) = [] :=
        dif_neg hk1
      exact (hother k hk).trans hrhs.symm
  have hm_none : endpointFinTM2.m none = Turing.TM2.Stmt.halt := rfl
  have hstep0 : endpointFinTM2.step ⟨some none, rf.var, rf.stk⟩ =
      some ⟨none, rf.var, rf.stk⟩ := by
    change Turing.TM2.step endpointFinTM2.m ⟨some none, rf.var, rf.stk⟩ = _
    simp only [Turing.TM2.step, hm_none, Turing.TM2.stepAux]
    rfl
  have hcfg : (⟨none, rf.var, rf.stk⟩ : endpointFinTM2.Cfg) =
      Turing.haltList endpointFinTM2 [decEndpointBinary w] := by
    change ({ l := none, var := rf.var, stk := rf.stk } : endpointFinTM2.Cfg) =
      { l := none, var := endpointFinTM2.initialState,
        stk := (Turing.haltList endpointFinTM2 [decEndpointBinary w]).stk }
    rw [hvar, hstk]
    rfl
  have hhalt : endpointFinTM2.step ⟨some none, rf.var, rf.stk⟩ =
      some (Turing.haltList endpointFinTM2 [decEndpointBinary w]) :=
    hstep0.trans (congrArg some hcfg)
  have h1 := evalsToInTime_step hhalt
  have heval' : StateTransition.EvalsToInTime endpointFinTM2.step
      (Turing.initList endpointFinTM2 w)
      (some ⟨some none, rf.var, rf.stk⟩)
      (4095 * (w.length + 1) ^ 6) :=
    heval
  have htot := StateTransition.EvalsToInTime.trans endpointFinTM2.step
    (4095 * (w.length + 1) ^ 6) 1
    (Turing.initList endpointFinTM2 w)
    ⟨some none, rf.var, rf.stk⟩
    (some (Turing.haltList endpointFinTM2 [decEndpointBinary w]))
    heval' h1
  have hle : 1 + 4095 * (w.length + 1) ^ 6 ≤ endpointTimePoly.eval w.length := by
    have hpow : 1 ≤ (w.length + 1) ^ 6 := Nat.one_le_pow _ _ (by omega)
    simp only [endpointTimePoly, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
    omega
  exact evalsToInTime_mono hle htot

/-- `endpointTM2Poly` witnesses `TM2ComputableInPolyTime` for `decEndpointBinary` with
identity input encoding, boolean output encoding, and finite stack alphabets everywhere. -/
noncomputable def endpointTM2Poly :
    Turing.TM2ComputableInPolyTime (id : List Bin → List Bin) (fun b : Bool => [b])
      decEndpointBinary where
  tm := endpointFinTM2
  inputAlphabet := Equiv.refl Bin
  outputAlphabet := Equiv.refl Bool
  time := endpointTimePoly
  outputsFun w :=
    Eq.mpr
      (congrArg
        (fun x : List (endpointFinTM2.Γ endpointFinTM2.k₀) =>
          Turing.TM2OutputsInTime endpointFinTM2 x (some [decEndpointBinary w])
            (endpointTimePoly.eval w.length))
        (List.map_id (w : List (endpointFinTM2.Γ endpointFinTM2.k₀))))
      (mainProg_outputs_in_poly_time w)

/-- `endpointBinaryCode` is polynomial-time decidable in the strict non-vacuous Mathlib
`TM2ComputableInPolyTime` sense with all stack alphabets finite. -/
theorem endpointBinaryCode_isPolyTimeDecidable :
    IsPolyTimeDecidable endpointBinaryCode :=
  ⟨decEndpointBinary, endpointTM2Poly, instFintypeStkAlpha, decEndpointBinary_iff⟩

end VerificationAndPolyBound

section Theorem1Complete

/-- **Complete Theorem 1 (The unrestricted question, Manuscript Theorem 1, pp. 1, 6)**:
`endpointBinaryCode` is an infinite, nonregular, polynomial-time decidable, thin (nondense),
maximal binary code for which `W - 1 = P * (A - 1) * Q` has NO solution by bounded complex formal
series with both supports thin. -/
theorem theorem_1_complete :
    endpointBinaryCode.Infinite ∧
    ¬ Language.IsRegular endpointBinaryCode ∧
    IsPolyTimeDecidable endpointBinaryCode ∧
    IsThin endpointBinaryCode ∧
    IsMaximalCode endpointBinaryCode ∧
    ¬ ∃ P Q : WordSeries Bin ℂ,
      IsBoundedComplex P ∧
      IsBoundedComplex Q ∧
      IsThin (wsSupport P) ∧
      IsThin (wsSupport Q) ∧
      wsSub (wsChar endpointBinaryCode) wsOne =
        wsMul (wsMul P (wsSub (wsAlpha Bin) wsOne)) Q :=
  ⟨theorem_1_endpoint_counterexample.1,
   theorem_1_endpoint_counterexample.2.1,
   endpointBinaryCode_isPolyTimeDecidable,
   theorem_1_endpoint_counterexample.2.2.1,
   theorem_1_endpoint_counterexample.2.2.2.1,
   theorem_1_endpoint_counterexample.2.2.2.2⟩

end Theorem1Complete

end BoundedCodeFactors
