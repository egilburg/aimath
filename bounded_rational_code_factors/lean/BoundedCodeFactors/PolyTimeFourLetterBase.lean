import BoundedCodeFactors.FourLetterDefs
import BoundedCodeFactors.TM2Compiler

/-!
# Four-Letter Polynomial-Time Decidability Base: Functional Spec & TM2 Primitives

This module provides the foundational layer for `IsPolyTimeDecidable fourLetterCode`:
1. **Functional Specification (`decFourLetter` and `decFourLetter_iff`):**
   - `toBitsLSB`, `strictPrefixTail`, `strictPrefixTail_iff`, `toBitsLSB_reverse_succ`,
     `toBitsLSB_reverse_pos`, `toBitsLSB_of_sum_pow`
   - `checkCliqueBitsPos` using `shortlexPosDecode` (nonempty words in `Bool⁺`)
   - `checkTaggedI4`, `checkTaggedJ4`, `checkLangMulJI4`, `splitFirstSep`, `checkInteriorAndEnd4`,
     and `decFourLetter`, with `checkTaggedI4_iff`, `checkTaggedJ4_iff`, `checkLangMulJI4_iff`,
     `checkInteriorAndEnd4_iff`, and `decFourLetter_iff`.
2. **Machine Types & Primitive Subroutines (`SrcStkId`, `SrcStkAlpha`, `SrcReg`, `SrcProg`):**
   - `SrcBoolStk` (without `.inp`) and `SrcA4Stk`
   - `SrcReg` (without `dfa` or `flagHMap`, with `flagNonempty`)
   - Primitive programs and `StkEqOutside`-framed `Spec` theorems:
     `clearB`/`clearB_spec`, `clearA`/`clearA_spec`, `moveRevB`/`moveRevB_spec`,
     `moveRevA`/`moveRevA_spec`, `copyB`/`copyB_spec`, `copyA`/`copyA_spec`,
     `reverseB`/`reverseB_spec`, `unaryToBinaryProg`/`unaryToBinary_spec`,
     `decodeWPosProg`/`decodeWPos_spec`, `eqBoolStkProg`/`eqBoolStk_spec`,
     and `strictPrefixRedProg`/`strictPrefixRed_spec`.
-/

set_option autoImplicit false

namespace BoundedCodeFactors

open Turing BoundedCodeFactors.WordBasis

section FunctionalSpec

/-- Least-significant-bit-first binary expansion of `n : ℕ` (`0 ↦ []`). -/
def toBitsLSB : ℕ → List Bool
  | 0 => []
  | n + 1 => decide ((n + 1) % 2 = 1) :: toBitsLSB ((n + 1) / 2)
termination_by n => n

theorem toBitsLSB_length_le (n : ℕ) : (toBitsLSB n).length ≤ n := by
  refine Nat.strongRecOn n (fun n ih => ?_)
  cases n with
  | zero => simp [toBitsLSB]
  | succ m =>
    rw [toBitsLSB, List.length_cons]
    have h := ih ((m + 1) / 2) (by omega)
    omega

theorem toBitsLSB_nonempty_of_pos {m : ℕ} (hm : 0 < m) : (toBitsLSB m).isEmpty = false := by
  cases m with
  | zero => omega
  | succ k => simp [toBitsLSB]

/-- If `x` is a strict prefix of `y`, return the nonempty suffix `d` with `x ++ d = y`. -/
def strictPrefixTail {α : Type*} [DecidableEq α] : List α → List α → Option (List α)
  | [], y => if y.isEmpty then none else some y
  | _ :: _, [] => none
  | a :: xs, b :: ys => if a = b then strictPrefixTail xs ys else none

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
    (toBitsLSB (k + 1)).reverse = true :: shortlexDecodeStar k := by
  obtain ⟨w, hw⟩ := toBitsLSB_reverse_head_true (k + 1) (Nat.succ_pos k)
  have hrev : toBitsLSB (k + 1) = (true :: w).reverse := by
    rw [← List.reverse_reverse (toBitsLSB (k + 1)), hw]
  have hval : w.foldl (fun acc b => 2 * acc + if b then 1 else 0) 1 = k + 1 := by
    rw [foldl_shortlex_eq_bitsVal, ← hrev, bitsVal_toBitsLSB]
  have henc : shortlexEncodeStar w = k := by
    change w.foldl (fun acc b => 2 * acc + if b then 1 else 0) 1 - 1 = k
    omega
  rw [hw, ← henc, shortlexDecodeStar_shortlexEncodeStar]

theorem toBitsLSB_reverse_pos (k : ℕ) :
    (toBitsLSB (k + 2)).reverse = true :: shortlexPosDecode k :=
  toBitsLSB_reverse_succ (k + 1)

/-- Finite set of indices where `bits` has `true`. -/
noncomputable def bitIndices (bits : List Bool) : Finset ℕ :=
  (Finset.range bits.length).filter (fun i => bits[i]! = true)

/-- Finite set of nonempty binary words decoded from `bits` via `shortlexPosDecode`. -/
noncomputable def maskSetPos (bits : List Bool) : Finset (List Bool) :=
  (bitIndices bits).image shortlexPosDecode

theorem mem_bitIndices_iff {bits : List Bool} {i : ℕ} :
    i ∈ bitIndices bits ↔ i < bits.length ∧ bits[i]! = true := by
  simp [bitIndices]

theorem mem_maskSetPos_iff {bits : List Bool} {w : List Bool} :
    w ∈ maskSetPos bits ↔ ∃ i < bits.length, bits[i]! = true ∧ shortlexPosDecode i = w := by
  simp only [maskSetPos, Finset.mem_image, mem_bitIndices_iff]
  exact ⟨fun ⟨i, ⟨hi1, hi2⟩, hi3⟩ => ⟨i, hi1, hi2, hi3⟩,
    fun ⟨i, hi1, hi2, hi3⟩ => ⟨i, ⟨hi1, hi2⟩, hi3⟩⟩

theorem mem_maskSetPos_ne_nil {bits : List Bool} {w : List Bool} (hw : w ∈ maskSetPos bits) :
    w ≠ [] := by
  rcases mem_maskSetPos_iff.mp hw with ⟨i, _, _, rfl⟩
  exact shortlexPosDecode_ne_nil i

private theorem bitIndices_cons (b : Bool) (rest : List Bool) :
    bitIndices (b :: rest) =
      (if b then {0} else ∅) ∪ (bitIndices rest).image (· + 1) := by
  ext k
  cases k with
  | zero =>
    cases b <;> simp [mem_bitIndices_iff]
  | succ k =>
    cases b <;> simp [mem_bitIndices_iff]

theorem sum_pow_bitIndices_toBitsLSB (M : ℕ) :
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

theorem cliqueIndexPos_maskSetPos_toBitsLSB (M : ℕ) :
    cliqueIndexPos shortlexPosEncode (maskSetPos (toBitsLSB M)) = M + 1 := by
  unfold cliqueIndexPos maskSetPos
  have hinj : ∀ a ∈ bitIndices (toBitsLSB M), ∀ b ∈ bitIndices (toBitsLSB M),
      shortlexPosDecode a = shortlexPosDecode b → a = b := by
    intro a _ b _ hab
    have := congrArg shortlexPosEncode hab
    simpa [shortlexPosEncode_shortlexPosDecode] using this
  rw [Finset.sum_image hinj]
  have hpow : ∑ x ∈ bitIndices (toBitsLSB M), 2 ^ shortlexPosEncode (shortlexPosDecode x) =
      ∑ x ∈ bitIndices (toBitsLSB M), 2 ^ x :=
    Finset.sum_congr rfl fun x _ => by rw [shortlexPosEncode_shortlexPosDecode]
  rw [hpow, sum_pow_bitIndices_toBitsLSB]
  omega

theorem toBitsLSB_of_sum_pow (A : Finset ℕ) :
    bitIndices (toBitsLSB (∑ k ∈ A, 2 ^ k)) = A := by
  let M := ∑ k ∈ A, 2 ^ k
  let S₁ : Finset (List Bool) := maskSetPos (toBitsLSB M)
  let S₂ : Finset (List Bool) := A.image shortlexPosDecode
  have h1 : cliqueIndexPos shortlexPosEncode S₁ = M + 1 :=
    cliqueIndexPos_maskSetPos_toBitsLSB M
  have h2 : cliqueIndexPos shortlexPosEncode S₂ = M + 1 := by
    unfold cliqueIndexPos S₂
    have hinj : ∀ a ∈ A, ∀ b ∈ A, shortlexPosDecode a = shortlexPosDecode b → a = b := by
      intro a _ b _ hab
      have := congrArg shortlexPosEncode hab
      simpa [shortlexPosEncode_shortlexPosDecode] using this
    rw [Finset.sum_image hinj]
    have hpow : ∑ x ∈ A, 2 ^ shortlexPosEncode (shortlexPosDecode x) = ∑ x ∈ A, 2 ^ x :=
      Finset.sum_congr rfl fun x _ => by rw [shortlexPosEncode_shortlexPosDecode]
    rw [hpow]
    change 1 + M = M + 1
    omega
  have hS₁ : ∀ u ∈ S₁, u ≠ [] := fun u hu => mem_maskSetPos_ne_nil hu
  have hS₂ : ∀ u ∈ S₂, u ≠ [] := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨k, _, rfl⟩
    exact shortlexPosDecode_ne_nil k
  have hSeq : S₁ = S₂ :=
    cliqueIndexPos_injOn shortlexPosEncode_injOn S₁ S₂ hS₁ hS₂ (h1.trans h2.symm)
  have himg : S₁.image shortlexPosEncode = S₂.image shortlexPosEncode := congrArg (Finset.image shortlexPosEncode) hSeq
  have himg1 : S₁.image shortlexPosEncode = bitIndices (toBitsLSB M) := by
    ext k
    simp only [S₁, maskSetPos, Finset.mem_image]
    constructor
    · rintro ⟨w, ⟨i, hi, rfl⟩, rfl⟩
      rwa [shortlexPosEncode_shortlexPosDecode]
    · intro hk
      exact ⟨shortlexPosDecode k, ⟨k, hk, rfl⟩, shortlexPosEncode_shortlexPosDecode k⟩
  have himg2 : S₂.image shortlexPosEncode = A := by
    ext k
    simp only [S₂, Finset.mem_image]
    constructor
    · rintro ⟨w, ⟨i, hi, rfl⟩, rfl⟩
      rwa [shortlexPosEncode_shortlexPosDecode]
    · intro hk
      exact ⟨shortlexPosDecode k, ⟨k, hk, rfl⟩, shortlexPosEncode_shortlexPosDecode k⟩
  rw [← himg1, ← himg2, himg]

theorem isRedBool_reverse (d : List Bool) : isRedBool d.reverse = isRedBool d := by
  simp only [isRedBool, List.head?_reverse, List.getLast?_reverse]
  cases d.getLast? with
  | none => cases d.head? <;> rfl
  | some b₁ =>
    cases d.head? with
    | none => rfl
    | some b₂ => cases b₁ <;> cases b₂ <;> rfl

/-- Raw variant of `checkCliqueBitsPos` taking an already-oriented `targetWord`. -/
def checkCliqueBitsRawPos (revWords targetRed : Bool) (targetWord bits : List Bool) : Bool :=
  let decodeW := fun idx =>
    let w := shortlexPosDecode idx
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

/-- Check whether `bits` encodes a nonempty clique (red suffix clique if `revWords ∧ targetRed`,
blue prefix clique if `¬revWords ∧ ¬targetRed`) containing `word`, using 0-based shortlex on `Bool⁺`. -/
def checkCliqueBitsPos (revWords targetRed : Bool) (word bits : List Bool) : Bool :=
  let targetWord := if revWords then word.reverse else word
  let decodeW := fun idx =>
    let w := shortlexPosDecode idx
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

theorem checkCliqueBitsPos_eq_raw (revWords targetRed : Bool) (word bits : List Bool) :
    checkCliqueBitsPos revWords targetRed word bits =
      checkCliqueBitsRawPos revWords targetRed (if revWords then word.reverse else word) bits :=
  rfl

theorem checkCliqueBitsPos_true_true_iff (i : List Bool) (m : ℕ) :
    checkCliqueBitsPos true true i (toBitsLSB m) = true ↔
      IsLeftTest isRedBool (maskSetPos (toBitsLSB m)) ∧ i ∈ maskSetPos (toBitsLSB m) ∧ 0 < m := by
  unfold checkCliqueBitsPos
  simp only [↓reduceIte, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true, List.all_eq_true,
    List.mem_range, Bool.or_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨hne, ⟨idx₁, hidx₁, hbit₁, hdec₁⟩⟩, hall⟩
    have hm_pos : 0 < m := by
      cases m with
      | zero => simp [toBitsLSB] at hne
      | succ k => omega
    have hi_mem : i ∈ maskSetPos (toBitsLSB m) := by
      rw [mem_maskSetPos_iff]
      refine ⟨idx₁, hidx₁, hbit₁, List.reverse_injective hdec₁⟩
    refine ⟨⟨⟨i, hi_mem⟩, fun u hu => mem_maskSetPos_ne_nil hu, ?_⟩, hi_mem, hm_pos⟩
    intro w₁ hw₁ d hdne hdw
    have hw₂ : d ++ w₁ ∈ maskSetPos (toBitsLSB m) := hdw
    rw [mem_maskSetPos_iff] at hw₁ hw₂
    rcases hw₁ with ⟨j₁, hj₁, hbitj₁, rfl⟩
    rcases hw₂ with ⟨j₂, hj₂, hbitj₂, hdw'⟩
    rcases hall j₁ hj₁ with hj1f | hall2
    · simp [hbitj₁] at hj1f
    · rcases hall2 j₂ hj₂ with hj2f | hmatch
      · simp [hbitj₂] at hj2f
      · have hrev_eq : (shortlexPosDecode j₁).reverse ++ d.reverse =
            (shortlexPosDecode j₂).reverse := by
          have := congrArg List.reverse hdw'.symm
          simpa using this
        have hst : strictPrefixTail (shortlexPosDecode j₁).reverse (shortlexPosDecode j₂).reverse =
            some d.reverse :=
          (strictPrefixTail_iff _ _ _).mpr ⟨hrev_eq, by simp [hdne]⟩
        rw [hst] at hmatch
        simpa [isRedBool_reverse] using hmatch
  · rintro ⟨hclique, hi_mem, hm_pos⟩
    refine ⟨⟨toBitsLSB_nonempty_of_pos hm_pos, ?_⟩, ?_⟩
    · rw [mem_maskSetPos_iff] at hi_mem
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
          cases hst : strictPrefixTail (shortlexPosDecode j₁).reverse (shortlexPosDecode j₂).reverse with
          | none => rfl
          | some d =>
            obtain ⟨hpref, hdne⟩ := (strictPrefixTail_iff _ _ _).mp hst
            have hdw : d.reverse ++ shortlexPosDecode j₁ = shortlexPosDecode j₂ := by
              have := congrArg List.reverse hpref
              simpa using this
            have hw1 : shortlexPosDecode j₁ ∈ maskSetPos (toBitsLSB m) :=
              mem_maskSetPos_iff.mpr ⟨j₁, hj₁, hb1, rfl⟩
            have hw2 : d.reverse ++ shortlexPosDecode j₁ ∈ maskSetPos (toBitsLSB m) :=
              hdw ▸ mem_maskSetPos_iff.mpr ⟨j₂, hj₂, hb2, rfl⟩
            have hred := hclique.2.2 _ hw1 d.reverse (by simp [hdne]) hw2
            simpa [isRedBool_reverse] using hred

theorem checkCliqueBitsPos_false_false_iff (j : List Bool) (m : ℕ) :
    checkCliqueBitsPos false false j (toBitsLSB m) = true ↔
      IsRightTest isRedBool (maskSetPos (toBitsLSB m)) ∧ j ∈ maskSetPos (toBitsLSB m) ∧ 0 < m := by
  unfold checkCliqueBitsPos
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true',
    List.any_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨hne, ⟨idx₁, hidx₁, hbit₁, hdec₁⟩⟩, hall⟩
    have hm_pos : 0 < m := by
      cases m with
      | zero => simp [toBitsLSB] at hne
      | succ k => omega
    have hj_mem : j ∈ maskSetPos (toBitsLSB m) :=
      mem_maskSetPos_iff.mpr ⟨idx₁, hidx₁, hbit₁, hdec₁⟩
    refine ⟨⟨⟨j, hj_mem⟩, fun u hu => mem_maskSetPos_ne_nil hu, ?_⟩, hj_mem, hm_pos⟩
    intro w₁ hw₁ d hdne hdw
    have hw₂ : w₁ ++ d ∈ maskSetPos (toBitsLSB m) := hdw
    rw [mem_maskSetPos_iff] at hw₁ hw₂
    rcases hw₁ with ⟨j₁, hj₁, hbitj₁, rfl⟩
    rcases hw₂ with ⟨j₂, hj₂, hbitj₂, hdw'⟩
    rcases hall j₁ hj₁ with hj1f | hall2
    · simp [hbitj₁] at hj1f
    · rcases hall2 j₂ hj₂ with hj2f | hmatch
      · simp [hbitj₂] at hj2f
      · have hst : strictPrefixTail (shortlexPosDecode j₁) (shortlexPosDecode j₂) = some d :=
          (strictPrefixTail_iff _ _ _).mpr ⟨hdw'.symm, hdne⟩
        rw [hst] at hmatch
        simpa using hmatch
  · rintro ⟨hclique, hj_mem, hm_pos⟩
    refine ⟨⟨toBitsLSB_nonempty_of_pos hm_pos, ?_⟩, ?_⟩
    · rw [mem_maskSetPos_iff] at hj_mem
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
          cases hst : strictPrefixTail (shortlexPosDecode j₁) (shortlexPosDecode j₂) with
          | none => rfl
          | some d =>
            obtain ⟨hpref, hdne⟩ := (strictPrefixTail_iff _ _ _).mp hst
            have hw1 : shortlexPosDecode j₁ ∈ maskSetPos (toBitsLSB m) :=
              mem_maskSetPos_iff.mpr ⟨j₁, hj₁, hb1, rfl⟩
            have hw2 : shortlexPosDecode j₁ ++ d ∈ maskSetPos (toBitsLSB m) :=
              hpref ▸ mem_maskSetPos_iff.mpr ⟨j₂, hj₂, hb2, rfl⟩
            simpa using hclique.2.2 _ hw1 d hdne hw2

private def parseSigmaRevAux4 (acc : List Bool) : List A4 → List Bool × List A4
  | .test b :: rest => parseSigmaRevAux4 (b :: acc) rest
  | rest => (acc, rest)

private def countRepeatTag4 (acc : ℕ) : List A4 → Option ℕ
  | [] => some acc
  | .tag :: rest => countRepeatTag4 (acc + 1) rest
  | _ :: _ => none

private def splitLeadingTag4 (acc : ℕ) : List A4 → ℕ × List A4
  | .tag :: rest => splitLeadingTag4 (acc + 1) rest
  | rest => (acc, rest)

private def parseSigmaFwdAux4 (acc : List Bool) : List A4 → Option (List Bool)
  | [] => some acc.reverse
  | .test b :: rest => parseSigmaFwdAux4 (b :: acc) rest
  | _ => none

/-- Decider for `taggedI isRedBool shortlexPosEncode` over `A4`. -/
def checkTaggedI4 : List A4 → Bool
  | [] => true
  | x =>
    let p := parseSigmaRevAux4 [] x
    !p.1.isEmpty &&
      match countRepeatTag4 0 p.2 with
      | some (m + 1) => checkCliqueBitsPos true true p.1.reverse (toBitsLSB m)
      | _ => false

/-- Decider for `taggedJ isRedBool shortlexPosEncode` over `A4`. -/
def checkTaggedJ4 : List A4 → Bool
  | [] => true
  | x =>
    match splitLeadingTag4 0 x with
    | (m + 1, rest) =>
      match parseSigmaFwdAux4 [] rest with
      | some j => !j.isEmpty && checkCliqueBitsPos false false j (toBitsLSB m)
      | none => false
    | _ => false

/-- Decider for `langMul (taggedJ isRedBool shortlexPosEncode) (taggedI isRedBool shortlexPosEncode)` by literal cuts. -/
def checkLangMulJI4 (seg : List A4) : Bool :=
  (List.range (seg.length + 1)).any (fun k =>
    checkTaggedJ4 (seg.take k) && checkTaggedI4 (seg.drop k))

/-- Split an `A4`-word at the first occurrence of `TaggedLetter.sep`. -/
def splitFirstSep : List A4 → Option (List A4 × List A4)
  | [] => none
  | .sep :: rest => some ([], rest)
  | x :: rest => (splitFirstSep rest).map (fun p => (x :: p.1, p.2))

theorem splitFirstSep_snd_length_lt {u seg rest : List A4}
    (h : splitFirstSep u = some (seg, rest)) : rest.length < u.length := by
  induction u generalizing seg rest with
  | nil => simp [splitFirstSep] at h
  | cons x xs ih =>
    cases x with
    | test b =>
      simp only [splitFirstSep] at h
      rcases Option.map_eq_some_iff.mp h with ⟨p, hp, hpeq⟩
      have hrest : p.2 = rest := congrArg Prod.snd hpeq
      rw [← hrest]
      have hlt := ih hp
      simp only [List.length_cons]
      omega
    | sep =>
      simp only [splitFirstSep, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp
    | tag =>
      simp only [splitFirstSep] at h
      rcases Option.map_eq_some_iff.mp h with ⟨p, hp, hpeq⟩
      have hrest : p.2 = rest := congrArg Prod.snd hpeq
      rw [← hrest]
      have hlt := ih hp
      simp only [List.length_cons]
      omega

/-- Check interior segments (`UnmarkedWords Bool \ langMul J I`) and final segment (`J`). -/
def checkInteriorAndEnd4 (rest : List A4) : Bool :=
  match h : splitFirstSep rest with
  | none => checkTaggedJ4 rest
  | some (seg, rest') =>
    have _hlt : rest'.length < rest.length := splitFirstSep_snd_length_lt h
    !checkLangMulJI4 seg && checkInteriorAndEnd4 rest'
termination_by rest.length

/-- Executable decider for `fourLetterCode`. -/
def decFourLetter (u : List A4) : Bool :=
  match splitFirstSep u with
  | none => false
  | some (seg₀, rest) => checkTaggedI4 seg₀ && checkInteriorAndEnd4 rest

private theorem parseSigmaRevAux4_eq (x rest : List A4) (bacc iRev : List Bool)
    (h : parseSigmaRevAux4 bacc x = (iRev, rest)) :
    ∃ i : List Bool, iRev = i.reverse ++ bacc ∧ x = liftSigma i ++ rest := by
  induction x generalizing bacc with
  | nil =>
    simp only [parseSigmaRevAux4, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨[], by simp⟩
  | cons ch xs ih =>
    cases ch with
    | test b =>
      simp only [parseSigmaRevAux4] at h
      rcases ih (b :: bacc) h with ⟨i, rfl, rfl⟩
      exact ⟨b :: i, by simp [List.append_assoc], rfl⟩
    | sep =>
      simp only [parseSigmaRevAux4, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨[], by simp⟩
    | tag =>
      simp only [parseSigmaRevAux4, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨[], by simp⟩

private theorem parseSigmaRevAux4_liftSigma (i : List Bool) (bacc : List Bool) (t : List A4) :
    parseSigmaRevAux4 bacc (liftSigma i ++ .tag :: t) = (i.reverse ++ bacc, .tag :: t) := by
  induction i generalizing bacc with
  | nil => rfl
  | cons b bs ih =>
    have hmap : liftSigma (b :: bs) ++ .tag :: t =
        TaggedLetter.test b :: (liftSigma bs ++ .tag :: t) := rfl
    rw [hmap, parseSigmaRevAux4, ih]
    simp [List.append_assoc]

private theorem countRepeatTag4_iff (acc n : ℕ) (rest : List A4) :
    countRepeatTag4 acc rest = some n ↔
      ∃ k, n = acc + k ∧ rest = List.replicate k .tag := by
  induction rest generalizing acc with
  | nil =>
    simp only [countRepeatTag4, Option.some.injEq]
    constructor
    · rintro rfl; exact ⟨0, by simp⟩
    · rintro ⟨k, hk, hrep⟩
      have hk0 : k = 0 := by simpa using (congrArg List.length hrep).symm
      omega
  | cons ch xs ih =>
    cases ch with
    | tag =>
      simp only [countRepeatTag4, ih (acc + 1)]
      constructor
      · rintro ⟨k, rfl, rfl⟩; exact ⟨k + 1, by omega, rfl⟩
      · rintro ⟨k, rfl, hrep⟩
        cases k with
        | zero => simp at hrep
        | succ k' =>
          simp only [List.replicate_succ, List.cons.injEq] at hrep
          exact ⟨k', by omega, hrep.2⟩
    | test b =>
      simp only [countRepeatTag4, reduceCtorEq, false_iff, not_exists, not_and]
      intro k _ hrep
      cases k with
      | zero => simp at hrep
      | succ k' => simp [List.replicate_succ] at hrep
    | sep =>
      simp only [countRepeatTag4, reduceCtorEq, false_iff, not_exists, not_and]
      intro k _ hrep
      cases k with
      | zero => simp at hrep
      | succ k' => simp [List.replicate_succ] at hrep

private theorem splitLeadingTag4_eq (acc : ℕ) (x : List A4) (n : ℕ) (r : List A4)
    (h : splitLeadingTag4 acc x = (n, r)) :
    ∃ k, n = acc + k ∧ x = List.replicate k .tag ++ r ∧ r.head? ≠ some .tag := by
  induction x generalizing acc with
  | nil =>
    simp only [splitLeadingTag4, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨0, by simp⟩
  | cons ch xs ih =>
    cases ch with
    | tag =>
      simp only [splitLeadingTag4] at h
      rcases ih (acc + 1) h with ⟨k, rfl, rfl, hr⟩
      exact ⟨k + 1, by omega, by simp [List.replicate_succ], hr⟩
    | test b =>
      simp only [splitLeadingTag4, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨0, by simp⟩
    | sep =>
      simp only [splitLeadingTag4, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨0, by simp⟩

private theorem splitLeadingTag4_replicate (acc k : ℕ) (r : List A4)
    (hr : r.head? ≠ some .tag) :
    splitLeadingTag4 acc (List.replicate k .tag ++ r) = (acc + k, r) := by
  induction k generalizing acc with
  | zero =>
    cases r with
    | nil => rfl
    | cons ch xs =>
      cases ch with
      | tag => exact absurd rfl hr
      | test b => rfl
      | sep => rfl
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append, splitLeadingTag4, ih (acc + 1)]
    congr 1
    omega

private theorem parseSigmaFwdAux4_iff (rest : List A4) (bacc j : List Bool) :
    parseSigmaFwdAux4 bacc rest = some j ↔
      ∃ j' : List Bool, j = bacc.reverse ++ j' ∧ rest = liftSigma j' := by
  induction rest generalizing bacc with
  | nil =>
    simp only [parseSigmaFwdAux4, Option.some.injEq]
    constructor
    · rintro rfl; exact ⟨[], by simp⟩
    · rintro ⟨j', rfl, hnil⟩
      cases j' with
      | nil => simp
      | cons b _ => simp [liftSigma] at hnil
  | cons ch xs ih =>
    cases ch with
    | test b =>
      simp only [parseSigmaFwdAux4, ih (b :: bacc)]
      constructor
      · rintro ⟨j', rfl, rfl⟩
        exact ⟨b :: j', by simp [List.append_assoc], rfl⟩
      · rintro ⟨j', rfl, hmap⟩
        cases j' with
        | nil => simp [liftSigma] at hmap
        | cons b' bs =>
          simp only [liftSigma, List.map_cons, List.cons.injEq, TaggedLetter.test.injEq] at hmap
          rcases hmap with ⟨rfl, hmap'⟩
          exact ⟨bs, by simp [List.append_assoc], hmap'⟩
    | sep =>
      simp only [parseSigmaFwdAux4, reduceCtorEq, false_iff, not_exists, not_and]
      intro j' _ hmap
      cases j' with
      | nil => simp [liftSigma] at hmap
      | cons b bs => simp [liftSigma] at hmap
    | tag =>
      simp only [parseSigmaFwdAux4, reduceCtorEq, false_iff, not_exists, not_and]
      intro j' _ hmap
      cases j' with
      | nil => simp [liftSigma] at hmap
      | cons b bs => simp [liftSigma] at hmap

theorem checkTaggedI4_iff (x : List A4) :
    checkTaggedI4 x = true ↔ x ∈ taggedI isRedBool shortlexPosEncode := by
  cases x with
  | nil =>
    simp [checkTaggedI4, taggedI]
  | cons ch xs =>
    unfold checkTaggedI4
    dsimp only
    constructor
    · intro h
      cases hp : parseSigmaRevAux4 [] (ch :: xs) with
      | mk iRev rest =>
        simp only [hp, Bool.and_eq_true, Bool.not_eq_true'] at h
        rcases h with ⟨hne_empty, hmatch⟩
        cases hc : countRepeatTag4 0 rest with
        | none => simp [hc] at hmatch
        | some n =>
          cases n with
          | zero => simp [hc] at hmatch
          | succ m =>
            simp only [hc] at hmatch
            obtain ⟨i, hiRev, hx⟩ := parseSigmaRevAux4_eq (ch :: xs) rest [] iRev hp
            have hi : iRev.reverse = i := by simp [hiRev]
            rw [hi] at hmatch
            obtain ⟨hclique, himem, _⟩ := (checkCliqueBitsPos_true_true_iff i m).mp hmatch
            obtain ⟨k, hk, hrest⟩ := (countRepeatTag4_iff 0 (m + 1) rest).mp hc
            have hkm : k = m + 1 := by omega
            subst hkm
            right
            refine ⟨maskSetPos (toBitsLSB m), i, hclique, himem, ?_⟩
            rw [cliqueIndexPos_maskSetPos_toBitsLSB, hx, hrest]
    · rintro (hnil | ⟨S, i, hS, hi, hxeq⟩)
      · simp at hnil
      · have hsum_pos : 0 < ∑ y ∈ S, 2 ^ shortlexPosEncode y := by
          rcases hS.1 with ⟨w, hw⟩
          exact lt_of_lt_of_le (Nat.pow_pos (by omega))
            (Finset.single_le_sum (fun z _ => Nat.zero_le (2 ^ shortlexPosEncode z)) hw)
        set m := ∑ y ∈ S, 2 ^ shortlexPosEncode y
        have hidx : cliqueIndexPos shortlexPosEncode S = m + 1 := by
          unfold cliqueIndexPos; change 1 + m = m + 1; omega
        have hxeq' : ch :: xs = liftSigma i ++ .tag :: List.replicate m .tag := by
          rw [hxeq, hidx, List.replicate_succ]
        have hp := parseSigmaRevAux4_liftSigma i [] (List.replicate m .tag)
        rw [← hxeq'] at hp
        rw [hp]
        dsimp only
        have hine : i ≠ [] := hS.2.1 i hi
        have hiRev_ne : (!(i.reverse ++ ([] : List Bool)).isEmpty) = true := by
          cases hrev : i.reverse with
          | nil => exfalso; exact hine (List.reverse_eq_nil_iff.mp hrev)
          | cons _ _ => rfl
        have hc : countRepeatTag4 0 (.tag :: List.replicate m .tag) = some (m + 1) := by
          rw [countRepeatTag4_iff]
          exact ⟨m + 1, by omega, by simp [List.replicate_succ]⟩
        rw [hiRev_ne, hc]
        dsimp only
        have hmask : maskSetPos (toBitsLSB m) = S := by
          refine cliqueIndexPos_injOn shortlexPosEncode_injOn _ _
            (fun u hu => mem_maskSetPos_ne_nil hu) hS.2.1 ?_
          rw [cliqueIndexPos_maskSetPos_toBitsLSB, hidx]
        have hrev : (i.reverse ++ ([] : List Bool)).reverse = i := by simp
        rw [hrev, Bool.true_and]
        exact (checkCliqueBitsPos_true_true_iff i m).mpr ⟨hmask ▸ hS, hmask ▸ hi, hsum_pos⟩

theorem checkTaggedJ4_iff (x : List A4) :
    checkTaggedJ4 x = true ↔ x ∈ taggedJ isRedBool shortlexPosEncode := by
  cases x with
  | nil =>
    simp [checkTaggedJ4, taggedJ]
  | cons ch xs =>
    unfold checkTaggedJ4
    dsimp only
    constructor
    · intro h
      cases hs : splitLeadingTag4 0 (ch :: xs) with
      | mk n rest =>
        cases n with
        | zero => simp [hs] at h
        | succ m =>
          cases hp : parseSigmaFwdAux4 [] rest with
          | none => simp [hs, hp] at h
          | some j =>
            simp only [hs, hp, Bool.and_eq_true, Bool.not_eq_true'] at h
            rcases h with ⟨_, hclique_b⟩
            obtain ⟨hclique, hjmem, _⟩ := (checkCliqueBitsPos_false_false_iff j m).mp hclique_b
            obtain ⟨k, hk, hx, _⟩ := splitLeadingTag4_eq 0 (ch :: xs) (m + 1) rest hs
            have hkm : k = m + 1 := by omega
            subst hkm
            obtain ⟨j', hj', hrest⟩ := (parseSigmaFwdAux4_iff rest [] j).mp hp
            have hjj' : j = j' := by simpa using hj'
            subst hjj'
            right
            refine ⟨maskSetPos (toBitsLSB m), j, hclique, hjmem, ?_⟩
            rw [cliqueIndexPos_maskSetPos_toBitsLSB, hx, hrest]
    · rintro (hnil | ⟨T, j, hT, hj, hxeq⟩)
      · simp at hnil
      · have hjne : j ≠ [] := hT.2.1 j hj
        have hhead : (liftSigma j).head? ≠ some .tag := by
          cases j with
          | nil => exact absurd rfl hjne
          | cons b bs => simp [liftSigma]
        have hs := splitLeadingTag4_replicate 0 (cliqueIndexPos shortlexPosEncode T) (liftSigma j) hhead
        rw [Nat.zero_add] at hs
        rw [← hxeq] at hs
        rw [hs]
        have hsum_pos : 0 < ∑ y ∈ T, 2 ^ shortlexPosEncode y := by
          rcases hT.1 with ⟨w, hw⟩
          exact lt_of_lt_of_le (Nat.pow_pos (by omega))
            (Finset.single_le_sum (fun z _ => Nat.zero_le (2 ^ shortlexPosEncode z)) hw)
        set m := ∑ y ∈ T, 2 ^ shortlexPosEncode y
        have hidx : cliqueIndexPos shortlexPosEncode T = m + 1 := by
          unfold cliqueIndexPos; change 1 + m = m + 1; omega
        rw [hidx]
        dsimp only
        have hp : parseSigmaFwdAux4 [] (liftSigma j) = some j :=
          (parseSigmaFwdAux4_iff (liftSigma j) [] j).mpr ⟨j, by simp, rfl⟩
        rw [hp]
        dsimp only
        have hjne_b : (!j.isEmpty) = true := by
          cases j with
          | nil => exact absurd rfl hjne
          | cons _ _ => rfl
        have hmask : maskSetPos (toBitsLSB m) = T := by
          refine cliqueIndexPos_injOn shortlexPosEncode_injOn _ _
            (fun u hu => mem_maskSetPos_ne_nil hu) hT.2.1 ?_
          rw [cliqueIndexPos_maskSetPos_toBitsLSB, hidx]
        rw [hjne_b, Bool.true_and]
        exact (checkCliqueBitsPos_false_false_iff j m).mpr ⟨hmask ▸ hT, hmask ▸ hj, hsum_pos⟩

theorem checkLangMulJI4_iff (seg : List A4) :
    checkLangMulJI4 seg = true ↔
      seg ∈ langMul (taggedJ isRedBool shortlexPosEncode) (taggedI isRedBool shortlexPosEncode) := by
  unfold checkLangMulJI4
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, checkTaggedJ4_iff, checkTaggedI4_iff]
  constructor
  · rintro ⟨k, _, hJ, hI⟩
    exact ⟨seg.take k, hJ, seg.drop k, hI, List.take_append_drop k seg⟩
  · rintro ⟨u, hu, v, hv, rfl⟩
    refine ⟨u.length, by simp, ?_, ?_⟩
    · simpa [List.take_left] using hu
    · simpa [List.drop_left] using hv

theorem splitFirstSep_none_iff (u : List A4) :
    splitFirstSep u = none ↔ TaggedLetter.sep ∉ u := by
  induction u with
  | nil => simp [splitFirstSep]
  | cons x xs ih =>
    cases x <;> simp [splitFirstSep, ih]

theorem splitFirstSep_some {u seg rest : List A4}
    (h : splitFirstSep u = some (seg, rest)) :
    TaggedLetter.sep ∉ seg ∧ u = seg ++ [.sep] ++ rest := by
  induction u generalizing seg rest with
  | nil => simp [splitFirstSep] at h
  | cons x xs ih =>
    cases x with
    | test b =>
      simp only [splitFirstSep] at h
      rcases Option.map_eq_some_iff.mp h with ⟨p, hp, hpeq⟩
      obtain ⟨rfl, rfl⟩ := hpeq
      obtain ⟨hnotsep, heq⟩ := ih hp
      exact ⟨by simp [hnotsep], by simp [heq]⟩
    | sep =>
      simp only [splitFirstSep, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp
    | tag =>
      simp only [splitFirstSep] at h
      rcases Option.map_eq_some_iff.mp h with ⟨p, hp, hpeq⟩
      obtain ⟨rfl, rfl⟩ := hpeq
      obtain ⟨hnotsep, heq⟩ := ih hp
      exact ⟨by simp [hnotsep], by simp [heq]⟩

private theorem first_sep_unique {s₁ s₂ r₁ r₂ : List A4}
    (h₁ : TaggedLetter.sep ∉ s₁) (h₂ : TaggedLetter.sep ∉ s₂)
    (heq : s₁ ++ [.sep] ++ r₁ = s₂ ++ [.sep] ++ r₂) :
    s₁ = s₂ ∧ r₁ = r₂ := by
  have hlen : s₁.length = s₂.length := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hget : (s₁ ++ [.sep] ++ r₁)[s₁.length]? = (s₂ ++ [.sep] ++ r₂)[s₁.length]? :=
        congrArg (·[s₁.length]?) heq
      have hL : (s₁ ++ [.sep] ++ r₁)[s₁.length]? = some TaggedLetter.sep := by
        simp [List.append_assoc]
      have hR : (s₂ ++ [.sep] ++ r₂)[s₁.length]? = some s₂[s₁.length] := by
        simp [List.append_assoc, List.getElem?_append_left hlt]
      rw [hL, hR, Option.some.injEq] at hget
      exact h₂ (hget ▸ List.getElem_mem hlt)
    · have hget : (s₁ ++ [.sep] ++ r₁)[s₂.length]? = (s₂ ++ [.sep] ++ r₂)[s₂.length]? :=
        congrArg (·[s₂.length]?) heq
      have hL : (s₁ ++ [.sep] ++ r₁)[s₂.length]? = some s₁[s₂.length] := by
        simp [List.append_assoc, List.getElem?_append_left hgt]
      have hR : (s₂ ++ [.sep] ++ r₂)[s₂.length]? = some TaggedLetter.sep := by
        simp [List.append_assoc]
      rw [hL, hR, Option.some.injEq] at hget
      exact h₁ (hget.symm ▸ List.getElem_mem hgt)
  have heq' : s₁ ++ (.sep :: r₁) = s₂ ++ (.sep :: r₂) := by
    simpa [List.append_assoc] using heq
  obtain ⟨hs, hr⟩ := List.append_inj heq' hlen
  exact ⟨hs, by simpa using hr⟩

private theorem mem_wordMonoid_gap_sep_cases {I J : Set (List A4)} {m : List A4}
    (hm : m ∈ WordMonoid (langMul (interiorGap I J) {[TaggedLetter.sep]})) :
    m = [] ∨ ∃ g ∈ interiorGap I J, ∃ m' ∈ WordMonoid (langMul (interiorGap I J) {[TaggedLetter.sep]}),
      m = g ++ [.sep] ++ m' := by
  rcases hm with ⟨ws, hws, rfl⟩
  cases ws with
  | nil => left; rfl
  | cons w rest =>
    right
    have hw := hws w (by simp)
    rcases hw with ⟨g, hg, sep_w, hsep_w, rfl⟩
    rw [Set.mem_singleton_iff] at hsep_w
    subst hsep_w
    refine ⟨g, hg, rest.flatten, ⟨rest, fun z hz => hws z (by simp [hz]), rfl⟩, by simp⟩

theorem checkInteriorAndEnd4_iff (rest : List A4) :
    checkInteriorAndEnd4 rest = true ↔
      rest ∈ langMul
        (WordMonoid (langMul (interiorGap (taggedI isRedBool shortlexPosEncode)
          (taggedJ isRedBool shortlexPosEncode)) {[TaggedLetter.sep]}))
        (taggedJ isRedBool shortlexPosEncode) := by
  let I := taggedI isRedBool shortlexPosEncode
  let J := taggedJ isRedBool shortlexPosEncode
  induction hn : rest.length using Nat.strong_induction_on generalizing rest with
  | _ n ih =>
    subst hn
    rw [checkInteriorAndEnd4]
    split
    next hs =>
      have hnotsep : TaggedLetter.sep ∉ rest := (splitFirstSep_none_iff rest).mp hs
      rw [checkTaggedJ4_iff]
      constructor
      · intro hj
        exact ⟨[], nil_mem_wordMonoid _, rest, hj, by simp⟩
      · rintro ⟨m, hm, j, hj, rfl⟩
        rcases mem_wordMonoid_gap_sep_cases hm with rfl | ⟨g, _, m', _, rfl⟩
        · simpa using hj
        · exfalso; apply hnotsep; simp
    next seg rest' hs =>
      obtain ⟨hseg_ns, hrest_eq⟩ := splitFirstSep_some hs
      have hlt : rest'.length < rest.length := splitFirstSep_snd_length_lt hs
      simp only [Bool.and_eq_true, Bool.not_eq_true']
      have hih : checkInteriorAndEnd4 rest' = true ↔
          rest' ∈ langMul (WordMonoid (langMul (interiorGap I J) {[TaggedLetter.sep]})) J :=
        ih rest'.length hlt rest' rfl
      rw [hih]
      constructor
      · rintro ⟨hnotji, hrest'⟩
        have hji : seg ∉ langMul J I := by
          intro hmem
          have := (checkLangMulJI4_iff seg).mpr hmem
          simp [hnotji] at this
        have hseg_gap : seg ∈ interiorGap I J :=
          ⟨mem_unmarkedWords_iff_sep_not_mem.mpr hseg_ns, hji⟩
        rcases hrest' with ⟨m', hm', j, hj, rfl⟩
        have hm : seg ++ [.sep] ++ m' ∈ WordMonoid (langMul (interiorGap I J) {[TaggedLetter.sep]}) := by
          have h1 : seg ++ [.sep] ∈ langMul (interiorGap I J) {[TaggedLetter.sep]} :=
            ⟨seg, hseg_gap, [.sep], rfl, rfl⟩
          exact append_mem_wordMonoid (mem_wordMonoid_of_mem h1) hm'
        refine ⟨seg ++ [.sep] ++ m', hm, j, hj, ?_⟩
        rw [hrest_eq]; simp [List.append_assoc]
      · rintro ⟨m, hm, j, hj, hmjeq⟩
        rcases mem_wordMonoid_gap_sep_cases hm with rfl | ⟨g, hg, m', hm', rfl⟩
        · exfalso
          have hjsep : TaggedLetter.sep ∉ j :=
            mem_unmarkedWords_iff_sep_not_mem.mp (taggedJ_subset_unmarked isRedBool shortlexPosEncode hj)
          apply hjsep
          change [] ++ j = rest at hmjeq
          rw [List.nil_append] at hmjeq
          rw [hmjeq, hrest_eq]
          simp
        · have hg_ns : TaggedLetter.sep ∉ g := mem_unmarkedWords_iff_sep_not_mem.mp hg.1
          have heq_cat : seg ++ [.sep] ++ rest' = g ++ [.sep] ++ (m' ++ j) := by
            rw [← hrest_eq, ← hmjeq]
            simp [List.append_assoc]
          obtain ⟨rfl, htail⟩ := first_sep_unique hseg_ns hg_ns heq_cat
          refine ⟨?_, m', hm', j, hj, htail.symm⟩
          have hnotji : seg ∉ langMul J I := hg.2
          by_contra htrue
          have hbool : checkLangMulJI4 seg = true := by
            cases hc : checkLangMulJI4 seg <;> simp_all
          exact hnotji ((checkLangMulJI4_iff seg).mp hbool)

/-- Soundness and completeness of `decFourLetter` for `fourLetterCode`. -/
theorem decFourLetter_iff (u : List A4) :
    decFourLetter u = true ↔ u ∈ fourLetterCode := by
  unfold decFourLetter fourLetterCode taggedCode taggedSourceCode
  cases hs : splitFirstSep u with
  | none =>
    have hnotsep : TaggedLetter.sep ∉ u := (splitFirstSep_none_iff u).mp hs
    simp only [Bool.false_eq_true, false_iff]
    rintro ⟨i, _, _, ⟨a_w, ha_w, t, _, rfl⟩, rfl⟩
    rw [Set.mem_singleton_iff] at ha_w
    subst ha_w
    apply hnotsep
    simp
  | some p =>
    rcases p with ⟨seg₀, rest⟩
    obtain ⟨hseg₀_ns, hu_eq⟩ := splitFirstSep_some hs
    simp only [Bool.and_eq_true, checkTaggedI4_iff, checkInteriorAndEnd4_iff]
    constructor
    · rintro ⟨hi, hrest⟩
      refine ⟨seg₀, hi, [.sep] ++ rest, ⟨[.sep], rfl, rest, hrest, rfl⟩, ?_⟩
      rw [hu_eq]; simp [List.append_assoc]
    · rintro ⟨i, hi, _, ⟨a_w, ha_w, t, ht, rfl⟩, heq⟩
      rw [Set.mem_singleton_iff] at ha_w
      subst ha_w
      have hi_ns : TaggedLetter.sep ∉ i :=
        mem_unmarkedWords_iff_sep_not_mem.mp (taggedI_subset_unmarked isRedBool shortlexPosEncode hi)
      have heq_cat : seg₀ ++ [.sep] ++ rest = i ++ [.sep] ++ t := by
        rw [← hu_eq, ← heq]
        simp [List.append_assoc]
      obtain ⟨rfl, rfl⟩ := first_sep_unique hseg₀_ns hi_ns heq_cat
      exact ⟨hi, ht⟩

end FunctionalSpec

section SourceMachineTypes

/-- Stacks holding `Bool` values (output, bitmasks, decoded `Bool⁺`-words, unary counters). -/
inductive SrcBoolStk : Type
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
  deriving DecidableEq, Repr, Inhabited

instance : Fintype SrcBoolStk where
  elems :=
    {.out, .word, .maskCtr, .maskBits, .maskBits1, .maskBits2,
      .idx1, .idx2, .w1, .w2, .boolAux1, .boolAux2}
  complete x := by cases x <;> simp

/-- Stacks holding `A4` source symbols. -/
inductive SrcA4Stk : Type
  | src
  | seg
  | segWork
  | jiPrefixRev
  | jiSuffix
  | srcAux
  deriving DecidableEq, Repr, Inhabited

instance : Fintype SrcA4Stk where
  elems := {.src, .seg, .segWork, .jiPrefixRev, .jiSuffix, .srcAux}
  complete x := by cases x <;> simp

/-- Stack index type of the four-letter source `FinTM2`. -/
abbrev SrcStkId : Type := SrcBoolStk ⊕ SrcA4Stk

/-- Stack element alphabet `Γ : SrcStkId → Type`, finite for every stack. -/
abbrev SrcStkAlpha : SrcStkId → Type
  | .inl _ => Bool
  | .inr _ => A4

instance instFintypeSrcStkAlpha (k : SrcStkId) : Fintype (SrcStkAlpha k) := by
  cases k <;> dsimp [SrcStkAlpha] <;> infer_instance

instance instDecidableEqSrcStkAlpha (k : SrcStkId) : DecidableEq (SrcStkAlpha k) := by
  cases k <;> dsimp [SrcStkAlpha] <;> infer_instance

/-- Finite register memory `σ` of the four-letter source `FinTM2` (no `dfa`/`flagHMap`). -/
structure SrcReg : Type where
  curBool      : Option Bool := none
  curBool2     : Option Bool := none
  curA4        : Option A4 := none
  flagParity   : Bool := false
  flagEq       : Bool := false
  flagBit      : Bool := false
  flagFound    : Bool := false
  flagOk       : Bool := false
  flagNonempty : Bool := false
  flagI        : Bool := false
  flagJ        : Bool := false
  flagJI       : Bool := false
  flagLoopJI   : Bool := false
  flagEnd      : Bool := false
  flagLoopMain : Bool := false
  flagFinal    : Bool := false
  firstBit     : Bool := false
  lastBit      : Bool := false
  deriving DecidableEq, Repr, Inhabited

private abbrev SrcRegRep : Type :=
  (Option Bool × Option Bool × Option A4) ×
  (Bool × Bool × Bool × Bool × Bool) ×
  (Bool × Bool × Bool × Bool × Bool) ×
  (Bool × Bool × Bool × Bool × Bool)

private def srcRegEquiv : SrcReg ≃ SrcRegRep where
  toFun r :=
    ((r.curBool, r.curBool2, r.curA4),
     (r.flagParity, r.flagEq, r.flagBit, r.flagFound, r.flagOk),
     (r.flagNonempty, r.flagI, r.flagJ, r.flagJI, r.flagLoopJI),
     (r.flagEnd, r.flagLoopMain, r.flagFinal, r.firstBit, r.lastBit))
  invFun x :=
    ⟨x.1.1, x.1.2.1, x.1.2.2,
     x.2.1.1, x.2.1.2.1, x.2.1.2.2.1, x.2.1.2.2.2.1, x.2.1.2.2.2.2,
     x.2.2.1.1, x.2.2.1.2.1, x.2.2.1.2.2.1, x.2.2.1.2.2.2.1, x.2.2.1.2.2.2.2,
     x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1, x.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2⟩
  left_inv r := by cases r; rfl
  right_inv x := by
    rcases x with ⟨⟨a, b, c⟩, ⟨d, e, f, g, h⟩, ⟨i, j, k, l, m⟩, ⟨n, o, p, q, s⟩⟩
    rfl

instance : Fintype SrcReg :=
  Fintype.ofEquiv _ srcRegEquiv.symm

abbrev SrcAct := Act SrcStkId SrcStkAlpha SrcReg
abbrev SrcProg := Prog SrcStkId SrcStkAlpha SrcReg
abbrev SrcState := TMState SrcStkId SrcStkAlpha SrcReg

abbrev bstk (s : SrcState) (k : SrcBoolStk) : List Bool := s.stk (.inl k)
abbrev astk (s : SrcState) (k : SrcA4Stk) : List A4 := s.stk (.inr k)

def pushB (k : SrcBoolStk) (f : SrcReg → Bool) : SrcAct := .push (.inl k) f
def peekB (k : SrcBoolStk) (f : SrcReg → Option Bool → SrcReg) : SrcAct := .peek (.inl k) f
def popB (k : SrcBoolStk) (f : SrcReg → Option Bool → SrcReg) : SrcAct := .pop (.inl k) f
def pushA (k : SrcA4Stk) (f : SrcReg → A4) : SrcAct := .push (.inr k) f
def peekA (k : SrcA4Stk) (f : SrcReg → Option A4 → SrcReg) : SrcAct := .peek (.inr k) f
def popA (k : SrcA4Stk) (f : SrcReg → Option A4 → SrcReg) : SrcAct := .pop (.inr k) f
def loadR (f : SrcReg → SrcReg) : SrcAct := .load f

end SourceMachineTypes

section PrimitiveSubroutines

/-- Pop every element from a `SrcBoolStk`. -/
def clearB (k : SrcBoolStk) : SrcProg :=
  .seq (.act (popB k fun r x => { r with curBool := x }))
    (.while (fun r => r.curBool.isSome)
      (.act (popB k fun r x => { r with curBool := x })))

/-- Pop every element from a `SrcA4Stk`. -/
def clearA (k : SrcA4Stk) : SrcProg :=
  .seq (.act (popA k fun r x => { r with curA4 := x }))
    (.while (fun r => r.curA4.isSome)
      (.act (popA k fun r x => { r with curA4 := x })))

/-- Reverse-move all booleans from `kSrc` onto `dst`. -/
def moveRevB (kSrc dst : SrcBoolStk) : SrcProg :=
  .seq (.act (popB kSrc fun r x => { r with curBool := x }))
    (.while (fun r => r.curBool.isSome)
      (.act (.seq (pushB dst fun r => r.curBool.getD false)
        (popB kSrc fun r x => { r with curBool := x }))))

/-- Reverse-move all `A4` symbols from `kSrc` onto `dst`. -/
def moveRevA (kSrc dst : SrcA4Stk) : SrcProg :=
  .seq (.act (popA kSrc fun r x => { r with curA4 := x }))
    (.while (fun r => r.curA4.isSome)
      (.act (.seq (pushA dst fun r => r.curA4.getD .sep)
        (popA kSrc fun r x => { r with curA4 := x }))))

/-- Non-destructively copy `kSrc` onto `dst` (preserving `kSrc` and clearing scratch `aux`). -/
def copyB (kSrc dst aux : SrcBoolStk) : SrcProg :=
  .seq (moveRevB kSrc aux)
    (.seq (.act (popB aux fun r x => { r with curBool := x }))
      (.while (fun r => r.curBool.isSome)
        (.act (.seq (pushB kSrc fun r => r.curBool.getD false)
          (.seq (pushB dst fun r => r.curBool.getD false)
            (popB aux fun r x => { r with curBool := x }))))))

/-- Non-destructively copy `kSrc` onto `dst` (preserving `kSrc` and clearing scratch `aux`). -/
def copyA (kSrc dst aux : SrcA4Stk) : SrcProg :=
  .seq (moveRevA kSrc aux)
    (.seq (.act (popA aux fun r x => { r with curA4 := x }))
      (.while (fun r => r.curA4.isSome)
        (.act (.seq (pushA kSrc fun r => r.curA4.getD .sep)
          (.seq (pushA dst fun r => r.curA4.getD .sep)
            (popA aux fun r x => { r with curA4 := x }))))))

/-- Reverse a `SrcBoolStk` in place using two empty scratch stacks. -/
def reverseB (k aux1 aux2 : SrcBoolStk) : SrcProg :=
  .seq (moveRevB k aux1) (.seq (moveRevB aux1 aux2) (moveRevB aux2 k))

/-- Convert `M` unary `true` marks on `ctr` into `(toBitsLSB M).reverse` on `outRev`. -/
def unaryToBinaryProg (ctr outRev tmp : SrcBoolStk) : SrcProg :=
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

/-- Decode 0-based unary index `idx` on `idxStk` into `shortlexPosDecode idx`
(or its reverse) on `dstStk`, pushing `true` twice onto `.boolAux1` before `unaryToBinaryProg`. -/
def decodeWPosProg (idxStk dstStk : SrcBoolStk) (revOut : Bool) : SrcProg :=
  let base :=
    .seq (copyB idxStk .boolAux1 .boolAux2)
      (.seq (.act (.seq (pushB .boolAux1 fun _ => true) (pushB .boolAux1 fun _ => true)))
        (.seq (unaryToBinaryProg .boolAux1 dstStk .boolAux2)
          (.act (popB dstStk fun r _ => r))))
  if revOut then .seq base (reverseB dstStk .boolAux1 .boolAux2) else base

/-- Non-destructively test `stk a == stk b`, storing the result in `flagEq`. -/
def eqBoolStkProg (a b aux1 aux2 : SrcBoolStk) : SrcProg :=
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
def strictPrefixRedProg (targetRed : Bool) : SrcProg :=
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

end PrimitiveSubroutines

section PrimitiveSpecs

private theorem head?_toList_append_tail {α : Type*} (l : List α) :
    l.head?.toList ++ l.tail = l := by
  cases l <;> rfl

private theorem popB_curBool_eval (k : SrcBoolStk) (s : SrcState) :
    (popB k fun r x => { r with curBool := x }).eval s =
      ⟨{ s.var with curBool := (bstk s k).head? },
        Function.update s.stk (.inl k) (bstk s k).tail⟩ :=
  rfl

private theorem popA_curA4_eval (k : SrcA4Stk) (s : SrcState) :
    (popA k fun r x => { r with curA4 := x }).eval s =
      ⟨{ s.var with curA4 := (astk s k).head? },
        Function.update s.stk (.inr k) (astk s k).tail⟩ :=
  rfl

def clearB_spec (k : SrcBoolStk) :
    Spec (clearB k)
      (fun _ => True)
      (fun s s' =>
        bstk s' k = [] ∧
        StkEqOutside {.inl k} s s' ∧
        s'.var = { s.var with curBool := none })
      (fun s => 2 + 2 * (bstk s k).length) := by
  let inv : SrcState → Prop := fun s => s.var.curBool = none → bstk s k = []
  let μ : SrcState → ℕ := fun s => (bstk s k).length + if s.var.curBool.isSome then 1 else 0
  let postLoop : SrcState → SrcState → Prop := fun s s' =>
    bstk s' k = [] ∧
    StkEqOutside {.inl k} s s' ∧
    s'.var = { s.var with curBool := none }
  refine Spec.weaken
    (Spec.seq (Spec.act (popB k fun r x => { r with curBool := x }))
      (computableWhile inv μ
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
      refine ⟨hk, (StkEqOutside.update_of_mem s (by simp) _ _).trans hother, ?_⟩
      rw [hvar]
    · dsimp [μ, bstk]
      rw [Function.update_self, hsome]
      cases hstk : s.stk (.inl k)
      · simp
      · simp; omega
  · intro s hinv hc
    have hnone : s.var.curBool = none := by
      cases hcb : s.var.curBool <;> simp_all
    refine ⟨⟨hinv hnone, StkEqOutside.refl _ _, ?_⟩, by omega⟩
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
    refine ⟨hk, (StkEqOutside.act_pop (by simp) _).trans hother, ?_⟩
    rw [hvar, popB_curBool_eval]

def clearA_spec (k : SrcA4Stk) :
    Spec (clearA k)
      (fun _ => True)
      (fun s s' =>
        astk s' k = [] ∧
        StkEqOutside {.inr k} s s' ∧
        s'.var = { s.var with curA4 := none })
      (fun s => 2 + 2 * (astk s k).length) := by
  let inv : SrcState → Prop := fun s => s.var.curA4 = none → astk s k = []
  let μ : SrcState → ℕ := fun s => (astk s k).length + if s.var.curA4.isSome then 1 else 0
  let postLoop : SrcState → SrcState → Prop := fun s s' =>
    astk s' k = [] ∧
    StkEqOutside {.inr k} s s' ∧
    s'.var = { s.var with curA4 := none }
  refine Spec.weaken
    (Spec.seq (Spec.act (popA k fun r x => { r with curA4 := x }))
      (computableWhile inv μ
        (fun s s' => s' = (popA k fun r x => { r with curA4 := x }).eval s)
        postLoop
        (fun _ => 1)
        (fun s => 1 + 2 * μ s)
        (Spec.weaken (Spec.act _) (fun _ _ => trivial) (fun _ _ _ h => h) (fun _ _ => le_rfl))
        ?_ ?_)
      ?_ ?_)
    (fun _ hs => hs) ?_ (fun _ _ => le_rfl)
  · intro s s' _ hc heq
    subst heq
    rw [popA_curA4_eval]
    have hsome : s.var.curA4.isSome = true := hc
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hnone
      dsimp [astk] at hnone ⊢
      rw [Function.update_self]
      cases hstk : s.stk (.inr k) with
      | nil => rfl
      | cons hd tl => simp [hstk] at hnone
    · dsimp [μ, astk]
      rw [Function.update_self, hsome]
      cases hstk : s.stk (.inr k) <;> simp
    · intro s'' ⟨hk, hother, hvar⟩
      refine ⟨hk, (StkEqOutside.update_of_mem s (by simp) _ _).trans hother, ?_⟩
      rw [hvar]
    · dsimp [μ, astk]
      rw [Function.update_self, hsome]
      cases hstk : s.stk (.inr k)
      · simp
      · simp; omega
  · intro s hinv hc
    have hnone : s.var.curA4 = none := by
      cases hcb : s.var.curA4 <;> simp_all
    refine ⟨⟨hinv hnone, StkEqOutside.refl _ _, ?_⟩, by omega⟩
    cases hvar : s.var
    simp only [hvar] at hnone
    subst hnone
    rfl
  · intro s s₁ _ heq
    subst heq
    rw [popA_curA4_eval]
    intro hnone
    dsimp [astk] at hnone ⊢
    rw [Function.update_self]
    cases hstk : s.stk (.inr k) with
    | nil => rfl
    | cons hd tl => simp [hstk] at hnone
  · intro s s₁ _ heq
    subst heq
    rw [popA_curA4_eval]
    dsimp [μ, astk]
    rw [Function.update_self]
    cases hstk : s.stk (.inr k)
    · simp
    · simp; omega
  · intro s s'' _ ⟨s₁, hs₁, hk, hother, hvar⟩
    subst hs₁
    refine ⟨hk, (StkEqOutside.act_pop (by simp) _).trans hother, ?_⟩
    rw [hvar, popA_curA4_eval]

private theorem step_moveRevB_eval (kSrc dst : SrcBoolStk) (hne : kSrc ≠ dst) (s : SrcState) :
    ((Act.seq (pushB dst fun r => r.curBool.getD false)
      (popB kSrc fun r x => { r with curBool := x })).eval s) =
      ⟨{ s.var with curBool := (bstk s kSrc).head? },
        Function.update
          (Function.update s.stk (.inl dst) (s.var.curBool.getD false :: bstk s dst))
          (.inl kSrc) (bstk s kSrc).tail⟩ := by
  have hne_stk : (Sum.inl kSrc : SrcStkId) ≠ .inl dst := fun h => hne (Sum.inl.inj h)
  simp only [Act.eval, pushB, popB, bstk, Function.update_of_ne hne_stk]

private theorem step_moveRevA_eval (kSrc dst : SrcA4Stk) (hne : kSrc ≠ dst) (s : SrcState) :
    ((Act.seq (pushA dst fun r => r.curA4.getD .sep)
      (popA kSrc fun r x => { r with curA4 := x })).eval s) =
      ⟨{ s.var with curA4 := (astk s kSrc).head? },
        Function.update
          (Function.update s.stk (.inr dst) (s.var.curA4.getD .sep :: astk s dst))
          (.inr kSrc) (astk s kSrc).tail⟩ := by
  have hne_stk : (Sum.inr kSrc : SrcStkId) ≠ .inr dst := fun h => hne (Sum.inr.inj h)
  simp only [Act.eval, pushA, popA, astk, Function.update_of_ne hne_stk]

def moveRevB_spec (kSrc dst : SrcBoolStk) (hne : kSrc ≠ dst) :
    Spec (moveRevB kSrc dst)
      (fun _ => True)
      (fun s s' =>
        bstk s' kSrc = [] ∧
        bstk s' dst = (bstk s kSrc).reverse ++ bstk s dst ∧
        StkEqOutside {.inl kSrc, .inl dst} s s' ∧
        s'.var = { s.var with curBool := none })
      (fun s => 2 + 3 * (bstk s kSrc).length) := by
  have hne_stk : (Sum.inl kSrc : SrcStkId) ≠ .inl dst := fun h => hne (Sum.inl.inj h)
  let inv : SrcState → Prop := fun s => s.var.curBool = none → bstk s kSrc = []
  let μ : SrcState → ℕ := fun s => (bstk s kSrc).length + if s.var.curBool.isSome then 1 else 0
  let postLoop : SrcState → SrcState → Prop := fun s s' =>
    bstk s' kSrc = [] ∧
    bstk s' dst = (bstk s kSrc).reverse ++ (s.var.curBool.toList ++ bstk s dst) ∧
    StkEqOutside {.inl kSrc, .inl dst} s s' ∧
    s'.var = { s.var with curBool := none }
  let bodyAct : SrcAct := .seq (pushB dst fun r => r.curBool.getD false)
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
    have hstep_out : StkEqOutside {.inl kSrc, .inl dst} s (bodyAct.eval s) := by
      intro j hj
      simp only [bodyAct, Act.eval, pushB, popB, Finset.mem_insert,
        Finset.mem_singleton, not_or] at hj ⊢
      rw [Function.update_of_ne hj.1, Function.update_of_ne hj.2]
    rw [step_moveRevB_eval kSrc dst hne] at hstep_out ⊢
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
      refine ⟨hk, ?_, hstep_out.trans hother, ?_⟩
      · rw [hdst]
        dsimp [bstk]
        rw [Function.update_self, Function.update_of_ne hne_stk.symm, Function.update_self, hb]
        cases hstk : s.stk (.inl kSrc) with
        | nil => simp
        | cons hd tl => simp [List.append_assoc]
      · rw [hvar]
    · dsimp [μ, bstk]
      rw [Function.update_self, hsome]
      cases hstk : s.stk (.inl kSrc)
      · simp
      · simp; omega
  · intro s hinv hc
    have hnone : s.var.curBool = none := by cases hcb : s.var.curBool <;> simp_all
    refine ⟨⟨hinv hnone, ?_, StkEqOutside.refl _ _, ?_⟩, by omega⟩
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
    have hother0 : StkEqOutside {.inl kSrc, .inl dst} s ((popB kSrc fun r x => { r with curBool := x }).eval s) :=
      StkEqOutside.act_pop (by simp) _
    rw [popB_curBool_eval] at hdst hvar
    refine ⟨hk, ?_, hother0.trans hother, ?_⟩
    · rw [hdst]
      dsimp [bstk]
      rw [Function.update_self, Function.update_of_ne hne_stk.symm]
      cases hstk : s.stk (.inl kSrc) with
      | nil => simp
      | cons hd tl => simp [List.append_assoc]
    · rw [hvar]

def moveRevA_spec (kSrc dst : SrcA4Stk) (hne : kSrc ≠ dst) :
    Spec (moveRevA kSrc dst)
      (fun _ => True)
      (fun s s' =>
        astk s' kSrc = [] ∧
        astk s' dst = (astk s kSrc).reverse ++ astk s dst ∧
        StkEqOutside {.inr kSrc, .inr dst} s s' ∧
        s'.var = { s.var with curA4 := none })
      (fun s => 2 + 3 * (astk s kSrc).length) := by
  have hne_stk : (Sum.inr kSrc : SrcStkId) ≠ .inr dst := fun h => hne (Sum.inr.inj h)
  let inv : SrcState → Prop := fun s => s.var.curA4 = none → astk s kSrc = []
  let μ : SrcState → ℕ := fun s => (astk s kSrc).length + if s.var.curA4.isSome then 1 else 0
  let postLoop : SrcState → SrcState → Prop := fun s s' =>
    astk s' kSrc = [] ∧
    astk s' dst = (astk s kSrc).reverse ++ (s.var.curA4.toList ++ astk s dst) ∧
    StkEqOutside {.inr kSrc, .inr dst} s s' ∧
    s'.var = { s.var with curA4 := none }
  let bodyAct : SrcAct := .seq (pushA dst fun r => r.curA4.getD .sep)
    (popA kSrc fun r x => { r with curA4 := x })
  refine Spec.weaken
    (Spec.seq (Spec.act (popA kSrc fun r x => { r with curA4 := x }))
      (computableWhile inv μ (fun s s' => s' = bodyAct.eval s) postLoop
        (fun _ => 1) (fun s => 1 + 2 * μ s)
        (Spec.weaken (Spec.act _) (fun _ _ => trivial) (fun _ _ _ h => h) (fun _ _ => le_rfl))
        ?_ ?_)
      ?_ ?_)
    (fun _ hs => hs) ?_ (fun _ _ => le_rfl)
  · intro s s' _ hc heq
    subst heq
    have hstep_out : StkEqOutside {.inr kSrc, .inr dst} s (bodyAct.eval s) := by
      intro j hj
      simp only [bodyAct, Act.eval, pushA, popA, Finset.mem_insert,
        Finset.mem_singleton, not_or] at hj ⊢
      rw [Function.update_of_ne hj.1, Function.update_of_ne hj.2]
    rw [step_moveRevA_eval kSrc dst hne] at hstep_out ⊢
    have hsome : s.var.curA4.isSome = true := hc
    obtain ⟨ch, hch⟩ : ∃ ch, s.var.curA4 = some ch := Option.isSome_iff_exists.mp hsome
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hnone
      dsimp [astk] at hnone ⊢
      rw [Function.update_self]
      cases hstk : s.stk (.inr kSrc) with
      | nil => rfl
      | cons hd tl => simp [hstk] at hnone
    · dsimp [μ, astk]
      rw [Function.update_self, hsome]
      cases hstk : s.stk (.inr kSrc) <;> simp
    · intro s'' ⟨hk, hdst, hother, hvar⟩
      refine ⟨hk, ?_, hstep_out.trans hother, ?_⟩
      · rw [hdst]
        dsimp [astk]
        rw [Function.update_self, Function.update_of_ne hne_stk.symm, Function.update_self, hch]
        cases hstk : s.stk (.inr kSrc) with
        | nil => simp
        | cons hd tl => simp [List.append_assoc]
      · rw [hvar]
    · dsimp [μ, astk]
      rw [Function.update_self, hsome]
      cases hstk : s.stk (.inr kSrc)
      · simp
      · simp; omega
  · intro s hinv hc
    have hnone : s.var.curA4 = none := by cases hcb : s.var.curA4 <;> simp_all
    refine ⟨⟨hinv hnone, ?_, StkEqOutside.refl _ _, ?_⟩, by omega⟩
    · simp [hinv hnone, hnone]
    · cases hvar : s.var
      simp only [hvar] at hnone
      subst hnone
      rfl
  · intro s s₁ _ heq
    subst heq
    rw [popA_curA4_eval]
    intro hnone
    dsimp [astk] at hnone ⊢
    rw [Function.update_self]
    cases hstk : s.stk (.inr kSrc) with
    | nil => rfl
    | cons hd tl => simp [hstk] at hnone
  · intro s s₁ _ heq
    subst heq
    rw [popA_curA4_eval]
    dsimp [μ, astk]
    rw [Function.update_self]
    cases hstk : s.stk (.inr kSrc)
    · simp
    · simp; omega
  · intro s s'' _ ⟨s₁, hs₁, hk, hdst, hother, hvar⟩
    subst hs₁
    have hother0 : StkEqOutside {.inr kSrc, .inr dst} s ((popA kSrc fun r x => { r with curA4 := x }).eval s) :=
      StkEqOutside.act_pop (by simp) _
    rw [popA_curA4_eval] at hdst hvar
    refine ⟨hk, ?_, hother0.trans hother, ?_⟩
    · rw [hdst]
      dsimp [astk]
      rw [Function.update_self, Function.update_of_ne hne_stk.symm]
      cases hstk : s.stk (.inr kSrc) with
      | nil => simp
      | cons hd tl => simp [List.append_assoc]
    · rw [hvar]

private theorem step_copyB_eval (kSrc dst aux : SrcBoolStk) (h1 : kSrc ≠ dst) (h2 : kSrc ≠ aux)
    (h3 : dst ≠ aux) (s : SrcState) :
    ((Act.seq (pushB kSrc fun r => r.curBool.getD false)
      (.seq (pushB dst fun r => r.curBool.getD false)
        (popB aux fun r x => { r with curBool := x }))).eval s) =
      ⟨{ s.var with curBool := (bstk s aux).head? },
        Function.update
          (Function.update
            (Function.update s.stk (.inl kSrc) (s.var.curBool.getD false :: bstk s kSrc))
            (.inl dst) (s.var.curBool.getD false :: bstk s dst))
          (.inl aux) (bstk s aux).tail⟩ := by
  have h1s : (Sum.inl dst : SrcStkId) ≠ .inl kSrc := fun h => h1.symm (Sum.inl.inj h)
  have h2s : (Sum.inl aux : SrcStkId) ≠ .inl kSrc := fun h => h2.symm (Sum.inl.inj h)
  have h3s : (Sum.inl aux : SrcStkId) ≠ .inl dst := fun h => h3.symm (Sum.inl.inj h)
  simp only [Act.eval, pushB, popB, bstk, Function.update_of_ne h1s, Function.update_of_ne h3s,
    Function.update_of_ne h2s]

private theorem step_copyA_eval (kSrc dst aux : SrcA4Stk) (h1 : kSrc ≠ dst) (h2 : kSrc ≠ aux)
    (h3 : dst ≠ aux) (s : SrcState) :
    ((Act.seq (pushA kSrc fun r => r.curA4.getD .sep)
      (.seq (pushA dst fun r => r.curA4.getD .sep)
        (popA aux fun r x => { r with curA4 := x }))).eval s) =
      ⟨{ s.var with curA4 := (astk s aux).head? },
        Function.update
          (Function.update
            (Function.update s.stk (.inr kSrc) (s.var.curA4.getD .sep :: astk s kSrc))
            (.inr dst) (s.var.curA4.getD .sep :: astk s dst))
          (.inr aux) (astk s aux).tail⟩ := by
  have h1s : (Sum.inr dst : SrcStkId) ≠ .inr kSrc := fun h => h1.symm (Sum.inr.inj h)
  have h2s : (Sum.inr aux : SrcStkId) ≠ .inr kSrc := fun h => h2.symm (Sum.inr.inj h)
  have h3s : (Sum.inr aux : SrcStkId) ≠ .inr dst := fun h => h3.symm (Sum.inr.inj h)
  simp only [Act.eval, pushA, popA, astk, Function.update_of_ne h1s, Function.update_of_ne h3s,
    Function.update_of_ne h2s]

def copyB_spec (kSrc dst aux : SrcBoolStk) (h1 : kSrc ≠ dst) (h2 : kSrc ≠ aux) (h3 : dst ≠ aux) :
    Spec (copyB kSrc dst aux)
      (fun s => bstk s aux = [])
      (fun s s' =>
        bstk s' kSrc = bstk s kSrc ∧
        bstk s' dst = bstk s kSrc ++ bstk s dst ∧
        bstk s' aux = [] ∧
        StkEqOutside {.inl kSrc, .inl dst, .inl aux} s s' ∧
        s'.var = { s.var with curBool := none })
      (fun s => 4 + 6 * (bstk s kSrc).length) := by
  have h1s : (Sum.inl kSrc : SrcStkId) ≠ .inl dst := fun h => h1 (Sum.inl.inj h)
  have h2s : (Sum.inl kSrc : SrcStkId) ≠ .inl aux := fun h => h2 (Sum.inl.inj h)
  have h3s : (Sum.inl dst : SrcStkId) ≠ .inl aux := fun h => h3 (Sum.inl.inj h)
  let inv : SrcState → Prop := fun s => s.var.curBool = none → bstk s aux = []
  let μ : SrcState → ℕ := fun s => (bstk s aux).length + if s.var.curBool.isSome then 1 else 0
  let postLoop : SrcState → SrcState → Prop := fun s s' =>
    bstk s' aux = [] ∧
    bstk s' kSrc = (bstk s aux).reverse ++ (s.var.curBool.toList ++ bstk s kSrc) ∧
    bstk s' dst = (bstk s aux).reverse ++ (s.var.curBool.toList ++ bstk s dst) ∧
    StkEqOutside {.inl kSrc, .inl dst, .inl aux} s s' ∧
    s'.var = { s.var with curBool := none }
  let bodyAct : SrcAct := .seq (pushB kSrc fun r => r.curBool.getD false)
    (.seq (pushB dst fun r => r.curBool.getD false)
      (popB aux fun r x => { r with curBool := x }))
  let restProg : SrcProg :=
    .seq (.act (popB aux fun r x => { r with curBool := x }))
      (.while (fun r => r.curBool.isSome) (.act bodyAct))
  have hrest : Spec restProg
      (fun _ => True)
      (fun s s' =>
        bstk s' aux = [] ∧
        bstk s' kSrc = (bstk s aux).reverse ++ bstk s kSrc ∧
        bstk s' dst = (bstk s aux).reverse ++ bstk s dst ∧
        StkEqOutside {.inl kSrc, .inl dst, .inl aux} s s' ∧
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
      have hstep_out : StkEqOutside {.inl kSrc, .inl dst, .inl aux} s (bodyAct.eval s) := by
        intro j hj
        simp only [bodyAct, Act.eval, pushB, popB, Finset.mem_insert,
          Finset.mem_singleton, not_or] at hj ⊢
        rw [Function.update_of_ne hj.2.2, Function.update_of_ne hj.2.1, Function.update_of_ne hj.1]
      rw [step_copyB_eval kSrc dst aux h1 h2 h3] at hstep_out ⊢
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
        refine ⟨haux, ?_, ?_, hstep_out.trans hother, ?_⟩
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
        · rw [hvar]
      · dsimp [μ, bstk]
        rw [Function.update_self, hsome]
        cases hstk : s.stk (.inl aux)
        · simp
        · simp; omega
    · intro s hinv hc
      have hnone : s.var.curBool = none := by cases hcb : s.var.curBool <;> simp_all
      refine ⟨⟨hinv hnone, ?_, ?_, StkEqOutside.refl _ _, ?_⟩, by omega⟩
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
      have hother0 : StkEqOutside {.inl kSrc, .inl dst, .inl aux} s
          ((popB aux fun r x => { r with curBool := x }).eval s) :=
        StkEqOutside.act_pop (by simp) _
      rw [popB_curBool_eval] at hk hdst hvar
      refine ⟨haux, ?_, ?_, hother0.trans hother, ?_⟩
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
      · rw [hvar]
  have hm1 : Spec (moveRevB kSrc aux)
      (fun s => bstk s aux = [])
      (fun s s' =>
        bstk s' kSrc = [] ∧
        bstk s' aux = (bstk s kSrc).reverse ∧
        StkEqOutside {.inl kSrc, .inl aux} s s' ∧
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
    have hdst1 : bstk s₁ dst = bstk s dst :=
      hother1.apply (by simp [h1.symm, h3])
    have hrev : (bstk s₁ aux).reverse = bstk s kSrc := by
      rw [haux1, List.reverse_reverse]
    have hother1' : StkEqOutside {.inl kSrc, .inl dst, .inl aux} s s₁ :=
      hother1.mono (by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hx with rfl | rfl <;> simp)
    refine ⟨?_, ?_, haux2, hother1'.trans hother2, ?_⟩
    · rw [hk2, hrev, hk1, List.append_nil]
    · rw [hdst2, hrev, hdst1]
    · rw [hvar2, hvar1]

def copyA_spec (kSrc dst aux : SrcA4Stk) (h1 : kSrc ≠ dst) (h2 : kSrc ≠ aux) (h3 : dst ≠ aux) :
    Spec (copyA kSrc dst aux)
      (fun s => astk s aux = [])
      (fun s s' =>
        astk s' kSrc = astk s kSrc ∧
        astk s' dst = astk s kSrc ++ astk s dst ∧
        astk s' aux = [] ∧
        StkEqOutside {.inr kSrc, .inr dst, .inr aux} s s' ∧
        s'.var = { s.var with curA4 := none })
      (fun s => 4 + 6 * (astk s kSrc).length) := by
  have h1s : (Sum.inr kSrc : SrcStkId) ≠ .inr dst := fun h => h1 (Sum.inr.inj h)
  have h2s : (Sum.inr kSrc : SrcStkId) ≠ .inr aux := fun h => h2 (Sum.inr.inj h)
  have h3s : (Sum.inr dst : SrcStkId) ≠ .inr aux := fun h => h3 (Sum.inr.inj h)
  let inv : SrcState → Prop := fun s => s.var.curA4 = none → astk s aux = []
  let μ : SrcState → ℕ := fun s => (astk s aux).length + if s.var.curA4.isSome then 1 else 0
  let postLoop : SrcState → SrcState → Prop := fun s s' =>
    astk s' aux = [] ∧
    astk s' kSrc = (astk s aux).reverse ++ (s.var.curA4.toList ++ astk s kSrc) ∧
    astk s' dst = (astk s aux).reverse ++ (s.var.curA4.toList ++ astk s dst) ∧
    StkEqOutside {.inr kSrc, .inr dst, .inr aux} s s' ∧
    s'.var = { s.var with curA4 := none }
  let bodyAct : SrcAct := .seq (pushA kSrc fun r => r.curA4.getD .sep)
    (.seq (pushA dst fun r => r.curA4.getD .sep)
      (popA aux fun r x => { r with curA4 := x }))
  let restProg : SrcProg :=
    .seq (.act (popA aux fun r x => { r with curA4 := x }))
      (.while (fun r => r.curA4.isSome) (.act bodyAct))
  have hrest : Spec restProg
      (fun _ => True)
      (fun s s' =>
        astk s' aux = [] ∧
        astk s' kSrc = (astk s aux).reverse ++ astk s kSrc ∧
        astk s' dst = (astk s aux).reverse ++ astk s dst ∧
        StkEqOutside {.inr kSrc, .inr dst, .inr aux} s s' ∧
        s'.var = { s.var with curA4 := none })
      (fun s => 2 + 2 * (astk s aux).length) := by
    refine Spec.weaken
      (Spec.seq (Spec.act (popA aux fun r x => { r with curA4 := x }))
        (computableWhile inv μ (fun s s' => s' = bodyAct.eval s) postLoop
          (fun _ => 1) (fun s => 1 + 2 * μ s)
          (Spec.weaken (Spec.act _) (fun _ _ => trivial) (fun _ _ _ h => h) (fun _ _ => le_rfl))
          ?_ ?_)
        ?_ ?_)
      (fun _ hs => hs) ?_ (fun _ _ => le_rfl)
    · intro s s' _ hc heq
      subst heq
      have hstep_out : StkEqOutside {.inr kSrc, .inr dst, .inr aux} s (bodyAct.eval s) := by
        intro j hj
        simp only [bodyAct, Act.eval, pushA, popA, Finset.mem_insert,
          Finset.mem_singleton, not_or] at hj ⊢
        rw [Function.update_of_ne hj.2.2, Function.update_of_ne hj.2.1, Function.update_of_ne hj.1]
      rw [step_copyA_eval kSrc dst aux h1 h2 h3] at hstep_out ⊢
      have hsome : s.var.curA4.isSome = true := hc
      obtain ⟨ch, hch⟩ : ∃ ch, s.var.curA4 = some ch := Option.isSome_iff_exists.mp hsome
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro hnone
        dsimp [astk] at hnone ⊢
        rw [Function.update_self]
        cases hstk : s.stk (.inr aux) with
        | nil => rfl
        | cons hd tl => simp [hstk] at hnone
      · dsimp [μ, astk]
        rw [Function.update_self, hsome]
        cases hstk : s.stk (.inr aux) <;> simp
      · intro s'' ⟨haux, hk, hdst, hother, hvar⟩
        refine ⟨haux, ?_, ?_, hstep_out.trans hother, ?_⟩
        · rw [hk]
          dsimp [astk]
          rw [Function.update_self, Function.update_of_ne h2s, Function.update_of_ne h1s,
            Function.update_self, hch]
          cases hstk : s.stk (.inr aux) with
          | nil => simp
          | cons hd tl => simp [List.append_assoc]
        · rw [hdst]
          dsimp [astk]
          rw [Function.update_self, Function.update_of_ne h3s, Function.update_self, hch]
          cases hstk : s.stk (.inr aux) with
          | nil => simp
          | cons hd tl => simp [List.append_assoc]
        · rw [hvar]
      · dsimp [μ, astk]
        rw [Function.update_self, hsome]
        cases hstk : s.stk (.inr aux)
        · simp
        · simp; omega
    · intro s hinv hc
      have hnone : s.var.curA4 = none := by cases hcb : s.var.curA4 <;> simp_all
      refine ⟨⟨hinv hnone, ?_, ?_, StkEqOutside.refl _ _, ?_⟩, by omega⟩
      · simp [hinv hnone, hnone]
      · simp [hinv hnone, hnone]
      · cases hvar : s.var
        simp only [hvar] at hnone
        subst hnone
        rfl
    · intro s s₁ _ heq
      subst heq
      rw [popA_curA4_eval]
      intro hnone
      dsimp [astk] at hnone ⊢
      rw [Function.update_self]
      cases hstk : s.stk (.inr aux) with
      | nil => rfl
      | cons hd tl => simp [hstk] at hnone
    · intro s s₁ _ heq
      subst heq
      rw [popA_curA4_eval]
      dsimp [μ, astk]
      rw [Function.update_self]
      cases hstk : s.stk (.inr aux)
      · simp
      · simp; omega
    · intro s s'' _ ⟨s₁, hs₁, haux, hk, hdst, hother, hvar⟩
      subst hs₁
      have hother0 : StkEqOutside {.inr kSrc, .inr dst, .inr aux} s
          ((popA aux fun r x => { r with curA4 := x }).eval s) :=
        StkEqOutside.act_pop (by simp) _
      rw [popA_curA4_eval] at hk hdst hvar
      refine ⟨haux, ?_, ?_, hother0.trans hother, ?_⟩
      · rw [hk]
        dsimp [astk]
        rw [Function.update_self, Function.update_of_ne h2s]
        cases hstk : s.stk (.inr aux) with
        | nil => simp
        | cons hd tl => simp [List.append_assoc]
      · rw [hdst]
        dsimp [astk]
        rw [Function.update_self, Function.update_of_ne h3s]
        cases hstk : s.stk (.inr aux) with
        | nil => simp
        | cons hd tl => simp [List.append_assoc]
      · rw [hvar]
  have hm1 : Spec (moveRevA kSrc aux)
      (fun s => astk s aux = [])
      (fun s s' =>
        astk s' kSrc = [] ∧
        astk s' aux = (astk s kSrc).reverse ∧
        StkEqOutside {.inr kSrc, .inr aux} s s' ∧
        s'.var = { s.var with curA4 := none })
      (fun s => 2 + 3 * (astk s kSrc).length) :=
    Spec.weaken (moveRevA_spec kSrc aux h2)
      (fun _ _ => trivial)
      (fun _ _ haux ⟨hk1, haux1, hother1, hvar1⟩ =>
        ⟨hk1, by simpa [haux] using haux1, hother1, hvar1⟩)
      (fun _ _ => le_rfl)
  refine Spec.weaken
    (Spec.seq hm1 hrest (fun _ _ _ _ => trivial) ?_)
    (fun _ hs => hs) ?_ (fun _ _ => le_rfl)
  · intro s s₁ _ ⟨_, haux1, _, _⟩
    have hlen : (astk s₁ aux).length = (astk s kSrc).length := by
      rw [haux1, List.length_reverse]
    rw [hlen]
    omega
  · intro s s₂ _ ⟨s₁, ⟨hk1, haux1, hother1, hvar1⟩, haux2, hk2, hdst2, hother2, hvar2⟩
    have hdst1 : astk s₁ dst = astk s dst :=
      hother1.apply (by simp [h1.symm, h3])
    have hrev : (astk s₁ aux).reverse = astk s kSrc := by
      rw [haux1, List.reverse_reverse]
    have hother1' : StkEqOutside {.inr kSrc, .inr dst, .inr aux} s s₁ :=
      hother1.mono (by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hx with rfl | rfl <;> simp)
    refine ⟨?_, ?_, haux2, hother1'.trans hother2, ?_⟩
    · rw [hk2, hrev, hk1, List.append_nil]
    · rw [hdst2, hrev, hdst1]
    · rw [hvar2, hvar1]

def reverseB_spec (k aux1 aux2 : SrcBoolStk) (h1 : k ≠ aux1) (h2 : k ≠ aux2) (h3 : aux1 ≠ aux2) :
    Spec (reverseB k aux1 aux2)
      (fun s => bstk s aux1 = [] ∧ bstk s aux2 = [])
      (fun s s' =>
        bstk s' k = (bstk s k).reverse ∧
        bstk s' aux1 = [] ∧
        bstk s' aux2 = [] ∧
        StkEqOutside {.inl k, .inl aux1, .inl aux2} s s' ∧
        s'.var = { s.var with curBool := none })
      (fun s => 6 + 9 * (bstk s k).length) := by
  have h1s : (Sum.inl k : SrcStkId) ≠ .inl aux1 := fun h => h1 (Sum.inl.inj h)
  have h2s : (Sum.inl k : SrcStkId) ≠ .inl aux2 := fun h => h2 (Sum.inl.inj h)
  have h3s : (Sum.inl aux1 : SrcStkId) ≠ .inl aux2 := fun h => h3 (Sum.inl.inj h)
  have hm1 : Spec (moveRevB k aux1)
      (fun s => bstk s aux1 = [] ∧ bstk s aux2 = [])
      (fun s s' =>
        bstk s' k = [] ∧
        bstk s' aux1 = (bstk s k).reverse ++ bstk s aux1 ∧
        StkEqOutside {.inl k, .inl aux1} s s' ∧
        s'.var = { s.var with curBool := none })
      (fun s => 2 + 3 * (bstk s k).length) :=
    Spec.weaken (moveRevB_spec k aux1 h1) (fun _ _ => trivial) (fun _ _ _ h => h) (fun _ _ => le_rfl)
  have hm2 := moveRevB_spec aux1 aux2 h3
  have hm3 := moveRevB_spec aux2 k h2.symm
  have hm23 : Spec (.seq (moveRevB aux1 aux2) (moveRevB aux2 k))
      (fun s => bstk s k = [] ∧ bstk s aux2 = [])
      (fun s s' =>
        bstk s' k = bstk s aux1 ∧
        bstk s' aux1 = [] ∧
        bstk s' aux2 = [] ∧
        StkEqOutside {.inl k, .inl aux1, .inl aux2} s s' ∧
        s'.var = { s.var with curBool := none })
      (fun s => 4 + 6 * (bstk s aux1).length) := by
    have hm2' : Spec (moveRevB aux1 aux2)
        (fun s => bstk s k = [] ∧ bstk s aux2 = [])
        (fun s s' =>
          bstk s' aux1 = [] ∧
          bstk s' aux2 = (bstk s aux1).reverse ++ bstk s aux2 ∧
          StkEqOutside {.inl aux1, .inl aux2} s s' ∧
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
      have hk1 : bstk s₁ k = [] := (hother1.apply (by simp [h1, h2])).trans hk
      have haux1'' : bstk s₂ aux1 = [] := (hother2.apply (by simp [h3, h1.symm])).trans haux1'
      have hother1' : StkEqOutside {.inl k, .inl aux1, .inl aux2} s s₁ :=
        hother1.mono (by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          rcases hx with rfl | rfl <;> simp)
      have hother2' : StkEqOutside {.inl k, .inl aux1, .inl aux2} s₁ s₂ :=
        hother2.mono (by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          rcases hx with rfl | rfl <;> simp)
      refine ⟨?_, haux1'', haux2'', hother1'.trans hother2', ?_⟩
      · rw [hk'', haux2', haux2, hk1, List.append_nil, List.append_nil, List.reverse_reverse]
      · rw [hvar2, hvar1]
  refine Spec.weaken
    (Spec.seq hm1 hm23 (totalTime := fun s => 6 + 9 * (bstk s k).length + 6 * (bstk s aux1).length) ?_ ?_)
    (fun _ hs => hs) ?_ (fun s ⟨haux1, _⟩ => by simp [haux1])
  · intro s s₁ ⟨_, haux2⟩ ⟨hk1, _, hother1, _⟩
    exact ⟨hk1, (hother1.apply (by simp [h2.symm, h3.symm])).trans haux2⟩
  · intro s s₁ _ ⟨_, haux1', _, _⟩
    have hlen : (bstk s₁ aux1).length = (bstk s k).length + (bstk s aux1).length := by
      rw [haux1', List.length_append, List.length_reverse]
    rw [hlen]
    omega
  · intro s s₂ ⟨haux1, _⟩ ⟨s₁, ⟨_, haux1', hother1, hvar1⟩, hk2, haux1'', haux2'', hother2, hvar2⟩
    have hother1' : StkEqOutside {.inl k, .inl aux1, .inl aux2} s s₁ :=
      hother1.mono (by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hx with rfl | rfl <;> simp)
    refine ⟨?_, haux1'', haux2'', hother1'.trans hother2, ?_⟩
    · rw [hk2, haux1', haux1, List.append_nil]
    · rw [hvar2, hvar1]

private theorem step_unaryInner_eval (ctr tmp : SrcBoolStk) (hct : ctr ≠ tmp) (s : SrcState) :
    ((Act.seq (.load fun r => { r with flagParity := !r.flagParity })
      (.seq (.ite (fun r => !r.flagParity) (pushB tmp fun _ => true) .nop)
        (popB ctr fun r x => { r with curBool := x }))).eval s) =
      ⟨{ s.var with flagParity := !s.var.flagParity, curBool := (bstk s ctr).head? },
        Function.update
          (if s.var.flagParity then Function.update s.stk (.inl tmp) (true :: bstk s tmp) else s.stk)
          (.inl ctr) (bstk s ctr).tail⟩ := by
  have hne : (Sum.inl tmp : SrcStkId) ≠ .inl ctr := fun h => hct.symm (Sum.inl.inj h)
  cases hp : s.var.flagParity
  · simp [Act.eval, popB, bstk, hp]
  · simp only [Act.eval, pushB, popB, hp, Bool.not_true, Bool.not_false, ↓reduceIte]
    dsimp only [bstk]
    rw [Function.update_of_ne hne.symm]

def unaryToBinary_spec_full (ctr outRev tmp : SrcBoolStk)
    (h1 : ctr ≠ outRev) (h2 : ctr ≠ tmp) (h3 : outRev ≠ tmp) :
    Spec (unaryToBinaryProg ctr outRev tmp)
      (fun s => (∃ m, bstk s ctr = List.replicate m true) ∧
        bstk s tmp = [])
      (fun s s' =>
        bstk s' ctr = [] ∧
        bstk s' tmp = [] ∧
        bstk s' outRev = (toBitsLSB (bstk s ctr).length).reverse ++ bstk s outRev ∧
        StkEqOutside {.inl ctr, .inl outRev, .inl tmp} s s' ∧
        ∃ p, s'.var = { s.var with curBool := none, flagParity := p })
      (fun s => 8 * ((bstk s ctr).length + 1) ^ 2) := by
  have h1s : (Sum.inl ctr : SrcStkId) ≠ .inl outRev := fun h => h1 (Sum.inl.inj h)
  have h2s : (Sum.inl ctr : SrcStkId) ≠ .inl tmp := fun h => h2 (Sum.inl.inj h)
  have h3s : (Sum.inl outRev : SrcStkId) ≠ .inl tmp := fun h => h3 (Sum.inl.inj h)
  let innerAct : SrcAct :=
    .seq (.load fun r => { r with flagParity := !r.flagParity })
      (.seq (.ite (fun r => !r.flagParity) (pushB tmp fun _ => true) .nop)
        (popB ctr fun r x => { r with curBool := x }))
  let innerInv : SrcState → Prop := fun s =>
    (∃ k, bstk s ctr = List.replicate k true) ∧
    (∃ t, bstk s tmp = List.replicate t true) ∧
    (s.var.curBool = none → bstk s ctr = [])
  let μInner : SrcState → ℕ := fun s =>
    (bstk s ctr).length + if s.var.curBool.isSome then 1 else 0
  let NInner : SrcState → ℕ := fun s =>
    2 * (bstk s tmp).length + (if s.var.flagParity then 1 else 0) +
      (bstk s ctr).length + (if s.var.curBool.isSome then 1 else 0)
  let postInner : SrcState → SrcState → Prop := fun s s' =>
    bstk s' ctr = [] ∧
    bstk s' tmp = List.replicate (NInner s / 2) true ∧
    s'.var.flagParity = decide (NInner s % 2 = 1) ∧
    StkEqOutside {.inl ctr, .inl tmp} s s' ∧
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
      let s_next : SrcState :=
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
        have hstep_out : StkEqOutside {.inl ctr, .inl tmp} s s_next := by
          by_cases hfp : s.var.flagParity
          · have h1 : StkEqOutside {.inl ctr, .inl tmp} s
                ⟨s.var, Function.update s.stk (.inl tmp) (true :: bstk s tmp)⟩ :=
              StkEqOutside.update_of_mem s (by simp) _ _
            have h2 : StkEqOutside {.inl ctr, .inl tmp}
                ⟨s.var, Function.update s.stk (.inl tmp) (true :: bstk s tmp)⟩
                ⟨{ s.var with flagParity := !s.var.flagParity, curBool := (bstk s ctr).head? },
                  Function.update (Function.update s.stk (.inl tmp) (true :: bstk s tmp))
                    (.inl ctr) (bstk s ctr).tail⟩ :=
              StkEqOutside.update_of_mem _ (by simp) _ _
            simpa [s_next, hfp] using h1.trans h2
          · have h2 : StkEqOutside {.inl ctr, .inl tmp} s
                ⟨{ s.var with flagParity := !s.var.flagParity, curBool := (bstk s ctr).head? },
                  Function.update s.stk (.inl ctr) (bstk s ctr).tail⟩ :=
              StkEqOutside.update_of_mem s (by simp) _ _
            simpa [s_next, hfp] using h2
        refine ⟨hctr'', ?_, ?_, hstep_out.trans hother'', ?_⟩
        · rw [htmp'', hN_eq]
        · rw [hfp'', hN_eq]
        · rw [hvar'']
    · intro s ⟨_, ⟨t, ht⟩, hnone⟩ hc
      have hcb : s.var.curBool = none := by cases h : s.var.curBool <;> simp_all
      have hctr : bstk s ctr = [] := hnone hcb
      have hN : NInner s = 2 * t + if s.var.flagParity then 1 else 0 := by
        simp [NInner, hctr, ht, hcb]
      refine ⟨⟨hctr, ?_, ?_, StkEqOutside.refl _ _, ?_⟩, by omega⟩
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
  let outerBody : SrcProg :=
    .seq (.act (.seq (.load fun r => { r with flagParity := false })
            (popB ctr fun r x => { r with curBool := x })))
      (.seq (.while (fun r => r.curBool.isSome) (.act innerAct))
        (.seq (.act (pushB outRev fun r => r.flagParity))
          (.seq (moveRevB tmp ctr)
            (.act (peekB ctr fun r x => { r with curBool := x })))))
  let outerInv : SrcState → Prop := fun s =>
    (∃ m, bstk s ctr = List.replicate m true) ∧
    bstk s tmp = [] ∧
    s.var.curBool = (bstk s ctr).head?
  let outerPost : SrcState → SrcState → Prop := fun s s' =>
    bstk s' ctr = [] ∧
    bstk s' tmp = [] ∧
    bstk s' outRev = (toBitsLSB (bstk s ctr).length).reverse ++ bstk s outRev ∧
    StkEqOutside {.inl ctr, .inl outRev, .inl tmp} s s' ∧
    ∃ p, s'.var = { s.var with curBool := none, flagParity := p }
  have hOuterBody : Spec outerBody
      (fun s => outerInv s ∧ s.var.curBool.isSome = true)
      (fun s s' =>
        1 ≤ (bstk s ctr).length ∧
        bstk s' ctr = List.replicate ((bstk s ctr).length / 2) true ∧
        bstk s' tmp = [] ∧
        bstk s' outRev = decide ((bstk s ctr).length % 2 = 1) :: bstk s outRev ∧
        s'.var.curBool = (bstk s' ctr).head? ∧
        StkEqOutside {.inl ctr, .inl outRev, .inl tmp} s s' ∧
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
          StkEqOutside {.inl ctr} s s₁)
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
        refine ⟨by omega, ?_, ?_, ?_, ?_, StkEqOutside.update_of_mem _ (by simp) _ _⟩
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
    have hTail1 : Spec (.seq (.act (pushB outRev fun r => r.flagParity))
        (.seq (moveRevB tmp ctr)
          (.act (peekB ctr fun r x => { r with curBool := x }))))
        (fun s => bstk s ctr = [])
        (fun s s' =>
          bstk s' ctr = (bstk s tmp).reverse ∧
          bstk s' tmp = [] ∧
          bstk s' outRev = s.var.flagParity :: bstk s outRev ∧
          StkEqOutside {.inl ctr, .inl outRev, .inl tmp} s s' ∧
          s'.var = { s.var with curBool := ((bstk s tmp).reverse).head? })
        (fun s => 4 + 3 * (bstk s tmp).length) := by
      have hm : Spec (moveRevB tmp ctr)
          (fun s => bstk s ctr = [])
          (fun s s' =>
            bstk s ctr = [] ∧
            bstk s' tmp = [] ∧
            bstk s' ctr = (bstk s tmp).reverse ++ bstk s ctr ∧
            StkEqOutside {.inl tmp, .inl ctr} s s' ∧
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
        have hout₂'' : bstk s₂ outRev = bstk ((pushB outRev fun r => r.flagParity).eval s) outRev :=
          hother₂.apply (by simp [h3, h1.symm])
        have hout₂' : bstk s₂ outRev = s.var.flagParity :: bstk s outRev :=
          hout₂''.trans hs₁out
        have h01 : StkEqOutside {.inl ctr, .inl outRev, .inl tmp} s
            ((pushB outRev fun r => r.flagParity).eval s) :=
          StkEqOutside.act_push (by simp) _
        have h12 : StkEqOutside {.inl ctr, .inl outRev, .inl tmp}
            ((pushB outRev fun r => r.flagParity).eval s) s₂ :=
          hother₂.mono (by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
            rcases hx with rfl | rfl <;> simp)
        have h23 : StkEqOutside {.inl ctr, .inl outRev, .inl tmp} s₂
            ((peekB ctr fun r x => { r with curBool := x }).eval s₂) :=
          StkEqOutside.act_peek _ _ _ _
        refine ⟨hctr₂', htmp₂, hout₂', (h01.trans h12).trans h23, ?_⟩
        dsimp [Act.eval, peekB]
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
        (hother₂.apply (by simp [h1.symm, h3])).trans hout₁
      have h01 : StkEqOutside {.inl ctr, .inl outRev, .inl tmp} s s₁ :=
        hother₁.mono (by
          intro x hx
          simp only [Finset.mem_singleton] at hx ⊢
          subst hx; simp)
      have h12 : StkEqOutside {.inl ctr, .inl outRev, .inl tmp} s₁ s₂ :=
        hother₂.mono (by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          rcases hx with rfl | rfl <;> simp)
      refine ⟨hlen, hctr₃', htmp₃, ?_, ?_, (h01.trans h12).trans hother₃, ?_⟩
      · rw [hout₃, hfp₂', hout₂']
      · dsimp [bstk] at hctr₃' ⊢
        rw [hvar₃, htmp₂', List.reverse_replicate, hctr₃']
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
        StkEqOutside {.inl ctr, .inl outRev, .inl tmp} s s' ∧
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
        refine ⟨hctr'', htmp'', ?_, hother'.trans hother'', ⟨q, ?_⟩⟩
        · rw [hout'', hlen', hout']
          obtain ⟨m', hm'⟩ : ∃ m', (bstk s ctr).length = m' + 1 := ⟨(bstk s ctr).length - 1, by omega⟩
          rw [hm', toBitsLSB, List.reverse_cons, List.append_assoc, List.singleton_append]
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
      refine ⟨⟨hctr0, htmp, ?_, StkEqOutside.refl _ _, ⟨s.var.flagParity, ?_⟩⟩, ?_⟩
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
      refine ⟨hctr₂, htmp₂, hout₂, (StkEqOutside.act_peek _ _ _ _).trans hother₂, ⟨p, ?_⟩⟩
      rw [hvar₂]
      rfl)
    (fun _ _ => le_rfl)

def unaryToBinary_spec (ctr outRev tmp : SrcBoolStk)
    (h1 : ctr ≠ outRev) (h2 : ctr ≠ tmp) (h3 : outRev ≠ tmp) :
    Spec (unaryToBinaryProg ctr outRev tmp)
      (fun s => (∃ m, bstk s ctr = List.replicate m true) ∧
        bstk s outRev = [] ∧ bstk s tmp = [])
      (fun s s' =>
        bstk s' ctr = [] ∧
        bstk s' tmp = [] ∧
        bstk s' outRev = (toBitsLSB (bstk s ctr).length).reverse ∧
        StkEqOutside {.inl ctr, .inl outRev, .inl tmp} s s' ∧
        ∃ p, s'.var = { s.var with curBool := none, flagParity := p })
      (fun s => 8 * ((bstk s ctr).length + 1) ^ 2) :=
  Spec.weaken (unaryToBinary_spec_full ctr outRev tmp h1 h2 h3)
    (fun _ ⟨hm, _, htmp⟩ => ⟨hm, htmp⟩)
    (fun _ s' ⟨_, hout, _⟩ ⟨hctr', htmp', hout', hother', p, hvar'⟩ =>
      ⟨hctr', htmp', by simpa [hout] using hout', hother', p, hvar'⟩)
    (fun _ _ => le_rfl)

def decodeWPos_spec (idxStk dstStk : SrcBoolStk) (revOut : Bool)
    (h1 : idxStk ≠ dstStk) (h2 : idxStk ≠ .boolAux1) (h3 : idxStk ≠ .boolAux2)
    (h4 : dstStk ≠ .boolAux1) (h5 : dstStk ≠ .boolAux2) :
    Spec (decodeWPosProg idxStk dstStk revOut)
      (fun s => (∃ k, bstk s idxStk = List.replicate k true) ∧
        bstk s dstStk = [] ∧ bstk s .boolAux1 = [] ∧ bstk s .boolAux2 = [])
      (fun s s' =>
        bstk s' dstStk =
          (if revOut then (shortlexPosDecode (bstk s idxStk).length).reverse
           else shortlexPosDecode (bstk s idxStk).length) ∧
        (bstk s' dstStk).length ≤ (bstk s idxStk).length + 1 ∧
        bstk s' .boolAux1 = [] ∧
        bstk s' .boolAux2 = [] ∧
        StkEqOutside {.inl dstStk, .inl .boolAux1, .inl .boolAux2} s s' ∧
        ∃ p, s'.var = { s.var with curBool := none, flagParity := p })
      (fun s => 16 * ((bstk s idxStk).length + 3) ^ 2) := by
  have h1s : (Sum.inl idxStk : SrcStkId) ≠ .inl dstStk := fun h => h1 (Sum.inl.inj h)
  have h2s : (Sum.inl idxStk : SrcStkId) ≠ .inl .boolAux1 := fun h => h2 (Sum.inl.inj h)
  have h3s : (Sum.inl idxStk : SrcStkId) ≠ .inl .boolAux2 := fun h => h3 (Sum.inl.inj h)
  have h4s : (Sum.inl dstStk : SrcStkId) ≠ .inl .boolAux1 := fun h => h4 (Sum.inl.inj h)
  have h5s : (Sum.inl dstStk : SrcStkId) ≠ .inl .boolAux2 := fun h => h5 (Sum.inl.inj h)
  have h12s : (Sum.inl .boolAux1 : SrcStkId) ≠ .inl .boolAux2 := by decide
  let pushTwoAct : SrcAct := .seq (pushB .boolAux1 fun _ => true) (pushB .boolAux1 fun _ => true)
  let base : SrcProg :=
    .seq (copyB idxStk .boolAux1 .boolAux2)
      (.seq (.act pushTwoAct)
        (.seq (unaryToBinaryProg .boolAux1 dstStk .boolAux2)
          (.act (popB dstStk fun r _ => r))))
  have hbase : Spec base
      (fun s => (∃ k, bstk s idxStk = List.replicate k true) ∧
        bstk s dstStk = [] ∧ bstk s .boolAux1 = [] ∧ bstk s .boolAux2 = [])
      (fun s s' =>
        bstk s' dstStk = shortlexPosDecode (bstk s idxStk).length ∧
        (bstk s' dstStk).length ≤ (bstk s idxStk).length + 1 ∧
        bstk s' .boolAux1 = [] ∧
        bstk s' .boolAux2 = [] ∧
        StkEqOutside {.inl dstStk, .inl .boolAux1, .inl .boolAux2} s s' ∧
        ∃ p, s'.var = { s.var with curBool := none, flagParity := p })
      (fun s => 6 + 6 * (bstk s idxStk).length + 8 * ((bstk s idxStk).length + 3) ^ 2) := by
    have hu : Spec (.seq (unaryToBinaryProg .boolAux1 dstStk .boolAux2) (.act (popB dstStk fun r _ => r)))
        (fun s => (∃ m, bstk s .boolAux1 = List.replicate m true ∧ 2 ≤ m) ∧
          bstk s dstStk = [] ∧ bstk s .boolAux2 = [])
        (fun s s' =>
          bstk s' .boolAux1 = [] ∧
          bstk s' .boolAux2 = [] ∧
          bstk s' dstStk = shortlexPosDecode ((bstk s .boolAux1).length - 2) ∧
          StkEqOutside {.inl .boolAux1, .inl dstStk, .inl .boolAux2} s s' ∧
          ∃ p, s'.var = { s.var with curBool := none, flagParity := p })
        (fun s => 1 + 8 * ((bstk s .boolAux1).length + 1) ^ 2) := by
      have hut : Spec (unaryToBinaryProg .boolAux1 dstStk .boolAux2)
          (fun s => (∃ m, bstk s .boolAux1 = List.replicate m true ∧ 2 ≤ m) ∧
            bstk s dstStk = [] ∧ bstk s .boolAux2 = [])
          (fun s s' =>
            2 ≤ (bstk s .boolAux1).length ∧
            bstk s dstStk = [] ∧
            bstk s' .boolAux1 = [] ∧
            bstk s' .boolAux2 = [] ∧
            bstk s' dstStk = (toBitsLSB (bstk s .boolAux1).length).reverse ∧
            StkEqOutside {.inl .boolAux1, .inl dstStk, .inl .boolAux2} s s' ∧
            ∃ p, s'.var = { s.var with curBool := none, flagParity := p })
          (fun s => 8 * ((bstk s .boolAux1).length + 1) ^ 2) :=
        Spec.weaken (unaryToBinary_spec .boolAux1 dstStk .boolAux2 h4.symm (by decide) h5)
          (fun _ ⟨⟨m, hm, _⟩, hdst, hba2⟩ => ⟨⟨m, hm⟩, hdst, hba2⟩)
          (fun s s' ⟨⟨m, hm, hm2⟩, hdst, _⟩ ⟨hba1', hba2', hdst', hother', p, hvar'⟩ =>
            ⟨by simp only [hm, List.length_replicate]; exact hm2,
              hdst, hba1', hba2', hdst', hother', p, hvar'⟩)
          (fun _ _ => le_rfl)
      refine Spec.weaken
        (Spec.seq hut (Spec.act (popB dstStk fun r _ => r)) (fun _ _ _ _ => trivial)
          (totalTime := fun s => 1 + 8 * ((bstk s .boolAux1).length + 1) ^ 2)
          (fun _ _ _ _ => by omega))
        (fun _ hs => hs)
        (fun s s₂ _ ⟨s₁, ⟨hm2, hdst₀, hba1', hba2', hdst', hother', p, hvar'⟩, hs₂⟩ => by
          subst hs₂
          have hlen2 : (bstk s .boolAux1).length = (bstk s .boolAux1).length - 2 + 2 := by omega
          have hdst₁ : bstk s₁ dstStk = true :: shortlexPosDecode ((bstk s .boolAux1).length - 2) := by
            rw [hdst']
            conv_lhs => rw [hlen2]
            exact toBitsLSB_reverse_pos _
          refine ⟨?_, ?_, ?_, hother'.trans (StkEqOutside.act_pop (by simp) _), ⟨p, ?_⟩⟩
          · dsimp [bstk, Act.eval, popB]; rw [Function.update_of_ne h4s.symm]; exact hba1'
          · dsimp [bstk, Act.eval, popB]; rw [Function.update_of_ne h5s.symm]; exact hba2'
          · dsimp [bstk, Act.eval, popB]; rw [Function.update_self]; change (bstk s₁ dstStk).tail = _; rw [hdst₁]; rfl
          · exact hvar')
        (fun _ _ => le_rfl)
    have hpu : Spec (.seq (.act pushTwoAct)
          (.seq (unaryToBinaryProg .boolAux1 dstStk .boolAux2) (.act (popB dstStk fun r _ => r))))
        (fun s => (∃ k, bstk s .boolAux1 = List.replicate k true) ∧
          bstk s dstStk = [] ∧ bstk s .boolAux2 = [])
        (fun s s' =>
          bstk s' .boolAux1 = [] ∧
          bstk s' .boolAux2 = [] ∧
          bstk s' dstStk = shortlexPosDecode (bstk s .boolAux1).length ∧
          StkEqOutside {.inl .boolAux1, .inl dstStk, .inl .boolAux2} s s' ∧
          ∃ p, s'.var = { s.var with curBool := none, flagParity := p })
        (fun s => 2 + 8 * ((bstk s .boolAux1).length + 3) ^ 2) := by
      have hp : Spec (.act pushTwoAct)
          (fun s => (∃ k, bstk s .boolAux1 = List.replicate k true) ∧
            bstk s dstStk = [] ∧ bstk s .boolAux2 = [])
          (fun s s' => (∃ k, bstk s .boolAux1 = List.replicate k true) ∧
            bstk s dstStk = [] ∧ bstk s .boolAux2 = [] ∧
            s' = pushTwoAct.eval s)
          (fun _ => 1) :=
        Spec.weaken (Spec.act _) (fun _ _ => trivial) (fun _ _ h hs' => ⟨h.1, h.2.1, h.2.2, hs'⟩)
          (fun _ _ => le_rfl)
      have hpush_eval : ∀ s : SrcState,
          pushTwoAct.eval s =
            ⟨s.var, Function.update s.stk (.inl .boolAux1) (true :: true :: bstk s .boolAux1)⟩ := by
        intro s
        simp [pushTwoAct, Act.eval, pushB, bstk, Function.update_idem]
      refine Spec.weaken
        (Spec.seq hp hu
          (fun s s₁ _ ⟨⟨k, hk⟩, hdst₀, hba2₀, hs₁⟩ => by
            subst hs₁
            rw [hpush_eval]
            refine ⟨⟨k + 2, ?_, by omega⟩, ?_, ?_⟩
            · dsimp [bstk]; rw [Function.update_self]; dsimp [bstk] at hk
              rw [hk, List.replicate_succ, List.replicate_succ]
            · dsimp [bstk]; rw [Function.update_of_ne h4s]; exact hdst₀
            · dsimp [bstk]; rw [Function.update_of_ne (by decide)]; exact hba2₀)
          (totalTime := fun s => 2 + 8 * ((bstk s .boolAux1).length + 3) ^ 2)
          (fun s s₁ _ ⟨_, _, _, hs₁⟩ => by
            subst hs₁
            rw [hpush_eval]
            have hlen1 : (bstk ⟨s.var, Function.update s.stk (.inl .boolAux1) (true :: true :: bstk s .boolAux1)⟩ .boolAux1).length =
                (bstk s .boolAux1).length + 2 := by
              dsimp [bstk]; rw [Function.update_self, List.length_cons, List.length_cons]
            rw [hlen1, Nat.add_assoc]; omega))
        (fun _ hs => hs)
        (fun s s₂ _ ⟨s₁, ⟨_, _, _, hs₁⟩, hba1₂, hba2₂, hdst₂, hother₂, p, hvar₂⟩ => by
          subst hs₁
          rw [hpush_eval] at hdst₂ hother₂ hvar₂
          have hlen1 : (bstk ⟨s.var, Function.update s.stk (.inl .boolAux1) (true :: true :: bstk s .boolAux1)⟩ .boolAux1).length - 2 =
              (bstk s .boolAux1).length := by
            dsimp [bstk]; rw [Function.update_self, List.length_cons, List.length_cons]; omega
          rw [hlen1] at hdst₂
          have h01 : StkEqOutside {.inl .boolAux1, .inl dstStk, .inl .boolAux2} s
              ⟨s.var, Function.update s.stk (.inl .boolAux1) (true :: true :: bstk s .boolAux1)⟩ :=
            StkEqOutside.update_of_mem s (by simp) _ _
          refine ⟨hba1₂, hba2₂, hdst₂, h01.trans hother₂, ⟨p, hvar₂⟩⟩)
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
          StkEqOutside {.inl idxStk, .inl .boolAux1, .inl .boolAux2} s s' ∧
          s'.var = { s.var with curBool := none })
        (fun s => 4 + 6 * (bstk s idxStk).length) :=
      Spec.weaken (copyB_spec idxStk .boolAux1 .boolAux2 h2 h3 (by decide))
        (fun _ h => h.2.2.2) (fun _ _ h hpost => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, hpost⟩)
        (fun _ _ => le_rfl)
    refine Spec.weaken
      (Spec.seq hc hpu
        (fun s s₁ _ ⟨⟨k, hk⟩, hdst₀, hba1₀, _, _, hba1₁, hba2₁, hother₁, _⟩ =>
          ⟨⟨k, by rw [hba1₁, hba1₀, List.append_nil, hk]⟩,
           (hother₁.apply (by simp [h1.symm, h4, h5])).trans hdst₀,
           hba2₁⟩)
        (totalTime := fun s => 6 + 6 * (bstk s idxStk).length + 8 * ((bstk s idxStk).length + 3) ^ 2)
        (fun s s₁ _ ⟨_, _, hba1₀, _, _, hba1₁, _, _, _⟩ => by
          rw [hba1₁, hba1₀, List.append_nil]; omega))
      (fun _ hs => hs)
      (fun s s₂ _ ⟨s₁, ⟨_, _, hba1₀, _, hidx₁, hba1₁, hba2₁, hother₁, hvar₁⟩,
          hba1₂, hba2₂, hdst₂, hother₂, p, hvar₂⟩ => by
        have hba1₁' : bstk s₁ .boolAux1 = bstk s idxStk := by
          rw [hba1₁, hba1₀, List.append_nil]
        rw [hba1₁'] at hdst₂
        refine ⟨hdst₂, ?_, hba1₂, hba2₂, ?_, ⟨p, ?_⟩⟩
        · rw [hdst₂]; exact shortlexPosDecode_length_le _
        · intro j hj
          by_cases hji : j = .inl idxStk
          · subst hji
            exact (hother₂.apply (by simp [h2, h1, h3])).trans hidx₁
          · have hj2 : j ∉ ({.inl .boolAux1, .inl dstStk, .inl .boolAux2} : Finset SrcStkId) := by
              intro hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
              rcases hmem with rfl | rfl | rfl <;> apply hj <;> simp
            have hj1 : j ∉ ({.inl idxStk, .inl .boolAux1, .inl .boolAux2} : Finset SrcStkId) := by
              intro hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
              rcases hmem with rfl | rfl | rfl
              · exact hji rfl
              · apply hj; simp
              · apply hj; simp
            exact (hother₂.apply hj2).trans (hother₁.apply hj1)
        · rw [hvar₂, hvar₁])
      (fun _ _ => le_rfl)
  by_cases hrev : revOut = true
  · subst hrev
    change Spec (.seq base (reverseB dstStk .boolAux1 .boolAux2)) _ _ _
    have hrevSpec := reverseB_spec dstStk .boolAux1 .boolAux2 h4 h5 (by decide)
    refine Spec.weaken
      (Spec.seq hbase hrevSpec
        (fun _ _ _ ⟨_, _, hba1, hba2, _, _⟩ => ⟨hba1, hba2⟩)
        (totalTime := fun s => 16 * ((bstk s idxStk).length + 3) ^ 2)
        (fun s s₁ _ ⟨_, hlen₁, _, _, _, _⟩ => by
          have hsq : 12 + 6 * (bstk s idxStk).length + 9 * (bstk s₁ dstStk).length +
              8 * ((bstk s idxStk).length + 3) ^ 2 ≤
              16 * ((bstk s idxStk).length + 3) ^ 2 := by
            nlinarith [Nat.zero_le (bstk s idxStk).length]
          omega))
      (fun _ hs => hs)
      (fun s s₂ _ ⟨s₁, ⟨hdst₁, hlen₁, _, _, hother₁, p, hvar₁⟩,
          hdst₂, hba1₂, hba2₂, hother₂, hvar₂⟩ => by
        simp only [↓reduceIte]
        refine ⟨?_, ?_, hba1₂, hba2₂, hother₁.trans hother₂, ⟨p, ?_⟩⟩
        · rw [hdst₂, hdst₁]
        · rw [hdst₂, List.length_reverse]; exact hlen₁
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

private theorem step_eqBoolStk_eval (a b aux1 aux2 : SrcBoolStk)
    (hab : a ≠ b) (ha1 : a ≠ aux1) (ha2 : a ≠ aux2)
    (hb1 : b ≠ aux1) (hb2 : b ≠ aux2) (h12 : aux1 ≠ aux2)
    (s : SrcState) (x y : Bool) (hx : s.var.curBool = some x) (hy : s.var.curBool2 = some y) :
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
  have habs : (Sum.inl a : SrcStkId) ≠ .inl b := fun h => hab (Sum.inl.inj h)
  have ha1s : (Sum.inl a : SrcStkId) ≠ .inl aux1 := fun h => ha1 (Sum.inl.inj h)
  have ha2s : (Sum.inl a : SrcStkId) ≠ .inl aux2 := fun h => ha2 (Sum.inl.inj h)
  have hb1s : (Sum.inl b : SrcStkId) ≠ .inl aux1 := fun h => hb1 (Sum.inl.inj h)
  have hb2s : (Sum.inl b : SrcStkId) ≠ .inl aux2 := fun h => hb2 (Sum.inl.inj h)
  have h12s : (Sum.inl aux1 : SrcStkId) ≠ .inl aux2 := fun h => h12 (Sum.inl.inj h)
  dsimp only [Act.eval, popB, pushB, peekB, bstk]
  rw [hx, hy]
  dsimp only [Option.getD]
  rw [Function.update_of_ne ha1s.symm,
    Function.update_of_ne hb1s, Function.update_of_ne habs.symm,
    Function.update_of_ne hb2s.symm, Function.update_of_ne h12s.symm, Function.update_of_ne ha2s.symm,
    Function.update_of_ne ha2s, Function.update_of_ne habs, Function.update_of_ne ha1s, Function.update_self,
    Function.update_of_ne hb2s, Function.update_self]

def eqBoolStk_spec (a b aux1 aux2 : SrcBoolStk)
    (hab : a ≠ b) (ha1 : a ≠ aux1) (ha2 : a ≠ aux2)
    (hb1 : b ≠ aux1) (hb2 : b ≠ aux2) (h12 : aux1 ≠ aux2) :
    Spec (eqBoolStkProg a b aux1 aux2)
      (fun s => bstk s aux1 = [] ∧ bstk s aux2 = [])
      (fun s s' =>
        bstk s' aux1 = [] ∧
        bstk s' aux2 = [] ∧
        StkEqOutside {.inl aux1, .inl aux2} s s' ∧
        ∃ cb2, s'.var =
          { s.var with curBool := none, curBool2 := cb2, flagEq := decide (bstk s a = bstk s b) })
      (fun s => 8 + 8 * (bstk s a).length) := by
  have habs : (Sum.inl a : SrcStkId) ≠ .inl b := fun h => hab (Sum.inl.inj h)
  have ha1s : (Sum.inl a : SrcStkId) ≠ .inl aux1 := fun h => ha1 (Sum.inl.inj h)
  have ha2s : (Sum.inl a : SrcStkId) ≠ .inl aux2 := fun h => ha2 (Sum.inl.inj h)
  have hb1s : (Sum.inl b : SrcStkId) ≠ .inl aux1 := fun h => hb1 (Sum.inl.inj h)
  have hb2s : (Sum.inl b : SrcStkId) ≠ .inl aux2 := fun h => hb2 (Sum.inl.inj h)
  have h12s : (Sum.inl aux1 : SrcStkId) ≠ .inl aux2 := fun h => h12 (Sum.inl.inj h)
  let cond : SrcReg → Bool := fun r => r.curBool.isSome && r.curBool2.isSome && (r.curBool == r.curBool2)
  let bodyAct : SrcAct :=
    .seq (popB a fun r _ => r)
      (.seq (pushB aux1 fun r => r.curBool.getD false)
        (.seq (popB b fun r _ => r)
          (.seq (pushB aux2 fun r => r.curBool2.getD false)
            (.seq (peekB a fun r z => { r with curBool := z })
              (peekB b fun r z => { r with curBool2 := z })))))
  let loopInv : SrcState → Prop := fun s =>
    s.var.curBool = (bstk s a).head? ∧
    s.var.curBool2 = (bstk s b).head? ∧
    bstk s aux1 = bstk s aux2
  let postLoop : SrcState → SrcState → Prop := fun s s' =>
    bstk s' aux1 = bstk s' aux2 ∧
    (bstk s' aux1).reverse ++ bstk s' a = (bstk s aux1).reverse ++ bstk s a ∧
    (bstk s' aux2).reverse ++ bstk s' b = (bstk s aux2).reverse ++ bstk s b ∧
    (bstk s' aux1).length ≤ (bstk s aux1).length + (bstk s a).length ∧
    (s'.var.curBool.isNone && s'.var.curBool2.isNone) =
      decide ((bstk s aux1).reverse ++ bstk s a = (bstk s aux2).reverse ++ bstk s b) ∧
    StkEqOutside {.inl a, .inl b, .inl aux1, .inl aux2} s s' ∧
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
      let s_next : SrcState :=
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
        have hstep_out : StkEqOutside {.inl a, .inl b, .inl aux1, .inl aux2} s s_next := by
          intro j hj
          simp only [s_next, Finset.mem_insert, Finset.mem_singleton, not_or] at hj ⊢
          rw [Function.update_of_ne hj.2.2.2, Function.update_of_ne hj.2.1,
              Function.update_of_ne hj.2.2.1, Function.update_of_ne hj.1]
        refine ⟨haux'', ?_, ?_, le_trans hlen'' hlen_sub, ?_, hstep_out.trans hother'', ⟨cb, cb2, ?_⟩⟩
        · rw [ha'', hcat_a]
        · rw [hb'', hcat_b]
        · rw [heq'', hcat_a, hcat_b]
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
      refine ⟨⟨haux, rfl, rfl, by omega, heq_dec, StkEqOutside.refl _ _,
        ⟨s.var.curBool, s.var.curBool2, rfl⟩⟩, by omega⟩
  have hRest : Spec (.seq (.act (.load fun r => { r with flagEq := r.curBool.isNone && r.curBool2.isNone }))
        (.seq (moveRevB aux1 a) (moveRevB aux2 b)))
      (fun _ => True)
      (fun s s' =>
        bstk s' aux1 = [] ∧
        bstk s' aux2 = [] ∧
        bstk s' a = (bstk s aux1).reverse ++ bstk s a ∧
        bstk s' b = (bstk s aux2).reverse ++ bstk s b ∧
        StkEqOutside {.inl a, .inl b, .inl aux1, .inl aux2} s s' ∧
        s'.var = { s.var with curBool := none, flagEq := s.var.curBool.isNone && s.var.curBool2.isNone })
      (fun s => 5 + 3 * (bstk s aux1).length + 3 * (bstk s aux2).length) := by
    have hm12 : Spec (.seq (moveRevB aux1 a) (moveRevB aux2 b))
        (fun _ => True)
        (fun s s' =>
          bstk s' aux1 = [] ∧
          bstk s' aux2 = [] ∧
          bstk s' a = (bstk s aux1).reverse ++ bstk s a ∧
          bstk s' b = (bstk s aux2).reverse ++ bstk s b ∧
          StkEqOutside {.inl a, .inl b, .inl aux1, .inl aux2} s s' ∧
          s'.var = { s.var with curBool := none })
        (fun s => 4 + 3 * (bstk s aux1).length + 3 * (bstk s aux2).length) := by
      refine Spec.weaken
        (Spec.seq (moveRevB_spec aux1 a ha1.symm) (moveRevB_spec aux2 b hb2.symm)
          (fun _ _ _ _ => trivial)
          (totalTime := fun s => 4 + 3 * (bstk s aux1).length + 3 * (bstk s aux2).length)
          (fun s s₁ _ ⟨_, _, hother₁, _⟩ => by
            have haux2₁ : bstk s₁ aux2 = bstk s aux2 :=
              hother₁.apply (by simp [h12.symm, ha2.symm])
            rw [haux2₁]; omega))
        (fun _ hs => hs)
        (fun s s₂ _ ⟨s₁, ⟨haux1₁, ha₁, hother₁, hvar₁⟩, haux2₂, hb₂, hother₂, hvar₂⟩ => by
          have haux1₂ : bstk s₂ aux1 = [] :=
            (hother₂.apply (by simp [h12, hb1.symm])).trans haux1₁
          have ha₂ : bstk s₂ a = (bstk s aux1).reverse ++ bstk s a :=
            (hother₂.apply (by simp [ha2, hab])).trans ha₁
          have haux2₁ : bstk s₁ aux2 = bstk s aux2 :=
            hother₁.apply (by simp [h12.symm, ha2.symm])
          have hb₁ : bstk s₁ b = bstk s b :=
            hother₁.apply (by simp [hb1, hab.symm])
          have hother₁' : StkEqOutside {.inl a, .inl b, .inl aux1, .inl aux2} s s₁ :=
            hother₁.mono (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; rcases hx with rfl | rfl <;> simp)
          have hother₂' : StkEqOutside {.inl a, .inl b, .inl aux1, .inl aux2} s₁ s₂ :=
            hother₂.mono (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; rcases hx with rfl | rfl <;> simp)
          refine ⟨haux1₂, haux2₂, ha₂, ?_, hother₁'.trans hother₂', ?_⟩
          · rw [hb₂, haux2₁, hb₁]
          · rw [hvar₂, hvar₁])
        (fun _ _ => le_rfl)
    have hLoad : Spec (.act (.load fun r : SrcReg => { r with flagEq := r.curBool.isNone && r.curBool2.isNone }))
        (fun _ => True)
        (fun s s' => s' = (Act.load fun r : SrcReg => { r with flagEq := r.curBool.isNone && r.curBool2.isNone }).eval s)
        (fun _ => 1) :=
      Spec.weaken (Spec.act (K := SrcStkId) (Γ := SrcStkAlpha) _) (fun _ _ => trivial) (fun _ _ _ h => h) (fun _ _ => le_rfl)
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
      simp only [Act.eval, peekB, bstk] at ha₂ hb₂ heq₂ hvar₂
      dsimp [bstk] at haux1₀ haux2₀ ha₃ hb₃
      have hcat_eq : decide ((s.stk (.inl aux1)).reverse ++ s.stk (.inl a) =
            (s.stk (.inl aux2)).reverse ++ s.stk (.inl b)) =
          decide (bstk s a = bstk s b) := by
        rw [haux1₀, haux2₀]; rfl
      have hfeq : (s₂.var.curBool.isNone && s₂.var.curBool2.isNone) = decide (bstk s a = bstk s b) := by
        rw [heq₂, hcat_eq]
      refine ⟨haux1₃, haux2₃, ?_, ⟨cb2₂, ?_⟩⟩
      · intro j hj
        by_cases hja : j = .inl a
        · subst hja; rw [ha₃, ha₂, haux1₀]; simp
        · by_cases hjb : j = .inl b
          · subst hjb; rw [hb₃, hb₂, haux2₀]; simp
          · have hj4 : j ∉ ({.inl a, .inl b, .inl aux1, .inl aux2} : Finset SrcStkId) := by
              intro hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
              rcases hmem with rfl | rfl | rfl | rfl
              · exact hja rfl
              · exact hjb rfl
              · apply hj; simp
              · apply hj; simp
            exact (hother₃.apply hj4).trans (hother₂.apply hj4)
      · rw [hvar₃, hfeq, hvar₂])
    (fun s ⟨haux1₀, _⟩ => by simp [haux1₀])

/-- Helper returning the last element of a nonempty boolean list `b :: l`. -/
def getLastOr (b : Bool) : List Bool → Bool
  | [] => b
  | x :: xs => (x :: xs).getLast (List.cons_ne_nil _ _)

theorem getLastOr_cons (a b : Bool) (l : List Bool) :
    getLastOr a (b :: l) = getLastOr b l := by
  cases l <;> rfl

theorem getLast?_eq_some_getLastOr (b : Bool) (l : List Bool) :
    (b :: l).getLast? = some (getLastOr b l) := by
  induction l generalizing b with
  | nil => rfl
  | cons x xs ih =>
    change (x :: xs).getLast? = some (getLastOr b (x :: xs))
    rw [ih x, getLastOr_cons]

theorem isRedBool_cons (b : Bool) (l : List Bool) :
    isRedBool (b :: l) = (b == getLastOr b l) := by
  simp [isRedBool, getLast?_eq_some_getLastOr]

noncomputable def strictPrefixRed_spec (targetRed : Bool) :
    Spec (strictPrefixRedProg targetRed)
      (fun s => bstk s .boolAux1 = [])
      (fun s s' =>
        bstk s' .w1 = bstk s .w1 ∧
        bstk s' .w2 = [] ∧
        bstk s' .boolAux1 = [] ∧
        StkEqOutside {.inl .w1, .inl .w2, .inl .boolAux1} s s' ∧
        ∃ cb2 fb lb, s'.var =
          { s.var with
            curBool := none, curBool2 := cb2, firstBit := fb, lastBit := lb,
            flagOk := s.var.flagOk &&
              match strictPrefixTail (bstk s .w1) (bstk s .w2) with
              | none => true
              | some d => isRedBool d == targetRed })
      (fun s => 10 + 5 * (bstk s .w1).length + 2 * (bstk s .w2).length) := by
  let cond1 : SrcReg → Bool := fun r => r.curBool.isSome && r.curBool2.isSome && (r.curBool == r.curBool2)
  let body1 : SrcAct :=
    .seq (popB .w1 fun r _ => r)
      (.seq (pushB .boolAux1 fun r => r.curBool.getD false)
        (.seq (popB .w2 fun r _ => r)
          (.seq (peekB .w1 fun r x => { r with curBool := x })
            (peekB .w2 fun r x => { r with curBool2 := x }))))
  let inv1 : SrcState → Prop := fun s =>
    s.var.curBool = (bstk s .w1).head? ∧ s.var.curBool2 = (bstk s .w2).head?
  let post1 : SrcState → SrcState → Prop := fun s s' =>
    (bstk s' .boolAux1).reverse ++ bstk s' .w1 = (bstk s .boolAux1).reverse ++ bstk s .w1 ∧
    (bstk s' .boolAux1).reverse ++ bstk s' .w2 = (bstk s .boolAux1).reverse ++ bstk s .w2 ∧
    s'.var.curBool = (bstk s' .w1).head? ∧
    s'.var.curBool2 = (bstk s' .w2).head? ∧
    cond1 s'.var = false ∧
    (bstk s' .boolAux1).length ≤ (bstk s .boolAux1).length + (bstk s .w1).length ∧
    (bstk s' .w2).length ≤ (bstk s .w2).length ∧
    StkEqOutside {.inl .w1, .inl .w2, .inl .boolAux1} s s' ∧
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
      let s_next : SrcState :=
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
        have hstep_out : StkEqOutside {.inl .w1, .inl .w2, .inl .boolAux1} s s_next := by
          intro j hj
          simp only [s_next, Finset.mem_insert, Finset.mem_singleton, not_or] at hj ⊢
          rw [Function.update_of_ne hj.2.1, Function.update_of_ne hj.2.2, Function.update_of_ne hj.1]
        refine ⟨?_, ?_, hcb'', hcb2'', hcond'', le_trans hlen1'' hlen1_sub,
          le_trans hlen2'' (Nat.le_of_lt (Nat.lt_of_succ_le hlen2.le)),
          hstep_out.trans hother'', ⟨cb, cb2, ?_⟩⟩
        · rw [hw1'', hcat1]
        · rw [hw2'', hcat2]
        · rw [hvar'']
    · intro s ⟨hcb, hcb2⟩ hc
      exact ⟨⟨rfl, rfl, hcb, hcb2, hc, by omega, le_rfl, StkEqOutside.refl _ _,
        ⟨s.var.curBool, s.var.curBool2, rfl⟩⟩, by omega⟩
  let loop2Act : SrcAct :=
    .seq (.load fun r => { r with lastBit := r.curBool.getD false })
      (popB .w2 fun r x => { r with curBool := x })
  let inv2 : SrcState → Prop := fun s => s.var.curBool = none → bstk s .w2 = []
  let μ2 : SrcState → ℕ := fun s => (bstk s .w2).length + if s.var.curBool.isSome then 1 else 0
  let post2 : SrcState → SrcState → Prop := fun s s' =>
    bstk s' .w2 = [] ∧
    s'.var.lastBit = getLastOr s.var.lastBit (s.var.curBool.toList ++ bstk s .w2) ∧
    StkEqOutside {.inl .w2} s s' ∧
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
      let s_next : SrcState :=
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
        refine ⟨hw2'', by rw [hlb'', hlast],
          (StkEqOutside.update_of_mem s (by simp) _ _).trans hother'', ?_⟩
        rw [hvar'']
    · intro s hinv hc
      have hcb : s.var.curBool = none := by cases h : s.var.curBool <;> simp_all
      have hw2 : bstk s .w2 = [] := hinv hcb
      refine ⟨⟨hw2, by simp [hcb, hw2, getLastOr], StkEqOutside.refl _ _, ?_⟩, by omega⟩
      cases hvar : s.var; simp only [hvar] at hcb; subst hcb; rfl
  let thenProg : SrcProg :=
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
        StkEqOutside {.inl .w2} s s' ∧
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
          StkEqOutside {.inl .w2} s s' ∧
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
          refine ⟨hw2₂,
            ((StkEqOutside.act_pop (by simp) _).trans hother₂).trans (StkEqOutside.act_load _ _ _),
            ⟨s₂.var.lastBit, ?_⟩⟩
          dsimp [Act.eval, popB] at hvar₂ ⊢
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
            StkEqOutside {.inl .w2} s s₁ ∧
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
        refine ⟨b₀, rem, rfl, ?_, StkEqOutside.update_of_mem _ (by simp) _ _, ?_⟩
        · dsimp [bstk, Act.eval, popB]; rw [Function.update_self]; change (bstk s .w2).tail = rem; rw [hw2]; rfl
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
        refine ⟨hw2₂, hother₁.trans hother₂, ⟨b₀, lb, ?_⟩⟩
        rw [hvar₂, hw2₁, hvar₁, hw2, isRedBool_cons])
      (fun _ _ => le_rfl)
  let iteProg : SrcProg :=
    .ite (fun r => r.curBool.isNone && r.curBool2.isSome) thenProg (clearB .w2)
  have hIte : Spec iteProg
      (fun s => inv1 s ∧ cond1 s.var = false)
      (fun s s' =>
        bstk s' .w2 = [] ∧
        StkEqOutside {.inl .w2} s s' ∧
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
        have hba1₁ : bstk s₁ .boolAux1 = bstk s .boolAux1 :=
          hother₁.apply (by decide)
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
      have hw1₃ : bstk s₃ .w1 = bstk s₂ .w1 := hother₃.apply (by decide)
      have hba1₃ : bstk s₃ .boolAux1 = bstk s₂ .boolAux1 := hother₃.apply (by decide)
      have hw1_eq : bstk s₄ .w1 = bstk s .w1 := by
        rw [hw1₄, hba1₃, hw1₃, hw1₂, hba1₀]; simp
      have hw2_eq : bstk s₄ .w2 = [] :=
        (hother₄.apply (by decide)).trans hw2₃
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
      have h01 : StkEqOutside {.inl .w1, .inl .w2, .inl .boolAux1} s
          ((Act.seq (peekB .w1 fun r x => { r with curBool := x })
            (peekB .w2 fun r x => { r with curBool2 := x })).eval s) := by
        intro j _; rfl
      have h23 : StkEqOutside {.inl .w1, .inl .w2, .inl .boolAux1} s₂ s₃ :=
        hother₃.mono (by decide)
      have h34 : StkEqOutside {.inl .w1, .inl .w2, .inl .boolAux1} s₃ s₄ :=
        hother₄.mono (by decide)
      have hother_all : StkEqOutside {.inl .w1, .inl .w2, .inl .boolAux1} s s₄ :=
        ((h01.trans hother₂).trans h23).trans h34
      refine ⟨hw1_eq, hw2_eq, hba1₄, hother_all, ⟨cb2₀, fb₃, lb₃, ?_⟩⟩
      rw [hvar₄, hvar₃, hmatch, hvar₂])
    (fun s hba1₀ => by simp [hba1₀])

end PrimitiveSpecs

end BoundedCodeFactors
