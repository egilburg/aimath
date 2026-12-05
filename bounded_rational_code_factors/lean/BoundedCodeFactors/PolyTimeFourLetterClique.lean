import BoundedCodeFactors.PolyTimeFourLetterBase

/-!
# Four-Letter Polynomial-Time Decidability: Clique & Tagged `I`/`J` Checkers

This module implements and verifies the polynomial-time clique and tagged-set subroutines
on the four-letter source `FinTM2` (`SrcProg`, `SrcState`, `SrcReg`):
- `checkCliqueInnerProg` / `checkCliqueInnerProg_spec`: inner `maskBits2` clique verification loop
- `checkCliqueProg` / `checkCliqueProg_spec`: outer `maskBits1` loop matching `checkCliqueBitsRawPos`
  (and `checkCliqueBitsPos`)
- `checkCliqueFromCtrProg` / `checkCliqueFromCtrProg_spec`: shared unary-to-binary + clique check
- `checkTaggedI4Prog` / `checkTaggedI4Prog_spec`: decider for `taggedI isRedBool shortlexPosEncode`
- `checkTaggedJ4Prog` / `checkTaggedJ4Prog_spec`: decider for `taggedJ isRedBool shortlexPosEncode`
-/

set_option autoImplicit false

namespace BoundedCodeFactors

open Turing BoundedCodeFactors.WordBasis

section Helpers

private theorem list_beq_eq_decide {α : Type*} [DecidableEq α] (a b : List α) :
    (a == b) = decide (a = b) := by
  by_cases h : a = b <;> simp [h]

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

theorem checkCliqueBitsRawPos_eq_pos (revWords targetRed : Bool) (w bits : List Bool) :
    checkCliqueBitsRawPos revWords targetRed w bits =
      checkCliqueBitsPos revWords targetRed (if revWords then w.reverse else w) bits := by
  cases revWords <;> simp [checkCliqueBitsPos_eq_raw]

private def parseTestRevAux4 (acc : List Bool) : List A4 → List Bool × List A4
  | .test b :: rest => parseTestRevAux4 (b :: acc) rest
  | rest => (acc, rest)

private def countRepeatTag4' (acc : ℕ) : List A4 → Option ℕ
  | [] => some acc
  | .tag :: rest => countRepeatTag4' (acc + 1) rest
  | _ :: _ => none

private def splitLeadingTag4' (acc : ℕ) : List A4 → ℕ × List A4
  | .tag :: rest => splitLeadingTag4' (acc + 1) rest
  | rest => (acc, rest)

private def parseTestFwdAux4 (acc : List Bool) : List A4 → Option (List Bool)
  | [] => some acc.reverse
  | .test b :: rest => parseTestFwdAux4 (b :: acc) rest
  | _ => none

private theorem parseTestRevAux4_stop (bacc : List Bool) (rem : List A4)
    (h0 : rem.head? ≠ some (.test false)) (h1 : rem.head? ≠ some (.test true)) :
    parseTestRevAux4 bacc rem = (bacc, rem) := by
  cases rem with
  | nil => rfl
  | cons x xs =>
    cases x with
    | test b => cases b <;> simp at h0 h1
    | sep => rfl
    | tag => rfl

private theorem splitLeadingTag4'_stop (acc : ℕ) (rem : List A4) (h : rem.head? ≠ some .tag) :
    splitLeadingTag4' acc rem = (acc, rem) := by
  cases rem with
  | nil => rfl
  | cons x xs =>
    cases x with
    | tag => exact absurd rfl h
    | test _ => rfl
    | sep => rfl

private theorem countRepeatTag4'_eq_of_split (acc : ℕ) (x : List A4) :
    countRepeatTag4' acc x =
      let p := splitLeadingTag4' acc x
      if p.2.isEmpty then some p.1 else none := by
  induction x generalizing acc with
  | nil => simp [countRepeatTag4', splitLeadingTag4']
  | cons c xs ih => cases c <;> simp [countRepeatTag4', splitLeadingTag4', ih]

private theorem parseTestFwdAux4_eq_of_rev (acc : List Bool) (x : List A4) :
    parseTestFwdAux4 acc x =
      let p := parseTestRevAux4 acc x
      if p.2.isEmpty then some p.1.reverse else none := by
  induction x generalizing acc with
  | nil => simp [parseTestFwdAux4, parseTestRevAux4]
  | cons c xs ih => cases c <;> simp [parseTestFwdAux4, parseTestRevAux4, ih]

private theorem parseTestRevAux4_eq (x rest : List A4) (bacc iRev : List Bool)
    (h : parseTestRevAux4 bacc x = (iRev, rest)) :
    ∃ i : List Bool, iRev = i.reverse ++ bacc ∧ x = liftSigma i ++ rest := by
  induction x generalizing bacc with
  | nil =>
    simp only [parseTestRevAux4, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨[], by simp⟩
  | cons ch xs ih =>
    cases ch with
    | test b =>
      simp only [parseTestRevAux4] at h
      rcases ih (b :: bacc) h with ⟨i, rfl, rfl⟩
      exact ⟨b :: i, by simp [List.append_assoc], rfl⟩
    | sep =>
      simp only [parseTestRevAux4, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨[], by simp⟩
    | tag =>
      simp only [parseTestRevAux4, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨[], by simp⟩

private theorem parseTestRevAux4_liftSigma (i bacc : List Bool) (t : List A4) :
    parseTestRevAux4 bacc (liftSigma i ++ .tag :: t) = (i.reverse ++ bacc, .tag :: t) := by
  induction i generalizing bacc with
  | nil => rfl
  | cons b bs ih =>
    have hmap : liftSigma (b :: bs) ++ .tag :: t =
        TaggedLetter.test b :: (liftSigma bs ++ .tag :: t) := rfl
    rw [hmap, parseTestRevAux4, ih]
    simp [List.append_assoc]

private theorem countRepeatTag4'_iff (acc n : ℕ) (rest : List A4) :
    countRepeatTag4' acc rest = some n ↔
      ∃ k, n = acc + k ∧ rest = List.replicate k .tag := by
  induction rest generalizing acc with
  | nil =>
    simp only [countRepeatTag4', Option.some.injEq]
    constructor
    · rintro rfl; exact ⟨0, by simp⟩
    · rintro ⟨k, hk, hrep⟩
      have hk0 : k = 0 := by simpa using (congrArg List.length hrep).symm
      omega
  | cons ch xs ih =>
    cases ch with
    | tag =>
      simp only [countRepeatTag4', ih (acc + 1)]
      constructor
      · rintro ⟨k, rfl, rfl⟩; exact ⟨k + 1, by omega, rfl⟩
      · rintro ⟨k, rfl, hrep⟩
        cases k with
        | zero => simp at hrep
        | succ k' =>
          simp only [List.replicate_succ, List.cons.injEq] at hrep
          exact ⟨k', by omega, hrep.2⟩
    | test _ =>
      simp only [countRepeatTag4', reduceCtorEq, false_iff, not_exists, not_and]
      intro k _ hrep
      cases k <;> simp [List.replicate_succ] at hrep
    | sep =>
      simp only [countRepeatTag4', reduceCtorEq, false_iff, not_exists, not_and]
      intro k _ hrep
      cases k <;> simp [List.replicate_succ] at hrep

private theorem splitLeadingTag4'_eq (acc : ℕ) (x : List A4) (n : ℕ) (r : List A4)
    (h : splitLeadingTag4' acc x = (n, r)) :
    ∃ k, n = acc + k ∧ x = List.replicate k .tag ++ r ∧ r.head? ≠ some .tag := by
  induction x generalizing acc with
  | nil =>
    simp only [splitLeadingTag4', Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨0, by simp⟩
  | cons ch xs ih =>
    cases ch with
    | tag =>
      simp only [splitLeadingTag4'] at h
      rcases ih (acc + 1) h with ⟨k, rfl, rfl, hr⟩
      exact ⟨k + 1, by omega, by simp [List.replicate_succ], hr⟩
    | test _ =>
      simp only [splitLeadingTag4', Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨0, by simp⟩
    | sep =>
      simp only [splitLeadingTag4', Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨0, by simp⟩

private theorem splitLeadingTag4'_replicate (acc k : ℕ) (r : List A4)
    (hr : r.head? ≠ some .tag) :
    splitLeadingTag4' acc (List.replicate k .tag ++ r) = (acc + k, r) := by
  induction k generalizing acc with
  | zero =>
    cases r with
    | nil => rfl
    | cons ch _ => cases ch with
      | tag => exact absurd rfl hr
      | test _ => rfl
      | sep => rfl
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append, splitLeadingTag4', ih (acc + 1)]
    congr 1; omega

private theorem parseTestFwdAux4_iff (rest : List A4) (bacc j : List Bool) :
    parseTestFwdAux4 bacc rest = some j ↔
      ∃ j' : List Bool, j = bacc.reverse ++ j' ∧ rest = liftSigma j' := by
  induction rest generalizing bacc with
  | nil =>
    simp only [parseTestFwdAux4, Option.some.injEq]
    constructor
    · rintro rfl; exact ⟨[], by simp⟩
    · rintro ⟨j', rfl, hnil⟩
      cases j' with
      | nil => simp
      | cons _ _ => simp [liftSigma] at hnil
  | cons ch xs ih =>
    cases ch with
    | test b =>
      simp only [parseTestFwdAux4, ih (b :: bacc)]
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
      simp only [parseTestFwdAux4, reduceCtorEq, false_iff, not_exists, not_and]
      intro j' _ hmap
      cases j' <;> simp [liftSigma] at hmap
    | tag =>
      simp only [parseTestFwdAux4, reduceCtorEq, false_iff, not_exists, not_and]
      intro j' _ hmap
      cases j' <;> simp [liftSigma] at hmap

private def checkTaggedI4Local : List A4 → Bool
  | [] => true
  | x =>
    let p := parseTestRevAux4 [] x
    !p.1.isEmpty &&
      match countRepeatTag4' 0 p.2 with
      | some (m + 1) => checkCliqueBitsPos true true p.1.reverse (toBitsLSB m)
      | _ => false

private def checkTaggedJ4Local : List A4 → Bool
  | [] => true
  | x =>
    match splitLeadingTag4' 0 x with
    | (m + 1, rest) =>
      match parseTestFwdAux4 [] rest with
      | some j => !j.isEmpty && checkCliqueBitsPos false false j (toBitsLSB m)
      | none => false
    | _ => false

private theorem checkTaggedI4Local_eq (x : List A4) :
    checkTaggedI4Local x = checkTaggedI4 x := by
  rw [Bool.eq_iff_iff, checkTaggedI4_iff]
  cases x with
  | nil => simp [checkTaggedI4Local, taggedI]
  | cons ch xs =>
    unfold checkTaggedI4Local
    dsimp only
    constructor
    · intro h
      cases hp : parseTestRevAux4 [] (ch :: xs) with
      | mk iRev rest =>
        simp only [hp, Bool.and_eq_true, Bool.not_eq_true'] at h
        rcases h with ⟨_, hmatch⟩
        cases hc : countRepeatTag4' 0 rest with
        | none => simp [hc] at hmatch
        | some n =>
          cases n with
          | zero => simp [hc] at hmatch
          | succ m =>
            simp only [hc] at hmatch
            obtain ⟨i, hiRev, hx⟩ := parseTestRevAux4_eq (ch :: xs) rest [] iRev hp
            have hi : iRev.reverse = i := by simp [hiRev]
            rw [hi] at hmatch
            obtain ⟨hclique, himem, _⟩ := (checkCliqueBitsPos_true_true_iff i m).mp hmatch
            obtain ⟨k, hk, hrest⟩ := (countRepeatTag4'_iff 0 (m + 1) rest).mp hc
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
        have hp := parseTestRevAux4_liftSigma i [] (List.replicate m .tag)
        rw [← hxeq'] at hp
        rw [hp]
        dsimp only
        have hine : i ≠ [] := hS.2.1 i hi
        have hiRev_ne : (!(i.reverse ++ ([] : List Bool)).isEmpty) = true := by
          cases hrev : i.reverse with
          | nil => exfalso; exact hine (List.reverse_eq_nil_iff.mp hrev)
          | cons _ _ => rfl
        have hc : countRepeatTag4' 0 (.tag :: List.replicate m .tag) = some (m + 1) := by
          rw [countRepeatTag4'_iff]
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

private theorem checkTaggedJ4Local_eq (x : List A4) :
    checkTaggedJ4Local x = checkTaggedJ4 x := by
  rw [Bool.eq_iff_iff, checkTaggedJ4_iff]
  cases x with
  | nil => simp [checkTaggedJ4Local, taggedJ]
  | cons ch xs =>
    unfold checkTaggedJ4Local
    dsimp only
    constructor
    · intro h
      cases hs : splitLeadingTag4' 0 (ch :: xs) with
      | mk n rest =>
        cases n with
        | zero => simp [hs] at h
        | succ m =>
          cases hp : parseTestFwdAux4 [] rest with
          | none => simp [hs, hp] at h
          | some j =>
            simp only [hs, hp, Bool.and_eq_true, Bool.not_eq_true'] at h
            rcases h with ⟨_, hclique_b⟩
            obtain ⟨hclique, hjmem, _⟩ := (checkCliqueBitsPos_false_false_iff j m).mp hclique_b
            obtain ⟨k, hk, hx, _⟩ := splitLeadingTag4'_eq 0 (ch :: xs) (m + 1) rest hs
            have hkm : k = m + 1 := by omega
            subst hkm
            obtain ⟨j', hj', hrest⟩ := (parseTestFwdAux4_iff rest [] j).mp hp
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
        have hs := splitLeadingTag4'_replicate 0 (cliqueIndexPos shortlexPosEncode T) (liftSigma j) hhead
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
        have hp : parseTestFwdAux4 [] (liftSigma j) = some j :=
          (parseTestFwdAux4_iff (liftSigma j) [] j).mpr ⟨j, by simp, rfl⟩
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

end Helpers

section Programs

/-- Inner `maskBits2` loop of `checkCliqueProg`: checks `strictPrefixRedProg targetRed`
for `.w1` against every `idx₂` with `maskBits[idx₂] = true`, preserving `.w1` and `.maskBits`. -/
def checkCliqueInnerProg (revWords targetRed : Bool) : SrcProg :=
  .seq (copyB .maskBits .maskBits2 .boolAux1)
    (.seq (.act (peekB .maskBits2 fun r x => { r with curBool := x }))
      (.seq (.while (fun r => r.curBool.isSome)
              (.seq (.act (popB .maskBits2 fun r x => { r with flagBit := x == some true }))
                (.seq (.ite (fun r => r.flagBit)
                        (.seq (decodeWPosProg .idx2 .w2 revWords)
                          (strictPrefixRedProg targetRed))
                        (.act .nop))
                  (.seq (.act (pushB .idx2 fun _ => true))
                    (.act (peekB .maskBits2 fun r x => { r with curBool := x }))))))
        (clearB .idx2)))

/-- Check `checkCliqueBitsRawPos revWords targetRed` on `.word` and `.maskBits`, clearing both
and setting `flagFound` and `flagOk` so that `flagFound && flagOk` holds the result. -/
def checkCliqueProg (revWords targetRed : Bool) : SrcProg :=
  .seq (copyB .maskBits .maskBits1 .boolAux1)
    (.seq (.act (.load fun r => { r with flagFound := false, flagOk := true }))
      (.seq (.act (peekB .maskBits1 fun r x => { r with curBool := x }))
        (.seq (.while (fun r => r.curBool.isSome)
                (.seq (.act (popB .maskBits1 fun r x => { r with flagBit := x == some true }))
                  (.seq (.ite (fun r => r.flagBit)
                          (.seq (decodeWPosProg .idx1 .w1 revWords)
                            (.seq (eqBoolStkProg .w1 .word .boolAux1 .boolAux2)
                              (.seq (.act (.load fun r =>
                                      { r with flagFound := r.flagFound || r.flagEq }))
                                (.seq (checkCliqueInnerProg revWords targetRed)
                                  (clearB .w1)))))
                          (.act .nop))
                    (.seq (.act (pushB .idx1 fun _ => true))
                      (.act (peekB .maskBits1 fun r x => { r with curBool := x }))))))
          (.seq (clearB .idx1) (.seq (clearB .maskBits) (clearB .word))))))

/-- Shared helper: convert unary counter `.maskCtr` to binary `.maskBits`, then run
`checkCliqueProg revWords targetRed` against `.word`. -/
def checkCliqueFromCtrProg (revWords targetRed : Bool) : SrcProg :=
  .seq (unaryToBinaryProg .maskCtr .boolAux1 .boolAux2)
    (.seq (moveRevB .boolAux1 .maskBits)
      (checkCliqueProg revWords targetRed))

/-- Scan leading `.test b` symbols from `.segWork` onto `dst` (in reversed order). -/
private def parseTestProg (dst : SrcBoolStk) : SrcProg :=
  .while (fun r => r.curA4 == some (.test false) || r.curA4 == some (.test true))
    (.act (.seq (popA .segWork fun r x => { r with curA4 := x })
      (.seq (pushB dst fun r => r.curA4 == some (.test true))
        (peekA .segWork fun r x => { r with curA4 := x }))))

/-- Count leading `.tag` symbols from `.segWork` onto `.maskCtr` as unary `true` marks. -/
private def countTagProg : SrcProg :=
  .while (fun r => r.curA4 == some .tag)
    (.act (.seq (popA .segWork fun r _ => r)
      (.seq (pushB .maskCtr fun _ => true)
        (peekA .segWork fun r x => { r with curA4 := x }))))

/-- Check `checkTaggedI4` on `.segWork`, storing the result in `flagI` and clearing `.segWork`. -/
def checkTaggedI4Prog : SrcProg :=
  .seq (.act (peekA .segWork fun r x => { r with curA4 := x }))
    (.ite (fun r => r.curA4.isNone)
      (.act (.load fun r => { r with flagI := true }))
      (.seq (parseTestProg .word)
        (.seq (.act (peekB .word fun r x => { r with flagNonempty := x.isSome }))
          (.seq countTagProg
            (.seq (.act (popB .maskCtr fun r x => { r with curBool := x }))
              (.ite (fun r => r.flagNonempty && r.curBool.isSome && r.curA4.isNone)
                (.seq (checkCliqueFromCtrProg true true)
                  (.act (.load fun r => { r with flagI := r.flagFound && r.flagOk })))
                (.seq (clearA .segWork)
                  (.seq (clearB .maskCtr)
                    (.seq (clearB .word)
                      (.act (.load fun r => { r with flagI := false })))))))))))

/-- Check `checkTaggedJ4` on `.segWork`, storing the result in `flagJ` and clearing `.segWork`. -/
def checkTaggedJ4Prog : SrcProg :=
  .seq (.act (peekA .segWork fun r x => { r with curA4 := x }))
    (.ite (fun r => r.curA4.isNone)
      (.act (.load fun r => { r with flagJ := true }))
      (.seq countTagProg
        (.seq (.act (popB .maskCtr fun r x => { r with curBool := x }))
          (.ite (fun r => r.curBool.isSome)
            (.seq (parseTestProg .boolAux1)
              (.seq (.act (peekB .boolAux1 fun r x => { r with flagNonempty := x.isSome }))
                (.ite (fun r => r.flagNonempty && r.curA4.isNone)
                  (.seq (moveRevB .boolAux1 .word)
                    (.seq (checkCliqueFromCtrProg false false)
                      (.act (.load fun r => { r with flagJ := r.flagFound && r.flagOk }))))
                  (.seq (clearA .segWork)
                    (.seq (clearB .boolAux1)
                      (.seq (clearB .maskCtr)
                        (.act (.load fun r => { r with flagJ := false }))))))))
            (.seq (clearA .segWork)
              (.act (.load fun r => { r with flagJ := false })))))))

end Programs

section Specs

noncomputable def checkCliqueInnerProg_spec (revWords targetRed : Bool) :
    Spec (checkCliqueInnerProg revWords targetRed)
      (fun s =>
        (∃ k₁, bstk s .idx1 = List.replicate k₁ true) ∧
        (bstk s .idx1).length < (bstk s .maskBits).length ∧
        bstk s .w1 = (let w := shortlexPosDecode (bstk s .idx1).length; if revWords then w.reverse else w) ∧
        bstk s .w2 = [] ∧ bstk s .maskBits2 = [] ∧ bstk s .idx2 = [] ∧
        bstk s .boolAux1 = [] ∧ bstk s .boolAux2 = [])
      (fun s s' =>
        bstk s' .w2 = [] ∧ bstk s' .maskBits2 = [] ∧ bstk s' .idx2 = [] ∧
        bstk s' .boolAux1 = [] ∧ bstk s' .boolAux2 = [] ∧
        StkEqOutside {.inl .w2, .inl .maskBits2, .inl .idx2, .inl .boolAux1, .inl .boolAux2} s s' ∧
        ∃ cb cb2 fbit fp fb lb, s'.var =
          { s.var with
            curBool := cb, curBool2 := cb2, flagBit := fbit, flagParity := fp,
            firstBit := fb, lastBit := lb,
            flagOk := s.var.flagOk && (List.range (bstk s .maskBits).length).all (fun idx₂ =>
              !(bstk s .maskBits)[idx₂]! ||
                match strictPrefixTail
                    (let w := shortlexPosDecode (bstk s .idx1).length; if revWords then w.reverse else w)
                    (let w := shortlexPosDecode idx₂; if revWords then w.reverse else w) with
                | none => true
                | some d => isRedBool d == targetRed) })
      (fun s => 26 * ((bstk s .maskBits).length + 2) ^ 3) := by
  let decodeW : ℕ → List Bool := fun idx =>
    let w := shortlexPosDecode idx
    if revWords then w.reverse else w
  let pred2 : List Bool → ℕ → ℕ → Bool := fun bits k₁ idx₂ =>
    !bits[idx₂]! ||
      match strictPrefixTail (decodeW k₁) (decodeW idx₂) with
      | none => true
      | some d => isRedBool d == targetRed
  let innerCond : SrcReg → Bool := fun r => r.curBool.isSome
  let innerIte : SrcProg :=
    .ite (fun r => r.flagBit)
      (.seq (decodeWPosProg .idx2 .w2 revWords) (strictPrefixRedProg targetRed))
      (.act .nop)
  let innerBody : SrcProg :=
    .seq (.act (popB .maskBits2 fun r x => { r with flagBit := x == some true }))
      (.seq innerIte
        (.seq (.act (pushB .idx2 fun _ => true))
          (.act (peekB .maskBits2 fun r x => { r with curBool := x }))))
  let innerInv (bits : List Bool) : SrcState → Prop := fun s =>
    bstk s .w1 = decodeW (bstk s .idx1).length ∧
    (bstk s .idx1).length < bits.length ∧
    bstk s .w2 = [] ∧ bstk s .boolAux1 = [] ∧ bstk s .boolAux2 = [] ∧
    bstk s .maskBits2 = bits.drop (bstk s .idx2).length ∧
    (bstk s .idx2).length ≤ bits.length ∧
    (∃ k₂, bstk s .idx2 = List.replicate k₂ true) ∧
    s.var.curBool = (bstk s .maskBits2).head?
  let innerPost (bits : List Bool) : SrcState → SrcState → Prop := fun s s' =>
    bstk s' .w2 = [] ∧ bstk s' .boolAux1 = [] ∧ bstk s' .boolAux2 = [] ∧
    bstk s' .maskBits2 = [] ∧
    bstk s' .idx2 = List.replicate bits.length true ∧
    StkEqOutside {.inl .w2, .inl .maskBits2, .inl .idx2, .inl .boolAux1, .inl .boolAux2} s s' ∧
    ∃ cb cb2 fbit fp fb lb, s'.var =
      { s.var with
        curBool := cb, curBool2 := cb2, flagBit := fbit, flagParity := fp,
        firstBit := fb, lastBit := lb,
        flagOk := s.var.flagOk &&
          (List.range (bits.length - (bstk s .idx2).length)).all (fun t =>
            pred2 bits (bstk s .idx1).length ((bstk s .idx2).length + t)) }
  have hInnerBody (bits : List Bool) :
      Spec innerBody
        (fun s => innerInv bits s ∧ innerCond s.var = true)
        (fun s s' =>
          (bstk s .idx2).length < bits.length ∧
          bstk s' .w2 = [] ∧ bstk s' .boolAux1 = [] ∧ bstk s' .boolAux2 = [] ∧
          bstk s' .maskBits2 = bits.drop ((bstk s .idx2).length + 1) ∧
          bstk s' .idx2 = List.replicate ((bstk s .idx2).length + 1) true ∧
          s'.var.curBool = (bstk s' .maskBits2).head? ∧
          StkEqOutside {.inl .w2, .inl .maskBits2, .inl .idx2, .inl .boolAux1, .inl .boolAux2} s s' ∧
          ∃ cb cb2 fbit fp fb lb, s'.var =
            { s.var with
              curBool := cb, curBool2 := cb2, flagBit := fbit, flagParity := fp,
              firstBit := fb, lastBit := lb,
              flagOk := s.var.flagOk && pred2 bits (bstk s .idx1).length (bstk s .idx2).length })
        (fun _ => 25 * (bits.length + 2) ^ 2) := by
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
            simpa [innerCond, hinv.2.2.2.2.2.2.2.2, hinv.2.2.2.2.2.1] using hcond
          exact ⟨hinv, (drop_cons_of_head?_some bits (bstk s .idx2).length hsome).1, hs₁⟩)
        (fun _ _ => le_rfl)
    have hDecSpr : Spec (.seq (decodeWPosProg .idx2 .w2 revWords) (strictPrefixRedProg targetRed))
        (fun s => (∃ k₂, bstk s .idx2 = List.replicate k₂ true) ∧
          (bstk s .idx2).length < bits.length ∧
          (bstk s .idx1).length < bits.length ∧
          bstk s .w1 = decodeW (bstk s .idx1).length ∧
          bstk s .w2 = [] ∧ bstk s .boolAux1 = [] ∧ bstk s .boolAux2 = [])
        (fun s s' =>
          bstk s' .w2 = [] ∧ bstk s' .boolAux1 = [] ∧ bstk s' .boolAux2 = [] ∧
          StkEqOutside {.inl .w2, .inl .boolAux1, .inl .boolAux2} s s' ∧
          ∃ cb cb2 fp fb lb, s'.var =
            { s.var with
              curBool := cb, curBool2 := cb2, flagParity := fp, firstBit := fb, lastBit := lb,
              flagOk := s.var.flagOk &&
                match strictPrefixTail (decodeW (bstk s .idx1).length) (decodeW (bstk s .idx2).length) with
                | none => true
                | some d => isRedBool d == targetRed })
        (fun _ => 10 + 7 * bits.length + 16 * (bits.length + 2) ^ 2) := by
      have hd : Spec (decodeWPosProg .idx2 .w2 revWords)
          (fun s => (∃ k₂, bstk s .idx2 = List.replicate k₂ true) ∧
            (bstk s .idx2).length < bits.length ∧
            (bstk s .idx1).length < bits.length ∧
            bstk s .w1 = decodeW (bstk s .idx1).length ∧
            bstk s .w2 = [] ∧ bstk s .boolAux1 = [] ∧ bstk s .boolAux2 = [])
          (fun s s₁ =>
            (bstk s .idx1).length < bits.length ∧
            bstk s .w1 = decodeW (bstk s .idx1).length ∧
            bstk s₁ .w2 = decodeW (bstk s .idx2).length ∧
            (bstk s₁ .w2).length ≤ (bstk s .idx2).length + 1 ∧
            bstk s₁ .boolAux1 = [] ∧ bstk s₁ .boolAux2 = [] ∧
            StkEqOutside {.inl .w2, .inl .boolAux1, .inl .boolAux2} s s₁ ∧
            ∃ p, s₁.var = { s.var with curBool := none, flagParity := p })
          (fun s => 16 * ((bstk s .idx2).length + 3) ^ 2) :=
        Spec.weaken (decodeWPos_spec .idx2 .w2 revWords
            (by decide) (by decide) (by decide) (by decide) (by decide))
          (fun _ ⟨hk, _, _, _, hw2, hba1, hba2⟩ => ⟨hk, hw2, hba1, hba2⟩)
          (fun s s₁ ⟨_, _, hk1, hw1, _, _, _⟩ ⟨hw2, hw2len, hba1, hba2, hother, p, hvar⟩ => by
            refine ⟨hk1, hw1, hw2, hw2len, hba1, hba2, hother, p, hvar⟩)
          (fun _ _ => le_rfl)
      have hs : Spec (strictPrefixRedProg targetRed)
          (fun s =>
            (bstk s .idx1).length < bits.length ∧
            bstk s .w1 = decodeW (bstk s .idx1).length ∧
            (bstk s .w2).length ≤ bits.length ∧
            bstk s .boolAux1 = [] ∧ bstk s .boolAux2 = [])
          (fun s s' =>
            bstk s' .w1 = bstk s .w1 ∧
            bstk s' .w2 = [] ∧
            bstk s' .boolAux1 = [] ∧
            bstk s' .boolAux2 = [] ∧
            StkEqOutside {.inl .w2, .inl .boolAux1} s s' ∧
            ∃ cb2 fb lb, s'.var =
              { s.var with
                curBool := none, curBool2 := cb2, firstBit := fb, lastBit := lb,
                flagOk := s.var.flagOk &&
                  match strictPrefixTail (bstk s .w1) (bstk s .w2) with
                  | none => true
                  | some d => isRedBool d == targetRed })
          (fun s => 10 + 5 * (bstk s .w1).length + 2 * (bstk s .w2).length) :=
        Spec.weaken (strictPrefixRed_spec targetRed)
          (fun _ ⟨_, _, _, hba1, _⟩ => hba1)
          (fun s s' ⟨_, _, _, _, hba2⟩ ⟨hw1', hw2', hba1', hother, cb2, fb, lb, hvar⟩ => by
            refine ⟨hw1', hw2', hba1', (hother.apply (by decide)).trans hba2, ?_, cb2, fb, lb, hvar⟩
            intro j hj
            by_cases hjw1 : j = .inl .w1
            · subst hjw1; exact hw1'
            · exact hother.apply (by
                intro hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
                rcases hmem with rfl | rfl | rfl
                · exact hjw1 rfl
                · apply hj; simp
                · apply hj; simp))
          (fun _ _ => le_rfl)
      refine Spec.weaken
        (Spec.seq hd hs
          (fun s s₁ ⟨_, hlt2, _, _, _, _, _⟩ ⟨hk1, hw1, hw2, hw2len, hba1, hba2, hother1, _⟩ => by
            have hw1_1 : bstk s₁ .w1 = bstk s .w1 := hother1.apply (by decide)
            have hidx1_1 : bstk s₁ .idx1 = bstk s .idx1 := hother1.apply (by decide)
            refine ⟨by rw [hidx1_1]; exact hk1, by rw [hw1_1, hidx1_1, hw1], by omega, hba1, hba2⟩)
          (totalTime := fun _ => 10 + 7 * bits.length + 16 * (bits.length + 2) ^ 2)
          (fun s s₁ ⟨_, hlt2, hk1, hw1, _, _, _⟩ ⟨_, _, _, hw2len, _, _, hother1, _⟩ => by
            have hw1_1 : bstk s₁ .w1 = bstk s .w1 := hother1.apply (by decide)
            have hw1_len : (bstk s .w1).length ≤ bits.length := by
              rw [hw1]
              have hle := shortlexPosDecode_length_le (bstk s .idx1).length
              have hlen_dec : (decodeW (bstk s .idx1).length).length ≤ (bstk s .idx1).length + 1 := by
                dsimp [decodeW]; cases revWords <;> simp [hle]
              omega
            have h1 : 16 * ((bstk s .idx2).length + 3) ^ 2 ≤ 16 * (bits.length + 2) ^ 2 := by
              have hle : (bstk s .idx2).length + 3 ≤ bits.length + 2 := by omega
              nlinarith
            rw [hw1_1]
            omega))
        (fun _ hs0 => hs0)
        (fun s s₂ _ ⟨s₁, ⟨_, hw1_s, hw2, _, _, _, hother1, p, hvar1⟩,
            ⟨_, hw2₂, hba1₂, hba2₂, hother2, cb2, fb, lb, hvar2⟩⟩ => by
          have hw1_1 : bstk s₁ .w1 = decodeW (bstk s .idx1).length :=
            (hother1.apply (by decide)).trans hw1_s
          refine ⟨hw2₂, hba1₂, hba2₂, hother1.trans (hother2.mono (by decide)),
            ⟨none, cb2, p, fb, lb, ?_⟩⟩
          rw [hvar2, hvar1, hw1_1, hw2])
        (fun _ _ => le_rfl)
    have hIte : Spec innerIte
        (fun s => (∃ k₂, bstk s .idx2 = List.replicate k₂ true) ∧
          (bstk s .idx2).length < bits.length ∧
          (bstk s .idx1).length < bits.length ∧
          bstk s .w1 = decodeW (bstk s .idx1).length ∧
          bstk s .w2 = [] ∧ bstk s .boolAux1 = [] ∧ bstk s .boolAux2 = [] ∧
          s.var.flagBit = bits[(bstk s .idx2).length]!)
        (fun s s' =>
          bstk s' .w2 = [] ∧ bstk s' .boolAux1 = [] ∧ bstk s' .boolAux2 = [] ∧
          StkEqOutside {.inl .w2, .inl .boolAux1, .inl .boolAux2} s s' ∧
          ∃ cb cb2 fp fb lb, s'.var =
            { s.var with
              curBool := cb, curBool2 := cb2, flagParity := fp, firstBit := fb, lastBit := lb,
              flagOk := s.var.flagOk && pred2 bits (bstk s .idx1).length (bstk s .idx2).length })
        (fun _ => 11 + 7 * bits.length + 16 * (bits.length + 2) ^ 2) := by
      refine Spec.iteBounds
        (Spec.weaken hDecSpr
          (fun _ ⟨h, _⟩ => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
            h.2.2.2.2.2.2.1⟩)
          (fun s s' ⟨⟨_, _, _, _, _, _, _, hfb⟩, hc⟩ ⟨hw2, hba1, hba2, hother, cb, cb2, fp, fb, lb, hvar⟩ => by
            have hbit : bits[(bstk s .idx2).length]! = true := by rw [← hfb]; exact hc
            refine ⟨hw2, hba1, hba2, hother, cb, cb2, fp, fb, lb, ?_⟩
            simp only [pred2, hbit, Bool.not_true, Bool.false_or]
            exact hvar)
          (fun _ _ => le_rfl))
        (Spec.weaken (Spec.act .nop) (fun _ _ => trivial)
          (fun s s' ⟨⟨_, _, _, _, hw2, hba1, hba2, hfb⟩, hnc⟩ heq => by
            rw [heq]; dsimp [Act.eval]
            have hbit : bits[(bstk s .idx2).length]! = false := by
              cases h : bits[(bstk s .idx2).length]!
              · rfl
              · rw [h] at hfb; rw [hfb] at hnc; simp at hnc
            refine ⟨hw2, hba1, hba2, StkEqOutside.refl _ _, s.var.curBool, s.var.curBool2, s.var.flagParity,
              s.var.firstBit, s.var.lastBit, ?_⟩
            simp only [pred2, hbit, Bool.not_false, Bool.true_or, Bool.and_true])
          (fun _ _ => le_rfl))
        _ (fun _ => 11 + 7 * bits.length + 16 * (bits.length + 2) ^ 2)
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
          (fun _ _ _ _ => trivial) (totalTime := fun _ => 2) (fun _ _ _ _ => le_rfl))
        (fun _ _ => trivial)
        (fun s s₂ _ ⟨s₁, hs₁, hs₂⟩ => by
          subst hs₂; subst hs₁
          simp [Act.eval, pushB, peekB, bstk])
        (fun _ _ => le_rfl)
    have hIteTail : Spec (.seq innerIte
          (.seq (.act (pushB .idx2 fun _ => true))
            (.act (peekB .maskBits2 fun r x => { r with curBool := x }))))
        (fun s => (∃ k₂, bstk s .idx2 = List.replicate k₂ true) ∧
          (bstk s .idx2).length < bits.length ∧
          (bstk s .idx1).length < bits.length ∧
          bstk s .w1 = decodeW (bstk s .idx1).length ∧
          bstk s .w2 = [] ∧ bstk s .boolAux1 = [] ∧ bstk s .boolAux2 = [] ∧
          s.var.flagBit = bits[(bstk s .idx2).length]!)
        (fun s s' =>
          bstk s' .w2 = [] ∧ bstk s' .boolAux1 = [] ∧ bstk s' .boolAux2 = [] ∧
          bstk s' .idx2 = List.replicate ((bstk s .idx2).length + 1) true ∧
          bstk s' .maskBits2 = bstk s .maskBits2 ∧
          s'.var.curBool = (bstk s .maskBits2).head? ∧
          StkEqOutside {.inl .w2, .inl .maskBits2, .inl .idx2, .inl .boolAux1, .inl .boolAux2} s s' ∧
          ∃ cb cb2 fp fb lb, s'.var =
            { s.var with
              curBool := cb, curBool2 := cb2, flagParity := fp, firstBit := fb, lastBit := lb,
              flagOk := s.var.flagOk && pred2 bits (bstk s .idx1).length (bstk s .idx2).length })
        (fun _ => 13 + 7 * bits.length + 16 * (bits.length + 2) ^ 2) := by
      refine Spec.weaken
        (Spec.seq hIte hTail (fun _ _ _ _ => trivial)
          (totalTime := fun _ => 13 + 7 * bits.length + 16 * (bits.length + 2) ^ 2)
          (fun _ _ _ _ => by omega))
        (fun _ hs => hs)
        (fun s s₂ ⟨⟨k₂, hk₂⟩, _, _, _, _, _, _, _⟩
            ⟨s₁, ⟨hw2, hba1, hba2, hother1, cb, cb2, fp, fb, lb, hvar1⟩, hs₂⟩ => by
          subst hs₂
          have hidx_eq : bstk s₁ .idx2 = List.replicate (bstk s .idx2).length true := by
            have h : bstk s₁ .idx2 = bstk s .idx2 := hother1.apply (by decide)
            rw [h, hk₂, List.length_replicate]
          have hmb_eq : bstk s₁ .maskBits2 = bstk s .maskBits2 := hother1.apply (by decide)
          have h12 : StkEqOutside {.inl .w2, .inl .maskBits2, .inl .idx2, .inl .boolAux1, .inl .boolAux2} s
              ⟨{ s₁.var with curBool := (bstk s₁ .maskBits2).head? },
                Function.update s₁.stk (.inl .idx2) (true :: bstk s₁ .idx2)⟩ :=
            (hother1.mono (by decide)).trans_update_of_mem (by decide) _ _
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, h12, ⟨(bstk s .maskBits2).head?, cb2, fp, fb, lb, ?_⟩⟩
          · dsimp [bstk]; rw [Function.update_of_ne (by decide)]; exact hw2
          · dsimp [bstk]; rw [Function.update_of_ne (by decide)]; exact hba1
          · dsimp [bstk]; rw [Function.update_of_ne (by decide)]; exact hba2
          · change true :: bstk s₁ .idx2 = List.replicate ((bstk s .idx2).length + 1) true
            rw [hidx_eq, List.replicate_succ]
          · dsimp [bstk]; rw [Function.update_of_ne (by decide)]; exact hmb_eq
          · rw [hmb_eq]
          · rw [hvar1, hmb_eq])
        (fun _ _ => le_rfl)
    refine Spec.weaken
      (Spec.seq hPop hIteTail
        (fun s s₁ _ ⟨hinv, hlt, hs₁⟩ => by
          subst hs₁
          obtain ⟨hw1, hk1, hw2, hba1, hba2, hmb, _, ⟨k₂, hidx2⟩, _⟩ := hinv
          have hdrop_ne : (bits.drop (bstk s .idx2).length) ≠ [] := by
            intro hemp
            have := congrArg List.length hemp
            simp only [List.length_drop, List.length_nil] at this
            omega
          have hmb_cons := (drop_cons_of_head?_some bits (bstk s .idx2).length (by
            cases h : bits.drop (bstk s .idx2).length with
            | nil => exact absurd h hdrop_ne
            | cons _ _ => rfl)).2
          refine ⟨⟨k₂, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · dsimp [bstk, Act.eval, popB]; rw [Function.update_of_ne (by decide)]; exact hidx2
          · dsimp [bstk, Act.eval, popB]; rw [Function.update_of_ne (by decide)]; exact hlt
          · dsimp [bstk, Act.eval, popB]; rw [Function.update_of_ne (by decide)]; exact hk1
          · dsimp [bstk, Act.eval, popB]
            rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]; exact hw1
          · dsimp [bstk, Act.eval, popB]; rw [Function.update_of_ne (by decide)]; exact hw2
          · dsimp [bstk, Act.eval, popB]; rw [Function.update_of_ne (by decide)]; exact hba1
          · dsimp [bstk, Act.eval, popB]; rw [Function.update_of_ne (by decide)]; exact hba2
          · dsimp [Act.eval, popB, bstk]
            rw [Function.update_of_ne (by decide)]
            have hmb_head : (bstk s .maskBits2).head? = some (bits[(bstk s .idx2).length]!) := by
              rw [hmb, hmb_cons]; rfl
            rw [hmb_head]
            cases (bits[(bstk s .idx2).length]!) <;> rfl)
        (totalTime := fun _ => 25 * (bits.length + 2) ^ 2)
        (fun s _ _ ⟨_, hlt, _⟩ => by
          have hpow : 14 + 7 * bits.length + 16 * (bits.length + 2) ^ 2 ≤ 25 * (bits.length + 2) ^ 2 := by
            nlinarith [Nat.zero_le bits.length]
          omega))
      (fun _ hs => hs)
      (fun s s₂ _ ⟨s₁, ⟨hinv, hlt, hs₁⟩, ⟨hw2, hba1, hba2, hidx2', hmb2', hcb', hother2, cb, cb2, fp, fb, lb, hvar2⟩⟩ => by
        subst hs₁
        obtain ⟨_, _, _, _, _, hmb, _, _, _⟩ := hinv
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
          dsimp [bstk, Act.eval, popB]; rw [Function.update_of_ne (by decide)]
        have hs₁_idx1 : (bstk ((popB .maskBits2 fun r x => { r with flagBit := x == some true }).eval s) .idx1).length =
            (bstk s .idx1).length := by
          dsimp [bstk, Act.eval, popB]; rw [Function.update_of_ne (by decide)]
        have hs₁_mb2 : bstk ((popB .maskBits2 fun r x => { r with flagBit := x == some true }).eval s) .maskBits2 =
            bits.drop ((bstk s .idx2).length + 1) := by
          dsimp [bstk, Act.eval, popB]; rw [Function.update_self]; change (bstk s .maskBits2).tail = _
          rw [hmb, hmb_cons]; rfl
        rw [hs₁_idx2, hs₁_idx1] at hvar2
        rw [hs₁_idx2] at hidx2'
        rw [hs₁_mb2] at hmb2' hcb'
        refine ⟨hlt, hw2, hba1, hba2, hmb2', hidx2', by rw [hcb', hmb2'],
          (StkEqOutside.act_pop (by decide) _).trans hother2,
          ⟨cb, cb2, (s.stk (.inl .maskBits2)).head? == some true, fp, fb, lb, ?_⟩⟩
        rw [hvar2]; rfl)
      (fun _ _ => le_rfl)
  let μInner : SrcState → ℕ := fun s =>
    (bstk s .maskBits2).length + if s.var.curBool.isSome then 1 else 0
  have hInnerLoop (bits : List Bool) :
      Spec (.while innerCond innerBody) (innerInv bits) (innerPost bits)
        (fun s => 1 + 26 * (bits.length + 2) ^ 2 * μInner s) := by
    refine computableWhile (innerInv bits) μInner
      (fun s s' =>
        (bstk s .idx2).length < bits.length ∧
        bstk s' .w2 = [] ∧ bstk s' .boolAux1 = [] ∧ bstk s' .boolAux2 = [] ∧
        bstk s' .maskBits2 = bits.drop ((bstk s .idx2).length + 1) ∧
        bstk s' .idx2 = List.replicate ((bstk s .idx2).length + 1) true ∧
        s'.var.curBool = (bstk s' .maskBits2).head? ∧
        StkEqOutside {.inl .w2, .inl .maskBits2, .inl .idx2, .inl .boolAux1, .inl .boolAux2} s s' ∧
        ∃ cb cb2 fbit fp fb lb, s'.var =
          { s.var with
            curBool := cb, curBool2 := cb2, flagBit := fbit, flagParity := fp,
            firstBit := fb, lastBit := lb,
            flagOk := s.var.flagOk && pred2 bits (bstk s .idx1).length (bstk s .idx2).length })
      (innerPost bits)
      (fun _ => 25 * (bits.length + 2) ^ 2)
      (fun s => 1 + 26 * (bits.length + 2) ^ 2 * μInner s)
      (hInnerBody bits)
      ?_ ?_
    · intro s s' ⟨hw1, hk1, _, _, _, hmb, _, _, _⟩ hc
        ⟨hlt, hw2', hba1', hba2', hmb', hidx2', hcb', hother', cb, cb2, fbit, fp, fb, lb, hvar'⟩
      have hidx_len' : (bstk s' .idx2).length = (bstk s .idx2).length + 1 := by
        rw [hidx2', List.length_replicate]
      have hidx1_eq : bstk s' .idx1 = bstk s .idx1 := hother'.apply (by decide)
      have hw1' : bstk s' .w1 = bstk s .w1 := hother'.apply (by decide)
      have hinv' : innerInv bits s' := by
        refine ⟨?_, ?_, hw2', hba1', hba2', ?_, ?_, ⟨(bstk s .idx2).length + 1, hidx2'⟩, hcb'⟩
        · rw [hw1', hidx1_eq]; exact hw1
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
        refine ⟨hw2'', hba1'', hba2'', hmb'', hidx2'', hother'.trans hother'',
          ⟨cb'', cb2'', fbit'', fp'', fb'', lb'', ?_⟩⟩
        rw [hvar'', hvar', hidx_len', hidx1_eq]
        dsimp only
        rw [Bool.and_assoc, ← all_range_sub_cons bits.length (bstk s .idx2).length hlt (pred2 bits (bstk s .idx1).length)]
      have htime : 1 + 25 * (bits.length + 2) ^ 2 + (1 + 26 * (bits.length + 2) ^ 2 * μInner s') ≤
          1 + 26 * (bits.length + 2) ^ 2 * μInner s := by
        have hsq : 1 + 25 * (bits.length + 2) ^ 2 + 1 ≤ 26 * (bits.length + 2) ^ 2 := by
          nlinarith [Nat.zero_le bits.length]
        have hμ_le : μInner s' + 1 ≤ μInner s := hμ_lt
        nlinarith
      exact ⟨hinv', hμ_lt, hpost, htime⟩
    · intro s ⟨_, _, hw2, hba1, hba2, hmb, _, ⟨k₂, hidx2⟩, hcb⟩ hnc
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
      refine ⟨⟨hw2, hba1, hba2, hmb_nil, ?_, StkEqOutside.refl _ _,
          ⟨s.var.curBool, s.var.curBool2, s.var.flagBit, s.var.flagParity, s.var.firstBit, s.var.lastBit, ?_⟩⟩,
        by omega⟩
      · rw [hidx2] at hidx_eq ⊢
        simpa [List.length_replicate] using congrArg (fun n => List.replicate n true) hidx_eq
      · rw [hidx_eq, Nat.sub_self, List.range_zero, List.all_nil, Bool.and_true]
  have hFor (bits : List Bool) :
      Spec (checkCliqueInnerProg revWords targetRed)
        (fun s =>
          bstk s .maskBits = bits ∧
          (∃ k₁, bstk s .idx1 = List.replicate k₁ true) ∧
          (bstk s .idx1).length < bits.length ∧
          bstk s .w1 = decodeW (bstk s .idx1).length ∧
          bstk s .w2 = [] ∧ bstk s .maskBits2 = [] ∧ bstk s .idx2 = [] ∧
          bstk s .boolAux1 = [] ∧ bstk s .boolAux2 = [])
        (fun s s' =>
          bstk s' .w2 = [] ∧ bstk s' .maskBits2 = [] ∧ bstk s' .idx2 = [] ∧
          bstk s' .boolAux1 = [] ∧ bstk s' .boolAux2 = [] ∧
          StkEqOutside {.inl .w2, .inl .maskBits2, .inl .idx2, .inl .boolAux1, .inl .boolAux2} s s' ∧
          ∃ cb cb2 fbit fp fb lb, s'.var =
            { s.var with
              curBool := cb, curBool2 := cb2, flagBit := fbit, flagParity := fp,
              firstBit := fb, lastBit := lb,
              flagOk := s.var.flagOk && (List.range (bstk s .maskBits).length).all (fun idx₂ =>
                pred2 (bstk s .maskBits) (bstk s .idx1).length idx₂) })
        (fun _ => 26 * (bits.length + 2) ^ 3) := by
    have hLoopClear : Spec (.seq (.while innerCond innerBody) (clearB .idx2))
        (innerInv bits)
        (fun s s' =>
          bstk s' .w2 = [] ∧ bstk s' .maskBits2 = [] ∧ bstk s' .idx2 = [] ∧
          bstk s' .boolAux1 = [] ∧ bstk s' .boolAux2 = [] ∧
          StkEqOutside {.inl .w2, .inl .maskBits2, .inl .idx2, .inl .boolAux1, .inl .boolAux2} s s' ∧
          ∃ cb cb2 fbit fp fb lb, s'.var =
            { s.var with
              curBool := cb, curBool2 := cb2, flagBit := fbit, flagParity := fp,
              firstBit := fb, lastBit := lb,
              flagOk := s.var.flagOk &&
                (List.range (bits.length - (bstk s .idx2).length)).all (fun t =>
                  pred2 bits (bstk s .idx1).length ((bstk s .idx2).length + t)) })
        (fun s => 3 + 2 * bits.length + 26 * (bits.length + 2) ^ 2 * μInner s) := by
      refine Spec.weaken
        (Spec.seq (hInnerLoop bits) (clearB_spec .idx2)
          (fun _ _ _ _ => trivial)
          (totalTime := fun s => 3 + 2 * bits.length + 26 * (bits.length + 2) ^ 2 * μInner s)
          (fun _ s₁ _ ⟨_, _, _, _, hidx2_1, _, _⟩ => by
            have hidx_len : (bstk s₁ .idx2).length = bits.length := by
              rw [hidx2_1, List.length_replicate]
            rw [hidx_len]; omega))
        (fun _ hs => hs)
        (fun s s₂ _ ⟨s₁, ⟨hw2_1, hba1_1, hba2_1, hmb2_1, _, hother1, cb1, cb2_1, fbit1, fp1, fb1, lb1, hvar1⟩,
            ⟨hidx2_2, hother2, hvar2⟩⟩ => by
          refine ⟨(hother2.apply (by decide)).trans hw2_1,
            (hother2.apply (by decide)).trans hmb2_1,
            hidx2_2,
            (hother2.apply (by decide)).trans hba1_1,
            (hother2.apply (by decide)).trans hba2_1,
            hother1.trans (hother2.mono (by decide)),
            ⟨none, cb2_1, fbit1, fp1, fb1, lb1, by rw [hvar2, hvar1]⟩⟩)
        (fun _ _ => le_rfl)
    have hPeekLoop : Spec (.seq (.act (peekB .maskBits2 fun r x => { r with curBool := x }))
          (.seq (.while innerCond innerBody) (clearB .idx2)))
        (fun s => bstk s .w1 = decodeW (bstk s .idx1).length ∧
          (bstk s .idx1).length < bits.length ∧
          bstk s .w2 = [] ∧ bstk s .boolAux1 = [] ∧ bstk s .boolAux2 = [] ∧
          bstk s .maskBits2 = bits ∧ bstk s .idx2 = [])
        (fun s s' =>
          bstk s' .w2 = [] ∧ bstk s' .maskBits2 = [] ∧ bstk s' .idx2 = [] ∧
          bstk s' .boolAux1 = [] ∧ bstk s' .boolAux2 = [] ∧
          StkEqOutside {.inl .w2, .inl .maskBits2, .inl .idx2, .inl .boolAux1, .inl .boolAux2} s s' ∧
          ∃ cb cb2 fbit fp fb lb, s'.var =
            { s.var with
              curBool := cb, curBool2 := cb2, flagBit := fbit, flagParity := fp,
              firstBit := fb, lastBit := lb,
              flagOk := s.var.flagOk && (List.range bits.length).all (fun idx₂ =>
                pred2 bits (bstk s .idx1).length idx₂) })
        (fun _ => 4 + 2 * bits.length + 26 * (bits.length + 2) ^ 2 * (bits.length + 1)) := by
      have hPeek2Act : Spec (.act (peekB .maskBits2 fun r x => { r with curBool := x }))
          (fun s => bstk s .w1 = decodeW (bstk s .idx1).length ∧
            (bstk s .idx1).length < bits.length ∧
            bstk s .w2 = [] ∧ bstk s .boolAux1 = [] ∧ bstk s .boolAux2 = [] ∧
            bstk s .maskBits2 = bits ∧ bstk s .idx2 = [])
          (fun s s' => s' = (peekB .maskBits2 fun r x => { r with curBool := x }).eval s)
          (fun _ => 1) :=
        Spec.weaken (Spec.act _) (fun _ _ => trivial) (fun _ _ _ h => h) (fun _ _ => le_rfl)
      refine Spec.weaken
        (Spec.seq hPeek2Act hLoopClear
          (fun s s₁ ⟨hw1, hk1, hw2, hba1, hba2, hmb, hidx2⟩ hs₁ => by
            subst hs₁
            refine ⟨hw1, hk1, hw2, hba1, hba2, ?_, ?_, ⟨0, hidx2⟩, rfl⟩
            · change bstk s .maskBits2 = bits.drop (bstk s .idx2).length
              rw [hidx2, hmb]; rfl
            · change (bstk s .idx2).length ≤ bits.length
              rw [hidx2]; simp)
          (totalTime := fun _ => 4 + 2 * bits.length + 26 * (bits.length + 2) ^ 2 * (bits.length + 1))
          (fun s s₁ ⟨_, _, _, _, _, hmb, _⟩ hs₁ => by
            subst hs₁
            have hμ : μInner ((peekB .maskBits2 fun r x => { r with curBool := x }).eval s) ≤ bits.length + 1 := by
              have hmb' : bstk ((peekB .maskBits2 fun r x => { r with curBool := x }).eval s) .maskBits2 = bits := hmb
              have hcb' : ((peekB .maskBits2 fun r x => { r with curBool := x }).eval s).var.curBool = bits.head? := by
                change (bstk s .maskBits2).head? = bits.head?; rw [hmb]
              dsimp only [μInner]
              rw [hmb', hcb']
              cases bits <;> simp
            have hmul : 26 * (bits.length + 2) ^ 2 * μInner ((peekB .maskBits2 fun r x => { r with curBool := x }).eval s) ≤
                26 * (bits.length + 2) ^ 2 * (bits.length + 1) :=
              Nat.mul_le_mul_left _ hμ
            omega))
        (fun _ hs => hs)
        (fun s s₂ ⟨_, _, _, _, _, _, hidx2⟩ ⟨s₁, hs₁, ⟨hw2', hmb2', hidx2', hba1', hba2', hother,
            cb, cb2, fbit, fp, fb, lb, hvar⟩⟩ => by
          subst hs₁
          have hidx_len0 : (bstk ((peekB .maskBits2 fun r x => { r with curBool := x }).eval s) .idx2).length = 0 := by
            change (bstk s .idx2).length = 0; rw [hidx2]; rfl
          refine ⟨hw2', hmb2', hidx2', hba1', hba2',
            (StkEqOutside.act_peek _ _ _ _).trans hother, ⟨cb, cb2, fbit, fp, fb, lb, ?_⟩⟩
          rw [hvar, hidx_len0]
          simp [Act.eval, peekB, bstk])
        (fun _ _ => le_rfl)
    have hCopy : Spec (copyB .maskBits .maskBits2 .boolAux1)
        (fun s =>
          bstk s .maskBits = bits ∧
          (∃ k₁, bstk s .idx1 = List.replicate k₁ true) ∧
          (bstk s .idx1).length < bits.length ∧
          bstk s .w1 = decodeW (bstk s .idx1).length ∧
          bstk s .w2 = [] ∧ bstk s .maskBits2 = [] ∧ bstk s .idx2 = [] ∧
          bstk s .boolAux1 = [] ∧ bstk s .boolAux2 = [])
        (fun s s₁ =>
          bstk s₁ .maskBits = bits ∧
          bstk s₁ .maskBits2 = bits ∧
          bstk s₁ .boolAux1 = [] ∧
          StkEqOutside {.inl .maskBits2, .inl .boolAux1} s s₁ ∧
          s₁.var = { s.var with curBool := none })
        (fun s => 4 + 6 * (bstk s .maskBits).length) :=
      Spec.weaken (copyB_spec .maskBits .maskBits2 .boolAux1 (by decide) (by decide) (by decide))
        (fun _ hs => hs.2.2.2.2.2.2.2.1)
        (fun _ _ ⟨hmb, _⟩ ⟨hmb1, hmb2, hba1, hother, hvar⟩ => by
          refine ⟨hmb1.trans hmb, ?_, hba1, ?_, hvar⟩
          · rw [hmb2, hmb]; simp_all
          · intro j hj
            by_cases hjm : j = .inl .maskBits
            · subst hjm; exact hmb1
            · exact hother.apply (by
                intro hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
                rcases hmem with rfl | rfl | rfl
                · exact hjm rfl
                · apply hj; simp
                · apply hj; simp))
        (fun _ _ => le_rfl)
    refine Spec.weaken
      (Spec.seq hCopy hPeekLoop
        (fun s s₁ ⟨_, _, hk1, hw1, hw2, _, hidx2, _, hba2⟩ ⟨_, hmb2₁, hba1₁, hother1, _⟩ => by
          have hw1_eq : bstk s₁ .w1 = bstk s .w1 := hother1.apply (by decide)
          have hidx1_eq : bstk s₁ .idx1 = bstk s .idx1 := hother1.apply (by decide)
          refine ⟨?_, ?_, (hother1.apply (by decide)).trans hw2, hba1₁,
            (hother1.apply (by decide)).trans hba2, hmb2₁,
            (hother1.apply (by decide)).trans hidx2⟩
          · rw [hw1_eq, hidx1_eq, hw1]
          · rw [hidx1_eq]; exact hk1)
        (totalTime := fun _ => 26 * (bits.length + 2) ^ 3)
        (fun s _ ⟨hmb, _⟩ _ => by
          rw [hmb]
          have hsq : 8 + 8 * bits.length + 26 * (bits.length + 2) ^ 2 * (bits.length + 1) ≤
              26 * (bits.length + 2) ^ 3 := by
            nlinarith [Nat.zero_le bits.length]
          omega))
      (fun _ hs => hs)
      (fun s s₂ ⟨hmb, _⟩ ⟨s₁, ⟨_, _, _, hother1, hvar1⟩,
          ⟨hw2', hmb2', hidx2', hba1', hba2', hother2, cb, cb2, fbit, fp, fb, lb, hvar2⟩⟩ => by
        have hidx1_eq : bstk s₁ .idx1 = bstk s .idx1 := hother1.apply (by decide)
        refine ⟨hw2', hmb2', hidx2', hba1', hba2',
          (hother1.mono (by decide)).trans hother2,
          ⟨cb, cb2, fbit, fp, fb, lb, ?_⟩⟩
        rw [hvar2, hvar1, hidx1_eq, hmb])
      (fun _ _ => le_rfl)
  exact ⟨fun m emb next hcomp s hs =>
    (hFor (bstk s .maskBits)).run m emb next hcomp s ⟨rfl, hs⟩⟩

noncomputable def checkCliqueProg_spec (revWords targetRed : Bool) :
    Spec (checkCliqueProg revWords targetRed)
      (fun s => bstk s .maskBits1 = [] ∧ bstk s .maskBits2 = [] ∧
        bstk s .idx1 = [] ∧ bstk s .idx2 = [] ∧
        bstk s .w1 = [] ∧ bstk s .w2 = [] ∧
        bstk s .boolAux1 = [] ∧ bstk s .boolAux2 = [])
      (fun s s' =>
        (s'.var.flagFound && s'.var.flagOk) =
          checkCliqueBitsRawPos revWords targetRed (bstk s .word) (bstk s .maskBits) ∧
        bstk s' .word = [] ∧ bstk s' .maskBits = [] ∧
        bstk s' .maskBits1 = [] ∧ bstk s' .maskBits2 = [] ∧
        bstk s' .idx1 = [] ∧ bstk s' .idx2 = [] ∧
        bstk s' .w1 = [] ∧ bstk s' .w2 = [] ∧
        bstk s' .boolAux1 = [] ∧ bstk s' .boolAux2 = [] ∧
        StkEqOutside {.inl .word, .inl .maskBits, .inl .maskBits1, .inl .maskBits2,
          .inl .idx1, .inl .idx2, .inl .w1, .inl .w2, .inl .boolAux1, .inl .boolAux2} s s' ∧
        ∃ cb cb2 fbit feq fp ff fo fb lb, s'.var =
          { s.var with
            curBool := cb, curBool2 := cb2, flagBit := fbit, flagEq := feq,
            flagParity := fp, flagFound := ff, flagOk := fo, firstBit := fb, lastBit := lb })
      (fun s => 44 * ((bstk s .maskBits).length + 2) ^ 4 + 2 * (bstk s .word).length) := by
  let decodeW : ℕ → List Bool := fun idx =>
    let w := shortlexPosDecode idx
    if revWords then w.reverse else w
  let pred2 : List Bool → ℕ → ℕ → Bool := fun bits k₁ idx₂ =>
    !bits[idx₂]! ||
      match strictPrefixTail (decodeW k₁) (decodeW idx₂) with
      | none => true
      | some d => isRedBool d == targetRed
  let pred1F (bits targetWord : List Bool) (idx₁ : ℕ) : Bool :=
    bits[idx₁]! && decide (decodeW idx₁ = targetWord)
  let pred1O (bits : List Bool) (idx₁ : ℕ) : Bool :=
    !bits[idx₁]! || (List.range bits.length).all (fun idx₂ => pred2 bits idx₁ idx₂)
  let thenOuter : SrcProg :=
    .seq (decodeWPosProg .idx1 .w1 revWords)
      (.seq (eqBoolStkProg .w1 .word .boolAux1 .boolAux2)
        (.seq (.act (.load fun r => { r with flagFound := r.flagFound || r.flagEq }))
          (.seq (checkCliqueInnerProg revWords targetRed)
            (clearB .w1))))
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
          StkEqOutside {.inl .w1, .inl .w2, .inl .maskBits2, .inl .idx2, .inl .boolAux1, .inl .boolAux2} s s' ∧
          ∃ cb cb2 fbit feq fp fb lb, s'.var =
            { s.var with
              curBool := cb, curBool2 := cb2, flagBit := fbit, flagEq := feq,
              flagParity := fp, firstBit := fb, lastBit := lb,
              flagFound := s.var.flagFound || decide (decodeW (bstk s .idx1).length = bstk s .word),
              flagOk := s.var.flagOk && (List.range bits.length).all (fun idx₂ =>
                pred2 bits (bstk s .idx1).length idx₂) })
        (fun _ => 40 * (bits.length + 2) ^ 3) := by
    have hInnerClear : Spec (.seq (checkCliqueInnerProg revWords targetRed) (clearB .w1))
        (fun s =>
          (∃ k₁, bstk s .idx1 = List.replicate k₁ true) ∧
          (bstk s .idx1).length < bits.length ∧
          bstk s .maskBits = bits ∧
          bstk s .w1 = decodeW (bstk s .idx1).length ∧
          bstk s .w2 = [] ∧ bstk s .maskBits2 = [] ∧ bstk s .idx2 = [] ∧
          bstk s .boolAux1 = [] ∧ bstk s .boolAux2 = [])
        (fun s s' =>
          bstk s' .w1 = [] ∧ bstk s' .w2 = [] ∧
          bstk s' .maskBits2 = [] ∧ bstk s' .idx2 = [] ∧
          bstk s' .boolAux1 = [] ∧ bstk s' .boolAux2 = [] ∧
          StkEqOutside {.inl .w1, .inl .w2, .inl .maskBits2, .inl .idx2, .inl .boolAux1, .inl .boolAux2} s s' ∧
          ∃ cb cb2 fbit fp fb lb, s'.var =
            { s.var with
              curBool := cb, curBool2 := cb2, flagBit := fbit, flagParity := fp,
              firstBit := fb, lastBit := lb,
              flagOk := s.var.flagOk && (List.range bits.length).all (fun idx₂ =>
                pred2 bits (bstk s .idx1).length idx₂) })
        (fun _ => 2 + 2 * bits.length + 26 * (bits.length + 2) ^ 3) := by
      refine Spec.weaken
        (Spec.seq (checkCliqueInnerProg_spec revWords targetRed) (clearB_spec .w1)
          (fun _ _ _ _ => trivial)
          (totalTime := fun s => 2 + 2 * (bstk s .w1).length + 26 * ((bstk s .maskBits).length + 2) ^ 3)
          (fun s s₁ _ ⟨_, _, _, _, _, hother1, _⟩ => by
            have hw1_1 : bstk s₁ .w1 = bstk s .w1 := hother1.apply (by decide)
            rw [hw1_1]; omega))
        (fun _ ⟨hk1, hlt, hmb, hw1, hw2, hmb2, hidx2, hba1, hba2⟩ =>
          ⟨hk1, by rw [hmb]; exact hlt, hw1, hw2, hmb2, hidx2, hba1, hba2⟩)
        (fun s s₂ ⟨_, _, hmb, _⟩
            ⟨s₁, ⟨hw2', hmb2', hidx2', hba1', hba2', hother1, cb1, cb2, fbit, fp, fb, lb, hvar1⟩,
              ⟨hw1_2, hother2, hvar2⟩⟩ => by
          refine ⟨hw1_2,
            (hother2.apply (by decide)).trans hw2',
            (hother2.apply (by decide)).trans hmb2',
            (hother2.apply (by decide)).trans hidx2',
            (hother2.apply (by decide)).trans hba1',
            (hother2.apply (by decide)).trans hba2',
            (hother1.mono (by decide)).trans (hother2.mono (by decide)),
            ⟨none, cb2, fbit, fp, fb, lb, ?_⟩⟩
          rw [hvar2, hvar1, hmb])
        (fun s ⟨_, hlt, hmb, hw1, _⟩ => by
          have hw1_len : (bstk s .w1).length ≤ bits.length := by
            rw [hw1]
            have hle := shortlexPosDecode_length_le (bstk s .idx1).length
            have hlen_dec : (decodeW (bstk s .idx1).length).length ≤ (bstk s .idx1).length + 1 := by
              dsimp [decodeW]; cases revWords <;> simp [hle]
            omega
          rw [hmb]; omega)
    have hLoadInner : Spec (.seq (.act (.load fun r => { r with flagFound := r.flagFound || r.flagEq }))
          (.seq (checkCliqueInnerProg revWords targetRed) (clearB .w1)))
        (fun s =>
          (∃ k₁, bstk s .idx1 = List.replicate k₁ true) ∧
          (bstk s .idx1).length < bits.length ∧
          bstk s .maskBits = bits ∧
          bstk s .w1 = decodeW (bstk s .idx1).length ∧
          bstk s .w2 = [] ∧ bstk s .maskBits2 = [] ∧ bstk s .idx2 = [] ∧
          bstk s .boolAux1 = [] ∧ bstk s .boolAux2 = [])
        (fun s s' =>
          bstk s' .w1 = [] ∧ bstk s' .w2 = [] ∧
          bstk s' .maskBits2 = [] ∧ bstk s' .idx2 = [] ∧
          bstk s' .boolAux1 = [] ∧ bstk s' .boolAux2 = [] ∧
          StkEqOutside {.inl .w1, .inl .w2, .inl .maskBits2, .inl .idx2, .inl .boolAux1, .inl .boolAux2} s s' ∧
          ∃ cb cb2 fbit fp fb lb, s'.var =
            { s.var with
              curBool := cb, curBool2 := cb2, flagBit := fbit, flagParity := fp,
              firstBit := fb, lastBit := lb,
              flagFound := s.var.flagFound || s.var.flagEq,
              flagOk := s.var.flagOk && (List.range bits.length).all (fun idx₂ =>
                pred2 bits (bstk s .idx1).length idx₂) })
        (fun _ => 3 + 2 * bits.length + 26 * (bits.length + 2) ^ 3) := by
      have hLoad : Spec (.act (.load fun r : SrcReg => { r with flagFound := r.flagFound || r.flagEq }))
          (fun s =>
            (∃ k₁, bstk s .idx1 = List.replicate k₁ true) ∧
            (bstk s .idx1).length < bits.length ∧
            bstk s .maskBits = bits ∧
            bstk s .w1 = decodeW (bstk s .idx1).length ∧
            bstk s .w2 = [] ∧ bstk s .maskBits2 = [] ∧ bstk s .idx2 = [] ∧
            bstk s .boolAux1 = [] ∧ bstk s .boolAux2 = [])
          (fun s s₁ => s₁ = (Act.load fun r : SrcReg => { r with flagFound := r.flagFound || r.flagEq }).eval s)
          (fun _ => 1) :=
        Spec.weaken (Spec.act _) (fun _ _ => trivial) (fun _ _ _ h => h) (fun _ _ => le_rfl)
      refine Spec.weaken
        (Spec.seq hLoad hInnerClear (fun _ _ hs hs₁ => by subst hs₁; exact hs)
          (totalTime := fun _ => 3 + 2 * bits.length + 26 * (bits.length + 2) ^ 3)
          (fun _ _ _ _ => by omega))
        (fun _ hs => hs)
        (fun s s₂ _ ⟨s₁, hs₁, ⟨hw1', hw2', hmb2', hidx2', hba1', hba2', hother, cb, cb2, fbit, fp, fb, lb, hvar⟩⟩ => by
          subst hs₁
          exact ⟨hw1', hw2', hmb2', hidx2', hba1', hba2', hother, ⟨cb, cb2, fbit, fp, fb, lb, hvar⟩⟩)
        (fun _ _ => le_rfl)
    have hEqLoad : Spec (.seq (eqBoolStkProg .w1 .word .boolAux1 .boolAux2)
          (.seq (.act (.load fun r => { r with flagFound := r.flagFound || r.flagEq }))
            (.seq (checkCliqueInnerProg revWords targetRed) (clearB .w1))))
        (fun s =>
          (∃ k₁, bstk s .idx1 = List.replicate k₁ true) ∧
          (bstk s .idx1).length < bits.length ∧
          bstk s .maskBits = bits ∧
          bstk s .w1 = decodeW (bstk s .idx1).length ∧
          bstk s .w2 = [] ∧ bstk s .maskBits2 = [] ∧ bstk s .idx2 = [] ∧
          bstk s .boolAux1 = [] ∧ bstk s .boolAux2 = [])
        (fun s s' =>
          bstk s' .w1 = [] ∧ bstk s' .w2 = [] ∧
          bstk s' .maskBits2 = [] ∧ bstk s' .idx2 = [] ∧
          bstk s' .boolAux1 = [] ∧ bstk s' .boolAux2 = [] ∧
          StkEqOutside {.inl .w1, .inl .w2, .inl .maskBits2, .inl .idx2, .inl .boolAux1, .inl .boolAux2} s s' ∧
          ∃ cb cb2 fbit feq fp fb lb, s'.var =
            { s.var with
              curBool := cb, curBool2 := cb2, flagBit := fbit, flagEq := feq,
              flagParity := fp, firstBit := fb, lastBit := lb,
              flagFound := s.var.flagFound || decide (decodeW (bstk s .idx1).length = bstk s .word),
              flagOk := s.var.flagOk && (List.range bits.length).all (fun idx₂ =>
                pred2 bits (bstk s .idx1).length idx₂) })
        (fun _ => 11 + 10 * bits.length + 26 * (bits.length + 2) ^ 3) := by
      have heq : Spec (eqBoolStkProg .w1 .word .boolAux1 .boolAux2)
          (fun s =>
            (∃ k₁, bstk s .idx1 = List.replicate k₁ true) ∧
            (bstk s .idx1).length < bits.length ∧
            bstk s .maskBits = bits ∧
            bstk s .w1 = decodeW (bstk s .idx1).length ∧
            bstk s .w2 = [] ∧ bstk s .maskBits2 = [] ∧ bstk s .idx2 = [] ∧
            bstk s .boolAux1 = [] ∧ bstk s .boolAux2 = [])
          (fun s s₁ =>
            bstk s₁ .boolAux1 = [] ∧ bstk s₁ .boolAux2 = [] ∧
            StkEqOutside {.inl .boolAux1, .inl .boolAux2} s s₁ ∧
            ∃ cb2, s₁.var =
              { s.var with curBool := none, curBool2 := cb2, flagEq := decide (bstk s .w1 = bstk s .word) })
          (fun s => 8 + 8 * (bstk s .w1).length) :=
        Spec.weaken (eqBoolStk_spec .w1 .word .boolAux1 .boolAux2
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          (fun _ hs => ⟨hs.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2⟩)
          (fun _ _ _ hpost => hpost) (fun _ _ => le_rfl)
      refine Spec.weaken
        (Spec.seq heq hLoadInner
          (fun s s₁ ⟨⟨k₁, hk₁⟩, hlt, hmb, hw1, hw2, hmb2, hidx2, _, _⟩
              ⟨hba1₁, hba2₁, hother1, _⟩ => by
            have hidx1_eq : bstk s₁ .idx1 = bstk s .idx1 := hother1.apply (by decide)
            have hw1_eq : bstk s₁ .w1 = bstk s .w1 := hother1.apply (by decide)
            refine ⟨⟨k₁, (hother1.apply (by decide)).trans hk₁⟩,
              by rw [hidx1_eq]; exact hlt,
              (hother1.apply (by decide)).trans hmb,
              by rw [hw1_eq, hidx1_eq]; exact hw1,
              (hother1.apply (by decide)).trans hw2,
              (hother1.apply (by decide)).trans hmb2,
              (hother1.apply (by decide)).trans hidx2,
              hba1₁, hba2₁⟩)
          (totalTime := fun _ => 11 + 10 * bits.length + 26 * (bits.length + 2) ^ 3)
          (fun s _ ⟨_, hlt, _, hw1, _⟩ _ => by
            have hw1_len : (bstk s .w1).length ≤ bits.length := by
              rw [hw1]
              have hle := shortlexPosDecode_length_le (bstk s .idx1).length
              have hlen_dec : (decodeW (bstk s .idx1).length).length ≤ (bstk s .idx1).length + 1 := by
                dsimp [decodeW]; cases revWords <;> simp [hle]
              omega
            omega))
        (fun _ hs => hs)
        (fun s s₂ ⟨_, _, _, hw1, _⟩ ⟨s₁, ⟨_, _, hother1, cb2₁, hvar1⟩,
            ⟨hw1', hw2', hmb2', hidx2', hba1', hba2', hother2, cb, cb2, fbit, fp, fb, lb, hvar2⟩⟩ => by
          have hidx1_eq : bstk s₁ .idx1 = bstk s .idx1 := hother1.apply (by decide)
          refine ⟨hw1', hw2', hmb2', hidx2', hba1', hba2',
            (hother1.mono (by decide)).trans hother2,
            ⟨cb, cb2, fbit, decide (bstk s .w1 = bstk s .word), fp, fb, lb, ?_⟩⟩
          rw [hvar2, hvar1, hidx1_eq, hw1])
        (fun _ _ => le_rfl)
    have hdec : Spec (decodeWPosProg .idx1 .w1 revWords)
        (fun s => (bstk s .idx1).length < bits.length ∧
          (∃ k₁, bstk s .idx1 = List.replicate k₁ true) ∧
          bstk s .maskBits = bits ∧
          bstk s .w1 = [] ∧ bstk s .w2 = [] ∧
          bstk s .maskBits2 = [] ∧ bstk s .idx2 = [] ∧
          bstk s .boolAux1 = [] ∧ bstk s .boolAux2 = [])
        (fun s s₁ =>
          bstk s₁ .w1 = decodeW (bstk s .idx1).length ∧
          bstk s₁ .boolAux1 = [] ∧ bstk s₁ .boolAux2 = [] ∧
          StkEqOutside {.inl .w1, .inl .boolAux1, .inl .boolAux2} s s₁ ∧
          ∃ p, s₁.var = { s.var with curBool := none, flagParity := p })
        (fun s => 16 * ((bstk s .idx1).length + 3) ^ 2) :=
      Spec.weaken (decodeWPos_spec .idx1 .w1 revWords
          (by decide) (by decide) (by decide) (by decide) (by decide))
        (fun _ ⟨_, hk1, _, hw1, _, _, _, hba1, hba2⟩ => ⟨hk1, hw1, hba1, hba2⟩)
        (fun _ _ _ ⟨hw1', _, hba1', hba2', hother, p, hvar⟩ =>
          ⟨hw1', hba1', hba2', hother, p, hvar⟩)
        (fun _ _ => le_rfl)
    refine Spec.weaken
      (Spec.seq hdec hEqLoad
        (fun s s₁ ⟨hlt, ⟨k₁, hk₁⟩, hmb, _, hw2, hmb2, hidx2, _, _⟩
            ⟨hw1₁, hba1₁, hba2₁, hother1, _⟩ => by
          have hidx1_1 : bstk s₁ .idx1 = bstk s .idx1 := hother1.apply (by decide)
          refine ⟨⟨k₁, hidx1_1.trans hk₁⟩, by rw [hidx1_1]; exact hlt,
            (hother1.apply (by decide)).trans hmb, by rw [hidx1_1]; exact hw1₁,
            (hother1.apply (by decide)).trans hw2,
            (hother1.apply (by decide)).trans hmb2,
            (hother1.apply (by decide)).trans hidx2,
            hba1₁, hba2₁⟩)
        (totalTime := fun _ => 40 * (bits.length + 2) ^ 3)
        (fun s _ ⟨hlt, _⟩ _ => by
          have h1 : 16 * ((bstk s .idx1).length + 3) ^ 2 ≤ 16 * (bits.length + 2) ^ 2 := by
            have hle : (bstk s .idx1).length + 3 ≤ bits.length + 2 := by omega
            nlinarith
          have h2 : 11 + 10 * bits.length + 16 * (bits.length + 2) ^ 2 + 26 * (bits.length + 2) ^ 3 ≤
              40 * (bits.length + 2) ^ 3 := by
            nlinarith [Nat.zero_le bits.length]
          omega))
      (fun _ hs => hs)
      (fun s s₂ _ ⟨s₁, ⟨_, _, _, hother1, p, hvar1⟩,
          ⟨hw1', hw2', hmb2', hidx2', hba1', hba2', hother2, cb, cb2, fbit, feq, fp, fb, lb, hvar2⟩⟩ => by
        have hidx1_eq : bstk s₁ .idx1 = bstk s .idx1 := hother1.apply (by decide)
        have hword_eq : bstk s₁ .word = bstk s .word := hother1.apply (by decide)
        refine ⟨hw1', hw2', hmb2', hidx2', hba1', hba2',
          (hother1.mono (by decide)).trans hother2,
          ⟨cb, cb2, fbit, feq, fp, fb, lb, ?_⟩⟩
        rw [hvar2, hvar1, hidx1_eq, hword_eq])
      (fun _ _ => le_rfl)
  let outerCond : SrcReg → Bool := fun r => r.curBool.isSome
  let outerIte : SrcProg := .ite (fun r => r.flagBit) thenOuter (.act .nop)
  let outerBody : SrcProg :=
    .seq (.act (popB .maskBits1 fun r x => { r with flagBit := x == some true }))
      (.seq outerIte
        (.seq (.act (pushB .idx1 fun _ => true))
          (.act (peekB .maskBits1 fun r x => { r with curBool := x }))))
  let outerInv (bits : List Bool) : SrcState → Prop := fun s =>
    bstk s .maskBits = bits ∧
    bstk s .maskBits1 = bits.drop (bstk s .idx1).length ∧
    (bstk s .idx1).length ≤ bits.length ∧
    (∃ k₁, bstk s .idx1 = List.replicate k₁ true) ∧
    s.var.curBool = (bstk s .maskBits1).head? ∧
    bstk s .w1 = [] ∧ bstk s .w2 = [] ∧
    bstk s .maskBits2 = [] ∧ bstk s .idx2 = [] ∧
    bstk s .boolAux1 = [] ∧ bstk s .boolAux2 = []
  let outerPost (bits : List Bool) : SrcState → SrcState → Prop := fun s s' =>
    bstk s' .maskBits1 = [] ∧
    bstk s' .idx1 = List.replicate bits.length true ∧
    bstk s' .w1 = [] ∧ bstk s' .w2 = [] ∧
    bstk s' .maskBits2 = [] ∧ bstk s' .idx2 = [] ∧
    bstk s' .boolAux1 = [] ∧ bstk s' .boolAux2 = [] ∧
    StkEqOutside {.inl .maskBits1, .inl .idx1, .inl .w1, .inl .w2,
      .inl .maskBits2, .inl .idx2, .inl .boolAux1, .inl .boolAux2} s s' ∧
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
          StkEqOutside {.inl .maskBits1, .inl .idx1, .inl .w1, .inl .w2,
            .inl .maskBits2, .inl .idx2, .inl .boolAux1, .inl .boolAux2} s s' ∧
          ∃ cb cb2 fbit feq fp fb lb, s'.var =
            { s.var with
              curBool := cb, curBool2 := cb2, flagBit := fbit, flagEq := feq,
              flagParity := fp, firstBit := fb, lastBit := lb,
              flagFound := s.var.flagFound || pred1F bits (bstk s .word) (bstk s .idx1).length,
              flagOk := s.var.flagOk && pred1O bits (bstk s .idx1).length })
        (fun _ => 41 * (bits.length + 2) ^ 3) := by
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
          StkEqOutside {.inl .w1, .inl .w2, .inl .maskBits2, .inl .idx2, .inl .boolAux1, .inl .boolAux2} s s' ∧
          ∃ cb cb2 fbit feq fp fb lb, s'.var =
            { s.var with
              curBool := cb, curBool2 := cb2, flagBit := fbit, flagEq := feq,
              flagParity := fp, firstBit := fb, lastBit := lb,
              flagFound := s.var.flagFound || pred1F bits (bstk s .word) (bstk s .idx1).length,
              flagOk := s.var.flagOk && pred1O bits (bstk s .idx1).length })
        (fun _ => 1 + 40 * (bits.length + 2) ^ 3) := by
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
            refine ⟨hw1, hw2, hmb2, hidx2, hba1, hba2, StkEqOutside.refl _ _,
              s.var.curBool, s.var.curBool2, s.var.flagBit, s.var.flagEq, s.var.flagParity,
              s.var.firstBit, s.var.lastBit, ?_⟩
            simp only [pred1F, pred1O, hbit, Bool.false_and, Bool.or_false,
              Bool.not_false, Bool.true_or, Bool.and_true])
          (fun _ _ => le_rfl))
        _ (fun _ => 1 + 40 * (bits.length + 2) ^ 3)
        (fun _ _ _ _ h => h)
        (fun _ _ _ _ h => h)
        (fun _ _ _ => le_rfl)
        (fun _ _ _ => by
          have h2 : 2 ≤ bits.length + 2 := by omega
          have hcube : 8 ≤ (bits.length + 2) ^ 3 := Nat.le_trans (by decide) (Nat.pow_le_pow_left h2 3)
          omega)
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
          StkEqOutside {.inl .maskBits1, .inl .idx1, .inl .w1, .inl .w2,
            .inl .maskBits2, .inl .idx2, .inl .boolAux1, .inl .boolAux2} s s' ∧
          ∃ cb cb2 fbit feq fp fb lb, s'.var =
            { s.var with
              curBool := cb, curBool2 := cb2, flagBit := fbit, flagEq := feq,
              flagParity := fp, firstBit := fb, lastBit := lb,
              flagFound := s.var.flagFound || pred1F bits (bstk s .word) (bstk s .idx1).length,
              flagOk := s.var.flagOk && pred1O bits (bstk s .idx1).length })
        (fun _ => 3 + 40 * (bits.length + 2) ^ 3) := by
      refine Spec.weaken
        (Spec.seq hIte hTail (fun _ _ _ _ => trivial)
          (totalTime := fun _ => 3 + 40 * (bits.length + 2) ^ 3)
          (fun _ _ _ _ => by omega))
        (fun _ hs => hs)
        (fun s s₂ ⟨_, ⟨k₁, hk1⟩, _, _, _, _, _, _, _, _⟩
            ⟨s₁, ⟨hw1', hw2', hmb2', hidx2', hba1', hba2', hother1, cb, cb2, fbit, feq, fp, fb, lb, hvar1⟩, hs₂⟩ => by
          subst hs₂
          have hmb1_eq : bstk s₁ .maskBits1 = bstk s .maskBits1 := hother1.apply (by decide)
          have hidx_s1 : bstk s₁ .idx1 = bstk s .idx1 := hother1.apply (by decide)
          have hidx1_eq : bstk s₁ .idx1 = List.replicate (bstk s .idx1).length true := by
            rw [hidx_s1, hk1, List.length_replicate]
          have h12 : StkEqOutside {.inl .maskBits1, .inl .idx1, .inl .w1, .inl .w2,
              .inl .maskBits2, .inl .idx2, .inl .boolAux1, .inl .boolAux2} s
              ⟨{ s₁.var with curBool := (bstk s₁ .maskBits1).head? },
                Function.update s₁.stk (.inl .idx1) (true :: bstk s₁ .idx1)⟩ :=
            (hother1.mono (by decide)).trans_update_of_mem (by decide) _ _
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h12,
            ⟨(bstk s .maskBits1).head?, cb2, fbit, feq, fp, fb, lb, ?_⟩⟩
          · dsimp [bstk]; rw [Function.update_of_ne (by decide)]; exact hmb1_eq
          · change true :: bstk s₁ .idx1 = List.replicate ((bstk s .idx1).length + 1) true
            rw [hidx1_eq, List.replicate_succ]
          · rw [hmb1_eq]
          · dsimp [bstk]; rw [Function.update_of_ne (by decide)]; exact hw1'
          · dsimp [bstk]; rw [Function.update_of_ne (by decide)]; exact hw2'
          · dsimp [bstk]; rw [Function.update_of_ne (by decide)]; exact hmb2'
          · dsimp [bstk]; rw [Function.update_of_ne (by decide)]; exact hidx2'
          · dsimp [bstk]; rw [Function.update_of_ne (by decide)]; exact hba1'
          · dsimp [bstk]; rw [Function.update_of_ne (by decide)]; exact hba2'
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
          · dsimp [bstk, Act.eval, popB]; rw [Function.update_of_ne (by decide)]; exact hlt
          · dsimp [bstk, Act.eval, popB]; rw [Function.update_of_ne (by decide)]; exact hidx1
          · dsimp [bstk, Act.eval, popB]; rw [Function.update_of_ne (by decide)]; exact hmb
          · dsimp [bstk, Act.eval, popB]; rw [Function.update_of_ne (by decide)]; exact hw1
          · dsimp [bstk, Act.eval, popB]; rw [Function.update_of_ne (by decide)]; exact hw2
          · dsimp [bstk, Act.eval, popB]; rw [Function.update_of_ne (by decide)]; exact hmb2
          · dsimp [bstk, Act.eval, popB]; rw [Function.update_of_ne (by decide)]; exact hidx2
          · dsimp [bstk, Act.eval, popB]; rw [Function.update_of_ne (by decide)]; exact hba1
          · dsimp [bstk, Act.eval, popB]; rw [Function.update_of_ne (by decide)]; exact hba2
          · dsimp [Act.eval, popB, bstk]
            rw [Function.update_of_ne (by decide)]
            have hmb1_head : (bstk s .maskBits1).head? = some (bits[(bstk s .idx1).length]!) := by
              rw [hmb1, hmb1_cons]; rfl
            rw [hmb1_head]
            cases (bits[(bstk s .idx1).length]!) <;> rfl)
        (totalTime := fun _ => 41 * (bits.length + 2) ^ 3)
        (fun s _ _ ⟨_, hlt, _⟩ => by
          have h2 : 2 ≤ bits.length + 2 := by omega
          have hcube : 8 ≤ (bits.length + 2) ^ 3 := Nat.le_trans (by decide) (Nat.pow_le_pow_left h2 3)
          omega))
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
          dsimp [bstk, Act.eval, popB]; rw [Function.update_of_ne (by decide)]
        have hs₁_word : (bstk ((popB .maskBits1 fun r x => { r with flagBit := x == some true }).eval s) .word) =
            bstk s .word := by
          dsimp [bstk, Act.eval, popB]; rw [Function.update_of_ne (by decide)]
        have hs₁_mb1 : bstk ((popB .maskBits1 fun r x => { r with flagBit := x == some true }).eval s) .maskBits1 =
            bits.drop ((bstk s .idx1).length + 1) := by
          dsimp [bstk, Act.eval, popB]; rw [Function.update_self]; change (bstk s .maskBits1).tail = _
          rw [hmb1, hmb1_cons]; rfl
        rw [hs₁_idx1] at hidx1' hvar2
        rw [hs₁_word] at hvar2
        rw [hs₁_mb1] at hmb1' hcb'
        refine ⟨hlt, hmb1', hidx1', by rw [hcb', hmb1'], hw1', hw2', hmb2', hidx2', hba1', hba2',
          (StkEqOutside.act_pop (by decide) _).trans hother2,
          ⟨cb, cb2, fbit, feq, fp, fb, lb, ?_⟩⟩
        rw [hvar2]; rfl)
      (fun _ _ => le_rfl)
  let μOuter : SrcState → ℕ := fun s =>
    (bstk s .maskBits1).length + if s.var.curBool.isSome then 1 else 0
  have hOuterLoop (bits : List Bool) :
      Spec (.while outerCond outerBody) (outerInv bits) (outerPost bits)
        (fun s => 1 + 42 * (bits.length + 2) ^ 3 * μOuter s) := by
    refine computableWhile (outerInv bits) μOuter
      (fun s s' =>
        (bstk s .idx1).length < bits.length ∧
        bstk s' .maskBits1 = bits.drop ((bstk s .idx1).length + 1) ∧
        bstk s' .idx1 = List.replicate ((bstk s .idx1).length + 1) true ∧
        s'.var.curBool = (bstk s' .maskBits1).head? ∧
        bstk s' .w1 = [] ∧ bstk s' .w2 = [] ∧
        bstk s' .maskBits2 = [] ∧ bstk s' .idx2 = [] ∧
        bstk s' .boolAux1 = [] ∧ bstk s' .boolAux2 = [] ∧
        StkEqOutside {.inl .maskBits1, .inl .idx1, .inl .w1, .inl .w2,
          .inl .maskBits2, .inl .idx2, .inl .boolAux1, .inl .boolAux2} s s' ∧
        ∃ cb cb2 fbit feq fp fb lb, s'.var =
          { s.var with
            curBool := cb, curBool2 := cb2, flagBit := fbit, flagEq := feq,
            flagParity := fp, firstBit := fb, lastBit := lb,
            flagFound := s.var.flagFound || pred1F bits (bstk s .word) (bstk s .idx1).length,
            flagOk := s.var.flagOk && pred1O bits (bstk s .idx1).length })
      (outerPost bits)
      (fun _ => 41 * (bits.length + 2) ^ 3)
      (fun s => 1 + 42 * (bits.length + 2) ^ 3 * μOuter s)
      (hOuterBody bits)
      ?_ ?_
    · intro s s' ⟨hmb, hmb1, _, _, _, _, _, _, _, _, _⟩ hc
        ⟨hlt, hmb1', hidx1', hcb', hw1', hw2', hmb2', hidx2', hba1', hba2', hother',
          cb, cb2, fbit, feq, fp, fb, lb, hvar'⟩
      have hidx_len' : (bstk s' .idx1).length = (bstk s .idx1).length + 1 := by
        rw [hidx1', List.length_replicate]
      have hmb_eq : bstk s' .maskBits = bits := (hother'.apply (by decide)).trans hmb
      have hword_eq : bstk s' .word = bstk s .word := hother'.apply (by decide)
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
          hother'.trans hother'', ⟨cb'', cb2'', fbit'', feq'', fp'', fb'', lb'', ?_⟩⟩
        rw [hvar'', hvar', hidx_len', hword_eq]
        dsimp only
        rw [Bool.or_assoc, ← any_range_sub_cons bits.length (bstk s .idx1).length hlt (pred1F bits (bstk s .word))]
        rw [Bool.and_assoc, ← all_range_sub_cons bits.length (bstk s .idx1).length hlt (pred1O bits)]
      have htime : 1 + 41 * (bits.length + 2) ^ 3 + (1 + 42 * (bits.length + 2) ^ 3 * μOuter s') ≤
          1 + 42 * (bits.length + 2) ^ 3 * μOuter s := by
        have h2 : 2 ≤ bits.length + 2 := by omega
        have hcube_ge : 8 ≤ (bits.length + 2) ^ 3 := Nat.le_trans (by decide) (Nat.pow_le_pow_left h2 3)
        have hcube : 1 + 41 * (bits.length + 2) ^ 3 + 1 ≤ 42 * (bits.length + 2) ^ 3 := by omega
        have hμ_le : μOuter s' + 1 ≤ μOuter s := hμ_lt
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
      refine ⟨⟨hmb1_nil, ?_, hw1, hw2, hmb2, hidx2, hba1, hba2, StkEqOutside.refl _ _,
          ⟨s.var.curBool, s.var.curBool2, s.var.flagBit, s.var.flagEq, s.var.flagParity,
            s.var.firstBit, s.var.lastBit, ?_⟩⟩,
        by omega⟩
      · rw [hidx1] at hidx_eq ⊢
        simpa [List.length_replicate] using congrArg (fun n => List.replicate n true) hidx_eq
      · rw [hidx_eq, Nat.sub_self, List.range_zero, List.any_nil, List.all_nil, Bool.or_false,
          Bool.and_true]
  have hClears3 : Spec (.seq (clearB .idx1) (.seq (clearB .maskBits) (clearB .word)))
      (fun _ => True)
      (fun s s' =>
        bstk s' .idx1 = [] ∧ bstk s' .maskBits = [] ∧ bstk s' .word = [] ∧
        StkEqOutside {.inl .idx1, .inl .maskBits, .inl .word} s s' ∧
        ∃ cb, s'.var = { s.var with curBool := cb })
      (fun s => 6 + 2 * (bstk s .idx1).length + 2 * (bstk s .maskBits).length + 2 * (bstk s .word).length) := by
    have hc2 : Spec (.seq (clearB .maskBits) (clearB .word))
        (fun _ => True)
        (fun s s' =>
          bstk s' .maskBits = [] ∧ bstk s' .word = [] ∧
          StkEqOutside {.inl .maskBits, .inl .word} s s' ∧
          ∃ cb, s'.var = { s.var with curBool := cb })
        (fun s => 4 + 2 * (bstk s .maskBits).length + 2 * (bstk s .word).length) := by
      refine Spec.weaken
        (Spec.seq (clearB_spec .maskBits) (clearB_spec .word)
          (fun _ _ _ _ => trivial)
          (totalTime := fun s => 4 + 2 * (bstk s .maskBits).length + 2 * (bstk s .word).length)
          (fun s s₁ _ ⟨_, hother1, _⟩ => by
            have hw : bstk s₁ .word = bstk s .word := hother1.apply (by decide)
            rw [hw]; omega))
        (fun _ _ => trivial)
        (fun s s₂ _ ⟨s₁, ⟨hmb1, hother1, hvar1⟩, ⟨hw2, hother2, hvar2⟩⟩ => by
          refine ⟨(hother2.apply (by decide)).trans hmb1, hw2,
            (hother1.mono (by decide)).trans (hother2.mono (by decide)), ⟨none, ?_⟩⟩
          rw [hvar2, hvar1])
        (fun _ _ => le_rfl)
    refine Spec.weaken
      (Spec.seq (clearB_spec .idx1) hc2
        (fun _ _ _ _ => trivial)
        (totalTime := fun s => 6 + 2 * (bstk s .idx1).length + 2 * (bstk s .maskBits).length + 2 * (bstk s .word).length)
        (fun s s₁ _ ⟨_, hother1, _⟩ => by
          have hmb : bstk s₁ .maskBits = bstk s .maskBits := hother1.apply (by decide)
          have hw : bstk s₁ .word = bstk s .word := hother1.apply (by decide)
          rw [hmb, hw]; omega))
      (fun _ _ => trivial)
      (fun s s₂ _ ⟨s₁, ⟨hidx1, hother1, hvar1⟩, ⟨hmb2, hw2, hother2, cb, hvar2⟩⟩ => by
        refine ⟨(hother2.apply (by decide)).trans hidx1, hmb2, hw2,
          (hother1.mono (by decide)).trans (hother2.mono (by decide)), ⟨cb, ?_⟩⟩
        rw [hvar2, hvar1])
      (fun _ _ => le_rfl)
  let tailWithLoop (bits : List Bool) : SrcProg :=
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
          StkEqOutside {.inl .word, .inl .maskBits, .inl .maskBits1, .inl .maskBits2,
            .inl .idx1, .inl .idx2, .inl .w1, .inl .w2, .inl .boolAux1, .inl .boolAux2} s s' ∧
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
        (fun s => 7 + 4 * bits.length + 2 * (bstk s .word).length + 42 * (bits.length + 2) ^ 3 * μOuter s) := by
    refine Spec.weaken
      (Spec.seq (hOuterLoop bits) hClears3
        (fun _ _ _ _ => trivial)
        (totalTime := fun s => 7 + 4 * bits.length + 2 * (bstk s .word).length + 42 * (bits.length + 2) ^ 3 * μOuter s)
        (fun s s₁ ⟨hmb, _⟩ ⟨_, hidx1, _, _, _, _, _, _, hother1, _⟩ => by
          have hmb_eq : bstk s₁ .maskBits = bits := (hother1.apply (by decide)).trans hmb
          have hw_eq : bstk s₁ .word = bstk s .word := hother1.apply (by decide)
          have hidx_len : (bstk s₁ .idx1).length = bits.length := by rw [hidx1, List.length_replicate]
          rw [hidx_len, hmb_eq, hw_eq]
          omega))
      (fun _ hs => hs)
      (fun s s₂ _ ⟨s₁, ⟨hmb1_1, _, hw1_1, hw2_1, hmb2_1, hidx2_1, hba1_1, hba2_1, hother1,
          cb1, cb2_1, fbit1, feq1, fp1, fb1, lb1, hvar1⟩,
          ⟨hidx1_2, hmb_2, hw_2, hother2, cb2, hvar2⟩⟩ => by
        refine ⟨hw_2, hmb_2, (hother2.apply (by decide)).trans hmb1_1,
          (hother2.apply (by decide)).trans hmb2_1, hidx1_2,
          (hother2.apply (by decide)).trans hidx2_1,
          (hother2.apply (by decide)).trans hw1_1,
          (hother2.apply (by decide)).trans hw2_1,
          (hother2.apply (by decide)).trans hba1_1,
          (hother2.apply (by decide)).trans hba2_1,
          (hother1.mono (by decide)).trans (hother2.mono (by decide)),
          ⟨cb2, cb2_1, fbit1, feq1, fp1, fb1, lb1, ?_⟩⟩
        rw [hvar2, hvar1])
      (fun _ _ => le_rfl)
  have hFinalFor (bits : List Bool) :
      Spec (checkCliqueProg revWords targetRed)
        (fun s => bstk s .maskBits = bits ∧
          bstk s .maskBits1 = [] ∧ bstk s .maskBits2 = [] ∧
          bstk s .idx1 = [] ∧ bstk s .idx2 = [] ∧
          bstk s .w1 = [] ∧ bstk s .w2 = [] ∧
          bstk s .boolAux1 = [] ∧ bstk s .boolAux2 = [])
        (fun s s' =>
          (s'.var.flagFound && s'.var.flagOk) =
            checkCliqueBitsRawPos revWords targetRed (bstk s .word) (bstk s .maskBits) ∧
          bstk s' .word = [] ∧ bstk s' .maskBits = [] ∧
          bstk s' .maskBits1 = [] ∧ bstk s' .maskBits2 = [] ∧
          bstk s' .idx1 = [] ∧ bstk s' .idx2 = [] ∧
          bstk s' .w1 = [] ∧ bstk s' .w2 = [] ∧
          bstk s' .boolAux1 = [] ∧ bstk s' .boolAux2 = [] ∧
          StkEqOutside {.inl .word, .inl .maskBits, .inl .maskBits1, .inl .maskBits2,
            .inl .idx1, .inl .idx2, .inl .w1, .inl .w2, .inl .boolAux1, .inl .boolAux2} s s' ∧
          ∃ cb cb2 fbit feq fp ff fo fb lb, s'.var =
            { s.var with
              curBool := cb, curBool2 := cb2, flagBit := fbit, flagEq := feq,
              flagParity := fp, flagFound := ff, flagOk := fo, firstBit := fb, lastBit := lb })
        (fun s => 44 * ((bstk s .maskBits).length + 2) ^ 4 + 2 * (bstk s .word).length) := by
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
          StkEqOutside {.inl .word, .inl .maskBits, .inl .maskBits1, .inl .maskBits2,
            .inl .idx1, .inl .idx2, .inl .w1, .inl .w2, .inl .boolAux1, .inl .boolAux2} s s' ∧
          ∃ cb cb2 fbit feq fp fb lb, s'.var =
            { s.var with
              curBool := cb, curBool2 := cb2, flagBit := fbit, flagEq := feq,
              flagParity := fp, firstBit := fb, lastBit := lb,
              flagFound := s.var.flagFound || (List.range bits.length).any (fun t => pred1F bits (bstk s .word) t),
              flagOk := s.var.flagOk && (List.range bits.length).all (fun t => pred1O bits t) })
        (fun s => 8 + 4 * bits.length + 2 * (bstk s .word).length + 42 * (bits.length + 2) ^ 3 * (bits.length + 1)) := by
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
          (totalTime := fun s => 8 + 4 * bits.length + 2 * (bstk s .word).length +
            42 * (bits.length + 2) ^ 3 * (bits.length + 1))
          (fun s s₁ ⟨_, hmb1, _, _, _, _, _, _, _⟩ hs₁ => by
            subst hs₁
            have hμ : μOuter ((peekB .maskBits1 fun r x => { r with curBool := x }).eval s) ≤ bits.length + 1 := by
              have hmb1' : bstk ((peekB .maskBits1 fun r x => { r with curBool := x }).eval s) .maskBits1 = bits := hmb1
              have hcb' : ((peekB .maskBits1 fun r x => { r with curBool := x }).eval s).var.curBool = bits.head? := by
                change (bstk s .maskBits1).head? = bits.head?; rw [hmb1]
              dsimp only [μOuter]
              rw [hmb1', hcb']
              cases bits <;> simp
            have hmul : 42 * (bits.length + 2) ^ 3 *
                  μOuter ((peekB .maskBits1 fun r x => { r with curBool := x }).eval s) ≤
                42 * (bits.length + 2) ^ 3 * (bits.length + 1) :=
              Nat.mul_le_mul_left _ hμ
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
            change (bstk s .idx1).length = 0; rw [hidx1]; rfl
          refine ⟨hw', hmb', hmb1', hmb2', hidx1', hidx2', hw1', hw2', hba1', hba2',
            (StkEqOutside.act_peek _ _ _ _).trans hother, ⟨cb, cb2, fbit, feq, fp, fb, lb, ?_⟩⟩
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
          StkEqOutside {.inl .word, .inl .maskBits, .inl .maskBits1, .inl .maskBits2,
            .inl .idx1, .inl .idx2, .inl .w1, .inl .w2, .inl .boolAux1, .inl .boolAux2} s s' ∧
          ∃ cb cb2 fbit feq fp fb lb, s'.var =
            { s.var with
              curBool := cb, curBool2 := cb2, flagBit := fbit, flagEq := feq,
              flagParity := fp, firstBit := fb, lastBit := lb,
              flagFound := (List.range bits.length).any (fun t => pred1F bits (bstk s .word) t),
              flagOk := (List.range bits.length).all (fun t => pred1O bits t) })
        (fun s => 9 + 4 * bits.length + 2 * (bstk s .word).length + 42 * (bits.length + 2) ^ 3 * (bits.length + 1)) := by
      have hLoadInit : Spec (.act (.load fun r : SrcReg => { r with flagFound := false, flagOk := true }))
          (fun s => bstk s .maskBits = bits ∧ bstk s .maskBits1 = bits ∧
            bstk s .idx1 = [] ∧ bstk s .w1 = [] ∧ bstk s .w2 = [] ∧
            bstk s .maskBits2 = [] ∧ bstk s .idx2 = [] ∧
            bstk s .boolAux1 = [] ∧ bstk s .boolAux2 = [])
          (fun s s' => s' = (Act.load fun r : SrcReg => { r with flagFound := false, flagOk := true }).eval s)
          (fun _ => 1) :=
        Spec.weaken (Spec.act _) (fun _ _ => trivial) (fun _ _ _ h => h) (fun _ _ => le_rfl)
      refine Spec.weaken
        (Spec.seq hLoadInit hPeekTail
          (fun _ _ hs hs₁ => by subst hs₁; exact hs)
          (totalTime := fun s => 9 + 4 * bits.length + 2 * (bstk s .word).length +
            42 * (bits.length + 2) ^ 3 * (bits.length + 1))
          (fun _ _ _ hs₁ => by subst hs₁; dsimp [bstk, Act.eval]; omega))
        (fun _ hs => hs)
        (fun s s₂ _ ⟨s₁, hs₁, ⟨hw', hmb', hmb1', hmb2', hidx1', hidx2', hw1', hw2', hba1', hba2', hother,
            cb, cb2, fbit, feq, fp, fb, lb, hvar⟩⟩ => by
          subst hs₁
          refine ⟨hw', hmb', hmb1', hmb2', hidx1', hidx2', hw1', hw2', hba1', hba2',
            (StkEqOutside.act_load _ _ _).trans hother, ⟨cb, cb2, fbit, feq, fp, fb, lb, ?_⟩⟩
          rw [hvar]; simp [Act.eval, bstk])
        (fun _ _ => le_rfl)
    have hCopy : Spec (copyB .maskBits .maskBits1 .boolAux1)
        (fun s => bstk s .maskBits = bits ∧
          bstk s .maskBits1 = [] ∧ bstk s .maskBits2 = [] ∧
          bstk s .idx1 = [] ∧ bstk s .idx2 = [] ∧
          bstk s .w1 = [] ∧ bstk s .w2 = [] ∧
          bstk s .boolAux1 = [] ∧ bstk s .boolAux2 = [])
        (fun s s₁ =>
          bstk s₁ .maskBits = bits ∧
          bstk s₁ .maskBits1 = bits ∧
          bstk s₁ .boolAux1 = [] ∧
          StkEqOutside {.inl .maskBits, .inl .maskBits1, .inl .boolAux1} s s₁ ∧
          s₁.var = { s.var with curBool := none })
        (fun s => 4 + 6 * (bstk s .maskBits).length) :=
      Spec.weaken (copyB_spec .maskBits .maskBits1 .boolAux1 (by decide) (by decide) (by decide))
        (fun _ hs => hs.2.2.2.2.2.2.2.1)
        (fun _ _ ⟨hmb, hmb1, _⟩ ⟨hmb₁, hmb1₁, hba1₁, hother, hvar⟩ => by
          refine ⟨hmb₁.trans hmb, ?_, hba1₁, hother, hvar⟩
          rw [hmb1₁, hmb, hmb1, List.append_nil])
        (fun _ _ => le_rfl)
    refine Spec.weaken
      (Spec.seq hCopy hLoadTail
        (fun s s₁ ⟨hmb, hmb1, hmb2, hidx1, hidx2, hw1, hw2, _, hba2⟩
            ⟨hmb₁, hmb1₁, hba1₁, hother1, _⟩ =>
          ⟨hmb₁, hmb1₁,
            (hother1.apply (by decide)).trans hidx1,
            (hother1.apply (by decide)).trans hw1,
            (hother1.apply (by decide)).trans hw2,
            (hother1.apply (by decide)).trans hmb2,
            (hother1.apply (by decide)).trans hidx2,
            hba1₁,
            (hother1.apply (by decide)).trans hba2⟩)
        (totalTime := fun s => 44 * ((bstk s .maskBits).length + 2) ^ 4 + 2 * (bstk s .word).length)
        (fun s s₁ ⟨hmb, _⟩ ⟨_, _, _, hother1, _⟩ => by
          have hw_eq : bstk s₁ .word = bstk s .word := hother1.apply (by decide)
          rw [hw_eq, hmb]
          have hsq : 4 ≤ (bits.length + 2) ^ 2 :=
            Nat.le_trans (by decide) (Nat.pow_le_pow_left (by omega : 2 ≤ bits.length + 2) 2)
          have hlin2 : bits.length + 2 ≤ (bits.length + 2) ^ 2 :=
            Nat.le_self_pow (by decide) (bits.length + 2)
          have hsub : (bits.length + 2) ^ 3 * (bits.length + 1) ≤ (bits.length + 2) ^ 4 :=
            calc (bits.length + 2) ^ 3 * (bits.length + 1)
                ≤ (bits.length + 2) ^ 3 * (bits.length + 2) := Nat.mul_le_mul_left _ (by omega)
              _ = (bits.length + 2) ^ 4 := by ring
          have h42 : 42 * (bits.length + 2) ^ 3 * (bits.length + 1) ≤ 42 * (bits.length + 2) ^ 4 := by
            nlinarith [hsub]
          have h10 : 13 + 10 * bits.length ≤ 2 * (bits.length + 2) ^ 4 := by
            have h8 : 13 + 10 * bits.length ≤ 8 * (bits.length + 2) ^ 2 := by
              nlinarith [Nat.zero_le bits.length]
            have h4 : (bits.length + 2) ^ 4 = (bits.length + 2) ^ 2 * (bits.length + 2) ^ 2 := by ring
            nlinarith [Nat.zero_le bits.length]
          omega))
      (fun _ hs => hs)
      (fun s s₂ ⟨hmb, _⟩ ⟨s₁, ⟨_, _, _, hother1, hvar1⟩,
          ⟨hw', hmb', hmb1', hmb2', hidx1', hidx2', hw1', hw2', hba1', hba2', hother2,
            cb, cb2, fbit, feq, fp, fb, lb, hvar2⟩⟩ => by
        have hword_eq : bstk s₁ .word = bstk s .word := hother1.apply (by decide)
        refine ⟨?_, hw', hmb', hmb1', hmb2', hidx1', hidx2', hw1', hw2', hba1', hba2',
          (hother1.mono (by decide)).trans hother2,
          ⟨cb, cb2, fbit, feq, fp,
            (List.range bits.length).any (fun t => pred1F bits (bstk s .word) t),
            (List.range bits.length).all (fun t => pred1O bits t),
            fb, lb, ?_⟩⟩
        · rw [hvar2, hmb, hword_eq]
          dsimp only
          cases hbits : bits with
          | nil => simp [checkCliqueBitsRawPos]
          | cons b bs =>
            simp [checkCliqueBitsRawPos, pred1F, pred1O, pred2, decodeW, list_beq_eq_decide]
            convert rfl; rfl
        · rw [hvar2, hvar1, hword_eq])
      (fun _ _ => le_rfl)
  exact ⟨fun m emb next hcomp s hs =>
    (hFinalFor (bstk s .maskBits)).run m emb next hcomp s ⟨rfl, hs⟩⟩

noncomputable def checkCliqueFromCtrProg_spec (revWords targetRed : Bool) :
    Spec (checkCliqueFromCtrProg revWords targetRed)
      (fun s =>
        (∃ m, bstk s .maskCtr = List.replicate m true) ∧
        bstk s .maskBits = [] ∧ bstk s .maskBits1 = [] ∧ bstk s .maskBits2 = [] ∧
        bstk s .idx1 = [] ∧ bstk s .idx2 = [] ∧ bstk s .w1 = [] ∧ bstk s .w2 = [] ∧
        bstk s .boolAux1 = [] ∧ bstk s .boolAux2 = [])
      (fun s s' =>
        (s'.var.flagFound && s'.var.flagOk) =
          checkCliqueBitsRawPos revWords targetRed (bstk s .word) (toBitsLSB (bstk s .maskCtr).length) ∧
        bstk s' .word = [] ∧ bstk s' .maskCtr = [] ∧
        bstk s' .maskBits = [] ∧ bstk s' .maskBits1 = [] ∧ bstk s' .maskBits2 = [] ∧
        bstk s' .idx1 = [] ∧ bstk s' .idx2 = [] ∧ bstk s' .w1 = [] ∧ bstk s' .w2 = [] ∧
        bstk s' .boolAux1 = [] ∧ bstk s' .boolAux2 = [] ∧
        StkEqOutside {.inl .word, .inl .maskCtr, .inl .maskBits, .inl .maskBits1, .inl .maskBits2,
          .inl .idx1, .inl .idx2, .inl .w1, .inl .w2, .inl .boolAux1, .inl .boolAux2} s s' ∧
        ∃ cb cb2 fbit feq fp ff fo fb lb, s'.var =
          { s.var with
            curBool := cb, curBool2 := cb2, flagBit := fbit, flagEq := feq,
            flagParity := fp, flagFound := ff, flagOk := fo, firstBit := fb, lastBit := lb })
      (fun s => 46 * ((bstk s .maskCtr).length + 2) ^ 4 + 2 * (bstk s .word).length) := by
  have hMoveClique :
      Spec (.seq (moveRevB .boolAux1 .maskBits) (checkCliqueProg revWords targetRed))
        (fun s =>
          bstk s .maskBits = [] ∧ bstk s .maskBits1 = [] ∧ bstk s .maskBits2 = [] ∧
          bstk s .idx1 = [] ∧ bstk s .idx2 = [] ∧ bstk s .w1 = [] ∧ bstk s .w2 = [] ∧
          bstk s .boolAux2 = [])
        (fun s s' =>
          (s'.var.flagFound && s'.var.flagOk) =
            checkCliqueBitsRawPos revWords targetRed (bstk s .word) (bstk s .boolAux1).reverse ∧
          bstk s' .word = [] ∧ bstk s' .maskBits = [] ∧
          bstk s' .maskBits1 = [] ∧ bstk s' .maskBits2 = [] ∧
          bstk s' .idx1 = [] ∧ bstk s' .idx2 = [] ∧
          bstk s' .w1 = [] ∧ bstk s' .w2 = [] ∧
          bstk s' .boolAux1 = [] ∧ bstk s' .boolAux2 = [] ∧
          StkEqOutside {.inl .word, .inl .maskBits, .inl .maskBits1, .inl .maskBits2,
            .inl .idx1, .inl .idx2, .inl .w1, .inl .w2, .inl .boolAux1, .inl .boolAux2} s s' ∧
          ∃ cb cb2 fbit feq fp ff fo fb lb, s'.var =
            { s.var with
              curBool := cb, curBool2 := cb2, flagBit := fbit, flagEq := feq,
              flagParity := fp, flagFound := ff, flagOk := fo, firstBit := fb, lastBit := lb })
        (fun s => 2 + 3 * (bstk s .boolAux1).length +
          (44 * ((bstk s .boolAux1).length + 2) ^ 4 + 2 * (bstk s .word).length)) := by
    have hm : Spec (moveRevB .boolAux1 .maskBits)
        (fun s =>
          bstk s .maskBits = [] ∧ bstk s .maskBits1 = [] ∧ bstk s .maskBits2 = [] ∧
          bstk s .idx1 = [] ∧ bstk s .idx2 = [] ∧ bstk s .w1 = [] ∧ bstk s .w2 = [] ∧
          bstk s .boolAux2 = [])
        (fun s s₁ =>
          (bstk s .maskBits = [] ∧ bstk s .maskBits1 = [] ∧ bstk s .maskBits2 = [] ∧
            bstk s .idx1 = [] ∧ bstk s .idx2 = [] ∧ bstk s .w1 = [] ∧ bstk s .w2 = [] ∧
            bstk s .boolAux2 = []) ∧
          bstk s₁ .boolAux1 = [] ∧
          bstk s₁ .maskBits = (bstk s .boolAux1).reverse ++ bstk s .maskBits ∧
          StkEqOutside {.inl .boolAux1, .inl .maskBits} s s₁ ∧
          s₁.var = { s.var with curBool := none })
        (fun s => 2 + 3 * (bstk s .boolAux1).length) :=
      Spec.weaken (moveRevB_spec .boolAux1 .maskBits (by decide))
        (fun _ _ => trivial) (fun _ _ hs hpost => ⟨hs, hpost⟩) (fun _ _ => le_rfl)
    refine Spec.weaken
      (Spec.seq hm (checkCliqueProg_spec revWords targetRed)
        (fun s s₁ _ ⟨⟨_, hmb1, hmb2, hi1, hi2, hw1, hw2, hba2⟩, hba1₁, _, hother1, _⟩ =>
          ⟨(hother1.apply (by decide)).trans hmb1,
            (hother1.apply (by decide)).trans hmb2,
            (hother1.apply (by decide)).trans hi1,
            (hother1.apply (by decide)).trans hi2,
            (hother1.apply (by decide)).trans hw1,
            (hother1.apply (by decide)).trans hw2,
            hba1₁,
            (hother1.apply (by decide)).trans hba2⟩)
        (totalTime := fun s => 2 + 3 * (bstk s .boolAux1).length +
          (44 * ((bstk s .boolAux1).length + 2) ^ 4 + 2 * (bstk s .word).length))
        (fun s s₁ _ ⟨⟨hmb, _⟩, _, hmb₁, hother1, _⟩ => by
          have hmb_len : (bstk s₁ .maskBits).length = (bstk s .boolAux1).length := by
            rw [hmb₁, hmb, List.append_nil, List.length_reverse]
          have hw_eq : bstk s₁ .word = bstk s .word := hother1.apply (by decide)
          rw [hmb_len, hw_eq]))
      (fun _ hs => hs)
      (fun s s₂ _ ⟨s₁, ⟨⟨hmb, _⟩, _, hmb₁, hother1, hvar1⟩,
          ⟨hchk, hw', hmb', hmb1', hmb2', hi1', hi2', hw1', hw2', hba1', hba2', hother2,
            cb, cb2, fbit, feq, fp, ff, fo, fb, lb, hvar2⟩⟩ => by
        have hw_eq : bstk s₁ .word = bstk s .word := hother1.apply (by decide)
        have hmb₁' : bstk s₁ .maskBits = (bstk s .boolAux1).reverse := by
          rw [hmb₁, hmb, List.append_nil]
        refine ⟨?_, hw', hmb', hmb1', hmb2', hi1', hi2', hw1', hw2', hba1', hba2',
          (hother1.mono (by decide)).trans hother2,
          ⟨cb, cb2, fbit, feq, fp, ff, fo, fb, lb, ?_⟩⟩
        · rw [hchk, hw_eq, hmb₁']
        · rw [hvar2, hvar1])
      (fun _ _ => le_rfl)
  let ctrPre : SrcState → Prop := fun s =>
    (∃ m, bstk s .maskCtr = List.replicate m true) ∧
    bstk s .maskBits = [] ∧ bstk s .maskBits1 = [] ∧ bstk s .maskBits2 = [] ∧
    bstk s .idx1 = [] ∧ bstk s .idx2 = [] ∧ bstk s .w1 = [] ∧ bstk s .w2 = [] ∧
    bstk s .boolAux1 = [] ∧ bstk s .boolAux2 = []
  have hu : Spec (unaryToBinaryProg .maskCtr .boolAux1 .boolAux2)
      ctrPre
      (fun s s₁ =>
        ctrPre s ∧
        bstk s₁ .maskCtr = [] ∧ bstk s₁ .boolAux2 = [] ∧
        bstk s₁ .boolAux1 = (toBitsLSB (bstk s .maskCtr).length).reverse ∧
        StkEqOutside {.inl .maskCtr, .inl .boolAux1, .inl .boolAux2} s s₁ ∧
        ∃ p, s₁.var = { s.var with curBool := none, flagParity := p })
      (fun s => 8 * ((bstk s .maskCtr).length + 1) ^ 2) :=
    Spec.weaken (unaryToBinary_spec .maskCtr .boolAux1 .boolAux2 (by decide) (by decide) (by decide))
      (fun _ hs => ⟨hs.1, hs.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2⟩)
      (fun _ _ hs hpost => ⟨hs, hpost⟩) (fun _ _ => le_rfl)
  refine Spec.weaken
    (Spec.seq hu hMoveClique
      (fun s s₁ _ ⟨⟨_, hmb, hmb1, hmb2, hi1, hi2, hw1, hw2, _, _⟩, _, hba2₁, _, hother1, _⟩ =>
        ⟨(hother1.apply (by decide)).trans hmb,
          (hother1.apply (by decide)).trans hmb1,
          (hother1.apply (by decide)).trans hmb2,
          (hother1.apply (by decide)).trans hi1,
          (hother1.apply (by decide)).trans hi2,
          (hother1.apply (by decide)).trans hw1,
          (hother1.apply (by decide)).trans hw2,
          hba2₁⟩)
      (totalTime := fun s => 46 * ((bstk s .maskCtr).length + 2) ^ 4 + 2 * (bstk s .word).length)
      (fun s s₁ _ ⟨_, _, _, hba1₁, hother1, _⟩ => by
        have hba1_len : (bstk s₁ .boolAux1).length ≤ (bstk s .maskCtr).length := by
          rw [hba1₁, List.length_reverse]
          exact toBitsLSB_length_le _
        have hw_eq : bstk s₁ .word = bstk s .word := hother1.apply (by decide)
        have hpow4 : ((bstk s₁ .boolAux1).length + 2) ^ 4 ≤ ((bstk s .maskCtr).length + 2) ^ 4 :=
          Nat.pow_le_pow_left (by omega) 4
        have hpoly : 8 * ((bstk s .maskCtr).length + 1) ^ 2 + (2 + 3 * (bstk s .maskCtr).length) ≤
            2 * ((bstk s .maskCtr).length + 2) ^ 4 := by
          nlinarith [Nat.zero_le (bstk s .maskCtr).length]
        rw [hw_eq]
        nlinarith))
    (fun _ hs => hs)
    (fun s s₂ _ ⟨s₁, ⟨_, hmc₁, _, hba1₁, hother1, p, hvar1⟩,
        ⟨hchk, hw', hmb', hmb1', hmb2', hi1', hi2', hw1', hw2', hba1', hba2', hother2,
          cb, cb2, fbit, feq, fp, ff, fo, fb, lb, hvar2⟩⟩ => by
      have hw_eq : bstk s₁ .word = bstk s .word := hother1.apply (by decide)
      have hba1₁' : (bstk s₁ .boolAux1).reverse = toBitsLSB (bstk s .maskCtr).length := by
        rw [hba1₁, List.reverse_reverse]
      refine ⟨?_, hw', (hother2.apply (by decide)).trans hmc₁, hmb', hmb1', hmb2', hi1', hi2', hw1', hw2', hba1', hba2',
        (hother1.mono (by decide)).trans (hother2.mono (by decide)),
        ⟨cb, cb2, fbit, feq, fp, ff, fo, fb, lb, ?_⟩⟩
      · rw [hchk, hw_eq, hba1₁']
      · rw [hvar2, hvar1])
    (fun _ _ => le_rfl)

private theorem step_parseTestBody_eval (dst : SrcBoolStk) (s : SrcState) (x : A4) (xs : List A4)
    (hx : astk s .segWork = x :: xs) :
    (Act.seq (popA .segWork fun r x => { r with curA4 := x })
      (.seq (pushB dst fun r => r.curA4 == some (.test true))
        (peekA .segWork fun r x => { r with curA4 := x }))).eval s =
      ⟨{ s.var with curA4 := xs.head? },
        Function.update
          (Function.update s.stk (.inr .segWork) xs)
          (.inl dst) ((x == .test true) :: bstk s dst)⟩ := by
  dsimp only [astk] at hx
  dsimp only [Act.eval, popA, pushB, peekA, astk, bstk]
  rw [hx]
  have hne : (Sum.inr .segWork : SrcStkId) ≠ .inl dst := by simp
  rw [Function.update_of_ne hne]
  rfl

private def parseTestProg_spec (dst : SrcBoolStk) :
    Spec (parseTestProg dst)
      (fun s => s.var.curA4 = (astk s .segWork).head?)
      (fun s s' =>
        parseTestRevAux4 (bstk s' dst) (astk s' .segWork) =
          parseTestRevAux4 (bstk s dst) (astk s .segWork) ∧
        (astk s' .segWork).head? ≠ some (.test false) ∧
        (astk s' .segWork).head? ≠ some (.test true) ∧
        (bstk s' dst).length + (astk s' .segWork).length =
          (bstk s dst).length + (astk s .segWork).length ∧
        s'.var.curA4 = (astk s' .segWork).head? ∧
        StkEqOutside {.inr .segWork, .inl dst} s s' ∧
        s'.var = { s.var with curA4 := s'.var.curA4 })
      (fun s => 1 + 2 * (astk s .segWork).length) := by
  let cond : SrcReg → Bool := fun r => r.curA4 == some (.test false) || r.curA4 == some (.test true)
  let bodyAct : SrcAct :=
    .seq (popA .segWork fun r x => { r with curA4 := x })
      (.seq (pushB dst fun r => r.curA4 == some (.test true))
        (peekA .segWork fun r x => { r with curA4 := x }))
  let inv : SrcState → Prop := fun s => s.var.curA4 = (astk s .segWork).head?
  let μ : SrcState → ℕ := fun s => (astk s .segWork).length
  let post : SrcState → SrcState → Prop := fun s s' =>
    parseTestRevAux4 (bstk s' dst) (astk s' .segWork) =
      parseTestRevAux4 (bstk s dst) (astk s .segWork) ∧
    (astk s' .segWork).head? ≠ some (.test false) ∧
    (astk s' .segWork).head? ≠ some (.test true) ∧
    (bstk s' dst).length + (astk s' .segWork).length =
      (bstk s dst).length + (astk s .segWork).length ∧
    s'.var.curA4 = (astk s' .segWork).head? ∧
    StkEqOutside {.inr .segWork, .inl dst} s s' ∧
    s'.var = { s.var with curA4 := s'.var.curA4 }
  refine computableWhile inv μ (fun s s' => s' = bodyAct.eval s) post
    (fun _ => 1) (fun s => 1 + 2 * μ s)
    (Spec.weaken (Spec.act bodyAct) (fun _ _ => trivial) (fun _ _ _ h => h) (fun _ _ => le_rfl))
    ?_ ?_
  · intro s s' hinv hc heq
    subst heq
    cases hseg : astk s .segWork with
    | nil =>
      dsimp only [inv] at hinv
      rw [hseg] at hinv; simp [cond, hinv] at hc
    | cons x xs =>
      have hinv_eq : s.var.curA4 = some x := by simpa [inv, hseg] using hinv
      have hxb : x = .test false ∨ x = .test true := by
        cases x with
        | test b => cases b <;> simp
        | sep => simp [cond, hinv_eq] at hc
        | tag => simp [cond, hinv_eq] at hc
      have heval := step_parseTestBody_eval dst s x xs hseg
      have hseg' : astk (bodyAct.eval s) .segWork = xs := by
        dsimp [bodyAct]; rw [heval]; dsimp [astk]
        rw [Function.update_of_ne (by simp : (Sum.inr .segWork : SrcStkId) ≠ .inl dst), Function.update_self]
      have hdst' : bstk (bodyAct.eval s) dst = (x == .test true) :: bstk s dst := by
        dsimp [bodyAct]; rw [heval]; dsimp [bstk]; rw [Function.update_self]
      have hinv' : inv (bodyAct.eval s) := by
        dsimp [inv, astk]; rw [heval]; dsimp only
        rw [Function.update_of_ne (by simp : (Sum.inr .segWork : SrcStkId) ≠ .inl dst), Function.update_self]
      have hμ : μ (bodyAct.eval s) < μ s := by
        dsimp [μ]; rw [hseg', hseg]; simp
      have hstep_out : StkEqOutside {.inr .segWork, .inl dst} s (bodyAct.eval s) := by
        intro j hj
        dsimp [bodyAct]; rw [heval]
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        dsimp only
        rw [Function.update_of_ne hj.2, Function.update_of_ne hj.1]
      have hpost : ∀ s'', post (bodyAct.eval s) s'' → post s s'' := by
        intro s'' ⟨hp'', h0'', h1'', hlen'', hcur'', hother'', hvar''⟩
        refine ⟨?_, h0'', h1'', ?_, hcur'', hstep_out.trans hother'', ?_⟩
        · rw [hp'', hdst', hseg', hseg]
          rcases hxb with rfl | rfl <;> rfl
        · rw [hlen'', hdst', hseg', hseg]; simp; omega
        · rw [hvar'']; dsimp [bodyAct]; rw [heval]
      have htime : 1 + 1 + (1 + 2 * μ (bodyAct.eval s)) ≤ 1 + 2 * μ s := by
        dsimp [μ]; rw [hseg', hseg]; simp; omega
      exact ⟨hinv', hμ, hpost, htime⟩
  · intro s hinv hnc
    have h0 : (astk s .segWork).head? ≠ some (.test false) := by
      intro h; rw [← hinv] at h; simp [cond, h] at hnc
    have h1 : (astk s .segWork).head? ≠ some (.test true) := by
      intro h; rw [← hinv] at h; simp [cond, h] at hnc
    exact ⟨⟨rfl, h0, h1, rfl, hinv, StkEqOutside.refl _ _, by cases s.var; rfl⟩, by omega⟩

private theorem step_countTagBody_eval (s : SrcState) (x : A4) (xs : List A4)
    (hx : astk s .segWork = x :: xs) :
    (Act.seq (popA .segWork fun r _ => r)
      (.seq (pushB .maskCtr fun _ => true)
        (peekA .segWork fun r y => { r with curA4 := y }))).eval s =
      ⟨{ s.var with curA4 := xs.head? },
        Function.update
          (Function.update s.stk (.inr .segWork) xs)
          (.inl .maskCtr) (true :: bstk s .maskCtr)⟩ := by
  dsimp only [astk] at hx
  dsimp only [Act.eval, popA, pushB, peekA, astk, bstk]
  rw [hx]
  have hne : (Sum.inr .segWork : SrcStkId) ≠ .inl .maskCtr := by decide
  rw [Function.update_of_ne hne]
  rfl

private def countTagProg_spec :
    Spec countTagProg
      (fun s => s.var.curA4 = (astk s .segWork).head? ∧
        ∃ k, bstk s .maskCtr = List.replicate k true)
      (fun s s' =>
        splitLeadingTag4' (bstk s' .maskCtr).length (astk s' .segWork) =
          splitLeadingTag4' (bstk s .maskCtr).length (astk s .segWork) ∧
        (astk s' .segWork).head? ≠ some .tag ∧
        (∃ k', bstk s' .maskCtr = List.replicate k' true) ∧
        (bstk s' .maskCtr).length + (astk s' .segWork).length =
          (bstk s .maskCtr).length + (astk s .segWork).length ∧
        s'.var.curA4 = (astk s' .segWork).head? ∧
        StkEqOutside {.inr .segWork, .inl .maskCtr} s s' ∧
        s'.var = { s.var with curA4 := s'.var.curA4 })
      (fun s => 1 + 2 * (astk s .segWork).length) := by
  let cond : SrcReg → Bool := fun r => r.curA4 == some .tag
  let bodyAct : SrcAct :=
    .seq (popA .segWork fun r _ => r)
      (.seq (pushB .maskCtr fun _ => true)
        (peekA .segWork fun r x => { r with curA4 := x }))
  let inv : SrcState → Prop := fun s =>
    s.var.curA4 = (astk s .segWork).head? ∧ ∃ k, bstk s .maskCtr = List.replicate k true
  let μ : SrcState → ℕ := fun s => (astk s .segWork).length
  let post : SrcState → SrcState → Prop := fun s s' =>
    splitLeadingTag4' (bstk s' .maskCtr).length (astk s' .segWork) =
      splitLeadingTag4' (bstk s .maskCtr).length (astk s .segWork) ∧
    (astk s' .segWork).head? ≠ some .tag ∧
    (∃ k', bstk s' .maskCtr = List.replicate k' true) ∧
    (bstk s' .maskCtr).length + (astk s' .segWork).length =
      (bstk s .maskCtr).length + (astk s .segWork).length ∧
    s'.var.curA4 = (astk s' .segWork).head? ∧
    StkEqOutside {.inr .segWork, .inl .maskCtr} s s' ∧
    s'.var = { s.var with curA4 := s'.var.curA4 }
  refine computableWhile inv μ (fun s s' => s' = bodyAct.eval s) post
    (fun _ => 1) (fun s => 1 + 2 * μ s)
    (Spec.weaken (Spec.act bodyAct) (fun _ _ => trivial) (fun _ _ _ h => h) (fun _ _ => le_rfl))
    ?_ ?_
  · intro s s' ⟨hcur, k, hk⟩ hc heq
    subst heq
    cases hseg : astk s .segWork with
    | nil => rw [hseg] at hcur; rw [hcur] at hc; simp [cond] at hc
    | cons x xs =>
      have hxeq : x = .tag := by simp [cond, hcur, hseg] at hc; exact hc
      subst hxeq
      have heval := step_countTagBody_eval s .tag xs hseg
      have hseg' : astk (bodyAct.eval s) .segWork = xs := by
        dsimp [bodyAct]; rw [heval]; dsimp [astk]
        rw [Function.update_of_ne (by decide : (Sum.inr .segWork : SrcStkId) ≠ .inl .maskCtr), Function.update_self]
      have hmc' : bstk (bodyAct.eval s) .maskCtr = true :: bstk s .maskCtr := by
        dsimp [bodyAct]; rw [heval]; dsimp [bstk]; rw [Function.update_self]
      have hinv' : inv (bodyAct.eval s) := by
        refine ⟨?_, k + 1, ?_⟩
        · dsimp [inv, astk]; rw [heval]; dsimp only
          rw [Function.update_of_ne (by decide : (Sum.inr .segWork : SrcStkId) ≠ .inl .maskCtr), Function.update_self]
        · rw [hmc', hk, List.replicate_succ]
      have hμ : μ (bodyAct.eval s) < μ s := by dsimp [μ]; rw [hseg', hseg]; simp
      have hstep_out : StkEqOutside {.inr .segWork, .inl .maskCtr} s (bodyAct.eval s) := by
        intro j hj
        dsimp [bodyAct]; rw [heval]
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        dsimp only
        rw [Function.update_of_ne hj.2, Function.update_of_ne hj.1]
      have hpost : ∀ s'', post (bodyAct.eval s) s'' → post s s'' := by
        intro s'' ⟨hsp'', hne'', hk'', hlen'', hcur'', hother'', hvar''⟩
        refine ⟨?_, hne'', hk'', ?_, hcur'', hstep_out.trans hother'', ?_⟩
        · rw [hsp'', hmc', hseg', hseg]; simp [splitLeadingTag4', List.length_cons]
        · rw [hlen'', hmc', hseg', hseg]; simp; omega
        · rw [hvar'']; dsimp [bodyAct]; rw [heval]
      have htime : 1 + 1 + (1 + 2 * μ (bodyAct.eval s)) ≤ 1 + 2 * μ s := by
        dsimp [μ]; rw [hseg', hseg]; simp; omega
      exact ⟨hinv', hμ, hpost, htime⟩
  · intro s ⟨hcur, k, hk⟩ hnc
    have hne : (astk s .segWork).head? ≠ some .tag := by
      intro h; rw [← hcur] at h; simp [cond, h] at hnc
    exact ⟨⟨rfl, hne, ⟨k, hk⟩, rfl, hcur, StkEqOutside.refl _ _, by cases s.var; rfl⟩, by omega⟩

def taggedScratchPre (s : SrcState) : Prop :=
  bstk s .word = [] ∧ bstk s .maskCtr = [] ∧
  bstk s .maskBits = [] ∧ bstk s .maskBits1 = [] ∧
  bstk s .maskBits2 = [] ∧ bstk s .idx1 = [] ∧
  bstk s .idx2 = [] ∧ bstk s .w1 = [] ∧ bstk s .w2 = [] ∧
  bstk s .boolAux1 = [] ∧ bstk s .boolAux2 = []

def taggedScratchCleared (s' : SrcState) : Prop :=
  astk s' .segWork = [] ∧
  bstk s' .word = [] ∧ bstk s' .maskCtr = [] ∧
  bstk s' .maskBits = [] ∧ bstk s' .maskBits1 = [] ∧
  bstk s' .maskBits2 = [] ∧ bstk s' .idx1 = [] ∧
  bstk s' .idx2 = [] ∧ bstk s' .w1 = [] ∧ bstk s' .w2 = [] ∧
  bstk s' .boolAux1 = [] ∧ bstk s' .boolAux2 = []

noncomputable def checkTaggedI4Prog_spec :
    Spec checkTaggedI4Prog
      taggedScratchPre
      (fun s s' =>
        s'.var.flagI = checkTaggedI4 (astk s .segWork) ∧
        taggedScratchCleared s' ∧
        StkEqOutside {.inr .segWork, .inl .word, .inl .maskCtr, .inl .maskBits,
          .inl .maskBits1, .inl .maskBits2, .inl .idx1, .inl .idx2,
          .inl .w1, .inl .w2, .inl .boolAux1, .inl .boolAux2} s s' ∧
        ∃ cb cb2 ca4 fpar feq fbit ff fo fne fb lb, s'.var =
          { s.var with
            curBool := cb, curBool2 := cb2, curA4 := ca4, flagParity := fpar,
            flagEq := feq, flagBit := fbit, flagFound := ff, flagOk := fo,
            flagNonempty := fne, firstBit := fb, lastBit := lb,
            flagI := checkTaggedI4 (astk s .segWork) })
      (fun s => 1024 * ((astk s .segWork).length + 1) ^ 4) := by
  have hFor (x₀ : List A4) :
      Spec checkTaggedI4Prog
        (fun s => astk s .segWork = x₀ ∧ taggedScratchPre s)
        (fun s s' =>
          s'.var.flagI = checkTaggedI4 (astk s .segWork) ∧
          taggedScratchCleared s' ∧
          StkEqOutside {.inr .segWork, .inl .word, .inl .maskCtr, .inl .maskBits,
            .inl .maskBits1, .inl .maskBits2, .inl .idx1, .inl .idx2,
            .inl .w1, .inl .w2, .inl .boolAux1, .inl .boolAux2} s s' ∧
          ∃ cb cb2 ca4 fpar feq fbit ff fo fne fb lb, s'.var =
            { s.var with
              curBool := cb, curBool2 := cb2, curA4 := ca4, flagParity := fpar,
              flagEq := feq, flagBit := fbit, flagFound := ff, flagOk := fo,
              flagNonempty := fne, firstBit := fb, lastBit := lb,
              flagI := checkTaggedI4 (astk s .segWork) })
        (fun _ => 1024 * (x₀.length + 1) ^ 4) := by
    let N := x₀.length
    have hpow4 : (N + 2) ^ 4 ≤ 16 * (N + 1) ^ 4 := by
      have hle : N + 2 ≤ 2 * (N + 1) := by omega
      calc (N + 2) ^ 4 ≤ (2 * (N + 1)) ^ 4 := Nat.pow_le_pow_left hle 4
        _ = 16 * (N + 1) ^ 4 := by ring
    have hpow16 : 16 ≤ (N + 2) ^ 4 :=
      Nat.le_trans (by decide) (Nat.pow_le_pow_left (by omega : 2 ≤ N + 2) 4)
    have hpowLin : N + 2 ≤ (N + 2) ^ 4 := Nat.le_self_pow (by decide) (N + 2)
    have hpow8N : 8 * (N + 2) ≤ (N + 2) ^ 4 := by
      have h3 : 8 ≤ (N + 2) ^ 3 :=
        Nat.le_trans (by decide) (Nat.pow_le_pow_left (by omega : 2 ≤ N + 2) 3)
      calc 8 * (N + 2) ≤ (N + 2) ^ 3 * (N + 2) := Nat.mul_le_mul_right _ h3
        _ = (N + 2) ^ 4 := by ring
    let touchedAll : Finset SrcStkId :=
      {.inr .segWork, .inl .word, .inl .maskCtr, .inl .maskBits,
        .inl .maskBits1, .inl .maskBits2, .inl .idx1, .inl .idx2,
        .inl .w1, .inl .w2, .inl .boolAux1, .inl .boolAux2}
    let innerThen : SrcProg :=
      .seq (checkCliqueFromCtrProg true true)
        (.act (.load fun r => { r with flagI := r.flagFound && r.flagOk }))
    have hInnerThen :
        Spec innerThen
          (fun s => (∃ m, bstk s .maskCtr = List.replicate m true) ∧
            (bstk s .maskCtr).length ≤ N ∧ (bstk s .word).length ≤ N ∧
            astk s .segWork = [] ∧
            bstk s .maskBits = [] ∧ bstk s .maskBits1 = [] ∧
            bstk s .maskBits2 = [] ∧ bstk s .idx1 = [] ∧
            bstk s .idx2 = [] ∧ bstk s .w1 = [] ∧ bstk s .w2 = [] ∧
            bstk s .boolAux1 = [] ∧ bstk s .boolAux2 = [])
          (fun s s' =>
            s'.var.flagI = checkCliqueBitsPos true true (bstk s .word).reverse (toBitsLSB (bstk s .maskCtr).length) ∧
            taggedScratchCleared s' ∧
            StkEqOutside touchedAll s s' ∧
            ∃ cb cb2 fbit feq fp ff fo fb lb, s'.var =
              { s.var with
                curBool := cb, curBool2 := cb2, flagBit := fbit, flagEq := feq,
                flagParity := fp, flagFound := ff, flagOk := fo, firstBit := fb, lastBit := lb,
                flagI := checkCliqueBitsPos true true (bstk s .word).reverse (toBitsLSB (bstk s .maskCtr).length) })
          (fun _ => 47 * (N + 2) ^ 4) := by
      refine Spec.weaken
        (Spec.seq (checkCliqueFromCtrProg_spec true true)
          (Spec.act (.load fun r : SrcReg => { r with flagI := r.flagFound && r.flagOk }))
          (fun _ _ _ _ => trivial)
          (totalTime := fun s => 46 * ((bstk s .maskCtr).length + 2) ^ 4 + 2 * (bstk s .word).length + 1)
          (fun _ _ _ _ => by omega))
        (fun _ hs => ⟨hs.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1,
          hs.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.1,
          hs.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2⟩)
        (fun s s₂ ⟨_, _, _, hsw₀, _⟩ ⟨s₁, ⟨hchk, hw, hmc, hmb, hmb1, hmb2, hi1, hi2, hw1, hw2, hba1, hba2,
            hother, cb, cb2, fbit, feq, fp, ff, fo, fb, lb, hvar1⟩, hs₂⟩ => by
          subst hs₂
          have hfi : (s₁.var.flagFound && s₁.var.flagOk) =
              checkCliqueBitsPos true true (bstk s .word).reverse (toBitsLSB (bstk s .maskCtr).length) := by
            rw [hchk, checkCliqueBitsRawPos_eq_pos]; simp only [↓reduceIte]
          have hsw₁ : astk s₁ .segWork = [] := (hother.apply (by decide)).trans hsw₀
          refine ⟨hfi, ⟨hsw₁, hw, hmc, hmb, hmb1, hmb2, hi1, hi2, hw1, hw2, hba1, hba2⟩,
            (hother.mono (by decide)).trans (StkEqOutside.act_load _ _ _),
            ⟨cb, cb2, fbit, feq, fp, ff, fo, fb, lb, ?_⟩⟩
          change { s₁.var with flagI := s₁.var.flagFound && s₁.var.flagOk } = _
          rw [hfi, hvar1])
        (fun s ⟨_, hmle, hwle, _⟩ => by
          have hpow : ((bstk s .maskCtr).length + 2) ^ 4 ≤ (N + 2) ^ 4 :=
            Nat.pow_le_pow_left (by omega) 4
          have h1 : 46 * ((bstk s .maskCtr).length + 2) ^ 4 ≤ 46 * (N + 2) ^ 4 :=
            Nat.mul_le_mul_left 46 hpow
          have h2 : 2 * (bstk s .word).length + 1 ≤ (N + 2) ^ 4 := by
            have := hpow8N; omega
          omega)
    let innerElse : SrcProg :=
      .seq (clearA .segWork)
        (.seq (clearB .maskCtr)
          (.seq (clearB .word) (.act (.load fun r => { r with flagI := false }))))
    have hInnerElse :
        Spec innerElse
          (fun s => (astk s .segWork).length ≤ N ∧ (bstk s .maskCtr).length ≤ N ∧ (bstk s .word).length ≤ N ∧
            bstk s .maskBits = [] ∧ bstk s .maskBits1 = [] ∧
            bstk s .maskBits2 = [] ∧ bstk s .idx1 = [] ∧
            bstk s .idx2 = [] ∧ bstk s .w1 = [] ∧ bstk s .w2 = [] ∧
            bstk s .boolAux1 = [] ∧ bstk s .boolAux2 = [])
          (fun s s' =>
            s'.var.flagI = false ∧
            taggedScratchCleared s' ∧
            StkEqOutside touchedAll s s' ∧
            ∃ cb ca4, s'.var = { s.var with curBool := cb, curA4 := ca4, flagI := false })
          (fun _ => 10 + 6 * N) := by
      have hbw : Spec (.seq (clearB .word) (.act (.load fun r => { r with flagI := false })))
          (fun _ => True)
          (fun s s' =>
            s'.var.flagI = false ∧
            bstk s' .word = [] ∧
            StkEqOutside {.inl .word} s s' ∧
            ∃ cb, s'.var = { s.var with curBool := cb, flagI := false })
          (fun s => 3 + 2 * (bstk s .word).length) := by
        refine Spec.weaken
          (Spec.seq (clearB_spec .word) (Spec.act (.load fun r : SrcReg => { r with flagI := false }))
            (fun _ _ _ _ => trivial)
            (totalTime := fun s => 3 + 2 * (bstk s .word).length)
            (fun _ _ _ _ => by omega))
          (fun _ _ => trivial)
          (fun s s₂ _ ⟨s₁, ⟨hw1, hother1, hvar1⟩, hs₂⟩ => by
            subst hs₂
            refine ⟨rfl, hw1, hother1.trans (StkEqOutside.act_load _ _ _), ⟨none, ?_⟩⟩
            dsimp [Act.eval]; rw [hvar1])
          (fun _ _ => le_rfl)
      have hcbw : Spec (.seq (clearB .maskCtr) (.seq (clearB .word) (.act (.load fun r => { r with flagI := false }))))
          (fun _ => True)
          (fun s s' =>
            s'.var.flagI = false ∧
            bstk s' .maskCtr = [] ∧ bstk s' .word = [] ∧
            StkEqOutside {.inl .maskCtr, .inl .word} s s' ∧
            ∃ cb, s'.var = { s.var with curBool := cb, flagI := false })
          (fun s => 5 + 2 * (bstk s .maskCtr).length + 2 * (bstk s .word).length) := by
        refine Spec.weaken
          (Spec.seq (clearB_spec .maskCtr) hbw (fun _ _ _ _ => trivial)
            (totalTime := fun s => 5 + 2 * (bstk s .maskCtr).length + 2 * (bstk s .word).length)
            (fun s s₁ _ ⟨_, hother1, _⟩ => by
              have hw_eq : bstk s₁ .word = bstk s .word := hother1.apply (by decide)
              rw [hw_eq]; omega))
          (fun _ _ => trivial)
          (fun s s₂ _ ⟨s₁, ⟨hmc1, hother1, hvar1⟩, ⟨hfi, hw2, hother2, cb, hvar2⟩⟩ => by
            refine ⟨hfi, (hother2.apply (by decide)).trans hmc1, hw2,
              (hother1.mono (by decide)).trans (hother2.mono (by decide)), ⟨cb, ?_⟩⟩
            rw [hvar2, hvar1])
          (fun _ _ => le_rfl)
      refine Spec.weaken
        (Spec.seq (clearA_spec .segWork) hcbw (fun _ _ _ _ => trivial)
          (totalTime := fun s => 7 + 2 * (astk s .segWork).length + 2 * (bstk s .maskCtr).length + 2 * (bstk s .word).length)
          (fun s s₁ _ ⟨_, hother1, _⟩ => by
            have hmc_eq : bstk s₁ .maskCtr = bstk s .maskCtr := hother1.apply (by decide)
            have hw_eq : bstk s₁ .word = bstk s .word := hother1.apply (by decide)
            rw [hmc_eq, hw_eq]; omega))
        (fun _ _ => trivial)
        (fun s s₂ ⟨_, _, _, hmb, hmb1, hmb2, hi1, hi2, hw1, hw2, hba1, hba2⟩
            ⟨s₁, ⟨hsw1, hother1, hvar1⟩, ⟨hfi, hmc2, hw_2, hother2, cb, hvar2⟩⟩ => by
          have hother_small : StkEqOutside {.inr .segWork, .inl .maskCtr, .inl .word} s s₂ :=
            (hother1.mono (by decide)).trans (hother2.mono (by decide))
          have hother : StkEqOutside touchedAll s s₂ := hother_small.mono (by decide)
          refine ⟨hfi, ⟨(hother2.apply (by decide)).trans hsw1, hw_2, hmc2,
            (hother_small.apply (by decide)).trans hmb, (hother_small.apply (by decide)).trans hmb1,
            (hother_small.apply (by decide)).trans hmb2, (hother_small.apply (by decide)).trans hi1,
            (hother_small.apply (by decide)).trans hi2, (hother_small.apply (by decide)).trans hw1,
            (hother_small.apply (by decide)).trans hw2, (hother_small.apply (by decide)).trans hba1,
            (hother_small.apply (by decide)).trans hba2⟩, hother, ⟨cb, none, ?_⟩⟩
          rw [hvar2, hvar1])
        (fun _ ⟨hswle, hmcle, hwle, _⟩ => by omega)
    let afterCountPre : SrcState → Prop := fun s =>
      x₀ ≠ [] ∧
      (bstk s .word).length + (astk s .segWork).length ≤ N ∧
      parseTestRevAux4 [] x₀ = (bstk s .word, astk s .segWork) ∧
      s.var.flagNonempty = !(bstk s .word).isEmpty ∧
      bstk s .maskCtr = [] ∧
      bstk s .maskBits = [] ∧ bstk s .maskBits1 = [] ∧
      bstk s .maskBits2 = [] ∧ bstk s .idx1 = [] ∧
      bstk s .idx2 = [] ∧ bstk s .w1 = [] ∧ bstk s .w2 = [] ∧
      bstk s .boolAux1 = [] ∧ bstk s .boolAux2 = []
    have hCountPopIte :
        Spec (.seq countTagProg
            (.seq (.act (popB .maskCtr fun r x => { r with curBool := x }))
              (.ite (fun r => r.flagNonempty && r.curBool.isSome && r.curA4.isNone) innerThen innerElse)))
          (fun s => s.var.curA4 = (astk s .segWork).head? ∧ afterCountPre s)
          (fun s s' =>
            s'.var.flagI = checkTaggedI4 x₀ ∧
            taggedScratchCleared s' ∧
            StkEqOutside touchedAll s s' ∧
            ∃ cb cb2 ca4 fpar feq fbit ff fo fb lb, s'.var =
              { s.var with
                curBool := cb, curBool2 := cb2, curA4 := ca4, flagParity := fpar,
                flagEq := feq, flagBit := fbit, flagFound := ff, flagOk := fo,
                firstBit := fb, lastBit := lb,
                flagI := checkTaggedI4 x₀ })
          (fun _ => 51 * (N + 2) ^ 4) := by
      let afterTagPre : SrcState → Prop := fun s =>
        x₀ ≠ [] ∧
        (∃ k, bstk s .maskCtr = List.replicate k true) ∧
        (bstk s .word).length + (bstk s .maskCtr).length + (astk s .segWork).length ≤ N ∧
        s.var.curA4 = (astk s .segWork).head? ∧
        (astk s .segWork).head? ≠ some .tag ∧
        parseTestRevAux4 [] x₀ =
          (bstk s .word, List.replicate (bstk s .maskCtr).length .tag ++ astk s .segWork) ∧
        s.var.flagNonempty = !(bstk s .word).isEmpty ∧
        bstk s .maskBits = [] ∧ bstk s .maskBits1 = [] ∧
        bstk s .maskBits2 = [] ∧ bstk s .idx1 = [] ∧
        bstk s .idx2 = [] ∧ bstk s .w1 = [] ∧ bstk s .w2 = [] ∧
        bstk s .boolAux1 = [] ∧ bstk s .boolAux2 = []
      let itePre : SrcState → Prop := fun s =>
        (∃ m, bstk s .maskCtr = List.replicate m true) ∧
        (bstk s .maskCtr).length ≤ N ∧ (astk s .segWork).length ≤ N ∧ (bstk s .word).length ≤ N ∧
        s.var.curA4 = (astk s .segWork).head? ∧
        bstk s .maskBits = [] ∧ bstk s .maskBits1 = [] ∧
        bstk s .maskBits2 = [] ∧ bstk s .idx1 = [] ∧
        bstk s .idx2 = [] ∧ bstk s .w1 = [] ∧ bstk s .w2 = [] ∧
        bstk s .boolAux1 = [] ∧ bstk s .boolAux2 = []
      have hIte : Spec (.ite (fun r => r.flagNonempty && r.curBool.isSome && r.curA4.isNone) innerThen innerElse)
          itePre
          (fun s s' =>
            (if s.var.flagNonempty && s.var.curBool.isSome && s.var.curA4.isNone then
              s'.var.flagI = checkCliqueBitsPos true true (bstk s .word).reverse (toBitsLSB (bstk s .maskCtr).length)
            else s'.var.flagI = false) ∧
            taggedScratchCleared s' ∧
            StkEqOutside touchedAll s s' ∧
            ∃ cb cb2 ca4 fpar feq fbit ff fo fb lb, s'.var =
              { s.var with
                curBool := cb, curBool2 := cb2, curA4 := ca4, flagParity := fpar,
                flagEq := feq, flagBit := fbit, flagFound := ff, flagOk := fo,
                firstBit := fb, lastBit := lb, flagI := s'.var.flagI })
          (fun _ => 48 * (N + 2) ^ 4) :=
        Spec.iteBounds
          (pre := itePre)
          (Spec.weaken hInnerThen
            (fun s ⟨⟨hm, hmle, _, hwle, hcur, hmb, hmb1, hmb2, hi1, hi2, hw1, hw2, hba1, hba2⟩, hc⟩ => by
              have hsw : astk s .segWork = [] := by
                cases h : astk s .segWork with
                | nil => rfl
                | cons _ _ => simp [hcur, h] at hc
              exact ⟨hm, hmle, hwle, hsw, hmb, hmb1, hmb2, hi1, hi2, hw1, hw2, hba1, hba2⟩)
            (fun _ _ _ h => h)
            (fun _ _ => le_rfl))
          (Spec.weaken hInnerElse
            (fun _ ⟨⟨_, hmle, hswle, hwle, _, hmb, hmb1, hmb2, hi1, hi2, hw1, hw2, hba1, hba2⟩, _⟩ =>
              ⟨hswle, hmle, hwle, hmb, hmb1, hmb2, hi1, hi2, hw1, hw2, hba1, hba2⟩)
            (fun _ _ _ h => h)
            (fun _ _ => le_rfl))
          _ (fun _ => 48 * (N + 2) ^ 4)
          (fun _ _ _ hc ⟨hfi, hclr, hother, cb, cb2, fbit, feq, fp, ff, fo, fb, lb, hvar⟩ =>
            ⟨by simp [hc, hfi], hclr, hother, cb, cb2, _, _, feq, fbit, ff, fo, fb, lb, by rw [hfi, hvar]⟩)
          (fun _ _ _ hnc ⟨hfi, hclr, hother, cb, ca4, hvar⟩ =>
            ⟨by simp [hnc, hfi], hclr, hother, cb, _, ca4, _, _, _, _, _, _, _, by rw [hfi, hvar]⟩)
          (fun _ _ _ => by nlinarith [hpow16, Nat.zero_le N])
          (fun _ _ _ => by have := hpow8N; omega)
      have hPopIte : Spec (.seq (.act (popB .maskCtr fun r x => { r with curBool := x }))
            (.ite (fun r => r.flagNonempty && r.curBool.isSome && r.curA4.isNone) innerThen innerElse))
          afterTagPre
          (fun s s' =>
            s'.var.flagI = checkTaggedI4 x₀ ∧
            taggedScratchCleared s' ∧
            StkEqOutside touchedAll s s' ∧
            ∃ cb cb2 ca4 fpar feq fbit ff fo fb lb, s'.var =
              { s.var with
                curBool := cb, curBool2 := cb2, curA4 := ca4, flagParity := fpar,
                flagEq := feq, flagBit := fbit, flagFound := ff, flagOk := fo,
                firstBit := fb, lastBit := lb, flagI := checkTaggedI4 x₀ })
          (fun _ => 49 * (N + 2) ^ 4) := by
        have hPopB : Spec (.act (popB .maskCtr fun r x => { r with curBool := x }))
            afterTagPre
            (fun s s₁ => s₁ = (popB .maskCtr fun r x => { r with curBool := x }).eval s ∧ afterTagPre s)
            (fun _ => 1) :=
          Spec.weaken (Spec.act _) (fun _ _ => trivial) (fun _ _ hs heq => ⟨heq, hs⟩) (fun _ _ => le_rfl)
        refine Spec.weaken
          (Spec.seq hPopB hIte
            (fun s s₁ _ ⟨hs₁, _, ⟨k, hk⟩, hsum, hcur, _, _, _, hmb, hmb1, hmb2, hi1, hi2, hw1, hw2, hba1, hba2⟩ => by
              subst hs₁
              dsimp [bstk, astk] at hk hsum
              rw [hk, List.length_replicate] at hsum
              refine ⟨⟨k - 1, ?_⟩, ?_, ?_, ?_, hcur, ?_⟩
              · simp [bstk, Act.eval, popB, hk]
              · simp [bstk, Act.eval, popB, hk]; omega
              · simp [astk, Act.eval, popB]; omega
              · simp [bstk, Act.eval, popB]; omega
              · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
                  (simp [bstk, Act.eval, popB]; assumption))
            (totalTime := fun _ => 49 * (N + 2) ^ 4)
            (fun _ _ _ _ => by nlinarith [hpow16, Nat.zero_le N]))
          (fun _ hs => hs)
          (fun s s₂ ⟨hxne, ⟨k, hk⟩, _, hcur, hne, hparse, hfne, _⟩
              ⟨s₁, ⟨hs₁, _⟩, ⟨hif, hclr, hother, cb, cb2, ca4, fpar, feq, fbit, ff, fo, fb, lb, hvar⟩⟩ => by
            have hmc_len : (bstk s .maskCtr).length = k := by rw [hk, List.length_replicate]
            have hparse' : parseTestRevAux4 [] x₀ = (bstk s .word, List.replicate k .tag ++ astk s .segWork) := by
              rw [hparse, hmc_len]
            have hcnt : countRepeatTag4' 0 (List.replicate k .tag ++ astk s .segWork) =
                if (astk s .segWork).isEmpty then some k else none := by
              rw [countRepeatTag4'_eq_of_split, splitLeadingTag4'_replicate 0 k (astk s .segWork) hne]
              simp
            have htag : checkTaggedI4 x₀ =
                (!(bstk s .word).isEmpty &&
                  match if (astk s .segWork).isEmpty then some k else none with
                  | some (m + 1) => checkCliqueBitsPos true true (bstk s .word).reverse (toBitsLSB m)
                  | _ => false) := by
              have haux : ∀ xs : List A4, xs ≠ [] →
                  checkTaggedI4 xs =
                    (!(parseTestRevAux4 [] xs).1.isEmpty &&
                      match countRepeatTag4' 0 (parseTestRevAux4 [] xs).2 with
                      | some (m + 1) =>
                        checkCliqueBitsPos true true (parseTestRevAux4 [] xs).1.reverse (toBitsLSB m)
                      | _ => false) := by
                intro xs hxs
                cases xs with
                | nil => contradiction
                | cons hd tl => rw [← checkTaggedI4Local_eq]; rfl
              rw [haux x₀ hxne, hparse']; dsimp only; rw [hcnt]
            have hcb₁ : s₁.var.curBool = (bstk s .maskCtr).head? := by rw [hs₁]; rfl
            have hcs₁ : s₁.var.curA4 = (astk s .segWork).head? := by rw [hs₁]; exact hcur
            have hfne₁ : s₁.var.flagNonempty = !(bstk s .word).isEmpty := by rw [hs₁]; exact hfne
            have hword₁ : bstk s₁ .word = bstk s .word := by
              subst hs₁; simp [bstk, Act.eval, popB]
            have hmc₁ : (bstk s₁ .maskCtr).length = k - 1 := by
              subst hs₁; simp [bstk, Act.eval, popB, hk]
            have hfi : s₂.var.flagI = checkTaggedI4 x₀ := by
              rw [htag]
              cases hne_w : !(bstk s .word).isEmpty with
              | false =>
                have hcond_f : (s₁.var.flagNonempty && s₁.var.curBool.isSome && s₁.var.curA4.isNone) = false := by
                  simp [hfne₁, hne_w]
                rw [hcond_f, if_neg Bool.false_ne_true] at hif
                simp [hif]
              | true =>
                cases k with
                | zero =>
                  have hk0 : bstk s .maskCtr = [] := hk
                  have hcond_f : (s₁.var.flagNonempty && s₁.var.curBool.isSome && s₁.var.curA4.isNone) = false := by
                    simp [hcb₁, hk0]
                  rw [hcond_f, if_neg Bool.false_ne_true] at hif
                  cases (astk s .segWork).isEmpty <;> simpa using hif
                | succ m =>
                  have hcb_t : s₁.var.curBool = some true := by simp [hcb₁, hk, List.replicate_succ]
                  cases hsw_s : astk s .segWork with
                  | nil =>
                    have hcond_t : (s₁.var.flagNonempty && s₁.var.curBool.isSome && s₁.var.curA4.isNone) = true := by
                      simp [hfne₁, hne_w, hcb_t, hcs₁, hsw_s]
                    rw [hcond_t, if_pos rfl] at hif
                    have hm_eq : (bstk s₁ .maskCtr).length = m := by rw [hmc₁]; omega
                    rw [hword₁, hm_eq] at hif
                    simpa using hif
                  | cons y ys =>
                    have hcond_f : (s₁.var.flagNonempty && s₁.var.curBool.isSome && s₁.var.curA4.isNone) = false := by
                      simp [hcs₁, hsw_s]
                    rw [hcond_f, if_neg Bool.false_ne_true] at hif
                    simpa using hif
            refine ⟨hfi, hclr,
              (by rw [hs₁] at hother; exact (StkEqOutside.act_pop (by decide) _).trans hother),
              ⟨cb, cb2, ca4, fpar, feq, fbit, ff, fo, fb, lb, ?_⟩⟩
            rw [hvar, hfi, hs₁]; rfl)
          (fun _ _ => le_rfl)
      have hCountPre : Spec countTagProg
          (fun s => s.var.curA4 = (astk s .segWork).head? ∧ afterCountPre s)
          (fun s s₁ =>
            splitLeadingTag4' (bstk s₁ .maskCtr).length (astk s₁ .segWork) =
              splitLeadingTag4' (bstk s .maskCtr).length (astk s .segWork) ∧
            (astk s₁ .segWork).head? ≠ some .tag ∧
            (∃ k, bstk s₁ .maskCtr = List.replicate k true) ∧
            (bstk s₁ .maskCtr).length + (astk s₁ .segWork).length =
              (bstk s .maskCtr).length + (astk s .segWork).length ∧
            s₁.var.curA4 = (astk s₁ .segWork).head? ∧
            StkEqOutside {.inr .segWork, .inl .maskCtr} s s₁ ∧
            s₁.var = { s.var with curA4 := s₁.var.curA4 })
          (fun s => 1 + 2 * (astk s .segWork).length) :=
        Spec.weaken countTagProg_spec
          (fun _ ⟨hcur, hafter⟩ => ⟨hcur, 0, by simp [hafter.2.2.2.2.1]⟩)
          (fun _ _ _ h => h) (fun _ _ => le_rfl)
      refine Spec.weaken
        (Spec.seq hCountPre hPopIte
          (fun s s₁ ⟨_, hafter⟩ ⟨hsp₁, hne₁, hk₁, hlen₁, hcur₁, hother₁, hvar₁⟩ => by
            rcases hafter with ⟨hxne, hsum, hparse, hfne, hmc₀, hmb₀, hmb1₀, hmb2₀, hi1₀, hi2₀, hw1₀, hw2₀, hba1₀, hba2₀⟩
            have hmc_len₀ : (bstk s .maskCtr).length = 0 := by rw [hmc₀, List.length_nil]
            have hsp_stop : splitLeadingTag4' (bstk s₁ .maskCtr).length (astk s₁ .segWork) =
                ((bstk s₁ .maskCtr).length, astk s₁ .segWork) :=
              splitLeadingTag4'_stop _ _ hne₁
            have hsp_s : splitLeadingTag4' 0 (astk s .segWork) =
                ((bstk s₁ .maskCtr).length, astk s₁ .segWork) := by
              rw [hsp₁, hmc_len₀] at hsp_stop; exact hsp_stop
            obtain ⟨k', hk_len, hsw_eq, _⟩ := splitLeadingTag4'_eq 0 (astk s .segWork) _ _ hsp_s
            have hk_eq : (bstk s₁ .maskCtr).length = k' := by omega
            have hw₁_eq : bstk s₁ .word = bstk s .word := hother₁.apply (by decide)
            refine ⟨hxne, hk₁, ?_, hcur₁, hne₁, ?_, ?_,
              (hother₁.apply (by decide)).trans hmb₀,
              (hother₁.apply (by decide)).trans hmb1₀,
              (hother₁.apply (by decide)).trans hmb2₀,
              (hother₁.apply (by decide)).trans hi1₀,
              (hother₁.apply (by decide)).trans hi2₀,
              (hother₁.apply (by decide)).trans hw1₀,
              (hother₁.apply (by decide)).trans hw2₀,
              (hother₁.apply (by decide)).trans hba1₀,
              (hother₁.apply (by decide)).trans hba2₀⟩
            · rw [hw₁_eq, Nat.add_assoc, hlen₁, hmc_len₀]; omega
            · rw [hparse, hw₁_eq, hsw_eq, hk_eq]
            · change s₁.var.flagNonempty = !(bstk s₁ .word).isEmpty
              rw [hvar₁, hw₁_eq]; exact hfne)
          (totalTime := fun s => 1 + 2 * (astk s .segWork).length + 49 * (N + 2) ^ 4)
          (fun _ _ _ _ => by omega))
        (fun _ hs => hs)
        (fun s s₂ _ ⟨s₁, ⟨_, _, _, _, _, hother₁, hvar₁⟩,
            ⟨hfi, hclr, hother₂, cb, cb2, ca4, fpar, feq, fbit, ff, fo, fb, lb, hvar₂⟩⟩ => by
          refine ⟨hfi, hclr, (hother₁.mono (by decide)).trans hother₂,
            ⟨cb, cb2, ca4, fpar, feq, fbit, ff, fo, fb, lb, ?_⟩⟩
          rw [hvar₂, hvar₁])
        (fun s ⟨_, _, hsum, _⟩ => by
          have hswle : (astk s .segWork).length ≤ N := by omega
          have := hpow8N; omega)
    let nonEmptyProg : SrcProg :=
      .seq (parseTestProg .word)
        (.seq (.act (peekB .word fun r x => { r with flagNonempty := x.isSome }))
          (.seq countTagProg
            (.seq (.act (popB .maskCtr fun r x => { r with curBool := x }))
              (.ite (fun r => r.flagNonempty && r.curBool.isSome && r.curA4.isNone) innerThen innerElse))))
    have hNonEmpty :
        Spec nonEmptyProg
          (fun s => astk s .segWork = x₀ ∧ x₀ ≠ [] ∧ s.var.curA4 = (astk s .segWork).head? ∧ taggedScratchPre s)
          (fun s s' =>
            s'.var.flagI = checkTaggedI4 (astk s .segWork) ∧
            taggedScratchCleared s' ∧
            StkEqOutside touchedAll s s' ∧
            ∃ cb cb2 ca4 fpar feq fbit ff fo fne fb lb, s'.var =
              { s.var with
                curBool := cb, curBool2 := cb2, curA4 := ca4, flagParity := fpar,
                flagEq := feq, flagBit := fbit, flagFound := ff, flagOk := fo,
                flagNonempty := fne, firstBit := fb, lastBit := lb,
                flagI := checkTaggedI4 (astk s .segWork) })
          (fun _ => 54 * (N + 2) ^ 4) := by
      let peekPre : SrcState → Prop := fun s =>
        x₀ ≠ [] ∧
        (bstk s .word).length + (astk s .segWork).length ≤ N ∧
        parseTestRevAux4 [] x₀ = (bstk s .word, astk s .segWork) ∧
        s.var.curA4 = (astk s .segWork).head? ∧
        bstk s .maskCtr = [] ∧
        bstk s .maskBits = [] ∧ bstk s .maskBits1 = [] ∧
        bstk s .maskBits2 = [] ∧ bstk s .idx1 = [] ∧
        bstk s .idx2 = [] ∧ bstk s .w1 = [] ∧ bstk s .w2 = [] ∧
        bstk s .boolAux1 = [] ∧ bstk s .boolAux2 = []
      have hPeekCountPopIte :
          Spec (.seq (.act (peekB .word fun r x => { r with flagNonempty := x.isSome }))
              (.seq countTagProg
                (.seq (.act (popB .maskCtr fun r x => { r with curBool := x }))
                  (.ite (fun r => r.flagNonempty && r.curBool.isSome && r.curA4.isNone) innerThen innerElse))))
            peekPre
            (fun s s' =>
              s'.var.flagI = checkTaggedI4 x₀ ∧
              taggedScratchCleared s' ∧
              StkEqOutside touchedAll s s' ∧
              ∃ cb cb2 ca4 fpar feq fbit ff fo fne fb lb, s'.var =
                { s.var with
                  curBool := cb, curBool2 := cb2, curA4 := ca4, flagParity := fpar,
                  flagEq := feq, flagBit := fbit, flagFound := ff, flagOk := fo,
                  flagNonempty := fne, firstBit := fb, lastBit := lb,
                  flagI := checkTaggedI4 x₀ })
            (fun _ => 52 * (N + 2) ^ 4) := by
        have hPeekW : Spec (.act (peekB .word fun r x => { r with flagNonempty := x.isSome }))
            peekPre
            (fun s s₁ => s₁ = (peekB .word fun r x => { r with flagNonempty := x.isSome }).eval s)
            (fun _ => 1) :=
          Spec.weaken (Spec.act _) (fun _ _ => trivial) (fun _ _ _ h => h) (fun _ _ => le_rfl)
        refine Spec.weaken
          (Spec.seq hPeekW hCountPopIte
            (fun s s₁ ⟨hxne, hsum, hparse, hcur, hmc, hmb, hmb1, hmb2, hi1, hi2, hw1, hw2, hba1, hba2⟩ hs₁ => by
              subst hs₁
              have hfne : (bstk s .word).head?.isSome = !(bstk s .word).isEmpty := by
                cases bstk s .word <;> rfl
              exact ⟨hcur, hxne, hsum, hparse, hfne, hmc, hmb, hmb1, hmb2, hi1, hi2, hw1, hw2, hba1, hba2⟩)
            (totalTime := fun _ => 52 * (N + 2) ^ 4)
            (fun _ _ _ _ => by nlinarith [hpow16, Nat.zero_le N]))
          (fun _ hs => hs)
          (fun s s₂ _ ⟨s₁, hs₁, ⟨hfi, hclr, hother, cb, cb2, ca4, fpar, feq, fbit, ff, fo, fb, lb, hvar⟩⟩ => by
            subst hs₁
            exact ⟨hfi, hclr, (StkEqOutside.act_peek _ _ _ _).trans hother,
              ⟨cb, cb2, ca4, fpar, feq, fbit, ff, fo, (bstk s .word).head?.isSome, fb, lb, hvar⟩⟩)
          (fun _ _ => le_rfl)
      refine Spec.weaken
        (Spec.seq
          (Spec.weaken (parseTestProg_spec .word)
            (fun _ hs => hs.2.2.1) (fun _ _ _ h => h) (fun _ _ => le_rfl))
          hPeekCountPopIte
          (fun s s₁ ⟨hx, hxne, _, hw₀, hmc₀, hmb₀, hmb1₀, hmb2₀, hi1₀, hi2₀, hw1₀, hw2₀, hba1₀, hba2₀⟩
              ⟨hparse₁, h0₁, h1₁, hlen₁, hcur₁, hother₁, _⟩ => by
            have hw_len₀ : (bstk s .word).length = 0 := by rw [hw₀, List.length_nil]
            have hparse_stop : parseTestRevAux4 (bstk s₁ .word) (astk s₁ .segWork) =
                (bstk s₁ .word, astk s₁ .segWork) :=
              parseTestRevAux4_stop _ _ h0₁ h1₁
            have hparse_eq : parseTestRevAux4 [] x₀ = (bstk s₁ .word, astk s₁ .segWork) := by
              rw [← hx, ← hw₀, ← hparse₁, hparse_stop]
            refine ⟨hxne, ?_, hparse_eq, hcur₁,
              (hother₁.apply (by decide)).trans hmc₀,
              (hother₁.apply (by decide)).trans hmb₀,
              (hother₁.apply (by decide)).trans hmb1₀,
              (hother₁.apply (by decide)).trans hmb2₀,
              (hother₁.apply (by decide)).trans hi1₀,
              (hother₁.apply (by decide)).trans hi2₀,
              (hother₁.apply (by decide)).trans hw1₀,
              (hother₁.apply (by decide)).trans hw2₀,
              (hother₁.apply (by decide)).trans hba1₀,
              (hother₁.apply (by decide)).trans hba2₀⟩
            rw [hlen₁, hw_len₀, hx]; omega)
          (totalTime := fun s => 1 + 2 * (astk s .segWork).length + 52 * (N + 2) ^ 4)
          (fun _ _ _ _ => by omega))
        (fun _ hs => hs)
        (fun s s₂ ⟨hx, _⟩ ⟨s₁, ⟨_, _, _, _, _, hother₁, hvar₁⟩,
            ⟨hfi, hclr, hother₂, cb, cb2, ca4, fpar, feq, fbit, ff, fo, fne, fb, lb, hvar₂⟩⟩ => by
          refine ⟨by rw [hfi, hx], hclr, (hother₁.mono (by decide)).trans hother₂,
            ⟨cb, cb2, ca4, fpar, feq, fbit, ff, fo, fne, fb, lb, ?_⟩⟩
          rw [hvar₂, hvar₁, hx])
        (fun s ⟨hx, _⟩ => by
          rw [hx]
          nlinarith [hpow16, hpowLin, Nat.zero_le N])
    have hNil :
        Spec (.act (.load fun r : SrcReg => { r with flagI := true }))
          (fun s => astk s .segWork = x₀ ∧ s.var.curA4.isNone = true ∧
            s.var.curA4 = (astk s .segWork).head? ∧ taggedScratchPre s)
          (fun s s' =>
            s'.var.flagI = checkTaggedI4 (astk s .segWork) ∧
            taggedScratchCleared s' ∧
            StkEqOutside touchedAll s s' ∧
            ∃ cb cb2 ca4 fpar feq fbit ff fo fne fb lb, s'.var =
              { s.var with
                curBool := cb, curBool2 := cb2, curA4 := ca4, flagParity := fpar,
                flagEq := feq, flagBit := fbit, flagFound := ff, flagOk := fo,
                flagNonempty := fne, firstBit := fb, lastBit := lb,
                flagI := checkTaggedI4 (astk s .segWork) })
          (fun _ => 54 * (N + 2) ^ 4) :=
      Spec.weaken (Spec.act _)
        (fun _ _ => trivial)
        (fun s s' ⟨_, hnone, hcur, hw, hmc, hmb, hmb1, hmb2, hi1, hi2, hw1, hw2, hba1, hba2⟩ hs' => by
          subst hs'
          have hsw_nil : astk s .segWork = [] := by
            cases h : astk s .segWork with
            | nil => rfl
            | cons _ _ => simp [hcur, h] at hnone
          refine ⟨by rw [hsw_nil]; rfl,
            ⟨hsw_nil, hw, hmc, hmb, hmb1, hmb2, hi1, hi2, hw1, hw2, hba1, hba2⟩,
            StkEqOutside.refl _ _,
            ⟨s.var.curBool, s.var.curBool2, s.var.curA4, s.var.flagParity, s.var.flagEq,
              s.var.flagBit, s.var.flagFound, s.var.flagOk, s.var.flagNonempty,
              s.var.firstBit, s.var.lastBit, by rw [hsw_nil]; rfl⟩⟩)
        (fun _ _ => by nlinarith [hpow16, Nat.zero_le N])
    have hOuterIte :
        Spec (.ite (fun r => r.curA4.isNone)
            (.act (.load fun r => { r with flagI := true }))
            nonEmptyProg)
          (fun s => astk s .segWork = x₀ ∧ s.var.curA4 = (astk s .segWork).head? ∧ taggedScratchPre s)
          (fun s s' =>
            s'.var.flagI = checkTaggedI4 (astk s .segWork) ∧
            taggedScratchCleared s' ∧
            StkEqOutside touchedAll s s' ∧
            ∃ cb cb2 ca4 fpar feq fbit ff fo fne fb lb, s'.var =
              { s.var with
                curBool := cb, curBool2 := cb2, curA4 := ca4, flagParity := fpar,
                flagEq := feq, flagBit := fbit, flagFound := ff, flagOk := fo,
                flagNonempty := fne, firstBit := fb, lastBit := lb,
                flagI := checkTaggedI4 (astk s .segWork) })
          (fun _ => 55 * (N + 2) ^ 4) :=
      Spec.iteBounds
        (pre := fun s => astk s .segWork = x₀ ∧ s.var.curA4 = (astk s .segWork).head? ∧ taggedScratchPre s)
        (Spec.weaken hNil (fun _ ⟨⟨hx, hcur, hpre⟩, hc⟩ => ⟨hx, hc, hcur, hpre⟩)
          (fun _ _ _ h => h) (fun _ _ => le_rfl))
        (Spec.weaken hNonEmpty (fun _ ⟨⟨hx, hcur, hpre⟩, hnc⟩ => by
          have hxne : x₀ ≠ [] := by
            intro h0; rw [h0] at hx; rw [hx] at hcur; simp [hcur] at hnc
          exact ⟨hx, hxne, hcur, hpre⟩)
          (fun _ _ _ h => h) (fun _ _ => le_rfl))
        _ (fun _ => 55 * (N + 2) ^ 4)
        (fun _ _ _ _ h => h)
        (fun _ _ _ _ h => h)
        (fun _ _ _ => by nlinarith [hpow16, Nat.zero_le N])
        (fun _ _ _ => by nlinarith [hpow16, Nat.zero_le N])
    have hPeekOuter : Spec (.act (peekA .segWork fun r x => { r with curA4 := x }))
        (fun s => astk s .segWork = x₀ ∧ taggedScratchPre s)
        (fun s s₁ => s₁ = (peekA .segWork fun r x => { r with curA4 := x }).eval s ∧
          astk s .segWork = x₀ ∧ taggedScratchPre s)
        (fun _ => 1) :=
      Spec.weaken (Spec.act _) (fun _ _ => trivial) (fun _ _ hs heq => ⟨heq, hs⟩) (fun _ _ => le_rfl)
    refine Spec.weaken
      (Spec.seq hPeekOuter hOuterIte
        (fun _ s₁ _ ⟨hs₁, hx, hpre⟩ => by subst hs₁; exact ⟨hx, rfl, hpre⟩)
        (totalTime := fun _ => 1024 * (N + 1) ^ 4)
        (fun _ _ _ _ => by
          have h1 : 1 + 55 * (N + 2) ^ 4 ≤ 56 * (N + 2) ^ 4 := by nlinarith [hpow16, Nat.zero_le N]
          have h2 : 56 * (N + 2) ^ 4 ≤ 56 * (16 * (N + 1) ^ 4) := Nat.mul_le_mul_left _ hpow4
          omega))
      (fun _ hs => hs)
      (fun s s₂ _ ⟨s₁, ⟨hs₁, _⟩, ⟨hfi, hclr, hother, cb, cb2, ca4, fpar, feq, fbit, ff, fo, fne, fb, lb, hvar⟩⟩ => by
        subst hs₁
        exact ⟨hfi, hclr, (StkEqOutside.act_peek _ _ _ _).trans hother,
          ⟨cb, cb2, ca4, fpar, feq, fbit, ff, fo, fne, fb, lb, hvar⟩⟩)
      (fun _ _ => le_rfl)
  exact ⟨fun m emb next hcomp s hs => (hFor (astk s .segWork)).run m emb next hcomp s ⟨rfl, hs⟩⟩

noncomputable def checkTaggedJ4Prog_spec :
    Spec checkTaggedJ4Prog
      taggedScratchPre
      (fun s s' =>
        s'.var.flagJ = checkTaggedJ4 (astk s .segWork) ∧
        taggedScratchCleared s' ∧
        StkEqOutside {.inr .segWork, .inl .word, .inl .maskCtr, .inl .maskBits,
          .inl .maskBits1, .inl .maskBits2, .inl .idx1, .inl .idx2,
          .inl .w1, .inl .w2, .inl .boolAux1, .inl .boolAux2} s s' ∧
        ∃ cb cb2 ca4 fpar feq fbit ff fo fne fb lb, s'.var =
          { s.var with
            curBool := cb, curBool2 := cb2, curA4 := ca4, flagParity := fpar,
            flagEq := feq, flagBit := fbit, flagFound := ff, flagOk := fo,
            flagNonempty := fne, firstBit := fb, lastBit := lb,
            flagJ := checkTaggedJ4 (astk s .segWork) })
      (fun s => 1024 * ((astk s .segWork).length + 1) ^ 4) := by
  have hFor (x₀ : List A4) :
      Spec checkTaggedJ4Prog
        (fun s => astk s .segWork = x₀ ∧ taggedScratchPre s)
        (fun s s' =>
          s'.var.flagJ = checkTaggedJ4 (astk s .segWork) ∧
          taggedScratchCleared s' ∧
          StkEqOutside {.inr .segWork, .inl .word, .inl .maskCtr, .inl .maskBits,
            .inl .maskBits1, .inl .maskBits2, .inl .idx1, .inl .idx2,
            .inl .w1, .inl .w2, .inl .boolAux1, .inl .boolAux2} s s' ∧
          ∃ cb cb2 ca4 fpar feq fbit ff fo fne fb lb, s'.var =
            { s.var with
              curBool := cb, curBool2 := cb2, curA4 := ca4, flagParity := fpar,
              flagEq := feq, flagBit := fbit, flagFound := ff, flagOk := fo,
              flagNonempty := fne, firstBit := fb, lastBit := lb,
              flagJ := checkTaggedJ4 (astk s .segWork) })
        (fun _ => 1024 * (x₀.length + 1) ^ 4) := by
    let N := x₀.length
    have hpow4 : (N + 2) ^ 4 ≤ 16 * (N + 1) ^ 4 := by
      have hle : N + 2 ≤ 2 * (N + 1) := by omega
      calc (N + 2) ^ 4 ≤ (2 * (N + 1)) ^ 4 := Nat.pow_le_pow_left hle 4
        _ = 16 * (N + 1) ^ 4 := by ring
    have hpow16 : 16 ≤ (N + 2) ^ 4 :=
      Nat.le_trans (by decide) (Nat.pow_le_pow_left (by omega : 2 ≤ N + 2) 4)
    have hpowLin : N + 2 ≤ (N + 2) ^ 4 := Nat.le_self_pow (by decide) (N + 2)
    have hpow8N : 8 * (N + 2) ≤ (N + 2) ^ 4 := by
      have h3 : 8 ≤ (N + 2) ^ 3 :=
        Nat.le_trans (by decide) (Nat.pow_le_pow_left (by omega : 2 ≤ N + 2) 3)
      calc 8 * (N + 2) ≤ (N + 2) ^ 3 * (N + 2) := Nat.mul_le_mul_right _ h3
        _ = (N + 2) ^ 4 := by ring
    let touchedAll : Finset SrcStkId :=
      {.inr .segWork, .inl .word, .inl .maskCtr, .inl .maskBits,
        .inl .maskBits1, .inl .maskBits2, .inl .idx1, .inl .idx2,
        .inl .w1, .inl .w2, .inl .boolAux1, .inl .boolAux2}
    let innerThenJ : SrcProg :=
      .seq (moveRevB .boolAux1 .word)
        (.seq (checkCliqueFromCtrProg false false)
          (.act (.load fun r => { r with flagJ := r.flagFound && r.flagOk })))
    have hInnerThenJ :
        Spec innerThenJ
          (fun s => (∃ m, bstk s .maskCtr = List.replicate m true) ∧
            (bstk s .maskCtr).length ≤ N ∧ (bstk s .boolAux1).length ≤ N ∧
            astk s .segWork = [] ∧ bstk s .word = [] ∧
            bstk s .maskBits = [] ∧ bstk s .maskBits1 = [] ∧
            bstk s .maskBits2 = [] ∧ bstk s .idx1 = [] ∧
            bstk s .idx2 = [] ∧ bstk s .w1 = [] ∧ bstk s .w2 = [] ∧
            bstk s .boolAux2 = [])
          (fun s s' =>
            s'.var.flagJ = checkCliqueBitsPos false false (bstk s .boolAux1).reverse (toBitsLSB (bstk s .maskCtr).length) ∧
            taggedScratchCleared s' ∧
            StkEqOutside touchedAll s s' ∧
            ∃ cb cb2 fbit feq fp ff fo fb lb, s'.var =
              { s.var with
                curBool := cb, curBool2 := cb2, flagBit := fbit, flagEq := feq,
                flagParity := fp, flagFound := ff, flagOk := fo, firstBit := fb, lastBit := lb,
                flagJ := checkCliqueBitsPos false false (bstk s .boolAux1).reverse (toBitsLSB (bstk s .maskCtr).length) })
          (fun _ => 50 * (N + 2) ^ 4) := by
      have hCliqueLoadJ :
          Spec (.seq (checkCliqueFromCtrProg false false)
              (.act (.load fun r => { r with flagJ := r.flagFound && r.flagOk })))
            (fun s => (∃ m, bstk s .maskCtr = List.replicate m true) ∧
              (bstk s .maskCtr).length ≤ N ∧ (bstk s .word).length ≤ N ∧
              astk s .segWork = [] ∧
              bstk s .maskBits = [] ∧ bstk s .maskBits1 = [] ∧
              bstk s .maskBits2 = [] ∧ bstk s .idx1 = [] ∧
              bstk s .idx2 = [] ∧ bstk s .w1 = [] ∧ bstk s .w2 = [] ∧
              bstk s .boolAux1 = [] ∧ bstk s .boolAux2 = [])
            (fun s s' =>
              s'.var.flagJ = checkCliqueBitsPos false false (bstk s .word) (toBitsLSB (bstk s .maskCtr).length) ∧
              taggedScratchCleared s' ∧
              StkEqOutside touchedAll s s' ∧
              ∃ cb cb2 fbit feq fp ff fo fb lb, s'.var =
                { s.var with
                  curBool := cb, curBool2 := cb2, flagBit := fbit, flagEq := feq,
                  flagParity := fp, flagFound := ff, flagOk := fo, firstBit := fb, lastBit := lb,
                  flagJ := checkCliqueBitsPos false false (bstk s .word) (toBitsLSB (bstk s .maskCtr).length) })
            (fun _ => 47 * (N + 2) ^ 4) := by
        refine Spec.weaken
          (Spec.seq (checkCliqueFromCtrProg_spec false false)
            (Spec.act (.load fun r : SrcReg => { r with flagJ := r.flagFound && r.flagOk }))
            (fun _ _ _ _ => trivial)
            (totalTime := fun s => 46 * ((bstk s .maskCtr).length + 2) ^ 4 + 2 * (bstk s .word).length + 1)
            (fun _ _ _ _ => by omega))
          (fun _ hs => ⟨hs.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1,
            hs.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.1,
            hs.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2⟩)
          (fun s s₂ ⟨_, _, _, hsw₀, _⟩ ⟨s₁, ⟨hchk, hw, hmc, hmb, hmb1, hmb2, hi1, hi2, hw1, hw2, hba1, hba2,
              hother, cb, cb2, fbit, feq, fp, ff, fo, fb, lb, hvar1⟩, hs₂⟩ => by
            subst hs₂
            have hfj : (s₁.var.flagFound && s₁.var.flagOk) =
                checkCliqueBitsPos false false (bstk s .word) (toBitsLSB (bstk s .maskCtr).length) := by
              rw [hchk, checkCliqueBitsRawPos_eq_pos]; simp only [Bool.false_eq_true, ↓reduceIte]
            have hsw₁ : astk s₁ .segWork = [] := (hother.apply (by decide)).trans hsw₀
            refine ⟨hfj, ⟨hsw₁, hw, hmc, hmb, hmb1, hmb2, hi1, hi2, hw1, hw2, hba1, hba2⟩,
              (hother.mono (by decide)).trans (StkEqOutside.act_load _ _ _),
              ⟨cb, cb2, fbit, feq, fp, ff, fo, fb, lb, ?_⟩⟩
            change { s₁.var with flagJ := s₁.var.flagFound && s₁.var.flagOk } = _
            rw [hfj, hvar1])
          (fun s ⟨_, hmle, hwle, _⟩ => by
            have hpow : ((bstk s .maskCtr).length + 2) ^ 4 ≤ (N + 2) ^ 4 :=
              Nat.pow_le_pow_left (by omega) 4
            have h1 : 46 * ((bstk s .maskCtr).length + 2) ^ 4 ≤ 46 * (N + 2) ^ 4 :=
              Nat.mul_le_mul_left 46 hpow
            have h2 : 2 * (bstk s .word).length + 1 ≤ (N + 2) ^ 4 := by
              have := hpow8N; omega
            omega)
      refine Spec.weaken
        (Spec.seq
          (Spec.weaken (moveRevB_spec .boolAux1 .word (by decide))
            (fun _ _ => trivial) (fun _ _ _ h => h) (fun _ _ => le_rfl))
          hCliqueLoadJ
          (fun s s₁ ⟨⟨m, hm⟩, hmle, hba1le, hsw₀, hw₀, hmb, hmb1, hmb2, hi1, hi2, hw1, hw2, hba2⟩
              ⟨hba1₁, hw₁, hother1, _⟩ => by
            refine ⟨⟨m, (hother1.apply (by decide)).trans hm⟩, ?_, ?_,
              (hother1.apply (by decide)).trans hsw₀,
              (hother1.apply (by decide)).trans hmb,
              (hother1.apply (by decide)).trans hmb1,
              (hother1.apply (by decide)).trans hmb2,
              (hother1.apply (by decide)).trans hi1,
              (hother1.apply (by decide)).trans hi2,
              (hother1.apply (by decide)).trans hw1,
              (hother1.apply (by decide)).trans hw2,
              hba1₁,
              (hother1.apply (by decide)).trans hba2⟩
            · have hmc_eq : bstk s₁ .maskCtr = bstk s .maskCtr := hother1.apply (by decide)
              rw [hmc_eq]; exact hmle
            · rw [hw₁, hw₀, List.append_nil, List.length_reverse]; exact hba1le)
          (totalTime := fun s => 2 + 3 * (bstk s .boolAux1).length + 47 * (N + 2) ^ 4)
          (fun _ _ _ _ => by omega))
        (fun _ hs => hs)
        (fun s s₂ ⟨_, _, _, _, hw₀, _⟩ ⟨s₁, ⟨_, hw₁, hother1, hvar1⟩,
            ⟨hfj, hclr, hother2, cb, cb2, fbit, feq, fp, ff, fo, fb, lb, hvar2⟩⟩ => by
          have hw₁' : bstk s₁ .word = (bstk s .boolAux1).reverse := by rw [hw₁, hw₀, List.append_nil]
          have hmc₁ : bstk s₁ .maskCtr = bstk s .maskCtr := hother1.apply (by decide)
          refine ⟨by rw [hfj, hw₁', hmc₁], hclr, (hother1.mono (by decide)).trans hother2,
            ⟨cb, cb2, fbit, feq, fp, ff, fo, fb, lb, ?_⟩⟩
          rw [hvar2, hvar1, hw₁', hmc₁])
        (fun s ⟨_, _, hba1le, _⟩ => by
          nlinarith [hpow16, hpowLin, Nat.zero_le N])
    let innerElseJ : SrcProg :=
      .seq (clearA .segWork)
        (.seq (clearB .boolAux1)
          (.seq (clearB .maskCtr) (.act (.load fun r => { r with flagJ := false }))))
    have hInnerElseJ :
        Spec innerElseJ
          (fun s => (astk s .segWork).length ≤ N ∧ (bstk s .boolAux1).length ≤ N ∧ (bstk s .maskCtr).length ≤ N ∧
            bstk s .word = [] ∧
            bstk s .maskBits = [] ∧ bstk s .maskBits1 = [] ∧
            bstk s .maskBits2 = [] ∧ bstk s .idx1 = [] ∧
            bstk s .idx2 = [] ∧ bstk s .w1 = [] ∧ bstk s .w2 = [] ∧
            bstk s .boolAux2 = [])
          (fun s s' =>
            s'.var.flagJ = false ∧
            taggedScratchCleared s' ∧
            StkEqOutside touchedAll s s' ∧
            ∃ cb ca4, s'.var = { s.var with curBool := cb, curA4 := ca4, flagJ := false })
          (fun _ => 10 + 6 * N) := by
      have hmcLoad : Spec (.seq (clearB .maskCtr) (.act (.load fun r => { r with flagJ := false })))
          (fun _ => True)
          (fun s s' =>
            s'.var.flagJ = false ∧ bstk s' .maskCtr = [] ∧
            StkEqOutside {.inl .maskCtr} s s' ∧
            ∃ cb, s'.var = { s.var with curBool := cb, flagJ := false })
          (fun s => 3 + 2 * (bstk s .maskCtr).length) := by
        refine Spec.weaken
          (Spec.seq (clearB_spec .maskCtr) (Spec.act (.load fun r : SrcReg => { r with flagJ := false }))
            (fun _ _ _ _ => trivial)
            (totalTime := fun s => 3 + 2 * (bstk s .maskCtr).length)
            (fun _ _ _ _ => by omega))
          (fun _ _ => trivial)
          (fun s s₂ _ ⟨s₁, ⟨hmc1, hother1, hvar1⟩, hs₂⟩ => by
            subst hs₂
            refine ⟨rfl, hmc1, hother1.trans (StkEqOutside.act_load _ _ _), ⟨none, ?_⟩⟩
            dsimp [Act.eval]; rw [hvar1])
          (fun _ _ => le_rfl)
      have hba1mc : Spec (.seq (clearB .boolAux1) (.seq (clearB .maskCtr) (.act (.load fun r => { r with flagJ := false }))))
          (fun _ => True)
          (fun s s' =>
            s'.var.flagJ = false ∧ bstk s' .boolAux1 = [] ∧ bstk s' .maskCtr = [] ∧
            StkEqOutside {.inl .boolAux1, .inl .maskCtr} s s' ∧
            ∃ cb, s'.var = { s.var with curBool := cb, flagJ := false })
          (fun s => 5 + 2 * (bstk s .boolAux1).length + 2 * (bstk s .maskCtr).length) := by
        refine Spec.weaken
          (Spec.seq (clearB_spec .boolAux1) hmcLoad (fun _ _ _ _ => trivial)
            (totalTime := fun s => 5 + 2 * (bstk s .boolAux1).length + 2 * (bstk s .maskCtr).length)
            (fun s s₁ _ ⟨_, hother1, _⟩ => by
              have hmc_eq : bstk s₁ .maskCtr = bstk s .maskCtr := hother1.apply (by decide)
              rw [hmc_eq]; omega))
          (fun _ _ => trivial)
          (fun s s₂ _ ⟨s₁, ⟨hba1₁, hother1, hvar1⟩, ⟨hfj, hmc2, hother2, cb, hvar2⟩⟩ => by
            refine ⟨hfj, (hother2.apply (by decide)).trans hba1₁, hmc2,
              (hother1.mono (by decide)).trans (hother2.mono (by decide)), ⟨cb, ?_⟩⟩
            rw [hvar2, hvar1])
          (fun _ _ => le_rfl)
      refine Spec.weaken
        (Spec.seq (clearA_spec .segWork) hba1mc (fun _ _ _ _ => trivial)
          (totalTime := fun s => 7 + 2 * (astk s .segWork).length + 2 * (bstk s .boolAux1).length + 2 * (bstk s .maskCtr).length)
          (fun s s₁ _ ⟨_, hother1, _⟩ => by
            have hba1_eq : bstk s₁ .boolAux1 = bstk s .boolAux1 := hother1.apply (by decide)
            have hmc_eq : bstk s₁ .maskCtr = bstk s .maskCtr := hother1.apply (by decide)
            rw [hba1_eq, hmc_eq]; omega))
        (fun _ _ => trivial)
        (fun s s₂ ⟨_, _, _, hw₀, hmb, hmb1, hmb2, hi1, hi2, hw1, hw2, hba2⟩
            ⟨s₁, ⟨hsw1, hother1, hvar1⟩, ⟨hfj, hba1₂, hmc2, hother2, cb, hvar2⟩⟩ => by
          have hother_small : StkEqOutside {.inr .segWork, .inl .boolAux1, .inl .maskCtr} s s₂ :=
            (hother1.mono (by decide)).trans (hother2.mono (by decide))
          have hother : StkEqOutside touchedAll s s₂ := hother_small.mono (by decide)
          refine ⟨hfj, ⟨(hother2.apply (by decide)).trans hsw1,
            (hother_small.apply (by decide)).trans hw₀, hmc2,
            (hother_small.apply (by decide)).trans hmb, (hother_small.apply (by decide)).trans hmb1,
            (hother_small.apply (by decide)).trans hmb2, (hother_small.apply (by decide)).trans hi1,
            (hother_small.apply (by decide)).trans hi2, (hother_small.apply (by decide)).trans hw1,
            (hother_small.apply (by decide)).trans hw2, hba1₂,
            (hother_small.apply (by decide)).trans hba2⟩, hother, ⟨cb, none, ?_⟩⟩
          rw [hvar2, hvar1])
        (fun _ ⟨hswle, hba1le, hmcle, _⟩ => by omega)
    let thenTagPre : SrcState → Prop := fun s =>
      (∃ m, bstk s .maskCtr = List.replicate m true) ∧
      (bstk s .maskCtr).length ≤ N ∧ (astk s .segWork).length ≤ N ∧
      s.var.curA4 = (astk s .segWork).head? ∧
      bstk s .word = [] ∧ bstk s .maskBits = [] ∧ bstk s .maskBits1 = [] ∧
      bstk s .maskBits2 = [] ∧ bstk s .idx1 = [] ∧
      bstk s .idx2 = [] ∧ bstk s .w1 = [] ∧ bstk s .w2 = [] ∧
      bstk s .boolAux1 = [] ∧ bstk s .boolAux2 = []
    have hThenTag :
        Spec (.seq (parseTestProg .boolAux1)
            (.seq (.act (peekB .boolAux1 fun r x => { r with flagNonempty := x.isSome }))
              (.ite (fun r => r.flagNonempty && r.curA4.isNone) innerThenJ innerElseJ)))
          thenTagPre
          (fun s s' =>
            (match parseTestFwdAux4 [] (astk s .segWork) with
            | some j => !j.isEmpty && checkCliqueBitsPos false false j (toBitsLSB (bstk s .maskCtr).length)
            | none => false) = s'.var.flagJ ∧
            taggedScratchCleared s' ∧
            StkEqOutside touchedAll s s' ∧
            ∃ cb cb2 ca4 fpar feq fbit ff fo fne fb lb, s'.var =
              { s.var with
                curBool := cb, curBool2 := cb2, curA4 := ca4, flagParity := fpar,
                flagEq := feq, flagBit := fbit, flagFound := ff, flagOk := fo,
                flagNonempty := fne, firstBit := fb, lastBit := lb, flagJ := s'.var.flagJ })
          (fun _ => 54 * (N + 2) ^ 4) := by
      let iteInnerPre : SrcState → Prop := fun s =>
        (∃ m, bstk s .maskCtr = List.replicate m true) ∧
        (bstk s .maskCtr).length ≤ N ∧ (astk s .segWork).length ≤ N ∧ (bstk s .boolAux1).length ≤ N ∧
        s.var.curA4 = (astk s .segWork).head? ∧
        s.var.flagNonempty = !(bstk s .boolAux1).isEmpty ∧
        bstk s .word = [] ∧ bstk s .maskBits = [] ∧ bstk s .maskBits1 = [] ∧
        bstk s .maskBits2 = [] ∧ bstk s .idx1 = [] ∧
        bstk s .idx2 = [] ∧ bstk s .w1 = [] ∧ bstk s .w2 = [] ∧
        bstk s .boolAux2 = []
      have hIteInner : Spec (.ite (fun r => r.flagNonempty && r.curA4.isNone) innerThenJ innerElseJ)
          iteInnerPre
          (fun s s' =>
            (if !(bstk s .boolAux1).isEmpty && (astk s .segWork).isEmpty then
              s'.var.flagJ = checkCliqueBitsPos false false (bstk s .boolAux1).reverse (toBitsLSB (bstk s .maskCtr).length)
            else s'.var.flagJ = false) ∧
            taggedScratchCleared s' ∧
            StkEqOutside touchedAll s s' ∧
            ∃ cb cb2 ca4 fpar feq fbit ff fo fb lb, s'.var =
              { s.var with
                curBool := cb, curBool2 := cb2, curA4 := ca4, flagParity := fpar,
                flagEq := feq, flagBit := fbit, flagFound := ff, flagOk := fo,
                firstBit := fb, lastBit := lb, flagJ := s'.var.flagJ })
          (fun _ => 51 * (N + 2) ^ 4) :=
        Spec.iteBounds
          (pre := iteInnerPre)
          (Spec.weaken hInnerThenJ
            (fun s ⟨⟨hm, hmle, _, hba1le, hcur, _, hw₀, hmb, hmb1, hmb2, hi1, hi2, hw1, hw2, hba2⟩, hc⟩ => by
              have hsw : astk s .segWork = [] := by
                cases h : astk s .segWork with
                | nil => rfl
                | cons _ _ => simp [hcur, h] at hc
              exact ⟨hm, hmle, hba1le, hsw, hw₀, hmb, hmb1, hmb2, hi1, hi2, hw1, hw2, hba2⟩)
            (fun _ _ _ h => h)
            (fun _ _ => le_rfl))
          (Spec.weaken hInnerElseJ
            (fun _ ⟨⟨_, hmle, hswle, hba1le, _, _, hw₀, hmb, hmb1, hmb2, hi1, hi2, hw1, hw2, hba2⟩, _⟩ =>
              ⟨hswle, hba1le, hmle, hw₀, hmb, hmb1, hmb2, hi1, hi2, hw1, hw2, hba2⟩)
            (fun _ _ _ h => h)
            (fun _ _ => le_rfl))
          _ (fun _ => 51 * (N + 2) ^ 4)
          (fun s _ ⟨_, _, _, _, hcur, hfne, _⟩ hc ⟨hfj, hclr, hother, cb, cb2, fbit, feq, fp, ff, fo, fb, lb, hvar⟩ => by
            have hcond : (!(bstk s .boolAux1).isEmpty && (astk s .segWork).isEmpty) = true := by
              have hc' : (s.var.flagNonempty && s.var.curA4.isNone) = true := hc
              rw [hfne, hcur] at hc'
              cases hba : (bstk s .boolAux1).isEmpty <;> cases hsw : astk s .segWork <;> simp_all
            exact ⟨by simp [hcond, hfj], hclr, hother, cb, cb2, _, _, feq, fbit, ff, fo, fb, lb, by rw [hfj, hvar]⟩)
          (fun s _ ⟨_, _, _, _, hcur, hfne, _⟩ hnc ⟨hfj, hclr, hother, cb, ca4, hvar⟩ => by
            have hcond : (!(bstk s .boolAux1).isEmpty && (astk s .segWork).isEmpty) = false := by
              have hnc' : (s.var.flagNonempty && s.var.curA4.isNone) = false := hnc
              rw [hfne, hcur] at hnc'
              cases hba : (bstk s .boolAux1).isEmpty <;> cases hsw : astk s .segWork <;> simp_all
            exact ⟨by simp [hcond, hfj], hclr, hother, cb, _, ca4, _, _, _, _, _, _, _, by rw [hfj, hvar]⟩)
          (fun _ _ _ => by nlinarith [hpow16, Nat.zero_le N])
          (fun _ _ _ => by have := hpow8N; omega)
      let peekJPre : SrcState → Prop := fun s =>
        (∃ m, bstk s .maskCtr = List.replicate m true) ∧
        (bstk s .maskCtr).length ≤ N ∧ (astk s .segWork).length ≤ N ∧ (bstk s .boolAux1).length ≤ N ∧
        s.var.curA4 = (astk s .segWork).head? ∧
        bstk s .word = [] ∧ bstk s .maskBits = [] ∧ bstk s .maskBits1 = [] ∧
        bstk s .maskBits2 = [] ∧ bstk s .idx1 = [] ∧
        bstk s .idx2 = [] ∧ bstk s .w1 = [] ∧ bstk s .w2 = [] ∧
        bstk s .boolAux2 = []
      have hPeekIteJ :
          Spec (.seq (.act (peekB .boolAux1 fun r x => { r with flagNonempty := x.isSome }))
              (.ite (fun r => r.flagNonempty && r.curA4.isNone) innerThenJ innerElseJ))
            peekJPre
            (fun s s' =>
              (if !(bstk s .boolAux1).isEmpty && (astk s .segWork).isEmpty then
                s'.var.flagJ = checkCliqueBitsPos false false (bstk s .boolAux1).reverse (toBitsLSB (bstk s .maskCtr).length)
              else s'.var.flagJ = false) ∧
              taggedScratchCleared s' ∧
              StkEqOutside touchedAll s s' ∧
              ∃ cb cb2 ca4 fpar feq fbit ff fo fne fb lb, s'.var =
                { s.var with
                  curBool := cb, curBool2 := cb2, curA4 := ca4, flagParity := fpar,
                  flagEq := feq, flagBit := fbit, flagFound := ff, flagOk := fo,
                  flagNonempty := fne, firstBit := fb, lastBit := lb, flagJ := s'.var.flagJ })
            (fun _ => 52 * (N + 2) ^ 4) := by
        have hPeekB : Spec (.act (peekB .boolAux1 fun r x => { r with flagNonempty := x.isSome }))
            peekJPre
            (fun s s₁ => s₁ = (peekB .boolAux1 fun r x => { r with flagNonempty := x.isSome }).eval s)
            (fun _ => 1) :=
          Spec.weaken (Spec.act _) (fun _ _ => trivial) (fun _ _ _ h => h) (fun _ _ => le_rfl)
        refine Spec.weaken
          (Spec.seq hPeekB hIteInner
            (fun s s₁ ⟨hm, hmle, hswle, hba1le, hcur, hw₀, hmb, hmb1, hmb2, hi1, hi2, hw1, hw2, hba2⟩ hs₁ => by
              subst hs₁
              have hfne : (bstk s .boolAux1).head?.isSome = !(bstk s .boolAux1).isEmpty := by
                cases bstk s .boolAux1 <;> rfl
              exact ⟨hm, hmle, hswle, hba1le, hcur, hfne, hw₀, hmb, hmb1, hmb2, hi1, hi2, hw1, hw2, hba2⟩)
            (totalTime := fun _ => 52 * (N + 2) ^ 4)
            (fun _ _ _ _ => by nlinarith [hpow16, Nat.zero_le N]))
          (fun _ hs => hs)
          (fun s s₂ _ ⟨s₁, hs₁, ⟨hif, hclr, hother, cb, cb2, ca4, fpar, feq, fbit, ff, fo, fb, lb, hvar⟩⟩ => by
            subst hs₁
            exact ⟨hif, hclr, (StkEqOutside.act_peek _ _ _ _).trans hother,
              ⟨cb, cb2, ca4, fpar, feq, fbit, ff, fo, (bstk s .boolAux1).head?.isSome, fb, lb, hvar⟩⟩)
          (fun _ _ => le_rfl)
      refine Spec.weaken
        (Spec.seq
          (Spec.weaken (parseTestProg_spec .boolAux1)
            (fun _ hs => hs.2.2.2.1) (fun _ _ _ h => h) (fun _ _ => le_rfl))
          hPeekIteJ
          (fun s s₁ ⟨⟨m, hm⟩, hmle, hswle, _, hw₀, hmb₀, hmb1₀, hmb2₀, hi1₀, hi2₀, hw1₀, hw2₀, hba1₀, hba2₀⟩
              ⟨_, _, _, hlen₁, hcur₁, hother₁, _⟩ => by
            have hba1_len₀ : (bstk s .boolAux1).length = 0 := by rw [hba1₀, List.length_nil]
            have hmc_eq : bstk s₁ .maskCtr = bstk s .maskCtr := hother₁.apply (by decide)
            refine ⟨⟨m, (hother₁.apply (by decide)).trans hm⟩, ?_, ?_, ?_, hcur₁,
              (hother₁.apply (by decide)).trans hw₀,
              (hother₁.apply (by decide)).trans hmb₀,
              (hother₁.apply (by decide)).trans hmb1₀,
              (hother₁.apply (by decide)).trans hmb2₀,
              (hother₁.apply (by decide)).trans hi1₀,
              (hother₁.apply (by decide)).trans hi2₀,
              (hother₁.apply (by decide)).trans hw1₀,
              (hother₁.apply (by decide)).trans hw2₀,
              (hother₁.apply (by decide)).trans hba2₀⟩
            · rw [hmc_eq]; exact hmle
            · omega
            · omega)
          (totalTime := fun s => 1 + 2 * (astk s .segWork).length + 52 * (N + 2) ^ 4)
          (fun _ _ _ _ => by omega))
        (fun _ hs => hs)
        (fun s s₂ ⟨_, _, _, _, _, _, _, _, _, _, _, _, hba1₀, _⟩
            ⟨s₁, ⟨hparse₁, h0₁, h1₁, _, _, hother₁, hvar₁⟩,
              ⟨hif, hclr, hother₂, cb, cb2, ca4, fpar, feq, fbit, ff, fo, fne, fb, lb, hvar₂⟩⟩ => by
          have hmc₁ : bstk s₁ .maskCtr = bstk s .maskCtr := hother₁.apply (by decide)
          have hparse_stop : parseTestRevAux4 (bstk s₁ .boolAux1) (astk s₁ .segWork) =
              (bstk s₁ .boolAux1, astk s₁ .segWork) :=
            parseTestRevAux4_stop _ _ h0₁ h1₁
          have hparse_s : parseTestRevAux4 [] (astk s .segWork) = (bstk s₁ .boolAux1, astk s₁ .segWork) := by
            rw [← hba1₀, ← hparse₁, hparse_stop]
          have hfwd :
              (match parseTestFwdAux4 [] (astk s .segWork) with
              | some j => !j.isEmpty && checkCliqueBitsPos false false j (toBitsLSB (bstk s .maskCtr).length)
              | none => false) = s₂.var.flagJ := by
            rw [parseTestFwdAux4_eq_of_rev, hparse_s]
            dsimp only
            cases hsw₁ : astk s₁ .segWork with
            | nil =>
              have hne_eq : (!(bstk s₁ .boolAux1).reverse.isEmpty) = (!(bstk s₁ .boolAux1).isEmpty) := by
                cases bstk s₁ .boolAux1 <;> simp
              rw [hsw₁] at hif
              simp only [List.isEmpty_nil, ↓reduceIte, Bool.and_true] at hif ⊢
              rw [hne_eq]
              cases hb : !(bstk s₁ .boolAux1).isEmpty with
              | false => simp [hb] at hif; exact hif.symm
              | true => simp [hb] at hif; rw [hmc₁] at hif; exact hif.symm
            | cons _ _ =>
              rw [hsw₁] at hif
              simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, Bool.and_false] at hif
              exact hif.symm
          refine ⟨hfwd, hclr, (hother₁.mono (by decide)).trans hother₂,
            ⟨cb, cb2, ca4, fpar, feq, fbit, ff, fo, fne, fb, lb, ?_⟩⟩
          rw [hvar₂, hvar₁])
        (fun s ⟨_, _, hswle, _⟩ => by
          have := hpow8N; omega)
    let elseTag : SrcProg :=
      .seq (clearA .segWork) (.act (.load fun r => { r with flagJ := false }))
    have hElseTag :
        Spec elseTag
          (fun s => (astk s .segWork).length ≤ N ∧ taggedScratchPre s)
          (fun s s' =>
            s'.var.flagJ = false ∧
            taggedScratchCleared s' ∧
            StkEqOutside touchedAll s s' ∧
            ∃ ca4, s'.var = { s.var with curA4 := ca4, flagJ := false })
          (fun _ => 3 + 2 * N) :=
      Spec.weaken
        (Spec.seq (clearA_spec .segWork) (Spec.act (.load fun r : SrcReg => { r with flagJ := false }))
          (fun _ _ _ _ => trivial)
          (totalTime := fun s => 3 + 2 * (astk s .segWork).length)
          (fun _ _ _ _ => by omega))
        (fun _ _ => trivial)
        (fun s s₂ ⟨_, hw, hmc, hmb, hmb1, hmb2, hi1, hi2, hw1, hw2, hba1, hba2⟩
            ⟨s₁, ⟨hsw1, hother1, hvar1⟩, hs₂⟩ => by
          subst hs₂
          have hother : StkEqOutside touchedAll s s₁ := hother1.mono (by decide)
          refine ⟨rfl, ⟨hsw1,
            (hother1.apply (by decide)).trans hw, (hother1.apply (by decide)).trans hmc,
            (hother1.apply (by decide)).trans hmb, (hother1.apply (by decide)).trans hmb1,
            (hother1.apply (by decide)).trans hmb2, (hother1.apply (by decide)).trans hi1,
            (hother1.apply (by decide)).trans hi2, (hother1.apply (by decide)).trans hw1,
            (hother1.apply (by decide)).trans hw2, (hother1.apply (by decide)).trans hba1,
            (hother1.apply (by decide)).trans hba2⟩,
            hother.trans (StkEqOutside.act_load _ _ _),
            ⟨none, by dsimp [Act.eval]; rw [hvar1]⟩⟩)
        (fun _ ⟨hswle, _⟩ => by omega)
    let afterCountJPre : SrcState → Prop := fun s =>
      x₀ ≠ [] ∧
      (∃ k, bstk s .maskCtr = List.replicate k true) ∧
      (bstk s .maskCtr).length + (astk s .segWork).length = N ∧
      s.var.curA4 = (astk s .segWork).head? ∧
      (astk s .segWork).head? ≠ some .tag ∧
      splitLeadingTag4' 0 x₀ = ((bstk s .maskCtr).length, astk s .segWork) ∧
      bstk s .word = [] ∧ bstk s .maskBits = [] ∧ bstk s .maskBits1 = [] ∧
      bstk s .maskBits2 = [] ∧ bstk s .idx1 = [] ∧
      bstk s .idx2 = [] ∧ bstk s .w1 = [] ∧ bstk s .w2 = [] ∧
      bstk s .boolAux1 = [] ∧ bstk s .boolAux2 = []
    have hPopIteTag :
        Spec (.seq (.act (popB .maskCtr fun r x => { r with curBool := x }))
            (.ite (fun r => r.curBool.isSome)
              (.seq (parseTestProg .boolAux1)
                (.seq (.act (peekB .boolAux1 fun r x => { r with flagNonempty := x.isSome }))
                  (.ite (fun r => r.flagNonempty && r.curA4.isNone) innerThenJ innerElseJ)))
              elseTag))
          afterCountJPre
          (fun s s' =>
            s'.var.flagJ = checkTaggedJ4 x₀ ∧
            taggedScratchCleared s' ∧
            StkEqOutside touchedAll s s' ∧
            ∃ cb cb2 ca4 fpar feq fbit ff fo fne fb lb, s'.var =
              { s.var with
                curBool := cb, curBool2 := cb2, curA4 := ca4, flagParity := fpar,
                flagEq := feq, flagBit := fbit, flagFound := ff, flagOk := fo,
                flagNonempty := fne, firstBit := fb, lastBit := lb,
                flagJ := checkTaggedJ4 x₀ })
          (fun _ => 56 * (N + 2) ^ 4) := by
      let iteTagPre : SrcState → Prop := fun s =>
        (∃ m, bstk s .maskCtr = List.replicate m true) ∧
        (s.var.curBool.isSome = false → bstk s .maskCtr = []) ∧
        (bstk s .maskCtr).length ≤ N ∧ (astk s .segWork).length ≤ N ∧
        s.var.curA4 = (astk s .segWork).head? ∧
        bstk s .word = [] ∧ bstk s .maskBits = [] ∧ bstk s .maskBits1 = [] ∧
        bstk s .maskBits2 = [] ∧ bstk s .idx1 = [] ∧
        bstk s .idx2 = [] ∧ bstk s .w1 = [] ∧ bstk s .w2 = [] ∧
        bstk s .boolAux1 = [] ∧ bstk s .boolAux2 = []
      have hIteTag :
          Spec (.ite (fun r => r.curBool.isSome)
              (.seq (parseTestProg .boolAux1)
                (.seq (.act (peekB .boolAux1 fun r x => { r with flagNonempty := x.isSome }))
                  (.ite (fun r => r.flagNonempty && r.curA4.isNone) innerThenJ innerElseJ)))
              elseTag)
            iteTagPre
            (fun s s' =>
              (if s.var.curBool.isSome then
                match parseTestFwdAux4 [] (astk s .segWork) with
                | some j => !j.isEmpty && checkCliqueBitsPos false false j (toBitsLSB (bstk s .maskCtr).length)
                | none => false
              else false) = s'.var.flagJ ∧
              taggedScratchCleared s' ∧
              StkEqOutside touchedAll s s' ∧
              ∃ cb cb2 ca4 fpar feq fbit ff fo fne fb lb, s'.var =
                { s.var with
                  curBool := cb, curBool2 := cb2, curA4 := ca4, flagParity := fpar,
                  flagEq := feq, flagBit := fbit, flagFound := ff, flagOk := fo,
                  flagNonempty := fne, firstBit := fb, lastBit := lb, flagJ := s'.var.flagJ })
            (fun _ => 55 * (N + 2) ^ 4) :=
        Spec.iteBounds
          (pre := iteTagPre)
          (Spec.weaken hThenTag (fun _ ⟨h, _⟩ => ⟨h.1, h.2.2⟩) (fun _ _ _ h => h) (fun _ _ => le_rfl))
          (Spec.weaken hElseTag
            (fun _ ⟨⟨_, hmc_none, _, hswle, _, hw, hmb, hmb1, hmb2, hi1, hi2, hw1, hw2, hba1, hba2⟩, hnc⟩ =>
              ⟨hswle, hw, hmc_none hnc, hmb, hmb1, hmb2, hi1, hi2, hw1, hw2, hba1, hba2⟩)
            (fun _ _ _ h => h)
            (fun _ _ => le_rfl))
          _ (fun _ => 55 * (N + 2) ^ 4)
          (fun _ _ _ hc ⟨h1, h2⟩ => ⟨by simp [hc, h1], h2⟩)
          (fun _ _ _ hnc ⟨hfj, hclr, hother, ca4, hvar⟩ =>
            ⟨by simp [hnc, hfj], hclr, hother, _, _, ca4, _, _, _, _, _, _, _, _, by rw [hfj, hvar]⟩)
          (fun _ _ _ => by nlinarith [hpow16, Nat.zero_le N])
          (fun _ _ _ => by have := hpow8N; omega)
      have hPopB : Spec (.act (popB .maskCtr fun r x => { r with curBool := x }))
          afterCountJPre
          (fun s s₁ => s₁ = (popB .maskCtr fun r x => { r with curBool := x }).eval s ∧ afterCountJPre s)
          (fun _ => 1) :=
        Spec.weaken (Spec.act _) (fun _ _ => trivial) (fun _ _ hs heq => ⟨heq, hs⟩) (fun _ _ => le_rfl)
      refine Spec.weaken
        (Spec.seq hPopB hIteTag
          (fun s s₁ _ ⟨hs₁, _, ⟨k, hk⟩, hsum, hcur, _, _, hw, hmb, hmb1, hmb2, hi1, hi2, hw1, hw2, hba1, hba2⟩ => by
            subst hs₁
            dsimp [bstk, astk] at hk hsum
            rw [hk, List.length_replicate] at hsum
            refine ⟨⟨k - 1, ?_⟩, ?_, ?_, ?_, hcur, ?_⟩
            · simp [bstk, Act.eval, popB, hk]
            · intro hnone
              simp [bstk, Act.eval, popB, hk] at hnone ⊢
              cases k with
              | zero => rfl
              | succ _ => simp at hnone
            · simp [bstk, Act.eval, popB, hk]; omega
            · simp [astk, Act.eval, popB]; omega
            · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
                (simp [bstk, Act.eval, popB]; assumption))
          (totalTime := fun _ => 56 * (N + 2) ^ 4)
          (fun _ _ _ _ => by nlinarith [hpow16, Nat.zero_le N]))
        (fun _ hs => hs)
        (fun s s₂ ⟨hxne, ⟨k, hk⟩, _, _, _, hsp, _⟩
            ⟨s₁, ⟨hs₁, _⟩, ⟨hif, hclr, hother, cb, cb2, ca4, fpar, feq, fbit, ff, fo, fne, fb, lb, hvar⟩⟩ => by
          have hmc_len : (bstk s .maskCtr).length = k := by rw [hk, List.length_replicate]
          have hsp' : splitLeadingTag4' 0 x₀ = (k, astk s .segWork) := by rw [hsp, hmc_len]
          have htag_fn : ∀ (n : ℕ) (rest : List A4), splitLeadingTag4' 0 x₀ = (n, rest) →
              checkTaggedJ4 x₀ =
                match n with
                | m + 1 =>
                  match parseTestFwdAux4 [] rest with
                  | some j => !j.isEmpty && checkCliqueBitsPos false false j (toBitsLSB m)
                  | none => false
                | 0 => false := by
            intro n rest hsplit
            have haux : ∀ xs : List A4, xs ≠ [] →
                checkTaggedJ4 xs =
                  match (splitLeadingTag4' 0 xs).1 with
                  | m + 1 =>
                    match parseTestFwdAux4 [] (splitLeadingTag4' 0 xs).2 with
                    | some j => !j.isEmpty && checkCliqueBitsPos false false j (toBitsLSB m)
                    | none => false
                  | 0 => false := by
              intro xs _
              cases xs with
              | nil => contradiction
              | cons hd tl =>
                rw [← checkTaggedJ4Local_eq]
                dsimp only [checkTaggedJ4Local]
                cases splitLeadingTag4' 0 (hd :: tl) with
                | mk a b => cases a <;> rfl
            rw [haux x₀ hxne, hsplit]
          have htag := htag_fn k (astk s .segWork) hsp'
          have hcb₁ : s₁.var.curBool = (bstk s .maskCtr).head? := by rw [hs₁]; rfl
          have hsw₁ : astk s₁ .segWork = astk s .segWork := by
            subst hs₁; simp [astk, Act.eval, popB]
          have hmc₁ : (bstk s₁ .maskCtr).length = k - 1 := by
            subst hs₁; simp [bstk, Act.eval, popB, hk]
          have hfj : s₂.var.flagJ = checkTaggedJ4 x₀ := by
            rw [htag]
            cases k with
            | zero =>
              have hcond_f : s₁.var.curBool.isSome = false := by simp [hcb₁, hk]
              rw [hcond_f, if_neg Bool.false_ne_true] at hif
              exact hif.symm
            | succ m =>
              have hcond_t : s₁.var.curBool.isSome = true := by simp [hcb₁, hk, List.replicate_succ]
              rw [hcond_t, if_pos rfl] at hif
              have hm_eq : (bstk s₁ .maskCtr).length = m := by rw [hmc₁]; omega
              rw [hsw₁, hm_eq] at hif
              exact hif.symm
          refine ⟨hfj, hclr,
            (by rw [hs₁] at hother; exact (StkEqOutside.act_pop (by decide) _).trans hother),
            ⟨cb, cb2, ca4, fpar, feq, fbit, ff, fo, fne, fb, lb, ?_⟩⟩
          rw [hvar, hfj, hs₁]; rfl)
        (fun _ _ => le_rfl)
    let nonEmptyProgJ : SrcProg :=
      .seq countTagProg
        (.seq (.act (popB .maskCtr fun r x => { r with curBool := x }))
          (.ite (fun r => r.curBool.isSome)
            (.seq (parseTestProg .boolAux1)
              (.seq (.act (peekB .boolAux1 fun r x => { r with flagNonempty := x.isSome }))
                (.ite (fun r => r.flagNonempty && r.curA4.isNone) innerThenJ innerElseJ)))
            elseTag))
    have hNonEmptyJ :
        Spec nonEmptyProgJ
          (fun s => astk s .segWork = x₀ ∧ x₀ ≠ [] ∧ s.var.curA4 = (astk s .segWork).head? ∧ taggedScratchPre s)
          (fun s s' =>
            s'.var.flagJ = checkTaggedJ4 (astk s .segWork) ∧
            taggedScratchCleared s' ∧
            StkEqOutside touchedAll s s' ∧
            ∃ cb cb2 ca4 fpar feq fbit ff fo fne fb lb, s'.var =
              { s.var with
                curBool := cb, curBool2 := cb2, curA4 := ca4, flagParity := fpar,
                flagEq := feq, flagBit := fbit, flagFound := ff, flagOk := fo,
                flagNonempty := fne, firstBit := fb, lastBit := lb,
                flagJ := checkTaggedJ4 (astk s .segWork) })
          (fun _ => 58 * (N + 2) ^ 4) := by
      refine Spec.weaken
        (Spec.seq
          (Spec.weaken countTagProg_spec
            (fun _ ⟨_, _, hcur, _, hmc, _⟩ => ⟨hcur, 0, by simp [hmc]⟩)
            (fun _ _ _ h => h) (fun _ _ => le_rfl))
          hPopIteTag
          (fun s s₁ ⟨hx, hxne, _, hw₀, hmc₀, hmb₀, hmb1₀, hmb2₀, hi1₀, hi2₀, hw1₀, hw2₀, hba1₀, hba2₀⟩
              ⟨hsp₁, hne₁, hk₁, hlen₁, hcur₁, hother₁, _⟩ => by
            have hmc_len₀ : (bstk s .maskCtr).length = 0 := by rw [hmc₀, List.length_nil]
            have hsp_stop : splitLeadingTag4' (bstk s₁ .maskCtr).length (astk s₁ .segWork) =
                ((bstk s₁ .maskCtr).length, astk s₁ .segWork) :=
              splitLeadingTag4'_stop _ _ hne₁
            have hsp_s : splitLeadingTag4' 0 x₀ = ((bstk s₁ .maskCtr).length, astk s₁ .segWork) := by
              rw [← hx, ← hmc_len₀, ← hsp₁, hsp_stop]
            refine ⟨hxne, hk₁, ?_, hcur₁, hne₁, hsp_s,
              (hother₁.apply (by decide)).trans hw₀,
              (hother₁.apply (by decide)).trans hmb₀,
              (hother₁.apply (by decide)).trans hmb1₀,
              (hother₁.apply (by decide)).trans hmb2₀,
              (hother₁.apply (by decide)).trans hi1₀,
              (hother₁.apply (by decide)).trans hi2₀,
              (hother₁.apply (by decide)).trans hw1₀,
              (hother₁.apply (by decide)).trans hw2₀,
              (hother₁.apply (by decide)).trans hba1₀,
              (hother₁.apply (by decide)).trans hba2₀⟩
            · rw [hlen₁, hmc_len₀, hx]; omega)
          (totalTime := fun s => 1 + 2 * (astk s .segWork).length + 56 * (N + 2) ^ 4)
          (fun _ _ _ _ => by omega))
        (fun _ hs => hs)
        (fun s s₂ ⟨hx, _⟩ ⟨s₁, ⟨_, _, _, _, _, hother₁, hvar₁⟩,
            ⟨hfj, hclr, hother₂, cb, cb2, ca4, fpar, feq, fbit, ff, fo, fne, fb, lb, hvar₂⟩⟩ => by
          refine ⟨by rw [hfj, hx], hclr, (hother₁.mono (by decide)).trans hother₂,
            ⟨cb, cb2, ca4, fpar, feq, fbit, ff, fo, fne, fb, lb, ?_⟩⟩
          rw [hvar₂, hvar₁, hx])
        (fun s ⟨hx, _⟩ => by
          rw [hx]; have := hpow8N; omega)
    have hNilJ :
        Spec (.act (.load fun r : SrcReg => { r with flagJ := true }))
          (fun s => astk s .segWork = x₀ ∧ s.var.curA4.isNone = true ∧
            s.var.curA4 = (astk s .segWork).head? ∧ taggedScratchPre s)
          (fun s s' =>
            s'.var.flagJ = checkTaggedJ4 (astk s .segWork) ∧
            taggedScratchCleared s' ∧
            StkEqOutside touchedAll s s' ∧
            ∃ cb cb2 ca4 fpar feq fbit ff fo fne fb lb, s'.var =
              { s.var with
                curBool := cb, curBool2 := cb2, curA4 := ca4, flagParity := fpar,
                flagEq := feq, flagBit := fbit, flagFound := ff, flagOk := fo,
                flagNonempty := fne, firstBit := fb, lastBit := lb,
                flagJ := checkTaggedJ4 (astk s .segWork) })
          (fun _ => 58 * (N + 2) ^ 4) :=
      Spec.weaken (Spec.act _)
        (fun _ _ => trivial)
        (fun s s' ⟨_, hnone, hcur, hw, hmc, hmb, hmb1, hmb2, hi1, hi2, hw1, hw2, hba1, hba2⟩ hs' => by
          subst hs'
          have hsw_nil : astk s .segWork = [] := by
            cases h : astk s .segWork with
            | nil => rfl
            | cons _ _ => simp [hcur, h] at hnone
          refine ⟨by rw [hsw_nil]; rfl,
            ⟨hsw_nil, hw, hmc, hmb, hmb1, hmb2, hi1, hi2, hw1, hw2, hba1, hba2⟩,
            StkEqOutside.refl _ _,
            ⟨s.var.curBool, s.var.curBool2, s.var.curA4, s.var.flagParity, s.var.flagEq,
              s.var.flagBit, s.var.flagFound, s.var.flagOk, s.var.flagNonempty,
              s.var.firstBit, s.var.lastBit, by rw [hsw_nil]; rfl⟩⟩)
        (fun _ _ => by nlinarith [hpow16, Nat.zero_le N])
    have hOuterIteJ :
        Spec (.ite (fun r => r.curA4.isNone)
            (.act (.load fun r => { r with flagJ := true }))
            nonEmptyProgJ)
          (fun s => astk s .segWork = x₀ ∧ s.var.curA4 = (astk s .segWork).head? ∧ taggedScratchPre s)
          (fun s s' =>
            s'.var.flagJ = checkTaggedJ4 (astk s .segWork) ∧
            taggedScratchCleared s' ∧
            StkEqOutside touchedAll s s' ∧
            ∃ cb cb2 ca4 fpar feq fbit ff fo fne fb lb, s'.var =
              { s.var with
                curBool := cb, curBool2 := cb2, curA4 := ca4, flagParity := fpar,
                flagEq := feq, flagBit := fbit, flagFound := ff, flagOk := fo,
                flagNonempty := fne, firstBit := fb, lastBit := lb,
                flagJ := checkTaggedJ4 (astk s .segWork) })
          (fun _ => 59 * (N + 2) ^ 4) :=
      Spec.iteBounds
        (pre := fun s => astk s .segWork = x₀ ∧ s.var.curA4 = (astk s .segWork).head? ∧ taggedScratchPre s)
        (Spec.weaken hNilJ (fun _ ⟨⟨hx, hcur, hpre⟩, hc⟩ => ⟨hx, hc, hcur, hpre⟩)
          (fun _ _ _ h => h) (fun _ _ => le_rfl))
        (Spec.weaken hNonEmptyJ (fun _ ⟨⟨hx, hcur, hpre⟩, hnc⟩ => by
          have hxne : x₀ ≠ [] := by
            intro h0; rw [h0] at hx; rw [hx] at hcur; simp [hcur] at hnc
          exact ⟨hx, hxne, hcur, hpre⟩)
          (fun _ _ _ h => h) (fun _ _ => le_rfl))
        _ (fun _ => 59 * (N + 2) ^ 4)
        (fun _ _ _ _ h => h)
        (fun _ _ _ _ h => h)
        (fun _ _ _ => by nlinarith [hpow16, Nat.zero_le N])
        (fun _ _ _ => by nlinarith [hpow16, Nat.zero_le N])
    have hPeekOuter : Spec (.act (peekA .segWork fun r x => { r with curA4 := x }))
        (fun s => astk s .segWork = x₀ ∧ taggedScratchPre s)
        (fun s s₁ => s₁ = (peekA .segWork fun r x => { r with curA4 := x }).eval s ∧
          astk s .segWork = x₀ ∧ taggedScratchPre s)
        (fun _ => 1) :=
      Spec.weaken (Spec.act _) (fun _ _ => trivial) (fun _ _ hs heq => ⟨heq, hs⟩) (fun _ _ => le_rfl)
    refine Spec.weaken
      (Spec.seq hPeekOuter hOuterIteJ
        (fun _ s₁ _ ⟨hs₁, hx, hpre⟩ => by subst hs₁; exact ⟨hx, rfl, hpre⟩)
        (totalTime := fun _ => 1024 * (N + 1) ^ 4)
        (fun _ _ _ _ => by
          have h1 : 1 + 59 * (N + 2) ^ 4 ≤ 60 * (N + 2) ^ 4 := by nlinarith [hpow16, Nat.zero_le N]
          have h2 : 60 * (N + 2) ^ 4 ≤ 60 * (16 * (N + 1) ^ 4) := Nat.mul_le_mul_left _ hpow4
          omega))
      (fun _ hs => hs)
      (fun s s₂ _ ⟨s₁, ⟨hs₁, _⟩, ⟨hfj, hclr, hother, cb, cb2, ca4, fpar, feq, fbit, ff, fo, fne, fb, lb, hvar⟩⟩ => by
        subst hs₁
        exact ⟨hfj, hclr, (StkEqOutside.act_peek _ _ _ _).trans hother,
          ⟨cb, cb2, ca4, fpar, feq, fbit, ff, fo, fne, fb, lb, hvar⟩⟩)
      (fun _ _ => le_rfl)
  exact ⟨fun m emb next hcomp s hs => (hFor (astk s .segWork)).run m emb next hcomp s ⟨rfl, hs⟩⟩

end Specs

end BoundedCodeFactors



