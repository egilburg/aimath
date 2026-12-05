import BoundedCodeFactors.TaggedCode

/-!
# Four-Letter Alphabet, 0-Based Shortlex on `Bool⁺`, and `fourLetterCode` (§3.4)

This module defines the four-letter specialization of `TaggedCode`:
- `A4 := TaggedLetter Bool`
- `isRedBool w := w.head? == w.getLast?`
- 0-based shortlex bijection `shortlexPosEncode` / `shortlexPosDecode` on `Bool⁺`, with
  `shortlexPosDecode_ne_nil`, `shortlexPosEncode_shortlexPosDecode`,
  `shortlexPosDecode_shortlexPosEncode`, `shortlexPosEncode_injOn`, and
  `shortlexPosDecode_length_le`.
- `fourLetterCode` and `truncFourLetterCode N`, together with their immediate structural
  properties from `TaggedCode`.
-/

set_option autoImplicit false

namespace BoundedCodeFactors

open BoundedCodeFactors.WordBasis Computability

section AlphabetAndColoring

/-- Four-letter alphabet `A₄ = TaggedLetter Bool` (`{b, d, a, c}`). -/
abbrev A4 : Type := TaggedLetter Bool

/-- Red/blue coloring on `Bool⁺`: red (`true`) when `head? = getLast?`, blue (`false`) otherwise. -/
def isRedBool (w : List Bool) : Bool :=
  w.head? == w.getLast?

end AlphabetAndColoring

section ShortlexPos

/-- 0-based shortlex bijection `List Bool → ℕ` (`[] ↦ 0, [false] ↦ 1, [true] ↦ 2, ...`):
prepend a leading `1` bit, evaluate in binary, and subtract `1`. -/
def shortlexEncodeStar (w : List Bool) : ℕ :=
  w.foldl (fun acc b => 2 * acc + if b then 1 else 0) 1 - 1

/-- Binary-digit decoder accumulator for positive integers `n ≥ 1`. -/
def shortlexDecodeAux : ℕ → List Bool → List Bool
  | 0, acc => acc
  | 1, acc => acc
  | n + 2, acc => shortlexDecodeAux ((n + 2) / 2) (decide ((n + 2) % 2 = 1) :: acc)
termination_by n => n

/-- Exact inverse to `shortlexEncodeStar`: binary digits of `k + 1` with the leading `1` dropped. -/
def shortlexDecodeStar (k : ℕ) : List Bool :=
  shortlexDecodeAux (k + 1) []

/-- 0-based shortlex encoding on `Bool⁺`: `[false] ↦ 0, [true] ↦ 1, [false, false] ↦ 2, ...`. -/
def shortlexPosEncode (w : List Bool) : ℕ :=
  shortlexEncodeStar w - 1

/-- Inverse 0-based shortlex decoding into `Bool⁺`: `shortlexPosDecode k ≠ []` for all `k`. -/
def shortlexPosDecode (k : ℕ) : List Bool :=
  shortlexDecodeStar (k + 1)

private def shortlexFoldVal (acc : ℕ) (w : List Bool) : ℕ :=
  w.foldl (fun a b => 2 * a + if b then 1 else 0) acc

private theorem shortlexFoldVal_pos {a : ℕ} (ha : 0 < a) (w : List Bool) :
    0 < shortlexFoldVal a w := by
  induction w generalizing a with
  | nil => exact ha
  | cons b w ih =>
    simp only [shortlexFoldVal, List.foldl_cons]
    apply ih
    omega

private theorem shortlexFoldVal_ge_of_ge {a : ℕ} (ha : 2 ≤ a) (w : List Bool) :
    2 ≤ shortlexFoldVal a w := by
  induction w generalizing a with
  | nil => exact ha
  | cons b w ih =>
    simp only [shortlexFoldVal, List.foldl_cons]
    apply ih
    omega

private theorem shortlexFoldVal_ge_two_of_ne_nil {w : List Bool} (hw : w ≠ []) :
    2 ≤ shortlexFoldVal 1 w := by
  cases w with
  | nil => exact absurd rfl hw
  | cons b u =>
    simp only [shortlexFoldVal, List.foldl_cons]
    apply shortlexFoldVal_ge_of_ge
    cases b <;> omega

private theorem shortlexFoldVal_append (a : ℕ) (u v : List Bool) :
    shortlexFoldVal a (u ++ v) = shortlexFoldVal (shortlexFoldVal a u) v := by
  simp [shortlexFoldVal, List.foldl_append]

private theorem shortlexFoldVal_shortlexDecodeAux (n : ℕ) (hn : 1 ≤ n) (acc : List Bool) :
    shortlexFoldVal 1 (shortlexDecodeAux n acc) = shortlexFoldVal n acc := by
  match n with
  | 0 => omega
  | 1 => rw [shortlexDecodeAux]
  | m + 2 =>
    rw [shortlexDecodeAux]
    have hdiv_ge : 1 ≤ (m + 2) / 2 := by omega
    rw [shortlexFoldVal_shortlexDecodeAux ((m + 2) / 2) hdiv_ge _]
    simp only [shortlexFoldVal, List.foldl_cons]
    congr 1
    by_cases hmod : (m + 2) % 2 = 1
    · have hdec : (if decide ((m + 2) % 2 = 1) then 1 else 0) = 1 := by
        rw [decide_eq_true hmod]; rfl
      rw [hdec]; omega
    · have hdec : (if decide ((m + 2) % 2 = 1) then 1 else 0) = 0 := by
        rw [decide_eq_false hmod]; rfl
      rw [hdec]; omega
termination_by n

private theorem shortlexDecodeAux_double (m : ℕ) (hm : 1 ≤ m) (b : Bool) (acc : List Bool) :
    shortlexDecodeAux (2 * m + if b then 1 else 0) acc = shortlexDecodeAux m (b :: acc) := by
  obtain ⟨k, hk⟩ : ∃ k, 2 * m + (if b then 1 else 0) = k + 2 :=
    ⟨2 * m + (if b then 1 else 0) - 2, by cases b <;> omega⟩
  rw [hk, shortlexDecodeAux]
  have hdiv : (k + 2) / 2 = m := by
    rw [← hk]
    cases b
    · simp
    · simp; omega
  have hmod : decide ((k + 2) % 2 = 1) = b := by
    rw [← hk]
    cases b
    · simp
    · simp
  rw [hdiv, hmod]

private theorem shortlexDecodeAux_foldVal (a : ℕ) (ha : 1 ≤ a) (w acc : List Bool) :
    shortlexDecodeAux (shortlexFoldVal a w) acc = shortlexDecodeAux a (w ++ acc) := by
  induction w using List.reverseRecOn generalizing acc with
  | nil => simp [shortlexFoldVal]
  | append_singleton w b ih =>
    rw [shortlexFoldVal_append]
    have hpos : 1 ≤ shortlexFoldVal a w := shortlexFoldVal_pos ha w
    have hsnoc : shortlexFoldVal (shortlexFoldVal a w) [b] =
        2 * shortlexFoldVal a w + if b then 1 else 0 := rfl
    rw [hsnoc, shortlexDecodeAux_double _ hpos b acc, ih (b :: acc), List.append_assoc]
    rfl

theorem shortlexEncodeStar_shortlexDecodeStar (k : ℕ) :
    shortlexEncodeStar (shortlexDecodeStar k) = k := by
  have h := shortlexFoldVal_shortlexDecodeAux (k + 1) (Nat.succ_pos k) []
  change shortlexFoldVal 1 (shortlexDecodeAux (k + 1) []) - 1 = k
  rw [h]
  simp [shortlexFoldVal]

theorem shortlexDecodeStar_shortlexEncodeStar (w : List Bool) :
    shortlexDecodeStar (shortlexEncodeStar w) = w := by
  have hpos : 1 ≤ shortlexFoldVal 1 w := shortlexFoldVal_pos (by omega) w
  have hadd : shortlexEncodeStar w + 1 = shortlexFoldVal 1 w := by
    change shortlexFoldVal 1 w - 1 + 1 = shortlexFoldVal 1 w
    omega
  rw [shortlexDecodeStar, hadd, shortlexDecodeAux_foldVal 1 (by omega) w [], List.append_nil,
    shortlexDecodeAux]

theorem shortlexEncodeStar_pos {w : List Bool} (hw : w ≠ []) :
    0 < shortlexEncodeStar w := by
  have hge : 2 ≤ shortlexFoldVal 1 w := shortlexFoldVal_ge_two_of_ne_nil hw
  change 0 < shortlexFoldVal 1 w - 1
  omega

private theorem shortlexDecodeAux_length_ge (n : ℕ) (acc : List Bool) :
    acc.length ≤ (shortlexDecodeAux n acc).length := by
  match n with
  | 0 => simp [shortlexDecodeAux]
  | 1 => simp [shortlexDecodeAux]
  | m + 2 =>
    rw [shortlexDecodeAux]
    have h := shortlexDecodeAux_length_ge ((m + 2) / 2) (decide ((m + 2) % 2 = 1) :: acc)
    simp only [List.length_cons] at h
    omega
termination_by n

private theorem shortlexDecodeAux_length_le (n : ℕ) (hn : 1 ≤ n) (acc : List Bool) :
    (shortlexDecodeAux n acc).length ≤ acc.length + (n - 1) := by
  match n with
  | 0 => omega
  | 1 => simp [shortlexDecodeAux]
  | m + 2 =>
    rw [shortlexDecodeAux]
    have hdiv_ge : 1 ≤ (m + 2) / 2 := by omega
    have h := shortlexDecodeAux_length_le ((m + 2) / 2) hdiv_ge (decide ((m + 2) % 2 = 1) :: acc)
    simp only [List.length_cons] at h
    omega
termination_by n

theorem shortlexPosDecode_ne_nil (k : ℕ) : shortlexPosDecode k ≠ [] := by
  unfold shortlexPosDecode shortlexDecodeStar
  rw [shortlexDecodeAux]
  intro hnil
  have hlen := shortlexDecodeAux_length_ge ((k + 2) / 2) [decide ((k + 2) % 2 = 1)]
  rw [hnil] at hlen
  simp at hlen

theorem shortlexPosEncode_shortlexPosDecode (k : ℕ) :
    shortlexPosEncode (shortlexPosDecode k) = k := by
  unfold shortlexPosEncode shortlexPosDecode
  rw [shortlexEncodeStar_shortlexDecodeStar (k + 1)]
  omega

theorem shortlexPosDecode_shortlexPosEncode {w : List Bool} (hw : w ≠ []) :
    shortlexPosDecode (shortlexPosEncode w) = w := by
  have hpos : 0 < shortlexEncodeStar w := shortlexEncodeStar_pos hw
  have hsucc : shortlexPosEncode w + 1 = shortlexEncodeStar w := by
    unfold shortlexPosEncode
    omega
  unfold shortlexPosDecode
  rw [hsucc, shortlexDecodeStar_shortlexEncodeStar]

theorem shortlexPosEncode_injOn :
    Set.InjOn shortlexPosEncode {w : List Bool | w ≠ []} := by
  intro w₁ hw₁ w₂ hw₂ h
  have h1 := congrArg shortlexPosDecode h
  rwa [shortlexPosDecode_shortlexPosEncode hw₁, shortlexPosDecode_shortlexPosEncode hw₂] at h1

theorem shortlexPosDecode_length_le (k : ℕ) :
    (shortlexPosDecode k).length ≤ k + 1 := by
  unfold shortlexPosDecode shortlexDecodeStar
  have h := shortlexDecodeAux_length_le (k + 2) (by omega) []
  simpa using h

end ShortlexPos

section FourLetterCode

/-- The four-letter counterexample code `C₄ ⊆ A₄⁺`. -/
def fourLetterCode : Set (List A4) :=
  taggedCode isRedBool shortlexPosEncode

/-- Truncated finite-horizon regular four-letter code `C_{4,N}`. -/
def truncFourLetterCode (N : ℕ) : Set (List A4) :=
  truncTaggedCode isRedBool shortlexPosEncode N

theorem fourLetterCode_isCode : IsCode fourLetterCode :=
  taggedCode_isCode shortlexPosEncode_injOn

theorem fourLetterCode_isThin : IsThin fourLetterCode :=
  taggedCode_isThin isRedBool shortlexPosEncode

theorem fourLetterCode_isMaximalCode : IsMaximalCode fourLetterCode :=
  taggedCode_isMaximalCode shortlexPosEncode_injOn

theorem fourLetterCode_infinite : fourLetterCode.Infinite :=
  taggedCode_infinite isRedBool shortlexPosEncode

theorem fourLetterCode_not_isRegular : ¬ Language.IsRegular fourLetterCode :=
  taggedCode_not_isRegular shortlexPosEncode_injOn

theorem truncFourLetterCode_isCode (N : ℕ) : IsCode (truncFourLetterCode N) :=
  truncTaggedCode_isCode shortlexPosEncode_injOn N

theorem truncFourLetterCode_isMaximalCode (N : ℕ) : IsMaximalCode (truncFourLetterCode N) :=
  truncTaggedCode_isMaximalCode shortlexPosEncode_injOn N

theorem truncFourLetterCode_isRegular (N : ℕ) : Language.IsRegular (truncFourLetterCode N) :=
  truncTaggedCode_isRegular isRedBool shortlexPosEncode N

end FourLetterCode

end BoundedCodeFactors
