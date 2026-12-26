module

public import Mathlib.Tactic
public import SharpCubicCodeCompletion.TransportOrder
public import SharpCubicCodeCompletion.RunsCutoff
public import ComplexityFMCInclusion.SourceHardness
public import ComplexityFMCInclusion.TM2Algorithms

/-!
# Binary Cap-3 NP-Completeness (`thm:complexity` Part 2 & `thm:cubic-hardness`)

This module formalizes Section 7 (`sec:cubic-hardness`) and the cap-3 part of Theorem
`thm:complexity` of `sharp_cubic_code_completion`:

1. `BinaryCap3FMCInclusion` & `BinaryCap3UDMarkers23FMCInclusion`: exact languages of
   `encodeBinDict D` admitting a finite maximal binary code completion of marker cap at most `3`
   (both unrestricted and restricted to uniquely decodable `{2, 3}`-marker dictionaries).
2. `binaryCap3_inNP` & `binaryCap3UDMarkers23_inNP`: genuine `Turing.FinTM2` NP membership via
   `thm_order` + `prop_runs_card_bound` (forcing polynomial witness length `O(|x|^2)` and
   cardinality `O(|x|^8)`) and polynomial-time verification via `sardinasPattersonIsCode` +
   `pow2Unary` Kraft equality.
3. `graphToCap3Dict`, `graphToCap3_correct`, `graphToCap3Dict_markers`, `graphToCap3Dict_isCode`:
   exact reduction from 3-colorability of `GraphInst` using `intervalFact_dyadic_Q0`,
   `lem_structure`, `UnaryRightData`, `lem_chart`, and `char_completion_of_factorization`,
   with the unconditional UD and `{2, 3}`-marker properties for every graph `G`.
4. `graphToCap3Map`, `isPolyTimeFn_graphToCap3Map`, `graphToCap3Map_promises`,
   `graph3Colorable_to_binaryCap3`, `binaryCap3_npHard`, `binaryCap3_npComplete`,
   `graph3Colorable_to_binaryCap3UDMarkers23`, `binaryCap3UDMarkers23_npHard`, and
   `binaryCap3UDMarkers23_npComplete`.
5. `replay_graph_controls`: kernel-decidable (`decide +kernel`) certification of the small graph
   controls (`empty`, `K_3`, `K_4`) from `cubic_replay.py`.
-/

set_option autoImplicit false
set_option Elab.async false

@[expose] public section

namespace SharpCubicCodeCompletion

open BinaryNonfreeFactorization BoundedCodeFactors ReutenauerFactorization
open ComplexityFMCInclusion
open scoped Polynomial

/-! ## Section 1: Binary Cap-3 Language and `InNP` (`binaryCap3_inNP`) -/

/-- Binary cap-3 finite maximal code inclusion language (no length-cap promise needed). -/
def BinaryCap3FMCInclusion : Set (List Bool) :=
  {x | ∃ D : List (List AB),
    x = encodeBinDict D ∧
    HasCapCompletion AB.a 3 ({w | w ∈ D} : Set (List AB))}

/-- Binary cap-3 finite maximal code inclusion restricted to uniquely decodable dictionaries
whose words all have marker degree `2` or `3` (`thm:cubic-hardness`, `thm:complexity`). -/
def BinaryCap3UDMarkers23FMCInclusion : Set (List Bool) :=
  {x | ∃ D : List (List AB),
    x = encodeBinDict D ∧
    IsCode ({w | w ∈ D} : Set (List AB)) ∧
    (∀ w ∈ D, nonACount AB.a w = 2 ∨ nonACount AB.a w = 3) ∧
    HasCapCompletion AB.a 3 ({w | w ∈ D} : Set (List AB))}

section Cap3InNP

private lemma list_sum_map_le {α : Type*} (l : List α) (f : α → ℕ) (M : ℕ)
    (h : ∀ a ∈ l, f a ≤ M) : (l.map f).sum ≤ l.length * M := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    have ha := h a (by simp)
    have has := ih (fun x hx => h x (by simp [hx]))
    omega

private lemma encodeList_length_ge (L : List (List Bool)) : L.length ≤ (encodeList L).length := by
  rw [encodeList_length]
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    omega

private lemma isValidBinDict_iff (x : List Bool) :
    isValidList x = true ↔ ∃ D : List (List AB), x = encodeBinDict D := by
  rw [isValidList_iff_exists]
  constructor
  · rintro ⟨L, rfl⟩
    refine ⟨L.map (List.map boolToAB), ?_⟩
    dsimp [encodeBinDict, encodeBinWord]
    congr 1
    rw [List.map_map]
    conv_lhs => rw [← List.map_id' L]
    refine List.map_congr_left fun b _ => ?_
    symm
    dsimp [Function.comp_def, encodeBinWord]
    rw [List.map_map]
    conv_rhs => rw [← List.map_id' b]
    exact List.map_congr_left fun c _ => by cases c <;> rfl
  · rintro ⟨D, rfl⟩
    exact ⟨D.map encodeBinWord, rfl⟩

private lemma word_len_le_encodeBinDict {D : List (List AB)} {w : List AB} (hw : w ∈ D) :
    w.length ≤ (encodeBinDict D).length := by
  have hb : encodeBinWord w ∈ D.map encodeBinWord := List.mem_map.mpr ⟨w, hw, rfl⟩
  have hsum : 2 * (encodeBinWord w).length + 2 ≤
      ((D.map encodeBinWord).map (fun x => 2 * x.length + 2)).sum := by
    have hmem : 2 * (encodeBinWord w).length + 2 ∈
        (D.map encodeBinWord).map (fun x => 2 * x.length + 2) :=
      List.mem_map.mpr ⟨encodeBinWord w, hb, rfl⟩
    exact List.le_sum_of_mem hmem
  have hlen : (encodeBinDict D).length =
      ((D.map encodeBinWord).map (fun x => 2 * x.length + 2)).sum := by
    dsimp [encodeBinDict]
    exact encodeList_length _
  have hwlen : (encodeBinWord w).length = w.length := by simp [encodeBinWord]
  omega

private lemma finHeightBound_le_encodeBinDict (D : List (List AB)) :
    finHeightBound AB.a D ≤ (encodeBinDict D).length + 1 := by
  have hDfin : ({w | w ∈ D} : Set (List AB)).Finite := List.finite_toSet D
  rw [← heightBound_eq_finHeightBound]
  refine max_le (by omega) ?_
  refine csSup_le ⟨0, Set.mem_insert 0 _⟩ ?_
  rintro n (rfl | ⟨w, hw, rfl⟩)
  · omega
  · have h1 := maxARun_le_length AB.a w
    have h2 := word_len_le_encodeBinDict hw
    omega

/-! ### `dropLen`: drop `b.length` elements from `u` -/

noncomputable def dropLenCond (s : List Bool) : Bool :=
  !(pairFst s).isEmpty && !(pairSnd s).isEmpty

noncomputable def dropLenStep (s : List Bool) : List Bool :=
  encodePair (pairFst s).tail (pairSnd s).tail

private lemma dropLen_term :
    ∀ (k : ℕ) (s : List Bool), (pairFst s).length ≤ k →
      dropLenCond (boundedLoopAux dropLenCond dropLenStep k s) = false
  | k, s, hk => by
    by_cases hc : dropLenCond s = true
    · have hne : pairFst s ≠ [] := by intro h0; simp [dropLenCond, h0] at hc
      rcases Nat.exists_eq_succ_of_ne_zero (by have := List.length_pos_of_ne_nil hne; omega : k ≠ 0) with ⟨k', rfl⟩
      rw [boundedLoopAux, hc]; simp only [↓reduceIte]
      apply dropLen_term k'
      simp only [dropLenStep, pairFst_encodePair, List.length_tail]
      have := List.length_pos_of_ne_nil hne; omega
    · have hcf := Bool.eq_false_iff.mpr hc
      rw [boundedLoopAux_of_false hcf]; exact hcf

private lemma dropLen_len :
    ∀ (k : ℕ) (s : List Bool),
      (boundedLoopAux dropLenCond dropLenStep k s).length ≤
        max s.length (2 * (pairFst s).length + 1 + (pairSnd s).length)
  | 0, s => by simp [boundedLoopAux]
  | k + 1, s => by
    by_cases hc : dropLenCond s = true
    · rw [boundedLoopAux, hc]; simp only [↓reduceIte]
      have ih := dropLen_len k (dropLenStep s)
      have h1 : (pairFst (dropLenStep s)).length ≤ (pairFst s).length := by simp [dropLenStep]
      have h2 : (pairSnd (dropLenStep s)).length ≤ (pairSnd s).length := by simp [dropLenStep]
      have hlen : (dropLenStep s).length ≤ 2 * (pairFst s).length + 1 + (pairSnd s).length := by
        simp only [dropLenStep, encodePair_length]; simp; omega
      omega
    · rw [boundedLoopAux_of_false (Bool.eq_false_iff.mpr hc)]; exact le_max_left _ _

noncomputable def dropLen (b u : List Bool) : List Bool :=
  pairSnd (boundedLoopFn dropLenCond dropLenStep Polynomial.X (encodePair b u))

private lemma dropLen_aux_length :
    ∀ (b u : List Bool) (k : ℕ), b.length ≤ k →
      (pairSnd (boundedLoopAux dropLenCond dropLenStep k (encodePair b u))).length =
        u.length - b.length
  | [], u, k, _ => by
    rw [boundedLoopAux_of_false (by simp [dropLenCond])]
    simp
  | a :: bs, [], k, _ => by
    rw [boundedLoopAux_of_false (by simp [dropLenCond])]
    simp
  | a :: bs, c :: us, k, hk => by
    rcases Nat.exists_eq_succ_of_ne_zero (by simp at hk; omega : k ≠ 0) with ⟨k', rfl⟩
    have hc : dropLenCond (encodePair (a :: bs) (c :: us)) = true := by simp [dropLenCond]
    rw [boundedLoopAux, hc]
    simp only [↓reduceIte, dropLenStep, pairFst_encodePair, pairSnd_encodePair, List.tail_cons]
    rw [dropLen_aux_length bs us k' (by simp at hk; omega)]
    simp only [List.length_cons]
    omega

private lemma dropLen_length (b u : List Bool) :
    (dropLen b u).length = u.length - b.length := by
  dsimp [dropLen, boundedLoopFn]
  simp only [Polynomial.eval_X]
  have hle : b.length ≤ (encodePair b u).length := by simp [encodePair_length]; omega
  exact dropLen_aux_length b u _ hle

private lemma isPolyTimeFn_dropLen_comp {fb fu : List Bool → List Bool}
    (hb : IsPolyTimeFn fb) (hu : IsPolyTimeFn fu) :
    IsPolyTimeFn (fun x => SharpCubicCodeCompletion.dropLen (fb x) (fu x)) := by
  have hCond : IsPolyTimeFn (fun s => [dropLenCond s]) :=
    IsPolyTimeFn.boolAnd (IsPolyTimeFn.boolNot IsPolyTimeFn.fst.isEmpty)
      (IsPolyTimeFn.boolNot IsPolyTimeFn.snd.isEmpty)
  have hStep : IsPolyTimeFn dropLenStep := IsPolyTimeFn.fst.tail.pair IsPolyTimeFn.snd.tail
  have hLoop := IsPolyTimeFn.boundedLoop hCond hStep Polynomial.X (3 * Polynomial.X + 1)
    (fun s => by simpa [Polynomial.eval_X] using dropLen_term s.length s (pairFst_length_le s))
    (fun s k _ => by
      have hlen := dropLen_len k s
      have h1 := pairFst_length_le s
      have h2 := pairSnd_length_le s
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X,
        Polynomial.eval_one]
      omega)
  exact ((hb.pair hu).comp hLoop).comp IsPolyTimeFn.snd

/-! ### `countTrueUnary`: count `true` bits in unary -/

noncomputable def countTrueCond (s : List Bool) : Bool :=
  !(pairFst s).isEmpty

noncomputable def countTrueStep (s : List Bool) : List Bool :=
  encodePair (pairFst s).tail
    (if (pairFst s).headD false then true :: pairSnd s else pairSnd s)

private lemma countTrue_term :
    ∀ (k : ℕ) (s : List Bool), (pairFst s).length ≤ k →
      countTrueCond (boundedLoopAux countTrueCond countTrueStep k s) = false
  | k, s, hk => by
    by_cases hc : countTrueCond s = true
    · have hne : pairFst s ≠ [] := by intro h0; simp [countTrueCond, h0] at hc
      rcases Nat.exists_eq_succ_of_ne_zero (by
        have := List.length_pos_of_ne_nil hne; omega : k ≠ 0) with ⟨k', rfl⟩
      rw [boundedLoopAux, hc]; simp only [↓reduceIte]
      apply countTrue_term k'
      simp only [countTrueStep, pairFst_encodePair, List.length_tail]
      have := List.length_pos_of_ne_nil hne; omega
    · have hcf := Bool.eq_false_iff.mpr hc
      rw [boundedLoopAux_of_false hcf]; exact hcf

private lemma countTrue_len :
    ∀ (k : ℕ) (s : List Bool),
      (boundedLoopAux countTrueCond countTrueStep k s).length ≤
        max s.length (2 * (pairFst s).length + 1 + (pairSnd s).length)
  | 0, s => by simp [boundedLoopAux]
  | k + 1, s => by
    by_cases hc : countTrueCond s = true
    · have hne : pairFst s ≠ [] := by intro h0; simp [countTrueCond, h0] at hc
      have hpos := List.length_pos_of_ne_nil hne
      rw [boundedLoopAux, hc]; simp only [↓reduceIte]
      have ih := countTrue_len k (countTrueStep s)
      have h1 : (pairFst (countTrueStep s)).length = (pairFst s).length - 1 := by
        simp [countTrueStep]
      have h2 : (pairSnd (countTrueStep s)).length ≤ (pairSnd s).length + 1 := by
        dsimp [countTrueStep]; simp only [pairSnd_encodePair]
        split_ifs <;> simp
      have hlen : (countTrueStep s).length ≤ 2 * (pairFst s).length + 1 + (pairSnd s).length := by
        dsimp [countTrueStep]; rw [encodePair_length]
        simp only [List.length_tail]
        split_ifs
        · simp; omega
        · simp
      have hsub : 2 * (pairFst (countTrueStep s)).length + 1 + (pairSnd (countTrueStep s)).length ≤
          2 * (pairFst s).length + 1 + (pairSnd s).length := by
        omega
      omega
    · rw [boundedLoopAux_of_false (Bool.eq_false_iff.mpr hc)]; exact le_max_left _ _

noncomputable def countTrueUnary (w : List Bool) : List Bool :=
  pairSnd (boundedLoopFn countTrueCond countTrueStep Polynomial.X (encodePair w []))

private lemma countTrue_aux_length :
    ∀ (w acc : List Bool) (k : ℕ), w.length ≤ k →
      (pairSnd (boundedLoopAux countTrueCond countTrueStep k (encodePair w acc))).length =
        w.count true + acc.length
  | [], acc, k, _ => by
    rw [boundedLoopAux_of_false (by simp [countTrueCond])]
    simp
  | b :: bs, acc, k, hk => by
    rcases Nat.exists_eq_succ_of_ne_zero (by simp at hk; omega : k ≠ 0) with ⟨k', rfl⟩
    have hc : countTrueCond (encodePair (b :: bs) acc) = true := by simp [countTrueCond]
    rw [boundedLoopAux, hc]
    simp only [↓reduceIte, countTrueStep, pairFst_encodePair, pairSnd_encodePair,
      List.tail_cons, List.headD_cons]
    rw [countTrue_aux_length bs _ k' (by simp at hk; omega)]
    cases b
    · simp
    · simp; omega

private lemma countTrueUnary_length (w : List Bool) :
    (countTrueUnary w).length = w.count true := by
  dsimp [countTrueUnary, boundedLoopFn]
  simp only [Polynomial.eval_X]
  have hle : w.length ≤ (encodePair w []).length := by simp [encodePair_length]; omega
  simpa using countTrue_aux_length w [] _ hle

private lemma countTrueUnary_encodeBinWord (w : List AB) :
    (countTrueUnary (encodeBinWord w)).length = nonACount AB.a w := by
  rw [countTrueUnary_length]
  dsimp [encodeBinWord, nonACount]
  induction w with
  | nil => simp
  | cons c cs ih =>
    cases c with
    | a => simp [abToBool, ih]
    | b => simp [abToBool, ih]

private lemma isPolyTimeFn_countTrueUnary : IsPolyTimeFn countTrueUnary := by
  have hCond : IsPolyTimeFn (fun s => [countTrueCond s]) :=
    IsPolyTimeFn.boolNot IsPolyTimeFn.fst.isEmpty
  have hStep : IsPolyTimeFn countTrueStep :=
    IsPolyTimeFn.fst.tail.pair
      (IsPolyTimeFn.ite (IsPolyTimeFn.fst.headD false)
        (IsPolyTimeFn.snd.cons true) IsPolyTimeFn.snd)
  have hLoop := IsPolyTimeFn.boundedLoop hCond hStep Polynomial.X (3 * Polynomial.X + 1)
    (fun s => by simpa [Polynomial.eval_X] using countTrue_term s.length s (pairFst_length_le s))
    (fun s k _ => by
      have hlen := countTrue_len k s
      have h1 := pairFst_length_le s
      have h2 := pairSnd_length_le s
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X,
        Polynomial.eval_one]
      omega)
  exact ((IsPolyTimeFn.id.pair (IsPolyTimeFn.const [])).comp hLoop).comp IsPolyTimeFn.snd

private lemma tail3_isEmpty_iff (l : List Bool) :
    l.tail.tail.tail.isEmpty = true ↔ l.length ≤ 3 := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;> simp

private lemma markers23_iff (l : List Bool) :
    (!(l.tail.isEmpty) && l.tail.tail.tail.isEmpty) = true ↔ l.length = 2 ∨ l.length = 3 := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;> simp

/-! ### `listMaxLenWord`: longest element in an encoded list -/

noncomputable def maxLenWordCond (s : List Bool) : Bool :=
  !(pairFst s).isEmpty

noncomputable def maxLenWordStep (s : List Bool) : List Bool :=
  let cur := pairFst s
  let acc := pairSnd s
  let hd := listHead cur
  encodePair (listTail cur) (if decide (acc.length ≤ hd.length) then hd else acc)

private lemma maxLenWord_term :
    ∀ (k : ℕ) (s : List Bool), (pairFst s).length ≤ k →
      maxLenWordCond (boundedLoopAux maxLenWordCond maxLenWordStep k s) = false
  | k, s, hk => by
    by_cases hc : maxLenWordCond s = true
    · have hne : pairFst s ≠ [] := by intro h0; simp [maxLenWordCond, h0] at hc
      rcases Nat.exists_eq_succ_of_ne_zero (by
        have := List.length_pos_of_ne_nil hne; omega : k ≠ 0) with ⟨k', rfl⟩
      rw [boundedLoopAux, hc]; simp only [↓reduceIte]
      apply maxLenWord_term k'
      simp only [maxLenWordStep, pairFst_encodePair]
      have := listTail_length_lt hne; omega
    · have hcf := Bool.eq_false_iff.mpr hc
      rw [boundedLoopAux_of_false hcf]; exact hcf

private lemma maxLenWord_len :
    ∀ (k : ℕ) (s : List Bool),
      (boundedLoopAux maxLenWordCond maxLenWordStep k s).length ≤
        max s.length (2 * (pairFst s).length + 1 + max (pairSnd s).length (pairFst s).length)
  | 0, s => by simp [boundedLoopAux]
  | k + 1, s => by
    by_cases hc : maxLenWordCond s = true
    · have hne : pairFst s ≠ [] := by intro h0; simp [maxLenWordCond, h0] at hc
      rw [boundedLoopAux, hc]; simp only [↓reduceIte]
      let s₁ := maxLenWordStep s
      have ih := maxLenWord_len k s₁
      have hfst : (pairFst s₁).length ≤ (pairFst s).length := by
        dsimp [s₁, maxLenWordStep]; simp only [pairFst_encodePair]; exact (listTail_length_lt hne).le
      have hhead : (listHead (pairFst s)).length ≤ (pairFst s).length :=
        (listHead_length_lt hne).le
      have hsnd : (pairSnd s₁).length ≤ max (pairSnd s).length (pairFst s).length := by
        dsimp [s₁, maxLenWordStep]; simp only [pairSnd_encodePair]
        split_ifs <;> omega
      have hs1_len : s₁.length ≤
          2 * (pairFst s).length + 1 + max (pairSnd s).length (pairFst s).length := by
        dsimp [s₁, maxLenWordStep]; rw [encodePair_length]
        dsimp [s₁, maxLenWordStep] at hfst hsnd
        simp only [pairFst_encodePair, pairSnd_encodePair] at hfst hsnd
        omega
      change (boundedLoopAux maxLenWordCond maxLenWordStep k s₁).length ≤ _
      omega
    · rw [boundedLoopAux_of_false (Bool.eq_false_iff.mpr hc)]; exact le_max_left _ _

noncomputable def listMaxLenWord (z : List Bool) : List Bool :=
  pairSnd (boundedLoopFn maxLenWordCond maxLenWordStep Polynomial.X (encodePair z []))

private lemma maxLenWord_aux_encodeList :
    ∀ (L : List (List Bool)) (acc : List Bool) (k : ℕ), (encodeList L).length ≤ k →
      (pairSnd (boundedLoopAux maxLenWordCond maxLenWordStep k
        (encodePair (encodeList L) acc))).length =
        (L.map List.length).foldl max acc.length
  | [], acc, k, _ => by
    rw [encodeList_nil, boundedLoopAux_of_false (by simp [maxLenWordCond])]
    simp
  | x :: xs, acc, k, hk => by
    rcases Nat.exists_eq_succ_of_ne_zero (by simp at hk; omega : k ≠ 0) with ⟨k', rfl⟩
    have hc : maxLenWordCond (encodePair (encodeList (x :: xs)) acc) = true := by
      simp [maxLenWordCond]
    rw [boundedLoopAux, hc]
    simp only [↓reduceIte, maxLenWordStep, pairFst_encodePair, pairSnd_encodePair,
      listTail_encodeList_cons, listHead_encodeList_cons]
    have hk' : (encodeList xs).length ≤ k' := by
      simp only [encodeList_cons, List.length_cons, encodePair_length] at hk; omega
    rw [maxLenWord_aux_encodeList xs _ k' hk']
    have hmax : (if decide (acc.length ≤ x.length) then x else acc).length =
        max acc.length x.length := by
      split_ifs with h
      · have h' := of_decide_eq_true h; rw [max_eq_right h']
      · have h' : x.length ≤ acc.length := by have := mt decide_eq_true h; omega
        rw [max_eq_left h']
    rw [hmax, List.map_cons, List.foldl_cons]

private lemma listMaxLenWord_encodeList_length (L : List (List Bool)) :
    (listMaxLenWord (encodeList L)).length = (L.map List.length).foldl max 0 := by
  dsimp [listMaxLenWord, boundedLoopFn]
  simp only [Polynomial.eval_X]
  have hle : (encodeList L).length ≤ (encodePair (encodeList L) []).length := by
    simp [encodePair_length]; omega
  simpa using maxLenWord_aux_encodeList L [] _ hle

private lemma le_listMaxLenWord_encodeList {L : List (List Bool)} {b : List Bool} (hb : b ∈ L) :
    b.length ≤ (listMaxLenWord (encodeList L)).length := by
  rw [listMaxLenWord_encodeList_length]
  have hfold : ∀ (M : List (List Bool)) (acc : ℕ), b ∈ M →
      b.length ≤ (M.map List.length).foldl max acc := by
    intro M
    induction M with
    | nil => intro _ hm; simp at hm
    | cons x xs ih =>
      intro acc hm
      simp only [List.mem_cons] at hm
      simp only [List.map_cons, List.foldl_cons]
      rcases hm with rfl | hm
      · have hmono : ∀ (N : List ℕ) (a : ℕ), a ≤ N.foldl max a := by
          intro N
          induction N with
          | nil => intro a; exact le_rfl
          | cons y ys ihy => intro a; exact le_trans (le_max_left a y) (ihy _)
        exact le_trans (le_max_right acc _) (hmono _ _)
      · exact ih _ hm
  exact hfold L 0 hb

private lemma isPolyTimeFn_listMaxLenWord {f : List Bool → List Bool} (hf : IsPolyTimeFn f) :
    IsPolyTimeFn (fun x => SharpCubicCodeCompletion.listMaxLenWord (f x)) := by
  have hCond : IsPolyTimeFn (fun s => [maxLenWordCond s]) :=
    IsPolyTimeFn.boolNot IsPolyTimeFn.fst.isEmpty
  have hStep : IsPolyTimeFn maxLenWordStep := by
    have hhd := IsPolyTimeFn.fst.listHead
    have hacc := IsPolyTimeFn.snd
    exact IsPolyTimeFn.fst.listTail.pair (IsPolyTimeFn.ite (hacc.lenLe hhd) hhd hacc)
  have hLoop := IsPolyTimeFn.boundedLoop hCond hStep Polynomial.X (3 * Polynomial.X + 1)
    (fun s => by simpa [Polynomial.eval_X] using maxLenWord_term s.length s (pairFst_length_le s))
    (fun s k _ => by
      have hlen := maxLenWord_len k s
      have h1 := pairFst_length_le s
      have h2 := pairSnd_length_le s
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X,
        Polynomial.eval_one]
      omega)
  exact ((hf.pair (IsPolyTimeFn.const [])).comp hLoop).comp IsPolyTimeFn.snd

/-! ### `cap3Verify`: polynomial-time verifier for `BinaryCap3FMCInclusion` -/

/-- Polynomial-time verifier taking `encodePair x y` where `x = encodeBinDict D` and
`y = encodeBinDict C`. -/
noncomputable def cap3Verify (z : List Bool) : Bool :=
  let dBits := pairFst z
  let cBits := pairSnd z
  isValidList dBits &&
  isValidList cBits &&
  listNodup cBits &&
  listSubset dBits cBits &&
  listAll (fun w => (countTrueUnary w).tail.tail.tail.isEmpty) cBits &&
  sardinasPattersonIsCode cBits &&
  let uMax := listMaxLenWord cBits
  (listSumNat (listMapWithEnv (fun q => pow2Unary (dropLen (pairSnd q) (pairFst q)))
    (encodePair uMax cBits)) == pow2Unary uMax)

private lemma isPolyTimeFn_cap3Verify :
    IsPolyTimeFn (fun z => [cap3Verify z]) := by
  have hd := IsPolyTimeFn.fst
  have hc := IsPolyTimeFn.snd
  have hCapPred : IsPolyTimeFn (fun w => [(countTrueUnary w).tail.tail.tail.isEmpty]) :=
    isPolyTimeFn_countTrueUnary.tail.tail.tail.isEmpty
  have hAllCap := hc.comp (IsPolyTimeFn.listAll hCapPred)
  have huMax := isPolyTimeFn_listMaxLenWord hc
  have hKraft := (((huMax.pair hc).comp (IsPolyTimeFn.listMapWithEnv
    ((isPolyTimeFn_dropLen_comp IsPolyTimeFn.snd IsPolyTimeFn.fst).pow2Unary))).listSumNat).eq huMax.pow2Unary
  have hRes := IsPolyTimeFn.boolAnd
    (IsPolyTimeFn.boolAnd
      (IsPolyTimeFn.boolAnd
        (IsPolyTimeFn.boolAnd
          (IsPolyTimeFn.boolAnd (IsPolyTimeFn.boolAnd hd.isValidList hc.isValidList) hc.listNodup)
          (hd.listSubset hc))
        hAllCap)
      hc.sardinasPattersonIsCode)
    hKraft
  convert hRes using 2
  simp only [cap3Verify, Bool.and_assoc, Function.comp_def]

private lemma card_AB_eq_two : Fintype.card AB = 2 := by
  have h : (Finset.univ : Finset AB) = {AB.a, AB.b} := by
    ext x; cases x <;> simp
  rw [Fintype.card, h, Finset.card_pair (by decide)]

private lemma cap3Verify_sound (x y : List Bool)
    (hv : cap3Verify (encodePair x y) = true) :
    x ∈ BinaryCap3FMCInclusion := by
  dsimp [cap3Verify] at hv
  simp only [pairFst_encodePair, pairSnd_encodePair, Bool.and_eq_true, and_assoc] at hv
  rcases hv with ⟨hvd, hvc, hndC, hsub, hallCap, hspC, hkraft⟩
  rcases (isValidBinDict_iff x).mp hvd with ⟨D, rfl⟩
  rcases (isValidList_iff_exists y).mp hvc with ⟨C_bits, rfl⟩
  have hC_nd : C_bits.Nodup := by simpa [listNodup_encodeList] using hndC
  let decodeWord : List Bool → List AB := List.map boolToAB
  have hdec_inj : Function.Injective decodeWord :=
    List.map_injective_iff.mpr fun b₁ b₂ h => by cases b₁ <;> cases b₂ <;> simp_all [boolToAB]
  have henc_dec : ∀ b : List Bool, encodeBinWord (decodeWord b) = b := fun b => by
    dsimp [encodeBinWord, decodeWord]
    rw [List.map_map]
    conv_rhs => rw [← List.map_id' b]
    exact List.map_congr_left fun c _ => by cases c <;> rfl
  have hdec_enc : ∀ u : List AB, decodeWord (encodeBinWord u) = u := fun u => by
    dsimp [encodeBinWord, decodeWord]
    rw [List.map_map]
    conv_rhs => rw [← List.map_id' u]
    exact List.map_congr_left fun c _ => by cases c <;> rfl
  let C_list : List (List AB) := C_bits.map decodeWord
  let C_fin : Finset (List AB) := C_list.toFinset
  have hC_mem : ∀ u : List AB, u ∈ C_fin ↔ encodeBinWord u ∈ C_bits := fun u => by
    simp only [C_fin, C_list, List.mem_toFinset, List.mem_map]
    exact ⟨by rintro ⟨b, hb, rfl⟩; rwa [henc_dec], fun hu => ⟨encodeBinWord u, hu, hdec_enc u⟩⟩
  let L : ℕ := (listMaxLenWord (encodeList C_bits)).length
  have hC_len : ∀ u ∈ C_fin, u.length ≤ L := by
    intro u hu
    have hb : encodeBinWord u ∈ C_bits := (hC_mem u).mp hu
    have hle := le_listMaxLenWord_encodeList hb
    simpa [encodeBinWord, L] using hle
  have hC_code : IsCode (C_fin : Set (List AB)) := by
    rw [← isCode_image_of_monoidHom_inj encodeBinWord encodeBinWord_inj rfl (fun _ _ => List.map_append)]
    have himg : encodeBinWord '' (C_fin : Set (List AB)) = {b | b ∈ C_bits} := by
      ext b
      simp only [Set.mem_image, Finset.mem_coe, Set.mem_ofPred_eq, hC_mem]
      exact ⟨by rintro ⟨u, hu, rfl⟩; exact hu, fun hb => ⟨decodeWord b, by rw [henc_dec]; exact hb, henc_dec b⟩⟩
    rw [himg]
    exact (sardinasPattersonIsCode_iff_isCode C_bits).mp hspC
  have hkraft_sum : ∑ u ∈ C_fin, (Fintype.card AB) ^ (L - u.length) = (Fintype.card AB) ^ L := by
    rw [card_AB_eq_two]
    simp only [listMapWithEnv_encodeList, pairFst_encodePair, pairSnd_encodePair,
      listSumNat_encodeList, pow2Unary_eq, beq_iff_eq] at hkraft
    have hval := congrArg bitsToNat hkraft
    simp only [bitsToNat_natToBits] at hval
    rw [List.map_map] at hval
    rw [← hval]
    have hbij : C_bits.toFinset = C_fin.image encodeBinWord := by
      ext b
      simp only [List.mem_toFinset, Finset.mem_image, hC_mem]
      exact ⟨fun hb => ⟨decodeWord b, by rw [henc_dec]; exact hb, henc_dec b⟩,
        by rintro ⟨u, hu, rfl⟩; exact hu⟩
    rw [← List.sum_toFinset _ hC_nd, hbij, Finset.sum_image (fun _ _ _ _ h => encodeBinWord_inj h)]
    refine Finset.sum_congr rfl fun u _ => ?_
    dsimp only [Function.comp_def]
    rw [dropLen_length, bitsToNat_natToBits]
    simp [encodeBinWord, L]
  have hC_max : IsMaximalCode (C_fin : Set (List AB)) :=
    (isMaximalCode_iff_kraftSum C_fin L hC_len).mpr ⟨hC_code, hkraft_sum⟩
  have hDC : ({w | w ∈ D} : Set (List AB)) ⊆ (C_fin : Set (List AB)) := by
    intro w hw
    rw [Finset.mem_coe, hC_mem]
    simp only [encodeBinDict, listSubset_encodeList, decide_eq_true_eq] at hsub
    exact hsub (List.mem_map.mpr ⟨w, hw, rfl⟩)
  have hC_cap : ∀ u ∈ (C_fin : Set (List AB)), nonACount AB.a u ≤ 3 := by
    intro u hu
    rw [Finset.mem_coe, hC_mem] at hu
    rw [listAll_encodeList, List.all_eq_true] at hallCap
    have h1 := hallCap (encodeBinWord u) hu
    rw [tail3_isEmpty_iff, countTrueUnary_encodeBinWord] at h1
    exact h1
  exact ⟨D, rfl, (C_fin : Set (List AB)), C_fin.finite_toSet, hC_max, hDC, hC_cap⟩

private lemma card_cap3_bound (C : Finset (List AB)) (L : ℕ)
    (hcap : ∀ w ∈ C, nonACount AB.a w ≤ 3) (hlen : ∀ w ∈ C, w.length ≤ L) :
    C.card ≤ 4 * (L + 1) ^ 4 := by
  let enc : List AB → Fin 4 × Fin (L + 1) × Fin (L + 1) × Fin (L + 1) × Fin (L + 1) := fun w =>
    let rs := (wordRuns AB.a w).1
    (⟨min (rs.length - 1) 3, by omega⟩,
     ⟨min (rs.getD 0 0) L, by omega⟩,
     ⟨min (rs.getD 1 0) L, by omega⟩,
     ⟨min (rs.getD 2 0) L, by omega⟩,
     ⟨min (rs.getD 3 0) L, by omega⟩)
  have hinj : Set.InjOn enc (C : Set (List AB)) := by
    intro w₁ hw₁ w₂ hw₂ heq
    have hc1 := hcap w₁ (Finset.mem_coe.mp hw₁)
    have hc2 := hcap w₂ (Finset.mem_coe.mp hw₂)
    have hl1 := hlen w₁ (Finset.mem_coe.mp hw₁)
    have hl2 := hlen w₂ (Finset.mem_coe.mp hw₂)
    have hlen1 := wordRuns_length AB.a w₁
    have hlen2 := wordRuns_length AB.a w₂
    have hsnd1 := wordRuns_snd_length AB.a w₁
    have hsnd2 := wordRuns_snd_length AB.a w₂
    have hmin_r : ∀ (w : List AB) (hw : w ∈ C) (k : ℕ),
        min ((wordRuns AB.a w).1.getD k 0) L = (wordRuns AB.a w).1.getD k 0 := by
      intro w hw k
      apply Nat.min_eq_left
      by_cases hk : k < (wordRuns AB.a w).1.length
      · rw [List.getD_eq_getElem _ _ hk]
        exact le_trans (mem_wordRuns_le_maxARun (List.getElem_mem hk))
          (le_trans (maxARun_le_length AB.a w) (hlen w hw))
      · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hk)]
        exact Nat.zero_le L
    have h1 := congrArg (fun x => x.1.val) heq
    have h2 := congrArg (fun x => x.2.1.val) heq
    have h3 := congrArg (fun x => x.2.2.1.val) heq
    have h4 := congrArg (fun x => x.2.2.2.1.val) heq
    have h5 := congrArg (fun x => x.2.2.2.2.val) heq
    dsimp [enc] at h1 h2 h3 h4 h5
    rw [Nat.min_eq_left (by omega), Nat.min_eq_left (by omega)] at h1
    rw [hmin_r w₁ (Finset.mem_coe.mp hw₁) 0, hmin_r w₂ (Finset.mem_coe.mp hw₂) 0] at h2
    rw [hmin_r w₁ (Finset.mem_coe.mp hw₁) 1, hmin_r w₂ (Finset.mem_coe.mp hw₂) 1] at h3
    rw [hmin_r w₁ (Finset.mem_coe.mp hw₁) 2, hmin_r w₂ (Finset.mem_coe.mp hw₂) 2] at h4
    rw [hmin_r w₁ (Finset.mem_coe.mp hw₁) 3, hmin_r w₂ (Finset.mem_coe.mp hw₂) 3] at h5
    have hrs_len : (wordRuns AB.a w₁).1.length = (wordRuns AB.a w₂).1.length := by omega
    have hbs_len : (wordRuns AB.a w₁).2.length = (wordRuns AB.a w₂).2.length := by omega
    have hrs_eq : (wordRuns AB.a w₁).1 = (wordRuns AB.a w₂).1 := by
      refine List.ext_getElem hrs_len fun k hk1 hk2 => ?_
      have hk4 : k ≤ 3 := by omega
      interval_cases k
      · rw [List.getD_eq_getElem _ _ hk1, List.getD_eq_getElem _ _ hk2] at h2; exact h2
      · rw [List.getD_eq_getElem _ _ hk1, List.getD_eq_getElem _ _ hk2] at h3; exact h3
      · rw [List.getD_eq_getElem _ _ hk1, List.getD_eq_getElem _ _ hk2] at h4; exact h4
      · rw [List.getD_eq_getElem _ _ hk1, List.getD_eq_getElem _ _ hk2] at h5; exact h5
    have hbs_eq : (wordRuns AB.a w₁).2 = (wordRuns AB.a w₂).2 := by
      refine List.ext_getElem hbs_len fun k hk1 hk2 => ?_
      have hb1 := wordRuns_mem_snd_ne AB.a w₁ _ (List.getElem_mem hk1)
      have hb2 := wordRuns_mem_snd_ne AB.a w₂ _ (List.getElem_mem hk2)
      cases h1c : (wordRuns AB.a w₁).2[k] <;> cases h2c : (wordRuns AB.a w₂).2[k] <;>
        simp_all
    rw [← buildWordFromRuns_wordRuns AB.a w₁, ← buildWordFromRuns_wordRuns AB.a w₂,
      hrs_eq, hbs_eq]
  have hcard := Finset.card_le_card_of_injOn enc (fun _ _ => Finset.mem_univ _) hinj
  have htot : (Finset.univ : Finset (Fin 4 × Fin (L + 1) × Fin (L + 1) × Fin (L + 1) × Fin (L + 1))).card =
      4 * (L + 1) ^ 4 := by
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    ring
  omega

noncomputable def cap3WitPoly : Polynomial ℕ :=
  let LPoly : Polynomial ℕ := 32 * Polynomial.X ^ 2 + 136 * Polynomial.X + 111
  4 * (LPoly + 1) ^ 4 * (2 * LPoly + 2)

private lemma cap3Verify_complete (D : List (List AB))
    (hex : HasCapCompletion AB.a 3 ({w | w ∈ D} : Set (List AB))) :
    ∃ y : List Bool, y.length ≤ cap3WitPoly.eval (encodeBinDict D).length ∧
      cap3Verify (encodePair (encodeBinDict D) y) = true := by
  let LPoly : Polynomial ℕ := 32 * Polynomial.X ^ 2 + 136 * Polynomial.X + 111
  have hXfin : ({w | w ∈ D} : Set (List AB)).Finite := List.finite_toSet D
  obtain ⟨n, hn1, hn2H, hord⟩ := thm_order AB.a hXfin hex
  obtain ⟨C, hCmax, hXC, hCcap, _, _, hClen⟩ := prop_runs_card_bound AB.a hXfin hord
  have hH_le : heightBound AB.a {w | w ∈ D} ≤ (encodeBinDict D).length + 1 := by
    rw [heightBound_eq_finHeightBound]
    exact finHeightBound_le_encodeBinDict D
  set H := heightBound AB.a {w | w ∈ D}
  have hn_le : n ≤ 2 * (encodeBinDict D).length + 2 := by omega
  let R := 2 * H + 2 * n ^ 2 + 8 * n + 1
  let L := 4 * R + 3
  have hR_le : R ≤ 8 * (encodeBinDict D).length ^ 2 + 34 * (encodeBinDict D).length + 27 := by
    dsimp [R]
    have hn2 : n ^ 2 ≤ (2 * (encodeBinDict D).length + 2) ^ 2 :=
      Nat.pow_le_pow_left hn_le 2
    nlinarith
  have hL_le : L ≤ LPoly.eval (encodeBinDict D).length := by
    dsimp [L, LPoly]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_ofNat]
    omega
  have hC_card : C.card ≤ 4 * (L + 1) ^ 4 := card_cap3_bound C L hCcap hClen
  let C_list := C.toList
  let C_bits := C_list.map encodeBinWord
  let y := encodeList C_bits
  have hy_len : y.length ≤ cap3WitPoly.eval (encodeBinDict D).length := by
    dsimp [y]
    rw [encodeList_length]
    have hsum_le : (C_bits.map (fun b => 2 * b.length + 2)).sum ≤
        C_bits.length * (2 * L + 2) :=
      list_sum_map_le C_bits _ _ fun b hb => by
        rcases List.mem_map.mp hb with ⟨w, hw, rfl⟩
        have hwL := hClen w (Finset.mem_toList.mp hw)
        simp only [encodeBinWord, List.length_map]
        omega
    have hCbits_len : C_bits.length ≤ 4 * (L + 1) ^ 4 := by
      simpa [C_bits, C_list, Finset.length_toList] using hC_card
    have h1 : C_bits.length * (2 * L + 2) ≤ 4 * (L + 1) ^ 4 * (2 * L + 2) :=
      Nat.mul_le_mul_right _ hCbits_len
    have h2 : 4 * (L + 1) ^ 4 * (2 * L + 2) ≤
        4 * (LPoly.eval (encodeBinDict D).length + 1) ^ 4 *
          (2 * LPoly.eval (encodeBinDict D).length + 2) :=
      Nat.mul_le_mul
        (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (by omega) 4))
        (by omega)
    have hwit_eval : cap3WitPoly.eval (encodeBinDict D).length =
        4 * (LPoly.eval (encodeBinDict D).length + 1) ^ 4 *
          (2 * LPoly.eval (encodeBinDict D).length + 2) := by
      dsimp [cap3WitPoly, LPoly]
      simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow,
        Polynomial.eval_one, Polynomial.eval_ofNat]
    omega
  refine ⟨y, hy_len, ?_⟩
  dsimp [cap3Verify]
  simp only [pairFst_encodePair, pairSnd_encodePair, Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨⟨(isValidBinDict_iff _).mpr ⟨D, rfl⟩,
    (isValidList_iff_exists _).mpr ⟨C_bits, rfl⟩⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · dsimp [y]
    simpa [listNodup_encodeList, C_bits, C_list] using
      (Finset.nodup_toList C).map encodeBinWord_inj
  · dsimp [y, encodeBinDict]
    simp only [listSubset_encodeList, decide_eq_true_eq, List.subset_def,
      C_bits, C_list, List.mem_map, Finset.mem_toList]
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨w, hXC w hw, rfl⟩
  · dsimp [y]
    simp only [listAll_encodeList, List.all_eq_true, C_bits, C_list, List.mem_map,
      Finset.mem_toList]
    rintro _ ⟨w, hw, rfl⟩
    rw [tail3_isEmpty_iff, countTrueUnary_encodeBinWord]
    exact hCcap w hw
  · rw [sardinasPattersonIsCode_iff_isCode]
    have himg : {b | b ∈ C_bits} = encodeBinWord '' (C : Set (List AB)) := by
      ext b
      simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe, C_bits, C_list,
        List.mem_map, Finset.mem_toList]
    rw [himg]
    exact (isCode_image_of_monoidHom_inj encodeBinWord encodeBinWord_inj rfl
      (fun _ _ => List.map_append) _).mpr hCmax.isCode
  · dsimp [y]
    rw [listMapWithEnv_encodeList]
    simp only [pairFst_encodePair, pairSnd_encodePair, listSumNat_encodeList,
      pow2Unary_eq, beq_iff_eq]
    let Lmax := (listMaxLenWord (encodeList C_bits)).length
    have hC_len_max : ∀ w ∈ C, w.length ≤ Lmax := fun w hw => by
      have hb : encodeBinWord w ∈ C_bits :=
        List.mem_map.mpr ⟨w, Finset.mem_toList.mpr hw, rfl⟩
      simpa [Lmax, encodeBinWord] using le_listMaxLenWord_encodeList hb
    have hkraft := (isMaximalCode_iff_kraftSum C Lmax hC_len_max).mp hCmax |>.2
    rw [card_AB_eq_two] at hkraft
    congr 1
    rw [← hkraft, List.map_map]
    have hm : List.map (bitsToNat ∘ fun x => natToBits (2 ^ (dropLen x (listMaxLenWord (encodeList C_bits))).length)) C_bits =
        C.toList.map (fun w => 2 ^ (Lmax - w.length)) := by
      dsimp [C_bits, C_list]
      rw [List.map_map]
      refine List.map_congr_left fun w _ => ?_
      simp only [Function.comp_def, dropLen_length, bitsToNat_natToBits, encodeBinWord,
        List.length_map]
      rfl
    rw [hm, ← List.sum_toFinset _ (Finset.nodup_toList C)]
    refine Finset.sum_congr (by ext w; simp) fun _ _ => rfl

/-- Theorem `thm:complexity` (Part 2, NP membership): `BinaryCap3FMCInclusion ∈ NP`. -/
theorem binaryCap3_inNP : InNP BinaryCap3FMCInclusion := by
  refine ⟨cap3Verify, cap3WitPoly, isPolyTimeFn_cap3Verify, fun x => ?_⟩
  constructor
  · rintro ⟨D, rfl, hex⟩
    exact cap3Verify_complete D hex
  · rintro ⟨y, _, hy⟩
    exact cap3Verify_sound x y hy

/-- Polynomial-time verifier for `BinaryCap3UDMarkers23FMCInclusion`, extending `cap3Verify`
with the `{2, 3}`-marker check on every word in the input dictionary. -/
noncomputable def cap3UDMarkers23Verify (z : List Bool) : Bool :=
  cap3Verify z &&
  listAll (fun w => !(countTrueUnary w).tail.isEmpty && (countTrueUnary w).tail.tail.tail.isEmpty)
    (pairFst z)

private lemma isPolyTimeFn_cap3UDMarkers23Verify :
    IsPolyTimeFn (fun z => [cap3UDMarkers23Verify z]) := by
  have hMarkersPred :
      IsPolyTimeFn (fun w => [!(countTrueUnary w).tail.isEmpty && (countTrueUnary w).tail.tail.tail.isEmpty]) :=
    IsPolyTimeFn.boolAnd
      (IsPolyTimeFn.boolNot isPolyTimeFn_countTrueUnary.tail.isEmpty)
      isPolyTimeFn_countTrueUnary.tail.tail.tail.isEmpty
  have hAllMarkers := IsPolyTimeFn.fst.comp (IsPolyTimeFn.listAll hMarkersPred)
  have hRes := IsPolyTimeFn.boolAnd isPolyTimeFn_cap3Verify hAllMarkers
  convert hRes using 2
  simp only [cap3UDMarkers23Verify]

private lemma cap3UDMarkers23Verify_sound (x y : List Bool)
    (hv : cap3UDMarkers23Verify (encodePair x y) = true) :
    x ∈ BinaryCap3UDMarkers23FMCInclusion := by
  dsimp [cap3UDMarkers23Verify] at hv
  simp only [pairFst_encodePair, Bool.and_eq_true] at hv
  rcases hv with ⟨hcap, hall⟩
  rcases cap3Verify_sound x y hcap with ⟨D, rfl, hex⟩
  rcases hex with ⟨C, hCfin, hCmax, hDC, hCcap⟩
  have hD_code : IsCode ({w | w ∈ D} : Set (List AB)) :=
    IsCode.subset hCmax.isCode hDC
  have hD_markers : ∀ w ∈ D, nonACount AB.a w = 2 ∨ nonACount AB.a w = 3 := by
    intro w hw
    rw [encodeBinDict, listAll_encodeList, List.all_eq_true] at hall
    have h1 := hall (encodeBinWord w) (List.mem_map.mpr ⟨w, hw, rfl⟩)
    rwa [markers23_iff, countTrueUnary_encodeBinWord] at h1
  exact ⟨D, rfl, hD_code, hD_markers, ⟨C, hCfin, hCmax, hDC, hCcap⟩⟩

/-- `BinaryCap3UDMarkers23FMCInclusion ∈ NP`. -/
theorem binaryCap3UDMarkers23_inNP : InNP BinaryCap3UDMarkers23FMCInclusion := by
  refine ⟨cap3UDMarkers23Verify, cap3WitPoly, isPolyTimeFn_cap3UDMarkers23Verify, fun x => ?_⟩
  constructor
  · rintro ⟨D, rfl, _, hmarkers, hex⟩
    obtain ⟨y, hy_len, hy_v⟩ := cap3Verify_complete D hex
    refine ⟨y, hy_len, ?_⟩
    dsimp [cap3UDMarkers23Verify]
    rw [hy_v, Bool.true_and, pairFst_encodePair, encodeBinDict, listAll_encodeList,
      List.all_eq_true]
    intro b hb
    rcases List.mem_map.mp hb with ⟨w, hw, rfl⟩
    rw [markers23_iff, countTrueUnary_encodeBinWord]
    exact hmarkers w hw
  · rintro ⟨y, _, hy⟩
    exact cap3UDMarkers23Verify_sound x y hy

end Cap3InNP

/-! ## Section 2: 3-Colorability Reduction (`graphToCap3Dict`, `graphToCap3_correct`) -/

/-- Distinct non-dyadic tail `j_v = 3 + 2 * v ≥ 3` assigned to vertex `v`. -/
def graphTail (v : ℕ) : ℕ := 3 + 2 * v

/-- Distinct internal gap `g_k = 3 + 2 * numVerts + 3 * k + 2` assigned to edge `k`. -/
def graphEdgeGap (numVerts k : ℕ) : ℕ := 3 + 2 * numVerts + 3 * k + 2

/-- Strict upper bound `R = 3 + 2 * |V| + 3 * |E|` above all vertex tails and edge gaps. -/
def graphSlotBound (G : GraphInst) : ℕ :=
  3 + 2 * G.numVerts + 3 * G.edges.length

/-- Dyadic exponent `L ≥ 2` such that `graphSlotBound G < 2 ^ L ≤ 8 * graphSlotBound G`. -/
def graphExpL (G : GraphInst) : ℕ :=
  (natToBits (graphSlotBound G)).length + 2

/-- Separation run length `s = 2 ^ L + 1` exceeding all vertex tails, edge gaps, and dyadic tails. -/
def graphS (G : GraphInst) : ℕ :=
  2 ^ graphExpL G + 1

/-- Pure `a`-word `a^k`. -/
def wordA (k : ℕ) : List AB := List.replicate k AB.a

/-- One-marker binary word `a^i b a^j`. -/
def word1 (i j : ℕ) : List AB := wordA i ++ [AB.b] ++ wordA j

/-- Two-marker binary word `a^i b a^g b a^j`. -/
def word2 (i g j : ℕ) : List AB := wordA i ++ [AB.b] ++ wordA g ++ [AB.b] ++ wordA j

/-- Three-marker binary word `a^i b a^g b a^h b a^j`. -/
def word3 (i g h j : ℕ) : List AB :=
  wordA i ++ [AB.b] ++ wordA g ++ [AB.b] ++ wordA h ++ [AB.b] ++ wordA j

/-- Pure-free binary cap-3 dictionary `X_G` reducing 3-colorability of `G` (`sec:cubic-hardness`). -/
def graphToCap3Dict (G : GraphInst) : List (List AB) :=
  let s := graphS G
  let wWords := (List.range (graphExpL G + 1)).map fun k => word3 1 s 0 (2 ^ k)
  let vWords := (List.range G.numVerts).map fun v => word2 3 2 (graphTail v)
  let eWords := (List.finRange G.edges.length).flatMap fun k =>
    let e := G.edges[k]
    let g := graphEdgeGap G.numVerts k.val
    [word2 1 g (graphTail e.1), word2 2 g (graphTail e.2)]
  [AB.b, AB.b, AB.a] :: (wWords ++ vWords ++ eWords)

section GraphCorrectness

private lemma b_ne_a : AB.b ≠ AB.a := by decide

private lemma nonACount_wordA (k : ℕ) : nonACount AB.a (wordA k) = 0 := by
  simp [wordA]

private lemma nonACount_word1 (i j : ℕ) : nonACount AB.a (word1 i j) = 1 := by
  simp [word1, wordA, b_ne_a]

private lemma nonACount_word2 (i g j : ℕ) : nonACount AB.a (word2 i g j) = 2 := by
  simp [word2, wordA, b_ne_a]

private lemma nonACount_word3 (i g h j : ℕ) : nonACount AB.a (word3 i g h j) = 3 := by
  simp [word3, wordA, b_ne_a]

private lemma word1_inj {i₁ i₂ j₁ j₂ : ℕ} (h : word1 i₁ j₁ = word1 i₂ j₂) :
    i₁ = i₂ ∧ j₁ = j₂ := by
  have hb1 : word1 i₁ j₁ = buildWordFromRuns AB.a [i₁, j₁] [AB.b] := by
    simp [word1, wordA, List.append_assoc]
  have hb2 : word1 i₂ j₂ = buildWordFromRuns AB.a [i₂, j₂] [AB.b] := by
    simp [word1, wordA, List.append_assoc]
  have hwr := congrArg (wordRuns AB.a) h
  rw [hb1, hb2,
    wordRuns_buildWordFromRuns AB.a [i₁, j₁] [AB.b] rfl (by simp [b_ne_a]),
    wordRuns_buildWordFromRuns AB.a [i₂, j₂] [AB.b] rfl (by simp [b_ne_a])] at hwr
  cases hwr
  exact ⟨rfl, rfl⟩

private lemma word2_inj {i₁ i₂ g₁ g₂ j₁ j₂ : ℕ} (h : word2 i₁ g₁ j₁ = word2 i₂ g₂ j₂) :
    i₁ = i₂ ∧ g₁ = g₂ ∧ j₁ = j₂ := by
  have hb1 : word2 i₁ g₁ j₁ = buildWordFromRuns AB.a [i₁, g₁, j₁] [AB.b, AB.b] := by
    simp [word2, wordA, List.append_assoc]
  have hb2 : word2 i₂ g₂ j₂ = buildWordFromRuns AB.a [i₂, g₂, j₂] [AB.b, AB.b] := by
    simp [word2, wordA, List.append_assoc]
  have hwr := congrArg (wordRuns AB.a) h
  rw [hb1, hb2,
    wordRuns_buildWordFromRuns AB.a [i₁, g₁, j₁] [AB.b, AB.b] rfl (by simp [b_ne_a]),
    wordRuns_buildWordFromRuns AB.a [i₂, g₂, j₂] [AB.b, AB.b] rfl (by simp [b_ne_a])] at hwr
  cases hwr
  exact ⟨rfl, rfl, rfl⟩

private lemma word3_inj {i₁ i₂ g₁ g₂ h₁ h₂ j₁ j₂ : ℕ}
    (h : word3 i₁ g₁ h₁ j₁ = word3 i₂ g₂ h₂ j₂) :
    i₁ = i₂ ∧ g₁ = g₂ ∧ h₁ = h₂ ∧ j₁ = j₂ := by
  have hb1 : word3 i₁ g₁ h₁ j₁ = buildWordFromRuns AB.a [i₁, g₁, h₁, j₁] [AB.b, AB.b, AB.b] := by
    simp [word3, wordA, List.append_assoc]
  have hb2 : word3 i₂ g₂ h₂ j₂ = buildWordFromRuns AB.a [i₂, g₂, h₂, j₂] [AB.b, AB.b, AB.b] := by
    simp [word3, wordA, List.append_assoc]
  have hwr := congrArg (wordRuns AB.a) h
  rw [hb1, hb2,
    wordRuns_buildWordFromRuns AB.a [i₁, g₁, h₁, j₁] [AB.b, AB.b, AB.b] rfl (by simp [b_ne_a]),
    wordRuns_buildWordFromRuns AB.a [i₂, g₂, h₂, j₂] [AB.b, AB.b, AB.b] rfl (by simp [b_ne_a])] at hwr
  cases hwr
  exact ⟨rfl, rfl, rfl, rfl⟩

private lemma maxARun_word1 (i j : ℕ) : maxARun AB.a (word1 i j) = max i j := by
  dsimp [word1, wordA]
  rw [List.append_assoc, List.singleton_append, maxARun_replicate_append_nonA b_ne_a,
    maxARun_replicate_self]

private lemma maxARun_word2 (i g j : ℕ) : maxARun AB.a (word2 i g j) = max i (max g j) := by
  dsimp [word2, wordA]
  rw [List.append_assoc, List.append_assoc, List.append_assoc, List.singleton_append,
    maxARun_replicate_append_nonA b_ne_a, List.singleton_append,
    maxARun_replicate_append_nonA b_ne_a, maxARun_replicate_self]

private lemma maxARun_word3 (i g h j : ℕ) :
    maxARun AB.a (word3 i g h j) = max i (max g (max h j)) := by
  dsimp [word3, wordA]
  rw [List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc,
    List.append_assoc, List.singleton_append, maxARun_replicate_append_nonA b_ne_a,
    List.singleton_append, maxARun_replicate_append_nonA b_ne_a,
    List.singleton_append, maxARun_replicate_append_nonA b_ne_a, maxARun_replicate_self]

private lemma graphSlotBound_ge3 (G : GraphInst) : 3 ≤ graphSlotBound G := by
  dsimp [graphSlotBound]; omega

private lemma graphExpL_ge2 (G : GraphInst) : 2 ≤ graphExpL G := by
  dsimp [graphExpL]; omega

private lemma graphSlotBound_lt_pow (G : GraphInst) :
    graphSlotBound G < 2 ^ graphExpL G := by
  have h1 : graphSlotBound G < 2 ^ (natToBits (graphSlotBound G)).length := by
    simpa [bitsToNat_natToBits] using bitsToNat_lt_two_pow (natToBits (graphSlotBound G))
  have h2 : 2 ^ (natToBits (graphSlotBound G)).length ≤ 2 ^ graphExpL G :=
    Nat.pow_le_pow_right (by omega) (by dsimp [graphExpL]; omega)
  omega

private lemma graphTail_lt_slotBound {G : GraphInst} {v : ℕ} (hv : v < G.numVerts) :
    graphTail v < graphSlotBound G := by
  dsimp [graphTail, graphSlotBound]; omega

private lemma graphEdgeGap_lt_slotBound {G : GraphInst} {k : ℕ} (hk : k < G.edges.length) :
    graphEdgeGap G.numVerts k < graphSlotBound G := by
  dsimp [graphEdgeGap, graphSlotBound]; omega

private lemma graphTail_ne_pow_two (v k : ℕ) : graphTail v ≠ 2 ^ k := by
  intro h
  dsimp [graphTail] at h
  rcases k with _ | k
  · rw [pow_zero] at h; omega
  · rw [pow_succ'] at h
    omega

private lemma heightBound_graphToCap3Dict_le (G : GraphInst) :
    heightBound AB.a ({w | w ∈ graphToCap3Dict G} : Set (List AB)) ≤ graphS G := by
  rw [heightBound_eq_finHeightBound]
  have hS1 : 1 ≤ graphS G := by
    dsimp [graphS]; have := Nat.one_le_two_pow (n := graphExpL G); omega
  have hbound : ∀ w ∈ graphToCap3Dict G, maxARun AB.a w ≤ graphS G := by
    intro w hw
    have hRlt := graphSlotBound_lt_pow G
    have hL2 := graphExpL_ge2 G
    have h4pow : 4 ≤ 2 ^ graphExpL G := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ graphExpL G := Nat.pow_le_pow_right (by omega) hL2
    dsimp [graphToCap3Dict] at hw
    simp only [List.mem_cons, List.mem_append, List.mem_map, List.mem_range,
      List.mem_flatMap, List.mem_finRange] at hw
    rcases hw with rfl | (⟨k, hk, rfl⟩ | ⟨v, hv, rfl⟩) | ⟨k, _, hk⟩
    · have : [AB.b, AB.b, AB.a] = word2 0 0 1 := by simp [word2, wordA]
      rw [this, maxARun_word2]
      dsimp [graphS]; omega
    · rw [maxARun_word3]
      have hk_pow : 2 ^ k ≤ 2 ^ graphExpL G := Nat.pow_le_pow_right (by omega) (by omega)
      dsimp [graphS]; omega
    · rw [maxARun_word2]
      have hv_lt := graphTail_lt_slotBound hv
      dsimp [graphS]; omega
    · simp only [List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl
      · rw [maxARun_word2]
        have hg := graphEdgeGap_lt_slotBound k.isLt
        have hu : graphTail G.edges[k.val].1 < graphSlotBound G :=
          graphTail_lt_slotBound (G.edges_wf G.edges[k] (List.getElem_mem k.isLt)).1
        dsimp [graphS]; omega
      · rw [maxARun_word2]
        have hg := graphEdgeGap_lt_slotBound k.isLt
        have hv' : graphTail G.edges[k.val].2 < graphSlotBound G :=
          graphTail_lt_slotBound (G.edges_wf G.edges[k] (List.getElem_mem k.isLt)).2.1
        dsimp [graphS]; omega
  have hfold : ∀ (L : List (List AB)) (init : ℕ), init ≤ graphS G →
      (∀ w ∈ L, maxARun AB.a w ≤ graphS G) →
      L.foldl (fun acc w => max acc (maxARun AB.a w)) init ≤ graphS G := by
    intro L
    induction L with
    | nil => intro init h _; exact h
    | cons w ws ih =>
      intro init h hL
      simp only [List.foldl_cons]
      exact ih _ (max_le h (hL w (by simp))) (fun u hu => hL u (by simp [hu]))
  exact hfold (graphToCap3Dict G) 1 hS1 hbound

private lemma bba_eq_word2 : [AB.b, AB.b, AB.a] = word2 0 0 1 := by
  simp [word2, wordA]

private lemma abb_eq_word2 : [AB.a, AB.b, AB.b] = word2 1 0 0 := by
  simp [word2, wordA]

noncomputable def evalPowAB : ℤ[X] →+* FPS AB ℤ :=
  (Polynomial.aeval (FPS.single [AB.a] (1 : ℤ))).toRingHom

private lemma evalPowAB_X_pow (k : ℕ) :
    evalPowAB ((Polynomial.X : ℤ[X]) ^ k) = FPS.single (wordA k) (1 : ℤ) := by
  simp only [evalPowAB, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_pow, Polynomial.aeval_X]
  induction k with
  | zero => simp [wordA]
  | succ k ih =>
    rw [pow_succ', ih, FPS.single_mul_single, one_mul]
    simp [wordA, List.replicate_succ]

private lemma evalPowAB_finsetSum (S : Finset ℕ) :
    evalPowAB (S.sum fun k => (Polynomial.X : ℤ[X]) ^ k) =
      ∑ k ∈ S, FPS.single (wordA k) (1 : ℤ) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => evalPowAB_X_pow k

private lemma evalPowAB_X_sub_one :
    evalPowAB ((Polynomial.X : ℤ[X]) - 1) = FPS.single [AB.a] (1 : ℤ) - 1 := by
  simp [evalPowAB]

private lemma fps_alpha_sub_one_AB :
    (FPS.alpha AB : FPS AB ℤ) - 1 = (FPS.single [AB.a] (1 : ℤ) - 1) + FPS.single [AB.b] (1 : ℤ) := by
  ext w
  simp only [sub_coeff, FPS.alpha_coeff, one_coeff, add_coeff, FPS.single_coeff]
  rcases w with _ | ⟨c, _ | ⟨d, u⟩⟩
  · simp
  · cases c <;> simp
  · simp

private lemma sum_single_coeff_ite {ι : Type*} (S : Finset ι)
    (f : ι → List AB) (hinj : Set.InjOn f S) (w : List AB) :
    (∑ x ∈ S, FPS.single (f x) (1 : ℤ)).coeff w =
      by classical exact if ∃ x ∈ S, f x = w then 1 else 0 := by
  classical
  rw [sum_coeff]
  by_cases hw : ∃ x ∈ S, f x = w
  · obtain ⟨x₀, hx₀, rfl⟩ := hw
    rw [ite_eq_left ⟨x₀, hx₀, rfl⟩, Finset.sum_eq_single x₀]
    · simp
    · intro x hx hne
      rw [FPS.single_coeff, ite_eq_right]
      intro hfx
      exact hne (hinj hx hx₀ hfx.symm)
    · intro hnot; exact absurd hx₀ hnot
  · rw [ite_eq_right hw]
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [FPS.single_coeff, ite_eq_right]
    intro hfx
    exact hw ⟨x, hx, hfx.symm⟩

def gwP (L_set : ℕ → Finset ℕ) : Finset (List AB) :=
  insert [] (({1, 2, 3} : Finset ℕ).biUnion fun i => (L_set i).image fun k => word1 i k)

def gwQ (n : ℕ) (t : ℕ → ℕ) : Finset (List AB) :=
  ((Finset.range n).image wordA) ∪
    ((Finset.range n).biUnion fun j => (Finset.range (t j)).image fun m => word1 m j)

private lemma fps_single_coeff_eq {A : Type*} [DecidableEq A] (w u : List A) :
    (FPS.single w (1 : ℤ)).coeff u = if u = w then 1 else 0 := by
  rw [FPS.single_coeff]
  by_cases h : u = w <;> simp [h]

private lemma gwP_char (L_set : ℕ → Finset ℕ) :
    (FPS.char (gwP L_set : Set (List AB)) : FPS AB ℤ) =
      1 + ∑ i ∈ ({1, 2, 3} : Finset ℕ), ∑ k ∈ L_set i, FPS.single (word1 i k) (1 : ℤ) := by
  ext u
  rw [add_coeff, one_coeff, sum_coeff]
  simp_rw [sum_coeff, fps_single_coeff_eq]
  have hP_char : (FPS.char (gwP L_set : Set (List AB)) : FPS AB ℤ).coeff u =
      if u ∈ gwP L_set then 1 else 0 := by
    rw [FPS.char_coeff]; simp
  rw [hP_char]
  by_cases hu0 : u = []
  · subst hu0
    have hP0 : [] ∈ gwP L_set := Finset.mem_insert_self [] _
    rw [ite_eq_left hP0, ite_eq_left rfl]
    have hzero : (∑ i ∈ ({1, 2, 3} : Finset ℕ), ∑ k ∈ L_set i,
        if [] = word1 i k then (1 : ℤ) else 0) = 0 :=
      Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun k _ =>
        ite_eq_right fun h => by simp [word1] at h
    rw [hzero, add_zero]
  · rw [ite_eq_right hu0, zero_add]
    have hu_mem : u ∈ gwP L_set ↔ ∃ i ∈ ({1, 2, 3} : Finset ℕ), ∃ k ∈ L_set i, word1 i k = u := by
      simp only [gwP, Finset.mem_insert, hu0, false_or, Finset.mem_biUnion, Finset.mem_image]
    by_cases hex : ∃ i ∈ ({1, 2, 3} : Finset ℕ), ∃ k ∈ L_set i, word1 i k = u
    · rw [ite_eq_left (hu_mem.mpr hex)]
      rcases hex with ⟨i₀, hi₀, k₀, hk₀, rfl⟩
      rw [Finset.sum_eq_single i₀]
      · rw [Finset.sum_eq_single k₀]
        · simp
        · intro k _ hkne; rw [ite_eq_right]; intro heq; exact hkne (word1_inj heq).2.symm
        · intro hnot; exact absurd hk₀ hnot
      · intro i _ hine
        refine Finset.sum_eq_zero fun k _ => ?_
        rw [ite_eq_right]; intro heq; exact hine (word1_inj heq).1.symm
      · intro hnot; exact absurd hi₀ hnot
    · rw [ite_eq_right (fun h => hex (hu_mem.mp h))]
      refine (Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun k hk => ?_).symm
      rw [ite_eq_right]; intro heq; exact hex ⟨i, hi, k, hk, heq.symm⟩

private lemma gwQ_char (n : ℕ) (t : ℕ → ℕ) :
    (FPS.char (gwQ n t : Set (List AB)) : FPS AB ℤ) =
      evalPowAB ((Finset.range n).sum fun j => (Polynomial.X : ℤ[X]) ^ j) +
        ∑ j ∈ Finset.range n, ∑ m ∈ Finset.range (t j), FPS.single (word1 m j) (1 : ℤ) := by
  rw [evalPowAB_finsetSum]
  ext v
  rw [add_coeff, sum_coeff, sum_coeff]
  simp_rw [sum_coeff, fps_single_coeff_eq]
  have hQ_char : (FPS.char (gwQ n t : Set (List AB)) : FPS AB ℤ).coeff v =
      if v ∈ gwQ n t then 1 else 0 := by
    rw [FPS.char_coeff]; simp
  rw [hQ_char]
  by_cases hv0 : nonACount AB.a v = 0
  · obtain ⟨r, rfl⟩ := (nonACount_eq_zero_iff_exists_replicate AB.a v).mp hv0
    change (if wordA r ∈ gwQ n t then (1 : ℤ) else 0) =
      (∑ j ∈ Finset.range n, if wordA r = wordA j then (1 : ℤ) else 0) +
      (∑ j ∈ Finset.range n, ∑ m ∈ Finset.range (t j), if wordA r = word1 m j then (1 : ℤ) else 0)
    have hv_mem : wordA r ∈ gwQ n t ↔ r ∈ Finset.range n := by
      simp only [gwQ, Finset.mem_union, Finset.mem_image, Finset.mem_biUnion, Finset.mem_range]
      constructor
      · rintro (⟨j, hj, heq⟩ | ⟨j, _, m, _, heq⟩)
        · have hlen := congrArg List.length heq
          simp only [wordA, List.length_replicate] at hlen; omega
        · exfalso; have hm : AB.b ∈ wordA r := by rw [← heq]; simp [word1]
          exact b_ne_a (List.mem_replicate.mp hm).2
      · intro hr; exact Or.inl ⟨r, hr, rfl⟩
    have hright0 : (∑ j ∈ Finset.range n, ∑ m ∈ Finset.range (t j),
        if wordA r = word1 m j then (1 : ℤ) else 0) = 0 :=
      Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun m _ => ite_eq_right fun heq => by
        have hm : AB.b ∈ wordA r := by rw [heq]; simp [word1]
        exact b_ne_a (List.mem_replicate.mp hm).2
    rw [hright0, add_zero]
    by_cases hr : r ∈ Finset.range n
    · rw [ite_eq_left (hv_mem.mpr hr), Finset.sum_eq_single r]
      · simp [wordA]
      · intro j _ hjne; rw [ite_eq_right]; intro heq
        have hlen := congrArg List.length heq
        simp only [wordA, List.length_replicate] at hlen; exact hjne hlen.symm
      · intro hnot; exact absurd hr hnot
    · rw [ite_eq_right (fun h => hr (hv_mem.mp h))]
      refine (Finset.sum_eq_zero fun j hj => ?_).symm
      rw [ite_eq_right]; intro heq
      have hlen := congrArg List.length heq
      simp only [wordA, List.length_replicate] at hlen; exact hr (hlen ▸ hj)
  · have hleft0 : (∑ j ∈ Finset.range n, if v = wordA j then (1 : ℤ) else 0) = 0 :=
      Finset.sum_eq_zero fun j _ => ite_eq_right fun heq => by
        rw [heq, nonACount_wordA] at hv0; exact hv0 rfl
    rw [hleft0, zero_add]
    have hv_mem : v ∈ gwQ n t ↔ ∃ j ∈ Finset.range n, ∃ m ∈ Finset.range (t j), word1 m j = v := by
      simp only [gwQ, Finset.mem_union, Finset.mem_image, Finset.mem_biUnion, Finset.mem_range]
      constructor
      · rintro (⟨j, _, rfl⟩ | ⟨j, hj, m, hm, rfl⟩)
        · exfalso; rw [nonACount_wordA] at hv0; exact hv0 rfl
        · exact ⟨j, hj, m, hm, rfl⟩
      · rintro ⟨j, hj, m, hm, rfl⟩; exact Or.inr ⟨j, hj, m, hm, rfl⟩
    by_cases hex : ∃ j ∈ Finset.range n, ∃ m ∈ Finset.range (t j), word1 m j = v
    · rw [ite_eq_left (hv_mem.mpr hex)]
      rcases hex with ⟨j₀, hj₀, m₀, hm₀, rfl⟩
      rw [Finset.sum_eq_single j₀]
      · rw [Finset.sum_eq_single m₀]
        · simp
        · intro m _ hmne; rw [ite_eq_right]; intro heq; exact hmne (word1_inj heq).1.symm
        · intro hnot; exact absurd hm₀ hnot
      · intro j _ hjne
        refine Finset.sum_eq_zero fun m _ => ?_
        rw [ite_eq_right]; intro heq; exact hjne (word1_inj heq).2.symm
      · intro hnot; exact absurd hj₀ hnot
    · rw [ite_eq_right (fun h => hex (hv_mem.mp h))]
      refine (Finset.sum_eq_zero fun j hj => Finset.sum_eq_zero fun m hm => ?_).symm
      rw [ite_eq_right]; intro heq; exact hex ⟨j, hj, m, hm, heq.symm⟩

private lemma gwF_decomp (n : ℕ) (t : ℕ → ℕ) (L_set : ℕ → Finset ℕ) :
    (1 + (FPS.char (gwP L_set : Set (List AB)) : FPS AB ℤ) * (FPS.alpha AB - 1) *
        FPS.char (gwQ n t : Set (List AB))) =
      FPS.single (wordA n) (1 : ℤ) +
      ((∑ j ∈ Finset.range n, FPS.single (word1 (t j) j) (1 : ℤ)) +
        ∑ i ∈ ({1, 2, 3} : Finset ℕ), ∑ k ∈ L_set i,
          (FPS.single (word1 i (k + n)) (1 : ℤ) - FPS.single (word1 i k) (1 : ℤ))) +
      ((∑ j ∈ Finset.range n, ∑ m ∈ Finset.range (t j), FPS.single (word2 0 m j) (1 : ℤ)) +
        (∑ i ∈ ({1, 2, 3} : Finset ℕ), ∑ k ∈ L_set i, ∑ j ∈ Finset.range n,
          FPS.single (word2 i (k + t j) j) (1 : ℤ))) +
      (∑ i ∈ ({1, 2, 3} : Finset ℕ), ∑ k ∈ L_set i, ∑ j ∈ Finset.range n,
        ∑ m ∈ Finset.range (t j), FPS.single (word3 i k m j) (1 : ℤ)) := by
  let Q0_fps : FPS AB ℤ := evalPowAB ((Finset.range n).sum fun j => (Polynomial.X : ℤ[X]) ^ j)
  let Q1_fps : FPS AB ℤ := ∑ j ∈ Finset.range n, ∑ m ∈ Finset.range (t j), FPS.single (word1 m j) (1 : ℤ)
  let P1_fps : FPS AB ℤ := ∑ i ∈ ({1, 2, 3} : Finset ℕ), ∑ k ∈ L_set i, FPS.single (word1 i k) (1 : ℤ)
  have hPure : 1 + (FPS.single [AB.a] (1 : ℤ) - 1) * Q0_fps = FPS.single (wordA n) (1 : ℤ) := by
    dsimp [Q0_fps]
    rw [← evalPowAB_X_sub_one, ← map_mul,
      show (Polynomial.X - 1 : ℤ[X]) * (Finset.range n).sum (fun j => Polynomial.X ^ j) =
        Polynomial.X ^ n - 1 from by rw [mul_comm]; exact geom_sum_mul (Polynomial.X : ℤ[X]) n,
      map_sub, map_one, evalPowAB_X_pow]
    abel
  have hRowQ : ∀ j : ℕ,
      FPS.single [AB.b] (1 : ℤ) * FPS.single (wordA j) (1 : ℤ) +
        (FPS.single [AB.a] (1 : ℤ) - 1) *
          (∑ m ∈ Finset.range (t j), FPS.single (word1 m j) (1 : ℤ)) =
      FPS.single (word1 (t j) j) (1 : ℤ) := by
    intro j
    have hsum : (∑ m ∈ Finset.range (t j), FPS.single (word1 m j) (1 : ℤ)) =
        evalPowAB ((Finset.range (t j)).sum fun m => (Polynomial.X : ℤ[X]) ^ m) *
          FPS.single ([AB.b] ++ wordA j) (1 : ℤ) := by
      rw [evalPowAB_finsetSum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [FPS.single_mul_single, one_mul]
      simp [word1, List.append_assoc]
    rw [hsum, ← mul_assoc, ← evalPowAB_X_sub_one, ← map_mul,
      show (Polynomial.X - 1 : ℤ[X]) * (Finset.range (t j)).sum (fun m => Polynomial.X ^ m) =
        Polynomial.X ^ t j - 1 from by rw [mul_comm]; exact geom_sum_mul (Polynomial.X : ℤ[X]) (t j),
      map_sub, map_one, evalPowAB_X_pow, sub_mul, one_mul, FPS.single_mul_single,
      FPS.single_mul_single, one_mul]
    have hw1 : [AB.b] ++ wordA j = word1 0 j := by simp [word1, wordA]
    have hw2 : wordA (t j) ++ ([AB.b] ++ wordA j) = word1 (t j) j := by
      simp [word1, List.append_assoc]
    rw [hw2, hw1]; abel
  have hbQ0_plus_a1Q1 : FPS.single [AB.b] (1 : ℤ) * Q0_fps +
      (FPS.single [AB.a] (1 : ℤ) - 1) * Q1_fps =
      ∑ j ∈ Finset.range n, FPS.single (word1 (t j) j) (1 : ℤ) := by
    dsimp [Q0_fps, Q1_fps]
    rw [evalPowAB_finsetSum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => hRowQ j
  have hP1_a1_Q0 : P1_fps * (FPS.single [AB.a] (1 : ℤ) - 1) * Q0_fps =
      ∑ i ∈ ({1, 2, 3} : Finset ℕ), ∑ k ∈ L_set i,
        (FPS.single (word1 i (k + n)) (1 : ℤ) - FPS.single (word1 i k) (1 : ℤ)) := by
    dsimp [P1_fps, Q0_fps]
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hsplit : FPS.single (word1 i k) (1 : ℤ) =
        FPS.single (wordA i ++ [AB.b]) (1 : ℤ) * evalPowAB ((Polynomial.X : ℤ[X]) ^ k) := by
      rw [evalPowAB_X_pow, FPS.single_mul_single, one_mul]; rfl
    rw [hsplit, mul_assoc, mul_assoc, ← evalPowAB_X_sub_one, ← map_mul, ← map_mul,
      show (Polynomial.X : ℤ[X]) ^ k * ((Polynomial.X - 1) *
          (Finset.range n).sum (fun j => Polynomial.X ^ j)) =
        Polynomial.X ^ (k + n) - Polynomial.X ^ k from by
          have hg := geom_sum_mul (Polynomial.X : ℤ[X]) n
          rw [mul_comm (Polynomial.X - 1 : ℤ[X]), hg, mul_sub, mul_one, pow_add],
      map_sub, evalPowAB_X_pow, evalPowAB_X_pow, mul_sub, FPS.single_mul_single,
      FPS.single_mul_single, one_mul]
    simp [word1, List.append_assoc]
  have hP1_mix : P1_fps * (FPS.single [AB.b] (1 : ℤ) * Q0_fps +
      (FPS.single [AB.a] (1 : ℤ) - 1) * Q1_fps) =
      ∑ i ∈ ({1, 2, 3} : Finset ℕ), ∑ k ∈ L_set i, ∑ j ∈ Finset.range n,
        FPS.single (word2 i (k + t j) j) (1 : ℤ) := by
    rw [hbQ0_plus_a1Q1]
    dsimp [P1_fps]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [FPS.single_mul_single, one_mul]
    congr 1; simp only [word1, word2, wordA, List.replicate_add, List.append_assoc]
  have hP1_b_Q1 : P1_fps * (FPS.single [AB.b] (1 : ℤ) * Q1_fps) =
      ∑ i ∈ ({1, 2, 3} : Finset ℕ), ∑ k ∈ L_set i, ∑ j ∈ Finset.range n,
        ∑ m ∈ Finset.range (t j), FPS.single (word3 i k m j) (1 : ℤ) := by
    dsimp [P1_fps, Q1_fps]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [FPS.single_mul_single, FPS.single_mul_single, one_mul, one_mul]
    congr 1; simp [word1, word3, List.append_assoc]
  have hP0_b_Q1 : FPS.single [AB.b] (1 : ℤ) * Q1_fps =
      ∑ j ∈ Finset.range n, ∑ m ∈ Finset.range (t j), FPS.single (word2 0 m j) (1 : ℤ) := by
    dsimp [Q1_fps]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [FPS.single_mul_single, one_mul]
    simp [word1, word2, wordA]
  calc 1 + (FPS.char (gwP L_set : Set (List AB)) : FPS AB ℤ) * (FPS.alpha AB - 1) *
        FPS.char (gwQ n t : Set (List AB))
      = 1 + (1 + P1_fps) * ((FPS.single [AB.a] 1 - 1) + FPS.single [AB.b] 1) * (Q0_fps + Q1_fps) := by
          rw [gwP_char, gwQ_char, fps_alpha_sub_one_AB]
    _ = (1 + (FPS.single [AB.a] 1 - 1) * Q0_fps) +
        ((FPS.single [AB.b] 1 * Q0_fps + (FPS.single [AB.a] 1 - 1) * Q1_fps) +
          P1_fps * (FPS.single [AB.a] 1 - 1) * Q0_fps) +
        (FPS.single [AB.b] 1 * Q1_fps +
          P1_fps * (FPS.single [AB.b] 1 * Q0_fps + (FPS.single [AB.a] 1 - 1) * Q1_fps)) +
        P1_fps * (FPS.single [AB.b] 1 * Q1_fps) := by
          simp only [add_mul, mul_add, one_mul, mul_assoc]; abel
    _ = _ := by
          rw [hPure, hP1_a1_Q0, hP1_mix, hbQ0_plus_a1Q1, hP1_b_Q1, hP0_b_Q1]

private lemma gwF_layer0 (n : ℕ) (t : ℕ → ℕ) (L_set : ℕ → Finset ℕ) (r : ℕ) :
    (1 + (FPS.char (gwP L_set : Set (List AB)) : FPS AB ℤ) * (FPS.alpha AB - 1) *
        FPS.char (gwQ n t : Set (List AB))).coeff (wordA r) =
      if r = n then 1 else 0 := by
  rw [gwF_decomp]
  simp only [add_coeff, sub_coeff, sum_coeff, fps_single_coeff_eq]
  have hz1 : ∀ i j, wordA r ≠ word1 i j := fun i j h => by
    have hm : AB.b ∈ wordA r := by rw [h]; simp [word1]
    exact b_ne_a (List.mem_replicate.mp hm).2
  have hz2 : ∀ i g j, wordA r ≠ word2 i g j := fun i g j h => by
    have hm : AB.b ∈ wordA r := by rw [h]; simp [word2]
    exact b_ne_a (List.mem_replicate.mp hm).2
  have hz3 : ∀ i g h j, wordA r ≠ word3 i g h j := fun i g h j heq => by
    have hm : AB.b ∈ wordA r := by rw [heq]; simp [word3]
    exact b_ne_a (List.mem_replicate.mp hm).2
  have hs1 : (∑ j ∈ Finset.range n, if wordA r = word1 (t j) j then (1 : ℤ) else 0) = 0 :=
    Finset.sum_eq_zero fun j _ => ite_eq_right (hz1 _ _)
  have hs2 : (∑ i ∈ ({1, 2, 3} : Finset ℕ), ∑ k ∈ L_set i,
      ((if wordA r = word1 i (k + n) then (1 : ℤ) else 0) -
        if wordA r = word1 i k then 1 else 0)) = 0 :=
    Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun k _ => by
      rw [ite_eq_right (hz1 _ _), ite_eq_right (hz1 _ _), sub_zero]
  have hs3 : (∑ j ∈ Finset.range n, ∑ m ∈ Finset.range (t j),
      if wordA r = word2 0 m j then (1 : ℤ) else 0) = 0 :=
    Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun m _ => ite_eq_right (hz2 _ _ _)
  have hs4 : (∑ i ∈ ({1, 2, 3} : Finset ℕ), ∑ k ∈ L_set i, ∑ j ∈ Finset.range n,
      if wordA r = word2 i (k + t j) j then (1 : ℤ) else 0) = 0 :=
    Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun j _ =>
      ite_eq_right (hz2 _ _ _)
  have hs5 : (∑ i ∈ ({1, 2, 3} : Finset ℕ), ∑ k ∈ L_set i, ∑ j ∈ Finset.range n,
      ∑ m ∈ Finset.range (t j), if wordA r = word3 i k m j then (1 : ℤ) else 0) = 0 :=
    Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun k _ =>
      Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun m _ => ite_eq_right (hz3 _ _ _ _)
  rw [hs1, hs2, hs3, hs4, hs5]
  have hrn : (wordA r = wordA n) ↔ r = n :=
    ⟨fun h => by have := congrArg List.length h; simpa [wordA] using this, fun h => h ▸ rfl⟩
  split_ifs with h1 h2 <;> simp_all

private lemma gwF_layer1 (n : ℕ) (t : ℕ → ℕ) (L_set : ℕ → Finset ℕ)
    (hL_inv : ∀ i k, k ∈ L_set i → k < n ∧ t k = i) (i₀ j₀ : ℕ) :
    (1 + (FPS.char (gwP L_set : Set (List AB)) : FPS AB ℤ) * (FPS.alpha AB - 1) *
        FPS.char (gwQ n t : Set (List AB))).coeff (word1 i₀ j₀) = 0 ∨
    (1 + (FPS.char (gwP L_set : Set (List AB)) : FPS AB ℤ) * (FPS.alpha AB - 1) *
        FPS.char (gwQ n t : Set (List AB))).coeff (word1 i₀ j₀) = 1 := by
  rw [gwF_decomp]
  simp only [add_coeff, sub_coeff, sum_coeff, fps_single_coeff_eq]
  have h0 : (if word1 i₀ j₀ = wordA n then (1 : ℤ) else 0) = 0 :=
    ite_eq_right fun h => by
      have hm : AB.b ∈ wordA n := by rw [← h]; simp [word1]
      exact b_ne_a (List.mem_replicate.mp hm).2
  have h2a : (∑ j ∈ Finset.range n, ∑ m ∈ Finset.range (t j),
      if word1 i₀ j₀ = word2 0 m j then (1 : ℤ) else 0) = 0 :=
    Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun m _ => ite_eq_right fun h => by
      have := congrArg (nonACount AB.a) h; rw [nonACount_word1, nonACount_word2] at this; omega
  have h2b : (∑ i ∈ ({1, 2, 3} : Finset ℕ), ∑ k ∈ L_set i, ∑ j ∈ Finset.range n,
      if word1 i₀ j₀ = word2 i (k + t j) j then (1 : ℤ) else 0) = 0 :=
    Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun j _ =>
      ite_eq_right fun h => by
        have := congrArg (nonACount AB.a) h; rw [nonACount_word1, nonACount_word2] at this; omega
  have h3 : (∑ i ∈ ({1, 2, 3} : Finset ℕ), ∑ k ∈ L_set i, ∑ j ∈ Finset.range n,
      ∑ m ∈ Finset.range (t j), if word1 i₀ j₀ = word3 i k m j then (1 : ℤ) else 0) = 0 :=
    Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun j _ =>
      Finset.sum_eq_zero fun m _ => ite_eq_right fun h => by
        have := congrArg (nonACount AB.a) h; rw [nonACount_word1, nonACount_word3] at this; omega
  rw [h0, zero_add, h2a, h2b, add_zero, add_zero, h3, add_zero]
  have hbase : (∑ j ∈ Finset.range n, if word1 i₀ j₀ = word1 (t j) j then (1 : ℤ) else 0) =
      if j₀ < n ∧ t j₀ = i₀ then 1 else 0 := by
    by_cases h : j₀ < n ∧ t j₀ = i₀
    · rw [ite_eq_left h, Finset.sum_eq_single j₀]
      · simp [h.2]
      · intro j _ hjne; rw [ite_eq_right]; intro heq; exact hjne (word1_inj heq).2.symm
      · intro hnot; exact absurd (Finset.mem_range.mpr h.1) hnot
    · rw [ite_eq_right h]
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [ite_eq_right]; intro heq; obtain ⟨hi, hj_eq⟩ := word1_inj heq; subst hj_eq
      exact h ⟨Finset.mem_range.mp hj, hi.symm⟩
  have hshift : (∑ i ∈ ({1, 2, 3} : Finset ℕ), ∑ k ∈ L_set i,
      ((if word1 i₀ j₀ = word1 i (k + n) then (1 : ℤ) else 0) -
        if word1 i₀ j₀ = word1 i k then 1 else 0)) =
      (if i₀ ∈ ({1, 2, 3} : Finset ℕ) ∧ (∃ k ∈ L_set i₀, k + n = j₀) then 1 else 0) -
      (if i₀ ∈ ({1, 2, 3} : Finset ℕ) ∧ j₀ ∈ L_set i₀ then 1 else 0) := by
    simp_rw [Finset.sum_sub_distrib]
    congr 1
    · by_cases hi : i₀ ∈ ({1, 2, 3} : Finset ℕ) ∧ ∃ k ∈ L_set i₀, k + n = j₀
      · rcases hi with ⟨hi₀, k₀, hk₀, hkn⟩
        rw [ite_eq_left ⟨hi₀, k₀, hk₀, hkn⟩, Finset.sum_eq_single i₀]
        · rw [Finset.sum_eq_single k₀]
          · simp [hkn]
          · intro k _ hkne; rw [ite_eq_right]; intro heq; have := (word1_inj heq).2; omega
          · intro hnot; exact absurd hk₀ hnot
        · intro i _ hine
          refine Finset.sum_eq_zero fun k _ => ?_
          rw [ite_eq_right]; intro heq; exact hine (word1_inj heq).1.symm
        · intro hnot; exact absurd hi₀ hnot
      · rw [ite_eq_right hi]
        refine Finset.sum_eq_zero fun i hi_mem => Finset.sum_eq_zero fun k hk => ?_
        rw [ite_eq_right]; intro heq; obtain ⟨rfl, hkn⟩ := word1_inj heq
        exact hi ⟨hi_mem, k, hk, hkn.symm⟩
    · by_cases hi : i₀ ∈ ({1, 2, 3} : Finset ℕ) ∧ j₀ ∈ L_set i₀
      · rw [ite_eq_left hi, Finset.sum_eq_single i₀]
        · rw [Finset.sum_eq_single j₀]
          · simp
          · intro k _ hkne; rw [ite_eq_right]; intro heq; exact hkne (word1_inj heq).2.symm
          · intro hnot; exact absurd hi.2 hnot
        · intro i _ hine
          refine Finset.sum_eq_zero fun k _ => ?_
          rw [ite_eq_right]; intro heq; exact hine (word1_inj heq).1.symm
        · intro hnot; exact absurd hi.1 hnot
      · rw [ite_eq_right hi]
        refine Finset.sum_eq_zero fun i hi_mem => Finset.sum_eq_zero fun k hk => ?_
        rw [ite_eq_right]; intro heq; obtain ⟨rfl, rfl⟩ := word1_inj heq
        exact hi ⟨hi_mem, hk⟩
  rw [hbase, hshift]
  by_cases hjn : j₀ < n
  · have hno_shift : ¬ (i₀ ∈ ({1, 2, 3} : Finset ℕ) ∧ ∃ k ∈ L_set i₀, k + n = j₀) := by
      rintro ⟨_, k, _, hkn⟩; omega
    rw [ite_eq_right hno_shift]
    by_cases hmem : i₀ ∈ ({1, 2, 3} : Finset ℕ) ∧ j₀ ∈ L_set i₀
    · have hti := (hL_inv i₀ j₀ hmem.2).2
      rw [ite_eq_left ⟨hjn, hti⟩, ite_eq_left hmem]; left; ring
    · rw [ite_eq_right hmem, sub_zero]; split_ifs <;> simp
  · have hno_base : ¬ (j₀ < n ∧ t j₀ = i₀) := fun h => hjn h.1
    have hno_mem : ¬ (i₀ ∈ ({1, 2, 3} : Finset ℕ) ∧ j₀ ∈ L_set i₀) := by
      rintro ⟨_, hk⟩; exact hjn (hL_inv i₀ j₀ hk).1
    rw [ite_eq_right hno_base, ite_eq_right hno_mem, zero_add, sub_zero]; split_ifs <;> simp

private lemma gwF_layer2 (n : ℕ) (t : ℕ → ℕ) (L_set : ℕ → Finset ℕ)
    (i₀ g₀ j₀ : ℕ) :
    (1 + (FPS.char (gwP L_set : Set (List AB)) : FPS AB ℤ) * (FPS.alpha AB - 1) *
        FPS.char (gwQ n t : Set (List AB))).coeff (word2 i₀ g₀ j₀) =
      if (i₀ = 0 ∧ j₀ < n ∧ g₀ < t j₀) ∨
         (i₀ ∈ ({1, 2, 3} : Finset ℕ) ∧ j₀ < n ∧ ∃ k ∈ L_set i₀, k + t j₀ = g₀) then 1 else 0 := by
  rw [gwF_decomp]
  simp only [add_coeff, sub_coeff, sum_coeff, fps_single_coeff_eq]
  have h0 : (if word2 i₀ g₀ j₀ = wordA n then (1 : ℤ) else 0) = 0 :=
    ite_eq_right fun h => by
      have := congrArg (nonACount AB.a) h; rw [nonACount_word2, nonACount_wordA] at this; omega
  have h1a : (∑ j ∈ Finset.range n, if word2 i₀ g₀ j₀ = word1 (t j) j then (1 : ℤ) else 0) = 0 :=
    Finset.sum_eq_zero fun j _ => ite_eq_right fun h => by
      have := congrArg (nonACount AB.a) h; rw [nonACount_word2, nonACount_word1] at this; omega
  have h1b : (∑ i ∈ ({1, 2, 3} : Finset ℕ), ∑ k ∈ L_set i,
      ((if word2 i₀ g₀ j₀ = word1 i (k + n) then (1 : ℤ) else 0) -
        if word2 i₀ g₀ j₀ = word1 i k then 1 else 0)) = 0 :=
    Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun k _ => by
      have hne1 : word2 i₀ g₀ j₀ ≠ word1 i (k + n) := fun h => by
        have := congrArg (nonACount AB.a) h; rw [nonACount_word2, nonACount_word1] at this; omega
      have hne2 : word2 i₀ g₀ j₀ ≠ word1 i k := fun h => by
        have := congrArg (nonACount AB.a) h; rw [nonACount_word2, nonACount_word1] at this; omega
      rw [ite_eq_right hne1, ite_eq_right hne2, sub_zero]
  have h3 : (∑ i ∈ ({1, 2, 3} : Finset ℕ), ∑ k ∈ L_set i, ∑ j ∈ Finset.range n,
      ∑ m ∈ Finset.range (t j), if word2 i₀ g₀ j₀ = word3 i k m j then (1 : ℤ) else 0) = 0 :=
    Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun j _ =>
      Finset.sum_eq_zero fun m _ => ite_eq_right fun h => by
        have := congrArg (nonACount AB.a) h; rw [nonACount_word2, nonACount_word3] at this; omega
  rw [h0, h1a, h1b, add_zero, zero_add, h3, add_zero]
  have hs1 : (∑ j ∈ Finset.range n, ∑ m ∈ Finset.range (t j),
      if word2 i₀ g₀ j₀ = word2 0 m j then (1 : ℤ) else 0) =
      if i₀ = 0 ∧ j₀ < n ∧ g₀ < t j₀ then 1 else 0 := by
    by_cases h : i₀ = 0 ∧ j₀ < n ∧ g₀ < t j₀
    · rcases h with ⟨rfl, hj0, hg0⟩
      rw [ite_eq_left ⟨rfl, hj0, hg0⟩, Finset.sum_eq_single j₀]
      · rw [Finset.sum_eq_single g₀]
        · simp
        · intro m _ hmne; rw [ite_eq_right]; intro heq; exact hmne (word2_inj heq).2.1.symm
        · intro hnot; exact absurd (Finset.mem_range.mpr hg0) hnot
      · intro j _ hjne
        refine Finset.sum_eq_zero fun m _ => ?_
        rw [ite_eq_right]; intro heq; exact hjne (word2_inj heq).2.2.symm
      · intro hnot; exact absurd (Finset.mem_range.mpr hj0) hnot
    · rw [ite_eq_right h]
      refine Finset.sum_eq_zero fun j hj => Finset.sum_eq_zero fun m hm => ?_
      rw [ite_eq_right]; intro heq; obtain ⟨rfl, rfl, rfl⟩ := word2_inj heq
      exact h ⟨rfl, Finset.mem_range.mp hj, Finset.mem_range.mp hm⟩
  have hs2 : (∑ i ∈ ({1, 2, 3} : Finset ℕ), ∑ k ∈ L_set i, ∑ j ∈ Finset.range n,
      if word2 i₀ g₀ j₀ = word2 i (k + t j) j then (1 : ℤ) else 0) =
      if i₀ ∈ ({1, 2, 3} : Finset ℕ) ∧ j₀ < n ∧ ∃ k ∈ L_set i₀, k + t j₀ = g₀ then 1 else 0 := by
    by_cases h : i₀ ∈ ({1, 2, 3} : Finset ℕ) ∧ j₀ < n ∧ ∃ k ∈ L_set i₀, k + t j₀ = g₀
    · rcases h with ⟨hi0, hj0, k₀, hk₀, hkg⟩
      rw [ite_eq_left ⟨hi0, hj0, k₀, hk₀, hkg⟩, Finset.sum_eq_single i₀]
      · rw [Finset.sum_eq_single k₀]
        · rw [Finset.sum_eq_single j₀]
          · simp [hkg]
          · intro j _ hjne; rw [ite_eq_right]; intro heq; exact hjne (word2_inj heq).2.2.symm
          · intro hnot; exact absurd (Finset.mem_range.mpr hj0) hnot
        · intro k _ hkne
          refine Finset.sum_eq_zero fun j _ => ?_
          rw [ite_eq_right]; intro heq; obtain ⟨_, hg_eq, rfl⟩ := word2_inj heq; omega
        · intro hnot; exact absurd hk₀ hnot
      · intro i _ hine
        refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun j _ => ?_
        rw [ite_eq_right]; intro heq; exact hine (word2_inj heq).1.symm
      · intro hnot; exact absurd hi0 hnot
    · rw [ite_eq_right h]
      refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun k hk =>
        Finset.sum_eq_zero fun j hj => ?_
      rw [ite_eq_right]; intro heq; obtain ⟨rfl, hkg, rfl⟩ := word2_inj heq
      exact h ⟨hi, Finset.mem_range.mp hj, k, hk, hkg.symm⟩
  rw [hs1, hs2]
  by_cases hc1 : i₀ = 0 ∧ j₀ < n ∧ g₀ < t j₀
  · have hc2 : ¬ (i₀ ∈ ({1, 2, 3} : Finset ℕ) ∧ j₀ < n ∧ ∃ k ∈ L_set i₀, k + t j₀ = g₀) := by
      rintro ⟨hi, _⟩; rw [hc1.1] at hi; simp at hi
    rw [ite_eq_left hc1, ite_eq_right hc2, ite_eq_left (Or.inl hc1)]; ring
  · by_cases hc2 : i₀ ∈ ({1, 2, 3} : Finset ℕ) ∧ j₀ < n ∧ ∃ k ∈ L_set i₀, k + t j₀ = g₀
    · rw [ite_eq_right hc1, ite_eq_left hc2, ite_eq_left (Or.inr hc2)]; ring
    · rw [ite_eq_right hc1, ite_eq_right hc2, ite_eq_right (by rintro (h | h) <;> contradiction)]; ring

private lemma gwF_layer3 (n : ℕ) (t : ℕ → ℕ) (L_set : ℕ → Finset ℕ)
    (i₀ k₀ m₀ j₀ : ℕ) :
    (1 + (FPS.char (gwP L_set : Set (List AB)) : FPS AB ℤ) * (FPS.alpha AB - 1) *
        FPS.char (gwQ n t : Set (List AB))).coeff (word3 i₀ k₀ m₀ j₀) =
      if i₀ ∈ ({1, 2, 3} : Finset ℕ) ∧ k₀ ∈ L_set i₀ ∧ j₀ < n ∧ m₀ < t j₀ then 1 else 0 := by
  rw [gwF_decomp]
  simp only [add_coeff, sub_coeff, sum_coeff, fps_single_coeff_eq]
  have h0 : (if word3 i₀ k₀ m₀ j₀ = wordA n then (1 : ℤ) else 0) = 0 :=
    ite_eq_right fun h => by
      have := congrArg (nonACount AB.a) h; rw [nonACount_word3, nonACount_wordA] at this; omega
  have h1a : (∑ j ∈ Finset.range n, if word3 i₀ k₀ m₀ j₀ = word1 (t j) j then (1 : ℤ) else 0) = 0 :=
    Finset.sum_eq_zero fun j _ => ite_eq_right fun h => by
      have := congrArg (nonACount AB.a) h; rw [nonACount_word3, nonACount_word1] at this; omega
  have h1b : (∑ i ∈ ({1, 2, 3} : Finset ℕ), ∑ k ∈ L_set i,
      ((if word3 i₀ k₀ m₀ j₀ = word1 i (k + n) then (1 : ℤ) else 0) -
        if word3 i₀ k₀ m₀ j₀ = word1 i k then 1 else 0)) = 0 :=
    Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun k _ => by
      have hne1 : word3 i₀ k₀ m₀ j₀ ≠ word1 i (k + n) := fun h => by
        have := congrArg (nonACount AB.a) h; rw [nonACount_word3, nonACount_word1] at this; omega
      have hne2 : word3 i₀ k₀ m₀ j₀ ≠ word1 i k := fun h => by
        have := congrArg (nonACount AB.a) h; rw [nonACount_word3, nonACount_word1] at this; omega
      rw [ite_eq_right hne1, ite_eq_right hne2, sub_zero]
  have h2a : (∑ j ∈ Finset.range n, ∑ m ∈ Finset.range (t j),
      if word3 i₀ k₀ m₀ j₀ = word2 0 m j then (1 : ℤ) else 0) = 0 :=
    Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun m _ => ite_eq_right fun h => by
      have := congrArg (nonACount AB.a) h; rw [nonACount_word3, nonACount_word2] at this; omega
  have h2b : (∑ i ∈ ({1, 2, 3} : Finset ℕ), ∑ k ∈ L_set i, ∑ j ∈ Finset.range n,
      if word3 i₀ k₀ m₀ j₀ = word2 i (k + t j) j then (1 : ℤ) else 0) = 0 :=
    Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun j _ =>
      ite_eq_right fun h => by
        have := congrArg (nonACount AB.a) h; rw [nonACount_word3, nonACount_word2] at this; omega
  rw [h0, h1a, h1b, h2a, h2b, add_zero, zero_add, add_zero, zero_add]
  by_cases h : i₀ ∈ ({1, 2, 3} : Finset ℕ) ∧ k₀ ∈ L_set i₀ ∧ j₀ < n ∧ m₀ < t j₀
  · rcases h with ⟨hi0, hk0, hj0, hm0⟩
    rw [ite_eq_left ⟨hi0, hk0, hj0, hm0⟩, Finset.sum_eq_single i₀]
    · rw [Finset.sum_eq_single k₀]
      · rw [Finset.sum_eq_single j₀]
        · rw [Finset.sum_eq_single m₀]
          · simp
          · intro m _ hmne; rw [ite_eq_right]; intro heq; exact hmne (word3_inj heq).2.2.1.symm
          · intro hnot; exact absurd (Finset.mem_range.mpr hm0) hnot
        · intro j _ hjne
          refine Finset.sum_eq_zero fun m _ => ?_
          rw [ite_eq_right]; intro heq; exact hjne (word3_inj heq).2.2.2.symm
        · intro hnot; exact absurd (Finset.mem_range.mpr hj0) hnot
      · intro k _ hkne
        refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun m _ => ?_
        rw [ite_eq_right]; intro heq; exact hkne (word3_inj heq).2.1.symm
      · intro hnot; exact absurd hk0 hnot
    · intro i _ hine
      refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun j _ =>
        Finset.sum_eq_zero fun m _ => ?_
      rw [ite_eq_right]; intro heq; exact hine (word3_inj heq).1.symm
    · intro hnot; exact absurd hi0 hnot
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun k hk =>
      Finset.sum_eq_zero fun j hj => Finset.sum_eq_zero fun m hm => ?_
    rw [ite_eq_right]; intro heq; obtain ⟨rfl, rfl, rfl, rfl⟩ := word3_inj heq
    exact h ⟨hi, hk, Finset.mem_range.mp hj, Finset.mem_range.mp hm⟩

private lemma graphWitness_completion (n : ℕ) (hn : 1 ≤ n) (t : ℕ → ℕ) (L_set : ℕ → Finset ℕ)
    (hL_inv : ∀ i k, k ∈ L_set i → k < n ∧ t k = i) (X : Set (List AB))
    (hX_sub : ∀ w ∈ X,
      (∃ j < n, ∃ m < t j, w = word2 0 m j) ∨
      (∃ i ∈ ({1, 2, 3} : Finset ℕ), ∃ k ∈ L_set i, ∃ j < n, w = word2 i (k + t j) j) ∨
      (∃ i ∈ ({1, 2, 3} : Finset ℕ), ∃ k ∈ L_set i, ∃ j < n, ∃ m < t j, w = word3 i k m j)) :
    HasCapCompletion AB.a 3 X := by
  classical
  let P_fin := gwP L_set
  let Q_fin := gwQ n t
  let P_fps : FPS AB ℤ := FPS.char (P_fin : Set (List AB))
  let Q_fps : FPS AB ℤ := FPS.char (Q_fin : Set (List AB))
  let F : FPS AB ℤ := 1 + P_fps * (FPS.alpha AB - 1) * Q_fps
  have hP0 : [] ∈ P_fin := Finset.mem_insert_self [] _
  have hQ0 : [] ∈ Q_fin := Finset.mem_union_left _ (Finset.mem_image.mpr
    ⟨0, Finset.mem_range.mpr hn, rfl⟩)
  have hPp : P_fps.IsPoly := FPS.isPoly_char_of_finite P_fin.finite_toSet
  have hQp : Q_fps.IsPoly := FPS.isPoly_char_of_finite Q_fin.finite_toSet
  have hP_deg : nonADeg AB.a P_fps ≤ 1 := by
    refine nonADeg_le_of_forall_nonACount_gt AB.a fun u hu => ?_
    dsimp [P_fps]; rw [FPS.char_coeff, ite_eq_right]
    intro huP
    simp only [Finset.mem_coe, P_fin, gwP, Finset.mem_insert, Finset.mem_biUnion,
      Finset.mem_image] at huP
    rcases huP with rfl | ⟨i, _, k, _, rfl⟩
    · simp at hu
    · rw [nonACount_word1] at hu; omega
  have hQ_deg : nonADeg AB.a Q_fps ≤ 1 := by
    refine nonADeg_le_of_forall_nonACount_gt AB.a fun v hv => ?_
    dsimp [Q_fps]; rw [FPS.char_coeff, ite_eq_right]
    intro hvQ
    simp only [Finset.mem_coe, Q_fin, gwQ, Finset.mem_union, Finset.mem_image,
      Finset.mem_biUnion] at hvQ
    rcases hvQ with ⟨j, _, rfl⟩ | ⟨j, _, m, _, rfl⟩
    · rw [nonACount_wordA] at hv; omega
    · rw [nonACount_word1] at hv; omega
  have hF_deg : nonADeg AB.a (P_fps * (FPS.alpha AB - 1) * Q_fps) ≤ 3 := by
    have h1 := nonADeg_mul_le AB.a (hPp.mul (FPS.isPoly_alpha.sub FPS.isPoly_one)) hQp
    have h2 := nonADeg_mul_le AB.a hPp (FPS.isPoly_alpha.sub FPS.isPoly_one)
    have h3 := nonADeg_alpha_sub_one_le AB.a
    omega
  have hF_01 : ∀ w, F.coeff w = 0 ∨ F.coeff w = 1 := by
    intro w
    rcases lt_or_ge 3 (nonACount AB.a w) with hgt | hle
    · have hwne : w ≠ [] := by intro h; subst h; simp at hgt
      change ((1 : FPS AB ℤ) + P_fps * (FPS.alpha AB - 1) * Q_fps).coeff w = 0 ∨
        ((1 : FPS AB ℤ) + P_fps * (FPS.alpha AB - 1) * Q_fps).coeff w = 1
      rw [add_coeff, one_coeff, ite_eq_right hwne, zero_add,
        coeff_eq_zero_of_nonADeg_lt AB.a
          ((hPp.mul (FPS.isPoly_alpha.sub FPS.isPoly_one)).mul hQp)
          (lt_of_le_of_lt hF_deg hgt)]
      exact Or.inl rfl
    · have hlt4 : nonACount AB.a w < 4 := Nat.lt_succ_of_le hle
      interval_cases hcw : nonACount AB.a w
      · obtain ⟨r, rfl⟩ := (nonACount_eq_zero_iff_exists_replicate AB.a w).mp hcw
        change F.coeff (wordA r) = 0 ∨ F.coeff (wordA r) = 1
        rw [gwF_layer0]; split_ifs <;> simp
      · obtain ⟨i₀, β, j₀, hβ, rfl⟩ := (nonACount_eq_one_iff AB.a w).mp hcw
        have hβb : β = AB.b := by cases β <;> simp_all
        subst hβb; exact gwF_layer1 n t L_set hL_inv i₀ j₀
      · obtain ⟨i₀, β, g₀, γ, j₀, hβ, hγ, rfl⟩ := (nonACount_eq_two_iff AB.a w).mp hcw
        have hβb : β = AB.b := by cases β <;> simp_all
        have hγb : γ = AB.b := by cases γ <;> simp_all
        subst hβb hγb
        change F.coeff (word2 i₀ g₀ j₀) = 0 ∨ F.coeff (word2 i₀ g₀ j₀) = 1
        rw [gwF_layer2]; split_ifs <;> simp
      · obtain ⟨i₀, β, k₀, γ, m₀, δ, j₀, hβ, hγ, hδ, rfl⟩ :=
          (nonACount_eq_three_iff AB.a w).mp hcw
        have hβb : β = AB.b := by cases β <;> simp_all
        have hγb : γ = AB.b := by cases γ <;> simp_all
        have hδb : δ = AB.b := by cases δ <;> simp_all
        subst hβb hγb hδb
        change F.coeff (word3 i₀ k₀ m₀ j₀) = 0 ∨ F.coeff (word3 i₀ k₀ m₀ j₀) = 1
        rw [gwF_layer3]; split_ifs <;> simp
  have hF_cap : ∀ w, F.coeff w = 1 → nonACount AB.a w ≤ 3 := by
    intro w hw1
    by_contra hgt
    have hwne : w ≠ [] := by intro h; subst h; simp at hgt
    have hz : F.coeff w = 0 := by
      change ((1 : FPS AB ℤ) + P_fps * (FPS.alpha AB - 1) * Q_fps).coeff w = 0
      rw [add_coeff, one_coeff, ite_eq_right hwne, zero_add]
      exact coeff_eq_zero_of_nonADeg_lt AB.a
        ((hPp.mul (FPS.isPoly_alpha.sub FPS.isPoly_one)).mul hQp) (by omega)
    omega
  have hF_n : F.coeff (List.replicate n AB.a) = 1 := by
    change F.coeff (wordA n) = 1
    rw [gwF_layer0, ite_eq_left rfl]
  have hF_X : ∀ w ∈ X, F.coeff w = 1 := by
    intro w hw
    rcases hX_sub w hw with
      ⟨j, hj, m, hm, rfl⟩ | ⟨i, hi, k, hk, j, hj, rfl⟩ | ⟨i, hi, k, hk, j, hj, m, hm, rfl⟩
    · rw [gwF_layer2, ite_eq_left (Or.inl ⟨rfl, hj, hm⟩)]
    · rw [gwF_layer2, ite_eq_left (Or.inr ⟨hi, hj, k, hk, rfl⟩)]
    · rw [gwF_layer3, ite_eq_left ⟨hi, hk, hj, hm⟩]
  obtain ⟨C, hCfin, hCmax, hXC, hCcap, _⟩ :=
    char_completion_of_factorization AB.a 3 n X P_fin Q_fin hP0 hQ0 hF_01 hF_X hF_cap hF_n
  exact ⟨C, hCfin, hCmax, hXC, hCcap⟩

/-- Forward direction of `graphToCap3_correct`: any 3-colorable `GraphInst` yields a cap-3
completion of `graphToCap3Dict G` of pure order `graphS G + 1`. -/
private theorem graphToCap3_forward (G : GraphInst)
    (hcol : (G.toSimpleGraph).Colorable 3) :
    HasCapCompletion AB.a 3 ({w | w ∈ graphToCap3Dict G} : Set (List AB)) := by
  classical
  rw [GraphInst.colorable_three_iff] at hcol
  rcases hcol with ⟨χ, hχ⟩
  let R := graphSlotBound G
  let expL := graphExpL G
  let s := graphS G
  let n := s + 1
  have hR_ge3 : 3 ≤ R := graphSlotBound_ge3 G
  have hR_lt_pow : R < 2 ^ expL := graphSlotBound_lt_pow G
  have hs_gt_R : R < s := by change R < 2 ^ expL + 1; omega
  have hV_le_R : 3 + 2 * G.numVerts ≤ R := by dsimp [R, graphSlotBound]; omega
  let isPow2L (j : ℕ) : Bool := (List.range (expL + 1)).any fun e => decide (j = 2 ^ e)
  have hisPow2L_iff : ∀ j, isPow2L j = true ↔ ∃ e ≤ expL, j = 2 ^ e := by
    intro j; simp [isPow2L, List.any_eq_true, List.mem_range]
  let t : ℕ → ℕ := fun j =>
    if j ≤ 2 then 3
    else if j < 3 + 2 * G.numVerts then
      if j % 2 = 1 then
        let v := (j - 3) / 2
        if hv : v < G.numVerts then (χ ⟨v, hv⟩).val else 0
      else if isPow2L j then 1 else 0
    else if j < R then
      let k := (j - (3 + 2 * G.numVerts)) / 3
      if hk : k < G.edges.length then
        let e := G.edges[k]
        let g := graphEdgeGap G.numVerts k
        let hu : e.1 < G.numVerts := (G.edges_wf e (List.getElem_mem hk)).1
        let hv : e.2 < G.numVerts := (G.edges_wf e (List.getElem_mem hk)).2.1
        if j = g - (χ ⟨e.1, hu⟩).val then 1
        else if j = g - (χ ⟨e.2, hv⟩).val then 2
        else if isPow2L j then 1 else 0
      else 0
    else if j = s ∨ isPow2L j then 1
    else 0
  have ht_1 : t 1 = 3 := by simp [t]
  have ht_tail : ∀ v : Fin G.numVerts, t (graphTail v.val) = (χ v).val := by
    intro v
    dsimp [t]
    rw [ite_eq_right (by dsimp [graphTail]; omega), ite_eq_left (by dsimp [graphTail]; omega),
      ite_eq_left (by dsimp [graphTail]; omega)]
    simp [show (graphTail v.val - 3) / 2 = v.val from by dsimp [graphTail]; omega, v.isLt]
  have ht_edge_src : ∀ k : Fin G.edges.length,
      let e := G.edges[k]
      let hu : e.1 < G.numVerts := (G.edges_wf e (List.getElem_mem k.isLt)).1
      t (graphEdgeGap G.numVerts k.val - (χ ⟨e.1, hu⟩).val) = 1 := by
    intro k e hu
    let j := graphEdgeGap G.numVerts k.val - (χ ⟨e.1, hu⟩).val
    have h1lt := (χ ⟨e.1, hu⟩).isLt
    have hj_ge : 3 + 2 * G.numVerts ≤ j := by dsimp [j, graphEdgeGap]; omega
    have hj_lt : j < R := by dsimp [j, graphEdgeGap, R, graphSlotBound]; omega
    have hk_eq : (j - (3 + 2 * G.numVerts)) / 3 = k.val := by dsimp [j, graphEdgeGap]; omega
    change t j = 1
    dsimp [t]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hj_lt]
    simp only [hk_eq, k.isLt, ↓reduceDIte]
    have hself : j = graphEdgeGap G.numVerts k.val -
        (χ ⟨G.edges[k.val].1, (G.edges_wf _ (List.getElem_mem k.isLt)).1⟩).val := rfl
    rw [ite_eq_left hself]
  have ht_edge_dst : ∀ k : Fin G.edges.length,
      let e := G.edges[k]
      let hv : e.2 < G.numVerts := (G.edges_wf e (List.getElem_mem k.isLt)).2.1
      t (graphEdgeGap G.numVerts k.val - (χ ⟨e.2, hv⟩).val) = 2 := by
    intro k e hv
    let hu : e.1 < G.numVerts := (G.edges_wf e (List.getElem_mem k.isLt)).1
    let j := graphEdgeGap G.numVerts k.val - (χ ⟨e.2, hv⟩).val
    have h1lt := (χ ⟨e.1, hu⟩).isLt
    have h2lt := (χ ⟨e.2, hv⟩).isLt
    have hne_col : χ ⟨e.1, hu⟩ ≠ χ ⟨e.2, hv⟩ := hχ e (List.getElem_mem k.isLt) hu hv
    have hge5 : 5 ≤ graphEdgeGap G.numVerts k.val := by dsimp [graphEdgeGap]; omega
    have he1 : (χ ⟨G.edges[k.val].1, (G.edges_wf _ (List.getElem_mem k.isLt)).1⟩).val =
        (χ ⟨e.1, hu⟩).val := rfl
    have hne_j : j ≠ graphEdgeGap G.numVerts k.val -
        (χ ⟨G.edges[k.val].1, (G.edges_wf _ (List.getElem_mem k.isLt)).1⟩).val := by
      intro heq
      rw [he1] at heq
      exact hne_col (Fin.ext (by dsimp [j] at heq; omega))
    have hself : j = graphEdgeGap G.numVerts k.val -
        (χ ⟨G.edges[k.val].2, (G.edges_wf _ (List.getElem_mem k.isLt)).2.1⟩).val := rfl
    have hj_ge : 3 + 2 * G.numVerts ≤ j := by dsimp [j, graphEdgeGap]; omega
    have hj_lt : j < R := by dsimp [j, graphEdgeGap, R, graphSlotBound]; omega
    have hk_eq : (j - (3 + 2 * G.numVerts)) / 3 = k.val := by dsimp [j, graphEdgeGap]; omega
    change t j = 2
    dsimp [t]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hj_lt]
    simp only [hk_eq, k.isLt, ↓reduceDIte]
    rw [ite_eq_right hne_j, ite_eq_left hself]
  have ht_s : t s = 1 := by
    dsimp [t]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (Or.inl rfl)]
  have ht_dyadic_pos : ∀ e ≤ expL, 1 ≤ t (2 ^ e) := by
    intro e he
    have hdy : isPow2L (2 ^ e) = true := (hisPow2L_iff (2 ^ e)).mpr ⟨e, he, rfl⟩
    have heven : ¬ 2 ^ e ≤ 2 → 2 ^ e % 2 = 0 := by
      intro hgt2; rcases e with _ | e'
      · simp at hgt2
      · rw [pow_succ']; omega
    dsimp [t]
    by_cases h1 : 2 ^ e ≤ 2
    · rw [ite_eq_left h1]; omega
    · rw [ite_eq_right h1]
      by_cases h2 : 2 ^ e < 3 + 2 * G.numVerts
      · rw [ite_eq_left h2, ite_eq_right (by have := heven h1; omega), ite_eq_left hdy]
      · rw [ite_eq_right h2]
        by_cases h5 : 2 ^ e < R
        · have hk : (2 ^ e - (3 + 2 * G.numVerts)) / 3 < G.edges.length := by
            dsimp [R, graphSlotBound] at h5; omega
          rw [ite_eq_left h5, dite_eq_left hk]
          split_ifs <;> simp
        · rw [ite_eq_right h5, ite_eq_left (Or.inr hdy)]
  have hs_eq : s = 2 ^ expL + 1 := rfl
  let L_1 : Finset ℕ := insert s ((Finset.univ : Finset (Fin G.edges.length)).image fun (k : Fin G.edges.length) =>
    let e := G.edges[k]
    let hu : e.1 < G.numVerts := (G.edges_wf e (List.getElem_mem k.isLt)).1
    graphEdgeGap G.numVerts k.val - (χ ⟨e.1, hu⟩).val)
  let L_2 : Finset ℕ := (Finset.univ : Finset (Fin G.edges.length)).image fun (k : Fin G.edges.length) =>
    let e := G.edges[k]
    let hv : e.2 < G.numVerts := (G.edges_wf e (List.getElem_mem k.isLt)).2.1
    graphEdgeGap G.numVerts k.val - (χ ⟨e.2, hv⟩).val
  let L_3 : Finset ℕ := (Finset.univ : Finset (Fin G.numVerts)).image fun v =>
    2 - (χ v).val
  let L_set : ℕ → Finset ℕ
    | 1 => L_1
    | 2 => L_2
    | 3 => L_3
    | _ => ∅
  have hL_inv : ∀ i k, k ∈ L_set i → k < n ∧ t k = i := by
    intro i k hk
    rcases i with _ | _ | _ | _ | i
    · simp [L_set] at hk
    · simp only [L_set, L_1, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hk
      rcases hk with rfl | ⟨eIdx, rfl⟩
      · exact ⟨by dsimp [n]; omega, ht_s⟩
      · have hlt : graphEdgeGap G.numVerts eIdx.val -
            (χ ⟨G.edges[eIdx].1, (G.edges_wf _ (List.getElem_mem eIdx.isLt)).1⟩).val < R := by
          dsimp [graphEdgeGap, R, graphSlotBound]; omega
        exact ⟨by dsimp [n]; omega, ht_edge_src eIdx⟩
    · simp only [L_set, L_2, Finset.mem_image, Finset.mem_univ, true_and] at hk
      rcases hk with ⟨eIdx, rfl⟩
      have hlt : graphEdgeGap G.numVerts eIdx.val -
          (χ ⟨G.edges[eIdx].2, (G.edges_wf _ (List.getElem_mem eIdx.isLt)).2.1⟩).val < R := by
        dsimp [graphEdgeGap, R, graphSlotBound]; omega
      exact ⟨by dsimp [n]; omega, ht_edge_dst eIdx⟩
    · simp only [L_set, L_3, Finset.mem_image, Finset.mem_univ, true_and] at hk
      rcases hk with ⟨v, rfl⟩
      refine ⟨by dsimp [n]; have := (χ v).isLt; omega, ?_⟩
      have hv_lt3 := (χ v).isLt
      have h012 : 2 - (χ v).val = 0 ∨ 2 - (χ v).val = 1 ∨ 2 - (χ v).val = 2 := by omega
      rcases h012 with h | h | h <;> rw [h] <;> simp [t]
    · simp [L_set] at hk
  refine graphWitness_completion n (by dsimp [n]; omega) t L_set hL_inv {w | w ∈ graphToCap3Dict G} ?_
  intro w hw
  simp only [Set.mem_ofPred_eq, graphToCap3Dict, List.mem_cons, List.mem_append, List.mem_map,
    List.mem_range, List.mem_flatMap, List.mem_finRange] at hw
  rcases hw with rfl | (⟨e, he, rfl⟩ | ⟨v, hv, rfl⟩) | ⟨k, _, hk⟩
  · left
    refine ⟨1, by dsimp [n]; omega, 0, by rw [ht_1]; omega, bba_eq_word2⟩
  · right; right
    have he_le : e ≤ expL := Nat.lt_succ_iff.mp he
    have hpow_lt : 2 ^ e < n := by
      have h1 : 2 ^ e ≤ 2 ^ expL := Nat.pow_le_pow_right (by omega) he_le
      dsimp [n]; omega
    exact ⟨1, by simp, s, by simp [L_set, L_1], 2 ^ e, hpow_lt, 0, ht_dyadic_pos e he_le, rfl⟩
  · right; left
    have htail_lt : graphTail v < n := lt_trans (graphTail_lt_slotBound hv) (by dsimp [n]; omega)
    refine ⟨3, by simp, 2 - (χ ⟨v, hv⟩).val, ?_, graphTail v, htail_lt, ?_⟩
    · simp only [L_set, L_3, Finset.mem_image, Finset.mem_univ, true_and]; exact ⟨⟨v, hv⟩, rfl⟩
    · rw [ht_tail ⟨v, hv⟩]; have := (χ ⟨v, hv⟩).isLt; congr 1; omega
  · simp only [List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl
    · right; left
      have hu := (G.edges_wf G.edges[k] (List.getElem_mem k.isLt)).1
      have htail_lt : graphTail G.edges[k].1 < n :=
        lt_trans (graphTail_lt_slotBound hu) (by dsimp [n]; omega)
      refine ⟨1, by simp, graphEdgeGap G.numVerts k.val - (χ ⟨G.edges[k].1, hu⟩).val,
        ?_, graphTail G.edges[k].1, htail_lt, ?_⟩
      · simp only [L_set, L_1, Finset.mem_insert, Finset.mem_image]
        right; exact ⟨k, Finset.mem_univ k, rfl⟩
      · rw [ht_tail ⟨G.edges[k].1, hu⟩]; have := (χ ⟨G.edges[k].1, hu⟩).isLt
        dsimp [graphEdgeGap]; congr 1; omega
    · right; left
      have hv := (G.edges_wf G.edges[k] (List.getElem_mem k.isLt)).2.1
      have htail_lt : graphTail G.edges[k].2 < n :=
        lt_trans (graphTail_lt_slotBound hv) (by dsimp [n]; omega)
      refine ⟨2, by simp, graphEdgeGap G.numVerts k.val - (χ ⟨G.edges[k].2, hv⟩).val,
        ?_, graphTail G.edges[k].2, htail_lt, ?_⟩
      · simp only [L_set, L_2, Finset.mem_image]; exact ⟨k, Finset.mem_univ k, rfl⟩
      · rw [ht_tail ⟨G.edges[k].2, hv⟩]; have := (χ ⟨G.edges[k].2, hv⟩).isLt
        dsimp [graphEdgeGap]; congr 1; omega

private lemma mem_graphToCap3Dict_bba (G : GraphInst) :
    [AB.b, AB.b, AB.a] ∈ graphToCap3Dict G := by
  simp [graphToCap3Dict]

private lemma mem_graphToCap3Dict_W (G : GraphInst) {k : ℕ} (hk : k ≤ graphExpL G) :
    word3 1 (graphS G) 0 (2 ^ k) ∈ graphToCap3Dict G := by
  simp only [graphToCap3Dict, List.mem_cons, List.mem_append, List.mem_map, List.mem_range]
  right; left; left
  exact ⟨k, Nat.lt_succ_of_le hk, rfl⟩

private lemma mem_graphToCap3Dict_vert (G : GraphInst) {v : ℕ} (hv : v < G.numVerts) :
    word2 3 2 (graphTail v) ∈ graphToCap3Dict G := by
  simp only [graphToCap3Dict, List.mem_cons, List.mem_append, List.mem_map, List.mem_range]
  right; left; right
  exact ⟨v, hv, rfl⟩

private lemma mem_graphToCap3Dict_edge1 (G : GraphInst) {k : ℕ} (hk : k < G.edges.length) :
    word2 1 (graphEdgeGap G.numVerts k) (graphTail G.edges[k].1) ∈ graphToCap3Dict G := by
  simp only [graphToCap3Dict, List.mem_cons, List.mem_append, List.mem_flatMap, List.mem_finRange]
  right; right
  exact ⟨⟨k, hk⟩, trivial, by simp⟩

private lemma mem_graphToCap3Dict_edge2 (G : GraphInst) {k : ℕ} (hk : k < G.edges.length) :
    word2 2 (graphEdgeGap G.numVerts k) (graphTail G.edges[k].2) ∈ graphToCap3Dict G := by
  simp only [graphToCap3Dict, List.mem_cons, List.mem_append, List.mem_flatMap, List.mem_finRange]
  right; right
  exact ⟨⟨k, hk⟩, trivial, by simp⟩

private lemma graph_no_unary_right {C : Set (List AB)} {k m : ℕ}
    (cf : CubicFactorization AB AB.a C) (hW1 : word3 1 k m 1 ∈ C)
    (he0 : nonADeg AB.a (FPS.char (cf.Q : Set (List AB)) : FPS AB ℤ) = 0) : False := by
  obtain ⟨u, _, hP0_eq, hQ0_eq, hC_iff, _⟩ := UnaryRightData.ofCubicFactorization cf he0
  have hW1_u := (hC_iff (word3 1 k m 1)).mp hW1
  dsimp [UnaryRightData.memWord] at hW1_u
  rw [nonACount_word3] at hW1_u
  rcases hW1_u with ⟨i, β, k', γ, m', δ, j, hβ, hγ, hδ, heq, hmP2, hjQ⟩
  have hb1 : β = AB.b := by cases β <;> simp_all
  have hb2 : γ = AB.b := by cases γ <;> simp_all
  have hb3 : δ = AB.b := by cases δ <;> simp_all
  subst hb1 hb2 hb3
  have heq' : word3 1 k m 1 = word3 i k' m' j := by
    simpa [word3, wordA, List.append_assoc] using heq
  obtain ⟨rfl, rfl, rfl, rfl⟩ := word3_inj heq'
  have h1Q : 1 ∈ cf.Q₀ := hQ0_eq ▸ hjQ
  have hP1 : k ∈ u.P₁_row 1 AB.b := ((u.mem_P₂_row_iff b_ne_a b_ne_a m).mp hmP2).1
  have h1P : 1 ∈ cf.P₀ := hP0_eq ▸ ((u.mem_P₁_row_iff b_ne_a k).mp hP1).1
  exact cf.interval_fact.not_one_mem_both cf.horder_pos ⟨h1P, h1Q⟩

private lemma graph_no_left_anchored {C : Set (List AB)} {s : ℕ}
    (bc : BalancedChart AB AB.a)
    (hmem : ∀ w : List AB, w ∈ List.reverse '' C ↔ bc.memWord w)
    (hW1 : word3 1 s 0 1 ∈ C) (hbba : [AB.b, AB.b, AB.a] ∈ C) : False := by
  have hW1_rev : word3 1 0 s 1 ∈ List.reverse '' C :=
    ⟨word3 1 s 0 1, hW1, by simp [word3, wordA, List.reverse_replicate, List.append_assoc]⟩
  have hW1_bc := (hmem _).mp hW1_rev
  dsimp [BalancedChart.memWord] at hW1_bc
  rw [nonACount_word3] at hW1_bc
  rcases hW1_bc with ⟨i, β, k, γ, m, δ, j, hβ, hγ, hδ, heq, hC3⟩
  have hb1 : β = AB.b := by cases β <;> simp_all
  have hb2 : γ = AB.b := by cases γ <;> simp_all
  have hb3 : δ = AB.b := by cases δ <;> simp_all
  subst hb1 hb2 hb3
  have heq' : word3 1 0 s 1 = word3 i k m j := by
    simpa [word3, wordA, List.append_assoc] using heq
  obtain ⟨rfl, rfl, rfl, rfl⟩ := word3_inj heq'
  have h1Q : 1 ∈ bc.Q₀ := ((bc.mem_Q₁_col_iff b_ne_a s).mp hC3.2).1
  have h0Q : 0 ∈ bc.Q₀ := bc.interval_fact.zero_mem_right bc.horder_pos
  have h1nP : 1 ∉ bc.P₀ := fun h1P =>
    bc.interval_fact.not_one_mem_both bc.horder_pos ⟨h1P, h1Q⟩
  have habb_rev : word2 1 0 0 ∈ List.reverse '' C :=
    ⟨[AB.b, AB.b, AB.a], hbba, by simp [word2, wordA]⟩
  have habb_bc := (hmem _).mp habb_rev
  dsimp [BalancedChart.memWord] at habb_bc
  rw [nonACount_word2] at habb_bc
  rcases habb_bc with ⟨i, β, k, γ, j, hβ, hγ, heq, hC2⟩
  have hb1 : β = AB.b := by cases β <;> simp_all
  have hb2 : γ = AB.b := by cases γ <;> simp_all
  subst hb1 hb2
  have heq' : word2 1 0 0 = word2 i k j := by
    simpa [word2, wordA, List.append_assoc] using heq
  obtain ⟨rfl, rfl, rfl⟩ := word2_inj heq'
  let L : Polynomial ℤ := (bc.P₁_row 1 AB.b).sum fun k => Polynomial.X ^ k
  let M : Polynomial ℤ := (bc.Q₁_col AB.b 0).sum fun m => Polynomial.X ^ m
  let E : Polynomial ℤ :=
    (if 1 ∈ bc.P₀ then M else 0) + (if 0 ∈ bc.Q₀ then L else 0) + (Polynomial.X - 1) * L * M
  have hgap := bc.eq_gap_poly (i := 1) (j := 0) b_ne_a b_ne_a
  change (0 ∉ bc.Q₀ → E = 0) ∧
    (0 ∈ bc.Q₀ → 1 ∈ bc.P₀ → (Polynomial.X ^ bc.order - 1) * E =
      ((bc.T AB.b 0).sum fun t => Polynomial.X ^ t) *
        ((bc.V AB.b 1).sum fun v => Polynomial.X ^ v) -
        (Finset.range bc.order).sum fun t => Polynomial.X ^ t) ∧
    (0 ∈ bc.Q₀ → 1 ∉ bc.P₀ → (Polynomial.X ^ bc.order - 1) * E =
      ((bc.T AB.b 0).sum fun t => Polynomial.X ^ t) *
        ((bc.V AB.b 1).sum fun v => Polynomial.X ^ v) -
        ((bc.T AB.b 0).sum fun t => Polynomial.X ^ t) *
          ((bc.Q₀).sum fun q => Polynomial.X ^ q)) ∧
    (∀ k : ℕ, E.coeff k = 0 ∨ E.coeff k = 1) ∧
    (∀ k : ℕ, E.coeff k = 1 ↔ bc.C₂_cell 1 AB.b k AB.b 0) at hgap
  have hE0 : E.coeff 0 = 1 := (hgap.2.2.2.2 0).mpr hC2
  have hpoly0 := congrArg (fun f : Polynomial ℤ => f.coeff 0) (hgap.2.2.1 h0Q h1nP)
  have hord_ne0 : bc.order ≠ 0 := Nat.ne_of_gt bc.horder_pos
  have hXord0 : (Polynomial.X ^ bc.order - (1 : Polynomial ℤ)).coeff 0 = -1 := by
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, AddMonoidAlgebra.coeff_one_zero,
      ite_eq_right hord_ne0.symm]
    norm_num
  have hLHS : ((Polynomial.X ^ bc.order - 1) * E).coeff 0 = -1 := by
    rw [Polynomial.mul_coeff_zero, hXord0, hE0]
    norm_num
  have coeff_finset_sum_zero : ∀ S : Finset ℕ,
      (S.sum fun t => (Polynomial.X : Polynomial ℤ) ^ t).coeff 0 = if 0 ∈ S then 1 else 0 :=
    fun S => by
      simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow, eq_comm (a := 0)]
      rw [Finset.sum_ite_eq']
  rw [hLHS, Polynomial.coeff_sub, Polynomial.mul_coeff_zero, Polynomial.mul_coeff_zero,
    coeff_finset_sum_zero, coeff_finset_sum_zero, coeff_finset_sum_zero, ite_eq_left h0Q] at hpoly0
  have h0T : 0 ∈ bc.T AB.b 0 := by
    by_contra hnot; simp [hnot] at hpoly0
  have h0nV : 0 ∉ bc.V AB.b 1 := by
    intro hmemV; simp [h0T, hmemV] at hpoly0
  have h1T : 1 ∈ bc.T AB.b 0 := by
    by_contra h1nT; exact h0nV (bc.oneout_fixed b_ne_a 1 h0Q h1nT)
  have hcoll := (bc.T_comp b_ne_a h0Q).2 0 h0T 1 h1Q 1 h1T 0 h0Q (by simp)
  omega

private lemma graph_word_decode (bc : BalancedChart AB AB.a)
    (hi_nP : 1 ∉ bc.P₀ ∧ 2 ∉ bc.P₀ ∧ 3 ∉ bc.P₀)
    {i g ℓ : ℕ} (hi : i ∈ ({1, 2, 3} : Finset ℕ))
    (hg_ord : g < bc.order) (hℓQ : ℓ ∈ bc.Q₀)
    (hw_bc : bc.memWord (word2 i g ℓ)) :
    ∃ x ∈ bc.T AB.b ℓ, x ≤ g ∧ i ∈ bc.T AB.b (g - x) := by
  have hi_notP : i ∉ bc.P₀ := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl <;> tauto
  dsimp [BalancedChart.memWord] at hw_bc
  rw [nonACount_word2] at hw_bc
  rcases hw_bc with ⟨i', β, g', γ, ℓ', hβ, hγ, heq, hC2⟩
  have hb1 : β = AB.b := by cases β <;> simp_all
  have hb2 : γ = AB.b := by cases γ <;> simp_all
  subst hb1 hb2
  have heq' : word2 i g ℓ = word2 i' g' ℓ' := by
    simpa [word2, wordA, List.append_assoc] using heq
  obtain ⟨rfl, rfl, rfl⟩ := word2_inj heq'
  rcases hC2 with ⟨_, t, ht, v, hv, htv_mod, htv_lt, himp⟩
  obtain ⟨t', ht', b₀, hb₀, htb_mod, htb_le⟩ := himp hi_notP
  have htb_lt : t' + b₀ < bc.order := lt_of_le_of_lt htb_le hg_ord
  rw [Nat.mod_eq_of_lt htb_lt, Nat.mod_eq_of_lt hg_ord] at htb_mod
  have htb_eq : t' + b₀ = g := htb_mod
  have hb₀_nV : b₀ ∉ bc.V AB.b i := by
    intro hb₀V
    have hTV := IsLiftedComplement.pair_comp bc.horder_pos bc.interval_fact
      (bc.T_comp b_ne_a hℓQ) (bc.V_comp b_ne_a i)
    have hmod' : (v + t) % bc.order = (b₀ + t') % bc.order := by
      rw [add_comm v t, add_comm b₀ t', htv_mod, htb_eq]
    obtain ⟨rfl, rfl⟩ := hTV.2 v hv t ht b₀ hb₀V t' ht' hmod'
    omega
  have hiT : i ∈ bc.T AB.b b₀ := by
    by_contra hinT
    exact hb₀_nV (bc.oneout_fixed b_ne_a i hb₀ hinT)
  have hb₀_eq : b₀ = g - t' := by omega
  rw [hb₀_eq] at hiT
  exact ⟨t', ht', by omega, hiT⟩

/-- Backward direction of `graphToCap3_correct`: any cap-3 completion of `graphToCap3Dict G`
forces a proper 3-coloring of `G`. -/
private theorem graphToCap3_backward (G : GraphInst)
    (hex : HasCapCompletion AB.a 3 ({w | w ∈ graphToCap3Dict G} : Set (List AB))) :
    (G.toSimpleGraph).Colorable 3 := by
  classical
  let X : Set (List AB) := {w | w ∈ graphToCap3Dict G}
  have hXfin : X.Finite := List.finite_toSet (graphToCap3Dict G)
  obtain ⟨n, hn1, hn2H, C, hCfin, hCmax, hXC, hCcap, hnC⟩ := thm_order AB.a hXfin hex
  have hH_le : heightBound AB.a X ≤ graphS G := heightBound_graphToCap3Dict_le G
  have hn_le : n ≤ 2 * graphS G := le_trans hn2H (by omega)
  obtain ⟨cf⟩ := lem_structure AB.a hCmax hCfin hCcap
  have hcf_ord : cf.order = n := ((cf.pure_mem_iff n).mp hnC).symm
  have hW1_mem : word3 1 (graphS G) 0 1 ∈ C :=
    hXC (mem_graphToCap3Dict_W G (Nat.zero_le _))
  have hWpow_mem : ∀ k ≤ graphExpL G, word3 1 (graphS G) 0 (2 ^ k) ∈ C :=
    fun k hk => hXC (mem_graphToCap3Dict_W G hk)
  have h_bba_mem : [AB.b, AB.b, AB.a] ∈ C :=
    hXC (mem_graphToCap3Dict_bba G)
  have hdeg_sum := cf.deg_sum_le
  have he_ne0 : nonADeg AB.a (FPS.char (cf.Q : Set (List AB)) : FPS AB ℤ) ≠ 0 :=
    fun he0 => graph_no_unary_right cf hW1_mem he0
  have hd_ne0 : nonADeg AB.a (FPS.char (cf.P : Set (List AB)) : FPS AB ℤ) ≠ 0 := by
    intro hd0
    have hQ0R : nonADeg AB.a (FPS.char (cf.reverse.Q : Set (List AB)) : FPS AB ℤ) = 0 := by
      rw [cf.nonADeg_reverse_Q, hd0]
    have hW1_rev : word3 1 0 (graphS G) 1 ∈ List.reverse '' C :=
      ⟨word3 1 (graphS G) 0 1, hW1_mem, by simp [word3, wordA, List.reverse_replicate, List.append_assoc]⟩
    exact graph_no_unary_right cf.reverse hW1_rev hQ0R
  have hPd : nonADeg AB.a (FPS.char (cf.P : Set (List AB)) : FPS AB ℤ) ≤ 1 := by omega
  have hQd : nonADeg AB.a (FPS.char (cf.Q : Set (List AB)) : FPS AB ℤ) ≤ 1 := by omega
  have hchart : ∃ bc : BalancedChart AB AB.a, bc.order = n ∧ ∀ w : List AB, w ∈ C ↔ bc.memWord w := by
    rcases lem_chart cf hPd hQd with ⟨bc, hord, _, _, hmem⟩ | ⟨bc, _, _, _, hmem⟩
    · exact ⟨bc, hord.trans hcf_ord, hmem⟩
    · exact absurd (graph_no_left_anchored bc hmem hW1_mem h_bba_mem) False.elim
  rcases hchart with ⟨bc, hbc_ord, hbc_mem⟩
  have h1nP : 1 ∉ bc.P₀ := by
    have h_bba_bc := (hbc_mem [AB.b, AB.b, AB.a]).mp h_bba_mem
    dsimp [BalancedChart.memWord] at h_bba_bc
    rw [bba_eq_word2, nonACount_word2] at h_bba_bc
    rcases h_bba_bc with ⟨i, β, k, γ, j, hβ, hγ, heq, hC2⟩
    have hb1 : β = AB.b := by cases β <;> simp_all
    have hb2 : γ = AB.b := by cases γ <;> simp_all
    subst hb1 hb2
    have heq' : word2 0 0 1 = word2 i k j := by simpa [word2, wordA, List.append_assoc] using heq
    obtain ⟨rfl, rfl, rfl⟩ := word2_inj heq'
    exact fun h1P => bc.interval_fact.not_one_mem_both bc.horder_pos ⟨h1P, hC2.1⟩
  have hpowQ : ∀ k ≤ graphExpL G, 2 ^ k ∈ bc.Q₀ := by
    intro k hk
    have hW_bc := (hbc_mem (word3 1 (graphS G) 0 (2 ^ k))).mp (hWpow_mem k hk)
    dsimp [BalancedChart.memWord] at hW_bc
    rw [nonACount_word3] at hW_bc
    rcases hW_bc with ⟨i, β, g, γ, m, δ, j, hβ, hγ, hδ, heq, hC3⟩
    have hb1 : β = AB.b := by cases β <;> simp_all
    have hb2 : γ = AB.b := by cases γ <;> simp_all
    have hb3 : δ = AB.b := by cases δ <;> simp_all
    subst hb1 hb2 hb3
    have heq' : word3 1 (graphS G) 0 (2 ^ k) = word3 i g m j := by
      simpa [word3, wordA, List.append_assoc] using heq
    obtain ⟨rfl, rfl, rfl, rfl⟩ := word3_inj heq'
    exact ((bc.mem_Q₁_col_iff b_ne_a 0).mp hC3.2).1
  have hdyadic := intervalFact_dyadic_Q0 bc.horder_pos
    (le_trans (by decide : 1 ≤ 2) (graphExpL_ge2 G)) bc.interval_fact
    (by rw [hbc_ord]; simpa [graphS] using hn_le) h1nP hpowQ
  have hR_lt_order : graphSlotBound G < bc.order := by
    have h1 := graphSlotBound_lt_pow G
    rcases hdyadic with ⟨_, _, hge⟩ | ⟨_, _, heq⟩ <;> omega
  have hrangeQ : ∀ y < graphSlotBound G, y ∈ bc.Q₀ := by
    intro y hy
    have h1 := graphSlotBound_lt_pow G
    rcases hdyadic with ⟨_, hQeq, _⟩ | ⟨_, hQeq, _⟩
    · rw [hQeq, Finset.mem_range]; omega
    · rw [hQeq, Finset.mem_range]; omega
  have h123nP : 1 ∉ bc.P₀ ∧ 2 ∉ bc.P₀ ∧ 3 ∉ bc.P₀ := by
    have h2L : 4 ≤ 2 ^ graphExpL G := by
      have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (graphExpL_ge2 G)
      omega
    rcases hdyadic with ⟨hPeq, _, _⟩ | ⟨hPeq, _, _⟩
    · rw [hPeq]; simp
    · rw [hPeq]; simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have hT_uniq : ∀ {ℓ : ℕ}, ℓ ∈ bc.Q₀ →
      ∀ {x y : ℕ}, x ∈ bc.T AB.b ℓ → y ∈ bc.T AB.b ℓ →
        x < graphSlotBound G → y < graphSlotBound G → x = y := by
    intro ℓ hℓ x y hx hy hxR hyR
    have h0Q : 0 ∈ bc.Q₀ := bc.interval_fact.zero_mem_right bc.horder_pos
    wlog hxy : x ≤ y generalizing x y
    · exact (this hy hx hyR hxR (le_of_not_ge hxy)).symm
    have hdiffQ : y - x ∈ bc.Q₀ := hrangeQ (y - x) (by omega)
    have hmod : (x + (y - x)) % bc.order = (y + 0) % bc.order := by congr 1; omega
    exact ((bc.T_comp b_ne_a hℓ).2 x hx (y - x) hdiffQ y hy 0 h0Q hmod).1
  have hvert_exists : ∀ v : Fin G.numVerts, ∃ x : Fin 3, x.val ∈ bc.T AB.b (graphTail v.val) := by
    intro v
    have htail_lt := graphTail_lt_slotBound v.isLt
    have h2_lt : 2 < graphSlotBound G := lt_of_lt_of_le (by omega) (graphSlotBound_ge3 G)
    have hwC : word2 3 2 (graphTail v.val) ∈ C := hXC (mem_graphToCap3Dict_vert G v.isLt)
    obtain ⟨x, hx, hxle, _⟩ := graph_word_decode bc h123nP (by simp)
      (lt_trans h2_lt hR_lt_order) (hrangeQ _ htail_lt) ((hbc_mem _).mp hwC)
    exact ⟨⟨x, by omega⟩, hx⟩
  choose χ hχ_mem using hvert_exists
  rw [GraphInst.colorable_three_iff]
  refine ⟨χ, fun e he hu hv => ?_⟩
  rcases List.mem_iff_getElem.mp he with ⟨k, hk, he_eq⟩
  have hg_lt : graphEdgeGap G.numVerts k < graphSlotBound G := graphEdgeGap_lt_slotBound hk
  have hu_lt : graphTail e.1 < graphSlotBound G := graphTail_lt_slotBound hu
  have hv_lt : graphTail e.2 < graphSlotBound G := graphTail_lt_slotBound hv
  have hw1_C : word2 1 (graphEdgeGap G.numVerts k) (graphTail e.1) ∈ C := by
    rw [← he_eq]; exact hXC (mem_graphToCap3Dict_edge1 G hk)
  have hw2_C : word2 2 (graphEdgeGap G.numVerts k) (graphTail e.2) ∈ C := by
    rw [← he_eq]; exact hXC (mem_graphToCap3Dict_edge2 G hk)
  obtain ⟨xu, hxu, hxule, h1T⟩ := graph_word_decode bc h123nP (by simp)
    (lt_trans hg_lt hR_lt_order) (hrangeQ _ hu_lt) ((hbc_mem _).mp hw1_C)
  obtain ⟨xv, hxv, hxvle, h2T⟩ := graph_word_decode bc h123nP (by simp)
    (lt_trans hg_lt hR_lt_order) (hrangeQ _ hv_lt) ((hbc_mem _).mp hw2_C)
  have hxu_eq : xu = (χ ⟨e.1, hu⟩).val :=
    hT_uniq (hrangeQ _ hu_lt) hxu (hχ_mem ⟨e.1, hu⟩) (lt_of_le_of_lt hxule hg_lt)
      (lt_of_lt_of_le (χ ⟨e.1, hu⟩).isLt (graphSlotBound_ge3 G))
  have hxv_eq : xv = (χ ⟨e.2, hv⟩).val :=
    hT_uniq (hrangeQ _ hv_lt) hxv (hχ_mem ⟨e.2, hv⟩) (lt_of_le_of_lt hxvle hg_lt)
      (lt_of_lt_of_le (χ ⟨e.2, hv⟩).isLt (graphSlotBound_ge3 G))
  rw [hxu_eq] at h1T
  rw [hxv_eq] at h2T
  intro hcol_eq
  have hsub_eq : graphEdgeGap G.numVerts k - (χ ⟨e.1, hu⟩).val =
      graphEdgeGap G.numVerts k - (χ ⟨e.2, hv⟩).val := by rw [hcol_eq]
  rw [hsub_eq] at h1T
  set y := graphEdgeGap G.numVerts k - (χ ⟨e.2, hv⟩).val
  have hyQ : y ∈ bc.Q₀ := hrangeQ y (by omega)
  have h12 := hT_uniq hyQ h1T h2T
    (lt_of_lt_of_le (by omega) (graphSlotBound_ge3 G))
    (lt_of_lt_of_le (by omega) (graphSlotBound_ge3 G))
  omega

/-- Exact correctness of `graphToCap3Dict`: `G` is 3-colorable iff `graphToCap3Dict G`
admits a finite maximal binary code completion of marker cap at most `3`. -/
theorem graphToCap3_correct (G : GraphInst) :
    (G.toSimpleGraph).Colorable 3 ↔
      HasCapCompletion AB.a 3 ({w | w ∈ graphToCap3Dict G} : Set (List AB)) :=
  ⟨graphToCap3_forward G, graphToCap3_backward G⟩

/-- Every word in `graphToCap3Dict G` has marker degree `2` or `3`. -/
theorem graphToCap3Dict_markers (G : GraphInst) :
    ∀ w ∈ graphToCap3Dict G, nonACount AB.a w = 2 ∨ nonACount AB.a w = 3 := by
  intro w hw
  dsimp [graphToCap3Dict] at hw
  simp only [List.mem_cons, List.mem_append, List.mem_map, List.mem_range,
    List.mem_flatMap, List.mem_finRange] at hw
  rcases hw with rfl | (⟨k, _, rfl⟩ | ⟨v, _, rfl⟩) | ⟨k, _, hk⟩
  · left; rw [bba_eq_word2, nonACount_word2]
  · right; rw [nonACount_word3]
  · left; rw [nonACount_word2]
  · simp only [List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl <;> exact Or.inl (nonACount_word2 _ _ _)

private lemma append_b_wordA_inj {u₁ u₂ : List AB} {t₁ t₂ : ℕ}
    (h : u₁ ++ [AB.b] ++ wordA t₁ = u₂ ++ [AB.b] ++ wordA t₂) :
    u₁ = u₂ ∧ t₁ = t₂ := by
  have hrev := congrArg List.reverse h
  simp only [List.reverse_append, List.reverse_cons, wordA, List.reverse_replicate,
    List.append_assoc, List.singleton_append] at hrev
  have ht : t₁ = t₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hget := congrArg (fun l : List AB => l[t₁]?) hrev
      have hl1 : t₁ < (List.replicate t₁ AB.a ++ AB.b :: u₁.reverse).length := by simp
      have hl2 : t₁ < (List.replicate t₂ AB.a ++ AB.b :: u₂.reverse).length := by simp; omega
      rw [List.getElem?_eq_getElem hl1, List.getElem?_eq_getElem hl2] at hget
      have hg1 : (List.replicate t₁ AB.a ++ AB.b :: u₁.reverse)[t₁] = AB.b := by
        rw [List.getElem_append_right (by simp)]; simp
      have hg2 : (List.replicate t₂ AB.a ++ AB.b :: u₂.reverse)[t₁] = AB.a := by
        rw [List.getElem_append_left (by simp [hlt])]; simp
      rw [hg1, hg2] at hget
      exact b_ne_a (Option.some.inj hget)
    · have hget := congrArg (fun l : List AB => l[t₂]?) hrev
      have hl1 : t₂ < (List.replicate t₁ AB.a ++ AB.b :: u₁.reverse).length := by simp; omega
      have hl2 : t₂ < (List.replicate t₂ AB.a ++ AB.b :: u₂.reverse).length := by simp
      rw [List.getElem?_eq_getElem hl1, List.getElem?_eq_getElem hl2] at hget
      have hg1 : (List.replicate t₁ AB.a ++ AB.b :: u₁.reverse)[t₂] = AB.a := by
        rw [List.getElem_append_left (by simp [hlt])]; simp
      have hg2 : (List.replicate t₂ AB.a ++ AB.b :: u₂.reverse)[t₂] = AB.b := by
        rw [List.getElem_append_right (by simp)]; simp
      rw [hg1, hg2] at hget
      exact b_ne_a (Option.some.inj hget).symm
  subst ht
  have hu_rev : u₁.reverse = u₂.reverse := (List.cons.inj (List.append_cancel_left hrev)).2
  exact ⟨List.reverse_injective hu_rev, rfl⟩

private lemma graphToCap3Dict_decomp (G : GraphInst) {w : List AB} (hw : w ∈ graphToCap3Dict G) :
    ∃ p : List AB, ∃ g t : ℕ,
      w = p ++ [AB.b] ++ wordA g ++ [AB.b] ++ wordA t ∧ t < graphS G ∧
      ((w = [AB.b, AB.b, AB.a] ∧ p = [] ∧ g = 0 ∧ t = 1) ∨
       (∃ k ≤ graphExpL G, w = word3 1 (graphS G) 0 (2 ^ k) ∧
         p = wordA 1 ++ [AB.b] ++ wordA (graphS G) ∧ g = 0 ∧ t = 2 ^ k) ∨
       (∃ v < G.numVerts, w = word2 3 2 (graphTail v) ∧ p = wordA 3 ∧ g = 2 ∧ t = graphTail v) ∨
       (∃ k : Fin G.edges.length, w = word2 1 (graphEdgeGap G.numVerts k.val) (graphTail G.edges[k].1) ∧
         p = wordA 1 ∧ g = graphEdgeGap G.numVerts k.val ∧ t = graphTail G.edges[k].1) ∨
       (∃ k : Fin G.edges.length, w = word2 2 (graphEdgeGap G.numVerts k.val) (graphTail G.edges[k].2) ∧
         p = wordA 2 ∧ g = graphEdgeGap G.numVerts k.val ∧ t = graphTail G.edges[k].2)) := by
  have hRlt := graphSlotBound_lt_pow G
  have hL2 := graphExpL_ge2 G
  have h4pow : 4 ≤ 2 ^ graphExpL G := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ graphExpL G := Nat.pow_le_pow_right (by omega) hL2
  dsimp [graphToCap3Dict] at hw
  simp only [List.mem_cons, List.mem_append, List.mem_map, List.mem_range,
    List.mem_flatMap, List.mem_finRange] at hw
  rcases hw with rfl | (⟨k, hk, rfl⟩ | ⟨v, hv, rfl⟩) | ⟨k, _, hk⟩
  · refine ⟨[], 0, 1, by simp [wordA], by dsimp [graphS]; omega, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩
  · have hk_le : k ≤ graphExpL G := Nat.lt_succ_iff.mp hk
    have hpow_le : 2 ^ k ≤ 2 ^ graphExpL G := Nat.pow_le_pow_right (by omega) hk_le
    refine ⟨wordA 1 ++ [AB.b] ++ wordA (graphS G), 0, 2 ^ k,
      by simp [word3, List.append_assoc], by dsimp [graphS]; omega,
      Or.inr (Or.inl ⟨k, hk_le, rfl, rfl, rfl, rfl⟩)⟩
  · have hv_lt := graphTail_lt_slotBound hv
    refine ⟨wordA 3, 2, graphTail v, by simp [word2, List.append_assoc],
      by dsimp [graphS]; omega, Or.inr (Or.inr (Or.inl ⟨v, hv, rfl, rfl, rfl, rfl⟩))⟩
  · simp only [List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl
    · have hu_lt : graphTail G.edges[k.val].1 < graphSlotBound G :=
        graphTail_lt_slotBound (G.edges_wf G.edges[k] (List.getElem_mem k.isLt)).1
      refine ⟨wordA 1, graphEdgeGap G.numVerts k.val, graphTail G.edges[k].1,
        by simp [word2, List.append_assoc], by dsimp [graphS]; omega,
        Or.inr (Or.inr (Or.inr (Or.inl ⟨k, rfl, rfl, rfl, rfl⟩)))⟩
    · have hv_lt : graphTail G.edges[k.val].2 < graphSlotBound G :=
        graphTail_lt_slotBound (G.edges_wf G.edges[k] (List.getElem_mem k.isLt)).2.1
      refine ⟨wordA 2, graphEdgeGap G.numVerts k.val, graphTail G.edges[k].2,
        by simp [word2, List.append_assoc], by dsimp [graphS]; omega,
        Or.inr (Or.inr (Or.inr (Or.inr ⟨k, rfl, rfl, rfl, rfl⟩)))⟩

private lemma graphToCap3Dict_last_eq (G : GraphInst)
    {us₁ us₂ : List (List AB)} {x₁ x₂ : List AB}
    (hus1 : ∀ w ∈ us₁, w ∈ graphToCap3Dict G)
    (hus2 : ∀ w ∈ us₂, w ∈ graphToCap3Dict G)
    (hx1 : x₁ ∈ graphToCap3Dict G) (hx2 : x₂ ∈ graphToCap3Dict G)
    (hflat : us₁.flatten ++ x₁ = us₂.flatten ++ x₂) : x₁ = x₂ := by
  have hno_s_suffix : ∀ (us vs : List (List AB)),
      (∀ w ∈ us, w ∈ graphToCap3Dict G) →
      us.flatten = vs.flatten ++ (wordA 1 ++ [AB.b] ++ wordA (graphS G)) → False := by
    intro us vs hus hsf
    cases us using List.reverseRecOn with
    | nil => simp at hsf
    | append_singleton us' y =>
      obtain ⟨py, gy, ty, hy_eq, hty_lt, _⟩ := graphToCap3Dict_decomp G (hus y (by simp))
      simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil] at hsf
      rw [hy_eq] at hsf
      have hsf' : (us'.flatten ++ py ++ [AB.b] ++ wordA gy) ++ [AB.b] ++ wordA ty =
          (vs.flatten ++ wordA 1) ++ [AB.b] ++ wordA (graphS G) := by
        simpa [List.append_assoc] using hsf
      have hty_eq := (append_b_wordA_inj hsf').2
      omega
  obtain ⟨p₁, g₁, t₁, hx1_eq, _, hs1⟩ := graphToCap3Dict_decomp G hx1
  obtain ⟨p₂, g₂, t₂, hx2_eq, _, hs2⟩ := graphToCap3Dict_decomp G hx2
  rw [hx1_eq, hx2_eq] at hflat
  have hflat1 : (us₁.flatten ++ p₁ ++ [AB.b] ++ wordA g₁) ++ [AB.b] ++ wordA t₁ =
      (us₂.flatten ++ p₂ ++ [AB.b] ++ wordA g₂) ++ [AB.b] ++ wordA t₂ := by
    simpa [List.append_assoc] using hflat
  obtain ⟨hflat2, ht_eq⟩ := append_b_wordA_inj hflat1
  have hflat2' : (us₁.flatten ++ p₁) ++ [AB.b] ++ wordA g₁ =
      (us₂.flatten ++ p₂) ++ [AB.b] ++ wordA g₂ := by
    simpa [List.append_assoc] using hflat2
  obtain ⟨hp_eq, hg_eq⟩ := append_b_wordA_inj hflat2'
  rcases hs1 with ⟨hw1, hp1, rfl, rfl⟩ |
    ⟨k₁, hk1, hw1, hp1, rfl, rfl⟩ |
    ⟨v₁, hv1, hw1, hp1, rfl, rfl⟩ |
    ⟨k₁, hw1, hp1, rfl, rfl⟩ |
    ⟨k₁, hw1, hp1, rfl, rfl⟩ <;>
  rcases hs2 with ⟨hw2, hp2, rfl, rfl⟩ |
    ⟨k₂, hk2, hw2, hp2, rfl, rfl⟩ |
    ⟨v₂, hv2, hw2, hp2, rfl, rfl⟩ |
    ⟨k₂, hw2, hp2, rfl, rfl⟩ |
    ⟨k₂, hw2, hp2, rfl, rfl⟩ <;>
  (try dsimp [graphEdgeGap] at hg_eq) <;>
  (try omega)
  · rw [hw1, hw2]
  · exact False.elim (hno_s_suffix us₁ us₂ hus1 (by simpa [hp1, hp2] using hp_eq))
  · exact False.elim (hno_s_suffix us₂ us₁ hus2 (by simpa [hp1, hp2] using hp_eq.symm))
  · have hk_eq : k₁ = k₂ := Nat.pow_right_injective (by norm_num : 2 > 1) ht_eq
    rw [hw1, hw2, hk_eq]
  · have hv_eq : v₁ = v₂ := by dsimp [graphTail] at ht_eq; omega
    rw [hw1, hw2, hv_eq]
  · have hk_eq : k₁ = k₂ := Fin.ext (by omega)
    rw [hw1, hw2, hk_eq]
  · have hk_eq : k₁ = k₂ := Fin.ext (by omega)
    subst hk_eq
    have hwf : G.edges[k₁].1 < G.edges[k₁].2 := (G.edges_wf G.edges[k₁] (by simp)).2.2
    simp only [Fin.getElem_fin, graphTail] at ht_eq hwf; omega
  · have hk_eq : k₁ = k₂ := Fin.ext (by omega)
    subst hk_eq
    have hwf : G.edges[k₁].1 < G.edges[k₁].2 := (G.edges_wf G.edges[k₁] (by simp)).2.2
    simp only [Fin.getElem_fin, graphTail] at ht_eq hwf; omega
  · have hk_eq : k₁ = k₂ := Fin.ext (by omega)
    rw [hw1, hw2, hk_eq]

/-- The dictionary `graphToCap3Dict G` is a uniquely decodable code for every graph `G`
(including non-3-colorable `G`). -/
theorem graphToCap3Dict_isCode (G : GraphInst) :
    IsCode ({w | w ∈ graphToCap3Dict G} : Set (List AB)) := by
  have hne : ∀ w ∈ graphToCap3Dict G, w ≠ [] := by
    intro w hw hnil
    obtain ⟨p, g, t, hw_eq, _, _⟩ := graphToCap3Dict_decomp G hw
    have hm : AB.b ∈ w := by rw [hw_eq]; simp
    rw [hnil] at hm
    simp at hm
  refine ⟨hne, ?_⟩
  intro ws₁
  induction ws₁ using List.reverseRecOn with
  | nil =>
    intro ws₂ _ h2 heq
    cases ws₂ using List.reverseRecOn with
    | nil => rfl
    | append_singleton us₂ x₂ =>
      simp only [List.flatten_nil, List.flatten_append, List.flatten_cons, List.append_nil] at heq
      have hx2 : x₂ ≠ [] := hne x₂ (h2 x₂ (by simp))
      exact absurd (List.append_eq_nil_iff.mp heq.symm).2 hx2
  | append_singleton us₁ x₁ ih =>
    intro ws₂ h1 h2 heq
    cases ws₂ using List.reverseRecOn with
    | nil =>
      simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil] at heq
      have hx1 : x₁ ≠ [] := hne x₁ (h1 x₁ (by simp))
      exact absurd (List.append_eq_nil_iff.mp heq).2 hx1
    | append_singleton us₂ x₂ =>
      simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil] at heq
      have hus1 : ∀ w ∈ us₁, w ∈ graphToCap3Dict G := fun w hw => h1 w (by simp [hw])
      have hus2 : ∀ w ∈ us₂, w ∈ graphToCap3Dict G := fun w hw => h2 w (by simp [hw])
      have hx1 : x₁ ∈ graphToCap3Dict G := h1 x₁ (by simp)
      have hx2 : x₂ ∈ graphToCap3Dict G := h2 x₂ (by simp)
      have hlast := graphToCap3Dict_last_eq G hus1 hus2 hx1 hx2 heq
      subst hlast
      have hus_eq := ih us₂ hus1 hus2 (List.append_cancel_right heq)
      rw [hus_eq]


end GraphCorrectness

/-! ## Section 3: Polynomial-Time Reduction, `binaryCap3_npHard`, and `binaryCap3_npComplete` -/

section Cap3Reduction

private lemma encodeList_inj : Function.Injective encodeList := by
  intro L₁ L₂ h
  have hlen : L₁.length = L₂.length := by
    simpa [listLength_encodeList, bitsToNat_natToBits] using
      congrArg (bitsToNat ∘ listLength) h
  apply List.ext_getElem hlen
  intro i hi₁ hi₂
  have hget := congrArg (fun z => listGetNat z (natToBits i)) h
  simpa [listGetNat_encodeList, hi₁, hi₂] using hget

private lemma encodeGraph_injective : Function.Injective encodeGraph := by
  intro G₁ G₂ h
  simp only [encodeGraph] at h
  have hfst := congrArg pairFst h
  have hsnd := congrArg pairSnd h
  simp only [pairFst_encodePair, pairSnd_encodePair] at hfst hsnd
  have hn : G₁.numVerts = G₂.numVerts := by
    have := congrArg List.length hfst
    simpa using this
  have hed_bits : G₁.edges.map (fun e => encodePair (natToBits e.1) (natToBits e.2)) =
      G₂.edges.map (fun e => encodePair (natToBits e.1) (natToBits e.2)) :=
    encodeList_inj hsnd
  have hed : G₁.edges = G₂.edges := by
    have hlen : G₁.edges.length = G₂.edges.length := by
      have := congrArg List.length hed_bits
      simpa using this
    apply List.ext_getElem hlen
    intro i hi₁ hi₂
    have hi_bits := congrArg (fun l => l[i]?) hed_bits
    simp only [List.getElem?_map, List.getElem?_eq_getElem hi₁, List.getElem?_eq_getElem hi₂,
      Option.map_some, Option.some.injEq] at hi_bits
    have he1 := congrArg (bitsToNat ∘ pairFst) hi_bits
    have he2 := congrArg (bitsToNat ∘ pairSnd) hi_bits
    simp only [Function.comp_def, pairFst_encodePair, pairSnd_encodePair,
      bitsToNat_natToBits] at he1 he2
    exact Prod.ext he1 he2
  cases G₁
  cases G₂
  simp only [GraphInst.mk.injEq] at *
  exact ⟨hn, hed⟩

private lemma pow2Unary_reverse_tail_replicate (k : ℕ) :
    (pow2Unary (List.replicate k true)).reverse.tail = encodeBinWord (wordA k) := by
  rw [pow2Unary_eq, List.length_replicate, natToBits_two_pow, List.reverse_append,
    List.reverse_cons, List.reverse_nil, List.nil_append, List.reverse_replicate,
    List.cons_append, List.tail_cons]
  simp [encodeBinWord, wordA, abToBool]

private lemma two_pow_natToBits_length_le {R : ℕ} (hR : 1 ≤ R) :
    2 ^ (natToBits R).length ≤ 2 * R := by
  have hlt : R < 2 ^ (natToBits R).length := by
    simpa [bitsToNat_natToBits] using bitsToNat_lt_two_pow (natToBits R)
  have hpos : 1 ≤ (natToBits R).length := by
    by_contra h0
    have hlen0 : (natToBits R).length = 0 := by omega
    rw [hlen0, pow_zero] at hlt
    omega
  have hge : 2 ^ ((natToBits R).length - 1) ≤ R := by
    by_contra hlt'
    have hlen_le := natToBits_length_le ((natToBits R).length - 1) R (by omega)
    omega
  rw [show (natToBits R).length = ((natToBits R).length - 1) + 1 by omega, pow_succ']
  omega

private lemma listFlatMapWithEnv_encodeList_eq (f : List Bool → List Bool)
    (g : List Bool → List (List Bool)) (env : List Bool) (L : List (List Bool))
    (h : ∀ x ∈ L, f (encodePair env x) = encodeList (g x)) :
    listFlatMapWithEnv f (encodePair env (encodeList L)) = encodeList (L.flatMap g) := by
  rw [listFlatMapWithEnv, listMapWithEnv_encodeList]
  have hm : L.map (fun x => f (encodePair env x)) = (L.map g).map encodeList := by
    rw [List.map_map]
    exact List.map_congr_left h
  rw [hm, listFlatten_encodeList]
  rfl

private lemma finRange_flatMap_eq_range_flatMap {α : Type*} (m : ℕ) (f : Fin m → List α)
    (g : ℕ → List α) (hfg : ∀ i : Fin m, f i = g i.val) :
    (List.finRange m).flatMap f = (List.range m).flatMap g := by
  induction m generalizing g with
  | zero => simp
  | succ m ih =>
    have hrange : ∀ k, List.range (k + 1) = 0 :: (List.range k).map Nat.succ := by
      intro k
      induction k with
      | zero => rfl
      | succ k ihk =>
        rw [List.range_succ, ihk, List.cons_append]
        congr 1
        rw [← ihk, List.range_succ, List.map_append]
        rfl
    rw [List.finRange_succ, hrange m, List.flatMap_cons, List.flatMap_cons,
      List.flatMap_map, List.flatMap_map, hfg 0]
    congr 1
    exact ih (fun i => f i.succ) (fun k => g (k + 1)) (fun i => hfg i.succ)

noncomputable def graphCap3UR (x : List Bool) : List Bool :=
  let uN := pairFst x
  let edgesBits := pairSnd x
  let uM := natToUnaryBounded (encodePair edgesBits (listLength edgesBits))
  [true, true, true] ++ uN ++ uN ++ uM ++ uM ++ uM

private lemma isPolyTimeFn_graphCap3UR : IsPolyTimeFn graphCap3UR := by
  have huN : IsPolyTimeFn pairFst := IsPolyTimeFn.fst
  have hed : IsPolyTimeFn pairSnd := IsPolyTimeFn.snd
  have huM := hed.natToUnaryBounded hed.listLength
  have hall := ((((((IsPolyTimeFn.const [true, true, true]).append huN).append huN).append
    huM).append huM).append huM)
  convert hall using 1
  ext x
  simp only [graphCap3UR]

noncomputable def graphCap3UExpL (uR : List Bool) : List Bool :=
  [true, true] ++ List.replicate (unaryToNat uR).length true

private lemma isPolyTimeFn_graphCap3UExpL {f : List Bool → List Bool} (hf : IsPolyTimeFn f) :
    IsPolyTimeFn (fun x => graphCap3UExpL (f x)) := by
  have hall := (IsPolyTimeFn.const [true, true]).append (hf.unaryToNat.comp isPolyTimeFn_unaryX)
  convert hall using 1
  ext x
  simp only [graphCap3UExpL, Function.comp_def]

noncomputable def graphCap3U8 (u : List Bool) : List Bool :=
  let u2 := u ++ u
  let u4 := u2 ++ u2
  u4 ++ u4

private lemma isPolyTimeFn_graphCap3U8 {f : List Bool → List Bool} (hf : IsPolyTimeFn f) :
    IsPolyTimeFn (fun x => graphCap3U8 (f x)) := by
  have hu2 := hf.append hf
  have hu4 := hu2.append hu2
  have hall := hu4.append hu4
  convert hall using 1
  ext x
  simp only [graphCap3U8]

noncomputable def graphCap3APowS (uR8 uExpL : List Bool) : List Bool :=
  false :: (pow2Unary (natToUnaryBounded (encodePair uR8 (pow2Unary uExpL)))).reverse.tail

private lemma isPolyTimeFn_graphCap3APowS {f g : List Bool → List Bool}
    (hf : IsPolyTimeFn f) (hg : IsPolyTimeFn g) :
    IsPolyTimeFn (fun x => graphCap3APowS (f x) (g x)) := by
  have hall := ((hf.natToUnaryBounded hg.pow2Unary).pow2Unary.reverse.tail).cons false
  convert hall using 1
  ext x
  simp only [graphCap3APowS]

noncomputable def graphCap3WBody (q : List Bool) : List Bool :=
  let env := pairFst q
  let eBits := pairSnd q
  let uR8' := pairFst env
  let uExpLp1' := pairFst (pairSnd env)
  let aPowS' := pairSnd (pairSnd env)
  let ue := natToUnaryBounded (encodePair uExpLp1' eBits)
  let upow := natToUnaryBounded (encodePair uR8' (pow2Unary ue))
  let aPow2e := (pow2Unary upow).reverse.tail
  [false, true] ++ aPowS' ++ [true, true] ++ aPow2e

private lemma isPolyTimeFn_graphCap3WBody : IsPolyTimeFn graphCap3WBody := by
  have huR8' : IsPolyTimeFn (fun q => pairFst (pairFst q)) :=
    IsPolyTimeFn.fst.comp IsPolyTimeFn.fst
  have huExpLp1' : IsPolyTimeFn (fun q => pairFst (pairSnd (pairFst q))) :=
    IsPolyTimeFn.fst.comp (IsPolyTimeFn.snd.comp IsPolyTimeFn.fst)
  have haPowS' : IsPolyTimeFn (fun q => pairSnd (pairSnd (pairFst q))) :=
    IsPolyTimeFn.fst.comp (IsPolyTimeFn.snd.comp IsPolyTimeFn.snd)
  have hue := huExpLp1'.natToUnaryBounded IsPolyTimeFn.snd
  have hupow := huR8'.natToUnaryBounded hue.pow2Unary
  have haPow2e := hupow.pow2Unary.reverse.tail
  have hall := (((IsPolyTimeFn.const [false, true]).append haPowS').append
    (IsPolyTimeFn.const [true, true])).append haPow2e
  convert hall using 1
  ext q
  simp only [graphCap3WBody]

noncomputable def graphCap3VBody (q : List Bool) : List Bool :=
  let uN' := pairFst q
  let vBits := pairSnd q
  let uv := natToUnaryBounded (encodePair uN' vBits)
  let aPowV := (pow2Unary uv).reverse.tail
  [false, false, false, true, false, false, true, false, false, false] ++ aPowV ++ aPowV

private lemma isPolyTimeFn_graphCap3VBody : IsPolyTimeFn graphCap3VBody := by
  have huv := IsPolyTimeFn.fst.natToUnaryBounded IsPolyTimeFn.snd
  have haPowV := huv.pow2Unary.reverse.tail
  have hall := ((IsPolyTimeFn.const [false, false, false, true, false, false, true, false, false, false]).append
    haPowV).append haPowV
  convert hall using 1
  ext q
  simp only [graphCap3VBody]

noncomputable def graphCap3EBody (q : List Bool) : List Bool :=
  let env := pairFst q
  let kBits := pairSnd q
  let edgesBits' := pairFst env
  let uM' := pairFst (pairSnd env)
  let uN' := pairFst (pairSnd (pairSnd env))
  let aPowN' := pairSnd (pairSnd (pairSnd env))
  let uk := natToUnaryBounded (encodePair uM' kBits)
  let edge := listGetNat edgesBits' kBits
  let uu := natToUnaryBounded (encodePair uN' (pairFst edge))
  let uv := natToUnaryBounded (encodePair uN' (pairSnd edge))
  let aPowU := (pow2Unary uu).reverse.tail
  let aPowV := (pow2Unary uv).reverse.tail
  let aPowK := (pow2Unary uk).reverse.tail
  let aPowGap := [false, false, false] ++ aPowN' ++ aPowN' ++ aPowK ++ aPowK ++ aPowK ++ [false, false]
  let w1 := [false, true] ++ aPowGap ++ [true, false, false, false] ++ aPowU ++ aPowU
  let w2 := [false, false, true] ++ aPowGap ++ [true, false, false, false] ++ aPowV ++ aPowV
  listCons w1 (listCons w2 [])

private lemma isPolyTimeFn_graphCap3EBody : IsPolyTimeFn graphCap3EBody := by
  have hedgesBits' : IsPolyTimeFn (fun q => pairFst (pairFst q)) :=
    IsPolyTimeFn.fst.comp IsPolyTimeFn.fst
  have huM' : IsPolyTimeFn (fun q => pairFst (pairSnd (pairFst q))) :=
    IsPolyTimeFn.fst.comp (IsPolyTimeFn.snd.comp IsPolyTimeFn.fst)
  have huN' : IsPolyTimeFn (fun q => pairFst (pairSnd (pairSnd (pairFst q)))) :=
    IsPolyTimeFn.fst.comp (IsPolyTimeFn.snd.comp (IsPolyTimeFn.snd.comp IsPolyTimeFn.fst))
  have haPowN' : IsPolyTimeFn (fun q => pairSnd (pairSnd (pairSnd (pairFst q)))) :=
    IsPolyTimeFn.fst.comp (IsPolyTimeFn.snd.comp (IsPolyTimeFn.snd.comp IsPolyTimeFn.snd))
  have hkBits := IsPolyTimeFn.snd
  have huk := huM'.natToUnaryBounded hkBits
  have hedge := hedgesBits'.listGetNat hkBits
  have huu := huN'.natToUnaryBounded (hedge.comp IsPolyTimeFn.fst)
  have huv := huN'.natToUnaryBounded (hedge.comp IsPolyTimeFn.snd)
  have haPowU := huu.pow2Unary.reverse.tail
  have haPowV := huv.pow2Unary.reverse.tail
  have haPowK := huk.pow2Unary.reverse.tail
  have haPowGap := (((((((IsPolyTimeFn.const [false, false, false]).append haPowN').append haPowN').append
    haPowK).append haPowK).append haPowK).append (IsPolyTimeFn.const [false, false]))
  have hw1 := ((((IsPolyTimeFn.const [false, true]).append haPowGap).append
    (IsPolyTimeFn.const [true, false, false, false])).append haPowU).append haPowU
  have hw2 := ((((IsPolyTimeFn.const [false, false, true]).append haPowGap).append
    (IsPolyTimeFn.const [true, false, false, false])).append haPowV).append haPowV
  have hall := hw1.listCons (hw2.listCons (IsPolyTimeFn.const []))
  convert hall using 1
  ext q
  simp only [graphCap3EBody, Function.comp_def]

/-- Complete graph `K_4` control (not 3-colorable), also used as the promised NO-instance
for malformed inputs of `graphToCap3Map`. -/
def graphK4 : GraphInst where
  numVerts := 4
  edges := [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
  edges_nodup := by decide
  edges_wf := by decide

private lemma graphK4_not_colorable3 : ¬ (graphK4.toSimpleGraph).Colorable 3 := by
  intro hcol
  rw [GraphInst.colorable_three_iff] at hcol
  rcases hcol with ⟨χ, hχ⟩
  have hlt0 : 0 < graphK4.numVerts := by decide
  have hlt1 : 1 < graphK4.numVerts := by decide
  have hlt2 : 2 < graphK4.numVerts := by decide
  have hlt3 : 3 < graphK4.numVerts := by decide
  have hc01 : χ ⟨0, hlt0⟩ ≠ χ ⟨1, hlt1⟩ := hχ (0, 1) (by decide) hlt0 hlt1
  have hc02 : χ ⟨0, hlt0⟩ ≠ χ ⟨2, hlt2⟩ := hχ (0, 2) (by decide) hlt0 hlt2
  have hc03 : χ ⟨0, hlt0⟩ ≠ χ ⟨3, hlt3⟩ := hχ (0, 3) (by decide) hlt0 hlt3
  have hc12 : χ ⟨1, hlt1⟩ ≠ χ ⟨2, hlt2⟩ := hχ (1, 2) (by decide) hlt1 hlt2
  have hc13 : χ ⟨1, hlt1⟩ ≠ χ ⟨3, hlt3⟩ := hχ (1, 3) (by decide) hlt1 hlt3
  have hc23 : χ ⟨2, hlt2⟩ ≠ χ ⟨3, hlt3⟩ := hχ (2, 3) (by decide) hlt2 hlt3
  have hdec : ∀ c0 c1 c2 c3 : Fin 3,
      ¬ (c0 ≠ c1 ∧ c0 ≠ c2 ∧ c0 ≠ c3 ∧ c1 ≠ c2 ∧ c1 ≠ c3 ∧ c2 ≠ c3) := by
    decide +kernel
  exact hdec (χ ⟨0, hlt0⟩) (χ ⟨1, hlt1⟩) (χ ⟨2, hlt2⟩) (χ ⟨3, hlt3⟩)
    ⟨hc01, hc02, hc03, hc12, hc13, hc23⟩

/-- Polynomial-time many-one reduction `Graph3ColorableLanguage ≤_p BinaryCap3FMCInclusion`
(and `BinaryCap3UDMarkers23FMCInclusion`), emitting `encodeBinDict (graphToCap3Dict G)` on
valid `encodeGraph G` and the promised UD `{2, 3}`-marker NO-instance
`encodeBinDict (graphToCap3Dict graphK4)` on malformed inputs. -/
noncomputable def graphToCap3Map (x : List Bool) : List Bool :=
  if isValidGraph x then
    let uN := pairFst x
    let edgesBits := pairSnd x
    let uM := natToUnaryBounded (encodePair edgesBits (listLength edgesBits))
    let uR := graphCap3UR x
    let uExpL := graphCap3UExpL uR
    let uExpLp1 := true :: uExpL
    let uR8 := graphCap3U8 uR
    let aPowS := graphCap3APowS uR8 uExpL
    let wWords := listMapWithEnv graphCap3WBody
      (encodePair (encodePair uR8 (encodePair uExpLp1 aPowS)) (natRangeUnary uExpLp1))
    let vWords := listMapWithEnv graphCap3VBody
      (encodePair uN (natRangeUnary uN))
    let aPowN := (pow2Unary uN).reverse.tail
    let eWords := listFlatMapWithEnv graphCap3EBody
      (encodePair (encodePair edgesBits (encodePair uM (encodePair uN aPowN))) (natRangeUnary uM))
    listCons [true, true, false] (listAppend wWords (listAppend vWords eWords))
  else
    encodeBinDict (graphToCap3Dict graphK4)

theorem isPolyTimeFn_graphToCap3Map : IsPolyTimeFn graphToCap3Map := by
  have huN : IsPolyTimeFn pairFst := IsPolyTimeFn.fst
  have hed : IsPolyTimeFn pairSnd := IsPolyTimeFn.snd
  have huM := hed.natToUnaryBounded hed.listLength
  have huR := isPolyTimeFn_graphCap3UR
  have huExpL := isPolyTimeFn_graphCap3UExpL huR
  have huExpLp1 := huExpL.cons true
  have huR8 := isPolyTimeFn_graphCap3U8 huR
  have haPowS := isPolyTimeFn_graphCap3APowS huR8 huExpL
  have hwWords := ((huR8.pair (huExpLp1.pair haPowS)).pair huExpLp1.natRangeUnary).comp
    (IsPolyTimeFn.listMapWithEnv isPolyTimeFn_graphCap3WBody)
  have hvWords := (huN.pair huN.natRangeUnary).comp
    (IsPolyTimeFn.listMapWithEnv isPolyTimeFn_graphCap3VBody)
  have haPowN := huN.pow2Unary.reverse.tail
  have heWords := ((hed.pair (huM.pair (huN.pair haPowN))).pair huM.natRangeUnary).comp
    (IsPolyTimeFn.listFlatMapWithEnv isPolyTimeFn_graphCap3EBody)
  have hthen := (IsPolyTimeFn.const [true, true, false]).listCons
    (hwWords.listAppend (hvWords.listAppend heWords))
  have hite := IsPolyTimeFn.ite isPolyTimeFn_isValidGraph hthen
    (IsPolyTimeFn.const (encodeBinDict (graphToCap3Dict graphK4)))
  convert hite using 1
  ext x
  simp only [graphToCap3Map, Function.comp_def]

theorem graphToCap3Map_encodeGraph (G : GraphInst) :
    graphToCap3Map (encodeGraph G) = encodeBinDict (graphToCap3Dict G) := by
  unfold graphToCap3Map
  rw [ite_eq_left ((isValidGraph_iff _).mpr ⟨G, rfl⟩)]
  dsimp only
  simp only [encodeGraph, pairFst_encodePair, pairSnd_encodePair]
  set n := G.numVerts
  set m := G.edges.length
  set R := graphSlotBound G
  set expL := graphExpL G
  set s := graphS G
  set edgesBits := encodeList (G.edges.map fun e => encodePair (natToBits e.1) (natToBits e.2))
  have hm_le_eb : m ≤ edgesBits.length := by
    have h1 := encodeList_length_ge (G.edges.map fun e => encodePair (natToBits e.1) (natToBits e.2))
    rw [List.length_map] at h1
    exact h1
  have huM_eq : natToUnaryBounded (encodePair edgesBits (listLength edgesBits)) = List.replicate m true := by
    rw [listLength_encodeList, List.length_map, natToUnaryBounded_encodePair, bitsToNat_natToBits,
      min_eq_right hm_le_eb]
  have huR_eq : graphCap3UR (encodePair (List.replicate n true) edgesBits) = List.replicate R true := by
    dsimp [graphCap3UR]
    simp only [pairFst_encodePair, pairSnd_encodePair]
    rw [huM_eq]
    apply List.eq_replicate_iff.mpr
    refine ⟨?_, fun b hb => ?_⟩
    · simp only [List.length_cons, List.length_append, List.length_replicate]
      dsimp [R, graphSlotBound]; omega
    · simp only [List.mem_cons, List.mem_append, List.mem_replicate] at hb
      rcases hb with rfl | rfl | rfl | ((((⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) <;> rfl
  have huExpL_eq : graphCap3UExpL (List.replicate R true) = List.replicate expL true := by
    dsimp [graphCap3UExpL]
    rw [unaryToNat_replicate]
    apply List.eq_replicate_iff.mpr
    refine ⟨?_, fun b hb => ?_⟩
    · simp only [List.length_cons, List.length_replicate]
      dsimp [expL, graphExpL]
    · simp only [List.mem_cons, List.mem_replicate] at hb
      rcases hb with rfl | rfl | ⟨_, rfl⟩ <;> rfl
  have huExpLp1_eq : true :: List.replicate expL true = List.replicate (expL + 1) true := by
    rw [List.replicate_succ]
  have huR8_len : (graphCap3U8 (List.replicate R true)).length = 8 * R := by
    dsimp [graphCap3U8]; simp only [List.length_append, List.length_replicate]; omega
  have hR_ge1 : 1 ≤ R := by have := graphSlotBound_ge3 G; omega
  have hexpL_le_8R : 2 ^ expL ≤ 8 * R := by
    have h2 := two_pow_natToBits_length_le hR_ge1
    have hexp : 2 ^ expL = 4 * 2 ^ (natToBits R).length := by
      change 2 ^ ((natToBits R).length + 2) = 4 * 2 ^ (natToBits R).length
      rw [pow_add]; ring
    omega
  have haPowS_eq : graphCap3APowS (graphCap3U8 (List.replicate R true)) (List.replicate expL true) =
      encodeBinWord (wordA s) := by
    dsimp [graphCap3APowS]
    have hpow_inner : pow2Unary (List.replicate expL true) = natToBits (2 ^ expL) := by
      rw [pow2Unary_eq, List.length_replicate]
    rw [hpow_inner, natToUnaryBounded_encodePair, bitsToNat_natToBits,
      huR8_len, min_eq_right hexpL_le_8R, pow2Unary_reverse_tail_replicate]
    change false :: encodeBinWord (wordA (2 ^ expL)) = encodeBinWord (wordA (2 ^ expL + 1))
    rw [wordA, wordA, show 2 ^ expL + 1 = 1 + 2 ^ expL by omega, List.replicate_add]
    simp [encodeBinWord, abToBool]
  have hwWords_eq : listMapWithEnv graphCap3WBody
      (encodePair (encodePair (graphCap3U8 (List.replicate R true))
        (encodePair (List.replicate (expL + 1) true) (encodeBinWord (wordA s))))
        (natRangeUnary (List.replicate (expL + 1) true))) =
      encodeList (((List.range (expL + 1)).map fun k => word3 1 s 0 (2 ^ k)).map encodeBinWord) := by
    rw [natRangeUnary_replicate, listMapWithEnv_encodeList, List.map_map, List.map_map]
    apply congrArg encodeList
    refine List.map_congr_left fun k hk => ?_
    simp only [List.mem_range] at hk
    have hu_e : natToUnaryBounded (encodePair (List.replicate (expL + 1) true) (natToBits k)) =
        List.replicate k true := by
      rw [natToUnaryBounded_encodePair, bitsToNat_natToBits, List.length_replicate,
        min_eq_right (Nat.le_of_lt hk)]
    have hk_pow : 2 ^ k ≤ 8 * R :=
      le_trans (Nat.pow_le_pow_right (by omega) (Nat.lt_succ_iff.mp hk)) hexpL_le_8R
    have hu_pow : natToUnaryBounded (encodePair (graphCap3U8 (List.replicate R true))
          (pow2Unary (List.replicate k true))) = List.replicate (2 ^ k) true := by
      rw [pow2Unary_eq, List.length_replicate, natToUnaryBounded_encodePair, bitsToNat_natToBits,
        huR8_len, min_eq_right hk_pow]
    dsimp [graphCap3WBody, Function.comp_def]
    simp only [pairFst_encodePair, pairSnd_encodePair]
    rw [hu_e, hu_pow, pow2Unary_reverse_tail_replicate]
    simp [word3, wordA, encodeBinWord, abToBool, List.append_assoc]
  have hvWords_eq : listMapWithEnv graphCap3VBody
      (encodePair (List.replicate n true) (natRangeUnary (List.replicate n true))) =
      encodeList (((List.range n).map fun v => word2 3 2 (graphTail v)).map encodeBinWord) := by
    rw [natRangeUnary_replicate, listMapWithEnv_encodeList, List.map_map, List.map_map]
    apply congrArg encodeList
    refine List.map_congr_left fun v hv => ?_
    simp only [List.mem_range] at hv
    dsimp [graphCap3VBody, Function.comp_def]
    simp only [pairFst_encodePair, pairSnd_encodePair, natToUnaryBounded_encodePair,
      bitsToNat_natToBits, List.length_replicate, min_eq_right (Nat.le_of_lt hv),
      pow2Unary_reverse_tail_replicate]
    simp only [word2, wordA, graphTail, encodeBinWord, List.map_append, List.map_cons,
      List.map_nil, abToBool, List.map_replicate, List.append_assoc]
    rw [show 3 + 2 * v = 3 + (v + v) by omega, List.replicate_add, List.replicate_add]
    simp
  have haPowN_eq : (pow2Unary (List.replicate n true)).reverse.tail = encodeBinWord (wordA n) :=
    pow2Unary_reverse_tail_replicate n
  let eWordsList := (List.finRange m).flatMap fun k =>
    [word2 1 (graphEdgeGap n k.val) (graphTail G.edges[k].1),
     word2 2 (graphEdgeGap n k.val) (graphTail G.edges[k].2)]
  have heWords_eq : listFlatMapWithEnv graphCap3EBody
      (encodePair (encodePair edgesBits (encodePair (List.replicate m true)
        (encodePair (List.replicate n true) (encodeBinWord (wordA n)))))
        (natRangeUnary (List.replicate m true))) =
      encodeList (eWordsList.map encodeBinWord) := by
    rw [natRangeUnary_replicate]
    rw [listFlatMapWithEnv_encodeList_eq _ (fun kBits =>
        let uk := natToUnaryBounded (encodePair (List.replicate m true) kBits)
        let edge := listGetNat edgesBits kBits
        let uu := natToUnaryBounded (encodePair (List.replicate n true) (pairFst edge))
        let uv := natToUnaryBounded (encodePair (List.replicate n true) (pairSnd edge))
        let aPowU := (pow2Unary uu).reverse.tail
        let aPowV := (pow2Unary uv).reverse.tail
        let aPowK := (pow2Unary uk).reverse.tail
        let aPowGap := [false, false, false] ++ encodeBinWord (wordA n) ++ encodeBinWord (wordA n) ++
          aPowK ++ aPowK ++ aPowK ++ [false, false]
        [[false, true] ++ aPowGap ++ [true, false, false, false] ++ aPowU ++ aPowU,
         [false, false, true] ++ aPowGap ++ [true, false, false, false] ++ aPowV ++ aPowV])]
    · rw [List.flatMap_map]
      dsimp [eWordsList]
      rw [List.map_flatMap, finRange_flatMap_eq_range_flatMap m _ (fun k =>
        if hk : k < m then
          [encodeBinWord (word2 1 (graphEdgeGap n k) (graphTail G.edges[k].1)),
           encodeBinWord (word2 2 (graphEdgeGap n k) (graphTail G.edges[k].2))]
        else []) (fun i => by simp [i.isLt])]
      apply congrArg encodeList
      refine List.flatMap_congr fun k hk => ?_
      simp only [List.mem_range] at hk
      rw [dite_eq_left hk]
      have hed_k : listGetNat edgesBits (natToBits k) =
          encodePair (natToBits G.edges[k].1) (natToBits G.edges[k].2) := by
        dsimp [edgesBits]
        rw [listGetNat_encodeList _ (by simp [List.length_map]; exact hk)]
        simp [List.getElem_map]
      have hu_lt : G.edges[k].1 < n := (G.edges_wf _ (List.getElem_mem hk)).1
      have hv_lt : G.edges[k].2 < n := (G.edges_wf _ (List.getElem_mem hk)).2.1
      rw [hed_k]
      simp only [pairFst_encodePair, pairSnd_encodePair, natToUnaryBounded_encodePair,
        bitsToNat_natToBits, List.length_replicate, min_eq_right (Nat.le_of_lt hk),
        min_eq_right (Nat.le_of_lt hu_lt), min_eq_right (Nat.le_of_lt hv_lt),
        pow2Unary_reverse_tail_replicate]
      simp only [word2, wordA, graphEdgeGap, graphTail, encodeBinWord, List.map_append,
        List.map_cons, List.map_nil, abToBool, List.map_replicate, List.append_assoc]
      rw [show 3 + 2 * n + 3 * k + 2 = 3 + (n + n) + (k + (k + k)) + 2 by omega,
        show 3 + 2 * G.edges[k].1 = 3 + (G.edges[k].1 + G.edges[k].1) by omega,
        show 3 + 2 * G.edges[k].2 = 3 + (G.edges[k].2 + G.edges[k].2) by omega]
      simp only [List.replicate_add, List.append_assoc]
      simp [List.replicate_succ]
    · intro kBits _
      dsimp [graphCap3EBody]
      simp only [pairFst_encodePair, pairSnd_encodePair]
      have hcons2 : ∀ w₁ w₂ : List Bool, listCons w₁ (listCons w₂ []) = encodeList [w₁, w₂] :=
        fun w₁ w₂ => by
          change listCons w₁ (listCons w₂ (encodeList [])) = encodeList [w₁, w₂]
          rw [listCons_encodeList, listCons_encodeList]
      exact hcons2 _ _
  rw [huR_eq, huM_eq, huExpL_eq, huExpLp1_eq, haPowS_eq, haPowN_eq,
    hwWords_eq, hvWords_eq, heWords_eq,
    listAppend_encodeList, listAppend_encodeList]
  have hb_word : [true, true, false] = encodeBinWord [AB.b, AB.b, AB.a] := by
    simp [encodeBinWord, abToBool]
  rw [hb_word, listCons_encodeList]
  dsimp [encodeBinDict, graphToCap3Dict]
  simp only [List.map_cons, List.map_append, eWordsList, n, m, s, expL]
  rw [← List.append_assoc]
  rfl

private lemma graphToCap3Dict_K4_notMem_binaryCap3 :
    encodeBinDict (graphToCap3Dict graphK4) ∉ BinaryCap3FMCInclusion := by
  rintro ⟨D, hD, hex⟩
  have hDeq : D = graphToCap3Dict graphK4 := encodeBinDict_inj hD.symm
  subst hDeq
  exact graphK4_not_colorable3 ((graphToCap3_correct graphK4).mpr hex)

/-- Every output of `graphToCap3Map` encodes a uniquely decodable binary dictionary whose words
all have marker degree `2` or `3`. -/
theorem graphToCap3Map_promises (x : List Bool) :
    ∃ D : List (List AB),
      graphToCap3Map x = encodeBinDict D ∧
      IsCode ({w | w ∈ D} : Set (List AB)) ∧
      (∀ w ∈ D, nonACount AB.a w = 2 ∨ nonACount AB.a w = 3) := by
  by_cases hv : isValidGraph x = true
  · rcases (isValidGraph_iff x).mp hv with ⟨G, rfl⟩
    exact ⟨graphToCap3Dict G, graphToCap3Map_encodeGraph G,
      graphToCap3Dict_isCode G, graphToCap3Dict_markers G⟩
  · have hmap : graphToCap3Map x = encodeBinDict (graphToCap3Dict graphK4) := by
      unfold graphToCap3Map
      rw [ite_eq_right hv]
    exact ⟨graphToCap3Dict graphK4, hmap,
      graphToCap3Dict_isCode graphK4, graphToCap3Dict_markers graphK4⟩

/-- Polynomial-time many-one reduction from `Graph3ColorableLanguage` to
`BinaryCap3FMCInclusion`. -/
theorem graph3Colorable_to_binaryCap3 :
    PolyManyOneReducible Graph3ColorableLanguage BinaryCap3FMCInclusion := by
  refine ⟨graphToCap3Map, isPolyTimeFn_graphToCap3Map, fun x => ?_⟩
  constructor
  · rintro ⟨G, rfl, hcol⟩
    rw [graphToCap3Map_encodeGraph G]
    exact ⟨graphToCap3Dict G, rfl, (graphToCap3_correct G).mp hcol⟩
  · intro hmem
    by_cases hv : isValidGraph x = true
    · rcases (isValidGraph_iff x).mp hv with ⟨G, rfl⟩
      rw [graphToCap3Map_encodeGraph G] at hmem
      rcases hmem with ⟨D, hDeq, hcap⟩
      have hD_eq : D = graphToCap3Dict G := encodeBinDict_inj hDeq.symm
      subst hD_eq
      exact ⟨G, rfl, (graphToCap3_correct G).mpr hcap⟩
    · have hmap : graphToCap3Map x = encodeBinDict (graphToCap3Dict graphK4) := by
        unfold graphToCap3Map
        rw [ite_eq_right hv]
      rw [hmap] at hmem
      exact absurd hmem graphToCap3Dict_K4_notMem_binaryCap3

/-- Polynomial-time many-one reduction from `Graph3ColorableLanguage` to
`BinaryCap3UDMarkers23FMCInclusion`. -/
theorem graph3Colorable_to_binaryCap3UDMarkers23 :
    PolyManyOneReducible Graph3ColorableLanguage BinaryCap3UDMarkers23FMCInclusion := by
  refine ⟨graphToCap3Map, isPolyTimeFn_graphToCap3Map, fun x => ?_⟩
  constructor
  · rintro ⟨G, rfl, hcol⟩
    rw [graphToCap3Map_encodeGraph G]
    exact ⟨graphToCap3Dict G, rfl, graphToCap3Dict_isCode G,
      graphToCap3Dict_markers G, (graphToCap3_correct G).mp hcol⟩
  · intro hmem
    by_cases hv : isValidGraph x = true
    · rcases (isValidGraph_iff x).mp hv with ⟨G, rfl⟩
      rw [graphToCap3Map_encodeGraph G] at hmem
      rcases hmem with ⟨D, hDeq, _, _, hcap⟩
      have hD_eq : D = graphToCap3Dict G := encodeBinDict_inj hDeq.symm
      subst hD_eq
      exact ⟨G, rfl, (graphToCap3_correct G).mpr hcap⟩
    · have hmap : graphToCap3Map x = encodeBinDict (graphToCap3Dict graphK4) := by
        unfold graphToCap3Map
        rw [ite_eq_right hv]
      rw [hmap] at hmem
      rcases hmem with ⟨D, hDeq, _, _, hcap⟩
      exact absurd ⟨D, hDeq, hcap⟩ graphToCap3Dict_K4_notMem_binaryCap3

/-- `BinaryCap3FMCInclusion` is NP-hard under `Turing.FinTM2` polynomial-time many-one reductions. -/
theorem binaryCap3_npHard : NPHard BinaryCap3FMCInclusion :=
  graph3Colorable_npHard.of_polyManyOneReducible graph3Colorable_to_binaryCap3

/-- `BinaryCap3FMCInclusion` is NP-complete (`InNP` and `NPHard`). -/
theorem binaryCap3_npComplete : NPComplete BinaryCap3FMCInclusion :=
  ⟨binaryCap3_inNP, binaryCap3_npHard⟩

/-- `BinaryCap3UDMarkers23FMCInclusion` is NP-hard under `Turing.FinTM2` polynomial-time
many-one reductions. -/
theorem binaryCap3UDMarkers23_npHard : NPHard BinaryCap3UDMarkers23FMCInclusion :=
  graph3Colorable_npHard.of_polyManyOneReducible graph3Colorable_to_binaryCap3UDMarkers23

/-- `BinaryCap3UDMarkers23FMCInclusion` is NP-complete (`InNP` and `NPHard`). -/
theorem binaryCap3UDMarkers23_npComplete : NPComplete BinaryCap3UDMarkers23FMCInclusion :=
  ⟨binaryCap3UDMarkers23_inNP, binaryCap3UDMarkers23_npHard⟩

end Cap3Reduction

/-! ## Section 4: Replay Graph Controls (`replay_graph_controls`) -/

section ReplayGraphControls

/-- Empty 0-vertex graph control. -/
def graphEmpty : GraphInst where
  numVerts := 0
  edges := []
  edges_nodup := by decide
  edges_wf := by decide

/-- Triangle graph `K_3` control (3-colorable). -/
def graphK3 : GraphInst where
  numVerts := 3
  edges := [(0, 1), (0, 2), (1, 2)]
  edges_nodup := by decide
  edges_wf := by decide

/-- Kernel-decidable certification of the small graph controls from `cubic_replay.py`:
the empty graph and `K_3` map to cap-3 completable binary dictionaries, whereas `K_4`
maps outside `BinaryCap3FMCInclusion` and admits no cap-3 completion. -/
theorem replay_graph_controls :
    HasCapCompletion AB.a 3 ({w | w ∈ graphToCap3Dict graphEmpty} : Set (List AB)) ∧
    HasCapCompletion AB.a 3 ({w | w ∈ graphToCap3Dict graphK3} : Set (List AB)) ∧
    ¬ HasCapCompletion AB.a 3 ({w | w ∈ graphToCap3Dict graphK4} : Set (List AB)) ∧
    graphToCap3Map (encodeGraph graphEmpty) ∈ BinaryCap3FMCInclusion ∧
    graphToCap3Map (encodeGraph graphK3) ∈ BinaryCap3FMCInclusion ∧
    graphToCap3Map (encodeGraph graphK4) ∉ BinaryCap3FMCInclusion := by
  have hEmpty_col : (graphEmpty.toSimpleGraph).Colorable 3 := by
    rw [GraphInst.colorable_three_iff]
    exact ⟨Fin.elim0, fun e he => by simp [graphEmpty] at he⟩
  have hK3_col : (graphK3.toSimpleGraph).Colorable 3 := by
    rw [GraphInst.colorable_three_iff]
    refine ⟨fun i => i, fun e he h₁ h₂ => ?_⟩
    simp only [graphK3, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> exact fun h => by cases h
  have hEmpty_cap := (graphToCap3_correct graphEmpty).mp hEmpty_col
  have hK3_cap := (graphToCap3_correct graphK3).mp hK3_col
  have hK4_nocap : ¬ HasCapCompletion AB.a 3 ({w | w ∈ graphToCap3Dict graphK4} : Set (List AB)) :=
    fun h => graphK4_not_colorable3 ((graphToCap3_correct graphK4).mpr h)
  have hEmpty_mem : graphToCap3Map (encodeGraph graphEmpty) ∈ BinaryCap3FMCInclusion := by
    rw [graphToCap3Map_encodeGraph]
    exact ⟨graphToCap3Dict graphEmpty, rfl, hEmpty_cap⟩
  have hK3_mem : graphToCap3Map (encodeGraph graphK3) ∈ BinaryCap3FMCInclusion := by
    rw [graphToCap3Map_encodeGraph]
    exact ⟨graphToCap3Dict graphK3, rfl, hK3_cap⟩
  have hK4_notmem : graphToCap3Map (encodeGraph graphK4) ∉ BinaryCap3FMCInclusion := by
    rw [graphToCap3Map_encodeGraph]
    rintro ⟨D, hDeq, hcap⟩
    have hD_eq : D = graphToCap3Dict graphK4 := encodeBinDict_inj hDeq.symm
    subst hD_eq
    exact hK4_nocap hcap
  exact ⟨hEmpty_cap, hK3_cap, hK4_nocap, hEmpty_mem, hK3_mem, hK4_notmem⟩

end ReplayGraphControls

end SharpCubicCodeCompletion

