module

public import Mathlib.Tactic
public import SharpCubicCodeCompletion.TransportOrder
public import SharpCubicCodeCompletion.RunsCutoff
public import SharpCubicCodeCompletion.Cap3Hardness
public import ComplexityFMCInclusion.TM2Algorithms

/-!
# Uniform Variable-Alphabet Cap-3 NP-Completeness (`thm:complexity`)

This module closes the growing-alphabet `InNP` and `NPComplete` gap of Theorem `thm:complexity`
(`SharpCubicCodeCompletion`) against `sharp_cubic_code_completion.tex` lines 142–148 and 695–712:

1. `VarAlphaCap3FMCInclusion`: uniform variable-alphabet cap-3 finite maximal code inclusion
   language (unary alphabet size `A_size` + explicitly spelled words `D`, zero artificial promises).
2. `card_cap3_words_le_fin`: exact `.tex:701` cardinality bound
   `S.card ≤ ∑ j ∈ Finset.range 4, (A_size - 1) ^ j * (R + 1) ^ (j + 1)`
   for growing alphabets `Fin A_size`.
3. Genuine `Turing.FinTM2` polynomial-time primitives (`natPowUnary`, `countNonEmptyUnary`,
   `unaryDrop`, `varAlpha_listMaxLenWord`) for variable-base variable-exponent Kraft equality and
   variable-alphabet cap-3 counting.
4. `varAlphaCap3Verify`, `isPolyTimeFn_varAlphaCap3Verify`, `varAlphaCap3_inNP`: uniform `InNP`
   proof via `thm_order`, `prop_runs_card_bound`, and `card_cap3_words_le_fin`.
5. `binWordToNatWord`, `binDictToVarAlpha`, `binaryCap3_to_varAlphaCap3`,
   `binaryCap3UDMarkers23_to_varAlphaCap3`, `graph3Colorable_to_varAlphaCap3`,
   `varAlphaCap3_npHard`, and `varAlphaCap3_npComplete`.
-/

set_option autoImplicit false

@[expose] public section

namespace SharpCubicCodeCompletion

open BinaryNonfreeFactorization BoundedCodeFactors ReutenauerFactorization
open ComplexityFMCInclusion
open scoped Polynomial

/-! ## Section 1: `VarAlphaCap3FMCInclusion` and Input Encoding Helpers -/

section LanguageDefs

/-- Uniform variable-alphabet cap-3 finite maximal code inclusion language. -/
def VarAlphaCap3FMCInclusion : Set (List Bool) :=
  {x | ∃ (A_size : ℕ) (D : List (List ℕ)),
    (∀ w ∈ D, ∀ c ∈ w, c < A_size) ∧
    x = encodeVarCodeInst A_size D ∧
    if h0 : A_size = 0 then D = []
    else HasCapCompletion (⟨0, Nat.pos_of_ne_zero h0⟩ : Fin A_size) 3
      (natWordListToFinSet A_size D)}

private lemma encodeVarCodeInst_inj {A₁ A₂ : ℕ} {D₁ D₂ : List (List ℕ)}
    (h : encodeVarCodeInst A₁ D₁ = encodeVarCodeInst A₂ D₂) :
    A₁ = A₂ ∧ D₁ = D₂ := by
  unfold encodeVarCodeInst at h
  obtain ⟨hA, hD⟩ := encodePair_injective h
  have hA_eq : A₁ = A₂ := by
    have hl := congrArg List.length hA
    simpa using hl
  have hD_list := encodeList_injective hD
  have hD_eq : D₁ = D₂ := List.map_injective_iff.mpr encodeNatWord_inj hD_list
  exact ⟨hA_eq, hD_eq⟩

private lemma encodeNatWord_len_ge (w : List ℕ) : w.length ≤ (encodeNatWord w).length := by
  unfold encodeNatWord
  rw [encodeList_length]
  induction w with
  | nil => simp
  | cons c cs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

private lemma word_len_le_encodeVarCodeInst {A_size : ℕ} {D : List (List ℕ)} {w : List ℕ}
    (hw : w ∈ D) :
    w.length ≤ (encodeVarCodeInst A_size D).length := by
  have hsum : 2 * (encodeNatWord w).length + 2 ≤
      ((D.map encodeNatWord).map (fun b => 2 * b.length + 2)).sum := by
    have hmem : 2 * (encodeNatWord w).length + 2 ∈
        (D.map encodeNatWord).map (fun b => 2 * b.length + 2) :=
      List.mem_map.mpr ⟨encodeNatWord w, List.mem_map.mpr ⟨w, hw, rfl⟩, rfl⟩
    exact List.le_sum_of_mem hmem
  have hx : (encodeVarCodeInst A_size D).length =
      2 * A_size + 1 + ((D.map encodeNatWord).map (fun b => 2 * b.length + 2)).sum := by
    simp [encodeVarCodeInst, encodePair_length, encodeList_length]
  have h1 := encodeNatWord_len_ge w
  omega

private lemma encodeVarCodeInst_A_le {A_size : ℕ} {D : List (List ℕ)} :
    A_size ≤ (encodeVarCodeInst A_size D).length := by
  simp only [encodeVarCodeInst, encodePair_length, List.length_replicate]
  omega

private lemma list_sum_map_le {α : Type*} (l : List α) (f : α → ℕ) (M : ℕ)
    (hM : ∀ x ∈ l, f x ≤ M) : (l.map f).sum ≤ l.length * M := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    have h1 := ih (fun y hy => hM y (by simp [hy]))
    have h2 := hM x (by simp)
    omega

private lemma pmap_fin_val_eq {n : ℕ} :
    ∀ (u : List ℕ) (hu : ∀ a ∈ u, a < n),
      (u.pmap (fun a ha => (⟨a, ha⟩ : Fin n)) hu).map Fin.val = u
  | [], _ => rfl
  | a :: as, hu => by
    simp only [List.pmap_cons, List.map_cons]
    congr 1
    exact pmap_fin_val_eq as (fun x hx => hu x (by simp [hx]))

private lemma nonACount_map_val_fin {A_size : ℕ} (hA : 1 ≤ A_size) (w : List (Fin A_size)) :
    nonACount (0 : ℕ) (w.map Fin.val) = nonACount (⟨0, hA⟩ : Fin A_size) w := by
  induction w with
  | nil => simp
  | cons c cs ih =>
    simp only [List.map_cons, nonACount_cons, ih]
    congr 1
    by_cases hc : c = ⟨0, hA⟩
    · subst hc; simp
    · have hne : c.val ≠ 0 := fun h => hc (Fin.ext h)
      simp [hc, hne]

end LanguageDefs

/-! ## Section 2: Growing-Alphabet Cap-3 Cardinality Bound (`card_cap3_words_le_fin`) -/

section Cap3CardBound

/-- Exact `.tex:701` cap-3 cardinality bound for growing alphabets `Fin A_size`:
`S.card ≤ ∑ j ∈ Finset.range 4, (A_size - 1) ^ j * (R + 1) ^ (j + 1)`. -/
theorem card_cap3_words_le_fin {A_size : ℕ} (hA : 1 ≤ A_size) (R : ℕ)
    (S : Finset (List (Fin A_size)))
    (hS : ∀ w ∈ S, nonACount (⟨0, hA⟩ : Fin A_size) w ≤ 3 ∧
                   maxARun (⟨0, hA⟩ : Fin A_size) w ≤ R) :
    S.card ≤ ∑ j ∈ Finset.range 4, (A_size - 1) ^ j * (R + 1) ^ (j + 1) := by
  let a : Fin A_size := ⟨0, hA⟩
  have hsub : S ⊆ (Finset.range 4).biUnion (fun j => S.filter (fun w => nonACount a w = j)) := by
    intro w hw
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
    have hle : nonACount a w ≤ 3 := (hS w hw).1
    exact ⟨nonACount a w, by omega, hw, rfl⟩
  refine (Finset.card_le_card hsub).trans ((Finset.card_biUnion_le).trans ?_)
  refine Finset.sum_le_sum fun j _ => ?_
  let Sj := S.filter (fun w => nonACount a w = j)
  let B := {c : Fin A_size // c ≠ a}
  let enc : Sj → (Fin j → B) × (Fin (j + 1) → Fin (R + 1)) := fun ⟨w, hw⟩ =>
    have hwS : w ∈ S := (Finset.mem_filter.mp hw).1
    have hwj : nonACount a w = j := (Finset.mem_filter.mp hw).2
    have hlen2 : (wordRuns a w).2.length = j := by rw [wordRuns_snd_length, hwj]
    have hlen1 : (wordRuns a w).1.length = j + 1 := by rw [wordRuns_length, hlen2]
    (fun i => ⟨(wordRuns a w).2[i.val]'(by omega),
        wordRuns_mem_snd_ne a w _ (List.getElem_mem (by omega))⟩,
     fun i => ⟨(wordRuns a w).1[i.val]'(by omega), by
        have hr := mem_wordRuns_le_maxARun
          (List.getElem_mem (by omega : i.val < (wordRuns a w).1.length))
        have hm : maxARun a w ≤ R := (hS w hwS).2
        omega⟩)
  have hinj : Function.Injective enc := by
    rintro ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ heq
    have hwj1 : nonACount a w₁ = j := (Finset.mem_filter.mp hw₁).2
    have hwj2 : nonACount a w₂ = j := (Finset.mem_filter.mp hw₂).2
    have hlen2_1 : (wordRuns a w₁).2.length = j := by rw [wordRuns_snd_length, hwj1]
    have hlen2_2 : (wordRuns a w₂).2.length = j := by rw [wordRuns_snd_length, hwj2]
    have hlen1_1 : (wordRuns a w₁).1.length = j + 1 := by rw [wordRuns_length, hlen2_1]
    have hlen1_2 : (wordRuns a w₂).1.length = j + 1 := by rw [wordRuns_length, hlen2_2]
    have hf := congrArg Prod.fst heq
    have hg := congrArg Prod.snd heq
    have hbs_eq : (wordRuns a w₁).2 = (wordRuns a w₂).2 := by
      refine List.ext_getElem (by omega) fun k hk1 hk2 => ?_
      have hk_val := congrArg Subtype.val (congrFun hf ⟨k, by omega⟩)
      simpa [enc] using hk_val
    have hrs_eq : (wordRuns a w₁).1 = (wordRuns a w₂).1 := by
      refine List.ext_getElem (by omega) fun k hk1 hk2 => ?_
      have hk_val := congrArg Fin.val (congrFun hg ⟨k, by omega⟩)
      simpa [enc] using hk_val
    have hw_eq : w₁ = w₂ := by
      rw [← buildWordFromRuns_wordRuns a w₁, ← buildWordFromRuns_wordRuns a w₂, hrs_eq, hbs_eq]
    exact Subtype.ext hw_eq
  have hcard_le : Sj.card ≤ Fintype.card ((Fin j → B) × (Fin (j + 1) → Fin (R + 1))) := by
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective enc hinj
  have hB : Fintype.card B = A_size - 1 := by
    rw [Fintype.card_subtype]
    have hfilt : (Finset.univ.filter fun c : Fin A_size => c ≠ a) = Finset.univ.erase a := by
      ext c; simp
    rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_fin]
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin, Fintype.card_fin, hB] at hcard_le
  exact hcard_le

end Cap3CardBound

/-! ## Section 3: Polynomial-Time Primitives for Variable-Alphabet Kraft Equality -/

section PolyTimePrimitives

/-! ### `natPowUnary`: `encodePair aBits uExp ↦ natToBits ((bitsToNat aBits) ^ uExp.length)` -/

private lemma natMul_length_le (x y : List Bool) :
    (natMul x y).length ≤ x.length + y.length := by
  rw [natMul_bits]
  apply natToBits_length_le
  have hx := bitsToNat_lt_two_pow x
  have hy := bitsToNat_lt_two_pow y
  have hmul : (bitsToNat x + 1) * (bitsToNat y + 1) ≤ 2 ^ x.length * 2 ^ y.length :=
    Nat.mul_le_mul hx hy
  rw [← Nat.pow_add] at hmul
  nlinarith

noncomputable def natPowUnaryCond (s : List Bool) : Bool :=
  !(pairSnd (pairFst s)).isEmpty

noncomputable def natPowUnaryStep (s : List Bool) : List Bool :=
  encodePair
    (encodePair (pairFst (pairFst s)) (pairSnd (pairFst s)).tail)
    (natMul (pairSnd s) (pairFst (pairFst s)))

private lemma natPowUnary_term :
    ∀ (k : ℕ) (s : List Bool), (pairSnd (pairFst s)).length ≤ k →
      natPowUnaryCond (boundedLoopAux natPowUnaryCond natPowUnaryStep k s) = false
  | k, s, hk => by
    by_cases hc : natPowUnaryCond s = true
    · have hne : pairSnd (pairFst s) ≠ [] := by intro h0; simp [natPowUnaryCond, h0] at hc
      rcases Nat.exists_eq_succ_of_ne_zero (by
        have := List.length_pos_of_ne_nil hne; omega : k ≠ 0) with ⟨k', rfl⟩
      rw [boundedLoopAux, hc]; simp only [↓reduceIte]
      apply natPowUnary_term k'
      simp only [natPowUnaryStep, pairFst_encodePair, pairSnd_encodePair, List.length_tail]
      have := List.length_pos_of_ne_nil hne; omega
    · have hcf := Bool.eq_false_iff.mpr hc
      rw [boundedLoopAux_of_false hcf]; exact hcf

private lemma natPowUnary_len :
    ∀ (k : ℕ) (s : List Bool),
      (boundedLoopAux natPowUnaryCond natPowUnaryStep k s).length ≤
        max s.length
          (2 * (2 * (pairFst (pairFst s)).length + 1 + (pairSnd (pairFst s)).length) + 1 +
            ((pairSnd s).length + k * (pairFst (pairFst s)).length))
  | 0, s => by simp [boundedLoopAux]
  | k + 1, s => by
    by_cases hc : natPowUnaryCond s = true
    · rw [boundedLoopAux, hc]; simp only [↓reduceIte]
      let s₁ := natPowUnaryStep s
      have ih := natPowUnary_len k s₁
      have ha : (pairFst (pairFst s₁)).length = (pairFst (pairFst s)).length := by
        simp [s₁, natPowUnaryStep]
      have hu : (pairSnd (pairFst s₁)).length ≤ (pairSnd (pairFst s)).length := by
        simp [s₁, natPowUnaryStep]
      have hacc : (pairSnd s₁).length ≤ (pairSnd s).length + (pairFst (pairFst s)).length := by
        dsimp [s₁, natPowUnaryStep]
        simp only [pairSnd_encodePair]
        exact natMul_length_le (pairSnd s) (pairFst (pairFst s))
      have hs1_eq : s₁.length =
          2 * (2 * (pairFst (pairFst s₁)).length + 1 + (pairSnd (pairFst s₁)).length) + 1 +
            (pairSnd s₁).length := by
        dsimp [s₁, natPowUnaryStep]
        rw [encodePair_length, encodePair_length]
        simp only [pairFst_encodePair, pairSnd_encodePair]
      have hb_le : (pairFst (pairFst s)).length ≤ (k + 1) * (pairFst (pairFst s)).length := by
        rw [Nat.succ_mul]; omega
      have hs1_len : s₁.length ≤
          2 * (2 * (pairFst (pairFst s)).length + 1 + (pairSnd (pairFst s)).length) + 1 +
            ((pairSnd s).length + (k + 1) * (pairFst (pairFst s)).length) := by
        omega
      have hsub : (pairSnd s₁).length + k * (pairFst (pairFst s₁)).length ≤
          (pairSnd s).length + (k + 1) * (pairFst (pairFst s)).length := by
        rw [ha, Nat.succ_mul]
        omega
      change (boundedLoopAux natPowUnaryCond natPowUnaryStep k s₁).length ≤ _
      omega
    · rw [boundedLoopAux_of_false (Bool.eq_false_iff.mpr hc)]; exact le_max_left _ _

/-- Variable-base variable-exponent power: given `encodePair aBits uExp`,
returns `natToBits ((bitsToNat aBits) ^ uExp.length)`. -/
noncomputable def natPowUnary (q : List Bool) : List Bool :=
  pairSnd (boundedLoopFn natPowUnaryCond natPowUnaryStep Polynomial.X
    (encodePair (encodePair (pairFst q) (pairSnd q)) [true]))

private lemma natPowUnary_aux_spec :
    ∀ (uRem aBits : List Bool) (acc k : ℕ), uRem.length ≤ k →
      pairSnd (boundedLoopAux natPowUnaryCond natPowUnaryStep k
        (encodePair (encodePair aBits uRem) (natToBits acc))) =
        natToBits (acc * (bitsToNat aBits) ^ uRem.length)
  | [], aBits, acc, k, _ => by
    rw [boundedLoopAux_of_false (by simp [natPowUnaryCond])]
    simp
  | b :: bs, aBits, acc, k, hk => by
    rcases Nat.exists_eq_succ_of_ne_zero (by simp at hk; omega : k ≠ 0) with ⟨k', rfl⟩
    have hc : natPowUnaryCond (encodePair (encodePair aBits (b :: bs)) (natToBits acc)) = true := by
      simp [natPowUnaryCond]
    rw [boundedLoopAux, hc]
    simp only [↓reduceIte, natPowUnaryStep, pairFst_encodePair, pairSnd_encodePair,
      List.tail_cons, natMul_bits, bitsToNat_natToBits]
    rw [natPowUnary_aux_spec bs aBits (acc * bitsToNat aBits) k' (by simp at hk; omega)]
    simp only [List.length_cons, pow_succ', mul_assoc]

@[simp]
theorem natPowUnary_eq (aBits uExp : List Bool) :
    natPowUnary (encodePair aBits uExp) = natToBits ((bitsToNat aBits) ^ uExp.length) := by
  dsimp [natPowUnary, boundedLoopFn]
  simp only [pairFst_encodePair, pairSnd_encodePair, Polynomial.eval_X]
  have hle : uExp.length ≤ (encodePair (encodePair aBits uExp) [true]).length := by
    simp only [encodePair_length, List.length_singleton]; omega
  have h := natPowUnary_aux_spec uExp aBits 1 _ hle
  simpa [natToBits] using h

theorem isPolyTimeFn_natPowUnary : IsPolyTimeFn natPowUnary := by
  have hCond : IsPolyTimeFn (fun s => [natPowUnaryCond s]) :=
    IsPolyTimeFn.boolNot (IsPolyTimeFn.fst.comp IsPolyTimeFn.snd |>.isEmpty)
  have hStep : IsPolyTimeFn natPowUnaryStep :=
    ((IsPolyTimeFn.fst.comp IsPolyTimeFn.fst).pair
      ((IsPolyTimeFn.fst.comp IsPolyTimeFn.snd).tail)).pair
      (IsPolyTimeFn.snd.natMul (IsPolyTimeFn.fst.comp IsPolyTimeFn.fst))
  have hLoop := IsPolyTimeFn.boundedLoop hCond hStep Polynomial.X
    (4 * Polynomial.X ^ 2 + 4 * Polynomial.X + 20)
    (fun s => by
      simpa [Polynomial.eval_X] using
        natPowUnary_term s.length s (le_trans (pairSnd_length_le _) (pairFst_length_le s)))
    (fun s k hk => by
      simp only [Polynomial.eval_X] at hk
      have hlen := natPowUnary_len k s
      have ha : (pairFst (pairFst s)).length ≤ s.length :=
        le_trans (pairFst_length_le _) (pairFst_length_le s)
      have hu : (pairSnd (pairFst s)).length ≤ s.length :=
        le_trans (pairSnd_length_le _) (pairFst_length_le s)
      have hacc : (pairSnd s).length ≤ s.length := pairSnd_length_le s
      have hka : k * (pairFst (pairFst s)).length ≤ s.length * s.length :=
        Nat.mul_le_mul hk ha
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_ofNat, Polynomial.eval_X]
      refine le_trans hlen (max_le ?_ ?_)
      · nlinarith
      · nlinarith)
  have hInit : IsPolyTimeFn (fun q => encodePair (encodePair (pairFst q) (pairSnd q)) [true]) :=
    (IsPolyTimeFn.fst.pair IsPolyTimeFn.snd).pair (IsPolyTimeFn.const [true])
  exact (hInit.comp hLoop).comp IsPolyTimeFn.snd

/-! ### `countNonEmptyUnary`: count nonempty words in an encoded list (markers `≠ 0`) -/

noncomputable def countNonEmptyCond (s : List Bool) : Bool :=
  !(pairFst s).isEmpty

noncomputable def countNonEmptyStep (s : List Bool) : List Bool :=
  encodePair (listTail (pairFst s))
    (if (listHead (pairFst s)).isEmpty then pairSnd s else true :: pairSnd s)

private lemma countNonEmpty_term :
    ∀ (k : ℕ) (s : List Bool), (pairFst s).length ≤ k →
      countNonEmptyCond (boundedLoopAux countNonEmptyCond countNonEmptyStep k s) = false
  | k, s, hk => by
    by_cases hc : countNonEmptyCond s = true
    · have hne : pairFst s ≠ [] := by intro h0; simp [countNonEmptyCond, h0] at hc
      rcases Nat.exists_eq_succ_of_ne_zero (by
        have := List.length_pos_of_ne_nil hne; omega : k ≠ 0) with ⟨k', rfl⟩
      rw [boundedLoopAux, hc]; simp only [↓reduceIte]
      apply countNonEmpty_term k'
      simp only [countNonEmptyStep, pairFst_encodePair]
      have := listTail_length_lt hne; omega
    · have hcf := Bool.eq_false_iff.mpr hc
      rw [boundedLoopAux_of_false hcf]; exact hcf

private lemma countNonEmpty_len :
    ∀ (k : ℕ) (s : List Bool),
      (boundedLoopAux countNonEmptyCond countNonEmptyStep k s).length ≤
        max s.length (2 * (pairFst s).length + 1 + ((pairSnd s).length + k))
  | 0, s => by simp [boundedLoopAux]
  | k + 1, s => by
    by_cases hc : countNonEmptyCond s = true
    · have hne : pairFst s ≠ [] := by intro h0; simp [countNonEmptyCond, h0] at hc
      rw [boundedLoopAux, hc]; simp only [↓reduceIte]
      let s₁ := countNonEmptyStep s
      have ih := countNonEmpty_len k s₁
      have h1 : (pairFst s₁).length ≤ (pairFst s).length := by
        dsimp [s₁, countNonEmptyStep]; simp only [pairFst_encodePair]
        exact (listTail_length_lt hne).le
      have h2 : (pairSnd s₁).length ≤ (pairSnd s).length + 1 := by
        dsimp [s₁, countNonEmptyStep]; simp only [pairSnd_encodePair]
        split_ifs <;> simp
      have hlen : s₁.length ≤ 2 * (pairFst s).length + 1 + ((pairSnd s).length + (k + 1)) := by
        dsimp [s₁, countNonEmptyStep]; rw [encodePair_length]
        dsimp [s₁, countNonEmptyStep] at h1 h2
        simp only [pairFst_encodePair, pairSnd_encodePair] at h1 h2
        omega
      change (boundedLoopAux countNonEmptyCond countNonEmptyStep k s₁).length ≤ _
      omega
    · rw [boundedLoopAux_of_false (Bool.eq_false_iff.mpr hc)]; exact le_max_left _ _

/-- Unary count of nonempty elements in an encoded list `b`. For `b = encodeNatWord w`,
its length equals the number of nonzero letters in `w`. -/
noncomputable def countNonEmptyUnary (b : List Bool) : List Bool :=
  pairSnd (boundedLoopFn countNonEmptyCond countNonEmptyStep Polynomial.X (encodePair b []))

private lemma countNonEmpty_aux_encodeList :
    ∀ (L : List (List Bool)) (acc : List Bool) (k : ℕ), (encodeList L).length ≤ k →
      (pairSnd (boundedLoopAux countNonEmptyCond countNonEmptyStep k
        (encodePair (encodeList L) acc))).length =
        L.countP (fun c => !c.isEmpty) + acc.length
  | [], acc, k, _ => by
    rw [encodeList_nil, boundedLoopAux_of_false (by simp [countNonEmptyCond])]
    simp
  | c :: cs, acc, k, hk => by
    rcases Nat.exists_eq_succ_of_ne_zero (by simp at hk; omega : k ≠ 0) with ⟨k', rfl⟩
    have hc : countNonEmptyCond (encodePair (encodeList (c :: cs)) acc) = true := by
      simp [countNonEmptyCond]
    rw [boundedLoopAux, hc]
    simp only [↓reduceIte, countNonEmptyStep, pairFst_encodePair, pairSnd_encodePair,
      listTail_encodeList_cons, listHead_encodeList_cons]
    have hk' : (encodeList cs).length ≤ k' := by
      simp only [encodeList_cons, List.length_cons, encodePair_length] at hk; omega
    rw [countNonEmpty_aux_encodeList cs _ k' hk']
    cases c with
    | nil => simp
    | cons _ _ => simp; omega

private lemma countNonEmptyUnary_encodeNatWord_length (w : List ℕ) :
    (countNonEmptyUnary (encodeNatWord w)).length = w.countP (fun c => decide (c ≠ 0)) := by
  dsimp [countNonEmptyUnary, encodeNatWord, boundedLoopFn]
  simp only [Polynomial.eval_X]
  have hle : (encodeList (w.map natToBits)).length ≤
      (encodePair (encodeList (w.map natToBits)) []).length := by
    simp [encodePair_length]; omega
  rw [countNonEmpty_aux_encodeList _ [] _ hle, List.length_nil, Nat.add_zero, List.countP_map]
  congr 1
  ext c
  cases c with
  | zero => simp [natToBits]
  | succ c' => simp [natToBits]

private lemma isPolyTimeFn_countNonEmptyUnary : IsPolyTimeFn countNonEmptyUnary := by
  have hCond : IsPolyTimeFn (fun s => [countNonEmptyCond s]) :=
    IsPolyTimeFn.boolNot IsPolyTimeFn.fst.isEmpty
  have hStep : IsPolyTimeFn countNonEmptyStep :=
    IsPolyTimeFn.fst.listTail.pair
      (IsPolyTimeFn.ite IsPolyTimeFn.fst.listHead.isEmpty
        IsPolyTimeFn.snd (IsPolyTimeFn.snd.cons true))
  have hLoop := IsPolyTimeFn.boundedLoop hCond hStep Polynomial.X (4 * Polynomial.X + 1)
    (fun s => by simpa [Polynomial.eval_X] using countNonEmpty_term s.length s (pairFst_length_le s))
    (fun s k hk => by
      simp only [Polynomial.eval_X] at hk
      have hlen := countNonEmpty_len k s
      have h1 := pairFst_length_le s
      have h2 := pairSnd_length_le s
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X,
        Polynomial.eval_one]
      omega)
  exact ((IsPolyTimeFn.id.pair (IsPolyTimeFn.const [])).comp hLoop).comp IsPolyTimeFn.snd

private lemma tail3_isEmpty_iff (l : List Bool) :
    l.tail.tail.tail.isEmpty = true ↔ l.length ≤ 3 := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;> simp

/-! ### `unaryDrop`: peel `uW.length` elements from `uMax` -/

noncomputable def unaryDropCond (s : List Bool) : Bool :=
  !(pairFst s).isEmpty && !(pairSnd s).isEmpty

noncomputable def unaryDropStep (s : List Bool) : List Bool :=
  encodePair (pairFst s).tail (pairSnd s).tail

private lemma unaryDrop_term :
    ∀ (k : ℕ) (s : List Bool), (pairFst s).length ≤ k →
      unaryDropCond (boundedLoopAux unaryDropCond unaryDropStep k s) = false
  | k, s, hk => by
    by_cases hc : unaryDropCond s = true
    · have hne : pairFst s ≠ [] := by intro h0; simp [unaryDropCond, h0] at hc
      rcases Nat.exists_eq_succ_of_ne_zero (by
        have := List.length_pos_of_ne_nil hne; omega : k ≠ 0) with ⟨k', rfl⟩
      rw [boundedLoopAux, hc]; simp only [↓reduceIte]
      apply unaryDrop_term k'
      simp only [unaryDropStep, pairFst_encodePair, List.length_tail]
      have := List.length_pos_of_ne_nil hne; omega
    · have hcf := Bool.eq_false_iff.mpr hc
      rw [boundedLoopAux_of_false hcf]; exact hcf

private lemma unaryDrop_len :
    ∀ (k : ℕ) (s : List Bool),
      (boundedLoopAux unaryDropCond unaryDropStep k s).length ≤
        max s.length (2 * (pairFst s).length + 1 + (pairSnd s).length)
  | 0, s => by simp [boundedLoopAux]
  | k + 1, s => by
    by_cases hc : unaryDropCond s = true
    · rw [boundedLoopAux, hc]; simp only [↓reduceIte]
      have ih := unaryDrop_len k (unaryDropStep s)
      have h1 : (pairFst (unaryDropStep s)).length ≤ (pairFst s).length := by simp [unaryDropStep]
      have h2 : (pairSnd (unaryDropStep s)).length ≤ (pairSnd s).length := by simp [unaryDropStep]
      have hlen : (unaryDropStep s).length ≤ 2 * (pairFst s).length + 1 + (pairSnd s).length := by
        simp only [unaryDropStep, encodePair_length]; simp; omega
      omega
    · rw [boundedLoopAux_of_false (Bool.eq_false_iff.mpr hc)]; exact le_max_left _ _

/-- Given `encodePair uMax uW`, peels heads from both until either is empty, returning remaining `uMax`. -/
noncomputable def unaryDrop (q : List Bool) : List Bool :=
  pairFst (boundedLoopFn unaryDropCond unaryDropStep Polynomial.X q)

private lemma unaryDrop_aux_length :
    ∀ (u v : List Bool) (k : ℕ), u.length ≤ k →
      (pairFst (boundedLoopAux unaryDropCond unaryDropStep k (encodePair u v))).length =
        u.length - v.length
  | [], v, k, _ => by
    rw [boundedLoopAux_of_false (by simp [unaryDropCond])]
    simp
  | a :: us, [], k, _ => by
    rw [boundedLoopAux_of_false (by simp [unaryDropCond])]
    simp
  | a :: us, b :: vs, k, hk => by
    rcases Nat.exists_eq_succ_of_ne_zero (by simp at hk; omega : k ≠ 0) with ⟨k', rfl⟩
    have hc : unaryDropCond (encodePair (a :: us) (b :: vs)) = true := by simp [unaryDropCond]
    rw [boundedLoopAux, hc]
    simp only [↓reduceIte, unaryDropStep, pairFst_encodePair, pairSnd_encodePair, List.tail_cons]
    rw [unaryDrop_aux_length us vs k' (by simp at hk; omega)]
    simp only [List.length_cons]
    omega

@[simp]
theorem unaryDrop_length (u v : List Bool) :
    (unaryDrop (encodePair u v)).length = u.length - v.length := by
  dsimp [unaryDrop, boundedLoopFn]
  simp only [Polynomial.eval_X]
  have hle : u.length ≤ (encodePair u v).length := by simp [encodePair_length]; omega
  exact unaryDrop_aux_length u v _ hle

theorem isPolyTimeFn_unaryDrop : IsPolyTimeFn unaryDrop := by
  have hCond : IsPolyTimeFn (fun s => [unaryDropCond s]) :=
    IsPolyTimeFn.boolAnd (IsPolyTimeFn.boolNot IsPolyTimeFn.fst.isEmpty)
      (IsPolyTimeFn.boolNot IsPolyTimeFn.snd.isEmpty)
  have hStep : IsPolyTimeFn unaryDropStep := IsPolyTimeFn.fst.tail.pair IsPolyTimeFn.snd.tail
  have hLoop := IsPolyTimeFn.boundedLoop hCond hStep Polynomial.X (3 * Polynomial.X + 4)
    (fun s => by simpa [Polynomial.eval_X] using unaryDrop_term s.length s (pairFst_length_le s))
    (fun s k _ => by
      have hlen := unaryDrop_len k s
      have h1 := pairFst_length_le s
      have h2 := pairSnd_length_le s
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
      omega)
  exact hLoop.comp IsPolyTimeFn.fst

/-! ### `varAlpha_listMaxLenWord`: longest element in an encoded list -/

noncomputable def varAlpha_maxLenWordCond (s : List Bool) : Bool :=
  !(pairFst s).isEmpty

noncomputable def varAlpha_maxLenWordStep (s : List Bool) : List Bool :=
  let cur := pairFst s
  let acc := pairSnd s
  let hd := listHead cur
  encodePair (listTail cur) (if decide (acc.length ≤ hd.length) then hd else acc)

private lemma maxLenWord_term :
    ∀ (k : ℕ) (s : List Bool), (pairFst s).length ≤ k →
      varAlpha_maxLenWordCond (boundedLoopAux varAlpha_maxLenWordCond varAlpha_maxLenWordStep k s) = false
  | k, s, hk => by
    by_cases hc : varAlpha_maxLenWordCond s = true
    · have hne : pairFst s ≠ [] := by intro h0; simp [varAlpha_maxLenWordCond, h0] at hc
      rcases Nat.exists_eq_succ_of_ne_zero (by
        have := List.length_pos_of_ne_nil hne; omega : k ≠ 0) with ⟨k', rfl⟩
      rw [boundedLoopAux, hc]; simp only [↓reduceIte]
      apply maxLenWord_term k'
      simp only [varAlpha_maxLenWordStep, pairFst_encodePair]
      have := listTail_length_lt hne; omega
    · have hcf := Bool.eq_false_iff.mpr hc
      rw [boundedLoopAux_of_false hcf]; exact hcf

private lemma maxLenWord_len :
    ∀ (k : ℕ) (s : List Bool),
      (boundedLoopAux varAlpha_maxLenWordCond varAlpha_maxLenWordStep k s).length ≤
        max s.length (2 * (pairFst s).length + 1 + max (pairSnd s).length (pairFst s).length)
  | 0, s => by simp [boundedLoopAux]
  | k + 1, s => by
    by_cases hc : varAlpha_maxLenWordCond s = true
    · have hne : pairFst s ≠ [] := by intro h0; simp [varAlpha_maxLenWordCond, h0] at hc
      rw [boundedLoopAux, hc]; simp only [↓reduceIte]
      let s₁ := varAlpha_maxLenWordStep s
      have ih := maxLenWord_len k s₁
      have hfst : (pairFst s₁).length ≤ (pairFst s).length := by
        dsimp [s₁, varAlpha_maxLenWordStep]; simp only [pairFst_encodePair]; exact (listTail_length_lt hne).le
      have hhead : (listHead (pairFst s)).length ≤ (pairFst s).length :=
        (listHead_length_lt hne).le
      have hsnd : (pairSnd s₁).length ≤ max (pairSnd s).length (pairFst s).length := by
        dsimp [s₁, varAlpha_maxLenWordStep]; simp only [pairSnd_encodePair]
        split_ifs <;> omega
      have hs1_len : s₁.length ≤
          2 * (pairFst s).length + 1 + max (pairSnd s).length (pairFst s).length := by
        dsimp [s₁, varAlpha_maxLenWordStep]; rw [encodePair_length]
        dsimp [s₁, varAlpha_maxLenWordStep] at hfst hsnd
        simp only [pairFst_encodePair, pairSnd_encodePair] at hfst hsnd
        omega
      change (boundedLoopAux varAlpha_maxLenWordCond varAlpha_maxLenWordStep k s₁).length ≤ _
      omega
    · rw [boundedLoopAux_of_false (Bool.eq_false_iff.mpr hc)]; exact le_max_left _ _

noncomputable def varAlpha_listMaxLenWord (z : List Bool) : List Bool :=
  pairSnd (boundedLoopFn varAlpha_maxLenWordCond varAlpha_maxLenWordStep Polynomial.X (encodePair z []))

private lemma maxLenWord_aux_encodeList :
    ∀ (L : List (List Bool)) (acc : List Bool) (k : ℕ), (encodeList L).length ≤ k →
      (pairSnd (boundedLoopAux varAlpha_maxLenWordCond varAlpha_maxLenWordStep k
        (encodePair (encodeList L) acc))).length =
        (L.map List.length).foldl max acc.length
  | [], acc, k, _ => by
    rw [encodeList_nil, boundedLoopAux_of_false (by simp [varAlpha_maxLenWordCond])]
    simp
  | x :: xs, acc, k, hk => by
    rcases Nat.exists_eq_succ_of_ne_zero (by simp at hk; omega : k ≠ 0) with ⟨k', rfl⟩
    have hc : varAlpha_maxLenWordCond (encodePair (encodeList (x :: xs)) acc) = true := by
      simp [varAlpha_maxLenWordCond]
    rw [boundedLoopAux, hc]
    simp only [↓reduceIte, varAlpha_maxLenWordStep, pairFst_encodePair, pairSnd_encodePair,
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
    (varAlpha_listMaxLenWord (encodeList L)).length = (L.map List.length).foldl max 0 := by
  dsimp [varAlpha_listMaxLenWord, boundedLoopFn]
  simp only [Polynomial.eval_X]
  have hle : (encodeList L).length ≤ (encodePair (encodeList L) []).length := by
    simp [encodePair_length]; omega
  simpa using maxLenWord_aux_encodeList L [] _ hle

private lemma le_listMaxLenWord_encodeList {L : List (List Bool)} {b : List Bool} (hb : b ∈ L) :
    b.length ≤ (varAlpha_listMaxLenWord (encodeList L)).length := by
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
    IsPolyTimeFn (fun x => SharpCubicCodeCompletion.varAlpha_listMaxLenWord (f x)) := by
  have hCond : IsPolyTimeFn (fun s => [varAlpha_maxLenWordCond s]) :=
    IsPolyTimeFn.boolNot IsPolyTimeFn.fst.isEmpty
  have hStep : IsPolyTimeFn varAlpha_maxLenWordStep := by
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

end PolyTimePrimitives

/-! ## Section 4: Variable-Alphabet Cap-3 Verifier & `varAlphaCap3_inNP` -/

section VarAlphaCap3InNP

/-- Polynomial-time verifier for `VarAlphaCap3FMCInclusion`, taking `encodePair x w`. -/
noncomputable def varAlphaCap3Verify (z : List Bool) : Bool :=
  let x := pairFst z
  let w := pairSnd z
  isValidVarCodeInst x &&
  if (pairFst x).isEmpty then
    (pairSnd x).isEmpty && w.isEmpty
  else
    let aBits := unaryToNat (pairFst x)
    isValidList w &&
    listNodup w &&
    listAllWithEnv (fun q =>
      isValidNatWordUnder (pairFst q) (pairSnd q) &&
      (countNonEmptyUnary (pairSnd q)).tail.tail.tail.isEmpty)
      (encodePair aBits w) &&
    listSubset (pairSnd x) w &&
    sardinasPattersonIsCode w &&
    let uMax := varAlpha_listMaxLenWord (listMap (fun b => natToUnaryBounded (encodePair b (listLength b))) w)
    (listSumNat (listMapWithEnv (fun q =>
      natPowUnary (encodePair (pairFst (pairFst q))
        (unaryDrop (encodePair (pairSnd (pairFst q))
          (natToUnaryBounded (encodePair (pairSnd q) (listLength (pairSnd q))))))))
      (encodePair (encodePair aBits uMax) w)) == natPowUnary (encodePair aBits uMax))

theorem isPolyTimeFn_varAlphaCap3Verify :
    IsPolyTimeFn (fun z => [varAlphaCap3Verify z]) := by
  have hx := IsPolyTimeFn.fst
  have hw := IsPolyTimeFn.snd
  have hA_empty := hx.comp IsPolyTimeFn.fst |>.isEmpty
  have haBits := hx.comp IsPolyTimeFn.fst |>.unaryToNat
  have hZeroBranch := IsPolyTimeFn.boolAnd (hx.comp IsPolyTimeFn.snd |>.isEmpty) hw.isEmpty
  have hWordPred : IsPolyTimeFn (fun q =>
      [isValidNatWordUnder (pairFst q) (pairSnd q) &&
        (countNonEmptyUnary (pairSnd q)).tail.tail.tail.isEmpty]) :=
    IsPolyTimeFn.boolAnd
      (IsPolyTimeFn.isValidNatWordUnder IsPolyTimeFn.fst IsPolyTimeFn.snd)
      ((IsPolyTimeFn.snd.comp isPolyTimeFn_countNonEmptyUnary).tail.tail.tail.isEmpty)
  have hAllWords := (haBits.pair hw).comp (IsPolyTimeFn.listAllWithEnv hWordPred)
  have huMax : IsPolyTimeFn (fun z =>
      varAlpha_listMaxLenWord (listMap (fun b => natToUnaryBounded (encodePair b (listLength b))) (pairSnd z))) :=
    isPolyTimeFn_listMaxLenWord
      (hw.comp (IsPolyTimeFn.listMap (IsPolyTimeFn.id.natToUnaryBounded IsPolyTimeFn.id.listLength)))
  have hPowBody : IsPolyTimeFn (fun q =>
      natPowUnary (encodePair (pairFst (pairFst q))
        (unaryDrop (encodePair (pairSnd (pairFst q))
          (natToUnaryBounded (encodePair (pairSnd q) (listLength (pairSnd q)))))))) := by
    have hqA := IsPolyTimeFn.fst.comp IsPolyTimeFn.fst
    have hqUMax := IsPolyTimeFn.fst.comp IsPolyTimeFn.snd
    have hqB := IsPolyTimeFn.snd
    have hLenB := hqB.natToUnaryBounded hqB.listLength
    have hDrop := (hqUMax.pair hLenB).comp isPolyTimeFn_unaryDrop
    exact (hqA.pair hDrop).comp isPolyTimeFn_natPowUnary
  have hMapPows := ((haBits.pair huMax).pair hw).comp (IsPolyTimeFn.listMapWithEnv hPowBody)
  have hKraft := (hMapPows.listSumNat).eq ((haBits.pair huMax).comp isPolyTimeFn_natPowUnary)
  have hPosBranch :=
    IsPolyTimeFn.boolAnd hw.isValidList
      (IsPolyTimeFn.boolAnd hw.listNodup
        (IsPolyTimeFn.boolAnd hAllWords
          (IsPolyTimeFn.boolAnd ((hx.comp IsPolyTimeFn.snd).listSubset hw)
            (IsPolyTimeFn.boolAnd hw.sardinasPattersonIsCode hKraft))))
  have hIte : IsPolyTimeFn (fun z =>
      [if (pairFst (pairFst z)).isEmpty then ((pairSnd (pairFst z)).isEmpty && (pairSnd z).isEmpty)
       else (isValidList (pairSnd z) && listNodup (pairSnd z) &&
         listAllWithEnv (fun q => isValidNatWordUnder (pairFst q) (pairSnd q) &&
           (countNonEmptyUnary (pairSnd q)).tail.tail.tail.isEmpty)
           (encodePair (unaryToNat (pairFst (pairFst z))) (pairSnd z)) &&
         listSubset (pairSnd (pairFst z)) (pairSnd z) &&
         sardinasPattersonIsCode (pairSnd z) &&
         (listSumNat (listMapWithEnv (fun q =>
           natPowUnary (encodePair (pairFst (pairFst q))
             (unaryDrop (encodePair (pairSnd (pairFst q))
               (natToUnaryBounded (encodePair (pairSnd q) (listLength (pairSnd q))))))))
           (encodePair (encodePair (unaryToNat (pairFst (pairFst z)))
             (varAlpha_listMaxLenWord (listMap (fun b => natToUnaryBounded (encodePair b (listLength b))) (pairSnd z))))
             (pairSnd z))) ==
           natPowUnary (encodePair (unaryToNat (pairFst (pairFst z)))
             (varAlpha_listMaxLenWord (listMap (fun b => natToUnaryBounded (encodePair b (listLength b))) (pairSnd z))))))]) := by
    convert IsPolyTimeFn.ite hA_empty hZeroBranch hPosBranch using 2
    rename_i z
    by_cases h : (pairFst (pairFst z)).isEmpty <;> simp [h, Bool.and_assoc]
  have hRes := IsPolyTimeFn.boolAnd (hx.comp isPolyTimeFn_isValidVarCodeInst) hIte
  convert hRes using 2
  simp only [varAlphaCap3Verify, Bool.and_assoc]

private lemma natToUnaryBounded_encodeFinWord {A_size : ℕ} (w : List (Fin A_size)) :
    natToUnaryBounded (encodePair (encodeFinWord w) (listLength (encodeFinWord w))) =
      List.replicate w.length true := by
  have hlen : w.length ≤ (encodeFinWord w).length := by
    simpa [encodeFinWord] using encodeNatWord_len_ge (w.map Fin.val)
  dsimp [encodeFinWord, encodeNatWord] at hlen ⊢
  rw [listLength_encodeList, List.length_map, List.length_map,
    natToUnaryBounded_encodePair, bitsToNat_natToBits, min_eq_right hlen]

/-- Uniform polynomial witness bound for `VarAlphaCap3FMCInclusion`. -/
noncomputable def varAlphaCap3WitPoly : Polynomial ℕ :=
  let RPoly : Polynomial ℕ := 8 * Polynomial.X ^ 2 + 34 * Polynomial.X + 27
  let LPoly : Polynomial ℕ := 4 * RPoly + 3
  let cardPoly : Polynomial ℕ := 4 * (Polynomial.X + 1) ^ 3 * (RPoly + 1) ^ 4
  cardPoly * (2 * (LPoly * (2 * Polynomial.X + 2)) + 2)

/-- Theorem `thm:complexity` (growing-alphabet `InNP` membership):
`VarAlphaCap3FMCInclusion ∈ NP`. -/
theorem varAlphaCap3_inNP : InNP VarAlphaCap3FMCInclusion := by
  refine ⟨varAlphaCap3Verify, varAlphaCap3WitPoly, isPolyTimeFn_varAlphaCap3Verify, fun x => ?_⟩
  constructor
  · rintro ⟨A_size, D, hD, rfl, hcomp⟩
    cases A_size with
    | zero =>
      dsimp at hcomp
      subst hcomp
      refine ⟨[], by simp [varAlphaCap3WitPoly], ?_⟩
      have hv := (isValidVarCodeInst_iff (encodeVarCodeInst 0 [])).mpr ⟨0, [], by simp, rfl⟩
      dsimp [varAlphaCap3Verify]
      simpa [encodeVarCodeInst] using hv
    | succ A' =>
      let A_size := A' + 1
      let a : Fin A_size := ⟨0, Nat.succ_pos A'⟩
      let X : Set (List (Fin A_size)) := natWordListToFinSet A_size D
      have hXfin : X.Finite :=
        (List.finite_toSet D).preimage (List.map_injective_iff.mpr Fin.val_injective).injOn
      dsimp at hcomp
      obtain ⟨n, hn1, hn2H, hord⟩ := thm_order a hXfin hcomp
      obtain ⟨C_fin, hC_max, hXC, hC_cap, _, hC_run, hC_len⟩ := prop_runs_card_bound a hXfin hord
      set xLen := (encodeVarCodeInst A_size D).length
      have hA_le_x : A_size ≤ xLen := encodeVarCodeInst_A_le
      have hA_bits_le : (natToBits A_size).length ≤ xLen :=
        (natToBits_length_le A_size A_size Nat.lt_two_pow_self).trans hA_le_x
      have hH_le : heightBound a X ≤ xLen + 1 := by
        refine max_le (by omega) (csSup_le ⟨0, Set.mem_insert 0 _⟩ ?_)
        rintro m (rfl | ⟨w, hw, rfl⟩)
        · omega
        · have h1 := maxARun_le_length a w
          have h2 : w.length = (w.map Fin.val).length := (List.length_map Fin.val).symm
          have h3 := word_len_le_encodeVarCodeInst (A_size := A_size) hw
          omega
      set H := heightBound a X
      have hn_le : n ≤ 2 * xLen + 2 := by omega
      let R := 2 * H + 2 * n ^ 2 + 8 * n + 1
      let L := 4 * R + 3
      let RPoly : Polynomial ℕ := 8 * Polynomial.X ^ 2 + 34 * Polynomial.X + 27
      let LPoly : Polynomial ℕ := 4 * RPoly + 3
      let cardPoly : Polynomial ℕ := 4 * (Polynomial.X + 1) ^ 3 * (RPoly + 1) ^ 4
      have hR_le : R ≤ RPoly.eval xLen := by
        have hn2 : n ^ 2 ≤ (2 * xLen + 2) ^ 2 := Nat.pow_le_pow_left hn_le 2
        dsimp [R, RPoly]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
          Polynomial.eval_X, Polynomial.eval_ofNat]
        nlinarith
      have hL_le : L ≤ LPoly.eval xLen := by
        dsimp [L, LPoly]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat]
        omega
      have hC_card : C_fin.card ≤ cardPoly.eval xLen := by
        have hA1 : 1 ≤ A_size := Nat.succ_pos A'
        have hsum := card_cap3_words_le_fin hA1 R C_fin
          (fun w hw => ⟨hC_cap w hw, hC_run w hw⟩)
        have hterm : ∀ j ∈ Finset.range 4,
            (A_size - 1) ^ j * (R + 1) ^ (j + 1) ≤
              (xLen + 1) ^ 3 * (RPoly.eval xLen + 1) ^ 4 := by
          intro j hj
          have hj3 : j ≤ 3 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have h1 : (A_size - 1) ^ j ≤ (xLen + 1) ^ 3 := by
            calc (A_size - 1) ^ j
                ≤ (xLen + 1) ^ j := Nat.pow_le_pow_left (by omega) j
              _ ≤ (xLen + 1) ^ 3 := Nat.pow_le_pow_right (by omega) hj3
          have h2 : (R + 1) ^ (j + 1) ≤ (RPoly.eval xLen + 1) ^ 4 := by
            calc (R + 1) ^ (j + 1)
                ≤ (RPoly.eval xLen + 1) ^ (j + 1) := Nat.pow_le_pow_left (by omega) (j + 1)
              _ ≤ (RPoly.eval xLen + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
          exact Nat.mul_le_mul h1 h2
        have hsum_le : ∑ j ∈ Finset.range 4, (A_size - 1) ^ j * (R + 1) ^ (j + 1) ≤
            ∑ _j ∈ Finset.range 4, (xLen + 1) ^ 3 * (RPoly.eval xLen + 1) ^ 4 :=
          Finset.sum_le_sum hterm
        simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hsum_le
        have heval : cardPoly.eval xLen = 4 * (xLen + 1) ^ 3 * (RPoly.eval xLen + 1) ^ 4 := by
          dsimp [cardPoly]
          simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow,
            Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat]
        calc C_fin.card
            ≤ ∑ j ∈ Finset.range 4, (A_size - 1) ^ j * (R + 1) ^ (j + 1) := hsum
          _ ≤ 4 * ((xLen + 1) ^ 3 * (RPoly.eval xLen + 1) ^ 4) := hsum_le
          _ = cardPoly.eval xLen := by rw [heval]; ring
      let C_list : List (List (Fin A_size)) := C_fin.toList
      let C_bits : List (List Bool) := C_list.map encodeFinWord
      have hC_nodup : C_bits.Nodup :=
        (Finset.nodup_toList C_fin).map encodeFinWord_inj
      have hword_len : ∀ b ∈ C_bits, b.length ≤ L * (2 * (natToBits A_size).length + 2) := by
        intro b hb
        rcases List.mem_map.mp hb with ⟨w, hw, rfl⟩
        have hwL : w.length ≤ L := hC_len w (Finset.mem_toList.mp hw)
        dsimp [encodeFinWord, encodeNatWord]
        rw [encodeList_length]
        calc
          (List.map (fun t => 2 * t.length + 2) ((w.map Fin.val).map natToBits)).sum
            ≤ w.length * (2 * (natToBits A_size).length + 2) := by
              rw [List.map_map, List.map_map]
              refine list_sum_map_le w _ _ fun c _ => ?_
              have hc_lt : c.val < 2 ^ (natToBits A_size).length :=
                lt_of_lt_of_le c.isLt (by
                  have hlt := bitsToNat_lt_two_pow (natToBits A_size)
                  rw [bitsToNat_natToBits] at hlt
                  exact hlt.le)
              have hlen_c : (natToBits c.val).length ≤ (natToBits A_size).length :=
                natToBits_length_le (natToBits A_size).length c.val hc_lt
              dsimp only [Function.comp_def]
              omega
          _ ≤ L * (2 * (natToBits A_size).length + 2) :=
              Nat.mul_le_mul_right _ hwL
      have hw_len_bound : (encodeList C_bits).length ≤ varAlphaCap3WitPoly.eval xLen := by
        rw [encodeList_length]
        have hsum_le : (C_bits.map (fun b => 2 * b.length + 2)).sum ≤
            C_bits.length * (2 * (L * (2 * (natToBits A_size).length + 2)) + 2) :=
          list_sum_map_le C_bits _ _ fun b hb => by have := hword_len b hb; omega
        have hCbits_len : C_bits.length ≤ cardPoly.eval xLen := by
          simpa [C_bits, C_list, Finset.length_toList] using hC_card
        have hL_mul : L * (2 * (natToBits A_size).length + 2) ≤
            LPoly.eval xLen * (2 * xLen + 2) :=
          Nat.mul_le_mul hL_le (by omega)
        have hprod : C_bits.length * (2 * (L * (2 * (natToBits A_size).length + 2)) + 2) ≤
            cardPoly.eval xLen * (2 * (LPoly.eval xLen * (2 * xLen + 2)) + 2) :=
          Nat.mul_le_mul hCbits_len (by omega)
        have heval : varAlphaCap3WitPoly.eval xLen =
            cardPoly.eval xLen * (2 * (LPoly.eval xLen * (2 * xLen + 2)) + 2) := by
          dsimp [varAlphaCap3WitPoly, cardPoly, LPoly, RPoly]
          simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow,
            Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat]
        omega
      refine ⟨encodeList C_bits, hw_len_bound, ?_⟩
      simp only [varAlphaCap3Verify, pairFst_encodePair, pairSnd_encodePair]
      have hv := (isValidVarCodeInst_iff (encodeVarCodeInst A_size D)).mpr ⟨A_size, D, hD, rfl⟩
      rw [hv]
      simp only [pairFst_encodePair, pairSnd_encodePair, Bool.true_and, encodeVarCodeInst,
        List.isEmpty_replicate, Nat.add_eq_zero_iff, one_ne_zero, and_false, decide_false,
        Bool.false_eq_true, ↓reduceIte, unaryToNat_replicate]
      simp only [Bool.and_eq_true, and_assoc, beq_iff_eq]
      refine ⟨(isValidList_iff_exists _).mpr ⟨C_bits, rfl⟩,
        by simpa [listNodup_encodeList] using hC_nodup, ?_, ?_, ?_, ?_⟩
      · simp only [listAllWithEnv_encodeList, List.all_eq_true, Bool.and_eq_true,
          pairFst_encodePair, pairSnd_encodePair, C_bits, List.mem_map]
        rintro _ ⟨w, hw, rfl⟩
        refine ⟨(isValidNatWordUnder_iff A_size _).mpr ⟨w.map Fin.val, fun c hc => ?_, rfl⟩, ?_⟩
        · rcases List.mem_map.mp hc with ⟨i, _, rfl⟩; exact i.isLt
        · rw [tail3_isEmpty_iff]
          change (countNonEmptyUnary (encodeNatWord (w.map Fin.val))).length ≤ 3
          rw [countNonEmptyUnary_encodeNatWord_length]
          have hcnt : (w.map Fin.val).countP (fun c => decide (c ≠ 0)) =
              nonACount (0 : ℕ) (w.map Fin.val) := rfl
          rw [hcnt, nonACount_map_val_fin (Nat.succ_pos A') w]
          exact hC_cap w (Finset.mem_toList.mp hw)
      · simp only [listSubset_encodeList, decide_eq_true_eq, List.subset_def, List.mem_map]
        rintro _ ⟨w, hwD, rfl⟩
        have hw_all : ∀ c ∈ w, c < A_size := hD w hwD
        let wFin : List (Fin A_size) := w.pmap (fun c hc => ⟨c, hc⟩) hw_all
        have hwFin_map : wFin.map Fin.val = w := pmap_fin_val_eq w hw_all
        have hwFin_mem : wFin ∈ C_fin := by
          apply hXC
          change wFin.map Fin.val ∈ D
          rw [hwFin_map]
          exact hwD
        dsimp [C_bits]
        rw [List.mem_map]
        exact ⟨wFin, Finset.mem_toList.mpr hwFin_mem, by simp [encodeFinWord, hwFin_map]⟩
      · rw [sardinasPattersonIsCode_iff_isCode]
        have hset : ({b | b ∈ C_bits} : Set (List Bool)) = encodeFinWord '' (C_fin : Set (List (Fin A_size))) := by
          ext b
          simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe, C_bits, C_list,
            List.mem_map, Finset.mem_toList]
        rw [hset]
        exact (isCode_image_of_monoidHom_inj encodeFinWord encodeFinWord_inj
          encodeFinWord_nil encodeFinWord_append (C_fin : Set (List (Fin A_size)))).mpr
          hC_max.isCode
      · simp only [listMapWithEnv_encodeList, listMap_encodeList, pairFst_encodePair,
          pairSnd_encodePair, listSumNat_encodeList, natPowUnary_eq, bitsToNat_natToBits]
        congr 1
        set uMax := varAlpha_listMaxLenWord (encodeList (C_bits.map fun b =>
          natToUnaryBounded (encodePair b (listLength b))))
        let Lmax := uMax.length
        have hC_len_max : ∀ w ∈ C_fin, w.length ≤ Lmax := by
          intro w hw
          have hb : encodeFinWord w ∈ C_bits := List.mem_map.mpr ⟨w, Finset.mem_toList.mpr hw, rfl⟩
          have hu_mem : List.replicate w.length true ∈
              C_bits.map (fun b => natToUnaryBounded (encodePair b (listLength b))) := by
            rw [List.mem_map]
            exact ⟨encodeFinWord w, hb, natToUnaryBounded_encodeFinWord w⟩
          simpa [Lmax, uMax] using le_listMaxLenWord_encodeList hu_mem
        have hkraft := (isMaximalCode_iff_kraftSum C_fin Lmax hC_len_max).mp hC_max |>.2
        simp only [Fintype.card_fin] at hkraft
        rw [← hkraft]
        have hm : List.map (fun x => bitsToNat (natToBits (A_size ^ (unaryDrop (encodePair uMax
            (natToUnaryBounded (encodePair x (listLength x))))).length))) C_bits =
            C_list.map (fun w => A_size ^ (Lmax - w.length)) := by
          dsimp [C_bits]
          rw [List.map_map]
          refine List.map_congr_left fun w _ => ?_
          simp only [Function.comp_def, natToUnaryBounded_encodeFinWord, unaryDrop_length,
            List.length_replicate, bitsToNat_natToBits]
          rfl
        rw [List.map_map]
        dsimp only [Function.comp_def]
        rw [hm]
        dsimp [C_list]
        rw [← List.sum_toFinset _ (Finset.nodup_toList C_fin)]
        refine Finset.sum_congr (by ext t; simp) fun _ _ => rfl
  · rintro ⟨w, _, hw⟩
    dsimp [varAlphaCap3Verify] at hw
    simp only [pairFst_encodePair, pairSnd_encodePair, Bool.and_eq_true] at hw
    rcases hw with ⟨hvx, hrest⟩
    rcases (isValidVarCodeInst_iff x).mp hvx with ⟨A_size, D, hD, rfl⟩
    refine ⟨A_size, D, hD, rfl, ?_⟩
    cases A_size with
    | zero =>
      simp only [encodeVarCodeInst, pairFst_encodePair, pairSnd_encodePair,
        List.replicate_zero, List.isEmpty_nil, ↓reduceIte, Bool.and_eq_true,
        List.isEmpty_iff] at hrest
      cases D with
      | nil => rfl
      | cons u us => simp at hrest
    | succ A' =>
      let A_size := A' + 1
      let a : Fin A_size := ⟨0, Nat.succ_pos A'⟩
      simp only [encodeVarCodeInst, pairFst_encodePair, pairSnd_encodePair,
        List.isEmpty_replicate, Nat.add_eq_zero_iff, one_ne_zero, and_false, decide_false,
        Bool.false_eq_true, ↓reduceIte, unaryToNat_replicate, Bool.and_eq_true, and_assoc,
        beq_iff_eq] at hrest
      rcases hrest with ⟨hvw, hnodup, hall, hsub, hsp, hsum⟩
      rcases (isValidList_iff_exists w).mp hvw with ⟨C_bits, rfl⟩
      have hC_nodup : C_bits.Nodup := by simpa [listNodup_encodeList] using hnodup
      simp only [listAllWithEnv_encodeList, List.all_eq_true, Bool.and_eq_true,
        pairFst_encodePair, pairSnd_encodePair] at hall
      let C : Set (List (Fin A_size)) := {wFin | encodeFinWord wFin ∈ C_bits}
      have hC_fin : C.Finite := by
        refine Set.Finite.of_finite_image (f := encodeFinWord) ?_ encodeFinWord_inj.injOn
        refine (List.finite_toSet C_bits).subset ?_
        rintro _ ⟨wFin, hwFin, rfl⟩
        exact hwFin
      let C_fin : Finset (List (Fin A_size)) := hC_fin.toFinset
      have hC_fin_mem : ∀ wFin, wFin ∈ C_fin ↔ encodeFinWord wFin ∈ C_bits :=
        fun wFin => hC_fin.mem_toFinset
      have hC_bij : ∀ b ∈ C_bits, ∃ wFin : List (Fin A_size), wFin ∈ C_fin ∧ encodeFinWord wFin = b := by
        intro b hb
        obtain ⟨u, hu, rfl⟩ := (isValidNatWordUnder_iff A_size b).mp (hall b hb).1
        let wFin : List (Fin A_size) := u.pmap (fun c hc => ⟨c, hc⟩) hu
        have hwFin_map : wFin.map Fin.val = u := pmap_fin_val_eq u hu
        refine ⟨wFin, (hC_fin_mem wFin).mpr ?_, ?_⟩
        · simpa [encodeFinWord, hwFin_map] using hb
        · simp [encodeFinWord, hwFin_map]
      set uMax := varAlpha_listMaxLenWord (listMap (fun b => natToUnaryBounded (encodePair b (listLength b)))
        (encodeList C_bits))
      let L := uMax.length
      have hC_len : ∀ wFin ∈ C_fin, wFin.length ≤ L := by
        intro wFin hwFin
        have hb : encodeFinWord wFin ∈ C_bits := (hC_fin_mem wFin).mp hwFin
        have hu_mem : List.replicate wFin.length true ∈
            C_bits.map (fun b => natToUnaryBounded (encodePair b (listLength b))) := by
          rw [List.mem_map]
          exact ⟨encodeFinWord wFin, hb, natToUnaryBounded_encodeFinWord wFin⟩
        have hle := le_listMaxLenWord_encodeList hu_mem
        simpa [L, uMax, listMap_encodeList] using hle
      have hC_img : encodeFinWord '' (C_fin : Set (List (Fin A_size))) = {b | b ∈ C_bits} := by
        ext b
        simp only [Set.mem_image, Finset.mem_coe, Set.mem_ofPred_eq, hC_fin_mem]
        constructor
        · rintro ⟨wFin, hwFin, rfl⟩; exact hwFin
        · intro hb
          obtain ⟨wFin, hwFin, rfl⟩ := hC_bij b hb
          exact ⟨wFin, (hC_fin_mem wFin).mp hwFin, rfl⟩
      have hC_code : IsCode (C_fin : Set (List (Fin A_size))) := by
        rw [← isCode_image_of_monoidHom_inj encodeFinWord encodeFinWord_inj
          encodeFinWord_nil encodeFinWord_append]
        rw [hC_img]
        exact (sardinasPattersonIsCode_iff_isCode C_bits).mp hsp
      have hkraft_sum : ∑ wFin ∈ C_fin, A_size ^ (L - wFin.length) = A_size ^ L := by
        simp only [listMapWithEnv_encodeList, pairFst_encodePair, pairSnd_encodePair,
          listSumNat_encodeList, natPowUnary_eq, bitsToNat_natToBits] at hsum
        have hval := congrArg bitsToNat hsum
        simp only [bitsToNat_natToBits] at hval
        rw [List.map_map] at hval
        dsimp only [Function.comp_def] at hval
        rw [← hval]
        have hmap_sum : (List.map (fun x => bitsToNat (natToBits (A_size ^ (unaryDrop (encodePair uMax
              (natToUnaryBounded (encodePair x (listLength x))))).length))) C_bits).sum =
            ∑ b ∈ C_bits.toFinset, bitsToNat (natToBits (A_size ^ (unaryDrop (encodePair uMax
              (natToUnaryBounded (encodePair b (listLength b))))).length)) :=
          (List.sum_toFinset _ hC_nodup).symm
        rw [hmap_sum]
        have hbij_set : C_bits.toFinset = C_fin.image encodeFinWord := by
          ext b
          simp only [List.mem_toFinset, Finset.mem_image, hC_fin_mem]
          constructor
          · intro hb
            obtain ⟨wFin, hwFin, rfl⟩ := hC_bij b hb
            exact ⟨wFin, (hC_fin_mem wFin).mp hwFin, rfl⟩
          · rintro ⟨wFin, hwFin, rfl⟩; exact hwFin
        rw [hbij_set, Finset.sum_image (fun x _ y _ h => encodeFinWord_inj h)]
        refine Finset.sum_congr rfl fun wFin _ => ?_
        rw [natToUnaryBounded_encodeFinWord, unaryDrop_length, List.length_replicate,
          bitsToNat_natToBits]
      have hC_max : IsMaximalCode C := by
        have hmax' : IsMaximalCode (C_fin : Set (List (Fin A_size))) :=
          (isMaximalCode_iff_kraftSum C_fin L hC_len).mpr ⟨hC_code, by simpa using hkraft_sum⟩
        convert hmax' using 1
        ext wFin; simp [C, hC_fin_mem]
      have hDC : natWordListToFinSet A_size D ⊆ C := by
        intro wFin hwFin
        change encodeFinWord wFin ∈ C_bits
        simp only [listSubset_encodeList, decide_eq_true_eq] at hsub
        exact hsub (List.mem_map.mpr ⟨wFin.map Fin.val, hwFin, rfl⟩)
      have hC_cap : ∀ wFin ∈ C, nonACount a wFin ≤ 3 := by
        intro wFin hwFin
        change encodeFinWord wFin ∈ C_bits at hwFin
        have h3 := (hall (encodeFinWord wFin) hwFin).2
        rw [tail3_isEmpty_iff] at h3
        change (countNonEmptyUnary (encodeNatWord (wFin.map Fin.val))).length ≤ 3 at h3
        rw [countNonEmptyUnary_encodeNatWord_length] at h3
        have hcnt : (wFin.map Fin.val).countP (fun c => decide (c ≠ 0)) =
            nonACount (0 : ℕ) (wFin.map Fin.val) := rfl
        rw [← nonACount_map_val_fin (Nat.succ_pos A') wFin, ← hcnt]
        exact h3
      exact ⟨C, hC_fin, hC_max, hDC, hC_cap⟩

end VarAlphaCap3InNP

/-! ## Section 5: Variable-Alphabet Cap-3 Hardness & NP-Completeness -/

section VarAlphaCap3Hardness

noncomputable def binWordToNatCond (s : List Bool) : Bool :=
  !(pairFst s).isEmpty

noncomputable def binWordToNatStep (s : List Bool) : List Bool :=
  encodePair (pairFst s).tail
    (listCons (if (pairFst s).headD false then [true] else []) (pairSnd s))

private lemma binWordToNat_term :
    ∀ (k : ℕ) (s : List Bool), (pairFst s).length ≤ k →
      binWordToNatCond (boundedLoopAux binWordToNatCond binWordToNatStep k s) = false
  | k, s, hk => by
    by_cases hc : binWordToNatCond s = true
    · have hne : pairFst s ≠ [] := by intro h0; simp [binWordToNatCond, h0] at hc
      rcases Nat.exists_eq_succ_of_ne_zero (by
        have := List.length_pos_of_ne_nil hne; omega : k ≠ 0) with ⟨k', rfl⟩
      rw [boundedLoopAux, hc]; simp only [↓reduceIte]
      apply binWordToNat_term k'
      simp only [binWordToNatStep, pairFst_encodePair, List.length_tail]
      have := List.length_pos_of_ne_nil hne; omega
    · have hcf := Bool.eq_false_iff.mpr hc
      rw [boundedLoopAux_of_false hcf]; exact hcf

private lemma binWordToNat_len :
    ∀ (k : ℕ) (s : List Bool),
      (boundedLoopAux binWordToNatCond binWordToNatStep k s).length ≤
        max s.length (2 * (pairFst s).length + 1 + ((pairSnd s).length + 4 * k))
  | 0, s => by simp [boundedLoopAux]
  | k + 1, s => by
    by_cases hc : binWordToNatCond s = true
    · rw [boundedLoopAux, hc]; simp only [↓reduceIte]
      let s₁ := binWordToNatStep s
      have ih := binWordToNat_len k s₁
      have h1 : (pairFst s₁).length ≤ (pairFst s).length := by simp [s₁, binWordToNatStep]
      have h2 : (pairSnd s₁).length ≤ (pairSnd s).length + 4 := by
        dsimp [s₁, binWordToNatStep]
        simp only [pairSnd_encodePair, listCons, List.length_cons, encodePair_length]
        split_ifs <;> simp <;> omega
      have hlen : s₁.length ≤ 2 * (pairFst s).length + 1 + ((pairSnd s).length + 4 * (k + 1)) := by
        dsimp [s₁, binWordToNatStep]; rw [encodePair_length]
        dsimp [s₁, binWordToNatStep] at h1 h2
        simp only [pairFst_encodePair, pairSnd_encodePair] at h1 h2
        omega
      change (boundedLoopAux binWordToNatCond binWordToNatStep k s₁).length ≤ _
      omega
    · rw [boundedLoopAux_of_false (Bool.eq_false_iff.mpr hc)]; exact le_max_left _ _

/-- Convert a binary word `encodeBinWord w` to `encodeNatWord (w.map abToNat)`. -/
noncomputable def binWordToNatWord (w : List Bool) : List Bool :=
  pairSnd (boundedLoopFn binWordToNatCond binWordToNatStep Polynomial.X
    (encodePair w.reverse []))

private lemma binWordToNat_aux_spec :
    ∀ (u : List Bool) (acc : List (List Bool)) (k : ℕ), u.length ≤ k →
      pairSnd (boundedLoopAux binWordToNatCond binWordToNatStep k
        (encodePair u (encodeList acc))) =
        encodeList (u.reverse.map (fun b => if b then [true] else []) ++ acc)
  | [], acc, k, _ => by
    rw [boundedLoopAux_of_false (by simp [binWordToNatCond])]
    simp
  | b :: bs, acc, k, hk => by
    rcases Nat.exists_eq_succ_of_ne_zero (by simp at hk; omega : k ≠ 0) with ⟨k', rfl⟩
    have hc : binWordToNatCond (encodePair (b :: bs) (encodeList acc)) = true := by
      simp [binWordToNatCond]
    rw [boundedLoopAux, hc]
    simp only [↓reduceIte, binWordToNatStep, pairFst_encodePair, pairSnd_encodePair,
      List.tail_cons, List.headD_cons, listCons_encodeList]
    rw [binWordToNat_aux_spec bs _ k' (by simp at hk; omega)]
    simp [List.append_assoc]

def abToNat : AB → ℕ
  | AB.a => 0
  | AB.b => 1

def abToFin2 : AB → Fin 2
  | AB.a => ⟨0, by decide⟩
  | AB.b => ⟨1, by decide⟩

def fin2ToAB : Fin 2 → AB
  | ⟨0, _⟩ => AB.a
  | ⟨1, _⟩ => AB.b

private lemma abToFin2_leftInv (c : AB) : fin2ToAB (abToFin2 c) = c := by
  cases c <;> rfl

private lemma abToFin2_rightInv (i : Fin 2) : abToFin2 (fin2ToAB i) = i := by
  fin_cases i <;> rfl

private lemma abToFin2_inj : Function.Injective abToFin2 :=
  fun x y h => by simpa [abToFin2_leftInv] using congrArg fin2ToAB h

private lemma fin2ToAB_inj : Function.Injective fin2ToAB :=
  fun x y h => by simpa [abToFin2_rightInv] using congrArg abToFin2 h

private lemma binWordToNatWord_encodeBinWord (w : List AB) :
    binWordToNatWord (encodeBinWord w) = encodeNatWord (w.map abToNat) := by
  dsimp [binWordToNatWord, boundedLoopFn, encodeNatWord, encodeBinWord]
  simp only [Polynomial.eval_X]
  have hle : (w.map abToBool).reverse.length ≤
      (encodePair (w.map abToBool).reverse []).length := by
    simp [encodePair_length]; omega
  have hr := binWordToNat_aux_spec (w.map abToBool).reverse [] _ hle
  simp only [encodeList_nil, List.append_nil, List.reverse_reverse, List.map_map] at hr
  rw [hr]
  congr 1
  simp only [List.map_map]
  refine List.map_congr_left fun c _ => ?_
  cases c <;> simp [abToBool, abToNat, natToBits]

private lemma isPolyTimeFn_binWordToNatWord : IsPolyTimeFn binWordToNatWord := by
  have hCond : IsPolyTimeFn (fun s => [binWordToNatCond s]) :=
    IsPolyTimeFn.boolNot IsPolyTimeFn.fst.isEmpty
  have hElem : IsPolyTimeFn (fun s => if (pairFst s).headD false then [true] else []) :=
    IsPolyTimeFn.ite (IsPolyTimeFn.fst.headD false)
      (IsPolyTimeFn.const [true]) (IsPolyTimeFn.const [])
  have hStep : IsPolyTimeFn binWordToNatStep :=
    IsPolyTimeFn.fst.tail.pair (hElem.listCons IsPolyTimeFn.snd)
  have hLoop := IsPolyTimeFn.boundedLoop hCond hStep Polynomial.X (7 * Polynomial.X + 1)
    (fun s => by simpa [Polynomial.eval_X] using binWordToNat_term s.length s (pairFst_length_le s))
    (fun s k hk => by
      simp only [Polynomial.eval_X] at hk
      have hlen := binWordToNat_len k s
      have h1 := pairFst_length_le s
      have h2 := pairSnd_length_le s
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X,
        Polynomial.eval_one]
      omega)
  exact ((IsPolyTimeFn.id.reverse.pair (IsPolyTimeFn.const [])).comp hLoop).comp IsPolyTimeFn.snd

/-- Reduction map from `BinaryCap3FMCInclusion` to `VarAlphaCap3FMCInclusion`. -/
noncomputable def binDictToVarAlpha (x : List Bool) : List Bool :=
  if isValidList x then
    encodePair [true, true] (listMap binWordToNatWord x)
  else
    encodeVarCodeInst 2 [[]]

theorem isPolyTimeFn_binDictToVarAlpha : IsPolyTimeFn binDictToVarAlpha := by
  have hthen := (IsPolyTimeFn.const [true, true]).pair (IsPolyTimeFn.listMap isPolyTimeFn_binWordToNatWord)
  have hite := IsPolyTimeFn.ite IsPolyTimeFn.id.isValidList hthen
    (IsPolyTimeFn.const (encodeVarCodeInst 2 [[]]))
  convert hite using 1
  rfl

private lemma not_mem_varAlphaCap3_emptyWord :
    encodeVarCodeInst 2 [[]] ∉ VarAlphaCap3FMCInclusion := by
  rintro ⟨A_size, D, _, heq, hcomp⟩
  obtain ⟨rfl, rfl⟩ := encodeVarCodeInst_inj heq
  dsimp at hcomp
  rcases hcomp with ⟨C, _, hmax, hDC, _⟩
  have hnil : ([] : List (Fin 2)) ∈ natWordListToFinSet 2 [[]] := by
    simp [natWordListToFinSet]
  exact hmax.isCode.ne_nil (hDC hnil) rfl

private lemma isMaximalCode_map_abToFin2 {C : Set (List AB)} (hfin : C.Finite) :
    IsMaximalCode (List.map abToFin2 '' C) ↔ IsMaximalCode C := by
  let C_fin := hfin.toFinset
  let L := C_fin.sup List.length
  have hlen : ∀ w ∈ C_fin, w.length ≤ L := fun w hw => Finset.le_sup hw
  let C_fin' : Finset (List (Fin 2)) := C_fin.image (List.map abToFin2)
  have hlen' : ∀ w' ∈ C_fin', w'.length ≤ L := by
    intro w' hw'
    rcases Finset.mem_image.mp hw' with ⟨w, hw, rfl⟩
    simpa [List.length_map] using hlen w hw
  have hcoe : (C_fin : Set (List AB)) = C := hfin.coe_toFinset
  have hcoe' : (C_fin' : Set (List (Fin 2))) = List.map abToFin2 '' C := by
    ext w'
    dsimp [C_fin', C_fin]
    simp
  have hinj : Function.Injective (List.map abToFin2) :=
    List.map_injective_iff.mpr abToFin2_inj
  have hcode : IsCode (C_fin' : Set (List (Fin 2))) ↔ IsCode (C_fin : Set (List AB)) := by
    rw [hcoe', hcoe]
    exact isCode_image_of_monoidHom_inj (List.map abToFin2) hinj rfl
      (fun _ _ => List.map_append) C
  have hkraft_eq : ∑ w' ∈ C_fin', (Fintype.card (Fin 2)) ^ (L - w'.length) =
      ∑ w ∈ C_fin, (Fintype.card AB) ^ (L - w.length) := by
    have hcard_ab : Fintype.card AB = 2 := by
      have h : (Finset.univ : Finset AB) = {AB.a, AB.b} := by
        ext c; cases c <;> simp
      rw [Fintype.card, h, Finset.card_pair (by decide)]
    rw [Finset.sum_image (fun _ _ _ _ h => hinj h), hcard_ab, Fintype.card_fin]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp [List.length_map]
  have hpow_eq : (Fintype.card (Fin 2)) ^ L = (Fintype.card AB) ^ L := by
    have hcard_ab : Fintype.card AB = 2 := by
      have h : (Finset.univ : Finset AB) = {AB.a, AB.b} := by
        ext c; cases c <;> simp
      rw [Fintype.card, h, Finset.card_pair (by decide)]
    rw [hcard_ab, Fintype.card_fin]
  rw [← hcoe', ← hcoe, isMaximalCode_iff_kraftSum C_fin' L hlen',
    isMaximalCode_iff_kraftSum C_fin L hlen, hcode, hkraft_eq, hpow_eq]

private lemma nonACount_map_abToFin2 (w : List AB) :
    nonACount (0 : Fin 2) (w.map abToFin2) = nonACount AB.a w := by
  induction w with
  | nil => simp
  | cons c cs ih =>
    cases c with
    | a => simp [abToFin2, ih]
    | b => simp [abToFin2, ih]

private lemma nonACount_map_fin2ToAB (w : List (Fin 2)) :
    nonACount AB.a (w.map fin2ToAB) = nonACount (0 : Fin 2) w := by
  have h := nonACount_map_abToFin2 (w.map fin2ToAB)
  rw [List.map_map] at h
  have hid : (w.map (abToFin2 ∘ fin2ToAB)) = w := by
    conv_rhs => rw [← List.map_id' w]
    exact List.map_congr_left fun i _ => abToFin2_rightInv i
  rw [hid] at h
  exact h.symm

private lemma hasCapCompletion_ab_iff_fin2 (D : List (List AB)) :
    HasCapCompletion AB.a 3 ({w | w ∈ D} : Set (List AB)) ↔
      HasCapCompletion (⟨0, by decide⟩ : Fin 2) 3
        (natWordListToFinSet 2 (D.map (List.map abToNat))) := by
  have hmem_iff : ∀ w : List AB,
      w.map abToFin2 ∈ natWordListToFinSet 2 (D.map (List.map abToNat)) ↔ w ∈ D := by
    intro w
    simp only [natWordListToFinSet, Set.mem_ofPred_eq, List.mem_map]
    constructor
    · rintro ⟨u, huD, hu_eq⟩
      have heq : (w.map abToFin2).map Fin.val = u.map abToNat := hu_eq.symm
      rw [List.map_map] at heq
      have h1 : ∀ c : AB, Fin.val (abToFin2 c) = abToNat c := fun c => by cases c <;> rfl
      have h2 : Function.Injective abToNat := fun x y h => by
        cases x <;> cases y <;> simp_all [abToNat]
      have h3 : (w.map (Fin.val ∘ abToFin2)) = w.map abToNat :=
        List.map_congr_left fun c _ => h1 c
      rw [h3] at heq
      obtain rfl := List.map_injective_iff.mpr h2 heq
      exact huD
    · intro hwD
      refine ⟨w, hwD, ?_⟩
      rw [List.map_map]
      exact List.map_congr_left fun c _ => by cases c <;> rfl
  constructor
  · rintro ⟨C, hCfin, hCmax, hDC, hCcap⟩
    refine ⟨List.map abToFin2 '' C, hCfin.image _, (isMaximalCode_map_abToFin2 hCfin).mpr hCmax,
      ?_, ?_⟩
    · intro w' hw'
      have hw'_mem : (w'.map fin2ToAB).map abToFin2 ∈
          natWordListToFinSet 2 (D.map (List.map abToNat)) := by
        have hid : (w'.map fin2ToAB).map abToFin2 = w' := by
          rw [List.map_map]
          conv_rhs => rw [← List.map_id' w']
          exact List.map_congr_left fun i _ => abToFin2_rightInv i
        rwa [hid]
      have hwD := (hmem_iff (w'.map fin2ToAB)).mp hw'_mem
      refine ⟨w'.map fin2ToAB, hDC hwD, ?_⟩
      rw [List.map_map]
      conv_rhs => rw [← List.map_id' w']
      exact List.map_congr_left fun i _ => abToFin2_rightInv i
    · rintro _ ⟨w, hw, rfl⟩
      change nonACount (0 : Fin 2) (w.map abToFin2) ≤ 3
      rw [nonACount_map_abToFin2]
      exact hCcap w hw
  · rintro ⟨C', hC'fin, hC'max, hDC', hC'cap⟩
    let C : Set (List AB) := List.map fin2ToAB '' C'
    have hC'img : List.map abToFin2 '' C = C' := by
      ext w'
      simp only [C, Set.mem_image]
      constructor
      · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
        have hid : (u.map fin2ToAB).map abToFin2 = u := by
          rw [List.map_map]
          conv_rhs => rw [← List.map_id' u]
          exact List.map_congr_left fun i _ => abToFin2_rightInv i
        rwa [hid]
      · intro hw'
        refine ⟨w'.map fin2ToAB, ⟨w', hw', rfl⟩, ?_⟩
        rw [List.map_map]
        conv_rhs => rw [← List.map_id' w']
        exact List.map_congr_left fun i _ => abToFin2_rightInv i
    have hCfin : C.Finite := hC'fin.image _
    refine ⟨C, hCfin, ?_, ?_, ?_⟩
    · rw [← isMaximalCode_map_abToFin2 hCfin, hC'img]
      exact hC'max
    · intro w hw
      have hw' : w.map abToFin2 ∈ C' := hDC' ((hmem_iff w).mpr hw)
      refine ⟨w.map abToFin2, hw', ?_⟩
      rw [List.map_map]
      conv_rhs => rw [← List.map_id' w]
      exact List.map_congr_left fun c _ => abToFin2_leftInv c
    · rintro _ ⟨w', hw', rfl⟩
      rw [nonACount_map_fin2ToAB]
      exact hC'cap w' hw'

private lemma isValidBinDict_iff_local (x : List Bool) :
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

private lemma binDictToVarAlpha_encodeBinDict (D : List (List AB)) :
    binDictToVarAlpha (encodeBinDict D) = encodeVarCodeInst 2 (D.map (List.map abToNat)) := by
  dsimp [binDictToVarAlpha, encodeBinDict, encodeVarCodeInst]
  rw [ite_eq_left ((isValidList_iff_exists _).mpr ⟨D.map encodeBinWord, rfl⟩)]
  rw [listMap_encodeList, List.map_map, List.map_map]
  have h1 : ([true, true] : List Bool) = List.replicate 2 true := rfl
  have h2 : List.map (binWordToNatWord ∘ encodeBinWord) D =
      List.map (encodeNatWord ∘ List.map abToNat) D :=
    List.map_congr_left fun w _ => binWordToNatWord_encodeBinWord w
  rw [h1, h2]

private lemma abToNat_lt_two (D : List (List AB)) :
    ∀ w ∈ D.map (List.map abToNat), ∀ c ∈ w, c < 2 := by
  intro w hw c hc
  rcases List.mem_map.mp hw with ⟨u, _, rfl⟩
  rcases List.mem_map.mp hc with ⟨x, _, rfl⟩
  cases x <;> decide

/-- Polynomial-time many-one reduction `BinaryCap3FMCInclusion ≤_p VarAlphaCap3FMCInclusion`. -/
theorem binaryCap3_to_varAlphaCap3 :
    PolyManyOneReducible BinaryCap3FMCInclusion VarAlphaCap3FMCInclusion := by
  refine ⟨binDictToVarAlpha, isPolyTimeFn_binDictToVarAlpha, fun x => ?_⟩
  constructor
  · rintro ⟨D, rfl, hex⟩
    rw [binDictToVarAlpha_encodeBinDict D]
    refine ⟨2, D.map (List.map abToNat), abToNat_lt_two D, rfl, ?_⟩
    exact (hasCapCompletion_ab_iff_fin2 D).mp hex
  · intro hmem
    by_cases hv : isValidList x = true
    · rcases (isValidBinDict_iff_local x).mp hv with ⟨D, rfl⟩
      rw [binDictToVarAlpha_encodeBinDict D] at hmem
      rcases hmem with ⟨A_size, D', _, heq, hcomp⟩
      obtain ⟨rfl, rfl⟩ := encodeVarCodeInst_inj heq
      dsimp at hcomp
      exact ⟨D, rfl, (hasCapCompletion_ab_iff_fin2 D).mpr hcomp⟩
    · have hbad : binDictToVarAlpha x = encodeVarCodeInst 2 [[]] := by
        unfold binDictToVarAlpha; rw [ite_eq_right hv]
      rw [hbad] at hmem
      exact absurd hmem not_mem_varAlphaCap3_emptyWord

/-! ### Reduction from `BinaryCap3UDMarkers23FMCInclusion` -/

noncomputable def varAlpha_countTrueCond (s : List Bool) : Bool :=
  !(pairFst s).isEmpty

noncomputable def varAlpha_countTrueStep (s : List Bool) : List Bool :=
  encodePair (pairFst s).tail
    (if (pairFst s).headD false then true :: pairSnd s else pairSnd s)

private lemma countTrue_term :
    ∀ (k : ℕ) (s : List Bool), (pairFst s).length ≤ k →
      varAlpha_countTrueCond (boundedLoopAux varAlpha_countTrueCond varAlpha_countTrueStep k s) = false
  | k, s, hk => by
    by_cases hc : varAlpha_countTrueCond s = true
    · have hne : pairFst s ≠ [] := by intro h0; simp [varAlpha_countTrueCond, h0] at hc
      rcases Nat.exists_eq_succ_of_ne_zero (by
        have := List.length_pos_of_ne_nil hne; omega : k ≠ 0) with ⟨k', rfl⟩
      rw [boundedLoopAux, hc]; simp only [↓reduceIte]
      apply countTrue_term k'
      simp only [varAlpha_countTrueStep, pairFst_encodePair, List.length_tail]
      have := List.length_pos_of_ne_nil hne; omega
    · have hcf := Bool.eq_false_iff.mpr hc
      rw [boundedLoopAux_of_false hcf]; exact hcf

private lemma countTrue_len :
    ∀ (k : ℕ) (s : List Bool),
      (boundedLoopAux varAlpha_countTrueCond varAlpha_countTrueStep k s).length ≤
        max s.length (2 * (pairFst s).length + 1 + ((pairSnd s).length + k))
  | 0, s => by simp [boundedLoopAux]
  | k + 1, s => by
    by_cases hc : varAlpha_countTrueCond s = true
    · have hne : pairFst s ≠ [] := by intro h0; simp [varAlpha_countTrueCond, h0] at hc
      rw [boundedLoopAux, hc]; simp only [↓reduceIte]
      have ih := countTrue_len k (varAlpha_countTrueStep s)
      have h1 : (pairFst (varAlpha_countTrueStep s)).length = (pairFst s).length - 1 := by
        simp [varAlpha_countTrueStep]
      have h2 : (pairSnd (varAlpha_countTrueStep s)).length ≤ (pairSnd s).length + 1 := by
        dsimp [varAlpha_countTrueStep]; simp only [pairSnd_encodePair]
        split_ifs <;> simp
      have hlen : (varAlpha_countTrueStep s).length ≤ 2 * (pairFst s).length + 1 + ((pairSnd s).length + (k + 1)) := by
        dsimp [varAlpha_countTrueStep]; rw [encodePair_length]
        simp only [List.length_tail]
        split_ifs
        · simp only [List.length_cons]; omega
        · omega
      omega
    · rw [boundedLoopAux_of_false (Bool.eq_false_iff.mpr hc)]; exact le_max_left _ _

noncomputable def varAlpha_countTrueUnary (w : List Bool) : List Bool :=
  pairSnd (boundedLoopFn varAlpha_countTrueCond varAlpha_countTrueStep Polynomial.X (encodePair w []))

private lemma countTrue_aux_length :
    ∀ (w acc : List Bool) (k : ℕ), w.length ≤ k →
      (pairSnd (boundedLoopAux varAlpha_countTrueCond varAlpha_countTrueStep k (encodePair w acc))).length =
        w.count true + acc.length
  | [], acc, k, _ => by
    rw [boundedLoopAux_of_false (by simp [varAlpha_countTrueCond])]
    simp
  | b :: bs, acc, k, hk => by
    rcases Nat.exists_eq_succ_of_ne_zero (by simp at hk; omega : k ≠ 0) with ⟨k', rfl⟩
    have hc : varAlpha_countTrueCond (encodePair (b :: bs) acc) = true := by simp [varAlpha_countTrueCond]
    rw [boundedLoopAux, hc]
    simp only [↓reduceIte, varAlpha_countTrueStep, pairFst_encodePair, pairSnd_encodePair,
      List.tail_cons, List.headD_cons]
    rw [countTrue_aux_length bs _ k' (by simp at hk; omega)]
    cases b
    · simp
    · simp; omega

private lemma countTrueUnary_length (w : List Bool) :
    (varAlpha_countTrueUnary w).length = w.count true := by
  dsimp [varAlpha_countTrueUnary, boundedLoopFn]
  simp only [Polynomial.eval_X]
  have hle : w.length ≤ (encodePair w []).length := by
    simp [encodePair_length]; omega
  simpa using countTrue_aux_length w [] _ hle

private lemma countTrueUnary_encodeBinWord (w : List AB) :
    (varAlpha_countTrueUnary (encodeBinWord w)).length = nonACount AB.a w := by
  rw [countTrueUnary_length]
  dsimp [encodeBinWord, nonACount]
  induction w with
  | nil => simp
  | cons c cs ih =>
    cases c with
    | a => simp [abToBool, ih]
    | b => simp [abToBool, ih]

private lemma isPolyTimeFn_countTrueUnary : IsPolyTimeFn varAlpha_countTrueUnary := by
  have hCond : IsPolyTimeFn (fun s => [varAlpha_countTrueCond s]) :=
    IsPolyTimeFn.boolNot IsPolyTimeFn.fst.isEmpty
  have hStep : IsPolyTimeFn varAlpha_countTrueStep :=
    IsPolyTimeFn.fst.tail.pair
      (IsPolyTimeFn.ite (IsPolyTimeFn.fst.headD false)
        (IsPolyTimeFn.snd.cons true) IsPolyTimeFn.snd)
  have hLoop := IsPolyTimeFn.boundedLoop hCond hStep Polynomial.X (4 * Polynomial.X + 1)
    (fun s => by simpa [Polynomial.eval_X] using countTrue_term s.length s (pairFst_length_le s))
    (fun s k hk => by
      simp only [Polynomial.eval_X] at hk
      have hlen := countTrue_len k s
      have h1 := pairFst_length_le s
      have h2 := pairSnd_length_le s
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X,
        Polynomial.eval_one]
      omega)
  exact ((IsPolyTimeFn.id.pair (IsPolyTimeFn.const [])).comp hLoop).comp IsPolyTimeFn.snd

private lemma markers23_iff (l : List Bool) :
    (!(l.tail.isEmpty) && l.tail.tail.tail.isEmpty) = true ↔ l.length = 2 ∨ l.length = 3 := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;> simp

/-- Reduction map from `BinaryCap3UDMarkers23FMCInclusion` to `VarAlphaCap3FMCInclusion`. -/
noncomputable def binUDMarkers23ToVarAlpha (x : List Bool) : List Bool :=
  if isValidList x && sardinasPattersonIsCode x &&
      listAll (fun w => !(varAlpha_countTrueUnary w).tail.isEmpty && (varAlpha_countTrueUnary w).tail.tail.tail.isEmpty) x then
    binDictToVarAlpha x
  else
    encodeVarCodeInst 2 [[]]

private lemma isPolyTimeFn_binUDMarkers23ToVarAlpha : IsPolyTimeFn binUDMarkers23ToVarAlpha := by
  have hMarkersPred :
      IsPolyTimeFn (fun w => [!(varAlpha_countTrueUnary w).tail.isEmpty && (varAlpha_countTrueUnary w).tail.tail.tail.isEmpty]) :=
    IsPolyTimeFn.boolAnd
      (IsPolyTimeFn.boolNot isPolyTimeFn_countTrueUnary.tail.isEmpty)
      isPolyTimeFn_countTrueUnary.tail.tail.tail.isEmpty
  have hCond : IsPolyTimeFn (fun x => [isValidList x && sardinasPattersonIsCode x &&
      listAll (fun w => !(varAlpha_countTrueUnary w).tail.isEmpty && (varAlpha_countTrueUnary w).tail.tail.tail.isEmpty) x]) :=
    IsPolyTimeFn.boolAnd
      (IsPolyTimeFn.boolAnd IsPolyTimeFn.id.isValidList IsPolyTimeFn.id.sardinasPattersonIsCode)
      (IsPolyTimeFn.listAll hMarkersPred)
  have hite := IsPolyTimeFn.ite hCond isPolyTimeFn_binDictToVarAlpha
    (IsPolyTimeFn.const (encodeVarCodeInst 2 [[]]))
  convert hite using 1
  rfl

/-- Polynomial-time many-one reduction
`BinaryCap3UDMarkers23FMCInclusion ≤_p VarAlphaCap3FMCInclusion`. -/
theorem binaryCap3UDMarkers23_to_varAlphaCap3 :
    PolyManyOneReducible BinaryCap3UDMarkers23FMCInclusion VarAlphaCap3FMCInclusion := by
  refine ⟨binUDMarkers23ToVarAlpha, isPolyTimeFn_binUDMarkers23ToVarAlpha, fun x => ?_⟩
  have hsp_iff : ∀ D : List (List AB),
      sardinasPattersonIsCode (encodeBinDict D) = true ↔ IsCode ({w | w ∈ D} : Set (List AB)) := by
    intro D
    rw [encodeBinDict, sardinasPattersonIsCode_iff_isCode]
    have himg : ({b | b ∈ D.map encodeBinWord} : Set (List Bool)) =
        encodeBinWord '' ({w | w ∈ D} : Set (List AB)) := by
      ext b; simp [Set.mem_image]
    rw [himg]
    exact isCode_image_of_monoidHom_inj encodeBinWord encodeBinWord_inj rfl
      (fun _ _ => List.map_append) {w | w ∈ D}
  have hmark_iff : ∀ D : List (List AB),
      listAll (fun w => !(varAlpha_countTrueUnary w).tail.isEmpty && (varAlpha_countTrueUnary w).tail.tail.tail.isEmpty)
        (encodeBinDict D) = true ↔
        ∀ w ∈ D, nonACount AB.a w = 2 ∨ nonACount AB.a w = 3 := by
    intro D
    rw [encodeBinDict, listAll_encodeList, List.all_eq_true]
    constructor
    · intro h w hw
      have h1 := h (encodeBinWord w) (List.mem_map.mpr ⟨w, hw, rfl⟩)
      rwa [markers23_iff, countTrueUnary_encodeBinWord] at h1
    · intro h b hb
      rcases List.mem_map.mp hb with ⟨w, hw, rfl⟩
      rw [markers23_iff, countTrueUnary_encodeBinWord]
      exact h w hw
  constructor
  · rintro ⟨D, rfl, hcode, hmark, hex⟩
    have hcond : (isValidList (encodeBinDict D) && sardinasPattersonIsCode (encodeBinDict D) &&
        listAll (fun w => !(varAlpha_countTrueUnary w).tail.isEmpty &&
          (varAlpha_countTrueUnary w).tail.tail.tail.isEmpty) (encodeBinDict D)) = true := by
      simp only [Bool.and_eq_true]
      exact ⟨⟨(isValidList_iff_exists _).mpr ⟨D.map encodeBinWord, rfl⟩,
        (hsp_iff D).mpr hcode⟩, (hmark_iff D).mpr hmark⟩
    have hmap : binUDMarkers23ToVarAlpha (encodeBinDict D) = binDictToVarAlpha (encodeBinDict D) := by
      dsimp [binUDMarkers23ToVarAlpha]
      rw [ite_eq_left hcond]
    rw [hmap, binDictToVarAlpha_encodeBinDict D]
    exact ⟨2, D.map (List.map abToNat), abToNat_lt_two D, rfl,
      (hasCapCompletion_ab_iff_fin2 D).mp hex⟩
  · intro hmem
    by_cases hcond : (isValidList x && sardinasPattersonIsCode x &&
        listAll (fun w => !(varAlpha_countTrueUnary w).tail.isEmpty &&
          (varAlpha_countTrueUnary w).tail.tail.tail.isEmpty) x) = true
    · have hcond' := hcond
      simp only [Bool.and_eq_true] at hcond'
      rcases hcond' with ⟨⟨hvl, hsp⟩, hmark⟩
      rcases (isValidBinDict_iff_local x).mp hvl with ⟨D, rfl⟩
      have hmap : binUDMarkers23ToVarAlpha (encodeBinDict D) = binDictToVarAlpha (encodeBinDict D) := by
        dsimp [binUDMarkers23ToVarAlpha]
        rw [ite_eq_left hcond]
      rw [hmap, binDictToVarAlpha_encodeBinDict D] at hmem
      rcases hmem with ⟨A_size, D', _, heq, hcomp⟩
      obtain ⟨rfl, rfl⟩ := encodeVarCodeInst_inj heq
      dsimp at hcomp
      exact ⟨D, rfl, (hsp_iff D).mp hsp, (hmark_iff D).mp hmark,
        (hasCapCompletion_ab_iff_fin2 D).mpr hcomp⟩
    · have hbad : binUDMarkers23ToVarAlpha x = encodeVarCodeInst 2 [[]] := by
        dsimp [binUDMarkers23ToVarAlpha]; rw [ite_eq_right hcond]
      rw [hbad] at hmem
      exact absurd hmem not_mem_varAlphaCap3_emptyWord

/-- Polynomial-time many-one reduction `Graph3ColorableLanguage ≤_p VarAlphaCap3FMCInclusion`. -/
theorem graph3Colorable_to_varAlphaCap3 :
    PolyManyOneReducible Graph3ColorableLanguage VarAlphaCap3FMCInclusion :=
  graph3Colorable_to_binaryCap3.trans binaryCap3_to_varAlphaCap3

/-- Theorem `thm:complexity` (growing-alphabet `NPHard`):
`VarAlphaCap3FMCInclusion` is NP-hard under `Turing.FinTM2` polynomial-time many-one reductions. -/
theorem varAlphaCap3_npHard : NPHard VarAlphaCap3FMCInclusion :=
  binaryCap3_npHard.of_polyManyOneReducible binaryCap3_to_varAlphaCap3

/-- Theorem `thm:complexity` (growing-alphabet `NPComplete`):
`VarAlphaCap3FMCInclusion` is NP-complete (`InNP` and `NPHard`). -/
theorem varAlphaCap3_npComplete : NPComplete VarAlphaCap3FMCInclusion :=
  ⟨varAlphaCap3_inNP, varAlphaCap3_npHard⟩

end VarAlphaCap3Hardness

end SharpCubicCodeCompletion
