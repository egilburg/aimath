module

public import ComplexityFMCInclusion.TM2AlgorithmsBase

/-!
# Polynomial-Time Target Languages, Verifiers, and Reductions (Part 2)

Continuation of `ComplexityFMCInclusion.TM2AlgorithmsBase`:
- Section 3B: Target Finite Maximal Code Inclusion Languages & `InNP` Proofs
- Section 4A: Polynomial-Time Unbounded Variable-Alphabet Reduction (`NAE-3SAT` → `VarAlpha*`)
- Section 4B: Polynomial-Time Binary Logarithmic-Cap Reduction (`Graph3Colorable` → `Binary*`)
-/

set_option autoImplicit false


@[expose] public section

namespace ComplexityFMCInclusion

open ReutenauerFactorization BoundedCodeFactors BinaryNonfreeFactorization


/-! ## Section 3B: Target Finite Maximal Code Inclusion Languages & `InNP` Proofs -/

section TargetLanguages

open scoped ENNReal

/-! ### Variable-Alphabet Languages & `InNP` Proofs -/

/-- Explicit letter-by-letter binary encoding of a variable-alphabet instance `(A_size, D)`. -/
def encodeVarCodeInst (A_size : ℕ) (D : List (List ℕ)) : List Bool :=
  encodePair (List.replicate A_size true) (encodeList (D.map encodeNatWord))

/-- Lift a `List (List ℕ)` to `Set (List (Fin A_size))`. -/
def natWordListToFinSet (A_size : ℕ) (D : List (List ℕ)) : Set (List (Fin A_size)) :=
  {w : List (Fin A_size) | w.map Fin.val ∈ D}

/-- `D ⊆ (Fin A_size)*` has a finite maximal code completion. -/
def HasFMCCompletion (A_size : ℕ) (D : Set (List (Fin A_size))) : Prop :=
  ∃ C : Set (List (Fin A_size)), C.Finite ∧ IsMaximalCode C ∧ D ⊆ C

/-- `D ⊆ (Fin A_size)*` has a finite maximal code completion with positive Reutenauer factorization. -/
def HasPosFMCCompletion (A_size : ℕ) (D : Set (List (Fin A_size))) : Prop :=
  ∃ C : Set (List (Fin A_size)), C.Finite ∧ IsMaximalCode C ∧ D ⊆ C ∧
    ∃ P Q : Finset (List (Fin A_size)), [] ∈ P ∧ [] ∈ Q ∧
      (FPS.char C : FPS (Fin A_size) ℤ) - 1 =
        (FPS.char (P : Set (List (Fin A_size))) : FPS (Fin A_size) ℤ) *
          (FPS.alpha (Fin A_size) - 1) * FPS.char (Q : Set (List (Fin A_size)))

/-- `D ⊆ (Fin A_size)*` has a finite maximal code completion of word length `≤ L`. -/
def HasFMCCompletionCap (L A_size : ℕ) (D : Set (List (Fin A_size))) : Prop :=
  ∃ C : Set (List (Fin A_size)), C.Finite ∧ IsMaximalCode C ∧ D ⊆ C ∧ ∀ w ∈ C, w.length ≤ L

/-- `D ⊆ (Fin A_size)*` has a positive finite maximal code completion of word length `≤ L`. -/
def HasPosFMCCompletionCap (L A_size : ℕ) (D : Set (List (Fin A_size))) : Prop :=
  ∃ C : Set (List (Fin A_size)), C.Finite ∧ IsMaximalCode C ∧ D ⊆ C ∧ (∀ w ∈ C, w.length ≤ L) ∧
    ∃ P Q : Finset (List (Fin A_size)), [] ∈ P ∧ [] ∈ Q ∧
      (FPS.char C : FPS (Fin A_size) ℤ) - 1 =
        (FPS.char (P : Set (List (Fin A_size))) : FPS (Fin A_size) ℤ) *
          (FPS.alpha (Fin A_size) - 1) * FPS.char (Q : Set (List (Fin A_size)))

/-- Variable-alphabet finite maximal code inclusion language (unbounded witness length). -/
def VarAlphaFMCInclusion : Set (List Bool) :=
  {x | ∃ (A_size : ℕ) (D : List (List ℕ)),
    (∀ w ∈ D, ∀ a ∈ w, a < A_size) ∧
    x = encodeVarCodeInst A_size D ∧
    HasFMCCompletion A_size (natWordListToFinSet A_size D)}

/-- Variable-alphabet positive finite maximal code inclusion language (unbounded witness length). -/
def VarAlphaPosFMCInclusion : Set (List Bool) :=
  {x | ∃ (A_size : ℕ) (D : List (List ℕ)),
    (∀ w ∈ D, ∀ a ∈ w, a < A_size) ∧
    x = encodeVarCodeInst A_size D ∧
    HasPosFMCCompletion A_size (natWordListToFinSet A_size D)}

/-- Variable-alphabet finite maximal code inclusion with constant length cap `L`. -/
def VarAlphaFMCInclusionCap (L : ℕ) : Set (List Bool) :=
  {x | ∃ (A_size : ℕ) (D : List (List ℕ)),
    (∀ w ∈ D, ∀ a ∈ w, a < A_size) ∧
    x = encodeVarCodeInst A_size D ∧
    HasFMCCompletionCap L A_size (natWordListToFinSet A_size D)}

/-- Variable-alphabet positive finite maximal code inclusion with constant length cap `L`. -/
def VarAlphaPosFMCInclusionCap (L : ℕ) : Set (List Bool) :=
  {x | ∃ (A_size : ℕ) (D : List (List ℕ)),
    (∀ w ∈ D, ∀ a ∈ w, a < A_size) ∧
    x = encodeVarCodeInst A_size D ∧
    HasPosFMCCompletionCap L A_size (natWordListToFinSet A_size D)}

/-- Check whether `wBits` is a valid `encodeNatWord` of letters `< bitsToNat aBits`. -/
noncomputable def isValidNatWordUnder (aBits wBits : List Bool) : Bool :=
  isValidList wBits &&
  listAllWithEnv (fun q =>
    isCanonicalBits (pairSnd q) &&
    !(decide (bitsToNat (pairFst q) ≤ bitsToNat (pairSnd q)))) (encodePair aBits wBits)

theorem isValidNatWordUnder_iff (A_size : ℕ) (wBits : List Bool) :
    isValidNatWordUnder (natToBits A_size) wBits = true ↔
      ∃ w : List ℕ, (∀ a ∈ w, a < A_size) ∧ wBits = encodeNatWord w := by
  dsimp [isValidNatWordUnder]
  simp only [Bool.and_eq_true]
  constructor
  · rintro ⟨hvl, hall⟩
    rcases (isValidList_iff_exists _).mp hvl with ⟨L, rfl⟩
    simp only [listAllWithEnv_encodeList, List.all_eq_true, Bool.and_eq_true,
      Bool.not_eq_true', decide_eq_false_iff_not, pairFst_encodePair, pairSnd_encodePair,
      bitsToNat_natToBits] at hall
    refine ⟨L.map bitsToNat, fun a ha => ?_, ?_⟩
    · rcases List.mem_map.mp ha with ⟨b, hb, rfl⟩
      have := (hall b hb).2
      omega
    · dsimp [encodeNatWord]
      congr 1
      rw [List.map_map]
      conv_lhs => rw [← List.map_id' L]
      refine List.map_congr_left fun b hb => ?_
      exact ((isCanonicalBits_iff b).mp (hall b hb).1).symm
  · rintro ⟨w, hw, rfl⟩
    refine ⟨(isValidList_iff_exists _).mpr ⟨w.map natToBits, rfl⟩, ?_⟩
    simp only [encodeNatWord, listAllWithEnv_encodeList, List.all_eq_true, Bool.and_eq_true,
      Bool.not_eq_true', decide_eq_false_iff_not, pairFst_encodePair, pairSnd_encodePair,
      List.mem_map]
    rintro _ ⟨a, ha, rfl⟩
    simp only [bitsToNat_natToBits]
    refine ⟨(isCanonicalBits_iff _).mpr (by simp [bitsToNat_natToBits]), ?_⟩
    have := hw a ha
    omega

theorem IsPolyTimeFn.isValidNatWordUnder {fa fw : List Bool → List Bool}
    (hfa : IsPolyTimeFn fa) (hfw : IsPolyTimeFn fw) :
    IsPolyTimeFn (fun x => [ComplexityFMCInclusion.isValidNatWordUnder (fa x) (fw x)]) :=
  IsPolyTimeFn.boolAnd hfw.isValidList
    ((hfa.pair hfw).comp (IsPolyTimeFn.listAllWithEnv
      (IsPolyTimeFn.boolAnd IsPolyTimeFn.snd.isCanonicalBits
        (IsPolyTimeFn.boolNot (IsPolyTimeFn.fst.natLe IsPolyTimeFn.snd)))))

/-- Check validity of an encoded variable-alphabet instance `x`. -/
noncomputable def isValidVarCodeInst (x : List Bool) : Bool :=
  isValidPair x &&
  isAllTrue (pairFst x) &&
  isValidList (pairSnd x) &&
  listAllWithEnv (fun q => isValidNatWordUnder (pairFst q) (pairSnd q))
    (encodePair (unaryToNat (pairFst x)) (pairSnd x))

theorem isValidVarCodeInst_iff (x : List Bool) :
    isValidVarCodeInst x = true ↔
      ∃ (A_size : ℕ) (D : List (List ℕ)),
        (∀ w ∈ D, ∀ a ∈ w, a < A_size) ∧ x = encodeVarCodeInst A_size D := by
  dsimp [isValidVarCodeInst]
  simp only [Bool.and_eq_true]
  constructor
  · rintro ⟨⟨⟨hvp, hat⟩, hvl⟩, hall⟩
    rcases (isValidPair_iff_exists x).mp hvp with ⟨u, dBits, rfl⟩
    simp only [pairFst_encodePair, pairSnd_encodePair] at hat hvl hall
    have hu : u = List.replicate u.length true := (isAllTrue_iff u).mp hat
    rcases (isValidList_iff_exists dBits).mp hvl with ⟨D_raw, rfl⟩
    rw [hu, unaryToNat_replicate] at hall
    simp only [listAllWithEnv_encodeList, List.all_eq_true, pairFst_encodePair,
      pairSnd_encodePair] at hall
    have hD : ∀ wBits ∈ D_raw, ∃ w : List ℕ, (∀ a ∈ w, a < u.length) ∧ wBits = encodeNatWord w :=
      fun wBits hw => (isValidNatWordUnder_iff u.length wBits).mp (hall wBits hw)
    have hlift : ∀ L : List (List Bool),
        (∀ wBits ∈ L, ∃ w : List ℕ, (∀ a ∈ w, a < u.length) ∧ wBits = encodeNatWord w) →
        ∃ D : List (List ℕ), (∀ w ∈ D, ∀ a ∈ w, a < u.length) ∧ L = D.map encodeNatWord := by
      intro L hL
      induction L with
      | nil => exact ⟨[], by simp, rfl⟩
      | cons b bs ih =>
        obtain ⟨w, hw, rfl⟩ := hL b (by simp)
        obtain ⟨D', hD', rfl⟩ := ih (fun b' hb' => hL b' (by simp [hb']))
        exact ⟨w :: D', fun w' hw' => by
          rcases List.mem_cons.mp hw' with rfl | hw'
          · exact hw
          · exact hD' w' hw', rfl⟩
    obtain ⟨D, hD_lt, hD_eq⟩ := hlift D_raw hD
    refine ⟨u.length, D, hD_lt, ?_⟩
    dsimp [encodeVarCodeInst]
    rw [← hu, ← hD_eq]
  · rintro ⟨A_size, D, hD, rfl⟩
    simp only [encodeVarCodeInst, pairFst_encodePair, pairSnd_encodePair, unaryToNat_replicate,
      listAllWithEnv_encodeList, List.all_eq_true, List.mem_map]
    refine ⟨⟨⟨(isValidPair_iff_exists _).mpr ⟨_, _, rfl⟩,
      (isAllTrue_iff _).mpr (by simp)⟩,
      (isValidList_iff_exists _).mpr ⟨_, rfl⟩⟩, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    exact (isValidNatWordUnder_iff A_size _).mpr ⟨w, hD w hw, rfl⟩

theorem isPolyTimeFn_isValidVarCodeInst : IsPolyTimeFn (fun x => [isValidVarCodeInst x]) :=
  IsPolyTimeFn.boolAnd
    (IsPolyTimeFn.boolAnd
      (IsPolyTimeFn.boolAnd IsPolyTimeFn.id.isValidPair IsPolyTimeFn.fst.isAllTrue)
      IsPolyTimeFn.snd.isValidList)
    ((IsPolyTimeFn.fst.unaryToNat.pair IsPolyTimeFn.snd).comp
      (IsPolyTimeFn.listAllWithEnv
        (IsPolyTimeFn.isValidNatWordUnder IsPolyTimeFn.fst IsPolyTimeFn.snd)))

private lemma hasFMCCompletionCap_zero_iff (L : ℕ) (D : List (List ℕ))
    (hD : ∀ w ∈ D, ∀ a ∈ w, a < 0) :
    HasFMCCompletionCap L 0 (natWordListToFinSet 0 D) ↔ D = [] := by
  have hnil : ∀ w : List (Fin 0), w = [] := by
    intro w; cases w with | nil => rfl | cons a _ => exact Fin.elim0 a
  have hempty_code : IsCode (∅ : Set (List (Fin 0))) := by
    refine ⟨fun _ h => False.elim h, fun ws₁ ws₂ h₁ h₂ _ => ?_⟩
    cases ws₁ with
    | nil =>
      cases ws₂ with
      | nil => rfl
      | cons y _ => exact False.elim (h₂ y (by simp))
    | cons x _ => exact False.elim (h₁ x (by simp))
  constructor
  · rintro ⟨C, _, hmax, hDC, _⟩
    by_contra hne
    have hD_nil : [] ∈ natWordListToFinSet 0 D := by
      cases D with
      | nil => exact absurd rfl hne
      | cons w ws =>
        have hw0 : w = [] := by
          cases hw : w with
          | nil => rfl
          | cons a _ => exact False.elim (Nat.not_lt_zero a (hD w (by simp) a (by simp [hw])))
        simp only [natWordListToFinSet, Set.mem_ofPred_eq, List.map_nil, List.mem_cons]
        exact Or.inl hw0.symm
    exact hmax.isCode.ne_nil (hDC hD_nil) rfl
  · rintro rfl
    refine ⟨∅, Set.finite_empty, ⟨hempty_code, ?_⟩, ?_, fun _ h => False.elim h⟩
    · intro C' hC' _
      ext w
      constructor
      · intro hw; exfalso; rw [hnil w] at hw; exact hC'.ne_nil hw rfl
      · intro hw; exact False.elim hw
    · intro w hw
      simp [natWordListToFinSet] at hw

private lemma hasPosFMCCompletionCap_zero_iff (L : ℕ) (D : List (List ℕ))
    (hD : ∀ w ∈ D, ∀ a ∈ w, a < 0) :
    HasPosFMCCompletionCap L 0 (natWordListToFinSet 0 D) ↔ D = [] := by
  have hnil : ∀ w : List (Fin 0), w = [] := by
    intro w; cases w with | nil => rfl | cons a _ => exact Fin.elim0 a
  have hempty_code : IsCode (∅ : Set (List (Fin 0))) := by
    refine ⟨fun _ h => False.elim h, fun ws₁ ws₂ h₁ h₂ _ => ?_⟩
    cases ws₁ with
    | nil =>
      cases ws₂ with
      | nil => rfl
      | cons y _ => exact False.elim (h₂ y (by simp))
    | cons x _ => exact False.elim (h₁ x (by simp))
  constructor
  · rintro ⟨C, hfin, hmax, hDC, hlen, _⟩
    exact (hasFMCCompletionCap_zero_iff L D hD).mp ⟨C, hfin, hmax, hDC, hlen⟩
  · rintro rfl
    refine ⟨∅, Set.finite_empty, ?_, ?_, fun _ h => False.elim h,
      {[]}, {[]}, by simp, by simp, ?_⟩
    · refine ⟨hempty_code, fun C' hC' _ => ?_⟩
      ext w
      constructor
      · intro hw; exfalso; rw [hnil w] at hw; exact hC'.ne_nil hw rfl
      · intro hw; exact False.elim hw
    · intro w hw; simp [natWordListToFinSet] at hw
    · ext w
      rw [hnil w]
      have hα : (FPS.alpha (Fin 0) : FPS (Fin 0) ℤ) = 0 := by
        ext u
        rw [hnil u]
        simp [FPS.alpha]
      simp [FPS.char, hα]

private lemma list_sum_map_le {α : Type*} (l : List α) (f : α → ℕ) (M : ℕ)
    (hM : ∀ x ∈ l, f x ≤ M) : (l.map f).sum ≤ l.length * M := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have h1 := ih (fun y hy => hM y (by simp [hy]))
    have h2 := hM x (by simp)
    rw [Nat.succ_mul]
    omega

/-- Verifier for `VarAlphaFMCInclusionCap L`. -/
noncomputable def varAlphaFMCVerifier (L : ℕ) (z : List Bool) : Bool :=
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
      decide (bitsToNat (listLength (pairSnd q)) ≤ L)) (encodePair aBits w) &&
    listSubset (pairSnd x) w &&
    sardinasPattersonIsCode w &&
    (listSumNat (listMapWithEnv (fun q => powAComp L (pairFst q) (listLength (pairSnd q)))
      (encodePair aBits w)) == natPowConst L aBits)

private lemma pmap_fin_val_eq {n : ℕ} :
    ∀ (u : List ℕ) (hu : ∀ a ∈ u, a < n),
      (u.pmap (fun a ha => (⟨a, ha⟩ : Fin n)) hu).map Fin.val = u
  | [], _ => rfl
  | a :: as, hu => by
    simp only [List.pmap_cons, List.map_cons]
    congr 1
    exact pmap_fin_val_eq as (fun x hx => hu x (by simp [hx]))

theorem varAlphaFMCInclusionCap_inNP (L : ℕ) : InNP (VarAlphaFMCInclusionCap L) := by
  have hV : IsPolyTimeFn (fun z => [varAlphaFMCVerifier L z]) := by
    have hx := IsPolyTimeFn.fst
    have hw := IsPolyTimeFn.snd
    have hA_empty := hx.comp IsPolyTimeFn.fst |>.isEmpty
    have haBits := hx.comp IsPolyTimeFn.fst |>.unaryToNat
    have hZeroBranch := IsPolyTimeFn.boolAnd (hx.comp IsPolyTimeFn.snd |>.isEmpty) hw.isEmpty
    have hAllWords : IsPolyTimeFn (fun z =>
        [listAllWithEnv (fun q =>
          isValidNatWordUnder (pairFst q) (pairSnd q) &&
          decide (bitsToNat (listLength (pairSnd q)) ≤ L))
          (encodePair (unaryToNat (pairFst (pairFst z))) (pairSnd z))]) := by
      refine (haBits.pair hw).comp (IsPolyTimeFn.listAllWithEnv ?_)
      have hlen_le : IsPolyTimeFn (fun q => [decide (bitsToNat (listLength (pairSnd q)) ≤ L)]) := by
        have h := IsPolyTimeFn.snd.listLength.natLe (IsPolyTimeFn.const (natToBits L))
        convert h using 3
        simp [bitsToNat_natToBits]
      exact IsPolyTimeFn.boolAnd
        (IsPolyTimeFn.isValidNatWordUnder IsPolyTimeFn.fst IsPolyTimeFn.snd) hlen_le
    have hMapPows : IsPolyTimeFn (fun z =>
        listMapWithEnv (fun q => powAComp L (pairFst q) (listLength (pairSnd q)))
          (encodePair (unaryToNat (pairFst (pairFst z))) (pairSnd z))) :=
      (haBits.pair hw).comp
        (IsPolyTimeFn.listMapWithEnv (IsPolyTimeFn.powAComp L IsPolyTimeFn.fst IsPolyTimeFn.snd.listLength))
    have hKraft := (hMapPows.listSumNat).eq (haBits.natPowConst L)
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
             decide (bitsToNat (listLength (pairSnd q)) ≤ L))
             (encodePair (unaryToNat (pairFst (pairFst z))) (pairSnd z)) &&
           listSubset (pairSnd (pairFst z)) (pairSnd z) &&
           sardinasPattersonIsCode (pairSnd z) &&
           (listSumNat (listMapWithEnv (fun q => powAComp L (pairFst q) (listLength (pairSnd q)))
             (encodePair (unaryToNat (pairFst (pairFst z))) (pairSnd z))) ==
               natPowConst L (unaryToNat (pairFst (pairFst z)))))]) := by
      convert IsPolyTimeFn.ite hA_empty hZeroBranch hPosBranch using 2
      rename_i z
      by_cases h : (pairFst (pairFst z)).isEmpty <;> simp [h, Bool.and_assoc]
    have hRes := IsPolyTimeFn.boolAnd (hx.comp isPolyTimeFn_isValidVarCodeInst) hIte
    convert hRes using 2
    simp only [varAlphaFMCVerifier, Bool.and_assoc]
  let witPoly : Polynomial ℕ :=
    (Polynomial.X ^ L + 1) * (2 * (Polynomial.C L * (2 * Polynomial.X + 2) + 1) + 4) + 10
  refine ⟨fun z => varAlphaFMCVerifier L z, witPoly, hV, fun x => ?_⟩
  constructor
  · rintro ⟨A_size, D, hD, rfl, hcomp⟩
    have hx_len_A : A_size ≤ (encodeVarCodeInst A_size D).length := by
      simp only [encodeVarCodeInst, encodePair_length, List.length_replicate]
      omega
    have hA_bits_len : (natToBits A_size).length ≤ A_size :=
      natToBits_length_le A_size A_size Nat.lt_two_pow_self
    cases A_size with
    | zero =>
      have hD0 : D = [] := (hasFMCCompletionCap_zero_iff L D hD).mp hcomp
      subst hD0
      refine ⟨[], by simp [witPoly], ?_⟩
      dsimp [varAlphaFMCVerifier]
      have hv := (isValidVarCodeInst_iff (encodeVarCodeInst 0 [])).mpr ⟨0, [], by simp, rfl⟩
      simpa [encodeVarCodeInst] using hv
    | succ A' =>
      let A_size := A' + 1
      rcases hcomp with ⟨C, hC_fin, hC_max, hDC, hC_len⟩
      let C_fin : Finset (List (Fin A_size)) := hC_fin.toFinset
      have hC_fin_mem : ∀ w, w ∈ C_fin ↔ w ∈ C := fun w => hC_fin.mem_toFinset
      let C_list : List (List (Fin A_size)) := C_fin.toList
      let C_bits : List (List Bool) := C_list.map encodeFinWord
      have hC_nodup : C_bits.Nodup :=
        (Finset.nodup_toList C_fin).map encodeFinWord_inj
      have hC_card : C_list.length ≤ A_size ^ L := by
        rw [Finset.length_toList]
        simpa using finset_card_le_pow_of_isCode C_fin L (by
          simpa [C_fin] using hC_max.isCode) (fun w hw => hC_len w ((hC_fin_mem w).mp hw))
      have hword_len : ∀ b ∈ C_bits, b.length ≤ L * (2 * (natToBits A_size).length + 2) := by
        intro b hb
        rcases List.mem_map.mp hb with ⟨w, hw, rfl⟩
        have hwL : w.length ≤ L := hC_len w ((hC_fin_mem w).mp (Finset.mem_toList.mp hw))
        dsimp [encodeFinWord, encodeNatWord]
        rw [encodeList_length]
        calc
          (List.map (fun x => 2 * x.length + 2) ((w.map Fin.val).map natToBits)).sum
            ≤ w.length * (2 * (natToBits A_size).length + 2) := by
              rw [List.map_map, List.map_map]
              refine list_sum_map_le w _ _ fun a _ => ?_
              have ha_lt : a.val < 2 ^ (natToBits A_size).length :=
                lt_of_lt_of_le a.isLt (by
                  have hlt := bitsToNat_lt_two_pow (natToBits A_size)
                  rw [bitsToNat_natToBits] at hlt
                  exact hlt.le)
              have hlen_a : (natToBits a.val).length ≤ (natToBits A_size).length :=
                natToBits_length_le (natToBits A_size).length a.val ha_lt
              dsimp only [Function.comp_def]
              omega
          _ ≤ L * (2 * (natToBits A_size).length + 2) :=
              Nat.mul_le_mul_right _ hwL
      have hw_len_bound : (encodeList C_bits).length ≤
          witPoly.eval (encodeVarCodeInst A_size D).length := by
        rw [encodeList_length]
        have hsum_le : (C_bits.map (fun b => 2 * b.length + 2)).sum ≤
            C_bits.length * (2 * (L * (2 * (natToBits A_size).length + 2)) + 2) :=
          list_sum_map_le C_bits _ _ fun b hb => by have := hword_len b hb; omega
        have hlen_Cbits : C_bits.length ≤ (encodeVarCodeInst A_size D).length ^ L := by
          simpa [C_bits] using hC_card.trans (Nat.pow_le_pow_left hx_len_A L)
        have hA_le_x : (natToBits A_size).length ≤ (encodeVarCodeInst A_size D).length :=
          le_trans hA_bits_len hx_len_A
        have hmul_le : C_bits.length * (2 * (L * (2 * (natToBits A_size).length + 2)) + 2) ≤
            ((encodeVarCodeInst A_size D).length ^ L + 1) *
              (2 * (L * (2 * (encodeVarCodeInst A_size D).length + 2) + 1) + 4) := by
          refine Nat.mul_le_mul (by omega) ?_
          have hL_le : L * (2 * (natToBits A_size).length + 2) ≤
              L * (2 * (encodeVarCodeInst A_size D).length + 2) :=
            Nat.mul_le_mul_left L (by omega)
          omega
        dsimp [witPoly]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
          Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_ofNat, Polynomial.eval_one]
        omega
      refine ⟨encodeList C_bits, hw_len_bound, ?_⟩
      simp only [varAlphaFMCVerifier, pairFst_encodePair, pairSnd_encodePair]
      have hv := (isValidVarCodeInst_iff (encodeVarCodeInst A_size D)).mpr ⟨A_size, D, hD, rfl⟩
      rw [hv]
      simp only [pairFst_encodePair, pairSnd_encodePair, Bool.true_and, encodeVarCodeInst,
        List.isEmpty_replicate, Nat.add_eq_zero_iff, one_ne_zero, and_false, decide_false,
        Bool.false_eq_true, ↓reduceIte, unaryToNat_replicate]
      simp only [Bool.and_eq_true, and_assoc, beq_iff_eq]
      refine ⟨(isValidList_iff_exists _).mpr ⟨C_bits, rfl⟩,
        by simpa [listNodup_encodeList] using hC_nodup, ?_, ?_, ?_, ?_⟩
      · simp only [listAllWithEnv_encodeList, List.all_eq_true, Bool.and_eq_true,
          decide_eq_true_eq, pairFst_encodePair, pairSnd_encodePair, C_bits, List.mem_map]
        rintro _ ⟨w, hw, rfl⟩
        refine ⟨(isValidNatWordUnder_iff A_size _).mpr ⟨w.map Fin.val, fun a ha => ?_, rfl⟩, ?_⟩
        · rcases List.mem_map.mp ha with ⟨i, _, rfl⟩; exact i.isLt
        · simp only [encodeFinWord, encodeNatWord, listLength_encodeList, List.length_map,
            bitsToNat_natToBits]
          exact hC_len w ((hC_fin_mem w).mp (Finset.mem_toList.mp hw))
      · simp only [listSubset_encodeList, decide_eq_true_eq, List.subset_def, List.mem_map]
        rintro _ ⟨w, hwD, rfl⟩
        have hw_all : ∀ a ∈ w, a < A_size := hD w hwD
        let wFin : List (Fin A_size) := w.pmap (fun a ha => ⟨a, ha⟩) hw_all
        have hwFin_map : wFin.map Fin.val = w := pmap_fin_val_eq w hw_all
        have hwFin_mem : wFin ∈ C := by
          apply hDC
          change wFin.map Fin.val ∈ D
          rw [hwFin_map]
          exact hwD
        dsimp [C_bits]
        rw [List.mem_map]
        exact ⟨wFin, Finset.mem_toList.mpr ((hC_fin_mem wFin).mpr hwFin_mem),
          by simp [encodeFinWord, encodeNatWord, hwFin_map]⟩
      · rw [sardinasPattersonIsCode_iff_isCode]
        have hset : ({b | b ∈ C_bits} : Set (List Bool)) = encodeFinWord '' C := by
          ext b
          simp only [Set.mem_ofPred_eq, Set.mem_image, C_bits, List.mem_map, C_list,
            Finset.mem_toList, hC_fin_mem]
          constructor
          · rintro ⟨w, hw, rfl⟩; exact ⟨w, hw, rfl⟩
          · rintro ⟨w, hw, rfl⟩; exact ⟨w, hw, rfl⟩
        rw [hset]
        exact (isCode_image_of_monoidHom_inj encodeFinWord encodeFinWord_inj
          encodeFinWord_nil encodeFinWord_append C).mpr hC_max.isCode
      · simp only [listMapWithEnv_encodeList, pairFst_encodePair, pairSnd_encodePair,
          listSumNat_encodeList, natPowConst_bits, bitsToNat_natToBits]
        congr 1
        have hkraft := (isMaximalCode_iff_kraftSum C_fin L (fun w hw =>
          hC_len w ((hC_fin_mem w).mp hw))).mp (by simpa [C_fin] using hC_max) |>.2
        simp only [Fintype.card_fin] at hkraft
        rw [← hkraft]
        have hm : (List.map (fun b => bitsToNat (powAComp L (natToBits A_size) (listLength b))) C_bits) =
            (C_list.map (fun w => A_size ^ (L - w.length))) := by
          dsimp [C_bits]
          rw [List.map_map]
          refine List.map_congr_left fun w hw => ?_
          have hwL : w.length ≤ L := hC_len w ((hC_fin_mem w).mp (Finset.mem_toList.mp hw))
          simp only [Function.comp_def, encodeFinWord, encodeNatWord, listLength_encodeList,
            List.length_map]
          rw [powAComp_eq L (natToBits A_size) (natToBits w.length) (by simpa [bitsToNat_natToBits] using hwL)]
          simp [bitsToNat_natToBits]
        dsimp [A_size] at hm ⊢
        rw [List.map_map]
        dsimp only [Function.comp_def]
        rw [hm]
        dsimp [C_list]
        rw [← List.sum_toFinset _ (Finset.nodup_toList C_fin)]
        refine Finset.sum_congr (by ext x; simp) fun _ _ => rfl
  · rintro ⟨w, _, hw⟩
    dsimp [varAlphaFMCVerifier] at hw
    simp only [pairFst_encodePair, pairSnd_encodePair, Bool.and_eq_true] at hw
    rcases hw with ⟨hvx, hrest⟩
    rcases (isValidVarCodeInst_iff x).mp hvx with ⟨A_size, D, hD, rfl⟩
    refine ⟨A_size, D, hD, rfl, ?_⟩
    cases A_size with
    | zero =>
      simp only [encodeVarCodeInst, pairFst_encodePair, pairSnd_encodePair,
        List.replicate_zero, List.isEmpty_nil, ↓reduceIte, Bool.and_eq_true,
        List.isEmpty_iff] at hrest
      have hD0 : D = [] := by
        cases D with
        | nil => rfl
        | cons u us => simp at hrest
      subst hD0
      exact (hasFMCCompletionCap_zero_iff L [] hD).mpr rfl
    | succ A' =>
      let A_size := A' + 1
      simp only [encodeVarCodeInst, pairFst_encodePair, pairSnd_encodePair,
        List.isEmpty_replicate, Nat.add_eq_zero_iff, one_ne_zero, and_false, decide_false,
        Bool.false_eq_true, ↓reduceIte, unaryToNat_replicate, Bool.and_eq_true, and_assoc, beq_iff_eq] at hrest
      rcases hrest with ⟨hvw, hnodup, hall, hsub, hsp, hsum⟩
      rcases (isValidList_iff_exists w).mp hvw with ⟨C_bits, rfl⟩
      have hC_nodup : C_bits.Nodup := by simpa [listNodup_encodeList] using hnodup
      simp only [listAllWithEnv_encodeList, List.all_eq_true, Bool.and_eq_true,
        decide_eq_true_eq, pairFst_encodePair, pairSnd_encodePair] at hall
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
        let wFin : List (Fin A_size) := u.pmap (fun a ha => ⟨a, ha⟩) hu
        have hwFin_map : wFin.map Fin.val = u := pmap_fin_val_eq u hu
        refine ⟨wFin, (hC_fin_mem wFin).mpr ?_, ?_⟩
        · simpa [encodeFinWord, hwFin_map] using hb
        · simp [encodeFinWord, hwFin_map]
      have hC_len : ∀ wFin ∈ C_fin, wFin.length ≤ L := by
        intro wFin hwFin
        have hb := (hC_fin_mem wFin).mp hwFin
        have hle := (hall (encodeFinWord wFin) hb).2
        simpa [encodeFinWord, encodeNatWord, listLength_encodeList, List.length_map,
          bitsToNat_natToBits] using hle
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
          listSumNat_encodeList, natPowConst_bits, bitsToNat_natToBits] at hsum
        have hval := congrArg bitsToNat hsum
        simp only [bitsToNat_natToBits] at hval
        rw [List.map_map] at hval
        dsimp only [Function.comp_def] at hval
        dsimp [A_size] at hval ⊢
        rw [← hval]
        have hmap_sum : (List.map (fun b => bitsToNat (powAComp L (natToBits (A' + 1)) (listLength b))) C_bits).sum =
            ∑ b ∈ C_bits.toFinset, bitsToNat (powAComp L (natToBits (A' + 1)) (listLength b)) :=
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
        refine Finset.sum_congr rfl fun wFin hwFin => ?_
        have hwL := hC_len wFin hwFin
        simp only [encodeFinWord, encodeNatWord, listLength_encodeList, List.length_map]
        rw [powAComp_eq L (natToBits (A' + 1)) (natToBits wFin.length) (by simpa [bitsToNat_natToBits] using hwL)]
        simp [bitsToNat_natToBits]
      have hC_max : IsMaximalCode C := by
        have hmax' : IsMaximalCode (C_fin : Set (List (Fin A_size))) :=
          (isMaximalCode_iff_kraftSum C_fin L hC_len).mpr ⟨hC_code, by simpa using hkraft_sum⟩
        convert hmax' using 1
        ext wFin; simp [C, hC_fin_mem]
      refine ⟨C, hC_fin, hC_max, ?_, fun wFin hwFin => hC_len wFin ((hC_fin_mem wFin).mpr hwFin)⟩
      intro wFin hwD
      simp only [natWordListToFinSet, Set.mem_ofPred_eq] at hwD
      simp only [listSubset_encodeList, decide_eq_true_eq] at hsub
      exact hsub (List.mem_map.mpr ⟨wFin.map Fin.val, hwD, rfl⟩)

/-! ### Positive Factorization Verifier (`varAlphaPosFMCInclusionCap_inNP`) -/

noncomputable def posCountPQ {A : Type*} [DecidableEq A]
    (P Q : Finset (List A)) (w : List A) : ℕ :=
  (P.filter (fun p => p <+: w ∧ w.drop p.length ≠ [] ∧ (w.drop p.length).tail ∈ Q)).card

noncomputable def negCountPQ {A : Type*} [DecidableEq A]
    (P Q : Finset (List A)) (w : List A) : ℕ :=
  (P.filter (fun p => p <+: w ∧ w.drop p.length ∈ Q)).card

private lemma posFactor_coeff_eq {A : Type*} [DecidableEq A]
    (P Q : Finset (List A)) (w : List A) :
    ((FPS.char (P : Set (List A)) : FPS A ℤ) * (FPS.alpha A - 1) *
        FPS.char (Q : Set (List A))).coeff w =
      (posCountPQ P Q w : ℤ) - (negCountPQ P Q w : ℤ) := by
  classical
  have take_eq_of_prefix : ∀ {u v : List A}, u <+: v → v.take u.length = u := by
    rintro u v ⟨t, rfl⟩; simp
  rw [mul_assoc, mul_coeff]
  have hdrop : ∀ u : List A,
      (((FPS.alpha A - 1 : FPS A ℤ) * FPS.char (Q : Set (List A))).coeff u) =
        (if u ≠ [] ∧ u.tail ∈ Q then (1 : ℤ) else 0) - (if u ∈ Q then (1 : ℤ) else 0) := by
    intro u
    rw [sub_mul, one_mul, sub_coeff, mul_coeff, FPS.char_coeff]
    have hα : (∑ j : Fin (u.length + 1),
        (FPS.alpha A : FPS A ℤ).coeff (u.take j) *
          (FPS.char (Q : Set (List A)) : FPS A ℤ).coeff (u.drop j)) =
        if u ≠ [] ∧ u.tail ∈ Q then (1 : ℤ) else 0 := by
      cases u with
      | nil =>
        simp [FPS.alpha_coeff]
      | cons a us =>
        let j1 : Fin ((a :: us).length + 1) := ⟨1, by simp⟩
        rw [Finset.sum_eq_single j1]
        · simp [j1, FPS.alpha_coeff, FPS.char_coeff]
        · intro j _ hj
          have hne1 : j.val ≠ 1 := fun h => hj (Fin.ext h)
          have hlen : (List.take j.val (a :: us)).length ≠ 1 := by
            rw [List.length_take]
            have := j.isLt
            simp only [List.length_cons] at this ⊢
            omega
          rw [FPS.alpha_coeff, ite_eq_right hlen]
          simp
        · intro h; exact absurd (Finset.mem_univ j1) h
    rw [hα]
    simp
  have hsum_split : (∑ i : Fin (w.length + 1),
      (FPS.char (P : Set (List A)) : FPS A ℤ).coeff (w.take i) *
        ((FPS.alpha A - 1 : FPS A ℤ) * FPS.char (Q : Set (List A))).coeff (w.drop i)) =
      (∑ i : Fin (w.length + 1),
        if w.take i ∈ P ∧ w.drop i ≠ [] ∧ (w.drop i).tail ∈ Q then (1 : ℤ) else 0) -
      (∑ i : Fin (w.length + 1),
        if w.take i ∈ P ∧ w.drop i ∈ Q then (1 : ℤ) else 0) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hdrop (w.drop i), FPS.char_coeff]
    by_cases hp : w.take i ∈ P <;> by_cases hpos : w.drop i ≠ [] ∧ (w.drop i).tail ∈ Q <;>
      by_cases hneg : w.drop i ∈ Q <;> simp [hp, hpos, hneg]
  rw [hsum_split]
  have hcard1 : ((Finset.univ : Finset (Fin (w.length + 1))).filter
      (fun i : Fin (w.length + 1) => w.take i ∈ P ∧ w.drop i ≠ [] ∧ (w.drop i).tail ∈ Q)).card = posCountPQ P Q w := by
    dsimp [posCountPQ]
    refine Finset.card_bij (fun i _ => w.take i) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have hlen : (w.take i).length = i.val := List.length_take_of_le (Nat.lt_succ_iff.mp i.isLt)
      refine Finset.mem_filter.mpr ⟨hi.1, List.take_prefix i w, ?_⟩
      simpa [hlen] using hi.2
    · intro i _ j _ hij
      have hi_len := List.length_take_of_le (Nat.lt_succ_iff.mp i.isLt)
      have hj_len := List.length_take_of_le (Nat.lt_succ_iff.mp j.isLt)
      have hlen_eq : i.val = j.val := by rw [← hi_len, ← hj_len, hij]
      exact Fin.ext hlen_eq
    · intro p hp
      simp only [Finset.mem_filter] at hp
      have hp_le : p.length ≤ w.length := hp.2.1.length_le
      refine ⟨⟨p.length, Nat.lt_succ_of_le hp_le⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have htake : w.take p.length = p := take_eq_of_prefix hp.2.1
        rw [htake]
        exact ⟨hp.1, hp.2.2⟩
      · exact take_eq_of_prefix hp.2.1
  have hcard2 : ((Finset.univ : Finset (Fin (w.length + 1))).filter
      (fun i : Fin (w.length + 1) => w.take i ∈ P ∧ w.drop i ∈ Q)).card = negCountPQ P Q w := by
    dsimp [negCountPQ]
    refine Finset.card_bij (fun i _ => w.take i) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have hlen : (w.take i).length = i.val := List.length_take_of_le (Nat.lt_succ_iff.mp i.isLt)
      refine Finset.mem_filter.mpr ⟨hi.1, List.take_prefix i w, ?_⟩
      simpa [hlen] using hi.2
    · intro i _ j _ hij
      have hi_len := List.length_take_of_le (Nat.lt_succ_iff.mp i.isLt)
      have hj_len := List.length_take_of_le (Nat.lt_succ_iff.mp j.isLt)
      have hlen_eq : i.val = j.val := by rw [← hi_len, ← hj_len, hij]
      exact Fin.ext hlen_eq
    · intro p hp
      simp only [Finset.mem_filter] at hp
      have hp_le : p.length ≤ w.length := hp.2.1.length_le
      refine ⟨⟨p.length, Nat.lt_succ_of_le hp_le⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have htake : w.take p.length = p := take_eq_of_prefix hp.2.1
        rw [htake]
        exact ⟨hp.1, hp.2.2⟩
      · exact take_eq_of_prefix hp.2.1
  simp only [Finset.sum_boole]
  rw [← hcard1, ← hcard2]

private lemma pos_factor_degree_bound {A : Type*} [Fintype A] [Nonempty A] {L : ℕ}
    {C : Set (List A)} {P Q : Finset (List A)} (hP_nil : [] ∈ P) (hQ_nil : [] ∈ Q)
    (hfac : (FPS.char C : FPS A ℤ) - 1 =
      (FPS.char (P : Set (List A)) : FPS A ℤ) * (FPS.alpha A - 1) * FPS.char (Q : Set (List A)))
    (hlen : ∀ w ∈ C, w.length ≤ L) :
    ∀ p ∈ P, ∀ q ∈ Q, p.length + q.length + 1 ≤ L := by
  classical
  have hP_ne : P.Nonempty := ⟨[], hP_nil⟩
  have hQ_ne : Q.Nonempty := ⟨[], hQ_nil⟩
  obtain ⟨p0, hp0_mem, hp0_max⟩ := P.exists_max_image List.length hP_ne
  obtain ⟨q0, hq0_mem, hq0_max⟩ := Q.exists_max_image List.length hQ_ne
  obtain ⟨a⟩ := ‹Nonempty A›
  let w0 : List A := p0 ++ [a] ++ q0
  have hw0_ne : w0 ≠ [] := by simp [w0]
  have hneg0 : negCountPQ P Q w0 = 0 := by
    rw [negCountPQ, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p hp hcond
    have hp_len := hp0_max p hp
    have hq_len := hq0_max (w0.drop p.length) hcond.2
    have hw0_len : w0.length = p0.length + 1 + q0.length := by simp [w0]; omega
    rw [List.length_drop, hw0_len] at hq_len
    omega
  have hpos1 : posCountPQ P Q w0 = 1 := by
    rw [posCountPQ, Finset.card_eq_one]
    refine ⟨p0, Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, ?_⟩⟩
    · refine Finset.mem_filter.mpr ⟨hp0_mem, ?_, ?_⟩
      · simp [w0, List.append_assoc]
      · have hdrop : w0.drop p0.length = a :: q0 := by
          simp [w0, List.append_assoc]
        simp [hdrop, hq0_mem]
    · intro p hp
      simp only [Finset.mem_filter] at hp
      have hp_len := hp0_max p hp.1
      have hq_len := hq0_max (w0.drop p.length).tail hp.2.2.2
      have hdrop_ne : w0.drop p.length ≠ [] := hp.2.2.1
      have hlen_tail : (w0.drop p.length).tail.length + 1 = (w0.drop p.length).length := by
        cases h : w0.drop p.length with
        | nil => exact absurd h hdrop_ne
        | cons _ _ => simp
      have hw0_len : w0.length = p0.length + 1 + q0.length := by simp [w0]; omega
      rw [List.length_drop, hw0_len] at hlen_tail
      have hp_eq_len : p.length = p0.length := by omega
      have hp_pref : p <+: w0 := hp.2.1
      have hp0_pref : p0 <+: w0 := by simp [w0, List.append_assoc]
      have take_eq_of_prefix : ∀ {u v : List A}, u <+: v → v.take u.length = u := by
        rintro u v ⟨t, rfl⟩; simp
      rw [← take_eq_of_prefix hp_pref, ← take_eq_of_prefix hp0_pref, hp_eq_len]
  have hcoeff := congrArg (fun f : FPS A ℤ => f.coeff w0) hfac
  rw [sub_coeff, one_coeff, posFactor_coeff_eq, hpos1, hneg0] at hcoeff
  simp only [hw0_ne, ↓reduceIte, sub_zero, Nat.cast_one] at hcoeff
  have hw0_mem : w0 ∈ C := by
    by_contra hnot
    have hc0 : (FPS.char C : FPS A ℤ).coeff w0 = 0 := by simp [hnot]
    rw [hc0] at hcoeff
    norm_num at hcoeff
  have hw0_le := hlen w0 hw0_mem
  have hw0_len : w0.length = p0.length + 1 + q0.length := by simp [w0]; omega
  intro p hp q hq
  have hp_le := hp0_max p hp
  have hq_le := hq0_max q hq
  omega

private lemma finset_card_le_add_one_pow (A_size L : ℕ) (S : Finset (List (Fin A_size)))
    (hlen : ∀ w ∈ S, w.length ≤ L) :
    S.card ≤ (A_size + 1) ^ L := by
  let pad (w : List (Fin A_size)) : Fin L → Fin (A_size + 1) :=
    fun i => if h : i.val < w.length then Fin.castSucc (w[i.val]'h) else Fin.last A_size
  have hinj : Set.InjOn pad (S : Set (List (Fin A_size))) := by
    intro w₁ hw₁ w₂ hw₂ heq
    have hL₁ := hlen w₁ hw₁
    have hL₂ := hlen w₂ hw₂
    have hlen_eq : w₁.length = w₂.length := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hi : w₁.length < L := lt_of_lt_of_le hlt hL₂
        have hval := congrArg Fin.val (congrFun heq ⟨w₁.length, hi⟩)
        have hne_lt : ¬ (w₁.length < w₁.length) := Nat.lt_irrefl _
        simp only [pad, hne_lt, ↓reduceDIte, hlt, Fin.val_last, Fin.val_castSucc] at hval
        have := (w₂[w₁.length]'hlt).isLt
        omega
      · have hi : w₂.length < L := lt_of_lt_of_le hgt hL₁
        have hval := congrArg Fin.val (congrFun heq ⟨w₂.length, hi⟩)
        have hne_lt : ¬ (w₂.length < w₂.length) := Nat.lt_irrefl _
        simp only [pad, hgt, ↓reduceDIte, hne_lt, Fin.val_castSucc, Fin.val_last] at hval
        have := (w₁[w₂.length]'hgt).isLt
        omega
    refine List.ext_get hlen_eq fun j hj₁ hj₂ => ?_
    have hjL : j < L := lt_of_lt_of_le hj₁ hL₁
    have hval := congrFun heq ⟨j, hjL⟩
    simp only [pad, hj₁, hj₂, ↓reduceDIte, Fin.castSucc_inj] at hval
    exact hval
  have hcard := Finset.card_le_card_of_injOn pad (fun _ _ => Finset.mem_univ _) hinj
  simpa [Fintype.card_fun, Fintype.card_fin] using hcard

noncomputable def natRangeCond (s : List Bool) : Bool :=
  !(pairFst s).isEmpty

noncomputable def natRangeStep (s : List Bool) : List Bool :=
  encodePair (pairFst s).tail (listCons (unaryToNat (pairFst s).tail) (pairSnd s))

private lemma natRange_loop_term :
    ∀ (k : ℕ) (s : List Bool), (pairFst s).length ≤ k →
      natRangeCond (boundedLoopAux natRangeCond natRangeStep k s) = false
  | k, s, hk => by
    by_cases hc : natRangeCond s = true
    · have hne : pairFst s ≠ [] := by intro h0; simp [natRangeCond, h0] at hc
      rcases Nat.exists_eq_succ_of_ne_zero (by have := List.length_pos_of_ne_nil hne; omega : k ≠ 0) with ⟨k', rfl⟩
      rw [boundedLoopAux, hc]
      simp only [↓reduceIte]
      apply natRange_loop_term k'
      simp only [natRangeStep, pairFst_encodePair, List.length_tail]
      have := List.length_pos_of_ne_nil hne
      omega
    · have hcf := Bool.eq_false_iff.mpr hc
      rw [boundedLoopAux_of_false hcf]
      exact hcf

private lemma natRange_loop_len :
    ∀ (k : ℕ) (s : List Bool),
      (boundedLoopAux natRangeCond natRangeStep k s).length ≤
        s.length + 10 * k * ((pairFst s).length + 1)
  | 0, s => by simp [boundedLoopAux]
  | k + 1, s => by
    by_cases hc : natRangeCond s = true
    · have hne : pairFst s ≠ [] := by intro h0; simp [natRangeCond, h0] at hc
      rw [boundedLoopAux, hc]
      simp only [↓reduceIte]
      let s₁ := natRangeStep s
      have ih := natRange_loop_len k s₁
      have hfst : (pairFst s₁).length + 1 = (pairFst s).length := by
        dsimp [s₁, natRangeStep]
        simp only [pairFst_encodePair, List.length_tail]
        have := List.length_pos_of_ne_nil hne
        omega
      have hu : (unaryToNat (pairFst s).tail).length ≤ 4 * (pairFst s).length + 2 := by
        dsimp [unaryToNat, boundedLoopFn]
        refine le_trans (pairSnd_length_le _) (le_trans (unaryToNat_loop_len _ _) ?_)
        simp only [Polynomial.eval_X, encodePair_length, pairFst_encodePair,
          pairSnd_encodePair, List.length_nil, List.length_tail]
        omega
      have hs1_len : s₁.length ≤ s.length + 10 * ((pairFst s).length + 1) := by
        cases hp : decodePair s with
        | none => simp [natRangeCond, pairFst, hp] at hc
        | some p =>
          have hsp := decodePair_eq_some hp
          have hpf : pairFst s = p.1 := by simp [pairFst, hp]
          have hps : pairSnd s = p.2 := by simp [pairSnd, hp]
          have hpos : 0 < p.1.length := by rw [← hpf]; exact List.length_pos_of_ne_nil hne
          have hslen : s.length = 2 * p.1.length + 1 + p.2.length := by
            rw [hsp, encodePair_length]
          dsimp [s₁, natRangeStep]
          simp only [encodePair_length, listCons, List.length_cons, List.length_tail]
          rw [hpf] at hu
          rw [hpf, hps]
          omega
      have hmul : 10 * k * ((pairFst s₁).length + 1) ≤ 10 * k * ((pairFst s).length + 1) :=
        Nat.mul_le_mul_left _ (by omega)
      have hk_mul : 10 * (k + 1) * ((pairFst s).length + 1) =
          10 * k * ((pairFst s).length + 1) + 10 * ((pairFst s).length + 1) := by
        ring
      change (boundedLoopAux natRangeCond natRangeStep k s₁).length ≤ _
      omega
    · have hcf := Bool.eq_false_iff.mpr hc
      rw [boundedLoopAux_of_false hcf]
      omega

private lemma natRange_loop_replicate :
    ∀ (n k : ℕ) (acc : List (List Bool)), n ≤ k →
      pairSnd (boundedLoopAux natRangeCond natRangeStep k
        (encodePair (List.replicate n true) (encodeList acc))) =
        encodeList ((List.range n).map natToBits ++ acc)
  | 0, k, acc, _ => by
    rw [List.replicate_zero, boundedLoopAux_of_false (by simp [natRangeCond])]
    simp
  | n + 1, k, acc, hk => by
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0) with ⟨k', rfl⟩
    have hc : natRangeCond (encodePair (List.replicate (n + 1) true) (encodeList acc)) = true := by
      simp [natRangeCond]
    rw [boundedLoopAux, hc]
    simp only [↓reduceIte, natRangeStep, pairFst_encodePair, pairSnd_encodePair,
      List.replicate_succ, List.tail_cons, unaryToNat_replicate, listCons_encodeList]
    rw [natRange_loop_replicate n k' (natToBits n :: acc) (by omega)]
    simp [List.range_succ]

/-- Given unary `u = List.replicate n true`, produces `encodeList ((List.range n).map natToBits)`. -/
noncomputable def natRangeUnary (u : List Bool) : List Bool :=
  pairSnd (boundedLoopFn natRangeCond natRangeStep Polynomial.X (encodePair u []))

@[simp]
theorem natRangeUnary_replicate (n : ℕ) :
    natRangeUnary (List.replicate n true) = encodeList ((List.range n).map natToBits) := by
  dsimp [natRangeUnary, boundedLoopFn]
  simp only [Polynomial.eval_X]
  have hlen : n ≤ (encodePair (List.replicate n true) ([] : List Bool)).length := by
    simp [encodePair_length]; omega
  simpa [encodeList_nil] using natRange_loop_replicate n _ [] hlen

theorem IsPolyTimeFn.natRangeUnary {f : List Bool → List Bool} (hf : IsPolyTimeFn f) :
    IsPolyTimeFn (fun x => ComplexityFMCInclusion.natRangeUnary (f x)) := by
  have hCond : IsPolyTimeFn (fun s => [natRangeCond s]) :=
    IsPolyTimeFn.boolNot IsPolyTimeFn.fst.isEmpty
  have hStep : IsPolyTimeFn natRangeStep :=
    IsPolyTimeFn.fst.tail.pair ((IsPolyTimeFn.fst.tail.unaryToNat).listCons IsPolyTimeFn.snd)
  have hLoop := IsPolyTimeFn.boundedLoop hCond hStep Polynomial.X
    (10 * Polynomial.X * Polynomial.X + 11 * Polynomial.X)
    (fun s => by simpa [Polynomial.eval_X] using natRange_loop_term s.length s (pairFst_length_le s))
    (fun s k hk => by
      have hb := natRange_loop_len k s
      have h1 := pairFst_length_le s
      simp only [Polynomial.eval_X] at hk
      have hmul : 10 * k * ((pairFst s).length + 1) ≤ 10 * s.length * (s.length + 1) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 10 hk) (by omega)
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
        Polynomial.eval_X]
      nlinarith)
  exact ((hf.pair (IsPolyTimeFn.const [])).comp hLoop).comp IsPolyTimeFn.snd

private lemma encodeList_prefix_iff :
    ∀ L₁ L₂ : List (List Bool), encodeList L₁ <+: encodeList L₂ ↔ L₁ <+: L₂
  | [], L₂ => by simp
  | x :: xs, [] => by simp
  | x :: xs, y :: ys => by
    simp only [encodeList_cons]
    constructor
    · rintro ⟨t, ht⟩
      have htail : encodePair x (encodeList xs ++ t) = encodePair y (encodeList ys) := by
        have ht' : encodePair x (encodeList xs) ++ t = encodePair y (encodeList ys) := by
          simpa using ht
        simpa [encodePair, List.append_assoc] using ht'
      obtain ⟨rfl, hys⟩ := encodePair_injective htail
      have hxs : encodeList xs <+: encodeList ys := ⟨t, hys⟩
      obtain ⟨T, hT⟩ := (encodeList_prefix_iff xs ys).mp hxs
      exact ⟨T, by simp [hT]⟩
    · rintro ⟨T, hT⟩
      have h1 : x = y ∧ xs ++ T = ys := by simpa using hT
      obtain ⟨rfl, rfl⟩ := h1
      refine ⟨encodeList T, ?_⟩
      rw [List.cons_append, encodeList_append, encodePair, encodePair]
      simp [List.append_assoc]

private lemma isWordPrefix_encodeList (L₁ L₂ : List (List Bool)) :
    isWordPrefix (encodePair (encodeList L₁) (encodeList L₂)) = decide (L₁ <+: L₂) := by
  rw [isWordPrefix_encodePair, Bool.eq_iff_iff, List.isPrefixOf_iff_prefix, decide_eq_true_eq]
  exact encodeList_prefix_iff L₁ L₂

private lemma wordDrop_encodeList {L₁ L₂ : List (List Bool)} (h : L₁ <+: L₂) :
    wordDrop (encodePair (encodeList L₁) (encodeList L₂)) = encodeList (L₂.drop L₁.length) := by
  have hpre : encodeList L₁ <+: encodeList L₂ := (encodeList_prefix_iff L₁ L₂).mpr h
  rw [wordDrop_encodePair hpre]
  rcases h with ⟨T, rfl⟩
  rw [encodeList_append]
  simp

noncomputable def negCountPred (r : List Bool) : Bool :=
  let q := pairFst (pairFst r)
  let wb := pairSnd (pairFst r)
  let p := pairSnd r
  isWordPrefix (encodePair p wb) && listMem (wordDrop (encodePair p wb)) q

private lemma isPolyTimeFn_negCountPred :
    IsPolyTimeFn (fun r => [negCountPred r]) := by
  have rq := IsPolyTimeFn.fst.comp IsPolyTimeFn.fst
  have rwb := IsPolyTimeFn.fst.comp IsPolyTimeFn.snd
  have rp := IsPolyTimeFn.snd
  have h := IsPolyTimeFn.boolAnd (rp.isWordPrefix rwb) ((rp.wordDrop rwb).listMem rq)
  convert h using 2
  simp only [negCountPred, Function.comp_def]

noncomputable def posCountPred (r : List Bool) : Bool :=
  let q := pairFst (pairFst r)
  let wb := pairSnd (pairFst r)
  let p := pairSnd r
  isWordPrefix (encodePair p wb) && !(wordDrop (encodePair p wb)).isEmpty &&
    listMem (listTail (wordDrop (encodePair p wb))) q

private lemma isPolyTimeFn_posCountPred :
    IsPolyTimeFn (fun r => [posCountPred r]) := by
  have rq := IsPolyTimeFn.fst.comp IsPolyTimeFn.fst
  have rwb := IsPolyTimeFn.fst.comp IsPolyTimeFn.snd
  have rp := IsPolyTimeFn.snd
  have h := IsPolyTimeFn.boolAnd
    (IsPolyTimeFn.boolAnd (rp.isWordPrefix rwb) (IsPolyTimeFn.boolNot (rp.wordDrop rwb).isEmpty))
    ((rp.wordDrop rwb).listTail.listMem rq)
  convert h using 2
  simp only [posCountPred, Function.comp_def]

noncomputable def negCountWordBits (Q_bits wBits P_bits : List Bool) : List Bool :=
  listCountWithEnv negCountPred (encodePair (encodePair Q_bits wBits) P_bits)

noncomputable def posCountWordBits (Q_bits wBits P_bits : List Bool) : List Bool :=
  listCountWithEnv posCountPred (encodePair (encodePair Q_bits wBits) P_bits)

private lemma isWordPrefix_encodeFinWord {A_size : ℕ} (p w : List (Fin A_size)) :
    isWordPrefix (encodePair (encodeFinWord p) (encodeFinWord w)) = decide (p <+: w) := by
  dsimp [encodeFinWord, encodeNatWord]
  rw [isWordPrefix_encodeList]
  have hinj : Function.Injective (fun a : Fin A_size => natToBits a.val) := by
    intro a b h
    have hv := congrArg bitsToNat h
    simp only [bitsToNat_natToBits] at hv
    exact Fin.ext hv
  simp only [List.map_map]
  rw [decide_eq_decide]
  exact List.prefix_map_iff.trans
    ⟨fun ⟨l, hl, heq⟩ => by rw [List.map_injective_iff.mpr (fun _ _ h => hinj h) heq]; exact hl,
     fun h => ⟨p, h, rfl⟩⟩

private lemma wordDrop_encodeFinWord {A_size : ℕ} {p w : List (Fin A_size)} (h : p <+: w) :
    wordDrop (encodePair (encodeFinWord p) (encodeFinWord w)) = encodeFinWord (w.drop p.length) := by
  dsimp [encodeFinWord, encodeNatWord]
  have hpre : (p.map Fin.val).map natToBits <+: (w.map Fin.val).map natToBits :=
    List.prefix_map_iff.mpr ⟨p.map Fin.val, List.prefix_map_iff.mpr ⟨p, h, rfl⟩, rfl⟩
  rw [wordDrop_encodeList hpre]
  simp [List.length_map, List.map_drop]

private lemma negCountWordBits_eq {A_size : ℕ} (P Q : Finset (List (Fin A_size)))
    (w : List (Fin A_size)) :
    bitsToNat (negCountWordBits (encodeList (Q.toList.map encodeFinWord)) (encodeFinWord w)
      (encodeList (P.toList.map encodeFinWord))) = negCountPQ P Q w := by
  dsimp [negCountWordBits]
  rw [listCountWithEnv_encodeList, bitsToNat_natToBits, List.countP_eq_length_filter]
  have hnodup : P.toList.Nodup := Finset.nodup_toList P
  have hcard : (List.filter (fun x =>
      negCountPred (encodePair (encodePair (encodeList (Q.toList.map encodeFinWord)) (encodeFinWord w)) x))
      (P.toList.map encodeFinWord)).length =
      (P.toList.filter (fun p => decide (p <+: w ∧ w.drop p.length ∈ Q))).length := by
    rw [List.filter_map, List.length_map]
    congr 1
    refine List.filter_congr fun p _ => ?_
    dsimp only [Function.comp_def, negCountPred]
    simp only [pairFst_encodePair, pairSnd_encodePair]
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, decide_eq_true_eq, isWordPrefix_encodeFinWord]
    constructor
    · rintro ⟨hp, hmem⟩
      rw [wordDrop_encodeFinWord hp, listMem_encodeList, decide_eq_true_eq] at hmem
      rcases List.mem_map.mp hmem with ⟨q, hq, hqe⟩
      have hq' := encodeFinWord_inj hqe
      rw [← hq']
      exact ⟨hp, Finset.mem_toList.mp hq⟩
    · rintro ⟨hp, hq⟩
      refine ⟨hp, ?_⟩
      rw [wordDrop_encodeFinWord hp, listMem_encodeList, decide_eq_true_eq]
      exact List.mem_map.mpr ⟨w.drop p.length, Finset.mem_toList.mpr hq, rfl⟩
  rw [hcard, ← List.toFinset_card_of_nodup (hnodup.filter _)]
  congr 1
  ext p
  simp

private lemma posCountWordBits_eq {A_size : ℕ} (P Q : Finset (List (Fin A_size)))
    (w : List (Fin A_size)) :
    bitsToNat (posCountWordBits (encodeList (Q.toList.map encodeFinWord)) (encodeFinWord w)
      (encodeList (P.toList.map encodeFinWord))) = posCountPQ P Q w := by
  dsimp [posCountWordBits]
  rw [listCountWithEnv_encodeList, bitsToNat_natToBits, List.countP_eq_length_filter]
  have hnodup : P.toList.Nodup := Finset.nodup_toList P
  have hcard : (List.filter (fun x =>
      posCountPred (encodePair (encodePair (encodeList (Q.toList.map encodeFinWord)) (encodeFinWord w)) x))
      (P.toList.map encodeFinWord)).length =
      (P.toList.filter (fun p => decide (p <+: w ∧ w.drop p.length ≠ [] ∧ (w.drop p.length).tail ∈ Q))).length := by
    rw [List.filter_map, List.length_map]
    congr 1
    refine List.filter_congr fun p _ => ?_
    dsimp only [Function.comp_def, posCountPred]
    simp only [pairFst_encodePair, pairSnd_encodePair]
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
      decide_eq_true_eq, isWordPrefix_encodeFinWord]
    have hdrop_ne : ∀ u : List (Fin A_size), encodeFinWord u ≠ [] ↔ u ≠ [] := by
      intro u; cases u <;> simp [encodeFinWord, encodeNatWord]
    have htail_eq : ∀ u : List (Fin A_size), listTail (encodeFinWord u) = encodeFinWord u.tail := by
      intro u; cases u with
      | nil => rfl
      | cons a us =>
        simp only [encodeFinWord, encodeNatWord, List.map_cons]
        rw [listTail_encodeList_cons]
        rfl
    constructor
    · rintro ⟨⟨hp, hne⟩, hmem⟩
      rw [wordDrop_encodeFinWord hp] at hne hmem
      have hne' : w.drop p.length ≠ [] := (hdrop_ne _).mp hne
      rw [htail_eq, listMem_encodeList, decide_eq_true_eq] at hmem
      rcases List.mem_map.mp hmem with ⟨q, hq, hqe⟩
      have hq' := encodeFinWord_inj hqe
      rw [← hq']
      exact ⟨hp, hne', Finset.mem_toList.mp hq⟩
    · rintro ⟨hp, hne, hq⟩
      rw [wordDrop_encodeFinWord hp]
      refine ⟨⟨hp, (hdrop_ne _).mpr hne⟩, ?_⟩
      rw [htail_eq, listMem_encodeList, decide_eq_true_eq]
      exact List.mem_map.mpr ⟨(w.drop p.length).tail, Finset.mem_toList.mpr hq, rfl⟩
  rw [hcard, ← List.toFinset_card_of_nodup (hnodup.filter _)]
  congr 1
  ext p
  simp

noncomputable def checkPosFactorWord (env wBits : List Bool) : Bool :=
  let C_bits := pairFst env
  let P_bits := pairFst (pairSnd env)
  let Q_bits := pairSnd (pairSnd env)
  wBits.isEmpty ||
    (posCountWordBits Q_bits wBits P_bits ==
      natAdd (negCountWordBits Q_bits wBits P_bits) (if listMem wBits C_bits then [true] else []))

private lemma isPolyTimeFn_checkPosFactorWord :
    IsPolyTimeFn (fun q => [checkPosFactorWord (pairFst q) (pairSnd q)]) := by
  have hC := IsPolyTimeFn.fst.comp IsPolyTimeFn.fst
  have hP := IsPolyTimeFn.fst.comp IsPolyTimeFn.snd |>.comp IsPolyTimeFn.fst
  have hQ := IsPolyTimeFn.fst.comp IsPolyTimeFn.snd |>.comp IsPolyTimeFn.snd
  have hw := IsPolyTimeFn.snd
  have hNeg := ((hQ.pair hw).pair hP).comp (IsPolyTimeFn.listCountWithEnv isPolyTimeFn_negCountPred)
  have hPos := ((hQ.pair hw).pair hP).comp (IsPolyTimeFn.listCountWithEnv isPolyTimeFn_posCountPred)
  have hMemC := IsPolyTimeFn.ite (hw.listMem hC) (IsPolyTimeFn.const [true]) (IsPolyTimeFn.const [])
  have hRes := IsPolyTimeFn.boolOr hw.isEmpty (hPos.eq (hNeg.natAdd hMemC))
  convert hRes using 2
  simp only [checkPosFactorWord, posCountWordBits, negCountWordBits, natAdd, Function.comp_def]

/-- Verifier for `VarAlphaPosFMCInclusionCap L`. -/
noncomputable def varAlphaPosFMCVerifier (L : ℕ) (z : List Bool) : Bool :=
  let x := pairFst z
  let w := pairSnd z
  isValidVarCodeInst x &&
  if (pairFst x).isEmpty then
    (pairSnd x).isEmpty && w.isEmpty
  else
    let uA := pairFst x
    let aBits := unaryToNat uA
    let D_bits := pairSnd x
    isValidPair w && isValidPair (pairSnd w) &&
    let C_bits := pairFst w
    let P_bits := pairFst (pairSnd w)
    let Q_bits := pairSnd (pairSnd w)
    isValidList C_bits && listNodup C_bits &&
    isValidList P_bits && listNodup P_bits &&
    isValidList Q_bits && listNodup Q_bits &&
    listAllWithEnv (fun q =>
      isValidNatWordUnder (pairFst q) (pairSnd q) &&
      !(pairSnd q).isEmpty &&
      decide (bitsToNat (listLength (pairSnd q)) ≤ L)) (encodePair aBits C_bits) &&
    listAllWithEnv (fun q =>
      isValidNatWordUnder (pairFst q) (pairSnd q) &&
      decide (bitsToNat (listLength (pairSnd q)) ≤ L)) (encodePair aBits P_bits) &&
    listAllWithEnv (fun q =>
      isValidNatWordUnder (pairFst q) (pairSnd q) &&
      decide (bitsToNat (listLength (pairSnd q)) ≤ L)) (encodePair aBits Q_bits) &&
    listMem [] P_bits && listMem [] Q_bits &&
    listSubset D_bits C_bits &&
    let env := encodePair C_bits (encodePair P_bits Q_bits)
    let alphaRange := natRangeUnary uA
    listAllWithEnv (fun q => checkPosFactorWord (pairFst q) (pairSnd q)) (encodePair env C_bits) &&
    listAllWithEnv (fun r1 =>
      listAllWithEnv (fun r2 =>
        checkPosFactorWord (pairFst (pairFst r2)) (listAppend (pairSnd (pairFst r2)) (pairSnd r2)))
        (encodePair r1 (pairSnd (pairSnd (pairFst r1)))))
      (encodePair env P_bits) &&
    listAllWithEnv (fun r1 =>
      listAllWithEnv (fun r2 =>
        listAllWithEnv (fun r3 =>
          let env0 := pairFst (pairFst (pairFst r3))
          let p := pairSnd (pairFst (pairFst r3))
          let a := pairSnd (pairFst r3)
          let q := pairSnd r3
          checkPosFactorWord env0 (listAppend p (listCons a q)))
          (encodePair r2 (pairSnd (pairSnd (pairFst (pairFst r2))))))
        (encodePair (encodePair (pairFst (pairFst r1)) (pairSnd r1)) (pairSnd (pairFst r1))))
      (encodePair (encodePair env alphaRange) P_bits)

theorem varAlphaPosFMCInclusionCap_inNP (L : ℕ) : InNP (VarAlphaPosFMCInclusionCap L) := by
  have hV : IsPolyTimeFn (fun z => [varAlphaPosFMCVerifier L z]) := by
    have hx := IsPolyTimeFn.fst
    have hw := IsPolyTimeFn.snd
    have huA := hx.comp IsPolyTimeFn.fst
    have haBits := huA.unaryToNat
    have hD := hx.comp IsPolyTimeFn.snd
    have hZeroBranch := IsPolyTimeFn.boolAnd hD.isEmpty hw.isEmpty
    have hC := hw.comp IsPolyTimeFn.fst
    have hPQ := hw.comp IsPolyTimeFn.snd
    have hP := hPQ.comp IsPolyTimeFn.fst
    have hQ := hPQ.comp IsPolyTimeFn.snd
    have hLenLe : IsPolyTimeFn (fun q => [decide (bitsToNat (listLength (pairSnd q)) ≤ L)]) := by
      have h := IsPolyTimeFn.snd.listLength.natLe (IsPolyTimeFn.const (natToBits L))
      convert h using 3
      simp [bitsToNat_natToBits]
    have hC_all := (haBits.pair hC).comp (IsPolyTimeFn.listAllWithEnv
      (IsPolyTimeFn.boolAnd
        (IsPolyTimeFn.boolAnd (IsPolyTimeFn.isValidNatWordUnder IsPolyTimeFn.fst IsPolyTimeFn.snd)
          (IsPolyTimeFn.boolNot IsPolyTimeFn.snd.isEmpty))
        hLenLe))
    have hP_all := (haBits.pair hP).comp (IsPolyTimeFn.listAllWithEnv
      (IsPolyTimeFn.boolAnd (IsPolyTimeFn.isValidNatWordUnder IsPolyTimeFn.fst IsPolyTimeFn.snd) hLenLe))
    have hQ_all := (haBits.pair hQ).comp (IsPolyTimeFn.listAllWithEnv
      (IsPolyTimeFn.boolAnd (IsPolyTimeFn.isValidNatWordUnder IsPolyTimeFn.fst IsPolyTimeFn.snd) hLenLe))
    have henv := hC.pair (hP.pair hQ)
    have hCheckC := (henv.pair hC).comp (IsPolyTimeFn.listAllWithEnv isPolyTimeFn_checkPosFactorWord)
    have hCheckPQ : IsPolyTimeFn (fun z =>
        [listAllWithEnv (fun r1 =>
          listAllWithEnv (fun r2 =>
            checkPosFactorWord (pairFst (pairFst r2)) (listAppend (pairSnd (pairFst r2)) (pairSnd r2)))
            (encodePair r1 (pairSnd (pairSnd (pairFst r1)))))
          (encodePair (encodePair (pairFst (pairSnd z))
            (encodePair (pairFst (pairSnd (pairSnd z))) (pairSnd (pairSnd (pairSnd z)))))
            (pairFst (pairSnd (pairSnd z))))]) := by
      refine (henv.pair hP).comp (IsPolyTimeFn.listAllWithEnv ?_)
      have hr2 : IsPolyTimeFn (fun r2 =>
          [checkPosFactorWord (pairFst (pairFst r2)) (listAppend (pairSnd (pairFst r2)) (pairSnd r2))]) := by
        convert (((IsPolyTimeFn.fst.comp IsPolyTimeFn.fst).pair
          ((IsPolyTimeFn.fst.comp IsPolyTimeFn.snd).listAppend IsPolyTimeFn.snd)).comp
          isPolyTimeFn_checkPosFactorWord) using 3
        simp
      exact (IsPolyTimeFn.id.pair (IsPolyTimeFn.fst.comp IsPolyTimeFn.snd |>.comp IsPolyTimeFn.snd)).comp
        (IsPolyTimeFn.listAllWithEnv hr2)
    have hCheckPAQ : IsPolyTimeFn (fun z =>
        [listAllWithEnv (fun r1 =>
          listAllWithEnv (fun r2 =>
            listAllWithEnv (fun r3 =>
              checkPosFactorWord (pairFst (pairFst (pairFst r3)))
                (listAppend (pairSnd (pairFst (pairFst r3))) (listCons (pairSnd (pairFst r3)) (pairSnd r3))))
              (encodePair r2 (pairSnd (pairSnd (pairFst (pairFst r2))))))
            (encodePair (encodePair (pairFst (pairFst r1)) (pairSnd r1)) (pairSnd (pairFst r1))))
          (encodePair (encodePair (encodePair (pairFst (pairSnd z))
            (encodePair (pairFst (pairSnd (pairSnd z))) (pairSnd (pairSnd (pairSnd z)))))
            (natRangeUnary (pairFst (pairFst z)))) (pairFst (pairSnd (pairSnd z))))]) := by
      refine ((henv.pair huA.natRangeUnary).pair hP).comp (IsPolyTimeFn.listAllWithEnv ?_)
      have hr3 : IsPolyTimeFn (fun r3 =>
          [checkPosFactorWord (pairFst (pairFst (pairFst r3)))
            (listAppend (pairSnd (pairFst (pairFst r3))) (listCons (pairSnd (pairFst r3)) (pairSnd r3)))]) := by
        convert ((((IsPolyTimeFn.fst.comp IsPolyTimeFn.fst).comp IsPolyTimeFn.fst).pair
          (((IsPolyTimeFn.fst.comp IsPolyTimeFn.fst).comp IsPolyTimeFn.snd).listAppend
            ((IsPolyTimeFn.fst.comp IsPolyTimeFn.snd).listCons IsPolyTimeFn.snd))).comp
          isPolyTimeFn_checkPosFactorWord) using 3
        simp
      have hr2 : IsPolyTimeFn (fun r2 =>
          [listAllWithEnv (fun r3 =>
            checkPosFactorWord (pairFst (pairFst (pairFst r3)))
              (listAppend (pairSnd (pairFst (pairFst r3))) (listCons (pairSnd (pairFst r3)) (pairSnd r3))))
            (encodePair r2 (pairSnd (pairSnd (pairFst (pairFst r2)))))]) :=
        (IsPolyTimeFn.id.pair
          (((IsPolyTimeFn.fst.comp IsPolyTimeFn.fst).comp IsPolyTimeFn.snd).comp IsPolyTimeFn.snd)).comp
          (IsPolyTimeFn.listAllWithEnv hr3)
      exact (((IsPolyTimeFn.fst.comp IsPolyTimeFn.fst).pair IsPolyTimeFn.snd).pair
        (IsPolyTimeFn.fst.comp IsPolyTimeFn.snd)).comp (IsPolyTimeFn.listAllWithEnv hr2)
    have hPosBranch : IsPolyTimeFn (fun z =>
        [isValidPair (pairSnd z) && isValidPair (pairSnd (pairSnd z)) &&
          isValidList (pairFst (pairSnd z)) && listNodup (pairFst (pairSnd z)) &&
          isValidList (pairFst (pairSnd (pairSnd z))) && listNodup (pairFst (pairSnd (pairSnd z))) &&
          isValidList (pairSnd (pairSnd (pairSnd z))) && listNodup (pairSnd (pairSnd (pairSnd z))) &&
          listAllWithEnv (fun q =>
            isValidNatWordUnder (pairFst q) (pairSnd q) &&
            !(pairSnd q).isEmpty &&
            decide (bitsToNat (listLength (pairSnd q)) ≤ L))
            (encodePair (unaryToNat (pairFst (pairFst z))) (pairFst (pairSnd z))) &&
          listAllWithEnv (fun q =>
            isValidNatWordUnder (pairFst q) (pairSnd q) &&
            decide (bitsToNat (listLength (pairSnd q)) ≤ L))
            (encodePair (unaryToNat (pairFst (pairFst z))) (pairFst (pairSnd (pairSnd z)))) &&
          listAllWithEnv (fun q =>
            isValidNatWordUnder (pairFst q) (pairSnd q) &&
            decide (bitsToNat (listLength (pairSnd q)) ≤ L))
            (encodePair (unaryToNat (pairFst (pairFst z))) (pairSnd (pairSnd (pairSnd z)))) &&
          listMem [] (pairFst (pairSnd (pairSnd z))) &&
          listMem [] (pairSnd (pairSnd (pairSnd z))) &&
          listSubset (pairSnd (pairFst z)) (pairFst (pairSnd z)) &&
          listAllWithEnv (fun q => checkPosFactorWord (pairFst q) (pairSnd q))
            (encodePair (encodePair (pairFst (pairSnd z))
              (encodePair (pairFst (pairSnd (pairSnd z))) (pairSnd (pairSnd (pairSnd z)))))
              (pairFst (pairSnd z))) &&
          listAllWithEnv (fun r1 =>
            listAllWithEnv (fun r2 =>
              checkPosFactorWord (pairFst (pairFst r2)) (listAppend (pairSnd (pairFst r2)) (pairSnd r2)))
              (encodePair r1 (pairSnd (pairSnd (pairFst r1)))))
            (encodePair (encodePair (pairFst (pairSnd z))
              (encodePair (pairFst (pairSnd (pairSnd z))) (pairSnd (pairSnd (pairSnd z)))))
              (pairFst (pairSnd (pairSnd z)))) &&
          listAllWithEnv (fun r1 =>
            listAllWithEnv (fun r2 =>
              listAllWithEnv (fun r3 =>
                checkPosFactorWord (pairFst (pairFst (pairFst r3)))
                  (listAppend (pairSnd (pairFst (pairFst r3))) (listCons (pairSnd (pairFst r3)) (pairSnd r3))))
                (encodePair r2 (pairSnd (pairSnd (pairFst (pairFst r2))))))
              (encodePair (encodePair (pairFst (pairFst r1)) (pairSnd r1)) (pairSnd (pairFst r1))))
            (encodePair (encodePair (encodePair (pairFst (pairSnd z))
              (encodePair (pairFst (pairSnd (pairSnd z))) (pairSnd (pairSnd (pairSnd z)))))
              (natRangeUnary (pairFst (pairFst z)))) (pairFst (pairSnd (pairSnd z))))]) := by
      have h1 := IsPolyTimeFn.boolAnd hw.isValidPair hPQ.isValidPair
      have h2 := IsPolyTimeFn.boolAnd (IsPolyTimeFn.boolAnd h1 hC.isValidList) hC.listNodup
      have h3 := IsPolyTimeFn.boolAnd (IsPolyTimeFn.boolAnd h2 hP.isValidList) hP.listNodup
      have h4 := IsPolyTimeFn.boolAnd (IsPolyTimeFn.boolAnd h3 hQ.isValidList) hQ.listNodup
      have h5 := IsPolyTimeFn.boolAnd (IsPolyTimeFn.boolAnd (IsPolyTimeFn.boolAnd h4 hC_all) hP_all) hQ_all
      have h6 := IsPolyTimeFn.boolAnd (IsPolyTimeFn.boolAnd (IsPolyTimeFn.boolAnd h5
        ((IsPolyTimeFn.const []).listMem hP)) ((IsPolyTimeFn.const []).listMem hQ)) (hD.listSubset hC)
      exact IsPolyTimeFn.boolAnd (IsPolyTimeFn.boolAnd (IsPolyTimeFn.boolAnd h6 hCheckC) hCheckPQ) hCheckPAQ
    have hIte : IsPolyTimeFn (fun z =>
        [if (pairFst (pairFst z)).isEmpty then ((pairSnd (pairFst z)).isEmpty && (pairSnd z).isEmpty)
         else (isValidPair (pairSnd z) && isValidPair (pairSnd (pairSnd z)) &&
          isValidList (pairFst (pairSnd z)) && listNodup (pairFst (pairSnd z)) &&
          isValidList (pairFst (pairSnd (pairSnd z))) && listNodup (pairFst (pairSnd (pairSnd z))) &&
          isValidList (pairSnd (pairSnd (pairSnd z))) && listNodup (pairSnd (pairSnd (pairSnd z))) &&
          listAllWithEnv (fun q =>
            isValidNatWordUnder (pairFst q) (pairSnd q) &&
            !(pairSnd q).isEmpty &&
            decide (bitsToNat (listLength (pairSnd q)) ≤ L))
            (encodePair (unaryToNat (pairFst (pairFst z))) (pairFst (pairSnd z))) &&
          listAllWithEnv (fun q =>
            isValidNatWordUnder (pairFst q) (pairSnd q) &&
            decide (bitsToNat (listLength (pairSnd q)) ≤ L))
            (encodePair (unaryToNat (pairFst (pairFst z))) (pairFst (pairSnd (pairSnd z)))) &&
          listAllWithEnv (fun q =>
            isValidNatWordUnder (pairFst q) (pairSnd q) &&
            decide (bitsToNat (listLength (pairSnd q)) ≤ L))
            (encodePair (unaryToNat (pairFst (pairFst z))) (pairSnd (pairSnd (pairSnd z)))) &&
          listMem [] (pairFst (pairSnd (pairSnd z))) &&
          listMem [] (pairSnd (pairSnd (pairSnd z))) &&
          listSubset (pairSnd (pairFst z)) (pairFst (pairSnd z)) &&
          listAllWithEnv (fun q => checkPosFactorWord (pairFst q) (pairSnd q))
            (encodePair (encodePair (pairFst (pairSnd z))
              (encodePair (pairFst (pairSnd (pairSnd z))) (pairSnd (pairSnd (pairSnd z)))))
              (pairFst (pairSnd z))) &&
          listAllWithEnv (fun r1 =>
            listAllWithEnv (fun r2 =>
              checkPosFactorWord (pairFst (pairFst r2)) (listAppend (pairSnd (pairFst r2)) (pairSnd r2)))
              (encodePair r1 (pairSnd (pairSnd (pairFst r1)))))
            (encodePair (encodePair (pairFst (pairSnd z))
              (encodePair (pairFst (pairSnd (pairSnd z))) (pairSnd (pairSnd (pairSnd z)))))
              (pairFst (pairSnd (pairSnd z)))) &&
          listAllWithEnv (fun r1 =>
            listAllWithEnv (fun r2 =>
              listAllWithEnv (fun r3 =>
                checkPosFactorWord (pairFst (pairFst (pairFst r3)))
                  (listAppend (pairSnd (pairFst (pairFst r3))) (listCons (pairSnd (pairFst r3)) (pairSnd r3))))
                (encodePair r2 (pairSnd (pairSnd (pairFst (pairFst r2))))))
              (encodePair (encodePair (pairFst (pairFst r1)) (pairSnd r1)) (pairSnd (pairFst r1))))
            (encodePair (encodePair (encodePair (pairFst (pairSnd z))
              (encodePair (pairFst (pairSnd (pairSnd z))) (pairSnd (pairSnd (pairSnd z)))))
              (natRangeUnary (pairFst (pairFst z)))) (pairFst (pairSnd (pairSnd z)))))]) := by
      convert IsPolyTimeFn.ite huA.isEmpty hZeroBranch hPosBranch using 2
      rename_i z
      by_cases h : (pairFst (pairFst z)).isEmpty <;> simp [h, Bool.and_assoc]
    have hRes := IsPolyTimeFn.boolAnd (hx.comp isPolyTimeFn_isValidVarCodeInst) hIte
    convert hRes using 2
    simp only [varAlphaPosFMCVerifier, Bool.and_assoc]
  let witPoly : Polynomial ℕ :=
    5 * ((Polynomial.X + 1) ^ L * (2 * (Polynomial.C L * (2 * Polynomial.X + 2)) + 2)) + 10
  refine ⟨fun z => varAlphaPosFMCVerifier L z, witPoly, hV, fun x => ?_⟩
  constructor
  · rintro ⟨A_size, D, hD, rfl, hcomp⟩
    have hx_len_A : A_size ≤ (encodeVarCodeInst A_size D).length := by
      simp only [encodeVarCodeInst, encodePair_length, List.length_replicate]
      omega
    have hA_bits_len : (natToBits A_size).length ≤ A_size :=
      natToBits_length_le A_size A_size Nat.lt_two_pow_self
    cases A_size with
    | zero =>
      have hD0 : D = [] := (hasPosFMCCompletionCap_zero_iff L D hD).mp hcomp
      subst hD0
      refine ⟨[], by simp [witPoly], ?_⟩
      dsimp [varAlphaPosFMCVerifier]
      have hv := (isValidVarCodeInst_iff (encodeVarCodeInst 0 [])).mpr ⟨0, [], by simp, rfl⟩
      simpa [encodeVarCodeInst] using hv
    | succ A' =>
      let A_size := A' + 1
      have : Nonempty (Fin A_size) := ⟨0⟩
      rcases hcomp with ⟨C, hC_fin, hC_max, hDC, hC_len, P, Q, hP_nil, hQ_nil, hfac⟩
      let C_fin : Finset (List (Fin A_size)) := hC_fin.toFinset
      have hC_fin_mem : ∀ w, w ∈ C_fin ↔ w ∈ C := fun w => hC_fin.mem_toFinset
      have hPQ_len := pos_factor_degree_bound hP_nil hQ_nil hfac hC_len
      have hP_len : ∀ p ∈ P, p.length ≤ L := fun p hp => by have := hPQ_len p hp [] hQ_nil; omega
      have hQ_len : ∀ q ∈ Q, q.length ≤ L := fun q hq => by have := hPQ_len [] hP_nil q hq; omega
      have hset_len_bound : ∀ S : Finset (List (Fin A_size)),
          (∀ u ∈ S, u.length ≤ L) →
          (encodeList (S.toList.map encodeFinWord)).length ≤
            ((encodeVarCodeInst A_size D).length + 1) ^ L *
              (2 * (L * (2 * (encodeVarCodeInst A_size D).length + 2)) + 2) := by
        intro S hSL
        let S_bits := S.toList.map encodeFinWord
        have hS_card : S_bits.length ≤ (A_size + 1) ^ L := by
          simpa [S_bits, Finset.length_toList] using finset_card_le_add_one_pow A_size L S hSL
        have hword_len : ∀ b ∈ S_bits, b.length ≤ L * (2 * (natToBits A_size).length + 2) := by
          intro b hb
          rcases List.mem_map.mp hb with ⟨w, hw, rfl⟩
          have hwL : w.length ≤ L := hSL w (Finset.mem_toList.mp hw)
          dsimp [encodeFinWord, encodeNatWord]
          rw [encodeList_length]
          calc
            (List.map (fun x => 2 * x.length + 2) ((w.map Fin.val).map natToBits)).sum
              ≤ w.length * (2 * (natToBits A_size).length + 2) := by
                rw [List.map_map, List.map_map]
                refine list_sum_map_le w _ _ fun a _ => ?_
                have ha_lt : a.val < 2 ^ (natToBits A_size).length :=
                  lt_of_lt_of_le a.isLt (by
                    have hlt := bitsToNat_lt_two_pow (natToBits A_size)
                    rw [bitsToNat_natToBits] at hlt
                    exact hlt.le)
                have hlen_a : (natToBits a.val).length ≤ (natToBits A_size).length :=
                  natToBits_length_le (natToBits A_size).length a.val ha_lt
                dsimp only [Function.comp_def]
                omega
            _ ≤ L * (2 * (natToBits A_size).length + 2) :=
                Nat.mul_le_mul_right _ hwL
        rw [encodeList_length]
        have hsum_le : (S_bits.map (fun b => 2 * b.length + 2)).sum ≤
            S_bits.length * (2 * (L * (2 * (natToBits A_size).length + 2)) + 2) :=
          list_sum_map_le S_bits _ _ fun b hb => by have := hword_len b hb; omega
        have hx_len_A' : A_size ≤ (encodeVarCodeInst A_size D).length := hx_len_A
        have hpow_le : (A_size + 1) ^ L ≤ ((encodeVarCodeInst A_size D).length + 1) ^ L :=
          Nat.pow_le_pow_left (by omega) L
        have hA_le_x : (natToBits A_size).length ≤ (encodeVarCodeInst A_size D).length :=
          le_trans hA_bits_len hx_len_A
        have hL_le : L * (2 * (natToBits A_size).length + 2) ≤
            L * (2 * (encodeVarCodeInst A_size D).length + 2) :=
          Nat.mul_le_mul_left L (by omega)
        exact le_trans hsum_le (Nat.mul_le_mul (le_trans hS_card hpow_le) (by omega))
      let C_bits := C_fin.toList.map encodeFinWord
      let P_bits := P.toList.map encodeFinWord
      let Q_bits := Q.toList.map encodeFinWord
      let w := encodePair (encodeList C_bits) (encodePair (encodeList P_bits) (encodeList Q_bits))
      have hw_bound : w.length ≤ witPoly.eval (encodeVarCodeInst A_size D).length := by
        have hC_b := hset_len_bound C_fin (fun u hu => hC_len u ((hC_fin_mem u).mp hu))
        have hP_b := hset_len_bound P hP_len
        have hQ_b := hset_len_bound Q hQ_len
        have hw_len : w.length = 2 * (encodeList C_bits).length + 1 +
            (2 * (encodeList P_bits).length + 1 + (encodeList Q_bits).length) := by
          dsimp [w]
          rw [encodePair_length, encodePair_length]
        have hB_eq : witPoly.eval (encodeVarCodeInst A_size D).length =
            5 * (((encodeVarCodeInst A_size D).length + 1) ^ L *
              (2 * (L * (2 * (encodeVarCodeInst A_size D).length + 2)) + 2)) + 10 := by
          dsimp [witPoly]
          simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
            Polynomial.eval_X, Polynomial.eval_one]
        dsimp [A_size, C_bits, P_bits, Q_bits] at hC_b hP_b hQ_b hw_len hB_eq ⊢
        omega
      refine ⟨w, hw_bound, ?_⟩
      have hcheck_fn : ∀ u : List (Fin A_size),
          checkPosFactorWord (encodePair (encodeList C_bits) (encodePair (encodeList P_bits) (encodeList Q_bits)))
            (encodeFinWord u) = true := by
        classical
        intro u
        dsimp [checkPosFactorWord]
        simp only [pairFst_encodePair, pairSnd_encodePair, Bool.or_eq_true]
        by_cases hu : u = []
        · left; subst hu; simp [encodeFinWord, encodeNatWord]
        · right
          rw [beq_iff_eq]
          have hcoeff := congrArg (fun f : FPS (Fin A_size) ℤ => f.coeff u) hfac
          rw [sub_coeff, one_coeff, posFactor_coeff_eq, FPS.char_coeff] at hcoeff
          simp only [hu, ↓reduceIte, sub_zero] at hcoeff
          have hmemC : listMem (encodeFinWord u) (encodeList C_bits) = decide (u ∈ C) := by
            rw [listMem_encodeList]
            simp only [C_bits, List.mem_map, Finset.mem_toList, hC_fin_mem]
            rw [decide_eq_decide]
            exact ⟨by rintro ⟨v, hv, hve⟩; rwa [← encodeFinWord_inj hve], fun huC => ⟨u, huC, rfl⟩⟩
          rw [hmemC]
          have hpos_val := posCountWordBits_eq P Q u
          have hneg_val := negCountWordBits_eq P Q u
          have hpos_nat : posCountWordBits (encodeList Q_bits) (encodeFinWord u) (encodeList P_bits) =
              natToBits (posCountPQ P Q u) := by
            rw [← hpos_val]
            unfold posCountWordBits
            rw [listCountWithEnv_encodeList, bitsToNat_natToBits]
          rw [hpos_nat]
          rw [hneg_val]
          congr 1
          by_cases huC : u ∈ C
          · simp only [huC, ↓reduceIte, decide_true] at hcoeff ⊢
            have : bitsToNat [true] = 1 := by simp [bitsToNat]
            omega
          · simp only [huC, ↓reduceIte, decide_false, Bool.false_eq_true] at hcoeff ⊢
            have hb0 : bitsToNat ([] : List Bool) = 0 := rfl
            rw [hb0]
            omega
      simp only [varAlphaPosFMCVerifier, pairFst_encodePair, pairSnd_encodePair]
      have hv := (isValidVarCodeInst_iff (encodeVarCodeInst A_size D)).mpr ⟨A_size, D, hD, rfl⟩
      rw [hv]
      simp only [pairFst_encodePair, pairSnd_encodePair, Bool.true_and, encodeVarCodeInst,
        List.isEmpty_replicate, Nat.add_eq_zero_iff, one_ne_zero, and_false, decide_false,
        Bool.false_eq_true, ↓reduceIte, unaryToNat_replicate, w]
      simp only [Bool.and_eq_true, and_assoc]
      refine ⟨(isValidPair_iff_exists _).mpr ⟨_, _, rfl⟩,
        (isValidPair_iff_exists _).mpr ⟨_, _, rfl⟩,
        (isValidList_iff_exists _).mpr ⟨_, rfl⟩,
        by simpa [listNodup_encodeList] using (Finset.nodup_toList C_fin).map encodeFinWord_inj,
        (isValidList_iff_exists _).mpr ⟨_, rfl⟩,
        by simpa [listNodup_encodeList] using (Finset.nodup_toList P).map encodeFinWord_inj,
        (isValidList_iff_exists _).mpr ⟨_, rfl⟩,
        by simpa [listNodup_encodeList] using (Finset.nodup_toList Q).map encodeFinWord_inj,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [listAllWithEnv_encodeList, List.all_eq_true, Bool.and_eq_true,
          Bool.not_eq_true', List.isEmpty_eq_false_iff, decide_eq_true_eq,
          pairFst_encodePair, pairSnd_encodePair, C_bits, List.mem_map, Finset.mem_toList, hC_fin_mem]
        rintro _ ⟨u, huC, rfl⟩
        refine ⟨⟨(isValidNatWordUnder_iff A_size _).mpr ⟨u.map Fin.val, fun a ha => by
          rcases List.mem_map.mp ha with ⟨i, _, rfl⟩; exact i.isLt, rfl⟩, ?_⟩, ?_⟩
        · have hu_ne : u ≠ [] := fun h0 => hC_max.isCode.ne_nil (h0 ▸ huC) rfl
          cases u with
          | nil => exact absurd rfl hu_ne
          | cons a us => simp [encodeFinWord, encodeNatWord]
        · simpa [encodeFinWord, encodeNatWord, listLength_encodeList, List.length_map,
            bitsToNat_natToBits] using hC_len u huC
      · simp only [listAllWithEnv_encodeList, List.all_eq_true, Bool.and_eq_true,
          decide_eq_true_eq, pairFst_encodePair, pairSnd_encodePair, P_bits, List.mem_map, Finset.mem_toList]
        rintro _ ⟨p, hp, rfl⟩
        refine ⟨(isValidNatWordUnder_iff A_size _).mpr ⟨p.map Fin.val, fun a ha => by
          rcases List.mem_map.mp ha with ⟨i, _, rfl⟩; exact i.isLt, rfl⟩, ?_⟩
        simpa [encodeFinWord, encodeNatWord, listLength_encodeList, List.length_map,
          bitsToNat_natToBits] using hP_len p hp
      · simp only [listAllWithEnv_encodeList, List.all_eq_true, Bool.and_eq_true,
          decide_eq_true_eq, pairFst_encodePair, pairSnd_encodePair, Q_bits, List.mem_map, Finset.mem_toList]
        rintro _ ⟨q, hq, rfl⟩
        refine ⟨(isValidNatWordUnder_iff A_size _).mpr ⟨q.map Fin.val, fun a ha => by
          rcases List.mem_map.mp ha with ⟨i, _, rfl⟩; exact i.isLt, rfl⟩, ?_⟩
        simpa [encodeFinWord, encodeNatWord, listLength_encodeList, List.length_map,
          bitsToNat_natToBits] using hQ_len q hq
      · simp only [listMem_encodeList, decide_eq_true_eq, P_bits, List.mem_map, Finset.mem_toList]
        exact ⟨[], hP_nil, rfl⟩
      · simp only [listMem_encodeList, decide_eq_true_eq, Q_bits, List.mem_map, Finset.mem_toList]
        exact ⟨[], hQ_nil, rfl⟩
      · simp only [listSubset_encodeList, decide_eq_true_eq, List.subset_def, C_bits, List.mem_map,
          Finset.mem_toList, hC_fin_mem]
        rintro _ ⟨u, huD, rfl⟩
        let uFin : List (Fin A_size) := u.pmap (fun a ha => ⟨a, ha⟩) (hD u huD)
        have huFin_map : uFin.map Fin.val = u := pmap_fin_val_eq u (hD u huD)
        refine ⟨uFin, hDC ?_, by simp [encodeFinWord, encodeNatWord, huFin_map]⟩
        change uFin.map Fin.val ∈ D
        rw [huFin_map]
        exact huD
      · simp only [listAllWithEnv_encodeList, List.all_eq_true, pairFst_encodePair,
          pairSnd_encodePair, C_bits, List.mem_map]
        rintro _ ⟨u, _, rfl⟩
        exact hcheck_fn u
      · simp only [listAllWithEnv_encodeList, List.all_eq_true, pairFst_encodePair,
          pairSnd_encodePair, P_bits, Q_bits, List.mem_map]
        rintro _ ⟨p, _, rfl⟩ _ ⟨q, _, rfl⟩
        rw [show listAppend (encodeFinWord p) (encodeFinWord q) = encodeFinWord (p ++ q) from by
          dsimp [encodeFinWord, encodeNatWord]; rw [listAppend_encodeList]; simp]
        exact hcheck_fn (p ++ q)
      · simp +zeta only [natRangeUnary_replicate, listAllWithEnv_encodeList, List.all_eq_true,
          pairFst_encodePair, pairSnd_encodePair]
        intro x1 hx1 x2 hx2 x3 hx3
        rcases List.mem_map.mp (show x1 ∈ P.toList.map encodeFinWord from hx1) with ⟨p, _, rfl⟩
        rcases List.mem_map.mp hx2 with ⟨a, ha, rfl⟩
        have ha' : a < A_size := List.mem_range.mp ha
        rcases List.mem_map.mp (show x3 ∈ Q.toList.map encodeFinWord from hx3) with ⟨q, _, rfl⟩
        let u : List (Fin A_size) := p ++ [⟨a, ha'⟩] ++ q
        have hcat : listAppend (encodeFinWord p) (listCons (natToBits a) (encodeFinWord q)) =
            encodeFinWord u := by
          rw [show listCons (natToBits a) (encodeFinWord q) = encodeFinWord (⟨a, ha'⟩ :: q) from rfl]
          dsimp [u, encodeFinWord, encodeNatWord]
          rw [listAppend_encodeList]
          simp [List.append_assoc]
          rfl
        rw [hcat]
        convert hcheck_fn u using 2
  · rintro ⟨w, _, hw⟩
    dsimp [varAlphaPosFMCVerifier] at hw
    simp only [pairFst_encodePair, pairSnd_encodePair, Bool.and_eq_true] at hw
    rcases hw with ⟨hvx, hrest⟩
    rcases (isValidVarCodeInst_iff x).mp hvx with ⟨A_size, D, hD, rfl⟩
    refine ⟨A_size, D, hD, rfl, ?_⟩
    cases A_size with
    | zero =>
      simp only [encodeVarCodeInst, pairFst_encodePair, pairSnd_encodePair,
        List.replicate_zero, List.isEmpty_nil, ↓reduceIte, Bool.and_eq_true,
        List.isEmpty_iff] at hrest
      have hD0 : D = [] := by
        cases D with | nil => rfl | cons u us => simp at hrest
      subst hD0
      exact (hasPosFMCCompletionCap_zero_iff L [] hD).mpr rfl
    | succ A' =>
      let A_size := A' + 1
      simp only [encodeVarCodeInst, pairFst_encodePair, pairSnd_encodePair,
        List.isEmpty_replicate, Nat.add_eq_zero_iff, one_ne_zero, and_false, decide_false,
        Bool.false_eq_true, ↓reduceIte, unaryToNat_replicate, Bool.and_eq_true, and_assoc] at hrest
      rcases hrest with ⟨hvw, hvpq, hvC, hndC, hvP, hndP, hvQ, hndQ,
        hallC, hallP, hallQ, hmemP, hmemQ, hsub, hchkC, hchkPQ, hchkPAQ⟩
      rcases (isValidPair_iff_exists w).mp hvw with ⟨wC, wPQ, rfl⟩
      rcases (isValidPair_iff_exists wPQ).mp (by simpa using hvpq) with ⟨wP, wQ, rfl⟩
      simp only [pairFst_encodePair, pairSnd_encodePair] at hvC hndC hvP hndP hvQ hndQ hallC hallP hallQ hmemP hmemQ hsub hchkC hchkPQ hchkPAQ
      rcases (isValidList_iff_exists wC).mp hvC with ⟨C_bits, rfl⟩
      rcases (isValidList_iff_exists wP).mp hvP with ⟨P_bits, rfl⟩
      rcases (isValidList_iff_exists wQ).mp hvQ with ⟨Q_bits, rfl⟩
      have liftSet : ∀ (L_bits : List (List Bool)) (hall : ∀ b ∈ L_bits, ∃ w : List ℕ, (∀ a ∈ w, a < A_size) ∧ b = encodeNatWord w),
          ∃ S : Finset (List (Fin A_size)), (∀ u, u ∈ S ↔ encodeFinWord u ∈ L_bits) ∧
            (∀ b ∈ L_bits, ∃ u ∈ S, encodeFinWord u = b) := by
        intro L_bits hall
        let S_set : Set (List (Fin A_size)) := {u | encodeFinWord u ∈ L_bits}
        have hfin : S_set.Finite := by
          refine Set.Finite.of_finite_image (f := encodeFinWord) ?_ encodeFinWord_inj.injOn
          refine (List.finite_toSet L_bits).subset ?_
          rintro _ ⟨u, hu, rfl⟩; exact hu
        refine ⟨hfin.toFinset, fun u => hfin.mem_toFinset, fun b hb => ?_⟩
        obtain ⟨u, hu, rfl⟩ := hall b hb
        let uFin : List (Fin A_size) := u.pmap (fun a ha => ⟨a, ha⟩) hu
        have hu_map : uFin.map Fin.val = u := pmap_fin_val_eq u hu
        refine ⟨uFin, hfin.mem_toFinset.mpr ?_, ?_⟩
        · dsimp [S_set]; rw [encodeFinWord, encodeNatWord, hu_map]; exact hb
        · simp [encodeFinWord, hu_map]
      simp only [listAllWithEnv_encodeList, List.all_eq_true, Bool.and_eq_true, Bool.not_eq_true',
        List.isEmpty_eq_false_iff, decide_eq_true_eq, pairFst_encodePair, pairSnd_encodePair] at hallC hallP hallQ
      obtain ⟨C_fin, hC_mem, hC_bij⟩ := liftSet C_bits (fun b hb => (isValidNatWordUnder_iff A_size b).mp (hallC b hb).1.1)
      obtain ⟨P_fin, hP_mem, hP_bij⟩ := liftSet P_bits (fun b hb => (isValidNatWordUnder_iff A_size b).mp (hallP b hb).1)
      obtain ⟨Q_fin, hQ_mem, hQ_bij⟩ := liftSet Q_bits (fun b hb => (isValidNatWordUnder_iff A_size b).mp (hallQ b hb).1)
      have hC_nd : C_bits.Nodup := by simpa [listNodup_encodeList] using hndC
      have hP_nd : P_bits.Nodup := by simpa [listNodup_encodeList] using hndP
      have hQ_nd : Q_bits.Nodup := by simpa [listNodup_encodeList] using hndQ
      have hP_nil : [] ∈ P_fin := (hP_mem []).mpr (by simpa [encodeFinWord, encodeNatWord, listMem_encodeList] using hmemP)
      have hQ_nil : [] ∈ Q_fin := (hQ_mem []).mpr (by simpa [encodeFinWord, encodeNatWord, listMem_encodeList] using hmemQ)
      have hC_nil : [] ∉ (C_fin : Set (List (Fin A_size))) := by
        intro h0
        have hb0 : encodeFinWord ([] : List (Fin A_size)) ∈ C_bits := (hC_mem []).mp h0
        have hne := (hallC _ hb0).1.2
        simp [encodeFinWord, encodeNatWord] at hne
      have hC_len : ∀ u ∈ (C_fin : Set (List (Fin A_size))), u.length ≤ L := by
        intro u hu
        have hb := (hC_mem u).mp hu
        simpa [encodeFinWord, encodeNatWord, listLength_encodeList, List.length_map,
          bitsToNat_natToBits] using (hallC _ hb).2
      have hDC : natWordListToFinSet A_size D ⊆ (C_fin : Set (List (Fin A_size))) := by
        intro u huD
        simp only [natWordListToFinSet, Set.mem_ofPred_eq] at huD
        simp only [listSubset_encodeList, decide_eq_true_eq] at hsub
        exact (hC_mem u).mpr (hsub (List.mem_map.mpr ⟨u.map Fin.val, huD, rfl⟩))
      have count_eq_toList : ∀ (S : Finset (List (Fin A_size))) (S_bits : List (List Bool)),
          S_bits.Nodup → (∀ u, u ∈ S ↔ encodeFinWord u ∈ S_bits) →
          (∀ b ∈ S_bits, ∃ u ∈ S, encodeFinWord u = b) →
          ∀ (p : List Bool → Bool),
            (List.filter p S_bits).length = (List.filter p (S.toList.map encodeFinWord)).length := by
        intro S S_bits hS_nd hS_mem hS_bij p
        rw [← List.toFinset_card_of_nodup (hS_nd.filter p),
            ← List.toFinset_card_of_nodup (((Finset.nodup_toList S).map encodeFinWord_inj).filter p)]
        congr 1
        ext b
        simp only [List.mem_toFinset, List.mem_filter, List.mem_map, Finset.mem_toList]
        constructor
        · rintro ⟨hb, hp⟩
          obtain ⟨u, hu, rfl⟩ := hS_bij b hb
          exact ⟨⟨u, hu, rfl⟩, hp⟩
        · rintro ⟨⟨u, hu, rfl⟩, hp⟩
          exact ⟨(hS_mem u).mp hu, hp⟩
      have hchk_sound : ∀ u : List (Fin A_size), u ≠ [] →
          checkPosFactorWord (encodePair (encodeList C_bits) (encodePair (encodeList P_bits) (encodeList Q_bits)))
            (encodeFinWord u) = true →
          ((FPS.char (C_fin : Set (List (Fin A_size))) : FPS (Fin A_size) ℤ) - 1).coeff u =
            ((FPS.char (P_fin : Set (List (Fin A_size))) : FPS (Fin A_size) ℤ) *
              (FPS.alpha (Fin A_size) - 1) * FPS.char (Q_fin : Set (List (Fin A_size)))).coeff u := by
        intro u hu_ne hchk
        dsimp [checkPosFactorWord] at hchk
        simp only [pairFst_encodePair, pairSnd_encodePair, Bool.or_eq_true, beq_iff_eq] at hchk
        rcases hchk with hemp | heq
        · cases u with
          | nil => exact absurd rfl hu_ne
          | cons a us => simp [encodeFinWord, encodeNatWord] at hemp
        · have hval := congrArg bitsToNat heq
          simp only [bitsToNat_natToBits] at hval
          have hpos_b : bitsToNat (posCountWordBits (encodeList Q_bits) (encodeFinWord u) (encodeList P_bits)) =
              posCountPQ P_fin Q_fin u := by
            unfold posCountWordBits
            rw [listCountWithEnv_encodeList, bitsToNat_natToBits, List.countP_eq_length_filter]
            have hQ_mem_eq : ∀ x, listMem x (encodeList Q_bits) =
                listMem x (encodeList (Q_fin.toList.map encodeFinWord)) := by
              intro x
              rw [listMem_encodeList, listMem_encodeList, decide_eq_decide]
              simp only [List.mem_map, Finset.mem_toList, hQ_mem]
              exact ⟨fun hx => by obtain ⟨q, hq, rfl⟩ := hQ_bij x hx; exact ⟨q, (hQ_mem q).mp hq, rfl⟩,
                by rintro ⟨q, hq, rfl⟩; exact hq⟩
            have hp_congr : ∀ x,
                posCountPred (encodePair (encodePair (encodeList Q_bits) (encodeFinWord u)) x) =
                posCountPred (encodePair (encodePair (encodeList (Q_fin.toList.map encodeFinWord)) (encodeFinWord u)) x) := by
              intro x; unfold posCountPred; simp only [pairFst_encodePair, pairSnd_encodePair]; rw [hQ_mem_eq]
            rw [List.filter_congr fun x _ => hp_congr x, count_eq_toList P_fin P_bits hP_nd hP_mem hP_bij,
              ← List.countP_eq_length_filter]
            have h_eq := posCountWordBits_eq P_fin Q_fin u
            unfold posCountWordBits at h_eq
            rw [listCountWithEnv_encodeList, bitsToNat_natToBits] at h_eq
            exact h_eq
          have hneg_b : bitsToNat (negCountWordBits (encodeList Q_bits) (encodeFinWord u) (encodeList P_bits)) =
              negCountPQ P_fin Q_fin u := by
            unfold negCountWordBits
            rw [listCountWithEnv_encodeList, bitsToNat_natToBits, List.countP_eq_length_filter]
            have hQ_mem_eq : ∀ x, listMem x (encodeList Q_bits) =
                listMem x (encodeList (Q_fin.toList.map encodeFinWord)) := by
              intro x
              rw [listMem_encodeList, listMem_encodeList, decide_eq_decide]
              simp only [List.mem_map, Finset.mem_toList, hQ_mem]
              exact ⟨fun hx => by obtain ⟨q, hq, rfl⟩ := hQ_bij x hx; exact ⟨q, (hQ_mem q).mp hq, rfl⟩,
                by rintro ⟨q, hq, rfl⟩; exact hq⟩
            have hp_congr : ∀ x,
                negCountPred (encodePair (encodePair (encodeList Q_bits) (encodeFinWord u)) x) =
                negCountPred (encodePair (encodePair (encodeList (Q_fin.toList.map encodeFinWord)) (encodeFinWord u)) x) := by
              intro x; unfold negCountPred; simp only [pairFst_encodePair, pairSnd_encodePair]; rw [hQ_mem_eq]
            rw [List.filter_congr fun x _ => hp_congr x, count_eq_toList P_fin P_bits hP_nd hP_mem hP_bij,
              ← List.countP_eq_length_filter]
            have h_eq := negCountWordBits_eq P_fin Q_fin u
            unfold negCountWordBits at h_eq
            rw [listCountWithEnv_encodeList, bitsToNat_natToBits] at h_eq
            exact h_eq
          have hmemC_eq : listMem (encodeFinWord u) (encodeList C_bits) = decide (u ∈ C_fin) := by
            rw [listMem_encodeList]
            exact decide_eq_decide.mpr (hC_mem u).symm
          rw [hpos_b, hneg_b, hmemC_eq] at hval
          rw [sub_coeff, one_coeff, FPS.char_coeff, posFactor_coeff_eq]
          simp only [hu_ne, ↓reduceIte, sub_zero, Finset.mem_coe]
          by_cases huC : u ∈ C_fin
          · simp only [huC, ↓reduceIte, decide_true] at hval ⊢
            have : bitsToNat [true] = 1 := by simp [bitsToNat]
            omega
          · simp only [huC, ↓reduceIte, decide_false, Bool.false_eq_true] at hval ⊢
            have hb0 : bitsToNat ([] : List Bool) = 0 := rfl
            rw [hb0] at hval
            omega
      have hfac : (FPS.char (C_fin : Set (List (Fin A_size))) : FPS (Fin A_size) ℤ) - 1 =
          (FPS.char (P_fin : Set (List (Fin A_size))) : FPS (Fin A_size) ℤ) *
            (FPS.alpha (Fin A_size) - 1) * FPS.char (Q_fin : Set (List (Fin A_size))) := by
        ext u
        by_cases hu_nil : u = []
        · subst hu_nil
          rw [sub_coeff, one_coeff, FPS.char_coeff, posFactor_coeff_eq]
          have hC0' : ([] : List (Fin A_size)) ∉ (C_fin : Set (List (Fin A_size))) := hC_nil
          simp only [Finset.mem_coe] at hC0'
          have hpos0 : posCountPQ P_fin Q_fin [] = 0 := by
            simp [posCountPQ]
          have hneg1 : negCountPQ P_fin Q_fin [] = 1 := by
            rw [negCountPQ, Finset.card_eq_one]
            refine ⟨[], Finset.eq_singleton_iff_unique_mem.mpr ⟨by simp [hP_nil, hQ_nil], ?_⟩⟩
            intro p hp
            simp only [Finset.mem_filter] at hp
            exact List.prefix_nil.mp hp.2.1
          simp [hC0', hpos0, hneg1]
        · by_cases huC : u ∈ C_fin
          · apply hchk_sound u hu_nil
            simp only [listAllWithEnv_encodeList, List.all_eq_true, pairFst_encodePair,
              pairSnd_encodePair] at hchkC
            exact hchkC _ ((hC_mem u).mp huC)
          · by_cases huPQ : ∃ p ∈ P_fin, ∃ q ∈ Q_fin, u = p ++ q
            · rcases huPQ with ⟨p, hp, q, hq, rfl⟩
              apply hchk_sound (p ++ q) hu_nil
              simp only [listAllWithEnv_encodeList, List.all_eq_true, pairFst_encodePair,
                pairSnd_encodePair] at hchkPQ
              have hcat : encodeFinWord (p ++ q) = listAppend (encodeFinWord p) (encodeFinWord q) := by
                dsimp [encodeFinWord, encodeNatWord]; rw [listAppend_encodeList]; simp
              rw [hcat]
              exact hchkPQ _ ((hP_mem p).mp hp) _ ((hQ_mem q).mp hq)
            · by_cases huPAQ : ∃ p ∈ P_fin, ∃ a : Fin A_size, ∃ q ∈ Q_fin, u = p ++ [a] ++ q
              · rcases huPAQ with ⟨p, hp, a, q, hq, rfl⟩
                apply hchk_sound (p ++ [a] ++ q) hu_nil
                simp only [natRangeUnary_replicate, listAllWithEnv_encodeList, List.all_eq_true,
                  pairFst_encodePair, pairSnd_encodePair, List.mem_map, List.mem_range] at hchkPAQ
                have hcat : encodeFinWord (p ++ [a] ++ q) =
                    listAppend (encodeFinWord p) (listCons (natToBits a.val) (encodeFinWord q)) := by
                  rw [show listCons (natToBits a.val) (encodeFinWord q) = encodeFinWord (a :: q) from rfl]
                  dsimp [encodeFinWord, encodeNatWord]
                  rw [listAppend_encodeList]
                  simp [List.append_assoc]
                rw [hcat]
                exact hchkPAQ _ ((hP_mem p).mp hp) _ ⟨a.val, a.isLt, rfl⟩ _ ((hQ_mem q).mp hq)
              · rw [sub_coeff, one_coeff, FPS.char_coeff, posFactor_coeff_eq]
                have take_eq_of_prefix : ∀ {x y : List (Fin A_size)}, x <+: y → y.take x.length = x := by
                  rintro x y ⟨t, rfl⟩; simp
                have hpos0 : posCountPQ P_fin Q_fin u = 0 := by
                  rw [posCountPQ, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
                  intro p hp hcond
                  apply huPAQ
                  cases hdrop : u.drop p.length with
                  | nil => exact absurd hdrop hcond.2.1
                  | cons a q =>
                    refine ⟨p, hp, a, q, by simpa [hdrop] using hcond.2.2, ?_⟩
                    have hpre := take_eq_of_prefix hcond.1
                    have hrec : u.take p.length ++ u.drop p.length = u := List.take_append_drop p.length u
                    rw [hpre, hdrop] at hrec
                    simpa [List.append_assoc] using hrec.symm
                have hneg0 : negCountPQ P_fin Q_fin u = 0 := by
                  rw [negCountPQ, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
                  intro p hp hcond
                  apply huPQ
                  refine ⟨p, hp, u.drop p.length, hcond.2, ?_⟩
                  have hpre := take_eq_of_prefix hcond.1
                  have hrec : u.take p.length ++ u.drop p.length = u := List.take_append_drop p.length u
                  rw [hpre] at hrec
                  exact hrec.symm
                simp [hu_nil, huC, hpos0, hneg0]
      have hws : BoundedCodeFactors.wsSub (BoundedCodeFactors.wsChar (C_fin : Set (List (Fin A_size))))
            BoundedCodeFactors.wsOne =
          BoundedCodeFactors.wsMul (FPS.char (P_fin : Set (List (Fin A_size))) : FPS (Fin A_size) ℤ).coeff
            (BoundedCodeFactors.wsMul
              (BoundedCodeFactors.wsSub (BoundedCodeFactors.wsAlpha (Fin A_size)) BoundedCodeFactors.wsOne)
              (FPS.char (Q_fin : Set (List (Fin A_size))) : FPS (Fin A_size) ℤ).coeff) := by
        funext u
        have hc := congrArg (fun f : FPS (Fin A_size) ℤ => f.coeff u) hfac
        rw [mul_assoc] at hc
        exact hc
      have hP_fin_supp : (BoundedCodeFactors.wsSupport
          (FPS.char (P_fin : Set (List (Fin A_size))) : FPS (Fin A_size) ℤ).coeff).Finite := by
        change (BoundedCodeFactors.wsSupport (BoundedCodeFactors.wsChar (P_fin : Set (List (Fin A_size))))).Finite
        rw [BoundedCodeFactors.wsSupport_wsChar]
        exact P_fin.finite_toSet
      have hQ_fin_supp : (BoundedCodeFactors.wsSupport
          (FPS.char (Q_fin : Set (List (Fin A_size))) : FPS (Fin A_size) ℤ).coeff).Finite := by
        change (BoundedCodeFactors.wsSupport (BoundedCodeFactors.wsChar (Q_fin : Set (List (Fin A_size))))).Finite
        rw [BoundedCodeFactors.wsSupport_wsChar]
        exact Q_fin.finite_toSet
      obtain ⟨hC_fin, hC_max, _⟩ :=
        ReutenauerFactorization.reutenauer_converse_char hC_nil hP_fin_supp hQ_fin_supp hws
      exact ⟨(C_fin : Set (List (Fin A_size))), hC_fin, hC_max, hDC, hC_len, P_fin, Q_fin,
        hP_nil, hQ_nil, hfac⟩

/-! ### Binary Logarithmic-Cap Languages and `InNP` Proofs -/

open BinaryNonfreeFactorization

/-- Encode `AB` into `Bool` (`a ↦ false`, `b ↦ true`). -/
def abToBool : AB → Bool
  | .a => false
  | .b => true

/-- Decode `Bool` into `AB` (`false ↦ a`, `true ↦ b`). -/
def boolToAB : Bool → AB
  | false => .a
  | true => .b

/-- Encode `AB` into `Fin 2` (`a ↦ 0`, `b ↦ 1`). -/
def abToFin2 : AB → Fin 2
  | .a => 0
  | .b => 1

/-- Decode `Fin 2` into `AB` (`0 ↦ a`, `1 ↦ b`). -/
def fin2ToAB : Fin 2 → AB
  | 0 => .a
  | 1 => .b

@[simp] theorem boolToAB_abToBool (x : AB) : boolToAB (abToBool x) = x := by cases x <;> rfl
@[simp] theorem abToBool_boolToAB (b : Bool) : abToBool (boolToAB b) = b := by cases b <;> rfl
@[simp] theorem fin2ToAB_abToFin2 (x : AB) : fin2ToAB (abToFin2 x) = x := by cases x <;> rfl
@[simp] theorem abToFin2_fin2ToAB (i : Fin 2) : abToFin2 (fin2ToAB i) = i := by fin_cases i <;> rfl

theorem abToBool_inj : Function.Injective abToBool := fun x y h => by
  have := congrArg boolToAB h; simpa using this

theorem abToFin2_inj : Function.Injective abToFin2 := fun x y h => by
  have := congrArg fin2ToAB h; simpa using this

/-- Binary word over `Bool` mapped to `Fin 2`. -/
def boolToFin2 (b : Bool) : Fin 2 := abToFin2 (boolToAB b)

/-- Inverse `Fin 2 → Bool`. -/
def fin2ToBool (i : Fin 2) : Bool := abToBool (fin2ToAB i)

@[simp] theorem fin2ToBool_boolToFin2 (b : Bool) : fin2ToBool (boolToFin2 b) = b := by cases b <;> rfl
@[simp] theorem boolToFin2_fin2ToBool (i : Fin 2) : boolToFin2 (fin2ToBool i) = i := by fin_cases i <;> rfl

theorem boolToFin2_inj : Function.Injective boolToFin2 := fun x y h => by
  have := congrArg fin2ToBool h; simpa using this

theorem fin2ToBool_inj : Function.Injective fin2ToBool := fun x y h => by
  have := congrArg boolToFin2 h; simpa using this

/-- Explicit binary word encoding (`List AB → List Bool`). -/
def encodeBinWord (w : List AB) : List Bool := w.map abToBool

/-- Explicit binary dictionary encoding (`List (List AB) → List Bool`). -/
noncomputable def encodeBinDict (D : List (List AB)) : List Bool :=
  encodeList (D.map encodeBinWord)

theorem encodeBinWord_inj : Function.Injective encodeBinWord :=
  List.map_injective_iff.mpr abToBool_inj

theorem encodeBinDict_inj : Function.Injective encodeBinDict := by
  intro D₁ D₂ h
  exact List.map_injective_iff.mpr encodeBinWord_inj (encodeList_injective h)

/-- Set of `List (Fin 2)` words corresponding to a binary dictionary `D : List (List AB)`. -/
def binListToFin2Set (D : List (List AB)) : Set (List (Fin 2)) :=
  {w | ∃ d ∈ D, d.map abToFin2 = w}

/-- Maximum word length in a binary dictionary `D : List (List AB)`. -/
def maxLen (D : List (List AB)) : ℕ :=
  (D.map List.length).foldr max 0

private lemma foldr_max_eq_foldl (L : List ℕ) :
    L.foldr max 0 = L.foldl max 0 := by
  induction L with
  | nil => simp
  | cons a xs ih =>
    simp only [List.foldr_cons, List.foldl_cons]
    have hgen : ∀ (m : ℕ) (ys : List ℕ), ys.foldl max m = max m (ys.foldl max 0) := by
      intro m ys
      induction ys generalizing m with
      | nil => simp
      | cons y ys' ihy =>
        simp only [List.foldl_cons, Nat.zero_max]
        rw [ihy (max m y), ihy y, max_assoc]
    rw [hgen (max 0 a) xs, ih]
    simp

theorem le_maxLen_of_mem {D : List (List AB)} {w : List AB} (hw : w ∈ D) :
    w.length ≤ maxLen D := by
  dsimp [maxLen]
  induction D with
  | nil => simp at hw
  | cons u us ih =>
    simp only [List.map_cons, List.foldr_cons]
    rcases List.mem_cons.mp hw with rfl | hu
    · exact le_max_left _ _
    · exact le_trans (ih hu) (le_max_right _ _)

theorem exists_mem_length_eq_maxLen {D : List (List AB)} (hne : D ≠ []) :
    ∃ w ∈ D, w.length = maxLen D := by
  dsimp [maxLen]
  induction D with
  | nil => exact absurd rfl hne
  | cons u us ih =>
    cases us with
    | nil => exact ⟨u, by simp, by simp⟩
    | cons v vs =>
      obtain ⟨w, hw, hweq⟩ := ih (by simp)
      change ∃ w' ∈ u :: v :: vs, w'.length = max u.length ((List.map List.length (v :: vs)).foldr max 0)
      by_cases h : u.length ≤ (List.map List.length (v :: vs)).foldr max 0
      · exact ⟨w, by simp [hw], by rw [hweq, max_eq_right h]⟩
      · exact ⟨u, by simp, by rw [max_eq_left (by omega)]⟩

/-- Binary finite maximal code inclusion with `L = maxLen D` and logarithmic length promise. -/
def BinaryFMCInclusionSameLen : Set (List Bool) :=
  {x | ∃ D : List (List AB), D ≠ [] ∧ IsCode ({w | w ∈ D} : Set (List AB)) ∧
    2 ^ maxLen D ≤ D.toFinset.card ^ 15 ∧ x = encodeBinDict D ∧
    HasFMCCompletionCap (maxLen D) 2 (binListToFin2Set D)}

/-- Binary positive finite maximal code inclusion with `L = maxLen D` and logarithmic length promise. -/
def BinaryPosFMCInclusionSameLen : Set (List Bool) :=
  {x | ∃ D : List (List AB), D ≠ [] ∧ IsCode ({w | w ∈ D} : Set (List AB)) ∧
    2 ^ maxLen D ≤ D.toFinset.card ^ 15 ∧ x = encodeBinDict D ∧
    HasPosFMCCompletionCap (maxLen D) 2 (binListToFin2Set D)}

/-- Binary finite maximal code inclusion with explicit binary length cap `L` and `2^L ≤ |D|^15`. -/
def BinaryFMCInclusionCap : Set (List Bool) :=
  {x | ∃ (D : List (List AB)) (L : ℕ), D ≠ [] ∧ IsCode ({w | w ∈ D} : Set (List AB)) ∧
    1 ≤ L ∧ 2 ^ L ≤ D.toFinset.card ^ 15 ∧ x = encodePair (encodeBinDict D) (natToBits L) ∧
    HasFMCCompletionCap L 2 (binListToFin2Set D)}

/-- Binary positive finite maximal code inclusion with explicit binary length cap `L` and `2^L ≤ |D|^15`. -/
def BinaryPosFMCInclusionCap : Set (List Bool) :=
  {x | ∃ (D : List (List AB)) (L : ℕ), D ≠ [] ∧ IsCode ({w | w ∈ D} : Set (List AB)) ∧
    1 ≤ L ∧ 2 ^ L ≤ D.toFinset.card ^ 15 ∧ x = encodePair (encodeBinDict D) (natToBits L) ∧
    HasPosFMCCompletionCap L 2 (binListToFin2Set D)}

theorem duplicate_singleton_not_mem_binaryFMCInclusionSameLen :
    encodeBinDict [[AB.a], [AB.a]] ∉ BinaryFMCInclusionSameLen ∧
    encodeBinDict [[AB.a], [AB.a]] ∉ BinaryPosFMCInclusionSameLen := by
  have h_absurd : ∀ D : List (List AB),
      2 ^ maxLen D ≤ D.toFinset.card ^ 15 →
      encodeBinDict [[AB.a], [AB.a]] = encodeBinDict D → False := by
    intro D hbound henc
    have hD : D = [[AB.a], [AB.a]] := (encodeBinDict_inj henc).symm
    subst hD
    have hmax : maxLen [[AB.a], [AB.a]] = 1 := by simp [maxLen]
    have hfin : (([[AB.a], [AB.a]] : List (List AB)).toFinset).card = 1 := by simp
    rw [hmax, hfin] at hbound
    omega
  exact ⟨fun ⟨D, _, _, hbound, henc, _⟩ => h_absurd D hbound henc,
    fun ⟨D, _, _, hbound, henc, _⟩ => h_absurd D hbound henc⟩

noncomputable def bitsHead (x : List Bool) : List Bool :=
  match x with | [] => [] | b :: _ => [b]

noncomputable def bitsPrefDropCond (s : List Bool) : Bool :=
  !(pairFst s).isEmpty && !(pairSnd s).isEmpty && (bitsHead (pairFst s) == bitsHead (pairSnd s))

noncomputable def bitsPrefDropStep (s : List Bool) : List Bool :=
  encodePair (pairFst s).tail (pairSnd s).tail

private lemma bitsPrefDrop_term :
    ∀ (k : ℕ) (s : List Bool), (pairFst s).length ≤ k →
      bitsPrefDropCond (boundedLoopAux bitsPrefDropCond bitsPrefDropStep k s) = false
  | k, s, hk => by
    by_cases hc : bitsPrefDropCond s = true
    · have hne : pairFst s ≠ [] := by intro h0; simp [bitsPrefDropCond, h0] at hc
      rcases Nat.exists_eq_succ_of_ne_zero (by have := List.length_pos_of_ne_nil hne; omega : k ≠ 0) with ⟨k', rfl⟩
      rw [boundedLoopAux, hc]; simp only [↓reduceIte]
      apply bitsPrefDrop_term k'
      simp only [bitsPrefDropStep, pairFst_encodePair, List.length_tail]
      have := List.length_pos_of_ne_nil hne; omega
    · have hcf := Bool.eq_false_iff.mpr hc
      rw [boundedLoopAux_of_false hcf]; exact hcf

private lemma bitsPrefDrop_len :
    ∀ (k : ℕ) (s : List Bool),
      (boundedLoopAux bitsPrefDropCond bitsPrefDropStep k s).length ≤
        max s.length (2 * (pairFst s).length + 1 + (pairSnd s).length)
  | 0, s => by simp [boundedLoopAux]
  | k + 1, s => by
    by_cases hc : bitsPrefDropCond s = true
    · rw [boundedLoopAux, hc]; simp only [↓reduceIte]
      have ih := bitsPrefDrop_len k (bitsPrefDropStep s)
      have h1 : (pairFst (bitsPrefDropStep s)).length ≤ (pairFst s).length := by
        simp [bitsPrefDropStep]
      have h2 : (pairSnd (bitsPrefDropStep s)).length ≤ (pairSnd s).length := by
        simp [bitsPrefDropStep]
      have hlen : (bitsPrefDropStep s).length ≤ 2 * (pairFst s).length + 1 + (pairSnd s).length := by
        simp only [bitsPrefDropStep, encodePair_length]; simp; omega
      omega
    · rw [boundedLoopAux_of_false (Bool.eq_false_iff.mpr hc)]; exact le_max_left _ _

noncomputable def isBitsPrefix (p w : List Bool) : Bool :=
  (pairFst (boundedLoopFn bitsPrefDropCond bitsPrefDropStep Polynomial.X (encodePair p w))).isEmpty

noncomputable def bitsDrop (p w : List Bool) : List Bool :=
  pairSnd (boundedLoopFn bitsPrefDropCond bitsPrefDropStep Polynomial.X (encodePair p w))

private lemma bitsPrefDrop_loop_spec :
    ∀ (p w : List Bool) (k : ℕ), p.length ≤ k →
      (pairFst (boundedLoopAux bitsPrefDropCond bitsPrefDropStep k (encodePair p w))).isEmpty =
        decide (p <+: w) ∧
      (p <+: w →
        pairSnd (boundedLoopAux bitsPrefDropCond bitsPrefDropStep k (encodePair p w)) =
          w.drop p.length)
  | [], w, k, _ => by
    rw [boundedLoopAux_of_false (by simp [bitsPrefDropCond])]
    simp
  | a :: ps, w, k, hk => by
    rcases Nat.exists_eq_succ_of_ne_zero (by simp at hk; omega : k ≠ 0) with ⟨k', rfl⟩
    cases w with
    | nil =>
      rw [boundedLoopAux_of_false (by simp [bitsPrefDropCond])]
      simp
    | cons b ws =>
      by_cases hab : a = b
      · subst hab
        have hc : bitsPrefDropCond (encodePair (a :: ps) (a :: ws)) = true := by
          simp [bitsPrefDropCond, bitsHead]
        rw [boundedLoopAux, hc]; simp only [↓reduceIte, bitsPrefDropStep, pairFst_encodePair,
          pairSnd_encodePair, List.tail_cons]
        have ih := bitsPrefDrop_loop_spec ps ws k' (by simp at hk; omega)
        refine ⟨by simpa using ih.1, fun hp => ?_⟩
        exact ih.2 (by simpa using hp)
      · have hc : bitsPrefDropCond (encodePair (a :: ps) (b :: ws)) = false := by
          simp [bitsPrefDropCond, bitsHead, hab]
        rw [boundedLoopAux_of_false hc]
        simp [hab]

private lemma isBitsPrefix_eq (p w : List Bool) : isBitsPrefix p w = decide (p <+: w) := by
  dsimp [isBitsPrefix, boundedLoopFn]
  simp only [Polynomial.eval_X]
  have hle : p.length ≤ (encodePair p w).length := by simp [encodePair_length]; omega
  exact (bitsPrefDrop_loop_spec p w _ hle).1

private lemma bitsDrop_eq_drop {p w : List Bool} (hp : p <+: w) :
    bitsDrop p w = w.drop p.length := by
  dsimp [bitsDrop, boundedLoopFn]
  simp only [Polynomial.eval_X]
  have hle : p.length ≤ (encodePair p w).length := by simp [encodePair_length]; omega
  exact (bitsPrefDrop_loop_spec p w _ hle).2 hp

private lemma IsPolyTimeFn.isBitsPrefix {fp fw : List Bool → List Bool}
    (hp : IsPolyTimeFn fp) (hw : IsPolyTimeFn fw) :
    IsPolyTimeFn (fun x => [ComplexityFMCInclusion.isBitsPrefix (fp x) (fw x)]) := by
  have hCond : IsPolyTimeFn (fun s => [bitsPrefDropCond s]) :=
    IsPolyTimeFn.boolAnd
      (IsPolyTimeFn.boolAnd (IsPolyTimeFn.boolNot IsPolyTimeFn.fst.isEmpty)
        (IsPolyTimeFn.boolNot IsPolyTimeFn.snd.isEmpty))
      ((IsPolyTimeFn.fst.comp isPolyTimeFn_head).eq (IsPolyTimeFn.snd.comp isPolyTimeFn_head))
  have hStep : IsPolyTimeFn bitsPrefDropStep :=
    IsPolyTimeFn.fst.tail.pair IsPolyTimeFn.snd.tail
  have hLoop := IsPolyTimeFn.boundedLoop hCond hStep Polynomial.X (3 * Polynomial.X + 1)
    (fun s => by simpa [Polynomial.eval_X] using bitsPrefDrop_term s.length s (pairFst_length_le s))
    (fun s k _ => by
      have hb := bitsPrefDrop_len k s
      have h1 := pairFst_length_le s
      have h2 := pairSnd_length_le s
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X, Polynomial.eval_one]
      omega)
  exact ((hp.pair hw).comp hLoop).comp IsPolyTimeFn.fst.isEmpty

private lemma IsPolyTimeFn.bitsDrop {fp fw : List Bool → List Bool}
    (hp : IsPolyTimeFn fp) (hw : IsPolyTimeFn fw) :
    IsPolyTimeFn (fun x => ComplexityFMCInclusion.bitsDrop (fp x) (fw x)) := by
  have hCond : IsPolyTimeFn (fun s => [bitsPrefDropCond s]) :=
    IsPolyTimeFn.boolAnd
      (IsPolyTimeFn.boolAnd (IsPolyTimeFn.boolNot IsPolyTimeFn.fst.isEmpty)
        (IsPolyTimeFn.boolNot IsPolyTimeFn.snd.isEmpty))
      ((IsPolyTimeFn.fst.comp isPolyTimeFn_head).eq (IsPolyTimeFn.snd.comp isPolyTimeFn_head))
  have hStep : IsPolyTimeFn bitsPrefDropStep :=
    IsPolyTimeFn.fst.tail.pair IsPolyTimeFn.snd.tail
  have hLoop := IsPolyTimeFn.boundedLoop hCond hStep Polynomial.X (3 * Polynomial.X + 1)
    (fun s => by simpa [Polynomial.eval_X] using bitsPrefDrop_term s.length s (pairFst_length_le s))
    (fun s k _ => by
      have hb := bitsPrefDrop_len k s
      have h1 := pairFst_length_le s
      have h2 := pairSnd_length_le s
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X, Polynomial.eval_one]
      omega)
  exact ((hp.pair hw).comp hLoop).comp IsPolyTimeFn.snd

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

private lemma dropLen_replicate :
    ∀ (b : List Bool) (L k : ℕ), b.length ≤ k →
      pairSnd (boundedLoopAux dropLenCond dropLenStep k (encodePair b (List.replicate L true))) =
        List.replicate (L - b.length) true
  | [], L, k, _ => by
    rw [boundedLoopAux_of_false (by simp [dropLenCond])]
    simp
  | a :: bs, 0, k, _ => by
    rw [List.replicate_zero, boundedLoopAux_of_false (by simp [dropLenCond])]
    simp
  | a :: bs, L + 1, k, hk => by
    rcases Nat.exists_eq_succ_of_ne_zero (by simp at hk; omega : k ≠ 0) with ⟨k', rfl⟩
    have hc : dropLenCond (encodePair (a :: bs) (List.replicate (L + 1) true)) = true := by
      simp [dropLenCond]
    rw [boundedLoopAux, hc]; simp only [↓reduceIte, dropLenStep, pairFst_encodePair,
      pairSnd_encodePair, List.tail_cons, List.replicate_succ]
    rw [dropLen_replicate bs L k' (by simp at hk; omega)]
    simp

private lemma dropLen_eq_replicate (b : List Bool) (L : ℕ) :
    dropLen b (List.replicate L true) = List.replicate (L - b.length) true := by
  dsimp [dropLen, boundedLoopFn]
  simp only [Polynomial.eval_X]
  have hle : b.length ≤ (encodePair b (List.replicate L true)).length := by
    simp [encodePair_length]; omega
  simpa using dropLen_replicate b L _ hle

private lemma IsPolyTimeFn.dropLen {fb fu : List Bool → List Bool}
    (hb : IsPolyTimeFn fb) (hu : IsPolyTimeFn fu) :
    IsPolyTimeFn (fun x => ComplexityFMCInclusion.dropLen (fb x) (fu x)) := by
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
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X, Polynomial.eval_one]
      omega)
  exact ((hb.pair hu).comp hLoop).comp IsPolyTimeFn.snd

noncomputable def listMaxBitsLenCond (s : List Bool) : Bool :=
  !(pairFst s).isEmpty

noncomputable def listMaxBitsLenStep (s : List Bool) : List Bool :=
  let cur := pairFst s
  let acc := pairSnd s
  let hdLen := bitsLength (listHead cur)
  encodePair (listTail cur) (if decide (bitsToNat acc ≤ bitsToNat hdLen) then hdLen else acc)

private lemma listMaxBitsLen_term :
    ∀ (k : ℕ) (s : List Bool), (pairFst s).length ≤ k →
      listMaxBitsLenCond (boundedLoopAux listMaxBitsLenCond listMaxBitsLenStep k s) = false
  | k, s, hk => by
    by_cases hc : listMaxBitsLenCond s = true
    · have hne : pairFst s ≠ [] := by intro h0; simp [listMaxBitsLenCond, h0] at hc
      rcases Nat.exists_eq_succ_of_ne_zero (by have := List.length_pos_of_ne_nil hne; omega : k ≠ 0) with ⟨k', rfl⟩
      rw [boundedLoopAux, hc]; simp only [↓reduceIte]
      apply listMaxBitsLen_term k'
      simp only [listMaxBitsLenStep, pairFst_encodePair]
      have := listTail_length_lt hne; omega
    · have hcf := Bool.eq_false_iff.mpr hc
      rw [boundedLoopAux_of_false hcf]; exact hcf

private lemma listMaxBitsLen_len :
    ∀ (k : ℕ) (s : List Bool),
      (boundedLoopAux listMaxBitsLenCond listMaxBitsLenStep k s).length ≤
        max s.length (2 * (pairFst s).length + 1 + max (pairSnd s).length ((pairFst s).length + 1))
  | 0, s => by simp [boundedLoopAux]
  | k + 1, s => by
    by_cases hc : listMaxBitsLenCond s = true
    · have hne : pairFst s ≠ [] := by intro h0; simp [listMaxBitsLenCond, h0] at hc
      rw [boundedLoopAux, hc]; simp only [↓reduceIte]
      let s₁ := listMaxBitsLenStep s
      have ih := listMaxBitsLen_len k s₁
      have hfst : (pairFst s₁).length ≤ (pairFst s).length := by
        dsimp [s₁, listMaxBitsLenStep]; simp only [pairFst_encodePair]; exact (listTail_length_lt hne).le
      have hhd_len : (bitsLength (listHead (pairFst s))).length ≤ (pairFst s).length + 1 := by
        rw [bitsLength_eq]
        have hhead_le : (listHead (pairFst s)).length ≤ (pairFst s).length := by
          cases hcur : pairFst s with
          | nil => exact absurd hcur hne
          | cons b rest =>
            simp only [listHead]
            cases hp : decodePair rest with
            | none => simp [pairFst, hp]
            | some p =>
              have hlen : 2 * p.1.length + 1 + p.2.length ≤ rest.length := by
                have := decodePair_eq_some hp; rw [this, encodePair_length]
              simp [pairFst, hp]; omega
        have := natToBits_length_le ((pairFst s).length + 1) (listHead (pairFst s)).length
          (lt_of_le_of_lt (le_trans hhead_le (Nat.le_succ _)) Nat.lt_two_pow_self)
        exact le_trans this (by omega)
      have hsnd : (pairSnd s₁).length ≤ max (pairSnd s).length ((pairFst s).length + 1) := by
        dsimp [s₁, listMaxBitsLenStep]; simp only [pairSnd_encodePair]
        split_ifs <;> omega
      have hs1_len : s₁.length ≤ 2 * (pairFst s).length + 1 + max (pairSnd s).length ((pairFst s).length + 1) := by
        dsimp [s₁, listMaxBitsLenStep]; rw [encodePair_length]
        dsimp [s₁, listMaxBitsLenStep] at hfst hsnd; simp only [pairFst_encodePair, pairSnd_encodePair] at hfst hsnd
        omega
      change (boundedLoopAux listMaxBitsLenCond listMaxBitsLenStep k s₁).length ≤ _
      omega
    · rw [boundedLoopAux_of_false (Bool.eq_false_iff.mpr hc)]; exact le_max_left _ _

noncomputable def listMaxBitsLen (z : List Bool) : List Bool :=
  pairSnd (boundedLoopFn listMaxBitsLenCond listMaxBitsLenStep Polynomial.X (encodePair z []))

private lemma listMaxBitsLen_loop_encodeList :
    ∀ (L : List (List Bool)) (acc : ℕ) (k : ℕ), (encodeList L).length ≤ k →
      pairSnd (boundedLoopAux listMaxBitsLenCond listMaxBitsLenStep k
        (encodePair (encodeList L) (natToBits acc))) =
        natToBits ((L.map List.length).foldl max acc)
  | [], acc, k, _ => by
    rw [encodeList_nil, boundedLoopAux_of_false (by simp [listMaxBitsLenCond])]
    simp
  | x :: xs, acc, k, hk => by
    rcases Nat.exists_eq_succ_of_ne_zero (by simp at hk; omega : k ≠ 0) with ⟨k', rfl⟩
    have hc : listMaxBitsLenCond (encodePair (encodeList (x :: xs)) (natToBits acc)) = true := by
      simp [listMaxBitsLenCond]
    rw [boundedLoopAux, hc]
    simp only [↓reduceIte, listMaxBitsLenStep, pairFst_encodePair, pairSnd_encodePair,
      listTail_encodeList_cons, listHead_encodeList_cons, bitsLength_eq, bitsToNat_natToBits]
    have hmax : (if decide (acc ≤ x.length) then natToBits x.length else natToBits acc) =
        natToBits (max acc x.length) := by
      split_ifs with h
      · have h' := of_decide_eq_true h; rw [max_eq_right h']
      · have h' : x.length ≤ acc := by
          have := mt decide_eq_true h; omega
        rw [max_eq_left h']
    rw [hmax]
    have hk' : (encodeList xs).length ≤ k' := by
      simp only [encodeList_cons, List.length_cons, encodePair_length] at hk; omega
    simpa [List.foldl_cons] using listMaxBitsLen_loop_encodeList xs (max acc x.length) k' hk'

private lemma listMaxBitsLen_encodeBinDict (D : List (List AB)) :
    listMaxBitsLen (encodeBinDict D) = natToBits (maxLen D) := by
  dsimp [listMaxBitsLen, boundedLoopFn, encodeBinDict]
  simp only [Polynomial.eval_X]
  have h0 : ([] : List Bool) = natToBits 0 := by simp [natToBits]
  have hle : (encodeList (D.map encodeBinWord)).length ≤
      (encodePair (encodeList (D.map encodeBinWord)) (natToBits 0)).length := by
    simp [encodePair_length]; omega
  rw [h0, listMaxBitsLen_loop_encodeList (D.map encodeBinWord) 0 _ hle]
  have hlen_eq : (D.map encodeBinWord).map List.length = D.map List.length := by
    rw [List.map_map]
    refine List.map_congr_left fun w _ => by simp [encodeBinWord]
  rw [hlen_eq, ← foldr_max_eq_foldl]
  rfl

private lemma IsPolyTimeFn.listMaxBitsLen {f : List Bool → List Bool} (hf : IsPolyTimeFn f) :
    IsPolyTimeFn (fun x => ComplexityFMCInclusion.listMaxBitsLen (f x)) := by
  have hCond : IsPolyTimeFn (fun s => [listMaxBitsLenCond s]) :=
    IsPolyTimeFn.boolNot IsPolyTimeFn.fst.isEmpty
  have hStep : IsPolyTimeFn listMaxBitsLenStep := by
    have hhd := IsPolyTimeFn.fst.listHead.bitsLength
    have hacc := IsPolyTimeFn.snd
    exact IsPolyTimeFn.fst.listTail.pair (IsPolyTimeFn.ite (hacc.natLe hhd) hhd hacc)
  have hLoop := IsPolyTimeFn.boundedLoop hCond hStep Polynomial.X (3 * Polynomial.X + 2)
    (fun s => by simpa [Polynomial.eval_X] using listMaxBitsLen_term s.length s (pairFst_length_le s))
    (fun s k _ => by
      have hb := listMaxBitsLen_len k s
      have h1 := pairFst_length_le s
      have h2 := pairSnd_length_le s
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
      omega)
  exact ((hf.pair (IsPolyTimeFn.const [])).comp hLoop).comp IsPolyTimeFn.snd

noncomputable def binNegCountPred (r : List Bool) : Bool :=
  let q := pairFst (pairFst r)
  let wb := pairSnd (pairFst r)
  let p := pairSnd r
  isBitsPrefix p wb && listMem (bitsDrop p wb) q

private lemma isPolyTimeFn_binNegCountPred :
    IsPolyTimeFn (fun r => [binNegCountPred r]) := by
  have rq := IsPolyTimeFn.fst.comp IsPolyTimeFn.fst
  have rwb := IsPolyTimeFn.fst.comp IsPolyTimeFn.snd
  have rp := IsPolyTimeFn.snd
  have h := IsPolyTimeFn.boolAnd (rp.isBitsPrefix rwb) ((rp.bitsDrop rwb).listMem rq)
  convert h using 2
  simp only [binNegCountPred, Function.comp_def]

noncomputable def binPosCountPred (r : List Bool) : Bool :=
  let q := pairFst (pairFst r)
  let wb := pairSnd (pairFst r)
  let p := pairSnd r
  isBitsPrefix p wb && !(bitsDrop p wb).isEmpty && listMem (bitsDrop p wb).tail q

private lemma isPolyTimeFn_binPosCountPred :
    IsPolyTimeFn (fun r => [binPosCountPred r]) := by
  have rq := IsPolyTimeFn.fst.comp IsPolyTimeFn.fst
  have rwb := IsPolyTimeFn.fst.comp IsPolyTimeFn.snd
  have rp := IsPolyTimeFn.snd
  have h := IsPolyTimeFn.boolAnd
    (IsPolyTimeFn.boolAnd (rp.isBitsPrefix rwb) (IsPolyTimeFn.boolNot (rp.bitsDrop rwb).isEmpty))
    ((rp.bitsDrop rwb).tail.listMem rq)
  convert h using 2
  simp only [binPosCountPred, Function.comp_def]

noncomputable def binNegCountWordBits (Q_bits wBits P_bits : List Bool) : List Bool :=
  listCountWithEnv binNegCountPred (encodePair (encodePair Q_bits wBits) P_bits)

noncomputable def binPosCountWordBits (Q_bits wBits P_bits : List Bool) : List Bool :=
  listCountWithEnv binPosCountPred (encodePair (encodePair Q_bits wBits) P_bits)

noncomputable def binCheckPosFactorWord (env wBits : List Bool) : Bool :=
  let C_bits := pairFst env
  let P_bits := pairFst (pairSnd env)
  let Q_bits := pairSnd (pairSnd env)
  wBits.isEmpty ||
    (binPosCountWordBits Q_bits wBits P_bits ==
      natAdd (binNegCountWordBits Q_bits wBits P_bits) (if listMem wBits C_bits then [true] else []))

private lemma isPolyTimeFn_binCheckPosFactorWord :
    IsPolyTimeFn (fun q => [binCheckPosFactorWord (pairFst q) (pairSnd q)]) := by
  have hC := IsPolyTimeFn.fst.comp IsPolyTimeFn.fst
  have hP := IsPolyTimeFn.fst.comp IsPolyTimeFn.snd |>.comp IsPolyTimeFn.fst
  have hQ := IsPolyTimeFn.fst.comp IsPolyTimeFn.snd |>.comp IsPolyTimeFn.snd
  have hw := IsPolyTimeFn.snd
  have hNeg := ((hQ.pair hw).pair hP).comp (IsPolyTimeFn.listCountWithEnv isPolyTimeFn_binNegCountPred)
  have hPos := ((hQ.pair hw).pair hP).comp (IsPolyTimeFn.listCountWithEnv isPolyTimeFn_binPosCountPred)
  have hMemC := IsPolyTimeFn.ite (hw.listMem hC) (IsPolyTimeFn.const [true]) (IsPolyTimeFn.const [])
  have hRes := IsPolyTimeFn.boolOr hw.isEmpty (hPos.eq (hNeg.natAdd hMemC))
  convert hRes using 2
  simp only [binCheckPosFactorWord, binPosCountWordBits, binNegCountWordBits, natAdd, Function.comp_def]

private lemma binNegCountWordBits_eq (P Q : Finset (List (Fin 2))) (w : List (Fin 2)) :
    bitsToNat (binNegCountWordBits (encodeList (Q.toList.map (List.map fin2ToBool))) (w.map fin2ToBool)
      (encodeList (P.toList.map (List.map fin2ToBool)))) = negCountPQ P Q w := by
  dsimp [binNegCountWordBits]
  rw [listCountWithEnv_encodeList, bitsToNat_natToBits, List.countP_eq_length_filter]
  have hnodup : P.toList.Nodup := Finset.nodup_toList P
  have hcard : (List.filter (fun x =>
      binNegCountPred (encodePair (encodePair (encodeList (Q.toList.map (List.map fin2ToBool))) (w.map fin2ToBool)) x))
      (P.toList.map (List.map fin2ToBool))).length =
      (P.toList.filter (fun p => decide (p <+: w ∧ w.drop p.length ∈ Q))).length := by
    rw [List.filter_map, List.length_map]
    congr 1
    refine List.filter_congr fun p _ => ?_
    dsimp only [Function.comp_def, binNegCountPred]
    simp only [pairFst_encodePair, pairSnd_encodePair]
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, decide_eq_true_eq, isBitsPrefix_eq,
      listMem_encodeList, List.mem_map, Finset.mem_toList]
    have hpre_iff : ∀ a b : List (Fin 2), a.map fin2ToBool <+: b.map fin2ToBool ↔ a <+: b := by
      intro a b
      constructor
      · rintro ⟨t, ht⟩
        have hlen : a.length ≤ b.length := by
          have := congrArg List.length ht; simp at this; omega
        have htake := congrArg (List.take a.length) ht
        simp only [List.take_left', List.length_map, ← List.map_take] at htake
        have ha_eq := List.map_injective_iff.mpr fin2ToBool_inj htake
        rw [ha_eq]
        exact List.take_prefix a.length b
      · rintro ⟨t, rfl⟩; exact ⟨t.map fin2ToBool, by simp⟩
    constructor
    · rintro ⟨hp, q, hq, hqe⟩
      have hp' := (hpre_iff p w).mp hp
      rw [bitsDrop_eq_drop hp, List.length_map, ← List.map_drop] at hqe
      have hq' := List.map_injective_iff.mpr fin2ToBool_inj hqe
      rw [← hq']
      exact ⟨hp', hq⟩
    · rintro ⟨hp, hq⟩
      have hp' := (hpre_iff p w).mpr hp
      refine ⟨hp', w.drop p.length, hq, ?_⟩
      rw [bitsDrop_eq_drop hp', List.length_map, ← List.map_drop]
  rw [hcard, ← List.toFinset_card_of_nodup (hnodup.filter _)]
  congr 1
  ext p
  simp

private lemma binPosCountWordBits_eq (P Q : Finset (List (Fin 2))) (w : List (Fin 2)) :
    bitsToNat (binPosCountWordBits (encodeList (Q.toList.map (List.map fin2ToBool))) (w.map fin2ToBool)
      (encodeList (P.toList.map (List.map fin2ToBool)))) = posCountPQ P Q w := by
  dsimp [binPosCountWordBits]
  rw [listCountWithEnv_encodeList, bitsToNat_natToBits, List.countP_eq_length_filter]
  have hnodup : P.toList.Nodup := Finset.nodup_toList P
  have hcard : (List.filter (fun x =>
      binPosCountPred (encodePair (encodePair (encodeList (Q.toList.map (List.map fin2ToBool))) (w.map fin2ToBool)) x))
      (P.toList.map (List.map fin2ToBool))).length =
      (P.toList.filter (fun p => decide (p <+: w ∧ w.drop p.length ≠ [] ∧ (w.drop p.length).tail ∈ Q))).length := by
    rw [List.filter_map, List.length_map]
    congr 1
    refine List.filter_congr fun p _ => ?_
    dsimp only [Function.comp_def, binPosCountPred]
    simp only [pairFst_encodePair, pairSnd_encodePair]
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
      decide_eq_true_eq, isBitsPrefix_eq, listMem_encodeList, List.mem_map, Finset.mem_toList]
    have hpre_iff : ∀ a b : List (Fin 2), a.map fin2ToBool <+: b.map fin2ToBool ↔ a <+: b := by
      intro a b
      constructor
      · rintro ⟨t, ht⟩
        have hlen : a.length ≤ b.length := by
          have := congrArg List.length ht; simp at this; omega
        have htake := congrArg (List.take a.length) ht
        simp only [List.take_left', List.length_map, ← List.map_take] at htake
        have ha_eq := List.map_injective_iff.mpr fin2ToBool_inj htake
        rw [ha_eq]
        exact List.take_prefix a.length b
      · rintro ⟨t, rfl⟩; exact ⟨t.map fin2ToBool, by simp⟩
    constructor
    · rintro ⟨⟨hp, hne⟩, q, hq, hqe⟩
      have hp' := (hpre_iff p w).mp hp
      rw [bitsDrop_eq_drop hp, List.length_map, ← List.map_drop] at hne hqe
      have hne' : w.drop p.length ≠ [] := by simpa using hne
      rw [← List.map_tail] at hqe
      have hq' := List.map_injective_iff.mpr fin2ToBool_inj hqe
      rw [← hq']
      exact ⟨hp', hne', hq⟩
    · rintro ⟨hp, hne, hq⟩
      have hp' := (hpre_iff p w).mpr hp
      refine ⟨⟨hp', ?_⟩, (w.drop p.length).tail, hq, ?_⟩
      · rw [bitsDrop_eq_drop hp', List.length_map, ← List.map_drop]
        intro h0; apply hne; simpa using h0
      · rw [bitsDrop_eq_drop hp', List.length_map, ← List.map_drop, List.map_tail]
  rw [hcard, ← List.toFinset_card_of_nodup (hnodup.filter _)]
  congr 1
  ext p
  simp

noncomputable def unary15Bound (dBits : List Bool) : List Bool :=
  let d5 := dBits ++ dBits ++ dBits ++ dBits ++ dBits
  d5 ++ d5 ++ d5

private lemma encodeBinDict_toFinset_card (D : List (List AB)) :
    (D.map encodeBinWord).toFinset.card = D.toFinset.card := by
  have h : (D.map encodeBinWord).toFinset = D.toFinset.image encodeBinWord := by
    ext b
    simp [List.mem_toFinset, Finset.mem_image]
  rw [h]
  exact Finset.card_image_of_injective D.toFinset encodeBinWord_inj

private lemma unary15Bound_encodeList_len_ge (L : List (List Bool)) :
    15 * L.length ≤ (unary15Bound (encodeList L)).length := by
  dsimp [unary15Bound]
  simp only [List.length_append]
  rw [encodeList_length]
  have h1 : L.length ≤ (L.map (fun x => 2 * x.length + 2)).sum := by
    have h2 : L.length ≤ (L.map (fun _ => 2)).sum := by simp; omega
    have h3 : (L.map (fun _ => 2)).sum ≤ (L.map (fun x => 2 * x.length + 2)).sum := by
      clear h2
      induction L with
      | nil => simp
      | cons u us ih =>
        simp only [List.map_cons, List.sum_cons]
        omega
    omega
  omega

private lemma unary15Bound_len_ge (D : List (List AB)) :
    15 * D.length ≤ (unary15Bound (encodeBinDict D)).length := by
  simpa [encodeBinDict] using unary15Bound_encodeList_len_ge (D.map encodeBinWord)

private lemma unary15Bound_dedup_len_ge (D : List (List AB)) :
    15 * D.toFinset.card ≤ (unary15Bound (listDedup (encodeBinDict D))).length := by
  dsimp [encodeBinDict]
  rw [listDedup_encodeList_eq]
  have h := unary15Bound_encodeList_len_ge (listDedupAux (D.map encodeBinWord) []).reverse
  rwa [listDedup_encodeList_length, encodeBinDict_toFinset_card] at h

private lemma IsPolyTimeFn.unary15Bound {f : List Bool → List Bool} (hf : IsPolyTimeFn f) :
    IsPolyTimeFn (fun x => ComplexityFMCInclusion.unary15Bound (f x)) := by
  have hf5 := (((hf.append hf).append hf).append hf).append hf
  exact (hf5.append hf5).append hf5

private lemma lt_15_mul_len_of_two_pow_le {L n : ℕ} (_hn : 1 ≤ n) (h : 2 ^ L ≤ n ^ 15) :
    L ≤ 15 * n := by
  have hn2 : n < 2 ^ n := Nat.lt_two_pow_self
  have hpow : n ^ 15 < (2 ^ n) ^ 15 := Nat.pow_lt_pow_left hn2 (by omega)
  rw [← Nat.pow_mul, mul_comm n 15] at hpow
  have hlt : 2 ^ L < 2 ^ (15 * n) := lt_of_le_of_lt h hpow
  exact ((Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hlt).le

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

/-- Core verifier for `BinaryFMCInclusionCap` taking `(D_bits, L_bits)` and `C_bits`. -/
noncomputable def binCapCoreVerifier (dBits lBits cBits : List Bool) : Bool :=
  let dDedup := listDedup dBits
  isValidList dBits &&
  !(listLength dDedup).isEmpty &&
  sardinasPattersonIsCode dBits &&
  isCanonicalBits lBits &&
  decide (1 ≤ bitsToNat lBits) &&
  let unaryL := natToUnaryBounded (encodePair (unary15Bound dDedup) lBits)
  (unaryToNat unaryL == lBits) &&
  decide (bitsToNat (pow2Unary unaryL) ≤ bitsToNat (natPowConst 15 (listLength dDedup))) &&
  isValidList cBits &&
  listNodup cBits &&
  listAllWithEnv (fun q => decide (bitsToNat (bitsLength (pairSnd q)) ≤ bitsToNat (pairFst q)))
    (encodePair lBits cBits) &&
  listSubset dBits cBits &&
  sardinasPattersonIsCode cBits &&
  (listSumNat (listMapWithEnv (fun q => pow2Unary (dropLen (pairSnd q) (pairFst q)))
    (encodePair unaryL cBits)) == pow2Unary unaryL)

private lemma isPolyTimeFn_binCapCoreVerifier
    {fd fl fc : List Bool → List Bool} (hd : IsPolyTimeFn fd) (hl : IsPolyTimeFn fl)
    (hc : IsPolyTimeFn fc) :
    IsPolyTimeFn (fun z => [binCapCoreVerifier (fd z) (fl z) (fc z)]) := by
  have hdDedup := hd.listDedup
  have hunaryL := hdDedup.unary15Bound.natToUnaryBounded hl
  have h1 : IsPolyTimeFn (fun z => [isValidList (fd z) && !(listLength (listDedup (fd z))).isEmpty &&
      sardinasPattersonIsCode (fd z) && isCanonicalBits (fl z) &&
      decide (1 ≤ bitsToNat (fl z))]) :=
    IsPolyTimeFn.boolAnd
      (IsPolyTimeFn.boolAnd
        (IsPolyTimeFn.boolAnd
          (IsPolyTimeFn.boolAnd hd.isValidList (IsPolyTimeFn.boolNot hdDedup.listLength.isEmpty))
          hd.sardinasPattersonIsCode)
        hl.isCanonicalBits)
      ((IsPolyTimeFn.const [true]).natLe hl)
  have h2 : IsPolyTimeFn (fun z =>
      [(unaryToNat (natToUnaryBounded (encodePair (unary15Bound (listDedup (fd z))) (fl z))) == fl z) &&
       decide (bitsToNat (pow2Unary (natToUnaryBounded (encodePair (unary15Bound (listDedup (fd z))) (fl z)))) ≤
         bitsToNat (natPowConst 15 (listLength (listDedup (fd z)))))]) :=
    IsPolyTimeFn.boolAnd (hunaryL.unaryToNat.eq hl)
      (hunaryL.pow2Unary.natLe (hdDedup.listLength.natPowConst 15))
  have hAllC := (hl.pair hc).comp (IsPolyTimeFn.listAllWithEnv
    (IsPolyTimeFn.snd.bitsLength.natLe IsPolyTimeFn.fst))
  have hKraft := (((hunaryL.pair hc).comp (IsPolyTimeFn.listMapWithEnv
    ((IsPolyTimeFn.snd.dropLen IsPolyTimeFn.fst).pow2Unary))).listSumNat).eq hunaryL.pow2Unary
  have h3 := IsPolyTimeFn.boolAnd
    (IsPolyTimeFn.boolAnd
      (IsPolyTimeFn.boolAnd
        (IsPolyTimeFn.boolAnd hc.isValidList hc.listNodup) hAllC)
      (hd.listSubset hc))
    (IsPolyTimeFn.boolAnd hc.sardinasPattersonIsCode hKraft)
  have hRes := IsPolyTimeFn.boolAnd (IsPolyTimeFn.boolAnd h1 h2) h3
  convert hRes using 2
  simp only [binCapCoreVerifier, Bool.and_assoc, Function.comp_def]

/-- Core verifier for `BinaryPosFMCInclusionCap` taking `(D_bits, L_bits)` and `w = encodePair C_bits (encodePair P_bits Q_bits)`. -/
noncomputable def binPosCapCoreVerifier (dBits lBits w : List Bool) : Bool :=
  let dDedup := listDedup dBits
  isValidList dBits &&
  !(listLength dDedup).isEmpty &&
  sardinasPattersonIsCode dBits &&
  isCanonicalBits lBits &&
  decide (1 ≤ bitsToNat lBits) &&
  let unaryL := natToUnaryBounded (encodePair (unary15Bound dDedup) lBits)
  (unaryToNat unaryL == lBits) &&
  decide (bitsToNat (pow2Unary unaryL) ≤ bitsToNat (natPowConst 15 (listLength dDedup))) &&
  isValidPair w && isValidPair (pairSnd w) &&
  let C_bits := pairFst w
  let P_bits := pairFst (pairSnd w)
  let Q_bits := pairSnd (pairSnd w)
  isValidList C_bits && listNodup C_bits &&
  isValidList P_bits && listNodup P_bits &&
  isValidList Q_bits && listNodup Q_bits &&
  listAllWithEnv (fun q =>
    !(pairSnd q).isEmpty &&
    decide (bitsToNat (bitsLength (pairSnd q)) ≤ bitsToNat (pairFst q))) (encodePair lBits C_bits) &&
  listAllWithEnv (fun q =>
    decide (bitsToNat (bitsLength (pairSnd q)) ≤ bitsToNat (pairFst q))) (encodePair lBits P_bits) &&
  listAllWithEnv (fun q =>
    decide (bitsToNat (bitsLength (pairSnd q)) ≤ bitsToNat (pairFst q))) (encodePair lBits Q_bits) &&
  listMem [] P_bits && listMem [] Q_bits &&
  listSubset dBits C_bits &&
  let env := encodePair C_bits (encodePair P_bits Q_bits)
  let alphaRange := encodeList [[false], [true]]
  listAllWithEnv (fun q => binCheckPosFactorWord (pairFst q) (pairSnd q)) (encodePair env C_bits) &&
  listAllWithEnv (fun r1 =>
    listAllWithEnv (fun r2 =>
      binCheckPosFactorWord (pairFst (pairFst r2)) ((pairSnd (pairFst r2)) ++ (pairSnd r2)))
      (encodePair r1 (pairSnd (pairSnd (pairFst r1)))))
    (encodePair env P_bits) &&
  listAllWithEnv (fun r1 =>
    listAllWithEnv (fun r2 =>
      listAllWithEnv (fun r3 =>
        let env0 := pairFst (pairFst (pairFst r3))
        let p := pairSnd (pairFst (pairFst r3))
        let a := pairSnd (pairFst r3)
        let q := pairSnd r3
        binCheckPosFactorWord env0 (p ++ a ++ q))
        (encodePair r2 (pairSnd (pairSnd (pairFst (pairFst r2))))))
      (encodePair (encodePair (pairFst (pairFst r1)) (pairSnd r1)) (pairSnd (pairFst r1))))
    (encodePair (encodePair env alphaRange) P_bits)

private lemma isPolyTimeFn_binPosCapCoreVerifier
    {fd fl fw : List Bool → List Bool} (hd : IsPolyTimeFn fd) (hl : IsPolyTimeFn fl)
    (hw : IsPolyTimeFn fw) :
    IsPolyTimeFn (fun z => [binPosCapCoreVerifier (fd z) (fl z) (fw z)]) := by
  have hdDedup := hd.listDedup
  have hunaryL := hdDedup.unary15Bound.natToUnaryBounded hl
  have h1 : IsPolyTimeFn (fun z => [isValidList (fd z) && !(listLength (listDedup (fd z))).isEmpty &&
      sardinasPattersonIsCode (fd z) && isCanonicalBits (fl z) &&
      decide (1 ≤ bitsToNat (fl z))]) :=
    IsPolyTimeFn.boolAnd
      (IsPolyTimeFn.boolAnd
        (IsPolyTimeFn.boolAnd
          (IsPolyTimeFn.boolAnd hd.isValidList (IsPolyTimeFn.boolNot hdDedup.listLength.isEmpty))
          hd.sardinasPattersonIsCode)
        hl.isCanonicalBits)
      ((IsPolyTimeFn.const [true]).natLe hl)
  have h2 : IsPolyTimeFn (fun z =>
      [(unaryToNat (natToUnaryBounded (encodePair (unary15Bound (listDedup (fd z))) (fl z))) == fl z) &&
       decide (bitsToNat (pow2Unary (natToUnaryBounded (encodePair (unary15Bound (listDedup (fd z))) (fl z)))) ≤
         bitsToNat (natPowConst 15 (listLength (listDedup (fd z)))))]) :=
    IsPolyTimeFn.boolAnd (hunaryL.unaryToNat.eq hl)
      (hunaryL.pow2Unary.natLe (hdDedup.listLength.natPowConst 15))
  have hC := hw.comp IsPolyTimeFn.fst
  have hPQ := hw.comp IsPolyTimeFn.snd
  have hP := hPQ.comp IsPolyTimeFn.fst
  have hQ := hPQ.comp IsPolyTimeFn.snd
  have hC_all := (hl.pair hC).comp (IsPolyTimeFn.listAllWithEnv
    (IsPolyTimeFn.boolAnd (IsPolyTimeFn.boolNot IsPolyTimeFn.snd.isEmpty)
      (IsPolyTimeFn.snd.bitsLength.natLe IsPolyTimeFn.fst)))
  have hP_all := (hl.pair hP).comp (IsPolyTimeFn.listAllWithEnv
    (IsPolyTimeFn.snd.bitsLength.natLe IsPolyTimeFn.fst))
  have hQ_all := (hl.pair hQ).comp (IsPolyTimeFn.listAllWithEnv
    (IsPolyTimeFn.snd.bitsLength.natLe IsPolyTimeFn.fst))
  have henv := hC.pair (hP.pair hQ)
  have hCheckC := (henv.pair hC).comp (IsPolyTimeFn.listAllWithEnv isPolyTimeFn_binCheckPosFactorWord)
  have hCheckPQ : IsPolyTimeFn (fun z =>
      [listAllWithEnv (fun r1 =>
        listAllWithEnv (fun r2 =>
          binCheckPosFactorWord (pairFst (pairFst r2)) (pairSnd (pairFst r2) ++ pairSnd r2))
          (encodePair r1 (pairSnd (pairSnd (pairFst r1)))))
        (encodePair (encodePair (pairFst (fw z))
          (encodePair (pairFst (pairSnd (fw z))) (pairSnd (pairSnd (fw z)))))
          (pairFst (pairSnd (fw z))))]) := by
    refine (henv.pair hP).comp (IsPolyTimeFn.listAllWithEnv ?_)
    have hr2 : IsPolyTimeFn (fun r2 =>
        [binCheckPosFactorWord (pairFst (pairFst r2)) (pairSnd (pairFst r2) ++ pairSnd r2)]) := by
      convert (((IsPolyTimeFn.fst.comp IsPolyTimeFn.fst).pair
        ((IsPolyTimeFn.fst.comp IsPolyTimeFn.snd).append IsPolyTimeFn.snd)).comp
        isPolyTimeFn_binCheckPosFactorWord) using 3
      simp
    exact (IsPolyTimeFn.id.pair (IsPolyTimeFn.fst.comp IsPolyTimeFn.snd |>.comp IsPolyTimeFn.snd)).comp
      (IsPolyTimeFn.listAllWithEnv hr2)
  have hCheckPAQ : IsPolyTimeFn (fun z =>
      [listAllWithEnv (fun r1 =>
        listAllWithEnv (fun r2 =>
          listAllWithEnv (fun r3 =>
            binCheckPosFactorWord (pairFst (pairFst (pairFst r3)))
              (pairSnd (pairFst (pairFst r3)) ++ pairSnd (pairFst r3) ++ pairSnd r3))
            (encodePair r2 (pairSnd (pairSnd (pairFst (pairFst r2))))))
          (encodePair (encodePair (pairFst (pairFst r1)) (pairSnd r1)) (pairSnd (pairFst r1))))
        (encodePair (encodePair (encodePair (pairFst (fw z))
          (encodePair (pairFst (pairSnd (fw z))) (pairSnd (pairSnd (fw z)))))
          (encodeList [[false], [true]])) (pairFst (pairSnd (fw z))))]) := by
    refine ((henv.pair (IsPolyTimeFn.const (encodeList [[false], [true]]))).pair hP).comp
      (IsPolyTimeFn.listAllWithEnv ?_)
    have hr3 : IsPolyTimeFn (fun r3 =>
        [binCheckPosFactorWord (pairFst (pairFst (pairFst r3)))
          (pairSnd (pairFst (pairFst r3)) ++ pairSnd (pairFst r3) ++ pairSnd r3)]) := by
      convert ((((IsPolyTimeFn.fst.comp IsPolyTimeFn.fst).comp IsPolyTimeFn.fst).pair
        ((((IsPolyTimeFn.fst.comp IsPolyTimeFn.fst).comp IsPolyTimeFn.snd).append
          (IsPolyTimeFn.fst.comp IsPolyTimeFn.snd)).append IsPolyTimeFn.snd)).comp
        isPolyTimeFn_binCheckPosFactorWord) using 3
      simp
    have hr2 : IsPolyTimeFn (fun r2 =>
        [listAllWithEnv (fun r3 =>
          binCheckPosFactorWord (pairFst (pairFst (pairFst r3)))
            (pairSnd (pairFst (pairFst r3)) ++ pairSnd (pairFst r3) ++ pairSnd r3))
          (encodePair r2 (pairSnd (pairSnd (pairFst (pairFst r2)))))]) :=
      (IsPolyTimeFn.id.pair
        (((IsPolyTimeFn.fst.comp IsPolyTimeFn.fst).comp IsPolyTimeFn.snd).comp IsPolyTimeFn.snd)).comp
        (IsPolyTimeFn.listAllWithEnv hr3)
    exact (((IsPolyTimeFn.fst.comp IsPolyTimeFn.fst).pair IsPolyTimeFn.snd).pair
      (IsPolyTimeFn.fst.comp IsPolyTimeFn.snd)).comp (IsPolyTimeFn.listAllWithEnv hr2)
  have h3a := IsPolyTimeFn.boolAnd
    (IsPolyTimeFn.boolAnd (IsPolyTimeFn.boolAnd (IsPolyTimeFn.boolAnd hw.isValidPair hPQ.isValidPair) hC.isValidList) hC.listNodup)
    (IsPolyTimeFn.boolAnd (IsPolyTimeFn.boolAnd hP.isValidList hP.listNodup) (IsPolyTimeFn.boolAnd hQ.isValidList hQ.listNodup))
  have h3b := IsPolyTimeFn.boolAnd
    (IsPolyTimeFn.boolAnd (IsPolyTimeFn.boolAnd hC_all hP_all) hQ_all)
    (IsPolyTimeFn.boolAnd (IsPolyTimeFn.boolAnd ((IsPolyTimeFn.const []).listMem hP) ((IsPolyTimeFn.const []).listMem hQ))
      (hd.listSubset hC))
  have h3c := IsPolyTimeFn.boolAnd (IsPolyTimeFn.boolAnd hCheckC hCheckPQ) hCheckPAQ
  have hRes := IsPolyTimeFn.boolAnd (IsPolyTimeFn.boolAnd (IsPolyTimeFn.boolAnd h1 h2) h3a) (IsPolyTimeFn.boolAnd h3b h3c)
  convert hRes using 2
  simp only [binPosCapCoreVerifier, Bool.and_assoc, Function.comp_def]

private lemma binCapCoreVerifier_sound (dBits lBits : List Bool) :
    (∀ cBits : List Bool, binCapCoreVerifier dBits lBits cBits = true →
      ∃ (D : List (List AB)) (L : ℕ), D ≠ [] ∧ IsCode ({w | w ∈ D} : Set (List AB)) ∧
        1 ≤ L ∧ 2 ^ L ≤ D.toFinset.card ^ 15 ∧ dBits = encodeBinDict D ∧ lBits = natToBits L ∧
        HasFMCCompletionCap L 2 (binListToFin2Set D)) ∧
    ((∃ (D : List (List AB)) (L : ℕ), D ≠ [] ∧ IsCode ({w | w ∈ D} : Set (List AB)) ∧
        1 ≤ L ∧ 2 ^ L ≤ D.toFinset.card ^ 15 ∧ dBits = encodeBinDict D ∧ lBits = natToBits L ∧
        HasFMCCompletionCap L 2 (binListToFin2Set D)) →
      ∃ cBits : List Bool, cBits.length ≤ (dBits.length ^ 15 + 1) * (2 * (15 * dBits.length) + 2) ∧
        binCapCoreVerifier dBits lBits cBits = true) := by
  constructor
  · intro cBits hv
    dsimp [binCapCoreVerifier] at hv
    simp only [Bool.and_eq_true, Bool.not_eq_true', and_assoc] at hv
    rcases hv with ⟨hvd, hne_len, hspD, hcanL, hL1, hunary_eq, h2L_le, hvc, hndC, hallC, hsub, hspC, hkraft⟩
    rcases (isValidBinDict_iff dBits).mp hvd with ⟨D, rfl⟩
    have hD_ne : D ≠ [] := by
      intro h0; subst h0
      have h0b : natToBits 0 = [] := by simp [natToBits]
      simp only [encodeBinDict, List.map_nil, listLength_listDedup_encodeList,
        List.toFinset_nil, Finset.card_empty, h0b, List.isEmpty_nil] at hne_len
      simp at hne_len
    have hD_code : IsCode ({w | w ∈ D} : Set (List AB)) := by
      rw [← isCode_image_of_monoidHom_inj encodeBinWord encodeBinWord_inj rfl (fun _ _ => List.map_append)]
      have himg : encodeBinWord '' ({w | w ∈ D} : Set (List AB)) = {b | b ∈ D.map encodeBinWord} := by
        ext b; simp
      rw [himg]
      exact (sardinasPattersonIsCode_iff_isCode _).mp hspD
    let L := bitsToNat lBits
    have hlBits_eq : lBits = natToBits L := ((isCanonicalBits_iff lBits).mp hcanL).symm
    have hL_ge1 : 1 ≤ L := of_decide_eq_true hL1
    have hL_le15 : L ≤ (unary15Bound (listDedup (encodeBinDict D))).length := by
      rw [beq_iff_eq] at hunary_eq
      have hval := congrArg bitsToNat hunary_eq
      rw [natToUnaryBounded_encodePair, unaryToNat_replicate, bitsToNat_natToBits] at hval
      have := min_le_left (unary15Bound (listDedup (encodeBinDict D))).length (bitsToNat lBits)
      omega
    have hunaryL_eq : natToUnaryBounded (encodePair (unary15Bound (listDedup (encodeBinDict D))) lBits) =
        List.replicate L true := by
      rw [natToUnaryBounded_encodePair, min_eq_right hL_le15]
    have h2L_le_D : 2 ^ L ≤ D.toFinset.card ^ 15 := by
      have h' := of_decide_eq_true h2L_le
      rw [hunaryL_eq, pow2Unary_eq, List.length_replicate, bitsToNat_natToBits] at h'
      simpa [encodeBinDict, listLength_listDedup_encodeList, encodeBinDict_toFinset_card,
        natPowConst_bits, bitsToNat_natToBits] using h'
    rcases (isValidList_iff_exists cBits).mp hvc with ⟨C_bits, rfl⟩
    have hC_nd : C_bits.Nodup := by simpa [listNodup_encodeList] using hndC
    let C : Set (List (Fin 2)) := {w | w.map fin2ToBool ∈ C_bits}
    have hC_fin : C.Finite := by
      refine Set.Finite.of_finite_image (f := List.map fin2ToBool) ?_ (List.map_injective_iff.mpr fin2ToBool_inj).injOn
      refine (List.finite_toSet C_bits).subset ?_
      rintro _ ⟨w, hw, rfl⟩; exact hw
    let C_fin : Finset (List (Fin 2)) := hC_fin.toFinset
    have hC_mem : ∀ w, w ∈ C_fin ↔ w.map fin2ToBool ∈ C_bits := fun w => hC_fin.mem_toFinset
    have hC_bij : ∀ b ∈ C_bits, ∃ w ∈ C_fin, w.map fin2ToBool = b := by
      intro b hb
      have hid : (b.map boolToFin2).map fin2ToBool = b := by
        rw [List.map_map]
        conv_rhs => rw [← List.map_id' b]
        exact List.map_congr_left fun c _ => by cases c <;> rfl
      exact ⟨b.map boolToFin2, (hC_mem _).mpr (by rw [hid]; exact hb), hid⟩
    have hC_len : ∀ w ∈ C_fin, w.length ≤ L := by
      intro w hw
      simp only [listAllWithEnv_encodeList, List.all_eq_true, decide_eq_true_eq,
        pairFst_encodePair, pairSnd_encodePair, bitsLength_eq, bitsToNat_natToBits] at hallC
      simpa using hallC _ ((hC_mem w).mp hw)
    have hC_code : IsCode (C_fin : Set (List (Fin 2))) := by
      rw [← isCode_image_of_monoidHom_inj (List.map fin2ToBool)
        (List.map_injective_iff.mpr fin2ToBool_inj) rfl (fun _ _ => List.map_append)]
      have himg : (List.map fin2ToBool) '' (C_fin : Set (List (Fin 2))) = {b | b ∈ C_bits} := by
        ext b
        simp only [Set.mem_image, Finset.mem_coe, Set.mem_ofPred_eq, hC_mem]
        exact ⟨by rintro ⟨w, hw, rfl⟩; exact hw, fun hb => by obtain ⟨w, hw, rfl⟩ := hC_bij b hb; exact ⟨w, (hC_mem w).mp hw, rfl⟩⟩
      rw [himg]
      exact (sardinasPattersonIsCode_iff_isCode C_bits).mp hspC
    have hkraft_sum : ∑ w ∈ C_fin, (2 : ℕ) ^ (L - w.length) = 2 ^ L := by
      simp only [hunaryL_eq, listMapWithEnv_encodeList, pairFst_encodePair, pairSnd_encodePair,
        listSumNat_encodeList, pow2Unary_eq, List.length_replicate, beq_iff_eq] at hkraft
      have hval := congrArg bitsToNat hkraft
      simp only [bitsToNat_natToBits] at hval
      rw [List.map_map] at hval
      rw [← hval, ← List.sum_toFinset _ hC_nd]
      have hbij_set : C_bits.toFinset = C_fin.image (List.map fin2ToBool) := by
        ext b
        simp only [List.mem_toFinset, Finset.mem_image, hC_mem]
        exact ⟨fun hb => by obtain ⟨w, hw, rfl⟩ := hC_bij b hb; exact ⟨w, (hC_mem w).mp hw, rfl⟩,
          by rintro ⟨w, hw, rfl⟩; exact hw⟩
      rw [hbij_set, Finset.sum_image (fun _ _ _ _ h => List.map_injective_iff.mpr fin2ToBool_inj h)]
      refine Finset.sum_congr rfl fun w hw => ?_
      dsimp only [Function.comp_def]
      rw [dropLen_eq_replicate, List.length_map, List.length_replicate, bitsToNat_natToBits]
    have hC_max : IsMaximalCode C := by
      have hmax' := (isMaximalCode_iff_kraftSum C_fin L hC_len).mpr ⟨hC_code, by simpa using hkraft_sum⟩
      convert hmax' using 1
      ext w; simp [C, hC_mem]
    have hDC : binListToFin2Set D ⊆ C := by
      rintro _ ⟨d, hd, rfl⟩
      simp only [C, Set.mem_ofPred_eq, List.map_map]
      have hd_map : (d.map (fin2ToBool ∘ abToFin2)) = encodeBinWord d := by
        refine List.map_congr_left fun ch _ => by cases ch <;> rfl
      rw [hd_map]
      simp only [encodeBinDict, listSubset_encodeList, decide_eq_true_eq] at hsub
      exact hsub (List.mem_map.mpr ⟨d, hd, rfl⟩)
    exact ⟨D, L, hD_ne, hD_code, hL_ge1, h2L_le_D, rfl, hlBits_eq,
      ⟨C, hC_fin, hC_max, hDC, fun w hw => hC_len w ((hC_mem w).mpr hw)⟩⟩
  · rintro ⟨D, L, hD_ne, hD_code, hL_ge1, h2L_le_D, rfl, rfl, ⟨C, hC_fin, hC_max, hDC, hC_len⟩⟩
    let C_fin : Finset (List (Fin 2)) := hC_fin.toFinset
    have hC_mem : ∀ w, w ∈ C_fin ↔ w ∈ C := fun w => hC_fin.mem_toFinset
    let C_bits := C_fin.toList.map (List.map fin2ToBool)
    have hC_nd : C_bits.Nodup := (Finset.nodup_toList C_fin).map (List.map_injective_iff.mpr fin2ToBool_inj)
    have hC_card : C_bits.length ≤ 2 ^ L := by
      rw [List.length_map, Finset.length_toList]
      simpa using finset_card_le_pow_of_isCode C_fin L (by simpa [C_fin] using hC_max.isCode)
        (fun w hw => hC_len w ((hC_mem w).mp hw))
    have hD_card1 : 1 ≤ D.toFinset.card := Finset.card_pos.mpr
      (let ⟨w, hw⟩ := List.exists_mem_of_ne_nil D hD_ne; ⟨w, List.mem_toFinset.mpr hw⟩)
    have hL_le15D : L ≤ 15 * D.toFinset.card := lt_15_mul_len_of_two_pow_le hD_card1 h2L_le_D
    have h15D_dedup_le : 15 * D.toFinset.card ≤ (unary15Bound (listDedup (encodeBinDict D))).length :=
      unary15Bound_dedup_len_ge D
    have hD_card_le_len : D.toFinset.card ≤ D.length := List.toFinset_card_le D
    have h15D_le : 15 * D.length ≤ (unary15Bound (encodeBinDict D)).length := unary15Bound_len_ge D
    have hD_le_enc : D.length ≤ (encodeBinDict D).length := by
      have := h15D_le; dsimp [unary15Bound] at this; simp only [List.length_append] at this; omega
    have hL_le_bd : L ≤ 15 * (encodeBinDict D).length := by omega
    have hw_len : (encodeList C_bits).length ≤ ((encodeBinDict D).length ^ 15 + 1) * (2 * (15 * (encodeBinDict D).length) + 2) := by
      rw [encodeList_length]
      have hsum_le : (C_bits.map (fun b => 2 * b.length + 2)).sum ≤
          C_bits.length * (2 * (15 * (encodeBinDict D).length) + 2) :=
        list_sum_map_le C_bits _ _ fun b hb => by
          rcases List.mem_map.mp hb with ⟨w, hw, rfl⟩
          have hwL := hC_len w ((hC_mem w).mp (Finset.mem_toList.mp hw))
          rw [List.length_map]
          omega
      have hC_pow : C_bits.length ≤ (encodeBinDict D).length ^ 15 + 1 :=
        le_trans hC_card (le_trans h2L_le_D
          (le_trans (Nat.pow_le_pow_left (le_trans hD_card_le_len hD_le_enc) 15) (by omega)))
      exact le_trans hsum_le (Nat.mul_le_mul_right _ hC_pow)
    refine ⟨encodeList C_bits, hw_len, ?_⟩
    have hunaryL_eq : natToUnaryBounded (encodePair (unary15Bound (listDedup (encodeBinDict D))) (natToBits L)) =
        List.replicate L true := by
      rw [natToUnaryBounded_encodePair, bitsToNat_natToBits, min_eq_right (le_trans hL_le15D h15D_dedup_le)]
    dsimp [binCapCoreVerifier]
    simp only [Bool.and_eq_true, Bool.not_eq_true', and_assoc]
    refine ⟨(isValidBinDict_iff _).mpr ⟨D, rfl⟩, ?_, ?_, (isCanonicalBits_iff _).mpr (by simp [bitsToNat_natToBits]),
      decide_eq_true (by simpa [bitsToNat_natToBits] using hL_ge1), ?_, ?_,
      (isValidList_iff_exists _).mpr ⟨C_bits, rfl⟩, by simpa [listNodup_encodeList] using hC_nd, ?_, ?_, ?_, ?_⟩
    · simp only [encodeBinDict, listLength_listDedup_encodeList, encodeBinDict_toFinset_card,
        List.isEmpty_eq_false_iff]
      intro h0
      have hval := congrArg bitsToNat h0
      simp only [bitsToNat_natToBits, bitsToNat] at hval
      omega
    · rw [encodeBinDict, sardinasPattersonIsCode_iff_isCode]
      have himg : {b | b ∈ D.map encodeBinWord} = encodeBinWord '' ({w | w ∈ D} : Set (List AB)) := by
        ext b; simp
      rw [himg]
      exact (isCode_image_of_monoidHom_inj encodeBinWord encodeBinWord_inj rfl (fun _ _ => List.map_append) _).mpr hD_code
    · simp [hunaryL_eq, unaryToNat_replicate]
    · rw [hunaryL_eq, pow2Unary_eq, List.length_replicate, bitsToNat_natToBits]
      simpa [encodeBinDict, listLength_listDedup_encodeList, encodeBinDict_toFinset_card,
        natPowConst_bits, bitsToNat_natToBits] using decide_eq_true h2L_le_D
    · simp only [listAllWithEnv_encodeList, List.all_eq_true, decide_eq_true_eq,
        pairFst_encodePair, pairSnd_encodePair, bitsLength_eq, bitsToNat_natToBits, C_bits, List.mem_map]
      rintro _ ⟨w, hw, rfl⟩
      simpa using hC_len w ((hC_mem w).mp (Finset.mem_toList.mp hw))
    · simp only [encodeBinDict, listSubset_encodeList, decide_eq_true_eq, List.subset_def, C_bits, List.mem_map,
        Finset.mem_toList, hC_mem]
      rintro _ ⟨d, hd, rfl⟩
      refine ⟨d.map abToFin2, hDC ⟨d, hd, rfl⟩, ?_⟩
      simp only [encodeBinWord, List.map_map]
      exact List.map_congr_left fun ch _ => by cases ch <;> rfl
    · rw [sardinasPattersonIsCode_iff_isCode]
      have himg : ({b | b ∈ C_bits} : Set (List Bool)) = (List.map fin2ToBool) '' C := by
        ext b
        simp only [Set.mem_ofPred_eq, Set.mem_image, C_bits, List.mem_map, Finset.mem_toList, hC_mem]
      rw [himg]
      exact (isCode_image_of_monoidHom_inj (List.map fin2ToBool)
        (List.map_injective_iff.mpr fin2ToBool_inj) rfl (fun _ _ => List.map_append) C).mpr hC_max.isCode
    · rw [hunaryL_eq, listMapWithEnv_encodeList]
      simp only [pairFst_encodePair, pairSnd_encodePair, listSumNat_encodeList, pow2Unary_eq,
        List.length_replicate, beq_iff_eq]
      congr 1
      have hkraft := (isMaximalCode_iff_kraftSum C_fin L (fun w hw => hC_len w ((hC_mem w).mp hw))).mp
        (by simpa [C_fin] using hC_max) |>.2
      simp only [Fintype.card_fin] at hkraft
      rw [← hkraft]
      have hm : (List.map bitsToNat (List.map (fun x => natToBits (2 ^ (dropLen x (List.replicate L true)).length)) C_bits)) =
          (C_fin.toList.map (fun w => 2 ^ (L - w.length))) := by
        dsimp [C_bits]
        rw [List.map_map, List.map_map]
        refine List.map_congr_left fun w _ => ?_
        simp [dropLen_eq_replicate, bitsToNat_natToBits]
      rw [hm, ← List.sum_toFinset _ (Finset.nodup_toList C_fin)]
      refine Finset.sum_congr (by ext x; simp) fun _ _ => rfl

private lemma binPosCapCoreVerifier_sound (dBits lBits : List Bool) :
    (∀ w : List Bool, binPosCapCoreVerifier dBits lBits w = true →
      ∃ (D : List (List AB)) (L : ℕ), D ≠ [] ∧ IsCode ({w | w ∈ D} : Set (List AB)) ∧
        1 ≤ L ∧ 2 ^ L ≤ D.toFinset.card ^ 15 ∧ dBits = encodeBinDict D ∧ lBits = natToBits L ∧
        HasPosFMCCompletionCap L 2 (binListToFin2Set D)) ∧
    ((∃ (D : List (List AB)) (L : ℕ), D ≠ [] ∧ IsCode ({w | w ∈ D} : Set (List AB)) ∧
        1 ≤ L ∧ 2 ^ L ≤ D.toFinset.card ^ 15 ∧ dBits = encodeBinDict D ∧ lBits = natToBits L ∧
        HasPosFMCCompletionCap L 2 (binListToFin2Set D)) →
      ∃ w : List Bool, w.length ≤ 10 * ((dBits.length ^ 15 + 1) * (2 * (15 * dBits.length) + 2)) + 10 ∧
        binPosCapCoreVerifier dBits lBits w = true) := by
  constructor
  · intro w hv
    unfold binPosCapCoreVerifier at hv
    simp only [Bool.and_eq_true, Bool.not_eq_true', and_assoc] at hv
    rcases hv with ⟨hvd, hne_len, hspD, hcanL, hL1, hunary_eq, h2L_le,
      hvw, hvpq, hvC, hndC, hvP, hndP, hvQ, hndQ, hallC, hallP, hallQ,
      hmemP, hmemQ, hsub, hchkC, hchkPQ, hchkPAQ⟩
    rcases (isValidBinDict_iff dBits).mp hvd with ⟨D, rfl⟩
    have hD_ne : D ≠ [] := by
      intro h0; subst h0
      have h0b : natToBits 0 = [] := by simp [natToBits]
      simp only [encodeBinDict, List.map_nil, listLength_listDedup_encodeList,
        List.toFinset_nil, Finset.card_empty, h0b, List.isEmpty_nil] at hne_len
      simp at hne_len
    have hD_code : IsCode ({w | w ∈ D} : Set (List AB)) := by
      rw [← isCode_image_of_monoidHom_inj encodeBinWord encodeBinWord_inj rfl (fun _ _ => List.map_append)]
      have himg : encodeBinWord '' ({w | w ∈ D} : Set (List AB)) = {b | b ∈ D.map encodeBinWord} := by
        ext b; simp
      rw [himg]
      exact (sardinasPattersonIsCode_iff_isCode _).mp hspD
    let L := bitsToNat lBits
    have hlBits_eq : lBits = natToBits L := ((isCanonicalBits_iff lBits).mp hcanL).symm
    have hL_ge1 : 1 ≤ L := of_decide_eq_true hL1
    have hL_le15 : L ≤ (unary15Bound (listDedup (encodeBinDict D))).length := by
      rw [beq_iff_eq] at hunary_eq
      have hval := congrArg bitsToNat hunary_eq
      rw [natToUnaryBounded_encodePair, unaryToNat_replicate, bitsToNat_natToBits] at hval
      have := min_le_left (unary15Bound (listDedup (encodeBinDict D))).length (bitsToNat lBits)
      omega
    have hunaryL_eq : natToUnaryBounded (encodePair (unary15Bound (listDedup (encodeBinDict D))) lBits) =
        List.replicate L true := by
      rw [natToUnaryBounded_encodePair, min_eq_right hL_le15]
    have h2L_le_D : 2 ^ L ≤ D.toFinset.card ^ 15 := by
      have h' := of_decide_eq_true h2L_le
      rw [hunaryL_eq, pow2Unary_eq, List.length_replicate, bitsToNat_natToBits] at h'
      simpa [encodeBinDict, listLength_listDedup_encodeList, encodeBinDict_toFinset_card,
        natPowConst_bits, bitsToNat_natToBits] using h'
    rcases (isValidPair_iff_exists w).mp hvw with ⟨wC, wPQ, rfl⟩
    rcases (isValidPair_iff_exists wPQ).mp (by simpa using hvpq) with ⟨wP, wQ, rfl⟩
    simp only [pairFst_encodePair, pairSnd_encodePair] at hvC hndC hvP hndP hvQ hndQ hallC hallP hallQ hmemP hmemQ hsub hchkC hchkPQ hchkPAQ
    rcases (isValidList_iff_exists wC).mp hvC with ⟨C_bits, rfl⟩
    rcases (isValidList_iff_exists wP).mp hvP with ⟨P_bits, rfl⟩
    rcases (isValidList_iff_exists wQ).mp hvQ with ⟨Q_bits, rfl⟩
    have liftBin : ∀ L_bits : List (List Bool),
        ∃ S : Finset (List (Fin 2)), (∀ u, u ∈ S ↔ u.map fin2ToBool ∈ L_bits) ∧
          (∀ b ∈ L_bits, ∃ u ∈ S, u.map fin2ToBool = b) := by
      intro L_bits
      let S_set : Set (List (Fin 2)) := {u | u.map fin2ToBool ∈ L_bits}
      have hfin : S_set.Finite := by
        refine Set.Finite.of_finite_image (f := List.map fin2ToBool) ?_
          (List.map_injective_iff.mpr fin2ToBool_inj).injOn
        refine (List.finite_toSet L_bits).subset ?_
        rintro _ ⟨u, hu, rfl⟩; exact hu
      refine ⟨hfin.toFinset, fun u => hfin.mem_toFinset, fun b hb => ?_⟩
      have hid : (b.map boolToFin2).map fin2ToBool = b := by
        rw [List.map_map]
        conv_rhs => rw [← List.map_id' b]
        exact List.map_congr_left fun c _ => by cases c <;> rfl
      exact ⟨b.map boolToFin2, hfin.mem_toFinset.mpr (by dsimp [S_set]; rw [hid]; exact hb), hid⟩
    obtain ⟨C_fin, hC_mem, hC_bij⟩ := liftBin C_bits
    obtain ⟨P_fin, hP_mem, hP_bij⟩ := liftBin P_bits
    obtain ⟨Q_fin, hQ_mem, hQ_bij⟩ := liftBin Q_bits
    have hC_nd : C_bits.Nodup := by simpa [listNodup_encodeList] using hndC
    have hP_nd : P_bits.Nodup := by simpa [listNodup_encodeList] using hndP
    have hQ_nd : Q_bits.Nodup := by simpa [listNodup_encodeList] using hndQ
    have hP_nil : [] ∈ P_fin := (hP_mem []).mpr (by simpa [listMem_encodeList] using hmemP)
    have hQ_nil : [] ∈ Q_fin := (hQ_mem []).mpr (by simpa [listMem_encodeList] using hmemQ)
    simp only [listAllWithEnv_encodeList, List.all_eq_true, Bool.and_eq_true, Bool.not_eq_true',
      List.isEmpty_eq_false_iff, decide_eq_true_eq, pairFst_encodePair, pairSnd_encodePair,
      bitsLength_eq, bitsToNat_natToBits] at hallC hallP hallQ
    have hC_nil : [] ∉ (C_fin : Set (List (Fin 2))) := by
      intro h0
      have hne := (hallC [] ((hC_mem []).mp h0)).1
      exact hne rfl
    have hC_len : ∀ u ∈ (C_fin : Set (List (Fin 2))), u.length ≤ L := by
      intro u hu
      simpa using (hallC _ ((hC_mem u).mp hu)).2
    have hDC : binListToFin2Set D ⊆ (C_fin : Set (List (Fin 2))) := by
      rintro _ ⟨d, hd, rfl⟩
      simp only [Finset.mem_coe, hC_mem, List.map_map]
      have hd_map : d.map (fin2ToBool ∘ abToFin2) = encodeBinWord d :=
        List.map_congr_left fun ch _ => by cases ch <;> rfl
      rw [hd_map]
      simp only [encodeBinDict, listSubset_encodeList, decide_eq_true_eq] at hsub
      exact hsub (List.mem_map.mpr ⟨d, hd, rfl⟩)
    have count_eq_toList : ∀ (S : Finset (List (Fin 2))) (S_bits : List (List Bool)),
        S_bits.Nodup → (∀ u, u ∈ S ↔ u.map fin2ToBool ∈ S_bits) →
        (∀ b ∈ S_bits, ∃ u ∈ S, u.map fin2ToBool = b) →
        ∀ (p : List Bool → Bool),
          (List.filter p S_bits).length = (List.filter p (S.toList.map (List.map fin2ToBool))).length := by
      intro S S_bits hS_nd hS_mem hS_bij p
      rw [← List.toFinset_card_of_nodup (hS_nd.filter p),
          ← List.toFinset_card_of_nodup (((Finset.nodup_toList S).map (List.map_injective_iff.mpr fin2ToBool_inj)).filter p)]
      congr 1
      ext b
      simp only [List.mem_toFinset, List.mem_filter, List.mem_map, Finset.mem_toList]
      constructor
      · rintro ⟨hb, hp⟩; obtain ⟨u, hu, rfl⟩ := hS_bij b hb; exact ⟨⟨u, hu, rfl⟩, hp⟩
      · rintro ⟨⟨u, hu, rfl⟩, hp⟩; exact ⟨(hS_mem u).mp hu, hp⟩
    have hchk_sound : ∀ u : List (Fin 2), u ≠ [] →
        binCheckPosFactorWord (encodePair (encodeList C_bits) (encodePair (encodeList P_bits) (encodeList Q_bits)))
          (u.map fin2ToBool) = true →
        ((FPS.char (C_fin : Set (List (Fin 2))) : FPS (Fin 2) ℤ) - 1).coeff u =
          ((FPS.char (P_fin : Set (List (Fin 2))) : FPS (Fin 2) ℤ) *
            (FPS.alpha (Fin 2) - 1) * FPS.char (Q_fin : Set (List (Fin 2)))).coeff u := by
      intro u hu_ne hchk
      dsimp [binCheckPosFactorWord] at hchk
      simp only [pairFst_encodePair, pairSnd_encodePair, Bool.or_eq_true, beq_iff_eq] at hchk
      rcases hchk with hemp | heq
      · simp [hu_ne] at hemp
      · have hval := congrArg bitsToNat heq
        simp only [bitsToNat_natToBits] at hval
        have hpos_b : bitsToNat (binPosCountWordBits (encodeList Q_bits) (u.map fin2ToBool) (encodeList P_bits)) =
            posCountPQ P_fin Q_fin u := by
          unfold binPosCountWordBits
          rw [listCountWithEnv_encodeList, bitsToNat_natToBits, List.countP_eq_length_filter]
          have hQ_mem_eq : ∀ x, listMem x (encodeList Q_bits) =
              listMem x (encodeList (Q_fin.toList.map (List.map fin2ToBool))) := by
            intro x
            rw [listMem_encodeList, listMem_encodeList, decide_eq_decide]
            simp only [List.mem_map, Finset.mem_toList, hQ_mem]
            exact ⟨fun hx => by obtain ⟨q, hq, rfl⟩ := hQ_bij x hx; exact ⟨q, (hQ_mem q).mp hq, rfl⟩,
              by rintro ⟨q, hq, rfl⟩; exact hq⟩
          have hp_congr : ∀ x,
              binPosCountPred (encodePair (encodePair (encodeList Q_bits) (u.map fin2ToBool)) x) =
              binPosCountPred (encodePair (encodePair (encodeList (Q_fin.toList.map (List.map fin2ToBool))) (u.map fin2ToBool)) x) := by
            intro x; unfold binPosCountPred; simp only [pairFst_encodePair, pairSnd_encodePair]; rw [hQ_mem_eq]
          rw [List.filter_congr fun x _ => hp_congr x, count_eq_toList P_fin P_bits hP_nd hP_mem hP_bij,
            ← List.countP_eq_length_filter]
          have h_eq := binPosCountWordBits_eq P_fin Q_fin u
          unfold binPosCountWordBits at h_eq
          rw [listCountWithEnv_encodeList, bitsToNat_natToBits] at h_eq
          exact h_eq
        have hneg_b : bitsToNat (binNegCountWordBits (encodeList Q_bits) (u.map fin2ToBool) (encodeList P_bits)) =
            negCountPQ P_fin Q_fin u := by
          unfold binNegCountWordBits
          rw [listCountWithEnv_encodeList, bitsToNat_natToBits, List.countP_eq_length_filter]
          have hQ_mem_eq : ∀ x, listMem x (encodeList Q_bits) =
              listMem x (encodeList (Q_fin.toList.map (List.map fin2ToBool))) := by
            intro x
            rw [listMem_encodeList, listMem_encodeList, decide_eq_decide]
            simp only [List.mem_map, Finset.mem_toList, hQ_mem]
            exact ⟨fun hx => by obtain ⟨q, hq, rfl⟩ := hQ_bij x hx; exact ⟨q, (hQ_mem q).mp hq, rfl⟩,
              by rintro ⟨q, hq, rfl⟩; exact hq⟩
          have hp_congr : ∀ x,
              binNegCountPred (encodePair (encodePair (encodeList Q_bits) (u.map fin2ToBool)) x) =
              binNegCountPred (encodePair (encodePair (encodeList (Q_fin.toList.map (List.map fin2ToBool))) (u.map fin2ToBool)) x) := by
            intro x; unfold binNegCountPred; simp only [pairFst_encodePair, pairSnd_encodePair]; rw [hQ_mem_eq]
          rw [List.filter_congr fun x _ => hp_congr x, count_eq_toList P_fin P_bits hP_nd hP_mem hP_bij,
            ← List.countP_eq_length_filter]
          have h_eq := binNegCountWordBits_eq P_fin Q_fin u
          unfold binNegCountWordBits at h_eq
          rw [listCountWithEnv_encodeList, bitsToNat_natToBits] at h_eq
          exact h_eq
        have hmemC_eq : listMem (u.map fin2ToBool) (encodeList C_bits) = decide (u ∈ C_fin) := by
          rw [listMem_encodeList]
          exact decide_eq_decide.mpr (hC_mem u).symm
        rw [hpos_b, hneg_b, hmemC_eq] at hval
        rw [sub_coeff, one_coeff, FPS.char_coeff, posFactor_coeff_eq]
        simp only [hu_ne, ↓reduceIte, sub_zero, Finset.mem_coe]
        by_cases huC : u ∈ C_fin
        · simp only [huC, ↓reduceIte, decide_true] at hval ⊢
          have : bitsToNat [true] = 1 := by simp [bitsToNat]
          omega
        · simp only [huC, ↓reduceIte, decide_false, Bool.false_eq_true] at hval ⊢
          have hb0 : bitsToNat ([] : List Bool) = 0 := rfl
          rw [hb0] at hval
          omega
    have hfac : (FPS.char (C_fin : Set (List (Fin 2))) : FPS (Fin 2) ℤ) - 1 =
        (FPS.char (P_fin : Set (List (Fin 2))) : FPS (Fin 2) ℤ) *
          (FPS.alpha (Fin 2) - 1) * FPS.char (Q_fin : Set (List (Fin 2))) := by
      ext u
      by_cases hu_nil : u = []
      · subst hu_nil
        rw [sub_coeff, one_coeff, FPS.char_coeff, posFactor_coeff_eq]
        have hC0' : ([] : List (Fin 2)) ∉ (C_fin : Set (List (Fin 2))) := hC_nil
        simp only [Finset.mem_coe] at hC0'
        have hpos0 : posCountPQ P_fin Q_fin [] = 0 := by simp [posCountPQ]
        have hneg1 : negCountPQ P_fin Q_fin [] = 1 := by
          rw [negCountPQ, Finset.card_eq_one]
          refine ⟨[], Finset.eq_singleton_iff_unique_mem.mpr ⟨by simp [hP_nil, hQ_nil], ?_⟩⟩
          intro p hp; simp only [Finset.mem_filter] at hp; exact List.prefix_nil.mp hp.2.1
        simp [hC0', hpos0, hneg1]
      · by_cases huC : u ∈ C_fin
        · apply hchk_sound u hu_nil
          simp only [listAllWithEnv_encodeList, List.all_eq_true, pairFst_encodePair,
            pairSnd_encodePair] at hchkC
          exact hchkC _ ((hC_mem u).mp huC)
        · by_cases huPQ : ∃ p ∈ P_fin, ∃ q ∈ Q_fin, u = p ++ q
          · rcases huPQ with ⟨p, hp, q, hq, rfl⟩
            apply hchk_sound (p ++ q) hu_nil
            simp only [listAllWithEnv_encodeList, List.all_eq_true, pairFst_encodePair,
              pairSnd_encodePair] at hchkPQ
            rw [List.map_append]
            exact hchkPQ _ ((hP_mem p).mp hp) _ ((hQ_mem q).mp hq)
          · by_cases huPAQ : ∃ p ∈ P_fin, ∃ a : Fin 2, ∃ q ∈ Q_fin, u = p ++ [a] ++ q
            · rcases huPAQ with ⟨p, hp, a, q, hq, rfl⟩
              apply hchk_sound (p ++ [a] ++ q) hu_nil
              rw [listAllWithEnv_encodeList, List.all_eq_true] at hchkPAQ
              have h1 := hchkPAQ _ ((hP_mem p).mp hp)
              simp only [pairFst_encodePair, pairSnd_encodePair] at h1
              rw [listAllWithEnv_encodeList, List.all_eq_true] at h1
              have ha_mem : [fin2ToBool a] ∈ ([[false], [true]] : List (List Bool)) := by
                fin_cases a <;> simp [fin2ToBool, fin2ToAB, abToBool]
              have h2 := h1 [fin2ToBool a] ha_mem
              simp only [pairFst_encodePair, pairSnd_encodePair] at h2
              rw [listAllWithEnv_encodeList, List.all_eq_true] at h2
              have h3 := h2 _ ((hQ_mem q).mp hq)
              simp only [pairFst_encodePair, pairSnd_encodePair] at h3
              simpa [List.map_append, List.append_assoc] using h3
            · rw [sub_coeff, one_coeff, FPS.char_coeff, posFactor_coeff_eq]
              have take_eq_of_prefix : ∀ {x y : List (Fin 2)}, x <+: y → y.take x.length = x := by
                rintro x y ⟨t, rfl⟩; simp
              have hpos0 : posCountPQ P_fin Q_fin u = 0 := by
                rw [posCountPQ, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
                intro p hp hcond
                apply huPAQ
                cases hdrop : u.drop p.length with
                | nil => exact absurd hdrop hcond.2.1
                | cons a q =>
                  refine ⟨p, hp, a, q, by simpa [hdrop] using hcond.2.2, ?_⟩
                  have hpre := take_eq_of_prefix hcond.1
                  have hrec : u.take p.length ++ u.drop p.length = u := List.take_append_drop p.length u
                  rw [hpre, hdrop] at hrec
                  simpa [List.append_assoc] using hrec.symm
              have hneg0 : negCountPQ P_fin Q_fin u = 0 := by
                rw [negCountPQ, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
                intro p hp hcond
                apply huPQ
                refine ⟨p, hp, u.drop p.length, hcond.2, ?_⟩
                have hpre := take_eq_of_prefix hcond.1
                have hrec : u.take p.length ++ u.drop p.length = u := List.take_append_drop p.length u
                rw [hpre] at hrec
                exact hrec.symm
              simp [hu_nil, huC, hpos0, hneg0]
    have hws : BoundedCodeFactors.wsSub (BoundedCodeFactors.wsChar (C_fin : Set (List (Fin 2))))
          BoundedCodeFactors.wsOne =
        BoundedCodeFactors.wsMul (FPS.char (P_fin : Set (List (Fin 2))) : FPS (Fin 2) ℤ).coeff
          (BoundedCodeFactors.wsMul
            (BoundedCodeFactors.wsSub (BoundedCodeFactors.wsAlpha (Fin 2)) BoundedCodeFactors.wsOne)
            (FPS.char (Q_fin : Set (List (Fin 2))) : FPS (Fin 2) ℤ).coeff) := by
      funext u
      have hc := congrArg (fun f : FPS (Fin 2) ℤ => f.coeff u) hfac
      rw [mul_assoc] at hc
      exact hc
    have hP_fin_supp : (BoundedCodeFactors.wsSupport
        (FPS.char (P_fin : Set (List (Fin 2))) : FPS (Fin 2) ℤ).coeff).Finite := by
      change (BoundedCodeFactors.wsSupport (BoundedCodeFactors.wsChar (P_fin : Set (List (Fin 2))))).Finite
      rw [BoundedCodeFactors.wsSupport_wsChar]
      exact P_fin.finite_toSet
    have hQ_fin_supp : (BoundedCodeFactors.wsSupport
        (FPS.char (Q_fin : Set (List (Fin 2))) : FPS (Fin 2) ℤ).coeff).Finite := by
      change (BoundedCodeFactors.wsSupport (BoundedCodeFactors.wsChar (Q_fin : Set (List (Fin 2))))).Finite
      rw [BoundedCodeFactors.wsSupport_wsChar]
      exact Q_fin.finite_toSet
    obtain ⟨hC_fin, hC_max, _⟩ :=
      ReutenauerFactorization.reutenauer_converse_char hC_nil hP_fin_supp hQ_fin_supp hws
    exact ⟨D, L, hD_ne, hD_code, hL_ge1, h2L_le_D, rfl, hlBits_eq,
      ⟨(C_fin : Set (List (Fin 2))), hC_fin, hC_max, hDC, hC_len, P_fin, Q_fin,
        hP_nil, hQ_nil, hfac⟩⟩
  · rintro ⟨D, L, hD_ne, hD_code, hL_ge1, h2L_le_D, rfl, rfl,
      ⟨C, hC_fin, hC_max, hDC, hC_len, P, Q, hP_nil, hQ_nil, hfac⟩⟩
    let C_fin : Finset (List (Fin 2)) := hC_fin.toFinset
    have hC_mem : ∀ w, w ∈ C_fin ↔ w ∈ C := fun w => hC_fin.mem_toFinset
    have hPQ_len := pos_factor_degree_bound hP_nil hQ_nil hfac hC_len
    have hP_len : ∀ p ∈ P, p.length ≤ L := fun p hp => by have := hPQ_len p hp [] hQ_nil; omega
    have hQ_len : ∀ q ∈ Q, q.length ≤ L := fun q hq => by have := hPQ_len [] hP_nil q hq; omega
    have hD_card1 : 1 ≤ D.toFinset.card := Finset.card_pos.mpr
      (let ⟨w, hw⟩ := List.exists_mem_of_ne_nil D hD_ne; ⟨w, List.mem_toFinset.mpr hw⟩)
    have hL_le15D : L ≤ 15 * D.toFinset.card := lt_15_mul_len_of_two_pow_le hD_card1 h2L_le_D
    have h15D_dedup_le : 15 * D.toFinset.card ≤ (unary15Bound (listDedup (encodeBinDict D))).length :=
      unary15Bound_dedup_len_ge D
    have hD_card_le_len : D.toFinset.card ≤ D.length := List.toFinset_card_le D
    have h15D_le : 15 * D.length ≤ (unary15Bound (encodeBinDict D)).length := unary15Bound_len_ge D
    have hD_le_enc : D.length ≤ (encodeBinDict D).length := by
      have := h15D_le; dsimp [unary15Bound] at this; simp only [List.length_append] at this; omega
    have hset_bound : ∀ S : Finset (List (Fin 2)), (∀ u ∈ S, u.length ≤ L) →
        S.card < 2 ^ (L + 1) →
        (encodeList (S.toList.map (List.map fin2ToBool))).length ≤
          2 * (((encodeBinDict D).length ^ 15 + 1) * (2 * (15 * (encodeBinDict D).length) + 2)) := by
      intro S hSL hScard
      let S_bits := S.toList.map (List.map fin2ToBool)
      rw [encodeList_length]
      have hsum_le : (S_bits.map (fun b => 2 * b.length + 2)).sum ≤
          S_bits.length * (2 * (15 * (encodeBinDict D).length) + 2) :=
        list_sum_map_le S_bits _ _ fun b hb => by
          rcases List.mem_map.mp hb with ⟨u, hu, rfl⟩
          have huL := hSL u (Finset.mem_toList.mp hu)
          rw [List.length_map]
          omega
      have hcard_le : S_bits.length ≤ 2 * ((encodeBinDict D).length ^ 15 + 1) := by
        have hlen_eq : S_bits.length = S.card := by simp [S_bits, Finset.length_toList]
        rw [hlen_eq]
        have h2pow : 2 ^ (L + 1) = 2 * 2 ^ L := by ring
        have hpow_le : 2 ^ L ≤ (encodeBinDict D).length ^ 15 :=
          le_trans h2L_le_D (Nat.pow_le_pow_left (le_trans hD_card_le_len hD_le_enc) 15)
        omega
      have hle' := le_trans hsum_le (Nat.mul_le_mul_right _ hcard_le)
      linarith
    let C_bits := C_fin.toList.map (List.map fin2ToBool)
    let P_bits := P.toList.map (List.map fin2ToBool)
    let Q_bits := Q.toList.map (List.map fin2ToBool)
    let w := encodePair (encodeList C_bits) (encodePair (encodeList P_bits) (encodeList Q_bits))
    have hC_card : C_fin.card < 2 ^ (L + 1) := by
      have hle := finset_card_le_pow_of_isCode C_fin L (by simpa [C_fin] using hC_max.isCode)
        (fun u hu => hC_len u ((hC_mem u).mp hu))
      simp only [Fintype.card_fin] at hle
      have hpow : 2 ^ L < 2 ^ (L + 1) := Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self L)
      omega
    have hP_card : P.card < 2 ^ (L + 1) := by
      have h1 := finset_card_lt_two_pow_of_len_lt
        (P := P.image (List.map fin2ToBool)) (L := L) (fun u hu => by
          rcases Finset.mem_image.mp hu with ⟨p, hp, rfl⟩
          have := hPQ_len p hp [] hQ_nil; rw [List.length_map]; omega)
      rw [Finset.card_image_of_injective _ (List.map_injective_iff.mpr fin2ToBool_inj)] at h1
      have hpow : 2 ^ L < 2 ^ (L + 1) := Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self L)
      omega
    have hQ_card : Q.card < 2 ^ (L + 1) := by
      have h1 := finset_card_lt_two_pow_of_len_lt
        (P := Q.image (List.map fin2ToBool)) (L := L) (fun u hu => by
          rcases Finset.mem_image.mp hu with ⟨q, hq, rfl⟩
          have := hPQ_len [] hP_nil q hq; rw [List.length_map]; omega)
      rw [Finset.card_image_of_injective _ (List.map_injective_iff.mpr fin2ToBool_inj)] at h1
      have hpow : 2 ^ L < 2 ^ (L + 1) := Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self L)
      omega
    have hw_len : w.length ≤ 10 * (((encodeBinDict D).length ^ 15 + 1) * (2 * (15 * (encodeBinDict D).length) + 2)) + 10 := by
      have hC_b := hset_bound C_fin (fun u hu => hC_len u ((hC_mem u).mp hu)) hC_card
      have hP_b := hset_bound P hP_len hP_card
      have hQ_b := hset_bound Q hQ_len hQ_card
      have hw_eq : w.length = 2 * (encodeList C_bits).length + 1 +
          (2 * (encodeList P_bits).length + 1 + (encodeList Q_bits).length) := by
        dsimp [w]
        rw [encodePair_length, encodePair_length]
      dsimp [C_bits, P_bits, Q_bits] at hC_b hP_b hQ_b hw_eq ⊢
      omega
    refine ⟨w, hw_len, ?_⟩
    have hunaryL_eq : natToUnaryBounded (encodePair (unary15Bound (listDedup (encodeBinDict D))) (natToBits L)) =
        List.replicate L true := by
      rw [natToUnaryBounded_encodePair, bitsToNat_natToBits, min_eq_right (le_trans hL_le15D h15D_dedup_le)]
    have hcheck_fn : ∀ u : List (Fin 2),
        binCheckPosFactorWord (encodePair (encodeList C_bits) (encodePair (encodeList P_bits) (encodeList Q_bits)))
          (u.map fin2ToBool) = true := by
      classical
      intro u
      dsimp [binCheckPosFactorWord]
      simp only [pairFst_encodePair, pairSnd_encodePair, Bool.or_eq_true]
      by_cases hu : u = []
      · left; subst hu; simp
      · right
        rw [beq_iff_eq]
        have hcoeff := congrArg (fun f : FPS (Fin 2) ℤ => f.coeff u) hfac
        rw [sub_coeff, one_coeff, posFactor_coeff_eq, FPS.char_coeff] at hcoeff
        simp only [hu, ↓reduceIte, sub_zero] at hcoeff
        have hmemC : listMem (u.map fin2ToBool) (encodeList C_bits) = decide (u ∈ C) := by
          rw [listMem_encodeList]
          simp only [C_bits, List.mem_map, Finset.mem_toList, hC_mem]
          rw [decide_eq_decide]
          exact ⟨by rintro ⟨v, hv, hve⟩; rwa [← List.map_injective_iff.mpr fin2ToBool_inj hve],
            fun huC => ⟨u, huC, rfl⟩⟩
        rw [hmemC]
        have hpos_val := binPosCountWordBits_eq P Q u
        have hneg_val := binNegCountWordBits_eq P Q u
        have hpos_nat : binPosCountWordBits (encodeList Q_bits) (u.map fin2ToBool) (encodeList P_bits) =
            natToBits (posCountPQ P Q u) := by
          rw [← hpos_val]
          unfold binPosCountWordBits
          rw [listCountWithEnv_encodeList, bitsToNat_natToBits]
        rw [hpos_nat]
        rw [hneg_val]
        congr 1
        by_cases huC : u ∈ C
        · simp only [huC, ↓reduceIte, decide_true] at hcoeff ⊢
          have : bitsToNat [true] = 1 := by simp [bitsToNat]
          omega
        · simp only [huC, ↓reduceIte, decide_false, Bool.false_eq_true] at hcoeff ⊢
          have hb0 : bitsToNat ([] : List Bool) = 0 := rfl
          rw [hb0]
          omega
    unfold binPosCapCoreVerifier
    simp only [Bool.and_eq_true, Bool.not_eq_true', and_assoc, w, pairFst_encodePair, pairSnd_encodePair]
    refine ⟨(isValidBinDict_iff _).mpr ⟨D, rfl⟩, ?_, ?_, (isCanonicalBits_iff _).mpr (by simp [bitsToNat_natToBits]),
      decide_eq_true (by simpa [bitsToNat_natToBits] using hL_ge1), ?_, ?_,
      (isValidPair_iff_exists _).mpr ⟨_, _, rfl⟩, (isValidPair_iff_exists _).mpr ⟨_, _, rfl⟩,
      (isValidList_iff_exists _).mpr ⟨C_bits, rfl⟩,
      by simpa [listNodup_encodeList] using (Finset.nodup_toList C_fin).map (List.map_injective_iff.mpr fin2ToBool_inj),
      (isValidList_iff_exists _).mpr ⟨P_bits, rfl⟩,
      by simpa [listNodup_encodeList] using (Finset.nodup_toList P).map (List.map_injective_iff.mpr fin2ToBool_inj),
      (isValidList_iff_exists _).mpr ⟨Q_bits, rfl⟩,
      by simpa [listNodup_encodeList] using (Finset.nodup_toList Q).map (List.map_injective_iff.mpr fin2ToBool_inj),
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [encodeBinDict, listLength_listDedup_encodeList, encodeBinDict_toFinset_card,
        List.isEmpty_eq_false_iff]
      intro h0
      have hval := congrArg bitsToNat h0
      simp only [bitsToNat_natToBits, bitsToNat] at hval
      omega
    · rw [encodeBinDict, sardinasPattersonIsCode_iff_isCode]
      have himg : {b | b ∈ D.map encodeBinWord} = encodeBinWord '' ({w | w ∈ D} : Set (List AB)) := by
        ext b; simp
      rw [himg]
      exact (isCode_image_of_monoidHom_inj encodeBinWord encodeBinWord_inj rfl (fun _ _ => List.map_append) _).mpr hD_code
    · simp [hunaryL_eq, unaryToNat_replicate]
    · rw [hunaryL_eq, pow2Unary_eq, List.length_replicate, bitsToNat_natToBits]
      simpa [encodeBinDict, listLength_listDedup_encodeList, encodeBinDict_toFinset_card,
        natPowConst_bits, bitsToNat_natToBits] using decide_eq_true h2L_le_D
    · simp only [listAllWithEnv_encodeList, List.all_eq_true, Bool.and_eq_true,
        decide_eq_true_eq, pairFst_encodePair, pairSnd_encodePair,
        bitsLength_eq, bitsToNat_natToBits, C_bits, List.mem_map, Finset.mem_toList, hC_mem]
      rintro _ ⟨u, huC, rfl⟩
      refine ⟨?_, by simpa using hC_len u huC⟩
      have hu_ne : u ≠ [] := fun h0 => hC_max.isCode.ne_nil (h0 ▸ huC) rfl
      simpa using hu_ne
    · simp only [listAllWithEnv_encodeList, List.all_eq_true, decide_eq_true_eq,
        pairFst_encodePair, pairSnd_encodePair, bitsLength_eq, bitsToNat_natToBits,
        P_bits, List.mem_map, Finset.mem_toList]
      rintro _ ⟨p, hp, rfl⟩
      simpa using hP_len p hp
    · simp only [listAllWithEnv_encodeList, List.all_eq_true, decide_eq_true_eq,
        pairFst_encodePair, pairSnd_encodePair, bitsLength_eq, bitsToNat_natToBits,
        Q_bits, List.mem_map, Finset.mem_toList]
      rintro _ ⟨q, hq, rfl⟩
      simpa using hQ_len q hq
    · simp only [listMem_encodeList, decide_eq_true_eq, P_bits, List.mem_map, Finset.mem_toList]
      exact ⟨[], hP_nil, rfl⟩
    · simp only [listMem_encodeList, decide_eq_true_eq, Q_bits, List.mem_map, Finset.mem_toList]
      exact ⟨[], hQ_nil, rfl⟩
    · simp only [encodeBinDict, listSubset_encodeList, decide_eq_true_eq, List.subset_def, C_bits, List.mem_map,
        Finset.mem_toList, hC_mem]
      rintro _ ⟨d, hd, rfl⟩
      refine ⟨d.map abToFin2, hDC ⟨d, hd, rfl⟩, ?_⟩
      simp only [encodeBinWord, List.map_map]
      exact List.map_congr_left fun ch _ => by cases ch <;> rfl
    · simp only [listAllWithEnv_encodeList, List.all_eq_true, pairFst_encodePair,
        pairSnd_encodePair, C_bits, List.mem_map]
      rintro _ ⟨u, _, rfl⟩
      exact hcheck_fn u
    · simp only [listAllWithEnv_encodeList, List.all_eq_true, pairFst_encodePair,
        pairSnd_encodePair, P_bits, Q_bits, List.mem_map]
      rintro _ ⟨p, _, rfl⟩ _ ⟨q, _, rfl⟩
      rw [← List.map_append]
      exact hcheck_fn (p ++ q)
    · rw [listAllWithEnv_encodeList, List.all_eq_true]
      intro _ hp
      simp only [P_bits, List.mem_map] at hp
      rcases hp with ⟨p, _, rfl⟩
      simp only [pairFst_encodePair, pairSnd_encodePair]
      rw [listAllWithEnv_encodeList, List.all_eq_true]
      intro a ha
      simp only [pairFst_encodePair, pairSnd_encodePair]
      rw [listAllWithEnv_encodeList, List.all_eq_true]
      intro _ hq
      simp only [Q_bits, List.mem_map] at hq
      rcases hq with ⟨q, _, rfl⟩
      simp only [pairFst_encodePair, pairSnd_encodePair]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · have hcat : p.map fin2ToBool ++ [false] ++ q.map fin2ToBool = (p ++ [0] ++ q).map fin2ToBool := by
          simp [fin2ToBool, fin2ToAB, abToBool]
        rw [hcat]; exact hcheck_fn (p ++ [0] ++ q)
      · have hcat : p.map fin2ToBool ++ [true] ++ q.map fin2ToBool = (p ++ [1] ++ q).map fin2ToBool := by
          simp [fin2ToBool, fin2ToAB, abToBool]
        rw [hcat]; exact hcheck_fn (p ++ [1] ++ q)

theorem binaryFMCInclusionCap_inNP : InNP BinaryFMCInclusionCap := by
  let witPoly : Polynomial ℕ := (Polynomial.X ^ 15 + 1) * (2 * (15 * Polynomial.X) + 2)
  refine ⟨fun z => isValidPair (pairFst z) &&
      binCapCoreVerifier (pairFst (pairFst z)) (pairSnd (pairFst z)) (pairSnd z),
    witPoly, ?_, fun x => ?_⟩
  · exact IsPolyTimeFn.boolAnd (IsPolyTimeFn.fst.isValidPair)
      (isPolyTimeFn_binCapCoreVerifier (IsPolyTimeFn.fst.comp IsPolyTimeFn.fst)
        (IsPolyTimeFn.fst.comp IsPolyTimeFn.snd) IsPolyTimeFn.snd)
  · constructor
    · rintro ⟨D, L, hD_ne, hD_code, hL1, h2L, rfl, hcomp⟩
      have hcore := (binCapCoreVerifier_sound (encodeBinDict D) (natToBits L)).2
        ⟨D, L, hD_ne, hD_code, hL1, h2L, rfl, rfl, hcomp⟩
      rcases hcore with ⟨w, hw_len, hw_ok⟩
      have hd_le : (encodeBinDict D).length ≤ (encodePair (encodeBinDict D) (natToBits L)).length := by
        simp [encodePair_length]; omega
      have hpoly_mono : ((encodeBinDict D).length ^ 15 + 1) * (2 * (15 * (encodeBinDict D).length) + 2) ≤
          witPoly.eval (encodePair (encodeBinDict D) (natToBits L)).length := by
        dsimp [witPoly]
        simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
          Polynomial.eval_one, Polynomial.eval_ofNat]
        exact Nat.mul_le_mul (by have := Nat.pow_le_pow_left hd_le 15; omega) (by omega)
      refine ⟨w, le_trans hw_len hpoly_mono, ?_⟩
      simp only [pairFst_encodePair, pairSnd_encodePair, Bool.and_eq_true]
      exact ⟨(isValidPair_iff_exists _).mpr ⟨_, _, rfl⟩, hw_ok⟩
    · rintro ⟨w, _, hw⟩
      simp only [pairFst_encodePair, pairSnd_encodePair, Bool.and_eq_true] at hw
      rcases (isValidPair_iff_exists x).mp hw.1 with ⟨dBits, lBits, rfl⟩
      simp only [pairFst_encodePair, pairSnd_encodePair] at hw
      obtain ⟨D, L, hD_ne, hD_code, hL1, h2L, rfl, rfl, hcomp⟩ :=
        (binCapCoreVerifier_sound dBits lBits).1 w hw.2
      exact ⟨D, L, hD_ne, hD_code, hL1, h2L, rfl, hcomp⟩

theorem binaryPosFMCInclusionCap_inNP : InNP BinaryPosFMCInclusionCap := by
  let witPoly : Polynomial ℕ := 10 * ((Polynomial.X ^ 15 + 1) * (2 * (15 * Polynomial.X) + 2)) + 10
  refine ⟨fun z => isValidPair (pairFst z) &&
      binPosCapCoreVerifier (pairFst (pairFst z)) (pairSnd (pairFst z)) (pairSnd z),
    witPoly, ?_, fun x => ?_⟩
  · exact IsPolyTimeFn.boolAnd (IsPolyTimeFn.fst.isValidPair)
      (isPolyTimeFn_binPosCapCoreVerifier (IsPolyTimeFn.fst.comp IsPolyTimeFn.fst)
        (IsPolyTimeFn.fst.comp IsPolyTimeFn.snd) IsPolyTimeFn.snd)
  · constructor
    · rintro ⟨D, L, hD_ne, hD_code, hL1, h2L, rfl, hcomp⟩
      have hcore := (binPosCapCoreVerifier_sound (encodeBinDict D) (natToBits L)).2
        ⟨D, L, hD_ne, hD_code, hL1, h2L, rfl, rfl, hcomp⟩
      rcases hcore with ⟨w, hw_len, hw_ok⟩
      have hd_le : (encodeBinDict D).length ≤ (encodePair (encodeBinDict D) (natToBits L)).length := by
        simp [encodePair_length]; omega
      have hpoly_mono : 10 * (((encodeBinDict D).length ^ 15 + 1) * (2 * (15 * (encodeBinDict D).length) + 2)) + 10 ≤
          witPoly.eval (encodePair (encodeBinDict D) (natToBits L)).length := by
        dsimp [witPoly]
        simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
          Polynomial.eval_one, Polynomial.eval_ofNat]
        have h15 := Nat.pow_le_pow_left hd_le 15
        exact Nat.add_le_add_right (Nat.mul_le_mul_left 10 (Nat.mul_le_mul (by omega) (by omega))) 10
      refine ⟨w, le_trans hw_len hpoly_mono, ?_⟩
      simp only [pairFst_encodePair, pairSnd_encodePair, Bool.and_eq_true]
      exact ⟨(isValidPair_iff_exists _).mpr ⟨_, _, rfl⟩, hw_ok⟩
    · rintro ⟨w, _, hw⟩
      simp only [pairFst_encodePair, pairSnd_encodePair, Bool.and_eq_true] at hw
      rcases (isValidPair_iff_exists x).mp hw.1 with ⟨dBits, lBits, rfl⟩
      simp only [pairFst_encodePair, pairSnd_encodePair] at hw
      obtain ⟨D, L, hD_ne, hD_code, hL1, h2L, rfl, rfl, hcomp⟩ :=
        (binPosCapCoreVerifier_sound dBits lBits).1 w hw.2
      exact ⟨D, L, hD_ne, hD_code, hL1, h2L, rfl, hcomp⟩

theorem binaryFMCInclusionSameLen_inNP : InNP BinaryFMCInclusionSameLen := by
  let witPoly : Polynomial ℕ := (Polynomial.X ^ 15 + 1) * (2 * (15 * Polynomial.X) + 2)
  refine ⟨fun z => binCapCoreVerifier (pairFst z) (listMaxBitsLen (pairFst z)) (pairSnd z),
    witPoly, ?_, fun x => ?_⟩
  · exact isPolyTimeFn_binCapCoreVerifier IsPolyTimeFn.fst IsPolyTimeFn.fst.listMaxBitsLen IsPolyTimeFn.snd
  · constructor
    · rintro ⟨D, hD_ne, hD_code, h2L, rfl, hcomp⟩
      obtain ⟨w₀, hw₀_mem, hw₀_len⟩ := exists_mem_length_eq_maxLen hD_ne
      have hL1 : 1 ≤ maxLen D := by
        have hw₀_ne : w₀ ≠ [] := hD_code.ne_nil hw₀_mem
        have := List.length_pos_of_ne_nil hw₀_ne
        omega
      have hcore := (binCapCoreVerifier_sound (encodeBinDict D) (natToBits (maxLen D))).2
        ⟨D, maxLen D, hD_ne, hD_code, hL1, h2L, rfl, rfl, hcomp⟩
      rcases hcore with ⟨w, hw_len, hw_ok⟩
      refine ⟨w, ?_, ?_⟩
      · simpa [witPoly] using hw_len
      · simpa [pairFst_encodePair, pairSnd_encodePair, listMaxBitsLen_encodeBinDict] using hw_ok
    · rintro ⟨w, _, hw⟩
      simp only [pairFst_encodePair, pairSnd_encodePair] at hw
      obtain ⟨D, L, hD_ne, hD_code, _, h2L, rfl, hL_eq, hcomp⟩ :=
        (binCapCoreVerifier_sound x (listMaxBitsLen x)).1 w hw
      rw [listMaxBitsLen_encodeBinDict] at hL_eq
      have hL_max : maxLen D = L := by
        have := congrArg bitsToNat hL_eq
        simpa [bitsToNat_natToBits] using this
      subst hL_max
      exact ⟨D, hD_ne, hD_code, h2L, rfl, hcomp⟩

theorem binaryPosFMCInclusionSameLen_inNP : InNP BinaryPosFMCInclusionSameLen := by
  let witPoly : Polynomial ℕ := 10 * ((Polynomial.X ^ 15 + 1) * (2 * (15 * Polynomial.X) + 2)) + 10
  refine ⟨fun z => binPosCapCoreVerifier (pairFst z) (listMaxBitsLen (pairFst z)) (pairSnd z),
    witPoly, ?_, fun x => ?_⟩
  · exact isPolyTimeFn_binPosCapCoreVerifier IsPolyTimeFn.fst IsPolyTimeFn.fst.listMaxBitsLen IsPolyTimeFn.snd
  · constructor
    · rintro ⟨D, hD_ne, hD_code, h2L, rfl, hcomp⟩
      obtain ⟨w₀, hw₀_mem, hw₀_len⟩ := exists_mem_length_eq_maxLen hD_ne
      have hL1 : 1 ≤ maxLen D := by
        have hw₀_ne : w₀ ≠ [] := hD_code.ne_nil hw₀_mem
        have := List.length_pos_of_ne_nil hw₀_ne
        omega
      have hcore := (binPosCapCoreVerifier_sound (encodeBinDict D) (natToBits (maxLen D))).2
        ⟨D, maxLen D, hD_ne, hD_code, hL1, h2L, rfl, rfl, hcomp⟩
      rcases hcore with ⟨w, hw_len, hw_ok⟩
      refine ⟨w, ?_, ?_⟩
      · simpa [witPoly] using hw_len
      · simpa [pairFst_encodePair, pairSnd_encodePair, listMaxBitsLen_encodeBinDict] using hw_ok
    · rintro ⟨w, _, hw⟩
      simp only [pairFst_encodePair, pairSnd_encodePair] at hw
      obtain ⟨D, L, hD_ne, hD_code, _, h2L, rfl, hL_eq, hcomp⟩ :=
        (binPosCapCoreVerifier_sound x (listMaxBitsLen x)).1 w hw
      rw [listMaxBitsLen_encodeBinDict] at hL_eq
      have hL_max : maxLen D = L := by
        have := congrArg bitsToNat hL_eq
        simpa [bitsToNat_natToBits] using this
      subst hL_max
      exact ⟨D, hD_ne, hD_code, h2L, rfl, hcomp⟩

end TargetLanguages

/-! ## Section 4A: Polynomial-Time Unbounded Variable-Alphabet Reduction (`NAE-3SAT` → `VarAlpha*`) -/

section UnboundedReductionMap

/-- 18-word order-30 clause gadget over `ℕ` letters starting at `base`. -/
def clauseWordsNat (x₁ x₂ x₃ base : ℕ) : List (List ℕ) :=
  let c := base
  let s := base + 1
  let t := base + 2
  let l₁ := base + 3
  let l₂ := base + 4
  let l₃ := base + 5
  let r₁ := base + 6
  let r₂ := base + 7
  let r₃ := base + 8
  [ List.replicate 30 c,
    [s], [c, c, s],
    [t], [c, c, c, t], List.replicate 6 c ++ [t],
    [l₁], [x₁, l₁] ++ List.replicate 5 c, [r₁], List.replicate 5 c ++ [r₁, x₁],
    [l₂], [x₂, l₂] ++ List.replicate 10 c, [r₂], List.replicate 10 c ++ [r₂, x₂],
    [l₃], [x₃, l₃] ++ List.replicate 15 c, [r₃], List.replicate 15 c ++ [r₃, x₃] ]

/-- Explicit variable-alphabet dictionary `D(Φ)` over `20 * Φ.numVars + 9 * Φ.clauses.length + 2` letters. -/
def unboundedDict (Φ : NAE3SATInst) : List (List ℕ) :=
  [[0, 0], [1, 1], [0, 1], [0, 0, 1]] ++
    ((List.range Φ.numVars).flatMap fun v =>
      let xPos := 2 + 2 * v
      let xNeg := 2 + 2 * v + 1
      let b1 := 2 + 2 * Φ.numVars + 18 * v
      let b2 := b1 + 9
      [[xPos, xPos], [xNeg, xNeg]] ++
        clauseWordsNat 0 xPos xNeg b1 ++ clauseWordsNat 1 xPos xNeg b2) ++
    ((List.zipIdx Φ.clauses).flatMap fun (cl, j) =>
      let lit (l : Fin Φ.numVars × Bool) (flip : Bool) : ℕ :=
        if xor l.2 flip then 2 + 2 * l.1.val else 2 + 2 * l.1.val + 1
      clauseWordsNat (lit cl.1 true) (lit cl.2.1 false) (lit cl.2.2 false)
        (2 + 20 * Φ.numVars + 9 * j))

theorem unboundedDict_lt (Φ : NAE3SATInst) :
    ∀ w ∈ unboundedDict Φ, ∀ a ∈ w, a < 20 * Φ.numVars + 9 * Φ.clauses.length + 2 := by
  have hcw : ∀ x₁ x₂ x₃ base B : ℕ,
      x₁ < B → x₂ < B → x₃ < B → base + 9 ≤ B →
      ∀ w ∈ clauseWordsNat x₁ x₂ x₃ base, ∀ a ∈ w, a < B := by
    intro x₁ x₂ x₃ base B hx1 hx2 hx3 hb w hw a ha
    dsimp [clauseWordsNat] at hw
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha <;>
      rcases ha with rfl | ha | ha | ha <;> omega
  intro w hw a ha
  unfold unboundedDict at hw
  rcases List.mem_append.mp hw with hw12 | hcls
  · rcases List.mem_append.mp hw12 with hw0 | hvars
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw0
      rcases hw0 with rfl | rfl | rfl | rfl <;>
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha; omega
    · simp only [List.mem_flatMap, List.mem_range] at hvars
      rcases hvars with ⟨v, hv, hvw⟩
      rcases List.mem_append.mp hvw with hvw12 | hcw2
      · rcases List.mem_append.mp hvw12 with hvw0 | hcw1
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hvw0
          rcases hvw0 with rfl | rfl <;>
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha; rcases ha with rfl | rfl <;> omega
        · exact hcw _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) w hcw1 a ha
      · exact hcw _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) w hcw2 a ha
  · simp only [List.mem_flatMap] at hcls
    rcases hcls with ⟨⟨cl, j⟩, hj, hcw_mem⟩
    have hzip_lt : ∀ (l : List ((Fin Φ.numVars × Bool) × (Fin Φ.numVars × Bool) × (Fin Φ.numVars × Bool)))
        (n : ℕ) {p}, p ∈ l.zipIdx n → p.2 < n + l.length := by
      intro l; induction l with
      | nil => simp
      | cons _ _ ih =>
        intro n p hp
        simp only [List.zipIdx_cons, List.mem_cons] at hp
        simp only [List.length_cons]
        rcases hp with rfl | hp
        · dsimp; omega
        · have := ih (n + 1) hp; omega
    have hj_lt : j < Φ.clauses.length := by
      simpa using hzip_lt Φ.clauses 0 hj
    refine hcw _ _ _ _ _ ?_ ?_ ?_ (by omega) w hcw_mem a ha
    · dsimp; split_ifs <;> have := cl.1.1.isLt <;> omega
    · dsimp; split_ifs <;> have := cl.2.1.1.isLt <;> omega
    · dsimp; split_ifs <;> have := cl.2.2.1.isLt <;> omega

noncomputable def listPrependReplicate : ℕ → List Bool → List Bool → List Bool
  | 0, _, tail => tail
  | k + 1, x, tail => listCons x (listPrependReplicate k x tail)

private lemma listPrependReplicate_eq (k : ℕ) (x : List Bool) (L : List (List Bool)) :
    listPrependReplicate k x (encodeList L) = encodeList (List.replicate k x ++ L) := by
  induction k with
  | zero => simp [listPrependReplicate]
  | succ k ih => simp [listPrependReplicate, ih, List.replicate_succ]

private lemma listPrependReplicate_len (k : ℕ) (x tail : List Bool) :
    (listPrependReplicate k x tail).length = k * (2 * x.length + 2) + tail.length := by
  induction k with
  | zero => simp [listPrependReplicate]
  | succ k ih =>
    simp only [listPrependReplicate, listCons, List.length_cons, encodePair_length, ih]
    ring

private lemma IsPolyTimeFn.listPrependReplicate (k : ℕ)
    {fx ft : List Bool → List Bool} (hx : IsPolyTimeFn fx) (ht : IsPolyTimeFn ft) :
    IsPolyTimeFn (fun z => ComplexityFMCInclusion.listPrependReplicate k (fx z) (ft z)) := by
  induction k with
  | zero => exact ht
  | succ k ih => exact hx.listCons ih

noncomputable def clauseWordsBits (x₁ x₂ x₃ base : List Bool) : List Bool :=
  let c := base
  let s := natAdd base (natToBits 1)
  let t := natAdd base (natToBits 2)
  let l₁ := natAdd base (natToBits 3)
  let l₂ := natAdd base (natToBits 4)
  let l₃ := natAdd base (natToBits 5)
  let r₁ := natAdd base (natToBits 6)
  let r₂ := natAdd base (natToBits 7)
  let r₃ := natAdd base (natToBits 8)
  let c5 := listPrependReplicate 5 c []
  let c10 := listPrependReplicate 10 c []
  let c15 := listPrependReplicate 15 c []
  listCons (listPrependReplicate 30 c [])
    (listCons (listCons s [])
      (listCons (listCons c (listCons c (listCons s [])))
        (listCons (listCons t [])
          (listCons (listCons c (listCons c (listCons c (listCons t []))))
            (listCons (listPrependReplicate 6 c (listCons t []))
              (listCons (listCons l₁ [])
                (listCons (listCons x₁ (listCons l₁ c5))
                  (listCons (listCons r₁ [])
                    (listCons (listPrependReplicate 5 c (listCons r₁ (listCons x₁ [])))
                      (listCons (listCons l₂ [])
                        (listCons (listCons x₂ (listCons l₂ c10))
                          (listCons (listCons r₂ [])
                            (listCons (listPrependReplicate 10 c (listCons r₂ (listCons x₂ [])))
                              (listCons (listCons l₃ [])
                                (listCons (listCons x₃ (listCons l₃ c15))
                                  (listCons (listCons r₃ [])
                                    (listCons (listPrependReplicate 15 c (listCons r₃ (listCons x₃ []))) [])))))))))))))))))

private lemma clauseWordsBits_eq (x₁ x₂ x₃ base : ℕ) :
    clauseWordsBits (natToBits x₁) (natToBits x₂) (natToBits x₃) (natToBits base) =
      encodeList ((clauseWordsNat x₁ x₂ x₃ base).map encodeNatWord) := by
  dsimp [clauseWordsBits, clauseWordsNat]
  have hn : ([] : List Bool) = encodeList [] := rfl
  simp only [bitsToNat_natToBits]
  rw [hn]
  simp only [listPrependReplicate_eq, listCons_encodeList, encodeNatWord, List.map_cons,
    List.map_nil, List.replicate_succ, List.append_nil]
  rfl

private lemma clauseWordsBits_len_le (x₁ x₂ x₃ base : List Bool) :
    (clauseWordsBits x₁ x₂ x₃ base).length ≤
      1000 * (max (max x₁.length x₂.length) (max x₃.length base.length) + 1) + 5000 := by
  let M := max (max x₁.length x₂.length) (max x₃.length base.length)
  have hx1 : x₁.length ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
  have hx2 : x₂.length ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
  have hx3 : x₃.length ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have hb : base.length ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  have hadd : ∀ k ≤ 8, (natAdd base (natToBits k)).length ≤ M + 5 := by
    intro k hk
    rw [natAdd_bits]
    have hk_eq : bitsToNat (natToBits k) = k := bitsToNat_natToBits k
    have hlt : bitsToNat base + k < 2 ^ (M + 5) := by
      have h1 := bitsToNat_lt_two_pow base
      have h2 : 2 ^ base.length ≤ 2 ^ M := Nat.pow_le_pow_right (by omega) hb
      have h3 : 2 ^ (M + 5) = 32 * 2 ^ M := by rw [pow_add]; ring
      have h4 : 1 ≤ 2 ^ M := Nat.one_le_pow _ 2 (by omega)
      omega
    rw [hk_eq]
    exact natToBits_length_le (M + 5) (bitsToNat base + k) hlt
  have h_s : (natAdd base (natToBits 1)).length ≤ M + 5 := hadd 1 (by omega)
  have h_t : (natAdd base (natToBits 2)).length ≤ M + 5 := hadd 2 (by omega)
  have h_l1 : (natAdd base (natToBits 3)).length ≤ M + 5 := hadd 3 (by omega)
  have h_l2 : (natAdd base (natToBits 4)).length ≤ M + 5 := hadd 4 (by omega)
  have h_l3 : (natAdd base (natToBits 5)).length ≤ M + 5 := hadd 5 (by omega)
  have h_r1 : (natAdd base (natToBits 6)).length ≤ M + 5 := hadd 6 (by omega)
  have h_r2 : (natAdd base (natToBits 7)).length ≤ M + 5 := hadd 7 (by omega)
  have h_r3 : (natAdd base (natToBits 8)).length ≤ M + 5 := hadd 8 (by omega)
  unfold clauseWordsBits
  simp only [listPrependReplicate_len, listCons, encodePair_length, List.length_cons, List.length_nil]
  change _ ≤ 1000 * (M + 1) + 5000
  omega

private lemma IsPolyTimeFn.clauseWordsBits
    {fx1 fx2 fx3 fb : List Bool → List Bool}
    (hx1 : IsPolyTimeFn fx1) (hx2 : IsPolyTimeFn fx2) (hx3 : IsPolyTimeFn fx3) (hb : IsPolyTimeFn fb) :
    IsPolyTimeFn (fun z => ComplexityFMCInclusion.clauseWordsBits (fx1 z) (fx2 z) (fx3 z) (fb z)) := by
  have hc := hb
  have hs := hb.natAdd (IsPolyTimeFn.const (natToBits 1))
  have ht := hb.natAdd (IsPolyTimeFn.const (natToBits 2))
  have hl1 := hb.natAdd (IsPolyTimeFn.const (natToBits 3))
  have hl2 := hb.natAdd (IsPolyTimeFn.const (natToBits 4))
  have hl3 := hb.natAdd (IsPolyTimeFn.const (natToBits 5))
  have hr1 := hb.natAdd (IsPolyTimeFn.const (natToBits 6))
  have hr2 := hb.natAdd (IsPolyTimeFn.const (natToBits 7))
  have hr3 := hb.natAdd (IsPolyTimeFn.const (natToBits 8))
  have hn := IsPolyTimeFn.const ([] : List Bool)
  have hc5 := hc.listPrependReplicate 5 hn
  have hc10 := hc.listPrependReplicate 10 hn
  have hc15 := hc.listPrependReplicate 15 hn
  have hc30 := hc.listPrependReplicate 30 hn
  exact hc30.listCons ((hs.listCons hn).listCons ((hc.listCons (hc.listCons (hs.listCons hn))).listCons
    ((ht.listCons hn).listCons ((hc.listCons (hc.listCons (hc.listCons (ht.listCons hn)))).listCons
    ((hc.listPrependReplicate 6 (ht.listCons hn)).listCons ((hl1.listCons hn).listCons
    ((hx1.listCons (hl1.listCons hc5)).listCons ((hr1.listCons hn).listCons
    ((hc.listPrependReplicate 5 (hr1.listCons (hx1.listCons hn))).listCons ((hl2.listCons hn).listCons
    ((hx2.listCons (hl2.listCons hc10)).listCons ((hr2.listCons hn).listCons
    ((hc.listPrependReplicate 10 (hr2.listCons (hx2.listCons hn))).listCons ((hl3.listCons hn).listCons
    ((hx3.listCons (hl3.listCons hc15)).listCons ((hr3.listCons hn).listCons
    ((hc.listPrependReplicate 15 (hr3.listCons (hx3.listCons hn))).listCons hn)))))))))))))))))

noncomputable def varGadgetWordsBits (n2Plus2Bits vBits : List Bool) : List Bool :=
  let xPos := natAdd (natToBits 2) (natMul (natToBits 2) vBits)
  let xNeg := natAdd xPos (natToBits 1)
  let b1 := natAdd n2Plus2Bits (natMul (natToBits 18) vBits)
  let b2 := natAdd b1 (natToBits 9)
  listCons (listCons xPos (listCons xPos []))
    (listCons (listCons xNeg (listCons xNeg []))
      (listAppend (clauseWordsBits [] xPos xNeg b1) (clauseWordsBits [true] xPos xNeg b2)))

private lemma varGadgetWordsBits_eq (N v : ℕ) :
    varGadgetWordsBits (natToBits (2 + 2 * N)) (natToBits v) =
      encodeList ((((let xPos := 2 + 2 * v; let xNeg := 2 + 2 * v + 1;
        let b1 := 2 + 2 * N + 18 * v; let b2 := b1 + 9;
        [[xPos, xPos], [xNeg, xNeg]] ++ clauseWordsNat 0 xPos xNeg b1 ++ clauseWordsNat 1 xPos xNeg b2)).map encodeNatWord)) := by
  dsimp [varGadgetWordsBits]
  simp only [bitsToNat_natToBits]
  have h1 : ([true] : List Bool) = natToBits 1 := by simp [natToBits]
  have h0 : ([] : List Bool) = natToBits 0 := by simp [natToBits]
  rw [h1, show clauseWordsBits [] (natToBits (2 + 2 * v)) (natToBits (2 + 2 * v + 1)) (natToBits (2 + 2 * N + 18 * v)) =
      clauseWordsBits (natToBits 0) (natToBits (2 + 2 * v)) (natToBits (2 + 2 * v + 1)) (natToBits (2 + 2 * N + 18 * v)) from by
    rw [h0]]
  rw [show ([] : List Bool) = encodeList [] from rfl]
  simp only [listCons_encodeList]
  rw [clauseWordsBits_eq, clauseWordsBits_eq, listAppend_encodeList, listCons_encodeList, listCons_encodeList]
  simp only [encodeNatWord, List.map_cons, List.map_nil, List.map_append]

private lemma isPolyTimeFn_varGadgetWordsBits :
    IsPolyTimeFn (fun q => varGadgetWordsBits (pairFst q) (pairSnd q)) := by
  have hxPos := (IsPolyTimeFn.const (natToBits 2)).natAdd ((IsPolyTimeFn.const (natToBits 2)).natMul IsPolyTimeFn.snd)
  have hxNeg := hxPos.natAdd (IsPolyTimeFn.const (natToBits 1))
  have hb1 := IsPolyTimeFn.fst.natAdd ((IsPolyTimeFn.const (natToBits 18)).natMul IsPolyTimeFn.snd)
  have hb2 := hb1.natAdd (IsPolyTimeFn.const (natToBits 9))
  have hn := IsPolyTimeFn.const ([] : List Bool)
  exact (hxPos.listCons (hxPos.listCons hn)).listCons
    ((hxNeg.listCons (hxNeg.listCons hn)).listCons
      ((IsPolyTimeFn.clauseWordsBits (IsPolyTimeFn.const []) hxPos hxNeg hb1).listAppend
        (IsPolyTimeFn.clauseWordsBits (IsPolyTimeFn.const [true]) hxPos hxNeg hb2)))

noncomputable def clauseLitBits (litBits : List Bool) (flip : Bool) : List Bool :=
  let vBits := pairFst litBits
  let isTrue := (pairSnd litBits == [true])
  let effB := xor isTrue flip
  let xPos := natAdd (natToBits 2) (natMul (natToBits 2) vBits)
  let xNeg := natAdd xPos (natToBits 1)
  if effB then xPos else xNeg

private lemma clauseLitBits_eq (v : ℕ) (b flip : Bool) :
    clauseLitBits (encodeNAELitBits v b) flip =
      natToBits (if xor b flip then 2 + 2 * v else 2 + 2 * v + 1) := by
  dsimp [clauseLitBits, encodeNAELitBits]
  simp only [pairFst_encodePair, pairSnd_encodePair, bitsToNat_natToBits]
  cases b <;> cases flip <;> simp

private lemma clauseLitBits_len_le (litBits : List Bool) (flip : Bool) :
    (clauseLitBits litBits flip).length ≤ litBits.length + 5 := by
  dsimp [clauseLitBits]
  have hv : (pairFst litBits).length ≤ litBits.length := pairFst_length_le litBits
  simp only [bitsToNat_natToBits]
  have h1 : 2 + 2 * bitsToNat (pairFst litBits) + 1 < 2 ^ (litBits.length + 5) := by
    have hlt := bitsToNat_lt_two_pow (pairFst litBits)
    have h2 : 2 ^ (pairFst litBits).length ≤ 2 ^ litBits.length := Nat.pow_le_pow_right (by omega) hv
    have h3 : 2 ^ (litBits.length + 5) = 32 * 2 ^ litBits.length := by rw [pow_add]; ring
    have h4 : 1 ≤ 2 ^ litBits.length := Nat.one_le_pow _ 2 (by omega)
    omega
  have hxPos : (natToBits (2 + 2 * bitsToNat (pairFst litBits))).length ≤ litBits.length + 5 :=
    natToBits_length_le (litBits.length + 5) _ (by omega)
  have hxNeg : (natToBits (2 + 2 * bitsToNat (pairFst litBits) + 1)).length ≤ litBits.length + 5 :=
    natToBits_length_le (litBits.length + 5) _ h1
  split_ifs <;> omega

private lemma IsPolyTimeFn.clauseLitBits (flip : Bool) {f : List Bool → List Bool} (hf : IsPolyTimeFn f) :
    IsPolyTimeFn (fun z => ComplexityFMCInclusion.clauseLitBits (f z) flip) := by
  have hv := hf.comp IsPolyTimeFn.fst
  have hisTrue := (hf.comp IsPolyTimeFn.snd).eq (IsPolyTimeFn.const [true])
  have hxPos := (IsPolyTimeFn.const (natToBits 2)).natAdd ((IsPolyTimeFn.const (natToBits 2)).natMul hv)
  have hxNeg := hxPos.natAdd (IsPolyTimeFn.const (natToBits 1))
  cases flip
  · have hite := IsPolyTimeFn.ite hisTrue hxPos hxNeg
    convert hite using 1
    ext z
    dsimp only [Function.comp_def]
    unfold ComplexityFMCInclusion.clauseLitBits
    simp only [ComplexityFMCInclusion.natAdd, ComplexityFMCInclusion.natMul]
    by_cases hb : (pairSnd (f z) == [true]) = true <;> simp [hb]
  · have hite := IsPolyTimeFn.ite (IsPolyTimeFn.boolNot hisTrue) hxPos hxNeg
    convert hite using 1
    ext z
    dsimp only [Function.comp_def]
    unfold ComplexityFMCInclusion.clauseLitBits
    simp only [ComplexityFMCInclusion.natAdd, ComplexityFMCInclusion.natMul]
    by_cases hb : (pairSnd (f z) == [true]) = true <;> simp [hb]

noncomputable def formulaClausesCond (s : List Bool) : Bool :=
  !(pairFst (pairFst s)).isEmpty

noncomputable def formulaClausesStep (s : List Bool) : List Bool :=
  let cur := pairFst (pairFst s)
  let base := pairSnd (pairFst s)
  let acc := pairSnd s
  let clBits := listHead cur
  let uBar := clauseLitBits (pairFst clBits) true
  let v := clauseLitBits (pairFst (pairSnd clBits)) false
  let w := clauseLitBits (pairSnd (pairSnd clBits)) false
  let cw := clauseWordsBits uBar v w base
  encodePair (encodePair (listTail cur) (natAdd base (natToBits 9))) (listCons cw acc)

noncomputable def formulaClausesMap (base0 clsBits : List Bool) : List Bool :=
  listFlatten (listReverse (pairSnd
    (boundedLoopFn formulaClausesCond formulaClausesStep Polynomial.X
      (encodePair (encodePair clsBits base0) []))))

private lemma formulaClauses_term :
    ∀ (k : ℕ) (s : List Bool), (pairFst (pairFst s)).length ≤ k →
      formulaClausesCond (boundedLoopAux formulaClausesCond formulaClausesStep k s) = false
  | k, s, hk => by
    by_cases hc : formulaClausesCond s = true
    · have hne : pairFst (pairFst s) ≠ [] := by intro h0; simp [formulaClausesCond, h0] at hc
      rcases Nat.exists_eq_succ_of_ne_zero (by have := List.length_pos_of_ne_nil hne; omega : k ≠ 0) with ⟨k', rfl⟩
      rw [boundedLoopAux, hc]; simp only [↓reduceIte]
      apply formulaClauses_term k'
      simp only [formulaClausesStep, pairFst_encodePair]
      have := listTail_length_lt hne; omega
    · have hcf := Bool.eq_false_iff.mpr hc
      rw [boundedLoopAux_of_false hcf]; exact hcf

private lemma listHead_length_le (x : List Bool) : (listHead x).length ≤ x.length := by
  cases x with
  | nil => rfl
  | cons b rest =>
    simp only [listHead]
    cases hp : decodePair rest with
    | none => simp [pairFst, hp]
    | some p =>
      have hlen : 2 * p.1.length + 1 + p.2.length ≤ rest.length := by
        have := decodePair_eq_some hp; rw [this, encodePair_length]
      simp [pairFst, hp]; omega

private lemma formulaClauses_len :
    ∀ (k : ℕ) (s : List Bool),
      let res := boundedLoopAux formulaClausesCond formulaClausesStep k s
      (pairFst (pairFst res)).length ≤ (pairFst (pairFst s)).length ∧
      (pairSnd (pairFst res)).length ≤ (pairSnd (pairFst s)).length + 4 * k ∧
      res.length ≤ s.length +
        k * (2000 * ((pairFst (pairFst s)).length + (pairSnd (pairFst s)).length + 4 * k + 10) + 12000)
  | 0, s => by
    simp only [boundedLoopAux, Nat.mul_zero, zero_mul, add_zero]
    exact ⟨le_refl _, le_refl _, le_refl _⟩
  | k + 1, s => by
    by_cases hc : formulaClausesCond s = true
    · have hne : pairFst (pairFst s) ≠ [] := by intro h0; simp [formulaClausesCond, h0] at hc
      rw [boundedLoopAux, hc]; simp only [↓reduceIte]
      let s₁ := formulaClausesStep s
      have ih := formulaClauses_len k s₁
      have hcur : (pairFst (pairFst s₁)).length ≤ (pairFst (pairFst s)).length := by
        dsimp [s₁, formulaClausesStep]; simp only [pairFst_encodePair]; exact (listTail_length_lt hne).le
      have hbase_step : (natAdd (pairSnd (pairFst s)) (natToBits 9)).length ≤ (pairSnd (pairFst s)).length + 4 := by
        rw [natAdd_bits, bitsToNat_natToBits]
        have hlt : bitsToNat (pairSnd (pairFst s)) + 9 < 2 ^ ((pairSnd (pairFst s)).length + 4) := by
          have h1 := bitsToNat_lt_two_pow (pairSnd (pairFst s))
          have h2 : 2 ^ ((pairSnd (pairFst s)).length + 4) = 16 * 2 ^ (pairSnd (pairFst s)).length := by
            rw [pow_add]; ring
          have h3 : 1 ≤ 2 ^ (pairSnd (pairFst s)).length := Nat.one_le_pow _ 2 (by omega)
          omega
        exact natToBits_length_le ((pairSnd (pairFst s)).length + 4) _ hlt
      have hbase : (pairSnd (pairFst s₁)).length ≤ (pairSnd (pairFst s)).length + 4 := by
        dsimp [s₁, formulaClausesStep]; simp only [pairFst_encodePair, pairSnd_encodePair]; exact hbase_step
      let cur := pairFst (pairFst s)
      let base := pairSnd (pairFst s)
      let clBits := listHead cur
      have hcl : clBits.length ≤ cur.length := listHead_length_le cur
      have hu1 : (clauseLitBits (pairFst clBits) true).length ≤ cur.length + 5 :=
        le_trans (clauseLitBits_len_le _ true) (by have := pairFst_length_le clBits; omega)
      have hu2 : (clauseLitBits (pairFst (pairSnd clBits)) false).length ≤ cur.length + 5 :=
        le_trans (clauseLitBits_len_le _ false) (by
          have := pairFst_length_le (pairSnd clBits); have := pairSnd_length_le clBits; omega)
      have hu3 : (clauseLitBits (pairSnd (pairSnd clBits)) false).length ≤ cur.length + 5 :=
        le_trans (clauseLitBits_len_le _ false) (by
          have := pairSnd_length_le (pairSnd clBits); have := pairSnd_length_le clBits; omega)
      have hcw_len : (clauseWordsBits (clauseLitBits (pairFst clBits) true)
          (clauseLitBits (pairFst (pairSnd clBits)) false)
          (clauseLitBits (pairSnd (pairSnd clBits)) false) base).length ≤
          1000 * (cur.length + base.length + 6) + 5000 := by
        have h := clauseWordsBits_len_le (clauseLitBits (pairFst clBits) true)
          (clauseLitBits (pairFst (pairSnd clBits)) false)
          (clauseLitBits (pairSnd (pairSnd clBits)) false) base
        have hm : max (max (clauseLitBits (pairFst clBits) true).length
              (clauseLitBits (pairFst (pairSnd clBits)) false).length)
            (max (clauseLitBits (pairSnd (pairSnd clBits)) false).length base.length) ≤
            cur.length + base.length + 5 := by omega
        exact le_trans h (by nlinarith)
      have hs1_len : s₁.length ≤ s.length + 2000 * (cur.length + base.length + 6) + 10020 := by
        cases hp : decodePair s with
        | none =>
          have hp1_nil : pairFst (pairFst s) = [] := by
            rw [show pairFst s = [] from by simp [pairFst, hp]]; rfl
          exact absurd hp1_nil hne
        | some p =>
          have hsp := decodePair_eq_some hp
          have hpf : pairFst s = p.1 := by simp [pairFst, hp]
          have hps : pairSnd s = p.2 := by simp [pairSnd, hp]
          cases hp1 : decodePair p.1 with
          | none =>
            have hp1_nil : pairFst (pairFst s) = [] := by rw [hpf]; simp [pairFst, hp1]
            exact absurd hp1_nil hne
          | some q =>
            have hqp := decodePair_eq_some hp1
            have hcur_eq : pairFst (pairFst s) = q.1 := by rw [hpf]; simp [pairFst, hp1]
            have hbase_eq : pairSnd (pairFst s) = q.2 := by rw [hpf]; simp [pairSnd, hp1]
            have hslen : s.length = 4 * (pairFst (pairFst s)).length + 2 * (pairSnd (pairFst s)).length + p.2.length + 3 := by
              conv_lhs => rw [hsp, encodePair_length, hqp, encodePair_length, ← hcur_eq, ← hbase_eq]
              ring
            dsimp only [s₁]
            unfold formulaClausesStep
            simp only [encodePair_length, listCons, List.length_cons]
            have htl := (listTail_length_lt hne).le
            have hcw_eq : (clauseWordsBits (clauseLitBits (pairFst (listHead (pairFst (pairFst s)))) true)
                (clauseLitBits (pairFst (pairSnd (listHead (pairFst (pairFst s))))) false)
                (clauseLitBits (pairSnd (pairSnd (listHead (pairFst (pairFst s))))) false)
                (pairSnd (pairFst s))).length ≤
                1000 * ((pairFst (pairFst s)).length + (pairSnd (pairFst s)).length + 6) + 5000 := hcw_len
            rw [hps]
            change _ ≤ s.length + 2000 * ((pairFst (pairFst s)).length + (pairSnd (pairFst s)).length + 6) + 10020
            omega
      have hmul_step : k * (2000 * ((pairFst (pairFst s₁)).length + (pairSnd (pairFst s₁)).length + 4 * k + 10) + 12000) ≤
          k * (2000 * (cur.length + base.length + 4 * (k + 1) + 10) + 12000) :=
        Nat.mul_le_mul_left k (by nlinarith)
      have hstep_expand : (k + 1) * (2000 * (cur.length + base.length + 4 * (k + 1) + 10) + 12000) =
          k * (2000 * (cur.length + base.length + 4 * (k + 1) + 10) + 12000) +
          (2000 * (cur.length + base.length + 4 * (k + 1) + 10) + 12000) := by ring
      refine ⟨le_trans ih.1 hcur, le_trans ih.2.1 (by omega), ?_⟩
      have h3 := ih.2.2
      change (boundedLoopAux formulaClausesCond formulaClausesStep k s₁).length ≤ _
      nlinarith
    · have hcf := Bool.eq_false_iff.mpr hc
      rw [boundedLoopAux_of_false hcf]
      exact ⟨le_refl _, Nat.le_add_right _ _, Nat.le_add_right _ _⟩

private lemma formulaClauses_loop_spec :
    ∀ {n : ℕ} (cls : List ((Fin n × Bool) × (Fin n × Bool) × (Fin n × Bool)))
      (j : ℕ) (acc : List (List Bool)) (k : ℕ),
      (encodeList (cls.map fun cl =>
        encodeNAEClauseBits ((cl.1.1.val, cl.1.2), (cl.2.1.1.val, cl.2.1.2), (cl.2.2.1.val, cl.2.2.2)))).length ≤ k →
      pairSnd (boundedLoopAux formulaClausesCond formulaClausesStep k
        (encodePair (encodePair
          (encodeList (cls.map fun cl =>
            encodeNAEClauseBits ((cl.1.1.val, cl.1.2), (cl.2.1.1.val, cl.2.1.2), (cl.2.2.1.val, cl.2.2.2))))
          (natToBits (2 + 20 * n + 9 * j))) (encodeList acc))) =
        encodeList ((cls.zipIdx j).reverse.map (fun (cl, idx) =>
          let lit (l : Fin n × Bool) (flip : Bool) : ℕ :=
            if xor l.2 flip then 2 + 2 * l.1.val else 2 + 2 * l.1.val + 1
          encodeList ((clauseWordsNat (lit cl.1 true) (lit cl.2.1 false) (lit cl.2.2 false)
            (2 + 20 * n + 9 * idx)).map encodeNatWord)) ++ acc)
  | n, [], j, acc, k, _ => by
    simp only [List.map_nil, encodeList_nil, List.zipIdx_nil, List.reverse_nil, List.nil_append]
    rw [boundedLoopAux_of_false (by simp [formulaClausesCond])]
    simp
  | n, cl :: cls, j, acc, k, hk => by
    rcases Nat.exists_eq_succ_of_ne_zero (by simp at hk; omega : k ≠ 0) with ⟨k', rfl⟩
    have hc : formulaClausesCond (encodePair (encodePair
        (encodeList ((cl :: cls).map fun cl =>
          encodeNAEClauseBits ((cl.1.1.val, cl.1.2), (cl.2.1.1.val, cl.2.1.2), (cl.2.2.1.val, cl.2.2.2))))
        (natToBits (2 + 20 * n + 9 * j))) (encodeList acc)) = true := by
      simp [formulaClausesCond]
    rw [boundedLoopAux, hc]
    simp only [↓reduceIte, formulaClausesStep, pairFst_encodePair, pairSnd_encodePair,
      List.map_cons, listTail_encodeList_cons, listHead_encodeList_cons, natAdd_bits,
      bitsToNat_natToBits]
    have hbase_eq : 2 + 20 * n + 9 * j + 9 = 2 + 20 * n + 9 * (j + 1) := by ring
    rw [hbase_eq]
    have hcw_eq :
        clauseWordsBits
          (clauseLitBits (pairFst (encodeNAEClauseBits ((cl.1.1.val, cl.1.2), (cl.2.1.1.val, cl.2.1.2), (cl.2.2.1.val, cl.2.2.2)))) true)
          (clauseLitBits (pairFst (pairSnd (encodeNAEClauseBits ((cl.1.1.val, cl.1.2), (cl.2.1.1.val, cl.2.1.2), (cl.2.2.1.val, cl.2.2.2))))) false)
          (clauseLitBits (pairSnd (pairSnd (encodeNAEClauseBits ((cl.1.1.val, cl.1.2), (cl.2.1.1.val, cl.2.1.2), (cl.2.2.1.val, cl.2.2.2))))) false)
          (natToBits (2 + 20 * n + 9 * j)) =
        encodeList ((clauseWordsNat
          (if xor cl.1.2 true then 2 + 2 * cl.1.1.val else 2 + 2 * cl.1.1.val + 1)
          (if xor cl.2.1.2 false then 2 + 2 * cl.2.1.1.val else 2 + 2 * cl.2.1.1.val + 1)
          (if xor cl.2.2.2 false then 2 + 2 * cl.2.2.1.val else 2 + 2 * cl.2.2.1.val + 1)
          (2 + 20 * n + 9 * j)).map encodeNatWord) := by
      simp only [encodeNAEClauseBits, pairFst_encodePair, pairSnd_encodePair,
        clauseLitBits_eq]
      exact clauseWordsBits_eq _ _ _ _
    rw [hcw_eq, listCons_encodeList]
    have hk' : (encodeList (cls.map fun cl =>
        encodeNAEClauseBits ((cl.1.1.val, cl.1.2), (cl.2.1.1.val, cl.2.1.2), (cl.2.2.1.val, cl.2.2.2)))).length ≤ k' := by
      simp only [List.map_cons, encodeList_cons, List.length_cons, encodePair_length] at hk
      omega
    rw [formulaClauses_loop_spec cls (j + 1) _ k' hk']
    simp [List.zipIdx_cons, List.reverse_cons, List.append_assoc]

private lemma IsPolyTimeFn.formulaClausesMap {fb fc : List Bool → List Bool}
    (hb : IsPolyTimeFn fb) (hc : IsPolyTimeFn fc) :
    IsPolyTimeFn (fun z => ComplexityFMCInclusion.formulaClausesMap (fb z) (fc z)) := by
  have hCond : IsPolyTimeFn (fun s => [formulaClausesCond s]) :=
    IsPolyTimeFn.boolNot (IsPolyTimeFn.fst.comp IsPolyTimeFn.fst |>.isEmpty)
  have hStep : IsPolyTimeFn formulaClausesStep := by
    have hcur := IsPolyTimeFn.fst.comp IsPolyTimeFn.fst
    have hbase := IsPolyTimeFn.fst.comp IsPolyTimeFn.snd
    have hacc := IsPolyTimeFn.snd
    have hcl := hcur.listHead
    have hu := (hcl.comp IsPolyTimeFn.fst).clauseLitBits true
    have hv := ((hcl.comp IsPolyTimeFn.snd).comp IsPolyTimeFn.fst).clauseLitBits false
    have hw := ((hcl.comp IsPolyTimeFn.snd).comp IsPolyTimeFn.snd).clauseLitBits false
    have hcw := IsPolyTimeFn.clauseWordsBits hu hv hw hbase
    exact (hcur.listTail.pair (hbase.natAdd (IsPolyTimeFn.const (natToBits 9)))).pair (hcw.listCons hacc)
  have hLoop := IsPolyTimeFn.boundedLoop hCond hStep Polynomial.X
    (15000 * Polynomial.X * Polynomial.X + 40000 * Polynomial.X + 100)
    (fun s => by
      simpa [Polynomial.eval_X] using formulaClauses_term s.length s
        (le_trans (pairFst_length_le (pairFst s)) (pairFst_length_le s)))
    (fun s k hk => by
      have hlen := (formulaClauses_len k s).2.2
      have h1 := pairFst_length_le s
      have h2 := pairSnd_length_le s
      have h3 := pairFst_length_le (pairFst s)
      have h4 := pairSnd_length_le (pairFst s)
      simp only [Polynomial.eval_X] at hk
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
      nlinarith)
  exact (((hc.pair hb).pair (IsPolyTimeFn.const [])).comp hLoop).comp
    (IsPolyTimeFn.snd.listReverse.listFlatten)

noncomputable def unaryMul9 (u : List Bool) : List Bool :=
  let u3 := u ++ u ++ u
  u3 ++ u3 ++ u3

noncomputable def unaryMul20 (u : List Bool) : List Bool :=
  let u5 := u ++ u ++ u ++ u ++ u
  let u10 := u5 ++ u5
  u10 ++ u10

private lemma unaryMul9_replicate (n : ℕ) :
    unaryMul9 (List.replicate n true) = List.replicate (9 * n) true := by
  dsimp [unaryMul9]
  simp only [← List.replicate_add]
  congr 1; ring

private lemma unaryMul20_replicate (n : ℕ) :
    unaryMul20 (List.replicate n true) = List.replicate (20 * n) true := by
  dsimp [unaryMul20]
  simp only [← List.replicate_add]
  congr 1; ring

private lemma IsPolyTimeFn.unaryMul9 {f : List Bool → List Bool} (hf : IsPolyTimeFn f) :
    IsPolyTimeFn (fun x => ComplexityFMCInclusion.unaryMul9 (f x)) := by
  have hf3 := (hf.append hf).append hf
  exact (hf3.append hf3).append hf3

private lemma IsPolyTimeFn.unaryMul20 {f : List Bool → List Bool} (hf : IsPolyTimeFn f) :
    IsPolyTimeFn (fun x => ComplexityFMCInclusion.unaryMul20 (f x)) := by
  have hf5 := (((hf.append hf).append hf).append hf).append hf
  have hf10 := hf5.append hf5
  exact hf10.append hf10

/-- Polynomial-time Section 3 reduction from `NAE3SATLanguage` to variable-alphabet FMC inclusion. -/
noncomputable def unboundedReductionMap (x : List Bool) : List Bool :=
  if isValidNAE3SAT x then
    let uVars := pairFst x
    let clsBits := pairSnd x
    let uM := natToUnaryBounded (encodePair clsBits (listLength clsBits))
    let uA := unaryMul20 uVars ++ unaryMul9 uM ++ [true, true]
    let n2Plus2 := natAdd (natToBits 2) (natMul (natToBits 2) (unaryToNat uVars))
    let pinWords := encodeList ([[0, 0], [1, 1], [0, 1], [0, 0, 1]].map encodeNatWord)
    let varWords := listFlatten (listMapWithEnv (fun q => varGadgetWordsBits (pairFst q) (pairSnd q))
      (encodePair n2Plus2 (natRangeUnary uVars)))
    let base0 := natAdd (natToBits 2) (natMul (natToBits 20) (unaryToNat uVars))
    let clauseWords := formulaClausesMap base0 clsBits
    encodePair uA (listAppend pinWords (listAppend varWords clauseWords))
  else []

theorem unboundedReductionMap_encodeNAE3SAT (Φ : NAE3SATInst) :
    unboundedReductionMap (encodeNAE3SAT Φ) =
      encodeVarCodeInst (20 * Φ.numVars + 9 * Φ.clauses.length + 2) (unboundedDict Φ) := by
  dsimp [unboundedReductionMap]
  have hv := (isValidNAE3SAT_iff (encodeNAE3SAT Φ)).mpr ⟨Φ, rfl⟩
  rw [hv]
  simp only [↓reduceIte, encodeNAE3SAT, pairFst_encodePair, pairSnd_encodePair,
    unaryToNat_replicate, bitsToNat_natToBits, natRangeUnary_replicate]
  have hM_le : Φ.clauses.length ≤ (encodeList (Φ.clauses.map fun cl =>
      encodeNAEClauseBits ((cl.1.1.val, cl.1.2), (cl.2.1.1.val, cl.2.1.2), (cl.2.2.1.val, cl.2.2.2)))).length := by
    rw [encodeList_length]
    have h1 : Φ.clauses.length ≤ ((Φ.clauses.map fun cl =>
        encodeNAEClauseBits ((cl.1.1.val, cl.1.2), (cl.2.1.1.val, cl.2.1.2), (cl.2.2.1.val, cl.2.2.2))).map
        (fun x => 2 * x.length + 2)).sum := by
      have h2 : Φ.clauses.length ≤ ((Φ.clauses.map fun _ => 2)).sum := by simp; omega
      have h3 : (Φ.clauses.map fun _ => 2).sum ≤ ((Φ.clauses.map fun cl =>
          encodeNAEClauseBits ((cl.1.1.val, cl.1.2), (cl.2.1.1.val, cl.2.1.2), (cl.2.2.1.val, cl.2.2.2))).map
          (fun x => 2 * x.length + 2)).sum := by
        clear h2
        induction Φ.clauses with
        | nil => simp
        | cons _ _ ih => simp only [List.map_cons, List.sum_cons]; omega
      omega
    exact h1
  rw [listLength_encodeList, List.length_map, natToUnaryBounded_encodePair, bitsToNat_natToBits,
    min_eq_right hM_le, unaryMul20_replicate, unaryMul9_replicate]
  have huA : List.replicate (20 * Φ.numVars) true ++ List.replicate (9 * Φ.clauses.length) true ++ [true, true] =
      List.replicate (20 * Φ.numVars + 9 * Φ.clauses.length + 2) true := by
    rw [← List.replicate_add, show ([true, true] : List Bool) = List.replicate 2 true from rfl,
      ← List.replicate_add]
  rw [huA]
  have hvar : listFlatten (listMapWithEnv (fun q => varGadgetWordsBits (pairFst q) (pairSnd q))
      (encodePair (natToBits (2 + 2 * Φ.numVars)) (encodeList ((List.range Φ.numVars).map natToBits)))) =
      encodeList (((List.range Φ.numVars).flatMap fun v =>
        let xPos := 2 + 2 * v; let xNeg := 2 + 2 * v + 1;
        let b1 := 2 + 2 * Φ.numVars + 18 * v; let b2 := b1 + 9;
        [[xPos, xPos], [xNeg, xNeg]] ++ clauseWordsNat 0 xPos xNeg b1 ++ clauseWordsNat 1 xPos xNeg b2).map encodeNatWord) := by
    rw [listMapWithEnv_encodeList]
    simp only [pairFst_encodePair, pairSnd_encodePair, List.map_map, Function.comp_def,
      varGadgetWordsBits_eq]
    rw [show (List.map (fun v => encodeList (List.map encodeNatWord
        (let xPos := 2 + 2 * v; let xNeg := 2 + 2 * v + 1;
         let b1 := 2 + 2 * Φ.numVars + 18 * v; let b2 := b1 + 9;
         [[xPos, xPos], [xNeg, xNeg]] ++ clauseWordsNat 0 xPos xNeg b1 ++ clauseWordsNat 1 xPos xNeg b2)))
        (List.range Φ.numVars)) =
        List.map encodeList (List.map (fun v => List.map encodeNatWord
          (let xPos := 2 + 2 * v; let xNeg := 2 + 2 * v + 1;
           let b1 := 2 + 2 * Φ.numVars + 18 * v; let b2 := b1 + 9;
           [[xPos, xPos], [xNeg, xNeg]] ++ clauseWordsNat 0 xPos xNeg b1 ++ clauseWordsNat 1 xPos xNeg b2))
          (List.range Φ.numVars)) from by simp only [List.map_map, Function.comp_def]]
    rw [listFlatten_encodeList]
    congr 1
    rw [List.map_flatMap]
    rfl
  have hcls : formulaClausesMap (natToBits (2 + 20 * Φ.numVars))
      (encodeList (Φ.clauses.map fun cl =>
        encodeNAEClauseBits ((cl.1.1.val, cl.1.2), (cl.2.1.1.val, cl.2.1.2), (cl.2.2.1.val, cl.2.2.2)))) =
      encodeList (((List.zipIdx Φ.clauses).flatMap fun (cl, j) =>
        let lit (l : Fin Φ.numVars × Bool) (flip : Bool) : ℕ :=
          if xor l.2 flip then 2 + 2 * l.1.val else 2 + 2 * l.1.val + 1
        clauseWordsNat (lit cl.1 true) (lit cl.2.1 false) (lit cl.2.2 false)
          (2 + 20 * Φ.numVars + 9 * j)).map encodeNatWord) := by
    dsimp [formulaClausesMap, boundedLoopFn]
    simp only [Polynomial.eval_X]
    have hle : (encodeList (Φ.clauses.map fun cl =>
        encodeNAEClauseBits ((cl.1.1.val, cl.1.2), (cl.2.1.1.val, cl.2.1.2), (cl.2.2.1.val, cl.2.2.2)))).length ≤
        (encodePair (encodePair (encodeList (Φ.clauses.map fun cl =>
          encodeNAEClauseBits ((cl.1.1.val, cl.1.2), (cl.2.1.1.val, cl.2.1.2), (cl.2.2.1.val, cl.2.2.2))))
          (natToBits (2 + 20 * Φ.numVars))) ([] : List Bool)).length := by
      simp only [encodePair_length]; omega
    have hspec := formulaClauses_loop_spec Φ.clauses 0 [] _ hle
    simp only [Nat.mul_zero, Nat.add_zero, List.append_nil, encodeList_nil] at hspec
    rw [hspec, listReverse_encodeList, List.map_reverse, List.reverse_reverse]
    rw [show (List.map (fun p : ((Fin Φ.numVars × Bool) × (Fin Φ.numVars × Bool) × (Fin Φ.numVars × Bool)) × ℕ =>
        encodeList (List.map encodeNatWord
          (let lit (l : Fin Φ.numVars × Bool) (flip : Bool) : ℕ :=
            if xor l.2 flip then 2 + 2 * l.1.val else 2 + 2 * l.1.val + 1
           clauseWordsNat (lit p.1.1 true) (lit p.1.2.1 false) (lit p.1.2.2 false) (2 + 20 * Φ.numVars + 9 * p.2))))
        (List.zipIdx Φ.clauses)) =
        List.map encodeList (List.map (fun p : ((Fin Φ.numVars × Bool) × (Fin Φ.numVars × Bool) × (Fin Φ.numVars × Bool)) × ℕ =>
          List.map encodeNatWord
            (let lit (l : Fin Φ.numVars × Bool) (flip : Bool) : ℕ :=
              if xor l.2 flip then 2 + 2 * l.1.val else 2 + 2 * l.1.val + 1
             clauseWordsNat (lit p.1.1 true) (lit p.1.2.1 false) (lit p.1.2.2 false) (2 + 20 * Φ.numVars + 9 * p.2)))
          (List.zipIdx Φ.clauses)) from by simp only [List.map_map, Function.comp_def]]
    rw [listFlatten_encodeList]
    congr 1
    rw [List.map_flatMap]
    rfl
  rw [hvar, hcls, listAppend_encodeList, listAppend_encodeList]
  unfold encodeVarCodeInst unboundedDict
  simp only [List.map_append, List.append_assoc]

theorem isPolyTimeFn_unboundedReductionMap : IsPolyTimeFn unboundedReductionMap := by
  have huVars := IsPolyTimeFn.fst
  have hcls := IsPolyTimeFn.snd
  have huM := hcls.natToUnaryBounded hcls.listLength
  have huA := ((huVars.unaryMul20).append (huM.unaryMul9)).append (IsPolyTimeFn.const [true, true])
  have hn2Plus2 := (IsPolyTimeFn.const (natToBits 2)).natAdd
    ((IsPolyTimeFn.const (natToBits 2)).natMul huVars.unaryToNat)
  have hpin := IsPolyTimeFn.const (encodeList ([[0, 0], [1, 1], [0, 1], [0, 0, 1]].map encodeNatWord))
  have hvar := ((hn2Plus2.pair huVars.natRangeUnary).comp
    (IsPolyTimeFn.listMapWithEnv isPolyTimeFn_varGadgetWordsBits)).listFlatten
  have hbase0 := (IsPolyTimeFn.const (natToBits 2)).natAdd
    ((IsPolyTimeFn.const (natToBits 20)).natMul huVars.unaryToNat)
  have hclsWords := IsPolyTimeFn.formulaClausesMap hbase0 hcls
  have hbody := huA.pair (hpin.listAppend (hvar.listAppend hclsWords))
  have hite := IsPolyTimeFn.ite isPolyTimeFn_isValidNAE3SAT hbody (IsPolyTimeFn.const [])
  convert hite using 2
  simp only [unboundedReductionMap, natAdd, natMul, Function.comp_def]

end UnboundedReductionMap

/-! ## Section 4B: Polynomial-Time Binary Logarithmic-Cap Reduction (`Graph3Colorable` → `Binary*`) -/

section BinaryReductionMap

noncomputable def guardedStep (step : List Bool → List Bool) (s : List Bool) : List Bool :=
  if decide ((step (pairSnd s)).length ≤ (pairFst s).length) then
    encodePair (pairFst s) (step (pairSnd s))
  else s

noncomputable def guardedIter (cap init step : List Bool → List Bool) (bound : Polynomial ℕ)
    (x : List Bool) : List Bool :=
  pairSnd (repeatPolyFn (fun z => encodePair (cap z) (init z)) (guardedStep step) bound x)

private lemma guardedStep_iterate_bound (step : List Bool → List Bool) (c₀ s₀ : List Bool) :
    ∀ k : ℕ, pairFst (Nat.iterate (guardedStep step) k (encodePair c₀ s₀)) = c₀ ∧
      (pairSnd (Nat.iterate (guardedStep step) k (encodePair c₀ s₀))).length ≤ max c₀.length s₀.length ∧
      (Nat.iterate (guardedStep step) k (encodePair c₀ s₀)).length ≤ 2 * c₀.length + 1 + max c₀.length s₀.length
  | 0 => by simp [encodePair_length]
  | k + 1 => by
    rw [Function.iterate_succ_apply']
    have ih := guardedStep_iterate_bound step c₀ s₀ k
    by_cases h : (step (pairSnd (Nat.iterate (guardedStep step) k (encodePair c₀ s₀)))).length ≤
        c₀.length
    · have hstep : guardedStep step (Nat.iterate (guardedStep step) k (encodePair c₀ s₀)) =
          encodePair c₀ (step (pairSnd (Nat.iterate (guardedStep step) k (encodePair c₀ s₀)))) := by
        conv_lhs => rw [guardedStep]
        simp only [ih.1, decide_eq_true h, ↓reduceIte]
      rw [hstep]
      simp only [pairFst_encodePair, pairSnd_encodePair, encodePair_length]
      exact ⟨trivial, le_trans h (le_max_left _ _), by omega⟩
    · have hstep : guardedStep step (Nat.iterate (guardedStep step) k (encodePair c₀ s₀)) =
          Nat.iterate (guardedStep step) k (encodePair c₀ s₀) := by
        conv_lhs => rw [guardedStep]
        simp only [ih.1, decide_eq_false h, Bool.false_eq_true, ↓reduceIte]
      rw [hstep]
      exact ih

private lemma guardedIter_eq_iterate {cap init step : List Bool → List Bool} {bound : Polynomial ℕ}
    {x : List Bool} (hcap : ∀ k < bound.eval x.length, (Nat.iterate step (k + 1) (init x)).length ≤ (cap x).length) :
    guardedIter cap init step bound x = Nat.iterate step (bound.eval x.length) (init x) := by
  have haux : ∀ k ≤ bound.eval x.length,
      Nat.iterate (guardedStep step) k (encodePair (cap x) (init x)) =
        encodePair (cap x) (Nat.iterate step k (init x)) := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega)]
      unfold guardedStep
      simp only [pairFst_encodePair, pairSnd_encodePair]
      have hlen := hcap k (by omega)
      rw [Function.iterate_succ_apply'] at hlen
      rw [ite_eq_left (decide_eq_true hlen)]
  dsimp [guardedIter, repeatPolyFn]
  rw [haux _ (le_refl _), pairSnd_encodePair]

private lemma IsPolyTimeFn.guardedIter {cap init step : List Bool → List Bool}
    (hcap : IsPolyTimeFn cap) (hinit : IsPolyTimeFn init) (hstep : IsPolyTimeFn step)
    (bound : Polynomial ℕ) :
    IsPolyTimeFn (ComplexityFMCInclusion.guardedIter cap init step bound) := by
  rcases hcap.output_length_bound with ⟨pcap, hpcap⟩
  rcases hinit.output_length_bound with ⟨pinit, hpinit⟩
  have hgstep : IsPolyTimeFn (guardedStep step) := by
    have hnext := IsPolyTimeFn.snd.comp hstep
    exact IsPolyTimeFn.ite (hnext.lenLe IsPolyTimeFn.fst) (IsPolyTimeFn.fst.pair hnext) IsPolyTimeFn.id
  have hrep := IsPolyTimeFn.repeatPoly (hcap.pair hinit) hgstep bound (3 * pcap + pinit + 1) (fun x k _ => by
    have hb := (guardedStep_iterate_bound step (cap x) (init x) k).2.2
    have hc := hpcap x
    have hi := hpinit x
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_one]
    omega)
  exact hrep.comp IsPolyTimeFn.snd

private lemma encodeList_length_ge (L : List (List Bool)) : L.length ≤ (encodeList L).length := by
  rw [encodeList_length]
  induction L with
  | nil => simp
  | cons _ _ ih => simp only [List.map_cons, List.sum_cons, List.length_cons]; omega

private lemma chooseBinaryParams_r_le (n m : ℕ) : (chooseBinaryParams n m).r ≤ n + m + 4 := by
  set rStar := (chooseBinaryParams n m).r
  have h2 := two_pow_k_le_poly n m
  change 2 ^ (2 * rStar) ≤ 256 * (n + m + 1) ^ 2 at h2
  by_contra hgt
  have hge : n + m + 5 ≤ rStar := by omega
  have hpow_ge : 2 ^ (2 * (n + m + 5)) ≤ 2 ^ (2 * rStar) := Nat.pow_le_pow_right (by omega) (by omega)
  have h256 : 2 ^ (2 * (n + m + 5)) = 1024 * 4 ^ (n + m) := by
    rw [show 2 * (n + m + 5) = 10 + 2 * (n + m) by omega, pow_add, pow_mul]; norm_num
  rw [h256] at hpow_ge
  have hlin : ∀ t : ℕ, (t + 1) ^ 2 ≤ 4 ^ t := by
    intro t; induction t with
    | zero => norm_num
    | succ t ih =>
      have h1 : (t + 1 + 1) ^ 2 = t ^ 2 + 4 * t + 4 := by ring
      have h2 : 4 * (t + 1) ^ 2 = 4 * t ^ 2 + 8 * t + 4 := by ring
      have h3 : (t + 1 + 1) ^ 2 ≤ 4 * (t + 1) ^ 2 := by omega
      calc (t + 1 + 1) ^ 2 ≤ 4 * (t + 1) ^ 2 := h3
        _ ≤ 4 * 4 ^ t := Nat.mul_le_mul_left 4 ih
        _ = 4 ^ (t + 1) := by rw [pow_succ]; ring
  have := Nat.mul_le_mul_left 1024 (hlin (n + m))
  nlinarith

private lemma pow2Unary_reverse_replicate (k : ℕ) :
    (pow2Unary (List.replicate k true)).reverse = true :: List.replicate k false := by
  rw [pow2Unary_eq, List.length_replicate, natToBits_two_pow, List.reverse_append, List.reverse_replicate]
  rfl

private lemma natToBits_length_mono {a b : ℕ} (hab : a ≤ b) :
    (natToBits a).length ≤ (natToBits b).length :=
  natToBits_length_le (natToBits b).length a (lt_of_le_of_lt hab (by
    simpa [bitsToNat_natToBits] using bitsToNat_lt_two_pow (natToBits b)))

noncomputable def unaryMul6 (u : List Bool) : List Bool :=
  let u3 := u ++ u ++ u
  u3 ++ u3

private lemma unaryMul6_replicate (n : ℕ) :
    unaryMul6 (List.replicate n true) = List.replicate (6 * n) true := by
  dsimp [unaryMul6]
  simp only [← List.replicate_add]
  congr 1; omega

private lemma IsPolyTimeFn.unaryMul6 {f : List Bool → List Bool} (hf : IsPolyTimeFn f) :
    IsPolyTimeFn (fun x => ComplexityFMCInclusion.unaryMul6 (f x)) := by
  have hf3 := (hf.append hf).append hf
  exact hf3.append hf3

noncomputable def unaryMul12 (u : List Bool) : List Bool :=
  let u6 := unaryMul6 u
  u6 ++ u6

private lemma unaryMul12_replicate (n : ℕ) :
    unaryMul12 (List.replicate n true) = List.replicate (12 * n) true := by
  dsimp [unaryMul12]
  rw [unaryMul6_replicate, ← List.replicate_add]
  congr 1; omega

private lemma IsPolyTimeFn.unaryMul12 {f : List Bool → List Bool} (hf : IsPolyTimeFn f) :
    IsPolyTimeFn (fun x => ComplexityFMCInclusion.unaryMul12 (f x)) :=
  hf.unaryMul6.append hf.unaryMul6

def pascalZipAux (cap : ℕ) : ℕ → List ℕ → List ℕ
  | prev, [] => if prev = 0 then [] else [prev]
  | prev, h :: t => min cap (prev + h) :: pascalZipAux cap h t

private lemma pascalZipAux_eq_choose (cap : ℕ) (hcap : 1 ≤ cap) (i : ℕ) :
    pascalZipAux cap 0 ((List.range (i + 1)).map (fun j => min cap (Nat.choose i j))) =
      (List.range (i + 2)).map (fun j => min cap (Nat.choose (i + 1) j)) := by
  have hgen : ∀ (k : ℕ) (hk : k ≤ i + 1),
      pascalZipAux cap (if k = 0 then 0 else min cap (Nat.choose i (k - 1)))
        (((List.range (i + 1)).drop k).map (fun j => min cap (Nat.choose i j))) =
        ((List.range (i + 2)).drop k).map (fun j => min cap (Nat.choose (i + 1) j)) := by
    intro k hk
    have hrec : ∀ d : ℕ, k + d = i + 1 →
        pascalZipAux cap (if k = 0 then 0 else min cap (Nat.choose i (k - 1)))
          (((List.range (i + 1)).drop k).map (fun j => min cap (Nat.choose i j))) =
          ((List.range (i + 2)).drop k).map (fun j => min cap (Nat.choose (i + 1) j)) := by
      intro d
      induction d generalizing k with
      | zero =>
        intro hd
        have hkeq : k = i + 1 := by omega
        subst hkeq
        have hdrop1 : (List.range (i + 1)).drop (i + 1) = [] := List.drop_of_length_le (by simp)
        have hdrop2 : (List.range (i + 2)).drop (i + 1) = [i + 1] := by
          rw [List.range_succ, List.drop_append_of_le_length (by simp)]
          simp
        rw [hdrop1, hdrop2]
        simp [pascalZipAux, hcap]
      | succ d ih =>
        intro hd
        have hk_lt : k < i + 1 := by omega
        have hdrop1 : (List.range (i + 1)).drop k = k :: (List.range (i + 1)).drop (k + 1) := by
          rw [← List.cons_getElem_drop_succ (h := by simp; omega)]
          simp
        have hdrop2 : (List.range (i + 2)).drop k = k :: (List.range (i + 2)).drop (k + 1) := by
          rw [← List.cons_getElem_drop_succ (h := by simp; omega)]
          simp
        have ih' := ih (k + 1) (by omega) (by omega)
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel] at ih'
        rw [hdrop1, List.map_cons, pascalZipAux, ih', hdrop2, List.map_cons]
        congr 1
        cases k with
        | zero => simp
        | succ k' =>
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
          rw [Nat.choose_succ_succ i k', Nat.succ_eq_add_one]
          omega
    exact hrec (i + 1 - k) (by omega)
  simpa using hgen 0 (Nat.zero_le _)

noncomputable def pascalClampStep (s : List Bool) : List Bool :=
  let capBits := pairFst (pairFst s)
  let prevVal := pairSnd (pairFst s)
  let curRow := pairFst (pairSnd s)
  let acc := pairSnd (pairSnd s)
  if curRow.isEmpty then
    if prevVal.isEmpty then s
    else encodePair (encodePair capBits []) (encodePair [] (listCons prevVal acc))
  else
    let h := listHead curRow
    let sum := natAdd prevVal h
    let val := if decide (bitsToNat sum ≤ bitsToNat capBits) then sum else capBits
    encodePair (encodePair capBits h) (encodePair (listTail curRow) (listCons val acc))

noncomputable def pascalClampNext (capAndRow : List Bool) : List Bool :=
  let cap := 10 * (Polynomial.X + 3) * (Polynomial.X + 3) + 50
  listReverse (pairSnd (pairSnd (guardedIter
    (fun z => List.replicate (cap.eval z.length) true)
    (fun z => encodePair (encodePair (pairFst z) []) (encodePair (pairSnd z) []))
    pascalClampStep (Polynomial.X + 2) capAndRow)))

private lemma isPolyTimeFn_pascalClampNext : IsPolyTimeFn pascalClampNext := by
  have hStep : IsPolyTimeFn pascalClampStep := by
    have hcap := IsPolyTimeFn.fst.comp IsPolyTimeFn.fst
    have hprev := IsPolyTimeFn.fst.comp IsPolyTimeFn.snd
    have hcur := IsPolyTimeFn.snd.comp IsPolyTimeFn.fst
    have hacc := IsPolyTimeFn.snd.comp IsPolyTimeFn.snd
    have h1 := IsPolyTimeFn.ite hprev.isEmpty IsPolyTimeFn.id
      ((hcap.pair (IsPolyTimeFn.const [])).pair ((IsPolyTimeFn.const []).pair (hprev.listCons hacc)))
    have hh := hcur.listHead
    have hsum := hprev.natAdd hh
    have hval := IsPolyTimeFn.ite (hsum.natLe hcap) hsum hcap
    have h2 := (hcap.pair hh).pair (hcur.listTail.pair (hval.listCons hacc))
    have hite := IsPolyTimeFn.ite hcur.isEmpty h1 h2
    convert hite using 1
    ext s
    simp only [pascalClampStep, ComplexityFMCInclusion.natAdd, Function.comp_def]
    rfl
  have hCap := isPolyTimeFn_unaryPoly (10 * (Polynomial.X + 3) * (Polynomial.X + 3) + 50)
  have hInit := (IsPolyTimeFn.fst.pair (IsPolyTimeFn.const [])).pair
    (IsPolyTimeFn.snd.pair (IsPolyTimeFn.const []))
  have hG := IsPolyTimeFn.guardedIter hCap hInit hStep (Polynomial.X + 2)
  exact (hG.comp IsPolyTimeFn.snd |>.comp IsPolyTimeFn.snd).listReverse

set_option maxHeartbeats 400000 in
private lemma pascalClampNext_eq (cap : ℕ) (hcap : 1 ≤ cap) (row : List ℕ)
    (hrow_le : ∀ a ∈ row, a ≤ cap) (hrow_ne : row ≠ []) (hrow_last : row.getLast? = some 1) :
    pascalClampNext (encodePair (natToBits cap) (encodeList (row.map natToBits))) =
      encodeList ((pascalZipAux cap 0 row).map natToBits) := by
  set z := encodePair (natToBits cap) (encodeList (row.map natToBits))
  have hz_cap : (natToBits cap).length ≤ z.length := by
    dsimp [z]; rw [encodePair_length]; omega
  have hz_row : row.length ≤ z.length := by
    dsimp [z]; rw [encodePair_length]
    have h1 := encodeList_length_ge (row.map natToBits)
    rw [List.length_map] at h1
    omega
  have hlist_bnd : ∀ (L : List ℕ), (∀ a ∈ L, a ≤ cap) → L.length ≤ z.length + 1 →
      (encodeList (L.map natToBits)).length ≤ (z.length + 1) * (2 * z.length + 2) := by
    intro L hL hLl
    rw [encodeList_length]
    have hle1 : ((L.map natToBits).map (fun x => 2 * x.length + 2)).sum ≤
        L.length * (2 * z.length + 2) := by
      clear hLl
      induction L with
      | nil => simp
      | cons x xs ihx =>
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        have hx := le_trans (natToBits_length_mono (hL x (by simp))) hz_cap
        have ihx' := ihx (fun v hv => hL v (by simp [hv]))
        nlinarith
    exact le_trans hle1 (Nat.mul_le_mul_right _ hLl)
  have hstate_bnd : ∀ (cur' acc' : List ℕ) (prev' : ℕ),
      prev' ≤ cap → (∀ a ∈ cur', a ≤ cap) → (∀ a ∈ acc', a ≤ cap) →
      acc'.length + cur'.length ≤ row.length + 1 →
      (encodePair (encodePair (natToBits cap) (natToBits prev'))
        (encodePair (encodeList (cur'.map natToBits)) (encodeList (acc'.map natToBits)))).length ≤
        10 * (z.length + 3) * (z.length + 3) + 50 := by
    intro cur' acc' prev' hp' hc' ha' hl'
    have hp_len : (natToBits prev').length ≤ z.length :=
      le_trans (natToBits_length_mono hp') hz_cap
    have hc_len := hlist_bnd cur' hc' (by omega)
    have ha_len := hlist_bnd acc' ha' (by omega)
    simp only [encodePair_length]
    nlinarith
  have hstep_spec : ∀ (cur acc : List ℕ) (prev : ℕ) (k : ℕ),
      prev ≤ cap → (∀ a ∈ cur, a ≤ cap) → (∀ a ∈ acc, a ≤ cap) →
      (cur = [] → prev ≠ 0) → (cur ≠ [] → cur.getLast? = some 1) →
      acc.length + cur.length ≤ row.length →
      (Nat.iterate pascalClampStep k (encodePair (encodePair (natToBits cap) (natToBits prev))
        (encodePair (encodeList (cur.map natToBits)) (encodeList (acc.map natToBits))))).length ≤
        10 * (z.length + 3) * (z.length + 3) + 50 ∧
      (cur.length + 1 ≤ k →
        Nat.iterate pascalClampStep k (encodePair (encodePair (natToBits cap) (natToBits prev))
          (encodePair (encodeList (cur.map natToBits)) (encodeList (acc.map natToBits)))) =
        encodePair (encodePair (natToBits cap) [])
          (encodePair [] (encodeList (((pascalZipAux cap prev cur).reverse ++ acc).map natToBits)))) := by
    intro cur
    induction cur with
    | nil =>
      intro acc prev k hprev _ hacc hprev_ne _ hlen_acc
      rcases k with _ | k
      · exact ⟨hstate_bnd [] acc prev hprev (by simp) hacc (by simp only [List.length_nil] at hlen_acc ⊢; omega),
          fun hk => by omega⟩
      · have hne_p : natToBits prev ≠ [] := by
          have hp0 := hprev_ne rfl
          intro h0
          have hv := congrArg bitsToNat h0
          simp only [bitsToNat_natToBits, bitsToNat] at hv
          exact hp0 hv
        have hstep1 : pascalClampStep (encodePair (encodePair (natToBits cap) (natToBits prev))
            (encodePair (encodeList ([] : List (List Bool))) (encodeList (acc.map natToBits)))) =
            encodePair (encodePair (natToBits cap) [])
              (encodePair [] (encodeList ((prev :: acc).map natToBits))) := by
          unfold pascalClampStep
          simp only [pairFst_encodePair, pairSnd_encodePair, encodeList_nil, List.isEmpty_nil,
            ↓reduceIte, List.isEmpty_eq_false_iff.mpr hne_p, Bool.false_eq_true,
            listCons_encodeList, List.map_cons]
        have hstep_fix : ∀ m : ℕ, Nat.iterate pascalClampStep m
            (encodePair (encodePair (natToBits cap) [])
              (encodePair [] (encodeList ((prev :: acc).map natToBits)))) =
            encodePair (encodePair (natToBits cap) [])
              (encodePair [] (encodeList ((prev :: acc).map natToBits))) := by
          intro m; induction m with
          | zero => rfl
          | succ m ihm =>
            rw [Function.iterate_succ_apply', ihm]
            unfold pascalClampStep
            simp [pairFst_encodePair, pairSnd_encodePair]
        rw [Function.iterate_succ_apply, List.map_nil, hstep1, hstep_fix]
        refine ⟨?_, fun _ => ?_⟩
        · have hb := hstate_bnd [] (prev :: acc) 0 (by omega) (by simp)
            (fun a ha => by rcases List.mem_cons.mp ha with rfl | ha; exact hprev; exact hacc a ha)
            (by simp only [List.length_cons, List.length_nil] at hlen_acc ⊢; omega)
          rw [show natToBits 0 = [] by simp [natToBits]] at hb
          exact hb
        · simp [pascalZipAux, hprev_ne rfl]
    | cons u us ih =>
      intro acc prev k hprev hcur hacc _ hlast hlen_acc
      rcases k with _ | k
      · exact ⟨hstate_bnd (u :: us) acc prev hprev hcur hacc (by simp only [List.length_cons] at hlen_acc ⊢; omega),
          fun hk => by simp at hk⟩
      · have hstep1 : pascalClampStep (encodePair (encodePair (natToBits cap) (natToBits prev))
            (encodePair (encodeList ((u :: us).map natToBits)) (encodeList (acc.map natToBits)))) =
            encodePair (encodePair (natToBits cap) (natToBits u))
              (encodePair (encodeList (us.map natToBits))
                (encodeList ((min cap (prev + u) :: acc).map natToBits))) := by
          unfold pascalClampStep
          simp only [pairFst_encodePair, pairSnd_encodePair, List.map_cons, encodeList_cons,
            List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
          simp only [← encodeList_cons, listHead_encodeList_cons, listTail_encodeList_cons,
            natAdd_bits, bitsToNat_natToBits, listCons_encodeList]
          by_cases hle : prev + u ≤ cap
          · simp only [decide_eq_true hle, ↓reduceIte, min_eq_right hle]
          · simp only [decide_eq_false hle, Bool.false_eq_true, ↓reduceIte, min_eq_left (le_of_not_ge hle)]
        have hus_ne : us = [] → u ≠ 0 := by
          intro h0; subst h0
          have hl1 := hlast (List.cons_ne_nil u [])
          simp only [List.getLast?_singleton, Option.some.injEq] at hl1
          omega
        have hus_last : us ≠ [] → us.getLast? = some 1 := by
          intro hne
          rcases us with _ | ⟨u', us'⟩
          · exact absurd rfl hne
          · rw [← List.getLast?_cons_cons]
            exact hlast (List.cons_ne_nil _ _)
        have ih_res := ih (min cap (prev + u) :: acc) u k
          (hcur u (by simp)) (fun a ha => hcur a (by simp [ha]))
          (fun a ha => by rcases List.mem_cons.mp ha with rfl | ha; exact min_le_left _ _; exact hacc a ha)
          hus_ne hus_last (by simp only [List.length_cons] at hlen_acc ⊢; omega)
        rw [Function.iterate_succ_apply, hstep1]
        refine ⟨ih_res.1, fun hk => ?_⟩
        rw [ih_res.2 (by simp only [List.length_cons] at hk ⊢; omega)]
        simp only [pascalZipAux, List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append]
  dsimp [pascalClampNext]
  have hz_bound : ∀ k < (Polynomial.X + 2 : Polynomial ℕ).eval z.length,
      (Nat.iterate pascalClampStep (k + 1)
        (encodePair (encodePair (pairFst z) []) (encodePair (pairSnd z) []))).length ≤
        (List.replicate ((10 * (Polynomial.X + 3) * (Polynomial.X + 3) + 50 : Polynomial ℕ).eval z.length) true).length := by
    intro k _
    have hs := (hstep_spec row [] 0 (k + 1) (by omega) hrow_le (by simp)
      (fun h => absurd h hrow_ne) (fun _ => hrow_last) (by simp)).1
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X,
      List.length_replicate]
    rw [show pairFst z = natToBits cap from pairFst_encodePair _ _,
      show pairSnd z = encodeList (row.map natToBits) from pairSnd_encodePair _ _]
    rw [show natToBits 0 = [] by simp [natToBits], List.map_nil, encodeList_nil] at hs
    exact hs
  rw [@guardedIter_eq_iterate
    (fun w => List.replicate ((10 * (Polynomial.X + 3) * (Polynomial.X + 3) + 50 : Polynomial ℕ).eval w.length) true)
    (fun w => encodePair (encodePair (pairFst w) []) (encodePair (pairSnd w) []))
    pascalClampStep (Polynomial.X + 2) z hz_bound]
  have hrow_len_le : row.length + 1 ≤ (Polynomial.X + 2 : Polynomial ℕ).eval z.length := by
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_ofNat]
    omega
  have hres := (hstep_spec row [] 0 ((Polynomial.X + 2 : Polynomial ℕ).eval z.length) (by omega) hrow_le
    (by simp) (fun h => absurd h hrow_ne) (fun _ => hrow_last) (by simp)).2 hrow_len_le
  simp only [List.map_nil, encodeList_nil, List.append_nil] at hres
  rw [show natToBits 0 = [] by simp [natToBits]] at hres
  have hres' : Nat.iterate pascalClampStep ((Polynomial.X + 2 : Polynomial ℕ).eval z.length)
      (encodePair (encodePair (pairFst z) []) (encodePair (pairSnd z) [])) =
      encodePair (encodePair (natToBits cap) [])
        (encodePair [] (encodeList ((pascalZipAux cap 0 row).reverse.map natToBits))) := by
    simp only [z, pairFst_encodePair, pairSnd_encodePair]
    exact hres
  rw [hres', pairSnd_encodePair, pairSnd_encodePair, listReverse_encodeList,
    ← List.map_reverse, List.reverse_reverse]

noncomputable def chooseRStep (s : List Bool) : List Bool :=
  let capBits := pairFst (pairFst s)
  let nmBits := pairSnd (pairFst s)
  let jBits := pairFst (pairFst (pairSnd s))
  let rowBits := pairSnd (pairFst (pairSnd s))
  let foundBits := pairSnd (pairSnd s)
  if !foundBits.isEmpty then s
  else if decide (2 ≤ bitsToNat jBits) && decide (bitsToNat nmBits ≤ bitsToNat (listGetNat rowBits jBits)) then
    encodePair (encodePair capBits nmBits) (encodePair (encodePair jBits rowBits) (natAdd jBits (natToBits 2)))
  else
    let row1 := pascalClampNext (encodePair capBits rowBits)
    let row2 := pascalClampNext (encodePair capBits row1)
    encodePair (encodePair capBits nmBits) (encodePair (encodePair (natAdd jBits (natToBits 1)) row2) [])

noncomputable def chooseRBits (uNM : List Bool) : List Bool :=
  let capPoly := 50 * (Polynomial.X + 10) * (Polynomial.X + 10) + 200
  pairSnd (pairSnd (guardedIter
    (fun z => List.replicate (capPoly.eval z.length) true)
    (fun z =>
      let capB := unaryToNat (z ++ [true])
      let nmB := unaryToNat z
      let r1 := pascalClampNext (encodePair capB (encodeList [natToBits 1]))
      let r2 := pascalClampNext (encodePair capB r1)
      encodePair (encodePair capB nmB) (encodePair (encodePair [] r2) []))
    chooseRStep (Polynomial.X + 5) uNM))

private lemma isPolyTimeFn_chooseRBits : IsPolyTimeFn chooseRBits := by
  have hStep : IsPolyTimeFn chooseRStep := by
    have hcap := IsPolyTimeFn.fst.comp IsPolyTimeFn.fst
    have hnm := IsPolyTimeFn.fst.comp IsPolyTimeFn.snd
    have hj := (IsPolyTimeFn.snd.comp IsPolyTimeFn.fst).comp IsPolyTimeFn.fst
    have hrow := (IsPolyTimeFn.snd.comp IsPolyTimeFn.fst).comp IsPolyTimeFn.snd
    have hfound := IsPolyTimeFn.snd.comp IsPolyTimeFn.snd
    have hcond := IsPolyTimeFn.boolAnd ((IsPolyTimeFn.const (natToBits 2)).natLe hj)
      (hnm.natLe (hrow.listGetNat hj))
    have ht := (hcap.pair hnm).pair ((hj.pair hrow).pair (hj.natAdd (IsPolyTimeFn.const (natToBits 2))))
    have hrow1 := (hcap.pair hrow).comp isPolyTimeFn_pascalClampNext
    have hrow2 := (hcap.pair hrow1).comp isPolyTimeFn_pascalClampNext
    have hf := (hcap.pair hnm).pair (((hj.natAdd (IsPolyTimeFn.const (natToBits 1))).pair hrow2).pair
      (IsPolyTimeFn.const []))
    have hite := IsPolyTimeFn.ite (IsPolyTimeFn.boolNot hfound.isEmpty) IsPolyTimeFn.id
      (IsPolyTimeFn.ite hcond ht hf)
    convert hite using 1
    ext s
    simp only [chooseRStep, ComplexityFMCInclusion.natAdd, bitsToNat_natToBits, Function.comp_def]
  have hCap := isPolyTimeFn_unaryPoly (50 * (Polynomial.X + 10) * (Polynomial.X + 10) + 200)
  have hInit : IsPolyTimeFn (fun z =>
      encodePair (encodePair (unaryToNat (z ++ [true])) (unaryToNat z))
        (encodePair (encodePair [] (pascalClampNext (encodePair (unaryToNat (z ++ [true]))
          (pascalClampNext (encodePair (unaryToNat (z ++ [true])) (encodeList [natToBits 1])))))) [])) := by
    have hcapB := (IsPolyTimeFn.id.append (IsPolyTimeFn.const [true])).unaryToNat
    have hnmB := IsPolyTimeFn.id.unaryToNat
    have hr1 := (hcapB.pair (IsPolyTimeFn.const (encodeList [natToBits 1]))).comp isPolyTimeFn_pascalClampNext
    have hr2 := (hcapB.pair hr1).comp isPolyTimeFn_pascalClampNext
    exact (hcapB.pair hnmB).pair (((IsPolyTimeFn.const []).pair hr2).pair (IsPolyTimeFn.const []))
  have hG := IsPolyTimeFn.guardedIter hCap hInit hStep (Polynomial.X + 5)
  exact hG.comp IsPolyTimeFn.snd |>.comp IsPolyTimeFn.snd

set_option maxHeartbeats 800000 in
private lemma chooseRBits_replicate (n m : ℕ) :
    chooseRBits (List.replicate (n + m) true) =
      natToBits (chooseBinaryParams n m).r := by
  set u := List.replicate (n + m) true
  set cap := n + m + 1
  have hcap : 1 ≤ cap := by omega
  have hr_spec := chooseBinaryParams_r_spec n m
  set rStar := (chooseBinaryParams n m).r
  have hr_ge4 : 4 ≤ rStar := (chooseBinaryParams n m).hr
  have hr_le : rStar ≤ n + m + 4 := chooseBinaryParams_r_le n m
  have hrow_step : ∀ i : ℕ,
      pascalClampNext (encodePair (natToBits cap)
        (encodeList (((List.range (i + 1)).map (fun j => min cap (Nat.choose i j))).map natToBits))) =
        encodeList (((List.range (i + 2)).map (fun j => min cap (Nat.choose (i + 1) j))).map natToBits) := by
    intro i
    rw [pascalClampNext_eq cap hcap ((List.range (i + 1)).map (fun j => min cap (Nat.choose i j)))
      (fun a ha => by rcases List.mem_map.mp ha with ⟨j, _, rfl⟩; exact min_le_left _ _)
      (by simp)
      (by
        rw [List.range_succ, List.map_append, List.getLast?_append_of_ne_nil _ (by simp)]
        simp [hcap]),
      pascalZipAux_eq_choose cap hcap i]
  have hrow0_eq : pascalClampNext (encodePair (natToBits cap) (encodeList [natToBits 1])) =
      encodeList (((List.range 2).map (fun j => min cap (Nat.choose 1 j))).map natToBits) := by
    have h0 : [natToBits 1] = ((List.range 1).map (fun j => min cap (Nat.choose 0 j))).map natToBits := by
      simp [hcap]
    rw [h0]
    exact hrow_step 0
  have hrow2_eq : pascalClampNext (encodePair (natToBits cap)
      (pascalClampNext (encodePair (natToBits cap) (encodeList [natToBits 1])))) =
      encodeList (((List.range 3).map (fun j => min cap (Nat.choose 2 j))).map natToBits) := by
    rw [hrow0_eq]
    exact hrow_step 1
  have hstate_spec : ∀ k : ℕ, k ≤ rStar - 2 →
      Nat.iterate chooseRStep k (encodePair (encodePair (natToBits cap) (natToBits (n + m)))
        (encodePair (encodePair [] (encodeList (((List.range 3).map (fun j => min cap (Nat.choose 2 j))).map natToBits))) [])) =
      encodePair (encodePair (natToBits cap) (natToBits (n + m)))
        (encodePair (encodePair (natToBits k)
          (encodeList (((List.range (2 * k + 3)).map (fun j => min cap (Nat.choose (2 * k + 2) j))).map natToBits))) []) := by
    intro k hk
    induction k with
    | zero =>
      simp only [Function.iterate_zero, id_eq, show natToBits 0 = [] by simp [natToBits]]
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih (by omega)]
      unfold chooseRStep
      simp only [pairFst_encodePair, pairSnd_encodePair, List.isEmpty_nil, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte, bitsToNat_natToBits]
      have hcond_false : ¬ (2 ≤ k ∧ n + m ≤ bitsToNat (listGetNat
          (encodeList (((List.range (2 * k + 3)).map (fun j => min cap (Nat.choose (2 * k + 2) j))).map natToBits))
          (natToBits k))) := by
        rintro ⟨hk2, hle⟩
        have hget : listGetNat
            (encodeList (((List.range (2 * k + 3)).map (fun j => min cap (Nat.choose (2 * k + 2) j))).map natToBits))
            (natToBits k) = natToBits (min cap (Nat.choose (2 * k + 2) k)) := by
          rw [listGetNat_encodeList _ (by simp; omega)]
          simp
        rw [hget, bitsToNat_natToBits] at hle
        have hlt_r : k + 2 < rStar := by omega
        have hmin := chooseBinaryParams_r_min n m (by omega : 4 ≤ k + 2) hlt_r
        have hch : Nat.choose (2 * (k + 2) - 2) ((k + 2) - 2) = Nat.choose (2 * k + 2) k := by
          congr 1
        rw [hch] at hmin
        have hle' := le_trans hle (min_le_right _ _)
        omega
      have hfalse_b : (decide (2 ≤ k) && decide (n + m ≤ bitsToNat (listGetNat
          (encodeList (((List.range (2 * k + 3)).map (fun j => min cap (Nat.choose (2 * k + 2) j))).map natToBits))
          (natToBits k)))) = false := by
        rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]
        by_cases hk2 : 2 ≤ k
        · right; intro h; exact hcond_false ⟨hk2, h⟩
        · left; exact hk2
      rw [hfalse_b, ite_eq_right Bool.false_ne_true, hrow_step (2 * k + 2), hrow_step (2 * k + 3)]
      simp only [natAdd_bits, bitsToNat_natToBits]
      rw [show 2 * k + 4 + 1 = 2 * (k + 1) + 3 by omega, show 2 * k + 4 = 2 * (k + 1) + 2 by omega]
  have hfind_step : Nat.iterate chooseRStep (rStar - 1)
      (encodePair (encodePair (natToBits cap) (natToBits (n + m)))
        (encodePair (encodePair [] (encodeList (((List.range 3).map (fun j => min cap (Nat.choose 2 j))).map natToBits))) [])) =
      encodePair (encodePair (natToBits cap) (natToBits (n + m)))
        (encodePair (encodePair (natToBits (rStar - 2))
          (encodeList (((List.range (2 * (rStar - 2) + 3)).map (fun j => min cap (Nat.choose (2 * (rStar - 2) + 2) j))).map natToBits)))
          (natToBits rStar)) := by
    rw [show rStar - 1 = (rStar - 2) + 1 by omega, Function.iterate_succ_apply', hstate_spec (rStar - 2) (le_refl _)]
    unfold chooseRStep
    simp only [pairFst_encodePair, pairSnd_encodePair, List.isEmpty_nil, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, bitsToNat_natToBits]
    have hget : listGetNat
        (encodeList (((List.range (2 * (rStar - 2) + 3)).map (fun j => min cap (Nat.choose (2 * (rStar - 2) + 2) j))).map natToBits))
        (natToBits (rStar - 2)) = natToBits (min cap (Nat.choose (2 * (rStar - 2) + 2) (rStar - 2))) := by
      rw [listGetNat_encodeList _ (by simp; omega)]
      simp
    rw [hget, bitsToNat_natToBits]
    have hcond_true : (decide (2 ≤ rStar - 2) &&
        decide (n + m ≤ min cap (Nat.choose (2 * (rStar - 2) + 2) (rStar - 2)))) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨by omega, le_min (by omega) ?_⟩
      simpa [show 2 * (rStar - 2) + 2 = 2 * rStar - 2 by omega] using hr_spec
    rw [ite_eq_left hcond_true]
    simp only [natAdd_bits, bitsToNat_natToBits]
    rw [show rStar - 2 + 2 = rStar by omega]
  have hfound_ne : natToBits rStar ≠ [] := by
    intro h0; have hv := congrArg bitsToNat h0; simp only [bitsToNat_natToBits, bitsToNat] at hv; omega
  have hfix : ∀ d : ℕ, Nat.iterate chooseRStep d
      (encodePair (encodePair (natToBits cap) (natToBits (n + m)))
        (encodePair (encodePair (natToBits (rStar - 2))
          (encodeList (((List.range (2 * (rStar - 2) + 3)).map (fun j => min cap (Nat.choose (2 * (rStar - 2) + 2) j))).map natToBits)))
          (natToBits rStar))) =
      encodePair (encodePair (natToBits cap) (natToBits (n + m)))
        (encodePair (encodePair (natToBits (rStar - 2))
          (encodeList (((List.range (2 * (rStar - 2) + 3)).map (fun j => min cap (Nat.choose (2 * (rStar - 2) + 2) j))).map natToBits)))
          (natToBits rStar)) := by
    intro d; induction d with
    | zero => rfl
    | succ d ihd =>
      rw [Function.iterate_succ_apply', ihd]
      unfold chooseRStep
      simp [pairSnd_encodePair, List.isEmpty_eq_false_iff.mpr hfound_ne]
  have hlen_bound : ∀ k : ℕ, k < (Polynomial.X + 5 : Polynomial ℕ).eval u.length →
      (Nat.iterate chooseRStep (k + 1)
        (encodePair (encodePair (unaryToNat (u ++ [true])) (unaryToNat u))
          (encodePair (encodePair [] (pascalClampNext (encodePair (unaryToNat (u ++ [true]))
            (pascalClampNext (encodePair (unaryToNat (u ++ [true])) (encodeList [natToBits 1])))))) []))).length ≤
        (List.replicate ((50 * (Polynomial.X + 10) * (Polynomial.X + 10) + 200 : Polynomial ℕ).eval u.length) true).length := by
    intro k hk
    have hu_len : u.length = n + m := List.length_replicate
    have hinit_eq : unaryToNat (u ++ [true]) = natToBits cap ∧ unaryToNat u = natToBits (n + m) := by
      have hu1 : u ++ [true] = List.replicate cap true := by
        simp [u, cap, List.replicate_succ']
      exact ⟨by rw [hu1, unaryToNat_replicate], by rw [unaryToNat_replicate]⟩
    rw [hinit_eq.1, hinit_eq.2, hrow2_eq]
    have hstate_len : ∀ j ≤ rStar - 2,
        (encodePair (encodePair (natToBits cap) (natToBits (n + m)))
          (encodePair (encodePair (natToBits j)
            (encodeList (((List.range (2 * j + 3)).map (fun t => min cap (Nat.choose (2 * j + 2) t))).map natToBits)))
            (natToBits rStar))).length ≤
          50 * (u.length + 10) * (u.length + 10) + 200 := by
      intro j hj
      have hcap_len : (natToBits cap).length ≤ u.length + 1 :=
        natToBits_length_le _ _ (lt_of_le_of_lt (le_refl _) (by
          have := Nat.lt_two_pow_self (n := u.length + 1); omega))
      have hnm_len : (natToBits (n + m)).length ≤ u.length + 1 :=
        natToBits_length_le _ _ (lt_of_le_of_lt (by omega) (Nat.lt_two_pow_self (n := u.length + 1)))
      have hj_len : (natToBits j).length ≤ u.length + 4 :=
        natToBits_length_le _ _ (lt_of_le_of_lt (by omega) (Nat.lt_two_pow_self (n := u.length + 4)))
      have hr_len : (natToBits rStar).length ≤ u.length + 4 :=
        natToBits_length_le _ _ (lt_of_le_of_lt (by omega) (Nat.lt_two_pow_self (n := u.length + 4)))
      have hrow_len : (encodeList (((List.range (2 * j + 3)).map (fun t => min cap (Nat.choose (2 * j + 2) t))).map natToBits)).length ≤
          (2 * u.length + 11) * (2 * u.length + 4) := by
        rw [encodeList_length, List.map_map]
        have hle1 : ((List.range (2 * j + 3)).map ((fun x => 2 * x.length + 2) ∘ natToBits ∘ (fun t => min cap (Nat.choose (2 * j + 2) t)))).sum ≤
            (List.range (2 * j + 3)).length * (2 * u.length + 4) := by
          have hgen : ∀ l : List ℕ,
              (l.map ((fun x => 2 * x.length + 2) ∘ natToBits ∘ (fun t => min cap (Nat.choose (2 * j + 2) t)))).sum ≤
                l.length * (2 * u.length + 4) := by
            intro l
            induction l with
            | nil => simp
            | cons a as iha =>
              simp only [List.map_cons, List.sum_cons, List.length_cons, Function.comp_def] at iha ⊢
              have ha := le_trans (natToBits_length_mono (min_le_left cap (Nat.choose (2 * j + 2) a))) hcap_len
              rw [Nat.add_mul, Nat.one_mul]
              omega
          exact hgen (List.range (2 * j + 3))
        rw [List.length_range] at hle1
        have hj_bnd : 2 * j + 3 ≤ 2 * u.length + 11 := by rw [hu_len]; omega
        rw [List.map_map]
        exact le_trans hle1 (Nat.mul_le_mul_right _ hj_bnd)
      set K := (2 * u.length + 11) * (2 * u.length + 4)
      have h50 : 4 * K + 16 * u.length + 100 ≤ 50 * (u.length + 10) * (u.length + 10) + 200 := by
        dsimp [K]; nlinarith
      simp only [encodePair_length]
      omega
    have hstate_len_nil : ∀ j ≤ rStar - 2,
        (encodePair (encodePair (natToBits cap) (natToBits (n + m)))
          (encodePair (encodePair (natToBits j)
            (encodeList (((List.range (2 * j + 3)).map (fun t => min cap (Nat.choose (2 * j + 2) t))).map natToBits)))
            [])).length ≤
          50 * (u.length + 10) * (u.length + 10) + 200 := by
      intro j hj
      have hb := hstate_len j hj
      simp only [encodePair_length, List.length_nil] at hb ⊢
      omega
    simp only [List.length_replicate, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
      Polynomial.eval_X]
    by_cases hk_le : k + 1 ≤ rStar - 2
    · rw [hstate_spec (k + 1) hk_le]
      exact hstate_len_nil (k + 1) hk_le
    · have hk_ge : rStar - 1 ≤ k + 1 := by omega
      rw [show k + 1 = (k + 1 - (rStar - 1)) + (rStar - 1) by omega, Function.iterate_add_apply,
        hfind_step, hfix]
      exact hstate_len (rStar - 2) (le_refl _)
  dsimp [chooseRBits]
  rw [@guardedIter_eq_iterate
    (fun z => List.replicate (Polynomial.eval z.length (50 * (Polynomial.X + 10) * (Polynomial.X + 10) + 200)) true)
    (fun z => encodePair (encodePair (unaryToNat (z ++ [true])) (unaryToNat z))
      (encodePair (encodePair [] (pascalClampNext (encodePair (unaryToNat (z ++ [true]))
        (pascalClampNext (encodePair (unaryToNat (z ++ [true])) (true :: encodePair (natToBits 1) [])))))) []))
    chooseRStep (Polynomial.X + 5) u
    (fun k hk => by rw [show (true :: encodePair (natToBits 1) []) = encodeList [natToBits 1] by simp]; exact hlen_bound k hk)]
  rw [show (true :: encodePair (natToBits 1) []) = encodeList [natToBits 1] by simp]
  have hu1 : u ++ [true] = List.replicate cap true := by simp [u, cap, List.replicate_succ']
  rw [hu1, unaryToNat_replicate]
  simp only [u, unaryToNat_replicate, hrow2_eq]
  have hge_fin : rStar - 1 ≤ (Polynomial.X + 5 : Polynomial ℕ).eval (List.replicate (n + m) true).length := by
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_ofNat, List.length_replicate]
    omega
  rw [show (Polynomial.X + 5 : Polynomial ℕ).eval (List.replicate (n + m) true).length =
      ((Polynomial.X + 5 : Polynomial ℕ).eval (List.replicate (n + m) true).length - (rStar - 1)) + (rStar - 1) by omega,
    Function.iterate_add_apply, hfind_step, hfix, pairSnd_encodePair, pairSnd_encodePair]

noncomputable def isPrimeSmall (env qBits : List Bool) : Bool :=
  decide (2 ≤ bitsToNat qBits) &&
  listAllWithEnv (fun r1 =>
    let q := pairFst (pairFst r1)
    let env2 := pairSnd (pairFst r1)
    let d := pairSnd r1
    !(decide (2 ≤ bitsToNat d)) || decide (bitsToNat q ≤ bitsToNat d) ||
      !(listAnyWithEnv (fun r2 =>
        let q' := pairFst (pairFst r2)
        let d' := pairSnd (pairFst r2)
        let k := pairSnd r2
        decide (2 ≤ bitsToNat k) && (natMul d' k == q'))
        (encodePair (encodePair q d) env2)))
    (encodePair (encodePair qBits env) env)

private lemma isPolyTimeFn_isPrimeSmall {fenv fq : List Bool → List Bool}
    (henv : IsPolyTimeFn fenv) (hq : IsPolyTimeFn fq) :
    IsPolyTimeFn (fun x => [isPrimeSmall (fenv x) (fq x)]) := by
  have hr2 : IsPolyTimeFn (fun r2 =>
      [decide (2 ≤ bitsToNat (pairSnd r2)) &&
       (natMul (pairSnd (pairFst r2)) (pairSnd r2) == pairFst (pairFst r2))]) := by
    have hq' := IsPolyTimeFn.fst.comp IsPolyTimeFn.fst
    have hd' := IsPolyTimeFn.fst.comp IsPolyTimeFn.snd
    have hk := IsPolyTimeFn.snd
    have h := IsPolyTimeFn.boolAnd ((IsPolyTimeFn.const (natToBits 2)).natLe hk) ((hd'.natMul hk).eq hq')
    convert h using 1
    ext r2
    simp only [ComplexityFMCInclusion.natMul, bitsToNat_natToBits, Function.comp_def]
  have hr1 : IsPolyTimeFn (fun r1 =>
      [!(decide (2 ≤ bitsToNat (pairSnd r1))) || decide (bitsToNat (pairFst (pairFst r1)) ≤ bitsToNat (pairSnd r1)) ||
       !(listAnyWithEnv (fun r2 =>
          decide (2 ≤ bitsToNat (pairSnd r2)) &&
          (natMul (pairSnd (pairFst r2)) (pairSnd r2) == pairFst (pairFst r2)))
          (encodePair (encodePair (pairFst (pairFst r1)) (pairSnd r1)) (pairSnd (pairFst r1))))]) := by
    have hq' := IsPolyTimeFn.fst.comp IsPolyTimeFn.fst
    have henv2 := IsPolyTimeFn.fst.comp IsPolyTimeFn.snd
    have hd := IsPolyTimeFn.snd
    have hlt2 := IsPolyTimeFn.boolNot ((IsPolyTimeFn.const (natToBits 2)).natLe hd)
    have hle := hq'.natLe hd
    have hany := ((hq'.pair hd).pair henv2).comp (IsPolyTimeFn.listAnyWithEnv hr2)
    have h := IsPolyTimeFn.boolOr (IsPolyTimeFn.boolOr hlt2 hle) (IsPolyTimeFn.boolNot hany)
    convert h using 1
    ext r1
    simp only [ComplexityFMCInclusion.natMul, bitsToNat_natToBits, Function.comp_def]
  have hall := ((hq.pair henv).pair henv).comp (IsPolyTimeFn.listAllWithEnv hr1)
  have hres := IsPolyTimeFn.boolAnd ((IsPolyTimeFn.const (natToBits 2)).natLe hq) hall
  convert hres using 1
  ext x
  simp only [isPrimeSmall, bitsToNat_natToBits]

private lemma isPrimeSmall_range (N q : ℕ) (hqN : q < N) :
    isPrimeSmall (encodeList ((List.range N).map natToBits)) (natToBits q) = decide (Nat.Prime q) := by
  unfold isPrimeSmall
  simp only [bitsToNat_natToBits, listAllWithEnv_encodeList, pairFst_encodePair, pairSnd_encodePair,
    listAnyWithEnv_encodeList, natMul_bits]
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_map, List.mem_range, forall_exists_index,
    and_imp, forall_apply_eq_imp_iff₂, bitsToNat_natToBits, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_false_iff_not, List.any_eq_false]
  constructor
  · rintro ⟨hq2, hdiv⟩
    rw [Nat.prime_def_lt]
    refine ⟨hq2, fun d hdq hd_div => ?_⟩
    by_cases hd2 : 2 ≤ d
    · exfalso
      have hd_pos : 0 < d := by omega
      obtain ⟨k, hk⟩ := hd_div
      have hk2 : 2 ≤ k := by
        rcases k with _ | _ | k
        · simp at hk; omega
        · simp at hk; omega
        · omega
      have hkN : k < N := by
        have : k ≤ d * k := Nat.le_mul_of_pos_left k hd_pos
        omega
      rcases hdiv d (by omega) with (hd_lt | hqd) | hnot
      · omega
      · omega
      · apply hnot k hkN
        simp only [beq_iff_eq]
        exact ⟨hk2, by rw [← hk]⟩
    · have hd0 : d ≠ 0 := by rintro rfl; simp at hd_div; omega
      omega
  · intro hqp
    refine ⟨hqp.two_le, fun d hdN => ?_⟩
    by_cases hd2 : 2 ≤ d
    · by_cases hdq : d < q
      · right; rintro k hkN hpair
        simp only [beq_iff_eq] at hpair
        rcases hpair with ⟨hk2, hmul⟩
        have hval := congrArg bitsToNat hmul
        simp only [bitsToNat_natToBits] at hval
        have hdvd : d ∣ q := ⟨k, hval.symm⟩
        rcases hqp.eq_one_or_self_of_dvd d hdvd with rfl | rfl <;> omega
      · left; right; omega
    · left; left; omega

noncomputable def choosePBits (uR : List Bool) : List Bool :=
  let uR12 := unaryMul12 uR
  let range12R := natRangeUnary uR12
  let n6R := unaryToNat (unaryMul6 uR)
  let primes := listFilterWithEnv (fun q =>
    decide (bitsToNat (pairFst (pairFst q)) ≤ bitsToNat (pairSnd q)) &&
      isPrimeSmall (pairSnd (pairFst q)) (pairSnd q))
    (encodePair (encodePair n6R range12R) range12R)
  listHead primes

private lemma isPolyTimeFn_choosePBits {f : List Bool → List Bool} (hf : IsPolyTimeFn f) :
    IsPolyTimeFn (fun x => ComplexityFMCInclusion.choosePBits (f x)) := by
  have huR12 := hf.unaryMul12
  have hrange := huR12.natRangeUnary
  have hn6R := hf.unaryMul6.unaryToNat
  have hPred : IsPolyTimeFn (fun q =>
      [decide (bitsToNat (pairFst (pairFst q)) ≤ bitsToNat (pairSnd q)) &&
        isPrimeSmall (pairSnd (pairFst q)) (pairSnd q)]) := by
    have h1 := (IsPolyTimeFn.fst.comp IsPolyTimeFn.fst).natLe IsPolyTimeFn.snd
    have h2 := isPolyTimeFn_isPrimeSmall (IsPolyTimeFn.fst.comp IsPolyTimeFn.snd) IsPolyTimeFn.snd
    have h := IsPolyTimeFn.boolAnd h1 h2
    convert h using 1
    ext q
    simp only [Function.comp_def]
  have hfilt := ((hn6R.pair hrange).pair hrange).comp (IsPolyTimeFn.listFilterWithEnv hPred)
  exact hfilt.listHead

private lemma choosePBits_replicate (n m : ℕ) :
    choosePBits (List.replicate (chooseBinaryParams n m).r true) =
      natToBits (chooseBinaryParams n m).p := by
  set r := (chooseBinaryParams n m).r
  set p := (chooseBinaryParams n m).p
  have hr4 : 4 ≤ r := (chooseBinaryParams n m).hr
  have hp_prime : Nat.Prime p := (chooseBinaryParams n m).hp_prime
  have hp_lo : 6 * r ≤ p := (chooseBinaryParams n m).hp_lo
  have hp_hi : p < 12 * r := (chooseBinaryParams n m).hp_hi
  have hp_min : ∀ q, q < p → ¬ (Nat.Prime q ∧ 6 * r ≤ q ∧ q < 12 * r) := by
    intro q hq
    dsimp [p, chooseBinaryParams] at hq ⊢
    exact Nat.find_min _ hq
  dsimp [choosePBits]
  rw [unaryMul12_replicate, unaryMul6_replicate, unaryToNat_replicate, natRangeUnary_replicate,
    listFilterWithEnv_encodeList]
  have hfilt_eq : List.filter (fun x =>
      decide (bitsToNat (natToBits (6 * r)) ≤ bitsToNat x) &&
      isPrimeSmall (encodeList ((List.range (12 * r)).map natToBits)) x)
      ((List.range (12 * r)).map natToBits) =
      ((List.range (12 * r)).filter (fun q => decide (6 * r ≤ q ∧ Nat.Prime q))).map natToBits := by
    rw [List.filter_map]
    congr 1
    refine List.filter_congr fun q hq => ?_
    simp only [List.mem_range] at hq
    dsimp only [Function.comp_def]
    simp only [bitsToNat_natToBits, isPrimeSmall_range (12 * r) q hq, Bool.decide_and]
  simp only [pairFst_encodePair, pairSnd_encodePair]
  rw [hfilt_eq]
  have hsplit : (List.range (12 * r)).filter (fun q => decide (6 * r ≤ q ∧ Nat.Prime q)) =
      p :: ((List.range (12 * r)).drop (p + 1)).filter (fun q => decide (6 * r ≤ q ∧ Nat.Prime q)) := by
    have hrange_split : List.range (12 * r) =
        List.range p ++ p :: (List.range (12 * r)).drop (p + 1) := by
      have h1 : (List.range (12 * r)).take p = List.range p := by
        rw [List.take_range, min_eq_left (by omega)]
      have h2 : (List.range (12 * r)).drop p = p :: (List.range (12 * r)).drop (p + 1) := by
        rw [← List.cons_getElem_drop_succ (h := by simp; omega)]
        simp
      rw [← h1, ← h2, List.take_append_drop]
    conv_lhs => rw [hrange_split]
    rw [List.filter_append, List.filter_cons]
    have hpref : (List.range p).filter (fun q => decide (6 * r ≤ q ∧ Nat.Prime q)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro q hq
      simp only [List.mem_range] at hq
      simp only [decide_eq_true_eq]
      rintro ⟨hqlo, hqp⟩
      exact hp_min q hq ⟨hqp, hqlo, by omega⟩
    rw [hpref, List.nil_append, ite_eq_left (decide_eq_true ⟨hp_lo, hp_prime⟩)]
  rw [hsplit, List.map_cons, listHead_encodeList_cons]

noncomputable def exactBRowNextStep (s : List Bool) : List Bool :=
  let prevOrig := pairFst (pairFst s)
  let remRow := pairSnd (pairFst s)
  let acc := pairSnd s
  if remRow.isEmpty then s
  else
    let cur := listHead remRow
    let nextCell := listAppend (listMap (fun w => false :: w) cur) (listMap (fun w => true :: w) prevOrig)
    encodePair (encodePair cur (listTail remRow)) (listCons nextCell acc)

noncomputable def exactBRowNext (rowBits : List Bool) : List Bool :=
  let capPoly := 10 * Polynomial.X + 50
  listReverse (pairSnd (guardedIter
    (fun z => List.replicate (capPoly.eval z.length) true)
    (fun z => encodePair (encodePair [] z) [])
    exactBRowNextStep Polynomial.X rowBits))

private lemma isPolyTimeFn_exactBRowNext : IsPolyTimeFn exactBRowNext := by
  have hStep : IsPolyTimeFn exactBRowNextStep := by
    have hprev := IsPolyTimeFn.fst.comp IsPolyTimeFn.fst
    have hrem := IsPolyTimeFn.fst.comp IsPolyTimeFn.snd
    have hacc := IsPolyTimeFn.snd
    have hcur := hrem.listHead
    have hm0 := hcur.comp (IsPolyTimeFn.listMap (IsPolyTimeFn.id.cons false))
    have hm1 := hprev.comp (IsPolyTimeFn.listMap (IsPolyTimeFn.id.cons true))
    have hnext := hm0.listAppend hm1
    have hbody := (hcur.pair hrem.listTail).pair (hnext.listCons hacc)
    have hite := IsPolyTimeFn.ite hrem.isEmpty IsPolyTimeFn.id hbody
    convert hite using 2
    simp only [exactBRowNextStep, Function.comp_def]
  have hCap := isPolyTimeFn_unaryPoly (10 * Polynomial.X + 50)
  have hInit := ((IsPolyTimeFn.const []).pair IsPolyTimeFn.id).pair (IsPolyTimeFn.const [])
  have hG := IsPolyTimeFn.guardedIter hCap hInit hStep Polynomial.X
  exact (hG.comp IsPolyTimeFn.snd).listReverse

private lemma encodeList_map_cons_len_le (b : Bool) (L : List (List Bool)) :
    (encodeList (L.map (b :: ·))).length ≤ 2 * (encodeList L).length := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, encodeList_cons, List.length_cons, encodePair_length] at ih ⊢
    omega

set_option maxHeartbeats 1600000 in
private lemma exactBRowNext_eq (R : List (List (List Bool))) :
    exactBRowNext (encodeList (R.map encodeList)) =
      encodeList (List.zipWith (fun cur prev =>
        (cur.map (false :: ·)) ++ (prev.map (true :: ·))) R ([] :: R) |>.map encodeList) := by
  set z := encodeList (R.map encodeList)
  have hstep_spec : ∀ (cur acc : List (List (List Bool))) (prev : List (List Bool)) (k : ℕ),
      4 * (encodeList prev).length + 4 * (encodeList (cur.map encodeList)).length +
        (encodeList (acc.map encodeList)).length ≤ 6 * z.length →
      (Nat.iterate exactBRowNextStep k (encodePair (encodePair (encodeList prev) (encodeList (cur.map encodeList)))
        (encodeList (acc.map encodeList)))).length ≤ 10 * z.length + 50 ∧
      (cur.length ≤ k →
        Nat.iterate exactBRowNextStep k (encodePair (encodePair (encodeList prev) (encodeList (cur.map encodeList)))
          (encodeList (acc.map encodeList))) =
        encodePair (encodePair (encodeList (match cur.getLast? with | none => prev | some l => l)) [])
          (encodeList ((((List.zipWith (fun c p => (c.map (false :: ·)) ++ (p.map (true :: ·)))
            cur (prev :: cur)).reverse ++ acc)).map encodeList))) := by
    intro cur
    induction cur with
    | nil =>
      intro acc prev k hlen
      have hlen0 : (encodePair (encodePair (encodeList prev) (encodeList ([] : List (List Bool))))
          (encodeList (acc.map encodeList))).length ≤ 10 * z.length + 50 := by
        simp only [encodePair_length, encodeList_nil, List.length_nil]
        simp only [List.map_nil, encodeList_nil, List.length_nil] at hlen
        omega
      have hfix : ∀ d, Nat.iterate exactBRowNextStep d
          (encodePair (encodePair (encodeList prev) []) (encodeList (acc.map encodeList))) =
          encodePair (encodePair (encodeList prev) []) (encodeList (acc.map encodeList)) := by
        intro d; induction d with
        | zero => rfl
        | succ d ihd =>
          rw [Function.iterate_succ_apply', ihd]
          unfold exactBRowNextStep
          simp [pairFst_encodePair, pairSnd_encodePair]
      rw [List.map_nil, encodeList_nil, hfix]
      exact ⟨hlen0, fun _ => by simp⟩
    | cons c cs ih =>
      intro acc prev k hlen
      have hlen0 : (encodePair (encodePair (encodeList prev) (encodeList ((c :: cs).map encodeList)))
          (encodeList (acc.map encodeList))).length ≤ 10 * z.length + 50 := by
        simp only [encodePair_length]
        omega
      rcases k with _ | k
      · exact ⟨hlen0, fun hk => by simp at hk⟩
      · have hstep1 : exactBRowNextStep (encodePair (encodePair (encodeList prev)
            (encodeList ((c :: cs).map encodeList))) (encodeList (acc.map encodeList))) =
            encodePair (encodePair (encodeList c) (encodeList (cs.map encodeList)))
              (encodeList (((c.map (false :: ·) ++ prev.map (true :: ·)) :: acc).map encodeList)) := by
          unfold exactBRowNextStep
          simp only [pairFst_encodePair, pairSnd_encodePair, List.map_cons, encodeList_cons,
            List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
          simp only [← encodeList_cons, listHead_encodeList_cons, listTail_encodeList_cons,
            listMap_encodeList, listAppend_encodeList, listCons_encodeList]
        have hlen_next : 4 * (encodeList c).length + 4 * (encodeList (cs.map encodeList)).length +
            (encodeList (((c.map (false :: ·) ++ prev.map (true :: ·)) :: acc).map encodeList)).length ≤
            6 * z.length := by
          simp only [List.map_cons, encodeList_cons, List.length_cons, encodePair_length] at hlen ⊢
          have h1 := encodeList_map_cons_len_le false c
          have h2 := encodeList_map_cons_len_le true prev
          rw [encodeList_append, List.length_append]
          omega
        have ih_res := ih ((c.map (false :: ·) ++ prev.map (true :: ·)) :: acc) c k hlen_next
        rw [Function.iterate_succ_apply, hstep1]
        refine ⟨ih_res.1, fun hk => ?_⟩
        rw [ih_res.2 (by simp only [List.length_cons] at hk ⊢; omega)]
        cases cs with
        | nil => simp
        | cons c' cs' =>
          cases hgl : (c' :: cs').getLast? with
          | none => simp at hgl
          | some l => simp [hgl]
  dsimp [exactBRowNext]
  have hz_bound : ∀ k < Polynomial.X.eval z.length,
      (Nat.iterate exactBRowNextStep (k + 1) (encodePair (encodePair [] z) [])).length ≤
        (List.replicate ((10 * Polynomial.X + 50 : Polynomial ℕ).eval z.length) true).length := by
    intro k _
    have hs := (hstep_spec R [] [] (k + 1) (by simp [z]; omega)).1
    simp only [encodeList_nil] at hs
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X,
      List.length_replicate]
    exact hs
  rw [guardedIter_eq_iterate hz_bound]
  have hlen_R : R.length ≤ Polynomial.X.eval z.length := by
    simp only [Polynomial.eval_X, z]
    simpa using encodeList_length_ge (R.map encodeList)
  have hres := (hstep_spec R [] [] (Polynomial.X.eval z.length) (by simp [z]; omega)).2 hlen_R
  simp only [encodeList_nil, List.append_nil] at hres
  change _ = _ at hres
  dsimp only [z] at hres
  rw [List.map_nil, encodeList_nil] at hres
  rw [hres, pairSnd_encodePair, listReverse_encodeList, ← List.map_reverse, List.reverse_reverse]

def exactBRowList (m r : ℕ) : List (List (List Bool)) :=
  (List.range (r - 1)).map (fun j => (exactBWords m j).map encodeBinWord)

private lemma exactBWords_zero_b (m : ℕ) : exactBWords m 0 = [List.replicate m AB.a] := by
  induction m with
  | zero => simp [exactBWords]
  | succ m ih => simp [exactBWords, ih, List.replicate_succ]

private lemma exactBRowList_succ (m r : ℕ) :
    List.zipWith (fun cur prev => (cur.map (false :: ·)) ++ (prev.map (true :: ·)))
      (exactBRowList m r) ([] :: exactBRowList m r) = exactBRowList (m + 1) r := by
  apply List.ext_getElem
  · simp [exactBRowList]
  · intro i hi1 hi2
    simp only [List.length_zipWith, exactBRowList, List.length_map, List.length_range,
      List.length_cons, lt_min_iff] at hi1
    simp only [exactBRowList, List.length_map, List.length_range] at hi2
    rw [List.getElem_zipWith]
    simp only [exactBRowList, List.getElem_map, List.getElem_range]
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero, List.map_nil, List.append_nil, exactBWords_zero_b,
        List.map_cons]
      simp [encodeBinWord, abToBool, List.replicate_succ]
    | succ i' =>
      simp only [List.getElem_cons_succ, List.getElem_map, List.getElem_range]
      simp only [exactBWords, List.map_append, List.map_map, Function.comp_def]
      congr 1

noncomputable def exactBTableStep (s : List Bool) : List Bool :=
  let rem := pairFst s
  let row := pairSnd s
  if rem.isEmpty then s else encodePair rem.tail (exactBRowNext row)

noncomputable def exactBTable (capAndUR : List Bool) : List Bool :=
  guardedIter
    pairFst
    (fun z =>
      let uR := pairSnd z
      encodePair (uR ++ uR).tail.tail
        (listCons (encodeList [[]]) (listMap (fun _ => []) (natRangeUnary uR.tail.tail))))
    exactBTableStep Polynomial.X capAndUR

private lemma isPolyTimeFn_exactBTable : IsPolyTimeFn exactBTable := by
  have hStep : IsPolyTimeFn exactBTableStep := by
    have hrem := IsPolyTimeFn.fst
    have hrow := IsPolyTimeFn.snd
    have hite := IsPolyTimeFn.ite hrem.isEmpty IsPolyTimeFn.id
      (hrem.tail.pair (hrow.comp isPolyTimeFn_exactBRowNext))
    convert hite using 2
    simp only [exactBTableStep, Function.comp_def]
  have hInit : IsPolyTimeFn (fun z =>
      encodePair (pairSnd z ++ pairSnd z).tail.tail
        (listCons (encodeList [[]]) (listMap (fun _ => []) (natRangeUnary (pairSnd z).tail.tail)))) := by
    have huR := IsPolyTimeFn.snd
    have hrem := (huR.append huR).tail.tail
    have hrow := (IsPolyTimeFn.const (encodeList [[]])).listCons
      (huR.tail.tail.natRangeUnary.comp (IsPolyTimeFn.listMap (IsPolyTimeFn.const [])))
    exact hrem.pair hrow
  exact IsPolyTimeFn.guardedIter IsPolyTimeFn.fst hInit hStep Polynomial.X

private lemma exactBRowList_len_le (n m_edges m : ℕ)
    (hm : m ≤ 2 * (chooseBinaryParams n m_edges).r - 2) :
    (encodeList ((exactBRowList m (chooseBinaryParams n m_edges).r).map encodeList)).length ≤
      5000 * (n + m_edges + 10) ^ 3 := by
  set r := (chooseBinaryParams n m_edges).r
  have hr4 : 4 ≤ r := (chooseBinaryParams n m_edges).hr
  have h2k := two_pow_k_le_poly n m_edges
  change 2 ^ (2 * r) ≤ 256 * (n + m_edges + 1) ^ 2 at h2k
  have hr_le : r ≤ n + m_edges + 4 := chooseBinaryParams_r_le n m_edges
  have hsum_range : ∀ (k : ℕ) (f : ℕ → ℕ), ((List.range k).map f).sum = ∑ j ∈ Finset.range k, f j := by
    intro k f
    induction k with
    | zero => simp
    | succ k ih => simp [List.range_succ, Finset.sum_range_succ, ih]
  have hsum_choose : ((List.range (r - 1)).map (Nat.choose m)).sum ≤ 2 ^ m := by
    rw [hsum_range]
    calc (Finset.range (r - 1)).sum (Nat.choose m)
        ≤ (Finset.range (max (r - 1) (m + 1))).sum (Nat.choose m) :=
          Finset.sum_le_sum_of_subset (Finset.range_mono (le_max_left (r - 1) (m + 1)))
      _ = (Finset.range (m + 1)).sum (Nat.choose m) := by
          refine (Finset.sum_subset (Finset.range_mono (le_max_right (r - 1) (m + 1))) fun j hj hnot => ?_).symm
          simp only [Finset.mem_range] at hj hnot
          exact Nat.choose_eq_zero_of_lt (by omega)
      _ = 2 ^ m := Nat.sum_range_choose m
  have h2m_le : 2 ^ m ≤ 256 * (n + m_edges + 1) ^ 2 :=
    le_trans (Nat.pow_le_pow_right (by omega) (by omega : m ≤ 2 * r)) h2k
  have henc_word : ∀ L : List (List Bool), (∀ x ∈ L, x.length = m) →
      (encodeList L).length = L.length * (2 * m + 2) := by
    intro L hL
    rw [encodeList_length]
    induction L with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, hL x (by simp),
        ih (fun y hy => hL y (by simp [hy]))]
      ring
  have hrow_sum : ((exactBRowList m r).map (fun L => 2 * (encodeList L).length + 2)).sum ≤
      ((List.range (r - 1)).map (fun j => 2 * (Nat.choose m j * (2 * m + 2)) + 2)).sum := by
    dsimp [exactBRowList]
    rw [List.map_map]
    have hgen : ∀ l : List ℕ,
        (l.map ((fun L => 2 * (encodeList L).length + 2) ∘ fun j => (exactBWords m j).map encodeBinWord)).sum ≤
        (l.map (fun j => 2 * (Nat.choose m j * (2 * m + 2)) + 2)).sum := by
      intro l; induction l with
      | nil => simp
      | cons j js ih =>
        simp only [List.map_cons, List.sum_cons, Function.comp_def] at ih ⊢
        have hL_len : (encodeList ((exactBWords m j).map encodeBinWord)).length =
            Nat.choose m j * (2 * m + 2) := by
          rw [henc_word _ (fun x hx => by
            rcases List.mem_map.mp hx with ⟨w, hw, rfl⟩
            have := (mem_exactBWords m j w).mp hw
            simp [encodeBinWord, this.1])]
          simp [exactBWords_length]
        rw [hL_len]
        omega
    exact hgen (List.range (r - 1))
  have hrange_sum : ((List.range (r - 1)).map (fun j => 2 * (Nat.choose m j * (2 * m + 2)) + 2)).sum =
      2 * (2 * m + 2) * ((List.range (r - 1)).map (Nat.choose m)).sum + 2 * (r - 1) := by
    have hgen : ∀ l : List ℕ,
        (l.map (fun j => 2 * (Nat.choose m j * (2 * m + 2)) + 2)).sum =
          2 * (2 * m + 2) * (l.map (Nat.choose m)).sum + 2 * l.length := by
      intro l; induction l with
      | nil => simp
      | cons j js ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; ring
    simpa using hgen (List.range (r - 1))
  rw [encodeList_length, List.map_map]
  have hmap_eq : (exactBRowList m r).map ((fun x => 2 * x.length + 2) ∘ encodeList) =
      (exactBRowList m r).map (fun L => 2 * (encodeList L).length + 2) := rfl
  rw [hmap_eq]
  have hfin := le_trans hrow_sum (le_of_eq hrange_sum)
  have hm_le : m ≤ 2 * (n + m_edges + 4) := by omega
  have hsum_le : ((List.range (r - 1)).map (Nat.choose m)).sum ≤ 256 * (n + m_edges + 10) ^ 2 :=
    le_trans hsum_choose (le_trans h2m_le (Nat.mul_le_mul_left 256 (Nat.pow_le_pow_left (by omega) 2)))
  have hmul_le : 2 * (2 * m + 2) * ((List.range (r - 1)).map (Nat.choose m)).sum ≤
      2 * (4 * (n + m_edges + 10)) * (256 * (n + m_edges + 10) ^ 2) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 2 (by omega)) hsum_le
  have hcube : 2 * (4 * (n + m_edges + 10)) * (256 * (n + m_edges + 10) ^ 2) =
      2048 * (n + m_edges + 10) ^ 3 := by ring
  have hpow3 : n + m_edges + 10 ≤ (n + m_edges + 10) ^ 3 := by
    calc n + m_edges + 10 = (n + m_edges + 10) * 1 := (Nat.mul_one _).symm
      _ ≤ (n + m_edges + 10) * ((n + m_edges + 10) * (n + m_edges + 10)) :=
        Nat.mul_le_mul_left _ (by nlinarith)
      _ = (n + m_edges + 10) ^ 3 := by ring
  omega

set_option maxHeartbeats 800000 in
private lemma exactBTable_eq (n m_edges : ℕ) (capBits : List Bool)
    (hcap : 10000 * (n + m_edges + 10) ^ 3 ≤ capBits.length) :
    pairSnd (exactBTable (encodePair capBits (List.replicate (chooseBinaryParams n m_edges).r true))) =
      encodeList ((exactBRowList (2 * (chooseBinaryParams n m_edges).r - 2)
        (chooseBinaryParams n m_edges).r).map encodeList) := by
  set r := (chooseBinaryParams n m_edges).r
  have hr4 : 4 ≤ r := (chooseBinaryParams n m_edges).hr
  have hr_le : r ≤ n + m_edges + 4 := chooseBinaryParams_r_le n m_edges
  set z := encodePair capBits (List.replicate r true)
  have hrow0 : listCons (encodeList [[]]) (listMap (fun _ => []) (natRangeUnary (List.replicate r true).tail.tail)) =
      encodeList ((exactBRowList 0 r).map encodeList) := by
    rw [List.tail_replicate, List.tail_replicate, natRangeUnary_replicate, listMap_encodeList, listCons_encodeList]
    have h0 : exactBRowList 0 r = [[]] :: List.replicate (r - 2) [] := by
      dsimp [exactBRowList]
      rw [show r - 1 = 1 + (r - 2) by omega, List.range_add]
      simp only [List.range_one, List.map_cons, List.map_nil, List.cons_append,
        List.nil_append, exactBWords]
      congr 1
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        simp only [List.length_map, List.length_range] at hi1
        simp only [List.getElem_map, List.getElem_range, List.getElem_replicate]
        rw [show 1 + i = i + 1 by omega]
        simp [exactBWords]
    rw [h0, List.map_cons]
    congr 1
    apply List.ext_getElem
    · simp; omega
    · intro i hi1 hi2
      cases i with
      | zero => rfl
      | succ i' => simp only [List.getElem_cons_succ, List.getElem_map, List.getElem_replicate, encodeList_nil]
  have hrem0 : (List.replicate r true ++ List.replicate r true).tail.tail = List.replicate (2 * r - 2) true := by
    rw [← List.replicate_add, List.tail_replicate, List.tail_replicate]
    congr 1; omega
  have hspec : ∀ m ≤ 2 * r - 2,
      Nat.iterate exactBTableStep m
        (encodePair (List.replicate (2 * r - 2) true) (encodeList ((exactBRowList 0 r).map encodeList))) =
      encodePair (List.replicate (2 * r - 2 - m) true) (encodeList ((exactBRowList m r).map encodeList)) := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply', ih (by omega)]
      have hne : (2 * r - 2 - m) ≠ 0 := by omega
      rcases Nat.exists_eq_succ_of_ne_zero hne with ⟨d, hd⟩
      unfold exactBTableStep
      simp only [pairFst_encodePair, pairSnd_encodePair, hd, List.replicate_succ,
        List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons,
        exactBRowNext_eq, exactBRowList_succ]
      congr 2; omega
  have hfix : ∀ d, Nat.iterate exactBTableStep d
      (encodePair (List.replicate 0 true) (encodeList ((exactBRowList (2 * r - 2) r).map encodeList))) =
      encodePair [] (encodeList ((exactBRowList (2 * r - 2) r).map encodeList)) := by
    intro d; induction d with
    | zero => simp
    | succ d ihd =>
      rw [Function.iterate_succ_apply', ihd]
      unfold exactBTableStep
      simp [pairFst_encodePair]
  have hpow3 : n + m_edges + 10 ≤ (n + m_edges + 10) ^ 3 := by
    calc n + m_edges + 10 = (n + m_edges + 10) * 1 := (Nat.mul_one _).symm
      _ ≤ (n + m_edges + 10) * ((n + m_edges + 10) * (n + m_edges + 10)) :=
        Nat.mul_le_mul_left _ (by nlinarith)
      _ = (n + m_edges + 10) ^ 3 := by ring
  have h4pow : 4 * (n + m_edges + 10) ≤ 4 * (n + m_edges + 10) ^ 3 := Nat.mul_le_mul_left 4 hpow3
  have hbound : ∀ k < Polynomial.X.eval z.length,
      (Nat.iterate exactBTableStep (k + 1)
        (encodePair ((pairSnd z ++ pairSnd z).tail.tail)
          (listCons (encodeList [[]]) (listMap (fun _ => []) (natRangeUnary (pairSnd z).tail.tail))))).length ≤
        (pairFst z).length := by
    intro k _
    simp only [z, pairFst_encodePair, pairSnd_encodePair, hrem0, hrow0]
    by_cases hk_le : k + 1 ≤ 2 * r - 2
    · rw [hspec (k + 1) hk_le, encodePair_length, List.length_replicate]
      have hrow_b := exactBRowList_len_le n m_edges (k + 1) hk_le
      change (encodeList ((exactBRowList (k + 1) r).map encodeList)).length ≤ 5000 * (n + m_edges + 10) ^ 3 at hrow_b
      omega
    · rw [show k + 1 = (k + 1 - (2 * r - 2)) + (2 * r - 2) by omega,
        Function.iterate_add_apply, hspec (2 * r - 2) (le_refl _), Nat.sub_self, hfix,
        encodePair_length, List.length_nil]
      have hrow_b := exactBRowList_len_le n m_edges (2 * r - 2) (le_refl _)
      change (encodeList ((exactBRowList (2 * r - 2) r).map encodeList)).length ≤ 5000 * (n + m_edges + 10) ^ 3 at hrow_b
      omega
  dsimp [exactBTable]
  rw [@guardedIter_eq_iterate
    pairFst
    (fun z => encodePair (pairSnd z ++ pairSnd z).tail.tail
      (listCons (true :: encodePair [] []) (listMap (fun _ => []) (natRangeUnary (pairSnd z).tail.tail))))
    exactBTableStep Polynomial.X z
    (fun k hk => by rw [show (true :: encodePair [] []) = encodeList [[]] by simp]; exact hbound k hk)]
  rw [show (true :: encodePair [] []) = encodeList [[]] by simp]
  simp only [z, pairSnd_encodePair, hrem0, hrow0]
  have h2r_le : 2 * r - 2 ≤ Polynomial.X.eval z.length := by
    simp only [Polynomial.eval_X, z, encodePair_length, List.length_replicate]
    omega
  rw [show Polynomial.X.eval z.length = (Polynomial.X.eval z.length - (2 * r - 2)) + (2 * r - 2) by omega,
    Function.iterate_add_apply, hspec (2 * r - 2) (le_refl _), Nat.sub_self, hfix, pairSnd_encodePair]

noncomputable def tokenPoolBits (capAndUR : List Bool) : List Bool :=
  let uR := pairSnd capAndUR
  let tbl := pairSnd (exactBTable capAndUR)
  let raw := listGetNat tbl (unaryToNat uR.tail.tail)
  listMap (fun w => true :: (w ++ [true])) raw

private lemma isPolyTimeFn_tokenPoolBits : IsPolyTimeFn tokenPoolBits := by
  have huR := IsPolyTimeFn.snd
  have htbl := isPolyTimeFn_exactBTable.comp IsPolyTimeFn.snd
  have hraw := htbl.listGetNat huR.tail.tail.unaryToNat
  have hres := hraw.comp (IsPolyTimeFn.listMap ((IsPolyTimeFn.id.append (IsPolyTimeFn.const [true])).cons true))
  convert hres using 1
  ext capAndUR
  simp [tokenPoolBits]

private lemma tokenPoolBits_eq (n m_edges : ℕ) (capBits : List Bool)
    (hcap : 10000 * (n + m_edges + 10) ^ 3 ≤ capBits.length) :
    tokenPoolBits (encodePair capBits (List.replicate (chooseBinaryParams n m_edges).r true)) =
      encodeList ((tokenPool (chooseBinaryParams n m_edges).r).map encodeBinWord) := by
  set r := (chooseBinaryParams n m_edges).r
  have hr4 : 4 ≤ r := (chooseBinaryParams n m_edges).hr
  have htbl := exactBTable_eq n m_edges capBits hcap
  change pairSnd (exactBTable (encodePair capBits (List.replicate r true))) =
    encodeList ((exactBRowList (2 * r - 2) r).map encodeList) at htbl
  dsimp [tokenPoolBits]
  rw [pairSnd_encodePair, htbl, List.tail_replicate, List.tail_replicate, unaryToNat_replicate]
  rw [listGetNat_encodeList _ (by simp [exactBRowList]; omega)]
  simp only [exactBRowList, List.getElem_map, List.getElem_range]
  rw [listMap_encodeList, tokenPool, List.map_map, List.map_map]
  congr 1
  apply List.map_congr_left
  intro w _
  simp [encodeBinWord, abToBool]

noncomputable def allWordsKM1Step (s : List Bool) : List Bool :=
  let rem := pairFst s
  let L := pairSnd s
  if rem.isEmpty then s
  else encodePair rem.tail (listAppend (listMap (fun w => false :: w) L) (listMap (fun w => true :: w) L))

noncomputable def allWordsKM1 (capAndUKm1 : List Bool) : List Bool :=
  pairSnd (guardedIter pairFst (fun z => encodePair (pairSnd z) (encodeList [[]])) allWordsKM1Step Polynomial.X capAndUKm1)

private lemma isPolyTimeFn_allWordsKM1 : IsPolyTimeFn allWordsKM1 := by
  have hStep : IsPolyTimeFn allWordsKM1Step := by
    have hrem := IsPolyTimeFn.fst
    have hL := IsPolyTimeFn.snd
    have hm0 := hL.comp (IsPolyTimeFn.listMap (IsPolyTimeFn.id.cons false))
    have hm1 := hL.comp (IsPolyTimeFn.listMap (IsPolyTimeFn.id.cons true))
    have hite := IsPolyTimeFn.ite hrem.isEmpty IsPolyTimeFn.id (hrem.tail.pair (hm0.listAppend hm1))
    convert hite using 2
    simp only [allWordsKM1Step, Function.comp_def]
  have hInit := IsPolyTimeFn.snd.pair (IsPolyTimeFn.const (encodeList [[]]))
  exact (IsPolyTimeFn.guardedIter IsPolyTimeFn.fst hInit hStep Polynomial.X).comp IsPolyTimeFn.snd

def allWordsBitsList : ℕ → List (List Bool)
  | 0 => [[]]
  | t + 1 => (allWordsBitsList t).map (false :: ·) ++ (allWordsBitsList t).map (true :: ·)

private lemma allWordsBitsList_spec : ∀ t : ℕ,
    (allWordsBitsList t).Nodup ∧ (∀ w : List Bool, w ∈ allWordsBitsList t ↔ w.length = t) ∧
      (allWordsBitsList t).length = 2 ^ t
  | 0 => by simp [allWordsBitsList]
  | t + 1 => by
    obtain ⟨hnd, hmem, hlen⟩ := allWordsBitsList_spec t
    have hnd0 : ((allWordsBitsList t).map (false :: ·)).Nodup :=
      hnd.map (fun _ _ h => (List.cons.inj h).2)
    have hnd1 : ((allWordsBitsList t).map (true :: ·)).Nodup :=
      hnd.map (fun _ _ h => (List.cons.inj h).2)
    have hdisj : ∀ a ∈ (allWordsBitsList t).map (false :: ·),
        ∀ b ∈ (allWordsBitsList t).map (true :: ·), a ≠ b := by
      intro a ha b hb hab
      rcases List.mem_map.mp ha with ⟨u, _, rfl⟩
      rcases List.mem_map.mp hb with ⟨v, _, rfl⟩
      cases hab
    refine ⟨List.nodup_append.mpr ⟨hnd0, hnd1, hdisj⟩, fun w => ?_, ?_⟩
    · constructor
      · intro hw
        rcases List.mem_append.mp hw with hw0 | hw1
        · rcases List.mem_map.mp hw0 with ⟨u, hu, rfl⟩
          simp [(hmem u).mp hu]
        · rcases List.mem_map.mp hw1 with ⟨u, hu, rfl⟩
          simp [(hmem u).mp hu]
      · intro hwl
        cases w with
        | nil => simp at hwl
        | cons b u =>
          cases b
          · exact List.mem_append_left _ (List.mem_map.mpr ⟨u, (hmem u).mpr (by simp at hwl; exact hwl), rfl⟩)
          · exact List.mem_append_right _ (List.mem_map.mpr ⟨u, (hmem u).mpr (by simp at hwl; exact hwl), rfl⟩)
    · simp [allWordsBitsList, hlen, pow_succ']
      ring

set_option maxHeartbeats 800000 in
private lemma allWordsKM1_eq (n m_edges : ℕ) (capBits : List Bool)
    (hcap : 10000 * (n + m_edges + 10) ^ 3 ≤ capBits.length) :
    allWordsKM1 (encodePair capBits (List.replicate (2 * (chooseBinaryParams n m_edges).r - 1) true)) =
      encodeList (allWordsBitsList (2 * (chooseBinaryParams n m_edges).r - 1)) := by
  set r := (chooseBinaryParams n m_edges).r
  have hr4 : 4 ≤ r := (chooseBinaryParams n m_edges).hr
  have h2k := two_pow_k_le_poly n m_edges
  change 2 ^ (2 * r) ≤ 256 * (n + m_edges + 1) ^ 2 at h2k
  have hr_le : r ≤ n + m_edges + 4 := chooseBinaryParams_r_le n m_edges
  set z := encodePair capBits (List.replicate (2 * r - 1) true)
  have hspec : ∀ t ≤ 2 * r - 1,
      Nat.iterate allWordsKM1Step t (encodePair (List.replicate (2 * r - 1) true) (encodeList [[]])) =
      encodePair (List.replicate (2 * r - 1 - t) true) (encodeList (allWordsBitsList t)) := by
    intro t ht
    induction t with
    | zero => simp [allWordsBitsList]
    | succ t ih =>
      rw [Function.iterate_succ_apply', ih (by omega)]
      have hne : 2 * r - 1 - t ≠ 0 := by omega
      rcases Nat.exists_eq_succ_of_ne_zero hne with ⟨d, hd⟩
      unfold allWordsKM1Step
      simp only [pairFst_encodePair, pairSnd_encodePair, hd, List.replicate_succ,
        List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons,
        listMap_encodeList, listAppend_encodeList, allWordsBitsList]
      congr 2; omega
  have hfix : ∀ d, Nat.iterate allWordsKM1Step d
      (encodePair (List.replicate 0 true) (encodeList (allWordsBitsList (2 * r - 1)))) =
      encodePair [] (encodeList (allWordsBitsList (2 * r - 1))) := by
    intro d; induction d with
    | zero => simp
    | succ d ihd =>
      rw [Function.iterate_succ_apply', ihd]
      unfold allWordsKM1Step
      simp
  have hlen_t : ∀ t ≤ 2 * r - 1,
      (encodeList (allWordsBitsList t)).length ≤ 5000 * (n + m_edges + 10) ^ 3 := by
    intro t ht
    obtain ⟨_, hmem, hlen⟩ := allWordsBitsList_spec t
    have henc : (encodeList (allWordsBitsList t)).length = (allWordsBitsList t).length * (2 * t + 2) := by
      rw [encodeList_length]
      have hgen : ∀ L : List (List Bool), (∀ x ∈ L, x.length = t) →
          (L.map (fun x => 2 * x.length + 2)).sum = L.length * (2 * t + 2) := by
        intro L hL; induction L with
        | nil => simp
        | cons x xs ihx =>
          simp only [List.map_cons, List.sum_cons, List.length_cons, hL x (by simp),
            ihx (fun y hy => hL y (by simp [hy]))]
          ring
      exact hgen _ (fun x hx => (hmem x).mp hx)
    rw [henc, hlen]
    have h2t : 2 ^ t ≤ 256 * (n + m_edges + 1) ^ 2 :=
      le_trans (Nat.pow_le_pow_right (by omega) (by omega : t ≤ 2 * r)) h2k
    have h2t' : 2 ^ t ≤ 256 * (n + m_edges + 10) ^ 2 :=
      le_trans h2t (Nat.mul_le_mul_left 256 (Nat.pow_le_pow_left (by omega) 2))
    have ht_le : t ≤ 2 * (n + m_edges + 4) := by omega
    have hmul := Nat.mul_le_mul h2t' (show 2 * t + 2 ≤ 4 * (n + m_edges + 10) by omega)
    have h1024 : 256 * (n + m_edges + 10) ^ 2 * (4 * (n + m_edges + 10)) = 1024 * (n + m_edges + 10) ^ 3 := by ring
    omega
  have hpow3 : n + m_edges + 10 ≤ (n + m_edges + 10) ^ 3 := by
    calc n + m_edges + 10 = (n + m_edges + 10) * 1 := (Nat.mul_one _).symm
      _ ≤ (n + m_edges + 10) * ((n + m_edges + 10) * (n + m_edges + 10)) :=
        Nat.mul_le_mul_left _ (by nlinarith)
      _ = (n + m_edges + 10) ^ 3 := by ring
  have h4pow : 4 * (n + m_edges + 10) ≤ 4 * (n + m_edges + 10) ^ 3 := Nat.mul_le_mul_left 4 hpow3
  have hbound : ∀ k < Polynomial.X.eval z.length,
      (Nat.iterate allWordsKM1Step (k + 1) (encodePair (pairSnd z) (encodeList [[]]))).length ≤ (pairFst z).length := by
    intro k _
    simp only [z, pairFst_encodePair, pairSnd_encodePair]
    by_cases hk : k + 1 ≤ 2 * r - 1
    · rw [hspec (k + 1) hk, encodePair_length, List.length_replicate]
      have hb := hlen_t (k + 1) hk
      omega
    · rw [show k + 1 = (k + 1 - (2 * r - 1)) + (2 * r - 1) by omega,
        Function.iterate_add_apply, hspec (2 * r - 1) (le_refl _), Nat.sub_self, hfix,
        encodePair_length, List.length_nil]
      have hb := hlen_t (2 * r - 1) (le_refl _)
      omega
  dsimp [allWordsKM1]
  rw [guardedIter_eq_iterate hbound]
  simp only [z, pairSnd_encodePair]
  have h2r_le : 2 * r - 1 ≤ Polynomial.X.eval z.length := by
    simp only [Polynomial.eval_X, z, encodePair_length, List.length_replicate]
    omega
  rw [show Polynomial.X.eval z.length = (Polynomial.X.eval z.length - (2 * r - 1)) + (2 * r - 1) by omega,
    Function.iterate_add_apply, show (true :: encodePair [] []) = encodeList [[]] by simp,
    hspec (2 * r - 1) (le_refl _), Nat.sub_self, hfix, pairSnd_encodePair]

def decodeBinWord (b : List Bool) : List AB :=
  b.map fun c => if c then AB.b else AB.a

lemma decodeBinWord_encodeBinWord (w : List AB) : decodeBinWord (encodeBinWord w) = w := by
  dsimp [decodeBinWord, encodeBinWord]
  rw [List.map_map]
  conv_rhs => rw [← List.map_id' w]
  exact List.map_congr_left fun ch _ => by cases ch <;> rfl

lemma encodeBinWord_decodeBinWord (b : List Bool) : encodeBinWord (decodeBinWord b) = b := by
  dsimp [decodeBinWord, encodeBinWord]
  rw [List.map_map]
  conv_rhs => rw [← List.map_id' b]
  exact List.map_congr_left fun c _ => by cases c <;> rfl

lemma decodeBinWord_inj : Function.Injective decodeBinWord := by
  intro a b h
  have := congrArg encodeBinWord h
  simpa [encodeBinWord_decodeBinWord] using this

def GraphInst.srcFn (G : GraphInst) (i : Fin G.edges.length) : Fin G.numVerts :=
  ⟨G.edges[i.val].1, (G.edges_wf _ (List.getElem_mem i.isLt)).1⟩

def GraphInst.dstFn (G : GraphInst) (i : Fin G.edges.length) : Fin G.numVerts :=
  ⟨G.edges[i.val].2, (G.edges_wf _ (List.getElem_mem i.isLt)).2.1⟩

theorem chooseBinaryParams_nm_le (n m : ℕ) :
    n + m ≤ (tokenPool (chooseBinaryParams n m).r).length := by
  rw [tokenPool_length]
  exact chooseBinaryParams_r_spec n m

def rawBinDictList (G : GraphInst) : List (List AB) :=
  let P := chooseBinaryParams G.numVerts G.edges.length
  let ta := chooseTokenAssignment P G.numVerts G.edges.length
    (chooseBinaryParams_nm_le G.numVerts G.edges.length)
  let xEraseA := (allWordsBitsList (2 * P.r - 1)).map (fun u => AB.b :: decodeBinWord u)
  let zW := zWord (2 * P.r)
  let aP := List.replicate P.p AB.a
  let hW := aP ++ zW
  let b0X := xEraseA.flatMap fun x => (List.range P.p).flatMap fun j =>
    [x ++ List.replicate j AB.a, x ++ List.replicate j AB.a ++ zW]
  let b0 := ([aP, hW] ++ b0X).filter (fun w => w != zW)
  let gSet := b0.filter (fun w => w != hW) ++ b0.map (hW ++ ·)
  let vDel := (List.range G.numVerts).flatMap fun v =>
    if hv : v < G.numVerts then
      let dv := ta.d ⟨v, hv⟩
      [dv, hW ++ dv]
    else []
  let eDel := (List.range G.edges.length).flatMap fun i =>
    if hi : i < G.edges.length then
      let ei := ta.e ⟨i, hi⟩
      [ei, hW ++ ei, ei ++ [AB.a], hW ++ ei ++ [AB.a], ei ++ [AB.a, AB.a], hW ++ ei ++ [AB.a, AB.a]]
    else []
  let delW := vDel ++ eDel
  let gMinusDel := gSet.filter (fun w => !(decide (w ∈ delW)))
  let vAdd := (List.range G.numVerts).flatMap fun v =>
    if hv : v < G.numVerts then [VWord P (ta.d ⟨v, hv⟩)] else []
  let uwAdd := (List.range G.edges.length).flatMap fun i =>
    if hi : i < G.edges.length then
      let ei := ta.e ⟨i, hi⟩
      [UWord P ei (ta.d (G.srcFn ⟨i, hi⟩)),
       WWord P ei (ta.d (G.dstFn ⟨i, hi⟩))]
    else []
  gMinusDel ++ (vAdd ++ uwAdd)

/-- Canonical duplicate-free word list for `D_bin(G)` produced by `binaryReductionMap`. -/
def binaryReductionDict (G : GraphInst) : List (List AB) :=
  ((listDedupAux ((rawBinDictList G).map encodeBinWord) []).reverse).map decodeBinWord

theorem binaryReductionDict_nodup (G : GraphInst) : (binaryReductionDict G).Nodup :=
  (listDedup_nodup _).map decodeBinWord_inj

private lemma mem_hgSet_aux (P : BinaryParams) (b0List : List (List AB))
    (hb0 : ∀ u, u ∈ b0List ↔ u ∈ B0_set P) (u : List AB) :
    u ∈ b0List.filter (fun w => w != hWord P) ++ b0List.map (hWord P ++ ·) ↔ u ∈ G_set P := by
  rw [G_set, Finset.mem_union, Finset.mem_erase, Finset.mem_image,
    List.mem_append, List.mem_filter, List.mem_map]
  simp only [bne_iff_ne, ne_eq, hb0]
  constructor
  · rintro (⟨hu, hne⟩ | ⟨x, hx, rfl⟩)
    · exact Or.inl ⟨hne, hu⟩
    · exact Or.inr ⟨x, hx, rfl⟩
  · rintro (⟨hne, hu⟩ | ⟨x, hx, rfl⟩)
    · exact Or.inl ⟨hu, hne⟩
    · exact Or.inr ⟨x, hx, rfl⟩

private lemma mem_hdel_aux (n m : ℕ) (P : BinaryParams) (ta : TokenAssignment P n m) (u : List AB) :
    u ∈ ((List.range n).flatMap fun v =>
        if hv : v < n then [ta.d ⟨v, hv⟩, hWord P ++ ta.d ⟨v, hv⟩] else []) ++
      ((List.range m).flatMap fun i =>
        if hi : i < m then
          [ta.e ⟨i, hi⟩, hWord P ++ ta.e ⟨i, hi⟩,
           ta.e ⟨i, hi⟩ ++ [AB.a], hWord P ++ ta.e ⟨i, hi⟩ ++ [AB.a],
           ta.e ⟨i, hi⟩ ++ [AB.a, AB.a], hWord P ++ ta.e ⟨i, hi⟩ ++ [AB.a, AB.a]]
        else []) ↔ u ∈ delWords P ta.d ta.e := by
  rw [delWords, Finset.mem_union, Finset.mem_biUnion, Finset.mem_biUnion]
  simp only [Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, Finset.mem_biUnion,
    Finset.mem_range, List.mem_append, List.mem_flatMap, List.mem_range]
  constructor
  · rintro (⟨v, hv, h⟩ | ⟨i, hi, h⟩)
    · rw [dite_eq_left hv] at h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      exact Or.inl ⟨⟨v, hv⟩, h⟩
    · rw [dite_eq_left hi] at h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      refine Or.inr ⟨⟨i, hi⟩, ?_⟩
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨0, by omega, Or.inl (by simp)⟩
      · exact ⟨0, by omega, Or.inr (by simp)⟩
      · exact ⟨1, by omega, Or.inl (by simp)⟩
      · exact ⟨1, by omega, Or.inr (by simp [List.append_assoc])⟩
      · exact ⟨2, by omega, Or.inl (by simp [List.replicate])⟩
      · exact ⟨2, by omega, Or.inr (by simp [List.replicate, List.append_assoc])⟩
  · rintro (⟨v, h⟩ | ⟨i, j, hj, h⟩)
    · left; refine ⟨v.val, v.isLt, ?_⟩
      rw [dite_eq_left v.isLt]; simpa using h
    · right; refine ⟨i.val, i.isLt, ?_⟩
      rw [dite_eq_left i.isLt]
      have hj3 : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      rcases hj3 with rfl | rfl | rfl <;> rcases h with rfl | rfl <;>
        simp only [List.mem_cons, List.replicate, List.append_nil, List.append_assoc, true_or, or_true]

private lemma mem_hadd_aux (n m : ℕ) (P : BinaryParams) (ta : TokenAssignment P n m)
    (srcFn dstFn : Fin m → Fin n) (u : List AB) :
    u ∈ ((List.range n).flatMap fun v =>
        if hv : v < n then [VWord P (ta.d ⟨v, hv⟩)] else []) ++
      ((List.range m).flatMap fun i =>
        if hi : i < m then
          [UWord P (ta.e ⟨i, hi⟩) (ta.d (srcFn ⟨i, hi⟩)),
           WWord P (ta.e ⟨i, hi⟩) (ta.d (dstFn ⟨i, hi⟩))]
        else []) ↔ u ∈ addWords P ta.d ta.e srcFn dstFn := by
  rw [addWords, Finset.mem_union, Finset.mem_union,
    Finset.mem_image, Finset.mem_image, Finset.mem_image]
  simp only [Finset.mem_univ, true_and, List.mem_append, List.mem_flatMap, List.mem_range]
  constructor
  · rintro (⟨v, hv, h⟩ | ⟨i, hi, h⟩)
    · rw [dite_eq_left hv] at h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      exact Or.inl (Or.inl ⟨⟨v, hv⟩, h.symm⟩)
    · rw [dite_eq_left hi] at h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · exact Or.inl (Or.inr ⟨⟨i, hi⟩, rfl⟩)
      · exact Or.inr ⟨⟨i, hi⟩, rfl⟩
  · rintro ((⟨v, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    · left; refine ⟨v.val, v.isLt, ?_⟩; rw [dite_eq_left v.isLt]; simp only [List.mem_cons, true_or]
    · right; refine ⟨i.val, i.isLt, ?_⟩; rw [dite_eq_left i.isLt]; simp only [List.mem_cons, true_or]
    · right; refine ⟨i.val, i.isLt, ?_⟩; rw [dite_eq_left i.isLt]; simp only [List.mem_cons, true_or, or_true]

theorem mem_binaryReductionDict (G : GraphInst) (w : List AB) :
    w ∈ binaryReductionDict G ↔
      w ∈ D_bin
        (chooseBinaryParams G.numVerts G.edges.length)
        (chooseTokenAssignment
          (chooseBinaryParams G.numVerts G.edges.length)
          G.numVerts G.edges.length (chooseBinaryParams_nm_le G.numVerts G.edges.length)).d
        (chooseTokenAssignment
          (chooseBinaryParams G.numVerts G.edges.length)
          G.numVerts G.edges.length (chooseBinaryParams_nm_le G.numVerts G.edges.length)).e
        G.srcFn G.dstFn := by
  set P := chooseBinaryParams G.numVerts G.edges.length
  set ta := chooseTokenAssignment P G.numVerts G.edges.length
    (chooseBinaryParams_nm_le G.numVerts G.edges.length)
  have hmem_dedup : w ∈ binaryReductionDict G ↔ w ∈ rawBinDictList G := by
    dsimp [binaryReductionDict]
    simp only [List.mem_map, mem_listDedup_list]
    constructor
    · rintro ⟨b, ⟨u, hu, rfl⟩, rfl⟩
      rwa [decodeBinWord_encodeBinWord]
    · intro hw
      exact ⟨encodeBinWord w, ⟨w, hw, rfl⟩, decodeBinWord_encodeBinWord w⟩
  rw [hmem_dedup]
  have hxEraseA : ∀ x, x ∈ (allWordsBitsList (2 * P.r - 1)).map (fun u => AB.b :: decodeBinWord u) ↔
      x ∈ (X_set (2 * P.r)).erase [AB.a] := by
    intro x
    rw [List.mem_map, Finset.mem_erase, mem_X_set]
    constructor
    · rintro ⟨u, hu, rfl⟩
      have hu_len := (allWordsBitsList_spec (2 * P.r - 1)).2.1 u |>.mp hu
      refine ⟨(by intro h; cases h), Or.inr ⟨decodeBinWord u, ?_, rfl⟩⟩
      simpa [decodeBinWord] using hu_len
    · rintro ⟨hne, rfl | ⟨u, hu_len, rfl⟩⟩
      · exact absurd rfl hne
      · refine ⟨encodeBinWord u, (allWordsBitsList_spec (2 * P.r - 1)).2.1 _ |>.mpr ?_, ?_⟩
        · simpa [encodeBinWord] using hu_len
        · rw [decodeBinWord_encodeBinWord]
  have hb0X : ∀ u, u ∈ ((allWordsBitsList (2 * P.r - 1)).map (fun u => AB.b :: decodeBinWord u)).flatMap
      (fun x => (List.range P.p).flatMap fun j =>
        [x ++ List.replicate j AB.a, x ++ List.replicate j AB.a ++ zWord (2 * P.r)]) ↔
      u ∈ B0_xWords P := by
    intro u
    rw [mem_B0_xWords]
    simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨x, hx, j, hj, rfl | rfl⟩
      · exact ⟨x, (hxEraseA x).mp hx, j, hj, Or.inl rfl⟩
      · exact ⟨x, (hxEraseA x).mp hx, j, hj, Or.inr rfl⟩
    · rintro ⟨x, hx, j, hj, rfl | rfl⟩
      · exact ⟨x, (hxEraseA x).mpr hx, j, hj, Or.inl rfl⟩
      · exact ⟨x, (hxEraseA x).mpr hx, j, hj, Or.inr rfl⟩
  set b0List := ([List.replicate P.p AB.a, hWord P] ++
      ((allWordsBitsList (2 * P.r - 1)).map (fun u => AB.b :: decodeBinWord u)).flatMap
        (fun x => (List.range P.p).flatMap fun j =>
          [x ++ List.replicate j AB.a, x ++ List.replicate j AB.a ++ zWord (2 * P.r)])).filter
      (fun w => w != zWord (2 * P.r))
  have hb0 : ∀ u, u ∈ b0List ↔ u ∈ B0_set P := by
    intro u
    dsimp [b0List]
    rw [List.mem_filter, mem_B0_set]
    simp only [List.mem_cons, bne_iff_ne, ne_eq, hb0X]
    constructor
    · rintro ⟨rfl | rfl | huX, hne⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ⟨huX, hne⟩)
    · rintro (rfl | rfl | ⟨huX, hne⟩)
      · exact ⟨Or.inl rfl, replicate_p_ne_zWord P⟩
      · exact ⟨Or.inr (Or.inl rfl), hWord_ne_zWord P⟩
      · exact ⟨Or.inr (Or.inr huX), hne⟩
  have hgSet : ∀ u, u ∈ b0List.filter (fun w => w != hWord P) ++ b0List.map (hWord P ++ ·) ↔
      u ∈ G_set P := fun u => mem_hgSet_aux P b0List hb0 u
  have hdel : ∀ u, u ∈ ((List.range G.numVerts).flatMap fun v =>
        if hv : v < G.numVerts then [ta.d ⟨v, hv⟩, hWord P ++ ta.d ⟨v, hv⟩] else []) ++
      ((List.range G.edges.length).flatMap fun i =>
        if hi : i < G.edges.length then
          [ta.e ⟨i, hi⟩, hWord P ++ ta.e ⟨i, hi⟩,
           ta.e ⟨i, hi⟩ ++ [AB.a], hWord P ++ ta.e ⟨i, hi⟩ ++ [AB.a],
           ta.e ⟨i, hi⟩ ++ [AB.a, AB.a], hWord P ++ ta.e ⟨i, hi⟩ ++ [AB.a, AB.a]]
        else []) ↔ u ∈ delWords P ta.d ta.e :=
    fun u => mem_hdel_aux G.numVerts G.edges.length P ta u
  have hadd : ∀ u, u ∈ ((List.range G.numVerts).flatMap fun v =>
        if hv : v < G.numVerts then [VWord P (ta.d ⟨v, hv⟩)] else []) ++
      ((List.range G.edges.length).flatMap fun i =>
        if hi : i < G.edges.length then
          [UWord P (ta.e ⟨i, hi⟩) (ta.d (G.srcFn ⟨i, hi⟩)),
           WWord P (ta.e ⟨i, hi⟩) (ta.d (G.dstFn ⟨i, hi⟩))]
        else []) ↔ u ∈ addWords P ta.d ta.e G.srcFn G.dstFn :=
    fun u => mem_hadd_aux G.numVerts G.edges.length P ta G.srcFn G.dstFn u
  have hraw : rawBinDictList G =
      (b0List.filter (fun w => w != hWord P) ++ b0List.map (hWord P ++ ·)).filter
        (fun w => !(decide (w ∈ ((List.range G.numVerts).flatMap fun v =>
          if hv : v < G.numVerts then [ta.d ⟨v, hv⟩, hWord P ++ ta.d ⟨v, hv⟩] else []) ++
          ((List.range G.edges.length).flatMap fun i =>
            if hi : i < G.edges.length then
              [ta.e ⟨i, hi⟩, hWord P ++ ta.e ⟨i, hi⟩,
               ta.e ⟨i, hi⟩ ++ [AB.a], hWord P ++ ta.e ⟨i, hi⟩ ++ [AB.a],
               ta.e ⟨i, hi⟩ ++ [AB.a, AB.a], hWord P ++ ta.e ⟨i, hi⟩ ++ [AB.a, AB.a]]
            else [])))) ++
      (((List.range G.numVerts).flatMap fun v =>
          if hv : v < G.numVerts then [VWord P (ta.d ⟨v, hv⟩)] else []) ++
        ((List.range G.edges.length).flatMap fun i =>
          if hi : i < G.edges.length then
            [UWord P (ta.e ⟨i, hi⟩) (ta.d (G.srcFn ⟨i, hi⟩)),
             WWord P (ta.e ⟨i, hi⟩) (ta.d (G.dstFn ⟨i, hi⟩))]
          else [])) := rfl
  rw [hraw, D_bin, Finset.mem_union, Finset.mem_sdiff, List.mem_append, List.mem_filter]
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, hgSet, hdel, hadd]
  tauto

noncomputable def binaryReductionB0XWords (zW aPows xEraseA : List Bool) : List Bool :=
  listFlatMapWithEnv (fun r1 =>
    let zW' := pairFst (pairFst r1)
    let aPs := pairSnd (pairFst r1)
    let xw := pairSnd r1
    listFlatMapWithEnv (fun r2 =>
      let zW'' := pairFst (pairFst r2)
      let xw' := pairSnd (pairFst r2)
      let aJ := pairSnd r2
      listCons (xw' ++ aJ) (listCons (xw' ++ aJ ++ zW'') []))
      (encodePair (encodePair zW' xw) aPs))
    (encodePair (encodePair zW aPows) xEraseA)

private lemma isPolyTimeFn_binaryReductionB0XWords
    {fz fa fx : List Bool → List Bool} (hz : IsPolyTimeFn fz) (ha : IsPolyTimeFn fa) (hx : IsPolyTimeFn fx) :
    IsPolyTimeFn (fun q => binaryReductionB0XWords (fz q) (fa q) (fx q)) := by
  have hr2 : IsPolyTimeFn (fun r2 =>
      listCons (pairSnd (pairFst r2) ++ pairSnd r2)
        (listCons (pairSnd (pairFst r2) ++ pairSnd r2 ++ pairFst (pairFst r2)) [])) := by
    have hz'' := IsPolyTimeFn.fst.comp IsPolyTimeFn.fst
    have hxw' := IsPolyTimeFn.fst.comp IsPolyTimeFn.snd
    have haJ := IsPolyTimeFn.snd
    have hw := hxw'.append haJ
    exact hw.listCons ((hw.append hz'').listCons (IsPolyTimeFn.const []))
  have hr1 : IsPolyTimeFn (fun r1 =>
      listFlatMapWithEnv (fun r2 =>
        listCons (pairSnd (pairFst r2) ++ pairSnd r2)
          (listCons (pairSnd (pairFst r2) ++ pairSnd r2 ++ pairFst (pairFst r2)) []))
        (encodePair (encodePair (pairFst (pairFst r1)) (pairSnd r1)) (pairSnd (pairFst r1)))) :=
    (((IsPolyTimeFn.fst.comp IsPolyTimeFn.fst).pair IsPolyTimeFn.snd).pair
      (IsPolyTimeFn.fst.comp IsPolyTimeFn.snd)).comp (IsPolyTimeFn.listFlatMapWithEnv hr2)
  have hres := ((hz.pair ha).pair hx).comp (IsPolyTimeFn.listFlatMapWithEnv hr1)
  convert hres using 2
  simp only [binaryReductionB0XWords, Function.comp_def]

noncomputable def binaryReductionEDel (hW tp nBits uM : List Bool) : List Bool :=
  listFlatMapWithEnv (fun q =>
    let hw := pairFst (pairFst (pairFst q))
    let tp' := pairSnd (pairFst (pairFst q))
    let nB := pairSnd (pairFst q)
    let ei := listGetNat tp' (natAdd nB (pairSnd q))
    listCons ei (listCons (hw ++ ei) (listCons (ei ++ [false])
      (listCons (hw ++ ei ++ [false]) (listCons (ei ++ [false, false])
        (listCons (hw ++ ei ++ [false, false]) []))))))
    (encodePair (encodePair (encodePair hW tp) nBits) (natRangeUnary uM))

private lemma isPolyTimeFn_binaryReductionEDel
    {fh ftp fnB fuM : List Bool → List Bool}
    (hh : IsPolyTimeFn fh) (htp : IsPolyTimeFn ftp) (hn : IsPolyTimeFn fnB) (hm : IsPolyTimeFn fuM) :
    IsPolyTimeFn (fun x => binaryReductionEDel (fh x) (ftp x) (fnB x) (fuM x)) := by
  have hbody : IsPolyTimeFn (fun q =>
      let hw := pairFst (pairFst (pairFst q))
      let tp' := pairSnd (pairFst (pairFst q))
      let nB := pairSnd (pairFst q)
      let ei := listGetNat tp' (natAdd nB (pairSnd q))
      listCons ei (listCons (hw ++ ei) (listCons (ei ++ [false])
        (listCons (hw ++ ei ++ [false]) (listCons (ei ++ [false, false])
          (listCons (hw ++ ei ++ [false, false]) [])))))) := by
    have hhw := (IsPolyTimeFn.fst.comp IsPolyTimeFn.fst).comp IsPolyTimeFn.fst
    have htp' := (IsPolyTimeFn.fst.comp IsPolyTimeFn.fst).comp IsPolyTimeFn.snd
    have hnB := IsPolyTimeFn.fst.comp IsPolyTimeFn.snd
    have hei := htp'.listGetNat (hnB.natAdd IsPolyTimeFn.snd)
    have h0 := IsPolyTimeFn.const [false]
    have h00 := IsPolyTimeFn.const [false, false]
    have hres := hei.listCons ((hhw.append hei).listCons ((hei.append h0).listCons
      (((hhw.append hei).append h0).listCons ((hei.append h00).listCons
        (((hhw.append hei).append h00).listCons (IsPolyTimeFn.const []))))))
    convert hres using 2
    simp only [natAdd, Function.comp_def]
  exact (((hh.pair htp).pair hn).pair hm.natRangeUnary).comp (IsPolyTimeFn.listFlatMapWithEnv hbody)

noncomputable def binaryReductionUWAdd (tp edges nBits aP aPm2 aPm3 uM : List Bool) : List Bool :=
  listFlatMapWithEnv (fun q =>
    let env0 := pairFst q
    let iB := pairSnd q
    let tp' := pairFst (pairFst env0)
    let edges' := pairSnd (pairFst env0)
    let nB := pairFst (pairSnd env0)
    let aP' := pairFst (pairSnd (pairSnd env0))
    let aPm2' := pairFst (pairSnd (pairSnd (pairSnd env0)))
    let aPm3' := pairSnd (pairSnd (pairSnd (pairSnd env0)))
    let edge := listGetNat edges' iB
    let ei := listGetNat tp' (natAdd nB iB)
    let du := listGetNat tp' (pairFst edge)
    let dv := listGetNat tp' (pairSnd edge)
    listCons (aPm3' ++ ei ++ aP' ++ du) (listCons (aPm2' ++ ei ++ aP' ++ dv) []))
    (encodePair (encodePair (encodePair tp edges) (encodePair nBits (encodePair aP (encodePair aPm2 aPm3))))
      (natRangeUnary uM))

private lemma isPolyTimeFn_binaryReductionUWAdd
    {ftp fed fnB fa fa2 fa3 fuM : List Bool → List Bool}
    (htp : IsPolyTimeFn ftp) (hed : IsPolyTimeFn fed) (hn : IsPolyTimeFn fnB)
    (ha : IsPolyTimeFn fa) (ha2 : IsPolyTimeFn fa2) (ha3 : IsPolyTimeFn fa3) (hm : IsPolyTimeFn fuM) :
    IsPolyTimeFn (fun x => binaryReductionUWAdd (ftp x) (fed x) (fnB x) (fa x) (fa2 x) (fa3 x) (fuM x)) := by
  have hbody : IsPolyTimeFn (fun q =>
      let env0 := pairFst q
      let iB := pairSnd q
      let tp' := pairFst (pairFst env0)
      let edges' := pairSnd (pairFst env0)
      let nB := pairFst (pairSnd env0)
      let aP' := pairFst (pairSnd (pairSnd env0))
      let aPm2' := pairFst (pairSnd (pairSnd (pairSnd env0)))
      let aPm3' := pairSnd (pairSnd (pairSnd (pairSnd env0)))
      let edge := listGetNat edges' iB
      let ei := listGetNat tp' (natAdd nB iB)
      let du := listGetNat tp' (pairFst edge)
      let dv := listGetNat tp' (pairSnd edge)
      listCons (aPm3' ++ ei ++ aP' ++ du) (listCons (aPm2' ++ ei ++ aP' ++ dv) [])) := by
    have henv0 := IsPolyTimeFn.fst
    have hiB := IsPolyTimeFn.snd
    have htp' := (henv0.comp IsPolyTimeFn.fst).comp IsPolyTimeFn.fst
    have hedges' := (henv0.comp IsPolyTimeFn.fst).comp IsPolyTimeFn.snd
    have hnB := (henv0.comp IsPolyTimeFn.snd).comp IsPolyTimeFn.fst
    have haP' := ((henv0.comp IsPolyTimeFn.snd).comp IsPolyTimeFn.snd).comp IsPolyTimeFn.fst
    have haPm2' := (((henv0.comp IsPolyTimeFn.snd).comp IsPolyTimeFn.snd).comp IsPolyTimeFn.snd).comp IsPolyTimeFn.fst
    have haPm3' := (((henv0.comp IsPolyTimeFn.snd).comp IsPolyTimeFn.snd).comp IsPolyTimeFn.snd).comp IsPolyTimeFn.snd
    have hedge := hedges'.listGetNat hiB
    have hei := htp'.listGetNat (hnB.natAdd hiB)
    have hdu := htp'.listGetNat (hedge.comp IsPolyTimeFn.fst)
    have hdv := htp'.listGetNat (hedge.comp IsPolyTimeFn.snd)
    have huw := ((haPm3'.append hei).append haP').append hdu
    have hww := ((haPm2'.append hei).append haP').append hdv
    have hres := huw.listCons (hww.listCons (IsPolyTimeFn.const []))
    convert hres using 2
    simp only [natAdd, Function.comp_def]
  exact (((htp.pair hed).pair (hn.pair (ha.pair (ha2.pair ha3)))).pair hm.natRangeUnary).comp
    (IsPolyTimeFn.listFlatMapWithEnv hbody)

/-- Polynomial-time Section 4 reduction from `Graph3ColorableLanguage` to `Binary*SameLen`. -/
noncomputable def binaryReductionMap (x : List Bool) : List Bool :=
  if isValidGraph x then
    let uN := pairFst x
    let edgesBits := pairSnd x
    let uM := natToUnaryBounded (encodePair edgesBits (listLength edgesBits))
    let uNM := uN ++ uM
    let rBits := chooseRBits uNM
    let uR := natToUnaryBounded (encodePair (uNM ++ [true, true, true, true]) rBits)
    let uK := uR ++ uR
    let uKm1 := uK.tail
    let pBits := choosePBits uR
    let uP := natToUnaryBounded (encodePair (unaryMul12 uR) pBits)
    let capPoly := List.replicate
      ((10000 * (Polynomial.X + 10) * (Polynomial.X + 10) * (Polynomial.X + 10) + 500 : Polynomial ℕ).eval uNM.length) true
    let tp := tokenPoolBits (encodePair capPoly uR)
    let allKm1 := allWordsKM1 (encodePair capPoly uKm1)
    let xEraseA := listMap (fun w => true :: w) allKm1
    let zW := (pow2Unary uKm1).reverse
    let aP := (pow2Unary uP).reverse.tail
    let hW := aP ++ zW
    let aPm2 := aP.tail.tail
    let aPm3 := aP.tail.tail.tail
    let aPows := listMapWithEnv (fun q => (pow2Unary (natToUnaryBounded q)).reverse.tail)
      (encodePair uP (natRangeUnary uP))
    let b0X := binaryReductionB0XWords zW aPows xEraseA
    let b0 := listFilterWithEnv (fun q => !(pairSnd q == pairFst q))
      (encodePair zW (listCons aP (listCons hW b0X)))
    let gSet := listAppend
      (listFilterWithEnv (fun q => !(pairSnd q == pairFst q)) (encodePair hW b0))
      (listMapWithEnv (fun q => pairFst q ++ pairSnd q) (encodePair hW b0))
    let vDel := listFlatMapWithEnv (fun q =>
      let hw := pairFst (pairFst q)
      let dv := listGetNat (pairSnd (pairFst q)) (pairSnd q)
      listCons dv (listCons (hw ++ dv) []))
      (encodePair (encodePair hW tp) (natRangeUnary uN))
    let nBits := unaryToNat uN
    let eDel := binaryReductionEDel hW tp nBits uM
    let delW := listAppend vDel eDel
    let gMinusDel := listFilterWithEnv (fun q => !(listMem (pairSnd q) (pairFst q))) (encodePair delW gSet)
    let vAdd := listMapWithEnv (fun q =>
      let hza := pairFst (pairFst q)
      let dv := listGetNat (pairSnd (pairFst q)) (pairSnd q)
      hza ++ dv)
      (encodePair (encodePair (hW ++ zW ++ aPm3) tp) (natRangeUnary uN))
    let uwAdd := binaryReductionUWAdd tp edgesBits nBits aP aPm2 aPm3 uM
    listDedup (listAppend gMinusDel (listAppend vAdd uwAdd))
  else []

theorem isPolyTimeFn_binaryReductionMap : IsPolyTimeFn binaryReductionMap := by
  have huN := IsPolyTimeFn.fst
  have hed := IsPolyTimeFn.snd
  have huM := hed.natToUnaryBounded hed.listLength
  have huNM := huN.append huM
  have hrBits := huNM.comp isPolyTimeFn_chooseRBits
  have huR := (huNM.append (IsPolyTimeFn.const [true, true, true, true])).natToUnaryBounded hrBits
  have huK := huR.append huR
  have huKm1 := huK.tail
  have hpBits := isPolyTimeFn_choosePBits huR
  have huP := huR.unaryMul12.natToUnaryBounded hpBits
  have hcapPoly := huNM.comp (isPolyTimeFn_unaryPoly
    (10000 * (Polynomial.X + 10) * (Polynomial.X + 10) * (Polynomial.X + 10) + 500))
  have htp := (hcapPoly.pair huR).comp isPolyTimeFn_tokenPoolBits
  have hallKm1 := (hcapPoly.pair huKm1).comp isPolyTimeFn_allWordsKM1
  have hxEraseA := hallKm1.comp (IsPolyTimeFn.listMap (IsPolyTimeFn.id.cons true))
  have hzW := huKm1.pow2Unary.reverse
  have haP := huP.pow2Unary.reverse.tail
  have hhW := haP.append hzW
  have haPm2 := haP.tail.tail
  have haPm3 := haP.tail.tail.tail
  have haPows := (huP.pair huP.natRangeUnary).comp
    (IsPolyTimeFn.listMapWithEnv isPolyTimeFn_natToUnaryBounded.pow2Unary.reverse.tail)
  have hb0X := isPolyTimeFn_binaryReductionB0XWords hzW haPows hxEraseA
  have hNotEq : IsPolyTimeFn (fun q => [!(pairSnd q == pairFst q)]) :=
    IsPolyTimeFn.boolNot (IsPolyTimeFn.snd.eq IsPolyTimeFn.fst)
  have hb0 := (hzW.pair (haP.listCons (hhW.listCons hb0X))).comp
    (IsPolyTimeFn.listFilterWithEnv hNotEq)
  have hg1 := (hhW.pair hb0).comp (IsPolyTimeFn.listFilterWithEnv hNotEq)
  have hg2 := (hhW.pair hb0).comp
    (IsPolyTimeFn.listMapWithEnv (IsPolyTimeFn.fst.append IsPolyTimeFn.snd))
  have hgSet := hg1.listAppend hg2
  have hvDelBody : IsPolyTimeFn (fun q =>
      let hw := pairFst (pairFst q)
      let dv := listGetNat (pairSnd (pairFst q)) (pairSnd q)
      listCons dv (listCons (hw ++ dv) [])) := by
    have hhw := IsPolyTimeFn.fst.comp IsPolyTimeFn.fst
    have htp' := IsPolyTimeFn.fst.comp IsPolyTimeFn.snd
    have hdv := htp'.listGetNat IsPolyTimeFn.snd
    exact hdv.listCons ((hhw.append hdv).listCons (IsPolyTimeFn.const []))
  have hvDel := ((hhW.pair htp).pair huN.natRangeUnary).comp
    (IsPolyTimeFn.listFlatMapWithEnv hvDelBody)
  have hnBits := huN.unaryToNat
  have heDel := isPolyTimeFn_binaryReductionEDel hhW htp hnBits huM
  have hdelW := hvDel.listAppend heDel
  have hNotMem : IsPolyTimeFn (fun q => [!(listMem (pairSnd q) (pairFst q))]) :=
    IsPolyTimeFn.boolNot (IsPolyTimeFn.snd.listMem IsPolyTimeFn.fst)
  have hgMinusDel := (hdelW.pair hgSet).comp (IsPolyTimeFn.listFilterWithEnv hNotMem)
  have hvAddBody : IsPolyTimeFn (fun q =>
      let hza := pairFst (pairFst q)
      let dv := listGetNat (pairSnd (pairFst q)) (pairSnd q)
      hza ++ dv) := by
    have hhza := IsPolyTimeFn.fst.comp IsPolyTimeFn.fst
    have htp' := IsPolyTimeFn.fst.comp IsPolyTimeFn.snd
    have hdv := htp'.listGetNat IsPolyTimeFn.snd
    exact hhza.append hdv
  have hvAdd := (((hhW.append hzW).append haPm3).pair htp |>.pair huN.natRangeUnary).comp
    (IsPolyTimeFn.listMapWithEnv hvAddBody)
  have huwAdd := isPolyTimeFn_binaryReductionUWAdd htp hed hnBits haP haPm2 haPm3 huM
  have hBranch := (hgMinusDel.listAppend (hvAdd.listAppend huwAdd)).comp isPolyTimeFn_listDedup
  have hite := IsPolyTimeFn.ite isPolyTimeFn_isValidGraph hBranch (IsPolyTimeFn.const [])
  convert hite using 1
  ext x
  simp only [binaryReductionMap, Function.comp_def]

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

theorem binaryReductionMap_encodeGraph (G : GraphInst) :
    binaryReductionMap (encodeGraph G) = encodeBinDict (binaryReductionDict G) := by
  set n := G.numVerts
  set m := G.edges.length
  set P := chooseBinaryParams n m
  set ta := chooseTokenAssignment P n m (chooseBinaryParams_nm_le n m)
  have hr4 : 4 ≤ P.r := P.hr
  have hr_le : P.r ≤ n + m + 4 := chooseBinaryParams_r_le n m
  have hp_lo : 6 * P.r ≤ P.p := P.hp_lo
  have hp_hi : P.p < 12 * P.r := P.hp_hi
  have hnm_pool : n + m ≤ (tokenPool P.r).length := chooseBinaryParams_nm_le n m
  set edgesBits := encodeList (G.edges.map fun e => encodePair (natToBits e.1) (natToBits e.2))
  have hm_le_eb : m ≤ edgesBits.length := by
    have h1 := encodeList_length_ge (G.edges.map fun e => encodePair (natToBits e.1) (natToBits e.2))
    rw [List.length_map] at h1
    exact h1
  have huM_eq : natToUnaryBounded (encodePair edgesBits (listLength edgesBits)) = List.replicate m true := by
    rw [listLength_encodeList, List.length_map, natToUnaryBounded_encodePair, bitsToNat_natToBits,
      min_eq_right hm_le_eb]
  have huNM_eq : List.replicate n true ++ List.replicate m true = List.replicate (n + m) true := by
    rw [← List.replicate_add]
  have huR_eq : natToUnaryBounded (encodePair (List.replicate (n + m) true ++ [true, true, true, true])
      (chooseRBits (List.replicate (n + m) true))) = List.replicate P.r true := by
    rw [chooseRBits_replicate, natToUnaryBounded_encodePair, bitsToNat_natToBits, List.length_append,
      List.length_replicate]
    simp only [List.length_cons, List.length_nil]
    rw [min_eq_right (by omega)]
  have huK_eq : List.replicate P.r true ++ List.replicate P.r true = List.replicate (2 * P.r) true := by
    rw [← List.replicate_add]; congr 1; omega
  have huKm1_eq : (List.replicate (2 * P.r) true).tail = List.replicate (2 * P.r - 1) true := by
    cases h2r : 2 * P.r with
    | zero => omega
    | succ d => simp [List.replicate_succ]
  have huP_eq : natToUnaryBounded (encodePair (unaryMul12 (List.replicate P.r true))
      (choosePBits (List.replicate P.r true))) = List.replicate P.p true := by
    have hcr : (chooseBinaryParams n m).r = P.r := rfl
    have hcp : (chooseBinaryParams n m).p = P.p := rfl
    rw [← hcr, unaryMul12_replicate, choosePBits_replicate, hcp, hcr, natToUnaryBounded_encodePair,
      bitsToNat_natToBits, List.length_replicate, min_eq_right (by omega)]
  set capBits := List.replicate
    ((10000 * (Polynomial.X + 10) * (Polynomial.X + 10) * (Polynomial.X + 10) + 500 : Polynomial ℕ).eval (n + m)) true
  have hcap : 10000 * (n + m + 10) ^ 3 ≤ capBits.length := by
    dsimp [capBits]
    rw [List.length_replicate]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
    nlinarith
  have htp_eq : tokenPoolBits (encodePair capBits (List.replicate P.r true)) =
      encodeList ((tokenPool P.r).map encodeBinWord) := tokenPoolBits_eq n m capBits hcap
  have hallKm1_eq : allWordsKM1 (encodePair capBits (List.replicate (2 * P.r - 1) true)) =
      encodeList (allWordsBitsList (2 * P.r - 1)) := allWordsKM1_eq n m capBits hcap
  have hxEraseA_eq : listMap (fun w => true :: w) (encodeList (allWordsBitsList (2 * P.r - 1))) =
      encodeList (((allWordsBitsList (2 * P.r - 1)).map (fun u => AB.b :: decodeBinWord u)).map encodeBinWord) := by
    rw [listMap_encodeList, List.map_map]
    congr 1
    apply List.map_congr_left
    intro u _
    simp only [Function.comp_def, encodeBinWord, List.map_cons, abToBool]
    congr 1
    exact (encodeBinWord_decodeBinWord u).symm
  have hzW_eq : (pow2Unary (List.replicate (2 * P.r - 1) true)).reverse = encodeBinWord (zWord (2 * P.r)) := by
    rw [pow2Unary_reverse_replicate]
    simp [zWord, encodeBinWord, abToBool]
  have haP_eq : (pow2Unary (List.replicate P.p true)).reverse.tail = encodeBinWord (List.replicate P.p AB.a) := by
    rw [pow2Unary_reverse_replicate]
    simp [encodeBinWord, abToBool]
  have hhW_eq : encodeBinWord (List.replicate P.p AB.a) ++ encodeBinWord (zWord (2 * P.r)) =
      encodeBinWord (hWord P) := by
    simp [hWord, encodeBinWord]
  have haPm2_eq : (encodeBinWord (List.replicate P.p AB.a)).tail.tail =
      encodeBinWord (List.replicate (P.p - 2) AB.a) := by
    have hp3 : 3 ≤ P.p := by omega
    rw [show P.p = 2 + (P.p - 2) by omega]
    simp [encodeBinWord, abToBool, List.replicate_add]
  have haPm3_eq : (encodeBinWord (List.replicate P.p AB.a)).tail.tail.tail =
      encodeBinWord (List.replicate (P.p - 3) AB.a) := by
    have hp3 : 3 ≤ P.p := by omega
    rw [show P.p = 3 + (P.p - 3) by omega]
    simp [encodeBinWord, abToBool, List.replicate_add]
  have haPows_eq : listMapWithEnv (fun q => (pow2Unary (natToUnaryBounded q)).reverse.tail)
      (encodePair (List.replicate P.p true) (natRangeUnary (List.replicate P.p true))) =
      encodeList ((List.range P.p).map (fun j => encodeBinWord (List.replicate j AB.a))) := by
    rw [natRangeUnary_replicate, listMapWithEnv_encodeList, List.map_map]
    congr 1
    apply List.map_congr_left
    intro j hj
    simp only [List.mem_range] at hj
    simp only [Function.comp_def, natToUnaryBounded_encodePair, bitsToNat_natToBits,
      List.length_replicate, min_eq_right (le_of_lt hj), pow2Unary_reverse_replicate]
    simp [encodeBinWord, abToBool]
  set xEraseList := (allWordsBitsList (2 * P.r - 1)).map (fun u => AB.b :: decodeBinWord u)
  set b0XList := xEraseList.flatMap fun x => (List.range P.p).flatMap fun j =>
    [x ++ List.replicate j AB.a, x ++ List.replicate j AB.a ++ zWord (2 * P.r)]
  have hb0X_eq : binaryReductionB0XWords (encodeBinWord (zWord (2 * P.r)))
      (encodeList ((List.range P.p).map (fun j => encodeBinWord (List.replicate j AB.a))))
      (encodeList (xEraseList.map encodeBinWord)) =
      encodeList (b0XList.map encodeBinWord) := by
    unfold binaryReductionB0XWords
    rw [listFlatMapWithEnv_encodeList_eq _ (fun x => (List.range P.p).flatMap fun j =>
        [x ++ encodeBinWord (List.replicate j AB.a),
         x ++ encodeBinWord (List.replicate j AB.a) ++ encodeBinWord (zWord (2 * P.r))])]
    · congr 1
      rw [List.flatMap_map, List.map_flatMap]
      refine List.flatMap_congr fun x _ => ?_
      rw [List.map_flatMap]
      refine List.flatMap_congr fun j _ => ?_
      simp [encodeBinWord, List.append_assoc]
    · intro w _
      simp only [pairFst_encodePair, pairSnd_encodePair]
      rw [listFlatMapWithEnv_encodeList_eq _ (fun aJ => [w ++ aJ, w ++ aJ ++ encodeBinWord (zWord (2 * P.r))])]
      · rw [List.flatMap_map]
      · intro aJ _
        simp only [pairFst_encodePair, pairSnd_encodePair]
        rw [← encodeList_nil]
        simp only [listCons_encodeList]
  set b0List := ([List.replicate P.p AB.a, hWord P] ++ b0XList).filter (fun w => w != zWord (2 * P.r))
  have hb0_eq : listFilterWithEnv (fun q => !(pairSnd q == pairFst q))
      (encodePair (encodeBinWord (zWord (2 * P.r)))
        (listCons (encodeBinWord (List.replicate P.p AB.a))
          (listCons (encodeBinWord (hWord P)) (encodeList (b0XList.map encodeBinWord))))) =
      encodeList (b0List.map encodeBinWord) := by
    have hcons : listCons (encodeBinWord (List.replicate P.p AB.a))
        (listCons (encodeBinWord (hWord P)) (encodeList (b0XList.map encodeBinWord))) =
        encodeList (([List.replicate P.p AB.a, hWord P] ++ b0XList).map encodeBinWord) := by
      simp only [List.cons_append, List.nil_append, List.map_cons, listCons_encodeList]
    rw [hcons, listFilterWithEnv_encodeList, List.filter_map]
    congr 1; congr 1
    dsimp [b0List]
    refine List.filter_congr fun w _ => ?_
    rw [Bool.eq_iff_iff]
    simp only [Function.comp_def, pairFst_encodePair, pairSnd_encodePair, bne_iff_ne, ne_eq,
      Bool.not_eq_true', beq_eq_false_iff_ne]
    exact ⟨fun h heq => h (congrArg encodeBinWord heq), fun h heq => h (encodeBinWord_inj heq)⟩
  set gSetList := b0List.filter (fun w => w != hWord P) ++ b0List.map (hWord P ++ ·)
  have hgSet_eq : listAppend
      (listFilterWithEnv (fun q => !(pairSnd q == pairFst q))
        (encodePair (encodeBinWord (hWord P)) (encodeList (b0List.map encodeBinWord))))
      (listMapWithEnv (fun q => pairFst q ++ pairSnd q)
        (encodePair (encodeBinWord (hWord P)) (encodeList (b0List.map encodeBinWord)))) =
      encodeList (gSetList.map encodeBinWord) := by
    have hg1 : listFilterWithEnv (fun q => !(pairSnd q == pairFst q))
        (encodePair (encodeBinWord (hWord P)) (encodeList (b0List.map encodeBinWord))) =
        encodeList ((b0List.filter (fun w => w != hWord P)).map encodeBinWord) := by
      rw [listFilterWithEnv_encodeList, List.filter_map]
      congr 1; congr 1
      refine List.filter_congr fun w _ => ?_
      rw [Bool.eq_iff_iff]
      simp only [Function.comp_def, pairFst_encodePair, pairSnd_encodePair, bne_iff_ne, ne_eq,
        Bool.not_eq_true', beq_eq_false_iff_ne]
      exact ⟨fun h heq => h (congrArg encodeBinWord heq), fun h heq => h (encodeBinWord_inj heq)⟩
    have hg2 : listMapWithEnv (fun q => pairFst q ++ pairSnd q)
        (encodePair (encodeBinWord (hWord P)) (encodeList (b0List.map encodeBinWord))) =
        encodeList ((b0List.map (hWord P ++ ·)).map encodeBinWord) := by
      rw [listMapWithEnv_encodeList, List.map_map, List.map_map]
      congr 1
      apply List.map_congr_left
      intro w _
      simp [encodeBinWord]
    rw [hg1, hg2, listAppend_encodeList, ← List.map_append]
  set vDelList := (List.range n).flatMap fun v =>
    if hv : v < n then [ta.d ⟨v, hv⟩, hWord P ++ ta.d ⟨v, hv⟩] else []
  have hvDel_eq : listFlatMapWithEnv (fun q =>
        let hw := pairFst (pairFst q)
        let dv := listGetNat (pairSnd (pairFst q)) (pairSnd q)
        listCons dv (listCons (hw ++ dv) []))
      (encodePair (encodePair (encodeBinWord (hWord P)) (encodeList ((tokenPool P.r).map encodeBinWord)))
        (natRangeUnary (List.replicate n true))) =
      encodeList (vDelList.map encodeBinWord) := by
    rw [natRangeUnary_replicate]
    rw [listFlatMapWithEnv_encodeList_eq _ (fun vB =>
        let dv := listGetNat (encodeList ((tokenPool P.r).map encodeBinWord)) vB
        [dv, encodeBinWord (hWord P) ++ dv])]
    · rw [List.flatMap_map, List.map_flatMap]
      dsimp [vDelList]
      congr 1
      refine List.flatMap_congr fun v hv => ?_
      simp only [List.mem_range] at hv
      rw [dite_eq_left hv]
      rw [listGetNat_encodeList _ (by simp [List.length_map]; omega)]
      simp [ta, chooseTokenAssignment, encodeBinWord]
    · intro vB _
      simp only [pairFst_encodePair, pairSnd_encodePair]
      rw [← encodeList_nil]
      simp only [listCons_encodeList]
  set eDelList := (List.range m).flatMap fun i =>
    if hi : i < m then
      let ei := ta.e ⟨i, hi⟩
      [ei, hWord P ++ ei, ei ++ [AB.a], hWord P ++ ei ++ [AB.a], ei ++ [AB.a, AB.a], hWord P ++ ei ++ [AB.a, AB.a]]
    else []
  have heDel_eq : binaryReductionEDel (encodeBinWord (hWord P)) (encodeList ((tokenPool P.r).map encodeBinWord))
      (unaryToNat (List.replicate n true)) (List.replicate m true) =
      encodeList (eDelList.map encodeBinWord) := by
    unfold binaryReductionEDel
    rw [unaryToNat_replicate, natRangeUnary_replicate]
    rw [listFlatMapWithEnv_encodeList_eq _ (fun iB =>
        let ei := listGetNat (encodeList ((tokenPool P.r).map encodeBinWord)) (natAdd (natToBits n) iB)
        [ei, encodeBinWord (hWord P) ++ ei, ei ++ [false], encodeBinWord (hWord P) ++ ei ++ [false],
         ei ++ [false, false], encodeBinWord (hWord P) ++ ei ++ [false, false]])]
    · rw [List.flatMap_map, List.map_flatMap]
      dsimp [eDelList]
      congr 1
      refine List.flatMap_congr fun i hi => ?_
      simp only [List.mem_range] at hi
      rw [dite_eq_left hi]
      simp only [bitsToNat_natToBits]
      rw [listGetNat_encodeList _ (by simp [List.length_map]; omega)]
      simp [ta, chooseTokenAssignment, encodeBinWord, abToBool, List.append_assoc]
    · intro iB _
      simp only [pairFst_encodePair, pairSnd_encodePair]
      rw [← encodeList_nil]
      simp only [listCons_encodeList]
  set delWList := vDelList ++ eDelList
  have hdelW_eq : listAppend (encodeList (vDelList.map encodeBinWord)) (encodeList (eDelList.map encodeBinWord)) =
      encodeList (delWList.map encodeBinWord) := by
    rw [listAppend_encodeList, ← List.map_append]
  set gMinusDelList := gSetList.filter (fun w => !(decide (w ∈ delWList)))
  have hgMinusDel_eq : listFilterWithEnv (fun q => !(listMem (pairSnd q) (pairFst q)))
      (encodePair (encodeList (delWList.map encodeBinWord)) (encodeList (gSetList.map encodeBinWord))) =
      encodeList (gMinusDelList.map encodeBinWord) := by
    rw [listFilterWithEnv_encodeList, List.filter_map]
    congr 1; congr 1
    dsimp [gMinusDelList]
    refine List.filter_congr fun w _ => ?_
    simp only [Function.comp_def, pairFst_encodePair, pairSnd_encodePair, listMem_encodeList,
      List.mem_map]
    congr 1; congr 1
    exact propext ⟨fun ⟨u, hu, heq⟩ => encodeBinWord_inj heq ▸ hu, fun hw => ⟨w, hw, rfl⟩⟩
  set vAddList := (List.range n).flatMap fun v =>
    if hv : v < n then [VWord P (ta.d ⟨v, hv⟩)] else []
  have hvAdd_eq : listMapWithEnv (fun q =>
        let hza := pairFst (pairFst q)
        let dv := listGetNat (pairSnd (pairFst q)) (pairSnd q)
        hza ++ dv)
      (encodePair (encodePair (encodeBinWord (hWord P) ++ encodeBinWord (zWord (2 * P.r)) ++
        encodeBinWord (List.replicate (P.p - 3) AB.a)) (encodeList ((tokenPool P.r).map encodeBinWord)))
        (natRangeUnary (List.replicate n true))) =
      encodeList (vAddList.map encodeBinWord) := by
    rw [natRangeUnary_replicate, listMapWithEnv_encodeList, List.map_map]
    congr 1
    dsimp [vAddList]
    have hgen : ∀ (l : List ℕ), (∀ v ∈ l, v < n) →
        l.map (fun v =>
          (encodeBinWord (hWord P) ++ encodeBinWord (zWord (2 * P.r)) ++
            encodeBinWord (List.replicate (P.p - 3) AB.a)) ++
          listGetNat (encodeList ((tokenPool P.r).map encodeBinWord)) (natToBits v)) =
        (l.flatMap fun v => if hv : v < n then [VWord P (ta.d ⟨v, hv⟩)] else []).map encodeBinWord := by
      intro l hl
      induction l with
      | nil => simp
      | cons v vs ih =>
        have hv : v < n := hl v (by simp)
        rw [List.map_cons, List.flatMap_cons, dite_eq_left hv, List.singleton_append, List.map_cons,
          ih (fun u hu => hl u (by simp [hu]))]
        congr 1
        rw [listGetNat_encodeList _ (by simp [List.length_map]; omega)]
        simp [ta, chooseTokenAssignment, VWord, encodeBinWord, List.append_assoc]
    simpa [Function.comp_def, pairFst_encodePair, pairSnd_encodePair] using
      hgen (List.range n) (fun v hv => List.mem_range.mp hv)
  set uwAddList := (List.range m).flatMap fun i =>
    if hi : i < m then
      let ei := ta.e ⟨i, hi⟩
      [UWord P ei (ta.d (G.srcFn ⟨i, hi⟩)), WWord P ei (ta.d (G.dstFn ⟨i, hi⟩))]
    else []
  have huwAdd_eq : binaryReductionUWAdd (encodeList ((tokenPool P.r).map encodeBinWord)) edgesBits
      (unaryToNat (List.replicate n true)) (encodeBinWord (List.replicate P.p AB.a))
      (encodeBinWord (List.replicate (P.p - 2) AB.a))
      (encodeBinWord (List.replicate (P.p - 3) AB.a)) (List.replicate m true) =
      encodeList (uwAddList.map encodeBinWord) := by
    unfold binaryReductionUWAdd
    rw [unaryToNat_replicate, natRangeUnary_replicate]
    rw [listFlatMapWithEnv_encodeList_eq _ (fun iB =>
        let edge := listGetNat edgesBits iB
        let ei := listGetNat (encodeList ((tokenPool P.r).map encodeBinWord)) (natAdd (natToBits n) iB)
        let du := listGetNat (encodeList ((tokenPool P.r).map encodeBinWord)) (pairFst edge)
        let dv := listGetNat (encodeList ((tokenPool P.r).map encodeBinWord)) (pairSnd edge)
        [encodeBinWord (List.replicate (P.p - 3) AB.a) ++ ei ++ encodeBinWord (List.replicate P.p AB.a) ++ du,
         encodeBinWord (List.replicate (P.p - 2) AB.a) ++ ei ++ encodeBinWord (List.replicate P.p AB.a) ++ dv])]
    · rw [List.flatMap_map, List.map_flatMap]
      dsimp [uwAddList]
      congr 1
      refine List.flatMap_congr fun i hi => ?_
      simp only [List.mem_range] at hi
      rw [dite_eq_left hi]
      have hed_i : listGetNat edgesBits (natToBits i) =
          encodePair (natToBits G.edges[i].1) (natToBits G.edges[i].2) := by
        dsimp [edgesBits]
        rw [listGetNat_encodeList _ (by simp [List.length_map]; exact hi)]
        simp [List.getElem_map]
      have hsrc_lt : G.edges[i].1 < n := (G.edges_wf _ (List.getElem_mem hi)).1
      have hdst_lt : G.edges[i].2 < n := (G.edges_wf _ (List.getElem_mem hi)).2.1
      rw [hed_i]
      simp only [pairFst_encodePair, pairSnd_encodePair, bitsToNat_natToBits]
      rw [listGetNat_encodeList _ (by simp [List.length_map]; omega),
        listGetNat_encodeList _ (by simp [List.length_map]; omega),
        listGetNat_encodeList _ (by simp [List.length_map]; omega)]
      simp [ta, chooseTokenAssignment, UWord, WWord, GraphInst.srcFn, GraphInst.dstFn,
        encodeBinWord, List.append_assoc]
    · intro iB _
      simp only [pairFst_encodePair, pairSnd_encodePair]
      rw [← encodeList_nil]
      simp only [listCons_encodeList]
  have hraw_eq : rawBinDictList G = gMinusDelList ++ (vAddList ++ uwAddList) := rfl
  unfold binaryReductionMap
  rw [ite_eq_left ((isValidGraph_iff _).mpr ⟨G, rfl⟩)]
  simp only [encodeGraph, pairFst_encodePair, pairSnd_encodePair]
  change listDedup (listAppend _ (listAppend _ _)) = _
  rw [huM_eq, huNM_eq, List.length_replicate, huR_eq, huK_eq, huKm1_eq, huP_eq, htp_eq, hallKm1_eq, hxEraseA_eq,
    hzW_eq, haP_eq, hhW_eq, haPm3_eq, haPm2_eq, haPows_eq, hb0X_eq, hb0_eq, hgSet_eq,
    hvDel_eq, heDel_eq, hdelW_eq, hgMinusDel_eq, hvAdd_eq, huwAdd_eq,
    listAppend_encodeList, listAppend_encodeList, ← List.map_append, ← List.map_append,
    ← hraw_eq, listDedup_encodeList_eq]
  dsimp [encodeBinDict, binaryReductionDict]
  rw [List.map_map]
  congr 1
  exact (List.map_id _).symm.trans (List.map_congr_left (f := encodeBinWord ∘ decodeBinWord) (g := id)
    (fun b _ => encodeBinWord_decodeBinWord b)).symm

/-- Polynomial-time Section 4 reduction from `Graph3ColorableLanguage` to `Binary*Cap` `(D_bin(G), L)`. -/
noncomputable def binaryReductionCapMap (x : List Bool) : List Bool :=
  if isValidGraph x then
    let d := binaryReductionMap x
    encodePair d (listMaxBitsLen d)
  else []

theorem isPolyTimeFn_binaryReductionCapMap : IsPolyTimeFn binaryReductionCapMap := by
  have hB := isPolyTimeFn_binaryReductionMap
  have hite := IsPolyTimeFn.ite isPolyTimeFn_isValidGraph (hB.pair hB.listMaxBitsLen) (IsPolyTimeFn.const [])
  convert hite using 1
  ext x
  unfold binaryReductionCapMap
  rfl

theorem binaryReductionCapMap_encodeGraph (G : GraphInst) :
    binaryReductionCapMap (encodeGraph G) =
      encodePair (encodeBinDict (binaryReductionDict G)) (natToBits (maxLen (binaryReductionDict G))) := by
  unfold binaryReductionCapMap
  rw [ite_eq_left ((isValidGraph_iff _).mpr ⟨G, rfl⟩)]
  dsimp only
  rw [binaryReductionMap_encodeGraph, listMaxBitsLen_encodeBinDict]

end BinaryReductionMap

end ComplexityFMCInclusion

