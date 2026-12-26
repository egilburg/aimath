module

public import SyntacticGroupPreimageRanks.DecoderBasics
public import SyntacticGroupPreimageRanks.FreeGroupGraph
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.FinCases

@[expose] public section

namespace SyntacticGroupPreimageRanks

/-! ## Section 4: Simultaneous sharpness family `X_m` (`m ≥ 2`) -/

private lemma zmod_val_one {m : ℕ} (hm : 1 < m) : (1 : ZMod m).val = 1 := by
  have : Fact (1 < m) := ⟨hm⟩
  exact ZMod.val_one m

lemma sharpSwapNat_eq_swap (m : ℕ) [NeZero m] (hm : 2 ≤ m) (i : ZMod m) :
    sharpSwapNat i.val = (Equiv.swap (0 : ZMod m) 1 i).val := by
  have h1val : (1 : ZMod m).val = 1 := zmod_val_one (by omega : 1 < m)
  have h0val : (0 : ZMod m).val = 0 := ZMod.val_zero
  unfold sharpSwapNat
  by_cases hi0 : i.val = 0
  · have hi : i = 0 := (ZMod.val_eq_zero i).mp hi0
    subst hi; simp [h0val, h1val]
  · by_cases hi1 : i.val = 1
    · have hi : i = 1 := by
        rw [← ZMod.natCast_zmod_val i, hi1]; simp
      subst hi; simp [h0val, h1val]
    · have hne0 : i ≠ 0 := fun h => hi0 (by rw [h, h0val])
      have hne1 : i ≠ 1 := fun h => hi1 (by rw [h, h1val])
      simp [hi0, hi1, Equiv.swap_apply_of_ne_of_ne hne0 hne1]

lemma sharpSwapNat_lt {m i : ℕ} (hm : 2 ≤ m) (hi : i < m) : sharpSwapNat i < m := by
  unfold sharpSwapNat; split_ifs <;> omega

lemma sharpSwapNat_inj {m i j : ℕ} (_hm : 2 ≤ m) (_hi : i < m) (_hj : j < m)
    (h : sharpSwapNat i = sharpSwapNat j) : i = j := by
  unfold sharpSwapNat at h
  split_ifs at h <;> omega

lemma sharpBifixCode_card (m : ℕ) (_hm : 2 ≤ m) : (sharpBifixCode m).card = m + 1 := by
  unfold sharpBifixCode
  have hnotmem : List.replicate m (1 : Fin 2) ∉
      (Finset.range m).image (fun i =>
        List.replicate i 1 ++ [0] ++ List.replicate (m - 1 - sharpSwapNat i) 1) := by
    intro h
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
    have h0 : (0 : Fin 2) ∈ List.replicate m (1 : Fin 2) := by
      rw [← hi]; simp
    simp at h0
  rw [Finset.card_insert_of_notMem hnotmem, Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj heq
  have hi' : i < m := Finset.mem_range.mp hi
  have hj' : j < m := Finset.mem_range.mp hj
  have hidx : ∀ k r : ℕ, (List.replicate k (1 : Fin 2) ++ [0] ++ List.replicate r 1)[k]? = some 0 := by
    intro k r; simp
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 := congrArg (fun l => l[i]?) heq
    rw [hidx i _] at h1
    have h2 : (List.replicate j (1 : Fin 2) ++ [0] ++ List.replicate (m - 1 - sharpSwapNat j) 1)[i]? =
        some 1 := by
      rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by simp; omega),
        List.getElem?_replicate]
      simp [hlt]
    rw [h2] at h1; exact nomatch h1
  · have h1 := congrArg (fun l => l[j]?) heq
    rw [hidx j _] at h1
    have h2 : (List.replicate i (1 : Fin 2) ++ [0] ++ List.replicate (m - 1 - sharpSwapNat i) 1)[j]? =
        some 1 := by
      rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by simp; omega),
        List.getElem?_replicate]
      simp [hgt]
    rw [h2] at h1; exact nomatch h1

lemma sharpBifixCode_isBifix (m : ℕ) (hm : 2 ≤ m) :
    IsBifixCode (sharpBifixCode m : Set (List (Fin 2))) := by
  have hcount_pref : ∀ (i j r s : ℕ),
      List.replicate i (1 : Fin 2) ++ [0] ++ List.replicate r 1 <+:
      List.replicate j (1 : Fin 2) ++ [0] ++ List.replicate s 1 → i = j := by
    intro i j r s ⟨t, ht⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 := congrArg (fun l => l[i]?) ht
      have hL : (List.replicate i (1 : Fin 2) ++ [0] ++ List.replicate r 1 ++ t)[i]? = some 0 := by
        rw [List.getElem?_append_left (by simp), List.getElem?_append_left (by simp)]
        simp
      have hR : (List.replicate j (1 : Fin 2) ++ [0] ++ List.replicate s 1)[i]? = some 1 := by
        rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by simp; omega),
          List.getElem?_replicate]
        simp [hlt]
      rw [hL, hR] at h1; exact nomatch h1
    · have h1 := congrArg (fun l => l[j]?) ht
      have hL : (List.replicate i (1 : Fin 2) ++ [0] ++ List.replicate r 1 ++ t)[j]? = some 1 := by
        rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by simp; omega),
          List.getElem?_append_left (by simp; omega), List.getElem?_replicate]
        simp [hgt]
      have hR : (List.replicate j (1 : Fin 2) ++ [0] ++ List.replicate s 1)[j]? = some 0 := by
        rw [List.getElem?_append_left (by simp)]
        simp
      rw [hL, hR] at h1; exact nomatch h1
  have hne : ∀ w ∈ sharpBifixCode m, w ≠ [] := by
    intro w hw
    simp only [sharpBifixCode, Finset.mem_insert, Finset.mem_image, Finset.mem_range] at hw
    rcases hw with rfl | ⟨i, _, rfl⟩
    · intro h; have := congrArg List.length h; simp at this; omega
    · intro h; have := congrArg List.length h; simp at this
  have hpref : IsPrefixCode (sharpBifixCode m : Set (List (Fin 2))) := by
    refine ⟨hne, fun u hu v hv ⟨t, ht⟩ => ?_⟩
    simp only [Finset.mem_coe, sharpBifixCode, Finset.mem_insert, Finset.mem_image,
      Finset.mem_range] at hu hv
    rcases hu with rfl | ⟨i, hi, rfl⟩ <;> rcases hv with rfl | ⟨j, hj, rfl⟩
    · rfl
    · exfalso
      have hlen : m ≤ j := by
        by_contra hlt
        have h1 := congrArg (fun l => l[j]?) ht
        have hL : (List.replicate m (1 : Fin 2) ++ t)[j]? = some 1 := by
          rw [List.getElem?_append_left (by simp; omega), List.getElem?_replicate]
          simp [show j < m by omega]
        have hR : (List.replicate j (1 : Fin 2) ++ [0] ++ List.replicate (m - 1 - sharpSwapNat j) 1)[j]? =
            some 0 := by
          rw [List.getElem?_append_left (by simp)]; simp
        rw [hL, hR] at h1; exact nomatch h1
      omega
    · exfalso
      have h0 : (0 : Fin 2) ∈ List.replicate m (1 : Fin 2) := by
        rw [← ht]; simp
      simp at h0
    · have hij : i = j := hcount_pref i j _ _ ⟨t, ht⟩
      subst hij; rfl
  have hsuf : IsSuffixCode (sharpBifixCode m : Set (List (Fin 2))) := by
    refine ⟨hne, fun u hu v hv hs => ?_⟩
    have hrev : u.reverse <+: v.reverse := by
      obtain ⟨t, ht⟩ := hs
      exact ⟨t.reverse, by rw [← List.reverse_append, ht]⟩
    have hrev_form : ∀ w ∈ sharpBifixCode m,
        w.reverse = List.replicate m 1 ∨
        ∃ i < m, w.reverse = List.replicate (m - 1 - sharpSwapNat i) 1 ++ [0] ++ List.replicate i 1 := by
      intro w hw
      simp only [sharpBifixCode, Finset.mem_insert, Finset.mem_image, Finset.mem_range] at hw
      rcases hw with rfl | ⟨i, hi, rfl⟩
      · left; simp
      · right; exact ⟨i, hi, by simp [List.append_assoc]⟩
    rcases hrev_form u hu with hur | ⟨i, hi, hur⟩ <;> rcases hrev_form v hv with hvr | ⟨j, hj, hvr⟩
    · exact List.reverse_injective (hur.trans hvr.symm)
    · exfalso
      obtain ⟨t, ht⟩ := hrev
      rw [hur, hvr] at ht
      have hlen : m ≤ m - 1 - sharpSwapNat j := by
        by_contra hlt
        have h1 := congrArg (fun l => l[m - 1 - sharpSwapNat j]?) ht
        have hL : (List.replicate m (1 : Fin 2) ++ t)[m - 1 - sharpSwapNat j]? = some 1 := by
          rw [List.getElem?_append_left (by simp; omega), List.getElem?_replicate]
          simp [show m - 1 - sharpSwapNat j < m by omega]
        have hR : (List.replicate (m - 1 - sharpSwapNat j) (1 : Fin 2) ++ [0] ++
            List.replicate j 1)[m - 1 - sharpSwapNat j]? = some 0 := by
          rw [List.getElem?_append_left (by simp)]; simp
        rw [hL, hR] at h1; exact nomatch h1
      omega
    · exfalso
      obtain ⟨t, ht⟩ := hrev
      rw [hur, hvr] at ht
      have h0 : (0 : Fin 2) ∈ List.replicate m (1 : Fin 2) := by rw [← ht]; simp
      simp at h0
    · obtain ⟨t, ht⟩ := hrev
      rw [hur, hvr] at ht
      have hsub := hcount_pref (m - 1 - sharpSwapNat i) (m - 1 - sharpSwapNat j) i j ⟨t, ht⟩
      have hsi : sharpSwapNat i < m := sharpSwapNat_lt hm hi
      have hsj : sharpSwapNat j < m := sharpSwapNat_lt hm hj
      have hij : i = j := sharpSwapNat_inj hm hi hj (by omega)
      subst hij
      exact List.reverse_injective (hur.trans hvr.symm)
  exact ⟨hpref, hsuf⟩

/-! ## Decoder action formulas for `sharpDecoder m` -/

lemma sharpDecoder_b_mark (m : ℕ) [NeZero m] (i : ZMod m) (k : ℕ) :
    evalWord (sharpDecoder m) (Sum.inl i) (List.replicate k 1) =
      some (Sum.inl (i + k)) := by
  induction k generalizing i with
  | zero => simp [evalWord, evalOpt]
  | succ k ih =>
    rw [List.replicate_succ]
    change evalWord (sharpDecoder m) (Sum.inl (i + 1)) (List.replicate k 1) =
      some (Sum.inl (i + (k + 1 : ℕ)))
    rw [ih (i + 1)]; congr 2; push_cast; ring

lemma sharpDecoder_b_tail (m : ℕ) [NeZero m] (j : Fin (m - 1)) (k : ℕ) :
    evalWord (sharpDecoder m) (Sum.inr j) (List.replicate k 1) =
      if h : k ≤ j.val then some (Sum.inr ⟨j.val - k, by omega⟩)
      else some (Sum.inl ((k - j.val - 1 : ℕ) : ZMod m)) := by
  induction k generalizing j with
  | zero => simp [evalWord, evalOpt]
  | succ k ih =>
    rw [List.replicate_succ]
    cases j with
    | mk jv hjl =>
      cases jv with
      | zero =>
        change evalOpt (sharpStep m) (sharpStep m (Sum.inr ⟨0, hjl⟩) 1) (List.replicate k 1) = _
        have hs : sharpStep m (Sum.inr ⟨0, hjl⟩) 1 = some (Sum.inl 0) := rfl
        rw [hs]
        have hrec := sharpDecoder_b_mark m 0 k
        simp only [zero_add] at hrec
        rw [show evalOpt (sharpStep m) (some (Sum.inl 0)) (List.replicate k 1) =
            evalWord (sharpDecoder m) (Sum.inl 0) (List.replicate k 1) from rfl, hrec]
        simp
      | succ r =>
        change evalOpt (sharpStep m) (sharpStep m (Sum.inr ⟨r + 1, hjl⟩) 1) (List.replicate k 1) = _
        have hs : sharpStep m (Sum.inr ⟨r + 1, hjl⟩) 1 = some (Sum.inr ⟨r, by omega⟩) := rfl
        rw [hs]
        have hrec := ih ⟨r, by omega⟩
        rw [show evalOpt (sharpStep m) (some (Sum.inr ⟨r, by omega⟩)) (List.replicate k 1) =
            evalWord (sharpDecoder m) (Sum.inr ⟨r, by omega⟩) (List.replicate k 1) from rfl, hrec]
        split_ifs with h1 h2 h2 <;> try (dsimp at h1 h2; omega)
        · congr 2; exact Fin.ext (by dsimp; omega)
        · congr 2; congr 1; dsimp; omega

lemma sharpDecoder_a_mark (m : ℕ) [NeZero m] (hm : 2 ≤ m) (i : ZMod m) :
    sharpStep m (Sum.inl i) 0 =
      let rem := m - 1 - sharpSwapNat i.val
      if h : rem = 0 then some (Sum.inl 0)
      else some (Sum.inr ⟨rem - 1, by omega⟩) := by
  rfl

private lemma sharpStep_inr_zero (m : ℕ) [NeZero m] (j : Fin (m - 1)) :
    sharpStep m (Sum.inr j) 0 = none := by
  cases j with
  | mk jv hjl => cases jv <;> rfl

lemma sharpDecoder_v_act (m : ℕ) [NeZero m] (hm : 2 ≤ m) (q : ZMod m ⊕ Fin (m - 1)) :
    syntaxMorph (sharpDecoder m) (sharpV m) q =
      match q with
      | Sum.inl i => some (Sum.inl (Equiv.swap (0 : ZMod m) 1 i))
      | Sum.inr _ => none := by
  cases q with
  | inr j =>
    change evalOpt (sharpStep m) (sharpStep m (Sum.inr j) 0) (List.replicate (m - 1) 1) = none
    rw [sharpStep_inr_zero, evalOpt_none]
  | inl i =>
    have hsw : sharpSwapNat i.val = (Equiv.swap (0 : ZMod m) 1 i).val :=
      sharpSwapNat_eq_swap m hm i
    have hslt : sharpSwapNat i.val < m := sharpSwapNat_lt hm (ZMod.val_lt i)
    simp only [sharpV, syntaxMorph, evalWord, sharpDecoder]
    change evalOpt (sharpStep m) (sharpStep m (Sum.inl i) 0) (List.replicate (m - 1) 1) = _
    rw [sharpDecoder_a_mark m hm i]
    dsimp only
    split_ifs with hrem
    · have hsval : (Equiv.swap (0 : ZMod m) 1 i).val = m - 1 := by omega
      have hrec := sharpDecoder_b_mark m 0 (m - 1)
      simp only [zero_add] at hrec
      rw [show evalOpt (sharpStep m) (some (Sum.inl 0)) (List.replicate (m - 1) 1) =
          evalWord (sharpDecoder m) (Sum.inl 0) (List.replicate (m - 1) 1) from rfl, hrec]
      congr 2
      rw [← ZMod.natCast_zmod_val (Equiv.swap (0 : ZMod m) 1 i), hsval]
    · have hrec := sharpDecoder_b_tail m ⟨m - 1 - sharpSwapNat i.val - 1, by omega⟩ (m - 1)
      rw [show evalOpt (sharpStep m) (some (Sum.inr _)) (List.replicate (m - 1) 1) =
          evalWord (sharpDecoder m) (Sum.inr _) (List.replicate (m - 1) 1) from rfl, hrec]
      have hnotle : ¬ (m - 1 ≤ m - 1 - sharpSwapNat i.val - 1) := by omega
      simp only [hnotle, ↓reduceDIte]
      congr 2
      have heq : m - 1 - (m - 1 - sharpSwapNat i.val - 1) - 1 = (Equiv.swap (0 : ZMod m) 1 i).val := by
        omega
      rw [heq, ZMod.natCast_zmod_val]

lemma sharpDecoder_vv_act (m : ℕ) [NeZero m] (hm : 2 ≤ m) (q : ZMod m ⊕ Fin (m - 1)) :
    syntaxMorph (sharpDecoder m) (sharpV m ++ sharpV m) q =
      match q with
      | Sum.inl i => some (Sum.inl i)
      | Sum.inr _ => none := by
  rw [syntaxMorph_append, pMul, sharpDecoder_v_act m hm q]
  cases q with
  | inr _ => rfl
  | inl i =>
    simp [sharpDecoder_v_act m hm]

/-- Exact action of `L = a b^{m - 2} v^2 b v`: deletes mark `1`, fixes every other mark,
and is undefined on all tail states. -/
lemma sharpDecoder_L_act (m : ℕ) [NeZero m] (hm : 2 ≤ m) (q : ZMod m ⊕ Fin (m - 1)) :
    syntaxMorph (sharpDecoder m) (sharpL m) q =
      match q with
      | Sum.inl i => if i = 1 then none else some (Sum.inl i)
      | Sum.inr _ => none := by
  cases q with
  | inr j =>
    change evalOpt (sharpStep m) (sharpStep m (Sum.inr j) 0) _ = none
    rw [sharpStep_inr_zero, evalOpt_none]
  | inl i =>
    have hsplit : sharpL m = ([0] ++ List.replicate (m - 2) 1) ++
        (sharpV m ++ sharpV m) ++ [1] ++ sharpV m := by
      simp [sharpL, List.append_assoc]
    rw [hsplit, syntaxMorph_append, syntaxMorph_append, syntaxMorph_append, pMul, pMul, pMul]
    have hstep1 : syntaxMorph (sharpDecoder m) ([0] ++ List.replicate (m - 2) 1) (Sum.inl i) =
        if i = 1 then some (Sum.inr ⟨0, by omega⟩)
        else some (Sum.inl (Equiv.swap (0 : ZMod m) 1 i - 1)) := by
      simp only [syntaxMorph, evalWord, sharpDecoder]
      change evalOpt (sharpStep m) (sharpStep m (Sum.inl i) 0) (List.replicate (m - 2) 1) = _
      rw [sharpDecoder_a_mark m hm i]
      dsimp only
      have hsw := sharpSwapNat_eq_swap m hm i
      have hslt : sharpSwapNat i.val < m := sharpSwapNat_lt hm (ZMod.val_lt i)
      by_cases hi1 : i = 1
      · subst hi1
        have h1val : (1 : ZMod m).val = 1 := zmod_val_one (by omega : 1 < m)
        have hsw1 : sharpSwapNat (1 : ZMod m).val = 0 := by
          rw [h1val]; rfl
        have hne0 : m - 1 - sharpSwapNat (1 : ZMod m).val ≠ 0 := by omega
        simp only [hne0, ↓reduceDIte, ↓reduceIte]
        rw [show evalOpt (sharpStep m) (some (Sum.inr _)) (List.replicate (m - 2) 1) =
            evalWord (sharpDecoder m) (Sum.inr _) (List.replicate (m - 2) 1) from rfl,
          sharpDecoder_b_tail]
        have hle : m - 2 ≤ m - 1 - sharpSwapNat (1 : ZMod m).val - 1 := by omega
        simp only [hle, ↓reduceDIte]
        congr 2; exact Fin.ext (by dsimp; omega)
      · have hsw_pos : 1 ≤ sharpSwapNat i.val := by
          rw [hsw]
          by_contra h0
          have hz : Equiv.swap (0 : ZMod m) 1 i = 0 := (ZMod.val_eq_zero _).mp (by omega)
          have : i = 1 := by
            have := congrArg (Equiv.swap (0 : ZMod m) 1) hz
            simpa using this
          exact hi1 this
        simp only [hi1, ↓reduceIte]
        split_ifs with hrem
        · rw [show evalOpt (sharpStep m) (some (Sum.inl 0)) (List.replicate (m - 2) 1) =
              evalWord (sharpDecoder m) (Sum.inl 0) (List.replicate (m - 2) 1) from rfl,
            sharpDecoder_b_mark]
          congr 2
          have hsval : (Equiv.swap (0 : ZMod m) 1 i).val = m - 1 := by omega
          rw [← ZMod.natCast_zmod_val (Equiv.swap (0 : ZMod m) 1 i), hsval]
          have : ((m - 1 : ℕ) : ZMod m) = -1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ m), ZMod.natCast_self]; simp
          rw [this, zero_add, Nat.cast_sub (by omega : 2 ≤ m), ZMod.natCast_self]
          ring
        · rw [show evalOpt (sharpStep m) (some (Sum.inr _)) (List.replicate (m - 2) 1) =
              evalWord (sharpDecoder m) (Sum.inr _) (List.replicate (m - 2) 1) from rfl,
            sharpDecoder_b_tail]
          have hnotle : ¬ (m - 2 ≤ m - 1 - sharpSwapNat i.val - 1) := by omega
          simp only [hnotle, ↓reduceDIte]
          congr 2
          have heq : m - 2 - (m - 1 - sharpSwapNat i.val - 1) - 1 =
              (Equiv.swap (0 : ZMod m) 1 i).val - 1 := by omega
          have hpos_sw : 1 ≤ (Equiv.swap (0 : ZMod m) 1 i).val := by omega
          rw [heq, Nat.cast_sub hpos_sw, ZMod.natCast_zmod_val]
          simp
    rw [hstep1]
    by_cases hi1 : i = 1
    · simp [hi1, sharpDecoder_vv_act m hm]
    · simp only [hi1, ↓reduceIte, Option.bind_some, sharpDecoder_vv_act m hm]
      change (sharpStep m (Sum.inl (Equiv.swap (0 : ZMod m) 1 i - 1)) 1).bind
        (syntaxMorph (sharpDecoder m) (sharpV m)) = some (Sum.inl i)
      simp [sharpStep, sharpDecoder_v_act m hm]

/-! ## Trim minimality of `sharpDecoder m` -/

lemma sharpDecoder_isTrimMinimal (m : ℕ) [NeZero m] (hm : 2 ≤ m) :
    IsTrimMinimalFor (sharpDecoder m) (sharpBifixCode m : Set (List (Fin 2))) := by
  have hacc : ∀ q : ZMod m ⊕ Fin (m - 1),
      ∃ u : List (Fin 2), evalWord (sharpDecoder m) (Sum.inl 0) u = some q := by
    rintro (i | j)
    · exact ⟨List.replicate i.val 1, by simpa [ZMod.natCast_zmod_val] using sharpDecoder_b_mark m 0 i.val⟩
    · -- Reach tail `inr j` (remaining length `j.val + 1 ∈ {1..m-1}`) from `inl i₀` via `a`
      -- where `m - 1 - sharpSwapNat i₀ = j.val + 1`, i.e., `sharpSwapNat i₀ = m - 2 - j.val`.
      let target := m - 2 - j.val
      let i₀ : ZMod m := Equiv.swap (0 : ZMod m) 1 (target : ZMod m)
      refine ⟨List.replicate i₀.val 1 ++ [0], ?_⟩
      rw [evalWord_append, sharpDecoder_b_mark, Option.bind_some]
      simp only [zero_add, ZMod.natCast_zmod_val]
      change sharpStep m (Sum.inl i₀) 0 = some (Sum.inr j)
      rw [sharpDecoder_a_mark m hm i₀]
      have hsw : sharpSwapNat i₀.val = target := by
        rw [sharpSwapNat_eq_swap m hm i₀]
        simp [i₀, ZMod.val_natCast_of_lt (by omega : target < m)]
      have hne0 : m - 1 - sharpSwapNat i₀.val ≠ 0 := by omega
      simp only [hne0, ↓reduceDIte]
      congr 2; exact Fin.ext (by dsimp; omega)
  have hcoacc : ∀ q : ZMod m ⊕ Fin (m - 1),
      ∃ v : List (Fin 2), acceptsFrom (sharpDecoder m) q v := by
    rintro (i | j)
    · refine ⟨List.replicate (m - i.val) 1, Sum.inl 0, ?_, rfl⟩
      rw [sharpDecoder_b_mark]
      congr 2
      have hi : i.val < m := ZMod.val_lt i
      rw [Nat.cast_sub hi.le, ZMod.natCast_zmod_val, ZMod.natCast_self]; ring
    · refine ⟨List.replicate (j.val + 1) 1, Sum.inl 0, ?_, rfl⟩
      rw [sharpDecoder_b_tail]
      have hnotle : ¬ (j.val + 1 ≤ j.val) := by omega
      simp [hnotle]
  have hcode_ret : ∀ x ∈ sharpBifixCode m, evalWord (sharpDecoder m) (Sum.inl 0) x = some (Sum.inl 0) := by
    intro x hx
    simp only [sharpBifixCode, Finset.mem_insert, Finset.mem_image, Finset.mem_range] at hx
    rcases hx with rfl | ⟨i, hi, rfl⟩
    · rw [sharpDecoder_b_mark]; simp
    · rw [evalWord_append, evalWord_append, sharpDecoder_b_mark, Option.bind_some]
      simp only [zero_add]
      have hival : ((i : ZMod m)).val = i := ZMod.val_natCast_of_lt hi
      change (sharpStep m (Sum.inl (i : ZMod m)) 0).bind
        (fun r => evalWord (sharpDecoder m) r (List.replicate (m - 1 - sharpSwapNat i) 1)) =
        some (Sum.inl 0)
      rw [sharpDecoder_a_mark m hm (i : ZMod m)]
      dsimp only
      have hsw_eq : sharpSwapNat ((i : ZMod m)).val = sharpSwapNat i := congrArg sharpSwapNat hival
      by_cases hrem : m - 1 - sharpSwapNat i = 0
      · have hrem' : m - 1 - sharpSwapNat ((i : ZMod m)).val = 0 := by rwa [hsw_eq]
        simp only [hrem', ↓reduceDIte, hrem, Option.bind_some, List.replicate_zero, evalWord, evalOpt]
      · have hrem' : m - 1 - sharpSwapNat ((i : ZMod m)).val ≠ 0 := by rwa [hsw_eq]
        simp only [hrem', ↓reduceDIte, Option.bind_some, sharpDecoder_b_tail]
        have hnotle : ¬ (m - 1 - sharpSwapNat i ≤ m - 1 - sharpSwapNat ((i : ZMod m)).val - 1) := by
          rw [hsw_eq]; omega
        simp only [hnotle, ↓reduceDIte]
        congr 2
        have : m - 1 - sharpSwapNat i - (m - 1 - sharpSwapNat ((i : ZMod m)).val - 1) - 1 = 0 := by
          rw [hsw_eq]; omega
        rw [this]; exact Nat.cast_zero
  have hfirst_return : ∀ (w : List (Fin 2)), w ≠ [] →
      evalWord (sharpDecoder m) (Sum.inl 0) w = some (Sum.inl 0) →
      (∀ u v, u ≠ [] → v ≠ [] → u ++ v = w → evalWord (sharpDecoder m) (Sum.inl 0) u ≠ some (Sum.inl 0)) →
      w ∈ sharpBifixCode m := by
    intro w hwne hret hfirst
    have hafter_a : ∀ (j : Fin (m - 1)) (r : List (Fin 2)),
        evalWord (sharpDecoder m) (Sum.inr j) r = some (Sum.inl 0) →
        (∀ u v, u ≠ [] → v ≠ [] → u ++ v = r → evalWord (sharpDecoder m) (Sum.inr j) u ≠ some (Sum.inl 0)) →
        r = List.replicate (j.val + 1) 1 := by
      intro j r
      induction r generalizing j with
      | nil => intro hev _; simp [evalWord, evalOpt] at hev
      | cons a as ih =>
        intro hev hf
        fin_cases a <;> dsimp only at hev hf ⊢
        · change evalOpt (sharpStep m) (sharpStep m (Sum.inr j) 0) as = some (Sum.inl 0) at hev
          rw [sharpStep_inr_zero, evalOpt_none] at hev
          exact nomatch hev
        · cases j with
          | mk jv hjl =>
            cases jv with
            | zero =>
              have hs : sharpStep m (Sum.inr ⟨0, hjl⟩) 1 = some (Sum.inl 0) := rfl
              cases as with
              | nil => rfl
              | cons b bs =>
                exact (hf [1] (b :: bs) (by simp) (by simp) rfl (by
                  change sharpStep m (Sum.inr ⟨0, hjl⟩) 1 = some (Sum.inl 0); exact hs)).elim
            | succ r' =>
              have hs : sharpStep m (Sum.inr ⟨r' + 1, hjl⟩) 1 = some (Sum.inr ⟨r', by omega⟩) := rfl
              have hnext : evalWord (sharpDecoder m) (Sum.inr ⟨r', by omega⟩) as = some (Sum.inl 0) := by
                change evalOpt (sharpStep m) (sharpStep m (Sum.inr ⟨r' + 1, hjl⟩) 1) as = some (Sum.inl 0) at hev
                rwa [hs] at hev
              have hf' : ∀ u v, u ≠ [] → v ≠ [] → u ++ v = as →
                  evalWord (sharpDecoder m) (Sum.inr ⟨r', by omega⟩) u ≠ some (Sum.inl 0) :=
                fun u v hu hv huv he =>
                  hf (1 :: u) v (by simp) hv (by simp [huv]) (by
                    change evalOpt (sharpStep m) (sharpStep m (Sum.inr ⟨r' + 1, hjl⟩) 1) u = some (Sum.inl 0)
                    rw [hs]; exact he)
              rw [ih ⟨r', by omega⟩ hnext hf']
              change (1 : Fin 2) :: List.replicate (r' + 1) 1 = List.replicate (r' + 2) 1
              rw [← List.replicate_succ]
    have hfrom_mark : ∀ (r : List (Fin 2)) (i : ZMod m),
        r ≠ [] →
        evalWord (sharpDecoder m) (Sum.inl i) r = some (Sum.inl 0) →
        (∀ u v, u ≠ [] → v ≠ [] → u ++ v = r → evalWord (sharpDecoder m) (Sum.inl i) u ≠ some (Sum.inl 0)) →
        r = List.replicate (m - i.val) 1 ∨
        ∃ k : ℕ, i.val + k < m ∧
          r = List.replicate k 1 ++ [0] ++ List.replicate (m - 1 - sharpSwapNat (i.val + k)) 1 := by
      intro r
      induction r with
      | nil => intro i hr; exact (hr rfl).elim
      | cons a as ih =>
        intro i _ hev hf
        fin_cases a <;> dsimp only at hev hf ⊢
        · right
          refine ⟨0, ZMod.val_lt i, ?_⟩
          simp only [add_zero, List.replicate_zero, List.nil_append, List.singleton_append]
          change evalOpt (sharpStep m) (sharpStep m (Sum.inl i) 0) as = some (Sum.inl 0) at hev
          rw [sharpDecoder_a_mark m hm i] at hev
          dsimp only at hev
          split_ifs at hev with hrem
          · cases as with
            | nil => simp [hrem]
            | cons b bs =>
              have hs0 : sharpStep m (Sum.inl i) 0 = some (Sum.inl 0) := by
                rw [sharpDecoder_a_mark m hm i]; simp [hrem]
              exact (hf [0] (b :: bs) (by simp) (by simp) rfl (by
                change sharpStep m (Sum.inl i) 0 = some (Sum.inl 0); exact hs0)).elim
          · have hf' : ∀ u v, u ≠ [] → v ≠ [] → u ++ v = as →
                evalWord (sharpDecoder m) (Sum.inr ⟨m - 1 - sharpSwapNat i.val - 1, by omega⟩) u ≠
                  some (Sum.inl 0) := fun u v hu hv huv he =>
              hf (0 :: u) v (by simp) hv (by simp [huv]) (by
                change evalOpt (sharpStep m) (sharpStep m (Sum.inl i) 0) u = some (Sum.inl 0)
                rw [sharpDecoder_a_mark m hm i]; simp [hrem]; exact he)
            have has := hafter_a ⟨m - 1 - sharpSwapNat i.val - 1, by omega⟩ as hev hf'
            rw [has]; congr 2; dsimp; omega
        · have hs1 : sharpStep m (Sum.inl i) 1 = some (Sum.inl (i + 1)) := rfl
          by_cases hlast : i.val = m - 1
          · have hi1 : i + 1 = 0 := by
              rw [← ZMod.natCast_zmod_val i, hlast, ← Nat.cast_add_one,
                Nat.sub_add_cancel (by omega : 1 ≤ m), ZMod.natCast_self]
            cases as with
            | nil => left; simp [show m - i.val = 1 by omega]
            | cons b bs =>
              exact (hf [1] (b :: bs) (by simp) (by simp) rfl (by
                change sharpStep m (Sum.inl i) 1 = some (Sum.inl 0); rw [hs1, hi1])).elim
          · have hi1val : (i + 1).val = i.val + 1 := by
              have hlt : i.val + 1 < m := by have := ZMod.val_lt i; omega
              have := congrArg ZMod.val (show i + 1 = ((i.val + 1 : ℕ) : ZMod m) by
                rw [Nat.cast_add_one, ZMod.natCast_zmod_val])
              rwa [ZMod.val_natCast_of_lt hlt] at this
            have hnext : evalWord (sharpDecoder m) (Sum.inl (i + 1)) as = some (Sum.inl 0) := hev
            have has_ne : as ≠ [] := by
              intro hnil; subst hnil
              have h0 : i + 1 = 0 := Sum.inl.inj (Option.some.inj hnext)
              have hlt_i := ZMod.val_lt i
              have : (i + 1).val = 0 := by rw [h0, ZMod.val_zero]
              omega
            have hf' : ∀ u v, u ≠ [] → v ≠ [] → u ++ v = as →
                evalWord (sharpDecoder m) (Sum.inl (i + 1)) u ≠ some (Sum.inl 0) :=
              fun u v hu hv huv he =>
                hf (1 :: u) v (by simp) hv (by simp [huv]) (by
                  change evalOpt (sharpStep m) (sharpStep m (Sum.inl i) 1) u = some (Sum.inl 0)
                  rw [hs1]; exact he)
            rcases ih (i + 1) has_ne hnext hf' with h1 | ⟨k, hk, h2⟩
            · left
              rw [h1]
              change (1 : Fin 2) :: List.replicate (m - (i + 1).val) 1 = List.replicate (m - i.val) 1
              rw [← List.replicate_succ]; congr 1
              have hlt_i := ZMod.val_lt i; omega
            · right
              refine ⟨k + 1, by omega, ?_⟩
              rw [h2, show i.val + (k + 1) = (i + 1).val + k by omega]
              simp [List.replicate_succ, List.append_assoc]
    rcases hfrom_mark w 0 hwne hret hfirst with h1 | ⟨k, hk, h2⟩
    · simp only [ZMod.val_zero, Nat.sub_zero] at h1
      rw [h1]; exact Finset.mem_insert_self _ _
    · simp only [ZMod.val_zero, zero_add] at hk h2
      rw [h2]
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, rfl⟩)
  have hrec : ∀ w : List (Fin 2),
      acceptsFrom (sharpDecoder m) (Sum.inl 0) w ↔ w ∈ starSet (sharpBifixCode m : Set (List (Fin 2))) := by
    intro w
    constructor
    · rintro ⟨qf, hqf, haccf⟩
      change qf = Sum.inl 0 at haccf; subst haccf
      induction hn : w.length using Nat.strongRecOn generalizing w with
      | _ n ih =>
        by_cases hw : w = []
        · subst hw; exact nil_mem_starSet _
        · have hex : ∃ k : ℕ, 0 < k ∧ k ≤ w.length ∧
              evalWord (sharpDecoder m) (Sum.inl 0) (w.take k) = some (Sum.inl 0) :=
            ⟨w.length, List.length_pos_of_ne_nil hw, le_rfl, by simpa using hqf⟩
          let k := Nat.find hex
          have hk := Nat.find_spec hex
          have hkmin := fun (j : ℕ) (hj : j < k) => Nat.find_min hex hj
          have hp_mem : w.take k ∈ sharpBifixCode m := by
            refine hfirst_return (w.take k) ?_ hk.2.2 ?_
            · intro hnil
              have := congrArg List.length hnil
              rw [List.length_take, Nat.min_eq_left hk.2.1] at this
              simp only [List.length_nil] at this; omega
            · intro u v hu hv huv hev
              have hlen : u.length < k := by
                have := congrArg List.length huv
                rw [List.length_append, List.length_take, Nat.min_eq_left hk.2.1] at this
                have := List.length_pos_of_ne_nil hv; omega
              have htake : w.take u.length = u := by
                have h1 : (w.take k).take u.length = u := by rw [← huv, List.take_left]
                rwa [List.take_take, Nat.min_eq_left hlen.le] at h1
              exact hkmin u.length hlen ⟨List.length_pos_of_ne_nil hu, by omega, by rw [htake]; exact hev⟩
          have hdrop_ret : evalWord (sharpDecoder m) (Sum.inl 0) (w.drop k) = some (Sum.inl 0) := by
            rw [← List.take_append_drop k w, evalWord_append, hk.2.2, Option.bind_some] at hqf
            exact hqf
          have hdrop_star := ih (w.drop k).length (by rw [List.length_drop]; omega) (w.drop k) hdrop_ret rfl
          rw [← List.take_append_drop k w]
          exact append_mem_starSet (mem_starSet_of_mem hp_mem) hdrop_star
    · rintro ⟨l, hl, rfl⟩
      refine ⟨Sum.inl 0, ?_, rfl⟩
      induction l with
      | nil => rfl
      | cons x xs ih =>
        rw [List.flatten_cons, evalWord_append, hcode_ret x (hl x (List.mem_cons_self ..)),
          Option.bind_some]
        exact ih (fun u hu => hl u (List.mem_cons_of_mem x hu))
  have hmin : ∀ p q : ZMod m ⊕ Fin (m - 1),
      (∀ v : List (Fin 2), acceptsFrom (sharpDecoder m) p v ↔ acceptsFrom (sharpDecoder m) q v) →
      p = q := by
    intro p q h
    cases p with
    | inl i =>
      cases q with
      | inr j =>
        have ha_acc : ∃ v, acceptsFrom (sharpDecoder m) (Sum.inl i) (0 :: v) := by
          obtain ⟨r, hr⟩ : ∃ r, sharpStep m (Sum.inl i) 0 = some r := by
            rw [sharpDecoder_a_mark m hm i]; dsimp; split_ifs <;> exact ⟨_, rfl⟩
          obtain ⟨v, qf, hqf, haccf⟩ := hcoacc r
          exact ⟨v, qf, by change evalOpt (sharpStep m) (sharpStep m (Sum.inl i) 0) v = some qf; rw [hr]; exact hqf, haccf⟩
        obtain ⟨v, hv⟩ := ha_acc
        obtain ⟨qf, hqf, _⟩ := (h (0 :: v)).mp hv
        change evalOpt (sharpStep m) (sharpStep m (Sum.inr j) 0) v = some qf at hqf
        rw [sharpStep_inr_zero, evalOpt_none] at hqf
        exact nomatch hqf
      | inl i' =>
        have hv := h (List.replicate (m - i.val) 1)
        have hi_acc : acceptsFrom (sharpDecoder m) (Sum.inl i) (List.replicate (m - i.val) 1) :=
          ⟨Sum.inl 0, by
            rw [sharpDecoder_b_mark]; congr 2
            rw [Nat.cast_sub (ZMod.val_lt i).le, ZMod.natCast_zmod_val, ZMod.natCast_self]; simp, rfl⟩
        obtain ⟨qf, hqf, haccf⟩ := hv.mp hi_acc
        change qf = Sum.inl 0 at haccf; subst haccf
        rw [sharpDecoder_b_mark] at hqf
        have heq : i' + ((m - i.val : ℕ) : ZMod m) = 0 := Sum.inl.inj (Option.some.inj hqf)
        rw [Nat.cast_sub (ZMod.val_lt i).le, ZMod.natCast_zmod_val, ZMod.natCast_self] at heq
        congr 1
        have := congrArg (· + i) heq
        simpa [add_assoc] using this.symm
    | inr j =>
      cases q with
      | inl i =>
        have ha_acc : ∃ v, acceptsFrom (sharpDecoder m) (Sum.inl i) (0 :: v) := by
          obtain ⟨r, hr⟩ : ∃ r, sharpStep m (Sum.inl i) 0 = some r := by
            rw [sharpDecoder_a_mark m hm i]; dsimp; split_ifs <;> exact ⟨_, rfl⟩
          obtain ⟨v, qf, hqf, haccf⟩ := hcoacc r
          exact ⟨v, qf, by change evalOpt (sharpStep m) (sharpStep m (Sum.inl i) 0) v = some qf; rw [hr]; exact hqf, haccf⟩
        obtain ⟨v, hv⟩ := ha_acc
        obtain ⟨qf, hqf, _⟩ := (h (0 :: v)).mpr hv
        change evalOpt (sharpStep m) (sharpStep m (Sum.inr j) 0) v = some qf at hqf
        rw [sharpStep_inr_zero, evalOpt_none] at hqf
        exact nomatch hqf
      | inr j' =>
        have hv := h (List.replicate (j.val + 1) 1)
        have hj_acc : acceptsFrom (sharpDecoder m) (Sum.inr j) (List.replicate (j.val + 1) 1) :=
          ⟨Sum.inl 0, by rw [sharpDecoder_b_tail]; simp, rfl⟩
        obtain ⟨qf, hqf, haccf⟩ := hv.mp hj_acc
        change qf = Sum.inl 0 at haccf; subst haccf
        rw [sharpDecoder_b_tail] at hqf
        congr 1; apply Fin.ext
        split_ifs at hqf with hle
        · exact nomatch hqf
        · have heq : ((j.val + 1 - j'.val - 1 : ℕ) : ZMod m) = 0 := Sum.inl.inj (Option.some.inj hqf)
          have hsub : j.val + 1 - j'.val - 1 = j.val - j'.val := by omega
          rw [hsub] at heq
          have hval : (j.val - j'.val : ℕ) = 0 := by
            have hlt : j.val - j'.val < m := by omega
            have := congrArg ZMod.val heq
            rwa [ZMod.val_natCast_of_lt hlt, ZMod.val_zero] at this
          have hv2 := h (List.replicate (j'.val + 1) 1)
          have hj'_acc : acceptsFrom (sharpDecoder m) (Sum.inr j') (List.replicate (j'.val + 1) 1) :=
            ⟨Sum.inl 0, by rw [sharpDecoder_b_tail]; simp, rfl⟩
          obtain ⟨qf', hqf', haccf'⟩ := hv2.mpr hj'_acc
          change qf' = Sum.inl 0 at haccf'; subst haccf'
          rw [sharpDecoder_b_tail] at hqf'
          split_ifs at hqf' with hle'
          · exact nomatch hqf'
          · have heq' : ((j'.val + 1 - j.val - 1 : ℕ) : ZMod m) = 0 := Sum.inl.inj (Option.some.inj hqf')
            have hsub' : j'.val + 1 - j.val - 1 = j'.val - j.val := by omega
            rw [hsub'] at heq'
            have hval' : (j'.val - j.val : ℕ) = 0 := by
              have hlt' : j'.val - j.val < m := by omega
              have := congrArg ZMod.val heq'
              rwa [ZMod.val_natCast_of_lt hlt', ZMod.val_zero] at this
            omega
  exact ⟨hacc, hcoacc, hrec, hmin⟩

/-! ## Projection `sharpProj` and surjectivity of `sharpPsi` -/

/-- Projection `q_i ↦ i`, tail of remaining length `j + 1 ↦ -(j + 1) mod m`. -/
def sharpProj (m : ℕ) : ZMod m ⊕ Fin (m - 1) → ZMod m
  | Sum.inl i => i
  | Sum.inr j => -((j.val + 1 : ℕ) : ZMod m)

lemma sharpProj_step (m : ℕ) [NeZero m] (hm : 2 ≤ m)
    (q q' : ZMod m ⊕ Fin (m - 1)) (a : Fin 2)
    (hstep : sharpStep m q a = some q') :
    sharpProj m q' = (sharpPsi m (FreeGroup.of a)).unop (sharpProj m q) := by
  cases q with
  | inl i =>
    fin_cases a
    · change sharpStep m (Sum.inl i) 0 = some q' at hstep
      rw [sharpDecoder_a_mark m hm i] at hstep
      dsimp only at hstep
      have hsw := sharpSwapNat_eq_swap m hm i
      have hslt : sharpSwapNat i.val < m := sharpSwapNat_lt hm (ZMod.val_lt i)
      split_ifs at hstep with hrem
      · have hq' := Option.some.inj hstep; subst hq'
        simp only [sharpProj, sharpPsi, FreeGroup.lift_apply_of, MulOpposite.unop_op,
          Equiv.Perm.mul_apply, Equiv.coe_addRight]
        have hsval : (Equiv.swap (0 : ZMod m) 1 i).val = m - 1 := by omega
        rw [← ZMod.natCast_zmod_val (Equiv.swap (0 : ZMod m) 1 i), hsval,
          Nat.cast_sub (by omega : 1 ≤ m), ZMod.natCast_self]; ring
      · have hq' := Option.some.inj hstep; subst hq'
        simp only [sharpProj, sharpPsi, FreeGroup.lift_apply_of, MulOpposite.unop_op,
          Equiv.Perm.mul_apply, Equiv.coe_addRight]
        have hval : (m - 1 - sharpSwapNat i.val - 1) + 1 = m - 1 - sharpSwapNat i.val := by omega
        rw [hval, Nat.cast_sub (by omega : sharpSwapNat i.val ≤ m - 1),
          Nat.cast_sub (by omega : 1 ≤ m), ZMod.natCast_self, hsw, ZMod.natCast_zmod_val]
        ring
    · change sharpStep m (Sum.inl i) 1 = some q' at hstep
      have hq' := Option.some.inj hstep; subst hq'
      simp [sharpProj, sharpPsi]
  | inr j =>
    fin_cases a
    · rw [show sharpStep m (Sum.inr j) (⟨0, by decide⟩ : Fin 2) = none from sharpStep_inr_zero m j] at hstep
      exact nomatch hstep
    · cases j with
      | mk jv hjl =>
        cases jv with
        | zero =>
          change sharpStep m (Sum.inr ⟨0, hjl⟩) 1 = some q' at hstep
          have hq' := Option.some.inj hstep; subst hq'
          simp [sharpProj, sharpPsi]
        | succ r =>
          change sharpStep m (Sum.inr ⟨r + 1, hjl⟩) 1 = some q' at hstep
          have hq' := Option.some.inj hstep; subst hq'
          simp [sharpProj, sharpPsi, Nat.cast_add]

lemma sharpProj_word (m : ℕ) [NeZero m] (hm : 2 ≤ m)
    (q q' : ZMod m ⊕ Fin (m - 1)) (w : List (Fin 2))
    (hw : evalWord (sharpDecoder m) q w = some q') :
    sharpProj m q' = (sharpPsi m (wordToFree w)).unop (sharpProj m q) := by
  induction w generalizing q with
  | nil =>
    simp [evalWord, evalOpt] at hw; subst hw; simp [wordToFree]
  | cons a ws ih =>
    change evalOpt (sharpStep m) (sharpStep m q a) ws = some q' at hw
    cases hs : sharpStep m q a with
    | none => rw [hs, evalOpt_none] at hw; exact nomatch hw
    | some r =>
      rw [hs] at hw
      have h1 := sharpProj_step m hm q r a hs
      have h2 := ih r hw
      rw [wordToFree_cons, map_mul, MulOpposite.unop_mul, Equiv.Perm.mul_apply, ← h1, h2]

/-- `sharpPsi m` is surjective onto `(Equiv.Perm (ZMod m))ᵐᵒᵖ` for every `m ≥ 2`. -/
lemma sharpPsi_surjective (m : ℕ) [NeZero m] (hm : 2 ≤ m) :
    Function.Surjective (sharpPsi m) := by
  let ρ : Equiv.Perm (ZMod m) := Equiv.addRight (1 : ZMod m)
  let σ : Equiv.Perm (ZMod m) := Equiv.swap (0 : ZMod m) 1
  have hρ : MulOpposite.op ρ ∈ (sharpPsi m).range :=
    ⟨FreeGroup.of 1, by simp [sharpPsi, ρ]⟩
  have hσ : MulOpposite.op σ ∈ (sharpPsi m).range := by
    refine ⟨wordToFree (sharpV m), ?_⟩
    simp [sharpV, wordToFree, sharpPsi, σ]
    rw [← MulOpposite.op_pow, ← MulOpposite.op_mul]
    apply congrArg MulOpposite.op
    ext x
    have hpow : ∀ (k : ℕ) (y : ZMod m), (ρ ^ k) y = y + (k : ZMod m) := fun k y => by
      induction k generalizing y with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, Equiv.Perm.mul_apply, ih]
        change y + 1 + (k : ZMod m) = y + ((k + 1 : ℕ) : ZMod m)
        push_cast; ring
    have hval := hpow (m - 1) (σ x + 1)
    change (ρ ^ (m - 1)) (σ x + 1) = σ x
    rw [hval, Nat.cast_sub (by omega : 1 ≤ m), ZMod.natCast_self]; ring
  -- `ρ` and `σ` generate all of `Equiv.Perm (ZMod m)` (via adjacent transpositions)
  have hgen_perm : ∀ g : Equiv.Perm (ZMod m), MulOpposite.op g ∈ (sharpPsi m).range := by
    have hρk : ∀ k : ℕ, MulOpposite.op (ρ ^ k) ∈ (sharpPsi m).range := fun k => by
      simpa [MulOpposite.op_pow] using (sharpPsi m).range.pow_mem hρ k
    have hpow_apply : ∀ (k : ℕ) (x : ZMod m), (ρ ^ k) x = x + k := fun k x => by
      induction k generalizing x with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, Equiv.Perm.mul_apply, ih]
        change x + 1 + (k : ZMod m) = x + ((k + 1 : ℕ) : ZMod m)
        push_cast; ring
    have hpow_inv_apply : ∀ (k : ℕ) (x : ZMod m), (ρ ^ k)⁻¹ x = x - k := fun k x => by
      apply (ρ ^ k).injective
      rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply, hpow_apply]; ring
    have hadj : ∀ k : ℕ, MulOpposite.op (Equiv.swap (k : ZMod m) (k + 1 : ZMod m)) ∈
        (sharpPsi m).range := fun k => by
      have heq : Equiv.swap (k : ZMod m) (k + 1 : ZMod m) = ρ ^ k * σ * (ρ ^ k)⁻¹ := by
        ext x
        simp only [Equiv.Perm.mul_apply, hpow_apply, hpow_inv_apply, σ]
        by_cases h1 : x = k
        · subst h1; simp [add_comm]
        · by_cases h2 : x = k + 1
          · subst h2; simp
          · have h1' : x - k ≠ 0 := sub_ne_zero.mpr h1
            have h2' : x - k ≠ 1 := fun h => h2 (by
              have h' : x = 1 + (k : ZMod m) := by
                have := congrArg (· + (k : ZMod m)) h
                simpa [sub_eq_add_neg, add_assoc] using this
              rw [h', add_comm])
            rw [Equiv.swap_apply_of_ne_of_ne h1' h2', Equiv.swap_apply_of_ne_of_ne h1 h2]
            ring
      rw [heq, MulOpposite.op_mul, MulOpposite.op_mul, MulOpposite.op_inv]
      exact (sharpPsi m).range.mul_mem ((sharpPsi m).range.inv_mem (hρk k))
        ((sharpPsi m).range.mul_mem hσ (hρk k))
    have hswap : ∀ a b : ZMod m, MulOpposite.op (Equiv.swap a b) ∈ (sharpPsi m).range := by
      -- Induct on `b.val - a.val` assuming `a.val < b.val`
      have hlt : ∀ d : ℕ, ∀ a b : ZMod m, a.val < b.val → b.val - a.val = d →
          MulOpposite.op (Equiv.swap a b) ∈ (sharpPsi m).range := by
        intro d
        induction d with
        | zero => intro a b h _; omega
        | succ d ih =>
          intro a b h hd
          by_cases hd0 : d = 0
          · subst hd0
            have hb : b = (a.val : ZMod m) + 1 := by
              rw [← ZMod.natCast_zmod_val b, show b.val = a.val + 1 by omega, Nat.cast_add_one]
            rw [show a = (a.val : ZMod m) from (ZMod.natCast_zmod_val a).symm, hb]
            exact hadj a.val
          · let c : ZMod m := (a.val + 1 : ℕ)
            have hcval : c.val = a.val + 1 := ZMod.val_natCast_of_lt (by have := ZMod.val_lt b; omega)
            have hca : a ≠ c := fun heq => by have := congrArg ZMod.val heq; omega
            have hcb : c ≠ b := fun heq => by have := congrArg ZMod.val heq; omega
            have hab : a ≠ b := fun heq => by have := congrArg ZMod.val heq; omega
            have heq : Equiv.swap a b = Equiv.swap a c * Equiv.swap c b * Equiv.swap a c := by
              ext x
              by_cases hx1 : x = a
              · subst hx1; simp [Equiv.swap_apply_of_ne_of_ne, hcb.symm, hab.symm]
              · by_cases hx2 : x = b
                · subst hx2; simp [Equiv.swap_apply_of_ne_of_ne, hcb.symm, hab.symm]
                · by_cases hx3 : x = c
                  · subst hx3; simp [Equiv.swap_apply_of_ne_of_ne, hca, hcb, hab, hca.symm]
                  · simp [Equiv.swap_apply_of_ne_of_ne, hx1, hx2, hx3]
            have h1 : MulOpposite.op (Equiv.swap a c) ∈ (sharpPsi m).range := by
              rw [show a = (a.val : ZMod m) from (ZMod.natCast_zmod_val a).symm,
                show c = (a.val : ZMod m) + 1 by simp [c, Nat.cast_add_one]]
              exact hadj a.val
            have h2 : MulOpposite.op (Equiv.swap c b) ∈ (sharpPsi m).range :=
              ih c b (by omega) (by omega)
            rw [heq, MulOpposite.op_mul, MulOpposite.op_mul]
            exact (sharpPsi m).range.mul_mem h1 ((sharpPsi m).range.mul_mem h2 h1)
      intro a b
      by_cases hab : a = b
      · subst hab; rw [Equiv.swap_self]; exact (sharpPsi m).range.one_mem
      · rcases lt_or_gt_of_ne (fun heq => hab (ZMod.val_injective m heq)) with h1 | h2
        · exact hlt (b.val - a.val) a b h1 rfl
        · rw [Equiv.swap_comm]; exact hlt (a.val - b.val) b a h2 rfl
    intro g
    refine Equiv.Perm.swap_induction_on g (by simp) (fun f a b hab hf => ?_)
    rw [MulOpposite.op_mul]
    exact (sharpPsi m).range.mul_mem hf (hswap a b)
  intro g
  exact hgen_perm g.unop

/-! ## Selecting an arbitrary nonempty subset `I` and proving `H_e = S_I` -/

lemma sharpDecoder_rot_L (m : ℕ) [NeZero m] (hm : 2 ≤ m) (i : ZMod m) (q : ZMod m ⊕ Fin (m - 1)) :
    let k := (1 - i).val
    syntaxMorph (sharpDecoder m) (sharpV m ++ sharpV m ++ List.replicate k 1 ++ sharpL m ++
      List.replicate (m - k) 1) q =
      match q with
      | Sum.inl x => if x = i then none else some (Sum.inl x)
      | Sum.inr _ => none := by
  intro k
  rw [show sharpV m ++ sharpV m ++ List.replicate k 1 ++ sharpL m ++ List.replicate (m - k) 1 =
    (sharpV m ++ sharpV m) ++ List.replicate k 1 ++ sharpL m ++ List.replicate (m - k) 1 by
      simp [List.append_assoc]]
  simp only [syntaxMorph_append, pMul]
  rw [show (syntaxMorph (sharpDecoder m) (sharpV m) q).bind (syntaxMorph (sharpDecoder m) (sharpV m)) =
    syntaxMorph (sharpDecoder m) (sharpV m ++ sharpV m) q from (congrFun (syntaxMorph_append ..) q).symm]
  rw [sharpDecoder_vv_act m hm q]
  cases q with
  | inr _ => rfl
  | inl x =>
    rw [Option.bind_some,
      show syntaxMorph (sharpDecoder m) (List.replicate k 1) (Sum.inl x) =
        some (Sum.inl (x + k)) from sharpDecoder_b_mark m x k,
      Option.bind_some, sharpDecoder_L_act m hm]
    have hx_eq : x + (k : ZMod m) = 1 ↔ x = i := by
      rw [show (k : ZMod m) = 1 - i from ZMod.natCast_zmod_val (1 - i)]
      constructor
      · intro h; have := congrArg (· + (i - 1)) h; simpa [sub_eq_add_neg, add_assoc] using this
      · intro h; subst h; ring
    by_cases hxi : x = i
    · subst hxi
      have hk1 : x + (k : ZMod m) = 1 := hx_eq.mpr rfl
      simp [hk1]
    · simp only [hxi, ↓reduceIte, hx_eq.not.mpr hxi, Option.bind_some]
      rw [show syntaxMorph (sharpDecoder m) (List.replicate (m - k) 1) (Sum.inl (x + k)) =
        some (Sum.inl (x + k + ((m - k : ℕ) : ZMod m))) from sharpDecoder_b_mark m (x + k) (m - k)]
      congr 2
      rw [Nat.cast_sub (ZMod.val_lt (1 - i)).le, ZMod.natCast_self]
      ring

/-- For any nonempty `I : Finset (ZMod m)`, there exists a word `z` whose syntactic image
`e = φ(z)` is the partial identity on `Sum.inl '' I`. -/
lemma sharpDecoder_exists_idem_word (m : ℕ) [NeZero m] (hm : 2 ≤ m)
    (I : Finset (ZMod m)) :
    ∃ z : List (Fin 2), ∀ q : ZMod m ⊕ Fin (m - 1),
      syntaxMorph (sharpDecoder m) z q =
        match q with
        | Sum.inl x => if x ∈ I then some (Sum.inl x) else none
        | Sum.inr _ => none := by
  let del (i : ZMod m) : List (Fin 2) :=
    let k := (1 - i).val
    sharpV m ++ sharpV m ++ List.replicate k 1 ++ sharpL m ++ List.replicate (m - k) 1
  have hbuild : ∀ (S : Finset (ZMod m)),
      ∃ z : List (Fin 2), ∀ q : ZMod m ⊕ Fin (m - 1),
        syntaxMorph (sharpDecoder m) z q =
          match q with
          | Sum.inl x => if x ∉ S then some (Sum.inl x) else none
          | Sum.inr _ => none := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      exact ⟨sharpV m ++ sharpV m, fun q => by
        rw [sharpDecoder_vv_act m hm q]; cases q <;> simp⟩
    | @insert i S hi ih =>
      obtain ⟨z, hz⟩ := ih
      refine ⟨z ++ del i, fun q => ?_⟩
      rw [syntaxMorph_append, pMul, hz q]
      cases q with
      | inr _ => rfl
      | inl x =>
        by_cases hxS : x ∈ S
        · simp [hxS]
        · simp only [hxS, not_false_eq_true, ↓reduceIte, Option.bind_some,
            show syntaxMorph (sharpDecoder m) (del i) (Sum.inl x) =
              if x = i then none else some (Sum.inl x) from sharpDecoder_rot_L m hm i (Sum.inl x)]
          by_cases hxi : x = i
          · simp [hxi]
          · simp [hxi, hxS]
  obtain ⟨z, hz⟩ := hbuild (Finset.univ \ I)
  refine ⟨z, fun q => ?_⟩
  rw [hz q]
  cases q with
  | inr _ => rfl
  | inl x => simp

/-- Exact index of `sharpBSubgroup m I G` in `(Equiv.Perm (ZMod m))ᵐᵒᵖ`:
`B.index = Nat.choose m I.card * G.index`. -/
lemma sharpBSubgroup_index (m : ℕ) [NeZero m]
    (I : Finset (ZMod m)) (G : Subgroup (Equiv.Perm (I : Set (ZMod m)))) :
    (sharpBSubgroup m (I : Set (ZMod m)) G).index = Nat.choose m I.card * G.index := by
  classical
  let B := sharpBSubgroup m (I : Set (ZMod m)) G
  let d := I.card
  let Ic : Set (ZMod m) := (I : Set (ZMod m))ᶜ
  let mkPerm (σ : G) (τ : Equiv.Perm Ic) : Equiv.Perm (ZMod m) :=
    { toFun := fun x => if hx : x ∈ (I : Set (ZMod m)) then (σ.1 ⟨x, hx⟩).1 else (τ ⟨x, hx⟩).1
      invFun := fun x => if hx : x ∈ (I : Set (ZMod m)) then (σ.1⁻¹ ⟨x, hx⟩).1 else (τ⁻¹ ⟨x, hx⟩).1
      left_inv := fun x => by
        by_cases hx : x ∈ (I : Set (ZMod m))
        · simp only [hx, ↓reduceDIte, (σ.1 ⟨x, hx⟩).2]
          exact congrArg Subtype.val (Equiv.symm_apply_apply σ.1 ⟨x, hx⟩)
        · simp only [hx, ↓reduceDIte, show (τ ⟨x, hx⟩).1 ∉ (I : Set (ZMod m)) from (τ ⟨x, hx⟩).2]
          exact congrArg Subtype.val (Equiv.symm_apply_apply τ ⟨x, hx⟩)
      right_inv := fun x => by
        by_cases hx : x ∈ (I : Set (ZMod m))
        · simp only [hx, ↓reduceDIte, (σ.1⁻¹ ⟨x, hx⟩).2]
          exact congrArg Subtype.val (Equiv.apply_symm_apply σ.1 ⟨x, hx⟩)
        · simp only [hx, ↓reduceDIte, show (τ⁻¹ ⟨x, hx⟩).1 ∉ (I : Set (ZMod m)) from (τ⁻¹ ⟨x, hx⟩).2]
          exact congrArg Subtype.val (Equiv.apply_symm_apply τ ⟨x, hx⟩) }
  have mkPerm_mem : ∀ (σ : G) (τ : Equiv.Perm Ic), MulOpposite.op (mkPerm σ τ) ∈ B := fun σ τ =>
    ⟨fun x => by
      change x ∈ (I : Set (ZMod m)) ↔ mkPerm σ τ x ∈ (I : Set (ZMod m))
      by_cases hx : x ∈ (I : Set (ZMod m))
      · simp only [mkPerm, Equiv.coe_fn_mk, hx, ↓reduceDIte, true_iff]; exact (σ.1 ⟨x, hx⟩).2
      · simp only [mkPerm, Equiv.coe_fn_mk, hx, ↓reduceDIte, false_iff]
        exact (τ ⟨x, hx⟩).2,
     σ.1, σ.2, fun x => by simp [mkPerm]⟩
  let equiv : B ≃ G × Equiv.Perm Ic :=
    { toFun := fun g =>
        let σ := Classical.choose g.2.2
        have hσG : σ ∈ G := (Classical.choose_spec g.2.2).1
        let τ : Equiv.Perm Ic :=
          { toFun := fun x => ⟨g.1.unop x.1, by
              intro hmem; exact x.2 ((g.2.1 x.1).mpr hmem)⟩
            invFun := fun x => ⟨g.1.unop⁻¹ x.1, by
              intro hmem
              have := (g.2.1 (g.1.unop⁻¹ x.1)).mp hmem
              rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at this
              exact x.2 this⟩
            left_inv := fun x => Subtype.ext (Equiv.symm_apply_apply g.1.unop x.1)
            right_inv := fun x => Subtype.ext (Equiv.apply_symm_apply g.1.unop x.1) }
        (⟨σ, hσG⟩, τ)
      invFun := fun ⟨σ, τ⟩ => ⟨MulOpposite.op (mkPerm σ τ), mkPerm_mem σ τ⟩
      left_inv := fun g => by
        apply Subtype.ext
        apply MulOpposite.unop_injective
        ext x
        have hσact := (Classical.choose_spec g.2.2).2
        by_cases hx : x ∈ (I : Set (ZMod m))
        · simp only [MulOpposite.unop_op, mkPerm, Equiv.coe_fn_mk, hx, ↓reduceDIte]
          exact (hσact ⟨x, hx⟩).symm
        · simp only [MulOpposite.unop_op, mkPerm, Equiv.coe_fn_mk, hx, ↓reduceDIte]
      right_inv := fun ⟨σ, τ⟩ => by
        apply Prod.ext
        · apply Subtype.ext
          ext x
          have hσact := (Classical.choose_spec (mkPerm_mem σ τ).2).2 x
          simp only [MulOpposite.unop_op, mkPerm, Equiv.coe_fn_mk, x.2, ↓reduceDIte] at hσact
          exact hσact.symm
        · ext x
          simp only [MulOpposite.unop_op, mkPerm, Equiv.coe_fn_mk,
            show x.1 ∉ (I : Set (ZMod m)) from x.2, ↓reduceDIte] }
  have hcardB : Nat.card B = Nat.card G * (m - d).factorial := by
    rw [Nat.card_congr equiv, Nat.card_prod]
    congr 1
    rw [Nat.card_eq_fintype_card, Fintype.card_perm]
    congr 1
    have h1 : Fintype.card Ic = Fintype.card (ZMod m) - I.card := by
      have htot := Fintype.card_subtype_compl (fun x : ZMod m => x ∈ (I : Set (ZMod m)))
      have hIcard : Fintype.card {x : ZMod m // x ∈ (I : Set (ZMod m))} = I.card := Fintype.card_coe I
      rw [hIcard] at htot
      exact htot
    rw [h1, ZMod.card]
  have hcardS : Nat.card (Equiv.Perm (ZMod m))ᵐᵒᵖ = m.factorial := by
    rw [Nat.card_congr MulOpposite.opEquiv.symm, Nat.card_eq_fintype_card, Fintype.card_perm,
      ZMod.card]
  have hcardSI : Nat.card (Equiv.Perm (I : Set (ZMod m))) = d.factorial := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm]
    congr 1
    exact Fintype.card_coe I
  have hmulB : B.index * Nat.card B = m.factorial := by
    rw [← hcardS]; exact Subgroup.index_mul_card B
  have hmulG : G.index * Nat.card G = d.factorial := by
    rw [← hcardSI]; exact Subgroup.index_mul_card G
  have hch : Nat.choose m d * d.factorial * (m - d).factorial = m.factorial :=
    Nat.choose_mul_factorial_mul_factorial (by
      have := Finset.card_le_univ I; rwa [ZMod.card] at this)
  have hposB : 0 < Nat.card B := by
    rw [hcardB]; exact Nat.mul_pos Nat.card_pos (Nat.factorial_pos _)
  apply Nat.eq_of_mul_eq_mul_right hposB
  rw [hmulB, hcardB]
  symm
  calc Nat.choose m d * G.index * (Nat.card G * (m - d).factorial)
      = Nat.choose m d * (G.index * Nat.card G) * (m - d).factorial := by ring
    _ = Nat.choose m d * d.factorial * (m - d).factorial := by rw [hmulG]
    _ = m.factorial := hch

/-! ## Complete proof of Section 4: `simultaneous_sharpness_family` -/

theorem simultaneous_sharpness_family (m : ℕ) [NeZero m] (hm : 2 ≤ m) :
    (sharpBifixCode m).card = m + 1 ∧
    IsBifixCode (sharpBifixCode m : Set (List (Fin 2))) ∧
    IsTrimMinimalFor (sharpDecoder m) (sharpBifixCode m : Set (List (Fin 2))) ∧
    (∀ q : ZMod m ⊕ Fin (m - 1),
      syntaxMorph (sharpDecoder m) (sharpL m) q =
        match q with
        | Sum.inl i => if i = 1 then none else some (Sum.inl i)
        | Sum.inr _ => none) ∧
    ∀ (I : Finset (ZMod m)), I.Nonempty →
      ∃ z : List (Fin 2),
        let e := syntaxMorph (sharpDecoder m) z
        IsIdempotent (sharpDecoder m) e ∧
        pIm e = Sum.inl '' (I : Set (ZMod m)) ∧
        (pIm e).ncard = I.card ∧
        maxSubgroupPermSet (sharpDecoder m) e = Set.univ ∧
        ∀ (G : Subgroup (Equiv.Perm (I : Set (ZMod m)))),
          let Gimg : Set (Equiv.Perm (pIm e)) :=
            {τ | ∃ σ ∈ G, ∀ (i : I) (hmem : Sum.inl i.1 ∈ pIm e),
              (τ ⟨Sum.inl i.1, hmem⟩).1 = Sum.inl (σ i).1}
          let K := preimageSubgroup (sharpDecoder m) e Gimg
          let B := sharpBSubgroup m (I : Set (ZMod m)) G
          K = Subgroup.comap (sharpPsi m) B ∧
          ∃ rG : ℕ,
            HasFreeRank K rG ∧
            (rG : ℤ) - 1 = (K.index : ℤ) ∧
            K.index = B.index ∧
            B.index = Nat.choose m I.card * G.index := by
  refine ⟨sharpBifixCode_card m hm, sharpBifixCode_isBifix m hm,
    sharpDecoder_isTrimMinimal m hm, sharpDecoder_L_act m hm, ?_⟩
  intro I hIne
  obtain ⟨z, hz⟩ := sharpDecoder_exists_idem_word m hm I
  refine ⟨z, ?_⟩
  dsimp only
  let e := syntaxMorph (sharpDecoder m) z
  have he : IsIdempotent (sharpDecoder m) e := by
    refine ⟨⟨z, rfl⟩, ?_⟩
    funext q; simp only [pMul, e, hz q]
    cases q with
    | inr _ => rfl
    | inl x => by_cases h : x ∈ I <;> simp [h, hz]
  have hI : pIm e = Sum.inl '' (I : Set (ZMod m)) := by
    ext q; simp only [pIm, e, hz]
    constructor
    · rintro ⟨p, hp⟩
      cases p with
      | inr _ => exact nomatch hp
      | inl x =>
        by_cases hx : x ∈ I
        · simp only [hx, ↓reduceIte] at hp; exact ⟨x, hx, Option.some.inj hp⟩
        · simp only [hx, ↓reduceIte] at hp; exact nomatch hp
    · rintro ⟨x, hx, rfl⟩
      exact ⟨Sum.inl x, by simp [Finset.mem_coe.mp hx]⟩
  have hIcard : (pIm e).ncard = I.card := by
    rw [hI, Set.ncard_image_of_injective _ Sum.inl_injective, Set.ncard_coe_finset]
  have hfinI : (pIm e).Finite := by rw [hI]; exact (I.finite_toSet).image _
  -- Action of `b` and `v` on marks agrees with `sharpPsi m`
  have hword_bv : ∀ (l : List (Fin 2)),
      ∃ w : List (Fin 2),
        (∀ i : ZMod m, syntaxMorph (sharpDecoder m) w (Sum.inl i) =
          some (Sum.inl ((sharpPsi m (wordToFree w)).unop i))) ∧
        (sharpPsi m (wordToFree w)) =
          (l.map fun c => match c with
            | ⟨0, _⟩ => MulOpposite.op (Equiv.swap (0 : ZMod m) 1)
            | ⟨1, _⟩ => MulOpposite.op (Equiv.addRight (1 : ZMod m))).prod := by
    intro l
    induction l with
    | nil => exact ⟨[], fun i => by simp [syntaxMorph, evalWord, evalOpt, wordToFree], by simp [wordToFree]⟩
    | cons c cs ih =>
      obtain ⟨ws, hws_act, hws_psi⟩ := ih
      let step : List (Fin 2) := match c with | ⟨0, _⟩ => sharpV m | ⟨1, _⟩ => [1]
      have hstep_psi : sharpPsi m (wordToFree step) =
          match c with
          | ⟨0, _⟩ => MulOpposite.op (Equiv.swap (0 : ZMod m) 1)
          | ⟨1, _⟩ => MulOpposite.op (Equiv.addRight (1 : ZMod m)) := by
        fin_cases c
        · simp [step, sharpV, wordToFree, sharpPsi]
          rw [← MulOpposite.op_pow, ← MulOpposite.op_mul]
          apply congrArg MulOpposite.op
          ext x
          have hpow : ∀ k : ℕ, ((Equiv.addRight (1 : ZMod m)) ^ k) x = x + k := fun k => by
            induction k generalizing x with
            | zero => simp
            | succ k ihk =>
              rw [pow_succ, Equiv.Perm.mul_apply, ihk]
              change x + 1 + (k : ZMod m) = x + ((k + 1 : ℕ) : ZMod m)
              push_cast; ring
          simp [Nat.cast_sub (by omega : 1 ≤ m)]
        · simp [step, wordToFree, sharpPsi]
      have hstep_act : ∀ i : ZMod m, syntaxMorph (sharpDecoder m) step (Sum.inl i) =
          some (Sum.inl ((sharpPsi m (wordToFree step)).unop i)) := by
        intro i; rw [hstep_psi]
        fin_cases c
        · exact sharpDecoder_v_act m hm (Sum.inl i)
        · simp [step, syntaxMorph, evalWord, evalOpt, sharpDecoder, sharpStep]
      refine ⟨step ++ ws, fun i => ?_, by simp [wordToFree_append, hstep_psi, hws_psi]⟩
      rw [syntaxMorph_append, pMul, hstep_act i, Option.bind_some, hws_act, wordToFree_append,
        map_mul, MulOpposite.unop_mul, Equiv.Perm.mul_apply]
  -- Every permutation of `I` extends to `ZMod m` and is realized by a word in `{b, v}*`
  have hmax_univ : maxSubgroupPermSet (sharpDecoder m) e = Set.univ := by
    refine Set.eq_univ_of_forall fun τ => ?_
    let mkMem (x : ZMod m) (hx : x ∈ (I : Set (ZMod m))) : Sum.inl x ∈ pIm e :=
      (Set.ext_iff.mp hI (Sum.inl x)).mpr ⟨x, hx, rfl⟩
    let p : Equiv.Perm (ZMod m) :=
      { toFun := fun x => if hx : x ∈ (I : Set (ZMod m)) then
            match (τ ⟨Sum.inl x, mkMem x hx⟩).1 with
            | Sum.inl y => y
            | Sum.inr _ => x
          else x
        invFun := fun x => if hx : x ∈ (I : Set (ZMod m)) then
            match (τ⁻¹ ⟨Sum.inl x, mkMem x hx⟩).1 with
            | Sum.inl y => y
            | Sum.inr _ => x
          else x
        left_inv := fun x => by
          by_cases hx : x ∈ (I : Set (ZMod m))
          · simp only [hx, ↓reduceDIte]
            obtain ⟨y, hy, hyeq⟩ := (Set.ext_iff.mp hI _).mp (τ ⟨Sum.inl x, mkMem x hx⟩).2
            have hval : (τ ⟨Sum.inl x, mkMem x hx⟩).1 = Sum.inl y := hyeq.symm
            have hinv : τ⁻¹ ⟨Sum.inl y, mkMem y hy⟩ = ⟨Sum.inl x, mkMem x hx⟩ := by
              have hsub : (⟨Sum.inl y, mkMem y hy⟩ : pIm e) = τ ⟨Sum.inl x, mkMem x hx⟩ :=
                Subtype.ext hyeq
              rw [hsub]; simp
            have hinv_val : (τ⁻¹ ⟨Sum.inl y, mkMem y hy⟩).1 = Sum.inl x :=
              congrArg Subtype.val hinv
            simp only [hval, hy, ↓reduceDIte, hinv_val]
          · simp [hx]
        right_inv := fun x => by
          by_cases hx : x ∈ (I : Set (ZMod m))
          · simp only [hx, ↓reduceDIte]
            obtain ⟨y, hy, hyeq⟩ := (Set.ext_iff.mp hI _).mp (τ⁻¹ ⟨Sum.inl x, mkMem x hx⟩).2
            have hval : (τ⁻¹ ⟨Sum.inl x, mkMem x hx⟩).1 = Sum.inl y := hyeq.symm
            have hinv : τ ⟨Sum.inl y, mkMem y hy⟩ = ⟨Sum.inl x, mkMem x hx⟩ := by
              have hsub : (⟨Sum.inl y, mkMem y hy⟩ : pIm e) = τ⁻¹ ⟨Sum.inl x, mkMem x hx⟩ :=
                Subtype.ext hyeq
              rw [hsub]; simp
            have hinv_val : (τ ⟨Sum.inl y, mkMem y hy⟩).1 = Sum.inl x :=
              congrArg Subtype.val hinv
            simp only [hval, hy, ↓reduceDIte, hinv_val]
          · simp [hx] }
    have hθ_surj : ∀ g : (Equiv.Perm (ZMod m))ᵐᵒᵖ, ∃ l : List (Fin 2),
        (l.map fun c => match c with
          | ⟨0, _⟩ => MulOpposite.op (Equiv.swap (0 : ZMod m) 1)
          | ⟨1, _⟩ => MulOpposite.op (Equiv.addRight (1 : ZMod m))).prod = g := by
      -- Since `op ρ` and `op σ` have finite order and generate `S_Dᵐᵒᵖ`, positive words generate all of `S_Dᵐᵒᵖ`!
      have : Finite (Equiv.Perm (ZMod m))ᵐᵒᵖ := Finite.of_equiv _ MulOpposite.opEquiv
      let S : Submonoid (Equiv.Perm (ZMod m))ᵐᵒᵖ :=
        Submonoid.closure {MulOpposite.op (Equiv.swap (0 : ZMod m) 1),
          MulOpposite.op (Equiv.addRight (1 : ZMod m))}
      have hsub_inv : ∀ x ∈ S, x⁻¹ ∈ S := fun x hx => by
        have hord : 0 < orderOf x := orderOf_pos x
        have : x⁻¹ = x ^ (orderOf x - 1) :=
          (eq_inv_of_mul_eq_one_right (by
            rw [← pow_succ', Nat.sub_add_cancel hord, pow_orderOf_eq_one])).symm
        rw [this]; exact S.pow_mem hx _
      let Sg : Subgroup (Equiv.Perm (ZMod m))ᵐᵒᵖ :=
        { carrier := S
          one_mem' := S.one_mem
          mul_mem' := S.mul_mem
          inv_mem' := fun hx => hsub_inv _ hx }
      have htop : Sg = ⊤ := by
        rw [eq_top_iff]
        intro g _
        obtain ⟨x, hx⟩ := sharpPsi_surjective m hm g
        rw [← hx]
        have : ∀ y : FreeGroup (Fin 2), sharpPsi m y ∈ Sg := fun y => by
          obtain ⟨l, _, rfl⟩ := exists_noBacktrack_mk y
          rw [freeGroup_mk_eq_prod, map_list_prod]
          refine Sg.list_prod_mem fun t ht => ?_
          obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
          obtain ⟨⟨a, b⟩, _, rfl⟩ := List.mem_map.mp hu
          have hgen_mem : ∀ i : Fin 2, sharpPsi m (FreeGroup.of i) ∈ Sg := fun i => by
            fin_cases i
            · change MulOpposite.op (Equiv.addRight 1 * Equiv.swap 0 1) ∈ Sg
              rw [MulOpposite.op_mul]
              exact Sg.mul_mem (Submonoid.subset_closure (Or.inl rfl))
                (Submonoid.subset_closure (Or.inr rfl))
            · exact Submonoid.subset_closure (Or.inr rfl)
          cases b
          · simpa using Sg.inv_mem (hgen_mem a)
          · simpa using hgen_mem a
        exact this x
      intro g
      have hg : g ∈ S := by change g ∈ Sg; rw [htop]; trivial
      refine Submonoid.closure_induction ?_ ?_ ?_ hg
      · rintro _ (rfl | rfl)
        · exact ⟨[0], by simp⟩
        · exact ⟨[1], by simp⟩
      · exact ⟨[], by simp⟩
      · rintro x y _ _ ⟨lx, rfl⟩ ⟨ly, rfl⟩
        exact ⟨lx ++ ly, by simp [List.map_append, List.prod_append]⟩
    obtain ⟨l, hl⟩ := hθ_surj (MulOpposite.op p)
    obtain ⟨w, hw_act, hw_psi⟩ := hword_bv l
    rw [hl] at hw_psi
    have hτ_act : ∀ q : pIm e, syntaxMorph (sharpDecoder m) w q.1 = some (τ q).1 := by
      rintro ⟨q, hq⟩
      have hq' := hq; rw [hI] at hq'
      obtain ⟨x, hx, rfl⟩ := hq'
      rw [hw_act x, hw_psi]
      simp only [MulOpposite.unop_op, p, Equiv.coe_fn_mk, hx, ↓reduceDIte]
      have hm1 : (τ ⟨Sum.inl x, hq⟩).1 ∈ Sum.inl '' (I : Set (ZMod m)) := by
        rw [← hI]; exact (τ ⟨Sum.inl x, hq⟩).2
      obtain ⟨y, _, hy⟩ := hm1
      rw [← hy]
    have h1u : (1 : Equiv.Perm (pIm e)) ∈ (Set.univ : Set _) := trivial
    obtain ⟨hh, _⟩ := perm_word_mem_preimageSubgroup' he hfinI h1u trivial hτ_act
    exact ⟨pMul (pMul e (syntaxMorph (sharpDecoder m) w)) e, hh, fun q => by
      simp [pMul, (pIm_eq_fix he.2 q.1).mpr q.2, hτ_act q,
        (pIm_eq_fix he.2 (τ q).1).mpr (τ q).2]⟩
  refine ⟨he, hI, hIcard, hmax_univ, ?_⟩
  -- For any `G ≤ Sym(I)`, prove `K_G = comap (sharpPsi m) B_G` and exact rank/index chain!
  intro G
  let Gimg : Set (Equiv.Perm (pIm e)) :=
    {τ | ∃ σ ∈ G, ∀ (i : I) (hmem : Sum.inl i.1 ∈ pIm e),
      (τ ⟨Sum.inl i.1, hmem⟩).1 = Sum.inl (σ i).1}
  let K := preimageSubgroup (sharpDecoder m) e Gimg
  let B := sharpBSubgroup m (I : Set (ZMod m)) G
  have h1Gimg : (1 : Equiv.Perm (pIm e)) ∈ Gimg :=
    ⟨1, G.one_mem, fun _ _ => rfl⟩
  -- Basis change `θ : FreeGroup (Fin 2) ≃* FreeGroup (Fin 2)` sending `0 ↦ v = a b^{m-1}`, `1 ↦ b`.
  let θfwd : FreeGroup (Fin 2) →* FreeGroup (Fin 2) :=
    FreeGroup.lift fun i =>
      match i with
      | ⟨0, _⟩ => wordToFree (sharpV m)
      | ⟨1, _⟩ => FreeGroup.of 1
  let θbwd : FreeGroup (Fin 2) →* FreeGroup (Fin 2) :=
    FreeGroup.lift fun i =>
      match i with
      | ⟨0, _⟩ => FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ ^ (m - 1)
      | ⟨1, _⟩ => FreeGroup.of 1
  let θ : FreeGroup (Fin 2) ≃* FreeGroup (Fin 2) :=
    { toFun := θfwd
      invFun := θbwd
      left_inv := fun x =>
        show (θbwd.comp θfwd) x = (MonoidHom.id _) x from congrFun (congrArg DFunLike.coe
          (FreeGroup.ext_hom (f := θbwd.comp θfwd) (g := MonoidHom.id _) fun i => by
            fin_cases i
            · simp [θfwd, θbwd, sharpV, wordToFree]
            · simp [θfwd, θbwd])) x
      right_inv := fun x =>
        show (θfwd.comp θbwd) x = (MonoidHom.id _) x from congrFun (congrArg DFunLike.coe
          (FreeGroup.ext_hom (f := θfwd.comp θbwd) (g := MonoidHom.id _) fun i => by
            fin_cases i
            · simp [θfwd, θbwd, sharpV, wordToFree]
            · simp [θfwd, θbwd])) x
      map_mul' := θfwd.map_mul }
  -- Prove `K = comap (sharpPsi m) B`
  have hK_eq : K = Subgroup.comap (sharpPsi m) B := by
    apply le_antisymm
    · refine (Subgroup.closure_le _).mpr ?_
      rintro _ ⟨w, rfl, τ, ⟨σ, hσG, hτact⟩, _, hwact⟩
      change sharpPsi m (wordToFree w) ∈ B
      have hact_I : ∀ i : I, (sharpPsi m (wordToFree w)).unop i.1 = (σ i).1 := by
        intro i
        have hmem : Sum.inl i.1 ∈ pIm e := by rw [hI]; exact ⟨i.1, i.2, rfl⟩
        have hw := hwact ⟨Sum.inl i.1, hmem⟩
        have hτ := hτact i hmem
        rw [hτ] at hw
        have := sharpProj_word m hm (Sum.inl i.1) (Sum.inl (σ i).1) w hw
        exact this.symm
      refine ⟨fun x => ?_, σ, hσG, hact_I⟩
      constructor
      · intro hx; rw [hact_I ⟨x, hx⟩]; exact (σ ⟨x, hx⟩).2
      · intro hgx
        have hsub : (I : Set (ZMod m)) ⊆ (sharpPsi m (wordToFree w)).unop ⁻¹' (I : Set (ZMod m)) :=
          fun y hy => show (sharpPsi m (wordToFree w)).unop y ∈ (I : Set (ZMod m)) by
            rw [hact_I ⟨y, hy⟩]; exact (σ ⟨y, hy⟩).2
        have hcard_eq : (I.image (sharpPsi m (wordToFree w)).unop).card = I.card :=
          Finset.card_image_of_injective _ (sharpPsi m (wordToFree w)).unop.injective
        have himg_sub : I.image (sharpPsi m (wordToFree w)).unop ⊆ I := fun y hy => by
          obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
          exact hsub hz
        have himg_eq : I.image (sharpPsi m (wordToFree w)).unop = I :=
          Finset.eq_of_subset_of_card_le himg_sub hcard_eq.ge
        have hmem_img : (sharpPsi m (wordToFree w)).unop x ∈ I.image (sharpPsi m (wordToFree w)).unop :=
          himg_eq.symm ▸ hgx
        obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hmem_img
        exact ((sharpPsi m (wordToFree w)).unop.injective hyx) ▸ hy
    · -- Reverse inclusion via the right coset graph of `K' := θ⁻¹(comap ψ B)`!
      let K' : Subgroup (FreeGroup (Fin 2)) := Subgroup.comap ((sharpPsi m).comp θ.toMonoidHom) B
      have : Finite (Equiv.Perm (ZMod m))ᵐᵒᵖ := Finite.of_equiv _ MulOpposite.opEquiv
      have hidx_B : B.index ≠ 0 := Subgroup.index_ne_zero_of_finite
      have : Finite (RightCoset K') := by
        have hsurj : Function.Surjective ((sharpPsi m).comp θ.toMonoidHom) :=
          (sharpPsi_surjective m hm).comp θ.surjective
        have hpos : 0 < Nat.card (RightCoset K') := by
          rw [card_rightCoset_eq_index, Subgroup.index_comap_of_surjective _ hsurj]
          exact Nat.pos_of_ne_zero hidx_B
        exact Nat.finite_of_card_ne_zero hpos.ne'
      have : Fintype (RightCoset K') := Fintype.ofFinite _
      let g := rightCosetGraph K'
      have hsc : IsStronglyConnected g := by
        intro c₁ c₂
        have hgen_dir : ∀ (c : RightCoset K') (a : Fin 2),
            ∃ dw : List (DirEdge (RightCoset K' × Fin 2)),
              IsDirWalk g (rightCosetMul K' c (FreeGroup.of a)) dw c := fun c a => by
          let f : Equiv.Perm (RightCoset K') :=
            { toFun := fun x => rightCosetMul K' x (FreeGroup.of a)
              invFun := fun x => rightCosetMul K' x (FreeGroup.of a)⁻¹
              left_inv := fun x => by dsimp only; rw [rightCosetMul_mul, mul_inv_cancel, rightCosetMul_one]
              right_inv := fun x => by dsimp only; rw [rightCosetMul_mul, inv_mul_cancel, rightCosetMul_one] }
          have hord := orderOf_pos f
          have build : ∀ k : ℕ, ∀ x : RightCoset K',
              ∃ dw : List (DirEdge (RightCoset K' × Fin 2)), IsDirWalk g x dw ((f ^ k) x) := by
            intro k; induction k with
            | zero => intro x; exact ⟨[], rfl, fun _ h => by simp at h⟩
            | succ k ih =>
              intro x; obtain ⟨dw, hdw⟩ := ih (f x)
              refine ⟨((x, a), true) :: dw, ⟨rfl, ?_⟩, fun d hd => by
                rcases List.mem_cons.mp hd with rfl | hmem; exact rfl; exact hdw.2 d hmem⟩
              rw [pow_succ, Equiv.Perm.mul_apply]
              exact hdw.1
          obtain ⟨dw, hdw⟩ := build (orderOf f - 1) (f c)
          have hpow : (f ^ (orderOf f - 1)) (f c) = c := by
            rw [← Equiv.Perm.mul_apply, ← pow_succ, Nat.sub_add_cancel hord, pow_orderOf_eq_one]; rfl
          refine ⟨dw, ?_⟩
          rw [hpow] at hdw
          exact hdw
        have hwalk_dir : ∀ {u v : RightCoset K'} (w : List (DirEdge (RightCoset K' × Fin 2))),
            IsWalk g u w v → ∃ dw, IsDirWalk g u dw v := by
          intro u v w hw; induction w generalizing u with
          | nil => exact ⟨[], hw, fun _ h => by simp at h⟩
          | cons d ds ih =>
            obtain ⟨dw1, hdw1⟩ : ∃ dw1, IsDirWalk g (dirSrc g d) dw1 (dirDst g d) := by
              cases hb : d.2
              · obtain ⟨dw1, hdw1⟩ := hgen_dir d.1.1 d.1.2
                exact ⟨dw1, by
                  rw [show dirSrc g d = g.dst d.1 by simp [dirSrc, hb],
                      show dirDst g d = g.src d.1 by simp [dirDst, hb]]
                  exact hdw1⟩
              · exact ⟨[d], isWalk_singleton g d, fun x hx => by simp at hx; subst hx; exact hb⟩
            obtain ⟨dw2, hdw2⟩ := ih hw.2
            rw [hw.1] at hdw1
            exact ⟨dw1 ++ dw2, isDirWalk_append g hdw1 hdw2⟩
        obtain ⟨w₁, hw₁⟩ := rightCosetGraph_connected K' c₁
        obtain ⟨w₂, hw₂⟩ := rightCosetGraph_connected K' c₂
        exact hwalk_dir (walkRev w₁ ++ w₂) (isWalk_append g (isWalk_rev g hw₁) hw₂)
      -- Every directed loop label `l` in `g` maps under `θ` into `K`!
      have hdir_in_K : ∀ dw : List (DirEdge (RightCoset K' × Fin 2)),
          IsDirWalk g g.base dw g.base → θ (walkLabel g dw) ∈ K := by
        intro dw hdw
        have hlbl_K' : walkLabel g dw ∈ K' := by
          have hcw : walkLabel g dw ∈ closedWalkSubgroup (rightCosetGraph K') :=
            Subgroup.subset_closure ⟨dw, hdw.1, rfl⟩
          rwa [rightCosetGraph_closedWalkSubgroup K'] at hcw
        let stepW (a : Fin 2) : List (Fin 2) := match a with | ⟨0, _⟩ => sharpV m | ⟨1, _⟩ => [1]
        let expand (l : List (DirEdge (RightCoset K' × Fin 2))) : List (Fin 2) :=
          l.flatMap fun d => stepW d.1.2
        have hexp_free : ∀ l : List (DirEdge (RightCoset K' × Fin 2)),
            (∀ d ∈ l, d.2 = true) →
            wordToFree (expand l) = θ (walkLabel g l) := by
          intro l hl; induction l with
          | nil => simp [expand, wordToFree, walkLabel]
          | cons d ds ih =>
            have hdt := hl d (List.mem_cons_self ..)
            have hrest := ih (fun x hx => hl x (List.mem_cons_of_mem d hx))
            simp only [expand, List.flatMap_cons, wordToFree_append, hrest, walkLabel,
              List.map_cons, List.prod_cons, map_mul, dirLabel, hdt, ↓reduceIte]
            congr 1
            rcases d with ⟨⟨c, a⟩, dir⟩
            fin_cases a
            · change wordToFree (sharpV m) = θfwd (FreeGroup.of 0)
              simp [θfwd]
            · change wordToFree [1] = θfwd (FreeGroup.of 1)
              simp [θfwd, wordToFree]
        have hexp_act : ∀ l : List (DirEdge (RightCoset K' × Fin 2)),
            ∀ i : ZMod m,
              syntaxMorph (sharpDecoder m) (expand l) (Sum.inl i) =
                some (Sum.inl ((sharpPsi m (wordToFree (expand l))).unop i)) := by
          intro l; induction l with
          | nil => intro i; simp [expand, syntaxMorph, evalWord, evalOpt, wordToFree]
          | cons d ds ih =>
            intro i
            simp only [expand, List.flatMap_cons, syntaxMorph_append, pMul]
            have hstep : syntaxMorph (sharpDecoder m) (stepW d.1.2) (Sum.inl i) =
                some (Sum.inl ((sharpPsi m (wordToFree (stepW d.1.2))).unop i)) := by
              have hpsi_v : sharpPsi m (wordToFree (sharpV m)) = MulOpposite.op (Equiv.swap 0 1) := by
                simp [sharpV, wordToFree, sharpPsi]
                rw [← MulOpposite.op_pow, ← MulOpposite.op_mul]
                apply congrArg MulOpposite.op
                ext x
                have hpow : ∀ (k : ℕ) (y : ZMod m), ((Equiv.addRight (1 : ZMod m)) ^ k) y = y + k :=
                  fun k y => by
                    induction k generalizing y with
                    | zero => simp
                    | succ k ihk =>
                      rw [pow_succ, Equiv.Perm.mul_apply, ihk]
                      change y + 1 + (k : ZMod m) = y + ((k + 1 : ℕ) : ZMod m)
                      push_cast; ring
                have hval := hpow (m - 1) ((Equiv.swap (0 : ZMod m) 1) x + 1)
                change ((Equiv.addRight (1 : ZMod m)) ^ (m - 1)) ((Equiv.swap 0 1) x + 1) =
                  (Equiv.swap 0 1) x
                rw [hval, Nat.cast_sub (by omega : 1 ≤ m), ZMod.natCast_self]; ring
              rcases d with ⟨⟨c, a⟩, dir⟩
              fin_cases a
              · change syntaxMorph (sharpDecoder m) (sharpV m) (Sum.inl i) =
                  some (Sum.inl ((sharpPsi m (wordToFree (sharpV m))).unop i))
                rw [sharpDecoder_v_act m hm, hpsi_v]; rfl
              · change syntaxMorph (sharpDecoder m) [1] (Sum.inl i) =
                  some (Sum.inl ((sharpPsi m (wordToFree [1])).unop i))
                simp [syntaxMorph, evalWord, evalOpt, sharpDecoder, sharpStep, wordToFree, sharpPsi]
            rw [hstep, Option.bind_some, ih, wordToFree_append, map_mul,
              MulOpposite.unop_mul, Equiv.Perm.mul_apply]
        have hpsi_B : sharpPsi m (wordToFree (expand dw)) ∈ B := by
          rw [hexp_free dw hdw.2]; exact hlbl_K'
        obtain ⟨hpresI, σ, hσG, hσact⟩ := hpsi_B
        let τ : Equiv.Perm (pIm e) :=
          { toFun := fun q => ⟨Sum.inl ((sharpPsi m (wordToFree (expand dw))).unop (sharpProj m q.1)), by
              obtain ⟨x, hx, hxeq⟩ := (Set.ext_iff.mp hI q.1).mp q.2
              rw [← hxeq]
              exact (Set.ext_iff.mp hI _).mpr ⟨_, (hpresI x).mp hx, rfl⟩⟩
            invFun := fun q => ⟨Sum.inl ((sharpPsi m (wordToFree (expand dw))).unop⁻¹ (sharpProj m q.1)), by
              obtain ⟨x, hx, hxeq⟩ := (Set.ext_iff.mp hI q.1).mp q.2
              rw [← hxeq]
              refine (Set.ext_iff.mp hI _).mpr ⟨_, (hpresI _).mpr ?_, rfl⟩
              simpa [sharpProj] using hx⟩
            left_inv := fun q => by
              apply Subtype.ext
              obtain ⟨x, _, hxeq⟩ := (Set.ext_iff.mp hI q.1).mp q.2
              change Sum.inl ((sharpPsi m (wordToFree (expand dw))).unop⁻¹
                (sharpProj m (Sum.inl ((sharpPsi m (wordToFree (expand dw))).unop (sharpProj m q.1))))) = q.1
              rw [← hxeq]; simp [sharpProj]
            right_inv := fun q => by
              apply Subtype.ext
              obtain ⟨x, _, hxeq⟩ := (Set.ext_iff.mp hI q.1).mp q.2
              change Sum.inl ((sharpPsi m (wordToFree (expand dw))).unop
                (sharpProj m (Sum.inl ((sharpPsi m (wordToFree (expand dw))).unop⁻¹ (sharpProj m q.1))))) = q.1
              rw [← hxeq]; simp [sharpProj] }
        have hτG : τ ∈ Gimg := ⟨σ, hσG, fun i hmem => by
          change Sum.inl ((sharpPsi m (wordToFree (expand dw))).unop i.1) = Sum.inl (σ i).1
          rw [hσact i]⟩
        have hτact : ∀ q : pIm e, syntaxMorph (sharpDecoder m) (expand dw) q.1 = some (τ q).1 := by
          intro q
          obtain ⟨x, _, hxeq⟩ := (Set.ext_iff.mp hI q.1).mp q.2
          change syntaxMorph (sharpDecoder m) (expand dw) q.1 =
            some (Sum.inl ((sharpPsi m (wordToFree (expand dw))).unop (sharpProj m q.1)))
          rw [← hxeq]
          exact hexp_act dw x
        rw [← hexp_free dw hdw.2]
        exact (perm_word_mem_preimageSubgroup' he hfinI h1Gimg hτG hτact).2
      intro x hx
      have hx' : θ.symm x ∈ K' := by
        change sharpPsi m (θ (θ.symm x)) ∈ B
        simpa using hx
      rw [← rightCosetGraph_closedWalkSubgroup K', ← dirLoopSubgroup_eq_closedWalkSubgroup g hsc] at hx'
      have hmap : θ (θ.symm x) ∈ K := by
        refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hx'
        · rintro _ ⟨dw, hdw, rfl⟩; exact hdir_in_K dw hdw
        · simp
        · intro a b _ _ ha hb; rw [map_mul]; exact K.mul_mem ha hb
        · intro a _ ha; rw [map_inv]; exact K.inv_mem ha
      simpa using hmap
  -- Now compute `rG`, `K.index`, and `B.index`!
  have hsurj : Function.Surjective (sharpPsi m) := sharpPsi_surjective m hm
  have hK_idx : K.index = B.index := by
    rw [hK_eq, Subgroup.index_comap_of_surjective B hsurj]
  have hB_idx : B.index = Nat.choose m I.card * G.index :=
    sharpBSubgroup_index m I G
  have hK_ne : K.index ≠ 0 := by
    rw [hK_idx, hB_idx]
    have : Fintype (I : Set (ZMod m)) := inferInstance
    have hGne : G.index ≠ 0 := Subgroup.index_ne_zero_of_finite
    exact Nat.mul_ne_zero (Nat.choose_pos (by
      have := Finset.card_le_univ I; rwa [ZMod.card] at this)).ne' hGne
  have htop_rank : HasFreeRank (⊤ : Subgroup (FreeGroup (Fin 2))) 2 :=
    ⟨Subgroup.topEquiv⟩
  have hrel_top : K.relIndex ⊤ = K.index := Subgroup.relIndex_top_right K
  obtain ⟨rG, hrG, hsch⟩ := schreier_index_rank K ⊤ 2 le_top htop_rank (by rwa [hrel_top])
  rw [hrel_top, show ((2 : ℕ) : ℤ) - 1 = 1 by decide, mul_one] at hsch
  exact ⟨hK_eq, rG, hrG, hsch, hK_idx, hB_idx⟩

/-! ## Concrete `X_4` instance and boundary sharpness cases -/

theorem x4_instance :
    sharpBifixCode 4 =
      {[1, 1, 1, 1], [0, 1, 1], [1, 0, 1, 1, 1], [1, 1, 0, 1], [1, 1, 1, 0]} ∧
    (sharpBifixCode 4).card = 5 ∧
    IsBifixCode (sharpBifixCode 4 : Set (List (Fin 2))) ∧
    ∃ z : List (Fin 2),
      let e := syntaxMorph (sharpDecoder 4) z
      IsIdempotent (sharpDecoder 4) e ∧
      (pIm e).ncard = 3 ∧
      maxSubgroupPermSet (sharpDecoder 4) e = Set.univ ∧
      HasFreeRank (maxPreimageSubgroup (sharpDecoder 4) e) 5 ∧
      (sharpBifixCode 4).card - 1 = 4 ∧
      (sharpBifixCode 4).card - 1 < 3 * (5 - 1) := by
  have hX4 : sharpBifixCode 4 =
      {[1, 1, 1, 1], [0, 1, 1], [1, 0, 1, 1, 1], [1, 1, 0, 1], [1, 1, 1, 0]} := by decide
  obtain ⟨hcard, hbifix, _, _, hall⟩ := simultaneous_sharpness_family 4 (by decide)
  let I : Finset (ZMod 4) := {0, 1, 2}
  have hIcard : I.card = 3 := by decide
  obtain ⟨z, he, hIeq, hnc, hmax, hG⟩ := hall I ⟨0, by decide⟩
  obtain ⟨_, rG, hrG, hrG_eq, hK_idx, hB_idx⟩ := hG ⊤
  have hrG5 : rG = 5 := by
    rw [hK_idx, hB_idx, hIcard, Subgroup.index_top] at hrG_eq
    have : Nat.choose 4 3 = 4 := by decide
    omega
  subst hrG5
  have hKeq : maxPreimageSubgroup (sharpDecoder 4) (syntaxMorph (sharpDecoder 4) z) =
      preimageSubgroup (sharpDecoder 4) (syntaxMorph (sharpDecoder 4) z)
        {τ | ∃ σ ∈ (⊤ : Subgroup (Equiv.Perm (I : Set (ZMod 4)))),
          ∀ (i : I) (hmem : Sum.inl i.1 ∈ pIm (syntaxMorph (sharpDecoder 4) z)),
            (τ ⟨Sum.inl i.1, hmem⟩).1 = Sum.inl (σ i).1} := by
    have hset : maxSubgroupPermSet (sharpDecoder 4) (syntaxMorph (sharpDecoder 4) z) =
        {τ | ∃ σ ∈ (⊤ : Subgroup (Equiv.Perm (I : Set (ZMod 4)))),
          ∀ (i : I) (hmem : Sum.inl i.1 ∈ pIm (syntaxMorph (sharpDecoder 4) z)),
            (τ ⟨Sum.inl i.1, hmem⟩).1 = Sum.inl (σ i).1} := by
      rw [hmax]
      ext τ
      simp only [Set.mem_univ, Set.mem_ofPred_eq, Subgroup.mem_top, true_and]
      let eI : (I : Set (ZMod 4)) ≃ pIm (syntaxMorph (sharpDecoder 4) z) :=
        { toFun := fun i => ⟨Sum.inl i.1, by rw [hIeq]; exact ⟨i.1, i.2, rfl⟩⟩
          invFun := fun q =>
            let h : ∃ x ∈ (I : Set (ZMod 4)), Sum.inl x = q.1 := (Set.ext_iff.mp hIeq q.1).mp q.2
            ⟨Classical.choose h, (Classical.choose_spec h).1⟩
          left_inv := fun i => Subtype.ext <| by
            have h : ∃ x ∈ (I : Set (ZMod 4)), Sum.inl x = (Sum.inl i.1 : ZMod 4 ⊕ Fin 3) :=
              ⟨i.1, i.2, rfl⟩
            exact Sum.inl_injective (Classical.choose_spec h).2
          right_inv := fun q => Subtype.ext <| by
            have h : ∃ x ∈ (I : Set (ZMod 4)), Sum.inl x = q.1 := (Set.ext_iff.mp hIeq q.1).mp q.2
            exact (Classical.choose_spec h).2 }
      rw [true_iff]
      refine ⟨eI.symm.permCongr τ, fun i hmem => ?_⟩
      have hval := congrArg Subtype.val (eI.apply_symm_apply (τ (eI i)))
      have hsub : (⟨Sum.inl i.1, hmem⟩ : pIm _) = eI i := rfl
      rw [hsub]
      have hleft : (eI (eI.symm (τ (eI i)))).1 = Sum.inl (eI.symm (τ (eI i))).1 := rfl
      change (τ (eI i)).1 = Sum.inl (eI.symm (τ (eI i))).1
      rw [← hleft, hval]
    exact congrArg (preimageSubgroup (sharpDecoder 4) (syntaxMorph (sharpDecoder 4) z)) hset
  refine ⟨hX4, hcard, hbifix, z, he, by rw [hnc, hIcard], hmax, by rwa [hKeq],
    by rw [hcard], by rw [hcard]; decide⟩

lemma boundaryCode_isBifix (m d : ℕ) (hd : 0 < d) :
    (boundaryCode m d).card = m + 1 ∧
    IsBifixCode (boundaryCode m d : Set (List (Fin (m + 1)))) := by
  have hnot : List.replicate d (0 : Fin (m + 1)) ∉
      (Finset.univ : Finset (Fin m)).image (fun j => [j.succ]) := by
    intro h
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h
    have hmem : j.succ ∈ List.replicate d (0 : Fin (m + 1)) := by
      rw [← hj]; simp
    exact Fin.succ_ne_zero j (List.mem_replicate.mp hmem).2
  have hcard : (boundaryCode m d).card = m + 1 := by
    unfold boundaryCode
    rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective, Finset.card_univ,
      Fintype.card_fin]
    intro j₁ j₂ h; exact Fin.succ_injective _ (List.singleton_inj.mp h)
  have hne : ∀ w ∈ boundaryCode m d, w ≠ [] := by
    intro w hw
    simp only [boundaryCode, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hw
    rcases hw with rfl | ⟨_, rfl⟩
    · intro h; have := congrArg List.length h; simp at this; omega
    · simp
  have hp : IsPrefixCode (boundaryCode m d : Set (List (Fin (m + 1)))) := by
    refine ⟨hne, fun u hu v hv ⟨t, ht⟩ => ?_⟩
    simp only [Finset.mem_coe, boundaryCode, Finset.mem_insert, Finset.mem_image,
      Finset.mem_univ, true_and] at hu hv
    rcases hu with rfl | ⟨j₁, rfl⟩ <;> rcases hv with rfl | ⟨j₂, rfl⟩
    · rfl
    · exfalso
      have h0 : (0 : Fin (m + 1)) ∈ [j₂.succ] := by
        rw [← ht, List.mem_append]; left
        exact List.mem_replicate.mpr ⟨by omega, rfl⟩
      simp at h0; exact (Fin.succ_ne_zero j₂) h0.symm
    · exfalso
      have h1 : j₁.succ ∈ List.replicate d (0 : Fin (m + 1)) := by
        rw [← ht]; simp
      exact Fin.succ_ne_zero j₁ (List.mem_replicate.mp h1).2
    · simp at ht; rw [ht.1]
  have hs : IsSuffixCode (boundaryCode m d : Set (List (Fin (m + 1)))) := by
    refine ⟨hne, fun u hu v hv ⟨t, ht⟩ => ?_⟩
    simp only [Finset.mem_coe, boundaryCode, Finset.mem_insert, Finset.mem_image,
      Finset.mem_univ, true_and] at hu hv
    rcases hu with rfl | ⟨j₁, rfl⟩ <;> rcases hv with rfl | ⟨j₂, rfl⟩
    · rfl
    · exfalso
      have h0 : (0 : Fin (m + 1)) ∈ [j₂.succ] := by
        rw [← ht, List.mem_append]; right
        exact List.mem_replicate.mpr ⟨by omega, rfl⟩
      simp at h0; exact (Fin.succ_ne_zero j₂) h0.symm
    · exfalso
      have h1 : j₁.succ ∈ List.replicate d (0 : Fin (m + 1)) := by
        rw [← ht]; simp
      exact Fin.succ_ne_zero j₁ (List.mem_replicate.mp h1).2
    · have ht0 : t = [] := by
        have := congrArg List.length ht; simp at this; exact this
      subst ht0; simpa using ht
  exact ⟨hcard, hp, hs⟩

lemma boundaryDecoder_isTrimMinimal (m d : ℕ) [NeZero d] :
    IsTrimMinimalFor (boundaryDecoder m d) (boundaryCode m d : Set (List (Fin (m + 1)))) := by
  have hrep : ∀ (p : ZMod d) (k : ℕ),
      evalWord (boundaryDecoder m d) p (List.replicate k 0) = some (p + k) := by
    intro p k; induction k generalizing p with
    | zero => simp [evalWord, evalOpt]
    | succ k ih =>
      rw [List.replicate_succ]
      change evalWord (boundaryDecoder m d) (p + 1) (List.replicate k 0) = some (p + (k + 1 : ℕ))
      rw [ih (p + 1)]; congr 1; push_cast; ring
  have hacc : ∀ q : ZMod d, ∃ u, evalWord (boundaryDecoder m d) 0 u = some q := fun q =>
    ⟨List.replicate q.val 0, by simpa [ZMod.natCast_zmod_val] using hrep 0 q.val⟩
  have hcoacc : ∀ q : ZMod d, ∃ v, acceptsFrom (boundaryDecoder m d) q v := fun q =>
    ⟨List.replicate (d - q.val) 0, 0, by
      rw [hrep]; congr 1
      rw [Nat.cast_sub (ZMod.val_lt q).le, ZMod.natCast_zmod_val, ZMod.natCast_self]; ring, rfl⟩
  have hcode_ret : ∀ x ∈ boundaryCode m d, evalWord (boundaryDecoder m d) 0 x = some 0 := by
    intro x hx
    simp only [boundaryCode, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hx
    rcases hx with rfl | ⟨j, rfl⟩
    · rw [hrep]; simp
    · simp [evalWord, evalOpt, boundaryDecoder, boundaryStep, Fin.succ_ne_zero]
  have hrec : ∀ w : List (Fin (m + 1)),
      acceptsFrom (boundaryDecoder m d) 0 w ↔ w ∈ starSet (boundaryCode m d : Set (List (Fin (m + 1)))) := by
    intro w; constructor
    · rintro ⟨qf, hqf, haccf⟩
      change qf = 0 at haccf; subst haccf
      induction hn : w.length using Nat.strongRecOn generalizing w with
      | _ n ih =>
        cases w with
        | nil => exact nil_mem_starSet _
        | cons a as =>
          by_cases ha0 : a = 0
          · subst ha0
            have hrun : ∀ (q : ZMod d) (r : List (Fin (m + 1))),
                evalWord (boundaryDecoder m d) q r = some 0 →
                q ≠ 0 →
                ∃ k : ℕ, k = d - q.val ∧ r.take k = List.replicate k 0 ∧ k ≤ r.length ∧
                  evalWord (boundaryDecoder m d) 0 (r.drop k) = some 0 := by
              intro q r; induction r generalizing q with
              | nil => intro hev hne; simp [evalWord, evalOpt] at hev; exact (hne hev).elim
              | cons b bs ihr =>
                intro hev hne
                by_cases hb0 : b = 0
                · subst hb0
                  change evalWord (boundaryDecoder m d) (q + 1) bs = some 0 at hev
                  by_cases hq1 : q + 1 = 0
                  · have hval : q.val = d - 1 := by
                      have hdpos : 0 < d := NeZero.pos d
                      have hqlt := ZMod.val_lt q
                      have h := congrArg ZMod.val hq1
                      rw [ZMod.val_add, ZMod.val_zero] at h
                      by_cases hd1 : d = 1
                      · subst hd1; exact (hne (Subsingleton.elim q 0)).elim
                      · rw [zmod_val_one (by omega : 1 < d)] at h
                        rcases lt_or_eq_of_le (show q.val + 1 ≤ d by omega) with hlt' | heq'
                        · rw [Nat.mod_eq_of_lt hlt'] at h; omega
                        · omega
                    have hk1 : d - q.val = 1 := by have := NeZero.pos d; omega
                    refine ⟨1, hk1.symm, rfl, by simp, ?_⟩
                    rwa [hq1] at hev
                  · obtain ⟨k, hk, htake, hle, hdrop⟩ := ihr (q + 1) hev hq1
                    have hq1val : (q + 1).val = q.val + 1 := by
                      have hdpos : 0 < d := NeZero.pos d
                      have hqlt := ZMod.val_lt q
                      have hd1 : d ≠ 1 := fun h => by subst h; exact hne (Subsingleton.elim q 0)
                      rw [ZMod.val_add, zmod_val_one (by omega : 1 < d)]
                      have hlt1 : q.val + 1 < d := by
                        by_contra hge
                        have hEq : q.val + 1 = d := by omega
                        apply hq1
                        rw [← ZMod.natCast_zmod_val q, ← Nat.cast_add_one, hEq, ZMod.natCast_self]
                      exact Nat.mod_eq_of_lt hlt1
                    have hq1lt := ZMod.val_lt (q + 1)
                    refine ⟨k + 1, by omega, by simp [htake, List.replicate_succ],
                      by rw [List.length_cons]; omega, ?_⟩
                    simpa using hdrop
                · change evalOpt (boundaryStep m d) (boundaryStep m d q b) bs = some 0 at hev
                  have hnone : boundaryStep m d q b = none := by simp [boundaryStep, hb0, hne]
                  rw [hnone, evalOpt_none] at hev; exact nomatch hev
            by_cases hd1 : d = 1
            · subst hd1
              have hdrop := ih as.length (by rw [← hn]; simp) as (by
                have : (0 + 1 : ZMod 1) = 0 := Subsingleton.elim _ _
                change evalWord (boundaryDecoder m 1) (0 + 1) as = some 0 at hqf
                rwa [this] at hqf) rfl
              exact append_mem_starSet (mem_starSet_of_mem (Finset.mem_insert_self _ _)) hdrop
            · have hdpos : 0 < d := NeZero.pos d
              have h1ne : (1 : ZMod d) ≠ 0 := by
                intro h; have := congrArg ZMod.val h
                rw [zmod_val_one (by omega : 1 < d), ZMod.val_zero] at this; exact one_ne_zero this
              obtain ⟨k, hk, htake, hle, hdrop⟩ :=
                hrun 1 as (by simpa [evalWord, evalOpt, boundaryDecoder, boundaryStep] using hqf) h1ne
              have hk' : k = d - 1 := by rw [hk, zmod_val_one (by omega : 1 < d)]
              have hpref : 0 :: as.take k = List.replicate d 0 := by
                rw [htake, ← List.replicate_succ, hk', Nat.sub_add_cancel hdpos]
              have hrest := ih (as.drop k).length (by rw [List.length_drop, ← hn, List.length_cons]; omega)
                (as.drop k) hdrop rfl
              rw [show (0 :: as) = (0 :: as.take k) ++ as.drop k by simp [List.take_append_drop]]
              exact append_mem_starSet (mem_starSet_of_mem (by rw [hpref]; exact Finset.mem_insert_self _ _)) hrest
          · have ⟨j, hj⟩ := Fin.exists_succ_eq.mpr ha0
            subst hj
            have hdrop_eval : evalWord (boundaryDecoder m d) 0 as = some 0 := by
              change evalOpt (boundaryStep m d) (boundaryStep m d 0 j.succ) as = some 0 at hqf
              rw [show boundaryStep m d 0 j.succ = some 0 by simp [boundaryStep, Fin.succ_ne_zero]] at hqf
              exact hqf
            have hrest := ih as.length (by rw [← hn]; simp) as hdrop_eval rfl
            rw [show (j.succ :: as) = [j.succ] ++ as from rfl]
            exact append_mem_starSet (mem_starSet_of_mem
              (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩))) hrest
    · rintro ⟨l, hl, rfl⟩
      refine ⟨0, ?_, rfl⟩
      induction l with
      | nil => rfl
      | cons x xs ih =>
        rw [List.flatten_cons, evalWord_append, hcode_ret x (hl x (List.mem_cons_self ..)),
          Option.bind_some]
        exact ih (fun u hu => hl u (List.mem_cons_of_mem x hu))
  have hmin : ∀ p q : ZMod d,
      (∀ v, acceptsFrom (boundaryDecoder m d) p v ↔ acceptsFrom (boundaryDecoder m d) q v) → p = q := by
    intro p q h
    have hp : acceptsFrom (boundaryDecoder m d) p (List.replicate (d - p.val) 0) :=
      ⟨0, by rw [hrep]; congr 1; rw [Nat.cast_sub (ZMod.val_lt p).le, ZMod.natCast_zmod_val, ZMod.natCast_self]; ring, rfl⟩
    obtain ⟨qf, hqf, haccf⟩ := (h _).mp hp
    change qf = 0 at haccf; subst haccf
    rw [hrep] at hqf
    have heq : q + ((d - p.val : ℕ) : ZMod d) = 0 := Option.some.inj hqf
    rw [Nat.cast_sub (ZMod.val_lt p).le, ZMod.natCast_zmod_val, ZMod.natCast_self] at heq
    have := congrArg (· + p) heq
    simpa [add_assoc] using this.symm
  exact ⟨hacc, hcoacc, hrec, hmin⟩

theorem boundary_sharpness :
    ((boundaryCode 1 1).card = 2 ∧
     IsBifixCode (boundaryCode 1 1 : Set (List (Fin 2))) ∧
     IsTrimMinimalFor (boundaryDecoder 1 1) (boundaryCode 1 1 : Set (List (Fin 2))) ∧
     IsIdempotent (boundaryDecoder 1 1) pOne ∧
     (pIm (pOne : ZMod 1 → Option (ZMod 1))).ncard = 1 ∧
     maxSubgroupPermSet (boundaryDecoder 1 1) pOne = Set.univ ∧
     maxPreimageSubgroup (boundaryDecoder 1 1) pOne = ⊤ ∧
     HasFreeRank (maxPreimageSubgroup (boundaryDecoder 1 1) pOne) 2) ∧
    (∀ (m d : ℕ) [NeZero d], m < d →
      (boundaryCode m d).card = m + 1 ∧
      IsBifixCode (boundaryCode m d : Set (List (Fin (m + 1)))) ∧
      IsTrimMinimalFor (boundaryDecoder m d) (boundaryCode m d : Set (List (Fin (m + 1)))) ∧
      IsIdempotent (boundaryDecoder m d) pOne ∧
      (pIm (pOne : ZMod d → Option (ZMod d))).ncard = d ∧
      maxPreimageSubgroup (boundaryDecoder m d) pOne = Subgroup.zpowers (FreeGroup.of 0) ∧
      HasFreeRank (maxPreimageSubgroup (boundaryDecoder m d) pOne) 1 ∧
      ((1 : ℤ) - 1 = (Nat.choose m d : ℤ))) := by
  constructor
  · obtain ⟨hcard, hbifix⟩ := boundaryCode_isBifix 1 1 (by decide)
    have htrim := boundaryDecoder_isTrimMinimal 1 1
    have he : IsIdempotent (boundaryDecoder 1 1) pOne := ⟨⟨[], rfl⟩, pMul_one pOne⟩
    have hI : (pIm (pOne : ZMod 1 → Option (ZMod 1))).ncard = 1 := by
      have : pIm (pOne : ZMod 1 → Option (ZMod 1)) = Set.univ :=
        Set.eq_univ_of_forall fun q => ⟨q, rfl⟩
      rw [this, Set.ncard_univ, Nat.card_eq_fintype_card, ZMod.card]
    have hmax : maxSubgroupPermSet (boundaryDecoder 1 1) pOne = Set.univ :=
      Set.eq_univ_of_forall fun σ => by
        have h1 : σ = 1 := Subsingleton.elim _ _
        subst h1; exact (maxSubgroupPermSet_group_laws he).1
    have hKtop : maxPreimageSubgroup (boundaryDecoder 1 1) pOne = ⊤ := by
      rw [eq_top_iff]
      intro x _
      obtain ⟨l, _, rfl⟩ := exists_noBacktrack_mk x
      rw [freeGroup_mk_eq_prod]
      refine Subgroup.list_prod_mem _ fun t ht => ?_
      obtain ⟨⟨a, b⟩, _, rfl⟩ := List.mem_map.mp ht
      have hgen : FreeGroup.of a ∈ maxPreimageSubgroup (boundaryDecoder 1 1) pOne := by
        have hact : ∀ q : pIm (pOne : ZMod 1 → Option (ZMod 1)),
            syntaxMorph (boundaryDecoder 1 1) [a] q.1 =
              some ((1 : Equiv.Perm (pIm (pOne : ZMod 1 → Option (ZMod 1)))) q).1 := fun q => by
          have hq0 : q.1 = 0 := Subsingleton.elim _ _
          have h10 : ((1 : Equiv.Perm (pIm (pOne : ZMod 1 → Option (ZMod 1)))) q).1 = 0 :=
            Subsingleton.elim _ _
          rw [h10]
          fin_cases a <;> dsimp only <;>
            simp [syntaxMorph, evalWord, evalOpt, boundaryDecoder, boundaryStep, hq0]
          exact Subsingleton.elim _ _
        have hfin : (pIm (pOne : ZMod 1 → Option (ZMod 1))).Finite := Set.toFinite _
        have h1H := (maxSubgroupPermSet_group_laws he).1
        change FreeGroup.of a ∈
          preimageSubgroup (boundaryDecoder 1 1) pOne (maxSubgroupPermSet (boundaryDecoder 1 1) pOne)
        simpa [wordToFree] using (perm_word_mem_preimageSubgroup' he hfin h1H h1H hact).2
      cases b
      · simpa using Subgroup.inv_mem _ hgen
      · simpa using hgen
    have hrk : HasFreeRank (maxPreimageSubgroup (boundaryDecoder 1 1) pOne) 2 := by
      rw [hKtop]; exact ⟨Subgroup.topEquiv⟩
    exact ⟨hcard, hbifix, htrim, he, hI, hmax, hKtop, hrk⟩
  · intro m d _ hmd
    obtain ⟨hcard, hbifix⟩ := boundaryCode_isBifix m d (NeZero.pos d)
    have htrim := boundaryDecoder_isTrimMinimal m d
    have he : IsIdempotent (boundaryDecoder m d) pOne := ⟨⟨[], rfl⟩, pMul_one pOne⟩
    have hI_eq : pIm (pOne : ZMod d → Option (ZMod d)) = Set.univ :=
      Set.eq_univ_of_forall fun q => ⟨q, rfl⟩
    have hI : (pIm (pOne : ZMod d → Option (ZMod d))).ncard = d := by
      rw [hI_eq, Set.ncard_univ, Nat.card_eq_fintype_card, ZMod.card]
    have hKeq : maxPreimageSubgroup (boundaryDecoder m d) pOne = Subgroup.zpowers (FreeGroup.of 0) := by
      apply le_antisymm
      · refine (Subgroup.closure_le _).mpr ?_
        rintro _ ⟨w, rfl, σ, _, _, hact⟩
        have hall0 : ∀ a ∈ w, a = (0 : Fin (m + 1)) := by
          intro a ha
          by_contra hne
          have hd2 : 2 ≤ d := by
            have := Fin.pos (Fin.mk (Fin.pred a hne).val (by omega) : Fin m)
            omega
          have h1ne : (1 : ZMod d) ≠ 0 := by
            intro h; have := congrArg ZMod.val h
            rw [zmod_val_one (by omega : 1 < d), ZMod.val_zero] at this; exact one_ne_zero this
          -- By induction on `l`, if `l` is defined on all of `ZMod d`, every letter is `0`!
          have hall_def : ∀ (l : List (Fin (m + 1))),
              (∀ q : ZMod d, (evalWord (boundaryDecoder m d) q l).isSome = true) →
              ∀ c ∈ l, c = 0 := by
            intro l; induction l with
            | nil => intro _ c hc; simp at hc
            | cons c cs ihl =>
              intro hd' x hx
              have hc0 : c = 0 := by
                by_contra hcn
                have := hd' 1
                change (evalOpt (boundaryStep m d) (boundaryStep m d 1 c) cs).isSome = true at this
                rw [show boundaryStep m d 1 c = none by simp [boundaryStep, hcn, h1ne],
                  evalOpt_none] at this
                simp at this
              subst hc0
              rcases List.mem_cons.mp hx with rfl | hx'
              · rfl
              · refine ihl (fun q => ?_) x hx'
                have := hd' (q - 1)
                change (evalOpt (boundaryStep m d) (boundaryStep m d (q - 1) 0) cs).isSome = true at this
                change (evalOpt (boundaryStep m d) (some (q - 1 + 1)) cs).isSome = true at this
                rwa [sub_add_cancel] at this
          exact hne (hall_def w (fun q => by
            have hqmem : q ∈ pIm (pOne : ZMod d → Option (ZMod d)) := by rw [hI_eq]; trivial
            rw [show evalWord (boundaryDecoder m d) q w = syntaxMorph (boundaryDecoder m d) w q from rfl,
              hact ⟨q, hqmem⟩]; rfl) a ha)
        have hrep : w = List.replicate w.length 0 :=
          List.eq_replicate_iff.mpr ⟨rfl, hall0⟩
        rw [hrep, wordToFree_replicate]
        exact Subgroup.npow_mem_zpowers (FreeGroup.of 0) w.length
      · rw [Subgroup.zpowers_le]
        have hfin : (pIm (pOne : ZMod d → Option (ZMod d))).Finite := Set.toFinite _
        have h1H := (maxSubgroupPermSet_group_laws he).1
        let ρ : Equiv.Perm (pIm (pOne : ZMod d → Option (ZMod d))) :=
          { toFun := fun q => ⟨q.1 + 1, Set.eq_univ_iff_forall.mp hI_eq (q.1 + 1)⟩
            invFun := fun q => ⟨q.1 - 1, Set.eq_univ_iff_forall.mp hI_eq (q.1 - 1)⟩
            left_inv := fun q => Subtype.ext (by ring)
            right_inv := fun q => Subtype.ext (by ring) }
        have hact : ∀ q : pIm (pOne : ZMod d → Option (ZMod d)),
            syntaxMorph (boundaryDecoder m d) [0] q.1 = some (ρ q).1 := fun _ => rfl
        have hρH : ρ ∈ maxSubgroupPermSet (boundaryDecoder m d) pOne :=
          ⟨pMul (pMul pOne (syntaxMorph (boundaryDecoder m d) [0])) pOne,
            (perm_word_mem_preimageSubgroup' he hfin (Set.mem_univ 1) (Set.mem_univ ρ) hact).1,
            fun q => by
              change ((pOne q.1).bind (syntaxMorph (boundaryDecoder m d) [0])).bind pOne = some (ρ q).1
              simp only [pOne, Option.bind_some, hact q]⟩
        change FreeGroup.of 0 ∈
          preimageSubgroup (boundaryDecoder m d) pOne (maxSubgroupPermSet (boundaryDecoder m d) pOne)
        simpa [wordToFree] using (perm_word_mem_preimageSubgroup' he hfin h1H hρH hact).2
    have hrk : HasFreeRank (maxPreimageSubgroup (boundaryDecoder m d) pOne) 1 := by
      rw [hKeq]
      let f : FreeGroup (Fin 1) →* Subgroup.zpowers (FreeGroup.of (0 : Fin (m + 1))) :=
        FreeGroup.lift fun _ => ⟨FreeGroup.of 0, Subgroup.mem_zpowers _⟩
      have hinj : Function.Injective f := by
        rw [injective_iff_map_eq_one]
        intro x hx
        obtain ⟨l, hl, rfl⟩ := exists_noBacktrack_mk x
        have hnb_aux : ∀ l' : List (Fin 1 × Bool), NoBacktrack l' →
            NoBacktrack (l'.map fun p => ((0 : Fin (m + 1)), p.2)) := by
          intro l'; induction l' with
          | nil => intro _; trivial
          | cons a as ihl =>
            intro hnb'
            cases as with
            | nil => trivial
            | cons b bs =>
              simp only [List.map_cons]
              exact ⟨fun _ => hnb'.1 (Subsingleton.elim a.1 b.1), ihl hnb'.2⟩
        have hnb : NoBacktrack (l.map fun p => ((0 : Fin (m + 1)), p.2)) := hnb_aux l hl
        have hval : FreeGroup.mk (l.map fun p => ((0 : Fin (m + 1)), p.2)) = (f (FreeGroup.mk l)).1 := by
          rw [freeGroup_mk_eq_prod, freeGroup_mk_eq_prod, map_list_prod]
          have h1 : (l.map fun p => if p.2 then FreeGroup.of (0 : Fin (m + 1)) else (FreeGroup.of 0)⁻¹) =
              ((l.map fun p => if p.2 then FreeGroup.of p.1 else (FreeGroup.of p.1)⁻¹).map f).map Subtype.val := by
            simp only [List.map_map]
            congr 1; ext ⟨a, b⟩
            cases b <;> simp [f]
          have h2 : (((l.map fun p => if p.2 then FreeGroup.of p.1 else (FreeGroup.of p.1)⁻¹).map f).map
              Subtype.val).prod =
              ((l.map fun p => if p.2 then FreeGroup.of p.1 else (FreeGroup.of p.1)⁻¹).map f).prod.1 := by
            change ((((l.map fun p => if p.2 then FreeGroup.of p.1 else (FreeGroup.of p.1)⁻¹).map f).map
              (Subgroup.subtype _)).prod) = _
            rw [← map_list_prod]; rfl
          rw [← h2, ← h1]
          simp only [List.map_map, Function.comp_def]
        have heq1 : FreeGroup.mk (l.map fun p => ((0 : Fin (m + 1)), p.2)) = 1 := by
          rw [hval, hx]; rfl
        by_contra hne
        have hlne : l ≠ [] := fun h => hne (by rw [h, FreeGroup.one_eq_mk])
        exact noBacktrack_mk_ne_one hnb (fun h => hlne (List.map_eq_nil_iff.mp h)) heq1
      have hsurj : Function.Surjective f := by
        rintro ⟨x, hx⟩
        obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
        exact ⟨FreeGroup.of 0 ^ k, by ext; simp [f]⟩
      exact ⟨(MulEquiv.ofBijective f ⟨hinj, hsurj⟩).symm⟩
    exact ⟨hcard, hbifix, htrim, he, hI, hKeq, hrk, by rw [Nat.choose_eq_zero_of_lt hmd]; rfl⟩

end SyntacticGroupPreimageRanks
