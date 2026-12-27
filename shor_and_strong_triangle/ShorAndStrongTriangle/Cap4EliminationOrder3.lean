module

public import ShorAndStrongTriangle.Cap4OneACensus

/-!
# Elimination of `m = 3` for Binary Cap-4 Maximal Codes (`ShorAndStrongTriangle`)

This module formalizes the `m = 3` (`b^3 ∈ C`) branch of Theorem 8 (`t:cap`) in
`shor_and_strong_triangle.tex`, proving `cap4_m3_impossible`:
no binary finite maximal code `C` containing `X2` with `∀ w ∈ C, bCount w ≤ 4`
can satisfy `List.replicate 3 AB.b ∈ C`.

Architecture:
1. **Exact rank-`r` `a`-layer equation (`aLayer_char_ge_two`)** and specialization to
   `P^{[0]} = 1 + b + b^2, Q^{[0]} = 1` (`m3_q_coeff_eq_char_bbb`, `m3_row_char_eq`).
2. **Computable layer arithmetic & witness-annotated elimination (`advanceState`)**
   matching `dual_order3.py` at ranks `2, 3, 4` for both `j = 0` and `j = 1`, with
   every pruned branch justified by an explicit `verifyUDFail` collision witness.
3. **Algebraic rank-5 kill (`m3_rank5_kill`)** on the `a^4 b a` row: every surviving
   rank-4 state forces `F_5` to `(0, 1, 0)` on `a^4 b a b^{0..2}` and forces either
   `a b a b ∈ C` or `a b a b b ∈ C`, yielding an immediate UD collision with
   `X2 ∪ {b^3, b a, b^3 a b}`.
-/

set_option autoImplicit false


@[expose] public section

namespace ShorAndStrongTriangle

open BinaryNonfreeFactorization BoundedCodeFactors ReutenauerFactorization

section RankRAAlgebra

private theorem aLayer_alpha_sub_one_gt_one {k : ℕ} (hk : 1 < k) :
    aLayer (FPS.alpha AB - 1 : FPS AB ℤ) k = 0 := by
  ext w
  simp only [aLayer_coeff, sub_coeff, FPS.alpha_coeff, one_coeff, zero_coeff]
  by_cases hw : aCount w = k
  · rw [ite_eq_left hw]
    have hlen : 2 ≤ w.length := by
      have : aCount w ≤ w.length := List.count_le_length
      omega
    have h1 : w.length ≠ 1 := by omega
    have h2 : w ≠ [] := by intro h; rw [h] at hlen; simp at hlen
    simp [h1, h2]
  · rw [ite_eq_right hw]

private theorem aLayer_mul_alpha_sub_one (P : FPS AB ℤ) (i : ℕ) :
    aLayer (P * (FPS.alpha AB - 1 : FPS AB ℤ)) i =
      aLayer P i * (FPS.single [AB.b] 1 - 1) +
        if i = 0 then 0 else aLayer P (i - 1) * FPS.single [AB.a] 1 := by
  rw [aLayer_mul]
  cases i with
  | zero =>
    rw [Finset.sum_range_one, Nat.sub_zero, aLayer_alpha_sub_one_zero, ite_eq_left rfl, add_zero]
  | succ j =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hzero : ∑ x ∈ Finset.range j,
        aLayer P x * aLayer (FPS.alpha AB - 1 : FPS AB ℤ) (j + 1 - x) = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      rw [Finset.mem_range] at hx
      rw [aLayer_alpha_sub_one_gt_one (by omega), mul_zero]
    rw [hzero, zero_add, Nat.sub_self, show j + 1 - j = 1 from by omega,
      aLayer_alpha_sub_one_zero, aLayer_alpha_sub_one_one, add_comm]

theorem aLayer_char_ge_two {C : Set (List AB)} {P Q : FPS AB ℤ}
    (heq : FPS.char C - 1 = P * (FPS.alpha AB - 1) * Q)
    {r : ℕ} (hr : 2 ≤ r) :
    aLayer (FPS.char C : FPS AB ℤ) r =
      aLayer P r * (FPS.single [AB.b] 1 - 1) * aLayer Q 0 +
      aLayer P 0 * (FPS.single [AB.b] 1 - 1) * aLayer Q r +
      ((∑ i ∈ Finset.range r, aLayer P i * FPS.single [AB.a] 1 * aLayer Q (r - 1 - i)) +
       ∑ i ∈ Finset.Ico 1 r, aLayer P i * (FPS.single [AB.b] 1 - 1) * aLayer Q (r - i)) := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 2 := ⟨r - 2, by omega⟩
  have hl : aLayer (FPS.char C - 1 : FPS AB ℤ) (m + 2) = aLayer (FPS.char C : FPS AB ℤ) (m + 2) := by
    rw [aLayer_sub, aLayer_one_pos (by omega), sub_zero]
  rw [← hl, heq, aLayer_mul]
  simp_rw [aLayer_mul_alpha_sub_one, add_mul]
  rw [Finset.sum_add_distrib]
  have h1 : ∑ i ∈ Finset.range (m + 2 + 1), aLayer P i * (FPS.single [AB.b] 1 - 1) * aLayer Q (m + 2 - i) =
      aLayer P (m + 2) * (FPS.single [AB.b] 1 - 1) * aLayer Q 0 +
      aLayer P 0 * (FPS.single [AB.b] 1 - 1) * aLayer Q (m + 2) +
      ∑ i ∈ Finset.Ico 1 (m + 2), aLayer P i * (FPS.single [AB.b] 1 - 1) * aLayer Q (m + 2 - i) := by
    rw [Finset.sum_range_succ, Nat.sub_self, Finset.sum_range_succ', Nat.sub_zero]
    have hico : ∑ i ∈ Finset.range (m + 1),
        aLayer P (i + 1) * (FPS.single [AB.b] 1 - 1) * aLayer Q (m + 2 - (i + 1)) =
        ∑ i ∈ Finset.Ico 1 (m + 2), aLayer P i * (FPS.single [AB.b] 1 - 1) * aLayer Q (m + 2 - i) := by
      have hico_eq : Finset.Ico 1 (m + 2) = (Finset.range (m + 1)).map
          ⟨fun i => i + 1, fun _ _ h => Nat.succ.inj h⟩ := by
        ext x
        simp only [Finset.mem_Ico, Finset.mem_map, Finset.mem_range]
        constructor
        · intro ⟨hx1, hx2⟩; refine ⟨x - 1, by omega, ?_⟩; change (x - 1) + 1 = x; omega
        · rintro ⟨y, hy, h⟩; change y + 1 = x at h; omega
      rw [hico_eq, Finset.sum_map]
      rfl
    rw [hico]
    abel
  have h2 : ∑ i ∈ Finset.range (m + 2 + 1),
        (if i = 0 then (0 : FPS AB ℤ) else aLayer P (i - 1) * FPS.single [AB.a] 1) * aLayer Q (m + 2 - i) =
      ∑ i ∈ Finset.range (m + 2), aLayer P i * FPS.single [AB.a] 1 * aLayer Q (m + 2 - 1 - i) := by
    rw [Finset.sum_range_succ']
    simp only [↓reduceIte, zero_mul, add_zero, Nat.succ_ne_zero, Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsub : m + 2 - (i + 1) = m + 2 - 1 - i := by omega
    rw [hsub]
  rw [h1, h2]
  abel

private theorem p0_m3_mul_b_sub_one :
    (1 + FPS.single [AB.b] (1 : ℤ) + FPS.single [AB.b, AB.b] 1) * (FPS.single [AB.b] 1 - 1) =
      FPS.single [AB.b, AB.b, AB.b] 1 - 1 := by
  simp only [add_mul, mul_sub, one_mul, mul_one, FPS.single_mul_single,
    List.cons_append, List.nil_append]
  abel

/-- Lower-rank forcing series `F_r` at `a`-count `r`. -/
noncomputable def forcingLayer (P Q : FPS AB ℤ) (r : ℕ) : FPS AB ℤ :=
  (∑ i ∈ Finset.range r, aLayer P i * FPS.single [AB.a] 1 * aLayer Q (r - 1 - i)) +
    ∑ i ∈ Finset.Ico 1 r, aLayer P i * (FPS.single [AB.b] 1 - 1) * aLayer Q (r - i)

private theorem not_prefix_bbb_of_aCount_pos_of_bCount_le_two {u : List AB}
    (ha : 0 < aCount u) (hb : bCount u ≤ 2) (s : List AB) :
    ¬ ([AB.b, AB.b, AB.b] <+: u ++ s) := by
  intro hpre
  by_cases hlen : 3 ≤ u.length
  · have hpre_u : [AB.b, AB.b, AB.b] <+: u := by
      rcases hpre with ⟨t, ht⟩
      have htake := congrArg (List.take 3) ht
      have h1 : (([AB.b, AB.b, AB.b] ++ t).take 3) = [AB.b, AB.b, AB.b] :=
        List.take_left' (by simp)
      have h2 : ((u ++ s).take 3) = u.take 3 :=
        List.take_append_of_le_length hlen
      rw [h1, h2] at htake
      have hsplit := (List.take_append_drop 3 u).symm
      rw [← htake] at hsplit
      exact ⟨u.drop 3, hsplit.symm⟩
    rcases hpre_u with ⟨t, rfl⟩
    simp at hb
  · have ha_mem : AB.a ∈ u := by
      by_contra hnot
      have h0 : aCount u = 0 := List.count_eq_zero.mpr hnot
      omega
    obtain ⟨k, hk, hget⟩ := List.getElem_of_mem ha_mem
    have hk3 : k < 3 := by omega
    rcases hpre with ⟨t, ht⟩
    have hget_l : ([AB.b, AB.b, AB.b] ++ t)[k]? = some AB.b := by
      rw [List.getElem?_append_left (by simp; omega)]
      rcases k with _ | _ | _ | k
      · rfl
      · rfl
      · rfl
      · omega
    have hget_r : (u ++ s)[k]? = some AB.a := by
      rw [List.getElem?_append_left hk, List.getElem?_eq_getElem hk, hget]
    rw [ht, hget_r] at hget_l
    cases hget_l

private theorem aLayer_mul_single_sub_one_coeff_of_bbb {P : FPS AB ℤ}
    (hPp : P.IsPoly) (hd : bDeg P ≤ 2) {i : ℕ} (hi : 1 ≤ i) {x : List AB}
    (hx : [AB.b, AB.b, AB.b] <+: x) :
    (aLayer P i * (FPS.single [AB.b] 1 - 1)).coeff x = 0 := by
  rw [mul_sub, mul_one, sub_coeff, FPS.mul_single_coeff]
  have h0_x : (aLayer P i).coeff x = 0 := by
    rw [aLayer_coeff]
    split_ifs
    · refine coeff_eq_zero_of_bDeg_lt hPp ?_
      rcases hx with ⟨t, rfl⟩
      simp only [bCount_append, bCount_cons_b, bCount_nil]
      omega
    · rfl
  rw [h0_x, sub_zero]
  split_ifs with hsuf
  · rcases hsuf with ⟨p, rfl⟩
    simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel, List.take_left,
      mul_one, aLayer_coeff]
    split_ifs with hap
    · by_cases hbp : bCount p ≤ 2
      · exfalso
        exact not_prefix_bbb_of_aCount_pos_of_bCount_le_two (by omega) hbp [AB.b] hx
      · exact coeff_eq_zero_of_bDeg_lt hPp (by omega)
    · rfl
  · rfl

private theorem forcingLayer_coeff_of_bbb {P Q : FPS AB ℤ} (hPp : P.IsPoly) (hd : bDeg P ≤ 2)
    (r : ℕ) {w : List AB} (hw : [AB.b, AB.b, AB.b] <+: w) :
    (forcingLayer P Q r).coeff w = 0 := by
  rw [forcingLayer, add_coeff, sum_coeff, sum_coeff]
  have h1 : ∑ i ∈ Finset.range r,
      (aLayer P i * FPS.single [AB.a] 1 * aLayer Q (r - 1 - i)).coeff w = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [mul_coeff]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [FPS.mul_single_coeff]
    split_ifs with hsuf
    · rcases hsuf with ⟨p, hp⟩
      by_cases hbp : bCount p ≤ 2
      · exfalso
        have hw' : w = (p ++ [AB.a]) ++ w.drop j := by
          conv_lhs => rw [← List.take_append_drop j.val w, ← hp]
        exact not_prefix_bbb_of_aCount_pos_of_bCount_le_two (by simp [aCount])
          (by simp [hbp]) (w.drop j) (hw' ▸ hw)
      · have htake_eq : (w.take j).take ((w.take j).length - [AB.a].length) = p := by
          rw [← hp, List.length_append, List.length_singleton, Nat.add_sub_cancel, List.take_left]
        rw [htake_eq, aLayer_coeff]
        split_ifs
        · rw [coeff_eq_zero_of_bDeg_lt hPp (by omega), zero_mul, zero_mul]
        · rw [zero_mul, zero_mul]
    · simp
  have h2 : ∑ i ∈ Finset.Ico 1 r,
      (aLayer P i * (FPS.single [AB.b] 1 - 1) * aLayer Q (r - i)).coeff w = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [Finset.mem_Ico] at hi
    rw [mul_coeff]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : [AB.b, AB.b, AB.b] <+: w.take j
    · rw [aLayer_mul_single_sub_one_coeff_of_bbb hPp hd hi.1 hj, zero_mul]
    · have htake_len : (w.take j).length < 3 := by
        by_contra hge
        have hge' : 3 ≤ (w.take j).length := by omega
        apply hj
        rcases hw with ⟨t, ht⟩
        have hj3 : 3 ≤ j.val := by
          rw [List.length_take] at hge'
          omega
        have h1' : (w.take j).take 3 = [AB.b, AB.b, AB.b] := by
          rw [List.take_take, Nat.min_eq_left hj3, ← ht, List.take_left' (by simp)]
        have hsplit := (List.take_append_drop 3 (w.take j)).symm
        rw [h1'] at hsplit
        exact ⟨(w.take j).drop 3, hsplit.symm⟩
      have hdrop_le : bCount (w.take j) ≤ 2 := by
        have := bCount_le_length (w.take j)
        omega
      have hterm0 : (aLayer P i * (FPS.single [AB.b] 1 - 1)).coeff (w.take j) = 0 := by
        rw [mul_sub, mul_one, sub_coeff, FPS.mul_single_coeff]
        have h_a : (aLayer P i).coeff (w.take j) = 0 := by
          rw [aLayer_coeff]
          split_ifs with ha
          · exfalso
            have hw' : w = w.take j ++ w.drop j := (List.take_append_drop j w).symm
            exact not_prefix_bbb_of_aCount_pos_of_bCount_le_two (by omega) hdrop_le (w.drop j)
              (hw' ▸ hw)
          · rfl
        rw [h_a, sub_zero]
        split_ifs with hsuf
        · rcases hsuf with ⟨p, hp⟩
          simp only [List.length_singleton]
          rw [← hp, List.length_append, List.length_singleton, Nat.add_sub_cancel, List.take_left,
            aLayer_coeff]
          split_ifs with hap
          · exfalso
            have hbp : bCount p ≤ 2 := by
              have := congrArg bCount hp
              simp at this
              omega
            have hw' : w = p ++ ([AB.b] ++ w.drop j) := by
              conv_lhs => rw [← List.take_append_drop j.val w, ← hp]
              rw [List.append_assoc]
            exact not_prefix_bbb_of_aCount_pos_of_bCount_le_two (by omega) hbp
              ([AB.b] ++ w.drop j) (hw' ▸ hw)
          · rfl
        · rfl
      rw [hterm0, zero_mul]
  rw [h1, h2, add_zero]

theorem m3_q_coeff_eq_char_bbb {C : Set (List AB)} {P Q : FPS AB ℤ}
    (hPp : P.IsPoly) (hQp : Q.IsPoly) (hd : bDeg P ≤ 2) (he : bDeg Q ≤ 1)
    (hP0 : aLayer P 0 = 1 + FPS.single [AB.b] 1 + FPS.single [AB.b, AB.b] 1)
    (hQ0 : aLayer Q 0 = 1)
    (heq : FPS.char C - 1 = P * (FPS.alpha AB - 1) * Q)
    {r : ℕ} (hr : 2 ≤ r) {u : List AB} (hu : aCount u = r) :
    Q.coeff u = (FPS.char C : FPS AB ℤ).coeff ([AB.b, AB.b, AB.b] ++ u) := by
  have hlay := congrArg (fun F : FPS AB ℤ => F.coeff ([AB.b, AB.b, AB.b] ++ u))
    (aLayer_char_ge_two heq hr)
  have ha_bbb : aCount ([AB.b, AB.b, AB.b] ++ u) = r := by
    rw [aCount_append, hu]; simp [aCount]
  rw [aLayer_coeff, ite_eq_left ha_bbb, add_coeff, add_coeff, hP0, hQ0, mul_one,
    p0_m3_mul_b_sub_one, aLayer_mul_single_sub_one_coeff_of_bbb hPp hd (by omega)
      (List.prefix_append _ _)] at hlay
  change _ = 0 + _ + (forcingLayer P Q r).coeff ([AB.b, AB.b, AB.b] ++ u) at hlay
  rw [forcingLayer_coeff_of_bbb hPp hd r (List.prefix_append _ _),
    zero_add, add_zero, sub_mul, one_mul, sub_coeff, FPS.single_mul_append_coeff, one_mul] at hlay
  have hQ_bbb : (aLayer Q r).coeff ([AB.b, AB.b, AB.b] ++ u) = 0 := by
    rw [aLayer_coeff, ite_eq_left ha_bbb]
    exact coeff_eq_zero_of_bDeg_lt hQp (by simp; omega)
  rw [hQ_bbb, sub_zero, aLayer_coeff, ite_eq_left hu] at hlay
  exact hlay.symm

private theorem not_prefix_bbb_append_of_getLast_a {pref s : List AB}
    (hlast : pref.getLast? = some AB.a) (hnot : ¬ ([AB.b, AB.b, AB.b] <+: pref)) :
    ¬ ([AB.b, AB.b, AB.b] <+: pref ++ s) := by
  intro hpre
  by_cases hlen : 3 ≤ pref.length
  · apply hnot
    rcases hpre with ⟨t, ht⟩
    have htake := congrArg (List.take 3) ht
    have h1 : (([AB.b, AB.b, AB.b] ++ t).take 3) = [AB.b, AB.b, AB.b] :=
      List.take_left' (by simp)
    have h2 : ((pref ++ s).take 3) = pref.take 3 :=
      List.take_append_of_le_length hlen
    rw [h1, h2] at htake
    have hsplit := (List.take_append_drop 3 pref).symm
    rw [← htake] at hsplit
    exact ⟨pref.drop 3, hsplit.symm⟩
  · have ha_mem : AB.a ∈ pref := List.mem_of_getLast? hlast
    obtain ⟨k, hk, hget⟩ := List.getElem_of_mem ha_mem
    have hk3 : k < 3 := by omega
    rcases hpre with ⟨t, ht⟩
    have hget_l : ([AB.b, AB.b, AB.b] ++ t)[k]? = some AB.b := by
      rw [List.getElem?_append_left (by simp; omega)]
      rcases k with _ | _ | _ | k
      · rfl
      · rfl
      · rfl
      · omega
    have hget_r : (pref ++ s)[k]? = some AB.a := by
      rw [List.getElem?_append_left hk, List.getElem?_eq_getElem hk, hget]
    rw [ht, hget_r] at hget_l
    cases hget_l

theorem m3_row_char_eq {C : Set (List AB)} {P Q : FPS AB ℤ}
    (hP0 : aLayer P 0 = 1 + FPS.single [AB.b] 1 + FPS.single [AB.b, AB.b] 1)
    (hQ0 : aLayer Q 0 = 1)
    (heq : FPS.char C - 1 = P * (FPS.alpha AB - 1) * Q)
    {r : ℕ} (hr : 2 ≤ r) {pref : List AB}
    (hap : aCount pref = r) (hlast : pref.getLast? = some AB.a)
    (hnot : ¬ ([AB.b, AB.b, AB.b] <+: pref)) (k : ℕ) :
    (FPS.char C : FPS AB ℤ).coeff (pref ++ List.replicate k AB.b) =
      (if k = 0 then 0 else P.coeff (pref ++ List.replicate (k - 1) AB.b)) -
        P.coeff (pref ++ List.replicate k AB.b) +
        (forcingLayer P Q r - aLayer Q r).coeff (pref ++ List.replicate k AB.b) := by
  let w := pref ++ List.replicate k AB.b
  have haw : aCount w = r := by
    dsimp [w]
    rw [aCount_append, hap]
    simp [aCount, List.count_replicate]
  have hlay := congrArg (fun F : FPS AB ℤ => F.coeff w) (aLayer_char_ge_two heq hr)
  rw [aLayer_coeff, ite_eq_left haw, add_coeff, add_coeff, hP0, hQ0, mul_one,
    p0_m3_mul_b_sub_one, sub_mul, one_mul, sub_coeff] at hlay
  have hnot_w : ¬ ([AB.b, AB.b, AB.b] <+: w) :=
    not_prefix_bbb_append_of_getLast_a hlast hnot
  have hbbb_zero : (FPS.single [AB.b, AB.b, AB.b] (1 : ℤ) * aLayer Q r).coeff w = 0 := by
    rw [FPS.single_mul_coeff, ite_eq_right hnot_w]
  rw [hbbb_zero, zero_sub, aLayer_coeff, ite_eq_left haw] at hlay
  have hP_row : (aLayer P r * (FPS.single [AB.b] 1 - 1)).coeff w =
      (if k = 0 then 0 else P.coeff (pref ++ List.replicate (k - 1) AB.b)) -
        P.coeff w := by
    rw [mul_sub, mul_one, sub_coeff, aLayer_coeff, ite_eq_left haw]
    congr 1
    cases k with
    | zero =>
      have hw_eq : w = pref := by simp [w]
      have hnsuf : ¬ ([AB.b] <:+ pref) := by
        rintro ⟨p, hp⟩
        have hl := congrArg List.getLast? hp
        rw [List.getLast?_append_of_ne_nil _ (by simp), hlast] at hl
        simp at hl
      rw [FPS.mul_single_coeff, hw_eq, ite_eq_right hnsuf, ite_eq_left rfl]
    | succ k' =>
      have hw_eq : w = (pref ++ List.replicate k' AB.b) ++ [AB.b] := by
        simp [w, List.replicate_succ', List.append_assoc]
      rw [hw_eq, FPS.mul_single_append_coeff, mul_one, aLayer_coeff]
      have ha' : aCount (pref ++ List.replicate k' AB.b) = r := by
        rw [aCount_append, hap]
        simp [aCount, List.count_replicate]
      rw [ite_eq_left ha', ite_eq_right (Nat.succ_ne_zero k'), Nat.add_sub_cancel]
  rw [hP_row] at hlay
  change (FPS.char C : FPS AB ℤ).coeff w = _ + (forcingLayer P Q r).coeff w at hlay
  rw [hlay, sub_coeff, aLayer_coeff, ite_eq_left haw]
  dsimp [w]
  ring

end RankRAAlgebra

section PureAAndBaseCollisions

private theorem check_a2_X2_fail :
    verifyUDFail (List.replicate 2 AB.a :: X2) [2] [1, 0] = true := by decide +kernel

private theorem check_a3_X2_fail :
    verifyUDFail (List.replicate 3 AB.a :: X2) [10] [9, 0] = true := by decide +kernel

private theorem check_a4_X2_fail :
    verifyUDFail (List.replicate 4 AB.a :: X2) [12] [0, 9] = true := by decide +kernel

private theorem isCode_subset_here {A : Type*} {C D : Set (List A)} (hD : IsCode D) (hsub : C ⊆ D) :
    IsCode C :=
  ⟨fun _ hx => hD.ne_nil (hsub hx),
   fun _ _ h₁ h₂ hflat =>
     hD.unique (fun x hx => hsub (h₁ x hx)) (fun y hy => hsub (h₂ y hy)) hflat⟩

private theorem pure_a_not_mem_X2 {C : Set (List AB)} (hC : IsCode C)
    (hX2 : ∀ w ∈ X2, w ∈ C) {r : ℕ} (hr : r = 2 ∨ r = 3 ∨ r = 4) :
    List.replicate r AB.a ∉ C := by
  intro hmem
  have hsub : ({w | w ∈ List.replicate r AB.a :: X2} : Set (List AB)) ⊆ C := by
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hwX
    · exact hmem
    · exact hX2 _ hwX
  have hcode := isCode_subset_here hC hsub
  rcases hr with rfl | rfl | rfl
  · exact not_isCode_of_verifyUDFail check_a2_X2_fail hcode
  · exact not_isCode_of_verifyUDFail check_a3_X2_fail hcode
  · exact not_isCode_of_verifyUDFail check_a4_X2_fail hcode

def rank5Base : List (List AB) :=
  X2 ++ [[AB.b, AB.b, AB.b], [AB.b, AB.a], [AB.b, AB.b, AB.b, AB.a, AB.b]]

private theorem check_r5_bbbaaaaba :
    verifyUDFail ([AB.b, AB.b, AB.b, AB.a, AB.a, AB.a, AB.a, AB.b, AB.a] :: rank5Base)
      [14, 7, 9] [0, 7] = true := by decide +kernel

private theorem check_r5_aaaaba_abab :
    verifyUDFail ([AB.a, AB.a, AB.a, AB.a, AB.b, AB.a] ::
      [AB.a, AB.b, AB.a, AB.b] :: rank5Base) [0, 10] [9, 8] = true := by decide +kernel

private theorem check_r5_aaaaba_ababb :
    verifyUDFail ([AB.a, AB.a, AB.a, AB.a, AB.b, AB.a] ::
      [AB.a, AB.b, AB.a, AB.b, AB.b] :: rank5Base) [0, 10] [9, 8] = true := by decide +kernel

private theorem check_r5_aaaabab_abab :
    verifyUDFail ([AB.a, AB.a, AB.a, AB.a, AB.b, AB.a, AB.b] ::
      [AB.a, AB.b, AB.a, AB.b] :: rank5Base) [10, 0] [11, 1] = true := by decide +kernel

private theorem check_r5_aaaabab_ababb :
    verifyUDFail ([AB.a, AB.a, AB.a, AB.a, AB.b, AB.a, AB.b] ::
      [AB.a, AB.b, AB.a, AB.b, AB.b] :: rank5Base) [11, 1, 10] [10, 0, 2, 8] = true := by
  decide +kernel

private theorem check_r5_aaaababb_abab :
    verifyUDFail ([AB.a, AB.a, AB.a, AB.a, AB.b, AB.a, AB.b, AB.b] ::
      [AB.a, AB.b, AB.a, AB.b] :: rank5Base) [10, 0, 10] [11, 1, 2, 8] = true := by
  decide +kernel

private theorem check_r5_aaaababb_ababb :
    verifyUDFail ([AB.a, AB.a, AB.a, AB.a, AB.b, AB.a, AB.b, AB.b] ::
      [AB.a, AB.b, AB.a, AB.b, AB.b] :: rank5Base) [10, 0] [11, 1] = true := by decide +kernel

end PureAAndBaseCollisions

section LayerArithmetic

abbrev Layer := List (List AB × ℤ)

def layerCoeff : Layer → List AB → ℤ
  | [], _ => 0
  | (u, c) :: rest, w => (if u == w then c else 0) + layerCoeff rest w

noncomputable def evalLayer (L : Layer) : FPS AB ℤ :=
  (L.map fun p => FPS.single p.1 p.2).sum

noncomputable def evalQLayer (L : List (List AB)) : FPS AB ℤ :=
  (L.map fun w => FPS.single w (1 : ℤ)).sum

@[simp]
theorem evalLayer_nil : evalLayer [] = 0 := by
  simp [evalLayer]

@[simp]
theorem evalLayer_cons (p : List AB × ℤ) (L : Layer) :
    evalLayer (p :: L) = FPS.single p.1 p.2 + evalLayer L := by
  simp [evalLayer]

theorem evalLayer_append (L1 L2 : Layer) :
    evalLayer (L1 ++ L2) = evalLayer L1 + evalLayer L2 := by
  simp [evalLayer]

theorem evalLayer_coeff (L : Layer) (w : List AB) :
    (evalLayer L).coeff w = layerCoeff L w := by
  induction L with
  | nil => simp [layerCoeff]
  | cons p rest ih =>
    rw [evalLayer_cons, add_coeff, ih, layerCoeff]
    by_cases h : p.1 = w
    · subst h; simp
    · simp [h, Ne.symm h]

theorem evalLayer_eq_of_layerCoeff_eq {L1 L2 : Layer}
    (h : ∀ w, layerCoeff L1 w = layerCoeff L2 w) :
    evalLayer L1 = evalLayer L2 := by
  ext w
  rw [evalLayer_coeff, evalLayer_coeff, h w]

theorem evalQLayer_eq_evalLayer (L : List (List AB)) :
    evalQLayer L = evalLayer (L.map (·, (1 : ℤ))) := by
  simp [evalQLayer, evalLayer, Function.comp_def]

theorem layerCoeff_append (L1 L2 : Layer) (w : List AB) :
    layerCoeff (L1 ++ L2) w = layerCoeff L1 w + layerCoeff L2 w := by
  rw [← evalLayer_coeff, ← evalLayer_coeff, ← evalLayer_coeff, evalLayer_append, add_coeff]

theorem layerCoeff_map_one_of_nodup {L : List (List AB)} (hn : L.Nodup) (w : List AB) :
    layerCoeff (L.map (·, (1 : ℤ))) w = if w ∈ L then 1 else 0 := by
  induction L with
  | nil => simp [layerCoeff]
  | cons x xs ih =>
    rw [List.nodup_cons] at hn
    simp only [List.map_cons, layerCoeff, ih hn.2, List.mem_cons]
    by_cases hxw : x = w
    · subst hxw
      simp [hn.1]
    · simp [hxw, Ne.symm hxw]

theorem layerCoeff_map_neg_one_of_nodup {L : List (List AB)} (hn : L.Nodup) (w : List AB) :
    layerCoeff (L.map (·, (-1 : ℤ))) w = if w ∈ L then -1 else 0 := by
  induction L with
  | nil => simp [layerCoeff]
  | cons x xs ih =>
    rw [List.nodup_cons] at hn
    simp only [List.map_cons, layerCoeff, ih hn.2, List.mem_cons]
    by_cases hxw : x = w
    · subst hxw
      simp [hn.1]
    · simp [hxw, Ne.symm hxw]

theorem evalQLayer_eq_neg_evalLayer {L : List (List AB)} (hn : L.Nodup) :
    -evalQLayer L = evalLayer (L.map (·, (-1 : ℤ))) := by
  ext w
  rw [neg_coeff, evalQLayer_eq_evalLayer, evalLayer_coeff, evalLayer_coeff,
    layerCoeff_map_one_of_nodup hn, layerCoeff_map_neg_one_of_nodup hn]
  split_ifs <;> norm_num

def addCoeff (acc : Layer) (p : List AB × ℤ) : Layer :=
  if p.2 == 0 then acc else
  match acc with
  | [] => [p]
  | (u, c) :: rest =>
    if u == p.1 then
      if c + p.2 == 0 then rest else (u, c + p.2) :: rest
    else (u, c) :: addCoeff rest p

def normalizeLayer (L : Layer) : Layer :=
  L.foldl addCoeff []

theorem layerCoeff_addCoeff (acc : Layer) (p : List AB × ℤ) (w : List AB) :
    layerCoeff (addCoeff acc p) w = layerCoeff acc w + (if p.1 == w then p.2 else 0) := by
  induction acc with
  | nil =>
    dsimp [addCoeff]
    by_cases hp0 : p.2 = 0
    · simp [hp0, layerCoeff]
    · simp [hp0, layerCoeff]
  | cons hd tl ih =>
    rcases hd with ⟨u, c⟩
    dsimp [addCoeff]
    by_cases hp0 : p.2 = 0
    · simp [hp0]
    · simp only [beq_iff_eq, hp0, ↓reduceIte]
      by_cases hup : u = p.1
      · rw [hup]
        simp only [↓reduceIte]
        by_cases hsum : c + p.2 = 0
        · simp only [hsum, ↓reduceIte, layerCoeff]
          by_cases hpw : p.1 = w
          · rw [hpw]; simp; omega
          · simp [hpw]
        · simp only [hsum, ↓reduceIte, layerCoeff]
          by_cases hpw : p.1 = w
          · rw [hpw]; simp; omega
          · simp [hpw]
      · simp only [hup, ↓reduceIte, layerCoeff, ih]
        by_cases hpw : p.1 = w
        · simp [hpw]; ring
        · simp [hpw]

private theorem layerCoeff_foldl_addCoeff (L acc : Layer) (w : List AB) :
    layerCoeff (L.foldl addCoeff acc) w = layerCoeff acc w + layerCoeff L w := by
  induction L generalizing acc with
  | nil => simp [layerCoeff]
  | cons p rest ih =>
    simp only [List.foldl_cons, ih, layerCoeff_addCoeff, layerCoeff]
    omega

theorem layerCoeff_normalizeLayer (L : Layer) (w : List AB) :
    layerCoeff (normalizeLayer L) w = layerCoeff L w := by
  simp [normalizeLayer, layerCoeff_foldl_addCoeff, layerCoeff]

theorem evalLayer_normalizeLayer (L : Layer) :
    evalLayer (normalizeLayer L) = evalLayer L :=
  evalLayer_eq_of_layerCoeff_eq (layerCoeff_normalizeLayer L)

theorem mem_addCoeff_fst {acc : Layer} {p : List AB × ℤ} {w : List AB}
    (hw : w ∈ (addCoeff acc p).map Prod.fst) :
    w ∈ acc.map Prod.fst ∨ w = p.1 := by
  induction acc with
  | nil =>
    dsimp [addCoeff] at hw
    by_cases hp0 : p.2 = 0
    · simp [hp0] at hw
    · simp [hp0] at hw
      exact Or.inr hw
  | cons hd tl ih =>
    rcases hd with ⟨u, c⟩
    dsimp [addCoeff] at hw
    by_cases hp0 : p.2 = 0
    · simp only [hp0] at hw
      exact Or.inl hw
    · simp only [beq_iff_eq, hp0, ↓reduceIte] at hw
      by_cases hup : u = p.1
      · rw [hup] at hw
        simp only [↓reduceIte] at hw
        by_cases hsum : c + p.2 = 0
        · simp only [hsum, ↓reduceIte] at hw
          exact Or.inl (List.mem_cons_of_mem u hw)
        · simp only [hsum, ↓reduceIte, List.map_cons, List.mem_cons] at hw
          rcases hw with rfl | hw'
          · exact Or.inr rfl
          · exact Or.inl (List.mem_cons_of_mem u hw')
      · simp only [hup, ↓reduceIte, List.map_cons, List.mem_cons] at hw
        rcases hw with rfl | hw'
        · exact Or.inl (List.mem_cons_self)
        · rcases ih hw' with htl | rfl
          · exact Or.inl (List.mem_cons_of_mem u htl)
          · exact Or.inr rfl

theorem mem_normalizeLayer_fst_eq_zero_of_not_mem {L : Layer} {w : List AB}
    (hnot : w ∉ (normalizeLayer L).map Prod.fst) :
    layerCoeff (normalizeLayer L) w = 0 := by
  have hmem : ∀ L' : Layer, w ∉ L'.map Prod.fst → layerCoeff L' w = 0 := by
    intro L' h
    induction L' with
    | nil => simp [layerCoeff]
    | cons p rest ih =>
      simp only [List.map_cons, List.mem_cons, not_or] at h
      simp only [layerCoeff, ih h.2]
      have hne : (p.1 == w) = false := beq_false_of_ne (Ne.symm h.1)
      simp [hne]
  exact hmem _ hnot

def mulLayer (L1 L2 : Layer) (mid : List AB) (sign : ℤ) : Layer :=
  L1.flatMap fun (u, a) => L2.map fun (v, b) => (u ++ mid ++ v, sign * a * b)

private theorem evalLayer_mul_single (u : List AB) (a : ℤ) (L2 : Layer) (mid : List AB) (sign : ℤ) :
    evalLayer (L2.map fun (v, b) => (u ++ mid ++ v, sign * a * b)) =
      sign • (FPS.single u a * FPS.single mid 1 * evalLayer L2) := by
  induction L2 with
  | nil => simp [evalLayer]
  | cons p rest ih =>
    rcases p with ⟨v, b⟩
    rw [List.map_cons, evalLayer_cons, evalLayer_cons, mul_add, smul_add, ih]
    congr 1
    rw [FPS.single_mul_single, FPS.single_mul_single, mul_one, FPS.smul_single]
    congr 1
    ring

theorem evalLayer_mulLayer (L1 L2 : Layer) (mid : List AB) (sign : ℤ) :
    evalLayer (mulLayer L1 L2 mid sign) =
      sign • (evalLayer L1 * FPS.single mid 1 * evalLayer L2) := by
  induction L1 with
  | nil => simp [mulLayer]
  | cons p rest ih =>
    rcases p with ⟨u, a⟩
    simp only [mulLayer, List.flatMap_cons, evalLayer_append, evalLayer_cons, add_mul, smul_add]
    change evalLayer (L2.map fun (v, b) => (u ++ mid ++ v, sign * a * b)) +
        evalLayer (mulLayer rest L2 mid sign) = _
    rw [evalLayer_mul_single, ih]

def computeFr (r : ℕ) (ps : List Layer) (qs : List (List (List AB))) : Layer :=
  let aTerms := (List.range r).flatMap fun i =>
    mulLayer (ps.getD i []) ((qs.getD (r - 1 - i) []).map (·, 1)) [AB.a] 1
  let bTerms := (List.range (r - 1)).flatMap fun j =>
    let i := j + 1
    let qi := (qs.getD (r - i) []).map (·, 1)
    mulLayer (ps.getD i []) qi [AB.b] 1 ++ mulLayer (ps.getD i []) qi [] (-1)
  aTerms ++ bTerms

private theorem evalLayer_flatMap {α : Type*} (xs : List α) (f : α → Layer) :
    evalLayer (xs.flatMap f) = (xs.map (fun x => evalLayer (f x))).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [evalLayer_append, ih]

private theorem list_sum_range_eq_finset {r : ℕ} (f : ℕ → FPS AB ℤ) :
    ((List.range r).map f).sum = ∑ i ∈ Finset.range r, f i := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      ih, Finset.sum_range_succ]

theorem evalLayer_computeFr {P Q : FPS AB ℤ} {r : ℕ} (hr : 1 ≤ r)
    {ps : List Layer} {qs : List (List (List AB))}
    (hps : ps.length = r) (hqs : qs.length = r)
    (hPe : ∀ i (_hi : i < r), aLayer P i = evalLayer (ps[i]!))
    (hQe : ∀ i (_hi : i < r), aLayer Q i = evalQLayer (qs[i]!)) :
    evalLayer (computeFr r ps qs) = forcingLayer P Q r := by
  have hp_get : ∀ i (hi : i < r), evalLayer (ps.getD i []) = aLayer P i := by
    intro i hi
    have hlt : i < ps.length := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
    symm
    simpa [hlt] using hPe i hi
  have hq_get : ∀ i (hi : i < r), evalLayer ((qs.getD i []).map (·, (1 : ℤ))) = aLayer Q i := by
    intro i hi
    have hlt : i < qs.length := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, ← evalQLayer_eq_evalLayer]
    symm
    simpa [hlt] using hQe i hi
  rw [computeFr, evalLayer_append, evalLayer_flatMap, evalLayer_flatMap]
  rw [forcingLayer]
  congr 1
  · rw [list_sum_range_eq_finset]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [evalLayer_mulLayer, one_smul, hp_get i hi, hq_get (r - 1 - i) (by omega)]
  · rw [list_sum_range_eq_finset]
    have hico_eq : Finset.Ico 1 r = (Finset.range (r - 1)).map
        ⟨fun j => j + 1, fun _ _ h => Nat.succ.inj h⟩ := by
      ext x
      simp only [Finset.mem_Ico, Finset.mem_map, Finset.mem_range]
      constructor
      · intro ⟨hx1, hx2⟩; refine ⟨x - 1, by omega, ?_⟩; change (x - 1) + 1 = x; omega
      · rintro ⟨y, hy, h⟩; change y + 1 = x at h; omega
    rw [hico_eq, Finset.sum_map]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    dsimp [Function.comp_def]
    rw [evalLayer_append, evalLayer_mulLayer, evalLayer_mulLayer, one_smul, neg_one_smul,
      hp_get (j + 1) (by omega), hq_get (r - (j + 1)) (by omega)]
    change aLayer P (j + 1) * FPS.single [AB.b] 1 * aLayer Q (r - (j + 1)) +
        -(aLayer P (j + 1) * FPS.single [] 1 * aLayer Q (r - (j + 1))) =
      aLayer P (j + 1) * (FPS.single [AB.b] 1 - 1) * aLayer Q (r - (j + 1))
    rw [FPS.single_nil_one, mul_one, mul_sub, mul_one, sub_mul, sub_eq_add_neg]

end LayerArithmetic

section SplitLastA

def splitLastA : List AB → List AB × ℕ
  | [] => ([], 0)
  | AB.a :: rest =>
    let pk := splitLastA rest
    if pk.1.isEmpty then ([AB.a], pk.2) else (AB.a :: pk.1, pk.2)
  | AB.b :: rest =>
    let pk := splitLastA rest
    if pk.1.isEmpty then ([], pk.2 + 1) else (AB.b :: pk.1, pk.2)

private theorem splitLastA_aCount_zero {w : List AB} (hw : aCount w = 0) :
    splitLastA w = ([], w.length) := by
  induction w with
  | nil => rfl
  | cons c rest ih =>
    cases c with
    | a => simp [aCount] at hw
    | b =>
      simp only [aCount_cons_b] at hw
      simp [splitLastA, ih hw]

theorem splitLastA_of_aCount_pos {w : List AB} (hw : 0 < aCount w) :
    (splitLastA w).1 ≠ [] ∧
    w = (splitLastA w).1 ++ List.replicate (splitLastA w).2 AB.b ∧
    (splitLastA w).1.getLast? = some AB.a ∧
    aCount (splitLastA w).1 = aCount w := by
  induction w with
  | nil => simp at hw
  | cons c rest ih =>
    cases c with
    | a =>
      simp only [aCount_cons_a] at hw
      by_cases hr : aCount rest = 0
      · have hrep := (aCount_eq_zero_iff rest).mp hr
        have hs := splitLastA_aCount_zero hr
        simp only [splitLastA, hs, List.isEmpty_nil, ↓reduceIte]
        refine ⟨by simp, ?_, rfl, by simp [aCount_cons_a, hr]⟩
        rw [List.singleton_append, ← hrep]
      · obtain ⟨hne, hdecomp, hlast, hcnt⟩ := ih (by omega)
        have his : (splitLastA rest).1.isEmpty = false := List.isEmpty_eq_false_iff.mpr hne
        simp only [splitLastA, his, Bool.false_eq_true, ↓reduceIte]
        refine ⟨by simp, ?_, ?_, ?_⟩
        · conv_lhs => rw [hdecomp]
          rfl
        · cases hsp : (splitLastA rest).1 with
          | nil => exact absurd hsp hne
          | cons d ds => simpa [hsp] using hlast
        · simp [aCount_cons_a, hcnt]
    | b =>
      simp only [aCount_cons_b] at hw
      obtain ⟨hne, hdecomp, hlast, hcnt⟩ := ih hw
      have his : (splitLastA rest).1.isEmpty = false := List.isEmpty_eq_false_iff.mpr hne
      simp only [splitLastA, his, Bool.false_eq_true, ↓reduceIte]
      refine ⟨by simp, ?_, ?_, ?_⟩
      · conv_lhs => rw [hdecomp]
        rfl
      · cases hsp : (splitLastA rest).1 with
        | nil => exact absurd hsp hne
        | cons d ds => simpa [hsp] using hlast
      · simp [aCount_cons_b, hcnt]

theorem splitLastA_append_replicate_b {pref : List AB} (hlast : pref.getLast? = some AB.a)
    (k : ℕ) :
    splitLastA (pref ++ List.replicate k AB.b) = (pref, k) := by
  induction pref with
  | nil => simp at hlast
  | cons c rest ih =>
    cases rest with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      subst hlast
      have hs := splitLastA_aCount_zero (w := List.replicate k AB.b)
        (by simp [aCount, List.count_replicate])
      simp [splitLastA, hs]
    | cons d rest' =>
      have hlast' : (d :: rest').getLast? = some AB.a := by
        simpa using hlast
      have ih' := ih hlast'
      have his : (d :: rest').isEmpty = false := rfl
      rw [List.cons_append]
      cases c <;> (dsimp only [splitLastA]; rw [ih']; simp [his])

end SplitLastA

section EliminationChecker

structure RankState where
  pLayers : List Layer
  qLayers : List (List (List AB))
  knownC  : List (List AB)
  deriving Repr

inductive QBranchCert where
  | fail (xs ys : List ℕ)
  | expand (rowWits : List (List AB × List (ℕ × List ℕ × List ℕ)))
  deriving Repr

structure StepCert where
  qPruned   : List (List AB × List ℕ × List ℕ)
  qBranches : List QBranchCert
  deriving Repr

def qDomain (r : ℕ) : List (List AB) :=
  List.replicate r AB.a ::
    (List.range (r + 1)).map fun k =>
      List.replicate k AB.a ++ [AB.b] ++ List.replicate (r - k) AB.a

def combSublistsAll {α : Type*} (xs : List α) : List (List α) :=
  (List.range (xs.length + 1)).flatMap fun k => combSublists k xs

def dedupWords (xs : List (List AB)) : List (List AB) :=
  xs.foldl (fun acc x => if x ∈ acc then acc else acc ++ [x]) []

def extendKnown (base extras : List (List AB)) : List (List AB) :=
  extras.foldl (fun acc x => if x ∈ acc then acc else acc ++ [x]) base

def rowCoeffAt (resVals : List ℤ) (pos : List ℕ) : ℕ → ℤ
  | 0 => resVals.getD 0 0 - (if 0 ∈ pos then 1 else 0)
  | k + 1 => rowCoeffAt resVals pos k + resVals.getD (k + 1) 0 - (if k + 1 ∈ pos then 1 else 0)

def buildPRow (pref : List AB) (resVals : List ℤ) (pos : List ℕ) : Layer :=
  ((List.range resVals.length).map fun k =>
    (pref ++ List.replicate k AB.b, rowCoeffAt resVals pos k)).filter fun p => p.2 != 0

def rowOptValid (pb : ℕ) (resVals : List ℤ) (pos : List ℕ) : Bool :=
  (List.range resVals.length).all fun k =>
    let c := rowCoeffAt resVals pos k
    if pb ≤ 2 then
      if 2 - pb < k then c == 0
      else if k == 2 - pb then c == 0 || c == 1
      else true
    else c == 0

def algRowOpts (pref : List AB) (resNorm : Layer) (required : List (List AB)) :
    List (Layer × List (List AB) × List ℕ) :=
  let pb := bCount pref
  let len := 5 - pb
  let dom := (List.range len).map fun k => pref ++ List.replicate k AB.b
  let resVals := dom.map fun w => layerCoeff resNorm w
  let tot := resVals.sum
  let mustK := (List.range len).filter fun k => dom.getD k [] ∈ required
  let availK := (List.range len).filter fun k => 0 < pb + k
  if !(mustK.all (· ∈ availK)) || tot < (mustK.length : ℤ) || (availK.length : ℤ) < tot then
    []
  else
    let exList := combSublists (tot.toNat - mustK.length) (availK.filter (· ∉ mustK))
    exList.filterMap fun ex =>
      let pos := mustK ++ ex
      if rowOptValid pb resVals pos then
        some (buildPRow pref resVals pos, pos.map (dom.getD · []), pos)
      else none

def processRow (acc : List (List AB)) (resNorm : Layer) (required : List (List AB))
    (pref : List AB) (wits : List (ℕ × List ℕ × List ℕ)) :
    Option (List (Layer × List (List AB))) :=
  let pb := bCount pref
  let dom := (List.range (5 - pb)).map fun k => pref ++ List.replicate k AB.b
  if !(wits.all fun (k, xs, ys) => k < 5 - pb && verifyUDFail (dom.getD k [] :: acc) xs ys) then
    none
  else
    let badK := wits.map Prod.fst
    let opts := algRowOpts pref resNorm required
    let valid := opts.filter fun (_, _, pos) => badK.all (· ∉ pos)
    some (valid.map fun (p, c, _) => (p, c))

def prodList {α : Type*} : List (List α) → List (List α)
  | [] => [[]]
  | xs :: xss => xs.flatMap fun x => (prodList xss).map (x :: ·)

def topWordsStep (allP : List Layer) (allQ : List (List (List AB))) : List (List AB) :=
  let topP := allP.flatMap fun L =>
    (L.filter fun p => bCount p.1 == 2 && layerCoeff L p.1 == 1).map Prod.fst
  let topQ := allQ.flatMap fun L => L.filter fun v => bCount v == 1
  topP.flatMap fun u => topQ.map fun v => u ++ [AB.b] ++ v

def expandBranch (r : ℕ) (st : RankState) (qCand : List (List AB))
    (rowWits : List (List AB × List (ℕ × List ℕ × List ℕ))) :
    Option (List RankState) :=
  let qCode := qCand.map fun u => [AB.b, AB.b, AB.b] ++ u
  let acc := qCode ++ st.knownC
  let fr := computeFr r st.pLayers st.qLayers
  let resNorm := normalizeLayer (fr ++ qCand.map (·, -1))
  let required := st.knownC.filter fun w => aCount w == r && !([AB.b, AB.b, AB.b] <+: w)
  let rawWords := (resNorm.map Prod.fst) ++ required
  let activePrefs := dedupWords (rawWords.map fun w => (splitLastA w).1)
  if !(activePrefs.all fun p => bCount p ≤ 4 && aCount p == r &&
      !([AB.b, AB.b, AB.b] <+: p) && p.getLast? == some AB.a) then
    none
  else if rowWits.map Prod.fst != activePrefs then
    none
  else do
    let optsPerRow ← (activePrefs.zip (rowWits.map Prod.snd)).mapM fun (pref, wits) =>
      processRow acc resNorm required pref wits
    let choices := prodList optsPerRow
    return choices.map fun rc =>
      let pNew := rc.flatMap Prod.fst
      let cNew := rc.flatMap Prod.snd
      let allP := st.pLayers ++ [pNew]
      let allQ := st.qLayers ++ [qCand]
      let tops := topWordsStep allP allQ
      let newKnown := extendKnown st.knownC (qCode ++ cNew ++ tops)
      ⟨allP, allQ, newKnown⟩

def advanceState (r : ℕ) (st : RankState) (cert : StepCert) : Option (List RankState) :=
  if !(cert.qPruned.all fun (u, xs, ys) =>
      verifyUDFail (([AB.b, AB.b, AB.b] ++ u) :: st.knownC) xs ys) then
    none
  else
    let qDom := qDomain r
    let qMust := qDom.filter fun u => ([AB.b, AB.b, AB.b] ++ u) ∈ st.knownC
    let qMay := qDom.filter fun u => !(cert.qPruned.any fun p => p.1 == u)
    let qOpt := qMay.filter fun u => u ∉ qMust
    let qSubs := combSublistsAll qOpt
    if qSubs.length != cert.qBranches.length then
      none
    else do
      let childLists ← (qSubs.zip cert.qBranches).mapM fun (extra, branch) =>
        let qCand := qDom.filter fun u => u ∈ qMust || u ∈ extra
        let qCode := qCand.map fun u => [AB.b, AB.b, AB.b] ++ u
        let acc := qCode ++ st.knownC
        match branch with
        | .fail xs ys =>
          if verifyUDFail acc xs ys then some [] else none
        | .expand rowWits =>
          expandBranch r st qCand rowWits
      return childLists.flatten

def advanceAll (r : ℕ) (states : List RankState) (certs : List StepCert) :
    Option (List RankState) :=
  if states.length != certs.length then none
  else do
    let lists ← (states.zip certs).mapM fun (st, c) => advanceState r st c
    return lists.flatten

def checkRank5Kill (st : RankState) : Bool :=
  st.pLayers.length == 5 &&
  st.qLayers.length == 5 &&
  (let fr5 := computeFr 5 st.pLayers st.qLayers
   layerCoeff fr5 [AB.a, AB.a, AB.a, AB.a, AB.b, AB.a] == 0 &&
   layerCoeff fr5 [AB.a, AB.a, AB.a, AB.a, AB.b, AB.a, AB.b] == 1 &&
   layerCoeff fr5 [AB.a, AB.a, AB.a, AB.a, AB.b, AB.a, AB.b, AB.b] == 0) &&
  ([AB.a, AB.b, AB.a, AB.b] ∈ st.knownC || [AB.a, AB.b, AB.a, AB.b, AB.b] ∈ st.knownC) &&
  rank5Base.all (· ∈ st.knownC)

def runChain (init : RankState) (c2 c3 c4 : List StepCert) : Bool :=
  match advanceAll 2 [init] c2 with
  | none => false
  | some s2 => match advanceAll 3 s2 c3 with
    | none => false
    | some s3 => match advanceAll 4 s3 c4 with
      | none => false
      | some s4 => s4.all checkRank5Kill

end EliminationChecker

section Soundness

def StateSound (C : Set (List AB)) (P Q : FPS AB ℤ) (r : ℕ) (st : RankState) : Prop :=
  st.pLayers.length = r + 1 ∧
  st.qLayers.length = r + 1 ∧
  (∀ i, i ≤ r → aLayer P i = evalLayer (st.pLayers[i]!)) ∧
  (∀ i, i ≤ r → aLayer Q i = evalQLayer (st.qLayers[i]!)) ∧
  (∀ w ∈ st.knownC, w ∈ C)

private theorem mem_of_mem_mapM {α β : Type*} {f : α → Option β} {xs : List α} {ys : List β}
    (h : xs.mapM f = some ys) {x : α} (hx : x ∈ xs) : ∃ y, f x = some y ∧ y ∈ ys := by
  induction xs generalizing ys with
  | nil => simp at hx
  | cons a rest ih =>
    simp only [List.mapM_cons, Option.pure_def, Option.bind_eq_bind] at h
    cases ha : f a with
    | none => simp [ha] at h
    | some y =>
      simp only [ha, Option.bind_some] at h
      cases hr : rest.mapM f with
      | none => simp [hr] at h
      | some ys' =>
        simp only [hr, Option.bind_some, Option.some.injEq] at h
        subst h
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact ⟨y, ha, List.mem_cons_self⟩
        · obtain ⟨y', hy', hmem⟩ := ih hr hx'
          exact ⟨y', hy', List.mem_cons_of_mem y hmem⟩

private theorem mem_fst_of_layerCoeff_ne_zero {L : Layer} {w : List AB}
    (hnz : layerCoeff L w ≠ 0) : w ∈ L.map Prod.fst := by
  induction L with
  | nil => simp [layerCoeff] at hnz
  | cons q qs ih =>
    simp only [layerCoeff] at hnz
    rw [List.map_cons, List.mem_cons]
    by_cases hq : q.1 = w
    · exact Or.inl hq.symm
    · have hne : (q.1 == w) = false := beq_false_of_ne hq
      rw [hne] at hnz
      simp only [Bool.false_eq_true, ↓reduceIte, zero_add] at hnz
      exact Or.inr (ih hnz)

private theorem coeff_evalQLayer_nonneg (L : List (List AB)) (v : List AB) :
    0 ≤ (evalQLayer L).coeff v := by
  induction L with
  | nil => simp [evalQLayer]
  | cons y ys ih =>
    simp only [evalQLayer, List.map_cons, List.sum_cons, add_coeff]
    have hs : 0 ≤ (FPS.single y (1 : ℤ)).coeff v := by
      rw [FPS.single_coeff]
      split_ifs <;> omega
    change 0 ≤ (FPS.single y (1 : ℤ)).coeff v + (evalQLayer ys).coeff v
    omega

private theorem coeff_evalQLayer_ge_one {L : List (List AB)} {v : List AB} (hv : v ∈ L) :
    1 ≤ (evalQLayer L).coeff v := by
  induction L with
  | nil => simp at hv
  | cons x xs ih =>
    simp only [evalQLayer, List.map_cons, List.sum_cons, add_coeff]
    have hnn := coeff_evalQLayer_nonneg xs v
    rcases List.mem_cons.mp hv with rfl | hxs
    · simp only [FPS.single_coeff_self]
      change 1 ≤ 1 + (evalQLayer xs).coeff v
      omega
    · have hs : 0 ≤ (FPS.single x (1 : ℤ)).coeff v := by
        rw [FPS.single_coeff]
        split_ifs <;> omega
      have ih' := ih hxs
      change 1 ≤ (FPS.single x (1 : ℤ)).coeff v + (evalQLayer xs).coeff v
      omega

private theorem filter_sublist_filter_of_imp {α : Type*} {p q : α → Bool} (L : List α)
    (h : ∀ x ∈ L, p x = true → q x = true) : (L.filter p).Sublist (L.filter q) := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    have ih' := ih fun y hy => h y (List.mem_cons_of_mem x hy)
    by_cases hp : p x = true
    · have hq : q x = true := h x List.mem_cons_self hp
      simp only [List.filter_cons, hp, hq, ↓reduceIte]
      exact List.Sublist.cons_cons _ ih'
    · have hp' : p x = false := Bool.eq_false_iff.mpr hp
      simp only [List.filter_cons, hp', Bool.false_eq_true, ↓reduceIte]
      by_cases hq : q x = true
      · simp only [hq, ↓reduceIte]; exact List.Sublist.cons _ ih'
      · have hq' : q x = false := Bool.eq_false_iff.mpr hq
        simp only [hq', Bool.false_eq_true, ↓reduceIte]; exact ih'

private theorem map_fst_zip_of_eq {α β : Type*} (xs : List α) (ys : List β)
    (h : xs.length = ys.length) : (xs.zip ys).map Prod.fst = xs := by
  induction xs generalizing ys with
  | nil => simp
  | cons a as ih =>
    cases ys with
    | nil => simp at h
    | cons b bs => simp [ih bs (by simpa using h)]

private theorem mem_dedupWords_iff {xs : List (List AB)} {w : List AB} :
    w ∈ dedupWords xs ↔ w ∈ xs := by
  have hfold : ∀ (l acc : List (List AB)), w ∈ l.foldl (fun a x => if x ∈ a then a else a ++ [x]) acc ↔
      w ∈ acc ∨ w ∈ l := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons x xs ih =>
      intro acc
      simp only [List.foldl_cons, ih]
      by_cases hx : x ∈ acc
      · simp only [hx, ↓reduceIte]
        constructor
        · rintro (h | h)
          · exact Or.inl h
          · exact Or.inr (List.mem_cons_of_mem x h)
        · rintro (h | h)
          · exact Or.inl h
          · rcases List.mem_cons.mp h with rfl | hx'
            · exact Or.inl hx
            · exact Or.inr hx'
      · simp [hx, or_assoc]
  simpa [dedupWords] using hfold xs []

private theorem dedupWords_nodup (xs : List (List AB)) : (dedupWords xs).Nodup := by
  have hfold : ∀ (l acc : List (List AB)), acc.Nodup →
      (l.foldl (fun a x => if x ∈ a then a else a ++ [x]) acc).Nodup := by
    intro l
    induction l with
    | nil => intro acc ha; exact ha
    | cons x xs ih =>
      intro acc ha
      simp only [List.foldl_cons]
      by_cases hx : x ∈ acc
      · rw [ite_eq_left hx]; exact ih acc ha
      · rw [ite_eq_right hx]
        apply ih
        rw [List.nodup_append]
        refine ⟨ha, List.nodup_singleton x, fun y hy1 z hy2 h => ?_⟩
        rw [List.mem_singleton] at hy2
        subst hy2
        subst h
        exact hx hy1
  exact hfold xs [] List.nodup_nil

private theorem mem_extendKnown {base extras : List (List AB)} {w : List AB} :
    w ∈ extendKnown base extras ↔ w ∈ base ∨ w ∈ extras := by
  have hfold : ∀ (l acc : List (List AB)), w ∈ l.foldl (fun a x => if x ∈ a then a else a ++ [x]) acc ↔
      w ∈ acc ∨ w ∈ l := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons x xs ih =>
      intro acc
      simp only [List.foldl_cons, ih]
      by_cases hx : x ∈ acc
      · simp only [hx, ↓reduceIte]
        constructor
        · rintro (h | h)
          · exact Or.inl h
          · exact Or.inr (List.mem_cons_of_mem x h)
        · rintro (h | h)
          · exact Or.inl h
          · rcases List.mem_cons.mp h with rfl | hx'
            · exact Or.inl hx
            · exact Or.inr hx'
      · simp [hx, or_assoc]
  exact hfold extras base

private theorem mem_combSublistsAll_of_sublist {α : Type*} {L l : List α} (hsub : l.Sublist L) :
    l ∈ combSublistsAll L := by
  simp only [combSublistsAll, List.mem_flatMap, List.mem_range]
  refine ⟨l.length, ?_, mem_combSublists_of_sublist hsub rfl⟩
  have := hsub.length_le
  omega

private theorem mem_prodList_of_forall₂ {α : Type*} {rs : List α} {xss : List (List α)}
    (h : List.Forall₂ (· ∈ ·) rs xss) : rs ∈ prodList xss := by
  induction h with
  | nil => simp [prodList]
  | cons hx _ ih =>
    simp only [prodList, List.mem_flatMap, List.mem_map]
    exact ⟨_, hx, _, ih, rfl⟩

private theorem qDomain_spec (r : ℕ) (u : List AB) :
    u ∈ qDomain r ↔ aCount u = r ∧ bCount u ≤ 1 := by
  constructor
  · intro hu
    simp only [qDomain, List.mem_cons, List.mem_map, List.mem_range] at hu
    rcases hu with rfl | ⟨k, hk, rfl⟩
    · simp [aCount, bCount, List.count_replicate]
    · rw [aCount_append, aCount_append, bCount_append, bCount_append]
      simp [aCount, bCount, List.count_replicate]
      omega
  · rintro ⟨ha, hb⟩
    simp only [qDomain, List.mem_cons, List.mem_map, List.mem_range]
    rcases Nat.eq_zero_or_pos (bCount u) with hb0 | hb1
    · left
      have hrep := (bCount_eq_zero_iff u).mp hb0
      have hlen : u.length = r := by
        rw [← ha, hrep]
        simp [aCount]
      rw [hrep, hlen]
    · right
      have hb_eq1 : bCount u = 1 := by omega
      obtain ⟨k, v, huv, hbv⟩ := exists_split_first_b_of_bCount_pos hb1
      have hbv0 : bCount v = 0 := by omega
      have hv_rep := (bCount_eq_zero_iff v).mp hbv0
      have hv_a : aCount v = v.length := by
        rw [hv_rep, aCount, List.count_replicate]
        simp
      have hka : aCount (List.replicate k AB.a ++ [AB.b] ++ v) = k + v.length := by
        rw [aCount_append, aCount_append, hv_a]
        simp [aCount]
      have hkv : k + v.length = r := by rw [huv, hka] at ha; exact ha
      refine ⟨k, by omega, ?_⟩
      rw [huv, hv_rep, show v.length = r - k by omega]

private theorem qDomain_nodup (r : ℕ) : (qDomain r).Nodup := by
  rw [qDomain, List.nodup_cons]
  constructor
  · intro h
    simp only [List.mem_map, List.mem_range] at h
    rcases h with ⟨k, hk, heq⟩
    have hb := congrArg bCount heq
    simp [bCount, List.count_replicate] at hb
  · refine List.nodup_range.map_on ?_
    intro k1 hk1 k2 hk2 heq
    rw [List.mem_range] at hk1 hk2
    have h := congrArg (fun l => l.takeWhile (· == AB.a) |>.length) heq
    have hlen : ∀ (k m : ℕ), (List.replicate k AB.a ++ [AB.b] ++ List.replicate m AB.a).takeWhile (· == AB.a) = List.replicate k AB.a := by
      intro k m
      induction k with
      | zero => simp
      | succ k _ => simp [List.replicate_succ]
    rw [hlen, hlen] at h
    simpa using h

private theorem rowCoeffAt_eq_of_row {C : Set (List AB)} {P Q : FPS AB ℤ}
    (hP0 : aLayer P 0 = 1 + FPS.single [AB.b] 1 + FPS.single [AB.b, AB.b] 1)
    (hQ0 : aLayer Q 0 = 1)
    (heq : FPS.char C - 1 = P * (FPS.alpha AB - 1) * Q)
    {r : ℕ} (hr : 2 ≤ r) {pref : List AB}
    (hap : aCount pref = r) (hlast : pref.getLast? = some AB.a)
    (hnot : ¬ ([AB.b, AB.b, AB.b] <+: pref))
    {resNorm : Layer} (hres : evalLayer resNorm = forcingLayer P Q r - aLayer Q r)
    (k : ℕ) (hk : k < 5 - bCount pref) :
    let resVals := ((List.range (5 - bCount pref)).map fun j => pref ++ List.replicate j AB.b).map
      (layerCoeff resNorm)
    let pos := (List.range (5 - bCount pref)).filter fun j =>
      by classical exact decide ((pref ++ List.replicate j AB.b) ∈ C)
    rowCoeffAt resVals pos k = P.coeff (pref ++ List.replicate k AB.b) := by
  classical
  intro resVals pos
  have hres_at : ∀ j, j < 5 - bCount pref →
      resVals.getD j 0 = (forcingLayer P Q r - aLayer Q r).coeff (pref ++ List.replicate j AB.b) := by
    intro j hj
    have hlt : j < resVals.length := by simp [resVals, hj]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
    simp [resVals, ← evalLayer_coeff, hres]
  have hpos_at : ∀ j, j < 5 - bCount pref →
      (if j ∈ pos then (1 : ℤ) else 0) =
        (FPS.char C : FPS AB ℤ).coeff (pref ++ List.replicate j AB.b) := by
    intro j hj
    by_cases hC_mem : pref ++ List.replicate j AB.b ∈ C
    · have hmem : j ∈ pos := by
        simp only [pos, List.mem_filter, List.mem_range, decide_eq_true_eq]
        exact ⟨hj, hC_mem⟩
      rw [ite_eq_left hmem, FPS.char_coeff_mem hC_mem]
    · have hnmem : j ∉ pos := by
        simp only [pos, List.mem_filter, List.mem_range, decide_eq_true_eq]
        exact fun h => hC_mem h.2
      rw [ite_eq_right hnmem, FPS.char_coeff_not_mem hC_mem]
  induction k with
  | zero =>
    rw [rowCoeffAt, hres_at 0 hk, hpos_at 0 hk]
    have hrow := m3_row_char_eq hP0 hQ0 heq hr hap hlast hnot 0
    simp only [↓reduceIte] at hrow
    linarith
  | succ k' ih =>
    have hk' : k' < 5 - bCount pref := by omega
    rw [rowCoeffAt, ih hk', hres_at (k' + 1) hk, hpos_at (k' + 1) hk]
    have hrow := m3_row_char_eq hP0 hQ0 heq hr hap hlast hnot (k' + 1)
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hrow
    linarith

private theorem rowCoeffAt_congr_pos {resVals : List ℤ} {pos1 pos2 : List ℕ}
    (h : ∀ k, k ∈ pos1 ↔ k ∈ pos2) (k : ℕ) :
    rowCoeffAt resVals pos1 k = rowCoeffAt resVals pos2 k := by
  induction k with
  | zero => simp [rowCoeffAt, h 0]
  | succ k ih => simp [rowCoeffAt, ih, h (k + 1)]

private theorem layerCoeff_buildPRow_at {pref : List AB} {resVals : List ℤ} {pos : List ℕ}
    (k : ℕ) (hk : k < resVals.length) :
    layerCoeff (buildPRow pref resVals pos) (pref ++ List.replicate k AB.b) =
      rowCoeffAt resVals pos k := by
  have hfull : ∀ (n : ℕ) (f : ℕ → ℤ),
      layerCoeff (((List.range n).map fun j => (pref ++ List.replicate j AB.b, f j)).filter
        fun p => p.2 != 0) (pref ++ List.replicate k AB.b) =
      if k < n then f k else 0 := by
    intro n f
    have hinj : ∀ j1 j2, pref ++ List.replicate j1 AB.b = pref ++ List.replicate j2 AB.b → j1 = j2 := by
      intro j1 j2 h
      have := congrArg List.length (List.append_cancel_left h)
      simpa using this
    have hfilt : ∀ L : Layer, ∀ w : List AB,
        layerCoeff (L.filter fun p => p.2 != 0) w = layerCoeff L w := by
      intro L w
      induction L with
      | nil => simp [layerCoeff]
      | cons p rest ih =>
        by_cases hp0 : p.2 = 0
        · simp [hp0, layerCoeff, ih]
        · simp [hp0, layerCoeff, ih]
    rw [hfilt]
    induction n with
    | zero => simp [layerCoeff]
    | succ n ihn =>
      rw [List.range_succ, List.map_append, List.map_singleton, layerCoeff_append, ihn]
      simp only [layerCoeff, add_zero]
      by_cases hkn : k = n
      · subst hkn; simp
      · have hne : pref ++ List.replicate n AB.b ≠ pref ++ List.replicate k AB.b := fun h =>
          hkn (hinj n k h).symm
        simp [hne, show k < n + 1 ↔ k < n by omega]
  simpa [buildPRow, hk] using hfull resVals.length (rowCoeffAt resVals pos)

private theorem zero_row_P_eq_zero {C : Set (List AB)} {P Q : FPS AB ℤ}
    (hPp : P.IsPoly) (hd : bDeg P ≤ 2)
    (hP0 : aLayer P 0 = 1 + FPS.single [AB.b] 1 + FPS.single [AB.b, AB.b] 1)
    (hQ0 : aLayer Q 0 = 1)
    (heq : FPS.char C - 1 = P * (FPS.alpha AB - 1) * Q)
    {r : ℕ} (hr : 2 ≤ r) {pref : List AB}
    (hap : aCount pref = r) (hlast : pref.getLast? = some AB.a)
    (hnot : ¬ ([AB.b, AB.b, AB.b] <+: pref))
    (hzero : ∀ k : ℕ, (forcingLayer P Q r - aLayer Q r).coeff (pref ++ List.replicate k AB.b) = 0)
    (k : ℕ) :
    P.coeff (pref ++ List.replicate k AB.b) = 0 := by
  have hrow : ∀ j, (FPS.char C : FPS AB ℤ).coeff (pref ++ List.replicate j AB.b) =
      (if j = 0 then 0 else P.coeff (pref ++ List.replicate (j - 1) AB.b)) -
        P.coeff (pref ++ List.replicate j AB.b) := by
    intro j
    have h := m3_row_char_eq hP0 hQ0 heq hr hap hlast hnot j
    rw [hzero j, add_zero] at h
    exact h
  have hp3 : P.coeff (pref ++ List.replicate 3 AB.b) = 0 :=
    coeff_eq_zero_of_bDeg_lt hPp (by simp; omega)
  have hsum : ∑ j ∈ Finset.range 4,
      (FPS.char C : FPS AB ℤ).coeff (pref ++ List.replicate j AB.b) = 0 := by
    simp_rw [hrow]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, ↓reduceIte,
      Nat.succ_ne_zero, hp3]
    ring
  have hchar_nn : ∀ j, 0 ≤ (FPS.char C : FPS AB ℤ).coeff (pref ++ List.replicate j AB.b) := by
    intro j
    rw [FPS.char_coeff]
    split_ifs <;> norm_num
  have hchar_zero : ∀ j < 4, (FPS.char C : FPS AB ℤ).coeff (pref ++ List.replicate j AB.b) = 0 := by
    intro j hj
    have hj_mem : j ∈ Finset.range 4 := Finset.mem_range.mpr hj
    have hle := Finset.single_le_sum (fun t _ => hchar_nn t) hj_mem
    have hge := hchar_nn j
    linarith
  have hle3 : ∀ j ≤ 3, P.coeff (pref ++ List.replicate j AB.b) = 0 := by
    intro j hj
    induction j with
    | zero =>
      have h0 := hrow 0
      rw [hchar_zero 0 (by omega), ite_eq_left rfl, zero_sub] at h0
      linarith
    | succ j' ih =>
      have hj' := ih (by omega)
      have hsucc := hrow (j' + 1)
      rw [hchar_zero (j' + 1) (by omega), ite_eq_right (Nat.succ_ne_zero j'), Nat.add_sub_cancel,
        hj', zero_sub] at hsucc
      linarith
  by_cases hk : k ≤ 3
  · exact hle3 k hk
  · exact coeff_eq_zero_of_bDeg_lt hPp (by simp; omega)

private theorem row_sum_eq_res {C : Set (List AB)} {P Q : FPS AB ℤ}
    (hPp : P.IsPoly) (hd : bDeg P ≤ 2)
    (hP0 : aLayer P 0 = 1 + FPS.single [AB.b] 1 + FPS.single [AB.b, AB.b] 1)
    (hQ0 : aLayer Q 0 = 1)
    (heq : FPS.char C - 1 = P * (FPS.alpha AB - 1) * Q)
    {r : ℕ} (hr : 2 ≤ r) {pref : List AB}
    (hap : aCount pref = r) (hlast : pref.getLast? = some AB.a)
    (hnot : ¬ ([AB.b, AB.b, AB.b] <+: pref)) (hpb : bCount pref ≤ 4) :
    ∑ k ∈ Finset.range (5 - bCount pref),
        (FPS.char C : FPS AB ℤ).coeff (pref ++ List.replicate k AB.b) =
      ∑ k ∈ Finset.range (5 - bCount pref),
        (forcingLayer P Q r - aLayer Q r).coeff (pref ++ List.replicate k AB.b) := by
  have hrow := m3_row_char_eq hP0 hQ0 heq hr hap hlast hnot
  simp_rw [hrow]
  rw [Finset.sum_add_distrib]
  have htele : ∑ k ∈ Finset.range (5 - bCount pref),
      ((if k = 0 then 0 else P.coeff (pref ++ List.replicate (k - 1) AB.b)) -
        P.coeff (pref ++ List.replicate k AB.b)) = 0 := by
    have hp_end : P.coeff (pref ++ List.replicate (4 - bCount pref) AB.b) = 0 :=
      coeff_eq_zero_of_bDeg_lt hPp (by simp; omega)
    have hN : 1 ≤ 5 - bCount pref := by omega
    have hsum_gen : ∀ n : ℕ, 1 ≤ n →
        ∑ k ∈ Finset.range n,
          ((if k = 0 then 0 else P.coeff (pref ++ List.replicate (k - 1) AB.b)) -
            P.coeff (pref ++ List.replicate k AB.b)) =
        -P.coeff (pref ++ List.replicate (n - 1) AB.b) := by
      intro n hn
      induction n with
      | zero => omega
      | succ n ih =>
        cases n with
        | zero => simp
        | succ n' =>
          rw [Finset.sum_range_succ, ih (by omega)]
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
          ring
    rw [hsum_gen (5 - bCount pref) hN, show 5 - bCount pref - 1 = 4 - bCount pref by omega,
      hp_end, neg_zero]
  rw [htele, zero_add]

private theorem processRow_sound {C : Set (List AB)} (hC : IsCode C)
    (hX2 : ∀ w ∈ X2, w ∈ C)
    {P Q : FPS AB ℤ} (hPp : P.IsPoly) (hd2 : bDeg P = 2)
    (hPtop : ∀ u : List AB, (bLayer P (bDeg P)).coeff u = 0 ∨ (bLayer P (bDeg P)).coeff u = 1)
    (hPa0 : aLayer P 0 = 1 + FPS.single [AB.b] 1 + FPS.single [AB.b, AB.b] 1)
    (hQa0 : aLayer Q 0 = 1)
    (heq : FPS.char C - 1 = P * (FPS.alpha AB - 1) * Q)
    {r : ℕ} (hr : r = 2 ∨ r = 3 ∨ r = 4)
    {acc : List (List AB)} (hacc : ∀ w ∈ acc, w ∈ C)
    {resNorm : Layer} (hres : evalLayer resNorm = forcingLayer P Q r - aLayer Q r)
    {required : List (List AB)} (hreq : ∀ w ∈ required, w ∈ C)
    {pref : List AB} (hpb : bCount pref ≤ 4) (hap : aCount pref = r)
    (hnot : ¬ ([AB.b, AB.b, AB.b] <+: pref)) (hlast : pref.getLast? = some AB.a)
    {wits : List (ℕ × List ℕ × List ℕ)} {validOpts : List (Layer × List (List AB))}
    (hproc : processRow acc resNorm required pref wits = some validOpts) :
    ∃ pRow cRow, (pRow, cRow) ∈ validOpts ∧
      (∀ k < 5 - bCount pref, layerCoeff pRow (pref ++ List.replicate k AB.b) =
        P.coeff (pref ++ List.replicate k AB.b)) ∧
      (∀ w ∈ pRow.map Prod.fst, ∃ k < 5 - bCount pref, w = pref ++ List.replicate k AB.b) ∧
      (∀ w ∈ cRow, w ∈ C) := by
  classical
  have hr2 : 2 ≤ r := by rcases hr with rfl | rfl | rfl <;> omega
  dsimp only [processRow] at hproc
  have hw : (wits.all fun (k, xs, ys) =>
      k < 5 - bCount pref &&
      verifyUDFail (((List.range (5 - bCount pref)).map fun k => pref ++ List.replicate k AB.b).getD k [] :: acc) xs ys) = true := by
    by_contra h
    have hfalse := Bool.eq_false_iff.mpr h
    simp only [hfalse, Bool.not_false, ↓reduceIte] at hproc
    cases hproc
  · simp only [hw, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hproc
    subst hproc
    set pb := bCount pref
    set len := 5 - pb
    set dom := (List.range len).map fun k => pref ++ List.replicate k AB.b
    have hwits_ok : ∀ p ∈ wits, p.1 < len ∧ verifyUDFail (dom.getD p.1 [] :: acc) p.2.1 p.2.2 = true := by
      intro p hp
      have hall := List.all_eq_true.mp hw p hp
      simpa [pb, len, dom] using hall
    have hdom_get : ∀ k < len, dom.getD k [] = pref ++ List.replicate k AB.b := by
      intro k hk
      have hlt : k < dom.length := by simp [dom, hk]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
      simp [dom]
    let resVals := dom.map fun w => layerCoeff resNorm w
    let tot := resVals.sum
    let mustK := (List.range len).filter fun k => dom.getD k [] ∈ required
    let availK := (List.range len).filter fun k => 0 < pb + k
    let posTrue := (List.range len).filter fun k => decide ((pref ++ List.replicate k AB.b) ∈ C)
    have hsum_char : ∑ k ∈ Finset.range len,
        (FPS.char C : FPS AB ℤ).coeff (pref ++ List.replicate k AB.b) = (posTrue.length : ℤ) := by
      have h1 : ∀ n : ℕ, n ≤ len →
          ∑ k ∈ Finset.range n, (FPS.char C : FPS AB ℤ).coeff (pref ++ List.replicate k AB.b) =
            (((List.range n).filter fun k => decide ((pref ++ List.replicate k AB.b) ∈ C)).length : ℤ) := by
        intro n hn
        induction n with
        | zero => simp
        | succ n ih =>
          rw [Finset.sum_range_succ, ih (by omega), List.range_succ, List.filter_append]
          by_cases hmem : pref ++ List.replicate n AB.b ∈ C
          · simp [List.filter_nil, hmem]
          · simp [List.filter_nil, hmem]
      exact h1 len le_rfl
    have hsum_res : ∑ k ∈ Finset.range len,
        (forcingLayer P Q r - aLayer Q r).coeff (pref ++ List.replicate k AB.b) = tot := by
      have hlen_res : resVals.length = len := by simp [resVals, dom]
      have h1 : ∀ n : ℕ, n ≤ len →
          ∑ k ∈ Finset.range n, (forcingLayer P Q r - aLayer Q r).coeff (pref ++ List.replicate k AB.b) =
            ((List.range n).map fun k => resVals.getD k 0).sum := by
        intro n hn
        induction n with
        | zero => simp
        | succ n ih =>
          rw [Finset.sum_range_succ, ih (by omega), List.range_succ, List.map_append,
            List.sum_append, List.map_singleton, List.sum_singleton]
          congr 1
          have hlt : n < resVals.length := by rw [hlen_res]; omega
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
          simp only [resVals, dom, List.getElem_map, List.getElem_range, ← evalLayer_coeff, hres,
            sub_coeff, aLayer_coeff, Option.getD_some]
      have hmap_eq : (List.range len).map (fun k => resVals.getD k 0) = resVals := by
        refine List.ext_getElem (by simp [hlen_res]) fun i hi1 hi2 => ?_
        rw [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hi2]
        rfl
      rw [h1 len le_rfl, hmap_eq]
    have htot_eq : tot = (posTrue.length : ℤ) := by
      have h := row_sum_eq_res hPp (by omega) hPa0 hQa0 heq hr2 hap hlast hnot hpb
      change _ = _ at h
      rw [← hsum_char, ← hsum_res]
      exact h.symm
    have hmust_in_posTrue : ∀ k ∈ mustK, k ∈ posTrue := by
      intro k hk
      simp only [mustK, List.mem_filter, List.mem_range, decide_eq_true_eq] at hk
      simp only [posTrue, List.mem_filter, List.mem_range, decide_eq_true_eq]
      refine ⟨hk.1, ?_⟩
      rw [← hdom_get k hk.1]
      exact hreq _ hk.2
    have hposTrue_in_avail : ∀ k ∈ posTrue, k ∈ availK := by
      intro k hk
      simp only [posTrue, List.mem_filter, List.mem_range, decide_eq_true_eq] at hk
      simp only [availK, List.mem_filter, List.mem_range, decide_eq_true_eq]
      refine ⟨hk.1, ?_⟩
      by_contra h0
      have hpb0 : pb = 0 := by omega
      have hk0 : k = 0 := by omega
      subst hk0
      have hrep := (bCount_eq_zero_iff pref).mp hpb0
      have hlen_p : pref.length = r := by rw [← hap, hrep]; simp [aCount]
      rw [List.replicate_zero, List.append_nil, hrep, hlen_p] at hk
      exact pure_a_not_mem_X2 hC hX2 hr hk.2
    have hmust_in_avail : ∀ k ∈ mustK, k ∈ availK := fun k hk =>
      hposTrue_in_avail k (hmust_in_posTrue k hk)
    have hcard_le1 : mustK.length ≤ posTrue.length := by
      have hnd : mustK.Nodup := (List.filter_sublist).nodup List.nodup_range
      have hnd2 : posTrue.Nodup := (List.filter_sublist).nodup List.nodup_range
      rw [← List.toFinset_card_of_nodup hnd, ← List.toFinset_card_of_nodup hnd2]
      refine Finset.card_le_card fun k hk => ?_
      rw [List.mem_toFinset] at hk ⊢
      exact hmust_in_posTrue k hk
    have hcard_le2 : posTrue.length ≤ availK.length := by
      have hnd : posTrue.Nodup := (List.filter_sublist).nodup List.nodup_range
      have hnd2 : availK.Nodup := (List.filter_sublist).nodup List.nodup_range
      rw [← List.toFinset_card_of_nodup hnd, ← List.toFinset_card_of_nodup hnd2]
      refine Finset.card_le_card fun k hk => ?_
      rw [List.mem_toFinset] at hk ⊢
      exact hposTrue_in_avail k hk
    have hguard : (!(mustK.all (· ∈ availK)) || tot < (mustK.length : ℤ) || (availK.length : ℤ) < tot) = false := by
      have h1 : mustK.all (· ∈ availK) = true := List.all_eq_true.mpr fun k hk => decide_eq_true (hmust_in_avail k hk)
      simp only [h1, Bool.not_true, Bool.false_or, Bool.or_eq_false_iff, decide_eq_false_iff_not]
      omega
    let exTrue := posTrue.filter fun k => k ∉ mustK
    have hex_sub : exTrue.Sublist (availK.filter (· ∉ mustK)) := by
      change (posTrue.filter fun k => decide (k ∉ mustK)).Sublist
        (availK.filter fun x => decide (x ∉ mustK))
      refine List.Sublist.filter _ ?_
      refine filter_sublist_filter_of_imp (List.range len) fun k hk hmem => ?_
      have hk_pos : k ∈ posTrue := List.mem_filter.mpr ⟨hk, hmem⟩
      exact (List.mem_filter.mp (hposTrue_in_avail k hk_pos)).2
    have hex_len : exTrue.length = tot.toNat - mustK.length := by
      have htot_nat : tot.toNat = posTrue.length := by rw [htot_eq]; simp
      rw [htot_nat]
      have hnd1 : mustK.Nodup := (List.filter_sublist).nodup List.nodup_range
      have hnd2 : posTrue.Nodup := (List.filter_sublist).nodup List.nodup_range
      have hnd3 : exTrue.Nodup := (List.filter_sublist).nodup hnd2
      rw [← List.toFinset_card_of_nodup hnd3, ← List.toFinset_card_of_nodup hnd2,
        ← List.toFinset_card_of_nodup hnd1]
      have hset : posTrue.toFinset = mustK.toFinset ∪ exTrue.toFinset := by
        ext k
        simp only [Finset.mem_union, List.mem_toFinset, exTrue, List.mem_filter, decide_eq_true_eq]
        constructor
        · intro hk; by_cases hm : k ∈ mustK; exact Or.inl hm; exact Or.inr ⟨hk, hm⟩
        · rintro (hm | ⟨hk, _⟩); exact hmust_in_posTrue k hm; exact hk
      have hdisj : Disjoint mustK.toFinset exTrue.toFinset := by
        rw [Finset.disjoint_left]
        intro k hk1 hk2
        simp only [List.mem_toFinset, exTrue, List.mem_filter] at hk1 hk2
        exact absurd hk1 (by simpa using hk2.2)
      rw [hset, Finset.card_union_of_disjoint hdisj]
      omega
    have hex_mem : exTrue ∈ combSublists (tot.toNat - mustK.length) (availK.filter (· ∉ mustK)) :=
      mem_combSublists_of_sublist hex_sub hex_len
    let pos := mustK ++ exTrue
    have hpos_iff : ∀ k, k ∈ pos ↔ k ∈ posTrue := by
      intro k
      simp only [pos, List.mem_append, exTrue, List.mem_filter, decide_eq_true_eq]
      constructor
      · rintro (hm | ⟨hp, _⟩)
        · exact hmust_in_posTrue k hm
        · exact hp
      · intro hp
        by_cases hm : k ∈ mustK
        · exact Or.inl hm
        · exact Or.inr ⟨hp, hm⟩
    have hcoeff_eq : ∀ k < len, rowCoeffAt resVals pos k = P.coeff (pref ++ List.replicate k AB.b) := by
      intro k hk
      rw [rowCoeffAt_congr_pos hpos_iff k]
      exact rowCoeffAt_eq_of_row hPa0 hQa0 heq hr2 hap hlast hnot hres k hk
    have hvalid_row : rowOptValid pb resVals pos = true := by
      simp only [rowOptValid, List.all_eq_true, List.mem_range]
      intro k hk
      have hk_len : k < len := by simpa [resVals, dom] using hk
      rw [hcoeff_eq k hk_len]
      have hbc : bCount (pref ++ List.replicate k AB.b) = pb + k := by
        rw [bCount_append]; simp [pb, bCount]
      split_ifs with h1 h2 h3
      · simp [coeff_eq_zero_of_bDeg_lt hPp (by rw [hd2, hbc]; omega)]
      · have h2' : k = 2 - pb := by simpa using h3
        have hb_eq : bCount (pref ++ List.replicate k AB.b) = bDeg P := by
          rw [hd2, hbc]; omega
        have ht := hPtop (pref ++ List.replicate k AB.b)
        rw [bLayer_coeff, ite_eq_left hb_eq] at ht
        rcases ht with h0 | h1'
        · simp [h0]
        · simp [h1']
      · rfl
      · simp [coeff_eq_zero_of_bDeg_lt hPp (by rw [hd2, hbc]; omega)]
    have hnot_bad : (wits.map Prod.fst).all (· ∉ pos) = true := by
      simp only [List.all_eq_true, List.mem_map]
      rintro k ⟨⟨k', xs, ys⟩, hw_mem, rfl⟩
      simp only [decide_eq_true_eq]
      rw [hpos_iff]
      intro hk_pos
      simp only [posTrue, List.mem_filter, List.mem_range, decide_eq_true_eq] at hk_pos
      obtain ⟨hk_lt, hfail⟩ := hwits_ok (k', xs, ys) hw_mem
      have hsub : ({w | w ∈ dom.getD k' [] :: acc} : Set (List AB)) ⊆ C := by
        intro w hw
        rcases List.mem_cons.mp hw with rfl | hwa
        · rw [hdom_get k' hk_lt]; exact hk_pos.2
        · exact hacc w hwa
      exact not_isCode_of_verifyUDFail hfail (isCode_subset_here hC hsub)
    refine ⟨buildPRow pref resVals pos, pos.map (dom.getD · []), ?_, ?_, ?_, ?_⟩
    · simp only [List.mem_map, List.mem_filter]
      refine ⟨(buildPRow pref resVals pos, pos.map (dom.getD · []), pos), ⟨?_, ?_⟩, rfl⟩
      · dsimp only [algRowOpts]
        rw [ite_eq_right (by rw [hguard]; decide)]
        simp only [List.mem_filterMap]
        exact ⟨exTrue, hex_mem, by dsimp [pos]; rw [ite_eq_left hvalid_row]⟩
      · simpa using hnot_bad
    · intro k hk
      have hk_len : k < resVals.length := by simpa [resVals, dom] using hk
      rw [layerCoeff_buildPRow_at k hk_len, hcoeff_eq k hk]
    · intro w hw
      simp only [buildPRow, List.mem_map, List.mem_filter, List.mem_range] at hw
      rcases hw with ⟨⟨w', c'⟩, ⟨⟨k, hk, heq_p⟩, _⟩, rfl⟩
      have hk_len : k < len := by simpa [resVals, dom] using hk
      refine ⟨k, hk_len, ?_⟩
      exact (congrArg Prod.fst heq_p).symm
    · intro w hw
      simp only [List.mem_map] at hw
      rcases hw with ⟨k, hk, rfl⟩
      rw [hpos_iff] at hk
      simp only [posTrue, List.mem_filter, List.mem_range, decide_eq_true_eq] at hk
      rw [hdom_get k hk.1]
      exact hk.2

private theorem exists_rc_of_mapM {C : Set (List AB)} (hC : IsCode C)
    (hX2 : ∀ w ∈ X2, w ∈ C)
    {P Q : FPS AB ℤ} (hPp : P.IsPoly) (hd2 : bDeg P = 2)
    (hPtop : ∀ u : List AB, (bLayer P (bDeg P)).coeff u = 0 ∨ (bLayer P (bDeg P)).coeff u = 1)
    (hPa0 : aLayer P 0 = 1 + FPS.single [AB.b] 1 + FPS.single [AB.b, AB.b] 1)
    (hQa0 : aLayer Q 0 = 1)
    (heq : FPS.char C - 1 = P * (FPS.alpha AB - 1) * Q)
    {r : ℕ} (hr : r = 2 ∨ r = 3 ∨ r = 4)
    {acc : List (List AB)} (hacc : ∀ w ∈ acc, w ∈ C)
    {resNorm : Layer} (hres : evalLayer resNorm = forcingLayer P Q r - aLayer Q r)
    {required : List (List AB)} (hreq : ∀ w ∈ required, w ∈ C)
    {pairs : List (List AB × List (ℕ × List ℕ × List ℕ))}
    (hpairs : ∀ pw ∈ pairs, bCount pw.1 ≤ 4 ∧ aCount pw.1 = r ∧
      ¬ ([AB.b, AB.b, AB.b] <+: pw.1) ∧ pw.1.getLast? = some AB.a)
    (hnodup : (pairs.map Prod.fst).Nodup)
    {optsPerRow : List (List (Layer × List (List AB)))}
    (hm : pairs.mapM (fun pw => processRow acc resNorm required pw.1 pw.2) = some optsPerRow) :
    ∃ rc ∈ prodList optsPerRow,
      (∀ (w : List AB),
        (∃ pref ∈ pairs.map Prod.fst, ∃ k < 5 - bCount pref, w = pref ++ List.replicate k AB.b) →
        layerCoeff (rc.flatMap Prod.fst) w = P.coeff w) ∧
      (∀ w ∈ (rc.flatMap Prod.fst).map Prod.fst,
        ∃ pref ∈ pairs.map Prod.fst, ∃ k < 5 - bCount pref, w = pref ++ List.replicate k AB.b) ∧
      (∀ w ∈ rc.flatMap Prod.snd, w ∈ C) := by
  induction pairs generalizing optsPerRow with
  | nil =>
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hm
    subst hm
    refine ⟨[], by simp [prodList], ?_, ?_, ?_⟩
    · rintro w ⟨pref, hmem, _⟩; simp at hmem
    · intro w hw; simp at hw
    · intro w hw; simp at hw
  | cons pw rest ih =>
    rcases pw with ⟨pref, wits⟩
    simp only [List.mapM_cons, Option.pure_def, Option.bind_eq_bind] at hm
    have hproc0_ex : ∃ opts0, processRow acc resNorm required pref wits = some opts0 := by
      cases h : processRow acc resNorm required pref wits
      · simp [h] at hm
      · exact ⟨_, rfl⟩
    rcases hproc0_ex with ⟨opts0, hproc0⟩
    simp only [hproc0, Option.bind_some] at hm
    have hmRest_ex : ∃ optsRest,
        rest.mapM (fun pw => processRow acc resNorm required pw.1 pw.2) = some optsRest := by
      cases h : rest.mapM (fun pw => processRow acc resNorm required pw.1 pw.2)
      · simp [h] at hm
      · exact ⟨_, rfl⟩
    rcases hmRest_ex with ⟨optsRest, hmRest⟩
    simp only [hmRest, Option.bind_some, Option.some.injEq] at hm
    subst hm
    have hpw := hpairs (pref, wits) List.mem_cons_self
    obtain ⟨p0, c0, hpc0_mem, hp0_eq, hp0_dom, hc0_sub⟩ :=
      processRow_sound hC hX2 hPp hd2 hPtop hPa0 hQa0 heq hr hacc hres hreq
        hpw.1 hpw.2.1 hpw.2.2.1 hpw.2.2.2 hproc0
    have hrest_pairs : ∀ pw' ∈ rest, bCount pw'.1 ≤ 4 ∧ aCount pw'.1 = r ∧
        ¬ ([AB.b, AB.b, AB.b] <+: pw'.1) ∧ pw'.1.getLast? = some AB.a := fun pw' hw =>
      hpairs pw' (List.mem_cons_of_mem _ hw)
    rw [List.map_cons, List.nodup_cons] at hnodup
    obtain ⟨rcRest, hrc_mem, hrc_eq, hrc_dom, hrc_C⟩ := ih hrest_pairs hnodup.2 hmRest
    refine ⟨(p0, c0) :: rcRest, ?_, ?_, ?_, ?_⟩
    · simp only [prodList, List.mem_flatMap, List.mem_map]
      exact ⟨(p0, c0), hpc0_mem, rcRest, hrc_mem, rfl⟩
    · intro w hw
      rw [List.flatMap_cons, layerCoeff_append]
      rcases hw with ⟨pref', hmem', k, hk, rfl⟩
      simp only [List.map_cons, List.mem_cons] at hmem'
      rcases hmem' with rfl | hmem_rest
      · have hzero_rest : layerCoeff (rcRest.flatMap Prod.fst) (pref' ++ List.replicate k AB.b) = 0 := by
          by_contra hnz
          have hmem_fst := mem_fst_of_layerCoeff_ne_zero hnz
          obtain ⟨pref2, hmem2, k2, _, heq2⟩ := hrc_dom _ hmem_fst
          have hlast2 : pref2.getLast? = some AB.a := by
            rcases List.mem_map.mp hmem2 with ⟨⟨p2, w2⟩, hp2, rfl⟩
            exact (hrest_pairs (p2, w2) hp2).2.2.2
          have hs1 := splitLastA_append_replicate_b hpw.2.2.2 k
          have hs2 := splitLastA_append_replicate_b hlast2 k2
          rw [heq2, hs2] at hs1
          injection hs1 with hpeq _
          subst hpeq
          exact hnodup.1 hmem2
        rw [hp0_eq k hk, hzero_rest, add_zero]
      · have hzero_p0 : layerCoeff p0 (pref' ++ List.replicate k AB.b) = 0 := by
          by_contra hnz
          have hmem_fst := mem_fst_of_layerCoeff_ne_zero hnz
          obtain ⟨k1, _, heq1⟩ := hp0_dom _ hmem_fst
          have hlast' : pref'.getLast? = some AB.a := by
            rcases List.mem_map.mp hmem_rest with ⟨⟨p', w'⟩, hp', rfl⟩
            exact (hrest_pairs (p', w') hp').2.2.2
          have hs1 := splitLastA_append_replicate_b hlast' k
          have hs2 := splitLastA_append_replicate_b hpw.2.2.2 k1
          rw [heq1, hs2] at hs1
          injection hs1 with hpeq _
          rw [← hpeq] at hmem_rest
          exact hnodup.1 hmem_rest
        rw [hzero_p0, zero_add, hrc_eq _ ⟨pref', hmem_rest, k, hk, rfl⟩]
    · intro w hw
      simp only [List.flatMap_cons, List.map_append, List.mem_append] at hw
      rcases hw with hw0 | hwr
      · obtain ⟨k, hk, heq⟩ := hp0_dom w hw0
        exact ⟨pref, by simp, k, hk, heq⟩
      · obtain ⟨pref', hmem', k, hk, heq⟩ := hrc_dom w hwr
        exact ⟨pref', List.mem_cons_of_mem _ hmem', k, hk, heq⟩
    · intro w hw
      simp only [List.flatMap_cons, List.mem_append] at hw
      rcases hw with hw0 | hwr
      · exact hc0_sub w hw0
      · exact hrc_C w hwr

theorem advanceState_sound {C : Set (List AB)} (hC : IsMaximalCode C) (hCfin : C.Finite)
    (hX2 : ∀ w ∈ X2, w ∈ C) (_hCap : ∀ w ∈ C, bCount w ≤ 4)
    {P Q : FPS AB ℤ} (hPp : P.IsPoly) (hQp : Q.IsPoly)
    (hP0 : P.coeff [] = 1) (hQ0 : Q.coeff [] = 1)
    (heq : FPS.char C - 1 = P * (FPS.alpha AB - 1) * Q)
    (hd2 : bDeg P = 2) (he1 : bDeg Q = 1)
    (hPa0 : aLayer P 0 = 1 + FPS.single [AB.b] 1 + FPS.single [AB.b, AB.b] 1)
    (hQa0 : aLayer Q 0 = 1)
    {r : ℕ} (hr : r = 2 ∨ r = 3 ∨ r = 4)
    {st : RankState} {cert : StepCert} {children : List RankState}
    (hst : StateSound C P Q (r - 1) st)
    (hadv : advanceState r st cert = some children) :
    ∃ st' ∈ children, StateSound C P Q r st' := by
  classical
  have hr2 : 2 ≤ r := by rcases hr with rfl | rfl | rfl <;> omega
  rcases hst with ⟨hp_len, hq_len, hPe, hQe, hknownC⟩
  have htop := top_layer_nonneg hC hCfin hPp hQp hP0 hQ0 heq
  dsimp only [advanceState] at hadv
  have hqp : (cert.qPruned.all fun (u, xs, ys) =>
      verifyUDFail (([AB.b, AB.b, AB.b] ++ u) :: st.knownC) xs ys) = true := by
    by_contra h
    have hfalse := Bool.eq_false_iff.mpr h
    simp only [hfalse, Bool.not_false, ↓reduceIte] at hadv
    cases hadv
  simp only [hqp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hadv
  have hqlen : ((combSublistsAll ((qDomain r |>.filter fun u =>
      !(cert.qPruned.any fun p => p.1 == u)) |>.filter fun u =>
      u ∉ (qDomain r |>.filter fun u => ([AB.b, AB.b, AB.b] ++ u) ∈ st.knownC))).length ==
      cert.qBranches.length) = true := by
    by_contra h
    have hfalse := Bool.eq_false_iff.mpr h
    simp only [hfalse, bne, Bool.not_false, ↓reduceIte] at hadv
    cases hadv
  simp only [hqlen, bne, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    Option.bind_eq_bind, Option.pure_def] at hadv
  have hqp_ok : ∀ p ∈ cert.qPruned,
      verifyUDFail (([AB.b, AB.b, AB.b] ++ p.1) :: st.knownC) p.2.1 p.2.2 = true := by
    simpa using List.all_eq_true.mp hqp
  have hqlen_eq : (combSublistsAll ((qDomain r |>.filter fun u =>
      !(cert.qPruned.any fun p => p.1 == u)) |>.filter fun u =>
      u ∉ (qDomain r |>.filter fun u => ([AB.b, AB.b, AB.b] ++ u) ∈ st.knownC))).length =
      cert.qBranches.length := by
    simpa using hqlen
  rw [Option.bind_eq_some_iff] at hadv
  rcases hadv with ⟨childLists, hmapM, hret⟩
  · injection hret with hchildren
    subst hchildren
    let qDom := qDomain r
    let qMust := qDom.filter fun u => ([AB.b, AB.b, AB.b] ++ u) ∈ st.knownC
    let qMay := qDom.filter fun u => !(cert.qPruned.any fun p => p.1 == u)
    let qOpt := qMay.filter fun u => u ∉ qMust
    let qSubs := combSublistsAll qOpt
    let qTrue := qDom.filter fun u => decide (([AB.b, AB.b, AB.b] ++ u) ∈ C)
    have hqTrue_nodup : qTrue.Nodup := (List.filter_sublist).nodup (qDomain_nodup r)
    have hqTrue_iff : ∀ u, aCount u = r → (u ∈ qTrue ↔ Q.coeff u = 1) := by
      intro u hu
      by_cases hbu : bCount u ≤ 1
      · have hud : u ∈ qDom := (qDomain_spec r u).mpr ⟨hu, hbu⟩
        have hq_c := m3_q_coeff_eq_char_bbb hPp hQp (by omega) (by omega) hPa0 hQa0 heq hr2 hu
        simp only [qTrue, List.mem_filter, decide_eq_true_eq]
        constructor
        · intro ⟨_, hmem⟩
          rw [hq_c, FPS.char_coeff_mem hmem]
        · intro hq1
          refine ⟨hud, ?_⟩
          by_contra hnot
          have := FPS.char_coeff_not_mem hnot (R := ℤ)
          omega
      · have hq0 : Q.coeff u = 0 := coeff_eq_zero_of_bDeg_lt hQp (by omega)
        have hnot_dom : u ∉ qDom := fun h => hbu ((qDomain_spec r u).mp h).2
        simp [qTrue, hnot_dom, hq0]
    have hQr_eq : aLayer Q r = evalQLayer qTrue := by
      ext w
      rw [aLayer_coeff, evalQLayer_eq_evalLayer, evalLayer_coeff,
        layerCoeff_map_one_of_nodup hqTrue_nodup]
      by_cases haw : aCount w = r
      · rw [ite_eq_left haw]
        by_cases hw : w ∈ qTrue
        · rw [ite_eq_left hw, (hqTrue_iff w haw).mp hw]
        · rw [ite_eq_right hw]
          have hq_c : Q.coeff w = (FPS.char C : FPS AB ℤ).coeff ([AB.b, AB.b, AB.b] ++ w) :=
            m3_q_coeff_eq_char_bbb hPp hQp (by omega) (by omega) hPa0 hQa0 heq hr2 haw
          by_cases hbw : bCount w ≤ 1
          · have hnotC : [AB.b, AB.b, AB.b] ++ w ∉ C := by
              intro hmem
              apply hw
              simp only [qTrue, List.mem_filter, decide_eq_true_eq]
              exact ⟨(qDomain_spec r w).mpr ⟨haw, hbw⟩, hmem⟩
            rw [hq_c, FPS.char_coeff_not_mem hnotC]
          · exact coeff_eq_zero_of_bDeg_lt hQp (by omega)
      · rw [ite_eq_right haw, ite_eq_right]
        intro hmem
        simp only [qTrue, List.mem_filter] at hmem
        exact haw ((qDomain_spec r w).mp hmem.1).1
    have hqMust_sub : ∀ u ∈ qMust, u ∈ qTrue := by
      intro u hu
      simp only [qMust, List.mem_filter, decide_eq_true_eq] at hu
      simp only [qTrue, List.mem_filter, decide_eq_true_eq]
      exact ⟨hu.1, hknownC _ hu.2⟩
    have hqPruned_not : ∀ u, (∃ p ∈ cert.qPruned, p.1 = u) → u ∉ qTrue := by
      rintro u ⟨p, hp, rfl⟩ hu
      simp only [qTrue, List.mem_filter, decide_eq_true_eq] at hu
      have hfail := hqp_ok p hp
      have hsub : ({w | w ∈ ([AB.b, AB.b, AB.b] ++ p.1) :: st.knownC} : Set (List AB)) ⊆ C := by
        intro w hw
        rcases List.mem_cons.mp hw with rfl | hwk
        · exact hu.2
        · exact hknownC w hwk
      exact not_isCode_of_verifyUDFail hfail (isCode_subset_here hC.isCode hsub)
    let extraTrue := qTrue.filter fun u => u ∉ qMust
    have hextra_sub : extraTrue.Sublist qOpt := by
      change (qTrue.filter fun u => decide (u ∉ qMust)).Sublist
        (qMay.filter fun u => decide (u ∉ qMust))
      refine List.Sublist.filter _ ?_
      refine filter_sublist_filter_of_imp qDom fun u hu hmem => ?_
      have hu_true : u ∈ qTrue := List.mem_filter.mpr ⟨hu, hmem⟩
      simp only [Bool.not_eq_true', List.any_eq_false, beq_iff_eq]
      intro p hp heqp
      exact hqPruned_not u ⟨p, hp, heqp⟩ hu_true
    have hextra_mem : extraTrue ∈ qSubs := mem_combSublistsAll_of_sublist hextra_sub
    have hqCand_eq : (qDom.filter fun u => u ∈ qMust || u ∈ extraTrue) = qTrue := by
      have hpred : ∀ u ∈ qDom, (u ∈ qMust || u ∈ extraTrue) = decide (([AB.b, AB.b, AB.b] ++ u) ∈ C) := by
        intro u hu
        by_cases h1 : u ∈ qMust
        · have h2 := hqMust_sub u h1
          simp only [qTrue, List.mem_filter, decide_eq_true_eq] at h2
          have h2' : AB.b :: AB.b :: AB.b :: u ∈ C := h2.2
          simp [h1, h2']
        · by_cases h2 : ([AB.b, AB.b, AB.b] ++ u) ∈ C
          · have h3 : u ∈ qTrue := by simp only [qTrue, List.mem_filter, decide_eq_true_eq]; exact ⟨hu, h2⟩
            have h4 : u ∈ extraTrue := by simp only [extraTrue, List.mem_filter, decide_eq_true_eq]; exact ⟨h3, h1⟩
            have h2' : AB.b :: AB.b :: AB.b :: u ∈ C := h2
            simp [h1, h4, h2']
          · have h3 : u ∉ qTrue := by simp only [qTrue, List.mem_filter, decide_eq_true_eq]; exact fun ⟨_, hc⟩ => h2 hc
            have h4 : u ∉ extraTrue := by simp only [extraTrue, List.mem_filter, decide_eq_true_eq]; exact fun ⟨ht, _⟩ => h3 ht
            have h2' : AB.b :: AB.b :: AB.b :: u ∉ C := h2
            simp [h1, h4, h2']
      exact List.filter_congr hpred
    change qSubs.length = cert.qBranches.length at hqlen_eq
    obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem hextra_mem
    have hidx_zip : (extraTrue, cert.qBranches[idx]'(by omega)) ∈ qSubs.zip cert.qBranches := by
      have hzip_len : (qSubs.zip cert.qBranches).length = qSubs.length := by
        rw [List.length_zip, hqlen_eq, min_self]
      have hget_zip : (qSubs.zip cert.qBranches)[idx]'(by omega) =
          (extraTrue, cert.qBranches[idx]'(by omega)) := by
        rw [List.getElem_zip, hidx_eq]
      rw [← hget_zip]
      exact List.getElem_mem (by omega)
    have hmapM_mem := mem_of_mem_mapM hmapM hidx_zip
    rcases hmapM_mem with ⟨children_b, hbranch_eq, hcb_in_cl⟩
    have hcb_sub : ∀ s ∈ children_b, s ∈ childLists.flatten := fun s hs =>
      List.mem_flatten.mpr ⟨children_b, hcb_in_cl, hs⟩
    let branch := cert.qBranches[idx]'(by omega)
    change (match branch with
      | .fail xs ys =>
        if verifyUDFail (((qDom.filter fun u => u ∈ qMust || u ∈ extraTrue).map
          fun u => [AB.b, AB.b, AB.b] ++ u) ++ st.knownC) xs ys then some [] else none
      | .expand rowWits =>
        expandBranch r st (qDom.filter fun u => u ∈ qMust || u ∈ extraTrue) rowWits) =
      some children_b at hbranch_eq
    rw [hqCand_eq] at hbranch_eq
    let qCodeTrue := qTrue.map fun u => [AB.b, AB.b, AB.b] ++ u
    let accTrue := qCodeTrue ++ st.knownC
    have hacc_sub : ∀ w ∈ accTrue, w ∈ C := by
      intro w hw
      simp only [accTrue, qCodeTrue, List.mem_append, List.mem_map] at hw
      rcases hw with ⟨u, hu, rfl⟩ | hwk
      · simp only [qTrue, List.mem_filter, decide_eq_true_eq] at hu
        exact hu.2
      · exact hknownC w hwk
    cases hbr : branch with
    | fail xs ys =>
      rw [hbr] at hbranch_eq
      dsimp at hbranch_eq
      have hfail : verifyUDFail (qCodeTrue ++ st.knownC) xs ys = true := by
        by_contra h
        have hfalse := Bool.eq_false_iff.mpr h
        simp only [qCodeTrue, List.cons_append, List.nil_append] at hfalse hbranch_eq
        simp only [hfalse, Bool.false_eq_true, ↓reduceIte] at hbranch_eq
        cases hbranch_eq
      exact absurd (isCode_subset_here hC.isCode (fun w hw => hacc_sub w hw)) (not_isCode_of_verifyUDFail hfail)
    | expand rowWits =>
      rw [hbr] at hbranch_eq
      dsimp only [expandBranch] at hbranch_eq
      set fr := computeFr r st.pLayers st.qLayers
      set resNorm := normalizeLayer (fr ++ qTrue.map (·, -1))
      set required := st.knownC.filter fun w => aCount w == r && !([AB.b, AB.b, AB.b] <+: w)
      set rawWords := (resNorm.map Prod.fst) ++ required
      set activePrefs := dedupWords (rawWords.map fun w => (splitLastA w).1)
      have hpref_ok : (activePrefs.all fun p => bCount p ≤ 4 && aCount p == r &&
          !([AB.b, AB.b, AB.b] <+: p) && p.getLast? == some AB.a) = true := by
        by_contra h
        have hfalse := Bool.eq_false_iff.mpr h
        simp only [hfalse, Bool.not_false, ↓reduceIte] at hbranch_eq
        cases hbranch_eq
      simp only [hpref_ok, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbranch_eq
      have hrow_eq : rowWits.map Prod.fst = activePrefs := by
        by_contra h
        have hne : (rowWits.map Prod.fst != activePrefs) = true := by simp [h]
        simp [hne] at hbranch_eq
      have hrow_bne : (rowWits.map Prod.fst != activePrefs) = false := by simp [hrow_eq]
      simp only [hrow_bne, Bool.false_eq_true, ↓reduceIte,
        Option.bind_eq_bind, Option.pure_def] at hbranch_eq
      rw [Option.bind_eq_some_iff] at hbranch_eq
      rcases hbranch_eq with ⟨optsPerRow, hoptsM, hret_b⟩
      · injection hret_b with hcb_eq
        subst hcb_eq
        have hprefs_spec : ∀ p ∈ activePrefs,
            bCount p ≤ 4 ∧ aCount p = r ∧ ¬ ([AB.b, AB.b, AB.b] <+: p) ∧ p.getLast? = some AB.a := by
          intro p hp
          have hall := List.all_eq_true.mp hpref_ok p hp
          simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq,
            decide_eq_false_iff_not] at hall
          exact ⟨hall.1.1.1, hall.1.1.2, hall.1.2, hall.2⟩
        have hres_eq : evalLayer resNorm = forcingLayer P Q r - aLayer Q r := by
          rw [evalLayer_normalizeLayer, evalLayer_append,
            evalLayer_computeFr (r := r) (by omega) (by omega) (by omega)
              (fun i hi => hPe i (by omega)) (fun i hi => hQe i (by omega)),
            hQr_eq, ← evalQLayer_eq_neg_evalLayer hqTrue_nodup, sub_eq_add_neg]
        have hreq_sub : ∀ w ∈ required, w ∈ C := fun w hw => by
          simp only [required, List.mem_filter] at hw
          exact hknownC w hw.1
        have hzip_fst : (activePrefs.zip (rowWits.map Prod.snd)).map Prod.fst = activePrefs := by
          apply map_fst_zip_of_eq
          rw [List.length_map, ← hrow_eq, List.length_map]
        have hpairs_spec : ∀ pw ∈ activePrefs.zip (rowWits.map Prod.snd),
            bCount pw.1 ≤ 4 ∧ aCount pw.1 = r ∧ ¬ ([AB.b, AB.b, AB.b] <+: pw.1) ∧
              pw.1.getLast? = some AB.a := by
          intro pw hpw
          have hmem := List.of_mem_zip hpw
          exact hprefs_spec pw.1 hmem.1
        have hnodup_pairs : ((activePrefs.zip (rowWits.map Prod.snd)).map Prod.fst).Nodup := by
          rw [hzip_fst]
          exact dedupWords_nodup _
        obtain ⟨rc, hrc_mem, hrc_eq, hrc_dom, hrc_C⟩ :=
          exists_rc_of_mapM hC.isCode hX2 hPp hd2 htop.1 hPa0 hQa0 heq hr hacc_sub
            hres_eq hreq_sub hpairs_spec hnodup_pairs hoptsM
        let pNew := rc.flatMap Prod.fst
        let cNew := rc.flatMap Prod.snd
        let allP := st.pLayers ++ [pNew]
        let allQ := st.qLayers ++ [qTrue]
        let tops := topWordsStep allP allQ
        let newKnown := extendKnown st.knownC (qCodeTrue ++ cNew ++ tops)
        let st' : RankState := ⟨allP, allQ, newKnown⟩
        have hst'_in_cb : st' ∈ (prodList optsPerRow).map fun rc =>
            ⟨st.pLayers ++ [rc.flatMap Prod.fst], st.qLayers ++ [qTrue],
             extendKnown st.knownC (qCodeTrue ++ rc.flatMap Prod.snd ++
               topWordsStep (st.pLayers ++ [rc.flatMap Prod.fst]) (st.qLayers ++ [qTrue]))⟩ :=
          List.mem_map.mpr ⟨rc, hrc_mem, rfl⟩
        refine ⟨st', hcb_sub st' hst'_in_cb, ?_⟩
        have hp_len' : st'.pLayers.length = r + 1 := by
          simp [st', allP, hp_len]; omega
        have hq_len' : st'.qLayers.length = r + 1 := by
          simp [st', allQ, hq_len]; omega
        have hPe_new : aLayer P r = evalLayer pNew := by
          ext w
          rw [aLayer_coeff, evalLayer_coeff]
          by_cases haw : aCount w = r
          · rw [ite_eq_left haw]
            by_cases hbbb : [AB.b, AB.b, AB.b] <+: w
            · have hP0' : P.coeff w = 0 := coeff_eq_zero_of_bDeg_lt hPp (by
                rcases hbbb with ⟨t, rfl⟩; simp; omega)
              have hpNew0 : layerCoeff pNew w = 0 := by
                by_contra hnz
                have hmem_fst := mem_fst_of_layerCoeff_ne_zero hnz
                obtain ⟨pref, hmem_p, k, _, rfl⟩ := hrc_dom w hmem_fst
                rw [hzip_fst] at hmem_p
                have hps := hprefs_spec pref hmem_p
                exact not_prefix_bbb_append_of_getLast_a hps.2.2.2 hps.2.2.1 hbbb
              rw [hP0', hpNew0]
            · obtain ⟨hne_p, hw_eq, hlast_p, hap_p⟩ := splitLastA_of_aCount_pos (by rw [haw]; omega)
              set pref := (splitLastA w).1
              set k := (splitLastA w).2
              have hnot_pref : ¬ ([AB.b, AB.b, AB.b] <+: pref) := by
                intro hpre
                apply hbbb
                rw [hw_eq]
                exact hpre.trans (List.prefix_append _ _)
              by_cases hpref_in : pref ∈ activePrefs
              · have hps := hprefs_spec pref hpref_in
                by_cases hk : k < 5 - bCount pref
                · rw [hrc_eq w ⟨pref, by rw [hzip_fst]; exact hpref_in, k, hk, hw_eq⟩]
                · have hbc : bCount w = bCount pref + k := by
                    rw [hw_eq, bCount_append]; simp [bCount]
                  have hP0' : P.coeff w = 0 := coeff_eq_zero_of_bDeg_lt hPp (by
                    rw [hd2, hbc]; omega)
                  have hpNew0 : layerCoeff pNew w = 0 := by
                    by_contra hnz
                    have hmem_fst := mem_fst_of_layerCoeff_ne_zero hnz
                    obtain ⟨pref2, hmem2, k2, hk2, heq2⟩ := hrc_dom w hmem_fst
                    rw [hzip_fst] at hmem2
                    have hps2 := hprefs_spec pref2 hmem2
                    have hs1 := splitLastA_append_replicate_b hps2.2.2.2 k2
                    have hs2 := splitLastA_append_replicate_b hlast_p k
                    rw [← heq2, hw_eq, hs2] at hs1
                    injection hs1 with hp_eq hk_eq
                    subst hp_eq hk_eq
                    omega
                  rw [hP0', hpNew0]
              · have hpNew0 : layerCoeff pNew w = 0 := by
                  by_contra hnz
                  have hmem_fst := mem_fst_of_layerCoeff_ne_zero hnz
                  obtain ⟨pref2, hmem2, k2, _, heq2⟩ := hrc_dom w hmem_fst
                  rw [hzip_fst] at hmem2
                  have hps2 := hprefs_spec pref2 hmem2
                  have hs1 := splitLastA_append_replicate_b hps2.2.2.2 k2
                  have hs2 := splitLastA_append_replicate_b hlast_p k
                  rw [← heq2, hw_eq, hs2] at hs1
                  injection hs1 with hp_eq _
                  subst hp_eq
                  exact hpref_in hmem2
                have hzero_res : ∀ j : ℕ,
                    (forcingLayer P Q r - aLayer Q r).coeff (pref ++ List.replicate j AB.b) = 0 := by
                  intro j
                  rw [← hres_eq, evalLayer_coeff]
                  refine mem_normalizeLayer_fst_eq_zero_of_not_mem ?_
                  intro hmem_res
                  apply hpref_in
                  rw [mem_dedupWords_iff, List.mem_map]
                  dsimp only [rawWords]
                  refine ⟨pref ++ List.replicate j AB.b, List.mem_append_left _ hmem_res, ?_⟩
                  rw [splitLastA_append_replicate_b hlast_p j]
                have hP0' : P.coeff w = 0 := by
                  rw [hw_eq]
                  exact zero_row_P_eq_zero hPp (by omega) hPa0 hQa0 heq hr2 (by rw [hap_p, haw])
                    hlast_p hnot_pref hzero_res k
                rw [hP0', hpNew0]
          · rw [ite_eq_right haw]
            symm
            by_contra hnz
            have hmem_fst := mem_fst_of_layerCoeff_ne_zero hnz
            obtain ⟨pref2, hmem2, k2, _, heq2⟩ := hrc_dom w hmem_fst
            rw [hzip_fst] at hmem2
            have hps2 := hprefs_spec pref2 hmem2
            have haw2 : aCount w = r := by
              rw [heq2, aCount_append, hps2.2.1]
              simp [aCount, List.count_replicate]
            exact haw haw2
        have hPe' : ∀ i, i ≤ r → aLayer P i = evalLayer (st'.pLayers[i]!) := by
          intro i hi
          rcases eq_or_lt_of_le hi with rfl | hlt
          · dsimp [st', allP]
            rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega),
              Option.getD_some, List.getElem_append_right (by omega), List.getElem_singleton]
            exact hPe_new
          · have hi_le : i ≤ r - 1 := by omega
            have hget : st'.pLayers[i]! = st.pLayers[i]! := by
              dsimp [st', allP]
              have hlt1 : i < st.pLayers.length := by omega
              have hlt2 : i < (st.pLayers ++ [pNew]).length := by simp; omega
              rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hlt2,
                List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hlt1,
                Option.getD_some, Option.getD_some, List.getElem_append_left hlt1]
            rw [hget]
            exact hPe i hi_le
        have hQe' : ∀ i, i ≤ r → aLayer Q i = evalQLayer (st'.qLayers[i]!) := by
          intro i hi
          rcases eq_or_lt_of_le hi with rfl | hlt
          · dsimp [st', allQ]
            rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega),
              Option.getD_some, List.getElem_append_right (by omega), List.getElem_singleton]
            exact hQr_eq
          · have hi_le : i ≤ r - 1 := by omega
            have hget : st'.qLayers[i]! = st.qLayers[i]! := by
              dsimp [st', allQ]
              have hlt1 : i < st.qLayers.length := by omega
              have hlt2 : i < (st.qLayers ++ [qTrue]).length := by simp; omega
              rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hlt2,
                List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hlt1,
                Option.getD_some, Option.getD_some, List.getElem_append_left hlt1]
            rw [hget]
            exact hQe i hi_le
        have hknown' : ∀ w ∈ st'.knownC, w ∈ C := by
          intro w hw
          dsimp [st', newKnown] at hw
          rw [mem_extendKnown] at hw
          rcases hw with hwk | hwnew
          · exact hknownC w hwk
          · simp only [List.mem_append] at hwnew
            rcases hwnew with (hwq | hwc) | hwt
            · exact hacc_sub w (List.mem_append_left _ hwq)
            · exact hrc_C w hwc
            · simp only [tops, topWordsStep, List.mem_flatMap, List.mem_map, List.mem_filter,
                Bool.and_eq_true, beq_iff_eq] at hwt
              rcases hwt with ⟨u, ⟨L1, hL1_mem, ⟨⟨u', c'⟩, ⟨_, hb_u, hc_u⟩, rfl⟩⟩,
                ⟨v, ⟨L2, hL2_mem, hv_mem, hb_v⟩, rfl⟩⟩
              obtain ⟨i, hi_lt, rfl⟩ := List.getElem_of_mem hL1_mem
              obtain ⟨j, hj_lt, rfl⟩ := List.getElem_of_mem hL2_mem
              have hi_le : i ≤ r := by
                dsimp [allP] at hi_lt
                simp only [List.length_append, List.length_singleton] at hi_lt
                omega
              have hj_le : j ≤ r := by
                dsimp [allQ] at hj_lt
                simp only [List.length_append, List.length_singleton] at hj_lt
                omega
              have hPu : P.coeff u' = 1 := by
                have hL := hPe' i hi_le
                have hget_i : st'.pLayers[i]! = st'.pLayers[i] := by
                  rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi_lt]; rfl
                rw [hget_i] at hL
                have hc' := congrArg (fun F : FPS AB ℤ => F.coeff u') hL
                rw [evalLayer_coeff, hc_u, aLayer_coeff] at hc'
                split_ifs at hc'
                · exact hc'
                · simp at hc'
              have hQv : Q.coeff v = 1 := by
                have hL := hQe' j hj_le
                have hget_j : st'.qLayers[j]! = st'.qLayers[j] := by
                  rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hj_lt]; rfl
                rw [hget_j] at hL
                have hc_q := congrArg (fun F : FPS AB ℤ => F.coeff v) hL
                have hge1 : 1 ≤ (evalQLayer (st'.qLayers[j])).coeff v :=
                  coeff_evalQLayer_ge_one hv_mem
                rw [← hc_q, aLayer_coeff] at hge1
                split_ifs at hge1
                · have htop_v := htop.2 v
                  rw [bLayer_coeff, ite_eq_left (by rw [he1]; exact hb_v)] at htop_v
                  rcases htop_v with h0 | h1 <;> omega
                · omega
              have htop_eq := (bLayer_top_eq hCfin hPp hQp heq).1
              have hmul := bLayer_top_single_b_mul_coeff P Q (bDeg P) (bDeg Q)
                (u := u') (v := v) (by rw [hd2]; exact hb_u) (by rw [he1]; exact hb_v)
              have hbw : bCount (u' ++ [AB.b] ++ v) = bDeg P + bDeg Q + 1 := by
                rw [bCount_append, bCount_append, hb_u, hb_v, hd2, he1]; simp [bCount]
              have htop_c := congrArg (fun F : FPS AB ℤ => F.coeff (u' ++ [AB.b] ++ v)) htop_eq
              rw [bLayer_coeff, ite_eq_left hbw, hmul, hPu, hQv, mul_one] at htop_c
              by_contra hnotC
              have h0 := FPS.char_coeff_not_mem hnotC (R := ℤ)
              rw [htop_c] at h0
              exact absurd h0 (by decide)
        exact ⟨hp_len', hq_len', hPe', hQe', hknown'⟩

theorem advanceAll_sound {C : Set (List AB)} (hC : IsMaximalCode C) (hCfin : C.Finite)
    (hX2 : ∀ w ∈ X2, w ∈ C) (hCap : ∀ w ∈ C, bCount w ≤ 4)
    {P Q : FPS AB ℤ} (hPp : P.IsPoly) (hQp : Q.IsPoly)
    (hP0 : P.coeff [] = 1) (hQ0 : Q.coeff [] = 1)
    (heq : FPS.char C - 1 = P * (FPS.alpha AB - 1) * Q)
    (hd2 : bDeg P = 2) (he1 : bDeg Q = 1)
    (hPa0 : aLayer P 0 = 1 + FPS.single [AB.b] 1 + FPS.single [AB.b, AB.b] 1)
    (hQa0 : aLayer Q 0 = 1)
    {r : ℕ} (hr : r = 2 ∨ r = 3 ∨ r = 4)
    {states : List RankState} {certs : List StepCert} {nextStates : List RankState}
    (hex : ∃ st ∈ states, StateSound C P Q (r - 1) st)
    (hadv : advanceAll r states certs = some nextStates) :
    ∃ st' ∈ nextStates, StateSound C P Q r st' := by
  dsimp only [advanceAll] at hadv
  have hlen_eq : states.length = certs.length := by
    by_contra h
    have hne : (states.length != certs.length) = true := by simp [h]
    simp [hne] at hadv
  have hlen_bne : (states.length != certs.length) = false := by simp [hlen_eq]
  simp only [hlen_bne, Bool.false_eq_true, ↓reduceIte,
    Option.bind_eq_bind, Option.pure_def] at hadv
  rw [Option.bind_eq_some_iff] at hadv
  · rcases hadv with ⟨lists, hmapM, hret⟩
    injection hret with hnext
    subst hnext
    rcases hex with ⟨st, hst_mem, hst_sound⟩
    obtain ⟨idx, hidx_lt, rfl⟩ := List.getElem_of_mem hst_mem
    have hzip_mem : (states[idx], certs[idx]'(by omega)) ∈ states.zip certs := by
      have hzip_len : (states.zip certs).length = states.length := by
        rw [List.length_zip, hlen_eq, min_self]
      have hget : (states.zip certs)[idx]'(by omega) = (states[idx], certs[idx]'(by omega)) :=
        List.getElem_zip
      rw [← hget]
      exact List.getElem_mem (by omega)
    obtain ⟨children, hadv_st, hch_mem⟩ := mem_of_mem_mapM hmapM hzip_mem
    obtain ⟨st', hst'_mem, hst'_sound⟩ :=
      advanceState_sound hC hCfin hX2 hCap hPp hQp hP0 hQ0 heq hd2 he1 hPa0 hQa0 hr
        hst_sound hadv_st
    exact ⟨st', List.mem_flatten.mpr ⟨children, hch_mem, hst'_mem⟩, hst'_sound⟩

theorem m3_rank5_kill {C : Set (List AB)} (hC : IsMaximalCode C)
    {P Q : FPS AB ℤ} (hPp : P.IsPoly) (hQp : Q.IsPoly)
    (heq : FPS.char C - 1 = P * (FPS.alpha AB - 1) * Q)
    (hd2 : bDeg P = 2) (he1 : bDeg Q = 1)
    (hPa0 : aLayer P 0 = 1 + FPS.single [AB.b] 1 + FPS.single [AB.b, AB.b] 1)
    (hQa0 : aLayer Q 0 = 1)
    {st : RankState} (hst : StateSound C P Q 4 st)
    (hk5 : checkRank5Kill st = true) : False := by
  rcases hst with ⟨hp_len, hq_len, hPe, hQe, hknownC⟩
  simp only [checkRank5Kill, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true,
    decide_eq_true_eq, List.all_eq_true] at hk5
  rcases hk5 with ⟨⟨⟨⟨hp5, hq5⟩, ⟨⟨hf0, hf1⟩, hf2⟩⟩, hab_or⟩, hbase⟩
  have hFr5 : evalLayer (computeFr 5 st.pLayers st.qLayers) = forcingLayer P Q 5 :=
    evalLayer_computeFr (by decide) hp_len hq_len
      (fun i hi => hPe i (by omega)) (fun i hi => hQe i (by omega))
  let w0 : List AB := [AB.a, AB.a, AB.a, AB.a, AB.b, AB.a]
  let w1 : List AB := [AB.a, AB.a, AB.a, AB.a, AB.b, AB.a, AB.b]
  let w2 : List AB := [AB.a, AB.a, AB.a, AB.a, AB.b, AB.a, AB.b, AB.b]
  have hf0' : (forcingLayer P Q 5).coeff w0 = 0 := by
    rw [← hFr5, evalLayer_coeff]; exact hf0
  have hf1' : (forcingLayer P Q 5).coeff w1 = 1 := by
    rw [← hFr5, evalLayer_coeff]; exact hf1
  have hf2' : (forcingLayer P Q 5).coeff w2 = 0 := by
    rw [← hFr5, evalLayer_coeff]; exact hf2
  have hrow0 := m3_row_char_eq hPa0 hQa0 heq (r := 5) (by decide) (pref := w0)
    (by decide) rfl (by decide) 0
  have hrow1 := m3_row_char_eq hPa0 hQa0 heq (r := 5) (by decide) (pref := w0)
    (by decide) rfl (by decide) 1
  have hrow2 := m3_row_char_eq hPa0 hQa0 heq (r := 5) (by decide) (pref := w0)
    (by decide) rfl (by decide) 2
  have hw0_eq : w0 ++ List.replicate 0 AB.b = w0 := rfl
  have hw1_eq : w0 ++ List.replicate 1 AB.b = w1 := rfl
  have hw2_eq : w0 ++ List.replicate 2 AB.b = w2 := rfl
  rw [hw0_eq, sub_coeff, aLayer_coeff, ite_eq_left (by decide : aCount w0 = 5), hf0', zero_sub] at hrow0
  rw [hw1_eq, sub_coeff, aLayer_coeff, ite_eq_left (by decide : aCount w1 = 5), hf1'] at hrow1
  rw [hw2_eq, sub_coeff, aLayer_coeff, ite_eq_left (by decide : aCount w2 = 5), hf2'] at hrow2
  have hp2 : P.coeff w2 = 0 := coeff_eq_zero_of_bDeg_lt hPp (by rw [hd2]; decide)
  have hq1 : Q.coeff w1 = 0 := coeff_eq_zero_of_bDeg_lt hQp (by rw [he1]; decide)
  have hq2 : Q.coeff w2 = 0 := coeff_eq_zero_of_bDeg_lt hQp (by rw [he1]; decide)
  simp only [↓reduceIte, Nat.succ_ne_zero, hp2, hq1, hq2, sub_zero] at hrow0 hrow1 hrow2
  rw [show (1 - 1 : ℕ) = 0 from rfl, hw0_eq] at hrow1
  rw [show (2 - 1 : ℕ) = 1 from rfl, hw1_eq] at hrow2
  have hsum : (FPS.char C : FPS AB ℤ).coeff w0 + (FPS.char C : FPS AB ℤ).coeff w1 +
      (FPS.char C : FPS AB ℤ).coeff w2 = 1 - Q.coeff w0 := by
    linarith
  have hq0_char : Q.coeff w0 = (FPS.char C : FPS AB ℤ).coeff ([AB.b, AB.b, AB.b] ++ w0) :=
    m3_q_coeff_eq_char_bbb hPp hQp (by omega) (by omega) hPa0 hQa0 heq (r := 5) (by decide) (by decide)
  have hbase_C : ∀ w ∈ rank5Base, w ∈ C := fun w hw => hknownC w (hbase w hw)
  by_cases hq0_mem : [AB.b, AB.b, AB.b] ++ w0 ∈ C
  · have hsub : ({w | w ∈ [AB.b, AB.b, AB.b, AB.a, AB.a, AB.a, AB.a, AB.b, AB.a] :: rank5Base} : Set (List AB)) ⊆ C := by
      intro w hw
      rcases List.mem_cons.mp hw with rfl | hwb
      · exact hq0_mem
      · exact hbase_C w hwb
    exact not_isCode_of_verifyUDFail check_r5_bbbaaaaba (isCode_subset_here hC.isCode hsub)
  · have hq0_0 : Q.coeff w0 = 0 := by rw [hq0_char, FPS.char_coeff_not_mem hq0_mem]
    rw [hq0_0, sub_zero] at hsum
    have h_or : w0 ∈ C ∨ w1 ∈ C ∨ w2 ∈ C := by
      by_contra hnot
      push Not at hnot
      rw [FPS.char_coeff_not_mem hnot.1, FPS.char_coeff_not_mem hnot.2.1,
        FPS.char_coeff_not_mem hnot.2.2] at hsum
      norm_num at hsum
    have hab_C : [AB.a, AB.b, AB.a, AB.b] ∈ C ∨ [AB.a, AB.b, AB.a, AB.b, AB.b] ∈ C := by
      rcases hab_or with h1 | h2
      · exact Or.inl (hknownC _ h1)
      · exact Or.inr (hknownC _ h2)
    have hkill_pair : ∀ (w v : List AB), w ∈ C → v ∈ C →
        ∀ xs ys, verifyUDFail (w :: v :: rank5Base) xs ys = true → False := by
      intro w v hw hv xs ys hfail
      have hsub : ({x | x ∈ w :: v :: rank5Base} : Set (List AB)) ⊆ C := by
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hw
        · rcases List.mem_cons.mp hx' with rfl | hxb
          · exact hv
          · exact hbase_C x hxb
      exact not_isCode_of_verifyUDFail hfail (isCode_subset_here hC.isCode hsub)
    rcases h_or with hw0C | hw1C | hw2C
    · rcases hab_C with hv1 | hv2
      · exact hkill_pair w0 [AB.a, AB.b, AB.a, AB.b] hw0C hv1 [0, 10] [9, 8] check_r5_aaaaba_abab
      · exact hkill_pair w0 [AB.a, AB.b, AB.a, AB.b, AB.b] hw0C hv2 [0, 10] [9, 8] check_r5_aaaaba_ababb
    · rcases hab_C with hv1 | hv2
      · exact hkill_pair w1 [AB.a, AB.b, AB.a, AB.b] hw1C hv1 [10, 0] [11, 1] check_r5_aaaabab_abab
      · exact hkill_pair w1 [AB.a, AB.b, AB.a, AB.b, AB.b] hw1C hv2 [11, 1, 10] [10, 0, 2, 8] check_r5_aaaabab_ababb
    · rcases hab_C with hv1 | hv2
      · exact hkill_pair w2 [AB.a, AB.b, AB.a, AB.b] hw2C hv1 [10, 0, 10] [11, 1, 2, 8] check_r5_aaaababb_abab
      · exact hkill_pair w2 [AB.a, AB.b, AB.a, AB.b, AB.b] hw2C hv2 [10, 0] [11, 1] check_r5_aaaababb_ababb

theorem runChain_sound {C : Set (List AB)} (hC : IsMaximalCode C) (hCfin : C.Finite)
    (hX2 : ∀ w ∈ X2, w ∈ C) (hCap : ∀ w ∈ C, bCount w ≤ 4)
    {P Q : FPS AB ℤ} (hPp : P.IsPoly) (hQp : Q.IsPoly)
    (hP0 : P.coeff [] = 1) (hQ0 : Q.coeff [] = 1)
    (heq : FPS.char C - 1 = P * (FPS.alpha AB - 1) * Q)
    (hd2 : bDeg P = 2) (he1 : bDeg Q = 1)
    (hPa0 : aLayer P 0 = 1 + FPS.single [AB.b] 1 + FPS.single [AB.b, AB.b] 1)
    (hQa0 : aLayer Q 0 = 1)
    {init : RankState} {c2 c3 c4 : List StepCert}
    (hinit : StateSound C P Q 1 init)
    (hrun : runChain init c2 c3 c4 = true) : False := by
  dsimp only [runChain] at hrun
  cases h2 : advanceAll 2 [init] c2 with
  | none => rw [h2] at hrun; simp at hrun
  | some s2 =>
    rw [h2] at hrun
    dsimp only at hrun
    cases h3 : advanceAll 3 s2 c3 with
    | none => rw [h3] at hrun; simp at hrun
    | some s3 =>
      rw [h3] at hrun
      dsimp only at hrun
      cases h4 : advanceAll 4 s3 c4 with
      | none => rw [h4] at hrun; simp at hrun
      | some s4 =>
        rw [h4] at hrun
        dsimp only at hrun
        have hs2 := advanceAll_sound hC hCfin hX2 hCap hPp hQp hP0 hQ0 heq hd2 he1 hPa0 hQa0
          (Or.inl rfl) ⟨init, List.mem_cons_self, hinit⟩ h2
        have hs3 := advanceAll_sound hC hCfin hX2 hCap hPp hQp hP0 hQ0 heq hd2 he1 hPa0 hQa0
          (Or.inr (Or.inl rfl)) hs2 h3
        have hs4 := advanceAll_sound hC hCfin hX2 hCap hPp hQp hP0 hQ0 heq hd2 he1 hPa0 hQa0
          (Or.inr (Or.inr rfl)) hs3 h4
        rcases hs4 with ⟨st4, hst4_mem, hst4_sound⟩
        have hall := List.all_eq_true.mp hrun st4 hst4_mem
        exact m3_rank5_kill hC hPp hQp heq hd2 he1 hPa0 hQa0 hst4_sound hall

private def initState0 : RankState :=
  ⟨[[([], 1), ([AB.b], 1), ([AB.b, AB.b], 1)], [([AB.a], 1)]],
   [[[]], [[AB.a, AB.b]]],
   X2 ++ [[AB.b, AB.b, AB.b], [AB.b, AB.a], [AB.b, AB.b, AB.a], [AB.b, AB.b, AB.b, AB.a, AB.b]]⟩

private def initState1 : RankState :=
  ⟨[[([], 1), ([AB.b], 1), ([AB.b, AB.b], 1)], [([AB.a], 1), ([AB.b, AB.b, AB.a], 1)]],
   [[[]], [[AB.a, AB.b]]],
   X2 ++ [[AB.b, AB.b, AB.b], [AB.b, AB.a], [AB.b, AB.b, AB.a, AB.b],
     [AB.b, AB.b, AB.b, AB.a, AB.b], [AB.b, AB.b, AB.a, AB.b, AB.a, AB.b]]⟩

end Soundness

section FastCertificateChecker

abbrev W := ℕ × ℕ

def wEnc : List AB → W
  | [] => (0, 0)
  | AB.a :: rest => let p := wEnc rest; (p.1 + 1, 2 * p.2)
  | AB.b :: rest => let p := wEnc rest; (p.1 + 1, 2 * p.2 + 1)

private def wAppend (u v : W) : W := (u.1 + v.1, u.2 + v.2 * (2 ^ u.1))
private def wRepB (k : ℕ) : W := (k, (2 ^ k) - 1)
private def wRepA (k : ℕ) : W := (k, 0)

private def wBCountAux : ℕ → ℕ → ℕ
  | 0, _ => 0
  | l + 1, b => b % 2 + wBCountAux l (b / 2)

private def wBCount (w : W) : ℕ := wBCountAux w.1 w.2
private def wACount (w : W) : ℕ := w.1 - wBCount w
private def wHasPrefixBBB (w : W) : Bool := 3 ≤ w.1 && w.2 % 8 == 7
private def wLastIsA (w : W) : Bool := 0 < w.1 && w.2 < (2 ^ (w.1 - 1))

private def wStripB : ℕ → ℕ → W
  | 0, _ => (0, 0)
  | l + 1, b =>
    let p := 2 ^ l
    if p ≤ b then wStripB l (b - p) else (l + 1, b)

private def wSplitLastAFst (w : W) : W := wStripB w.1 w.2

private inductive WTrie where
  | empty
  | node (has : Bool) (c0 c1 : WTrie)

private def wtMem : WTrie → ℕ → ℕ → Bool
  | .empty, _, _ => false
  | .node has _ _, 0, _ => has
  | .node _ c0 c1, l + 1, b =>
    if b % 2 == 0 then wtMem c0 l (b / 2) else wtMem c1 l (b / 2)

private def wtInsert : WTrie → ℕ → ℕ → WTrie
  | .empty, 0, _ => .node true .empty .empty
  | .empty, l + 1, b =>
    if b % 2 == 0 then .node false (wtInsert .empty l (b / 2)) .empty
    else .node false .empty (wtInsert .empty l (b / 2))
  | .node _ c0 c1, 0, _ => .node true c0 c1
  | .node has c0 c1, l + 1, b =>
    if b % 2 == 0 then .node has (wtInsert c0 l (b / 2)) c1
    else .node has c0 (wtInsert c1 l (b / 2))

private def wtOfList (xs : List W) : WTrie :=
  xs.foldl (fun t w => wtInsert t w.1 w.2) .empty

private def wDedupFilter (t : WTrie) : List W → List W
  | [] => []
  | x :: xs => if wtMem t x.1 x.2 then wDedupFilter t xs else x :: wDedupFilter (wtInsert t x.1 x.2) xs

private def wDedupWords (xs : List W) : List W := wDedupFilter .empty xs

private def wExtendKnownGo (t : WTrie) (accRev : List W) : List W → List W × WTrie
  | [] => (accRev.reverse, t)
  | x :: xs =>
    if wtMem t x.1 x.2 then wExtendKnownGo t accRev xs
    else wExtendKnownGo (wtInsert t x.1 x.2) (x :: accRev) xs

private def wExtendKnown (base : List W) (baseTrie : WTrie) (extras : List W) : List W × WTrie :=
  let res := wExtendKnownGo baseTrie [] extras
  (base ++ res.1, res.2)

private abbrev WLayer := List (W × ℤ)

private def toWLayer (L : Layer) : WLayer := L.map fun (u, c) => (wEnc u, c)

private def wLayerCoeff : WLayer → W → ℤ
  | [], _ => 0
  | (u, c) :: rest, w => if u == w then c + wLayerCoeff rest w else wLayerCoeff rest w

private def wAddCoeff (acc : WLayer) (p : W × ℤ) : WLayer :=
  if p.2 == 0 then acc else
  match acc with
  | [] => [p]
  | (u, c) :: rest =>
    if u == p.1 then
      if c + p.2 == 0 then rest else (u, c + p.2) :: rest
    else (u, c) :: wAddCoeff rest p

private def wNormalizeLayer (L : WLayer) : WLayer :=
  L.foldl wAddCoeff []

private def wMulLayerQ (L1 : WLayer) (Q : List W) (mid : W) (sign : ℤ) : WLayer :=
  if sign == 1 then
    L1.flatMap fun (u, a) => Q.map fun v => (wAppend u (wAppend mid v), a)
  else
    L1.flatMap fun (u, a) => Q.map fun v => (wAppend u (wAppend mid v), -a)

private def wComputeFr (r : ℕ) (ps : List WLayer) (qs : List (List W)) : WLayer :=
  let aTerms := (List.range r).flatMap fun i =>
    wMulLayerQ (ps.getD i []) (qs.getD (r - 1 - i) []) (1, 0) 1
  let bTerms := (List.range (r - 1)).flatMap fun j =>
    let i := j + 1
    let qi := qs.getD (r - i) []
    wMulLayerQ (ps.getD i []) qi (1, 1) 1 ++ wMulLayerQ (ps.getD i []) qi (0, 0) (-1)
  aTerms ++ bTerms

private def wFlatten : List W → W
  | [] => (0, 0)
  | w :: ws => wAppend w (wFlatten ws)

private def verifyUDFailW (dict : List W) (xs ys : List ℕ) : Bool :=
  let n := dict.length
  xs.all (· < n) && ys.all (· < n) &&
  (let wx := xs.map (dict.getD · (0, 0))
   let wy := ys.map (dict.getD · (0, 0))
   wx != wy && wFlatten wx == wFlatten wy)

private def wQDomain (r : ℕ) : List W :=
  wRepA r :: (List.range (r + 1)).map fun k =>
    wAppend (wRepA k) (wAppend (1, 1) (wRepA (r - k)))

private def evalBuildRowAux (pb : ℕ) (pos : List ℕ) :
    ℕ → ℤ → List W → List ℤ → WLayer → Option WLayer
  | _, _, [], _, accRev => some accRev.reverse
  | _, _, _, [], accRev => some accRev.reverse
  | k, prevC, d :: ds, rv :: rvs, accRev =>
    let c := prevC + rv - (if k ∈ pos then 1 else 0)
    let ok := if pb ≤ 2 then
        if 2 - pb < k then c == 0
        else if k == 2 - pb then c == 0 || c == 1
        else true
      else c == 0
    if !ok then none
    else
      let accNext := if c == 0 then accRev else (d, c) :: accRev
      evalBuildRowAux pb pos (k + 1) c ds rvs accNext

private def wProcessRow (acc : List W) (resNorm : WLayer) (required : List W)
    (pref : W) (wits : List (ℕ × List ℕ × List ℕ)) :
    Option (List (WLayer × List W)) :=
  let pb := wBCount pref
  let len := 5 - pb
  let dom := (List.range len).map fun k => wAppend pref (wRepB k)
  if !(wits.all fun (k, xs, ys) => k < len && verifyUDFailW (dom.getD k (0, 0) :: acc) xs ys) then
    none
  else
    let badK := wits.map Prod.fst
    let resVals := dom.map fun w => wLayerCoeff resNorm w
    let tot := resVals.sum
    let mustK := (List.range len).filter fun k => dom.getD k (0, 0) ∈ required
    let availK := (List.range len).filter fun k => 0 < pb + k
    if !(mustK.all fun k => k ∈ availK && k ∉ badK) || tot < (mustK.length : ℤ) || (availK.length : ℤ) < tot then
      some []
    else
      let exList := combSublists (tot.toNat - mustK.length) (availK.filter fun k => k ∉ mustK && k ∉ badK)
      some <| exList.filterMap fun ex =>
        let pos := mustK ++ ex
        match evalBuildRowAux pb pos 0 0 dom resVals [] with
        | some pRow => some (pRow, pos.map (dom.getD · (0, 0)))
        | none => none

private def wTopWordsStep (allP : List WLayer) (allQ : List (List W)) : List W :=
  let topP := allP.flatMap fun L =>
    (L.filter fun p => wBCount p.1 == 2 && wLayerCoeff L p.1 == 1).map Prod.fst
  let topQ := allQ.flatMap fun L => L.filter fun v => wBCount v == 1
  topP.flatMap fun u => topQ.map fun v => wAppend u (wAppend (1, 1) v)

private structure WRankState where
  pLayers : List WLayer
  qLayers : List (List W)
  knownW  : List W
  knownT  : WTrie

private def toWRankState (st : RankState) : WRankState :=
  let kw := st.knownC.map wEnc
  ⟨st.pLayers.map toWLayer,
   st.qLayers.map (·.map wEnc),
   kw,
   wtOfList kw⟩

private def wExpandBranch (r : ℕ) (st : WRankState) (qCand : List W)
    (rowWits : List (List AB × List (ℕ × List ℕ × List ℕ))) :
    Option (List WRankState) :=
  let qCode := qCand.map fun u => wAppend (3, 7) u
  let acc := qCode ++ st.knownW
  let fr := wComputeFr r st.pLayers st.qLayers
  let resNorm := wNormalizeLayer (fr ++ qCand.map (·, -1))
  let required := st.knownW.filter fun w => !wHasPrefixBBB w && wACount w == r
  let rawWords := (resNorm.map Prod.fst) ++ required
  let activePrefs := wDedupWords (rawWords.map wSplitLastAFst)
  if !(activePrefs.all fun p => wBCount p ≤ 4 && wACount p == r &&
      !wHasPrefixBBB p && wLastIsA p) then
    none
  else if rowWits.map (fun p => wEnc p.1) != activePrefs then
    none
  else
    match (activePrefs.zip (rowWits.map Prod.snd)).mapM fun (pref, wits) =>
        wProcessRow acc resNorm required pref wits with
    | none => none
    | some optsPerRow =>
      let choices := prodList optsPerRow
      some <| choices.map fun rc =>
        let pNew := rc.flatMap Prod.fst
        let cNew := rc.flatMap Prod.snd
        let allP := st.pLayers ++ [pNew]
        let allQ := st.qLayers ++ [qCand]
        let tops := wTopWordsStep allP allQ
        let resKnown := wExtendKnown st.knownW st.knownT (qCode ++ cNew ++ tops)
        ⟨allP, allQ, resKnown.1, resKnown.2⟩

private def wAdvanceState (r : ℕ) (st : WRankState) (cert : StepCert) : Option (List WRankState) :=
  if !(cert.qPruned.all fun (u, xs, ys) =>
      verifyUDFailW (wAppend (3, 7) (wEnc u) :: st.knownW) xs ys) then
    none
  else
    let qDom := wQDomain r
    let qMust := qDom.filter fun u => let bu := wAppend (3, 7) u; wtMem st.knownT bu.1 bu.2
    let qPrunedW := cert.qPruned.map (fun p => wEnc p.1)
    let qMay := qDom.filter fun u => !(qPrunedW.any (· == u))
    let qOpt := qMay.filter fun u => u ∉ qMust
    let qSubs := combSublistsAll qOpt
    if qSubs.length != cert.qBranches.length then
      none
    else
      match (qSubs.zip cert.qBranches).mapM (fun (extra, branch) =>
          let qCand := qDom.filter fun u => u ∈ qMust || u ∈ extra
          let qCode := qCand.map fun u => wAppend (3, 7) u
          let acc := qCode ++ st.knownW
          match branch with
          | .fail xs ys =>
            if verifyUDFailW acc xs ys then some [] else none
          | .expand rowWits =>
            wExpandBranch r st qCand rowWits) with
      | none => none
      | some childLists => some childLists.flatten

private def wAdvanceAll (r : ℕ) (states : List WRankState) (certs : List StepCert) :
    Option (List WRankState) :=
  if states.length != certs.length then none
  else
    match (states.zip certs).mapM (fun (st, c) => wAdvanceState r st c) with
    | none => none
    | some lists => some lists.flatten

private def r5w0 : List AB := [AB.a, AB.a, AB.a, AB.a, AB.b, AB.a]
private def r5w1 : List AB := [AB.a, AB.a, AB.a, AB.a, AB.b, AB.a, AB.b]
private def r5w2 : List AB := [AB.a, AB.a, AB.a, AB.a, AB.b, AB.a, AB.b, AB.b]
private def w0W : W := wEnc r5w0
private def w1W : W := wEnc r5w1
private def w2W : W := wEnc r5w2
private def ababW : W := wEnc [AB.a, AB.b, AB.a, AB.b]
private def ababbW : W := wEnc [AB.a, AB.b, AB.a, AB.b, AB.b]
def rank5BaseW : List W := rank5Base.map wEnc

private def sumMulRow3Q (Q : List W) (mid : W) (sign : ℤ) (c1 : ℤ) (u : W) (acc : ℤ × ℤ × ℤ) :
    ℤ × ℤ × ℤ :=
  if sign == 1 then
    Q.foldl (fun b v =>
      let l := u.1 + mid.1 + v.1
      if l < 6 || 8 < l then b else
      let w := wAppend u (wAppend mid v)
      if w == w0W then (b.1 + c1, b.2.1, b.2.2)
      else if w == w1W then (b.1, b.2.1 + c1, b.2.2)
      else if w == w2W then (b.1, b.2.1, b.2.2 + c1)
      else b) acc
  else
    Q.foldl (fun b v =>
      let l := u.1 + mid.1 + v.1
      if l < 6 || 8 < l then b else
      let w := wAppend u (wAppend mid v)
      if w == w0W then (b.1 - c1, b.2.1, b.2.2)
      else if w == w1W then (b.1, b.2.1 - c1, b.2.2)
      else if w == w2W then (b.1, b.2.1, b.2.2 - c1)
      else b) acc

private def sumMulLayer3Q (L1 : WLayer) (Q : List W) (mid : W) (sign : ℤ) (acc : ℤ × ℤ × ℤ) :
    ℤ × ℤ × ℤ :=
  L1.foldl (fun a (u, c1) => sumMulRow3Q Q mid sign c1 u a) acc

private def checkFr5Base (ps : List WLayer) (allQ : List (List W)) : ℤ × ℤ × ℤ :=
  let aAcc := (List.range 4).foldl (fun acc i =>
    sumMulLayer3Q (ps.getD i []) (allQ.getD (4 - i) []) (1, 0) 1 acc) (0, 0, 0)
  (List.range 3).foldl (fun acc j =>
    let i := j + 1
    let qi := allQ.getD (5 - i) []
    let acc1 := sumMulLayer3Q (ps.getD i []) qi (1, 1) 1 acc
    sumMulLayer3Q (ps.getD i []) qi (0, 0) (-1) acc1) aAcc

private def checkFr5Tail (base : ℤ × ℤ × ℤ) (p4 : WLayer) (q0 q1 : List W) : Bool :=
  let acc1 := sumMulLayer3Q p4 q0 (1, 0) 1 base
  let acc2 := sumMulLayer3Q p4 q1 (1, 1) 1 acc1
  let acc3 := sumMulLayer3Q p4 q1 (0, 0) (-1) acc2
  acc3.1 == 0 && acc3.2.1 == 1 && acc3.2.2 == 0

private def wExpandLast (r : ℕ) (st : WRankState) (qCand : List W)
    (rowWits : List (List AB × List (ℕ × List ℕ × List ℕ))) : Bool :=
  let qCode := qCand.map fun u => wAppend (3, 7) u
  let acc := qCode ++ st.knownW
  let fr := wComputeFr r st.pLayers st.qLayers
  let resNorm := wNormalizeLayer (fr ++ qCand.map (·, -1))
  let required := st.knownW.filter fun w => !wHasPrefixBBB w && wACount w == r
  let rawWords := (resNorm.map Prod.fst) ++ required
  let activePrefs := wDedupWords (rawWords.map wSplitLastAFst)
  if !(activePrefs.all fun p => wBCount p ≤ 4 && wACount p == r &&
      !wHasPrefixBBB p && wLastIsA p) then
    false
  else if rowWits.map (fun p => wEnc p.1) != activePrefs then
    false
  else
    match (activePrefs.zip (rowWits.map Prod.snd)).mapM fun (pref, wits) =>
      wProcessRow acc resNorm required pref wits with
    | none => false
    | some optsPerRow =>
      let choices := prodList optsPerRow
      let allQ := st.qLayers ++ [qCand]
      let base := checkFr5Base st.pLayers allQ
      let q0 := allQ.getD 0 []
      let q1 := allQ.getD 1 []
      choices.all fun rc =>
        let pNew := rc.flatMap Prod.fst
        checkFr5Tail base pNew q0 q1

private def wAdvanceLast (r : ℕ) (st : WRankState) (cert : StepCert) : Bool :=
  st.pLayers.length == 4 && st.qLayers.length == 4 &&
  (wtMem st.knownT ababW.1 ababW.2 || wtMem st.knownT ababbW.1 ababbW.2) &&
  rank5BaseW.all (fun w => wtMem st.knownT w.1 w.2) &&
  (cert.qPruned.all fun (u, xs, ys) =>
      verifyUDFailW (wAppend (3, 7) (wEnc u) :: st.knownW) xs ys) &&
  (let qDom := wQDomain r
   let qMust := qDom.filter fun u => let bu := wAppend (3, 7) u; wtMem st.knownT bu.1 bu.2
   let qPrunedW := cert.qPruned.map (fun p => wEnc p.1)
   let qMay := qDom.filter fun u => !(qPrunedW.any (· == u))
   let qOpt := qMay.filter fun u => u ∉ qMust
   let qSubs := combSublistsAll qOpt
   qSubs.length == cert.qBranches.length &&
   (qSubs.zip cert.qBranches).all fun (extra, branch) =>
     let qCand := qDom.filter fun u => u ∈ qMust || u ∈ extra
     let qCode := qCand.map fun u => wAppend (3, 7) u
     let acc := qCode ++ st.knownW
     match branch with
     | .fail xs ys => verifyUDFailW acc xs ys
     | .expand rowWits => wExpandLast r st qCand rowWits)

private def groupByCounts {α : Type*} : List ℕ → List α → List (List α)
  | [], _ => []
  | k :: ks, xs => xs.take k :: groupByCounts ks (xs.drop k)

private def wCheckSubtree (st : WRankState) (c3 : StepCert) (c4g : List StepCert) : Bool :=
  match wAdvanceState 3 st c3 with
  | none => false
  | some out => out.length == c4g.length && (out.zip c4g).all fun (s, c) => wAdvanceLast 4 s c

private def wCheckHeader (init : RankState) (c2 c3s : List StepCert) (c4gs : List (List StepCert)) : Bool :=
  match wAdvanceAll 2 [toWRankState init] c2 with
  | none => false
  | some s2 => s2.length == c3s.length && c3s.length == c4gs.length

private def wCheckRange (init : RankState) (c2 c3s : List StepCert)
    (c4gs : List (List StepCert)) (lo hi : ℕ) : Bool :=
  match wAdvanceAll 2 [toWRankState init] c2 with
  | none => false
  | some s2 =>
    let tri := ((s2.zip (c3s.zip c4gs)).drop lo).take (hi - lo)
    tri.all fun (st, c3, c4g) => wCheckSubtree st c3 c4g

/-! ### Encoding & Trie Soundness Lemmas -/


/-! ### Encoding & Trie Soundness Lemmas -/

private lemma wEnc_fst (w : List AB) : (wEnc w).1 = w.length := by
  induction w with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [wEnc, ih]

private lemma wEnc_append (u v : List AB) : wEnc (u ++ v) = wAppend (wEnc u) (wEnc v) := by
  induction u with
  | nil => simp [wEnc, wAppend]
  | cons x xs ih =>
    cases x
    · simp only [List.cons_append, wEnc, wAppend, ih, Nat.pow_succ']
      ext <;> [omega; ring]
    · simp only [List.cons_append, wEnc, wAppend, ih, Nat.pow_succ']
      ext <;> [omega; ring]

private lemma wEnc_inj {u v : List AB} (h : wEnc u = wEnc v) : u = v := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => rfl
    | cons y ys => cases y <;> simp [wEnc] at h
  | cons x xs ih =>
    cases v with
    | nil => cases x <;> simp [wEnc] at h
    | cons y ys =>
      cases x <;> cases y <;> simp [wEnc] at h
      · exact congrArg (AB.a :: ·) (ih (Prod.ext (by omega) (by omega)))
      · omega
      · omega
      · exact congrArg (AB.b :: ·) (ih (Prod.ext (by omega) (by omega)))

private lemma wEnc_beq (u v : List AB) : (wEnc u == wEnc v) = (u == v) := by
  cases h : (u == v)
  · simp only [beq_eq_false_iff_ne] at h ⊢
    intro heq
    exact h (wEnc_inj heq)
  · simp only [beq_iff_eq] at h ⊢
    rw [h]

private lemma wEnc_repA (k : ℕ) : wEnc (List.replicate k AB.a) = wRepA k := by
  induction k with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, wEnc, ih, wRepA]

private lemma wEnc_repB (k : ℕ) : wEnc (List.replicate k AB.b) = wRepB k := by
  induction k with
  | zero => rfl
  | succ n ih =>
    have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    simp only [List.replicate_succ, wEnc, ih, wRepB, Nat.pow_succ']
    ext <;> omega

private lemma wBCount_wEnc (w : List AB) : wBCount (wEnc w) = bCount w := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    have h1 : wBCountAux (wEnc xs).1 (wEnc xs).2 = bCount xs := ih
    have hab : (AB.a == AB.b) = false := rfl
    have hbb : (AB.b == AB.b) = true := rfl
    cases x
    · have hmod : (2 * (wEnc xs).2) % 2 = 0 := by omega
      have hdiv : (2 * (wEnc xs).2) / 2 = (wEnc xs).2 := by omega
      simp only [wBCount, wEnc, wBCountAux, hmod, hdiv]
      rw [h1]
      simp only [bCount, List.count_cons, hab, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      omega
    · have hmod : (2 * (wEnc xs).2 + 1) % 2 = 1 := by omega
      have hdiv : (2 * (wEnc xs).2 + 1) / 2 = (wEnc xs).2 := by omega
      simp only [wBCount, wEnc, wBCountAux, hmod, hdiv]
      rw [h1]
      simp only [bCount, List.count_cons, hbb, ↓reduceIte]
      omega

private lemma aCount_add_bCount (w : List AB) : aCount w + bCount w = w.length := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> simp [aCount, bCount] at ih ⊢ <;> omega

private lemma wACount_wEnc (w : List AB) : wACount (wEnc w) = aCount w := by
  have h1 := wEnc_fst w
  have h2 := wBCount_wEnc w
  have h3 := aCount_add_bCount w
  simp only [wACount]
  omega

private lemma wHasPrefixBBB_wEnc (w : List AB) :
    wHasPrefixBBB (wEnc w) = decide ([AB.b, AB.b, AB.b] <+: w) := by
  rcases w with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, rest⟩⟩⟩
  · decide
  · cases x0 <;> decide
  · cases x0 <;> cases x1 <;> decide
  · rw [Bool.eq_iff_iff]
    simp only [wHasPrefixBBB, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
      List.cons_prefix_iff, List.nil_prefix]
    cases x0 <;> cases x1 <;> cases x2 <;> simp [wEnc, wEnc_fst] <;> omega

private lemma wLastIsA_cons (x : AB) (xs : List AB) (hne : xs ≠ []) :
    wLastIsA (wEnc (x :: xs)) = wLastIsA (wEnc xs) := by
  have hpos : 0 < (wEnc xs).1 := by
    rw [wEnc_fst]; exact List.length_pos_of_ne_nil hne
  obtain ⟨m, hm⟩ : ∃ m, (wEnc xs).1 = m + 1 := ⟨(wEnc xs).1 - 1, by omega⟩
  have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := Nat.pow_succ'
  cases x <;> simp only [wLastIsA, wEnc, hm, Nat.add_sub_cancel, hpow] <;>
  · rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by omega, by omega⟩

private lemma wLastIsA_wEnc (w : List AB) :
    wLastIsA (wEnc w) = (w.getLast? == some AB.a) := by
  induction w with
  | nil => decide
  | cons x xs ih =>
    cases xs with
    | nil => cases x <;> decide
    | cons y ys =>
      have hlast : (x :: y :: ys).getLast? = (y :: ys).getLast? := rfl
      rw [hlast, ← ih, wLastIsA_cons x (y :: ys) (by simp)]

private lemma wStripB_repB (k : ℕ) : wStripB k (2 ^ k - 1) = (0, 0) := by
  induction k with
  | zero => rfl
  | succ n ih =>
    have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := Nat.pow_succ'
    have hle : 2 ^ n ≤ 2 ^ (n + 1) - 1 := by omega
    have hsub : 2 ^ (n + 1) - 1 - 2 ^ n = 2 ^ n - 1 := by omega
    simp only [wStripB, hle, ↓reduceIte, hsub, ih]

private lemma wStripB_append_repB (p : List AB) (hp : p.getLast? = some AB.a) (k : ℕ) :
    wStripB ((wEnc p).1 + k) ((wEnc p).2 + (2 ^ k - 1) * 2 ^ (wEnc p).1) = wEnc p := by
  induction k with
  | zero =>
    have hla : wLastIsA (wEnc p) = true := by rw [wLastIsA_wEnc, hp]; rfl
    simp only [wLastIsA, Bool.and_eq_true, decide_eq_true_eq] at hla
    rcases hla with ⟨hpos, hlt⟩
    obtain ⟨m, hm⟩ : ∃ m, (wEnc p).1 = m + 1 := ⟨(wEnc p).1 - 1, by omega⟩
    have hm1 : (wEnc p).1 - 1 = m := by omega
    rw [hm1] at hlt
    have hle : ¬ (2 ^ m ≤ (wEnc p).2) := by omega
    simp only [Nat.add_zero, Nat.pow_zero, Nat.sub_self, Nat.zero_mul]
    rw [hm]
    simp only [wStripB, hle, ↓reduceIte]
    exact Prod.ext hm.symm rfl
  | succ n ih =>
    have hadd : (wEnc p).1 + (n + 1) = ((wEnc p).1 + n) + 1 := by omega
    have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have hpow_n : 2 ^ (n + 1) - 1 = 2 ^ n + (2 ^ n - 1) := by
      have : 2 ^ (n + 1) = 2 * 2 ^ n := Nat.pow_succ'
      omega
    have hpow_mn : 2 ^ ((wEnc p).1 + n) = 2 ^ n * 2 ^ (wEnc p).1 := by
      rw [Nat.pow_add, Nat.mul_comm]
    have hge : 2 ^ ((wEnc p).1 + n) ≤ (wEnc p).2 + (2 ^ (n + 1) - 1) * 2 ^ (wEnc p).1 := by
      rw [hpow_n, Nat.add_mul, ← hpow_mn]; omega
    have hsub : (wEnc p).2 + (2 ^ (n + 1) - 1) * 2 ^ (wEnc p).1 - 2 ^ ((wEnc p).1 + n) =
        (wEnc p).2 + (2 ^ n - 1) * 2 ^ (wEnc p).1 := by
      rw [hpow_n, Nat.add_mul, ← hpow_mn]; omega
    rw [hadd]
    simp only [wStripB, hge, ↓reduceIte, hsub]
    exact ih

private lemma splitLastA_props (w : List AB) :
    (splitLastA w).1 ++ List.replicate (splitLastA w).2 AB.b = w ∧
    ((splitLastA w).1 = [] ∨ (splitLastA w).1.getLast? = some AB.a) := by
  induction w with
  | nil => simp [splitLastA]
  | cons x xs ih =>
    cases x
    · simp only [splitLastA]
      by_cases h : (splitLastA xs).1.isEmpty
      · have hnil : (splitLastA xs).1 = [] := List.isEmpty_iff.mp h
        rcases ih with ⟨h1, _⟩
        rw [hnil] at h1
        simp only [List.nil_append] at h1
        simp [h, h1]
      · have hne : (splitLastA xs).1 ≠ [] := fun hn => h (List.isEmpty_iff.mpr hn)
        rcases ih with ⟨h1, h2⟩
        rcases h2 with h2 | h2
        · exact False.elim (hne h2)
        · simp only [h, Bool.false_eq_true, ↓reduceIte, List.cons_append, h1, true_and]
          right
          cases hxs : (splitLastA xs).1 with
          | nil => exact False.elim (hne hxs)
          | cons a' as => simpa [hxs] using h2
    · simp only [splitLastA]
      by_cases h : (splitLastA xs).1.isEmpty
      · have hnil : (splitLastA xs).1 = [] := List.isEmpty_iff.mp h
        rcases ih with ⟨h1, _⟩
        rw [hnil] at h1
        simp only [List.nil_append] at h1
        simp [h, List.replicate_succ, h1]
      · have hne : (splitLastA xs).1 ≠ [] := fun hn => h (List.isEmpty_iff.mpr hn)
        rcases ih with ⟨h1, h2⟩
        rcases h2 with h2 | h2
        · exact False.elim (hne h2)
        · simp only [h, Bool.false_eq_true, ↓reduceIte, List.cons_append, h1, true_and]
          right
          cases hxs : (splitLastA xs).1 with
          | nil => exact False.elim (hne hxs)
          | cons a' as => simpa [hxs] using h2

private lemma wSplitLastAFst_wEnc (w : List AB) :
    wSplitLastAFst (wEnc w) = wEnc (splitLastA w).1 := by
  have ⟨hw, hlast⟩ := splitLastA_props w
  have henc : wEnc w = wAppend (wEnc (splitLastA w).1) (wRepB (splitLastA w).2) := by
    conv_lhs => rw [← hw, wEnc_append, wEnc_repB]
  rw [wSplitLastAFst, henc]
  simp only [wAppend, wRepB]
  rcases hlast with hnil | ha
  · rw [hnil]
    simp [wEnc, wStripB_repB]
  · exact wStripB_append_repB (splitLastA w).1 ha (splitLastA w).2

private def WTInv (xs : List (List AB)) (t : WTrie) : Prop :=
  ∀ w, wtMem t (wEnc w).1 (wEnc w).2 = true ↔ w ∈ xs

private lemma wtMem_wtInsert (t : WTrie) (u v : List AB) :
    wtMem (wtInsert t (wEnc u).1 (wEnc u).2) (wEnc v).1 (wEnc v).2 =
      (decide (u = v) || wtMem t (wEnc v).1 (wEnc v).2) := by
  have hm0 : ∀ n, ((2 * n) % 2 == 0) = true := fun n => by simp
  have hd0 : ∀ n, (2 * n) / 2 = n := fun n => by omega
  have hm1 : ∀ n, ((2 * n + 1) % 2 == 0) = false := fun n => by simp [Nat.add_mod]
  have hd1 : ∀ n, (2 * n + 1) / 2 = n := fun n => by omega
  induction u generalizing t v with
  | nil =>
    cases t <;> cases v with
    | nil => simp [wEnc, wtInsert, wtMem]
    | cons y ys => cases y <;> simp [wEnc, wtInsert, wtMem]
  | cons x xs ih =>
    cases t with
    | empty =>
      cases v with
      | nil => cases x <;> simp [wEnc, wtInsert, wtMem]
      | cons y ys =>
        cases x <;> cases y
        · simp [wEnc, wtInsert, wtMem, hd0, ih .empty ys]
        · simp [wEnc, wtInsert, wtMem]
        · simp [wEnc, wtInsert, wtMem]
        · simp [wEnc, wtInsert, wtMem, hd1, ih .empty ys]
    | node has c0 c1 =>
      cases v with
      | nil => cases x <;> simp [wEnc, wtInsert, wtMem]
      | cons y ys =>
        cases x <;> cases y
        · simp [wEnc, wtInsert, wtMem, hd0, ih c0 ys]
        · simp [wEnc, wtInsert, wtMem, hd0, hd1]
        · simp [wEnc, wtInsert, wtMem, hd0, hd1]
        · simp [wEnc, wtInsert, wtMem, hd1, ih c1 ys]

private lemma WTInv_insert {xs : List (List AB)} {t : WTrie}
    (ht : WTInv xs t) (u : List AB) :
    WTInv (xs ++ [u]) (wtInsert t (wEnc u).1 (wEnc u).2) := by
  intro w
  rw [wtMem_wtInsert, Bool.or_eq_true, decide_eq_true_eq, ht w, List.mem_append, List.mem_singleton]
  tauto

private lemma WTInv_wtOfList_aux (xs acc : List (List AB)) (t : WTrie) (ht : WTInv acc t) :
    WTInv (acc ++ xs) ((xs.map wEnc).foldl (fun t w => wtInsert t w.1 w.2) t) := by
  induction xs generalizing acc t with
  | nil => simpa using ht
  | cons x xs ih =>
    simp only [List.map_cons, List.foldl_cons]
    have h1 := ih (acc ++ [x]) (wtInsert t (wEnc x).1 (wEnc x).2) (WTInv_insert ht x)
    simpa [List.append_assoc] using h1

private lemma WTInv_wtOfList (xs : List (List AB)) : WTInv xs (wtOfList (xs.map wEnc)) := by
  have h0 : WTInv [] .empty := fun w => by simp [wtMem]
  simpa [wtOfList] using WTInv_wtOfList_aux xs [] .empty h0

private lemma wDedupFilter_eq (xs acc : List (List AB)) (t : WTrie) (ht : WTInv acc t) :
    acc.map wEnc ++ wDedupFilter t (xs.map wEnc) =
      (xs.foldl (fun a x => if x ∈ a then a else a ++ [x]) acc).map wEnc := by
  induction xs generalizing acc t with
  | nil => simp [wDedupFilter]
  | cons x xs ih =>
    simp only [List.map_cons, wDedupFilter, List.foldl_cons]
    by_cases hmem : x ∈ acc
    · have hwt : wtMem t (wEnc x).1 (wEnc x).2 = true := (ht x).mpr hmem
      simp [hwt, hmem, ih acc t ht]
    · have hwt : wtMem t (wEnc x).1 (wEnc x).2 = false :=
        Bool.eq_false_iff.mpr fun h => hmem ((ht x).mp h)
      simp only [hwt, Bool.false_eq_true, ↓reduceIte, hmem]
      have h1 := ih (acc ++ [x]) (wtInsert t (wEnc x).1 (wEnc x).2) (WTInv_insert ht x)
      simpa [List.append_assoc] using h1

private lemma wDedupWords_eq (xs : List (List AB)) :
    wDedupWords (xs.map wEnc) = (dedupWords xs).map wEnc := by
  have h0 : WTInv [] .empty := fun w => by simp [wtMem]
  simpa [wDedupWords, dedupWords] using wDedupFilter_eq xs [] .empty h0

private lemma wExtendKnownGo_spec (extras base accRev : List (List AB)) (t : WTrie)
    (ht : WTInv (base ++ accRev.reverse) t) :
    base.map wEnc ++ (wExtendKnownGo t (accRev.map wEnc) (extras.map wEnc)).1 =
      (extras.foldl (fun a x => if x ∈ a then a else a ++ [x]) (base ++ accRev.reverse)).map wEnc ∧
    WTInv (extras.foldl (fun a x => if x ∈ a then a else a ++ [x]) (base ++ accRev.reverse))
      (wExtendKnownGo t (accRev.map wEnc) (extras.map wEnc)).2 := by
  induction extras generalizing accRev t with
  | nil =>
    simp only [List.map_nil, wExtendKnownGo, List.foldl_nil]
    rw [← List.map_reverse, ← List.map_append]
    exact ⟨rfl, ht⟩
  | cons x xs ih =>
    simp only [List.map_cons, wExtendKnownGo, List.foldl_cons]
    by_cases hmem : x ∈ base ++ accRev.reverse
    · have hwt : wtMem t (wEnc x).1 (wEnc x).2 = true := (ht x).mpr hmem
      simp only [hwt, ↓reduceIte, hmem]
      exact ih accRev t ht
    · have hwt : wtMem t (wEnc x).1 (wEnc x).2 = false :=
        Bool.eq_false_iff.mpr fun h => hmem ((ht x).mp h)
      simp only [hwt, Bool.false_eq_true, ↓reduceIte, hmem]
      have hrev : base ++ (x :: accRev).reverse = (base ++ accRev.reverse) ++ [x] := by
        simp [List.reverse_cons, List.append_assoc]
      have ht' : WTInv (base ++ (x :: accRev).reverse) (wtInsert t (wEnc x).1 (wEnc x).2) := by
        rw [hrev]; exact WTInv_insert ht x
      have ih1 := ih (x :: accRev) (wtInsert t (wEnc x).1 (wEnc x).2) ht'
      simpa [List.map_cons, hrev] using ih1

private lemma wExtendKnown_spec (base extras : List (List AB)) (t : WTrie) (ht : WTInv base t) :
    (wExtendKnown (base.map wEnc) t (extras.map wEnc)).1 = (extendKnown base extras).map wEnc ∧
    WTInv (extendKnown base extras) (wExtendKnown (base.map wEnc) t (extras.map wEnc)).2 := by
  have h := wExtendKnownGo_spec extras base [] t (by simpa using ht)
  simpa [wExtendKnown, extendKnown] using h

private lemma wLayerCoeff_toWLayer (L : Layer) (w : List AB) :
    wLayerCoeff (toWLayer L) (wEnc w) = layerCoeff L w := by
  induction L with
  | nil => rfl
  | cons p rest ih =>
    cases p with
    | mk u c =>
      simp only [toWLayer, List.map_cons, wLayerCoeff, layerCoeff, wEnc_beq] at ih ⊢
      cases (u == w) <;> simp [ih]

private lemma wAddCoeff_toWLayer (acc : Layer) (p : List AB × ℤ) :
    wAddCoeff (toWLayer acc) (wEnc p.1, p.2) = toWLayer (addCoeff acc p) := by
  rcases p with ⟨u0, z0⟩
  by_cases hp : z0 = 0
  · subst hp
    cases acc with
    | nil => simp [wAddCoeff, addCoeff, toWLayer]
    | cons q rest => cases q with | mk u c => simp [wAddCoeff, addCoeff, toWLayer]
  · have hpb : (z0 == 0) = false := beq_false_of_ne hp
    induction acc with
    | nil => simp [wAddCoeff, addCoeff, toWLayer, hpb]
    | cons q rest ih =>
      cases q with
      | mk u c =>
        simp only [toWLayer, List.map_cons, wAddCoeff, addCoeff, hpb, Bool.false_eq_true, ↓reduceIte]
        rw [wEnc_beq]
        by_cases hu : u == u0
        · simp only [hu, ↓reduceIte]
          cases hc : (c + z0 == 0) <;> simp
        · simp only [hu, Bool.false_eq_true, ↓reduceIte]
          simpa [toWLayer] using ih

private lemma wNormalizeLayer_aux (L acc : Layer) :
    (toWLayer L).foldl wAddCoeff (toWLayer acc) = toWLayer (L.foldl addCoeff acc) := by
  induction L generalizing acc with
  | nil => rfl
  | cons p rest ih =>
    simp only [toWLayer, List.map_cons, List.foldl_cons]
    have h1 := wAddCoeff_toWLayer acc p
    simp only [toWLayer] at h1
    rw [h1]
    exact ih (addCoeff acc p)

private lemma wNormalizeLayer_toWLayer (L : Layer) :
    wNormalizeLayer (toWLayer L) = toWLayer (normalizeLayer L) := by
  simpa [wNormalizeLayer, normalizeLayer, toWLayer] using wNormalizeLayer_aux L []

private lemma wMulLayerQ_toWLayer (L1 : Layer) (Q : List (List AB)) (mid : List AB) (sign : ℤ)
    (hsign : sign = 1 ∨ sign = -1) :
    wMulLayerQ (toWLayer L1) (Q.map wEnc) (wEnc mid) sign =
      toWLayer (mulLayer L1 (Q.map (·, 1)) mid sign) := by
  rcases hsign with rfl | rfl
  · simp only [wMulLayerQ, beq_self_eq_true, ↓reduceIte, toWLayer, mulLayer, List.map_flatMap,
      List.flatMap_map, List.map_map]
    congr 1; funext p; cases p with | mk u a =>
    congr 1; funext v
    simp [wEnc_append]
  · simp only [wMulLayerQ, show ((-1 : ℤ) == 1) = false from by decide, Bool.false_eq_true,
      ↓reduceIte, toWLayer, mulLayer, List.map_flatMap, List.flatMap_map, List.map_map]
    congr 1; funext p; cases p with | mk u a =>
    congr 1; funext v
    simp [wEnc_append]

private lemma getD_map_eq {α β : Type*} (f : α → β) (xs : List α) (i : ℕ) (d : α)
    (bd : β) (hbd : bd = f d) :
    (xs.map f).getD i bd = f (xs.getD i d) := by
  subst hbd
  induction xs generalizing i with
  | nil => simp [List.getD]
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ n => simp [List.getD]

private lemma wComputeFr_toWLayer (r : ℕ) (ps : List Layer) (qs : List (List (List AB))) :
    wComputeFr r (ps.map toWLayer) (qs.map (·.map wEnc)) = toWLayer (computeFr r ps qs) := by
  have ha1 : (1, 0) = wEnc [AB.a] := rfl
  have hb1 : (1, 1) = wEnc [AB.b] := rfl
  have he0 : (0, 0) = wEnc [] := rfl
  simp only [wComputeFr, computeFr]
  rw [toWLayer, List.map_append, List.map_flatMap, List.map_flatMap]
  congr 1
  · congr 1; funext i
    rw [getD_map_eq toWLayer ps i [] [] rfl]
    rw [getD_map_eq (fun x : List (List AB) => x.map wEnc) qs (r - 1 - i) [] [] rfl]
    rw [ha1]
    exact wMulLayerQ_toWLayer _ _ _ 1 (Or.inl rfl)
  · congr 1; funext j
    rw [getD_map_eq toWLayer ps (j + 1) [] [] rfl]
    rw [getD_map_eq (fun x : List (List AB) => x.map wEnc) qs (r - (j + 1)) [] [] rfl]
    rw [hb1, he0]
    have h1 := wMulLayerQ_toWLayer (ps.getD (j + 1) []) (qs.getD (r - (j + 1)) []) [AB.b] 1 (Or.inl rfl)
    have h2 := wMulLayerQ_toWLayer (ps.getD (j + 1) []) (qs.getD (r - (j + 1)) []) [] (-1) (Or.inr rfl)
    rw [List.map_append, h1, h2]
    rfl

private lemma wFlatten_map (ws : List (List AB)) :
    wFlatten (ws.map wEnc) = wEnc ws.flatten := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp [wFlatten, ih, wEnc_append]

private lemma verifyUDFailW_eq (dict : List (List AB)) (xs ys : List ℕ) :
    verifyUDFailW (dict.map wEnc) xs ys = verifyUDFail dict xs ys := by
  let lx := xs.map (fun i => dict[i]?.getD [])
  let ly := ys.map (fun i => dict[i]?.getD [])
  have hwx : List.map (fun x => (List.map wEnc dict).getD x (0, 0)) xs = lx.map wEnc := by
    simp only [lx, List.map_map, Function.comp_def]
    congr 1; funext i
    rw [getD_map_eq wEnc dict i [] (0, 0) rfl, List.getD_eq_getElem?_getD]
  have hwy : List.map (fun x => (List.map wEnc dict).getD x (0, 0)) ys = ly.map wEnc := by
    simp only [ly, List.map_map, Function.comp_def]
    congr 1; funext i
    rw [getD_map_eq wEnc dict i [] (0, 0) rfl, List.getD_eq_getElem?_getD]
  have hneq : (lx.map wEnc != ly.map wEnc) = decide (lx ≠ ly) := by
    by_cases h : lx = ly
    · simp [h]
    · have hne : lx.map wEnc ≠ ly.map wEnc :=
        fun heq => h (List.map_injective_iff.mpr @wEnc_inj heq)
      rw [Bool.eq_iff_iff, bne_iff_ne, decide_eq_true_eq]
      exact ⟨fun _ => h, fun _ => hne⟩
  have heq : (wEnc lx.flatten == wEnc ly.flatten) = decide (lx.flatten = ly.flatten) := by
    rw [wEnc_beq, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
  dsimp only [verifyUDFailW, verifyUDFail]
  rw [List.length_map, hwx, hwy, wFlatten_map, wFlatten_map, hneq, heq]
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  tauto

private lemma wQDomain_eq (r : ℕ) : wQDomain r = (qDomain r).map wEnc := by
  simp only [wQDomain, qDomain, List.map_cons, wEnc_repA, List.map_map, Function.comp_def]
  congr 1; congr 1; funext k
  have hb : (1, 1) = wEnc [AB.b] := rfl
  rw [← wEnc_repA k, ← wEnc_repA (r - k), hb, ← wEnc_append, ← wEnc_append, List.append_assoc]

private lemma combSublists_filter {α : Type*} (m : ℕ) (xs : List α) (P : α → Bool) :
    combSublists m (xs.filter P) = (combSublists m xs).filter (·.all P) := by
  induction xs generalizing m with
  | nil =>
    cases m
    · simp [combSublists, List.filter_cons, List.filter_nil]
    · simp [combSublists]
  | cons x xs ih =>
    cases m with
    | zero => simp [combSublists, List.filter_cons, List.filter_nil]
    | succ k =>
      simp only [List.filter_cons]
      by_cases hx : P x = true
      · simp only [hx, ↓reduceIte, combSublists.eq_3, List.filter_append, List.filter_map, ih]
        congr 1; congr 1
        · congr 1; funext ys; simp [hx]
      · have hxf : P x = false := Bool.eq_false_iff.mpr hx
        simp only [hxf, Bool.false_eq_true, ↓reduceIte, combSublists.eq_3, List.filter_append,
          List.filter_map, ih]
        have hempty : ((combSublists k xs).map (x :: ·)).filter (·.all P) = [] := by
          rw [List.filter_eq_nil_iff]
          intro ys hys
          rcases List.mem_map.mp hys with ⟨zs, _, rfl⟩
          simp [hxf]
        have hempty2 : ((combSublists k xs).filter ((·.all P) ∘ (x :: ·))).map (x :: ·) = [] := by
          rw [← List.filter_map]; exact hempty
        rw [hempty2, List.nil_append]

private lemma combSublists_map {α β : Type*} (f : α → β) (m : ℕ) (xs : List α) :
    combSublists m (xs.map f) = (combSublists m xs).map (·.map f) := by
  induction xs generalizing m with
  | nil => cases m <;> simp [combSublists]
  | cons x xs ih =>
    cases m with
    | zero => simp [combSublists]
    | succ k =>
      simp [combSublists.eq_3, ih, List.map_append, List.map_map]

private lemma combSublistsAll_map {α β : Type*} (f : α → β) (xs : List α) :
    combSublistsAll (xs.map f) = (combSublistsAll xs).map (·.map f) := by
  simp [combSublistsAll, List.map_flatMap, combSublists_map]

private def rowValidAt (pb : ℕ) (c : ℤ) (k : ℕ) : Bool :=
  if pb ≤ 2 then
    if 2 - pb < k then c == 0
    else if k == 2 - pb then c == 0 || c == 1
    else true
  else c == 0

private def prevCAt (resVals : List ℤ) (pos : List ℕ) : ℕ → ℤ
  | 0 => 0
  | k + 1 => rowCoeffAt resVals pos k

private lemma rowCoeffAt_step (resVals : List ℤ) (pos : List ℕ) (k : ℕ) :
    prevCAt resVals pos k + resVals.getD k 0 - (if k ∈ pos then 1 else 0) =
      rowCoeffAt resVals pos k := by
  cases k <;> simp [prevCAt, rowCoeffAt]

private lemma evalBuildRowAux_eq (pref : List AB) (pb : ℕ) (resVals : List ℤ) (pos : List ℕ)
    (k : ℕ) (hk : k ≤ resVals.length) (accRev : WLayer) :
    evalBuildRowAux pb pos k (prevCAt resVals pos k)
        (((List.range resVals.length).map fun j => wEnc (pref ++ List.replicate j AB.b)).drop k)
        (resVals.drop k) accRev =
      if ((List.range resVals.length).drop k).all (fun j => rowValidAt pb (rowCoeffAt resVals pos j) j) then
        some (accRev.reverse ++ toWLayer ((((List.range resVals.length).drop k).map fun j =>
          (pref ++ List.replicate j AB.b, rowCoeffAt resVals pos j)).filter fun p => p.2 != 0))
      else none := by
  suffices h : ∀ n k, k + n = resVals.length → ∀ accRev,
      evalBuildRowAux pb pos k (prevCAt resVals pos k)
        (((List.range resVals.length).map fun j => wEnc (pref ++ List.replicate j AB.b)).drop k)
        (resVals.drop k) accRev =
      if ((List.range resVals.length).drop k).all (fun j => rowValidAt pb (rowCoeffAt resVals pos j) j) then
        some (accRev.reverse ++ toWLayer ((((List.range resVals.length).drop k).map fun j =>
          (pref ++ List.replicate j AB.b, rowCoeffAt resVals pos j)).filter fun p => p.2 != 0))
      else none from
    h (resVals.length - k) k (by omega) accRev
  intro n
  induction n with
  | zero =>
    intro k hk accRev
    have hkeq : k = resVals.length := by omega
    subst hkeq
    have hd1 : (((List.range resVals.length).map fun j => wEnc (pref ++ List.replicate j AB.b)).drop resVals.length) = [] :=
      List.drop_of_length_le (by simp)
    have hd2 : (List.range resVals.length).drop resVals.length = [] :=
      List.drop_of_length_le (by simp)
    have hd3 : resVals.drop resVals.length = [] :=
      List.drop_of_length_le (by simp)
    rw [hd1, hd2, hd3]
    simp [evalBuildRowAux, toWLayer]
  | succ m ih =>
    intro k hk accRev
    have hklt : k < resVals.length := by omega
    have hdropR : resVals.drop k = resVals[k] :: resVals.drop (k + 1) :=
      List.drop_eq_getElem_cons hklt
    have hdropL : (List.range resVals.length).drop k = k :: (List.range resVals.length).drop (k + 1) := by
      have := List.drop_eq_getElem_cons (l := List.range resVals.length) (i := k) (by simpa using hklt)
      simpa [List.getElem_range] using this
    have hdropD : ((List.range resVals.length).map fun j => wEnc (pref ++ List.replicate j AB.b)).drop k =
        wEnc (pref ++ List.replicate k AB.b) ::
          ((List.range resVals.length).map fun j => wEnc (pref ++ List.replicate j AB.b)).drop (k + 1) := by
      rw [← List.map_drop, hdropL, List.map_cons, List.map_drop]
    have hgetD : resVals.getD k 0 = resVals[k] := by simp [List.getD, hklt]
    rw [hdropD, hdropR]
    simp only [evalBuildRowAux]
    have hstep := rowCoeffAt_step resVals pos k
    rw [hgetD] at hstep
    rw [hstep]
    rw [hdropL, List.all_cons, List.map_cons, List.filter_cons]
    by_cases hok : rowValidAt pb (rowCoeffAt resVals pos k) k = true
    · have hok' : (if pb ≤ 2 then
          if 2 - pb < k then rowCoeffAt resVals pos k == 0
          else if k == 2 - pb then rowCoeffAt resVals pos k == 0 || rowCoeffAt resVals pos k == 1
          else true
        else rowCoeffAt resVals pos k == 0) = true := hok
      simp only [hok', Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.true_and, hok]
      have hprev : prevCAt resVals pos (k + 1) = rowCoeffAt resVals pos k := rfl
      have ih1 := ih (k + 1) (by omega) (if rowCoeffAt resVals pos k == 0 then accRev
        else (wEnc (pref ++ List.replicate k AB.b), rowCoeffAt resVals pos k) :: accRev)
      rw [hprev] at ih1
      rw [ih1]
      by_cases hall : ((List.range resVals.length).drop (k + 1)).all
          (fun j => rowValidAt pb (rowCoeffAt resVals pos j) j) = true
      · simp only [hall, ↓reduceIte]
        by_cases hcz : rowCoeffAt resVals pos k == 0
        · have hne : (rowCoeffAt resVals pos k != 0) = false := by simp [bne, hcz]
          simp [hcz, hne]
        · have hczf : (rowCoeffAt resVals pos k == 0) = false := Bool.eq_false_iff.mpr hcz
          have hne : (rowCoeffAt resVals pos k != 0) = true := by simp [bne, hczf]
          simp [hczf, hne, toWLayer, List.reverse_cons, List.append_assoc]
      · simp [hall]
    · have hokf : rowValidAt pb (rowCoeffAt resVals pos k) k = false := Bool.eq_false_iff.mpr hok
      have hokf' : (if pb ≤ 2 then
          if 2 - pb < k then rowCoeffAt resVals pos k == 0
          else if k == 2 - pb then rowCoeffAt resVals pos k == 0 || rowCoeffAt resVals pos k == 1
          else true
        else rowCoeffAt resVals pos k == 0) = false := hokf
      dsimp only
      rw [hokf', hokf]
      simp

private lemma filterMap_option_map {α β γ : Type*} (xs : List α) (f : α → Option β) (g : β → γ) :
    xs.filterMap (fun a => (f a).map g) = (xs.filterMap f).map g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filterMap_cons]
    cases f x <;> simp [ih]

private lemma filterMap_filter_comm {α β : Type*} (xs : List α)
    (P : α → Bool) (f : α → Option β) (Q : β → Bool)
    (hPQ : ∀ a b, a ∈ xs → f a = some b → Q b = P a) :
    (xs.filter P).filterMap f = (xs.filterMap f).filter Q := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have ih' := ih (fun a b ha => hPQ a b (List.mem_cons_of_mem x ha))
    simp only [List.filter_cons, List.filterMap_cons]
    cases hf : f x with
    | none =>
      cases hp : P x <;> simp [hf, ih']
    | some b =>
      have hq := hPQ x b List.mem_cons_self hf
      cases hp : P x <;> simp [hf, hq, ih', hp]

private lemma wProcessRow_eq (acc : List (List AB)) (resNorm : Layer) (required : List (List AB))
    (pref : List AB) (wits : List (ℕ × List ℕ × List ℕ)) :
    wProcessRow (acc.map wEnc) (toWLayer resNorm) (required.map wEnc) (wEnc pref) wits =
      (processRow acc resNorm required pref wits).map
        (·.map fun (p, c) => (toWLayer p, c.map wEnc)) := by
  have hpb : wBCount (wEnc pref) = bCount pref := wBCount_wEnc pref
  set pb := bCount pref
  set len := 5 - pb
  let domOrig := (List.range len).map fun k => pref ++ List.replicate k AB.b
  have hdom : ((List.range len).map fun k => wAppend (wEnc pref) (wRepB k)) = domOrig.map wEnc := by
    simp only [domOrig, List.map_map, Function.comp_def]
    congr 1; funext k
    rw [← wEnc_repB k, ← wEnc_append]
  have hwits : (wits.all fun p => decide (p.1 < len) &&
      verifyUDFailW ((domOrig.map wEnc).getD p.1 (0, 0) :: acc.map wEnc) p.2.1 p.2.2) =
      (wits.all fun p => decide (p.1 < len) &&
        verifyUDFail (domOrig.getD p.1 [] :: acc) p.2.1 p.2.2) := by
    congr 1; funext p
    have hd : (domOrig.map wEnc).getD p.1 (0, 0) :: acc.map wEnc = (domOrig.getD p.1 [] :: acc).map wEnc := by
      rw [getD_map_eq wEnc domOrig p.1 [] (0, 0) rfl]
      rfl
    rw [hd, verifyUDFailW_eq]
  simp only [wProcessRow, processRow, hpb]
  rw [hdom]
  have hwits1 : (wits.all fun (k, xs, ys) => decide (k < len) &&
      verifyUDFailW ((domOrig.map wEnc).getD k (0, 0) :: acc.map wEnc) xs ys) =
      (wits.all fun p => decide (p.1 < len) &&
        verifyUDFail (domOrig.getD p.1 [] :: acc) p.2.1 p.2.2) := hwits
  have hwits2 : (wits.all fun (k, xs, ys) => decide (k < len) &&
      verifyUDFail (domOrig.getD k [] :: acc) xs ys) =
      (wits.all fun p => decide (p.1 < len) &&
        verifyUDFail (domOrig.getD p.1 [] :: acc) p.2.1 p.2.2) := rfl
  rw [hwits1, hwits2]
  cases wits.all fun p => decide (p.1 < len) && verifyUDFail (domOrig.getD p.1 [] :: acc) p.2.1 p.2.2
  · simp
  · simp only [algRowOpts]
    have hresVals : ((domOrig.map wEnc).map fun w => wLayerCoeff (toWLayer resNorm) w) =
        domOrig.map fun w => layerCoeff resNorm w := by
      simp only [List.map_map, Function.comp_def]; congr 1; funext w
      exact wLayerCoeff_toWLayer resNorm w
    have hmustK : ((List.range len).filter fun k => decide ((domOrig.map wEnc).getD k (0, 0) ∈ required.map wEnc)) =
        ((List.range len).filter fun k => decide (domOrig.getD k [] ∈ required)) := by
      congr 1; funext k
      rw [getD_map_eq wEnc domOrig k [] (0, 0) rfl]
      simp [List.mem_map_of_injective @wEnc_inj]
    rw [hresVals, hmustK]
    set resVals := domOrig.map fun w => layerCoeff resNorm w
    set tot := resVals.sum
    set mustK := (List.range len).filter fun k => decide (domOrig.getD k [] ∈ required)
    set availK := (List.range len).filter fun k => decide (0 < pb + k)
    set badK := wits.map Prod.fst
    have hfilt : (availK.filter fun k => decide (k ∉ mustK) && decide (k ∉ badK)) =
        (availK.filter (fun k => decide (k ∉ mustK))).filter (fun k => decide (k ∉ badK)) := by
      simp [List.filter_filter, Bool.and_comm]
    by_cases hcond0 : (!(mustK.all (· ∈ availK)) || tot < (mustK.length : ℤ) || (availK.length : ℤ) < tot) = true
    · have hcond1 : (!(mustK.all fun k => decide (k ∈ availK) && decide (k ∉ badK)) ||
          tot < (mustK.length : ℤ) || (availK.length : ℤ) < tot) = true := by
        rw [Bool.or_eq_true]
        rcases Bool.or_eq_true_iff.mp hcond0 with hcond0' | hlt
        · left; rw [Bool.or_eq_true]
          rcases Bool.or_eq_true_iff.mp hcond0' with hnot | hlt2
          · left
            simp only [Bool.not_eq_true'] at hnot ⊢
            rw [Bool.eq_false_iff] at hnot ⊢
            intro hall; apply hnot
            rw [List.all_eq_true] at hall ⊢
            intro x hx; exact ((Bool.and_eq_true _ _).mp (hall x hx)).1
          · right; exact hlt2
        · right; exact hlt
      simp only [hcond0, hcond1, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.map_some, List.filter_nil, List.map_nil]
    · have hcond0f : (!(mustK.all (· ∈ availK)) || tot < (mustK.length : ℤ) || (availK.length : ℤ) < tot) = false :=
        Bool.eq_false_iff.mpr hcond0
      simp only [hcond0f, Bool.false_eq_true, ↓reduceIte]
      by_cases hmustbad : mustK.all (fun k => decide (k ∉ badK)) = true
      · have hallCond : (!(mustK.all fun k => decide (k ∈ availK) && decide (k ∉ badK)) ||
            tot < (mustK.length : ℤ) || (availK.length : ℤ) < tot) = false := by
          simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hcond0f ⊢
          have ha2 : (mustK.all fun k => decide (k ∈ availK) && decide (k ∉ badK)) = true := by
            rw [List.all_eq_true]; intro k hk
            have hk1 := List.all_eq_true.mp hcond0f.1.1 k hk
            have hk2 := List.all_eq_true.mp hmustbad k hk
            simp [hk1, hk2]
          exact ⟨⟨ha2, hcond0f.1.2⟩, hcond0f.2⟩
        simp only [hallCond, Bool.false_eq_true, ↓reduceIte, hfilt]
        rw [combSublists_filter (tot.toNat - mustK.length) (availK.filter fun x => decide (x ∉ mustK)) (fun k => decide (k ∉ badK))]
        have hlen_rv : resVals.length = len := by simp [resVals, domOrig]
        have eval_eq : ∀ pos, (match evalBuildRowAux pb pos 0 0 (domOrig.map wEnc) resVals [] with
            | some pRow => some (pRow, pos.map ((domOrig.map wEnc).getD · (0, 0)))
            | none => none) =
            (if rowOptValid pb resVals pos then
              some (toWLayer (buildPRow pref resVals pos), (pos.map (domOrig.getD · [])).map wEnc)
            else none) := by
          intro pos
          have hev := evalBuildRowAux_eq pref pb resVals pos 0 (Nat.zero_le _) []
          simp only [List.drop_zero, prevCAt, List.reverse_nil, List.nil_append] at hev ⊢
          have hmap1 : ((List.range len).map fun j => wEnc (pref ++ List.replicate j AB.b)) = domOrig.map wEnc := by
            simp [domOrig, List.map_map, Function.comp_def]
          rw [← hlen_rv] at hmap1
          rw [← hmap1, hev]
          have hvalid : ((List.range resVals.length).all fun j => rowValidAt pb (rowCoeffAt resVals pos j) j) =
              rowOptValid pb resVals pos := rfl
          rw [hvalid]
          cases hrv : rowOptValid pb resVals pos
          · simp
          · simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq]
            refine ⟨rfl, ?_⟩
            rw [hmap1]
            simp only [List.map_map, Function.comp_def]
            congr 1; funext j; exact getD_map_eq wEnc domOrig j [] (0, 0) rfl
        have hlhs : ∀ ex, (match evalBuildRowAux pb (mustK ++ ex) 0 0 (domOrig.map wEnc) resVals [] with
            | some pRow => some (pRow, (mustK ++ ex).map ((domOrig.map wEnc).getD · (0, 0)))
            | none => none) =
            Option.map (fun t : Layer × List (List AB) × List ℕ => (toWLayer t.1, t.2.1.map wEnc))
              (if rowOptValid pb resVals (mustK ++ ex) then
                some (buildPRow pref resVals (mustK ++ ex), (mustK ++ ex).map (domOrig.getD · []), mustK ++ ex)
              else none) := by
          intro ex; rw [eval_eq]; cases rowOptValid pb resVals (mustK ++ ex) <;> simp
        simp only [hlhs]
        rw [filterMap_option_map]
        have hfm : (List.filter (fun ys => ys.all fun k => decide (k ∉ badK))
            (combSublists (tot.toNat - mustK.length) (availK.filter fun x => decide (x ∉ mustK)))).filterMap
            (fun ex => if rowOptValid pb resVals (mustK ++ ex) then
              some (buildPRow pref resVals (mustK ++ ex), (mustK ++ ex).map (domOrig.getD · []), mustK ++ ex)
            else none) =
            ((combSublists (tot.toNat - mustK.length) (availK.filter fun x => decide (x ∉ mustK))).filterMap
              (fun ex => if rowOptValid pb resVals (mustK ++ ex) then
                some (buildPRow pref resVals (mustK ++ ex), (mustK ++ ex).map (domOrig.getD · []), mustK ++ ex)
              else none)).filter (fun t => badK.all fun k => decide (k ∉ t.2.2)) := by
          apply filterMap_filter_comm
          intro ex t _ ht
          by_cases hrv : rowOptValid pb resVals (mustK ++ ex) = true
          · simp only [hrv, ↓reduceIte, Option.some.injEq] at ht
            rw [← ht, Bool.eq_iff_iff]
            simp only [List.all_eq_true, decide_eq_true_eq, List.mem_append, not_or]
            constructor
            · intro h k hkb hk
              exact (h k hk).2 hkb
            · intro h k hk
              refine ⟨fun hmk => ?_, fun hke => h k hke hk⟩
              have hnb := List.all_eq_true.mp hmustbad k hmk
              simp only [decide_eq_true_eq] at hnb
              exact hnb hk
          · simp [hrv] at ht
        rw [hfm]
        dsimp only [pb, len, domOrig, resVals, tot, mustK, availK, badK]
        simp [List.map_map, Function.comp_def]
      · have hcondBad : (!(mustK.all fun k => decide (k ∈ availK) && decide (k ∉ badK)) ||
            tot < (mustK.length : ℤ) || (availK.length : ℤ) < tot) = true := by
          rw [Bool.or_eq_true]; left; rw [Bool.or_eq_true]; left
          simp only [Bool.not_eq_true']
          rw [Bool.eq_false_iff]
          intro hall; apply hmustbad
          rw [List.all_eq_true] at hall ⊢
          intro k hk; exact ((Bool.and_eq_true _ _).mp (hall k hk)).2
        simp only [hcondBad, ↓reduceIte]
        have hnone : ((List.filterMap (fun ex => if rowOptValid pb resVals (mustK ++ ex) then
            some (buildPRow pref resVals (mustK ++ ex), (mustK ++ ex).map (domOrig.getD · []), mustK ++ ex)
            else none) (combSublists (tot.toNat - mustK.length) (availK.filter fun x => decide (x ∉ mustK)))).filter
              (fun t => badK.all fun k => decide (k ∉ t.2.2))) = [] := by
          rw [List.eq_nil_iff_forall_not_mem]
          intro t ht
          have ht' := List.mem_filter.mp ht
          rcases List.mem_filterMap.mp ht'.1 with ⟨ex, _, hex⟩
          by_cases hrv : rowOptValid pb resVals (mustK ++ ex) = true
          · simp only [hrv, ↓reduceIte, Option.some.injEq] at hex
            have hb : badK.all (fun k => decide (k ∉ t.2.2)) = true := ht'.2
            apply hmustbad
            rw [List.all_eq_true]; intro k hk
            simp only [decide_eq_true_eq]
            intro hkb
            have := List.all_eq_true.mp hb k hkb
            simp only [decide_eq_true_eq, ← hex, List.mem_append] at this
            exact this (Or.inl hk)
          · simp [hrv] at hex
        dsimp only [pb, len, domOrig, resVals, tot, mustK, availK, badK] at hnone ⊢
        rw [hnone]
        simp

private lemma wTopWordsStep_eq (allP : List Layer) (allQ : List (List (List AB))) :
    wTopWordsStep (allP.map toWLayer) (allQ.map (·.map wEnc)) =
      (topWordsStep allP allQ).map wEnc := by
  have hb : (1, 1) = wEnc [AB.b] := rfl
  simp only [wTopWordsStep, topWordsStep]
  have hp : (allP.map toWLayer).flatMap (fun L =>
      (L.filter fun p => wBCount p.1 == 2 && wLayerCoeff L p.1 == 1).map Prod.fst) =
      (allP.flatMap fun L =>
        (L.filter fun p => bCount p.1 == 2 && layerCoeff L p.1 == 1).map Prod.fst).map wEnc := by
    rw [List.map_flatMap, List.flatMap_map]
    congr 1; funext L
    have hL : List.filter (fun p => wBCount p.1 == 2 && wLayerCoeff (toWLayer L) p.1 == 1) (toWLayer L) =
        (List.filter (fun p => bCount p.1 == 2 && layerCoeff L p.1 == 1) L).map (fun (u, c) => (wEnc u, c)) := by
      have h1 : toWLayer L = L.map (fun (u, c) => (wEnc u, c)) := rfl
      conv_lhs => rhs; rw [h1]
      rw [List.filter_map]
      congr 1; congr 1; funext p
      dsimp only [Function.comp_def]
      rw [wBCount_wEnc, wLayerCoeff_toWLayer]
    rw [hL]
    simp [List.map_map, Function.comp_def]
  have hq : (allQ.map (·.map wEnc)).flatMap (fun L => L.filter fun v => wBCount v == 1) =
      (allQ.flatMap fun L => L.filter fun v => bCount v == 1).map wEnc := by
    rw [List.map_flatMap, List.flatMap_map]
    congr 1; funext L
    rw [List.filter_map]
    congr 1; congr 1
    funext v
    dsimp only [Function.comp_def]
    rw [wBCount_wEnc]
  rw [hp, hq, List.flatMap_map]
  symm
  rw [List.map_flatMap]
  refine congrArg (List.flatMap · _) (funext fun u => ?_)
  simp only [Function.comp_def, List.map_map]
  refine congrArg (List.map · _) (funext fun v => ?_)
  simp [hb, ← wEnc_append]

private def WStateMatch (st : RankState) (wst : WRankState) : Prop :=
  wst.pLayers = st.pLayers.map toWLayer ∧
  wst.qLayers = st.qLayers.map (·.map wEnc) ∧
  wst.knownW = st.knownC.map wEnc ∧
  WTInv st.knownC wst.knownT

private lemma toWRankState_match (st : RankState) : WStateMatch st (toWRankState st) :=
  ⟨rfl, rfl, rfl, WTInv_wtOfList st.knownC⟩

private lemma prodList_map {α β : Type*} (f : α → β) (xss : List (List α)) :
    prodList (xss.map (·.map f)) = (prodList xss).map (·.map f) := by
  induction xss with
  | nil => rfl
  | cons xs xss ih =>
    simp only [List.map_cons, prodList, ih, List.map_flatMap, List.flatMap_map, List.map_map]
    rfl

private lemma mapM_option_cons {α β : Type*} (f : α → Option β) (x : α) (xs : List α) :
    (x :: xs).mapM f = match f x with
      | none => none
      | some y => match xs.mapM f with
        | none => none
        | some ys => some (y :: ys) := by
  cases h1 : f x <;> cases h2 : xs.mapM f <;> simp [List.mapM_cons, h1, h2, Bind.bind, Pure.pure]

private lemma mapM_option_zip_eq {α₁ α₂ β₁ β₂ γ : Type*}
    (f₁ : α₁ → α₂) (g : β₁ → β₂)
    (xs : List α₁) (ys : List γ)
    (wf : α₂ → γ → Option β₂) (orig : α₁ → γ → Option β₁)
    (h : ∀ a c, wf (f₁ a) c = (orig a c).map g) :
    ((xs.map f₁).zip ys).mapM (fun (p, w) => wf p w) =
      Option.map (List.map g) ((xs.zip ys).mapM (fun (p, w) => orig p w)) := by
  induction xs generalizing ys with
  | nil => simp [List.zip]
  | cons x xs ih =>
    cases ys with
    | nil => simp [List.zip]
    | cons y ys =>
      simp only [List.map_cons, List.zip_cons_cons, mapM_option_cons, h x y]
      cases orig x y with
      | none => simp
      | some b =>
        simp only [Option.map_some, ih ys]
        cases (xs.zip ys).mapM (fun (p, w) => orig p w) <;> simp

private lemma wFlatMap_fst_toWLayer (rc : List (Layer × List (List AB))) :
    (rc.map fun (p : Layer × List (List AB)) => (toWLayer p.1, p.2.map wEnc)).flatMap Prod.fst =
      toWLayer (rc.flatMap Prod.fst) := by
  induction rc with
  | nil => rfl
  | cons x xs ih =>
    cases x
    simp only [List.map_cons, List.flatMap_cons, ih]
    simp [toWLayer]

private lemma wFlatMap_snd_wEnc (rc : List (Layer × List (List AB))) :
    (rc.map fun (p : Layer × List (List AB)) => (toWLayer p.1, p.2.map wEnc)).flatMap Prod.snd =
      (rc.flatMap Prod.snd).map wEnc := by
  induction rc with
  | nil => rfl
  | cons x xs ih => cases x; simp [ih]

private lemma wExpandBranch_sound {r : ℕ} {st : RankState} {wst : WRankState}
    (hm : WStateMatch st wst) (qCand : List (List AB))
    (rowWits : List (List AB × List (ℕ × List ℕ × List ℕ)))
    {wouts : List WRankState}
    (he : wExpandBranch r wst (qCand.map wEnc) rowWits = some wouts) :
    ∃ outs, expandBranch r st qCand rowWits = some outs ∧ List.Forall₂ WStateMatch outs wouts := by
  rcases hm with ⟨hp, hq, hk, hwt⟩
  have hbbb : (3, 7) = wEnc [AB.b, AB.b, AB.b] := rfl
  let qCode := qCand.map fun u => [AB.b, AB.b, AB.b] ++ u
  have hqCode : (qCand.map wEnc).map (fun u => wAppend (3, 7) u) = qCode.map wEnc := by
    simp only [qCode, List.map_map, Function.comp_def]; congr 1; funext u; rw [hbbb, ← wEnc_append]
  let acc := qCode ++ st.knownC
  have hacc : (qCand.map wEnc).map (fun u => wAppend (3, 7) u) ++ wst.knownW = acc.map wEnc := by
    rw [hqCode, hk, ← List.map_append]
  let fr := computeFr r st.pLayers st.qLayers
  have hfr : wComputeFr r wst.pLayers wst.qLayers = toWLayer fr := by
    rw [hp, hq]; exact wComputeFr_toWLayer r st.pLayers st.qLayers
  let resNorm := normalizeLayer (fr ++ qCand.map (·, -1))
  have hresNorm : wNormalizeLayer (wComputeFr r wst.pLayers wst.qLayers ++ (qCand.map wEnc).map (·, -1)) =
      toWLayer resNorm := by
    rw [hfr]
    have hqneg : toWLayer (fr ++ qCand.map (·, -1)) = toWLayer fr ++ (qCand.map wEnc).map (·, -1) := by
      simp [toWLayer, List.map_append, List.map_map]
    rw [← hqneg, wNormalizeLayer_toWLayer]
  let required := st.knownC.filter fun w => aCount w == r && !([AB.b, AB.b, AB.b] <+: w)
  have hreq : wst.knownW.filter (fun w => !wHasPrefixBBB w && wACount w == r) = required.map wEnc := by
    dsimp only [required]
    rw [hk, List.filter_map]
    congr 1; congr 1; funext w
    dsimp only [Function.comp_def]
    rw [wHasPrefixBBB_wEnc, wACount_wEnc]
    simp [Bool.and_comm]
  let rawWords := (resNorm.map Prod.fst) ++ required
  have hraw : (toWLayer resNorm).map Prod.fst ++ required.map wEnc = rawWords.map wEnc := by
    simp [rawWords, toWLayer, List.map_append, List.map_map, Function.comp_def]
  let activePrefs := dedupWords (rawWords.map fun w => (splitLastA w).1)
  have hapCheck : (activePrefs.map wEnc).all (fun p => decide (wBCount p ≤ 4) && (wACount p == r) &&
      !wHasPrefixBBB p && wLastIsA p) =
      activePrefs.all (fun p => decide (bCount p ≤ 4) && (aCount p == r) &&
        !decide ([AB.b, AB.b, AB.b] <+: p) && (p.getLast? == some AB.a)) := by
    rw [List.all_map]
    congr 1; funext p
    simp [wBCount_wEnc, wACount_wEnc, wHasPrefixBBB_wEnc, wLastIsA_wEnc]
  have hrowEq : (rowWits.map (fun p => wEnc p.1) != activePrefs.map wEnc) =
      (rowWits.map Prod.fst != activePrefs) := by
    have h1 : rowWits.map (fun p => wEnc p.1) = (rowWits.map Prod.fst).map wEnc := by
      simp [List.map_map, Function.comp_def]
    rw [h1]
    by_cases h : rowWits.map Prod.fst = activePrefs
    · rw [h]; simp
    · have hne : (rowWits.map Prod.fst).map wEnc ≠ activePrefs.map wEnc :=
        fun heq => h (List.map_injective_iff.mpr @wEnc_inj heq)
      rw [Bool.eq_iff_iff, bne_iff_ne, bne_iff_ne]
      exact ⟨fun _ => h, fun _ => hne⟩
  simp only [wExpandBranch] at he
  rw [hacc, hresNorm, hreq, hraw] at he
  have hsp' : List.map wSplitLastAFst (List.map wEnc rawWords) =
      List.map wEnc (rawWords.map fun w => (splitLastA w).1) := by
    simp only [List.map_map, Function.comp_def]; congr 1; funext w; exact wSplitLastAFst_wEnc w
  rw [hsp', wDedupWords_eq] at he
  rw [hapCheck, hrowEq] at he
  simp only [expandBranch]
  cases hck1 : activePrefs.all (fun p => decide (bCount p ≤ 4) && (aCount p == r) &&
      !decide ([AB.b, AB.b, AB.b] <+: p) && (p.getLast? == some AB.a))
  · simp [hck1] at he
  · simp only [hck1, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at he ⊢
    cases hck2 : rowWits.map Prod.fst != activePrefs
    · simp only [hck2, Bool.false_eq_true, ↓reduceIte] at he ⊢
      have hmapM := mapM_option_zip_eq wEnc (·.map fun (p : Layer × List (List AB)) => (toWLayer p.1, p.2.map wEnc))
        activePrefs (rowWits.map Prod.snd)
        (wProcessRow (acc.map wEnc) (toWLayer resNorm) (required.map wEnc))
        (processRow acc resNorm required)
        (fun a c => wProcessRow_eq acc resNorm required a c)
      rw [hmapM] at he
      cases hopts : (activePrefs.zip (rowWits.map Prod.snd)).mapM (fun (p, w) => processRow acc resNorm required p w) with
      | none => simp [hopts] at he
      | some optsPerRow =>
        simp only [hopts, Option.map_some, Option.pure_def, Option.some.injEq] at he ⊢
        refine ⟨_, rfl, ?_⟩
        rw [← he, prodList_map, List.map_map]
        have hF2 : ∀ {α β γ : Type} (l : List α) (f : α → β) (g : α → γ) (R : β → γ → Prop),
            (∀ x ∈ l, R (f x) (g x)) → List.Forall₂ R (l.map f) (l.map g) := by
          intro α β γ l f g R h
          induction l with
          | nil => exact .nil
          | cons x xs ih => exact .cons (h x List.mem_cons_self) (ih fun y hy => h y (List.mem_cons_of_mem x hy))
        refine hF2 (prodList optsPerRow) _ _ _ fun rc _ => ?_
        dsimp only [Function.comp_def]
        have hflat1 := wFlatMap_fst_toWLayer rc
        have hflat2 := wFlatMap_snd_wEnc rc
        have htops : wTopWordsStep (wst.pLayers ++ [toWLayer (rc.flatMap Prod.fst)])
            (wst.qLayers ++ [qCand.map wEnc]) =
            (topWordsStep (st.pLayers ++ [rc.flatMap Prod.fst]) (st.qLayers ++ [qCand])).map wEnc := by
          rw [hp, hq]
          have h1 : st.pLayers.map toWLayer ++ [toWLayer (rc.flatMap Prod.fst)] =
              (st.pLayers ++ [rc.flatMap Prod.fst]).map toWLayer := by simp
          have h2 : st.qLayers.map (·.map wEnc) ++ [qCand.map wEnc] =
              (st.qLayers ++ [qCand]).map (·.map wEnc) := by simp
          rw [h1, h2]
          exact wTopWordsStep_eq _ _
        have hext := wExtendKnown_spec st.knownC
          (qCode ++ rc.flatMap Prod.snd ++ topWordsStep (st.pLayers ++ [rc.flatMap Prod.fst]) (st.qLayers ++ [qCand]))
          wst.knownT hwt
        have hextras : (qCand.map wEnc).map (fun u => wAppend (3, 7) u) ++
            (rc.map fun (p : Layer × List (List AB)) => (toWLayer p.1, p.2.map wEnc)).flatMap Prod.snd ++
            wTopWordsStep (wst.pLayers ++ [(rc.map fun (p : Layer × List (List AB)) => (toWLayer p.1, p.2.map wEnc)).flatMap Prod.fst])
              (wst.qLayers ++ [qCand.map wEnc]) =
            (qCode ++ rc.flatMap Prod.snd ++
              topWordsStep (st.pLayers ++ [rc.flatMap Prod.fst]) (st.qLayers ++ [qCand])).map wEnc := by
          rw [hqCode, hflat1, hflat2, htops, List.map_append, List.map_append]
        refine ⟨by simp [hp, hflat1], by simp [hq], ?_, ?_⟩
        · simp only [hk]; rw [hextras]; exact hext.1
        · simp only [hk]; rw [hextras]; exact hext.2
    · simp [hck2] at he

private lemma forall₂_append {α β : Type*} {R : α → β → Prop} {l1 l2 : List α} {r1 r2 : List β}
    (h1 : List.Forall₂ R l1 r1) (h2 : List.Forall₂ R l2 r2) :
    List.Forall₂ R (l1 ++ l2) (r1 ++ r2) := by
  induction h1 with
  | nil => exact h2
  | cons hab _ ih => exact .cons hab ih

private lemma forall₂_flatten {α β : Type*} {R : α → β → Prop} {xss : List (List α)} {yss : List (List β)}
    (h : List.Forall₂ (List.Forall₂ R) xss yss) :
    List.Forall₂ R xss.flatten yss.flatten := by
  induction h with
  | nil => exact .nil
  | cons hxy _ ih => exact forall₂_append hxy ih

private lemma wAdvanceState_sound {r : ℕ} {st : RankState} {wst : WRankState}
    (hm : WStateMatch st wst) (cert : StepCert) {wouts : List WRankState}
    (ha : wAdvanceState r wst cert = some wouts) :
    ∃ outs, advanceState r st cert = some outs ∧ List.Forall₂ WStateMatch outs wouts := by
  have hbbb : (3, 7) = wEnc [AB.b, AB.b, AB.b] := rfl
  have hqPruned : (cert.qPruned.all fun (u, xs, ys) =>
      verifyUDFailW (wAppend (3, 7) (wEnc u) :: wst.knownW) xs ys) =
      (cert.qPruned.all fun (u, xs, ys) =>
        verifyUDFail (([AB.b, AB.b, AB.b] ++ u) :: st.knownC) xs ys) := by
    congr 1; funext p; rcases p with ⟨u, xs, ys⟩
    have hd : wAppend (3, 7) (wEnc u) :: wst.knownW = (([AB.b, AB.b, AB.b] ++ u) :: st.knownC).map wEnc := by
      rw [hm.2.2.1, hbbb, ← wEnc_append]; rfl
    dsimp only; rw [hd, verifyUDFailW_eq]
  simp only [wAdvanceState, advanceState] at ha ⊢
  rw [hqPruned] at ha
  cases hqp : cert.qPruned.all fun (u, xs, ys) => verifyUDFail (([AB.b, AB.b, AB.b] ++ u) :: st.knownC) xs ys
  · simp only [hqp, Bool.not_false, ↓reduceIte] at ha
    cases ha
  · simp only [hqp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at ha ⊢
    set qDom := qDomain r
    set qMust := qDom.filter fun u => ([AB.b, AB.b, AB.b] ++ u) ∈ st.knownC
    set qMay := qDom.filter fun u => !(cert.qPruned.any fun p => p.1 == u)
    set qOpt := qMay.filter fun u => u ∉ qMust
    set qSubs := combSublistsAll qOpt
    have hqMust : (wQDomain r).filter (fun u => let bu := wAppend (3, 7) u; wtMem wst.knownT bu.1 bu.2) =
        qMust.map wEnc := by
      dsimp only [qMust, qDom]
      rw [wQDomain_eq, List.filter_map]
      congr 1; congr 1; funext u
      dsimp only [Function.comp_def]
      rw [hbbb, ← wEnc_append, Bool.eq_iff_iff, decide_eq_true_iff]
      exact hm.2.2.2 ([AB.b, AB.b, AB.b] ++ u)
    have hqMay : (wQDomain r).filter (fun u => !(cert.qPruned.map (fun p => wEnc p.1) |>.any (· == u))) =
        qMay.map wEnc := by
      dsimp only [qMay, qDom]
      rw [wQDomain_eq, List.filter_map]
      congr 1; congr 1; funext u
      dsimp only [Function.comp_def]
      simp [List.any_map, Function.comp_def, wEnc_beq]
    have hqOpt : ((qMay.map wEnc).filter fun u => decide (u ∉ qMust.map wEnc)) = qOpt.map wEnc := by
      dsimp only [qOpt]
      rw [List.filter_map]
      congr 1; congr 1; funext u
      dsimp only [Function.comp_def]
      simp [List.mem_map_of_injective @wEnc_inj]
    have hqSubs : combSublistsAll (qOpt.map wEnc) = qSubs.map (·.map wEnc) :=
      combSublistsAll_map wEnc qOpt
    rw [hqMust, hqMay, hqOpt, hqSubs] at ha
    cases hlenCK : (qSubs.length != cert.qBranches.length)
    · have hlenCK' : ((qSubs.map (·.map wEnc)).length != cert.qBranches.length) = false := by
        simpa [List.length_map] using hlenCK
      simp only [hlenCK', Bool.false_eq_true, ↓reduceIte] at ha
      simp only [Bool.false_eq_true, ↓reduceIte]
      let stepW : List W × QBranchCert → Option (List WRankState) := fun x =>
        match x.2 with
        | .fail xs ys =>
          if verifyUDFailW
              (List.map (fun u => wAppend (3, 7) u)
                (List.filter (fun u => decide (u ∈ qMust.map wEnc) || decide (u ∈ x.1)) (wQDomain r)) ++
              wst.knownW) xs ys then some [] else none
        | .expand rowWits =>
          wExpandBranch r wst
            (List.filter (fun u => decide (u ∈ qMust.map wEnc) || decide (u ∈ x.1)) (wQDomain r)) rowWits
      let stepO : List (List AB) × QBranchCert → Option (List RankState) := fun x =>
        match x.2 with
        | .fail xs ys =>
          if verifyUDFail
              (List.map (fun u => [AB.b, AB.b, AB.b] ++ u)
                (List.filter (fun u => decide (u ∈ qMust) || decide (u ∈ x.1)) qDom) ++
              st.knownC) xs ys then some [] else none
        | .expand rowWits =>
          expandBranch r st
            (List.filter (fun u => decide (u ∈ qMust) || decide (u ∈ x.1)) qDom) rowWits
      have hmapM : ∀ (extras : List (List (List AB))) (branches : List QBranchCert) (wres : List (List WRankState)),
          ((extras.map (·.map wEnc)).zip branches).mapM stepW = some wres →
          ∃ res, (extras.zip branches).mapM stepO = some res ∧
            List.Forall₂ (List.Forall₂ WStateMatch) res wres := by
        intro extras branches
        induction extras generalizing branches with
        | nil =>
          intro wres hw
          cases branches <;> simp only [List.map_nil, List.zip_nil_left, List.mapM_nil,
            Option.pure_def, Option.some.injEq] at hw ⊢
          · refine ⟨[], rfl, ?_⟩; rw [← hw]; exact .nil
          · refine ⟨[], rfl, ?_⟩; rw [← hw]; exact .nil
        | cons extra extras ih =>
          intro wres hw
          cases branches with
          | nil =>
            simp only [List.map_cons, List.zip_nil_right, List.mapM_nil,
              Option.pure_def, Option.some.injEq] at hw ⊢
            refine ⟨[], rfl, ?_⟩; rw [← hw]; exact .nil
          | cons branch branches =>
            simp only [List.map_cons, List.zip_cons_cons, mapM_option_cons] at hw ⊢
            have hqCand : (wQDomain r).filter (fun u => decide (u ∈ qMust.map wEnc) || decide (u ∈ extra.map wEnc)) =
                (qDom.filter fun u => u ∈ qMust || u ∈ extra).map wEnc := by
              dsimp only [qDom]
              rw [wQDomain_eq, List.filter_map]
              congr 1; congr 1; funext u
              dsimp only [Function.comp_def]
              simp [List.mem_map_of_injective @wEnc_inj]
            set qCandOrig := qDom.filter fun u => decide (u ∈ qMust) || decide (u ∈ extra)
            cases branch with
            | fail xs ys =>
              dsimp only [stepW, stepO] at hw ⊢
              rw [hqCand] at hw
              have hacc : (List.map (fun u => wAppend (3, 7) u) (List.map wEnc qCandOrig) ++ wst.knownW) =
                  (qCandOrig.map (fun u => [AB.b, AB.b, AB.b] ++ u) ++ st.knownC).map wEnc := by
                simp only [List.map_append, List.map_map, Function.comp_def, hm.2.2.1]
                congr 1; congr 1; funext u; rw [hbbb, ← wEnc_append]
              rw [hacc, verifyUDFailW_eq] at hw
              by_cases hvf : verifyUDFail (qCandOrig.map (fun u => [AB.b, AB.b, AB.b] ++ u) ++ st.knownC) xs ys = true
              · simp only [hvf, ↓reduceIte] at hw
                dsimp only [qCandOrig] at hvf
                simp only [hvf, ↓reduceIte]
                cases htail : ((extras.map (·.map wEnc)).zip branches).mapM stepW with
                | none =>
                  have htail' := htail; dsimp only [stepW] at htail'
                  rw [htail'] at hw; cases hw
                | some wrest =>
                  have htail' := htail; dsimp only [stepW] at htail'
                  rw [htail'] at hw; injection hw with hw
                  have ⟨rrest, hrrest, hfr⟩ := ih branches wrest htail
                  have hrrest' := hrrest; dsimp only [stepO] at hrrest'
                  rw [hrrest']
                  refine ⟨[] :: rrest, rfl, ?_⟩
                  rw [← hw]; exact .cons .nil hfr
              · have hvff : verifyUDFail (qCandOrig.map (fun u => [AB.b, AB.b, AB.b] ++ u) ++ st.knownC) xs ys = false :=
                  Bool.eq_false_iff.mpr hvf
                simp only [hvff, Bool.false_eq_true, ↓reduceIte] at hw; cases hw
            | expand rowWits =>
              dsimp only [stepW, stepO] at hw ⊢
              rw [hqCand] at hw
              cases hew : wExpandBranch r wst (qCandOrig.map wEnc) rowWits with
              | none => simp only [hew] at hw; cases hw
              | some w0 =>
                simp only [hew] at hw
                cases htail : ((extras.map (·.map wEnc)).zip branches).mapM stepW with
                | none =>
                  have htail' := htail; dsimp only [stepW] at htail'
                  rw [htail'] at hw; cases hw
                | some wrest =>
                  have htail' := htail; dsimp only [stepW] at htail'
                  rw [htail'] at hw; injection hw with hw
                  have ⟨out0, hout0, hfm0⟩ := wExpandBranch_sound hm _ rowWits hew
                  have ⟨rrest, hrrest, hfr⟩ := ih branches wrest htail
                  have hrrest' := hrrest; dsimp only [stepO] at hrrest'
                  rw [hout0, hrrest']
                  refine ⟨out0 :: rrest, rfl, ?_⟩
                  rw [← hw]; exact .cons hfm0 hfr
      cases hcl : ((qSubs.map (·.map wEnc)).zip cert.qBranches).mapM stepW with
      | none =>
        have hcl' : ((qSubs.map (·.map wEnc)).zip cert.qBranches).mapM stepW = none := hcl
        dsimp only [stepW] at hcl'
        rw [hcl'] at ha
        cases ha
      | some wres =>
        have hcl' : ((qSubs.map (·.map wEnc)).zip cert.qBranches).mapM stepW = some wres := hcl
        dsimp only [stepW] at hcl'
        rw [hcl'] at ha
        injection ha with ha'
        have ⟨res, hres, hfr⟩ := hmapM qSubs cert.qBranches wres hcl
        dsimp only [stepO] at hres
        refine ⟨res.flatten, ?_, ?_⟩
        · have hres' : (qSubs.zip cert.qBranches).mapM stepO = some res := hres
          have heq : (do let childLists ← (qSubs.zip cert.qBranches).mapM stepO; pure childLists.flatten) = some res.flatten := by rw [hres']; rfl
          convert heq
          rename_i x
          simp only [stepO]
          cases x.2 <;> simp
        · rw [← ha']; exact forall₂_flatten hfr
    · have hlenCK' : ((qSubs.map (·.map wEnc)).length != cert.qBranches.length) = true := by
        simpa [List.length_map] using hlenCK
      simp only [hlenCK', ↓reduceIte] at ha
      cases ha

private lemma wAdvanceAll_sound {r : ℕ} {states : List RankState} {wstates : List WRankState}
    (hm : List.Forall₂ WStateMatch states wstates) (certs : List StepCert) {wouts : List WRankState}
    (ha : wAdvanceAll r wstates certs = some wouts) :
    ∃ outs, advanceAll r states certs = some outs ∧ List.Forall₂ WStateMatch outs wouts := by
  have hlen : states.length = wstates.length := hm.length_eq
  simp only [wAdvanceAll, advanceAll] at ha ⊢
  rw [hlen]
  cases hck : (wstates.length != certs.length)
  · simp only [hck, Bool.false_eq_true, ↓reduceIte] at ha ⊢
    have hmapM : ∀ {sts : List RankState} {wsts : List WRankState} {cs : List StepCert} {wres : List (List WRankState)},
        List.Forall₂ WStateMatch sts wsts →
        (wsts.zip cs).mapM (fun p => wAdvanceState r p.1 p.2) = some wres →
        ∃ res, (sts.zip cs).mapM (fun p => advanceState r p.1 p.2) = some res ∧
          List.Forall₂ (List.Forall₂ WStateMatch) res wres := by
      intro sts wsts cs wres hfm hw
      induction hfm generalizing cs wres with
      | nil =>
        cases cs <;> simp only [List.zip_nil_left, List.mapM_nil, Option.pure_def, Option.some.injEq] at hw ⊢
        · refine ⟨[], rfl, ?_⟩; rw [← hw]; exact .nil
        · refine ⟨[], rfl, ?_⟩; rw [← hw]; exact .nil
      | cons hm0 htail ih =>
        cases cs with
        | nil =>
          simp only [List.zip_nil_right, List.mapM_nil, Option.pure_def, Option.some.injEq] at hw ⊢
          refine ⟨[], rfl, ?_⟩; rw [← hw]; exact .nil
        | cons c cs =>
          simp only [List.zip_cons_cons, mapM_option_cons] at hw ⊢
          rename_i a b l1 l2
          cases haw : wAdvanceState r b c with
          | none => simp [haw] at hw
          | some w0 =>
            simp only [haw] at hw
            cases hmap : (l2.zip cs).mapM (fun p => wAdvanceState r p.1 p.2) with
            | none => simp [hmap] at hw
            | some wrest =>
              simp only [hmap, Option.some.injEq] at hw
              have ⟨out0, hout0, hf0⟩ := wAdvanceState_sound hm0 c haw
              have ⟨res, hres, hfr⟩ := ih hmap
              rw [hout0, hres]
              refine ⟨out0 :: res, rfl, ?_⟩
              rw [← hw]; exact .cons hf0 hfr
    cases hmap : (wstates.zip certs).mapM (fun p => wAdvanceState r p.1 p.2) with
    | none => simp [hmap] at ha
    | some wres =>
      simp only [hmap] at ha
      have ⟨res, hres, hfr⟩ := hmapM hm hmap
      rw [hres]; simp only [Option.pure_def]
      injection ha with ha'
      rw [← ha']
      exact ⟨res.flatten, rfl, forall₂_flatten hfr⟩
  · simp only [hck, ↓reduceIte] at ha
    cases ha

/-! ### Rank 5 Kill & Chunking Bridge -/

private def layerTriple (L : Layer) : ℤ × ℤ × ℤ :=
  (layerCoeff L r5w0, layerCoeff L r5w1, layerCoeff L r5w2)

private lemma layerTriple_append (L1 L2 : Layer) :
    layerTriple (L1 ++ L2) =
      ((layerTriple L1).1 + (layerTriple L2).1,
       (layerTriple L1).2.1 + (layerTriple L2).2.1,
       (layerTriple L1).2.2 + (layerTriple L2).2.2) := by
  simp [layerTriple, layerCoeff_append]

private lemma sumMulRow3Q_pos (u : List AB) (c1 : ℤ) (Q : List (List AB))
    (mid : List AB) (acc : ℤ × ℤ × ℤ) :
    sumMulRow3Q (Q.map wEnc) (wEnc mid) 1 c1 (wEnc u) acc =
      (acc.1 + layerCoeff ((Q.map (·, 1)).map fun (v, b) => (u ++ mid ++ v, 1 * c1 * b)) r5w0,
       acc.2.1 + layerCoeff ((Q.map (·, 1)).map fun (v, b) => (u ++ mid ++ v, 1 * c1 * b)) r5w1,
       acc.2.2 + layerCoeff ((Q.map (·, 1)).map fun (v, b) => (u ++ mid ++ v, 1 * c1 * b)) r5w2) := by
  induction Q generalizing acc with
  | nil => simp [sumMulRow3Q, layerCoeff]
  | cons v vs ih =>
    simp only [sumMulRow3Q, beq_self_eq_true, ↓reduceIte, List.map_cons, List.foldl_cons]
    have hw : wAppend (wEnc u) (wAppend (wEnc mid) (wEnc v)) = wEnc (u ++ mid ++ v) := by
      simp [wEnc_append, List.append_assoc]
    have hl : (wEnc u).1 + (wEnc mid).1 + (wEnc v).1 = (u ++ mid ++ v).length := by
      simp [wEnc_fst, Nat.add_assoc]
    have h01 : r5w0 ≠ r5w1 := by decide
    have h02 : r5w0 ≠ r5w2 := by decide
    have h12 : r5w1 ≠ r5w2 := by decide
    have hsimp : ∀ b, (sumMulRow3Q (vs.map wEnc) (wEnc mid) 1 c1 (wEnc u) b =
        (vs.map wEnc).foldl (fun b v =>
          let l := (wEnc u).1 + (wEnc mid).1 + v.1
          if l < 6 || 8 < l then b else
          let w := wAppend (wEnc u) (wAppend (wEnc mid) v)
          if w == w0W then (b.1 + c1, b.2.1, b.2.2)
          else if w == w1W then (b.1, b.2.1 + c1, b.2.2)
          else if w == w2W then (b.1, b.2.1, b.2.2 + c1)
          else b) b) := fun _ => rfl
    rw [hw]
    have heq0 : (wEnc (u ++ mid ++ v) == w0W) = (u ++ mid ++ v == r5w0) := wEnc_beq _ _
    have heq1 : (wEnc (u ++ mid ++ v) == w1W) = (u ++ mid ++ v == r5w1) := wEnc_beq _ _
    have heq2 : (wEnc (u ++ mid ++ v) == w2W) = (u ++ mid ++ v == r5w2) := wEnc_beq _ _
    by_cases hlen : (wEnc u).1 + (wEnc mid).1 + (wEnc v).1 < 6 ∨ 8 < (wEnc u).1 + (wEnc mid).1 + (wEnc v).1
    · have hlt : ((wEnc u).1 + (wEnc mid).1 + (wEnc v).1 < 6 || 8 < (wEnc u).1 + (wEnc mid).1 + (wEnc v).1) = true := by
        simp [hlen]
      have hn0 : (u ++ mid ++ v == r5w0) = false := beq_false_of_ne fun h => by
        have := congrArg List.length h; rw [← hl] at this; revert this; simp [r5w0]; omega
      have hn1 : (u ++ mid ++ v == r5w1) = false := beq_false_of_ne fun h => by
        have := congrArg List.length h; rw [← hl] at this; revert this; simp [r5w1]; omega
      have hn2 : (u ++ mid ++ v == r5w2) = false := beq_false_of_ne fun h => by
        have := congrArg List.length h; rw [← hl] at this; revert this; simp [r5w2]; omega
      simp only [hlt, ↓reduceIte, ← hsimp, ih, layerCoeff, hn0, hn1, hn2, Bool.false_eq_true, Int.zero_add]
    · have hlenf : ((wEnc u).1 + (wEnc mid).1 + (wEnc v).1 < 6 || 8 < (wEnc u).1 + (wEnc mid).1 + (wEnc v).1) = false := by
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
      simp only [hlenf, Bool.false_eq_true, ↓reduceIte, heq0, heq1, heq2, ← hsimp]
      by_cases h0 : u ++ mid ++ v = r5w0
      · have h0t : (u ++ mid ++ v == r5w0) = true := beq_iff_eq.mpr h0
        have h1f : (u ++ mid ++ v == r5w1) = false := beq_false_of_ne fun h => h01 (h0.symm.trans h)
        have h2f : (u ++ mid ++ v == r5w2) = false := beq_false_of_ne fun h => h02 (h0.symm.trans h)
        simp only [h0t, h1f, h2f, ↓reduceIte, Bool.false_eq_true, ih, layerCoeff]
        ext <;> ring
      · have h0f : (u ++ mid ++ v == r5w0) = false := beq_false_of_ne h0
        by_cases h1 : u ++ mid ++ v = r5w1
        · have h1t : (u ++ mid ++ v == r5w1) = true := beq_iff_eq.mpr h1
          have h2f : (u ++ mid ++ v == r5w2) = false := beq_false_of_ne fun h => h12 (h1.symm.trans h)
          simp only [h0f, h1t, h2f, ↓reduceIte, Bool.false_eq_true, ih, layerCoeff]
          ext <;> ring
        · have h1f : (u ++ mid ++ v == r5w1) = false := beq_false_of_ne h1
          by_cases h2 : u ++ mid ++ v = r5w2
          · have h2t : (u ++ mid ++ v == r5w2) = true := beq_iff_eq.mpr h2
            simp only [h0f, h1f, h2t, ↓reduceIte, Bool.false_eq_true, ih, layerCoeff]
            ext <;> ring
          · have h2f : (u ++ mid ++ v == r5w2) = false := beq_false_of_ne h2
            simp only [h0f, h1f, h2f, ↓reduceIte, Bool.false_eq_true, ih, layerCoeff, Int.zero_add]

private lemma sumMulRow3Q_neg (u : List AB) (c1 : ℤ) (Q : List (List AB))
    (mid : List AB) (acc : ℤ × ℤ × ℤ) :
    sumMulRow3Q (Q.map wEnc) (wEnc mid) (-1) c1 (wEnc u) acc =
      (acc.1 + layerCoeff ((Q.map (·, 1)).map fun (v, b) => (u ++ mid ++ v, (-1) * c1 * b)) r5w0,
       acc.2.1 + layerCoeff ((Q.map (·, 1)).map fun (v, b) => (u ++ mid ++ v, (-1) * c1 * b)) r5w1,
       acc.2.2 + layerCoeff ((Q.map (·, 1)).map fun (v, b) => (u ++ mid ++ v, (-1) * c1 * b)) r5w2) := by
  induction Q generalizing acc with
  | nil => simp [sumMulRow3Q, layerCoeff]
  | cons v vs ih =>
    simp only [sumMulRow3Q, show ((-1 : ℤ) == 1) = false from by decide, Bool.false_eq_true,
      ↓reduceIte, List.map_cons, List.foldl_cons]
    have hw : wAppend (wEnc u) (wAppend (wEnc mid) (wEnc v)) = wEnc (u ++ mid ++ v) := by
      simp [wEnc_append, List.append_assoc]
    have hl : (wEnc u).1 + (wEnc mid).1 + (wEnc v).1 = (u ++ mid ++ v).length := by
      simp [wEnc_fst, Nat.add_assoc]
    have h01 : r5w0 ≠ r5w1 := by decide
    have h02 : r5w0 ≠ r5w2 := by decide
    have h12 : r5w1 ≠ r5w2 := by decide
    have hsimp : ∀ b, (sumMulRow3Q (vs.map wEnc) (wEnc mid) (-1) c1 (wEnc u) b =
        (vs.map wEnc).foldl (fun b v =>
          let l := (wEnc u).1 + (wEnc mid).1 + v.1
          if l < 6 || 8 < l then b else
          let w := wAppend (wEnc u) (wAppend (wEnc mid) v)
          if w == w0W then (b.1 - c1, b.2.1, b.2.2)
          else if w == w1W then (b.1, b.2.1 - c1, b.2.2)
          else if w == w2W then (b.1, b.2.1, b.2.2 - c1)
          else b) b) := fun _ => rfl
    rw [hw]
    have heq0 : (wEnc (u ++ mid ++ v) == w0W) = (u ++ mid ++ v == r5w0) := wEnc_beq _ _
    have heq1 : (wEnc (u ++ mid ++ v) == w1W) = (u ++ mid ++ v == r5w1) := wEnc_beq _ _
    have heq2 : (wEnc (u ++ mid ++ v) == w2W) = (u ++ mid ++ v == r5w2) := wEnc_beq _ _
    by_cases hlen : (wEnc u).1 + (wEnc mid).1 + (wEnc v).1 < 6 ∨ 8 < (wEnc u).1 + (wEnc mid).1 + (wEnc v).1
    · have hlt : ((wEnc u).1 + (wEnc mid).1 + (wEnc v).1 < 6 || 8 < (wEnc u).1 + (wEnc mid).1 + (wEnc v).1) = true := by
        simp [hlen]
      have hn0 : (u ++ mid ++ v == r5w0) = false := beq_false_of_ne fun h => by
        have := congrArg List.length h; rw [← hl] at this; revert this; simp [r5w0]; omega
      have hn1 : (u ++ mid ++ v == r5w1) = false := beq_false_of_ne fun h => by
        have := congrArg List.length h; rw [← hl] at this; revert this; simp [r5w1]; omega
      have hn2 : (u ++ mid ++ v == r5w2) = false := beq_false_of_ne fun h => by
        have := congrArg List.length h; rw [← hl] at this; revert this; simp [r5w2]; omega
      simp only [hlt, ↓reduceIte, ← hsimp, ih, layerCoeff, hn0, hn1, hn2, Bool.false_eq_true, Int.zero_add]
    · have hlenf : ((wEnc u).1 + (wEnc mid).1 + (wEnc v).1 < 6 || 8 < (wEnc u).1 + (wEnc mid).1 + (wEnc v).1) = false := by
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
      simp only [hlenf, Bool.false_eq_true, ↓reduceIte, heq0, heq1, heq2, ← hsimp]
      by_cases h0 : u ++ mid ++ v = r5w0
      · have h0t : (u ++ mid ++ v == r5w0) = true := beq_iff_eq.mpr h0
        have h1f : (u ++ mid ++ v == r5w1) = false := beq_false_of_ne fun h => h01 (h0.symm.trans h)
        have h2f : (u ++ mid ++ v == r5w2) = false := beq_false_of_ne fun h => h02 (h0.symm.trans h)
        simp only [h0t, h1f, h2f, ↓reduceIte, Bool.false_eq_true, ih, layerCoeff]
        ext <;> ring
      · have h0f : (u ++ mid ++ v == r5w0) = false := beq_false_of_ne h0
        by_cases h1 : u ++ mid ++ v = r5w1
        · have h1t : (u ++ mid ++ v == r5w1) = true := beq_iff_eq.mpr h1
          have h2f : (u ++ mid ++ v == r5w2) = false := beq_false_of_ne fun h => h12 (h1.symm.trans h)
          simp only [h0f, h1t, h2f, ↓reduceIte, Bool.false_eq_true, ih, layerCoeff]
          ext <;> ring
        · have h1f : (u ++ mid ++ v == r5w1) = false := beq_false_of_ne h1
          by_cases h2 : u ++ mid ++ v = r5w2
          · have h2t : (u ++ mid ++ v == r5w2) = true := beq_iff_eq.mpr h2
            simp only [h0f, h1f, h2t, ↓reduceIte, Bool.false_eq_true, ih, layerCoeff]
            ext <;> ring
          · have h2f : (u ++ mid ++ v == r5w2) = false := beq_false_of_ne h2
            simp only [h0f, h1f, h2f, ↓reduceIte, Bool.false_eq_true, ih, layerCoeff, Int.zero_add]

private lemma sumMulRow3Q_spec (u : List AB) (c1 : ℤ) (Q : List (List AB))
    (mid : List AB) (sign : ℤ) (hsign : sign = 1 ∨ sign = -1) (acc : ℤ × ℤ × ℤ) :
    sumMulRow3Q (Q.map wEnc) (wEnc mid) sign c1 (wEnc u) acc =
      (acc.1 + layerCoeff ((Q.map (·, 1)).map fun (v, b) => (u ++ mid ++ v, sign * c1 * b)) r5w0,
       acc.2.1 + layerCoeff ((Q.map (·, 1)).map fun (v, b) => (u ++ mid ++ v, sign * c1 * b)) r5w1,
       acc.2.2 + layerCoeff ((Q.map (·, 1)).map fun (v, b) => (u ++ mid ++ v, sign * c1 * b)) r5w2) := by
  rcases hsign with rfl | rfl
  · exact sumMulRow3Q_pos u c1 Q mid acc
  · exact sumMulRow3Q_neg u c1 Q mid acc

private lemma sumMulLayer3Q_spec (L1 : Layer) (Q : List (List AB)) (mid : List AB) (sign : ℤ)
    (hsign : sign = 1 ∨ sign = -1) (acc : ℤ × ℤ × ℤ) :
    sumMulLayer3Q (toWLayer L1) (Q.map wEnc) (wEnc mid) sign acc =
      (acc.1 + (layerTriple (mulLayer L1 (Q.map (·, 1)) mid sign)).1,
       acc.2.1 + (layerTriple (mulLayer L1 (Q.map (·, 1)) mid sign)).2.1,
       acc.2.2 + (layerTriple (mulLayer L1 (Q.map (·, 1)) mid sign)).2.2) := by
  induction L1 generalizing acc with
  | nil => simp [sumMulLayer3Q, toWLayer, mulLayer, layerTriple, layerCoeff]
  | cons p L1 ih =>
    cases p with
    | mk u c1 =>
      simp only [sumMulLayer3Q, toWLayer, List.map_cons, List.foldl_cons]
      have hin := sumMulRow3Q_spec u c1 Q mid sign hsign acc
      rw [hin]
      have ih1 := ih (acc.1 + layerCoeff ((Q.map (·, 1)).map fun (v, b) => (u ++ mid ++ v, sign * c1 * b)) r5w0,
        acc.2.1 + layerCoeff ((Q.map (·, 1)).map fun (v, b) => (u ++ mid ++ v, sign * c1 * b)) r5w1,
        acc.2.2 + layerCoeff ((Q.map (·, 1)).map fun (v, b) => (u ++ mid ++ v, sign * c1 * b)) r5w2)
      simp only [sumMulLayer3Q, toWLayer] at ih1
      rw [ih1]
      have hmul : mulLayer ((u, c1) :: L1) (Q.map (·, 1)) mid sign =
          ((Q.map (·, 1)).map fun (v, b) => (u ++ mid ++ v, sign * c1 * b)) ++
          mulLayer L1 (Q.map (·, 1)) mid sign := rfl
      rw [hmul]
      simp only [layerTriple, layerCoeff_append]
      ext <;> ring

private lemma foldl_layerTriple {ι : Type*} (xs : List ι) (f : ι → Layer) (acc : ℤ × ℤ × ℤ) :
    xs.foldl (fun a i =>
      (a.1 + (layerTriple (f i)).1, a.2.1 + (layerTriple (f i)).2.1, a.2.2 + (layerTriple (f i)).2.2)) acc =
    (acc.1 + (layerTriple (xs.flatMap f)).1,
     acc.2.1 + (layerTriple (xs.flatMap f)).2.1,
     acc.2.2 + (layerTriple (xs.flatMap f)).2.2) := by
  induction xs generalizing acc with
  | nil => simp [layerTriple, layerCoeff]
  | cons x xs ih =>
    simp only [List.foldl_cons, List.flatMap_cons, layerTriple_append]
    rw [ih]
    ext <;> ring

private lemma flatMap_congr_mem {α β : Type*} {xs : List α} {f g : α → List β}
    (h : ∀ x ∈ xs, f x = g x) : xs.flatMap f = xs.flatMap g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [h x List.mem_cons_self, ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

private lemma checkFr5_spec (ps : List Layer) (qs : List (List (List AB)))
    (p4 : Layer) (q0 q1 : List (List AB))
    (hp : ps.length = 4) (_hq : qs.length = 5)
    (hq0 : qs.getD 0 [] = q0) (hq1 : qs.getD 1 [] = q1) :
    checkFr5Tail (checkFr5Base (ps.map toWLayer) (qs.map (·.map wEnc)))
      (toWLayer p4) (q0.map wEnc) (q1.map wEnc) =
      (layerCoeff (computeFr 5 (ps ++ [p4]) qs) r5w0 == 0 &&
       layerCoeff (computeFr 5 (ps ++ [p4]) qs) r5w1 == 1 &&
       layerCoeff (computeFr 5 (ps ++ [p4]) qs) r5w2 == 0) := by
  have ha1 : (1, 0) = wEnc [AB.a] := rfl
  have hb1 : (1, 1) = wEnc [AB.b] := rfl
  have he0 : (0, 0) = wEnc [] := rfl
  let aL0 := (List.range 4).flatMap fun i =>
    mulLayer (ps.getD i []) ((qs.getD (4 - i) []).map (·, 1)) [AB.a] 1
  let bL0 := (List.range 3).flatMap fun j =>
    let i := j + 1; let qi := (qs.getD (5 - i) []).map (·, 1)
    mulLayer (ps.getD i []) qi [AB.b] 1 ++ mulLayer (ps.getD i []) qi [] (-1)
  have haTerms : (List.range 4).foldl (fun acc i =>
      sumMulLayer3Q ((ps.map toWLayer).getD i []) ((qs.map (·.map wEnc)).getD (4 - i) []) (1, 0) 1 acc) (0, 0, 0) =
      ((layerTriple aL0).1, (layerTriple aL0).2.1, (layerTriple aL0).2.2) := by
    have hstep : ∀ acc i,
        sumMulLayer3Q ((ps.map toWLayer).getD i []) ((qs.map (·.map wEnc)).getD (4 - i) []) (1, 0) 1 acc =
        (acc.1 + (layerTriple (mulLayer (ps.getD i []) ((qs.getD (4 - i) []).map (·, 1)) [AB.a] 1)).1,
         acc.2.1 + (layerTriple (mulLayer (ps.getD i []) ((qs.getD (4 - i) []).map (·, 1)) [AB.a] 1)).2.1,
         acc.2.2 + (layerTriple (mulLayer (ps.getD i []) ((qs.getD (4 - i) []).map (·, 1)) [AB.a] 1)).2.2) := by
      intro acc i
      rw [getD_map_eq toWLayer ps i [] [] rfl]
      rw [getD_map_eq (fun x : List (List AB) => x.map wEnc) qs (4 - i) [] [] rfl]
      rw [ha1]
      exact sumMulLayer3Q_spec _ _ _ 1 (Or.inl rfl) acc
    simp only [hstep]
    rw [foldl_layerTriple]
    simp [aL0]
  have hbTerms : ∀ base, (List.range 3).foldl (fun acc j =>
      let i := j + 1
      let qi := (qs.map (·.map wEnc)).getD (5 - i) []
      let acc1 := sumMulLayer3Q ((ps.map toWLayer).getD i []) qi (1, 1) 1 acc
      sumMulLayer3Q ((ps.map toWLayer).getD i []) qi (0, 0) (-1) acc1) base =
      (base.1 + (layerTriple bL0).1, base.2.1 + (layerTriple bL0).2.1, base.2.2 + (layerTriple bL0).2.2) := by
    intro base
    have hstep : ∀ acc j,
        (let i := j + 1
         let qi := (qs.map (·.map wEnc)).getD (5 - i) []
         let acc1 := sumMulLayer3Q ((ps.map toWLayer).getD i []) qi (1, 1) 1 acc
         sumMulLayer3Q ((ps.map toWLayer).getD i []) qi (0, 0) (-1) acc1) =
        (acc.1 + (layerTriple (let i := j + 1; let qi := (qs.getD (5 - i) []).map (·, 1)
           mulLayer (ps.getD i []) qi [AB.b] 1 ++ mulLayer (ps.getD i []) qi [] (-1))).1,
         acc.2.1 + (layerTriple (let i := j + 1; let qi := (qs.getD (5 - i) []).map (·, 1)
           mulLayer (ps.getD i []) qi [AB.b] 1 ++ mulLayer (ps.getD i []) qi [] (-1))).2.1,
         acc.2.2 + (layerTriple (let i := j + 1; let qi := (qs.getD (5 - i) []).map (·, 1)
           mulLayer (ps.getD i []) qi [AB.b] 1 ++ mulLayer (ps.getD i []) qi [] (-1))).2.2) := by
      intro acc j
      dsimp only
      rw [getD_map_eq toWLayer ps (j + 1) [] [] rfl]
      rw [getD_map_eq (fun x : List (List AB) => x.map wEnc) qs (5 - (j + 1)) [] [] rfl]
      rw [hb1, he0]
      rw [sumMulLayer3Q_spec _ _ _ 1 (Or.inl rfl) acc]
      rw [sumMulLayer3Q_spec _ _ _ (-1) (Or.inr rfl) _]
      simp only [layerTriple_append]
      ext <;> ring
    simp only [hstep]
    rw [foldl_layerTriple]
  simp only [checkFr5Tail, checkFr5Base]
  rw [haTerms, hbTerms]
  rw [ha1, hb1, he0]
  rw [sumMulLayer3Q_spec p4 q0 [AB.a] 1 (Or.inl rfl)]
  rw [sumMulLayer3Q_spec p4 q1 [AB.b] 1 (Or.inl rfl)]
  rw [sumMulLayer3Q_spec p4 q1 [] (-1) (Or.inr rfl)]
  have hfr5 : computeFr 5 (ps ++ [p4]) qs =
      aL0 ++ mulLayer p4 (q0.map (·, 1)) [AB.a] 1 ++
        (bL0 ++ (mulLayer p4 (q1.map (·, 1)) [AB.b] 1 ++ mulLayer p4 (q1.map (·, 1)) [] (-1))) := by
    simp only [computeFr, aL0, bL0]
    have hr5 : List.range 5 = List.range 4 ++ [4] := List.range_succ
    have hr4 : List.range 4 = List.range 3 ++ [3] := List.range_succ
    have hp_lt : ∀ i, i < 4 → (ps ++ [p4]).getD i [] = ps.getD i [] := by
      intro i hi
      simp [List.getD, List.getElem?_append_left (by omega : i < ps.length)]
    have hp4 : (ps ++ [p4]).getD 4 [] = p4 := by
      simp [List.getD, hp]
    congr 1
    · rw [hr5, List.flatMap_append, List.flatMap_singleton]
      congr 1
      · apply flatMap_congr_mem; intro i hi
        rw [hp_lt i (List.mem_range.mp hi)]
      · rw [hp4, hq0]
    · rw [hr4, List.flatMap_append, List.flatMap_singleton]
      congr 1
      · apply flatMap_congr_mem; intro j hj
        have hj' := List.mem_range.mp hj
        rw [hp_lt (j + 1) (by omega)]
      · rw [hp4, hq1]
  rw [hfr5]
  simp only [layerCoeff_append, layerTriple]
  have heq_0 : ((layerCoeff aL0 r5w0 + layerCoeff bL0 r5w0 +
      layerCoeff (mulLayer p4 (List.map (fun x => (x, 1)) q0) [AB.a] 1) r5w0 +
      layerCoeff (mulLayer p4 (List.map (fun x => (x, 1)) q1) [AB.b] 1) r5w0 +
      layerCoeff (mulLayer p4 (List.map (fun x => (x, 1)) q1) [] (-1)) r5w0) == 0) =
      ((layerCoeff aL0 r5w0 + layerCoeff (mulLayer p4 (List.map (fun x => (x, 1)) q0) [AB.a] 1) r5w0 +
      (layerCoeff bL0 r5w0 + (layerCoeff (mulLayer p4 (List.map (fun x => (x, 1)) q1) [AB.b] 1) r5w0 +
      layerCoeff (mulLayer p4 (List.map (fun x => (x, 1)) q1) [] (-1)) r5w0))) == 0) := by
    congr 1; omega
  have heq_1 : ((layerCoeff aL0 r5w1 + layerCoeff bL0 r5w1 +
      layerCoeff (mulLayer p4 (List.map (fun x => (x, 1)) q0) [AB.a] 1) r5w1 +
      layerCoeff (mulLayer p4 (List.map (fun x => (x, 1)) q1) [AB.b] 1) r5w1 +
      layerCoeff (mulLayer p4 (List.map (fun x => (x, 1)) q1) [] (-1)) r5w1) == 1) =
      ((layerCoeff aL0 r5w1 + layerCoeff (mulLayer p4 (List.map (fun x => (x, 1)) q0) [AB.a] 1) r5w1 +
      (layerCoeff bL0 r5w1 + (layerCoeff (mulLayer p4 (List.map (fun x => (x, 1)) q1) [AB.b] 1) r5w1 +
      layerCoeff (mulLayer p4 (List.map (fun x => (x, 1)) q1) [] (-1)) r5w1))) == 1) := by
    congr 1; omega
  have heq_2 : ((layerCoeff aL0 r5w2 + layerCoeff bL0 r5w2 +
      layerCoeff (mulLayer p4 (List.map (fun x => (x, 1)) q0) [AB.a] 1) r5w2 +
      layerCoeff (mulLayer p4 (List.map (fun x => (x, 1)) q1) [AB.b] 1) r5w2 +
      layerCoeff (mulLayer p4 (List.map (fun x => (x, 1)) q1) [] (-1)) r5w2) == 0) =
      ((layerCoeff aL0 r5w2 + layerCoeff (mulLayer p4 (List.map (fun x => (x, 1)) q0) [AB.a] 1) r5w2 +
      (layerCoeff bL0 r5w2 + (layerCoeff (mulLayer p4 (List.map (fun x => (x, 1)) q1) [AB.b] 1) r5w2 +
      layerCoeff (mulLayer p4 (List.map (fun x => (x, 1)) q1) [] (-1)) r5w2))) == 0) := by
    congr 1; omega
  rw [heq_0, heq_1, heq_2]

private lemma mem_extendKnown_base (base extras : List (List AB)) {w : List AB}
    (hw : w ∈ base) : w ∈ extendKnown base extras := by
  unfold extendKnown
  induction extras generalizing base with
  | nil => exact hw
  | cons x xs ih =>
    simp only [List.foldl_cons]
    by_cases h : x ∈ base
    · simp [h, ih base hw]
    · simp only [h, ↓reduceIte]
      exact ih (base ++ [x]) (List.mem_append_left [x] hw)

private lemma wExpandLast_sound {st : RankState} {wst : WRankState}
    (hm : WStateMatch st wst) (qCand : List (List AB))
    (rowWits : List (List AB × List (ℕ × List ℕ × List ℕ)))
    (hp4 : st.pLayers.length = 4) (hq4 : st.qLayers.length = 4)
    (hab : [AB.a, AB.b, AB.a, AB.b] ∈ st.knownC ∨ [AB.a, AB.b, AB.a, AB.b, AB.b] ∈ st.knownC)
    (hbase : ∀ w ∈ rank5Base, w ∈ st.knownC)
    (he : wExpandLast 4 wst (qCand.map wEnc) rowWits = true) :
    ∃ outs, expandBranch 4 st qCand rowWits = some outs ∧ outs.all checkRank5Kill = true := by
  rcases hm with ⟨hp, hq, hk, hwt⟩
  have hbbb : (3, 7) = wEnc [AB.b, AB.b, AB.b] := rfl
  let qCode := qCand.map fun u => [AB.b, AB.b, AB.b] ++ u
  have hqCode : (qCand.map wEnc).map (fun u => wAppend (3, 7) u) = qCode.map wEnc := by
    simp only [qCode, List.map_map, Function.comp_def]; congr 1; funext u; rw [hbbb, ← wEnc_append]
  let acc := qCode ++ st.knownC
  have hacc : (qCand.map wEnc).map (fun u => wAppend (3, 7) u) ++ wst.knownW = acc.map wEnc := by
    rw [hqCode, hk, ← List.map_append]
  let fr := computeFr 4 st.pLayers st.qLayers
  have hfr : wComputeFr 4 wst.pLayers wst.qLayers = toWLayer fr := by
    rw [hp, hq]; exact wComputeFr_toWLayer 4 st.pLayers st.qLayers
  let resNorm := normalizeLayer (fr ++ qCand.map (·, -1))
  have hresNorm : wNormalizeLayer (wComputeFr 4 wst.pLayers wst.qLayers ++ (qCand.map wEnc).map (·, -1)) =
      toWLayer resNorm := by
    rw [hfr]
    have hqneg : toWLayer (fr ++ qCand.map (·, -1)) = toWLayer fr ++ (qCand.map wEnc).map (·, -1) := by
      simp [toWLayer, List.map_append, List.map_map]
    rw [← hqneg, wNormalizeLayer_toWLayer]
  let required := st.knownC.filter fun w => aCount w == 4 && !([AB.b, AB.b, AB.b] <+: w)
  have hreq : wst.knownW.filter (fun w => !wHasPrefixBBB w && wACount w == 4) = required.map wEnc := by
    dsimp only [required]
    rw [hk, List.filter_map]
    congr 1; congr 1; funext w
    dsimp only [Function.comp_def]
    rw [wHasPrefixBBB_wEnc, wACount_wEnc]
    simp [Bool.and_comm]
  let rawWords := (resNorm.map Prod.fst) ++ required
  have hraw : (toWLayer resNorm).map Prod.fst ++ required.map wEnc = rawWords.map wEnc := by
    simp [rawWords, toWLayer, List.map_append, List.map_map, Function.comp_def]
  let activePrefs := dedupWords (rawWords.map fun w => (splitLastA w).1)
  have hapCheck : (activePrefs.map wEnc).all (fun p => decide (wBCount p ≤ 4) && (wACount p == 4) &&
      !wHasPrefixBBB p && wLastIsA p) =
      activePrefs.all (fun p => decide (bCount p ≤ 4) && (aCount p == 4) &&
        !decide ([AB.b, AB.b, AB.b] <+: p) && (p.getLast? == some AB.a)) := by
    rw [List.all_map]
    congr 1; funext p
    simp [wBCount_wEnc, wACount_wEnc, wHasPrefixBBB_wEnc, wLastIsA_wEnc]
  have hrowEq : (rowWits.map (fun p => wEnc p.1) != activePrefs.map wEnc) =
      (rowWits.map Prod.fst != activePrefs) := by
    have h1 : rowWits.map (fun p => wEnc p.1) = (rowWits.map Prod.fst).map wEnc := by
      simp [List.map_map, Function.comp_def]
    rw [h1]
    by_cases h : rowWits.map Prod.fst = activePrefs
    · rw [h]; simp
    · have hne : (rowWits.map Prod.fst).map wEnc ≠ activePrefs.map wEnc :=
        fun heq => h (List.map_injective_iff.mpr @wEnc_inj heq)
      rw [Bool.eq_iff_iff, bne_iff_ne, bne_iff_ne]
      exact ⟨fun _ => h, fun _ => hne⟩
  simp only [wExpandLast] at he
  rw [hacc, hresNorm, hreq, hraw] at he
  have hsp' : List.map wSplitLastAFst (List.map wEnc rawWords) =
      List.map wEnc (rawWords.map fun w => (splitLastA w).1) := by
    simp only [List.map_map, Function.comp_def]; congr 1; funext w; exact wSplitLastAFst_wEnc w
  rw [hsp', wDedupWords_eq] at he
  rw [hapCheck, hrowEq] at he
  simp only [expandBranch]
  cases hck1 : activePrefs.all (fun p => decide (bCount p ≤ 4) && (aCount p == 4) &&
      !decide ([AB.b, AB.b, AB.b] <+: p) && (p.getLast? == some AB.a))
  · simp [hck1] at he
  · simp only [hck1, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at he ⊢
    cases hck2 : rowWits.map Prod.fst != activePrefs
    · simp only [hck2, Bool.false_eq_true, ↓reduceIte] at he ⊢
      have hmapM := mapM_option_zip_eq wEnc (·.map fun (p : Layer × List (List AB)) => (toWLayer p.1, p.2.map wEnc))
        activePrefs (rowWits.map Prod.snd)
        (wProcessRow (acc.map wEnc) (toWLayer resNorm) (required.map wEnc))
        (processRow acc resNorm required)
        (fun a c => wProcessRow_eq acc resNorm required a c)
      rw [hmapM] at he
      cases hopts : (activePrefs.zip (rowWits.map Prod.snd)).mapM (fun (p, w) => processRow acc resNorm required p w) with
      | none => simp [hopts] at he
      | some optsPerRow =>
        simp only [hopts, Option.map_some, Option.pure_def] at he ⊢
        refine ⟨_, rfl, ?_⟩
        rw [prodList_map] at he
        rw [List.all_eq_true]
        intro st4 hst4
        rcases List.mem_map.mp hst4 with ⟨rc, hrc, rfl⟩
        have hrcW : rc.map (fun (p : Layer × List (List AB)) => (toWLayer p.1, p.2.map wEnc)) ∈
            (prodList optsPerRow).map (·.map fun (p : Layer × List (List AB)) => (toWLayer p.1, p.2.map wEnc)) :=
          List.mem_map_of_mem hrc
        have he1 := List.all_eq_true.mp he _ hrcW
        have hflat1 := wFlatMap_fst_toWLayer rc
        have hqall : wst.qLayers ++ [qCand.map wEnc] = (st.qLayers ++ [qCand]).map (·.map wEnc) := by
          simp [hq]
        rw [hflat1, hp, hqall] at he1
        rw [getD_map_eq (fun x : List (List AB) => x.map wEnc) (st.qLayers ++ [qCand]) 0 [] [] rfl] at he1
        rw [getD_map_eq (fun x : List (List AB) => x.map wEnc) (st.qLayers ++ [qCand]) 1 [] [] rfl] at he1
        have hck := checkFr5_spec st.pLayers (st.qLayers ++ [qCand]) (rc.flatMap Prod.fst)
          ((st.qLayers ++ [qCand]).getD 0 []) ((st.qLayers ++ [qCand]).getD 1 [])
          hp4 (by simp [hq4]) rfl rfl
        rw [hck] at he1
        simp only [checkRank5Kill]
        have hlen5p : (st.pLayers ++ [rc.flatMap Prod.fst]).length == 5 := by simp [hp4]
        have hlen5q : (st.qLayers ++ [qCand]).length == 5 := by simp [hq4]
        have hab' : ∀ ex, (decide ([AB.a, AB.b, AB.a, AB.b] ∈ extendKnown st.knownC ex) ||
            decide ([AB.a, AB.b, AB.a, AB.b, AB.b] ∈ extendKnown st.knownC ex)) = true := by
          intro ex
          rcases hab with h1 | h2
          · simp [mem_extendKnown_base st.knownC ex h1]
          · simp [mem_extendKnown_base st.knownC ex h2]
        have hbase' : ∀ ex, rank5Base.all (· ∈ extendKnown st.knownC ex) = true := by
          intro ex
          rw [List.all_eq_true]
          intro w hw
          simp [mem_extendKnown_base st.knownC ex (hbase w hw)]
        simp only [r5w0, r5w1, r5w2, Bool.and_assoc] at he1
        simp only [hlen5p, hlen5q, hab', hbase', Bool.true_and, Bool.and_true, Bool.and_assoc]
        exact he1
    · simp [hck2] at he

private lemma wAdvanceLast_sound {st : RankState} {wst : WRankState}
    (hm : WStateMatch st wst) (cert : StepCert)
    (ha : wAdvanceLast 4 wst cert = true) :
    ∃ outs, advanceState 4 st cert = some outs ∧ outs.all checkRank5Kill = true := by
  have hbbb : (3, 7) = wEnc [AB.b, AB.b, AB.b] := rfl
  simp only [wAdvanceLast, Bool.and_eq_true] at ha
  rcases ha with ⟨⟨⟨⟨⟨hp4, hq4⟩, hab⟩, hbase⟩, hqp⟩, hrest⟩
  have hp4' : st.pLayers.length = 4 := by simpa [hm.1] using hp4
  have hq4' : st.qLayers.length = 4 := by simpa [hm.2.1] using hq4
  have hab' : [AB.a, AB.b, AB.a, AB.b] ∈ st.knownC ∨ [AB.a, AB.b, AB.a, AB.b, AB.b] ∈ st.knownC := by
    rcases Bool.or_eq_true_iff.mp hab with h1 | h2
    · exact Or.inl ((hm.2.2.2 [AB.a, AB.b, AB.a, AB.b]).mp h1)
    · exact Or.inr ((hm.2.2.2 [AB.a, AB.b, AB.a, AB.b, AB.b]).mp h2)
  have hbase' : ∀ w ∈ rank5Base, w ∈ st.knownC := by
    intro w hw
    have hw' := List.all_eq_true.mp hbase (wEnc w) (List.mem_map_of_mem hw)
    exact (hm.2.2.2 w).mp hw'
  have hqp' : (cert.qPruned.all fun (u, xs, ys) =>
      verifyUDFail (([AB.b, AB.b, AB.b] ++ u) :: st.knownC) xs ys) = true := by
    rw [← hqp]
    congr 1; funext p; rcases p with ⟨u, xs, ys⟩
    have hd : wAppend (3, 7) (wEnc u) :: wst.knownW = (([AB.b, AB.b, AB.b] ++ u) :: st.knownC).map wEnc := by
      rw [hm.2.2.1, hbbb, ← wEnc_append]; rfl
    dsimp only; rw [hd, verifyUDFailW_eq]
  simp only [advanceState, hqp', Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  set qDom := qDomain 4
  set qMust := qDom.filter fun u => ([AB.b, AB.b, AB.b] ++ u) ∈ st.knownC
  set qMay := qDom.filter fun u => !(cert.qPruned.any fun p => p.1 == u)
  set qOpt := qMay.filter fun u => u ∉ qMust
  set qSubs := combSublistsAll qOpt
  have hqMust : (wQDomain 4).filter (fun u => let bu := wAppend (3, 7) u; wtMem wst.knownT bu.1 bu.2) =
      qMust.map wEnc := by
    dsimp only [qMust, qDom]
    rw [wQDomain_eq, List.filter_map]
    refine congrArg (List.map wEnc) (congrArg (List.filter · _) (funext fun u => ?_))
    dsimp only [Function.comp_def]
    rw [hbbb, ← wEnc_append, Bool.eq_iff_iff, decide_eq_true_iff]
    exact hm.2.2.2 ([AB.b, AB.b, AB.b] ++ u)
  have hqMay : (wQDomain 4).filter (fun u => !(cert.qPruned.map (fun p => wEnc p.1) |>.any (· == u))) =
      qMay.map wEnc := by
    dsimp only [qMay, qDom]
    rw [wQDomain_eq, List.filter_map]
    refine congrArg (List.map wEnc) (congrArg (List.filter · _) (funext fun u => ?_))
    dsimp only [Function.comp_def]
    simp [List.any_map, Function.comp_def, wEnc_beq]
  have hqOpt : ((qMay.map wEnc).filter fun u => decide (u ∉ qMust.map wEnc)) = qOpt.map wEnc := by
    dsimp only [qOpt]
    rw [List.filter_map]
    refine congrArg (List.map wEnc) (congrArg (List.filter · _) (funext fun u => ?_))
    dsimp only [Function.comp_def]
    simp [List.mem_map_of_injective @wEnc_inj]
  have hqSubs : combSublistsAll (qOpt.map wEnc) = qSubs.map (·.map wEnc) :=
    combSublistsAll_map wEnc qOpt
  rw [hqMust, hqMay, hqOpt, hqSubs] at hrest
  rcases hrest with ⟨hlen, hall⟩
  have hlen' : (qSubs.length != cert.qBranches.length) = false := by
    simp only [beq_iff_eq, List.length_map] at hlen
    simp [hlen]
  simp only [hlen', Bool.false_eq_true, ↓reduceIte]
  let stepW : List W × QBranchCert → Bool := fun x =>
    match x.2 with
    | .fail xs ys =>
      verifyUDFailW
        (List.map (fun u => wAppend (3, 7) u)
          (List.filter (fun u => decide (u ∈ qMust.map wEnc) || decide (u ∈ x.1)) (wQDomain 4)) ++
        wst.knownW) xs ys
    | .expand rowWits =>
      wExpandLast 4 wst
        (List.filter (fun u => decide (u ∈ qMust.map wEnc) || decide (u ∈ x.1)) (wQDomain 4)) rowWits
  let stepO : List (List AB) × QBranchCert → Option (List RankState) := fun x =>
    match x.2 with
    | .fail xs ys =>
      if verifyUDFail
          (List.map (fun u => [AB.b, AB.b, AB.b] ++ u)
            (List.filter (fun u => decide (u ∈ qMust) || decide (u ∈ x.1)) qDom) ++
          st.knownC) xs ys then some [] else none
    | .expand rowWits =>
      expandBranch 4 st
        (List.filter (fun u => decide (u ∈ qMust) || decide (u ∈ x.1)) qDom) rowWits
  have hmapM : ∀ (extras : List (List (List AB))) (branches : List QBranchCert),
      ((extras.map (·.map wEnc)).zip branches).all stepW = true →
      ∃ res, (extras.zip branches).mapM stepO = some res ∧
        res.flatten.all checkRank5Kill = true := by
    intro extras branches hallB
    induction extras generalizing branches with
    | nil =>
      cases branches <;> simp [List.zip]
    | cons extra extras ih =>
      cases branches with
      | nil => simp [List.zip]
      | cons branch branches =>
        simp only [List.map_cons, List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at hallB
        simp only [List.zip_cons_cons, mapM_option_cons]
        have hqCand : (wQDomain 4).filter (fun u => decide (u ∈ qMust.map wEnc) || decide (u ∈ extra.map wEnc)) =
            (qDom.filter fun u => u ∈ qMust || u ∈ extra).map wEnc := by
          dsimp only [qDom]
          rw [wQDomain_eq, List.filter_map]
          refine congrArg (List.map wEnc) (congrArg (List.filter · _) (funext fun u => ?_))
          dsimp only [Function.comp_def]
          simp [List.mem_map_of_injective @wEnc_inj]
        set qCandOrig := qDom.filter fun u => decide (u ∈ qMust) || decide (u ∈ extra)
        have ⟨rrest, hrrest, hkill_rest⟩ := ih branches hallB.2
        have hb := hallB.1
        cases branch with
        | fail xs ys =>
          dsimp only [stepW] at hb
          dsimp only [stepO]
          rw [hqCand] at hb
          have hacc : (List.map (fun u => wAppend (3, 7) u) (List.map wEnc qCandOrig) ++ wst.knownW) =
              (qCandOrig.map (fun u => [AB.b, AB.b, AB.b] ++ u) ++ st.knownC).map wEnc := by
            simp only [List.map_append, List.map_map, Function.comp_def, hm.2.2.1]
            congr 1; congr 1; funext u; rw [hbbb, ← wEnc_append]
          rw [hacc, verifyUDFailW_eq] at hb
          dsimp only [qCandOrig] at hb
          have hrrest' := hrrest; dsimp only [stepO] at hrrest'
          simp only [hb, ↓reduceIte, hrrest']
          exact ⟨[] :: rrest, rfl, hkill_rest⟩
        | expand rowWits =>
          dsimp only [stepW] at hb
          dsimp only [stepO]
          rw [hqCand] at hb
          have ⟨out0, hout0, hkill0⟩ := wExpandLast_sound hm _ rowWits hp4' hq4' hab' hbase' hb
          rw [hout0, hrrest]
          refine ⟨out0 :: rrest, rfl, ?_⟩
          simp only [List.flatten_cons, List.all_append, Bool.and_eq_true]
          exact ⟨hkill0, hkill_rest⟩
  have ⟨res, hres, hkill⟩ := hmapM qSubs cert.qBranches hall
  dsimp only [stepO] at hres
  refine ⟨res.flatten, ?_, hkill⟩
  have heq : (do let childLists ← (qSubs.zip cert.qBranches).mapM stepO; pure childLists.flatten) = some res.flatten := by rw [hres]; rfl
  convert heq
  rename_i x
  simp only [stepO]
  cases x.2 <;> simp

/-! ### Chunked Subtree Soundness -/

private lemma groupByCounts_flatten {α : Type*} (counts : List ℕ) (xs : List α)
    (hsum : counts.sum = xs.length) : (groupByCounts counts xs).flatten = xs := by
  induction counts generalizing xs with
  | nil =>
    simp only [List.sum_nil] at hsum
    cases xs <;> simp [groupByCounts] at hsum ⊢
  | cons k ks ih =>
    simp only [List.sum_cons] at hsum
    simp only [groupByCounts, List.flatten_cons]
    have hdrop : (xs.drop k).length = ks.sum := by
      simp [List.length_drop]; omega
    rw [ih (xs.drop k) hdrop.symm, List.take_append_drop]

private lemma list_take_split {α : Type*} (xs : List α) (lo hi : ℕ) (hle : lo ≤ hi) :
    xs.take hi = xs.take lo ++ (xs.drop lo).take (hi - lo) := by
  induction lo generalizing xs hi with
  | zero => simp
  | succ l ih =>
    cases xs with
    | nil => simp
    | cons x xs =>
      cases hi with
      | zero => exact False.elim (Nat.not_succ_le_zero l hle)
      | succ h =>
        simp only [List.take_succ_cons, List.drop_succ_cons, List.cons_append, Nat.succ_sub_succ_eq_sub]
        congr 1
        exact ih xs h (Nat.le_of_succ_le_succ hle)

private lemma list_all_take_step {α : Type*} {p : α → Bool} {xs : List α} {lo hi : ℕ}
    (hlo : (xs.take lo).all p = true)
    (hstep : ((xs.drop lo).take (hi - lo)).all p = true) (hle : lo ≤ hi) :
    (xs.take hi).all p = true := by
  rw [list_take_split xs lo hi hle, List.all_append, Bool.and_eq_true]
  exact ⟨hlo, hstep⟩

private lemma advanceAll_singleton (r : ℕ) (a : RankState) (c : StepCert) (out : List RankState)
    (h : advanceState r a c = some out) : advanceAll r [a] [c] = some out := by
  simp [advanceAll, h]

private lemma advanceAll_append {r : ℕ} {xs1 xs2 : List RankState} {cs1 cs2 : List StepCert}
    {ys1 ys2 : List RankState} (hlen : xs1.length = cs1.length)
    (h1 : advanceAll r xs1 cs1 = some ys1) (h2 : advanceAll r xs2 cs2 = some ys2) :
    advanceAll r (xs1 ++ xs2) (cs1 ++ cs2) = some (ys1 ++ ys2) := by
  simp only [advanceAll] at h1 h2 ⊢
  cases hck1 : (xs1.length != cs1.length)
  · cases hck2 : (xs2.length != cs2.length)
    · have hlen2 : xs2.length = cs2.length := by simpa using hck2
      have hlen12 : ((xs1 ++ xs2).length != (cs1 ++ cs2).length) = false := by
        simp [hlen, hlen2]
      simp only [hck1, Bool.false_eq_true, ↓reduceIte] at h1
      simp only [hck2, Bool.false_eq_true, ↓reduceIte] at h2
      simp only [hlen12, Bool.false_eq_true, ↓reduceIte]
      cases hm1 : (xs1.zip cs1).mapM (fun p => advanceState r p.1 p.2) with
      | none => simp [hm1] at h1
      | some l1 =>
        cases hm2 : (xs2.zip cs2).mapM (fun p => advanceState r p.1 p.2) with
        | none => simp [hm2] at h2
        | some l2 =>
          simp only [hm1] at h1
          simp only [hm2] at h2
          dsimp only [Bind.bind, Option.bind, Pure.pure] at h1 h2
          injection h1 with h1'
          injection h2 with h2'
          rw [List.zip_append hlen, List.mapM_append, hm1, hm2]
          simp [← h1', ← h2']
    · simp [hck2] at h2
  · simp [hck1] at h1

private lemma wCheckSubtree_sound {st : RankState} {wst : WRankState}
    (hm : WStateMatch st wst) (c3 : StepCert) (c4g : List StepCert)
    (hc : wCheckSubtree wst c3 c4g = true) :
    ∃ outs3 outs4, advanceState 3 st c3 = some outs3 ∧
      advanceAll 4 outs3 c4g = some outs4 ∧ outs4.all checkRank5Kill = true := by
  simp only [wCheckSubtree] at hc
  cases ha3 : wAdvanceState 3 wst c3 with
  | none => simp [ha3] at hc
  | some wouts3 =>
    simp only [ha3, Bool.and_eq_true] at hc
    have ⟨outs3, houts3, hfm3⟩ := wAdvanceState_sound hm c3 ha3
    have h4 : ∀ {os : List RankState} {wos : List WRankState} {cs : List StepCert},
        List.Forall₂ WStateMatch os wos → wos.length = cs.length →
        (wos.zip cs).all (fun (s, c) => wAdvanceLast 4 s c) = true →
        ∃ outs4, advanceAll 4 os cs = some outs4 ∧ outs4.all checkRank5Kill = true := by
      intro os wos cs hfm hlen hall
      induction hfm generalizing cs with
      | nil =>
        cases cs <;> simp at hlen
        exact ⟨[], by simp [advanceAll], rfl⟩
      | cons hm0 _ ih =>
        cases cs with
        | nil => simp at hlen
        | cons c cs =>
          simp only [List.length_cons, Nat.succ.injEq] at hlen
          simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at hall
          have ⟨out0, hout0, hk0⟩ := wAdvanceLast_sound hm0 c hall.1
          have ⟨orest, horest, hkrest⟩ := ih hlen hall.2
          have hal := advanceAll_singleton 4 _ c out0 hout0
          have hcat := advanceAll_append (r := 4) rfl hal horest
          exact ⟨out0 ++ orest, by simpa using hcat, by simp [hk0, hkrest]⟩
    have hlen3 : wouts3.length = c4g.length := by simpa using hc.1
    have ⟨outs4, houts4, hkill4⟩ := h4 hfm3 hlen3 hc.2
    exact ⟨outs3, outs4, houts3, houts4, hkill4⟩

private lemma wCheckAllSubtrees_sound {sts : List RankState} {wsts : List WRankState}
    (hm : List.Forall₂ WStateMatch sts wsts) (c3s : List StepCert) (c4gs : List (List StepCert))
    (hlen1 : wsts.length = c3s.length) (hlen2 : c3s.length = c4gs.length)
    (hall : (wsts.zip (c3s.zip c4gs)).all (fun p => wCheckSubtree p.1 p.2.1 p.2.2) = true) :
    ∃ s3 s4, advanceAll 3 sts c3s = some s3 ∧
      advanceAll 4 s3 c4gs.flatten = some s4 ∧ s4.all checkRank5Kill = true := by
  induction hm generalizing c3s c4gs with
  | nil =>
    cases c3s <;> cases c4gs <;> simp at hlen1 hlen2
    exact ⟨[], [], by simp [advanceAll], by simp [advanceAll], rfl⟩
  | cons hm0 _ ih =>
    cases c3s with
    | nil => simp at hlen1
    | cons c3 c3s =>
      cases c4gs with
      | nil => simp at hlen2
      | cons c4g c4gs =>
        simp only [List.length_cons, Nat.succ.injEq] at hlen1 hlen2
        simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at hall
        have ⟨outs3, outs4, h3, h4, hk4⟩ := wCheckSubtree_sound hm0 c3 c4g hall.1
        have ⟨s3', s4', hs3', hs4', hk4'⟩ := ih c3s c4gs hlen1 hlen2 hall.2
        have hal3 := advanceAll_singleton 3 _ c3 outs3 h3
        have hcat3 := advanceAll_append (r := 3) rfl hal3 hs3'
        have hlen_o3 : outs3.length = c4g.length := by
          simp only [advanceAll] at h4
          split at h4
          · simp at h4
          · rename_i hne; simpa using hne
        have hcat4 := advanceAll_append hlen_o3 h4 hs4'
        exact ⟨outs3 ++ s3', outs4 ++ s4', by simpa using hcat3, by simpa using hcat4, by simp [hk4, hk4']⟩

private theorem chunked_runChain_sound (init : RankState) (c2 c3s : List StepCert)
    (counts : List ℕ) (c4 : List StepCert)
    (hsum : counts.sum = c4.length)
    (hhdr : wCheckHeader init c2 c3s (groupByCounts counts c4) = true)
    (hall : ∀ s2, wAdvanceAll 2 [toWRankState init] c2 = some s2 →
      ((s2.zip (c3s.zip (groupByCounts counts c4))).all
        fun p => wCheckSubtree p.1 p.2.1 p.2.2) = true) :
    runChain init c2 c3s c4 = true := by
  simp only [wCheckHeader] at hhdr
  cases ha2 : wAdvanceAll 2 [toWRankState init] c2 with
  | none => simp [ha2] at hhdr
  | some ws2 =>
    simp only [ha2, Bool.and_eq_true, beq_iff_eq] at hhdr
    have ⟨s2, hs2, hfm2⟩ := wAdvanceAll_sound (List.Forall₂.cons (toWRankState_match init) .nil) c2 ha2
    have hall2 := hall ws2 ha2
    have ⟨s3, s4, hs3, hs4, hk4⟩ :=
      wCheckAllSubtrees_sound hfm2 c3s (groupByCounts counts c4) hhdr.1 hhdr.2 hall2
    rw [groupByCounts_flatten counts c4 hsum] at hs4
    simp only [runChain, hs2, hs3, hs4, hk4]

end FastCertificateChecker


section Certificates

private def certsJ0R2 : List StepCert := [
  { qPruned := [([.b, .a, .a], [14, 1, 9], [0, 7]), ([.a, .b, .a], [17, 9], [0, 7])], qBranches := [.expand [([.b, .a, .a], [(0, [0, 9], [2, 7])]), ([.b, .b, .a, .a], []), ([.a, .a], [(1, [1, 7], [2, 0]), (2, [1, 0, 16], [2, 14, 1]), (3, [1, 0], [2, 14])]), ([.a, .b, .a], [])], .expand [([.b, .a, .a], [(0, [0, 10], [3, 8])]), ([.b, .b, .a, .a], []), ([.a, .b, .a], [(0, [7, 17], [0, 13, 2])])], .expand [([.b, .a, .a], [(0, [0, 10], [3, 8])]), ([.b, .b, .a, .a], []), ([.a, .a], []), ([.a, .b, .a], [(0, [7, 17], [0, 13, 2])])], .fail [0, 17] [1, 2]] }
]

private def certsJ0R3 : List StepCert := [
  { qPruned := [([.a, .a, .a], [18, 9], [0, 7]), ([.b, .a, .a, .a], [0], [14, 2]), ([.a, .a, .b, .a], [0], [18, 1])], qBranches := [.expand [([.b, .a, .a, .a], []), ([.b, .b, .a, .a, .a], []), ([.a, .a, .a], [(1, [1, 9], [2, 0]), (2, [1, 9, 16], [2, 0, 1]), (3, [9, 0], [10, 14])]), ([.a, .b, .a, .a], [])], .expand [([.b, .a, .a, .a], []), ([.b, .b, .a, .a, .a], []), ([.a, .a, .a], [(1, [2, 10], [3, 0]), (2, [2, 10, 17], [3, 0, 2]), (3, [10, 0], [11, 15])])], .expand [([.b, .a, .a, .a], []), ([.b, .b, .a, .a, .a], []), ([.a, .b, .a, .a], [(0, [0, 14], [7, 0]), (1, [2, 14, 17], [4, 0, 2]), (2, [4, 0, 17], [2, 14, 15, 2])])], .expand [([.b, .a, .a, .a], []), ([.b, .b, .a, .a, .a], [])]] },
  { qPruned := [([.a, .a, .a], [18, 9], [0, 7]), ([.b, .a, .a, .a], [0], [14, 2]), ([.a, .a, .b, .a], [0], [18, 1])], qBranches := [.expand [([.b, .a, .a, .a], []), ([.b, .b, .a, .a, .a], []), ([.a, .a, .a], [(1, [1, 9], [2, 0]), (2, [1, 9, 16], [2, 0, 1]), (3, [9, 0], [10, 14])]), ([.a, .b, .a, .b, .a], []), ([.a, .b, .a, .a], []), ([.a, .b, .a, .b, .b, .a], [])], .expand [([.b, .a, .a, .a], []), ([.b, .b, .a, .a, .a], []), ([.a, .a, .a], [(1, [2, 10], [3, 0]), (2, [2, 10, 17], [3, 0, 2]), (3, [10, 0], [11, 15])]), ([.a, .b, .a, .b, .a], []), ([.a, .b, .a, .b, .b, .a], [])], .expand [([.b, .a, .a, .a], []), ([.b, .b, .a, .a, .a], []), ([.a, .b, .a, .b, .a], []), ([.a, .b, .a, .a], [(0, [0, 14], [7, 0]), (1, [2, 14, 17], [4, 0, 2]), (2, [4, 0, 17], [2, 14, 15, 2])]), ([.a, .b, .a, .b, .b, .a], [])], .expand [([.b, .a, .a, .a], []), ([.b, .b, .a, .a, .a], []), ([.a, .b, .a, .b, .a], []), ([.a, .b, .a, .b, .b, .a], [])]] },
  { qPruned := [([.a, .a, .a], [18, 9], [0, 7]), ([.b, .a, .a, .a], [0], [14, 2]), ([.a, .a, .b, .a], [0], [18, 1])], qBranches := [.expand [([.b, .a, .a, .a], []), ([.b, .b, .a, .a, .a], []), ([.a, .a, .a], [(1, [1, 9], [2, 0]), (2, [1, 9, 16], [2, 0, 1]), (3, [9, 0], [10, 14])]), ([.b, .a, .a, .b, .a], []), ([.a, .b, .a, .a], []), ([.b, .a, .a, .b, .b, .a], [])], .expand [([.b, .a, .a, .a], []), ([.b, .b, .a, .a, .a], []), ([.a, .a, .a], [(1, [2, 10], [3, 0]), (2, [2, 10, 17], [3, 0, 2]), (3, [10, 0], [11, 15])]), ([.b, .a, .a, .b, .a], []), ([.b, .a, .a, .b, .b, .a], [])], .expand [([.b, .a, .a, .a], []), ([.b, .b, .a, .a, .a], []), ([.b, .a, .a, .b, .a], []), ([.a, .b, .a, .a], [(0, [0, 14], [7, 0]), (1, [2, 14, 17], [4, 0, 2]), (2, [4, 0, 17], [2, 14, 15, 2])]), ([.b, .a, .a, .b, .b, .a], [])], .expand [([.b, .a, .a, .a], []), ([.b, .b, .a, .a, .a], []), ([.b, .a, .a, .b, .a], []), ([.b, .a, .a, .b, .b, .a], [])]] },
  { qPruned := [([.a, .a, .a], [18, 9], [0, 7]), ([.b, .a, .a, .a], [0], [14, 2]), ([.a, .a, .b, .a], [0], [18, 1])], qBranches := [.expand [([.b, .a, .a, .a], []), ([.b, .b, .a, .a, .a], []), ([.a, .a, .a], [(1, [1, 9], [2, 0]), (2, [1, 9, 16], [2, 0, 1]), (3, [9, 0], [10, 14])]), ([.b, .a, .a, .b, .a], []), ([.a, .b, .a, .b, .a], []), ([.a, .b, .a, .a], []), ([.b, .a, .a, .b, .b, .a], []), ([.a, .b, .a, .b, .b, .a], [])], .expand [([.b, .a, .a, .a], []), ([.b, .b, .a, .a, .a], []), ([.a, .a, .a], [(1, [2, 10], [3, 0]), (2, [2, 10, 17], [3, 0, 2]), (3, [10, 0], [11, 15])]), ([.b, .a, .a, .b, .a], []), ([.a, .b, .a, .b, .a], []), ([.b, .a, .a, .b, .b, .a], []), ([.a, .b, .a, .b, .b, .a], [])], .expand [([.b, .a, .a, .a], []), ([.b, .b, .a, .a, .a], []), ([.b, .a, .a, .b, .a], []), ([.a, .b, .a, .b, .a], []), ([.a, .b, .a, .a], [(0, [0, 14], [7, 0]), (1, [2, 14, 17], [4, 0, 2]), (2, [4, 0, 17], [2, 14, 15, 2])]), ([.b, .a, .a, .b, .b, .a], []), ([.a, .b, .a, .b, .b, .a], [])], .expand [([.b, .a, .a, .a], []), ([.b, .b, .a, .a, .a], []), ([.b, .a, .a, .b, .a], []), ([.a, .b, .a, .b, .a], []), ([.b, .a, .a, .b, .b, .a], []), ([.a, .b, .a, .b, .b, .a], [])]] },
  { qPruned := [([.b, .a, .a, .a], [0], [14, 2]), ([.a, .a, .b, .a], [18, 9], [0, 7])], qBranches := [.expand [([.b, .a, .a, .a], []), ([.b, .b, .a, .a, .a], []), ([.a, .a, .a], [(1, [1, 9], [2, 0]), (2, [10, 18], [9, 0, 19]), (3, [9, 0], [10, 14])]), ([.a, .b, .a, .a], []), ([.a, .a, .b, .a], [])], .expand [([.b, .a, .a, .a], []), ([.b, .b, .a, .a, .a], []), ([.a, .b, .a, .a], [(0, [0, 14], [7, 0]), (1, [2, 14, 17], [4, 0, 2]), (2, [2, 14, 1], [4, 0, 3])]), ([.a, .a, .b, .a], [])], .expand [([.b, .a, .a, .a], []), ([.b, .b, .a, .a, .a], []), ([.a, .a, .a], [(1, [2, 10], [3, 0]), (2, [11, 19], [10, 0, 20]), (3, [10, 0], [11, 15])]), ([.a, .b, .a, .a], []), ([.a, .a, .b, .a], [])], .expand [([.b, .a, .a, .a], []), ([.b, .b, .a, .a, .a], []), ([.a, .a, .a], []), ([.a, .b, .a, .a], [(0, [0, 14], [7, 0]), (1, [2, 14, 17], [4, 0, 2]), (2, [2, 14, 19], [4, 0, 20])]), ([.a, .a, .b, .a], [])], .expand [([.b, .a, .a, .a], []), ([.b, .b, .a, .a, .a], []), ([.a, .b, .a, .a], []), ([.a, .a, .b, .a], [(0, [3, 0], [4, 3]), (1, [4, 3, 18], [3, 0, 3]), (2, [4, 3, 1], [3, 0, 4])])], .fail [0, 17] [1, 2], .expand [([.b, .a, .a, .a], []), ([.b, .b, .a, .a, .a], []), ([.a, .a, .a], []), ([.a, .b, .a, .a], []), ([.a, .a, .b, .a], [(0, [3, 0], [4, 3]), (1, [4, 3, 18], [3, 0, 3]), (2, [4, 3, 20], [3, 0, 21])])], .fail [0, 18] [2, 3]] },
  { qPruned := [([.b, .a, .a, .a], [0], [14, 2]), ([.a, .a, .b, .a], [18, 9], [0, 7])], qBranches := [.expand [([.b, .a, .a, .a], []), ([.b, .b, .a, .a, .a], []), ([.a, .a, .a], [(1, [1, 9], [2, 0]), (2, [10, 18], [9, 0, 19]), (3, [9, 0], [10, 14])]), ([.a, .b, .a, .b, .a], []), ([.a, .b, .a, .a], []), ([.a, .a, .b, .a], []), ([.a, .b, .a, .b, .b, .a], [])], .expand [([.b, .a, .a, .a], []), ([.b, .b, .a, .a, .a], []), ([.a, .b, .a, .b, .a], []), ([.a, .b, .a, .a], [(0, [0, 14], [7, 0]), (1, [2, 14, 17], [4, 0, 2]), (2, [2, 14, 1], [4, 0, 3])]), ([.a, .a, .b, .a], []), ([.a, .b, .a, .b, .b, .a], [])], .expand [([.b, .a, .a, .a], []), ([.b, .b, .a, .a, .a], []), ([.a, .a, .a], [(1, [2, 10], [3, 0]), (2, [11, 19], [10, 0, 20]), (3, [10, 0], [11, 15])]), ([.a, .b, .a, .b, .a], []), ([.a, .b, .a, .a], []), ([.a, .a, .b, .a], []), ([.a, .b, .a, .b, .b, .a], [])], .expand [([.b, .a, .a, .a], []), ([.b, .b, .a, .a, .a], []), ([.a, .a, .a], []), ([.a, .b, .a, .b, .a], []), ([.a, .b, .a, .a], [(0, [0, 14], [7, 0]), (1, [2, 14, 17], [4, 0, 2]), (2, [2, 14, 19], [4, 0, 20])]), ([.a, .a, .b, .a], []), ([.a, .b, .a, .b, .b, .a], [])], .expand [([.b, .a, .a, .a], []), ([.b, .b, .a, .a, .a], []), ([.a, .b, .a, .b, .a], []), ([.a, .b, .a, .a], []), ([.a, .a, .b, .a], [(0, [3, 0], [4, 3]), (1, [4, 3, 18], [3, 0, 3]), (2, [4, 3, 1], [3, 0, 4])]), ([.a, .b, .a, .b, .b, .a], [])], .fail [0, 17] [1, 2], .expand [([.b, .a, .a, .a], []), ([.b, .b, .a, .a, .a], []), ([.a, .a, .a], []), ([.a, .b, .a, .b, .a], []), ([.a, .b, .a, .a], []), ([.a, .a, .b, .a], [(0, [3, 0], [4, 3]), (1, [4, 3, 18], [3, 0, 3]), (2, [4, 3, 20], [3, 0, 21])]), ([.a, .b, .a, .b, .b, .a], [])], .fail [0, 18] [2, 3]] },
  { qPruned := [([.b, .a, .a, .a], [0], [14, 2]), ([.a, .a, .b, .a], [18, 9], [0, 7])], qBranches := [.expand [([.b, .a, .a, .a], []), ([.b, .b, .a, .a, .a], []), ([.b, .a, .a, .b, .a], []), ([.a, .a, .a], [(1, [1, 9], [2, 0]), (2, [1, 9, 16], [2, 0, 1]), (3, [9, 0], [10, 14])]), ([.a, .b, .a, .a], []), ([.b, .a, .a, .b, .b, .a], []), ([.a, .a, .b, .a], [])], .expand [([.b, .a, .a, .a], []), ([.b, .b, .a, .a, .a], []), ([.b, .a, .a, .b, .a], []), ([.a, .b, .a, .a], [(0, [0, 14], [7, 0]), (1, [2, 14, 17], [4, 0, 2]), (2, [2, 14, 1], [4, 0, 3])]), ([.b, .a, .a, .b, .b, .a], []), ([.a, .a, .b, .a], [])], .expand [([.b, .a, .a, .a], []), ([.b, .b, .a, .a, .a], []), ([.b, .a, .a, .b, .a], []), ([.a, .a, .a], [(1, [2, 10], [3, 0]), (2, [2, 10, 17], [3, 0, 2]), (3, [10, 0], [11, 15])]), ([.a, .b, .a, .a], []), ([.b, .a, .a, .b, .b, .a], []), ([.a, .a, .b, .a], [])], .expand [([.b, .a, .a, .a], []), ([.b, .b, .a, .a, .a], []), ([.b, .a, .a, .b, .a], []), ([.a, .a, .a], []), ([.a, .b, .a, .a], [(0, [0, 14], [7, 0]), (1, [2, 14, 17], [4, 0, 2]), (2, [4, 0, 17], [2, 14, 15, 2])]), ([.b, .a, .a, .b, .b, .a], []), ([.a, .a, .b, .a], [])], .expand [([.b, .a, .a, .a], []), ([.b, .b, .a, .a, .a], []), ([.b, .a, .a, .b, .a], []), ([.a, .b, .a, .a], []), ([.b, .a, .a, .b, .b, .a], []), ([.a, .a, .b, .a], [(0, [3, 0], [4, 3]), (1, [4, 3, 18], [3, 0, 3]), (2, [4, 3, 1], [3, 0, 4])])], .fail [0, 17] [1, 2], .expand [([.b, .a, .a, .a], []), ([.b, .b, .a, .a, .a], []), ([.b, .a, .a, .b, .a], []), ([.a, .a, .a], []), ([.a, .b, .a, .a], []), ([.b, .a, .a, .b, .b, .a], []), ([.a, .a, .b, .a], [(0, [3, 0], [4, 3]), (1, [4, 3, 18], [3, 0, 3]), (2, [3, 0, 18], [4, 3, 16, 3])])], .fail [0, 18] [2, 3]] },
  { qPruned := [([.b, .a, .a, .a], [0], [14, 2]), ([.a, .a, .b, .a], [18, 9], [0, 7])], qBranches := [.expand [([.b, .a, .a, .a], []), ([.b, .b, .a, .a, .a], []), ([.b, .a, .a, .b, .a], []), ([.a, .a, .a], [(1, [1, 9], [2, 0]), (2, [1, 9, 16], [2, 0, 1]), (3, [9, 0], [10, 14])]), ([.a, .b, .a, .b, .a], []), ([.a, .b, .a, .a], []), ([.b, .a, .a, .b, .b, .a], []), ([.a, .a, .b, .a], []), ([.a, .b, .a, .b, .b, .a], [])], .expand [([.b, .a, .a, .a], []), ([.b, .b, .a, .a, .a], []), ([.b, .a, .a, .b, .a], []), ([.a, .b, .a, .b, .a], []), ([.a, .b, .a, .a], [(0, [0, 14], [7, 0]), (1, [2, 14, 17], [4, 0, 2]), (2, [2, 14, 1], [4, 0, 3])]), ([.b, .a, .a, .b, .b, .a], []), ([.a, .a, .b, .a], []), ([.a, .b, .a, .b, .b, .a], [])], .expand [([.b, .a, .a, .a], []), ([.b, .b, .a, .a, .a], []), ([.b, .a, .a, .b, .a], []), ([.a, .a, .a], [(1, [2, 10], [3, 0]), (2, [2, 10, 17], [3, 0, 2]), (3, [10, 0], [11, 15])]), ([.a, .b, .a, .b, .a], []), ([.a, .b, .a, .a], []), ([.b, .a, .a, .b, .b, .a], []), ([.a, .a, .b, .a], []), ([.a, .b, .a, .b, .b, .a], [])], .expand [([.b, .a, .a, .a], []), ([.b, .b, .a, .a, .a], []), ([.b, .a, .a, .b, .a], []), ([.a, .a, .a], []), ([.a, .b, .a, .b, .a], []), ([.a, .b, .a, .a], [(0, [0, 14], [7, 0]), (1, [2, 14, 17], [4, 0, 2]), (2, [4, 0, 17], [2, 14, 15, 2])]), ([.b, .a, .a, .b, .b, .a], []), ([.a, .a, .b, .a], []), ([.a, .b, .a, .b, .b, .a], [])], .expand [([.b, .a, .a, .a], []), ([.b, .b, .a, .a, .a], []), ([.b, .a, .a, .b, .a], []), ([.a, .b, .a, .b, .a], []), ([.a, .b, .a, .a], []), ([.b, .a, .a, .b, .b, .a], []), ([.a, .a, .b, .a], [(0, [3, 0], [4, 3]), (1, [4, 3, 18], [3, 0, 3]), (2, [4, 3, 1], [3, 0, 4])]), ([.a, .b, .a, .b, .b, .a], [])], .fail [0, 17] [1, 2], .expand [([.b, .a, .a, .a], []), ([.b, .b, .a, .a, .a], []), ([.b, .a, .a, .b, .a], []), ([.a, .a, .a], []), ([.a, .b, .a, .b, .a], []), ([.a, .b, .a, .a], []), ([.b, .a, .a, .b, .b, .a], []), ([.a, .a, .b, .a], [(0, [3, 0], [4, 3]), (1, [4, 3, 18], [3, 0, 3]), (2, [3, 0, 18], [4, 3, 16, 3])]), ([.a, .b, .a, .b, .b, .a], [])], .fail [0, 18] [2, 3]] }
]

private def certsJ0R4 : List StepCert := [
  { qPruned := [([.a, .a, .a, .a], [14, 12], [0, 9]), ([.b, .a, .a, .a, .a], [14, 2, 9], [0, 7]), ([.a, .b, .a, .a, .a], [22, 9], [0, 7]), ([.a, .a, .b, .a, .a], [18, 1, 9], [0, 7]), ([.a, .a, .a, .b, .a], [23, 9], [0, 7]), ([.a, .a, .a, .a, .b], [0], [14, 7])], qBranches := [.expand [([.b, .a, .a, .b, .a, .a], []), ([.b, .a, .a, .a, .a], [(0, [0, 10], [3, 2])]), ([.b, .b, .a, .a, .b, .a, .a], []), ([.b, .b, .a, .a, .a, .a], []), ([.a, .a, .a, .a], []), ([.a, .b, .a, .b, .a, .a], []), ([.a, .b, .a, .a, .a], [(0, [0, 10], [5, 2])])]] },
  { qPruned := [([.a, .a, .a, .a], [14, 12], [0, 9]), ([.b, .a, .a, .a, .a], [14, 2, 9], [0, 7]), ([.a, .b, .a, .a, .a], [22, 9], [0, 7]), ([.a, .a, .b, .a, .a], [18, 1, 9], [0, 7]), ([.a, .a, .a, .b, .a], [23, 9], [0, 7]), ([.a, .a, .a, .a, .b], [0], [14, 7])], qBranches := [.expand [([.b, .a, .a, .b, .a, .a], []), ([.b, .a, .a, .a, .a], [(0, [0, 10], [3, 2])]), ([.b, .b, .a, .a, .b, .a, .a], []), ([.a, .a, .a, .a], []), ([.b, .b, .a, .a, .a, .a], []), ([.a, .b, .a, .b, .a, .a], []), ([.a, .b, .a, .a, .a], [(0, [0, 10], [5, 2])]), ([.b, .b, .a, .a, .a, .b, .a], [])]] },
  { qPruned := [([.a, .a, .a, .a], [14, 12], [0, 9]), ([.b, .a, .a, .a, .a], [14, 2, 9], [0, 7]), ([.a, .b, .a, .a, .a], [23, 9], [0, 7]), ([.a, .a, .b, .a, .a], [18, 1, 9], [0, 7]), ([.a, .a, .a, .b, .a], [24, 9], [0, 7]), ([.a, .a, .a, .a, .b], [0], [14, 7])], qBranches := [.expand [([.b, .a, .a, .b, .a, .a], []), ([.b, .a, .a, .a, .a], [(0, [0, 10], [3, 2])]), ([.b, .b, .a, .a, .b, .a, .a], []), ([.b, .b, .a, .a, .a, .a], []), ([.a, .a, .a, .a], []), ([.a, .b, .a, .b, .a, .a], []), ([.a, .b, .a, .a, .a], [(0, [0, 10], [5, 2])]), ([.a, .b, .a, .b, .b, .a, .a], []), ([.a, .b, .a, .b, .a, .b, .a], [])]] },
  { qPruned := [([.a, .a, .a, .a], [14, 12], [0, 9]), ([.b, .a, .a, .a, .a], [14, 2, 9], [0, 7]), ([.a, .b, .a, .a, .a], [23, 9], [0, 7]), ([.a, .a, .b, .a, .a], [18, 1, 9], [0, 7]), ([.a, .a, .a, .b, .a], [18, 27], [0, 25]), ([.a, .a, .a, .a, .b], [0], [14, 7])], qBranches := [.expand [([.b, .a, .a, .b, .a, .a], []), ([.b, .a, .a, .a, .a], [(0, [0, 10], [3, 2])]), ([.b, .b, .a, .a, .b, .a, .a], []), ([.a, .a, .a, .a], []), ([.b, .b, .a, .a, .a, .a], []), ([.a, .b, .a, .b, .a, .a], []), ([.a, .b, .a, .a, .a], [(0, [0, 10], [5, 2])]), ([.a, .b, .a, .b, .b, .a, .a], []), ([.b, .b, .a, .a, .a, .b, .a], []), ([.a, .b, .a, .b, .a, .b, .a], [])]] },
  { qPruned := [([.a, .a, .a, .a], [14, 12], [0, 9]), ([.b, .a, .a, .a, .a], [14, 2, 9], [0, 7]), ([.a, .b, .a, .a, .a], [23, 9], [0, 7]), ([.a, .a, .b, .a, .a], [18, 1, 9], [0, 7]), ([.a, .a, .a, .b, .a], [24, 9], [0, 7]), ([.a, .a, .a, .a, .b], [0], [14, 7])], qBranches := [.expand [([.b, .a, .a, .b, .a, .a], []), ([.b, .a, .a, .a, .a], [(0, [0, 10], [3, 2])]), ([.b, .b, .a, .a, .b, .a, .a], []), ([.b, .b, .a, .a, .a, .a], []), ([.a, .a, .a, .a], []), ([.a, .b, .a, .b, .a, .a], []), ([.a, .b, .a, .a, .a], [(0, [0, 10], [5, 2])]), ([.b, .a, .a, .b, .b, .a, .a], []), ([.b, .a, .a, .b, .a, .b, .a], [])]] },
  { qPruned := [([.a, .a, .a, .a], [14, 12], [0, 9]), ([.b, .a, .a, .a, .a], [14, 2, 9], [0, 7]), ([.a, .b, .a, .a, .a], [23, 9], [0, 7]), ([.a, .a, .b, .a, .a], [18, 27], [0, 25]), ([.a, .a, .a, .b, .a], [24, 9], [0, 7]), ([.a, .a, .a, .a, .b], [0], [14, 7])], qBranches := [.expand [([.b, .a, .a, .b, .a, .a], []), ([.b, .a, .a, .a, .a], [(0, [0, 10], [3, 2])]), ([.b, .b, .a, .a, .b, .a, .a], []), ([.a, .a, .a, .a], []), ([.b, .b, .a, .a, .a, .a], []), ([.a, .b, .a, .b, .a, .a], []), ([.a, .b, .a, .a, .a], [(0, [0, 10], [5, 2])]), ([.b, .a, .a, .b, .b, .a, .a], []), ([.b, .b, .a, .a, .a, .b, .a], []), ([.b, .a, .a, .b, .a, .b, .a], [])]] },
  { qPruned := [([.a, .a, .a, .a], [14, 12], [0, 9]), ([.b, .a, .a, .a, .a], [14, 2, 9], [0, 7]), ([.a, .b, .a, .a, .a], [24, 9], [0, 7]), ([.a, .a, .b, .a, .a], [18, 1, 9], [0, 7]), ([.a, .a, .a, .b, .a], [25, 9], [0, 7]), ([.a, .a, .a, .a, .b], [0], [14, 7])], qBranches := [.expand [([.b, .a, .a, .b, .a, .a], []), ([.b, .a, .a, .a, .a], [(0, [0, 10], [3, 2])]), ([.b, .b, .a, .a, .b, .a, .a], []), ([.b, .b, .a, .a, .a, .a], []), ([.a, .a, .a, .a], []), ([.a, .b, .a, .b, .a, .a], []), ([.a, .b, .a, .a, .a], [(0, [0, 10], [5, 2])]), ([.b, .a, .a, .b, .b, .a, .a], []), ([.a, .b, .a, .b, .b, .a, .a], []), ([.b, .a, .a, .b, .a, .b, .a], []), ([.a, .b, .a, .b, .a, .b, .a], [])]] },
  { qPruned := [([.a, .a, .a, .a], [14, 12], [0, 9]), ([.b, .a, .a, .a, .a], [14, 2, 9], [0, 7]), ([.a, .b, .a, .a, .a], [24, 9], [0, 7]), ([.a, .a, .b, .a, .a], [18, 28], [0, 26]), ([.a, .a, .a, .b, .a], [18, 30], [0, 26]), ([.a, .a, .a, .a, .b], [0], [14, 7])], qBranches := [.expand [([.b, .a, .a, .b, .a, .a], []), ([.b, .a, .a, .a, .a], [(0, [0, 10], [3, 2])]), ([.b, .b, .a, .a, .b, .a, .a], []), ([.a, .a, .a, .a], []), ([.b, .b, .a, .a, .a, .a], []), ([.a, .b, .a, .b, .a, .a], []), ([.a, .b, .a, .a, .a], [(0, [0, 10], [5, 2])]), ([.b, .a, .a, .b, .b, .a, .a], []), ([.a, .b, .a, .b, .b, .a, .a], []), ([.b, .b, .a, .a, .a, .b, .a], []), ([.b, .a, .a, .b, .a, .b, .a], []), ([.a, .b, .a, .b, .a, .b, .a], [])]] }
]

private def certsJ1R2 : List StepCert := [
  { qPruned := [([.b, .a, .a], [14, 1, 9], [0, 7]), ([.a, .b, .a], [17, 9], [0, 7])], qBranches := [.expand [([.b, .a, .a], [(0, [0, 9], [2, 7])]), ([.a, .a], [(1, [1, 7], [2, 0]), (2, [1, 0, 17], [2, 14, 16]), (3, [1, 0], [2, 14])]), ([.b, .b, .a, .a], []), ([.a, .b, .a], []), ([.b, .b, .a, .b, .a], [])], .expand [([.b, .a, .a], [(0, [0, 10], [3, 8])]), ([.b, .b, .a, .a], []), ([.a, .b, .a], [(0, [7, 18], [0, 13, 17])]), ([.b, .b, .a, .b, .a], [])], .expand [([.b, .a, .a], [(0, [0, 10], [3, 8])]), ([.a, .a], []), ([.b, .b, .a, .a], []), ([.a, .b, .a], [(0, [7, 18], [0, 13, 17])]), ([.b, .b, .a, .b, .a], [])], .fail [0, 18] [1, 17]] }
]

private def certsJ1R3 : List StepCert := [
  { qPruned := [([.a, .a, .a], [19, 9], [0, 7]), ([.b, .a, .a, .a], [0], [14, 2]), ([.a, .a, .b, .a], [0], [19, 1])], qBranches := [.expand [([.b, .a, .a, .a], []), ([.a, .a, .a], [(1, [1, 9], [2, 0]), (2, [10, 18], [9, 0, 22]), (3, [9, 0], [10, 14])]), ([.b, .b, .a, .a, .a], []), ([.a, .b, .a, .a], []), ([.b, .b, .a, .b, .a, .a], [])], .expand [([.b, .a, .a, .a], []), ([.a, .a, .a], [(1, [2, 10], [3, 0]), (2, [11, 19], [10, 0, 23]), (3, [10, 0], [11, 15])]), ([.b, .b, .a, .a, .a], []), ([.b, .b, .a, .b, .a, .a], [])], .expand [([.b, .a, .a, .a], []), ([.b, .b, .a, .a, .a], []), ([.a, .b, .a, .a], [(0, [0, 14], [7, 0]), (1, [2, 14, 18], [4, 0, 17]), (2, [2, 14, 19], [4, 0, 23])]), ([.b, .b, .a, .b, .a, .a], [])], .expand [([.b, .a, .a, .a], []), ([.b, .b, .a, .a, .a], []), ([.b, .b, .a, .b, .a, .a], [])]] },
  { qPruned := [([.a, .a, .a], [19, 9], [0, 7]), ([.b, .a, .a, .a], [0], [14, 2]), ([.a, .a, .b, .a], [0], [19, 1])], qBranches := [.expand [([.b, .a, .a, .a], []), ([.a, .a, .a], [(1, [1, 9], [2, 0]), (2, [1, 9, 17], [2, 0, 16]), (3, [9, 0], [10, 14])]), ([.b, .b, .a, .a, .a], []), ([.a, .b, .a, .b, .a], []), ([.a, .b, .a, .a], []), ([.b, .b, .a, .b, .a, .a], []), ([.a, .b, .a, .b, .b, .a], [])], .expand [([.b, .a, .a, .a], []), ([.a, .a, .a], [(1, [2, 10], [3, 0]), (2, [2, 10, 18], [3, 0, 17]), (3, [10, 0], [11, 15])]), ([.b, .b, .a, .a, .a], []), ([.a, .b, .a, .b, .a], []), ([.b, .b, .a, .b, .a, .a], []), ([.a, .b, .a, .b, .b, .a], [])], .expand [([.b, .a, .a, .a], []), ([.b, .b, .a, .a, .a], []), ([.a, .b, .a, .b, .a], []), ([.a, .b, .a, .a], [(0, [0, 14], [7, 0]), (1, [2, 14, 18], [4, 0, 17]), (2, [4, 0, 18], [2, 14, 15, 17])]), ([.b, .b, .a, .b, .a, .a], []), ([.a, .b, .a, .b, .b, .a], [])], .expand [([.b, .a, .a, .a], []), ([.b, .b, .a, .a, .a], []), ([.a, .b, .a, .b, .a], []), ([.b, .b, .a, .b, .a, .a], []), ([.a, .b, .a, .b, .b, .a], [])]] },
  { qPruned := [([.a, .a, .a], [19, 9], [0, 7]), ([.b, .a, .a, .a], [0], [14, 2]), ([.a, .a, .b, .a], [0], [19, 1])], qBranches := [.expand [([.b, .a, .a, .a], []), ([.b, .b, .a, .a, .a], []), ([.a, .a, .a], [(1, [1, 9], [2, 0]), (2, [10, 18], [9, 0, 22]), (3, [9, 0], [10, 14])]), ([.a, .b, .a, .a], []), ([.b, .b, .a, .b, .a, .a], []), ([.b, .b, .a, .a, .b, .a], [])], .expand [([.b, .a, .a, .a], []), ([.b, .b, .a, .a, .a], []), ([.a, .a, .a], [(1, [2, 10], [3, 0]), (2, [11, 19], [10, 0, 23]), (3, [10, 0], [11, 15])]), ([.b, .b, .a, .b, .a, .a], []), ([.b, .b, .a, .a, .b, .a], [])], .expand [([.b, .a, .a, .a], []), ([.b, .b, .a, .a, .a], []), ([.a, .b, .a, .a], [(0, [0, 14], [7, 0]), (1, [2, 14, 18], [4, 0, 17]), (2, [2, 14, 19], [4, 0, 23])]), ([.b, .b, .a, .b, .a, .a], []), ([.b, .b, .a, .a, .b, .a], [])], .expand [([.b, .a, .a, .a], []), ([.b, .b, .a, .a, .a], []), ([.b, .b, .a, .b, .a, .a], []), ([.b, .b, .a, .a, .b, .a], [])]] },
  { qPruned := [([.a, .a, .a], [19, 9], [0, 7]), ([.b, .a, .a, .a], [0], [14, 2]), ([.a, .a, .b, .a], [0], [19, 1])], qBranches := [.expand [([.b, .a, .a, .a], []), ([.b, .b, .a, .a, .a], []), ([.a, .a, .a], [(1, [1, 9], [2, 0]), (2, [1, 9, 17], [2, 0, 16]), (3, [9, 0], [10, 14])]), ([.a, .b, .a, .b, .a], []), ([.a, .b, .a, .a], []), ([.b, .b, .a, .b, .a, .a], []), ([.b, .b, .a, .a, .b, .a], []), ([.a, .b, .a, .b, .b, .a], [])], .expand [([.b, .a, .a, .a], []), ([.b, .b, .a, .a, .a], []), ([.a, .a, .a], [(1, [2, 10], [3, 0]), (2, [2, 10, 18], [3, 0, 17]), (3, [10, 0], [11, 15])]), ([.a, .b, .a, .b, .a], []), ([.b, .b, .a, .b, .a, .a], []), ([.b, .b, .a, .a, .b, .a], []), ([.a, .b, .a, .b, .b, .a], [])], .expand [([.b, .a, .a, .a], []), ([.b, .b, .a, .a, .a], []), ([.a, .b, .a, .b, .a], []), ([.a, .b, .a, .a], [(0, [0, 14], [7, 0]), (1, [2, 14, 18], [4, 0, 17]), (2, [4, 0, 18], [2, 14, 15, 17])]), ([.b, .b, .a, .b, .a, .a], []), ([.b, .b, .a, .a, .b, .a], []), ([.a, .b, .a, .b, .b, .a], [])], .expand [([.b, .a, .a, .a], []), ([.b, .b, .a, .a, .a], []), ([.a, .b, .a, .b, .a], []), ([.b, .b, .a, .b, .a, .a], []), ([.b, .b, .a, .a, .b, .a], []), ([.a, .b, .a, .b, .b, .a], [])]] },
  { qPruned := [([.a, .a, .a], [19, 9], [0, 7]), ([.b, .a, .a, .a], [0], [14, 2]), ([.a, .a, .b, .a], [0], [19, 1])], qBranches := [.expand [([.b, .a, .a, .a], []), ([.a, .a, .a], [(1, [1, 9], [2, 0]), (2, [10, 18], [9, 0, 22]), (3, [9, 0], [10, 14])]), ([.b, .b, .a, .a, .a], []), ([.b, .a, .a, .b, .a], []), ([.a, .b, .a, .a], []), ([.b, .b, .a, .b, .a, .a], []), ([.b, .a, .a, .b, .b, .a], [])], .expand [([.b, .a, .a, .a], []), ([.a, .a, .a], [(1, [2, 10], [3, 0]), (2, [11, 19], [10, 0, 23]), (3, [10, 0], [11, 15])]), ([.b, .b, .a, .a, .a], []), ([.b, .a, .a, .b, .a], []), ([.b, .b, .a, .b, .a, .a], []), ([.b, .a, .a, .b, .b, .a], [])], .expand [([.b, .a, .a, .a], []), ([.b, .b, .a, .a, .a], []), ([.b, .a, .a, .b, .a], []), ([.a, .b, .a, .a], [(0, [0, 14], [7, 0]), (1, [2, 14, 18], [4, 0, 17]), (2, [2, 14, 19], [4, 0, 23])]), ([.b, .b, .a, .b, .a, .a], []), ([.b, .a, .a, .b, .b, .a], [])], .expand [([.b, .a, .a, .a], []), ([.b, .b, .a, .a, .a], []), ([.b, .a, .a, .b, .a], []), ([.b, .b, .a, .b, .a, .a], []), ([.b, .a, .a, .b, .b, .a], [])]] },
  { qPruned := [([.a, .a, .a], [19, 9], [0, 7]), ([.b, .a, .a, .a], [0], [14, 2]), ([.a, .a, .b, .a], [0], [19, 1])], qBranches := [.expand [([.b, .a, .a, .a], []), ([.a, .a, .a], [(1, [1, 9], [2, 0]), (2, [1, 9, 17], [2, 0, 16]), (3, [9, 0], [10, 14])]), ([.b, .b, .a, .a, .a], []), ([.b, .a, .a, .b, .a], []), ([.a, .b, .a, .b, .a], []), ([.a, .b, .a, .a], []), ([.b, .b, .a, .b, .a, .a], []), ([.b, .a, .a, .b, .b, .a], []), ([.a, .b, .a, .b, .b, .a], [])], .expand [([.b, .a, .a, .a], []), ([.a, .a, .a], [(1, [2, 10], [3, 0]), (2, [2, 10, 18], [3, 0, 17]), (3, [10, 0], [11, 15])]), ([.b, .b, .a, .a, .a], []), ([.b, .a, .a, .b, .a], []), ([.a, .b, .a, .b, .a], []), ([.b, .b, .a, .b, .a, .a], []), ([.b, .a, .a, .b, .b, .a], []), ([.a, .b, .a, .b, .b, .a], [])], .expand [([.b, .a, .a, .a], []), ([.b, .b, .a, .a, .a], []), ([.b, .a, .a, .b, .a], []), ([.a, .b, .a, .b, .a], []), ([.a, .b, .a, .a], [(0, [0, 14], [7, 0]), (1, [2, 14, 18], [4, 0, 17]), (2, [4, 0, 18], [2, 14, 15, 17])]), ([.b, .b, .a, .b, .a, .a], []), ([.b, .a, .a, .b, .b, .a], []), ([.a, .b, .a, .b, .b, .a], [])], .expand [([.b, .a, .a, .a], []), ([.b, .b, .a, .a, .a], []), ([.b, .a, .a, .b, .a], []), ([.a, .b, .a, .b, .a], []), ([.b, .b, .a, .b, .a, .a], []), ([.b, .a, .a, .b, .b, .a], []), ([.a, .b, .a, .b, .b, .a], [])]] },
  { qPruned := [([.a, .a, .a], [19, 9], [0, 7]), ([.b, .a, .a, .a], [0], [14, 2]), ([.a, .a, .b, .a], [0], [19, 1])], qBranches := [.expand [([.b, .a, .a, .a], []), ([.b, .b, .a, .a, .a], []), ([.a, .a, .a], [(1, [1, 9], [2, 0]), (2, [10, 18], [9, 0, 22]), (3, [9, 0], [10, 14])]), ([.b, .a, .a, .b, .a], []), ([.a, .b, .a, .a], []), ([.b, .b, .a, .b, .a, .a], []), ([.b, .a, .a, .b, .b, .a], []), ([.b, .b, .a, .a, .b, .a], [])], .expand [([.b, .a, .a, .a], []), ([.b, .b, .a, .a, .a], []), ([.a, .a, .a], [(1, [2, 10], [3, 0]), (2, [11, 19], [10, 0, 23]), (3, [10, 0], [11, 15])]), ([.b, .a, .a, .b, .a], []), ([.b, .b, .a, .b, .a, .a], []), ([.b, .a, .a, .b, .b, .a], []), ([.b, .b, .a, .a, .b, .a], [])], .expand [([.b, .a, .a, .a], []), ([.b, .b, .a, .a, .a], []), ([.b, .a, .a, .b, .a], []), ([.a, .b, .a, .a], [(0, [0, 14], [7, 0]), (1, [2, 14, 18], [4, 0, 17]), (2, [2, 14, 19], [4, 0, 23])]), ([.b, .b, .a, .b, .a, .a], []), ([.b, .a, .a, .b, .b, .a], []), ([.b, .b, .a, .a, .b, .a], [])], .expand [([.b, .a, .a, .a], []), ([.b, .b, .a, .a, .a], []), ([.b, .a, .a, .b, .a], []), ([.b, .b, .a, .b, .a, .a], []), ([.b, .a, .a, .b, .b, .a], []), ([.b, .b, .a, .a, .b, .a], [])]] },
  { qPruned := [([.a, .a, .a], [19, 9], [0, 7]), ([.b, .a, .a, .a], [0], [14, 2]), ([.a, .a, .b, .a], [0], [19, 1])], qBranches := [.expand [([.b, .a, .a, .a], []), ([.b, .b, .a, .a, .a], []), ([.a, .a, .a], [(1, [1, 9], [2, 0]), (2, [1, 9, 17], [2, 0, 16]), (3, [9, 0], [10, 14])]), ([.b, .a, .a, .b, .a], []), ([.a, .b, .a, .b, .a], []), ([.a, .b, .a, .a], []), ([.b, .b, .a, .b, .a, .a], []), ([.b, .a, .a, .b, .b, .a], []), ([.b, .b, .a, .a, .b, .a], []), ([.a, .b, .a, .b, .b, .a], [])], .expand [([.b, .a, .a, .a], []), ([.b, .b, .a, .a, .a], []), ([.a, .a, .a], [(1, [2, 10], [3, 0]), (2, [2, 10, 18], [3, 0, 17]), (3, [10, 0], [11, 15])]), ([.b, .a, .a, .b, .a], []), ([.a, .b, .a, .b, .a], []), ([.b, .b, .a, .b, .a, .a], []), ([.b, .a, .a, .b, .b, .a], []), ([.b, .b, .a, .a, .b, .a], []), ([.a, .b, .a, .b, .b, .a], [])], .expand [([.b, .a, .a, .a], []), ([.b, .b, .a, .a, .a], []), ([.b, .a, .a, .b, .a], []), ([.a, .b, .a, .b, .a], []), ([.a, .b, .a, .a], [(0, [0, 14], [7, 0]), (1, [2, 14, 18], [4, 0, 17]), (2, [4, 0, 18], [2, 14, 15, 17])]), ([.b, .b, .a, .b, .a, .a], []), ([.b, .a, .a, .b, .b, .a], []), ([.b, .b, .a, .a, .b, .a], []), ([.a, .b, .a, .b, .b, .a], [])], .expand [([.b, .a, .a, .a], []), ([.b, .b, .a, .a, .a], []), ([.b, .a, .a, .b, .a], []), ([.a, .b, .a, .b, .a], []), ([.b, .b, .a, .b, .a, .a], []), ([.b, .a, .a, .b, .b, .a], []), ([.b, .b, .a, .a, .b, .a], []), ([.a, .b, .a, .b, .b, .a], [])]] },
  { qPruned := [([.b, .a, .a, .a], [0], [14, 2]), ([.a, .a, .b, .a], [19, 9], [0, 7])], qBranches := [.expand [([.b, .a, .a, .a], []), ([.b, .b, .a, .a, .a], []), ([.a, .a, .a], [(1, [1, 9], [2, 0]), (2, [10, 18], [9, 0, 22]), (3, [9, 0], [10, 14])]), ([.a, .b, .a, .a], []), ([.b, .b, .a, .b, .a, .a], []), ([.a, .a, .b, .a], [])], .expand [([.b, .a, .a, .a], []), ([.b, .b, .a, .a, .a], []), ([.a, .b, .a, .a], [(0, [0, 14], [7, 0]), (1, [2, 14, 18], [4, 0, 17]), (2, [2, 14, 1], [4, 0, 3])]), ([.b, .b, .a, .b, .a, .a], []), ([.a, .a, .b, .a], [])], .expand [([.b, .a, .a, .a], []), ([.b, .b, .a, .a, .a], []), ([.a, .a, .a], [(1, [2, 10], [3, 0]), (2, [11, 19], [10, 0, 23]), (3, [10, 0], [11, 15])]), ([.a, .b, .a, .a], []), ([.b, .b, .a, .b, .a, .a], []), ([.a, .a, .b, .a], [])], .expand [([.b, .a, .a, .a], []), ([.b, .b, .a, .a, .a], []), ([.a, .a, .a], []), ([.a, .b, .a, .a], [(0, [0, 14], [7, 0]), (1, [2, 14, 18], [4, 0, 17]), (2, [2, 14, 19], [4, 0, 23])]), ([.b, .b, .a, .b, .a, .a], []), ([.a, .a, .b, .a], [])], .expand [([.b, .a, .a, .a], []), ([.b, .b, .a, .a, .a], []), ([.a, .b, .a, .a], []), ([.b, .b, .a, .b, .a, .a], []), ([.a, .a, .b, .a], [(0, [3, 0], [4, 3]), (1, [4, 3, 19], [3, 0, 18]), (2, [4, 3, 1], [3, 0, 4])])], .fail [0, 18] [1, 17], .expand [([.b, .a, .a, .a], []), ([.b, .b, .a, .a, .a], []), ([.a, .a, .a], []), ([.a, .b, .a, .a], []), ([.b, .b, .a, .b, .a, .a], []), ([.a, .a, .b, .a], [(0, [3, 0], [4, 3]), (1, [4, 3, 19], [3, 0, 18]), (2, [4, 3, 20], [3, 0, 24])])], .fail [0, 19] [2, 18]] },
  { qPruned := [([.b, .a, .a, .a], [0], [14, 2]), ([.a, .a, .b, .a], [19, 9], [0, 7])], qBranches := [.expand [([.b, .a, .a, .a], []), ([.b, .b, .a, .a, .a], []), ([.a, .a, .a], [(1, [1, 9], [2, 0]), (2, [10, 19], [9, 0, 20]), (3, [9, 0], [10, 14])]), ([.a, .b, .a, .b, .a], []), ([.a, .b, .a, .a], []), ([.b, .b, .a, .b, .a, .a], []), ([.a, .a, .b, .a], []), ([.a, .b, .a, .b, .b, .a], [])], .expand [([.b, .a, .a, .a], []), ([.b, .b, .a, .a, .a], []), ([.a, .b, .a, .b, .a], []), ([.a, .b, .a, .a], [(0, [0, 14], [7, 0]), (1, [2, 14, 18], [4, 0, 17]), (2, [2, 14, 1], [4, 0, 3])]), ([.b, .b, .a, .b, .a, .a], []), ([.a, .a, .b, .a], []), ([.a, .b, .a, .b, .b, .a], [])], .expand [([.b, .a, .a, .a], []), ([.b, .b, .a, .a, .a], []), ([.a, .a, .a], [(1, [2, 10], [3, 0]), (2, [11, 20], [10, 0, 21]), (3, [10, 0], [11, 15])]), ([.a, .b, .a, .b, .a], []), ([.a, .b, .a, .a], []), ([.b, .b, .a, .b, .a, .a], []), ([.a, .a, .b, .a], []), ([.a, .b, .a, .b, .b, .a], [])], .expand [([.b, .a, .a, .a], []), ([.b, .b, .a, .a, .a], []), ([.a, .a, .a], []), ([.a, .b, .a, .b, .a], []), ([.a, .b, .a, .a], [(0, [0, 14], [7, 0]), (1, [2, 14, 18], [4, 0, 17]), (2, [2, 14, 20], [4, 0, 21])]), ([.b, .b, .a, .b, .a, .a], []), ([.a, .a, .b, .a], []), ([.a, .b, .a, .b, .b, .a], [])], .expand [([.b, .a, .a, .a], []), ([.b, .b, .a, .a, .a], []), ([.a, .b, .a, .b, .a], []), ([.a, .b, .a, .a], []), ([.b, .b, .a, .b, .a, .a], []), ([.a, .a, .b, .a], [(0, [3, 0], [4, 3]), (1, [4, 3, 19], [3, 0, 18]), (2, [4, 3, 1], [3, 0, 4])]), ([.a, .b, .a, .b, .b, .a], [])], .fail [0, 18] [1, 17], .expand [([.b, .a, .a, .a], []), ([.b, .b, .a, .a, .a], []), ([.a, .a, .a], []), ([.a, .b, .a, .b, .a], []), ([.a, .b, .a, .a], []), ([.b, .b, .a, .b, .a, .a], []), ([.a, .a, .b, .a], [(0, [3, 0], [4, 3]), (1, [4, 3, 19], [3, 0, 18]), (2, [4, 3, 21], [3, 0, 22])]), ([.a, .b, .a, .b, .b, .a], [])], .fail [0, 19] [2, 18]] },
  { qPruned := [([.b, .a, .a, .a], [0], [14, 2]), ([.a, .a, .b, .a], [19, 9], [0, 7])], qBranches := [.expand [([.b, .a, .a, .a], []), ([.a, .a, .a], [(1, [1, 9], [2, 0]), (2, [10, 18], [9, 0, 22]), (3, [9, 0], [10, 14])]), ([.b, .b, .a, .a, .a], []), ([.a, .b, .a, .a], []), ([.b, .b, .a, .b, .a, .a], []), ([.a, .a, .b, .a], []), ([.b, .b, .a, .a, .b, .a], [])], .expand [([.b, .a, .a, .a], []), ([.b, .b, .a, .a, .a], []), ([.a, .b, .a, .a], [(0, [0, 14], [7, 0]), (1, [2, 14, 18], [4, 0, 17]), (2, [2, 14, 1], [4, 0, 3])]), ([.b, .b, .a, .b, .a, .a], []), ([.a, .a, .b, .a], []), ([.b, .b, .a, .a, .b, .a], [])], .expand [([.b, .a, .a, .a], []), ([.a, .a, .a], [(1, [2, 10], [3, 0]), (2, [11, 19], [10, 0, 23]), (3, [10, 0], [11, 15])]), ([.b, .b, .a, .a, .a], []), ([.a, .b, .a, .a], []), ([.b, .b, .a, .b, .a, .a], []), ([.a, .a, .b, .a], []), ([.b, .b, .a, .a, .b, .a], [])], .expand [([.b, .a, .a, .a], []), ([.a, .a, .a], []), ([.b, .b, .a, .a, .a], []), ([.a, .b, .a, .a], [(0, [0, 14], [7, 0]), (1, [2, 14, 18], [4, 0, 17]), (2, [2, 14, 19], [4, 0, 23])]), ([.b, .b, .a, .b, .a, .a], []), ([.a, .a, .b, .a], []), ([.b, .b, .a, .a, .b, .a], [])], .expand [([.b, .a, .a, .a], []), ([.b, .b, .a, .a, .a], []), ([.a, .b, .a, .a], []), ([.b, .b, .a, .b, .a, .a], []), ([.a, .a, .b, .a], [(0, [3, 0], [4, 3]), (1, [4, 3, 19], [3, 0, 18]), (2, [4, 3, 1], [3, 0, 4])]), ([.b, .b, .a, .a, .b, .a], [])], .fail [0, 18] [1, 17], .expand [([.b, .a, .a, .a], []), ([.a, .a, .a], []), ([.b, .b, .a, .a, .a], []), ([.a, .b, .a, .a], []), ([.b, .b, .a, .b, .a, .a], []), ([.a, .a, .b, .a], [(0, [3, 0], [4, 3]), (1, [4, 3, 19], [3, 0, 18]), (2, [4, 3, 20], [3, 0, 24])]), ([.b, .b, .a, .a, .b, .a], [])], .fail [0, 19] [2, 18]] },
  { qPruned := [([.b, .a, .a, .a], [0], [14, 2]), ([.a, .a, .b, .a], [19, 9], [0, 7])], qBranches := [.expand [([.b, .a, .a, .a], []), ([.a, .a, .a], [(1, [1, 9], [2, 0]), (2, [10, 19], [9, 0, 20]), (3, [9, 0], [10, 14])]), ([.b, .b, .a, .a, .a], []), ([.a, .b, .a, .b, .a], []), ([.a, .b, .a, .a], []), ([.b, .b, .a, .b, .a, .a], []), ([.a, .a, .b, .a], []), ([.b, .b, .a, .a, .b, .a], []), ([.a, .b, .a, .b, .b, .a], [])], .expand [([.b, .a, .a, .a], []), ([.b, .b, .a, .a, .a], []), ([.a, .b, .a, .b, .a], []), ([.a, .b, .a, .a], [(0, [0, 14], [7, 0]), (1, [2, 14, 18], [4, 0, 17]), (2, [2, 14, 1], [4, 0, 3])]), ([.b, .b, .a, .b, .a, .a], []), ([.a, .a, .b, .a], []), ([.b, .b, .a, .a, .b, .a], []), ([.a, .b, .a, .b, .b, .a], [])], .expand [([.b, .a, .a, .a], []), ([.a, .a, .a], [(1, [2, 10], [3, 0]), (2, [11, 20], [10, 0, 21]), (3, [10, 0], [11, 15])]), ([.b, .b, .a, .a, .a], []), ([.a, .b, .a, .b, .a], []), ([.a, .b, .a, .a], []), ([.b, .b, .a, .b, .a, .a], []), ([.a, .a, .b, .a], []), ([.b, .b, .a, .a, .b, .a], []), ([.a, .b, .a, .b, .b, .a], [])], .expand [([.b, .a, .a, .a], []), ([.a, .a, .a], []), ([.b, .b, .a, .a, .a], []), ([.a, .b, .a, .b, .a], []), ([.a, .b, .a, .a], [(0, [0, 14], [7, 0]), (1, [2, 14, 18], [4, 0, 17]), (2, [2, 14, 20], [4, 0, 21])]), ([.b, .b, .a, .b, .a, .a], []), ([.a, .a, .b, .a], []), ([.b, .b, .a, .a, .b, .a], []), ([.a, .b, .a, .b, .b, .a], [])], .expand [([.b, .a, .a, .a], []), ([.b, .b, .a, .a, .a], []), ([.a, .b, .a, .b, .a], []), ([.a, .b, .a, .a], []), ([.b, .b, .a, .b, .a, .a], []), ([.a, .a, .b, .a], [(0, [3, 0], [4, 3]), (1, [4, 3, 19], [3, 0, 18]), (2, [4, 3, 1], [3, 0, 4])]), ([.b, .b, .a, .a, .b, .a], []), ([.a, .b, .a, .b, .b, .a], [])], .fail [0, 18] [1, 17], .expand [([.b, .a, .a, .a], []), ([.a, .a, .a], []), ([.b, .b, .a, .a, .a], []), ([.a, .b, .a, .b, .a], []), ([.a, .b, .a, .a], []), ([.b, .b, .a, .b, .a, .a], []), ([.a, .a, .b, .a], [(0, [3, 0], [4, 3]), (1, [4, 3, 19], [3, 0, 18]), (2, [4, 3, 21], [3, 0, 22])]), ([.b, .b, .a, .a, .b, .a], []), ([.a, .b, .a, .b, .b, .a], [])], .fail [0, 19] [2, 18]] },
  { qPruned := [([.b, .a, .a, .a], [0], [14, 2]), ([.a, .a, .b, .a], [19, 9], [0, 7])], qBranches := [.expand [([.b, .a, .a, .a], []), ([.b, .b, .a, .a, .a], []), ([.b, .a, .a, .b, .a], []), ([.a, .a, .a], [(1, [1, 9], [2, 0]), (2, [10, 18], [9, 0, 22]), (3, [9, 0], [10, 14])]), ([.a, .b, .a, .a], []), ([.b, .b, .a, .b, .a, .a], []), ([.b, .a, .a, .b, .b, .a], []), ([.a, .a, .b, .a], [])], .expand [([.b, .a, .a, .a], []), ([.b, .b, .a, .a, .a], []), ([.b, .a, .a, .b, .a], []), ([.a, .b, .a, .a], [(0, [0, 14], [7, 0]), (1, [2, 14, 18], [4, 0, 17]), (2, [2, 14, 1], [4, 0, 3])]), ([.b, .b, .a, .b, .a, .a], []), ([.b, .a, .a, .b, .b, .a], []), ([.a, .a, .b, .a], [])], .expand [([.b, .a, .a, .a], []), ([.b, .b, .a, .a, .a], []), ([.b, .a, .a, .b, .a], []), ([.a, .a, .a], [(1, [2, 10], [3, 0]), (2, [11, 19], [10, 0, 23]), (3, [10, 0], [11, 15])]), ([.a, .b, .a, .a], []), ([.b, .b, .a, .b, .a, .a], []), ([.b, .a, .a, .b, .b, .a], []), ([.a, .a, .b, .a], [])], .expand [([.b, .a, .a, .a], []), ([.b, .b, .a, .a, .a], []), ([.b, .a, .a, .b, .a], []), ([.a, .a, .a], []), ([.a, .b, .a, .a], [(0, [0, 14], [7, 0]), (1, [2, 14, 18], [4, 0, 17]), (2, [2, 14, 19], [4, 0, 23])]), ([.b, .b, .a, .b, .a, .a], []), ([.b, .a, .a, .b, .b, .a], []), ([.a, .a, .b, .a], [])], .expand [([.b, .a, .a, .a], []), ([.b, .b, .a, .a, .a], []), ([.b, .a, .a, .b, .a], []), ([.a, .b, .a, .a], []), ([.b, .b, .a, .b, .a, .a], []), ([.b, .a, .a, .b, .b, .a], []), ([.a, .a, .b, .a], [(0, [3, 0], [4, 3]), (1, [4, 3, 19], [3, 0, 18]), (2, [4, 3, 1], [3, 0, 4])])], .fail [0, 18] [1, 17], .expand [([.b, .a, .a, .a], []), ([.b, .b, .a, .a, .a], []), ([.b, .a, .a, .b, .a], []), ([.a, .a, .a], []), ([.a, .b, .a, .a], []), ([.b, .b, .a, .b, .a, .a], []), ([.b, .a, .a, .b, .b, .a], []), ([.a, .a, .b, .a], [(0, [3, 0], [4, 3]), (1, [4, 3, 19], [3, 0, 18]), (2, [4, 3, 20], [3, 0, 24])])], .fail [0, 19] [2, 18]] },
  { qPruned := [([.b, .a, .a, .a], [0], [14, 2]), ([.a, .a, .b, .a], [19, 9], [0, 7])], qBranches := [.expand [([.b, .a, .a, .a], []), ([.b, .b, .a, .a, .a], []), ([.b, .a, .a, .b, .a], []), ([.a, .a, .a], [(1, [1, 9], [2, 0]), (2, [1, 9, 17], [2, 0, 16]), (3, [9, 0], [10, 14])]), ([.a, .b, .a, .b, .a], []), ([.a, .b, .a, .a], []), ([.b, .b, .a, .b, .a, .a], []), ([.b, .a, .a, .b, .b, .a], []), ([.a, .a, .b, .a], []), ([.a, .b, .a, .b, .b, .a], [])], .expand [([.b, .a, .a, .a], []), ([.b, .b, .a, .a, .a], []), ([.b, .a, .a, .b, .a], []), ([.a, .b, .a, .b, .a], []), ([.a, .b, .a, .a], [(0, [0, 14], [7, 0]), (1, [2, 14, 18], [4, 0, 17]), (2, [2, 14, 1], [4, 0, 3])]), ([.b, .b, .a, .b, .a, .a], []), ([.b, .a, .a, .b, .b, .a], []), ([.a, .a, .b, .a], []), ([.a, .b, .a, .b, .b, .a], [])], .expand [([.b, .a, .a, .a], []), ([.b, .b, .a, .a, .a], []), ([.b, .a, .a, .b, .a], []), ([.a, .a, .a], [(1, [2, 10], [3, 0]), (2, [2, 10, 18], [3, 0, 17]), (3, [10, 0], [11, 15])]), ([.a, .b, .a, .b, .a], []), ([.a, .b, .a, .a], []), ([.b, .b, .a, .b, .a, .a], []), ([.b, .a, .a, .b, .b, .a], []), ([.a, .a, .b, .a], []), ([.a, .b, .a, .b, .b, .a], [])], .expand [([.b, .a, .a, .a], []), ([.b, .b, .a, .a, .a], []), ([.b, .a, .a, .b, .a], []), ([.a, .a, .a], []), ([.a, .b, .a, .b, .a], []), ([.a, .b, .a, .a], [(0, [0, 14], [7, 0]), (1, [2, 14, 18], [4, 0, 17]), (2, [4, 0, 18], [2, 14, 15, 17])]), ([.b, .b, .a, .b, .a, .a], []), ([.b, .a, .a, .b, .b, .a], []), ([.a, .a, .b, .a], []), ([.a, .b, .a, .b, .b, .a], [])], .expand [([.b, .a, .a, .a], []), ([.b, .b, .a, .a, .a], []), ([.b, .a, .a, .b, .a], []), ([.a, .b, .a, .b, .a], []), ([.a, .b, .a, .a], []), ([.b, .b, .a, .b, .a, .a], []), ([.b, .a, .a, .b, .b, .a], []), ([.a, .a, .b, .a], [(0, [3, 0], [4, 3]), (1, [4, 3, 19], [3, 0, 18]), (2, [4, 3, 1], [3, 0, 4])]), ([.a, .b, .a, .b, .b, .a], [])], .fail [0, 18] [1, 17], .expand [([.b, .a, .a, .a], []), ([.b, .b, .a, .a, .a], []), ([.b, .a, .a, .b, .a], []), ([.a, .a, .a], []), ([.a, .b, .a, .b, .a], []), ([.a, .b, .a, .a], []), ([.b, .b, .a, .b, .a, .a], []), ([.b, .a, .a, .b, .b, .a], []), ([.a, .a, .b, .a], [(0, [3, 0], [4, 3]), (1, [4, 3, 19], [3, 0, 18]), (2, [3, 0, 19], [4, 3, 16, 18])]), ([.a, .b, .a, .b, .b, .a], [])], .fail [0, 19] [2, 18]] },
  { qPruned := [([.b, .a, .a, .a], [0], [14, 2]), ([.a, .a, .b, .a], [19, 9], [0, 7])], qBranches := [.expand [([.b, .a, .a, .a], []), ([.b, .a, .a, .b, .a], []), ([.a, .a, .a], [(1, [1, 9], [2, 0]), (2, [10, 18], [9, 0, 22]), (3, [9, 0], [10, 14])]), ([.b, .b, .a, .a, .a], []), ([.a, .b, .a, .a], []), ([.b, .b, .a, .b, .a, .a], []), ([.b, .a, .a, .b, .b, .a], []), ([.a, .a, .b, .a], []), ([.b, .b, .a, .a, .b, .a], [])], .expand [([.b, .a, .a, .a], []), ([.b, .a, .a, .b, .a], []), ([.b, .b, .a, .a, .a], []), ([.a, .b, .a, .a], [(0, [0, 14], [7, 0]), (1, [2, 14, 18], [4, 0, 17]), (2, [2, 14, 1], [4, 0, 3])]), ([.b, .b, .a, .b, .a, .a], []), ([.b, .a, .a, .b, .b, .a], []), ([.a, .a, .b, .a], []), ([.b, .b, .a, .a, .b, .a], [])], .expand [([.b, .a, .a, .a], []), ([.b, .a, .a, .b, .a], []), ([.a, .a, .a], [(1, [2, 10], [3, 0]), (2, [11, 19], [10, 0, 23]), (3, [10, 0], [11, 15])]), ([.b, .b, .a, .a, .a], []), ([.a, .b, .a, .a], []), ([.b, .b, .a, .b, .a, .a], []), ([.b, .a, .a, .b, .b, .a], []), ([.a, .a, .b, .a], []), ([.b, .b, .a, .a, .b, .a], [])], .expand [([.b, .a, .a, .a], []), ([.b, .a, .a, .b, .a], []), ([.a, .a, .a], []), ([.b, .b, .a, .a, .a], []), ([.a, .b, .a, .a], [(0, [0, 14], [7, 0]), (1, [2, 14, 18], [4, 0, 17]), (2, [2, 14, 19], [4, 0, 23])]), ([.b, .b, .a, .b, .a, .a], []), ([.b, .a, .a, .b, .b, .a], []), ([.a, .a, .b, .a], []), ([.b, .b, .a, .a, .b, .a], [])], .expand [([.b, .a, .a, .a], []), ([.b, .a, .a, .b, .a], []), ([.b, .b, .a, .a, .a], []), ([.a, .b, .a, .a], []), ([.b, .b, .a, .b, .a, .a], []), ([.b, .a, .a, .b, .b, .a], []), ([.a, .a, .b, .a], [(0, [3, 0], [4, 3]), (1, [4, 3, 19], [3, 0, 18]), (2, [4, 3, 1], [3, 0, 4])]), ([.b, .b, .a, .a, .b, .a], [])], .fail [0, 18] [1, 17], .expand [([.b, .a, .a, .a], []), ([.b, .a, .a, .b, .a], []), ([.a, .a, .a], []), ([.b, .b, .a, .a, .a], []), ([.a, .b, .a, .a], []), ([.b, .b, .a, .b, .a, .a], []), ([.b, .a, .a, .b, .b, .a], []), ([.a, .a, .b, .a], [(0, [3, 0], [4, 3]), (1, [4, 3, 19], [3, 0, 18]), (2, [4, 3, 20], [3, 0, 24])]), ([.b, .b, .a, .a, .b, .a], [])], .fail [0, 19] [2, 18]] },
  { qPruned := [([.b, .a, .a, .a], [0], [14, 2]), ([.a, .a, .b, .a], [19, 9], [0, 7])], qBranches := [.expand [([.b, .a, .a, .a], []), ([.b, .a, .a, .b, .a], []), ([.a, .a, .a], [(1, [1, 9], [2, 0]), (2, [1, 9, 17], [2, 0, 16]), (3, [9, 0], [10, 14])]), ([.b, .b, .a, .a, .a], []), ([.a, .b, .a, .b, .a], []), ([.a, .b, .a, .a], []), ([.b, .b, .a, .b, .a, .a], []), ([.b, .a, .a, .b, .b, .a], []), ([.a, .a, .b, .a], []), ([.b, .b, .a, .a, .b, .a], []), ([.a, .b, .a, .b, .b, .a], [])], .expand [([.b, .a, .a, .a], []), ([.b, .a, .a, .b, .a], []), ([.b, .b, .a, .a, .a], []), ([.a, .b, .a, .b, .a], []), ([.a, .b, .a, .a], [(0, [0, 14], [7, 0]), (1, [2, 14, 18], [4, 0, 17]), (2, [2, 14, 1], [4, 0, 3])]), ([.b, .b, .a, .b, .a, .a], []), ([.b, .a, .a, .b, .b, .a], []), ([.a, .a, .b, .a], []), ([.b, .b, .a, .a, .b, .a], []), ([.a, .b, .a, .b, .b, .a], [])], .expand [([.b, .a, .a, .a], []), ([.b, .a, .a, .b, .a], []), ([.a, .a, .a], [(1, [2, 10], [3, 0]), (2, [2, 10, 18], [3, 0, 17]), (3, [10, 0], [11, 15])]), ([.b, .b, .a, .a, .a], []), ([.a, .b, .a, .b, .a], []), ([.a, .b, .a, .a], []), ([.b, .b, .a, .b, .a, .a], []), ([.b, .a, .a, .b, .b, .a], []), ([.a, .a, .b, .a], []), ([.b, .b, .a, .a, .b, .a], []), ([.a, .b, .a, .b, .b, .a], [])], .expand [([.b, .a, .a, .a], []), ([.b, .a, .a, .b, .a], []), ([.a, .a, .a], []), ([.b, .b, .a, .a, .a], []), ([.a, .b, .a, .b, .a], []), ([.a, .b, .a, .a], [(0, [0, 14], [7, 0]), (1, [2, 14, 18], [4, 0, 17]), (2, [4, 0, 18], [2, 14, 15, 17])]), ([.b, .b, .a, .b, .a, .a], []), ([.b, .a, .a, .b, .b, .a], []), ([.a, .a, .b, .a], []), ([.b, .b, .a, .a, .b, .a], []), ([.a, .b, .a, .b, .b, .a], [])], .expand [([.b, .a, .a, .a], []), ([.b, .a, .a, .b, .a], []), ([.b, .b, .a, .a, .a], []), ([.a, .b, .a, .b, .a], []), ([.a, .b, .a, .a], []), ([.b, .b, .a, .b, .a, .a], []), ([.b, .a, .a, .b, .b, .a], []), ([.a, .a, .b, .a], [(0, [3, 0], [4, 3]), (1, [4, 3, 19], [3, 0, 18]), (2, [4, 3, 1], [3, 0, 4])]), ([.b, .b, .a, .a, .b, .a], []), ([.a, .b, .a, .b, .b, .a], [])], .fail [0, 18] [1, 17], .expand [([.b, .a, .a, .a], []), ([.b, .a, .a, .b, .a], []), ([.a, .a, .a], []), ([.b, .b, .a, .a, .a], []), ([.a, .b, .a, .b, .a], []), ([.a, .b, .a, .a], []), ([.b, .b, .a, .b, .a, .a], []), ([.b, .a, .a, .b, .b, .a], []), ([.a, .a, .b, .a], [(0, [3, 0], [4, 3]), (1, [4, 3, 19], [3, 0, 18]), (2, [3, 0, 19], [4, 3, 16, 18])]), ([.b, .b, .a, .a, .b, .a], []), ([.a, .b, .a, .b, .b, .a], [])], .fail [0, 19] [2, 18]] }
]

private def certsJ1R4 : List StepCert := [
  { qPruned := [([.a, .a, .a, .a], [14, 12], [0, 9]), ([.b, .a, .a, .a, .a], [14, 2, 9], [0, 7]), ([.a, .b, .a, .a, .a], [23, 9], [0, 7]), ([.a, .a, .b, .a, .a], [19, 1, 9], [0, 7]), ([.a, .a, .a, .b, .a], [24, 9], [0, 7]), ([.a, .a, .a, .a, .b], [0], [14, 7])], qBranches := [.expand [([.b, .a, .a, .b, .a, .a], []), ([.b, .a, .a, .a, .a], [(0, [0, 10], [3, 2])]), ([.a, .a, .a, .a], []), ([.b, .b, .a, .a, .a, .a], []), ([.a, .b, .a, .b, .a, .a], []), ([.a, .b, .a, .a, .a], [(0, [0, 10], [5, 2])]), ([.b, .b, .a, .b, .a, .b, .a, .a], []), ([.b, .b, .a, .b, .a, .a, .a], [])]] },
  { qPruned := [([.a, .a, .a, .a], [14, 12], [0, 9]), ([.b, .a, .a, .a, .a], [14, 2, 9], [0, 7]), ([.a, .b, .a, .a, .a], [24, 9], [0, 7]), ([.a, .a, .b, .a, .a], [19, 1, 9], [0, 7]), ([.a, .a, .a, .b, .a], [19, 23], [0, 16]), ([.a, .a, .a, .a, .b], [0], [14, 7])], qBranches := [.expand [([.b, .a, .a, .b, .a, .a], []), ([.b, .a, .a, .a, .a], [(0, [0, 10], [3, 2])]), ([.a, .a, .a, .a], []), ([.b, .b, .a, .a, .a, .a], []), ([.a, .b, .a, .b, .a, .a], []), ([.a, .b, .a, .a, .a], [(0, [0, 10], [5, 2])]), ([.b, .b, .a, .b, .a, .b, .a, .a], []), ([.b, .b, .a, .b, .a, .a, .a], []), ([.a, .b, .a, .b, .b, .a, .a], []), ([.a, .b, .a, .b, .a, .b, .a], [])]] },
  { qPruned := [([.a, .a, .a, .a], [14, 12], [0, 9]), ([.b, .a, .a, .a, .a], [14, 2, 9], [0, 7]), ([.a, .b, .a, .a, .a], [24, 9], [0, 7]), ([.a, .a, .b, .a, .a], [19, 1, 9], [0, 7]), ([.a, .a, .a, .b, .a], [25, 9], [0, 7]), ([.a, .a, .a, .a, .b], [0], [14, 7])], qBranches := [.expand [([.b, .a, .a, .b, .a, .a], []), ([.b, .a, .a, .a, .a], [(0, [0, 10], [3, 2])]), ([.b, .b, .a, .a, .a, .a], []), ([.a, .a, .a, .a], []), ([.a, .b, .a, .b, .a, .a], []), ([.a, .b, .a, .a, .a], [(0, [0, 10], [5, 2])]), ([.b, .b, .a, .b, .a, .b, .a, .a], []), ([.b, .b, .a, .b, .a, .a, .a], []), ([.b, .b, .a, .a, .b, .a, .a], [])]] },
  { qPruned := [([.a, .a, .a, .a], [14, 12], [0, 9]), ([.b, .a, .a, .a, .a], [14, 2, 9], [0, 7]), ([.a, .b, .a, .a, .a], [24, 9], [0, 7]), ([.a, .a, .b, .a, .a], [19, 1, 9], [0, 7]), ([.a, .a, .a, .b, .a], [25, 9], [0, 7]), ([.a, .a, .a, .a, .b], [0], [14, 7])], qBranches := [.expand [([.b, .a, .a, .b, .a, .a], []), ([.b, .a, .a, .a, .a], [(0, [0, 10], [3, 2])]), ([.a, .a, .a, .a], []), ([.b, .b, .a, .a, .a, .a], []), ([.a, .b, .a, .b, .a, .a], []), ([.a, .b, .a, .a, .a], [(0, [0, 10], [5, 2])]), ([.b, .b, .a, .b, .a, .b, .a, .a], []), ([.b, .b, .a, .b, .a, .a, .a], []), ([.b, .b, .a, .a, .b, .a, .a], []), ([.b, .b, .a, .a, .a, .b, .a], [])]] },
  { qPruned := [([.a, .a, .a, .a], [14, 12], [0, 9]), ([.b, .a, .a, .a, .a], [14, 2, 9], [0, 7]), ([.a, .b, .a, .a, .a], [25, 9], [0, 7]), ([.a, .a, .b, .a, .a], [19, 1, 9], [0, 7]), ([.a, .a, .a, .b, .a], [19, 24], [0, 16]), ([.a, .a, .a, .a, .b], [0], [14, 7])], qBranches := [.expand [([.b, .a, .a, .b, .a, .a], []), ([.b, .a, .a, .a, .a], [(0, [0, 10], [3, 2])]), ([.b, .b, .a, .a, .a, .a], []), ([.a, .a, .a, .a], []), ([.a, .b, .a, .b, .a, .a], []), ([.a, .b, .a, .a, .a], [(0, [0, 10], [5, 2])]), ([.b, .b, .a, .b, .a, .b, .a, .a], []), ([.b, .b, .a, .b, .a, .a, .a], []), ([.b, .b, .a, .a, .b, .a, .a], []), ([.a, .b, .a, .b, .b, .a, .a], []), ([.a, .b, .a, .b, .a, .b, .a], [])]] },
  { qPruned := [([.a, .a, .a, .a], [14, 12], [0, 9]), ([.b, .a, .a, .a, .a], [14, 2, 9], [0, 7]), ([.a, .b, .a, .a, .a], [25, 9], [0, 7]), ([.a, .a, .b, .a, .a], [19, 1, 9], [0, 7]), ([.a, .a, .a, .b, .a], [19, 24], [0, 16]), ([.a, .a, .a, .a, .b], [0], [14, 7])], qBranches := [.expand [([.b, .a, .a, .b, .a, .a], []), ([.b, .a, .a, .a, .a], [(0, [0, 10], [3, 2])]), ([.a, .a, .a, .a], []), ([.b, .b, .a, .a, .a, .a], []), ([.a, .b, .a, .b, .a, .a], []), ([.a, .b, .a, .a, .a], [(0, [0, 10], [5, 2])]), ([.b, .b, .a, .b, .a, .b, .a, .a], []), ([.b, .b, .a, .b, .a, .a, .a], []), ([.b, .b, .a, .a, .b, .a, .a], []), ([.a, .b, .a, .b, .b, .a, .a], []), ([.b, .b, .a, .a, .a, .b, .a], []), ([.a, .b, .a, .b, .a, .b, .a], [])]] },
  { qPruned := [([.a, .a, .a, .a], [14, 12], [0, 9]), ([.b, .a, .a, .a, .a], [14, 2, 9], [0, 7]), ([.a, .b, .a, .a, .a], [24, 9], [0, 7]), ([.a, .a, .b, .a, .a], [19, 23], [0, 16]), ([.a, .a, .a, .b, .a], [25, 9], [0, 7]), ([.a, .a, .a, .a, .b], [0], [14, 7])], qBranches := [.expand [([.b, .a, .a, .b, .a, .a], []), ([.b, .a, .a, .a, .a], [(0, [0, 10], [3, 2])]), ([.a, .a, .a, .a], []), ([.b, .b, .a, .a, .a, .a], []), ([.a, .b, .a, .b, .a, .a], []), ([.a, .b, .a, .a, .a], [(0, [0, 10], [5, 2])]), ([.b, .b, .a, .b, .a, .b, .a, .a], []), ([.b, .b, .a, .b, .a, .a, .a], []), ([.b, .a, .a, .b, .b, .a, .a], []), ([.b, .a, .a, .b, .a, .b, .a], [])]] },
  { qPruned := [([.a, .a, .a, .a], [14, 12], [0, 9]), ([.b, .a, .a, .a, .a], [14, 2, 9], [0, 7]), ([.a, .b, .a, .a, .a], [25, 9], [0, 7]), ([.a, .a, .b, .a, .a], [19, 23], [0, 16]), ([.a, .a, .a, .b, .a], [19, 24], [0, 16]), ([.a, .a, .a, .a, .b], [0], [14, 7])], qBranches := [.expand [([.b, .a, .a, .b, .a, .a], []), ([.b, .a, .a, .a, .a], [(0, [0, 10], [3, 2])]), ([.a, .a, .a, .a], []), ([.b, .b, .a, .a, .a, .a], []), ([.a, .b, .a, .b, .a, .a], []), ([.a, .b, .a, .a, .a], [(0, [0, 10], [5, 2])]), ([.b, .b, .a, .b, .a, .b, .a, .a], []), ([.b, .b, .a, .b, .a, .a, .a], []), ([.b, .a, .a, .b, .b, .a, .a], []), ([.a, .b, .a, .b, .b, .a, .a], []), ([.b, .a, .a, .b, .a, .b, .a], []), ([.a, .b, .a, .b, .a, .b, .a], [])]] },
  { qPruned := [([.a, .a, .a, .a], [14, 12], [0, 9]), ([.b, .a, .a, .a, .a], [14, 2, 9], [0, 7]), ([.a, .b, .a, .a, .a], [25, 9], [0, 7]), ([.a, .a, .b, .a, .a], [19, 23], [0, 16]), ([.a, .a, .a, .b, .a], [26, 9], [0, 7]), ([.a, .a, .a, .a, .b], [0], [14, 7])], qBranches := [.expand [([.b, .a, .a, .b, .a, .a], []), ([.b, .a, .a, .a, .a], [(0, [0, 10], [3, 2])]), ([.b, .b, .a, .a, .a, .a], []), ([.a, .a, .a, .a], []), ([.a, .b, .a, .b, .a, .a], []), ([.a, .b, .a, .a, .a], [(0, [0, 10], [5, 2])]), ([.b, .b, .a, .b, .a, .b, .a, .a], []), ([.b, .b, .a, .b, .a, .a, .a], []), ([.b, .a, .a, .b, .b, .a, .a], []), ([.b, .b, .a, .a, .b, .a, .a], []), ([.b, .a, .a, .b, .a, .b, .a], [])]] },
  { qPruned := [([.a, .a, .a, .a], [14, 12], [0, 9]), ([.b, .a, .a, .a, .a], [14, 2, 9], [0, 7]), ([.a, .b, .a, .a, .a], [25, 9], [0, 7]), ([.a, .a, .b, .a, .a], [19, 23], [0, 16]), ([.a, .a, .a, .b, .a], [26, 9], [0, 7]), ([.a, .a, .a, .a, .b], [0], [14, 7])], qBranches := [.expand [([.b, .a, .a, .b, .a, .a], []), ([.b, .a, .a, .a, .a], [(0, [0, 10], [3, 2])]), ([.a, .a, .a, .a], []), ([.b, .b, .a, .a, .a, .a], []), ([.a, .b, .a, .b, .a, .a], []), ([.a, .b, .a, .a, .a], [(0, [0, 10], [5, 2])]), ([.b, .b, .a, .b, .a, .b, .a, .a], []), ([.b, .b, .a, .b, .a, .a, .a], []), ([.b, .a, .a, .b, .b, .a, .a], []), ([.b, .b, .a, .a, .b, .a, .a], []), ([.b, .b, .a, .a, .a, .b, .a], []), ([.b, .a, .a, .b, .a, .b, .a], [])]] },
  { qPruned := [([.a, .a, .a, .a], [14, 12], [0, 9]), ([.b, .a, .a, .a, .a], [14, 2, 9], [0, 7]), ([.a, .b, .a, .a, .a], [26, 9], [0, 7]), ([.a, .a, .b, .a, .a], [19, 23], [0, 16]), ([.a, .a, .a, .b, .a], [19, 25], [0, 16]), ([.a, .a, .a, .a, .b], [0], [14, 7])], qBranches := [.expand [([.b, .a, .a, .b, .a, .a], []), ([.b, .a, .a, .a, .a], [(0, [0, 10], [3, 2])]), ([.b, .b, .a, .a, .a, .a], []), ([.a, .a, .a, .a], []), ([.a, .b, .a, .b, .a, .a], []), ([.a, .b, .a, .a, .a], [(0, [0, 10], [5, 2])]), ([.b, .b, .a, .b, .a, .b, .a, .a], []), ([.b, .b, .a, .b, .a, .a, .a], []), ([.b, .a, .a, .b, .b, .a, .a], []), ([.b, .b, .a, .a, .b, .a, .a], []), ([.a, .b, .a, .b, .b, .a, .a], []), ([.b, .a, .a, .b, .a, .b, .a], []), ([.a, .b, .a, .b, .a, .b, .a], [])]] },
  { qPruned := [([.a, .a, .a, .a], [14, 12], [0, 9]), ([.b, .a, .a, .a, .a], [14, 2, 9], [0, 7]), ([.a, .b, .a, .a, .a], [26, 9], [0, 7]), ([.a, .a, .b, .a, .a], [19, 23], [0, 16]), ([.a, .a, .a, .b, .a], [19, 25], [0, 16]), ([.a, .a, .a, .a, .b], [0], [14, 7])], qBranches := [.expand [([.b, .a, .a, .b, .a, .a], []), ([.b, .a, .a, .a, .a], [(0, [0, 10], [3, 2])]), ([.a, .a, .a, .a], []), ([.b, .b, .a, .a, .a, .a], []), ([.a, .b, .a, .b, .a, .a], []), ([.a, .b, .a, .a, .a], [(0, [0, 10], [5, 2])]), ([.b, .b, .a, .b, .a, .b, .a, .a], []), ([.b, .b, .a, .b, .a, .a, .a], []), ([.b, .a, .a, .b, .b, .a, .a], []), ([.b, .b, .a, .a, .b, .a, .a], []), ([.a, .b, .a, .b, .b, .a, .a], []), ([.b, .b, .a, .a, .a, .b, .a], []), ([.b, .a, .a, .b, .a, .b, .a], []), ([.a, .b, .a, .b, .a, .b, .a], [])]] }
]

private def j0G : List (List StepCert) :=
  groupByCounts [2, 2, 2, 2, 0, 0, 0, 0] certsJ0R4

private theorem j0_hdr : wCheckHeader initState0 certsJ0R2 certsJ0R3 j0G = true := by decide +kernel
private theorem j0_c0 : wCheckRange initState0 certsJ0R2 certsJ0R3 j0G 0 2 = true := by decide +kernel
private theorem j0_c1 : wCheckRange initState0 certsJ0R2 certsJ0R3 j0G 2 4 = true := by decide +kernel
private theorem j0_c2 : wCheckRange initState0 certsJ0R2 certsJ0R3 j0G 4 8 = true := by decide +kernel

private theorem cert_j0_ok : runChain initState0 certsJ0R2 certsJ0R3 certsJ0R4 = true := by
  apply chunked_runChain_sound initState0 certsJ0R2 certsJ0R3 [2, 2, 2, 2, 0, 0, 0, 0] certsJ0R4
    (by decide) j0_hdr
  change ∀ s2, wAdvanceAll 2 [toWRankState initState0] certsJ0R2 = some s2 →
    ((s2.zip (certsJ0R3.zip j0G)).all fun p => wCheckSubtree p.1 p.2.1 p.2.2) = true
  intro s2 hs2
  have h0 : ((s2.zip (certsJ0R3.zip j0G)).take 0).all (fun p => wCheckSubtree p.1 p.2.1 p.2.2) = true := rfl
  have h02 : wCheckRange initState0 certsJ0R2 certsJ0R3 j0G 0 2 = true := j0_c0
  have h24 : wCheckRange initState0 certsJ0R2 certsJ0R3 j0G 2 4 = true := j0_c1
  have h48 : wCheckRange initState0 certsJ0R2 certsJ0R3 j0G 4 8 = true := j0_c2
  simp only [wCheckRange, hs2] at h02 h24 h48
  have t2 := list_all_take_step h0 h02 (by omega)
  have t4 := list_all_take_step t2 h24 (by omega)
  have t8 := list_all_take_step t4 h48 (by omega)
  have hlen1 : (certsJ0R3.zip j0G).length ≤ 8 := by decide
  have hlen : (s2.zip (certsJ0R3.zip j0G)).length ≤ 8 := by
    rw [List.length_zip]
    exact Nat.le_trans (Nat.min_le_right _ _) hlen1
  simpa [List.take_of_length_le hlen] using t8

private def j1G : List (List StepCert) :=
  groupByCounts [1, 1, 2, 2, 1, 1, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0] certsJ1R4

private theorem j1_hdr : wCheckHeader initState1 certsJ1R2 certsJ1R3 j1G = true := by decide +kernel
private theorem j1_c0 : wCheckRange initState1 certsJ1R2 certsJ1R3 j1G 0 3 = true := by decide +kernel
private theorem j1_c1 : wCheckRange initState1 certsJ1R2 certsJ1R3 j1G 3 6 = true := by decide +kernel
private theorem j1_c2 : wCheckRange initState1 certsJ1R2 certsJ1R3 j1G 6 11 = true := by decide +kernel
private theorem j1_c3 : wCheckRange initState1 certsJ1R2 certsJ1R3 j1G 11 16 = true := by decide +kernel

private theorem cert_j1_ok : runChain initState1 certsJ1R2 certsJ1R3 certsJ1R4 = true := by
  apply chunked_runChain_sound initState1 certsJ1R2 certsJ1R3 [1, 1, 2, 2, 1, 1, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0] certsJ1R4
    (by decide) j1_hdr
  change ∀ s2, wAdvanceAll 2 [toWRankState initState1] certsJ1R2 = some s2 →
    ((s2.zip (certsJ1R3.zip j1G)).all fun p => wCheckSubtree p.1 p.2.1 p.2.2) = true
  intro s2 hs2
  have h0 : ((s2.zip (certsJ1R3.zip j1G)).take 0).all (fun p => wCheckSubtree p.1 p.2.1 p.2.2) = true := rfl
  have h03 : wCheckRange initState1 certsJ1R2 certsJ1R3 j1G 0 3 = true := j1_c0
  have h36 : wCheckRange initState1 certsJ1R2 certsJ1R3 j1G 3 6 = true := j1_c1
  have h611 : wCheckRange initState1 certsJ1R2 certsJ1R3 j1G 6 11 = true := j1_c2
  have h1116 : wCheckRange initState1 certsJ1R2 certsJ1R3 j1G 11 16 = true := j1_c3
  simp only [wCheckRange, hs2] at h03 h36 h611 h1116
  have t3 := list_all_take_step h0 h03 (by omega)
  have t6 := list_all_take_step t3 h36 (by omega)
  have t11 := list_all_take_step t6 h611 (by omega)
  have t16 := list_all_take_step t11 h1116 (by omega)
  have hlen1 : (certsJ1R3.zip j1G).length ≤ 16 := by decide
  have hlen : (s2.zip (certsJ1R3.zip j1G)).length ≤ 16 := by
    rw [List.length_zip]
    exact Nat.le_trans (Nat.min_le_right _ _) hlen1
  simpa [List.take_of_length_le hlen] using t16

end Certificates

/-- **Theorem 8 (`m = 3` branch)**: No binary finite maximal code `C` containing `X2` with
    `∀ w ∈ C, bCount w ≤ 4` can have `List.replicate 3 AB.b ∈ C`. -/
theorem cap4_m3_impossible
    {C : Set (List AB)} (hC : IsMaximalCode C) (hCfin : C.Finite)
    (hX2 : ∀ w ∈ X2, w ∈ C) (hCap : ∀ w ∈ C, bCount w ≤ 4)
    (hb3 : List.replicate 3 AB.b ∈ C) : False := by
  have hX2' : {w | w ∈ X2} ⊆ C := fun _ hw => hX2 _ hw
  obtain ⟨P, Q, hPp, hQp, hP0, hQ0, heq⟩ := reutenauer_factorization_fps hC hCfin
  obtain ⟨m, _, _, _, hm_uniq, _, hij_iff, _⟩ :=
    exists_b_power_and_oneAPairs hC hCfin hX2' hCap
  have hm_eq : 3 = m := hm_uniq 3 (by decide) hb3
  subst hm_eq
  obtain ⟨_, hd2, he1, hPa0, hQa0, hQa1, hbr⟩ :=
    cap4_m3_classification hC hCfin hX2' hCap hb3 hPp hQp hP0 hQ0 heq
  have hp0_eq : aLayer P 0 = evalLayer [([], 1), ([AB.b], 1), ([AB.b, AB.b], 1)] := by
    rw [hPa0, evalLayer_cons, evalLayer_cons, evalLayer_cons, evalLayer_nil, add_zero,
      FPS.single_nil_one, add_assoc]
  have hq0_eq : aLayer Q 0 = evalQLayer [[]] := by
    rw [hQa0, evalQLayer, List.map_singleton, List.sum_singleton, FPS.single_nil_one]
  have hq1_eq : aLayer Q 1 = evalQLayer [[AB.a, AB.b]] := by
    rw [hQa1, evalQLayer, List.map_singleton, List.sum_singleton]
  rcases hbr with ⟨hpairs0, hPa1⟩ | ⟨hpairs1, hPa1⟩
  · have hp1_eq : aLayer P 1 = evalLayer [([AB.a], 1)] := by
      rw [hPa1, evalLayer_cons, evalLayer_nil, add_zero]
    have hknown0 : ∀ w ∈ initState0.knownC, w ∈ C := by
      intro w hw
      simp only [initState0, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with hwX | rfl | rfl | rfl | rfl
      · exact hX2 w hwX
      · exact hb3
      · exact (hij_iff (1, 0)).mpr (by rw [hpairs0]; decide)
      · exact (hij_iff (2, 0)).mpr (by rw [hpairs0]; decide)
      · exact (hij_iff (3, 1)).mpr (by rw [hpairs0]; decide)
    have hinit0 : StateSound C P Q 1 initState0 := by
      refine ⟨rfl, rfl, fun i hi => ?_, fun i hi => ?_, hknown0⟩
      · rcases Nat.lt_or_eq_of_le hi with h0 | rfl
        · obtain rfl : i = 0 := by omega
          exact hp0_eq
        · exact hp1_eq
      · rcases Nat.lt_or_eq_of_le hi with h0 | rfl
        · obtain rfl : i = 0 := by omega
          exact hq0_eq
        · exact hq1_eq
    exact runChain_sound hC hCfin hX2 hCap hPp hQp hP0 hQ0 heq hd2 he1 hPa0 hQa0 hinit0 cert_j0_ok
  · have hp1_eq : aLayer P 1 = evalLayer [([AB.a], 1), ([AB.b, AB.b, AB.a], 1)] := by
      rw [hPa1, evalLayer_cons, evalLayer_cons, evalLayer_nil, add_zero]
    have htop_word : [AB.b, AB.b, AB.a, AB.b, AB.a, AB.b] ∈ C := by
      have htop_eq := (bLayer_top_eq hCfin hPp hQp heq).1
      have hmul := bLayer_top_single_b_mul_coeff P Q (bDeg P) (bDeg Q)
        (u := [AB.b, AB.b, AB.a]) (v := [AB.a, AB.b]) (by simp [hd2, bCount]) (by simp [he1, bCount])
      have hPu : P.coeff [AB.b, AB.b, AB.a] = 1 := by
        have h := congrArg (fun F : FPS AB ℤ => F.coeff [AB.b, AB.b, AB.a]) hPa1
        rw [aLayer_coeff, ite_eq_left (by decide)] at h
        rw [h, add_coeff, FPS.single_coeff_of_ne (by decide), FPS.single_coeff_self, zero_add]
      have hQv : Q.coeff [AB.a, AB.b] = 1 := by
        have h := congrArg (fun F : FPS AB ℤ => F.coeff [AB.a, AB.b]) hQa1
        rw [aLayer_coeff, ite_eq_left (by decide)] at h
        rw [h, FPS.single_coeff_self]
      have hbw : bCount [AB.b, AB.b, AB.a, AB.b, AB.a, AB.b] = bDeg P + bDeg Q + 1 := by
        simp [hd2, he1, bCount]
      have htop_c := congrArg (fun F : FPS AB ℤ => F.coeff [AB.b, AB.b, AB.a, AB.b, AB.a, AB.b]) htop_eq
      rw [bLayer_coeff, ite_eq_left hbw] at htop_c
      have hseq : [AB.b, AB.b, AB.a] ++ [AB.b] ++ [AB.a, AB.b] =
          [AB.b, AB.b, AB.a, AB.b, AB.a, AB.b] := rfl
      rw [← hseq, hmul, hPu, hQv, mul_one, hseq] at htop_c
      by_contra hnotC
      have := FPS.char_coeff_not_mem hnotC (R := ℤ)
      omega
    have hknown1 : ∀ w ∈ initState1.knownC, w ∈ C := by
      intro w hw
      simp only [initState1, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with hwX | rfl | rfl | rfl | rfl | rfl
      · exact hX2 w hwX
      · exact hb3
      · exact (hij_iff (1, 0)).mpr (by rw [hpairs1]; decide)
      · exact (hij_iff (2, 1)).mpr (by rw [hpairs1]; decide)
      · exact (hij_iff (3, 1)).mpr (by rw [hpairs1]; decide)
      · exact htop_word
    have hinit1 : StateSound C P Q 1 initState1 := by
      refine ⟨rfl, rfl, fun i hi => ?_, fun i hi => ?_, hknown1⟩
      · rcases Nat.lt_or_eq_of_le hi with h0 | rfl
        · obtain rfl : i = 0 := by omega
          exact hp0_eq
        · exact hp1_eq
      · rcases Nat.lt_or_eq_of_le hi with h0 | rfl
        · obtain rfl : i = 0 := by omega
          exact hq0_eq
        · exact hq1_eq
    exact runChain_sound hC hCfin hX2 hCap hPp hQp hP0 hQ0 heq hd2 he1 hPa0 hQa0 hinit1 cert_j1_ok

end ShorAndStrongTriangle
