module

public import ComplexityFMCInclusion.BinaryLocking

/-!
# Recovering a Proper 3-Coloring from a Bounded Completion (Section 4.4)

This module formalizes Section 4.4 (*Recovering a proper coloring*) of
*Complexity of finite maximal code inclusion*:

Given `P : BinaryParams`, `n m : ℕ`, `assign : TokenAssignment P n m`, `src dst : Fin m → Fin n`,
and any finite maximal binary code `C : Set (List AB)` containing
`D_bin P assign.d assign.e src dst` with maximum word length at most `L = 2 * P.p + 3 * (2 * P.r) - 1`:
1. Obtain normalized Reutenauer factors `PF, QF : FPS AB ℤ` from `reutenauer_factorization_fps`,
   and apply `PF_deg_eq`, `QF_deg_eq`, and `binary_locking`.
2. Prove `PF_h_prefix_eq_one`: `PF.coeff (hWord P ++ x.dropLast) = 1` for every
   `x ∈ X_set (2 * P.r)` with `x ≠ [AB.a]`.
3. Extract a 3-coloring `χ : Fin n → Fin 3` (`vertexColor`) from the monotone `0/1` sequence
   `q_s = QF.coeff (a^s ++ d_v)` via `VWord P (d_v)` and `h a^s d_v` (`0 ≤ s ≤ P.p`).
4. Prove `PF.coeff (a^{p-3} e_i a^{χ(src i)}) = PF.coeff (a^{p-2} e_i a^{χ(dst i)}) = 1` from
   `UWord` and `WWord`, and combine the telescoping/Farkas equations for `Y_i` and `Z_i` to prove
   `edge_colors_ne : χ (src i) ≠ χ (dst i)`.
5. Export the headline NO-direction theorems `binary_no_color_recovery` and
   `binary_no_color_recovery_edges`.
-/

set_option autoImplicit false


@[expose] public section

namespace ComplexityFMCInclusion

open BinaryNonfreeFactorization BinaryNonfreeFactorization.AB
open ReutenauerFactorization BoundedCodeFactors

section Helpers

private theorem alpha_sub_one_mul_coeff_nil (Q : FPS AB ℤ) :
    ((FPS.alpha AB - 1) * Q).coeff [] = -Q.coeff [] := by
  rw [sub_mul, one_mul, ReutenauerFactorization.sub_coeff, FPS.alpha_mul_coeff_nil, zero_sub]

private theorem alpha_sub_one_mul_coeff_cons (Q : FPS AB ℤ) (c : AB) (u : List AB) :
    ((FPS.alpha AB - 1) * Q).coeff (c :: u) = Q.coeff u - Q.coeff (c :: u) := by
  rw [sub_mul, one_mul, ReutenauerFactorization.sub_coeff, FPS.alpha_mul_coeff_cons]

private theorem char_coeff_eq_sum_mul_alpha_sub_one {C : Set (List AB)} {PF QF : FPS AB ℤ}
    (hfac : (FPS.char C : FPS AB ℤ) - 1 = PF * (FPS.alpha AB - 1) * QF)
    {w : List AB} (hw : w ≠ []) :
    (FPS.char C : FPS AB ℤ).coeff w =
      ∑ l ∈ Finset.range (w.length + 1),
        PF.coeff (w.take l) * ((FPS.alpha AB - 1) * QF).coeff (w.drop l) := by
  have h1 := congrArg (fun F : FPS AB ℤ => F.coeff w) hfac
  rw [ReutenauerFactorization.sub_coeff, ReutenauerFactorization.one_coeff, ite_eq_right hw,
    sub_zero, mul_assoc, mul_coeff] at h1
  have hs := Fin.sum_univ_eq_sum_range
    (fun l : ℕ => PF.coeff (w.take l) * ((FPS.alpha AB - 1) * QF).coeff (w.drop l))
    (w.length + 1)
  exact h1.trans hs

private theorem char_coeff_eq_sum_split {C : Set (List AB)} {PF QF : FPS AB ℤ}
    (hfac : (FPS.char C : FPS AB ℤ) - 1 = PF * (FPS.alpha AB - 1) * QF)
    {w : List AB} (hw : w ≠ []) :
    (FPS.char C : FPS AB ℤ).coeff w =
      (∑ l ∈ Finset.range w.length, PF.coeff (w.take l) * QF.coeff (w.drop (l + 1))) -
      (∑ l ∈ Finset.range (w.length + 1), PF.coeff (w.take l) * QF.coeff (w.drop l)) := by
  have hfac' : (FPS.char C : FPS AB ℤ) - 1 = PF * (FPS.alpha AB * QF) - PF * QF := by
    calc
      (FPS.char C : FPS AB ℤ) - 1 = PF * (FPS.alpha AB - 1) * QF := hfac
      _ = PF * (FPS.alpha AB * QF) - PF * QF := by noncomm_ring
  have hc := congrArg (fun F : FPS AB ℤ => F.coeff w) hfac'
  rw [ReutenauerFactorization.sub_coeff, ReutenauerFactorization.one_coeff, ite_eq_right hw,
    sub_zero, ReutenauerFactorization.sub_coeff, mul_coeff, mul_coeff] at hc
  have hs1 : (∑ i : Fin (w.length + 1),
      PF.coeff (w.take i) * (FPS.alpha AB * QF).coeff (w.drop i)) =
      ∑ l ∈ Finset.range w.length, PF.coeff (w.take l) * QF.coeff (w.drop (l + 1)) := by
    have hsu := Fin.sum_univ_eq_sum_range
      (fun l : ℕ => PF.coeff (w.take l) * (FPS.alpha AB * QF).coeff (w.drop l))
      (w.length + 1)
    rw [hsu, Finset.sum_range_succ, List.drop_length, FPS.alpha_mul_coeff_nil, mul_zero, add_zero]
    refine Finset.sum_congr rfl fun l hl => ?_
    have hl_lt : l < w.length := Finset.mem_range.mp hl
    have hdrop : w.drop l = w[l] :: w.drop (l + 1) :=
      List.drop_eq_getElem_cons hl_lt
    rw [hdrop, FPS.alpha_mul_coeff_cons]
  have hs2 : (∑ i : Fin (w.length + 1), PF.coeff (w.take i) * QF.coeff (w.drop i)) =
      ∑ l ∈ Finset.range (w.length + 1), PF.coeff (w.take l) * QF.coeff (w.drop l) :=
    Fin.sum_univ_eq_sum_range (fun l : ℕ => PF.coeff (w.take l) * QF.coeff (w.drop l))
      (w.length + 1)
  rw [hs1, hs2] at hc
  exact hc

private theorem char_coeff_zero_or_one (C : Set (List AB)) (w : List AB) :
    (FPS.char C : FPS AB ℤ).coeff w = 0 ∨ (FPS.char C : FPS AB ℤ).coeff w = 1 := by
  classical
  rw [FPS.char_coeff]
  split_ifs <;> simp

private theorem tokenPool_decomp {r : ℕ} (_hr : 2 ≤ r) {t : List AB} (ht : t ∈ tokenPool r) :
    ∃ mid : List AB, t = AB.b :: (mid ++ [AB.b]) ∧
      mid.length = 2 * r - 2 ∧ bCount mid = r - 2 := by
  simp only [tokenPool, List.mem_map, mem_exactBWords] at ht
  rcases ht with ⟨mid, ⟨hlen, hb⟩, rfl⟩
  exact ⟨mid, rfl, hlen, hb⟩

private theorem tokenPool_dropLast_spec {r : ℕ} (hr : 2 ≤ r) {t : List AB} (ht : t ∈ tokenPool r) :
    t.dropLast.head? = some AB.b ∧ t.dropLast.length = 2 * r - 1 ∧
      bCount t.dropLast = r - 1 := by
  obtain ⟨mid, rfl, hlen, hb⟩ := tokenPool_decomp hr ht
  have hdl : (AB.b :: (mid ++ [AB.b])).dropLast = AB.b :: mid := by
    have hne : mid ++ [AB.b] ≠ [] := by simp
    rw [List.dropLast_cons_of_ne_nil hne, List.dropLast_concat]
  rw [hdl]
  refine ⟨rfl, ?_, ?_⟩
  · simp [hlen]; omega
  · rw [bCount_cons_b, hb]; omega

private theorem tokenPool_dropLast_mem_EX {r : ℕ} (hr : 2 ≤ r) {t : List AB}
    (ht : t ∈ tokenPool r) :
    t.dropLast ∈ EX_set (2 * r) := by
  obtain ⟨mid, rfl, hlen, _⟩ := tokenPool_decomp hr ht
  have hdl : (AB.b :: (mid ++ [AB.b])).dropLast = AB.b :: mid := by
    have hne : mid ++ [AB.b] ≠ [] := by simp
    rw [List.dropLast_cons_of_ne_nil hne, List.dropLast_concat]
  rw [hdl, mem_EX_set]
  right
  exact ⟨mid, by omega, rfl⟩

private theorem P0_fps_coeff_a_append_token_dropLast {P : BinaryParams} {t : List AB}
    (ht : t ∈ tokenPool P.r) (i : ℕ) :
    (P0_fps P).coeff (List.replicate i AB.a ++ t.dropLast) = if i = 0 then 1 else 0 := by
  classical
  have hr2 : 2 ≤ P.r := by have := P.hr; omega
  obtain ⟨hhead, hlen, _⟩ := tokenPool_dropLast_spec hr2 ht
  have hEX_mem : t.dropLast ∈ EX_set (2 * P.r) := tokenPool_dropLast_mem_EX hr2 ht
  rw [P0_fps_expand, ReutenauerFactorization.add_coeff, FPS.single_mul_coeff]
  have h1 : (FPS.char (EX_set (2 * P.r) : Set (List AB)) : FPS AB ℤ).coeff
      (List.replicate i AB.a ++ t.dropLast) = if i = 0 then 1 else 0 := by
    rw [FPS.char_coeff]
    cases i with
    | zero => simp [hEX_mem]
    | succ i' =>
      rw [ite_eq_right (Nat.succ_ne_zero i'), ite_eq_right]
      intro hmem
      rw [Finset.mem_coe, mem_EX_set] at hmem
      rcases hmem with hnil | ⟨u, _, hu⟩
      · simp at hnil
      · simp [List.replicate_succ] at hu
  have h2 : (if hWord P <+: List.replicate i AB.a ++ t.dropLast then
      (1 : ℤ) * (FPS.char (EX_set (2 * P.r) : Set (List AB)) : FPS AB ℤ).coeff
        ((List.replicate i AB.a ++ t.dropLast).drop (hWord P).length) else 0) = 0 := by
    split_ifs with hpre
    · exfalso
      rcases hpre with ⟨s, hs⟩
      have hlen_le : (hWord P).length ≤ (List.replicate i AB.a ++ t.dropLast).length := by
        rw [← hs, List.length_append]; omega
      rw [List.length_append, List.length_replicate, hWord_length, hlen] at hlen_le
      have hdl_ne : t.dropLast ≠ [] := by
        intro hnil; rw [hnil] at hhead; simp at hhead
      have hp_le_i : P.p ≤ i := by
        by_contra hlt
        have hi_lt : i < P.p := Nat.lt_of_not_ge hlt
        have hget := congrArg (fun l : List AB => l[i]?) hs
        have hL : (hWord P ++ s)[i]? = some AB.a := by
          rw [hWord, List.append_assoc, List.getElem?_append_left (by simp; omega),
            List.getElem?_replicate, ite_eq_left hi_lt]
        rcases List.exists_cons_of_ne_nil hdl_ne with ⟨c, r, hcr⟩
        have hcb : c = AB.b := Option.some.inj (by simpa [hcr] using hhead)
        subst hcb
        have hR : (List.replicate i AB.a ++ t.dropLast)[i]? = some AB.b := by
          rw [List.getElem?_append_right (by simp)]
          simp [hcr]
        rw [hL, hR] at hget
        cases hget
      have hi_le_p : i ≤ P.p := by
        by_contra hlt
        have hp_lt : P.p < i := Nat.lt_of_not_ge hlt
        have hget := congrArg (fun l : List AB => l[P.p]?) hs
        have hL : (hWord P ++ s)[P.p]? = some AB.b := by
          rw [hWord, List.append_assoc, List.getElem?_append_right (by simp)]
          simp [zWord]
        have hR : (List.replicate i AB.a ++ t.dropLast)[P.p]? = some AB.a := by
          rw [List.getElem?_append_left (by simp; omega), List.getElem?_replicate, ite_eq_left hp_lt]
        rw [hL, hR] at hget
        cases hget
      omega
    · rfl
  have hsum : (FPS.char (EX_set (2 * P.r) : Set (List AB)) : FPS AB ℤ).coeff
      (List.replicate i AB.a ++ t.dropLast) +
      (if hWord P <+: List.replicate i AB.a ++ t.dropLast then
        (1 : ℤ) * (FPS.char (EX_set (2 * P.r) : Set (List AB)) : FPS AB ℤ).coeff
          ((List.replicate i AB.a ++ t.dropLast).drop (hWord P).length) else 0) =
      if i = 0 then 1 else 0 := by
    convert congrArg₂ (· + ·) h1 h2
    simp
  convert hsum

private theorem token_drop_append_a_QF_coeff_zero {P : BinaryParams}
    {QF : FPS AB ℤ}
    (hlock : ∀ w : List AB, w.count AB.b < P.r → QF.coeff w = (Q0_fps P).coeff w)
    {t : List AB} (ht : t ∈ tokenPool P.r)
    {s j : ℕ} (hs1 : 1 ≤ s) (hs_lt : s < t.length) (hj : j < 2 * P.r - 1) :
    QF.coeff (t.drop s ++ List.replicate j AB.a) = 0 := by
  have hr2 : 2 ≤ P.r := by have := P.hr; omega
  obtain ⟨mid, rfl, hlen, hb⟩ := tokenPool_decomp hr2 ht
  have hs_le : s - 1 < (mid ++ [AB.b]).length := by
    simp only [List.length_cons] at hs_lt
    omega
  have hdrop_eq : (AB.b :: (mid ++ [AB.b])).drop s = (mid ++ [AB.b]).drop (s - 1) := by
    cases s with
    | zero => omega
    | succ s' => simp
  have hne : (mid ++ [AB.b]).drop (s - 1) ≠ [] := by
    intro hnil
    have hlen0 := congrArg List.length hnil
    rw [List.length_drop, List.length_nil] at hlen0
    omega
  have hb_le : bCount ((mid ++ [AB.b]).drop (s - 1)) ≤ P.r - 1 := by
    have h1 := List.drop_suffix (s - 1) (mid ++ [AB.b])
    rcases h1 with ⟨pre, hpre⟩
    have hbc := congrArg bCount hpre
    rw [bCount_append, bCount_append, hb, bCount_singleton_b] at hbc
    omega
  have hb_pos : 1 ≤ bCount ((mid ++ [AB.b]).drop (s - 1)) := by
    have hlast : ((mid ++ [AB.b]).drop (s - 1)).getLast? = some AB.b := by
      have h1 := List.drop_suffix (s - 1) (mid ++ [AB.b])
      rcases h1 with ⟨pre, hpre⟩
      have heq := congrArg List.getLast? hpre
      rw [List.getLast?_append_of_ne_nil _ hne, List.getLast?_append_of_ne_nil _ (by simp)] at heq
      simpa using heq
    have hmem : AB.b ∈ (mid ++ [AB.b]).drop (s - 1) := List.mem_of_getLast? hlast
    exact List.count_pos_iff.mpr hmem
  have hbw_lt : ((AB.b :: (mid ++ [AB.b])).drop s ++ List.replicate j AB.a).count AB.b < P.r := by
    change bCount ((AB.b :: (mid ++ [AB.b])).drop s ++ List.replicate j AB.a) < P.r
    rw [bCount_append, hdrop_eq, bCount_replicate_a, add_zero]
    omega
  rw [hlock _ hbw_lt, hdrop_eq]
  by_cases hb2 : 2 ≤ bCount ((mid ++ [AB.b]).drop (s - 1))
  · apply Q0_fps_coeff_bCount_ge_two
    rw [bCount_append, bCount_replicate_a, add_zero]
    exact hb2
  · have hb1 : bCount ((mid ++ [AB.b]).drop (s - 1)) = 1 := by omega
    have hlast : ((mid ++ [AB.b]).drop (s - 1)).getLast? = some AB.b := by
      have h1 := List.drop_suffix (s - 1) (mid ++ [AB.b])
      rcases h1 with ⟨pre, hpre⟩
      have heq := congrArg List.getLast? hpre
      rw [List.getLast?_append_of_ne_nil _ hne, List.getLast?_append_of_ne_nil _ (by simp)] at heq
      simpa using heq
    have hget_last := List.dropLast_append_getLast hne
    have hgl : ((mid ++ [AB.b]).drop (s - 1)).getLast hne = AB.b := by
      have := List.getLast?_eq_some_getLast hne
      rw [hlast] at this
      exact Option.some.inj this.symm
    rw [hgl] at hget_last
    have hdl_b : bCount ((mid ++ [AB.b]).drop (s - 1)).dropLast = 0 := by
      have hbc := congrArg bCount hget_last
      rw [bCount_append, bCount_singleton_b, hb1] at hbc
      omega
    rw [bCount_eq_zero_iff] at hdl_b
    have hform : (mid ++ [AB.b]).drop (s - 1) ++ List.replicate j AB.a =
        List.replicate ((mid ++ [AB.b]).drop (s - 1)).dropLast.length AB.a ++ [AB.b] ++
          List.replicate j AB.a := by
      conv_lhs => rw [← hget_last]; rw [hdl_b]
    rw [hform, Q0_fps_coeff_bCount_one, ite_eq_right]
    rintro ⟨_, hj_eq⟩
    omega

private theorem PF_h_a_take_eq {P : BinaryParams} {PF : FPS AB ℤ}
    (hlock : ∀ w : List AB, w.count AB.b < P.r → PF.coeff w = (P0_fps P).coeff w)
    (s : ℕ) (dv : List AB) (l : ℕ) (hl : l ≤ P.p + 2 * P.r + s) :
    PF.coeff ((hWord P ++ List.replicate s AB.a ++ dv).take l) =
      if l = 0 ∨ l = P.p + 2 * P.r then 1 else 0 := by
  have hr4 : 4 ≤ P.r := P.hr
  have hk1 : 1 ≤ 2 * P.r := by omega
  have hw_eq : hWord P ++ List.replicate s AB.a ++ dv =
      (List.replicate P.p AB.a ++ [AB.b] ++ List.replicate (2 * P.r - 1 + s) AB.a) ++ dv := by
    simp only [hWord, zWord, List.replicate_add, List.append_assoc, List.cons_append, List.nil_append]
  have hpre_len : (List.replicate P.p AB.a ++ [AB.b] ++ List.replicate (2 * P.r - 1 + s) AB.a).length =
      P.p + 2 * P.r + s := by
    simp only [List.length_append, List.length_replicate, List.length_singleton]
    omega
  rw [hw_eq, List.take_append_of_le_length (by omega)]
  by_cases hlp : l ≤ P.p
  · have htake : (List.replicate P.p AB.a ++ [AB.b] ++
        List.replicate (2 * P.r - 1 + s) AB.a).take l = List.replicate l AB.a := by
      rw [List.append_assoc, List.take_append_of_le_length (by simp; omega), List.take_replicate,
        Nat.min_eq_left hlp]
    rw [htake, hlock _ (by change bCount (List.replicate l AB.a) < P.r; simp; omega),
      P0_fps_coeff_replicate_a]
    by_cases hl0 : l = 0
    · simp [hl0]
    · have hne : l ≠ P.p + 2 * P.r := by omega
      simp [hl0, hne]
  · have htake : (List.replicate P.p AB.a ++ [AB.b] ++
        List.replicate (2 * P.r - 1 + s) AB.a).take l =
        List.replicate P.p AB.a ++ [AB.b] ++ List.replicate (l - P.p - 1) AB.a := by
      have hl_gt : P.p < l := Nat.lt_of_not_ge hlp
      have hpre1 : (List.replicate P.p AB.a ++ [AB.b]).length = P.p + 1 := by simp
      rw [List.take_append, List.take_of_length_le (by omega), hpre1, List.take_replicate,
        Nat.min_eq_left (by omega), show l - (P.p + 1) = l - P.p - 1 by omega]
    rw [htake, hlock _ (by
        change bCount (List.replicate P.p AB.a ++ [AB.b] ++ List.replicate (l - P.p - 1) AB.a) < P.r
        simp only [bCount_append, bCount_replicate_a, bCount_singleton_b]
        omega),
      P0_fps_coeff_bCount_one]
    have hp0 : P.p ≠ 0 := by have := P.p_ge_29; omega
    have hne0 : l ≠ 0 := by omega
    have hcond : ((P.p = 0 ∧ l - P.p - 1 < 2 * P.r - 1) ∨
        (P.p = P.p ∧ l - P.p - 1 = 2 * P.r - 1)) ↔ l = P.p + 2 * P.r := by
      omega
    by_cases heq : l = P.p + 2 * P.r
    · rw [ite_eq_left (hcond.mpr heq), ite_eq_left (Or.inr heq)]
    · rw [ite_eq_right (mt hcond.mp heq), ite_eq_right (by simp [hne0, heq])]

end Helpers

section PrefixH

/-- For any `x ∈ X_set (2 * P.r) \ {[AB.a]}`, `PF.coeff (hWord P ++ x.dropLast) = 1`. -/
theorem PF_h_prefix_eq_one {P : BinaryParams} {n m : ℕ}
    {assign : TokenAssignment P n m} {src dst : Fin m → Fin n}
    {C : Set (List AB)}
    (hD_sub : (D_bin P assign.d assign.e src dst : Set (List AB)) ⊆ C)
    (hC_len : ∀ w ∈ C, w.length ≤ 2 * P.p + 3 * (2 * P.r) - 1)
    {PF QF : FPS AB ℤ} (hPF : PF.IsPoly) (hQF : QF.IsPoly)
    (hPF0 : PF.coeff [] = 1) (hQF0 : QF.coeff [] = 1)
    (hfac : (FPS.char C : FPS AB ℤ) - 1 = PF * (FPS.alpha AB - 1) * QF)
    {x : List AB} (hx : x ∈ X_set (2 * P.r)) (hx_ne : x ≠ [AB.a]) :
    PF.coeff (hWord P ++ x.dropLast) = 1 := by
  have hr1 : 1 ≤ P.r := by have := P.hr; omega
  have hr4 : 4 ≤ P.r := P.hr
  have hk8 : 8 ≤ 2 * P.r := P.k_ge_8
  have hp29 : 29 ≤ P.p := P.p_ge_29
  have hPF_deg : PF.deg = P.p + 2 * (2 * P.r) - 1 :=
    PF_deg_eq hD_sub hC_len hPF hQF hPF0 hQF0 hfac
  have hQF_deg : QF.deg = P.p + 2 * P.r - 1 :=
    QF_deg_eq hD_sub hC_len hPF hQF hPF0 hQF0 hfac
  have hlock := binary_locking hD_sub hC_len hPF hQF hPF0 hQF0 hfac
  have hx_len : x.length = 2 * P.r := by
    rcases mem_X_set.mp hx with rfl | ⟨u, hu, rfl⟩
    · exact absurd rfl hx_ne
    · simp [hu]; omega
  have hx_ne_nil : x ≠ [] := X_set_ne_nil hx
  let w := hWord P ++ x ++ List.replicate (P.p - 1) AB.a ++ zWord (2 * P.r)
  have hw_len : w.length = 2 * P.p + 3 * (2 * P.r) - 1 := by
    simp only [w, List.length_append, hWord_length, hx_len, List.length_replicate,
      zWord_length (by omega : 1 ≤ 2 * P.r)]
    omega
  have hw_D : w ∈ D_bin P assign.d assign.e src dst := by
    let u := x ++ List.replicate (P.p - 1) AB.a ++ zWord (2 * P.r)
    have hu_x : u ∈ B0_xWords P :=
      mem_B0_xWords.mpr ⟨x, Finset.mem_erase.mpr ⟨hx_ne, hx⟩, P.p - 1, by omega, Or.inr rfl⟩
    have hu_nez : u ≠ zWord (2 * P.r) := by
      intro heq
      have hl := congrArg List.length heq
      simp only [u, List.length_append, hx_len, List.length_replicate,
        zWord_length (by omega : 1 ≤ 2 * P.r)] at hl
      omega
    have huB : u ∈ B0_set P := mem_B0_set.mpr (Or.inr (Or.inr ⟨hu_x, hu_nez⟩))
    have hw_eq : w = hWord P ++ u := by simp [w, u, List.append_assoc]
    have hwG : w ∈ G_set P := hw_eq ▸ Finset.mem_union_right _ (Finset.mem_image.mpr ⟨u, huB, rfl⟩)
    have hw_ndel : w ∉ delWords P assign.d assign.e := by
      intro hdel
      have hdel_len : w.length ≤ P.p + 2 * (2 * P.r) + 2 := by
        simp only [delWords, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
          Finset.mem_range, Finset.mem_insert, Finset.mem_singleton] at hdel
        rcases hdel with ⟨v, hv | hv⟩ | ⟨i, j, hj, hi | hi⟩
        · rw [hv]; have := tokenPool_length_eq hr1 (assign.hd_pool v); omega
        · rw [hv]; have := tokenPool_length_eq hr1 (assign.hd_pool v)
          simp [hWord_length, this]; omega
        · rw [hi]; have := tokenPool_length_eq hr1 (assign.he_pool i); simp [this]; omega
        · rw [hi]; have := tokenPool_length_eq hr1 (assign.he_pool i)
          simp [hWord_length, this]; omega
      omega
    exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hwG, hw_ndel⟩)
  have hwC : w ∈ C := hD_sub hw_D
  have hw_ne : w ≠ [] := by
    intro hnil
    rw [hnil, List.length_nil] at hw_len
    omega
  have hlhs : (FPS.char C - 1 : FPS AB ℤ).coeff w = 1 := by
    rw [ReutenauerFactorization.sub_coeff, FPS.char_coeff_mem hwC,
      ReutenauerFactorization.one_coeff, ite_eq_right hw_ne, sub_zero]
  let pPre := hWord P ++ x.dropLast
  let mid : List AB := [x.getLast hx_ne_nil]
  let qSuf := List.replicate (P.p - 1) AB.a ++ zWord (2 * P.r)
  have hw_split : pPre ++ mid ++ qSuf = w := by
    simp only [pPre, mid, qSuf, w, List.append_assoc]
    congr 1
    rw [← List.append_assoc, List.dropLast_append_getLast hx_ne_nil]
  have hpPre_len : pPre.length = PF.deg := by
    simp only [pPre, List.length_append, hWord_length, List.length_dropLast, hx_len, hPF_deg]
    omega
  have hmid_len : mid.length = (FPS.alpha AB - 1 : FPS AB ℤ).deg := by
    rw [deg_alpha_sub_one]
    simp [mid]
  have hqSuf_len : qSuf.length = QF.deg := by
    simp only [qSuf, List.length_append, List.length_replicate,
      zWord_length (by omega : 1 ≤ 2 * P.r), hQF_deg]
    omega
  have hA1 : (FPS.alpha AB - 1 : FPS AB ℤ).IsPoly := FPS.isPoly_alpha.sub FPS.isPoly_one
  have hPF_ne : PF ≠ 0 := fun h0 => by
    have hc := congrArg (fun F : FPS AB ℤ => F.coeff []) h0
    rw [hPF0, ReutenauerFactorization.zero_coeff] at hc
    omega
  have hPA1_deg : (PF * (FPS.alpha AB - 1)).deg = PF.deg + 1 := by
    rw [FPS.deg_mul hPF hA1 hPF_ne alpha_sub_one_ne_zero, deg_alpha_sub_one]
  have hpm_len : (pPre ++ mid).length = (PF * (FPS.alpha AB - 1)).deg := by
    rw [List.length_append, hpPre_len, hPA1_deg]
    simp [mid]
  have hcoeff : (FPS.char C - 1 : FPS AB ℤ).coeff w =
      PF.coeff pPre * (FPS.alpha AB - 1 : FPS AB ℤ).coeff mid * QF.coeff qSuf := by
    rw [hfac, ← hw_split, FPS.mul_coeff_append_of_deg (hPF.mul hA1) hQF hpm_len hqSuf_len,
      FPS.mul_coeff_append_of_deg hPF hA1 hpPre_len hmid_len]
  have hmid_coeff : (FPS.alpha AB - 1 : FPS AB ℤ).coeff mid = 1 := by
    simp [mid]
  have hqSuf_b : qSuf.count AB.b < P.r := by
    change bCount qSuf < P.r
    dsimp [qSuf]
    rw [bCount_append, bCount_replicate_a, bCount_zWord (by omega)]
    omega
  have hqSuf_coeff : QF.coeff qSuf = 1 := by
    rw [(hlock qSuf hqSuf_b).2.1]
    have hq_form : qSuf =
        List.replicate (P.p - 1) AB.a ++ [AB.b] ++ List.replicate (2 * P.r - 1) AB.a := by
      simp [qSuf, zWord, List.append_assoc]
    rw [hq_form, Q0_fps_coeff_bCount_one, ite_eq_left ⟨by omega, rfl⟩]
  rw [hlhs, hmid_coeff, hqSuf_coeff, mul_one, mul_one] at hcoeff
  exact hcoeff.symm

end PrefixH

section VertexColor

/-- Vertex color extracted from `QF` by checking the jump location in `q_s = QF[a^s d_v]`. -/
def vertexColor (P : BinaryParams) (QF : FPS AB ℤ) {n : ℕ} (d : Fin n → List AB)
    (v : Fin n) : Fin 3 :=
  if QF.coeff (List.replicate (P.p - 1) AB.a ++ d v) = 1 then 0
  else if QF.coeff (List.replicate (P.p - 2) AB.a ++ d v) = 1 then 1
  else 2

private theorem qVal_p_sub_three_eq_one {P : BinaryParams} {n m : ℕ}
    {assign : TokenAssignment P n m} {src dst : Fin m → Fin n}
    {C : Set (List AB)}
    (hD_sub : (D_bin P assign.d assign.e src dst : Set (List AB)) ⊆ C)
    (hC_len : ∀ w ∈ C, w.length ≤ 2 * P.p + 3 * (2 * P.r) - 1)
    {PF QF : FPS AB ℤ} (hPF : PF.IsPoly) (hQF : QF.IsPoly)
    (hPF0 : PF.coeff [] = 1) (hQF0 : QF.coeff [] = 1)
    (hfac : (FPS.char C : FPS AB ℤ) - 1 = PF * (FPS.alpha AB - 1) * QF)
    (v : Fin n) :
    QF.coeff (List.replicate (P.p - 3) AB.a ++ assign.d v) = 1 := by
  have hr1 : 1 ≤ P.r := by have := P.hr; omega
  have hr4 : 4 ≤ P.r := P.hr
  have hk8 : 8 ≤ 2 * P.r := P.k_ge_8
  have hp29 : 29 ≤ P.p := P.p_ge_29
  have hPF_deg : PF.deg = P.p + 2 * (2 * P.r) - 1 :=
    PF_deg_eq hD_sub hC_len hPF hQF hPF0 hQF0 hfac
  have hQF_deg : QF.deg = P.p + 2 * P.r - 1 :=
    QF_deg_eq hD_sub hC_len hPF hQF hPF0 hQF0 hfac
  have hlock := binary_locking hD_sub hC_len hPF hQF hPF0 hQF0 hfac
  have hd_len : (assign.d v).length = 2 * P.r := tokenPool_length_eq hr1 (assign.hd_pool v)
  let V := VWord P (assign.d v)
  have hV_mem : V ∈ C := by
    apply hD_sub
    rw [Finset.mem_coe, D_bin, Finset.mem_union]
    right
    simp only [addWords, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    left; left; exact ⟨v, rfl⟩
  have hV_len : V.length = 2 * P.p + 3 * (2 * P.r) - 3 := by
    simp only [V, VWord, List.length_append, hWord_length,
      zWord_length (by omega : 1 ≤ 2 * P.r), List.length_replicate, hd_len]
    omega
  have hV_ne : V ≠ [] := by
    intro hnil; rw [hnil, List.length_nil] at hV_len; omega
  have hV_char : (FPS.char C : FPS AB ℤ).coeff V = 1 := FPS.char_coeff_mem hV_mem
  have hsplit := char_coeff_eq_sum_split hfac hV_ne
  rw [hV_char] at hsplit
  let k := 2 * P.r
  let q := fun s : ℕ => QF.coeff (List.replicate s AB.a ++ assign.d v)
  have hPF_b2 : ∀ t : ℕ, t < k - 1 →
      PF.coeff (hWord P ++ [AB.b] ++ List.replicate t AB.a) = 1 := by
    intro t ht
    let u := hWord P ++ [AB.b] ++ List.replicate t AB.a
    have hub : u.count AB.b < P.r := by
      change bCount u < P.r
      simp only [u, bCount_append, bCount_hWord, bCount_singleton_b, bCount_replicate_a]
      omega
    rw [(hlock u hub).1, P0_fps_expand, ReutenauerFactorization.add_coeff, FPS.single_mul_coeff]
    have hEX0 : (FPS.char (EX_set (2 * P.r) : Set (List AB)) : FPS AB ℤ).coeff u = 0 := by
      rw [FPS.char_coeff_not_mem]
      intro hmem
      rw [Finset.mem_coe, mem_EX_set] at hmem
      rcases hmem with hnil | ⟨w', _, hw'⟩
      · simp [u, hWord] at hnil
      · rcases Nat.exists_eq_succ_of_ne_zero (by omega : P.p ≠ 0) with ⟨p', hp'⟩
        simp [u, hWord, hp', List.replicate_succ] at hw'
    have hpre : hWord P <+: u := ⟨[AB.b] ++ List.replicate t AB.a, by simp [u, List.append_assoc]⟩
    have hdrop : u.drop (hWord P).length = [AB.b] ++ List.replicate t AB.a := by
      have h1 : u = hWord P ++ ([AB.b] ++ List.replicate t AB.a) := by simp [u, List.append_assoc]
      rw [h1, List.drop_left]
    have hmem_EX : [AB.b] ++ List.replicate t AB.a ∈ (EX_set (2 * P.r) : Set (List AB)) := by
      rw [Finset.mem_coe, mem_EX_set]
      right
      exact ⟨List.replicate t AB.a, by simp [ht, k], rfl⟩
    rw [hEX0, zero_add, ite_eq_left hpre, hdrop, FPS.char_coeff_mem hmem_EX, mul_one]
  have hV_take : ∀ l : ℕ, P.p + 2 * k - 3 ≤ l → l ≤ P.p + 2 * k - 1 →
      V.take l = hWord P ++ [AB.b] ++ List.replicate (l - (P.p + k + 1)) AB.a := by
    intro l hl1 hl2
    have hV_eq : V = (hWord P ++ [AB.b]) ++
        (List.replicate (k - 1) AB.a ++ List.replicate (P.p - 3) AB.a ++ assign.d v) := by
      simp [V, VWord, zWord, List.append_assoc, k]
    have hpre_len : (hWord P ++ [AB.b]).length = P.p + k + 1 := by
      simp [hWord_length, k]
    have hl_ge : P.p + k + 1 ≤ l := by omega
    rw [hV_eq, List.take_append, List.take_of_length_le (by omega), hpre_len]
    congr 1
    rw [List.append_assoc, List.take_append_of_le_length (by simp; omega), List.take_replicate,
      Nat.min_eq_left (by omega)]
  have hV_drop : ∀ m : ℕ, P.p + 2 * k - 2 ≤ m → m ≤ P.p + 2 * k →
      V.drop m = List.replicate (P.p + 2 * k - m + (P.p - 3)) AB.a ++ assign.d v := by
    intro m hm1 hm2
    have hV_eq : V = (hWord P ++ [AB.b] ++ List.replicate (k - 1) AB.a) ++
        (List.replicate (P.p - 3) AB.a ++ assign.d v) := by
      simp only [V, VWord, zWord, List.append_assoc, List.singleton_append, k]
    have hpre_len : (hWord P ++ [AB.b] ++ List.replicate (k - 1) AB.a).length = P.p + 2 * k := by
      simp [hWord_length, k]; omega
    have hdrop1 : (hWord P ++ [AB.b] ++ List.replicate (k - 1) AB.a).drop m =
        List.replicate (P.p + 2 * k - m) AB.a := by
      have hpre1 : (hWord P ++ [AB.b]).length = P.p + k + 1 := by simp [hWord_length, k]
      rw [List.drop_append, List.drop_of_length_le (by omega), List.nil_append, hpre1,
        List.drop_replicate]
      congr 1; omega
    have hdrop2 : (List.replicate (P.p - 3) AB.a ++ assign.d v).drop
        (m - (hWord P ++ [AB.b] ++ List.replicate (k - 1) AB.a).length) =
        List.replicate (P.p - 3) AB.a ++ assign.d v := by
      rw [hpre_len, show m - (P.p + 2 * k) = 0 by omega, List.drop_zero]
    rw [hV_eq, List.drop_append, hdrop1, hdrop2, ← List.append_assoc, ← List.replicate_add]
  have hsum1 : (∑ l ∈ Finset.range V.length, PF.coeff (V.take l) * QF.coeff (V.drop (l + 1))) =
      q (P.p - 1) + q (P.p - 2) + q (P.p - 3) := by
    have hzero : ∀ l ∈ Finset.range V.length,
        l ∉ Finset.Icc (P.p + 2 * k - 3) (P.p + 2 * k - 1) →
        PF.coeff (V.take l) * QF.coeff (V.drop (l + 1)) = 0 := by
      intro l hl hnot
      rw [Finset.mem_range] at hl
      rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hnot
      rcases hnot with hlt | hgt
      · have hdrop_deg : QF.deg < (V.drop (l + 1)).length := by
          rw [List.length_drop, hV_len, hQF_deg]
          omega
        rw [FPS.coeff_eq_zero_of_deg_lt hQF hdrop_deg, mul_zero]
      · have htake_deg : PF.deg < (V.take l).length := by
          rw [List.length_take_of_le hl.le, hPF_deg]
          omega
        rw [FPS.coeff_eq_zero_of_deg_lt hPF htake_deg, zero_mul]
    have hsub : Finset.Icc (P.p + 2 * k - 3) (P.p + 2 * k - 1) ⊆ Finset.range V.length := by
      intro l hl
      rw [Finset.mem_Icc] at hl
      rw [Finset.mem_range, hV_len]
      omega
    rw [← Finset.sum_subset hsub hzero]
    have hIcc : Finset.Icc (P.p + 2 * k - 3) (P.p + 2 * k - 1) =
        {P.p + 2 * k - 3, P.p + 2 * k - 2, P.p + 2 * k - 1} := by
      ext l; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
    rw [hIcc, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
      Finset.sum_singleton]
    have hP1 := hPF_b2 (k - 4) (by omega)
    have hP2 := hPF_b2 (k - 3) (by omega)
    have hP3 := hPF_b2 (k - 2) (by omega)
    rw [hV_take (P.p + 2 * k - 3) (by omega) (by omega),
      show P.p + 2 * k - 3 - (P.p + k + 1) = k - 4 by omega, hP1, one_mul,
      hV_take (P.p + 2 * k - 2) (by omega) (by omega),
      show P.p + 2 * k - 2 - (P.p + k + 1) = k - 3 by omega, hP2, one_mul,
      hV_take (P.p + 2 * k - 1) (by omega) (by omega),
      show P.p + 2 * k - 1 - (P.p + k + 1) = k - 2 by omega, hP3, one_mul]
    rw [hV_drop (P.p + 2 * k - 3 + 1) (by omega) (by omega),
      hV_drop (P.p + 2 * k - 2 + 1) (by omega) (by omega),
      hV_drop (P.p + 2 * k - 1 + 1) (by omega) (by omega)]
    have ha1 : P.p + 2 * k - (P.p + 2 * k - 3 + 1) + (P.p - 3) = P.p - 1 := by omega
    have ha2 : P.p + 2 * k - (P.p + 2 * k - 2 + 1) + (P.p - 3) = P.p - 2 := by omega
    have ha3 : P.p + 2 * k - (P.p + 2 * k - 1 + 1) + (P.p - 3) = P.p - 3 := by omega
    rw [ha1, ha2, ha3]
    change q (P.p - 1) + (q (P.p - 2) + q (P.p - 3)) = q (P.p - 1) + q (P.p - 2) + q (P.p - 3)
    ring
  have hsum2 : (∑ l ∈ Finset.range (V.length + 1), PF.coeff (V.take l) * QF.coeff (V.drop l)) =
      q (P.p - 1) + q (P.p - 2) := by
    have hzero : ∀ l ∈ Finset.range (V.length + 1),
        l ∉ Finset.Icc (P.p + 2 * k - 2) (P.p + 2 * k - 1) →
        PF.coeff (V.take l) * QF.coeff (V.drop l) = 0 := by
      intro l hl hnot
      rw [Finset.mem_range] at hl
      rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hnot
      rcases hnot with hlt | hgt
      · have hdrop_deg : QF.deg < (V.drop l).length := by
          rw [List.length_drop, hV_len, hQF_deg]
          omega
        rw [FPS.coeff_eq_zero_of_deg_lt hQF hdrop_deg, mul_zero]
      · have htake_deg : PF.deg < (V.take l).length := by
          rw [List.length_take_of_le (by omega), hPF_deg]
          omega
        rw [FPS.coeff_eq_zero_of_deg_lt hPF htake_deg, zero_mul]
    have hsub : Finset.Icc (P.p + 2 * k - 2) (P.p + 2 * k - 1) ⊆ Finset.range (V.length + 1) := by
      intro l hl
      rw [Finset.mem_Icc] at hl
      rw [Finset.mem_range, hV_len]
      omega
    rw [← Finset.sum_subset hsub hzero]
    have hIcc : Finset.Icc (P.p + 2 * k - 2) (P.p + 2 * k - 1) =
        {P.p + 2 * k - 2, P.p + 2 * k - 1} := by
      ext l; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
    rw [hIcc, Finset.sum_insert (by simp; omega), Finset.sum_singleton]
    have hP2 := hPF_b2 (k - 3) (by omega)
    have hP3 := hPF_b2 (k - 2) (by omega)
    rw [hV_take (P.p + 2 * k - 2) (by omega) (by omega),
      show P.p + 2 * k - 2 - (P.p + k + 1) = k - 3 by omega, hP2, one_mul,
      hV_take (P.p + 2 * k - 1) (by omega) (by omega),
      show P.p + 2 * k - 1 - (P.p + k + 1) = k - 2 by omega, hP3, one_mul,
      hV_drop (P.p + 2 * k - 2) (by omega) (by omega),
      hV_drop (P.p + 2 * k - 1) (by omega) (by omega)]
    have ha1 : P.p + 2 * k - (P.p + 2 * k - 2) + (P.p - 3) = P.p - 1 := by omega
    have ha2 : P.p + 2 * k - (P.p + 2 * k - 1) + (P.p - 3) = P.p - 2 := by omega
    rw [ha1, ha2]
  rw [hsum1, hsum2] at hsplit
  dsimp [q] at hsplit ⊢
  omega

private theorem char_C_h_a_dv_eq {P : BinaryParams} {n m : ℕ}
    {assign : TokenAssignment P n m} {src dst : Fin m → Fin n}
    {C : Set (List AB)}
    (hD_sub : (D_bin P assign.d assign.e src dst : Set (List AB)) ⊆ C)
    (hC_len : ∀ w ∈ C, w.length ≤ 2 * P.p + 3 * (2 * P.r) - 1)
    {PF QF : FPS AB ℤ} (hPF : PF.IsPoly) (hQF : QF.IsPoly)
    (hPF0 : PF.coeff [] = 1) (hQF0 : QF.coeff [] = 1)
    (hfac : (FPS.char C : FPS AB ℤ) - 1 = PF * (FPS.alpha AB - 1) * QF)
    (v : Fin n) {s : ℕ} (hs : s ≤ P.p) :
    (FPS.char C : FPS AB ℤ).coeff (hWord P ++ List.replicate s AB.a ++ assign.d v) =
      (if s = 0 then 1 else QF.coeff (List.replicate (s - 1) AB.a ++ assign.d v)) -
        QF.coeff (List.replicate s AB.a ++ assign.d v) := by
  have hr1 : 1 ≤ P.r := by have := P.hr; omega
  have hr4 : 4 ≤ P.r := P.hr
  have hk8 : 8 ≤ 2 * P.r := P.k_ge_8
  have hp29 : 29 ≤ P.p := P.p_ge_29
  have hPF_deg : PF.deg = P.p + 2 * (2 * P.r) - 1 :=
    PF_deg_eq hD_sub hC_len hPF hQF hPF0 hQF0 hfac
  have hQF_deg : QF.deg = P.p + 2 * P.r - 1 :=
    QF_deg_eq hD_sub hC_len hPF hQF hPF0 hQF0 hfac
  have hlock := binary_locking hD_sub hC_len hPF hQF hPF0 hQF0 hfac
  have hd_len : (assign.d v).length = 2 * P.r := tokenPool_length_eq hr1 (assign.hd_pool v)
  have hd_X : assign.d v ∈ X_set (2 * P.r) := (tokenPool_mem_spec hr1 (assign.hd_pool v)).1
  have hd_nea : assign.d v ≠ [AB.a] := (tokenPool_mem_spec hr1 (assign.hd_pool v)).2.2
  let k := 2 * P.r
  let w := hWord P ++ List.replicate s AB.a ++ assign.d v
  have hw_len : w.length = P.p + 2 * k + s := by
    simp only [w, List.length_append, hWord_length, List.length_replicate, hd_len, k]
    omega
  have hw_ne : w ≠ [] := by
    intro hnil; rw [hnil, List.length_nil] at hw_len; omega
  have hsplit := char_coeff_eq_sum_split hfac hw_ne
  have hw_drop_ge : ∀ m : ℕ, P.p + k + s + 1 ≤ m → m < w.length →
      QF.coeff (w.drop m) = 0 := by
    intro m hm1 hm2
    have hpre_len : (hWord P ++ List.replicate s AB.a).length = P.p + k + s := by
      simp [hWord_length, k]
    have hdrop : w.drop m = (assign.d v).drop (m - (P.p + k + s)) := by
      dsimp [w]
      rw [List.drop_append, List.drop_of_length_le (by omega), List.nil_append, hpre_len]
    rw [hdrop]
    have h0 := token_drop_append_a_QF_coeff_zero (fun u hu => (hlock u hu).2.1)
      (assign.hd_pool v) (s := m - (P.p + k + s)) (j := 0) (by omega)
      (by rw [hd_len]; dsimp [k] at *; omega) (by omega)
    simpa using h0
  have hsum1 : (∑ l ∈ Finset.range w.length, PF.coeff (w.take l) * QF.coeff (w.drop (l + 1))) =
      if s = 0 then 1 else QF.coeff (List.replicate (s - 1) AB.a ++ assign.d v) := by
    by_cases hs0 : s = 0
    · subst hs0
      rw [ite_eq_left rfl]
      have hmem_last : w.length - 1 ∈ Finset.range w.length := by
        rw [Finset.mem_range]; omega
      rw [Finset.sum_eq_single (w.length - 1)]
      · have htake_last : w.take (w.length - 1) = hWord P ++ (assign.d v).dropLast := by
          have h1 : w = hWord P ++ assign.d v := by simp [w]
          rw [h1, List.length_append, hd_len]
          have hlen_sub : (hWord P).length + 2 * P.r - 1 = (hWord P).length + (2 * P.r - 1) := by
            omega
          rw [hlen_sub, List.take_append, List.take_of_length_le (by omega), Nat.add_sub_cancel_left,
            ← hd_len, ← List.dropLast_eq_take]
        have hdrop_last : w.drop (w.length - 1 + 1) = [] := by
          rw [show w.length - 1 + 1 = w.length by omega, List.drop_length]
        rw [htake_last, hdrop_last,
          PF_h_prefix_eq_one hD_sub hC_len hPF hQF hPF0 hQF0 hfac hd_X hd_nea, hQF0, mul_one]
      · intro l hl hne
        rw [Finset.mem_range] at hl
        by_cases hl_pre : l ≤ P.p + k
        · rw [PF_h_a_take_eq (fun u hu => (hlock u hu).1) 0 (assign.d v) l (by dsimp [k] at *; omega)]
          split_ifs with h0k
          · rcases h0k with rfl | rfl
            · have hdeg : QF.deg < (w.drop 1).length := by
                rw [List.length_drop, hw_len, hQF_deg]; omega
              rw [FPS.coeff_eq_zero_of_deg_lt hQF hdeg, mul_zero]
            · have h0 := hw_drop_ge (P.p + k + 1) (by omega) (by rw [hw_len]; omega)
              rw [h0, mul_zero]
          · rw [zero_mul]
        · have h0 := hw_drop_ge (l + 1) (by omega) (by rw [hw_len]; omega)
          rw [h0, mul_zero]
      · intro hmem; exact absurd hmem_last hmem
    · rw [ite_eq_right hs0]
      have hmem_pk : P.p + k ∈ Finset.range w.length := by
        rw [Finset.mem_range, hw_len]; omega
      rw [Finset.sum_eq_single (P.p + k)]
      · rw [PF_h_a_take_eq (fun u hu => (hlock u hu).1) s (assign.d v) (P.p + k)
            (by dsimp [k]; omega),
          ite_eq_left (Or.inr rfl), one_mul]
        have hdrop_eq : w.drop (P.p + k + 1) = List.replicate (s - 1) AB.a ++ assign.d v := by
          have h1 : w = hWord P ++ (List.replicate s AB.a ++ assign.d v) := by
            simp [w, List.append_assoc]
          have hlen_h : (hWord P).length = P.p + k := hWord_length P
          rw [h1, List.drop_append, List.drop_of_length_le (by omega), List.nil_append, hlen_h,
            show P.p + k + 1 - (P.p + k) = 1 by omega, List.drop_append_of_le_length (by simp; omega),
            List.drop_replicate]
        rw [hdrop_eq]
      · intro l hl hne
        rw [Finset.mem_range] at hl
        by_cases hl_pre : l ≤ P.p + k + s
        · rw [PF_h_a_take_eq (fun u hu => (hlock u hu).1) s (assign.d v) l (by dsimp [k] at *; omega)]
          split_ifs with h0k
          · rcases h0k with rfl | rfl
            · have hdeg : QF.deg < (w.drop 1).length := by
                rw [List.length_drop, hw_len, hQF_deg]; omega
              rw [FPS.coeff_eq_zero_of_deg_lt hQF hdeg, mul_zero]
            · exact absurd rfl hne
          · rw [zero_mul]
        · by_cases hl_last : l = w.length - 1
          · have hdeg : PF.deg < (w.take l).length := by
              rw [List.length_take_of_le hl.le, hl_last, hw_len, hPF_deg]; omega
            rw [FPS.coeff_eq_zero_of_deg_lt hPF hdeg, zero_mul]
          · have h0 := hw_drop_ge (l + 1) (by omega) (by omega)
            rw [h0, mul_zero]
      · intro hmem; exact absurd hmem_pk hmem
  have hsum2 : (∑ l ∈ Finset.range (w.length + 1), PF.coeff (w.take l) * QF.coeff (w.drop l)) =
      QF.coeff (List.replicate s AB.a ++ assign.d v) := by
    have hmem_pk : P.p + k ∈ Finset.range (w.length + 1) := by
      rw [Finset.mem_range, hw_len]; omega
    rw [Finset.sum_eq_single (P.p + k)]
    · rw [PF_h_a_take_eq (fun u hu => (hlock u hu).1) s (assign.d v) (P.p + k)
          (by dsimp [k]; omega),
        ite_eq_left (Or.inr rfl), one_mul]
      have hdrop_eq : w.drop (P.p + k) = List.replicate s AB.a ++ assign.d v := by
        have h1 : w = hWord P ++ (List.replicate s AB.a ++ assign.d v) := by
          simp [w, List.append_assoc]
        have hlen_h : (hWord P).length = P.p + k := hWord_length P
        rw [h1, ← hlen_h, List.drop_left]
      rw [hdrop_eq]
    · intro l hl hne
      rw [Finset.mem_range] at hl
      by_cases hl_pre : l ≤ P.p + k + s
      · rw [PF_h_a_take_eq (fun u hu => (hlock u hu).1) s (assign.d v) l (by dsimp [k] at *; omega)]
        split_ifs with h0k
        · rcases h0k with rfl | rfl
          · have hdeg : QF.deg < (w.drop 0).length := by
              rw [List.drop_zero, hw_len, hQF_deg]; omega
            rw [FPS.coeff_eq_zero_of_deg_lt hQF hdeg, mul_zero]
          · exact absurd rfl hne
        · rw [zero_mul]
      · by_cases hl_end : l = w.length
        · have hdeg : PF.deg < (w.take l).length := by
            rw [List.length_take_of_le (by omega), hl_end, hw_len, hPF_deg]; omega
          rw [FPS.coeff_eq_zero_of_deg_lt hPF hdeg, zero_mul]
        · have h0 := hw_drop_ge l (by omega) (by omega)
          rw [h0, mul_zero]
    · intro hmem; exact absurd hmem_pk hmem
  rw [hsplit, hsum1, hsum2]

theorem extract_vertex_color {P : BinaryParams} {n m : ℕ}
    {assign : TokenAssignment P n m} {src dst : Fin m → Fin n}
    {C : Set (List AB)}
    (hD_sub : (D_bin P assign.d assign.e src dst : Set (List AB)) ⊆ C)
    (hC_len : ∀ w ∈ C, w.length ≤ 2 * P.p + 3 * (2 * P.r) - 1)
    {PF QF : FPS AB ℤ} (hPF : PF.IsPoly) (hQF : QF.IsPoly)
    (hPF0 : PF.coeff [] = 1) (hQF0 : QF.coeff [] = 1)
    (hfac : (FPS.char C : FPS AB ℤ) - 1 = PF * (FPS.alpha AB - 1) * QF)
    (v : Fin n) :
    (∀ s : ℕ, s < P.p - (vertexColor P QF assign.d v).val →
      QF.coeff (List.replicate s AB.a ++ assign.d v) = 1) ∧
    (∀ s : ℕ, P.p - (vertexColor P QF assign.d v).val ≤ s →
      QF.coeff (List.replicate s AB.a ++ assign.d v) = 0) ∧
    (∀ j : ℕ, j ≤ P.p - 1 →
      QF.coeff (List.replicate (P.p - 1 - j) AB.a ++ assign.d v) -
        QF.coeff (List.replicate (P.p - j) AB.a ++ assign.d v) =
      if j = (vertexColor P QF assign.d v).val then 1 else 0) := by
  have hr1 : 1 ≤ P.r := by have := P.hr; omega
  have hk8 : 8 ≤ 2 * P.r := P.k_ge_8
  have hp29 : 29 ≤ P.p := P.p_ge_29
  have hQF_deg : QF.deg = P.p + 2 * P.r - 1 :=
    QF_deg_eq hD_sub hC_len hPF hQF hPF0 hQF0 hfac
  have hd_len : (assign.d v).length = 2 * P.r := tokenPool_length_eq hr1 (assign.hd_pool v)
  let q := fun s : ℕ => QF.coeff (List.replicate s AB.a ++ assign.d v)
  have hq_p3 : q (P.p - 3) = 1 :=
    qVal_p_sub_three_eq_one hD_sub hC_len hPF hQF hPF0 hQF0 hfac v
  have hq_ge_p : ∀ s : ℕ, P.p ≤ s → q s = 0 := by
    intro s hs
    apply FPS.coeff_eq_zero_of_deg_lt hQF
    simp only [List.length_append, List.length_replicate, hd_len, hQF_deg]
    omega
  have hq0_bound : 0 ≤ q 0 ∧ q 0 ≤ 1 := by
    have h0 := char_C_h_a_dv_eq hD_sub hC_len hPF hQF hPF0 hQF0 hfac v (s := 0) (by omega)
    simp only [↓reduceIte, List.replicate_zero, List.nil_append, List.append_nil] at h0
    rcases char_coeff_zero_or_one C (hWord P ++ assign.d v) with hc | hc <;>
      · dsimp [q]; omega
  have hq_step : ∀ s : ℕ, 1 ≤ s → s ≤ P.p → q s ≤ q (s - 1) ∧ q (s - 1) ≤ q s + 1 := by
    intro s hs1 hs2
    have hs := char_C_h_a_dv_eq hD_sub hC_len hPF hQF hPF0 hQF0 hfac v (s := s) hs2
    rw [ite_eq_right (by omega)] at hs
    rcases char_coeff_zero_or_one C (hWord P ++ List.replicate s AB.a ++ assign.d v) with hc | hc <;>
      · dsimp [q]; omega
  have hq_mono : ∀ s t : ℕ, s ≤ t → t ≤ P.p → q t ≤ q s := by
    intro s t hst ht
    induction t with
    | zero =>
      have : s = 0 := by omega
      subst this; exact le_rfl
    | succ t ih =>
      by_cases hle : s ≤ t
      · exact le_trans (hq_step (t + 1) (by omega) ht).1 (ih hle (by omega))
      · have : s = t + 1 := by omega
        subst this; exact le_rfl
  have hq_le_p3 : ∀ s : ℕ, s ≤ P.p - 3 → q s = 1 := by
    intro s hs
    have h1 : q (P.p - 3) ≤ q s := hq_mono s (P.p - 3) hs (by omega)
    have h2 : q s ≤ q 0 := hq_mono 0 s (by omega) (by omega)
    omega
  have hqp : q P.p = 0 := hq_ge_p P.p le_rfl
  have hq_p1 : q (P.p - 1) = 0 ∨ q (P.p - 1) = 1 := by
    have := hq_step P.p (by omega) le_rfl
    omega
  have hq_p2 : q (P.p - 2) = 0 ∨ q (P.p - 2) = 1 := by
    have h1 := hq_step (P.p - 2) (by omega) (by omega)
    rw [show P.p - 2 - 1 = P.p - 3 by omega, hq_p3] at h1
    omega
  have hq_p1_le_p2 : q (P.p - 1) ≤ q (P.p - 2) :=
    hq_mono (P.p - 2) (P.p - 1) (by omega) (by omega)
  have hspec : (∀ s : ℕ, s < P.p - (vertexColor P QF assign.d v).val → q s = 1) ∧
      (∀ s : ℕ, P.p - (vertexColor P QF assign.d v).val ≤ s → q s = 0) := by
    dsimp [vertexColor]
    rcases hq_p1 with hp1 | hp1 <;> rcases hq_p2 with hp2 | hp2
    · rw [ite_eq_right (by change q (P.p - 1) ≠ 1; omega), ite_eq_right (by change q (P.p - 2) ≠ 1; omega)]
      simp only [Fin.val_two]
      refine ⟨fun s hs => hq_le_p3 s (by omega), fun s hs => ?_⟩
      by_cases hsp : P.p ≤ s
      · exact hq_ge_p s hsp
      · have hle : q s ≤ q (P.p - 2) := hq_mono (P.p - 2) s (by omega) (by omega)
        have hge : 0 ≤ q s := by
          have : q P.p ≤ q s := hq_mono s P.p (by omega) le_rfl
          omega
        omega
    · rw [ite_eq_right (by change q (P.p - 1) ≠ 1; omega), ite_eq_left (by change q (P.p - 2) = 1; exact hp2)]
      simp only [Fin.val_one]
      refine ⟨fun s hs => ?_, fun s hs => ?_⟩
      · have h1 : q (P.p - 2) ≤ q s := hq_mono s (P.p - 2) (by omega) (by omega)
        have h2 : q s ≤ q 0 := hq_mono 0 s (by omega) (by omega)
        omega
      · by_cases hsp : P.p ≤ s
        · exact hq_ge_p s hsp
        · have hle : q s ≤ q (P.p - 1) := hq_mono (P.p - 1) s (by omega) (by omega)
          have hge : 0 ≤ q s := by
            have : q P.p ≤ q s := hq_mono s P.p (by omega) le_rfl
            omega
          omega
    · omega
    · rw [ite_eq_left (by change q (P.p - 1) = 1; exact hp1)]
      simp only [Fin.val_zero, Nat.sub_zero]
      refine ⟨fun s hs => ?_, fun s hs => hq_ge_p s hs⟩
      have h1 : q (P.p - 1) ≤ q s := hq_mono s (P.p - 1) (by omega) (by omega)
      have h2 : q s ≤ q 0 := hq_mono 0 s (by omega) (by omega)
      omega
  refine ⟨hspec.1, hspec.2, fun j hj => ?_⟩
  have hchi_lt : (vertexColor P QF assign.d v).val < 3 := (vertexColor P QF assign.d v).isLt
  change q (P.p - 1 - j) - q (P.p - j) = _
  by_cases hjc : j = (vertexColor P QF assign.d v).val
  · rw [ite_eq_left hjc, hjc, hspec.1 (P.p - 1 - (vertexColor P QF assign.d v).val) (by omega),
      hspec.2 (P.p - (vertexColor P QF assign.d v).val) le_rfl, sub_zero]
  · rw [ite_eq_right hjc]
    rcases lt_or_gt_of_ne hjc with hlt | hgt
    · rw [hspec.2 (P.p - 1 - j) (by omega), hspec.2 (P.p - j) (by omega), sub_self]
    · rw [hspec.1 (P.p - 1 - j) (by omega), hspec.1 (P.p - j) (by omega), sub_self]

end VertexColor

section EdgeConflict

private theorem edge_P_coeff_eq_one {P : BinaryParams} {n m : ℕ}
    {assign : TokenAssignment P n m} {src dst : Fin m → Fin n}
    {C : Set (List AB)}
    (hD_sub : (D_bin P assign.d assign.e src dst : Set (List AB)) ⊆ C)
    (hC_len : ∀ w ∈ C, w.length ≤ 2 * P.p + 3 * (2 * P.r) - 1)
    {PF QF : FPS AB ℤ} (hPF : PF.IsPoly) (hQF : QF.IsPoly)
    (hPF0 : PF.coeff [] = 1) (hQF0 : QF.coeff [] = 1)
    (hfac : (FPS.char C : FPS AB ℤ) - 1 = PF * (FPS.alpha AB - 1) * QF)
    (i : Fin m) (v : Fin n) {t : ℕ} (ht_lo : P.p - 3 ≤ t) (ht_hi : t ≤ P.p - 2)
    (hwC : List.replicate t AB.a ++ assign.e i ++ List.replicate P.p AB.a ++ assign.d v ∈ C) :
    PF.coeff (List.replicate t AB.a ++ assign.e i ++
      List.replicate (vertexColor P QF assign.d v).val AB.a) = 1 := by
  have hr1 : 1 ≤ P.r := by have := P.hr; omega
  have hk8 : 8 ≤ 2 * P.r := P.k_ge_8
  have hp3k : 3 * (2 * P.r) ≤ P.p := by
    have := P.three_k_le_p; dsimp [BinaryParams.k] at this; omega
  have hp29 : 29 ≤ P.p := P.p_ge_29
  have hPF_deg : PF.deg = P.p + 2 * (2 * P.r) - 1 :=
    PF_deg_eq hD_sub hC_len hPF hQF hPF0 hQF0 hfac
  have hQF_deg : QF.deg = P.p + 2 * P.r - 1 :=
    QF_deg_eq hD_sub hC_len hPF hQF hPF0 hQF0 hfac
  have hd_len : (assign.d v).length = 2 * P.r := tokenPool_length_eq hr1 (assign.hd_pool v)
  have he_len : (assign.e i).length = 2 * P.r := tokenPool_length_eq hr1 (assign.he_pool i)
  let k := 2 * P.r
  let w := List.replicate t AB.a ++ assign.e i ++ List.replicate P.p AB.a ++ assign.d v
  have hw_len : w.length = P.p + 2 * k + t := by
    simp only [w, List.length_append, List.length_replicate, he_len, hd_len, k]
    omega
  have hw_ne : w ≠ [] := by
    intro hnil; rw [hnil, List.length_nil] at hw_len; omega
  have hsplit := char_coeff_eq_sum_split hfac hw_ne
  rw [FPS.char_coeff_mem hwC] at hsplit
  have htake_eq : ∀ j : ℕ, j < P.p + k - t →
      w.take (t + k + j) = List.replicate t AB.a ++ assign.e i ++ List.replicate j AB.a := by
    intro j hj
    have hpre_len : (List.replicate t AB.a ++ assign.e i).length = t + k := by
      simp [he_len, k]
    have hj_le : j ≤ P.p := by omega
    rw [show w = (List.replicate t AB.a ++ assign.e i) ++ (List.replicate P.p AB.a ++ assign.d v) from
        by simp [w, List.append_assoc],
      List.take_append, List.take_of_length_le (by omega), hpre_len,
      show t + k + j - (t + k) = j by omega,
      List.take_append_of_le_length (by simp; omega), List.take_replicate,
      Nat.min_eq_left hj_le, List.append_assoc]
  have hdrop_eq : ∀ j : ℕ, j ≤ P.p →
      w.drop (t + k + j) = List.replicate (P.p - j) AB.a ++ assign.d v := by
    intro j hj
    have hpre_len : (List.replicate t AB.a ++ assign.e i).length = t + k := by
      simp [he_len, k]
    rw [show w = (List.replicate t AB.a ++ assign.e i) ++ (List.replicate P.p AB.a ++ assign.d v) from
        by simp [w, List.append_assoc],
      List.drop_append, List.drop_of_length_le (by omega), List.nil_append, hpre_len,
      show t + k + j - (t + k) = j by omega,
      List.drop_append_of_le_length (by simp; omega), List.drop_replicate]
  have hsum1 : (∑ l ∈ Finset.range w.length, PF.coeff (w.take l) * QF.coeff (w.drop (l + 1))) =
      ∑ j ∈ Finset.range (P.p + k - t),
        PF.coeff (List.replicate t AB.a ++ assign.e i ++ List.replicate j AB.a) *
          QF.coeff (List.replicate (P.p - 1 - j) AB.a ++ assign.d v) := by
    have hzero : ∀ l ∈ Finset.range w.length,
        l ∉ Finset.Ico (t + k) (P.p + 2 * k) →
        PF.coeff (w.take l) * QF.coeff (w.drop (l + 1)) = 0 := by
      intro l hl hnot
      rw [Finset.mem_range] at hl
      rw [Finset.mem_Ico, not_and_or, not_le, not_lt] at hnot
      rcases hnot with hlt | hgt
      · have hdeg : QF.deg < (w.drop (l + 1)).length := by
          rw [List.length_drop, hw_len, hQF_deg]; omega
        rw [FPS.coeff_eq_zero_of_deg_lt hQF hdeg, mul_zero]
      · have hdeg : PF.deg < (w.take l).length := by
          rw [List.length_take_of_le hl.le, hPF_deg]; omega
        rw [FPS.coeff_eq_zero_of_deg_lt hPF hdeg, zero_mul]
    have hsub : Finset.Ico (t + k) (P.p + 2 * k) ⊆ Finset.range w.length := by
      intro l hl
      rw [Finset.mem_Ico] at hl
      rw [Finset.mem_range, hw_len]; omega
    rw [← Finset.sum_subset hsub hzero]
    have himg : Finset.Ico (t + k) (P.p + 2 * k) =
        (Finset.range (P.p + k - t)).image (fun j => t + k + j) := by
      ext l
      simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
      constructor
      · intro ⟨h1, h2⟩; exact ⟨l - (t + k), by omega, by omega⟩
      · rintro ⟨j, hj, rfl⟩; omega
    rw [himg, Finset.sum_image (fun j₁ _ j₂ _ h => by omega)]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [htake_eq j hj, show t + k + j + 1 = t + k + (j + 1) by omega,
      hdrop_eq (j + 1) (by omega), show P.p - (j + 1) = P.p - 1 - j by omega]
  have hsum2 : (∑ l ∈ Finset.range (w.length + 1), PF.coeff (w.take l) * QF.coeff (w.drop l)) =
      ∑ j ∈ Finset.range (P.p + k - t),
        PF.coeff (List.replicate t AB.a ++ assign.e i ++ List.replicate j AB.a) *
          QF.coeff (List.replicate (P.p - j) AB.a ++ assign.d v) := by
    have hzero : ∀ l ∈ Finset.range (w.length + 1),
        l ∉ Finset.Ico (t + k + 1) (P.p + 2 * k) →
        PF.coeff (w.take l) * QF.coeff (w.drop l) = 0 := by
      intro l hl hnot
      rw [Finset.mem_range] at hl
      rw [Finset.mem_Ico, not_and_or, not_le, not_lt] at hnot
      rcases hnot with hlt | hgt
      · have hdeg : QF.deg < (w.drop l).length := by
          rw [List.length_drop, hw_len, hQF_deg]; omega
        rw [FPS.coeff_eq_zero_of_deg_lt hQF hdeg, mul_zero]
      · have hdeg : PF.deg < (w.take l).length := by
          rw [List.length_take_of_le (by omega), hPF_deg]; omega
        rw [FPS.coeff_eq_zero_of_deg_lt hPF hdeg, zero_mul]
    have hsub : Finset.Ico (t + k + 1) (P.p + 2 * k) ⊆ Finset.range (w.length + 1) := by
      intro l hl
      rw [Finset.mem_Ico] at hl
      rw [Finset.mem_range, hw_len]; omega
    rw [← Finset.sum_subset hsub hzero]
    have himg : Finset.Ico (t + k + 1) (P.p + 2 * k) =
        (Finset.range (P.p + k - t - 1)).image (fun j => t + k + (j + 1)) := by
      ext l
      simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
      constructor
      · intro ⟨h1, h2⟩; exact ⟨l - (t + k + 1), by omega, by omega⟩
      · rintro ⟨j, hj, rfl⟩; omega
    rw [himg, Finset.sum_image (fun j₁ _ j₂ _ h => by omega)]
    have hrange_eq : P.p + k - t = (P.p + k - t - 1) + 1 := by omega
    conv_rhs => rw [hrange_eq, Finset.sum_range_succ']
    have h0_deg : QF.deg < (List.replicate (P.p - 0) AB.a ++ assign.d v).length := by
      simp only [Nat.sub_zero, List.length_append, List.length_replicate, hd_len, hQF_deg]
      omega
    rw [FPS.coeff_eq_zero_of_deg_lt hQF h0_deg, mul_zero, add_zero]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [htake_eq (j + 1) (by omega), hdrop_eq (j + 1) (by omega)]
  rw [hsum1, hsum2, ← Finset.sum_sub_distrib] at hsplit
  have hv := (extract_vertex_color hD_sub hC_len hPF hQF hPF0 hQF0 hfac v).2.2
  have hchi_lt : (vertexColor P QF assign.d v).val < 3 := (vertexColor P QF assign.d v).isLt
  have hchi_mem : (vertexColor P QF assign.d v).val ∈ Finset.range (P.p + k - t) := by
    rw [Finset.mem_range]; omega
  have hsum_single : (∑ j ∈ Finset.range (P.p + k - t),
      (PF.coeff (List.replicate t AB.a ++ assign.e i ++ List.replicate j AB.a) *
          QF.coeff (List.replicate (P.p - 1 - j) AB.a ++ assign.d v) -
        PF.coeff (List.replicate t AB.a ++ assign.e i ++ List.replicate j AB.a) *
          QF.coeff (List.replicate (P.p - j) AB.a ++ assign.d v))) =
      PF.coeff (List.replicate t AB.a ++ assign.e i ++
        List.replicate (vertexColor P QF assign.d v).val AB.a) := by
    have hstep : ∀ j ∈ Finset.range (P.p + k - t),
        (PF.coeff (List.replicate t AB.a ++ assign.e i ++ List.replicate j AB.a) *
            QF.coeff (List.replicate (P.p - 1 - j) AB.a ++ assign.d v) -
          PF.coeff (List.replicate t AB.a ++ assign.e i ++ List.replicate j AB.a) *
            QF.coeff (List.replicate (P.p - j) AB.a ++ assign.d v)) =
        PF.coeff (List.replicate t AB.a ++ assign.e i ++ List.replicate j AB.a) *
          (if j = (vertexColor P QF assign.d v).val then 1 else 0) := by
      intro j hj
      rw [Finset.mem_range] at hj
      rw [← mul_sub, hv j (by omega)]
    rw [Finset.sum_congr rfl hstep, Finset.sum_eq_single (vertexColor P QF assign.d v).val]
    · simp
    · intro j _ hj; simp [hj]
    · intro hmem; exact absurd hchi_mem hmem
  rw [hsum_single] at hsplit
  exact hsplit.symm

private theorem sum_char_Y_eq {P : BinaryParams} {n m : ℕ}
    {assign : TokenAssignment P n m} {src dst : Fin m → Fin n}
    {C : Set (List AB)}
    (hD_sub : (D_bin P assign.d assign.e src dst : Set (List AB)) ⊆ C)
    (hC_len : ∀ w ∈ C, w.length ≤ 2 * P.p + 3 * (2 * P.r) - 1)
    {PF QF : FPS AB ℤ} (hPF : PF.IsPoly) (hQF : QF.IsPoly)
    (hPF0 : PF.coeff [] = 1) (hQF0 : QF.coeff [] = 1)
    (hfac : (FPS.char C : FPS AB ℤ) - 1 = PF * (FPS.alpha AB - 1) * QF)
    (edgeIdx : Fin m) {j : ℕ} (hj : j ≤ 2) :
    let e := assign.e edgeIdx
    let N := P.p + 2 * P.r - 1 - j
    (∑ i ∈ Finset.range (N + 1),
      (FPS.char C : FPS AB ℤ).coeff (List.replicate i AB.a ++ e ++ List.replicate j AB.a)) =
      1 - ∑ i ∈ Finset.range (N + 1),
        PF.coeff (List.replicate i AB.a ++ e ++ List.replicate j AB.a) := by
  intro e N
  have hr1 : 1 ≤ P.r := by have := P.hr; omega
  have hr2 : 2 ≤ P.r := by have := P.hr; omega
  have hr4 : 4 ≤ P.r := P.hr
  have hk8 : 8 ≤ 2 * P.r := P.k_ge_8
  have hp29 : 29 ≤ P.p := P.p_ge_29
  have hQF_deg : QF.deg = P.p + 2 * P.r - 1 :=
    QF_deg_eq hD_sub hC_len hPF hQF hPF0 hQF0 hfac
  have hlock := binary_locking hD_sub hC_len hPF hQF hPF0 hQF0 hfac
  have he_pool : e ∈ tokenPool P.r := assign.he_pool edgeIdx
  have he_len : e.length = 2 * P.r := tokenPool_length_eq hr1 he_pool
  obtain ⟨mid, he_eq, hmid_len, hmid_b⟩ := tokenPool_decomp hr2 he_pool
  let Y := fun i : ℕ => List.replicate i AB.a ++ e ++ List.replicate j AB.a
  have hY_len : ∀ i : ℕ, (Y i).length = i + 2 * P.r + j := fun i => by
    simp [Y, he_len]; omega
  have hY_ne : ∀ i : ℕ, Y i ≠ [] := fun i hnil => by
    have hl := congrArg List.length hnil
    rw [hY_len i, List.length_nil] at hl
    omega
  have hterm : ∀ i : ℕ, (FPS.char C : FPS AB ℤ).coeff (Y i) =
      (if i = 0 then 0 else QF.coeff (Y (i - 1))) - QF.coeff (Y i) +
      (if i = 0 then 1 else 0) - PF.coeff (Y i) := by
    intro i
    have hsum := char_coeff_eq_sum_mul_alpha_sub_one hfac (hY_ne i)
    have hl0 : PF.coeff ((Y i).take 0) * ((FPS.alpha AB - 1) * QF).coeff ((Y i).drop 0) =
        (if i = 0 then 0 else QF.coeff (Y (i - 1))) - QF.coeff (Y i) := by
      rw [List.take_zero, List.drop_zero, hPF0, one_mul]
      cases i with
      | zero =>
        rw [ite_eq_left rfl]
        have hY0 : Y 0 = AB.b :: (mid ++ [AB.b] ++ List.replicate j AB.a) := by
          simp [Y, he_eq, List.append_assoc]
        rw [hY0, alpha_sub_one_mul_coeff_cons]
        have htail_0 : QF.coeff (mid ++ [AB.b] ++ List.replicate j AB.a) = 0 := by
          have h1 : (AB.b :: (mid ++ [AB.b])).drop 1 ++ List.replicate j AB.a =
              mid ++ [AB.b] ++ List.replicate j AB.a := by simp
          have h0 := token_drop_append_a_QF_coeff_zero (fun u hu => (hlock u hu).2.1)
            he_pool (s := 1) (j := j) (by omega) (by rw [he_len]; omega) (by omega)
          rw [← he_eq] at h1
          rwa [← h1]
        rw [htail_0, zero_sub]
      | succ i' =>
        rw [ite_eq_right (Nat.succ_ne_zero i')]
        have hYs : Y (i' + 1) = AB.a :: Y i' := by
          simp [Y, List.replicate_succ]
        rw [hYs, alpha_sub_one_mul_coeff_cons]
        rfl
    have hmid_cut : PF.coeff ((Y i).take (i + 2 * P.r - 1)) *
        ((FPS.alpha AB - 1) * QF).coeff ((Y i).drop (i + 2 * P.r - 1)) =
        if i = 0 then 1 else 0 := by
      have htake_eq : (Y i).take (i + 2 * P.r - 1) = List.replicate i AB.a ++ e.dropLast := by
        have h1 : Y i = (List.replicate i AB.a ++ e) ++ List.replicate j AB.a := rfl
        have hlen_ie : (List.replicate i AB.a ++ e).length = i + 2 * P.r := by simp [he_len]
        rw [h1, List.take_append_of_le_length (by omega), List.take_append,
          List.take_of_length_le (by simp; omega), List.length_replicate,
          show i + 2 * P.r - 1 - i = 2 * P.r - 1 by omega, ← he_len, ← List.dropLast_eq_take]
      have hdrop_eq : (Y i).drop (i + 2 * P.r - 1) =
          AB.b :: List.replicate j AB.a := by
        have he_dl : e.dropLast ++ [AB.b] = e := by
          have hdl : e.dropLast = AB.b :: mid := by
            rw [he_eq, ← List.cons_append, List.dropLast_append]
            simp
          rw [hdl, List.cons_append, he_eq]
        have h1 : Y i = (List.replicate i AB.a ++ e.dropLast) ++ (AB.b :: List.replicate j AB.a) := by
          simp only [Y, List.append_assoc]
          congr 1
          conv_lhs => rw [← he_dl, List.append_assoc, List.singleton_append]
        have hpre_len : (List.replicate i AB.a ++ e.dropLast).length = i + 2 * P.r - 1 := by
          simp only [List.length_append, List.length_replicate, List.length_dropLast, he_len]
          omega
        rw [h1, ← hpre_len, List.drop_left]
      rw [htake_eq, hdrop_eq, alpha_sub_one_mul_coeff_cons]
      have hQ_a : QF.coeff (List.replicate j AB.a) = 1 := by
        rw [(hlock _ (by change bCount (List.replicate j AB.a) < P.r; simp; omega)).2.1,
          Q0_fps_coeff_replicate_a, ite_eq_left (by omega)]
      have hQ_ba : QF.coeff (AB.b :: List.replicate j AB.a) = 0 := by
        have hb1 : (AB.b :: List.replicate j AB.a).count AB.b < P.r := by
          change bCount (AB.b :: List.replicate j AB.a) < P.r
          simp only [bCount_cons_b, bCount_replicate_a]; omega
        rw [(hlock _ hb1).2.1]
        have hform : AB.b :: List.replicate j AB.a =
            List.replicate 0 AB.a ++ [AB.b] ++ List.replicate j AB.a := rfl
        rw [hform, Q0_fps_coeff_bCount_one, ite_eq_right]
        rintro ⟨_, hj_eq⟩
        omega
      rw [hQ_a, hQ_ba, sub_zero, mul_one]
      have hP_b : (List.replicate i AB.a ++ e.dropLast).count AB.b < P.r := by
        change bCount (List.replicate i AB.a ++ e.dropLast) < P.r
        rw [bCount_append, bCount_replicate_a, (tokenPool_dropLast_spec hr2 he_pool).2.2]
        omega
      rw [(hlock _ hP_b).1, P0_fps_coeff_a_append_token_dropLast he_pool i]
    have hlast_cut : PF.coeff ((Y i).take (Y i).length) *
        ((FPS.alpha AB - 1) * QF).coeff ((Y i).drop (Y i).length) = -PF.coeff (Y i) := by
      rw [List.take_length, List.drop_length, alpha_sub_one_mul_coeff_nil, hQF0]
      ring
    have hother_zero : ∀ l ∈ Finset.range ((Y i).length + 1),
        l ≠ 0 → l ≠ i + 2 * P.r - 1 → l ≠ (Y i).length →
        PF.coeff ((Y i).take l) * ((FPS.alpha AB - 1) * QF).coeff ((Y i).drop l) = 0 := by
      intro l hl hl0 hlmid hllast
      rw [Finset.mem_range] at hl
      rcases lt_or_gt_of_ne (show l ≠ i + 2 * P.r - 1 from hlmid) with hlt | hgt
      · by_cases hli : l ≤ i
        · have htake : (Y i).take l = List.replicate l AB.a := by
            rw [show Y i = List.replicate i AB.a ++ (e ++ List.replicate j AB.a) from
                by simp [Y, List.append_assoc],
              List.take_append_of_le_length (by simp; omega), List.take_replicate,
              Nat.min_eq_left hli]
          rw [htake, (hlock _ (by change bCount (List.replicate l AB.a) < P.r; simp; omega)).1,
            P0_fps_coeff_replicate_a, ite_eq_right hl0, zero_mul]
        · have hlt_len : l < (Y i).length := by omega
          have hdrop : (Y i).drop l = ((Y i)[l]) :: (Y i).drop (l + 1) :=
            List.drop_eq_getElem_cons hlt_len
          rw [hdrop, alpha_sub_one_mul_coeff_cons]
          have hdrop_eq : ∀ m : ℕ, i < m → m < i + 2 * P.r →
              QF.coeff ((Y i).drop m) = 0 := by
            intro m hm1 hm2
            have hm_eq : (Y i).drop m = e.drop (m - i) ++ List.replicate j AB.a := by
              rw [show Y i = List.replicate i AB.a ++ (e ++ List.replicate j AB.a) from
                  by simp [Y, List.append_assoc],
                List.drop_append, List.drop_of_length_le (by simp; omega), List.nil_append,
                List.length_replicate, List.drop_append_of_le_length (by rw [he_len]; omega)]
            rw [hm_eq]
            exact token_drop_append_a_QF_coeff_zero (fun u hu => (hlock u hu).2.1)
              he_pool (s := m - i) (j := j) (by omega) (by rw [he_len]; omega) (by omega)
          have h1 := hdrop_eq (l + 1) (by omega) (by omega)
          have h2 : QF.coeff ((Y i)[l] :: (Y i).drop (l + 1)) = 0 := by
            rw [← hdrop]
            exact hdrop_eq l (by omega) (by omega)
          rw [h1, h2, sub_zero, mul_zero]
      · have hge_ik : i + 2 * P.r ≤ l := by omega
        have hlt_len : l < (Y i).length := by omega
        have hdrop : (Y i).drop l = ((Y i)[l]) :: (Y i).drop (l + 1) :=
          List.drop_eq_getElem_cons hlt_len
        rw [hdrop, alpha_sub_one_mul_coeff_cons]
        have hdrop_pure : ∀ m : ℕ, i + 2 * P.r ≤ m → m ≤ (Y i).length →
            QF.coeff ((Y i).drop m) = 1 := by
          intro m hm1 hm2
          have hpre_len : (List.replicate i AB.a ++ e).length = i + 2 * P.r := by simp [he_len]
          have hm_eq : (Y i).drop m = List.replicate ((Y i).length - m) AB.a := by
            dsimp [Y]
            rw [List.drop_append, List.drop_of_length_le (by omega), List.nil_append, hpre_len,
              List.drop_replicate]
            congr 1; rw [hY_len i]; omega
          rw [hm_eq, (hlock _ (by
              change bCount (List.replicate ((Y i).length - m) AB.a) < P.r; simp; omega)).2.1,
            Q0_fps_coeff_replicate_a, ite_eq_left (by rw [hY_len i] at hm2 ⊢; omega)]
        have h1 := hdrop_pure (l + 1) (by omega) (by omega)
        have h2 : QF.coeff ((Y i)[l] :: (Y i).drop (l + 1)) = 1 := by
          rw [← hdrop]
          exact hdrop_pure l hge_ik hlt_len.le
        rw [h1, h2, sub_self, mul_zero]
    have hsplit_sum : (∑ l ∈ Finset.range ((Y i).length + 1),
        PF.coeff ((Y i).take l) * ((FPS.alpha AB - 1) * QF).coeff ((Y i).drop l)) =
        (PF.coeff ((Y i).take 0) * ((FPS.alpha AB - 1) * QF).coeff ((Y i).drop 0)) +
        (PF.coeff ((Y i).take (i + 2 * P.r - 1)) *
          ((FPS.alpha AB - 1) * QF).coeff ((Y i).drop (i + 2 * P.r - 1))) +
        (PF.coeff ((Y i).take (Y i).length) *
          ((FPS.alpha AB - 1) * QF).coeff ((Y i).drop (Y i).length)) := by
      let S : Finset ℕ := {0, i + 2 * P.r - 1, (Y i).length}
      have hYi := hY_len i
      have hS_sub : S ⊆ Finset.range ((Y i).length + 1) := by
        intro l hl
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hl
        rw [Finset.mem_range]
        rcases hl with rfl | rfl | rfl <;> omega
      rw [← Finset.sum_subset hS_sub (fun l hl hnot => by
        simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        exact hother_zero l hl hnot.1 hnot.2.1 hnot.2.2)]
      have h1 : (0 : ℕ) ∉ ({i + 2 * P.r - 1, (Y i).length} : Finset ℕ) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]; omega
      have h2 : i + 2 * P.r - 1 ∉ ({(Y i).length} : Finset ℕ) := by
        simp only [Finset.mem_singleton]; omega
      dsimp [S]
      rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton]
      simp only [List.take_zero, add_assoc]
    rw [hsum, hsplit_sum, hl0, hmid_cut, hlast_cut]
    ring
  change (∑ i ∈ Finset.range (N + 1), (FPS.char C : FPS AB ℤ).coeff (Y i)) =
    1 - ∑ i ∈ Finset.range (N + 1), PF.coeff (Y i)
  simp_rw [hterm]
  have hsplit_sum : (∑ i ∈ Finset.range (N + 1),
      ((if i = 0 then 0 else QF.coeff (Y (i - 1))) - QF.coeff (Y i) +
        (if i = 0 then (1 : ℤ) else 0) - PF.coeff (Y i))) =
      (∑ i ∈ Finset.range (N + 1), ((if i = 0 then 0 else QF.coeff (Y (i - 1))) - QF.coeff (Y i))) +
      (∑ i ∈ Finset.range (N + 1), (if i = 0 then (1 : ℤ) else 0)) -
      (∑ i ∈ Finset.range (N + 1), PF.coeff (Y i)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [hsplit_sum]
  have htel : (∑ i ∈ Finset.range (N + 1),
      ((if i = 0 then 0 else QF.coeff (Y (i - 1))) - QF.coeff (Y i))) = -QF.coeff (Y N) := by
    have hsub := Finset.sum_range_sub' (fun i => if i = 0 then 0 else QF.coeff (Y (i - 1))) (N + 1)
    simp only [Nat.add_sub_cancel, Nat.succ_ne_zero, ↓reduceIte, zero_sub] at hsub ⊢
    convert hsub using 2 with i
  have hQN : QF.coeff (Y N) = 0 := by
    apply FPS.coeff_eq_zero_of_deg_lt hQF
    rw [hY_len N, hQF_deg]
    dsimp [N]
    omega
  have h1sum : (∑ i ∈ Finset.range (N + 1), (if i = 0 then (1 : ℤ) else 0)) = 1 := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro i _ hi; simp [hi]
    · intro hmem; exact absurd (Finset.mem_range.mpr (Nat.succ_pos N)) hmem
  rw [htel, hQN, neg_zero, zero_add, h1sum]

private theorem char_Z_eq_PF_Y {P : BinaryParams} {n m : ℕ}
    {assign : TokenAssignment P n m} {src dst : Fin m → Fin n}
    {C : Set (List AB)}
    (hD_sub : (D_bin P assign.d assign.e src dst : Set (List AB)) ⊆ C)
    (hC_len : ∀ w ∈ C, w.length ≤ 2 * P.p + 3 * (2 * P.r) - 1)
    {PF QF : FPS AB ℤ} (hPF : PF.IsPoly) (hQF : QF.IsPoly)
    (hPF0 : PF.coeff [] = 1) (hQF0 : QF.coeff [] = 1)
    (hfac : (FPS.char C : FPS AB ℤ) - 1 = PF * (FPS.alpha AB - 1) * QF)
    (edgeIdx : Fin m) {j : ℕ} (hj : j ≤ 2) (i : ℕ) :
    let e := assign.e edgeIdx
    (FPS.char C : FPS AB ℤ).coeff
        (List.replicate i AB.a ++ e ++ List.replicate (P.p + j) AB.a ++ zWord (2 * P.r)) =
      PF.coeff (List.replicate i AB.a ++ e ++ List.replicate j AB.a) := by
  intro e
  have hr1 : 1 ≤ P.r := by have := P.hr; omega
  have hr4 : 4 ≤ P.r := P.hr
  have hk8 : 8 ≤ 2 * P.r := P.k_ge_8
  have hp29 : 29 ≤ P.p := P.p_ge_29
  have hp3k : 3 * (2 * P.r) ≤ P.p := by
    have := P.three_k_le_p; dsimp [BinaryParams.k] at this; omega
  have hPF_deg : PF.deg = P.p + 2 * (2 * P.r) - 1 :=
    PF_deg_eq hD_sub hC_len hPF hQF hPF0 hQF0 hfac
  have hQF_deg : QF.deg = P.p + 2 * P.r - 1 :=
    QF_deg_eq hD_sub hC_len hPF hQF hPF0 hQF0 hfac
  have hlock := binary_locking hD_sub hC_len hPF hQF hPF0 hQF0 hfac
  have he_len : e.length = 2 * P.r := tokenPool_length_eq hr1 (assign.he_pool edgeIdx)
  let k := 2 * P.r
  let Z := List.replicate i AB.a ++ e ++ List.replicate (P.p + j) AB.a ++ zWord k
  have hZ_len : Z.length = P.p + 2 * k + i + j := by
    simp only [Z, List.length_append, List.length_replicate, he_len,
      zWord_length (by omega : 1 ≤ k), k]
    omega
  have hZ_ne : Z ≠ [] := by
    intro hnil; rw [hnil, List.length_nil] at hZ_len; omega
  have hsum := char_coeff_eq_sum_mul_alpha_sub_one hfac hZ_ne
  change (FPS.char C : FPS AB ℤ).coeff Z = _
  rw [hsum]
  have hl_mem : i + k + j ∈ Finset.range (Z.length + 1) := by
    rw [Finset.mem_range, hZ_len]; omega
  rw [Finset.sum_eq_single (i + k + j)]
  · have htake_eq : Z.take (i + k + j) = List.replicate i AB.a ++ e ++ List.replicate j AB.a := by
      have hpre_len : (List.replicate i AB.a ++ e).length = i + k := by simp [he_len, k]
      rw [show Z = (List.replicate i AB.a ++ e) ++ (List.replicate (P.p + j) AB.a ++ zWord k) from
          by simp [Z, List.append_assoc],
        List.take_append, List.take_of_length_le (by omega), hpre_len,
        show i + k + j - (i + k) = j by omega,
        List.take_append_of_le_length (by simp), List.take_replicate,
        Nat.min_eq_left (by omega)]
    have hdrop_eq : Z.drop (i + k + j) = List.replicate P.p AB.a ++ zWord k := by
      have hpre_len : (List.replicate i AB.a ++ e).length = i + k := by simp [he_len, k]
      rw [show Z = (List.replicate i AB.a ++ e) ++ (List.replicate (P.p + j) AB.a ++ zWord k) from
          by simp [Z, List.append_assoc],
        List.drop_append, List.drop_of_length_le (by omega), List.nil_append, hpre_len,
        show i + k + j - (i + k) = j by omega,
        List.drop_append_of_le_length (by simp), List.drop_replicate,
        show P.p + j - j = P.p by omega]
    have hdrop_cons : List.replicate P.p AB.a ++ zWord k =
        AB.a :: (List.replicate (P.p - 1) AB.a ++ zWord k) := by
      rcases Nat.exists_eq_succ_of_ne_zero (by omega : P.p ≠ 0) with ⟨p', hp'⟩
      rw [hp', List.replicate_succ, List.cons_append]
      simp
    have hQF_p1 : QF.coeff (List.replicate (P.p - 1) AB.a ++ zWord k) = 1 := by
      have hb1 : (List.replicate (P.p - 1) AB.a ++ zWord k).count AB.b < P.r := by
        change bCount (List.replicate (P.p - 1) AB.a ++ zWord k) < P.r
        rw [bCount_append, bCount_replicate_a, bCount_zWord (by omega)]; omega
      rw [(hlock _ hb1).2.1]
      have hform : List.replicate (P.p - 1) AB.a ++ zWord k =
          List.replicate (P.p - 1) AB.a ++ [AB.b] ++ List.replicate (k - 1) AB.a := by
        simp [zWord, List.append_assoc]
      rw [hform, Q0_fps_coeff_bCount_one, ite_eq_left ⟨by omega, rfl⟩]
    have hQF_p : QF.coeff (List.replicate P.p AB.a ++ zWord k) = 0 := by
      have hb1 : (List.replicate P.p AB.a ++ zWord k).count AB.b < P.r := by
        change bCount (List.replicate P.p AB.a ++ zWord k) < P.r
        rw [bCount_append, bCount_replicate_a, bCount_zWord (by omega)]; omega
      rw [(hlock _ hb1).2.1]
      have hform : List.replicate P.p AB.a ++ zWord k =
          List.replicate P.p AB.a ++ [AB.b] ++ List.replicate (k - 1) AB.a := by
        simp [zWord, List.append_assoc]
      rw [hform, Q0_fps_coeff_bCount_one, ite_eq_right]
      rintro ⟨hlt, _⟩
      omega
    rw [htake_eq, hdrop_eq, hdrop_cons, alpha_sub_one_mul_coeff_cons, ← hdrop_cons,
      hQF_p1, hQF_p, sub_zero, mul_one]
  · intro l hl hne
    rw [Finset.mem_range] at hl
    by_cases hl_pre : l < i + k
    · have hlt_len : l < Z.length := by omega
      have hdrop : Z.drop l = Z[l] :: Z.drop (l + 1) :=
        List.drop_eq_getElem_cons hlt_len
      rw [hdrop, alpha_sub_one_mul_coeff_cons]
      have hdeg1 : QF.deg < (Z.drop (l + 1)).length := by
        rw [List.length_drop, hZ_len, hQF_deg]; omega
      have hdeg2 : QF.deg < (Z[l] :: Z.drop (l + 1)).length := by
        rw [← hdrop, List.length_drop, hZ_len, hQF_deg]; omega
      rw [FPS.coeff_eq_zero_of_deg_lt hQF hdeg1, FPS.coeff_eq_zero_of_deg_lt hQF hdeg2, sub_self,
        mul_zero]
    · by_cases hl_mid : l < i + k + P.p + j
      · have hlt_len : l < Z.length := by omega
        have hdrop : Z.drop l = Z[l] :: Z.drop (l + 1) :=
          List.drop_eq_getElem_cons hlt_len
        rw [hdrop, alpha_sub_one_mul_coeff_cons]
        set t := i + k + P.p + j - l with ht_def
        have ht1 : 1 ≤ t := by omega
        have hdrop_a : ∀ m : ℕ, i + k ≤ m → m ≤ i + k + P.p + j →
            Z.drop m = List.replicate (i + k + P.p + j - m) AB.a ++ zWord k := by
          intro m hm1 hm2
          have hpre_len : (List.replicate i AB.a ++ e).length = i + k := by simp [he_len, k]
          rw [show Z = (List.replicate i AB.a ++ e) ++ (List.replicate (P.p + j) AB.a ++ zWord k)
              from by simp [Z, List.append_assoc],
            List.drop_append, List.drop_of_length_le (by omega), List.nil_append, hpre_len,
            List.drop_append_of_le_length (by simp; omega), List.drop_replicate]
          congr 2; omega
        have hQ_az : ∀ r : ℕ, QF.coeff (List.replicate r AB.a ++ zWord k) =
            if r < P.p then 1 else 0 := by
          intro r
          have hb1 : (List.replicate r AB.a ++ zWord k).count AB.b < P.r := by
            change bCount (List.replicate r AB.a ++ zWord k) < P.r
            rw [bCount_append, bCount_replicate_a, bCount_zWord (by omega)]; omega
          rw [(hlock _ hb1).2.1]
          have hform : List.replicate r AB.a ++ zWord k =
              List.replicate r AB.a ++ [AB.b] ++ List.replicate (k - 1) AB.a := by
            simp [zWord, List.append_assoc]
          rw [hform, Q0_fps_coeff_bCount_one]
          by_cases hrp : r < P.p
          · rw [ite_eq_left ⟨hrp, rfl⟩, ite_eq_left hrp]
          · rw [ite_eq_right (by rintro ⟨h, _⟩; exact hrp h), ite_eq_right hrp]
        have h1 : Z.drop (l + 1) = List.replicate (t - 1) AB.a ++ zWord k := by
          rw [hdrop_a (l + 1) (by omega) (by omega), show i + k + P.p + j - (l + 1) = t - 1 by omega]
        have h2 : Z[l] :: Z.drop (l + 1) = List.replicate t AB.a ++ zWord k := by
          rw [← hdrop, hdrop_a l (by omega) (by omega)]
        rw [h2, h1, hQ_az (t - 1), hQ_az t]
        have ht_ne : t ≠ P.p := by omega
        by_cases htp : t < P.p
        · have htm : t - 1 < P.p := by omega
          rw [ite_eq_left htm, ite_eq_left htp, sub_self, mul_zero]
        · have htm : ¬ (t - 1 < P.p) := by omega
          rw [ite_eq_right htm, ite_eq_right htp, sub_self, mul_zero]
      · by_cases hl_z0 : l = i + k + P.p + j
        · subst hl_z0
          have hdrop : Z.drop (i + k + P.p + j) = zWord k := by
            have hpre_len : (List.replicate i AB.a ++ e ++ List.replicate (P.p + j) AB.a).length =
                i + k + P.p + j := by
              simp [he_len, k]; omega
            rw [show Z = (List.replicate i AB.a ++ e ++ List.replicate (P.p + j) AB.a) ++ zWord k
                from rfl, ← hpre_len, List.drop_left]
          rw [hdrop, zWord, alpha_sub_one_mul_coeff_cons]
          have hQ1 : QF.coeff (List.replicate (k - 1) AB.a) = 1 := by
            rw [(hlock _ (by
                change bCount (List.replicate (k - 1) AB.a) < P.r; simp; omega)).2.1,
              Q0_fps_coeff_replicate_a, ite_eq_left (by omega)]
          have hQ2 : QF.coeff (AB.b :: List.replicate (k - 1) AB.a) = 1 := by
            have hb1 : (AB.b :: List.replicate (k - 1) AB.a).count AB.b < P.r := by
              change bCount (AB.b :: List.replicate (k - 1) AB.a) < P.r
              simp only [bCount_cons_b, bCount_replicate_a]; omega
            rw [(hlock _ hb1).2.1]
            have hform : AB.b :: List.replicate (k - 1) AB.a =
                List.replicate 0 AB.a ++ [AB.b] ++ List.replicate (k - 1) AB.a := rfl
            rw [hform, Q0_fps_coeff_bCount_one, ite_eq_left ⟨by omega, rfl⟩]
          rw [hQ1, hQ2, sub_self, mul_zero]
        · by_cases hl_last : l = Z.length
          · have hdeg : PF.deg < (Z.take l).length := by
              rw [List.length_take_of_le (by omega), hl_last, hZ_len, hPF_deg]; omega
            rw [FPS.coeff_eq_zero_of_deg_lt hPF hdeg, zero_mul]
          · have hlt_len : l < Z.length := by omega
            have hdrop : Z.drop l = Z[l] :: Z.drop (l + 1) :=
              List.drop_eq_getElem_cons hlt_len
            rw [hdrop, alpha_sub_one_mul_coeff_cons]
            have hdrop_pure : ∀ m : ℕ, i + k + P.p + j + 1 ≤ m → m ≤ Z.length →
                QF.coeff (Z.drop m) = 1 := by
              intro m hm1 hm2
              have hpre_len :
                  (List.replicate i AB.a ++ e ++ List.replicate (P.p + j) AB.a ++ [AB.b]).length =
                    i + k + P.p + j + 1 := by
                simp [he_len, k]; omega
              have hZ_eq : Z =
                  (List.replicate i AB.a ++ e ++ List.replicate (P.p + j) AB.a ++ [AB.b]) ++
                    List.replicate (k - 1) AB.a := by
                simp [Z, zWord, List.append_assoc]
              have hm_eq : Z.drop m = List.replicate (Z.length - m) AB.a := by
                rw [hZ_eq, List.drop_append, List.drop_of_length_le (by omega), List.nil_append,
                  hpre_len, List.drop_replicate]
                congr 1; rw [← hZ_eq, hZ_len]; omega
              rw [hm_eq, (hlock _ (by
                  change bCount (List.replicate (Z.length - m) AB.a) < P.r; simp; omega)).2.1,
                Q0_fps_coeff_replicate_a, ite_eq_left (by omega)]
            have h1 := hdrop_pure (l + 1) (by omega) (by omega)
            have h2 : QF.coeff (Z[l] :: Z.drop (l + 1)) = 1 := by
              rw [← hdrop]
              exact hdrop_pure l (by omega) hlt_len.le
            rw [h1, h2, sub_self, mul_zero]
  · intro hmem; exact absurd hl_mem hmem

theorem edge_colors_ne {P : BinaryParams} {n m : ℕ}
    {assign : TokenAssignment P n m} {src dst : Fin m → Fin n}
    {C : Set (List AB)}
    (hD_sub : (D_bin P assign.d assign.e src dst : Set (List AB)) ⊆ C)
    (hC_len : ∀ w ∈ C, w.length ≤ 2 * P.p + 3 * (2 * P.r) - 1)
    {PF QF : FPS AB ℤ} (hPF : PF.IsPoly) (hQF : QF.IsPoly)
    (hPF0 : PF.coeff [] = 1) (hQF0 : QF.coeff [] = 1)
    (hfac : (FPS.char C : FPS AB ℤ) - 1 = PF * (FPS.alpha AB - 1) * QF)
    (edgeIdx : Fin m) :
    vertexColor P QF assign.d (src edgeIdx) ≠ vertexColor P QF assign.d (dst edgeIdx) := by
  have hk8 : 8 ≤ 2 * P.r := P.k_ge_8
  have hp29 : 29 ≤ P.p := P.p_ge_29
  intro heq_col
  set j := (vertexColor P QF assign.d (src edgeIdx)).val with hj_def
  have hj_le : j ≤ 2 := by
    have := (vertexColor P QF assign.d (src edgeIdx)).isLt
    omega
  have hdst_val : (vertexColor P QF assign.d (dst edgeIdx)).val = j := by
    rw [← heq_col]
  have hU_mem : UWord P (assign.e edgeIdx) (assign.d (src edgeIdx)) ∈ C := by
    apply hD_sub
    rw [Finset.mem_coe, D_bin, Finset.mem_union]
    right
    simp only [addWords, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    left; right; exact ⟨edgeIdx, rfl⟩
  have hW_mem : WWord P (assign.e edgeIdx) (assign.d (dst edgeIdx)) ∈ C := by
    apply hD_sub
    rw [Finset.mem_coe, D_bin, Finset.mem_union]
    right
    simp only [addWords, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    right; exact ⟨edgeIdx, rfl⟩
  have hP1 : PF.coeff (List.replicate (P.p - 3) AB.a ++ assign.e edgeIdx ++
      List.replicate j AB.a) = 1 :=
    edge_P_coeff_eq_one hD_sub hC_len hPF hQF hPF0 hQF0 hfac edgeIdx (src edgeIdx)
      le_rfl (by omega) hU_mem
  have hP2 : PF.coeff (List.replicate (P.p - 2) AB.a ++ assign.e edgeIdx ++
      List.replicate j AB.a) = 1 := by
    rw [← hdst_val]
    exact edge_P_coeff_eq_one hD_sub hC_len hPF hQF hPF0 hQF0 hfac edgeIdx (dst edgeIdx)
      (by omega) le_rfl hW_mem
  let N := P.p + 2 * P.r - 1 - j
  have hY := sum_char_Y_eq hD_sub hC_len hPF hQF hPF0 hQF0 hfac edgeIdx hj_le
  have hZ := fun i : ℕ => char_Z_eq_PF_Y hD_sub hC_len hPF hQF hPF0 hQF0 hfac edgeIdx hj_le i
  have hZ_sum : (∑ i ∈ Finset.range (N + 1),
      (FPS.char C : FPS AB ℤ).coeff
        (List.replicate i AB.a ++ assign.e edgeIdx ++ List.replicate (P.p + j) AB.a ++
          zWord (2 * P.r))) =
      ∑ i ∈ Finset.range (N + 1),
        PF.coeff (List.replicate i AB.a ++ assign.e edgeIdx ++ List.replicate j AB.a) := by
    refine Finset.sum_congr rfl fun i _ => hZ i
  have htot : (∑ i ∈ Finset.range (N + 1),
      (FPS.char C : FPS AB ℤ).coeff
        (List.replicate i AB.a ++ assign.e edgeIdx ++ List.replicate j AB.a)) +
      (∑ i ∈ Finset.range (N + 1),
        (FPS.char C : FPS AB ℤ).coeff
          (List.replicate i AB.a ++ assign.e edgeIdx ++ List.replicate (P.p + j) AB.a ++
            zWord (2 * P.r))) = 1 := by
    rw [hY, hZ_sum]
    ring
  have hZ_nn : ∀ i : ℕ, 0 ≤ (FPS.char C : FPS AB ℤ).coeff
      (List.replicate i AB.a ++ assign.e edgeIdx ++ List.replicate (P.p + j) AB.a ++
        zWord (2 * P.r)) := fun i => by
    rcases char_coeff_zero_or_one C
        (List.replicate i AB.a ++ assign.e edgeIdx ++ List.replicate (P.p + j) AB.a ++
          zWord (2 * P.r)) with h | h <;> omega
  have hY_nn : ∀ i : ℕ, 0 ≤ (FPS.char C : FPS AB ℤ).coeff
      (List.replicate i AB.a ++ assign.e edgeIdx ++ List.replicate j AB.a) := fun i => by
    rcases char_coeff_zero_or_one C
        (List.replicate i AB.a ++ assign.e edgeIdx ++ List.replicate j AB.a) with h | h <;> omega
  have hsumY_nn : 0 ≤ ∑ i ∈ Finset.range (N + 1),
      (FPS.char C : FPS AB ℤ).coeff
        (List.replicate i AB.a ++ assign.e edgeIdx ++ List.replicate j AB.a) :=
    Finset.sum_nonneg fun i _ => hY_nn i
  have hZ_p3 : (FPS.char C : FPS AB ℤ).coeff
      (List.replicate (P.p - 3) AB.a ++ assign.e edgeIdx ++ List.replicate (P.p + j) AB.a ++
        zWord (2 * P.r)) = 1 := by
    rw [hZ (P.p - 3), hP1]
  have hZ_p2 : (FPS.char C : FPS AB ℤ).coeff
      (List.replicate (P.p - 2) AB.a ++ assign.e edgeIdx ++ List.replicate (P.p + j) AB.a ++
        zWord (2 * P.r)) = 1 := by
    rw [hZ (P.p - 2), hP2]
  have hp3_mem : P.p - 3 ∈ Finset.range (N + 1) := by
    rw [Finset.mem_range]; dsimp [N]; omega
  have hp2_mem : P.p - 2 ∈ Finset.range (N + 1) := by
    rw [Finset.mem_range]; dsimp [N]; omega
  have hp_ne : P.p - 3 ≠ P.p - 2 := by omega
  have hZ_ge2 : 2 ≤ ∑ i ∈ Finset.range (N + 1),
      (FPS.char C : FPS AB ℤ).coeff
        (List.replicate i AB.a ++ assign.e edgeIdx ++ List.replicate (P.p + j) AB.a ++
          zWord (2 * P.r)) := by
    have hsub : {P.p - 3, P.p - 2} ⊆ Finset.range (N + 1) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => hZ_nn i)
    rw [Finset.sum_pair hp_ne, hZ_p3, hZ_p2] at hle
    omega
  omega

end EdgeConflict

section HeadlineNoDirection

/-- **Headline NO-direction theorem** (Section 4.4):
If `D_bin P assign.d assign.e src dst ⊆ C` for some finite maximal binary code `C` of maximum
word length at most `L = 2 * P.p + 3 * (2 * P.r) - 1`, then the graph `(src, dst)` admits a
proper 3-coloring `χ : Fin n → Fin 3`. -/
theorem binary_no_color_recovery (P : BinaryParams) {n m : ℕ}
    (assign : TokenAssignment P n m) (src dst : Fin m → Fin n)
    {C : Set (List AB)} (hCfin : C.Finite) (hC : IsMaximalCode C)
    (hD_sub : (D_bin P assign.d assign.e src dst : Set (List AB)) ⊆ C)
    (hC_len : ∀ w ∈ C, w.length ≤ 2 * P.p + 3 * (2 * P.r) - 1) :
    ∃ χ : Fin n → Fin 3, ∀ i : Fin m, χ (src i) ≠ χ (dst i) := by
  obtain ⟨PF, QF, hPF, hQF, hPF0, hQF0, hfac⟩ := reutenauer_factorization_fps hC hCfin
  refine ⟨vertexColor P QF assign.d, fun i => ?_⟩
  exact edge_colors_ne hD_sub hC_len hPF hQF hPF0 hQF0 hfac i

/-- Edge-list specialization of `binary_no_color_recovery` for `edges : List (Fin n × Fin n)`. -/
theorem binary_no_color_recovery_edges (P : BinaryParams) {n : ℕ}
    (edges : List (Fin n × Fin n)) (assign : TokenAssignment P n edges.length)
    {C : Set (List AB)} (hCfin : C.Finite) (hC : IsMaximalCode C)
    (hD_sub :
      (D_bin P assign.d assign.e (fun i => edges[i].1) (fun i => edges[i].2) : Set (List AB)) ⊆ C)
    (hC_len : ∀ w ∈ C, w.length ≤ 2 * P.p + 3 * (2 * P.r) - 1) :
    ∃ χ : Fin n → Fin 3, ∀ e ∈ edges, χ e.1 ≠ χ e.2 := by
  obtain ⟨χ, hχ⟩ := binary_no_color_recovery P assign (fun i => edges[i].1) (fun i => edges[i].2)
    hCfin hC hD_sub hC_len
  refine ⟨χ, fun e he => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
  exact hχ ⟨i, hi⟩

end HeadlineNoDirection

end ComplexityFMCInclusion
