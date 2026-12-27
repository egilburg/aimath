module

public import ShorAndStrongTriangle.DivisorGraphBridge
public import ShorAndStrongTriangle.OrderGraphsCerts.Types
public import ShorAndStrongTriangle.OrderGraphsCerts.Shard01
public import ShorAndStrongTriangle.OrderGraphsCerts.Shard02
public import ShorAndStrongTriangle.OrderGraphsCerts.Shard03
public import ShorAndStrongTriangle.OrderGraphsCerts.Shard04
public import ShorAndStrongTriangle.OrderGraphsCerts.Shard05
public import ShorAndStrongTriangle.OrderGraphsCerts.Shard06
public import ShorAndStrongTriangle.OrderGraphsCerts.Shard07
public import ShorAndStrongTriangle.OrderGraphsCerts.Shard08
public import ShorAndStrongTriangle.OrderGraphsCerts.Shard09
public import ShorAndStrongTriangle.OrderGraphsCerts.Shard10
public import ShorAndStrongTriangle.OrderGraphsCerts.Shard11
public import ShorAndStrongTriangle.OrderGraphsCerts.Shard12
public import ShorAndStrongTriangle.OrderGraphsCerts.Shard13
public import ShorAndStrongTriangle.OrderGraphsCerts.Shard14
public import ShorAndStrongTriangle.OrderGraphsCerts.Shard15
public import ShorAndStrongTriangle.OrderGraphsCerts.Shard16
public import ShorAndStrongTriangle.OrderGraphsCerts.Shard17
public import ShorAndStrongTriangle.OrderGraphsCerts.Shard18
public import ShorAndStrongTriangle.OrderGraphsCerts.Shard19
public import ShorAndStrongTriangle.OrderGraphsCerts.Shard20
public import ShorAndStrongTriangle.OrderGraphsCerts.Shard21
public import ShorAndStrongTriangle.OrderGraphsCerts.Shard22
public import ShorAndStrongTriangle.OrderGraphsCerts.Shard23
public import ShorAndStrongTriangle.OrderGraphsCerts.Shard24
public import ShorAndStrongTriangle.OrderGraphsCerts.Shard25
public import ShorAndStrongTriangle.OrderGraphsCerts.Shard26
public import ShorAndStrongTriangle.OrderGraphsCerts.Shard27
public import ShorAndStrongTriangle.OrderGraphsCerts.Shard28
public import ShorAndStrongTriangle.OrderGraphsCerts.Shard29
public import ShorAndStrongTriangle.OrderGraphsCerts.Shard30
public import ShorAndStrongTriangle.OrderGraphsCerts.Shard31

/-!
# Complete Order 1..72 Divisor-Graph Classification Umbrella

Combines all 31 kernel-verified classification shards (`Shard01`..`Shard31`) with
`DivisorGraphBridge.divisor_graph_reduction_up_to_complement` to prove that every
`n`-CBC (`1 ≤ n ≤ 72`) either satisfies `(shortCells k T₀.toFinset).card ≤ k` for all `k`
or reduces to one of the `90` residual graphs (`n ≤ 71`) or `76` residual graphs (`n = 72`).
-/

set_option autoImplicit false
set_option maxRecDepth 65536


@[expose] public section

namespace ShorAndStrongTriangle

private theorem toPruningHyp {n mask p q : Nat} (h : SatisfiesOrderGraphPruning n mask p q) :
    PruningHyp n mask p q :=
  ⟨h.p_pos, h.q_pos, h.prod_eq, h.mask_lt, h.tail_closed,
   h.has_clique_zero, h.has_lead_clique_zero, h.has_pair_clique⟩

private theorem toPruningHyp_or {n mask p q : Nat}
    (h : SatisfiesOrderGraphPruning n mask p q ∨
      SatisfiesOrderGraphPruning n (complementMask n mask) q p) :
    PruningHyp n mask p q ∨ PruningHyp n (complementMask n mask) q p :=
  h.elim (fun h1 => Or.inl (toPruningHyp h1)) (fun h2 => Or.inr (toPruningHyp h2))

def residuals_n48 : List (Nat × Nat) :=
  residuals_n48_part1 ++ residuals_n48_part2

theorem order_48_classified {mask p q : Nat} {T : Finset (Nat × Nat)}
    (hle : mask ≤ complementMask 48 mask) (hp : 0 < p) (hq : 0 < q)
    (hreal : RealizesDivisorGraph 48 mask p q T)
    (hprune : PruningHyp 48 mask p q ∨ PruningHyp 48 (complementMask 48 mask) q p) :
    (∀ k, (shortCells k T).card ≤ k) ∨ (mask, p) ∈ residuals_n48 := by
  have hpq : p * q = 48 := hreal.prod_eq
  have hlt_half := mask_lt_half_of_le_complement hle hprune
  have hlt_tot : mask < 256 := by
    have hval : allClassesMask 48 / 2 + 1 = 256 := by decide
    omega
  by_cases hp1 : p = 1
  · subst hp1; have hqn : q = 48 := by omega
    subst hqn; exact Or.inl (trivial_p_one_triangle_le hreal hprune)
  · by_cases hpn : p = 48
    · subst hpn; have hq1 : q = 1 := by nlinarith
      subst hq1; exact Or.inl (trivial_p_n_triangle_le hreal hprune)
    · have hp_gt : 1 < p := by omega
      have hp_lt : p < 48 := by
        have : p ≤ 48 := by rw [← hpq]; exact Nat.le_mul_of_pos_right p hq
        omega
      by_cases hm0 : mask < 128
      · rcases order_48_part1_classified (Nat.zero_le mask) hm0 hp_gt hp_lt hreal hprune with h | hr
        · exact Or.inl h
        · exact Or.inr (by simp [residuals_n48, hr])
      · 
        rcases order_48_part2_classified (Nat.le_of_not_lt hm0) hlt_tot hp_gt hp_lt hreal hprune with h | hr
        · exact Or.inl h
        · exact Or.inr (by simp [residuals_n48, hr])

def residuals_n60 : List (Nat × Nat) :=
  residuals_n60_part1 ++ residuals_n60_part2 ++ residuals_n60_part3 ++ residuals_n60_part4 ++ residuals_n60_part5 ++ residuals_n60_part6 ++ residuals_n60_part7 ++ residuals_n60_part8

theorem order_60_classified {mask p q : Nat} {T : Finset (Nat × Nat)}
    (hle : mask ≤ complementMask 60 mask) (hp : 0 < p) (hq : 0 < q)
    (hreal : RealizesDivisorGraph 60 mask p q T)
    (hprune : PruningHyp 60 mask p q ∨ PruningHyp 60 (complementMask 60 mask) q p) :
    (∀ k, (shortCells k T).card ≤ k) ∨ (mask, p) ∈ residuals_n60 := by
  have hpq : p * q = 60 := hreal.prod_eq
  have hlt_half := mask_lt_half_of_le_complement hle hprune
  have hlt_tot : mask < 1024 := by
    have hval : allClassesMask 60 / 2 + 1 = 1024 := by decide
    omega
  by_cases hp1 : p = 1
  · subst hp1; have hqn : q = 60 := by omega
    subst hqn; exact Or.inl (trivial_p_one_triangle_le hreal hprune)
  · by_cases hpn : p = 60
    · subst hpn; have hq1 : q = 1 := by nlinarith
      subst hq1; exact Or.inl (trivial_p_n_triangle_le hreal hprune)
    · have hp_gt : 1 < p := by omega
      have hp_lt : p < 60 := by
        have : p ≤ 60 := by rw [← hpq]; exact Nat.le_mul_of_pos_right p hq
        omega
      by_cases hm0 : mask < 128
      · rcases order_60_part1_classified (Nat.zero_le mask) hm0 hp_gt hp_lt hreal hprune with h | hr
        · exact Or.inl h
        · exact Or.inr (by simp [residuals_n60, hr])
      · 
        by_cases hm1 : mask < 256
        · rcases order_60_part2_classified (Nat.le_of_not_lt hm0) hm1 hp_gt hp_lt hreal hprune with h | hr
          · exact Or.inl h
          · exact Or.inr (by simp [residuals_n60, hr])
        · 
          by_cases hm2 : mask < 384
          · rcases order_60_part3_classified (Nat.le_of_not_lt hm1) hm2 hp_gt hp_lt hreal hprune with h | hr
            · exact Or.inl h
            · exact Or.inr (by simp [residuals_n60, hr])
          · 
            by_cases hm3 : mask < 512
            · rcases order_60_part4_classified (Nat.le_of_not_lt hm2) hm3 hp_gt hp_lt hreal hprune with h | hr
              · exact Or.inl h
              · exact Or.inr (by simp [residuals_n60, hr])
            · 
              by_cases hm4 : mask < 640
              · rcases order_60_part5_classified (Nat.le_of_not_lt hm3) hm4 hp_gt hp_lt hreal hprune with h | hr
                · exact Or.inl h
                · exact Or.inr (by simp [residuals_n60, hr])
              · 
                by_cases hm5 : mask < 768
                · rcases order_60_part6_classified (Nat.le_of_not_lt hm4) hm5 hp_gt hp_lt hreal hprune with h | hr
                  · exact Or.inl h
                  · exact Or.inr (by simp [residuals_n60, hr])
                · 
                  by_cases hm6 : mask < 896
                  · rcases order_60_part7_classified (Nat.le_of_not_lt hm5) hm6 hp_gt hp_lt hreal hprune with h | hr
                    · exact Or.inl h
                    · exact Or.inr (by simp [residuals_n60, hr])
                  · 
                    rcases order_60_part8_classified (Nat.le_of_not_lt hm6) hlt_tot hp_gt hp_lt hreal hprune with h | hr
                    · exact Or.inl h
                    · exact Or.inr (by simp [residuals_n60, hr])

def residuals_n72 : List (Nat × Nat) :=
  residuals_n72_part1 ++ residuals_n72_part2 ++ residuals_n72_part3 ++ residuals_n72_part4 ++ residuals_n72_part5 ++ residuals_n72_part6 ++ residuals_n72_part7 ++ residuals_n72_part8 ++ residuals_n72_part9 ++ residuals_n72_part10 ++ residuals_n72_part11 ++ residuals_n72_part12 ++ residuals_n72_part13 ++ residuals_n72_part14 ++ residuals_n72_part15 ++ residuals_n72_part16

theorem order_72_classified {mask p q : Nat} {T : Finset (Nat × Nat)}
    (hle : mask ≤ complementMask 72 mask) (hp : 0 < p) (hq : 0 < q)
    (hreal : RealizesDivisorGraph 72 mask p q T)
    (hprune : PruningHyp 72 mask p q ∨ PruningHyp 72 (complementMask 72 mask) q p) :
    (∀ k, (shortCells k T).card ≤ k) ∨ (mask, p) ∈ residuals_n72 := by
  have hpq : p * q = 72 := hreal.prod_eq
  have hlt_half := mask_lt_half_of_le_complement hle hprune
  have hlt_tot : mask < 1024 := by
    have hval : allClassesMask 72 / 2 + 1 = 1024 := by decide
    omega
  by_cases hp1 : p = 1
  · subst hp1; have hqn : q = 72 := by omega
    subst hqn; exact Or.inl (trivial_p_one_triangle_le hreal hprune)
  · by_cases hpn : p = 72
    · subst hpn; have hq1 : q = 1 := by nlinarith
      subst hq1; exact Or.inl (trivial_p_n_triangle_le hreal hprune)
    · have hp_gt : 1 < p := by omega
      have hp_lt : p < 72 := by
        have : p ≤ 72 := by rw [← hpq]; exact Nat.le_mul_of_pos_right p hq
        omega
      by_cases hm0 : mask < 64
      · rcases order_72_part1_classified (Nat.zero_le mask) hm0 hp_gt hp_lt hreal hprune with h | hr
        · exact Or.inl h
        · exact Or.inr (by simp [residuals_n72, hr])
      · 
        by_cases hm1 : mask < 128
        · rcases order_72_part2_classified (Nat.le_of_not_lt hm0) hm1 hp_gt hp_lt hreal hprune with h | hr
          · exact Or.inl h
          · exact Or.inr (by simp [residuals_n72, hr])
        · 
          by_cases hm2 : mask < 192
          · rcases order_72_part3_classified (Nat.le_of_not_lt hm1) hm2 hp_gt hp_lt hreal hprune with h | hr
            · exact Or.inl h
            · exact Or.inr (by simp [residuals_n72, hr])
          · 
            by_cases hm3 : mask < 256
            · rcases order_72_part4_classified (Nat.le_of_not_lt hm2) hm3 hp_gt hp_lt hreal hprune with h | hr
              · exact Or.inl h
              · exact Or.inr (by simp [residuals_n72, hr])
            · 
              by_cases hm4 : mask < 320
              · rcases order_72_part5_classified (Nat.le_of_not_lt hm3) hm4 hp_gt hp_lt hreal hprune with h | hr
                · exact Or.inl h
                · exact Or.inr (by simp [residuals_n72, hr])
              · 
                by_cases hm5 : mask < 384
                · rcases order_72_part6_classified (Nat.le_of_not_lt hm4) hm5 hp_gt hp_lt hreal hprune with h | hr
                  · exact Or.inl h
                  · exact Or.inr (by simp [residuals_n72, hr])
                · 
                  by_cases hm6 : mask < 448
                  · rcases order_72_part7_classified (Nat.le_of_not_lt hm5) hm6 hp_gt hp_lt hreal hprune with h | hr
                    · exact Or.inl h
                    · exact Or.inr (by simp [residuals_n72, hr])
                  · 
                    by_cases hm7 : mask < 512
                    · rcases order_72_part8_classified (Nat.le_of_not_lt hm6) hm7 hp_gt hp_lt hreal hprune with h | hr
                      · exact Or.inl h
                      · exact Or.inr (by simp [residuals_n72, hr])
                    · 
                      by_cases hm8 : mask < 576
                      · rcases order_72_part9_classified (Nat.le_of_not_lt hm7) hm8 hp_gt hp_lt hreal hprune with h | hr
                        · exact Or.inl h
                        · exact Or.inr (by simp [residuals_n72, hr])
                      · 
                        by_cases hm9 : mask < 640
                        · rcases order_72_part10_classified (Nat.le_of_not_lt hm8) hm9 hp_gt hp_lt hreal hprune with h | hr
                          · exact Or.inl h
                          · exact Or.inr (by simp [residuals_n72, hr])
                        · 
                          by_cases hm10 : mask < 704
                          · rcases order_72_part11_classified (Nat.le_of_not_lt hm9) hm10 hp_gt hp_lt hreal hprune with h | hr
                            · exact Or.inl h
                            · exact Or.inr (by simp [residuals_n72, hr])
                          · 
                            by_cases hm11 : mask < 768
                            · rcases order_72_part12_classified (Nat.le_of_not_lt hm10) hm11 hp_gt hp_lt hreal hprune with h | hr
                              · exact Or.inl h
                              · exact Or.inr (by simp [residuals_n72, hr])
                            · 
                              by_cases hm12 : mask < 832
                              · rcases order_72_part13_classified (Nat.le_of_not_lt hm11) hm12 hp_gt hp_lt hreal hprune with h | hr
                                · exact Or.inl h
                                · exact Or.inr (by simp [residuals_n72, hr])
                              · 
                                by_cases hm13 : mask < 896
                                · rcases order_72_part14_classified (Nat.le_of_not_lt hm12) hm13 hp_gt hp_lt hreal hprune with h | hr
                                  · exact Or.inl h
                                  · exact Or.inr (by simp [residuals_n72, hr])
                                · 
                                  by_cases hm14 : mask < 960
                                  · rcases order_72_part15_classified (Nat.le_of_not_lt hm13) hm14 hp_gt hp_lt hreal hprune with h | hr
                                    · exact Or.inl h
                                    · exact Or.inr (by simp [residuals_n72, hr])
                                  · 
                                    rcases order_72_part16_classified (Nat.le_of_not_lt hm14) hlt_tot hp_gt hp_lt hreal hprune with h | hr
                                    · exact Or.inl h
                                    · exact Or.inr (by simp [residuals_n72, hr])

def residualListOfOrder (n : Nat) : List (Nat × Nat) :=
  match n with
  | 24 => residuals_n24
  | 30 => residuals_n30
  | 36 => residuals_n36
  | 40 => residuals_n40
  | 42 => residuals_n42
  | 48 => residuals_n48
  | 56 => residuals_n56
  | 60 => residuals_n60
  | 66 => residuals_n66
  | 70 => residuals_n70
  | 72 => residuals_n72
  | _ => []

theorem order_le_72_classified {n mask p q : Nat} {T : Finset (Nat × Nat)}
    (hn_lo : 1 ≤ n) (hn_hi : n ≤ 72)
    (hle : mask ≤ complementMask n mask) (hp : 0 < p) (hq : 0 < q)
    (hreal : RealizesDivisorGraph n mask p q T)
    (hprune : SatisfiesOrderGraphPruning n mask p q ∨
      SatisfiesOrderGraphPruning n (complementMask n mask) q p) :
    (∀ k, (shortCells k T).card ≤ k) ∨ (mask, p) ∈ residualListOfOrder n := by
  have hp' := toPruningHyp_or hprune
  interval_cases n
  · rcases order_1_classified hle hp hq hreal hp' with h | hr
    · exact Or.inl h
    · simp [residuals_n1] at hr
  · rcases order_2_classified hle hp hq hreal hp' with h | hr
    · exact Or.inl h
    · simp [residuals_n2] at hr
  · rcases order_3_classified hle hp hq hreal hp' with h | hr
    · exact Or.inl h
    · simp [residuals_n3] at hr
  · rcases order_4_classified hle hp hq hreal hp' with h | hr
    · exact Or.inl h
    · simp [residuals_n4] at hr
  · rcases order_5_classified hle hp hq hreal hp' with h | hr
    · exact Or.inl h
    · simp [residuals_n5] at hr
  · rcases order_6_classified hle hp hq hreal hp' with h | hr
    · exact Or.inl h
    · simp [residuals_n6] at hr
  · rcases order_7_classified hle hp hq hreal hp' with h | hr
    · exact Or.inl h
    · simp [residuals_n7] at hr
  · rcases order_8_classified hle hp hq hreal hp' with h | hr
    · exact Or.inl h
    · simp [residuals_n8] at hr
  · rcases order_9_classified hle hp hq hreal hp' with h | hr
    · exact Or.inl h
    · simp [residuals_n9] at hr
  · rcases order_10_classified hle hp hq hreal hp' with h | hr
    · exact Or.inl h
    · simp [residuals_n10] at hr
  · rcases order_11_classified hle hp hq hreal hp' with h | hr
    · exact Or.inl h
    · simp [residuals_n11] at hr
  · rcases order_12_classified hle hp hq hreal hp' with h | hr
    · exact Or.inl h
    · simp [residuals_n12] at hr
  · rcases order_13_classified hle hp hq hreal hp' with h | hr
    · exact Or.inl h
    · simp [residuals_n13] at hr
  · rcases order_14_classified hle hp hq hreal hp' with h | hr
    · exact Or.inl h
    · simp [residuals_n14] at hr
  · rcases order_15_classified hle hp hq hreal hp' with h | hr
    · exact Or.inl h
    · simp [residuals_n15] at hr
  · rcases order_16_classified hle hp hq hreal hp' with h | hr
    · exact Or.inl h
    · simp [residuals_n16] at hr
  · rcases order_17_classified hle hp hq hreal hp' with h | hr
    · exact Or.inl h
    · simp [residuals_n17] at hr
  · rcases order_18_classified hle hp hq hreal hp' with h | hr
    · exact Or.inl h
    · simp [residuals_n18] at hr
  · rcases order_19_classified hle hp hq hreal hp' with h | hr
    · exact Or.inl h
    · simp [residuals_n19] at hr
  · rcases order_20_classified hle hp hq hreal hp' with h | hr
    · exact Or.inl h
    · simp [residuals_n20] at hr
  · rcases order_21_classified hle hp hq hreal hp' with h | hr
    · exact Or.inl h
    · simp [residuals_n21] at hr
  · rcases order_22_classified hle hp hq hreal hp' with h | hr
    · exact Or.inl h
    · simp [residuals_n22] at hr
  · rcases order_23_classified hle hp hq hreal hp' with h | hr
    · exact Or.inl h
    · simp [residuals_n23] at hr
  · exact order_24_classified hle hp hq hreal hp'
  · rcases order_25_classified hle hp hq hreal hp' with h | hr
    · exact Or.inl h
    · simp [residuals_n25] at hr
  · rcases order_26_classified hle hp hq hreal hp' with h | hr
    · exact Or.inl h
    · simp [residuals_n26] at hr
  · rcases order_27_classified hle hp hq hreal hp' with h | hr
    · exact Or.inl h
    · simp [residuals_n27] at hr
  · rcases order_28_classified hle hp hq hreal hp' with h | hr
    · exact Or.inl h
    · simp [residuals_n28] at hr
  · rcases order_29_classified hle hp hq hreal hp' with h | hr
    · exact Or.inl h
    · simp [residuals_n29] at hr
  · exact order_30_classified hle hp hq hreal hp'
  · rcases order_31_classified hle hp hq hreal hp' with h | hr
    · exact Or.inl h
    · simp [residuals_n31] at hr
  · rcases order_32_classified hle hp hq hreal hp' with h | hr
    · exact Or.inl h
    · simp [residuals_n32] at hr
  · rcases order_33_classified hle hp hq hreal hp' with h | hr
    · exact Or.inl h
    · simp [residuals_n33] at hr
  · rcases order_34_classified hle hp hq hreal hp' with h | hr
    · exact Or.inl h
    · simp [residuals_n34] at hr
  · rcases order_35_classified hle hp hq hreal hp' with h | hr
    · exact Or.inl h
    · simp [residuals_n35] at hr
  · exact order_36_classified hle hp hq hreal hp'
  · rcases order_37_classified hle hp hq hreal hp' with h | hr
    · exact Or.inl h
    · simp [residuals_n37] at hr
  · rcases order_38_classified hle hp hq hreal hp' with h | hr
    · exact Or.inl h
    · simp [residuals_n38] at hr
  · rcases order_39_classified hle hp hq hreal hp' with h | hr
    · exact Or.inl h
    · simp [residuals_n39] at hr
  · exact order_40_classified hle hp hq hreal hp'
  · rcases order_41_classified hle hp hq hreal hp' with h | hr
    · exact Or.inl h
    · simp [residuals_n41] at hr
  · exact order_42_classified hle hp hq hreal hp'
  · rcases order_43_classified hle hp hq hreal hp' with h | hr
    · exact Or.inl h
    · simp [residuals_n43] at hr
  · rcases order_44_classified hle hp hq hreal hp' with h | hr
    · exact Or.inl h
    · simp [residuals_n44] at hr
  · rcases order_45_classified hle hp hq hreal hp' with h | hr
    · exact Or.inl h
    · simp [residuals_n45] at hr
  · rcases order_46_classified hle hp hq hreal hp' with h | hr
    · exact Or.inl h
    · simp [residuals_n46] at hr
  · rcases order_47_classified hle hp hq hreal hp' with h | hr
    · exact Or.inl h
    · simp [residuals_n47] at hr
  · exact order_48_classified hle hp hq hreal hp'
  · rcases order_49_classified hle hp hq hreal hp' with h | hr
    · exact Or.inl h
    · simp [residuals_n49] at hr
  · rcases order_50_classified hle hp hq hreal hp' with h | hr
    · exact Or.inl h
    · simp [residuals_n50] at hr
  · rcases order_51_classified hle hp hq hreal hp' with h | hr
    · exact Or.inl h
    · simp [residuals_n51] at hr
  · rcases order_52_classified hle hp hq hreal hp' with h | hr
    · exact Or.inl h
    · simp [residuals_n52] at hr
  · rcases order_53_classified hle hp hq hreal hp' with h | hr
    · exact Or.inl h
    · simp [residuals_n53] at hr
  · rcases order_54_classified hle hp hq hreal hp' with h | hr
    · exact Or.inl h
    · simp [residuals_n54, residuals_n54_s0, residuals_n54_s1] at hr
  · rcases order_55_classified hle hp hq hreal hp' with h | hr
    · exact Or.inl h
    · simp [residuals_n55] at hr
  · exact order_56_classified hle hp hq hreal hp'
  · rcases order_57_classified hle hp hq hreal hp' with h | hr
    · exact Or.inl h
    · simp [residuals_n57] at hr
  · rcases order_58_classified hle hp hq hreal hp' with h | hr
    · exact Or.inl h
    · simp [residuals_n58] at hr
  · rcases order_59_classified hle hp hq hreal hp' with h | hr
    · exact Or.inl h
    · simp [residuals_n59] at hr
  · exact order_60_classified hle hp hq hreal hp'
  · rcases order_61_classified hle hp hq hreal hp' with h | hr
    · exact Or.inl h
    · simp [residuals_n61] at hr
  · rcases order_62_classified hle hp hq hreal hp' with h | hr
    · exact Or.inl h
    · simp [residuals_n62] at hr
  · rcases order_63_classified hle hp hq hreal hp' with h | hr
    · exact Or.inl h
    · simp [residuals_n63] at hr
  · rcases order_64_classified hle hp hq hreal hp' with h | hr
    · exact Or.inl h
    · simp [residuals_n64] at hr
  · rcases order_65_classified hle hp hq hreal hp' with h | hr
    · exact Or.inl h
    · simp [residuals_n65] at hr
  · exact order_66_classified hle hp hq hreal hp'
  · rcases order_67_classified hle hp hq hreal hp' with h | hr
    · exact Or.inl h
    · simp [residuals_n67] at hr
  · rcases order_68_classified hle hp hq hreal hp' with h | hr
    · exact Or.inl h
    · simp [residuals_n68] at hr
  · rcases order_69_classified hle hp hq hreal hp' with h | hr
    · exact Or.inl h
    · simp [residuals_n69] at hr
  · exact order_70_classified hle hp hq hreal hp'
  · rcases order_71_classified hle hp hq hreal hp' with h | hr
    · exact Or.inl h
    · simp [residuals_n71] at hr
  · exact order_72_classified hle hp hq hreal hp'

theorem cbc_le_72_reduction_or_residual {n : Nat} {T₀ : List Bayonet.Cell}
    (hn_lo : 1 ≤ n) (hn_hi : n ≤ 72) (hCBC : Bayonet.IsCBC n T₀) :
    (∀ k, (shortCells k T₀.toFinset).card ≤ k) ∨
      ∃ mask p q : Nat, ∃ T : Finset (Nat × Nat),
        mask ≤ complementMask n mask ∧
        RealizesDivisorGraph n mask p q T ∧
        (∀ k, (shortCells k T).card = (shortCells k T₀.toFinset).card) ∧
        (mask, p) ∈ residualListOfOrder n := by
  obtain ⟨mask, p, q, T, hle, hreal, hcard, hprune⟩ := divisor_graph_reduction_up_to_complement hCBC
  have hp_pos : 0 < p := hprune.elim (fun h => h.p_pos) (fun h => h.q_pos)
  have hq_pos : 0 < q := hprune.elim (fun h => h.q_pos) (fun h => h.p_pos)
  rcases order_le_72_classified hn_lo hn_hi hle hp_pos hq_pos hreal hprune with htri | hres
  · left; intro k; rw [← hcard k]; exact htri k
  · exact Or.inr ⟨mask, p, q, T, hle, hreal, hcard, hres⟩

end ShorAndStrongTriangle
