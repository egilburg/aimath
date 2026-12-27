module

public import ShorAndStrongTriangle.OrderGraphsAll
public import ShorAndStrongTriangle.DualBelow72.Shard01
public import ShorAndStrongTriangle.DualBelow72.Shard02
public import ShorAndStrongTriangle.DualBelow72.Shard03
public import ShorAndStrongTriangle.DualBelow72.Shard04
public import ShorAndStrongTriangle.DualBelow72.Shard05
public import ShorAndStrongTriangle.DualBelow72.Shard06
public import ShorAndStrongTriangle.DualBelow72.Shard07
public import ShorAndStrongTriangle.DualBelow72.Shard08
public import ShorAndStrongTriangle.DualBelow72.Shard09
public import ShorAndStrongTriangle.DualBelow72.Shard10
public import ShorAndStrongTriangle.DualBelow72.Shard11
public import ShorAndStrongTriangle.DualBelow72.Shard12
public import ShorAndStrongTriangle.DualBelow72.Shard13
public import ShorAndStrongTriangle.DualBelow72.Shard14
public import ShorAndStrongTriangle.DualBelow72.Shard15
public import ShorAndStrongTriangle.DualBelow72.Shard16
public import ShorAndStrongTriangle.DualBelow72.Shard17
public import ShorAndStrongTriangle.DualBelow72.Shard18
public import ShorAndStrongTriangle.DualBelow72.Shard19
public import ShorAndStrongTriangle.DualBelow72.Shard20
public import ShorAndStrongTriangle.DualBelow72.Shard21
public import ShorAndStrongTriangle.DualBelow72.Shard22
public import ShorAndStrongTriangle.DualBelow72.Shard23
public import ShorAndStrongTriangle.DualBelow72.Shard24
public import ShorAndStrongTriangle.DualBelow72.Shard25
public import ShorAndStrongTriangle.DualBelow72.Shard26
public import ShorAndStrongTriangle.DualEarly72.Shard01
public import ShorAndStrongTriangle.DualEarly72.Shard02
public import ShorAndStrongTriangle.DualEarly72.Shard03
public import ShorAndStrongTriangle.DualEarly72.Shard04
public import ShorAndStrongTriangle.DualEarly72.Shard05
public import ShorAndStrongTriangle.DualEarly72.Shard06
public import ShorAndStrongTriangle.DualEarly72.Shard07
public import ShorAndStrongTriangle.DualEarly72.Shard08
public import ShorAndStrongTriangle.DualEarly72.Shard09
public import ShorAndStrongTriangle.DualEarly72.Shard10
public import ShorAndStrongTriangle.DualEarly72.Shard11
public import ShorAndStrongTriangle.DualEarly72.Shard12
public import ShorAndStrongTriangle.DualEarly72.Shard13
public import ShorAndStrongTriangle.DualEarly72.Shard14
public import ShorAndStrongTriangle.DualEarly72.Shard15
public import ShorAndStrongTriangle.DualEarly72.Shard16
public import ShorAndStrongTriangle.DualEarly72.Shard17
public import ShorAndStrongTriangle.DualEarly72.Shard18
public import ShorAndStrongTriangle.DualEarly72.Shard19
public import ShorAndStrongTriangle.DualExcess72.Shard01
public import ShorAndStrongTriangle.DualExcess72.Shard02
public import ShorAndStrongTriangle.DualExcess72.Shard03
public import ShorAndStrongTriangle.DualExcess72.Shard04
public import ShorAndStrongTriangle.DualExcess72.Shard05
public import ShorAndStrongTriangle.DualExcess72.Shard06
public import ShorAndStrongTriangle.DualExcess72.Shard07
public import ShorAndStrongTriangle.DualExcess72.Shard08
public import ShorAndStrongTriangle.DualExcess72.Shard09
public import ShorAndStrongTriangle.DualExcess72.Shard10
public import ShorAndStrongTriangle.DualExcess72.Shard11
public import ShorAndStrongTriangle.DualExcess72.Shard12
public import ShorAndStrongTriangle.DualExcess72.Shard13
public import ShorAndStrongTriangle.DualExcess72.Shard14
public import ShorAndStrongTriangle.DualExcess72.Shard15
public import ShorAndStrongTriangle.DualExcess72.Shard16
public import ShorAndStrongTriangle.DualExcess72.Shard17
public import ShorAndStrongTriangle.DualExcess72.Shard18
public import ShorAndStrongTriangle.DualExcess72.Shard19
public import ShorAndStrongTriangle.DualExcess72.Shard20
public import ShorAndStrongTriangle.DualExcess72.Shard21
public import ShorAndStrongTriangle.DualExcess72.Shard22
public import ShorAndStrongTriangle.DualExcess72.Shard23
public import ShorAndStrongTriangle.DualExcess72.Shard24
public import ShorAndStrongTriangle.DualExcess72.Shard25
public import ShorAndStrongTriangle.DualExcess72.Shard26
public import ShorAndStrongTriangle.RUPCertsBelow72
public import ShorAndStrongTriangle.RUPCertsEarly72
public import ShorAndStrongTriangle.Witness31
public import ShorAndStrongTriangle.Order72Scaling
public import ShorAndStrongTriangle.BayonetWitnesses
public import ShorAndStrongTriangle.BayonetCBC

/-!
# Theorem 6: Sharp Order `n = 72` for Strong Triangle Violations (`TriangleMain`)

Assembles the complete proof of **Theorem 6** and its finite-maximal-code consequence
from *Finite noncompletion of Shor's code and sharp triangle violations for complete
bayonet codes*:
- **Part (i) (`theorem_6_below_72`)**: Every `n`-CBC with `1 ≤ n ≤ 71` satisfies
  `B_T(k) ≤ k` for every cutoff `k`.
- **Part (ii) (`theorem_6_early_72`, `theorem_6_early_72_witness`)**: At order `n = 72`,
  every `72`-CBC satisfies `B_T(k) ≤ k` for all `k ≤ 30` and `B_T(31) ≤ 32`, and
  `Witness31.table` attains `B_T(31) = 32`.
- **Part (iii) (`theorem_6_excess_72`, `theorem_6_excess_72_sharp`)**: At order `n = 72`,
  every `72`-CBC satisfies `B_T(k) ≤ k + 2` for all `k` and `B_T(k) ≤ k + 1` for all `k ≤ 31`,
  and `Order72.table` attains `B_T(32) = 34 = 32 + 2`.
- **Part (iv) (`Order72Scaling.theorem_6_scaling`)**: For every `d ≥ 1`, there exists
  a `(72 * d)`-CBC with at least `34 * d` bayonet words of length `≤ 32 * d`.
- **Finite-maximal consequence (`theorem_6_finite_maximal_order_ge_72`)**: Any finite
  maximal code `C` over a finite alphabet violating the ordinary bayonet triangle bound
  has pure `a`-order `n ≥ 72`.
-/

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0


@[expose] public section

namespace ShorAndStrongTriangle

section AllowedListBridges

private theorem allowed_eq_n36_g214_k26 :
    allowed_n36_g214_k26 = allowedList_n36_g214_k26 := by
  decide +kernel

private theorem allowed_eq_n36_g214_k28 :
    allowed_n36_g214_k28 = allowedList_n36_g214_k28 := by
  decide +kernel

private theorem allowed_eq_n60_g397_k42 :
    allowed_n60_g397_k42 = allowedList_n60_g397_k42 := by
  decide +kernel

private theorem allowed_eq_n60_g397_k45 :
    allowed_n60_g397_k45 = allowedList_n60_g397_k45 := by
  decide +kernel

private theorem allowed_eq_n72_g105_k26 :
    allowed_n72_g105_k26 = allowedList_n72_g105_k26 := by
  decide +kernel

private theorem allowed_eq_n72_g105_k28 :
    allowed_n72_g105_k28 = allowedList_n72_g105_k28 := by
  decide +kernel

private theorem allowed_eq_n72_g790_k26 :
    allowed_n72_g790_k26 = allowedList_n72_g790_k26 := by
  decide +kernel

private theorem allowed_eq_n72_g790_k28 :
    allowed_n72_g790_k28 = allowedList_n72_g790_k28 := by
  decide +kernel

private theorem allowed_eq_n72_g918_k26 :
    allowed_n72_g918_k26 = allowedList_n72_g918_k26 := by
  decide +kernel

private theorem allowed_eq_n72_g918_k28 :
    allowed_n72_g918_k28 = allowedList_n72_g918_k28 := by
  decide +kernel

end AllowedListBridges

section ResidualDispatchBelow72

private theorem residuals_n24_flat : residuals_n24 = [(22, 4), (27, 6), (39, 6), (51, 6)] := rfl

private theorem dual_below72_order_24 {mask p q : ℕ} {T : Finset (ℕ × ℕ)}
    (hreal : RealizesDivisorGraph 24 mask p q T)
    (hres : (mask, p) ∈ residuals_n24) :
    ∀ k : ℕ, (shortCells k T).card ≤ k := by
  rw [residuals_n24_flat] at hres
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 6 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_below72_24_22_4 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 4 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_below72_24_27_6 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 4 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_below72_24_39_6 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 4 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_below72_24_51_6 hreal
  exact absurd hres (List.not_mem_nil)

private theorem residuals_n30_flat : residuals_n30 = [(22, 5), (42, 3), (51, 15)] := rfl

private theorem dual_below72_order_30 {mask p q : ℕ} {T : Finset (ℕ × ℕ)}
    (hreal : RealizesDivisorGraph 30 mask p q T)
    (hres : (mask, p) ∈ residuals_n30) :
    ∀ k : ℕ, (shortCells k T).card ≤ k := by
  rw [residuals_n30_flat] at hres
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 6 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_below72_30_22_5 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 10 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_below72_30_42_3 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 2 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_below72_30_51_15 hreal
  exact absurd hres (List.not_mem_nil)

private theorem residuals_n36_flat : residuals_n36 = [(13, 6), (41, 6), (44, 3), (96, 3)] := rfl

private theorem dual_below72_order_36 {mask p q : ℕ} {T : Finset (ℕ × ℕ)}
    (hreal : RealizesDivisorGraph 36 mask p q T)
    (hres : (mask, p) ∈ residuals_n36) :
    ∀ k : ℕ, (shortCells k T).card ≤ k := by
  rw [residuals_n36_flat] at hres
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 6 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_below72_36_13_6 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 6 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_below72_36_41_6_nonrup hreal
      (fun T' hT' hA => rup_n36_g214_k26 hT' (by simpa [allowed_eq_n36_g214_k26] using hA))
      (fun T' hT' hA => rup_n36_g214_k28 hT' (by simpa [allowed_eq_n36_g214_k28] using hA))
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 12 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_below72_36_44_3 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 12 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_below72_36_96_3 hreal
  exact absurd hres (List.not_mem_nil)

private theorem residuals_n40_flat : residuals_n40 = [(27, 10), (42, 4), (51, 10)] := rfl

private theorem dual_below72_order_40 {mask p q : ℕ} {T : Finset (ℕ × ℕ)}
    (hreal : RealizesDivisorGraph 40 mask p q T)
    (hres : (mask, p) ∈ residuals_n40) :
    ∀ k : ℕ, (shortCells k T).card ≤ k := by
  rw [residuals_n40_flat] at hres
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 4 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_below72_40_27_10 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 10 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_below72_40_42_4 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 4 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_below72_40_51_10 hreal
  exact absurd hres (List.not_mem_nil)

private theorem residuals_n42_flat : residuals_n42 = [(14, 7), (43, 21), (50, 3)] := rfl

private theorem dual_below72_order_42 {mask p q : ℕ} {T : Finset (ℕ × ℕ)}
    (hreal : RealizesDivisorGraph 42 mask p q T)
    (hres : (mask, p) ∈ residuals_n42) :
    ∀ k : ℕ, (shortCells k T).card ≤ k := by
  rw [residuals_n42_flat] at hres
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 6 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_below72_42_14_7 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 2 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_below72_42_43_21 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 14 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_below72_42_50_3 hreal
  exact absurd hres (List.not_mem_nil)

private theorem residuals_n48_flat : residuals_n48 = [(22, 4), (27, 6), (39, 6), (51, 6), (76, 4), (86, 8), (88, 4), (93, 8), (94, 8), (105, 6), (106, 6), (111, 12), (123, 12), (135, 6), (141, 6), (147, 6), (154, 6), (155, 6), (159, 12), (167, 6), (179, 6), (201, 6), (202, 6), (207, 12), (219, 12), (228, 4), (233, 6), (246, 8)] := rfl

private theorem dual_below72_order_48 {mask p q : ℕ} {T : Finset (ℕ × ℕ)}
    (hreal : RealizesDivisorGraph 48 mask p q T)
    (hres : (mask, p) ∈ residuals_n48) :
    ∀ k : ℕ, (shortCells k T).card ≤ k := by
  rw [residuals_n48_flat] at hres
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 12 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_below72_48_22_4 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 8 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_below72_48_27_6 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 8 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_below72_48_39_6 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 8 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_below72_48_51_6 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 12 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_below72_48_76_4 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 6 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_below72_48_86_8 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 12 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_below72_48_88_4 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 6 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_below72_48_93_8 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 6 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_below72_48_94_8 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 8 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_below72_48_105_6 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 8 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_below72_48_106_6 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 4 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_below72_48_111_12 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 4 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_below72_48_123_12 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 8 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_below72_48_135_6 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 8 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_below72_48_141_6 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 8 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_below72_48_147_6 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 8 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_below72_48_154_6 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 8 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_below72_48_155_6 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 4 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_below72_48_159_12 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 8 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_below72_48_167_6 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 8 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_below72_48_179_6 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 8 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_below72_48_201_6 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 8 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_below72_48_202_6 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 4 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_below72_48_207_12 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 4 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_below72_48_219_12 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 12 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_below72_48_228_4 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 8 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_below72_48_233_6 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 6 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_below72_48_246_8 hreal
  exact absurd hres (List.not_mem_nil)

private theorem residuals_n56_flat : residuals_n56 = [(27, 14), (42, 4), (51, 14)] := rfl

private theorem dual_below72_order_56 {mask p q : ℕ} {T : Finset (ℕ × ℕ)}
    (hreal : RealizesDivisorGraph 56 mask p q T)
    (hres : (mask, p) ∈ residuals_n56) :
    ∀ k : ℕ, (shortCells k T).card ≤ k := by
  rw [residuals_n56_flat] at hres
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 4 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_below72_56_27_14 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 14 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_below72_56_42_4 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 4 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_below72_56_51_14 hreal
  exact absurd hres (List.not_mem_nil)

private theorem residuals_n60_flat : residuals_n60 = [(168, 5), (172, 5), (174, 5), (276, 2), (389, 10), (390, 10), (396, 10), (397, 10), (398, 10), (421, 10), (423, 10), (429, 10), (430, 10), (439, 10), (445, 10), (584, 3), (600, 3), (602, 3), (649, 15), (650, 15), (651, 15), (683, 15), (715, 15), (747, 15), (785, 6), (786, 6), (792, 6), (793, 6), (794, 6), (849, 6), (851, 6), (855, 6), (857, 6), (858, 6), (861, 6), (927, 30)] := rfl

private theorem dual_below72_order_60 {mask p q : ℕ} {T : Finset (ℕ × ℕ)}
    (hreal : RealizesDivisorGraph 60 mask p q T)
    (hres : (mask, p) ∈ residuals_n60) :
    ∀ k : ℕ, (shortCells k T).card ≤ k := by
  rw [residuals_n60_flat] at hres
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 12 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_below72_60_168_5 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 12 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_below72_60_172_5 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 12 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_below72_60_174_5 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 30 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_below72_60_276_2 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 6 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_below72_60_389_10 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 6 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_below72_60_390_10 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 6 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_below72_60_396_10 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 6 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_below72_60_397_10_nonrup hreal
      (fun T' hT' hA => rup_n60_g397_k42 hT' (by simpa [allowed_eq_n60_g397_k42] using hA))
      (fun T' hT' hA => rup_n60_g397_k45 hT' (by simpa [allowed_eq_n60_g397_k45] using hA))
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 6 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_below72_60_398_10 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 6 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_below72_60_421_10 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 6 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_below72_60_423_10 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 6 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_below72_60_429_10 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 6 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_below72_60_430_10 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 6 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_below72_60_439_10 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 6 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_below72_60_445_10 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 20 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_below72_60_584_3 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 20 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_below72_60_600_3 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 20 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_below72_60_602_3 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 4 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_below72_60_649_15 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 4 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_below72_60_650_15 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 4 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_below72_60_651_15 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 4 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_below72_60_683_15 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 4 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_below72_60_715_15 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 4 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_below72_60_747_15 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 10 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_below72_60_785_6 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 10 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_below72_60_786_6 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 10 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_below72_60_792_6 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 10 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_below72_60_793_6 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 10 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_below72_60_794_6 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 10 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_below72_60_849_6 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 10 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_below72_60_851_6 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 10 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_below72_60_855_6 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 10 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_below72_60_857_6 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 10 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_below72_60_858_6 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 10 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_below72_60_861_6 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 2 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_below72_60_927_30 hreal
  exact absurd hres (List.not_mem_nil)

private theorem residuals_n66_flat : residuals_n66 = [(14, 11), (43, 33), (50, 3)] := rfl

private theorem dual_below72_order_66 {mask p q : ℕ} {T : Finset (ℕ × ℕ)}
    (hreal : RealizesDivisorGraph 66 mask p q T)
    (hres : (mask, p) ∈ residuals_n66) :
    ∀ k : ℕ, (shortCells k T).card ≤ k := by
  rw [residuals_n66_flat] at hres
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 6 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_below72_66_14_11 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 2 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_below72_66_43_33 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 22 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_below72_66_50_3 hreal
  exact absurd hres (List.not_mem_nil)

private theorem residuals_n70_flat : residuals_n70 = [(22, 7), (42, 5), (51, 35)] := rfl

private theorem dual_below72_order_70 {mask p q : ℕ} {T : Finset (ℕ × ℕ)}
    (hreal : RealizesDivisorGraph 70 mask p q T)
    (hres : (mask, p) ∈ residuals_n70) :
    ∀ k : ℕ, (shortCells k T).card ≤ k := by
  rw [residuals_n70_flat] at hres
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 10 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_below72_70_22_7 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 14 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_below72_70_42_5 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 2 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_below72_70_51_35 hreal
  exact absurd hres (List.not_mem_nil)

private theorem dual_below72_all {n mask p q : ℕ} {T : Finset (ℕ × ℕ)}
    (hn_hi : n ≤ 71)
    (hreal : RealizesDivisorGraph n mask p q T)
    (hres : (mask, p) ∈ residualListOfOrder n) :
    ∀ k : ℕ, (shortCells k T).card ≤ k := by
  unfold residualListOfOrder at hres
  split at hres
  · exact dual_below72_order_24 hreal hres
  · exact dual_below72_order_30 hreal hres
  · exact dual_below72_order_36 hreal hres
  · exact dual_below72_order_40 hreal hres
  · exact dual_below72_order_42 hreal hres
  · exact dual_below72_order_48 hreal hres
  · exact dual_below72_order_56 hreal hres
  · exact dual_below72_order_60 hreal hres
  · exact dual_below72_order_66 hreal hres
  · exact dual_below72_order_70 hreal hres
  · omega
  · exact absurd hres List.not_mem_nil

end ResidualDispatchBelow72

section ResidualDispatchOrder72

private theorem residuals_n72_flat : residuals_n72 = [(27, 6), (37, 6), (39, 6), (45, 6), (50, 6), (51, 6), (75, 6), (97, 6), (100, 3), (103, 6), (105, 6), (108, 3), (119, 12), (169, 6), (267, 6), (283, 6), (290, 6), (291, 6), (295, 12), (304, 3), (307, 6), (311, 12), (319, 12), (322, 4), (326, 4), (336, 4), (338, 4), (342, 4), (355, 12), (358, 6), (359, 12), (360, 4), (364, 4), (371, 12), (373, 6), (374, 6), (376, 4), (379, 12), (404, 6), (447, 18), (483, 12), (529, 6), (576, 3), (596, 6), (597, 6), (607, 18), (615, 18), (631, 18), (639, 18), (704, 3), (719, 18), (735, 18), (743, 18), (759, 18), (768, 3), (787, 12), (788, 6), (790, 6), (795, 18), (799, 18), (819, 18), (823, 18), (831, 18), (836, 6), (837, 6), (848, 6), (850, 6), (854, 12), (915, 12), (918, 6), (923, 18), (927, 18), (947, 18), (951, 18), (978, 6), (982, 12)] := rfl

private theorem dual_early72_all {mask p q : ℕ} {T : Finset (ℕ × ℕ)}
    (hreal : RealizesDivisorGraph 72 mask p q T)
    (hres : (mask, p) ∈ residuals_n72) :
    (∀ k : ℕ, k ≤ 30 → (shortCells k T).card ≤ k) ∧ (shortCells 31 T).card ≤ 32 := by
  rw [residuals_n72_flat] at hres
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 12 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_early72_27_6 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 12 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_early72_37_6 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 12 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_early72_39_6 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 12 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_early72_45_6 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 12 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_early72_50_6 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 12 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_early72_51_6 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 12 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_early72_75_6 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 12 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_early72_97_6 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 24 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_early72_100_3 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 12 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_early72_103_6 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 12 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_early72_105_6_nonrup hreal
      (fun T' hT' hA => rup_n72_g105_k26 hT' (by simpa [allowed_eq_n72_g105_k26] using hA))
      (fun T' hT' hA => rup_n72_g105_k28 hT' (by simpa [allowed_eq_n72_g105_k28] using hA))
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 24 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_early72_108_3 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 6 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_early72_119_12 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 12 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_early72_169_6 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 12 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_early72_267_6 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 12 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_early72_283_6 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 12 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_early72_290_6 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 12 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_early72_291_6 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 6 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_early72_295_12 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 24 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_early72_304_3 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 12 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_early72_307_6 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 6 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_early72_311_12 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 6 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_early72_319_12 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 18 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_early72_322_4 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 18 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_early72_326_4 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 18 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_early72_336_4 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 18 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_early72_338_4 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 18 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_early72_342_4 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 6 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_early72_355_12 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 12 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_early72_358_6 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 6 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_early72_359_12 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 18 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_early72_360_4 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 18 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_early72_364_4 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 6 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_early72_371_12 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 12 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_early72_373_6 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 12 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_early72_374_6 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 18 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_early72_376_4 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 6 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_early72_379_12 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 12 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_early72_404_6 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 4 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_early72_447_18 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 6 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_early72_483_12 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 12 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_early72_529_6 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 24 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_early72_576_3 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 12 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_early72_596_6 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 12 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_early72_597_6 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 4 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_early72_607_18 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 4 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_early72_615_18 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 4 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_early72_631_18 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 4 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_early72_639_18 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 24 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_early72_704_3 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 4 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_early72_719_18 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 4 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_early72_735_18 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 4 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_early72_743_18 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 4 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_early72_759_18 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 24 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_early72_768_3 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 6 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_early72_787_12 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 12 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_early72_788_6 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 12 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_early72_790_6_nonrup hreal
      (fun T' hT' hA => rup_n72_g790_k26 hT' (by simpa [allowed_eq_n72_g790_k26] using hA))
      (fun T' hT' hA => rup_n72_g790_k28 hT' (by simpa [allowed_eq_n72_g790_k28] using hA))
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 4 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_early72_795_18 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 4 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_early72_799_18 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 4 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_early72_819_18 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 4 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_early72_823_18 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 4 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_early72_831_18 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 12 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_early72_836_6 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 12 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_early72_837_6 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 12 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_early72_848_6 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 12 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_early72_850_6 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 6 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_early72_854_12 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 6 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_early72_915_12 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 12 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_early72_918_6_nonrup hreal
      (fun T' hT' hA => rup_n72_g918_k26 hT' (by simpa [allowed_eq_n72_g918_k26] using hA))
      (fun T' hT' hA => rup_n72_g918_k28 hT' (by simpa [allowed_eq_n72_g918_k28] using hA))
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 4 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_early72_923_18 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 4 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_early72_927_18 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 4 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_early72_947_18 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 4 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_early72_951_18 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 12 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_early72_978_6 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 6 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_early72_982_12 hreal
  exact absurd hres List.not_mem_nil

private theorem dual_excess72_all {mask p q : ℕ} {T : Finset (ℕ × ℕ)}
    (hreal : RealizesDivisorGraph 72 mask p q T)
    (hres : (mask, p) ∈ residuals_n72) :
    ∀ k : ℕ, (shortCells k T).card ≤ k + 2 := by
  rw [residuals_n72_flat] at hres
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 12 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_excess72_27_6 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 12 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_excess72_37_6 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 12 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_excess72_39_6 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 12 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_excess72_45_6 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 12 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_excess72_50_6 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 12 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_excess72_51_6 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 12 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_excess72_75_6 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 12 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_excess72_97_6 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 24 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_excess72_100_3 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 12 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_excess72_103_6 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 12 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_excess72_105_6 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 24 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_excess72_108_3 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 6 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_excess72_119_12 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 12 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_excess72_169_6 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 12 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_excess72_267_6 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 12 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_excess72_283_6 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 12 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_excess72_290_6 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 12 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_excess72_291_6 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 6 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_excess72_295_12 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 24 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_excess72_304_3 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 12 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_excess72_307_6 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 6 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_excess72_311_12 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 6 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_excess72_319_12 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 18 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_excess72_322_4 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 18 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_excess72_326_4 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 18 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_excess72_336_4 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 18 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_excess72_338_4 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 18 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_excess72_342_4 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 6 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_excess72_355_12 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 12 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_excess72_358_6 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 6 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_excess72_359_12 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 18 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_excess72_360_4 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 18 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_excess72_364_4 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 6 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_excess72_371_12 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 12 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_excess72_373_6 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 12 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_excess72_374_6 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 18 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_excess72_376_4 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 6 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_excess72_379_12 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 12 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_excess72_404_6 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 4 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_excess72_447_18 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 6 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_excess72_483_12 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 12 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_excess72_529_6 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 24 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_excess72_576_3 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 12 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_excess72_596_6 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 12 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_excess72_597_6 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 4 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_excess72_607_18 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 4 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_excess72_615_18 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 4 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_excess72_631_18 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 4 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_excess72_639_18 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 24 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_excess72_704_3 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 4 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_excess72_719_18 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 4 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_excess72_735_18 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 4 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_excess72_743_18 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 4 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_excess72_759_18 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 24 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_excess72_768_3 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 6 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_excess72_787_12 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 12 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_excess72_788_6 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 12 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_excess72_790_6 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 4 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_excess72_795_18 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 4 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_excess72_799_18 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 4 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_excess72_819_18 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 4 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_excess72_823_18 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 4 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_excess72_831_18 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 12 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_excess72_836_6 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 12 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_excess72_837_6 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 12 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_excess72_848_6 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 12 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_excess72_850_6 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 6 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_excess72_854_12 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 6 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_excess72_915_12 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 12 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_excess72_918_6 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 4 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_excess72_923_18 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 4 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_excess72_927_18 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 4 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_excess72_947_18 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 4 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_excess72_951_18 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 12 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_excess72_978_6 hreal
  rcases List.mem_cons.mp hres with h | hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hq : q = 6 := by have := hreal.prod_eq; omega
    subst hq
    exact dual_excess72_982_12 hreal
  exact absurd hres List.not_mem_nil

end ResidualDispatchOrder72

section ShortCellsBridges

theorem shortCells_toFinset_card_eq_filter_length {T : List Bayonet.Cell}
    (hNodup : T.Nodup) (k : ℕ) :
    (shortCells k T.toFinset).card = (T.filter (fun p => p.1 + p.2 + 1 ≤ k)).length := by
  have hnodup_filt : (T.filter (fun p => p.1 + p.2 + 1 ≤ k)).Nodup := hNodup.filter _
  rw [← List.toFinset_card_of_nodup hnodup_filt]
  congr 1
  ext p
  simp [shortCells]

theorem shortCells_toFinset_card_eq_shortLiteral_length {n : ℕ} {T : List Bayonet.Cell}
    (hCBC : Bayonet.IsCBC n T) {k : ℕ} (hk : k < n) :
    (shortCells k T.toFinset).card = (Bayonet.shortLiteral n T k).length := by
  rw [Bayonet.short_literal_eq n T k hk, List.length_map]
  exact shortCells_toFinset_card_eq_filter_length (isCBC_nodup hCBC) k

end ShortCellsBridges

section Theorem6

/-- **Theorem 6 (i)**: Every `n`-CBC with `1 ≤ n ≤ 71` satisfies `B_T(k) ≤ k` for every cutoff `k`. -/
theorem theorem_6_below_72 {n : ℕ} {T : List Bayonet.Cell}
    (hn_hi : n ≤ 71) (hCBC : Bayonet.IsCBC n T) (k : ℕ) :
    (shortCells k T.toFinset).card ≤ k := by
  have hn_lo : 1 ≤ n := hCBC.1
  rcases cbc_le_72_reduction_or_residual hn_lo (by omega) hCBC with htri | ⟨mask, p, q, T', _, hreal, hcard, hres⟩
  · exact htri k
  · rw [← hcard k]
    exact dual_below72_all hn_hi hreal hres k

/-- **Theorem 6 (i)** (`Bayonet.shortLiteral` form for `k < n`). -/
theorem theorem_6_below_72_shortLiteral {n : ℕ} {T : List Bayonet.Cell}
    (hn_hi : n ≤ 71) (hCBC : Bayonet.IsCBC n T) {k : ℕ} (hk : k < n) :
    (Bayonet.shortLiteral n T k).length ≤ k := by
  rw [← shortCells_toFinset_card_eq_shortLiteral_length hCBC hk]
  exact theorem_6_below_72 hn_hi hCBC k

/-- **Theorem 6 (ii)** (upper bound): Every `72`-CBC satisfies `B_T(k) ≤ k` for all `k ≤ 30`
    and `B_T(31) ≤ 32`. -/
theorem theorem_6_early_72 {T : List Bayonet.Cell} (hCBC : Bayonet.IsCBC 72 T) :
    (∀ k : ℕ, k ≤ 30 → (shortCells k T.toFinset).card ≤ k) ∧
    (shortCells 31 T.toFinset).card ≤ 32 := by
  rcases cbc_le_72_reduction_or_residual (by decide) (by decide) hCBC with
    htri | ⟨mask, p, q, T', _, hreal, hcard, hres⟩
  · refine ⟨fun k _ => htri k, ?_⟩
    have h31 := htri 31
    omega
  · obtain ⟨h30, h31⟩ := dual_early72_all hreal hres
    refine ⟨fun k hk => ?_, ?_⟩
    · rw [← hcard k]; exact h30 k hk
    · rw [← hcard 31]; exact h31

/-- **Theorem 6 (ii)** (sharpness witness): `Witness31.table` is a `72`-CBC attaining
    `B_T(31) = 32`. -/
theorem theorem_6_early_72_witness :
    ∃ T : List Bayonet.Cell, Bayonet.IsCBC 72 T ∧
      (shortCells 31 T.toFinset).card = 32 ∧
      (Bayonet.shortLiteral 72 T 31).length = 32 := by
  refine ⟨Witness31.table, Witness31.complete_bayonet_code, ?_, Witness31.short_literal_count⟩
  rw [shortCells_toFinset_card_eq_shortLiteral_length Witness31.complete_bayonet_code (by decide)]
  exact Witness31.short_literal_count

/-- **Theorem 6 (iii)** (upper bound): Every `72`-CBC satisfies `B_T(k) ≤ k + 2` for every `k`. -/
theorem theorem_6_excess_72 {T : List Bayonet.Cell} (hCBC : Bayonet.IsCBC 72 T) (k : ℕ) :
    (shortCells k T.toFinset).card ≤ k + 2 := by
  rcases cbc_le_72_reduction_or_residual (by decide) (by decide) hCBC with
    htri | ⟨mask, p, q, T', _, hreal, hcard, hres⟩
  · have h := htri k; omega
  · rw [← hcard k]
    exact dual_excess72_all hreal hres k

/-- **Theorem 6 (iii)** (sharpness): Excess `2` is impossible at any cutoff `k ≤ 31`
    (`B_T(k) ≤ k + 1`) and is first attained at `k = 32` by `Order72.table` (`B_T(32) = 34`). -/
theorem theorem_6_excess_72_sharp :
    (∀ T : List Bayonet.Cell, Bayonet.IsCBC 72 T → ∀ k ≤ 31, (shortCells k T.toFinset).card ≤ k + 1) ∧
    (∃ T : List Bayonet.Cell, Bayonet.IsCBC 72 T ∧
      (shortCells 32 T.toFinset).card = 34 ∧
      (Bayonet.shortLiteral 72 T 32).length = 34) := by
  refine ⟨fun T hCBC k hk => ?_, ?_⟩
  · obtain ⟨h30, h31⟩ := theorem_6_early_72 hCBC
    by_cases hk31 : k = 31
    · subst hk31; omega
    · have := h30 k (by omega); omega
  · refine ⟨Order72.table, Order72.complete_bayonet_code, ?_, Order72.short_literal_count⟩
    rw [shortCells_toFinset_card_eq_shortLiteral_length Order72.complete_bayonet_code (by decide)]
    exact Order72.short_literal_count

/-- **Theorem 6** (bundled statement matching Theorem 6 of `shor_and_strong_triangle.tex`):
    (i) Every `n`-CBC with `n ≤ 71` satisfies `B_T(k) ≤ k`.
    (ii) At order `n = 72`, the first possible violating cutoff is `31`, where the maximum count is `32`.
    (iii) At order `n = 72`, the maximum of `B_T(k) - k` is `2`, first attained at `k = 32`.
    (iv) At order `72 * d` (`d ≥ 1`), there is a CBC with at least `34 * d` words through length `32 * d`. -/
theorem theorem_6_triangle :
    (∀ n ≤ 71, ∀ T : List Bayonet.Cell, Bayonet.IsCBC n T → ∀ k : ℕ, (shortCells k T.toFinset).card ≤ k) ∧
    ((∀ T : List Bayonet.Cell, Bayonet.IsCBC 72 T →
        (∀ k ≤ 30, (shortCells k T.toFinset).card ≤ k) ∧ (shortCells 31 T.toFinset).card ≤ 32) ∧
      (∃ T : List Bayonet.Cell, Bayonet.IsCBC 72 T ∧ (shortCells 31 T.toFinset).card = 32)) ∧
    ((∀ T : List Bayonet.Cell, Bayonet.IsCBC 72 T →
        (∀ k : ℕ, (shortCells k T.toFinset).card ≤ k + 2) ∧
        (∀ k ≤ 31, (shortCells k T.toFinset).card ≤ k + 1)) ∧
      (∃ T : List Bayonet.Cell, Bayonet.IsCBC 72 T ∧ (shortCells 32 T.toFinset).card = 34)) ∧
    (∀ d : ℕ, 1 ≤ d → ∃ T : List Bayonet.Cell, Bayonet.IsCBC (72 * d) T ∧
      34 * d ≤ (shortCells (32 * d) T.toFinset).card ∧
      34 * d ≤ (Bayonet.shortLiteral (72 * d) T (32 * d)).length) := by
  refine ⟨fun n hn T hCBC k => theorem_6_below_72 hn hCBC k, ?_, ?_, ?_⟩
  · obtain ⟨T31, hCBC31, hcard31, _⟩ := theorem_6_early_72_witness
    exact ⟨fun T hCBC => theorem_6_early_72 hCBC, ⟨T31, hCBC31, hcard31⟩⟩
  · obtain ⟨h31, ⟨T32, hCBC32, hcard32, _⟩⟩ := theorem_6_excess_72_sharp
    exact ⟨fun T hCBC => ⟨fun k => theorem_6_excess_72 hCBC k, h31 T hCBC⟩, ⟨T32, hCBC32, hcard32⟩⟩
  · intro d hd
    obtain ⟨T, hCBC, hlen⟩ := theorem_6_scaling d hd
    refine ⟨T, hCBC, ?_, hlen⟩
    have hlt : 32 * d < 72 * d := by omega
    rw [shortCells_toFinset_card_eq_shortLiteral_length hCBC hlt]
    exact hlen

open Classical in
/-- **Finite-maximal-code consequence of Theorem 6 (Section 4.2)**:
    Any finite maximal code `C` over a finite alphabet `A` with distinct letters `a ≠ b`
    that violates the ordinary bayonet triangle bound (`k < |{a^i b a^j ∈ C | i + j + 1 ≤ k}|`)
    has pure `a`-order `n ≥ 72`. -/
theorem theorem_6_finite_maximal_order_ge_72
    {A : Type*} [Fintype A] [DecidableEq A] {C : Set (List A)}
    (hCfin : C.Finite) (hCmax : BoundedCodeFactors.IsMaximalCode C)
    {a b : A} (hab : a ≠ b) {n : ℕ} (hn_mem : List.replicate n a ∈ C)
    {k : ℕ}
    (hviol : k < (hCfin.toFinset.filter
      (fun w => ∃ i j : ℕ, w = bayonetWord a b i j ∧ i + j + 1 ≤ k)).card) :
    72 ≤ n := by
  obtain ⟨n₀, hn₀_pos, _, hn₀_uniq, T, hCBC, hmap, huniq⟩ := lemma_1_necessary hCmax hCfin hab
  have hn_pos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0
    exact hCmax.isCode.ne_nil hn_mem rfl
  have hneq : n = n₀ := hn₀_uniq n hn_pos hn_mem
  subst hneq
  by_contra hlt
  have hle71 : n ≤ 71 := by omega
  let W := hCfin.toFinset.filter (fun w => ∃ i j : ℕ, w = bayonetWord a b i j ∧ i + j + 1 ≤ k)
  let φ : List A → Bayonet.Cell := fun w =>
    if h : ∃ i j : ℕ, w = bayonetWord a b i j then
      let i := Classical.choose h
      let j := Classical.choose (Classical.choose_spec h)
      (i % n, j % n)
    else (0, 0)
  have hφ_eq : ∀ i₀ j₀ : ℕ, φ (bayonetWord a b i₀ j₀) = (i₀ % n, j₀ % n) := by
    intro i₀ j₀
    have hex : ∃ i j : ℕ, bayonetWord a b i₀ j₀ = bayonetWord a b i j := ⟨i₀, j₀, rfl⟩
    dsimp only [φ]
    rw [dite_eq_left hex]
    have hspec := Classical.choose_spec (Classical.choose_spec hex)
    have heq : (i₀, j₀) = (Classical.choose hex, Classical.choose (Classical.choose_spec hex)) :=
      bayonetWord_injective hab hspec
    exact Prod.ext
      (congrArg (· % n) (Prod.ext_iff.mp heq).1.symm)
      (congrArg (· % n) (Prod.ext_iff.mp heq).2.symm)
  have hcard : W.card ≤ (shortCells k T.toFinset).card := by
    refine Finset.card_le_card_of_injOn φ ?_ ?_
    · intro w hw
      dsimp only [W] at hw
      rw [Finset.mem_coe, Finset.mem_filter, Set.Finite.mem_toFinset] at hw
      obtain ⟨hwC, i₀, j₀, rfl, hlen⟩ := hw
      have hmemT : (i₀ % n, j₀ % n) ∈ T := hmap i₀ j₀ hwC
      have hle : i₀ % n + j₀ % n + 1 ≤ k := by
        have h1 : i₀ % n ≤ i₀ := Nat.mod_le i₀ n
        have h2 : j₀ % n ≤ j₀ := Nat.mod_le j₀ n
        omega
      rw [hφ_eq]
      simp only [shortCells, Finset.mem_coe, Finset.mem_filter, List.mem_toFinset]
      exact ⟨hmemT, hle⟩
    · intro w₁ hw₁ w₂ hw₂ hφ
      dsimp only [W] at hw₁ hw₂
      rw [Finset.mem_coe, Finset.mem_filter, Set.Finite.mem_toFinset] at hw₁ hw₂
      obtain ⟨hw₁C, i₁, j₁, rfl, _⟩ := hw₁
      obtain ⟨hw₂C, i₂, j₂, rfl, _⟩ := hw₂
      rw [hφ_eq, hφ_eq] at hφ
      have hp : (i₁ % n, j₁ % n) ∈ T := hmap i₁ j₁ hw₁C
      have hij : (i₁, j₁) = (i₂, j₂) := by
        have hu := huniq (i₁ % n, j₁ % n) hp
        exact hu.unique ⟨hw₁C, rfl, rfl⟩
          ⟨hw₂C, (Prod.ext_iff.mp hφ).1.symm, (Prod.ext_iff.mp hφ).2.symm⟩
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hij
      rfl
  have hbound : (shortCells k T.toFinset).card ≤ k := theorem_6_below_72 hle71 hCBC k
  have hviol' : k < W.card := hviol
  omega

end Theorem6

end ShorAndStrongTriangle
