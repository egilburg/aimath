module

public import ShorAndStrongTriangle.OrderGraphsCerts.Types

/-!
# Order 1..35 Classification Certificates
-/

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0


@[expose] public section

namespace ShorAndStrongTriangle

def residuals_n1 : List (Nat × Nat) := []

noncomputable def entries_n1 : OrderEntries := []

private theorem cert_n1_ok :
    checkOrderCerts 1 entries_n1 residuals_n1 = true := by
  decide +kernel

theorem order_1_classified {mask p q : Nat} {T : Finset (Nat × Nat)}
    (hle : mask ≤ complementMask 1 mask) (hp : 0 < p) (hq : 0 < q)
    (hreal : RealizesDivisorGraph 1 mask p q T)
    (hprune : PruningHyp 1 mask p q ∨ PruningHyp 1 (complementMask 1 mask) q p) :
    (∀ k, (shortCells k T).card ≤ k) ∨ (mask, p) ∈ residuals_n1 :=
  checkOrderCerts_sound cert_n1_ok hle hp hq hreal hprune

def residuals_n2 : List (Nat × Nat) := []

noncomputable def entries_n2 : OrderEntries := []

private theorem cert_n2_ok :
    checkOrderCerts 2 entries_n2 residuals_n2 = true := by
  decide +kernel

theorem order_2_classified {mask p q : Nat} {T : Finset (Nat × Nat)}
    (hle : mask ≤ complementMask 2 mask) (hp : 0 < p) (hq : 0 < q)
    (hreal : RealizesDivisorGraph 2 mask p q T)
    (hprune : PruningHyp 2 mask p q ∨ PruningHyp 2 (complementMask 2 mask) q p) :
    (∀ k, (shortCells k T).card ≤ k) ∨ (mask, p) ∈ residuals_n2 :=
  checkOrderCerts_sound cert_n2_ok hle hp hq hreal hprune

def residuals_n3 : List (Nat × Nat) := []

noncomputable def entries_n3 : OrderEntries := []

private theorem cert_n3_ok :
    checkOrderCerts 3 entries_n3 residuals_n3 = true := by
  decide +kernel

theorem order_3_classified {mask p q : Nat} {T : Finset (Nat × Nat)}
    (hle : mask ≤ complementMask 3 mask) (hp : 0 < p) (hq : 0 < q)
    (hreal : RealizesDivisorGraph 3 mask p q T)
    (hprune : PruningHyp 3 mask p q ∨ PruningHyp 3 (complementMask 3 mask) q p) :
    (∀ k, (shortCells k T).card ≤ k) ∨ (mask, p) ∈ residuals_n3 :=
  checkOrderCerts_sound cert_n3_ok hle hp hq hreal hprune

def residuals_n4 : List (Nat × Nat) := []

noncomputable def entries_n4 : OrderEntries := [
  (0, none, [(2, .pruned (.noClique (.colorBound [])) (.noAdmissibleLead (.colorBound [])))]),
  (1, none, [(2, .ordinaryDirect [0, 1] [0, 2])])
]

private theorem cert_n4_ok :
    checkOrderCerts 4 entries_n4 residuals_n4 = true := by
  decide +kernel

theorem order_4_classified {mask p q : Nat} {T : Finset (Nat × Nat)}
    (hle : mask ≤ complementMask 4 mask) (hp : 0 < p) (hq : 0 < q)
    (hreal : RealizesDivisorGraph 4 mask p q T)
    (hprune : PruningHyp 4 mask p q ∨ PruningHyp 4 (complementMask 4 mask) q p) :
    (∀ k, (shortCells k T).card ≤ k) ∨ (mask, p) ∈ residuals_n4 :=
  checkOrderCerts_sound cert_n4_ok hle hp hq hreal hprune

def residuals_n5 : List (Nat × Nat) := []

noncomputable def entries_n5 : OrderEntries := []

private theorem cert_n5_ok :
    checkOrderCerts 5 entries_n5 residuals_n5 = true := by
  decide +kernel

theorem order_5_classified {mask p q : Nat} {T : Finset (Nat × Nat)}
    (hle : mask ≤ complementMask 5 mask) (hp : 0 < p) (hq : 0 < q)
    (hreal : RealizesDivisorGraph 5 mask p q T)
    (hprune : PruningHyp 5 mask p q ∨ PruningHyp 5 (complementMask 5 mask) q p) :
    (∀ k, (shortCells k T).card ≤ k) ∨ (mask, p) ∈ residuals_n5 :=
  checkOrderCerts_sound cert_n5_ok hle hp hq hreal hprune

def residuals_n6 : List (Nat × Nat) := []

noncomputable def entries_n6 : OrderEntries := [
  (0, none, [(2, .pruned (.noClique (.colorBound [])) (.multPruned)), (3, .pruned (.noCliquePrev) (.multPruned))]),
  (1, none, [(2, .ordinaryDirect [0, 1] [0, 2, 4]), (3, .pruned (.multPruned) (.multPruned))]),
  (2, none, [(2, .pruned (.multPruned) (.multPruned)), (3, .ordinaryDirect [0, 2, 4] [0, 1])]),
  (3, none, [(2, .pruned (.multPruned) (.multPruned)), (3, .ordinaryDirect [0, 1, 2] [0, 3])])
]

private theorem cert_n6_ok :
    checkOrderCerts 6 entries_n6 residuals_n6 = true := by
  decide +kernel

theorem order_6_classified {mask p q : Nat} {T : Finset (Nat × Nat)}
    (hle : mask ≤ complementMask 6 mask) (hp : 0 < p) (hq : 0 < q)
    (hreal : RealizesDivisorGraph 6 mask p q T)
    (hprune : PruningHyp 6 mask p q ∨ PruningHyp 6 (complementMask 6 mask) q p) :
    (∀ k, (shortCells k T).card ≤ k) ∨ (mask, p) ∈ residuals_n6 :=
  checkOrderCerts_sound cert_n6_ok hle hp hq hreal hprune

def residuals_n7 : List (Nat × Nat) := []

noncomputable def entries_n7 : OrderEntries := []

private theorem cert_n7_ok :
    checkOrderCerts 7 entries_n7 residuals_n7 = true := by
  decide +kernel

theorem order_7_classified {mask p q : Nat} {T : Finset (Nat × Nat)}
    (hle : mask ≤ complementMask 7 mask) (hp : 0 < p) (hq : 0 < q)
    (hreal : RealizesDivisorGraph 7 mask p q T)
    (hprune : PruningHyp 7 mask p q ∨ PruningHyp 7 (complementMask 7 mask) q p) :
    (∀ k, (shortCells k T).card ≤ k) ∨ (mask, p) ∈ residuals_n7 :=
  checkOrderCerts_sound cert_n7_ok hle hp hq hreal hprune

def residuals_n8 : List (Nat × Nat) := []

noncomputable def entries_n8 : OrderEntries := [
  (0, none, [(2, .pruned (.noClique (.colorBound [])) (.noAdmissibleLead (.colorBound []))), (4, .pruned (.noCliquePrev) (.noAdmissibleLead (.colorBound [])))]),
  (1, none, [(2, .ordinaryDirect [0, 1] [0, 2, 4, 6]), (4, .pruned (.noClique (.colorBound [170])) (.noAdmissibleLead (.colorBound [170])))]),
  (2, none, [(2, .ordinaryDirect [0, 2] [0, 1, 4, 5]), (4, .pruned (.noClique (.colorBound [68])) (.noAdmissibleLead (.colorBound [68])))]),
  (3, none, [(2, .pruned (.noAdmissibleLead (.colorBound [16])) (.noClique (.colorBound [16]))), (4, .ordinaryDirect [0, 1, 2, 3] [0, 4])])
]

private theorem cert_n8_ok :
    checkOrderCerts 8 entries_n8 residuals_n8 = true := by
  decide +kernel

theorem order_8_classified {mask p q : Nat} {T : Finset (Nat × Nat)}
    (hle : mask ≤ complementMask 8 mask) (hp : 0 < p) (hq : 0 < q)
    (hreal : RealizesDivisorGraph 8 mask p q T)
    (hprune : PruningHyp 8 mask p q ∨ PruningHyp 8 (complementMask 8 mask) q p) :
    (∀ k, (shortCells k T).card ≤ k) ∨ (mask, p) ∈ residuals_n8 :=
  checkOrderCerts_sound cert_n8_ok hle hp hq hreal hprune

def residuals_n9 : List (Nat × Nat) := []

noncomputable def entries_n9 : OrderEntries := [
  (0, none, [(3, .pruned (.noClique (.colorBound [])) (.noAdmissibleLead (.colorBound [])))]),
  (1, none, [(3, .ordinaryDirect [0, 1, 2] [0, 3, 6])])
]

private theorem cert_n9_ok :
    checkOrderCerts 9 entries_n9 residuals_n9 = true := by
  decide +kernel

theorem order_9_classified {mask p q : Nat} {T : Finset (Nat × Nat)}
    (hle : mask ≤ complementMask 9 mask) (hp : 0 < p) (hq : 0 < q)
    (hreal : RealizesDivisorGraph 9 mask p q T)
    (hprune : PruningHyp 9 mask p q ∨ PruningHyp 9 (complementMask 9 mask) q p) :
    (∀ k, (shortCells k T).card ≤ k) ∨ (mask, p) ∈ residuals_n9 :=
  checkOrderCerts_sound cert_n9_ok hle hp hq hreal hprune

def residuals_n10 : List (Nat × Nat) := []

noncomputable def entries_n10 : OrderEntries := [
  (0, none, [(2, .pruned (.noClique (.colorBound [])) (.multPruned)), (5, .pruned (.noCliquePrev) (.multPruned))]),
  (1, none, [(2, .ordinaryDirect [0, 1] [0, 2, 4, 6, 8]), (5, .pruned (.multPruned) (.multPruned))]),
  (2, none, [(2, .pruned (.multPruned) (.multPruned)), (5, .ordinaryDirect [0, 2, 4, 6, 8] [0, 1])]),
  (3, none, [(2, .pruned (.multPruned) (.multPruned)), (5, .ordinaryDirect [0, 1, 2, 3, 4] [0, 5])])
]

private theorem cert_n10_ok :
    checkOrderCerts 10 entries_n10 residuals_n10 = true := by
  decide +kernel

theorem order_10_classified {mask p q : Nat} {T : Finset (Nat × Nat)}
    (hle : mask ≤ complementMask 10 mask) (hp : 0 < p) (hq : 0 < q)
    (hreal : RealizesDivisorGraph 10 mask p q T)
    (hprune : PruningHyp 10 mask p q ∨ PruningHyp 10 (complementMask 10 mask) q p) :
    (∀ k, (shortCells k T).card ≤ k) ∨ (mask, p) ∈ residuals_n10 :=
  checkOrderCerts_sound cert_n10_ok hle hp hq hreal hprune

def residuals_n11 : List (Nat × Nat) := []

noncomputable def entries_n11 : OrderEntries := []

private theorem cert_n11_ok :
    checkOrderCerts 11 entries_n11 residuals_n11 = true := by
  decide +kernel

theorem order_11_classified {mask p q : Nat} {T : Finset (Nat × Nat)}
    (hle : mask ≤ complementMask 11 mask) (hp : 0 < p) (hq : 0 < q)
    (hreal : RealizesDivisorGraph 11 mask p q T)
    (hprune : PruningHyp 11 mask p q ∨ PruningHyp 11 (complementMask 11 mask) q p) :
    (∀ k, (shortCells k T).card ≤ k) ∨ (mask, p) ∈ residuals_n11 :=
  checkOrderCerts_sound cert_n11_ok hle hp hq hreal hprune

def residuals_n12 : List (Nat × Nat) := []

noncomputable def entries_n12 : OrderEntries := [
  (0, none, [(2, .pruned (.noClique (.colorBound [])) (.noAdmissibleLead (.colorBound []))), (3, .pruned (.noCliquePrev) (.multPruned)), (4, .pruned (.noCliquePrev) (.multPruned)), (6, .pruned (.noCliquePrev) (.multPruned))]),
  (1, none, [(2, .ordinaryDirect [0, 1] [0, 2, 4, 6, 8, 10]), (3, .pruned (.multPruned) (.multPruned)), (4, .pruned (.multPruned) (.multPruned)), (6, .pruned (.noClique (.colorBound [2210])) (.multPruned))]),
  (2, none, [(2, .ordinaryDirect [0, 2] [0, 1, 4, 5, 8, 9]), (3, .pruned (.multPruned) (.multPruned)), (4, .pruned (.multPruned) (.multPruned)), (6, .pruned (.noClique (.colorBound [1028])) (.multPruned))]),
  (3, none, [(2, .pruned (.multPruned) (.noClique (.colorBound [24, 320, 512]))), (3, .ordinaryDirect [0, 1, 2] [0, 3, 6, 9]), (4, .pruned (.multPruned) (.multPruned)), (6, .pruned (.noClique (.colorBound [34, 1028, 2176])) (.multPruned))]),
  (4, none, [(2, .ordinaryDirect [0, 3] [0, 1, 2, 6, 7, 8]), (3, .pruned (.multPruned) (.multPruned)), (4, .pruned (.noClique (.colorBound [520])) (.multPruned)), (6, .pruned (.noCliquePrev) (.multPruned))]),
  (5, none, [(2, .ordinaryDirect [0, 1] [0, 2, 4, 6, 8, 10]), (3, .pruned (.multPruned) (.multPruned)), (4, .pruned (.noClique (.colorBound [2730])) (.multPruned)), (6, .pruned (.noCliquePrev) (.multPruned))]),
  (6, none, [(2, .pruned (.multPruned) (.noClique (.colorBound [18, 160, 320, 2048]))), (3, .pruned (.multPruned) (.multPruned)), (4, .pruned (.multPruned) (.multPruned)), (6, .pruned (.noClique (.colorBound [1548])) (.multPruned))]),
  (7, none, [(2, .pruned (.multPruned) (.noClique (.colorBound [80, 256]))), (3, .pruned (.multPruned) (.multPruned)), (4, .ordinaryDirect [0, 1, 2, 3] [0, 4, 8]), (6, .pruned (.noClique (.colorBound [546, 1028, 2184])) (.multPruned))]),
  (8, none, [(2, .pruned (.multPruned) (.noClique (.colorBound [546, 1092, 2184]))), (3, .ordinaryDirect [0, 4, 8] [0, 1, 2, 3]), (4, .pruned (.multPruned) (.multPruned)), (6, .pruned (.noClique (.colorBound [16, 256])) (.noAdmissibleLead (.colorBound [16, 256])))]),
  (9, none, [(2, .pruned (.multPruned) (.noClique (.colorBound [1036, 64, 512]))), (3, .pruned (.multPruned) (.noPairClique 2 (.colorBound []))), (4, .pruned (.multPruned) (.multPruned)), (6, .pruned (.noClique (.colorBound [146, 2336])) (.noAdmissibleLead (.colorBound [146, 2336])))]),
  (10, none, [(2, .pruned (.multPruned) (.noClique (.colorBound [42, 64, 2688]))), (3, .ordinaryDirect [0, 2, 4] [0, 1, 6, 7]), (4, .pruned (.multPruned) (.multPruned)), (6, .pruned (.noClique (.colorBound [260, 1040])) (.noAdmissibleLead (.colorBound [260, 1040])))]),
  (11, none, [(2, .pruned (.multPruned) (.noClique (.colorBound [8, 64, 512]))), (3, .ordinaryDirect [0, 1, 2] [0, 3, 6, 9]), (4, .pruned (.multPruned) (.multPruned)), (6, .pruned (.noClique (.colorBound [1170, 2340])) (.noAdmissibleLead (.colorBound [1170, 2340])))]),
  (12, none, [(2, .pruned (.multPruned) (.noClique (.colorBound [34, 1092, 2176]))), (3, .pruned (.multPruned) (.multPruned)), (4, .pruned (.multPruned) (.multPruned)), (6, .pruned (.noClique (.colorBound [536, 256])) (.multPruned))]),
  (13, (some (4, .colorBound [1092])), [(2, .pruned (.multPruned) (.noCliqueComp)), (3, .pruned (.multPruned) (.noCliqueComp)), (4, .pruned (.multPruned) (.multPruned)), (6, .ordinaryDirect [0, 1, 4, 5, 8, 9] [0, 2])]),
  (14, none, [(2, .pruned (.multPruned) (.noClique (.colorBound [34, 64, 2176]))), (3, .ordinaryDirect [0, 2, 4] [0, 1, 6, 7]), (4, .pruned (.multPruned) (.multPruned)), (6, .pruned (.noClique (.colorBound [780, 1040])) (.multPruned))]),
  (15, (some (4, .colorBound [64])), [(2, .pruned (.multPruned) (.noCliqueComp)), (3, .pruned (.multPruned) (.noCliqueComp)), (4, .pruned (.multPruned) (.multPruned)), (6, .ordinaryDirect [0, 1, 2, 3, 4, 5] [0, 6])])
]

private theorem cert_n12_ok :
    checkOrderCerts 12 entries_n12 residuals_n12 = true := by
  decide +kernel

theorem order_12_classified {mask p q : Nat} {T : Finset (Nat × Nat)}
    (hle : mask ≤ complementMask 12 mask) (hp : 0 < p) (hq : 0 < q)
    (hreal : RealizesDivisorGraph 12 mask p q T)
    (hprune : PruningHyp 12 mask p q ∨ PruningHyp 12 (complementMask 12 mask) q p) :
    (∀ k, (shortCells k T).card ≤ k) ∨ (mask, p) ∈ residuals_n12 :=
  checkOrderCerts_sound cert_n12_ok hle hp hq hreal hprune

def residuals_n13 : List (Nat × Nat) := []

noncomputable def entries_n13 : OrderEntries := []

private theorem cert_n13_ok :
    checkOrderCerts 13 entries_n13 residuals_n13 = true := by
  decide +kernel

theorem order_13_classified {mask p q : Nat} {T : Finset (Nat × Nat)}
    (hle : mask ≤ complementMask 13 mask) (hp : 0 < p) (hq : 0 < q)
    (hreal : RealizesDivisorGraph 13 mask p q T)
    (hprune : PruningHyp 13 mask p q ∨ PruningHyp 13 (complementMask 13 mask) q p) :
    (∀ k, (shortCells k T).card ≤ k) ∨ (mask, p) ∈ residuals_n13 :=
  checkOrderCerts_sound cert_n13_ok hle hp hq hreal hprune

def residuals_n14 : List (Nat × Nat) := []

noncomputable def entries_n14 : OrderEntries := [
  (0, none, [(2, .pruned (.noClique (.colorBound [])) (.multPruned)), (7, .pruned (.noCliquePrev) (.multPruned))]),
  (1, none, [(2, .ordinaryDirect [0, 1] [0, 2, 4, 6, 8, 10, 12]), (7, .pruned (.multPruned) (.multPruned))]),
  (2, none, [(2, .pruned (.multPruned) (.multPruned)), (7, .ordinaryDirect [0, 2, 4, 6, 8, 10, 12] [0, 1])]),
  (3, none, [(2, .pruned (.multPruned) (.multPruned)), (7, .ordinaryDirect [0, 1, 2, 3, 4, 5, 6] [0, 7])])
]

private theorem cert_n14_ok :
    checkOrderCerts 14 entries_n14 residuals_n14 = true := by
  decide +kernel

theorem order_14_classified {mask p q : Nat} {T : Finset (Nat × Nat)}
    (hle : mask ≤ complementMask 14 mask) (hp : 0 < p) (hq : 0 < q)
    (hreal : RealizesDivisorGraph 14 mask p q T)
    (hprune : PruningHyp 14 mask p q ∨ PruningHyp 14 (complementMask 14 mask) q p) :
    (∀ k, (shortCells k T).card ≤ k) ∨ (mask, p) ∈ residuals_n14 :=
  checkOrderCerts_sound cert_n14_ok hle hp hq hreal hprune

def residuals_n15 : List (Nat × Nat) := []

noncomputable def entries_n15 : OrderEntries := [
  (0, none, [(3, .pruned (.noClique (.colorBound [])) (.multPruned)), (5, .pruned (.noCliquePrev) (.multPruned))]),
  (1, none, [(3, .ordinaryDirect [0, 1, 2] [0, 3, 6, 9, 12]), (5, .pruned (.multPruned) (.multPruned))]),
  (2, none, [(3, .pruned (.multPruned) (.multPruned)), (5, .ordinaryDirect [0, 3, 6, 9, 12] [0, 1, 2])]),
  (3, none, [(3, .pruned (.multPruned) (.multPruned)), (5, .ordinaryDirect [0, 1, 2, 3, 4] [0, 5, 10])])
]

private theorem cert_n15_ok :
    checkOrderCerts 15 entries_n15 residuals_n15 = true := by
  decide +kernel

theorem order_15_classified {mask p q : Nat} {T : Finset (Nat × Nat)}
    (hle : mask ≤ complementMask 15 mask) (hp : 0 < p) (hq : 0 < q)
    (hreal : RealizesDivisorGraph 15 mask p q T)
    (hprune : PruningHyp 15 mask p q ∨ PruningHyp 15 (complementMask 15 mask) q p) :
    (∀ k, (shortCells k T).card ≤ k) ∨ (mask, p) ∈ residuals_n15 :=
  checkOrderCerts_sound cert_n15_ok hle hp hq hreal hprune

def residuals_n16 : List (Nat × Nat) := []

noncomputable def entries_n16 : OrderEntries := [
  (0, none, [(2, .pruned (.noClique (.colorBound [])) (.noAdmissibleLead (.colorBound []))), (4, .pruned (.noCliquePrev) (.noAdmissibleLead (.colorBound []))), (8, .pruned (.noCliquePrev) (.noAdmissibleLead (.colorBound [])))]),
  (1, none, [(2, .ordinaryDirect [0, 1] [0, 2, 4, 6, 8, 10, 12, 14]), (4, .pruned (.noClique (.colorBound [43690])) (.noAdmissibleLead (.colorBound [43690]))), (8, .pruned (.noCliquePrev) (.noAdmissibleLead (.colorBound [43690])))]),
  (2, none, [(2, .ordinaryDirect [0, 2] [0, 1, 4, 5, 8, 9, 12, 13]), (4, .pruned (.noClique (.colorBound [17476])) (.noAdmissibleLead (.colorBound [17476]))), (8, .pruned (.noCliquePrev) (.noAdmissibleLead (.colorBound [17476])))]),
  (3, none, [(2, .pruned (.noAdmissibleLead (.colorBound [16, 256, 4096])) (.noClique (.colorBound [16, 256, 4096]))), (4, .ordinaryDirect [0, 1, 2, 3] [0, 4, 8, 12]), (8, .pruned (.noClique (.colorBound [8738, 17476, 34952])) (.noAdmissibleLead (.colorBound [8738, 17476, 34952])))]),
  (4, none, [(2, .ordinaryDirect [0, 4] [0, 1, 2, 3, 8, 9, 10, 11]), (4, .pruned (.noClique (.colorBound [4112])) (.noAdmissibleLead (.colorBound [4112]))), (8, .pruned (.noCliquePrev) (.noAdmissibleLead (.colorBound [4112])))]),
  (5, none, [(2, .pruned (.noAdmissibleLead (.colorBound [68, 256, 17408])) (.noClique (.colorBound [68, 256, 17408]))), (4, .ordinaryDirect [0, 1, 4, 5] [0, 2, 8, 10]), (8, .pruned (.noClique (.colorBound [2570, 4112, 41120])) (.noAdmissibleLead (.colorBound [2570, 4112, 41120])))]),
  (6, none, [(2, .pruned (.noAdmissibleLead (.colorBound [170, 256, 43520])) (.noClique (.colorBound [170, 256, 43520]))), (4, .ordinaryDirect [0, 2, 4, 6] [0, 1, 8, 9]), (8, .pruned (.noClique (.colorBound [1028, 4112, 16448])) (.noAdmissibleLead (.colorBound [1028, 4112, 16448])))]),
  (7, (some (4, .colorBound [256])), [(2, .pruned (.noAdmissibleLead (.colorBound [256])) (.noCliqueComp)), (4, .pruned (.noAdmissibleLead (.colorBound [256])) (.noCliqueComp)), (8, .ordinaryDirect [0, 1, 2, 3, 4, 5, 6, 7] [0, 8])])
]

private theorem cert_n16_ok :
    checkOrderCerts 16 entries_n16 residuals_n16 = true := by
  decide +kernel

theorem order_16_classified {mask p q : Nat} {T : Finset (Nat × Nat)}
    (hle : mask ≤ complementMask 16 mask) (hp : 0 < p) (hq : 0 < q)
    (hreal : RealizesDivisorGraph 16 mask p q T)
    (hprune : PruningHyp 16 mask p q ∨ PruningHyp 16 (complementMask 16 mask) q p) :
    (∀ k, (shortCells k T).card ≤ k) ∨ (mask, p) ∈ residuals_n16 :=
  checkOrderCerts_sound cert_n16_ok hle hp hq hreal hprune

def residuals_n17 : List (Nat × Nat) := []

noncomputable def entries_n17 : OrderEntries := []

private theorem cert_n17_ok :
    checkOrderCerts 17 entries_n17 residuals_n17 = true := by
  decide +kernel

theorem order_17_classified {mask p q : Nat} {T : Finset (Nat × Nat)}
    (hle : mask ≤ complementMask 17 mask) (hp : 0 < p) (hq : 0 < q)
    (hreal : RealizesDivisorGraph 17 mask p q T)
    (hprune : PruningHyp 17 mask p q ∨ PruningHyp 17 (complementMask 17 mask) q p) :
    (∀ k, (shortCells k T).card ≤ k) ∨ (mask, p) ∈ residuals_n17 :=
  checkOrderCerts_sound cert_n17_ok hle hp hq hreal hprune

def residuals_n18 : List (Nat × Nat) := []

noncomputable def entries_n18 : OrderEntries := [
  (0, none, [(2, .pruned (.noClique (.colorBound [])) (.multPruned)), (3, .pruned (.noCliquePrev) (.noAdmissibleLead (.colorBound []))), (6, .pruned (.noCliquePrev) (.multPruned)), (9, .pruned (.noCliquePrev) (.multPruned))]),
  (1, none, [(2, .ordinaryDirect [0, 1] [0, 2, 4, 6, 8, 10, 12, 14, 16]), (3, .pruned (.multPruned) (.noAdmissibleLead (.colorBound []))), (6, .pruned (.noClique (.colorBound [141474])) (.multPruned)), (9, .pruned (.multPruned) (.multPruned))]),
  (2, none, [(2, .pruned (.multPruned) (.multPruned)), (3, .ordinaryDirect [0, 2, 4] [0, 1, 6, 7, 12, 13]), (6, .pruned (.noClique (.colorBound [16644, 66576])) (.multPruned)), (9, .pruned (.noCliquePrev) (.multPruned))]),
  (3, none, [(2, .pruned (.multPruned) (.multPruned)), (3, .ordinaryDirect [0, 1, 2] [0, 3, 6, 9, 12, 15]), (6, .pruned (.noClique (.colorBound [74898, 149796])) (.multPruned)), (9, .pruned (.noCliquePrev) (.multPruned))]),
  (4, none, [(2, .ordinaryDirect [0, 3] [0, 1, 2, 6, 7, 8, 12, 13, 14]), (3, .pruned (.multPruned) (.noAdmissibleLead (.colorBound []))), (6, .pruned (.noClique (.colorBound [32776])) (.multPruned)), (9, .pruned (.multPruned) (.multPruned))]),
  (5, none, [(2, .ordinaryDirect [0, 1] [0, 2, 4, 6, 8, 10, 12, 14, 16]), (3, .pruned (.multPruned) (.noPairClique 9 (.colorBound []))), (6, .pruned (.noClique (.colorBound [174250])) (.multPruned)), (9, .pruned (.multPruned) (.multPruned))]),
  (6, none, [(2, .pruned (.multPruned) (.multPruned)), (3, .ordinaryDirect [0, 2, 4] [0, 1, 6, 7, 12, 13]), (6, .pruned (.noClique (.colorBound [49420, 66576])) (.multPruned)), (9, .pruned (.multPruned) (.multPruned))]),
  (7, none, [(2, .pruned (.multPruned) (.multPruned)), (3, .pruned (.multPruned) (.noClique (.colorBound [576, 4096]))), (6, .ordinaryDirect [0, 1, 2, 3, 4, 5] [0, 6, 12]), (9, .pruned (.multPruned) (.multPruned))]),
  (8, none, [(2, .pruned (.multPruned) (.multPruned)), (3, .ordinaryDirect [0, 6, 12] [0, 1, 2, 3, 4, 5]), (6, .pruned (.noClique (.colorBound [64, 4096])) (.multPruned)), (9, .pruned (.noCliquePrev) (.multPruned))]),
  (9, none, [(2, .pruned (.multPruned) (.multPruned)), (3, .pruned (.multPruned) (.noClique (.colorBound [49932, 66576]))), (6, .ordinaryDirect [0, 1, 6, 7, 12, 13] [0, 2, 4]), (9, .pruned (.multPruned) (.multPruned))]),
  (10, none, [(2, .pruned (.multPruned) (.multPruned)), (3, .pruned (.noAdmissibleLead (.colorBound [174762])) (.noClique (.colorBound [174762]))), (6, .pruned (.noAdmissibleLead (.colorBound [])) (.multPruned)), (9, .ordinaryDirect [0, 2, 4, 6, 8, 10, 12, 14, 16] [0, 1])]),
  (11, none, [(2, .pruned (.multPruned) (.multPruned)), (3, .pruned (.noAdmissibleLead (.colorBound [33288])) (.noClique (.colorBound [33288]))), (6, .pruned (.noAdmissibleLead (.colorBound [])) (.multPruned)), (9, .ordinaryDirect [0, 1, 2, 6, 7, 8, 12, 13, 14] [0, 3])]),
  (12, none, [(2, .pruned (.multPruned) (.multPruned)), (3, .ordinaryDirect [0, 3, 6] [0, 1, 2, 9, 10, 11]), (6, .pruned (.noClique (.colorBound [4104, 32832])) (.multPruned)), (9, .pruned (.noCliquePrev) (.multPruned))]),
  (13, none, [(2, .pruned (.multPruned) (.multPruned)), (3, .pruned (.multPruned) (.noClique (.colorBound [17156, 66576]))), (6, .ordinaryDirect [0, 1, 6, 7, 12, 13] [0, 2, 4]), (9, .pruned (.multPruned) (.multPruned))]),
  (14, none, [(2, .pruned (.multPruned) (.multPruned)), (3, .pruned (.noAdmissibleLead (.colorBound [141986])) (.noClique (.colorBound [141986]))), (6, .pruned (.noPairClique 3 (.colorBound [32832])) (.multPruned)), (9, .ordinaryDirect [0, 2, 4, 6, 8, 10, 12, 14, 16] [0, 1])]),
  (15, none, [(2, .pruned (.multPruned) (.multPruned)), (3, .pruned (.noAdmissibleLead (.colorBound [512])) (.noClique (.colorBound [512]))), (6, .pruned (.noAdmissibleLead (.colorBound [])) (.multPruned)), (9, .ordinaryDirect [0, 1, 2, 3, 4, 5, 6, 7, 8] [0, 9])])
]

private theorem cert_n18_ok :
    checkOrderCerts 18 entries_n18 residuals_n18 = true := by
  decide +kernel

theorem order_18_classified {mask p q : Nat} {T : Finset (Nat × Nat)}
    (hle : mask ≤ complementMask 18 mask) (hp : 0 < p) (hq : 0 < q)
    (hreal : RealizesDivisorGraph 18 mask p q T)
    (hprune : PruningHyp 18 mask p q ∨ PruningHyp 18 (complementMask 18 mask) q p) :
    (∀ k, (shortCells k T).card ≤ k) ∨ (mask, p) ∈ residuals_n18 :=
  checkOrderCerts_sound cert_n18_ok hle hp hq hreal hprune

def residuals_n19 : List (Nat × Nat) := []

noncomputable def entries_n19 : OrderEntries := []

private theorem cert_n19_ok :
    checkOrderCerts 19 entries_n19 residuals_n19 = true := by
  decide +kernel

theorem order_19_classified {mask p q : Nat} {T : Finset (Nat × Nat)}
    (hle : mask ≤ complementMask 19 mask) (hp : 0 < p) (hq : 0 < q)
    (hreal : RealizesDivisorGraph 19 mask p q T)
    (hprune : PruningHyp 19 mask p q ∨ PruningHyp 19 (complementMask 19 mask) q p) :
    (∀ k, (shortCells k T).card ≤ k) ∨ (mask, p) ∈ residuals_n19 :=
  checkOrderCerts_sound cert_n19_ok hle hp hq hreal hprune

def residuals_n20 : List (Nat × Nat) := []

noncomputable def entries_n20 : OrderEntries := [
  (0, none, [(2, .pruned (.noClique (.colorBound [])) (.noAdmissibleLead (.colorBound []))), (4, .pruned (.noCliquePrev) (.multPruned)), (5, .pruned (.noCliquePrev) (.multPruned)), (10, .pruned (.noCliquePrev) (.multPruned))]),
  (1, none, [(2, .ordinaryDirect [0, 1] [0, 2, 4, 6, 8, 10, 12, 14, 16, 18]), (4, .pruned (.multPruned) (.multPruned)), (5, .pruned (.multPruned) (.multPruned)), (10, .pruned (.noClique (.colorBound [666250])) (.multPruned))]),
  (2, none, [(2, .ordinaryDirect [0, 2] [0, 1, 4, 5, 8, 9, 12, 13, 16, 17]), (4, .pruned (.multPruned) (.multPruned)), (5, .pruned (.multPruned) (.multPruned)), (10, .pruned (.noClique (.colorBound [278596])) (.multPruned))]),
  (3, none, [(2, .pruned (.multPruned) (.noClique (.colorBound [48, 1280, 36864, 65536]))), (4, .ordinaryDirect [0, 1, 2, 3] [0, 4, 8, 12, 16]), (5, .pruned (.multPruned) (.multPruned)), (10, .pruned (.noClique (.colorBound [2114, 131204, 270344, 541184])) (.multPruned))]),
  (4, none, [(2, .pruned (.multPruned) (.noClique (.colorBound [139810, 279620, 559240]))), (4, .pruned (.multPruned) (.multPruned)), (5, .ordinaryDirect [0, 4, 8, 12, 16] [0, 1, 2, 3]), (10, .pruned (.noClique (.colorBound [16, 256, 4096, 65536])) (.noAdmissibleLead (.colorBound [16, 256, 4096, 65536])))]),
  (5, none, [(2, .pruned (.multPruned) (.noClique (.colorBound [278628, 1024, 32768]))), (4, .pruned (.multPruned) (.multPruned)), (5, .pruned (.multPruned) (.noPairClique 2 (.colorBound []))), (10, .pruned (.noClique (.colorBound [10, 524816, 135296, 8448, 67584])) (.noAdmissibleLead (.colorBound [10, 524816, 135296, 8448, 67584])))]),
  (6, none, [(2, .pruned (.multPruned) (.noClique (.colorBound [682, 1024, 698368]))), (4, .pruned (.multPruned) (.multPruned)), (5, .ordinaryDirect [0, 2, 4, 6, 8] [0, 1, 10, 11]), (10, .pruned (.noClique (.colorBound [4100, 16400, 65600, 262400])) (.noAdmissibleLead (.colorBound [4100, 16400, 65600, 262400])))]),
  (7, none, [(2, .pruned (.multPruned) (.noClique (.colorBound [32, 1024, 32768]))), (4, .pruned (.multPruned) (.multPruned)), (5, .ordinaryDirect [0, 1, 2, 3, 4] [0, 5, 10, 15]), (10, .pruned (.noClique (.colorBound [67650, 135300, 270600, 541200])) (.noAdmissibleLead (.colorBound [67650, 135300, 270600, 541200])))]),
  (8, none, [(2, .ordinaryDirect [0, 5] [0, 1, 2, 3, 4, 10, 11, 12, 13, 14]), (4, .pruned (.noClique (.colorBound [32800])) (.multPruned)), (5, .pruned (.multPruned) (.multPruned)), (10, .pruned (.noCliquePrev) (.multPruned))]),
  (9, none, [(2, .ordinaryDirect [0, 1] [0, 2, 4, 6, 8, 10, 12, 14, 16, 18]), (4, .pruned (.noClique (.colorBound [699050])) (.multPruned)), (5, .pruned (.multPruned) (.multPruned)), (10, .pruned (.noCliquePrev) (.multPruned))]),
  (10, none, [(2, .pruned (.multPruned) (.noClique (.colorBound [10, 528, 4224, 1280, 10240, 65536, 655360]))), (4, .pruned (.multPruned) (.multPruned)), (5, .pruned (.multPruned) (.multPruned)), (10, .pruned (.noClique (.colorBound [311396])) (.multPruned))]),
  (11, none, [(2, .pruned (.multPruned) (.noClique (.colorBound [1040, 256, 4096, 65536]))), (4, .ordinaryDirect [0, 1, 2, 3] [0, 4, 8, 12, 16]), (5, .pruned (.multPruned) (.multPruned)), (10, .pruned (.noClique (.colorBound [139810, 278596, 559240])) (.multPruned))]),
  (12, none, [(2, .pruned (.multPruned) (.noClique (.colorBound [66, 132, 526344, 139776, 279552]))), (4, .pruned (.multPruned) (.multPruned)), (5, .ordinaryDirect [0, 4, 8, 12, 16] [0, 1, 2, 3]), (10, .pruned (.noClique (.colorBound [32816, 256, 4096, 65536])) (.multPruned))]),
  (13, (some (4, .colorBound [279620])), [(2, .pruned (.multPruned) (.noCliqueComp)), (4, .pruned (.multPruned) (.multPruned)), (5, .pruned (.multPruned) (.noCliqueComp)), (10, .ordinaryDirect [0, 1, 4, 5, 8, 9, 12, 13, 16, 17] [0, 2])]),
  (14, none, [(2, .pruned (.multPruned) (.noClique (.colorBound [650, 1024, 665600]))), (4, .pruned (.multPruned) (.multPruned)), (5, .ordinaryDirect [0, 2, 4, 6, 8] [0, 1, 10, 11]), (10, .pruned (.noClique (.colorBound [36900, 16400, 65600, 262400])) (.multPruned))]),
  (15, (some (4, .colorBound [1024])), [(2, .pruned (.multPruned) (.noCliqueComp)), (4, .pruned (.multPruned) (.multPruned)), (5, .pruned (.multPruned) (.noCliqueComp)), (10, .ordinaryDirect [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] [0, 10])])
]

private theorem cert_n20_ok :
    checkOrderCerts 20 entries_n20 residuals_n20 = true := by
  decide +kernel

theorem order_20_classified {mask p q : Nat} {T : Finset (Nat × Nat)}
    (hle : mask ≤ complementMask 20 mask) (hp : 0 < p) (hq : 0 < q)
    (hreal : RealizesDivisorGraph 20 mask p q T)
    (hprune : PruningHyp 20 mask p q ∨ PruningHyp 20 (complementMask 20 mask) q p) :
    (∀ k, (shortCells k T).card ≤ k) ∨ (mask, p) ∈ residuals_n20 :=
  checkOrderCerts_sound cert_n20_ok hle hp hq hreal hprune

def residuals_n21 : List (Nat × Nat) := []

noncomputable def entries_n21 : OrderEntries := [
  (0, none, [(3, .pruned (.noClique (.colorBound [])) (.multPruned)), (7, .pruned (.noCliquePrev) (.multPruned))]),
  (1, none, [(3, .ordinaryDirect [0, 1, 2] [0, 3, 6, 9, 12, 15, 18]), (7, .pruned (.multPruned) (.multPruned))]),
  (2, none, [(3, .pruned (.multPruned) (.multPruned)), (7, .ordinaryDirect [0, 3, 6, 9, 12, 15, 18] [0, 1, 2])]),
  (3, none, [(3, .pruned (.multPruned) (.multPruned)), (7, .ordinaryDirect [0, 1, 2, 3, 4, 5, 6] [0, 7, 14])])
]

private theorem cert_n21_ok :
    checkOrderCerts 21 entries_n21 residuals_n21 = true := by
  decide +kernel

theorem order_21_classified {mask p q : Nat} {T : Finset (Nat × Nat)}
    (hle : mask ≤ complementMask 21 mask) (hp : 0 < p) (hq : 0 < q)
    (hreal : RealizesDivisorGraph 21 mask p q T)
    (hprune : PruningHyp 21 mask p q ∨ PruningHyp 21 (complementMask 21 mask) q p) :
    (∀ k, (shortCells k T).card ≤ k) ∨ (mask, p) ∈ residuals_n21 :=
  checkOrderCerts_sound cert_n21_ok hle hp hq hreal hprune

def residuals_n22 : List (Nat × Nat) := []

noncomputable def entries_n22 : OrderEntries := [
  (0, none, [(2, .pruned (.noClique (.colorBound [])) (.multPruned)), (11, .pruned (.noCliquePrev) (.multPruned))]),
  (1, none, [(2, .ordinaryDirect [0, 1] [0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20]), (11, .pruned (.multPruned) (.multPruned))]),
  (2, none, [(2, .pruned (.multPruned) (.multPruned)), (11, .ordinaryDirect [0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20] [0, 1])]),
  (3, none, [(2, .pruned (.multPruned) (.multPruned)), (11, .ordinaryDirect [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] [0, 11])])
]

private theorem cert_n22_ok :
    checkOrderCerts 22 entries_n22 residuals_n22 = true := by
  decide +kernel

theorem order_22_classified {mask p q : Nat} {T : Finset (Nat × Nat)}
    (hle : mask ≤ complementMask 22 mask) (hp : 0 < p) (hq : 0 < q)
    (hreal : RealizesDivisorGraph 22 mask p q T)
    (hprune : PruningHyp 22 mask p q ∨ PruningHyp 22 (complementMask 22 mask) q p) :
    (∀ k, (shortCells k T).card ≤ k) ∨ (mask, p) ∈ residuals_n22 :=
  checkOrderCerts_sound cert_n22_ok hle hp hq hreal hprune

def residuals_n23 : List (Nat × Nat) := []

noncomputable def entries_n23 : OrderEntries := []

private theorem cert_n23_ok :
    checkOrderCerts 23 entries_n23 residuals_n23 = true := by
  decide +kernel

theorem order_23_classified {mask p q : Nat} {T : Finset (Nat × Nat)}
    (hle : mask ≤ complementMask 23 mask) (hp : 0 < p) (hq : 0 < q)
    (hreal : RealizesDivisorGraph 23 mask p q T)
    (hprune : PruningHyp 23 mask p q ∨ PruningHyp 23 (complementMask 23 mask) q p) :
    (∀ k, (shortCells k T).card ≤ k) ∨ (mask, p) ∈ residuals_n23 :=
  checkOrderCerts_sound cert_n23_ok hle hp hq hreal hprune

def residuals_n24_s0 : List (Nat × Nat) := [(22, 4), (27, 6)]

noncomputable def entries_n24_s0 : OrderEntries := [
  (0, none, [(2, .pruned (.noClique (.colorBound [])) (.noAdmissibleLead (.colorBound []))), (3, .pruned (.noCliquePrev) (.multPruned)), (4, .pruned (.noCliquePrev) (.noAdmissibleLead (.colorBound []))), (6, .pruned (.noCliquePrev) (.multPruned)), (8, .pruned (.noCliquePrev) (.multPruned)), (12, .pruned (.noCliquePrev) (.multPruned))]),
  (1, none, [(2, .ordinaryDirect [0, 1] [0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22]), (3, .pruned (.multPruned) (.multPruned)), (4, .pruned (.multPruned) (.noAdmissibleLead (.colorBound []))), (6, .pruned (.noClique (.colorBound [9054370])) (.multPruned)), (8, .pruned (.multPruned) (.multPruned)), (12, .pruned (.noCliquePrev) (.multPruned))]),
  (2, none, [(2, .ordinaryDirect [0, 2] [0, 1, 4, 5, 8, 9, 12, 13, 16, 17, 20, 21]), (3, .pruned (.multPruned) (.multPruned)), (4, .pruned (.multPruned) (.noAdmissibleLead (.colorBound []))), (6, .pruned (.noClique (.colorBound [4211716])) (.multPruned)), (8, .pruned (.multPruned) (.multPruned)), (12, .pruned (.noCliquePrev) (.multPruned))]),
  (3, none, [(2, .pruned (.multPruned) (.noClique (.colorBound [24, 320, 66048, 4096, 1081344, 262144, 2097152]))), (3, .ordinaryDirect [0, 1, 2] [0, 3, 6, 9, 12, 15, 18, 21]), (4, .pruned (.multPruned) (.noAdmissibleLead (.colorBound []))), (6, .pruned (.noClique (.colorBound [139298, 4211716, 8915072])) (.multPruned)), (8, .pruned (.multPruned) (.multPruned)), (12, .pruned (.noCliquePrev) (.multPruned))]),
  (4, none, [(2, .ordinaryDirect [0, 3] [0, 1, 2, 6, 7, 8, 12, 13, 14, 18, 19, 20]), (3, .pruned (.multPruned) (.multPruned)), (4, .pruned (.noClique (.colorBound [2130440])) (.noAdmissibleLead (.colorBound [2130440]))), (6, .pruned (.noCliquePrev) (.multPruned)), (8, .pruned (.noCliquePrev) (.multPruned)), (12, .pruned (.noCliquePrev) (.multPruned))]),
  (5, none, [(2, .ordinaryDirect [0, 1] [0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22]), (3, .pruned (.multPruned) (.multPruned)), (4, .pruned (.noClique (.colorBound [11184810])) (.noAdmissibleLead (.colorBound [11184810]))), (6, .pruned (.noCliquePrev) (.multPruned)), (8, .pruned (.noCliquePrev) (.multPruned)), (12, .pruned (.noCliquePrev) (.multPruned))]),
  (6, none, [(2, .pruned (.multPruned) (.noClique (.colorBound [18, 160, 320, 10240, 4096, 327680, 655360, 9437184]))), (3, .pruned (.multPruned) (.multPruned)), (4, .pruned (.multPruned) (.noAdmissibleLead (.colorBound [2130440]))), (6, .pruned (.noClique (.colorBound [6342156])) (.multPruned)), (8, .pruned (.multPruned) (.multPruned)), (12, .pruned (.noCliquePrev) (.multPruned))]),
  (7, none, [(2, .pruned (.multPruned) (.noClique (.colorBound [80, 262400, 4096, 65536, 1048576]))), (3, .pruned (.multPruned) (.multPruned)), (4, .ordinaryDirect [0, 1, 2, 3] [0, 4, 8, 12, 16, 20]), (6, .pruned (.noClique (.colorBound [2236962, 4211716, 8947848])) (.multPruned)), (8, .pruned (.multPruned) (.multPruned)), (12, .pruned (.noCliquePrev) (.multPruned))]),
  (8, none, [(2, .ordinaryDirect [0, 4] [0, 1, 2, 3, 8, 9, 10, 11, 16, 17, 18, 19]), (3, .pruned (.multPruned) (.multPruned)), (4, .pruned (.multPruned) (.noAdmissibleLead (.colorBound []))), (6, .pruned (.noClique (.colorBound [1048592])) (.multPruned)), (8, .pruned (.multPruned) (.multPruned)), (12, .pruned (.noCliquePrev) (.multPruned))]),
  (9, none, [(2, .pruned (.multPruned) (.noClique (.colorBound [4194316, 1088, 768, 69632, 49152, 262144, 2097152]))), (3, .pruned (.multPruned) (.multPruned)), (4, .pruned (.multPruned) (.noAdmissibleLead (.colorBound []))), (6, .pruned (.noClique (.colorBound [532626, 9570336])) (.multPruned)), (8, .pruned (.multPruned) (.multPruned)), (12, .pruned (.noCliquePrev) (.multPruned))]),
  (10, none, [(2, .pruned (.multPruned) (.noClique (.colorBound [42, 320, 2688, 69632, 172032, 262144, 11010048]))), (3, .ordinaryDirect [0, 2, 4] [0, 1, 6, 7, 12, 13, 18, 19]), (4, .pruned (.multPruned) (.noAdmissibleLead (.colorBound []))), (6, .pruned (.noClique (.colorBound [1028, 1048592, 4210688])) (.multPruned)), (8, .pruned (.multPruned) (.multPruned)), (12, .pruned (.noCliquePrev) (.multPruned))]),
  (11, none, [(2, .pruned (.multPruned) (.noClique (.colorBound [264, 65600, 512, 4096, 32768, 262144, 2097152]))), (3, .ordinaryDirect [0, 1, 2] [0, 3, 6, 9, 12, 15, 18, 21]), (4, .pruned (.multPruned) (.noPairClique 8 (.colorBound [65536]))), (6, .pruned (.noClique (.colorBound [4727954, 9586724])) (.multPruned)), (8, .pruned (.multPruned) (.multPruned)), (12, .pruned (.noCliquePrev) (.multPruned))]),
  (12, none, [(2, .pruned (.multPruned) (.noClique (.colorBound [34, 68, 1152, 2304, 69632, 139264, 278528, 4718592, 8388608]))), (3, .pruned (.multPruned) (.multPruned)), (4, .pruned (.multPruned) (.noAdmissibleLead (.colorBound [2130440]))), (6, .pruned (.noClique (.colorBound [3179032])) (.multPruned)), (8, .pruned (.multPruned) (.multPruned)), (12, .pruned (.noCliquePrev) (.multPruned))]),
  (13, none, [(2, .pruned (.multPruned) (.noClique (.colorBound [68, 4352, 17408, 65536, 4456448]))), (3, .pruned (.multPruned) (.multPruned)), (4, .ordinaryDirect [0, 1, 4, 5] [0, 2, 8, 10, 16, 18]), (6, .pruned (.noClique (.colorBound [657930, 1048592, 10526880])) (.multPruned)), (8, .pruned (.multPruned) (.multPruned)), (12, .pruned (.noCliquePrev) (.multPruned))]),
  (14, none, [(2, .pruned (.multPruned) (.noClique (.colorBound [34, 320, 2176, 69632, 139264, 262144, 8912896]))), (3, .ordinaryDirect [0, 2, 4] [0, 1, 6, 7, 12, 13, 18, 19]), (4, .pruned (.multPruned) (.noAdmissibleLead (.colorBound [2130440]))), (6, .pruned (.noClique (.colorBound [2131468, 1048592, 4210688])) (.multPruned)), (8, .pruned (.multPruned) (.multPruned)), (12, .pruned (.noCliquePrev) (.multPruned))]),
  (15, (some (6, .colorBound [320, 69632, 262144])), [(2, .pruned (.multPruned) (.noCliqueComp)), (3, .pruned (.multPruned) (.multPruned)), (4, .pruned (.multPruned) (.noCliqueComp)), (6, .ordinaryDirect [0, 1, 2, 3, 4, 5] [0, 6, 12, 18]), (8, .pruned (.multPruned) (.multPruned)), (12, .pruned (.noClique (.colorBound [532610, 1028, 2130440, 1048592, 8521760, 4210688])) (.multPruned))]),
  (16, none, [(2, .ordinaryDirect [0, 6] [0, 1, 2, 3, 4, 5, 12, 13, 14, 15, 16, 17]), (3, .pruned (.multPruned) (.multPruned)), (4, .pruned (.noClique (.colorBound [262208])) (.noAdmissibleLead (.colorBound [262208]))), (6, .pruned (.noCliquePrev) (.multPruned)), (8, .pruned (.noCliquePrev) (.multPruned)), (12, .pruned (.noCliquePrev) (.multPruned))]),
  (17, none, [(2, .pruned (.multPruned) (.noClique (.colorBound [780, 2130960, 4096, 1064960, 4259840]))), (3, .pruned (.multPruned) (.multPruned)), (4, .ordinaryDirect [0, 1, 6, 7] [0, 2, 4, 12, 14, 16]), (6, .pruned (.noClique (.colorBound [139298, 262208, 8915072])) (.multPruned)), (8, .pruned (.multPruned) (.multPruned)), (12, .pruned (.noCliquePrev) (.multPruned))]),
  (18, none, [(2, .ordinaryDirect [0, 2] [0, 1, 4, 5, 8, 9, 12, 13, 16, 17, 20, 21]), (3, .pruned (.multPruned) (.multPruned)), (4, .pruned (.noClique (.colorBound [4473924])) (.noAdmissibleLead (.colorBound [4473924]))), (6, .pruned (.noCliquePrev) (.multPruned)), (8, .pruned (.noCliquePrev) (.multPruned)), (12, .pruned (.noCliquePrev) (.multPruned))]),
  (19, none, [(2, .pruned (.multPruned) (.noClique (.colorBound [536, 2130176, 4096, 65536, 1048576]))), (3, .pruned (.multPruned) (.multPruned)), (4, .pruned (.multPruned) (.noPairClique 3 (.colorBound [4096, 32768]))), (6, .pruned (.noClique (.colorBound [139298, 4473924, 8915072])) (.multPruned)), (8, .pruned (.multPruned) (.multPruned)), (12, .pruned (.noCliquePrev) (.multPruned))]),
  (20, none, [(2, .pruned (.noAdmissibleLead (.colorBound [1170, 2340, 4096, 4792320, 9584640])) (.noClique (.colorBound [1170, 2340, 4096, 4792320, 9584640]))), (3, .pruned (.multPruned) (.multPruned)), (4, .ordinaryDirect [0, 3, 6, 9] [0, 1, 2, 12, 13, 14]), (6, .pruned (.noClique (.colorBound [32776, 262208, 2097664])) (.multPruned)), (8, .pruned (.noCliquePrev) (.multPruned)), (12, .pruned (.noCliquePrev) (.multPruned))]),
  (21, none, [(2, .pruned (.noAdmissibleLead (.colorBound [260, 1040, 4096, 1064960, 4259840])) (.noClique (.colorBound [260, 1040, 4096, 1064960, 4259840]))), (3, .pruned (.multPruned) (.multPruned)), (4, .ordinaryDirect [0, 1, 6, 7] [0, 2, 4, 12, 14, 16]), (6, .pruned (.noClique (.colorBound [172074, 262208, 11012736])) (.multPruned)), (8, .pruned (.noCliquePrev) (.multPruned)), (12, .pruned (.noCliquePrev) (.multPruned))]),
  (22, none, [(2, .pruned (.noAdmissibleLead (.colorBound [146, 2336, 4096, 598016, 9568256])) (.noClique (.colorBound [146, 2336, 4096, 598016, 9568256]))), (3, .pruned (.multPruned) (.multPruned)), (4, .residual), (6, .pruned (.noClique (.colorBound [4244492, 262208, 2097664])) (.multPruned)), (8, .pruned (.noCliquePrev) (.multPruned)), (12, .pruned (.noCliquePrev) (.multPruned))]),
  (23, none, [(2, .pruned (.noAdmissibleLead (.colorBound [16, 256, 4096, 65536, 1048576])) (.noClique (.colorBound [16, 256, 4096, 65536, 1048576]))), (3, .pruned (.multPruned) (.multPruned)), (4, .ordinaryDirect [0, 1, 2, 3] [0, 4, 8, 12, 16, 20]), (6, .pruned (.noClique (.colorBound [2236962, 4473924, 8947848])) (.multPruned)), (8, .pruned (.noCliquePrev) (.multPruned)), (12, .pruned (.noCliquePrev) (.multPruned))]),
  (24, none, [(2, .pruned (.multPruned) (.noClique (.colorBound [34, 260, 136, 8704, 17408, 34816, 69632, 2228224, 8912896, 4194304]))), (3, .pruned (.multPruned) (.multPruned)), (4, .pruned (.multPruned) (.noAdmissibleLead (.colorBound [262208]))), (6, .pruned (.noClique (.colorBound [1310800])) (.multPruned)), (8, .pruned (.multPruned) (.multPruned)), (12, .pruned (.noCliquePrev) (.multPruned))]),
  (25, (some (6, .colorBound [780, 2147328, 69632, 4194304])), [(2, .pruned (.multPruned) (.noCliqueComp)), (3, .pruned (.multPruned) (.multPruned)), (4, .pruned (.multPruned) (.noCliqueComp)), (6, .pruned (.noClique (.colorBound [8210, 655520, 1310784, 8390656])) (.multPruned)), (8, .pruned (.multPruned) (.multPruned)), (12, .pruned (.noCliquePrev) (.multPruned))]),
  (26, none, [(2, .pruned (.multPruned) (.noClique (.colorBound [170, 4352, 43520, 65536, 11141120]))), (3, .pruned (.multPruned) (.multPruned)), (4, .ordinaryDirect [0, 2, 4, 6] [0, 1, 8, 9, 16, 17]), (6, .pruned (.noClique (.colorBound [263172, 1048592, 4210752])) (.multPruned)), (8, .pruned (.multPruned) (.multPruned)), (12, .pruned (.noCliquePrev) (.multPruned))]),
  (27, (some (6, .colorBound [776, 69632, 2129920])), [(2, .pruned (.multPruned) (.noCliqueComp)), (3, .pruned (.multPruned) (.multPruned)), (4, .pruned (.multPruned) (.noCliqueComp)), (6, .residual), (8, .pruned (.multPruned) (.multPruned)), (12, .pruned (.noClique (.colorBound [8210, 147492, 262208, 4719744, 9439232])) (.multPruned))]),
  (28, none, [(2, .pruned (.multPruned) (.noClique (.colorBound [34, 133380, 74880, 4096, 8404992, 4718592]))), (3, .pruned (.multPruned) (.multPruned)), (4, .ordinaryDirect [0, 3, 6, 9] [0, 1, 2, 12, 13, 14]), (6, .pruned (.noClique (.colorBound [1081368, 262208, 2097664])) (.multPruned)), (8, .pruned (.multPruned) (.multPruned)), (12, .pruned (.noCliquePrev) (.multPruned))]),
  (29, (some (6, .colorBound [260, 17408, 69632, 4194304])), [(2, .pruned (.multPruned) (.noCliqueComp)), (3, .pruned (.multPruned) (.multPruned)), (4, .pruned (.multPruned) (.noCliqueComp)), (6, .pruned (.noPairClique 1 (.colorBound [1310800, 2621600])) (.multPruned)), (8, .pruned (.multPruned) (.multPruned)), (12, .pruned (.noClique (.colorBound [10250, 1310800, 164000, 2621952, 8388608])) (.multPruned))]),
  (30, (some (6, .colorBound [2210, 4352, 598016, 8519680])), [(2, .pruned (.multPruned) (.noCliqueComp)), (3, .pruned (.multPruned) (.multPruned)), (4, .pruned (.multPruned) (.noCliqueComp)), (6, .pruned (.noClique (.colorBound [33804, 3146256, 4210752, 262144])) (.multPruned)), (8, .pruned (.multPruned) (.multPruned)), (12, .pruned (.noCliquePrev) (.multPruned))]),
  (31, (some (6, .colorBound [4352, 65536])), [(2, .pruned (.multPruned) (.noCliqueComp)), (3, .pruned (.multPruned) (.multPruned)), (4, .pruned (.multPruned) (.noCliqueComp)), (6, .pruned (.noAdmissibleLead (.colorBound [4096])) (.multPruned)), (8, .ordinaryDirect [0, 1, 2, 3, 4, 5, 6, 7] [0, 8, 16]), (12, .pruned (.noClique (.colorBound [131586, 263172, 526344, 1048592, 2105376, 4210752, 8421504])) (.multPruned))])
]

private theorem cert_n24_s0_ok :
    checkOrderRangeCerts 24 0 32 entries_n24_s0 residuals_n24_s0 = true := by
  decide +kernel

def residuals_n24_s1 : List (Nat × Nat) := [(39, 6), (51, 6)]

noncomputable def entries_n24_s1 : OrderEntries := [
  (32, none, [(2, .pruned (.multPruned) (.noClique (.colorBound [131586, 263172, 526344, 1052688, 2105376, 4210752, 8421504]))), (3, .ordinaryDirect [0, 8, 16] [0, 1, 2, 3, 4, 5, 6, 7]), (4, .pruned (.multPruned) (.noAdmissibleLead (.colorBound []))), (6, .pruned (.noClique (.colorBound [256, 65536])) (.noAdmissibleLead (.colorBound [256, 65536]))), (8, .pruned (.multPruned) (.multPruned)), (12, .pruned (.noCliquePrev) (.noAdmissibleLead (.colorBound [256, 65536])))]),
  (33, none, [(2, .pruned (.multPruned) (.noClique (.colorBound [1036, 1049104, 4210752, 4096, 32768, 262144, 2097152]))), (3, .pruned (.multPruned) (.noPairClique 2 (.colorBound [1052688, 4210752]))), (4, .pruned (.multPruned) (.noPairClique 2 (.colorBound [1052688, 4210752]))), (6, .pruned (.noClique (.colorBound [2210, 8519936, 598016])) (.noAdmissibleLead (.colorBound [2210, 8519936, 598016]))), (8, .pruned (.multPruned) (.multPruned)), (12, .pruned (.noCliquePrev) (.noAdmissibleLead (.colorBound [2210, 8519936, 598016])))]),
  (34, none, [(2, .pruned (.multPruned) (.noClique (.colorBound [2058, 1048656, 32928, 655872, 4096, 10493952, 262144]))), (3, .pruned (.multPruned) (.noPairClique 4 (.colorBound [2058, 32928, 655872, 10493952]))), (4, .pruned (.multPruned) (.noAdmissibleLead (.colorBound []))), (6, .pruned (.noClique (.colorBound [16644, 4260864])) (.noAdmissibleLead (.colorBound [16644, 4260864]))), (8, .pruned (.multPruned) (.multPruned)), (12, .pruned (.noCliquePrev) (.noAdmissibleLead (.colorBound [16644, 4260864])))]),
  (35, none, [(2, .pruned (.multPruned) (.noClique (.colorBound [1048600, 64, 512, 4096, 32768, 262144, 2097152]))), (3, .ordinaryDirect [0, 1, 2] [0, 3, 6, 9, 12, 15, 18, 21]), (4, .pruned (.multPruned) (.noPairClique 4 (.colorBound []))), (6, .pruned (.noClique (.colorBound [34, 8538372, 4793472])) (.noPairClique 4 (.colorBound []))), (8, .pruned (.multPruned) (.multPruned)), (12, .pruned (.noCliquePrev) (.noAdmissibleLead (.colorBound [34, 8538372, 4793472])))]),
  (36, none, [(2, .pruned (.multPruned) (.noClique (.colorBound [18, 36, 4210752, 1152, 526336, 1052672, 8192, 131072, 262144, 8388608]))), (3, .pruned (.multPruned) (.multPruned)), (4, .pruned (.multPruned) (.noAdmissibleLead (.colorBound [2130440]))), (6, .pruned (.noClique (.colorBound [2130696, 65536])) (.multPruned)), (8, .pruned (.multPruned) (.multPruned)), (12, .pruned (.noCliquePrev) (.multPruned))]),
  (37, (some (6, .colorBound [263172, 1052688, 4210752])), [(2, .pruned (.multPruned) (.noCliqueComp)), (3, .pruned (.multPruned) (.noCliqueComp)), (4, .pruned (.multPruned) (.noCliqueComp)), (6, .ordinaryDirect [0, 1, 8, 9, 16, 17] [0, 2, 4, 6]), (8, .pruned (.multPruned) (.multPruned)), (12, .pruned (.noClique (.colorBound [170, 256, 43520, 65536, 11141120])) (.noAdmissibleLead (.colorBound [170, 256, 43520, 65536, 11141120])))]),
  (38, none, [(2, .pruned (.multPruned) (.noClique (.colorBound [18, 160, 1048640, 10240, 4096, 655360, 262144, 8388608]))), (3, .pruned (.multPruned) (.multPruned)), (4, .pruned (.multPruned) (.noAdmissibleLead (.colorBound [2130440]))), (6, .pruned (.noClique (.colorBound [2147084, 4260864])) (.multPruned)), (8, .pruned (.multPruned) (.multPruned)), (12, .pruned (.noCliquePrev) (.multPruned))]),
  (39, (some (6, .colorBound [1048656, 4096, 262144])), [(2, .pruned (.multPruned) (.noCliqueComp)), (3, .pruned (.multPruned) (.noCliqueComp)), (4, .pruned (.multPruned) (.noCliqueComp)), (6, .residual), (8, .pruned (.multPruned) (.multPruned)), (12, .pruned (.noClique (.colorBound [34, 16644, 136, 8704, 4260864, 34816, 2228224, 8912896])) (.noAdmissibleLead (.colorBound [34, 16644, 136, 8704, 4260864, 34816, 2228224, 8912896])))]),
  (40, none, [(2, .pruned (.multPruned) (.noClique (.colorBound [546, 1092, 2184, 4096, 2236416, 4472832, 8945664]))), (3, .ordinaryDirect [0, 4, 8] [0, 1, 2, 3, 12, 13, 14, 15]), (4, .pruned (.multPruned) (.noAdmissibleLead (.colorBound []))), (6, .pruned (.noClique (.colorBound [65552, 1048832])) (.noAdmissibleLead (.colorBound [65552, 1048832]))), (8, .pruned (.multPruned) (.multPruned)), (12, .pruned (.noCliquePrev) (.noAdmissibleLead (.colorBound [65552, 1048832])))]),
  (41, none, [(2, .pruned (.multPruned) (.noClique (.colorBound [1036, 4210752, 512, 4096, 32768, 262144, 2097152]))), (3, .pruned (.multPruned) (.noPairClique 2 (.colorBound [4096, 16384]))), (4, .pruned (.multPruned) (.noPairClique 2 (.colorBound [4096, 16384]))), (6, .pruned (.noClique (.colorBound [598162, 9570592])) (.noAdmissibleLead (.colorBound [598162, 9570592]))), (8, .pruned (.multPruned) (.multPruned)), (12, .pruned (.noCliquePrev) (.noAdmissibleLead (.colorBound [598162, 9570592])))]),
  (42, none, [(2, .pruned (.multPruned) (.noClique (.colorBound [42, 64, 2688, 4096, 172032, 262144, 11010048]))), (3, .ordinaryDirect [0, 2, 4] [0, 1, 6, 7, 12, 13, 18, 19]), (4, .pruned (.multPruned) (.noAdmissibleLead (.colorBound []))), (6, .pruned (.noClique (.colorBound [1065220, 4260880])) (.noAdmissibleLead (.colorBound [1065220, 4260880]))), (8, .pruned (.multPruned) (.multPruned)), (12, .pruned (.noCliquePrev) (.noAdmissibleLead (.colorBound [1065220, 4260880])))]),
  (43, none, [(2, .pruned (.multPruned) (.noClique (.colorBound [8, 64, 512, 4096, 32768, 262144, 2097152]))), (3, .ordinaryDirect [0, 1, 2] [0, 3, 6, 9, 12, 15, 18, 21]), (4, .pruned (.multPruned) (.noAdmissibleLead (.colorBound []))), (6, .pruned (.noClique (.colorBound [4793490, 9586980])) (.noAdmissibleLead (.colorBound [4793490, 9586980]))), (8, .pruned (.multPruned) (.multPruned)), (12, .pruned (.noCliquePrev) (.noAdmissibleLead (.colorBound [4793490, 9586980])))]),
  (44, none, [(2, .pruned (.multPruned) (.noClique (.colorBound [34, 1092, 2176, 4096, 139264, 4472832, 8912896]))), (3, .pruned (.multPruned) (.multPruned)), (4, .pruned (.multPruned) (.noAdmissibleLead (.colorBound [2130440]))), (6, .pruned (.noClique (.colorBound [2195992, 1048832])) (.multPruned)), (8, .pruned (.multPruned) (.multPruned)), (12, .pruned (.noCliquePrev) (.multPruned))]),
  (45, (some (6, .colorBound [1092, 4096, 4472832])), [(2, .pruned (.multPruned) (.noCliqueComp)), (3, .pruned (.multPruned) (.noCliqueComp)), (4, .pruned (.multPruned) (.noCliqueComp)), (6, .ordinaryDirect [0, 1, 4, 5, 8, 9] [0, 2, 12, 14]), (8, .pruned (.multPruned) (.multPruned)), (12, .pruned (.noClique (.colorBound [40970, 65552, 655520, 1048832, 10488320])) (.noAdmissibleLead (.colorBound [40970, 65552, 655520, 1048832, 10488320])))]),
  (46, none, [(2, .pruned (.multPruned) (.noClique (.colorBound [34, 64, 2176, 4096, 139264, 262144, 8912896]))), (3, .ordinaryDirect [0, 2, 4] [0, 1, 6, 7, 12, 13, 18, 19]), (4, .pruned (.multPruned) (.noAdmissibleLead (.colorBound [2130440]))), (6, .pruned (.noClique (.colorBound [3195660, 4260880])) (.multPruned)), (8, .pruned (.multPruned) (.multPruned)), (12, .pruned (.noCliquePrev) (.multPruned))]),
  (47, (some (6, .colorBound [64, 4096, 262144])), [(2, .pruned (.multPruned) (.noCliqueComp)), (3, .pruned (.multPruned) (.noCliqueComp)), (4, .pruned (.multPruned) (.noCliqueComp)), (6, .ordinaryDirect [0, 1, 2, 3, 4, 5] [0, 6, 12, 18]), (8, .pruned (.multPruned) (.multPruned)), (12, .pruned (.noClique (.colorBound [532610, 1065220, 2130440, 4260880, 8521760])) (.noAdmissibleLead (.colorBound [532610, 1065220, 2130440, 4260880, 8521760])))]),
  (48, none, [(2, .pruned (.multPruned) (.noClique (.colorBound [130, 1028, 520, 1052688, 2080, 532480, 4210688, 2129920, 8519680]))), (3, .pruned (.multPruned) (.multPruned)), (4, .pruned (.multPruned) (.noAdmissibleLead (.colorBound [262208]))), (6, .pruned (.noClique (.colorBound [262464, 65536])) (.multPruned)), (8, .pruned (.multPruned) (.multPruned)), (12, .pruned (.noCliquePrev) (.multPruned))]),
  (49, (some (6, .colorBound [1548, 1052688, 6340608])), [(2, .pruned (.multPruned) (.noCliqueComp)), (3, .pruned (.multPruned) (.multPruned)), (4, .pruned (.multPruned) (.noCliqueComp)), (6, .pruned (.noPairClique 1 (.colorBound [262464, 655488])) (.multPruned)), (8, .pruned (.multPruned) (.multPruned)), (12, .pruned (.noClique (.colorBound [34, 262464, 2176, 73728, 655360, 8388608])) (.multPruned))]),
  (50, (some (6, .colorBound [657930, 1052688, 10526880])), [(2, .pruned (.multPruned) (.noCliqueComp)), (3, .pruned (.multPruned) (.noCliqueComp)), (4, .pruned (.multPruned) (.noCliqueComp)), (6, .ordinaryDirect [0, 2, 8, 10, 16, 18] [0, 1, 4, 5]), (8, .pruned (.multPruned) (.multPruned)), (12, .pruned (.noClique (.colorBound [68, 256, 17408, 65536, 4456448])) (.noAdmissibleLead (.colorBound [68, 256, 17408, 65536, 4456448])))]),
  (51, (some (6, .colorBound [1049112, 4096, 2129920])), [(2, .pruned (.multPruned) (.noCliqueComp)), (3, .pruned (.multPruned) (.noCliqueComp)), (4, .pruned (.multPruned) (.noCliqueComp)), (6, .residual), (8, .pruned (.multPruned) (.multPruned)), (12, .pruned (.noClique (.colorBound [34, 68, 4719744, 8390912, 73728, 147456, 262144])) (.noAdmissibleLead (.colorBound [34, 68, 4719744, 8390912, 73728, 147456, 262144])))]),
  (52, none, [(2, .pruned (.multPruned) (.noClique (.colorBound [1170, 1050660, 4096, 4726784, 8536064]))), (3, .pruned (.multPruned) (.multPruned)), (4, .ordinaryDirect [0, 3, 6, 9] [0, 1, 2, 12, 13, 14]), (6, .pruned (.noClique (.colorBound [33032, 327744, 2097664])) (.multPruned)), (8, .pruned (.multPruned) (.multPruned)), (12, .pruned (.noCliquePrev) (.multPruned))]),
  (53, (some (6, .colorBound [1028, 1052688, 4210688])), [(2, .pruned (.multPruned) (.noCliqueComp)), (3, .pruned (.multPruned) (.multPruned)), (4, .pruned (.multPruned) (.noCliqueComp)), (6, .pruned (.noAdmissibleLead (.colorBound [1052688])) (.multPruned)), (8, .pruned (.multPruned) (.multPruned)), (12, .pruned (.noClique (.colorBound [32810, 262464, 2099840, 139264, 65536, 8912896])) (.multPruned))]),
  (54, (some (6, .colorBound [146, 534560, 1052672, 8519680])), [(2, .pruned (.multPruned) (.noCliqueComp)), (3, .pruned (.multPruned) (.multPruned)), (4, .pruned (.multPruned) (.noCliqueComp)), (6, .pruned (.noPairClique 3 (.colorBound [262208, 2097664])) (.multPruned)), (8, .pruned (.multPruned) (.multPruned)), (12, .pruned (.noClique (.colorBound [49164, 1088, 2097920, 65536, 4456448])) (.multPruned))]),
  (55, (some (4, .colorBound [1052688])), [(2, .pruned (.multPruned) (.noCliqueComp)), (3, .pruned (.multPruned) (.noCliqueComp)), (4, .pruned (.multPruned) (.noCliqueComp)), (6, .pruned (.noAdmissibleLead (.colorBound [1052688])) (.noCliqueComp)), (8, .pruned (.multPruned) (.multPruned)), (12, .ordinaryDirect [0, 1, 2, 3, 8, 9, 10, 11, 16, 17, 18, 19] [0, 4])]),
  (56, none, [(2, .pruned (.multPruned) (.noClique (.colorBound [546, 1028, 2184, 4096, 2236416, 4210688, 8945664]))), (3, .ordinaryDirect [0, 4, 8] [0, 1, 2, 3, 12, 13, 14, 15]), (4, .pruned (.multPruned) (.noAdmissibleLead (.colorBound [262208]))), (6, .pruned (.noClique (.colorBound [327760, 1048832])) (.multPruned)), (8, .pruned (.multPruned) (.multPruned)), (12, .pruned (.noCliquePrev) (.multPruned))]),
  (57, (some (6, .colorBound [1548, 4096, 6340608])), [(2, .pruned (.multPruned) (.noCliqueComp)), (3, .pruned (.multPruned) (.multPruned)), (4, .pruned (.multPruned) (.noCliqueComp)), (6, .pruned (.noClique (.colorBound [73746, 655520, 1311040, 8390656])) (.multPruned)), (8, .pruned (.multPruned) (.multPruned)), (12, .pruned (.noCliquePrev) (.multPruned))]),
  (58, (some (6, .colorBound [2730, 4096, 11182080])), [(2, .pruned (.multPruned) (.noCliqueComp)), (3, .pruned (.multPruned) (.noCliqueComp)), (4, .pruned (.multPruned) (.noCliqueComp)), (6, .ordinaryDirect [0, 2, 4, 6, 8, 10] [0, 1, 12, 13]), (8, .pruned (.multPruned) (.multPruned)), (12, .pruned (.noClique (.colorBound [16388, 65552, 262208, 1048832, 4195328])) (.noAdmissibleLead (.colorBound [16388, 65552, 262208, 1048832, 4195328])))]),
  (59, (some (6, .colorBound [520, 4096, 2129920])), [(2, .pruned (.multPruned) (.noCliqueComp)), (3, .pruned (.multPruned) (.noCliqueComp)), (4, .pruned (.multPruned) (.noCliqueComp)), (6, .ordinaryDirect [0, 1, 2, 6, 7, 8] [0, 3, 12, 15]), (8, .pruned (.multPruned) (.multPruned)), (12, .pruned (.noClique (.colorBound [73746, 147492, 262208, 4719744, 9439488])) (.noAdmissibleLead (.colorBound [73746, 147492, 262208, 4719744, 9439488])))]),
  (60, none, [(2, .pruned (.multPruned) (.noClique (.colorBound [34, 1028, 2176, 4096, 139264, 4210688, 8912896]))), (3, .pruned (.multPruned) (.multPruned)), (4, .ordinaryDirect [0, 3, 6, 9] [0, 1, 2, 12, 13, 14]), (6, .pruned (.noClique (.colorBound [98328, 1311040, 2097664])) (.multPruned)), (8, .pruned (.multPruned) (.multPruned)), (12, .pruned (.noCliquePrev) (.multPruned))]),
  (61, (some (6, .colorBound [1028, 4096, 4210688])), [(2, .pruned (.multPruned) (.noCliqueComp)), (3, .pruned (.multPruned) (.multPruned)), (4, .pruned (.multPruned) (.noCliqueComp)), (6, .ordinaryDirect [0, 1, 4, 5, 8, 9] [0, 2, 12, 14]), (8, .pruned (.multPruned) (.multPruned)), (12, .pruned (.noClique (.colorBound [40970, 327760, 655520, 1048832, 10488320])) (.multPruned))]),
  (62, (some (6, .colorBound [2210, 4096, 9052160])), [(2, .pruned (.multPruned) (.noCliqueComp)), (3, .pruned (.multPruned) (.multPruned)), (4, .pruned (.multPruned) (.noCliqueComp)), (6, .ordinaryDirect [0, 2, 4, 6, 8, 10] [0, 1, 12, 13]), (8, .pruned (.multPruned) (.multPruned)), (12, .pruned (.noClique (.colorBound [49164, 2163216, 262208, 1048832, 4195328])) (.multPruned))]),
  (63, (some (4, .colorBound [4096])), [(2, .pruned (.multPruned) (.noCliqueComp)), (3, .pruned (.multPruned) (.noCliqueComp)), (4, .pruned (.multPruned) (.noCliqueComp)), (6, .pruned (.noAdmissibleLead (.colorBound [4096])) (.noCliqueComp)), (8, .pruned (.multPruned) (.multPruned)), (12, .ordinaryDirect [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] [0, 12])])
]

private theorem cert_n24_s1_ok :
    checkOrderRangeCerts 24 32 64 entries_n24_s1 residuals_n24_s1 = true := by
  decide +kernel

def residuals_n24 : List (Nat × Nat) :=
  residuals_n24_s0 ++ residuals_n24_s1

theorem order_24_classified {mask p q : Nat} {T : Finset (Nat × Nat)}
    (hle : mask ≤ complementMask 24 mask) (hp : 0 < p) (hq : 0 < q)
    (hreal : RealizesDivisorGraph 24 mask p q T)
    (hprune : PruningHyp 24 mask p q ∨ PruningHyp 24 (complementMask 24 mask) q p) :
    (∀ k, (shortCells k T).card ≤ k) ∨ (mask, p) ∈ residuals_n24 := by
  have hpq : p * q = 24 := hreal.prod_eq
  have hlt_half := mask_lt_half_of_le_complement hle hprune
  have hlt_tot : mask < 64 := by
    have hval : allClassesMask 24 / 2 + 1 = 64 := by decide
    omega
  by_cases hp1 : p = 1
  · subst hp1; have hq24 : q = 24 := by omega
    subst hq24; exact Or.inl (trivial_p_one_triangle_le hreal hprune)
  · by_cases hpn : p = 24
    · subst hpn; have hq1 : q = 1 := by nlinarith
      subst hq1; exact Or.inl (trivial_p_n_triangle_le hreal hprune)
    · have hp_gt : 1 < p := by omega
      have hp_lt : p < 24 := by
        have : p ≤ 24 := by rw [← hpq]; exact Nat.le_mul_of_pos_right p hq
        omega
      by_cases h0 : mask < 32
      · rcases checkOrderRangeCerts_sound cert_n24_s0_ok (Nat.zero_le mask) h0 hp_gt hp_lt hreal hprune with h | hr
        · exact Or.inl h
        · exact Or.inr (by simp [residuals_n24, hr])
      · 
        rcases checkOrderRangeCerts_sound cert_n24_s1_ok (Nat.le_of_not_lt h0) hlt_tot hp_gt hp_lt hreal hprune with h | hr
        · exact Or.inl h
        · exact Or.inr (by simp [residuals_n24, hr])

def residuals_n25 : List (Nat × Nat) := []

noncomputable def entries_n25 : OrderEntries := [
  (0, none, [(5, .pruned (.noClique (.colorBound [])) (.noAdmissibleLead (.colorBound [])))]),
  (1, none, [(5, .ordinaryDirect [0, 1, 2, 3, 4] [0, 5, 10, 15, 20])])
]

private theorem cert_n25_ok :
    checkOrderCerts 25 entries_n25 residuals_n25 = true := by
  decide +kernel

theorem order_25_classified {mask p q : Nat} {T : Finset (Nat × Nat)}
    (hle : mask ≤ complementMask 25 mask) (hp : 0 < p) (hq : 0 < q)
    (hreal : RealizesDivisorGraph 25 mask p q T)
    (hprune : PruningHyp 25 mask p q ∨ PruningHyp 25 (complementMask 25 mask) q p) :
    (∀ k, (shortCells k T).card ≤ k) ∨ (mask, p) ∈ residuals_n25 :=
  checkOrderCerts_sound cert_n25_ok hle hp hq hreal hprune

def residuals_n26 : List (Nat × Nat) := []

noncomputable def entries_n26 : OrderEntries := [
  (0, none, [(2, .pruned (.noClique (.colorBound [])) (.multPruned)), (13, .pruned (.noCliquePrev) (.multPruned))]),
  (1, none, [(2, .ordinaryDirect [0, 1] [0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24]), (13, .pruned (.multPruned) (.multPruned))]),
  (2, none, [(2, .pruned (.multPruned) (.multPruned)), (13, .ordinaryDirect [0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24] [0, 1])]),
  (3, none, [(2, .pruned (.multPruned) (.multPruned)), (13, .ordinaryDirect [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] [0, 13])])
]

private theorem cert_n26_ok :
    checkOrderCerts 26 entries_n26 residuals_n26 = true := by
  decide +kernel

theorem order_26_classified {mask p q : Nat} {T : Finset (Nat × Nat)}
    (hle : mask ≤ complementMask 26 mask) (hp : 0 < p) (hq : 0 < q)
    (hreal : RealizesDivisorGraph 26 mask p q T)
    (hprune : PruningHyp 26 mask p q ∨ PruningHyp 26 (complementMask 26 mask) q p) :
    (∀ k, (shortCells k T).card ≤ k) ∨ (mask, p) ∈ residuals_n26 :=
  checkOrderCerts_sound cert_n26_ok hle hp hq hreal hprune

def residuals_n27 : List (Nat × Nat) := []

noncomputable def entries_n27 : OrderEntries := [
  (0, none, [(3, .pruned (.noClique (.colorBound [])) (.noAdmissibleLead (.colorBound []))), (9, .pruned (.noCliquePrev) (.noAdmissibleLead (.colorBound [])))]),
  (1, none, [(3, .ordinaryDirect [0, 1, 2] [0, 3, 6, 9, 12, 15, 18, 21, 24]), (9, .pruned (.noClique (.colorBound [38347922, 76695844])) (.noAdmissibleLead (.colorBound [38347922, 76695844])))]),
  (2, none, [(3, .ordinaryDirect [0, 3, 6] [0, 1, 2, 9, 10, 11, 18, 19, 20]), (9, .pruned (.noClique (.colorBound [2101256, 16810048])) (.noAdmissibleLead (.colorBound [2101256, 16810048])))]),
  (3, none, [(3, .pruned (.noAdmissibleLead (.colorBound [512, 262144])) (.noClique (.colorBound [512, 262144]))), (9, .ordinaryDirect [0, 1, 2, 3, 4, 5, 6, 7, 8] [0, 9, 18])])
]

private theorem cert_n27_ok :
    checkOrderCerts 27 entries_n27 residuals_n27 = true := by
  decide +kernel

theorem order_27_classified {mask p q : Nat} {T : Finset (Nat × Nat)}
    (hle : mask ≤ complementMask 27 mask) (hp : 0 < p) (hq : 0 < q)
    (hreal : RealizesDivisorGraph 27 mask p q T)
    (hprune : PruningHyp 27 mask p q ∨ PruningHyp 27 (complementMask 27 mask) q p) :
    (∀ k, (shortCells k T).card ≤ k) ∨ (mask, p) ∈ residuals_n27 :=
  checkOrderCerts_sound cert_n27_ok hle hp hq hreal hprune

def residuals_n28 : List (Nat × Nat) := []

noncomputable def entries_n28 : OrderEntries := [
  (0, none, [(2, .pruned (.noClique (.colorBound [])) (.noAdmissibleLead (.colorBound []))), (4, .pruned (.noCliquePrev) (.multPruned)), (7, .pruned (.noCliquePrev) (.multPruned)), (14, .pruned (.noCliquePrev) (.multPruned))]),
  (1, none, [(2, .ordinaryDirect [0, 1] [0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26]), (4, .pruned (.multPruned) (.multPruned)), (7, .pruned (.multPruned) (.multPruned)), (14, .pruned (.noClique (.colorBound [176859690])) (.multPruned))]),
  (2, none, [(2, .ordinaryDirect [0, 2] [0, 1, 4, 5, 8, 9, 12, 13, 16, 17, 20, 21, 24, 25]), (4, .pruned (.multPruned) (.multPruned)), (7, .pruned (.multPruned) (.multPruned)), (14, .pruned (.noClique (.colorBound [71566404])) (.multPruned))]),
  (3, none, [(2, .pruned (.multPruned) (.noClique (.colorBound [144, 16640, 2101248, 65536, 1048576, 16777216]))), (4, .ordinaryDirect [0, 1, 2, 3] [0, 4, 8, 12, 16, 20, 24]), (7, .pruned (.multPruned) (.multPruned)), (14, .pruned (.noClique (.colorBound [33694242, 71566404, 143165448])) (.multPruned))]),
  (4, none, [(2, .pruned (.multPruned) (.noClique (.colorBound [35791394, 71582788, 143165576]))), (4, .pruned (.multPruned) (.multPruned)), (7, .ordinaryDirect [0, 4, 8, 12, 16, 20, 24] [0, 1, 2, 3]), (14, .pruned (.noClique (.colorBound [16, 256, 4096, 65536, 1048576, 16777216])) (.noAdmissibleLead (.colorBound [16, 256, 4096, 65536, 1048576, 16777216])))]),
  (5, none, [(2, .pruned (.multPruned) (.noClique (.colorBound [71566532, 16384, 2097152]))), (4, .pruned (.multPruned) (.multPruned)), (7, .pruned (.multPruned) (.noPairClique 2 (.colorBound []))), (14, .pruned (.noClique (.colorBound [10, 33556496, 528416, 33024, 8454656, 135274496, 16908288])) (.noAdmissibleLead (.colorBound [10, 33556496, 528416, 33024, 8454656, 135274496, 16908288])))]),
  (6, none, [(2, .pruned (.multPruned) (.noClique (.colorBound [10922, 16384, 178946048]))), (4, .pruned (.multPruned) (.multPruned)), (7, .ordinaryDirect [0, 2, 4, 6, 8, 10, 12] [0, 1, 14, 15]), (14, .pruned (.noClique (.colorBound [65540, 262160, 1048640, 4194560, 16778240, 67112960])) (.noAdmissibleLead (.colorBound [65540, 262160, 1048640, 4194560, 16778240, 67112960])))]),
  (7, none, [(2, .pruned (.multPruned) (.noClique (.colorBound [128, 16384, 2097152]))), (4, .pruned (.multPruned) (.multPruned)), (7, .ordinaryDirect [0, 1, 2, 3, 4, 5, 6] [0, 7, 14, 21]), (14, .pruned (.noClique (.colorBound [4227330, 8454660, 16909320, 33818640, 67637280, 135274560])) (.noAdmissibleLead (.colorBound [4227330, 8454660, 16909320, 33818640, 67637280, 135274560])))]),
  (8, none, [(2, .ordinaryDirect [0, 7] [0, 1, 2, 3, 4, 5, 6, 14, 15, 16, 17, 18, 19, 20]), (4, .pruned (.noClique (.colorBound [2097280])) (.multPruned)), (7, .pruned (.multPruned) (.multPruned)), (14, .pruned (.noCliquePrev) (.multPruned))]),
  (9, none, [(2, .ordinaryDirect [0, 1] [0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26]), (4, .pruned (.noClique (.colorBound [178956970])) (.multPruned)), (7, .pruned (.multPruned) (.multPruned)), (14, .pruned (.noCliquePrev) (.multPruned))]),
  (10, none, [(2, .pruned (.multPruned) (.noClique (.colorBound [10, 2064, 4128, 16640, 33280, 532480, 8454144, 16908288, 135266304, 33554432]))), (4, .pruned (.multPruned) (.multPruned)), (7, .pruned (.multPruned) (.multPruned)), (14, .pruned (.noClique (.colorBound [73663684])) (.multPruned))]),
  (11, none, [(2, .pruned (.multPruned) (.noClique (.colorBound [16400, 256, 4096, 65536, 1048576, 16777216]))), (4, .ordinaryDirect [0, 1, 2, 3] [0, 4, 8, 12, 16, 20, 24]), (7, .pruned (.multPruned) (.multPruned)), (14, .pruned (.noClique (.colorBound [35791394, 71566404, 143165576])) (.multPruned))]),
  (12, none, [(2, .pruned (.multPruned) (.noClique (.colorBound [33694242, 71582788, 143165448]))), (4, .pruned (.multPruned) (.multPruned)), (7, .ordinaryDirect [0, 4, 8, 12, 16, 20, 24] [0, 1, 2, 3]), (14, .pruned (.noClique (.colorBound [2097296, 256, 4096, 65536, 1048576, 16777216])) (.multPruned))]),
  (13, (some (4, .colorBound [71582788])), [(2, .pruned (.multPruned) (.noCliqueComp)), (4, .pruned (.multPruned) (.multPruned)), (7, .pruned (.multPruned) (.noCliqueComp)), (14, .ordinaryDirect [0, 1, 4, 5, 8, 9, 12, 13, 16, 17, 20, 21, 24, 25] [0, 2])]),
  (14, none, [(2, .pruned (.multPruned) (.noClique (.colorBound [10794, 16384, 176848896]))), (4, .pruned (.multPruned) (.multPruned)), (7, .ordinaryDirect [0, 2, 4, 6, 8, 10, 12] [0, 1, 14, 15]), (14, .pruned (.noClique (.colorBound [2162820, 262160, 1048640, 4194560, 16778240, 67112960])) (.multPruned))]),
  (15, (some (4, .colorBound [16384])), [(2, .pruned (.multPruned) (.noCliqueComp)), (4, .pruned (.multPruned) (.multPruned)), (7, .pruned (.multPruned) (.noCliqueComp)), (14, .ordinaryDirect [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] [0, 14])])
]

private theorem cert_n28_ok :
    checkOrderCerts 28 entries_n28 residuals_n28 = true := by
  decide +kernel

theorem order_28_classified {mask p q : Nat} {T : Finset (Nat × Nat)}
    (hle : mask ≤ complementMask 28 mask) (hp : 0 < p) (hq : 0 < q)
    (hreal : RealizesDivisorGraph 28 mask p q T)
    (hprune : PruningHyp 28 mask p q ∨ PruningHyp 28 (complementMask 28 mask) q p) :
    (∀ k, (shortCells k T).card ≤ k) ∨ (mask, p) ∈ residuals_n28 :=
  checkOrderCerts_sound cert_n28_ok hle hp hq hreal hprune

def residuals_n29 : List (Nat × Nat) := []

noncomputable def entries_n29 : OrderEntries := []

private theorem cert_n29_ok :
    checkOrderCerts 29 entries_n29 residuals_n29 = true := by
  decide +kernel

theorem order_29_classified {mask p q : Nat} {T : Finset (Nat × Nat)}
    (hle : mask ≤ complementMask 29 mask) (hp : 0 < p) (hq : 0 < q)
    (hreal : RealizesDivisorGraph 29 mask p q T)
    (hprune : PruningHyp 29 mask p q ∨ PruningHyp 29 (complementMask 29 mask) q p) :
    (∀ k, (shortCells k T).card ≤ k) ∨ (mask, p) ∈ residuals_n29 :=
  checkOrderCerts_sound cert_n29_ok hle hp hq hreal hprune

def residuals_n30_s0 : List (Nat × Nat) := [(22, 5)]

noncomputable def entries_n30_s0 : OrderEntries := [
  (0, none, [(2, .pruned (.noClique (.colorBound [])) (.multPruned)), (3, .pruned (.noCliquePrev) (.multPruned)), (5, .pruned (.noCliquePrev) (.multPruned)), (6, .pruned (.noCliquePrev) (.multPruned)), (10, .pruned (.noCliquePrev) (.multPruned)), (15, .pruned (.noCliquePrev) (.multPruned))]),
  (1, none, [(2, .ordinaryDirect [0, 1] [0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28]), (3, .pruned (.multPruned) (.multPruned)), (5, .pruned (.multPruned) (.multPruned)), (6, .pruned (.multPruned) (.multPruned)), (10, .pruned (.multPruned) (.multPruned)), (15, .pruned (.multPruned) (.multPruned))]),
  (2, none, [(2, .pruned (.multPruned) (.multPruned)), (3, .ordinaryDirect [0, 2, 4] [0, 1, 6, 7, 12, 13, 18, 19, 24, 25]), (5, .pruned (.multPruned) (.multPruned)), (6, .pruned (.multPruned) (.multPruned)), (10, .pruned (.multPruned) (.multPruned)), (15, .pruned (.noClique (.colorBound [67125508, 272695312])) (.multPruned))]),
  (3, none, [(2, .pruned (.multPruned) (.multPruned)), (3, .ordinaryDirect [0, 1, 2] [0, 3, 6, 9, 12, 15, 18, 21, 24, 27]), (5, .pruned (.multPruned) (.multPruned)), (6, .pruned (.multPruned) (.multPruned)), (10, .pruned (.multPruned) (.multPruned)), (15, .pruned (.noClique (.colorBound [273227922, 612518148])) (.multPruned))]),
  (4, none, [(2, .ordinaryDirect [0, 3] [0, 1, 2, 6, 7, 8, 12, 13, 14, 18, 19, 20, 24, 25, 26]), (3, .pruned (.multPruned) (.multPruned)), (5, .pruned (.multPruned) (.multPruned)), (6, .pruned (.multPruned) (.multPruned)), (10, .pruned (.noClique (.colorBound [136315400])) (.multPruned)), (15, .pruned (.multPruned) (.multPruned))]),
  (5, none, [(2, .ordinaryDirect [0, 1] [0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28]), (3, .pruned (.multPruned) (.multPruned)), (5, .pruned (.multPruned) (.multPruned)), (6, .pruned (.multPruned) (.multPruned)), (10, .pruned (.noClique (.colorBound [682240650])) (.multPruned)), (15, .pruned (.multPruned) (.multPruned))]),
  (6, none, [(2, .pruned (.multPruned) (.multPruned)), (3, .ordinaryDirect [0, 2, 4] [0, 1, 6, 7, 12, 13, 18, 19, 24, 25]), (5, .pruned (.multPruned) (.multPruned)), (6, .pruned (.multPruned) (.multPruned)), (10, .pruned (.multPruned) (.multPruned)), (15, .pruned (.multPruned) (.multPruned))]),
  (7, none, [(2, .pruned (.multPruned) (.multPruned)), (3, .pruned (.multPruned) (.multPruned)), (5, .ordinaryDirect [0, 1, 2, 3, 4] [0, 5, 10, 15, 20, 25]), (6, .pruned (.multPruned) (.multPruned)), (10, .pruned (.multPruned) (.multPruned)), (15, .pruned (.multPruned) (.multPruned))]),
  (8, none, [(2, .ordinaryDirect [0, 5] [0, 1, 2, 3, 4, 10, 11, 12, 13, 14, 20, 21, 22, 23, 24]), (3, .pruned (.multPruned) (.multPruned)), (5, .pruned (.multPruned) (.multPruned)), (6, .pruned (.noClique (.colorBound [33554464])) (.multPruned)), (10, .pruned (.multPruned) (.multPruned)), (15, .pruned (.multPruned) (.multPruned))]),
  (9, none, [(2, .ordinaryDirect [0, 1] [0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28]), (3, .pruned (.multPruned) (.multPruned)), (5, .pruned (.multPruned) (.multPruned)), (6, .pruned (.noClique (.colorBound [579479714])) (.multPruned)), (10, .pruned (.multPruned) (.multPruned)), (15, .pruned (.multPruned) (.multPruned))]),
  (10, none, [(2, .pruned (.multPruned) (.multPruned)), (3, .pruned (.multPruned) (.multPruned)), (5, .pruned (.multPruned) (.multPruned)), (6, .pruned (.multPruned) (.multPruned)), (10, .pruned (.multPruned) (.multPruned)), (15, .pruned (.multPruned) (.multPruned))]),
  (11, none, [(2, .pruned (.multPruned) (.multPruned)), (3, .ordinaryDirect [0, 1, 2] [0, 3, 6, 9, 12, 15, 18, 21, 24, 27]), (5, .pruned (.multPruned) (.multPruned)), (6, .pruned (.multPruned) (.multPruned)), (10, .pruned (.multPruned) (.multPruned)), (15, .pruned (.multPruned) (.multPruned))]),
  (12, none, [(2, .pruned (.multPruned) (.multPruned)), (3, .pruned (.multPruned) (.multPruned)), (5, .pruned (.multPruned) (.multPruned)), (6, .pruned (.multPruned) (.multPruned)), (10, .pruned (.multPruned) (.multPruned)), (15, .pruned (.multPruned) (.multPruned))]),
  (13, none, [(2, .ordinaryDirect [0, 1] [0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28]), (3, .pruned (.multPruned) (.multPruned)), (5, .pruned (.multPruned) (.multPruned)), (6, .pruned (.multPruned) (.multPruned)), (10, .pruned (.multPruned) (.multPruned)), (15, .pruned (.multPruned) (.multPruned))]),
  (14, none, [(2, .pruned (.multPruned) (.multPruned)), (3, .pruned (.multPruned) (.multPruned)), (5, .pruned (.multPruned) (.multPruned)), (6, .pruned (.multPruned) (.multPruned)), (10, .pruned (.multPruned) (.multPruned)), (15, .pruned (.multPruned) (.multPruned))]),
  (15, none, [(2, .pruned (.multPruned) (.multPruned)), (3, .pruned (.multPruned) (.multPruned)), (5, .pruned (.multPruned) (.multPruned)), (6, .ordinaryDirect [0, 1, 2, 3, 4, 5] [0, 6, 12, 18, 24]), (10, .pruned (.multPruned) (.multPruned)), (15, .pruned (.multPruned) (.multPruned))]),
  (16, none, [(2, .pruned (.multPruned) (.multPruned)), (3, .pruned (.multPruned) (.multPruned)), (5, .ordinaryDirect [0, 6, 12, 18, 24] [0, 1, 2, 3, 4, 5]), (6, .pruned (.multPruned) (.multPruned)), (10, .pruned (.noClique (.colorBound [64, 4096, 262144, 16777216])) (.multPruned)), (15, .pruned (.noCliquePrev) (.multPruned))]),
  (17, none, [(2, .pruned (.multPruned) (.multPruned)), (3, .pruned (.multPruned) (.multPruned)), (5, .pruned (.multPruned) (.noPairClique 2 (.colorBound [272695344, 134218752]))), (6, .pruned (.multPruned) (.multPruned)), (10, .pruned (.multPruned) (.multPruned)), (15, .pruned (.multPruned) (.multPruned))]),
  (18, none, [(2, .pruned (.multPruned) (.multPruned)), (3, .pruned (.multPruned) (.multPruned)), (5, .ordinaryDirect [0, 2, 4, 6, 8] [0, 1, 10, 11, 20, 21]), (6, .pruned (.multPruned) (.multPruned)), (10, .pruned (.noClique (.colorBound [4198404, 16793616, 67174464, 268697856])) (.multPruned)), (15, .pruned (.noCliquePrev) (.multPruned))]),
  (19, none, [(2, .pruned (.multPruned) (.multPruned)), (3, .pruned (.multPruned) (.multPruned)), (5, .pruned (.multPruned) (.noPairClique 3 (.colorBound []))), (6, .pruned (.multPruned) (.multPruned)), (10, .pruned (.multPruned) (.multPruned)), (15, .pruned (.noClique (.colorBound [18, 4329604, 67176512, 277094656, 554188800])) (.multPruned))]),
  (20, none, [(2, .pruned (.multPruned) (.multPruned)), (3, .pruned (.multPruned) (.multPruned)), (5, .ordinaryDirect [0, 3, 6, 9, 12] [0, 1, 2, 15, 16, 17]), (6, .pruned (.multPruned) (.multPruned)), (10, .pruned (.noClique (.colorBound [262152, 2097216, 16777728, 134221824])) (.multPruned)), (15, .pruned (.noCliquePrev) (.multPruned))]),
  (21, none, [(2, .pruned (.multPruned) (.multPruned)), (3, .pruned (.multPruned) (.multPruned)), (5, .pruned (.multPruned) (.noPairClique 2 (.colorBound [272696336]))), (6, .pruned (.multPruned) (.multPruned)), (10, .pruned (.noClique (.colorBound [2058, 2097216, 131712, 134221824, 8658944, 554172416])) (.multPruned)), (15, .pruned (.multPruned) (.multPruned))]),
  (22, none, [(2, .pruned (.multPruned) (.multPruned)), (3, .pruned (.multPruned) (.multPruned)), (5, .residual), (6, .pruned (.multPruned) (.multPruned)), (10, .pruned (.noClique (.colorBound [4194316, 16794128, 69271616, 268697856, 134221824])) (.multPruned)), (15, .pruned (.noCliquePrev) (.multPruned))]),
  (23, none, [(2, .pruned (.multPruned) (.multPruned)), (3, .pruned (.multPruned) (.multPruned)), (5, .ordinaryDirect [0, 1, 2, 3, 4] [0, 5, 10, 15, 20, 25]), (6, .pruned (.multPruned) (.multPruned)), (10, .pruned (.noClique (.colorBound [69273666, 138547332, 277094664, 554189328])) (.multPruned)), (15, .pruned (.noCliquePrev) (.multPruned))]),
  (24, none, [(2, .pruned (.multPruned) (.multPruned)), (3, .pruned (.multPruned) (.multPruned)), (5, .pruned (.multPruned) (.multPruned)), (6, .pruned (.multPruned) (.multPruned)), (10, .pruned (.multPruned) (.multPruned)), (15, .pruned (.multPruned) (.multPruned))]),
  (25, none, [(2, .pruned (.multPruned) (.multPruned)), (3, .pruned (.multPruned) (.multPruned)), (5, .pruned (.multPruned) (.noClique (.colorBound [204522252, 272696336]))), (6, .pruned (.multPruned) (.multPruned)), (10, .ordinaryDirect [0, 1, 6, 7, 12, 13, 18, 19, 24, 25] [0, 2, 4]), (15, .pruned (.multPruned) (.multPruned))]),
  (26, none, [(2, .pruned (.multPruned) (.multPruned)), (3, .pruned (.multPruned) (.multPruned)), (5, .ordinaryDirect [0, 2, 4, 6, 8] [0, 1, 10, 11, 20, 21]), (6, .pruned (.multPruned) (.multPruned)), (10, .pruned (.multPruned) (.multPruned)), (15, .pruned (.multPruned) (.multPruned))]),
  (27, none, [(2, .pruned (.multPruned) (.multPruned)), (3, .pruned (.multPruned) (.multPruned)), (5, .pruned (.multPruned) (.noClique (.colorBound [136349192, 1048576]))), (6, .pruned (.multPruned) (.multPruned)), (10, .pruned (.multPruned) (.multPruned)), (15, .pruned (.multPruned) (.multPruned))]),
  (28, none, [(2, .pruned (.multPruned) (.multPruned)), (3, .pruned (.multPruned) (.multPruned)), (5, .ordinaryDirect [0, 3, 6, 9, 12] [0, 1, 2, 15, 16, 17]), (6, .pruned (.multPruned) (.multPruned)), (10, .pruned (.multPruned) (.multPruned)), (15, .pruned (.multPruned) (.multPruned))]),
  (29, none, [(2, .pruned (.multPruned) (.multPruned)), (3, .pruned (.multPruned) (.multPruned)), (5, .pruned (.multPruned) (.noClique (.colorBound [68206852, 272696336]))), (6, .pruned (.multPruned) (.multPruned)), (10, .ordinaryDirect [0, 1, 6, 7, 12, 13, 18, 19, 24, 25] [0, 2, 4]), (15, .pruned (.multPruned) (.multPruned))]),
  (30, none, [(2, .pruned (.multPruned) (.multPruned)), (3, .pruned (.multPruned) (.multPruned)), (5, .pruned (.multPruned) (.multPruned)), (6, .pruned (.multPruned) (.multPruned)), (10, .pruned (.multPruned) (.multPruned)), (15, .pruned (.multPruned) (.multPruned))]),
  (31, none, [(2, .pruned (.multPruned) (.multPruned)), (3, .pruned (.multPruned) (.multPruned)), (5, .pruned (.multPruned) (.noClique (.colorBound [33792, 1048576]))), (6, .pruned (.multPruned) (.multPruned)), (10, .ordinaryDirect [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] [0, 10, 20]), (15, .pruned (.multPruned) (.multPruned))])
]

private theorem cert_n30_s0_ok :
    checkOrderRangeCerts 30 0 32 entries_n30_s0 residuals_n30_s0 = true := by
  decide +kernel

def residuals_n30_s1 : List (Nat × Nat) := [(42, 3), (51, 15)]

noncomputable def entries_n30_s1 : OrderEntries := [
  (32, none, [(2, .pruned (.multPruned) (.multPruned)), (3, .ordinaryDirect [0, 10, 20] [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]), (5, .pruned (.multPruned) (.multPruned)), (6, .pruned (.noClique (.colorBound [1024, 1048576])) (.multPruned)), (10, .pruned (.multPruned) (.multPruned)), (15, .pruned (.noCliquePrev) (.multPruned))]),
  (33, none, [(2, .pruned (.multPruned) (.multPruned)), (3, .pruned (.multPruned) (.noPairClique 2 (.colorBound [16777264, 67174464, 268697856, 134234112]))), (5, .pruned (.multPruned) (.multPruned)), (6, .pruned (.multPruned) (.multPruned)), (10, .pruned (.multPruned) (.multPruned)), (15, .pruned (.multPruned) (.multPruned))]),
  (34, none, [(2, .pruned (.multPruned) (.multPruned)), (3, .ordinaryDirect [0, 2, 4] [0, 1, 6, 7, 12, 13, 18, 19, 24, 25]), (5, .pruned (.multPruned) (.multPruned)), (6, .pruned (.noClique (.colorBound [68174084, 272696336])) (.multPruned)), (10, .pruned (.multPruned) (.multPruned)), (15, .pruned (.noCliquePrev) (.multPruned))]),
  (35, none, [(2, .pruned (.multPruned) (.multPruned)), (3, .ordinaryDirect [0, 1, 2] [0, 3, 6, 9, 12, 15, 18, 21, 24, 27]), (5, .pruned (.multPruned) (.multPruned)), (6, .pruned (.multPruned) (.multPruned)), (10, .pruned (.multPruned) (.multPruned)), (15, .pruned (.noClique (.colorBound [273228946, 613566724])) (.multPruned))]),
  (36, none, [(2, .pruned (.multPruned) (.multPruned)), (3, .pruned (.multPruned) (.multPruned)), (5, .pruned (.multPruned) (.multPruned)), (6, .pruned (.multPruned) (.multPruned)), (10, .pruned (.multPruned) (.multPruned)), (15, .pruned (.multPruned) (.multPruned))]),
  (37, none, [(2, .pruned (.multPruned) (.multPruned)), (3, .pruned (.multPruned) (.noClique (.colorBound [37785636, 16793616, 67174464, 268697856]))), (5, .pruned (.multPruned) (.multPruned)), (6, .ordinaryDirect [0, 1, 10, 11, 20, 21] [0, 2, 4, 6, 8]), (10, .pruned (.multPruned) (.multPruned)), (15, .pruned (.multPruned) (.multPruned))]),
  (38, none, [(2, .pruned (.multPruned) (.multPruned)), (3, .ordinaryDirect [0, 2, 4] [0, 1, 6, 7, 12, 13, 18, 19, 24, 25]), (5, .pruned (.multPruned) (.multPruned)), (6, .pruned (.multPruned) (.multPruned)), (10, .pruned (.multPruned) (.multPruned)), (15, .pruned (.multPruned) (.multPruned))]),
  (39, none, [(2, .pruned (.multPruned) (.multPruned)), (3, .pruned (.multPruned) (.noClique (.colorBound [33587296, 4096, 262144, 16777216]))), (5, .pruned (.multPruned) (.multPruned)), (6, .pruned (.multPruned) (.multPruned)), (10, .pruned (.multPruned) (.multPruned)), (15, .pruned (.multPruned) (.multPruned))]),
  (40, none, [(2, .pruned (.multPruned) (.multPruned)), (3, .ordinaryDirect [0, 5, 10] [0, 1, 2, 3, 4, 15, 16, 17, 18, 19]), (5, .pruned (.multPruned) (.multPruned)), (6, .pruned (.noClique (.colorBound [1048608, 33555456])) (.multPruned)), (10, .pruned (.multPruned) (.multPruned)), (15, .pruned (.noCliquePrev) (.multPruned))]),
  (41, none, [(2, .pruned (.multPruned) (.multPruned)), (3, .pruned (.multPruned) (.noPairClique 2 (.colorBound [16793616, 67174464, 268697856]))), (5, .pruned (.multPruned) (.multPruned)), (6, .pruned (.noClique (.colorBound [532642, 33555456, 546441216])) (.multPruned)), (10, .pruned (.multPruned) (.multPruned)), (15, .pruned (.multPruned) (.multPruned))]),
  (42, none, [(2, .pruned (.multPruned) (.multPruned)), (3, .residual), (5, .pruned (.multPruned) (.multPruned)), (6, .pruned (.noClique (.colorBound [68174116, 306250768])) (.multPruned)), (10, .pruned (.multPruned) (.multPruned)), (15, .pruned (.noCliquePrev) (.multPruned))]),
  (43, none, [(2, .pruned (.multPruned) (.multPruned)), (3, .ordinaryDirect [0, 1, 2] [0, 3, 6, 9, 12, 15, 18, 21, 24, 27]), (5, .pruned (.multPruned) (.multPruned)), (6, .pruned (.noClique (.colorBound [306783378, 613566756])) (.multPruned)), (10, .pruned (.multPruned) (.multPruned)), (15, .pruned (.noCliquePrev) (.multPruned))]),
  (44, none, [(2, .pruned (.multPruned) (.multPruned)), (3, .pruned (.multPruned) (.multPruned)), (5, .pruned (.multPruned) (.multPruned)), (6, .pruned (.multPruned) (.multPruned)), (10, .pruned (.multPruned) (.multPruned)), (15, .pruned (.multPruned) (.multPruned))]),
  (45, none, [(2, .pruned (.multPruned) (.multPruned)), (3, .pruned (.multPruned) (.noClique (.colorBound [4231172, 16793616, 67174464, 268697856]))), (5, .pruned (.multPruned) (.multPruned)), (6, .ordinaryDirect [0, 1, 10, 11, 20, 21] [0, 2, 4, 6, 8]), (10, .pruned (.multPruned) (.multPruned)), (15, .pruned (.multPruned) (.multPruned))]),
  (46, none, [(2, .pruned (.multPruned) (.multPruned)), (3, .pruned (.multPruned) (.multPruned)), (5, .pruned (.multPruned) (.multPruned)), (6, .pruned (.multPruned) (.multPruned)), (10, .pruned (.multPruned) (.multPruned)), (15, .pruned (.multPruned) (.multPruned))]),
  (47, none, [(2, .pruned (.multPruned) (.multPruned)), (3, .pruned (.multPruned) (.noClique (.colorBound [32832, 4096, 262144, 16777216]))), (5, .pruned (.multPruned) (.multPruned)), (6, .ordinaryDirect [0, 1, 2, 3, 4, 5] [0, 6, 12, 18, 24]), (10, .pruned (.multPruned) (.multPruned)), (15, .pruned (.multPruned) (.multPruned))]),
  (48, none, [(2, .pruned (.multPruned) (.multPruned)), (3, .pruned (.multPruned) (.multPruned)), (5, .ordinaryDirect [0, 6, 12, 18, 24] [0, 1, 2, 3, 4, 5]), (6, .pruned (.multPruned) (.multPruned)), (10, .pruned (.multPruned) (.multPruned)), (15, .pruned (.noClique (.colorBound [1088, 1052672, 262144, 16777216])) (.multPruned))]),
  (49, none, [(2, .pruned (.multPruned) (.multPruned)), (3, .pruned (.multPruned) (.multPruned)), (5, .pruned (.multPruned) (.multPruned)), (6, .pruned (.multPruned) (.multPruned)), (10, .pruned (.multPruned) (.multPruned)), (15, .pruned (.multPruned) (.multPruned))]),
  (50, (some (6, .colorBound [715827882])), [(2, .pruned (.multPruned) (.multPruned)), (3, .pruned (.multPruned) (.noCliqueComp)), (5, .pruned (.multPruned) (.noCliqueComp)), (6, .pruned (.multPruned) (.multPruned)), (10, .pruned (.multPruned) (.multPruned)), (15, .ordinaryDirect [0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28] [0, 1])]),
  (51, (some (6, .colorBound [169902632])), [(2, .pruned (.multPruned) (.multPruned)), (3, .pruned (.multPruned) (.noCliqueComp)), (5, .pruned (.multPruned) (.noCliqueComp)), (6, .pruned (.multPruned) (.multPruned)), (10, .pruned (.multPruned) (.multPruned)), (15, .residual)]),
  (52, none, [(2, .pruned (.multPruned) (.multPruned)), (3, .pruned (.multPruned) (.multPruned)), (5, .ordinaryDirect [0, 3, 6, 9, 12] [0, 1, 2, 15, 16, 17]), (6, .pruned (.multPruned) (.multPruned)), (10, .pruned (.multPruned) (.multPruned)), (15, .pruned (.noClique (.colorBound [263176, 3145792, 16777728, 134221824])) (.multPruned))]),
  (53, none, [(2, .pruned (.multPruned) (.multPruned)), (3, .pruned (.multPruned) (.multPruned)), (5, .pruned (.multPruned) (.multPruned)), (6, .pruned (.multPruned) (.multPruned)), (10, .pruned (.multPruned) (.multPruned)), (15, .pruned (.multPruned) (.multPruned))]),
  (54, none, [(2, .pruned (.multPruned) (.multPruned)), (3, .pruned (.multPruned) (.multPruned)), (5, .pruned (.multPruned) (.noClique (.colorBound [579512482]))), (6, .pruned (.multPruned) (.multPruned)), (10, .pruned (.multPruned) (.multPruned)), (15, .ordinaryDirect [0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28] [0, 1])]),
  (55, (some (6, .colorBound [33587232])), [(2, .pruned (.multPruned) (.multPruned)), (3, .pruned (.multPruned) (.noCliqueComp)), (5, .pruned (.multPruned) (.noCliqueComp)), (6, .pruned (.multPruned) (.multPruned)), (10, .pruned (.multPruned) (.multPruned)), (15, .ordinaryDirect [0, 1, 2, 3, 4, 10, 11, 12, 13, 14, 20, 21, 22, 23, 24] [0, 5])]),
  (56, none, [(2, .pruned (.multPruned) (.multPruned)), (3, .pruned (.multPruned) (.multPruned)), (5, .pruned (.multPruned) (.multPruned)), (6, .pruned (.multPruned) (.multPruned)), (10, .pruned (.multPruned) (.multPruned)), (15, .pruned (.noClique (.colorBound [1048672, 33559552, 262144, 16777216])) (.multPruned))]),
  (57, none, [(2, .pruned (.multPruned) (.multPruned)), (3, .pruned (.multPruned) (.multPruned)), (5, .pruned (.multPruned) (.multPruned)), (6, .pruned (.multPruned) (.multPruned)), (10, .ordinaryDirect [0, 1, 6, 7, 12, 13, 18, 19, 24, 25] [0, 2, 4]), (15, .pruned (.multPruned) (.multPruned))]),
  (58, none, [(2, .pruned (.multPruned) (.multPruned)), (3, .pruned (.multPruned) (.noClique (.colorBound [682273418]))), (5, .pruned (.multPruned) (.multPruned)), (6, .pruned (.multPruned) (.multPruned)), (10, .pruned (.multPruned) (.multPruned)), (15, .ordinaryDirect [0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28] [0, 1])]),
  (59, (some (6, .colorBound [136348168])), [(2, .pruned (.multPruned) (.multPruned)), (3, .pruned (.multPruned) (.noCliqueComp)), (5, .pruned (.multPruned) (.noCliqueComp)), (6, .pruned (.multPruned) (.multPruned)), (10, .pruned (.multPruned) (.multPruned)), (15, .ordinaryDirect [0, 1, 2, 6, 7, 8, 12, 13, 14, 18, 19, 20, 24, 25, 26] [0, 3])]),
  (60, none, [(2, .pruned (.multPruned) (.multPruned)), (3, .pruned (.multPruned) (.multPruned)), (5, .ordinaryDirect [0, 3, 6, 9, 12] [0, 1, 2, 15, 16, 17]), (6, .pruned (.multPruned) (.multPruned)), (10, .pruned (.multPruned) (.multPruned)), (15, .pruned (.noClique (.colorBound [1310760, 35652672, 16777728, 134221824])) (.multPruned))]),
  (61, none, [(2, .pruned (.multPruned) (.multPruned)), (3, .pruned (.multPruned) (.multPruned)), (5, .pruned (.multPruned) (.multPruned)), (6, .pruned (.multPruned) (.multPruned)), (10, .ordinaryDirect [0, 1, 6, 7, 12, 13, 18, 19, 24, 25] [0, 2, 4]), (15, .pruned (.multPruned) (.multPruned))]),
  (62, none, [(2, .pruned (.multPruned) (.multPruned)), (3, .pruned (.multPruned) (.multPruned)), (5, .pruned (.multPruned) (.multPruned)), (6, .pruned (.multPruned) (.multPruned)), (10, .pruned (.multPruned) (.multPruned)), (15, .ordinaryDirect [0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28] [0, 1])]),
  (63, (some (6, .colorBound [32768])), [(2, .pruned (.multPruned) (.multPruned)), (3, .pruned (.multPruned) (.noCliqueComp)), (5, .pruned (.multPruned) (.noCliqueComp)), (6, .pruned (.multPruned) (.multPruned)), (10, .pruned (.multPruned) (.multPruned)), (15, .ordinaryDirect [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] [0, 15])])
]

private theorem cert_n30_s1_ok :
    checkOrderRangeCerts 30 32 64 entries_n30_s1 residuals_n30_s1 = true := by
  decide +kernel

def residuals_n30 : List (Nat × Nat) :=
  residuals_n30_s0 ++ residuals_n30_s1

theorem order_30_classified {mask p q : Nat} {T : Finset (Nat × Nat)}
    (hle : mask ≤ complementMask 30 mask) (hp : 0 < p) (hq : 0 < q)
    (hreal : RealizesDivisorGraph 30 mask p q T)
    (hprune : PruningHyp 30 mask p q ∨ PruningHyp 30 (complementMask 30 mask) q p) :
    (∀ k, (shortCells k T).card ≤ k) ∨ (mask, p) ∈ residuals_n30 := by
  have hpq : p * q = 30 := hreal.prod_eq
  have hlt_half := mask_lt_half_of_le_complement hle hprune
  have hlt_tot : mask < 64 := by
    have hval : allClassesMask 30 / 2 + 1 = 64 := by decide
    omega
  by_cases hp1 : p = 1
  · subst hp1; have hq30 : q = 30 := by omega
    subst hq30; exact Or.inl (trivial_p_one_triangle_le hreal hprune)
  · by_cases hpn : p = 30
    · subst hpn; have hq1 : q = 1 := by nlinarith
      subst hq1; exact Or.inl (trivial_p_n_triangle_le hreal hprune)
    · have hp_gt : 1 < p := by omega
      have hp_lt : p < 30 := by
        have : p ≤ 30 := by rw [← hpq]; exact Nat.le_mul_of_pos_right p hq
        omega
      by_cases h0 : mask < 32
      · rcases checkOrderRangeCerts_sound cert_n30_s0_ok (Nat.zero_le mask) h0 hp_gt hp_lt hreal hprune with h | hr
        · exact Or.inl h
        · exact Or.inr (by simp [residuals_n30, hr])
      · 
        rcases checkOrderRangeCerts_sound cert_n30_s1_ok (Nat.le_of_not_lt h0) hlt_tot hp_gt hp_lt hreal hprune with h | hr
        · exact Or.inl h
        · exact Or.inr (by simp [residuals_n30, hr])

def residuals_n31 : List (Nat × Nat) := []

noncomputable def entries_n31 : OrderEntries := []

private theorem cert_n31_ok :
    checkOrderCerts 31 entries_n31 residuals_n31 = true := by
  decide +kernel

theorem order_31_classified {mask p q : Nat} {T : Finset (Nat × Nat)}
    (hle : mask ≤ complementMask 31 mask) (hp : 0 < p) (hq : 0 < q)
    (hreal : RealizesDivisorGraph 31 mask p q T)
    (hprune : PruningHyp 31 mask p q ∨ PruningHyp 31 (complementMask 31 mask) q p) :
    (∀ k, (shortCells k T).card ≤ k) ∨ (mask, p) ∈ residuals_n31 :=
  checkOrderCerts_sound cert_n31_ok hle hp hq hreal hprune

def residuals_n32 : List (Nat × Nat) := []

noncomputable def entries_n32 : OrderEntries := [
  (0, none, [(2, .pruned (.noClique (.colorBound [])) (.noAdmissibleLead (.colorBound []))), (4, .pruned (.noCliquePrev) (.noAdmissibleLead (.colorBound []))), (8, .pruned (.noCliquePrev) (.noAdmissibleLead (.colorBound []))), (16, .pruned (.noCliquePrev) (.noAdmissibleLead (.colorBound [])))]),
  (1, none, [(2, .ordinaryDirect [0, 1] [0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30]), (4, .pruned (.noClique (.colorBound [2863311530])) (.noAdmissibleLead (.colorBound [2863311530]))), (8, .pruned (.noCliquePrev) (.noAdmissibleLead (.colorBound [2863311530]))), (16, .pruned (.noCliquePrev) (.noAdmissibleLead (.colorBound [2863311530])))]),
  (2, none, [(2, .ordinaryDirect [0, 2] [0, 1, 4, 5, 8, 9, 12, 13, 16, 17, 20, 21, 24, 25, 28, 29]), (4, .pruned (.noClique (.colorBound [1145324612])) (.noAdmissibleLead (.colorBound [1145324612]))), (8, .pruned (.noCliquePrev) (.noAdmissibleLead (.colorBound [1145324612]))), (16, .pruned (.noCliquePrev) (.noAdmissibleLead (.colorBound [1145324612])))]),
  (3, none, [(2, .pruned (.noAdmissibleLead (.colorBound [16, 256, 4096, 65536, 1048576, 16777216, 268435456])) (.noClique (.colorBound [16, 256, 4096, 65536, 1048576, 16777216, 268435456]))), (4, .ordinaryDirect [0, 1, 2, 3] [0, 4, 8, 12, 16, 20, 24, 28]), (8, .pruned (.noClique (.colorBound [572662306, 1145324612, 2290649224])) (.noAdmissibleLead (.colorBound [572662306, 1145324612, 2290649224]))), (16, .pruned (.noCliquePrev) (.noAdmissibleLead (.colorBound [572662306, 1145324612, 2290649224])))]),
  (4, none, [(2, .ordinaryDirect [0, 4] [0, 1, 2, 3, 8, 9, 10, 11, 16, 17, 18, 19, 24, 25, 26, 27]), (4, .pruned (.noClique (.colorBound [269488144])) (.noAdmissibleLead (.colorBound [269488144]))), (8, .pruned (.noCliquePrev) (.noAdmissibleLead (.colorBound [269488144]))), (16, .pruned (.noCliquePrev) (.noAdmissibleLead (.colorBound [269488144])))]),
  (5, none, [(2, .pruned (.noAdmissibleLead (.colorBound [68, 256, 17408, 65536, 4456448, 16777216, 1140850688])) (.noClique (.colorBound [68, 256, 17408, 65536, 4456448, 16777216, 1140850688]))), (4, .ordinaryDirect [0, 1, 4, 5] [0, 2, 8, 10, 16, 18, 24, 26]), (8, .pruned (.noClique (.colorBound [168430090, 269488144, 2694881440])) (.noAdmissibleLead (.colorBound [168430090, 269488144, 2694881440]))), (16, .pruned (.noCliquePrev) (.noAdmissibleLead (.colorBound [168430090, 269488144, 2694881440])))]),
  (6, none, [(2, .pruned (.noAdmissibleLead (.colorBound [170, 256, 43520, 65536, 11141120, 16777216, 2852126720])) (.noClique (.colorBound [170, 256, 43520, 65536, 11141120, 16777216, 2852126720]))), (4, .ordinaryDirect [0, 2, 4, 6] [0, 1, 8, 9, 16, 17, 24, 25]), (8, .pruned (.noClique (.colorBound [67372036, 269488144, 1077952576])) (.noAdmissibleLead (.colorBound [67372036, 269488144, 1077952576]))), (16, .pruned (.noCliquePrev) (.noAdmissibleLead (.colorBound [67372036, 269488144, 1077952576])))]),
  (7, (some (8, .colorBound [256, 65536, 16777216])), [(2, .pruned (.noAdmissibleLead (.colorBound [256, 65536, 16777216])) (.noCliqueComp)), (4, .pruned (.noAdmissibleLead (.colorBound [256, 65536, 16777216])) (.noCliqueComp)), (8, .ordinaryDirect [0, 1, 2, 3, 4, 5, 6, 7] [0, 8, 16, 24]), (16, .pruned (.noClique (.colorBound [33686018, 67372036, 134744072, 269488144, 538976288, 1077952576, 2155905152])) (.noAdmissibleLead (.colorBound [33686018, 67372036, 134744072, 269488144, 538976288, 1077952576, 2155905152])))]),
  (8, none, [(2, .ordinaryDirect [0, 8] [0, 1, 2, 3, 4, 5, 6, 7, 16, 17, 18, 19, 20, 21, 22, 23]), (4, .pruned (.noClique (.colorBound [16777472])) (.noAdmissibleLead (.colorBound [16777472]))), (8, .pruned (.noCliquePrev) (.noAdmissibleLead (.colorBound [16777472]))), (16, .pruned (.noCliquePrev) (.noAdmissibleLead (.colorBound [16777472])))]),
  (9, none, [(2, .pruned (.noAdmissibleLead (.colorBound [1028, 4112, 16448, 65536, 67371008, 269484032, 1077936128])) (.noClique (.colorBound [1028, 4112, 16448, 65536, 67371008, 269484032, 1077936128]))), (4, .ordinaryDirect [0, 1, 8, 9] [0, 2, 4, 6, 16, 18, 20, 22]), (8, .pruned (.noClique (.colorBound [11141290, 16777472, 2852170240])) (.noAdmissibleLead (.colorBound [11141290, 16777472, 2852170240]))), (16, .pruned (.noCliquePrev) (.noAdmissibleLead (.colorBound [11141290, 16777472, 2852170240])))]),
  (10, none, [(2, .pruned (.noAdmissibleLead (.colorBound [2570, 4112, 41120, 65536, 168427520, 269484032, 2694840320])) (.noClique (.colorBound [2570, 4112, 41120, 65536, 168427520, 269484032, 2694840320]))), (4, .ordinaryDirect [0, 2, 8, 10] [0, 1, 4, 5, 16, 17, 20, 21]), (8, .pruned (.noClique (.colorBound [4456516, 16777472, 1140868096])) (.noAdmissibleLead (.colorBound [4456516, 16777472, 1140868096]))), (16, .pruned (.noCliquePrev) (.noAdmissibleLead (.colorBound [4456516, 16777472, 1140868096])))]),
  (11, (some (8, .colorBound [4112, 65536, 269484032])), [(2, .pruned (.noAdmissibleLead (.colorBound [4112, 65536, 269484032])) (.noCliqueComp)), (4, .pruned (.noAdmissibleLead (.colorBound [4112, 65536, 269484032])) (.noCliqueComp)), (8, .ordinaryDirect [0, 1, 2, 3, 8, 9, 10, 11] [0, 4, 16, 20]), (16, .pruned (.noClique (.colorBound [2228258, 4456516, 8913032, 16777472, 570434048, 1140868096, 2281736192])) (.noAdmissibleLead (.colorBound [2228258, 4456516, 8913032, 16777472, 570434048, 1140868096, 2281736192])))]),
  (12, none, [(2, .pruned (.noAdmissibleLead (.colorBound [8738, 17476, 34952, 65536, 572653568, 1145307136, 2290614272])) (.noClique (.colorBound [8738, 17476, 34952, 65536, 572653568, 1145307136, 2290614272]))), (4, .ordinaryDirect [0, 4, 8, 12] [0, 1, 2, 3, 16, 17, 18, 19]), (8, .pruned (.noClique (.colorBound [1048592, 16777472, 268439552])) (.noAdmissibleLead (.colorBound [1048592, 16777472, 268439552]))), (16, .pruned (.noCliquePrev) (.noAdmissibleLead (.colorBound [1048592, 16777472, 268439552])))]),
  (13, (some (8, .colorBound [17476, 65536, 1145307136])), [(2, .pruned (.noAdmissibleLead (.colorBound [17476, 65536, 1145307136])) (.noCliqueComp)), (4, .pruned (.noAdmissibleLead (.colorBound [17476, 65536, 1145307136])) (.noCliqueComp)), (8, .ordinaryDirect [0, 1, 4, 5, 8, 9, 12, 13] [0, 2, 16, 18]), (16, .pruned (.noClique (.colorBound [655370, 1048592, 10485920, 16777472, 167774720, 268439552, 2684395520])) (.noAdmissibleLead (.colorBound [655370, 1048592, 10485920, 16777472, 167774720, 268439552, 2684395520])))]),
  (14, (some (8, .colorBound [43690, 65536, 2863267840])), [(2, .pruned (.noAdmissibleLead (.colorBound [43690, 65536, 2863267840])) (.noCliqueComp)), (4, .pruned (.noAdmissibleLead (.colorBound [43690, 65536, 2863267840])) (.noCliqueComp)), (8, .ordinaryDirect [0, 2, 4, 6, 8, 10, 12, 14] [0, 1, 16, 17]), (16, .pruned (.noClique (.colorBound [262148, 1048592, 4194368, 16777472, 67109888, 268439552, 1073758208])) (.noAdmissibleLead (.colorBound [262148, 1048592, 4194368, 16777472, 67109888, 268439552, 1073758208])))]),
  (15, (some (4, .colorBound [65536])), [(2, .pruned (.noAdmissibleLead (.colorBound [65536])) (.noCliqueComp)), (4, .pruned (.noAdmissibleLead (.colorBound [65536])) (.noCliqueComp)), (8, .pruned (.noAdmissibleLead (.colorBound [65536])) (.noCliqueComp)), (16, .ordinaryDirect [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] [0, 16])])
]

private theorem cert_n32_ok :
    checkOrderCerts 32 entries_n32 residuals_n32 = true := by
  decide +kernel

theorem order_32_classified {mask p q : Nat} {T : Finset (Nat × Nat)}
    (hle : mask ≤ complementMask 32 mask) (hp : 0 < p) (hq : 0 < q)
    (hreal : RealizesDivisorGraph 32 mask p q T)
    (hprune : PruningHyp 32 mask p q ∨ PruningHyp 32 (complementMask 32 mask) q p) :
    (∀ k, (shortCells k T).card ≤ k) ∨ (mask, p) ∈ residuals_n32 :=
  checkOrderCerts_sound cert_n32_ok hle hp hq hreal hprune

def residuals_n33 : List (Nat × Nat) := []

noncomputable def entries_n33 : OrderEntries := [
  (0, none, [(3, .pruned (.noClique (.colorBound [])) (.multPruned)), (11, .pruned (.noCliquePrev) (.multPruned))]),
  (1, none, [(3, .ordinaryDirect [0, 1, 2] [0, 3, 6, 9, 12, 15, 18, 21, 24, 27, 30]), (11, .pruned (.multPruned) (.multPruned))]),
  (2, none, [(3, .pruned (.multPruned) (.multPruned)), (11, .ordinaryDirect [0, 3, 6, 9, 12, 15, 18, 21, 24, 27, 30] [0, 1, 2])]),
  (3, none, [(3, .pruned (.multPruned) (.multPruned)), (11, .ordinaryDirect [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] [0, 11, 22])])
]

private theorem cert_n33_ok :
    checkOrderCerts 33 entries_n33 residuals_n33 = true := by
  decide +kernel

theorem order_33_classified {mask p q : Nat} {T : Finset (Nat × Nat)}
    (hle : mask ≤ complementMask 33 mask) (hp : 0 < p) (hq : 0 < q)
    (hreal : RealizesDivisorGraph 33 mask p q T)
    (hprune : PruningHyp 33 mask p q ∨ PruningHyp 33 (complementMask 33 mask) q p) :
    (∀ k, (shortCells k T).card ≤ k) ∨ (mask, p) ∈ residuals_n33 :=
  checkOrderCerts_sound cert_n33_ok hle hp hq hreal hprune

def residuals_n34 : List (Nat × Nat) := []

noncomputable def entries_n34 : OrderEntries := [
  (0, none, [(2, .pruned (.noClique (.colorBound [])) (.multPruned)), (17, .pruned (.noCliquePrev) (.multPruned))]),
  (1, none, [(2, .ordinaryDirect [0, 1] [0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32]), (17, .pruned (.multPruned) (.multPruned))]),
  (2, none, [(2, .pruned (.multPruned) (.multPruned)), (17, .ordinaryDirect [0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32] [0, 1])]),
  (3, none, [(2, .pruned (.multPruned) (.multPruned)), (17, .ordinaryDirect [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16] [0, 17])])
]

private theorem cert_n34_ok :
    checkOrderCerts 34 entries_n34 residuals_n34 = true := by
  decide +kernel

theorem order_34_classified {mask p q : Nat} {T : Finset (Nat × Nat)}
    (hle : mask ≤ complementMask 34 mask) (hp : 0 < p) (hq : 0 < q)
    (hreal : RealizesDivisorGraph 34 mask p q T)
    (hprune : PruningHyp 34 mask p q ∨ PruningHyp 34 (complementMask 34 mask) q p) :
    (∀ k, (shortCells k T).card ≤ k) ∨ (mask, p) ∈ residuals_n34 :=
  checkOrderCerts_sound cert_n34_ok hle hp hq hreal hprune

def residuals_n35 : List (Nat × Nat) := []

noncomputable def entries_n35 : OrderEntries := [
  (0, none, [(5, .pruned (.noClique (.colorBound [])) (.multPruned)), (7, .pruned (.noCliquePrev) (.multPruned))]),
  (1, none, [(5, .ordinaryDirect [0, 1, 2, 3, 4] [0, 5, 10, 15, 20, 25, 30]), (7, .pruned (.multPruned) (.multPruned))]),
  (2, none, [(5, .pruned (.multPruned) (.multPruned)), (7, .ordinaryDirect [0, 5, 10, 15, 20, 25, 30] [0, 1, 2, 3, 4])]),
  (3, none, [(5, .pruned (.multPruned) (.multPruned)), (7, .ordinaryDirect [0, 1, 2, 3, 4, 5, 6] [0, 7, 14, 21, 28])])
]

private theorem cert_n35_ok :
    checkOrderCerts 35 entries_n35 residuals_n35 = true := by
  decide +kernel

theorem order_35_classified {mask p q : Nat} {T : Finset (Nat × Nat)}
    (hle : mask ≤ complementMask 35 mask) (hp : 0 < p) (hq : 0 < q)
    (hreal : RealizesDivisorGraph 35 mask p q T)
    (hprune : PruningHyp 35 mask p q ∨ PruningHyp 35 (complementMask 35 mask) q p) :
    (∀ k, (shortCells k T).card ≤ k) ∨ (mask, p) ∈ residuals_n35 :=
  checkOrderCerts_sound cert_n35_ok hle hp hq hreal hprune

end ShorAndStrongTriangle
