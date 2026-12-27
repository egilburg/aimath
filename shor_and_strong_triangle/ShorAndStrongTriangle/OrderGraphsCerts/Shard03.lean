module

public import ShorAndStrongTriangle.OrderGraphsCerts.Types

/-!
# Order 37..47 Classification Certificates
-/

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0


@[expose] public section

namespace ShorAndStrongTriangle

def residuals_n37 : List (Nat × Nat) := []

noncomputable def entries_n37 : OrderEntries := []

private theorem cert_n37_ok :
    checkOrderCerts 37 entries_n37 residuals_n37 = true := by
  decide +kernel

theorem order_37_classified {mask p q : Nat} {T : Finset (Nat × Nat)}
    (hle : mask ≤ complementMask 37 mask) (hp : 0 < p) (hq : 0 < q)
    (hreal : RealizesDivisorGraph 37 mask p q T)
    (hprune : PruningHyp 37 mask p q ∨ PruningHyp 37 (complementMask 37 mask) q p) :
    (∀ k, (shortCells k T).card ≤ k) ∨ (mask, p) ∈ residuals_n37 :=
  checkOrderCerts_sound cert_n37_ok hle hp hq hreal hprune

def residuals_n38 : List (Nat × Nat) := []

noncomputable def entries_n38 : OrderEntries := [
  (0, none, [(2, .pruned (.noClique (.colorBound [])) (.multPruned)), (19, .pruned (.noCliquePrev) (.multPruned))]),
  (1, none, [(2, .ordinaryDirect [0, 1] [0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36]), (19, .pruned (.multPruned) (.multPruned))]),
  (2, none, [(2, .pruned (.multPruned) (.multPruned)), (19, .ordinaryDirect [0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36] [0, 1])]),
  (3, none, [(2, .pruned (.multPruned) (.multPruned)), (19, .ordinaryDirect [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18] [0, 19])])
]

private theorem cert_n38_ok :
    checkOrderCerts 38 entries_n38 residuals_n38 = true := by
  decide +kernel

theorem order_38_classified {mask p q : Nat} {T : Finset (Nat × Nat)}
    (hle : mask ≤ complementMask 38 mask) (hp : 0 < p) (hq : 0 < q)
    (hreal : RealizesDivisorGraph 38 mask p q T)
    (hprune : PruningHyp 38 mask p q ∨ PruningHyp 38 (complementMask 38 mask) q p) :
    (∀ k, (shortCells k T).card ≤ k) ∨ (mask, p) ∈ residuals_n38 :=
  checkOrderCerts_sound cert_n38_ok hle hp hq hreal hprune

def residuals_n39 : List (Nat × Nat) := []

noncomputable def entries_n39 : OrderEntries := [
  (0, none, [(3, .pruned (.noClique (.colorBound [])) (.multPruned)), (13, .pruned (.noCliquePrev) (.multPruned))]),
  (1, none, [(3, .ordinaryDirect [0, 1, 2] [0, 3, 6, 9, 12, 15, 18, 21, 24, 27, 30, 33, 36]), (13, .pruned (.multPruned) (.multPruned))]),
  (2, none, [(3, .pruned (.multPruned) (.multPruned)), (13, .ordinaryDirect [0, 3, 6, 9, 12, 15, 18, 21, 24, 27, 30, 33, 36] [0, 1, 2])]),
  (3, none, [(3, .pruned (.multPruned) (.multPruned)), (13, .ordinaryDirect [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] [0, 13, 26])])
]

private theorem cert_n39_ok :
    checkOrderCerts 39 entries_n39 residuals_n39 = true := by
  decide +kernel

theorem order_39_classified {mask p q : Nat} {T : Finset (Nat × Nat)}
    (hle : mask ≤ complementMask 39 mask) (hp : 0 < p) (hq : 0 < q)
    (hreal : RealizesDivisorGraph 39 mask p q T)
    (hprune : PruningHyp 39 mask p q ∨ PruningHyp 39 (complementMask 39 mask) q p) :
    (∀ k, (shortCells k T).card ≤ k) ∨ (mask, p) ∈ residuals_n39 :=
  checkOrderCerts_sound cert_n39_ok hle hp hq hreal hprune

def residuals_n40_s0 : List (Nat × Nat) := [(27, 10)]

noncomputable def entries_n40_s0 : OrderEntries := [
  (0, none, [(2, .pruned (.noClique (.colorBound [])) (.noAdmissibleLead (.colorBound []))), (4, .pruned (.noCliquePrev) (.noAdmissibleLead (.colorBound []))), (5, .pruned (.noCliquePrev) (.multPruned)), (8, .pruned (.noCliquePrev) (.multPruned)), (10, .pruned (.noCliquePrev) (.multPruned)), (20, .pruned (.noCliquePrev) (.multPruned))]),
  (1, none, [(2, .ordinaryDirect [0, 1] [0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38]), (4, .pruned (.multPruned) (.noPairClique 5 (.colorBound [1024, 32768, 1048576, 33554432, 1073741824, 34359738368]))), (5, .pruned (.multPruned) (.multPruned)), (8, .pruned (.multPruned) (.multPruned)), (10, .pruned (.noClique (.colorBound [698614426250])) (.multPruned)), (20, .pruned (.noCliquePrev) (.multPruned))]),
  (2, none, [(2, .ordinaryDirect [0, 2] [0, 1, 4, 5, 8, 9, 12, 13, 16, 17, 20, 21, 24, 25, 28, 29, 32, 33, 36, 37]), (4, .pruned (.multPruned) (.noAdmissibleLead (.colorBound []))), (5, .pruned (.multPruned) (.multPruned)), (8, .pruned (.multPruned) (.multPruned)), (10, .pruned (.noClique (.colorBound [292129357892])) (.multPruned)), (20, .pruned (.noCliquePrev) (.multPruned))]),
  (3, none, [(2, .pruned (.multPruned) (.noClique (.colorBound [48, 1280, 36864, 33619968, 1048576, 1090519040, 34628173824, 4294967296, 68719476736]))), (4, .ordinaryDirect [0, 1, 2, 3] [0, 4, 8, 12, 16, 20, 24, 28, 32, 36]), (5, .pruned (.multPruned) (.multPruned)), (8, .pruned (.multPruned) (.multPruned)), (10, .pruned (.noClique (.colorBound [2216691778, 137577496708, 283476500488, 567473095168])) (.multPruned)), (20, .pruned (.noCliquePrev) (.multPruned))]),
  (4, none, [(2, .ordinaryDirect [0, 4] [0, 1, 2, 3, 8, 9, 10, 11, 16, 17, 18, 19, 24, 25, 26, 27, 32, 33, 34, 35]), (4, .pruned (.multPruned) (.noAdmissibleLead (.colorBound []))), (5, .pruned (.multPruned) (.multPruned)), (8, .pruned (.multPruned) (.multPruned)), (10, .pruned (.noClique (.colorBound [68987916304])) (.multPruned)), (20, .pruned (.noCliquePrev) (.multPruned))]),
  (5, none, [(2, .pruned (.multPruned) (.noClique (.colorBound [100, 33024, 17408, 1114112, 38010880, 34376515584, 1140850688, 4294967296, 292057776128]))), (4, .pruned (.multPruned) (.noPairClique 5 (.colorBound [1024, 32768, 1048576, 33554432, 1073741824, 34359738368]))), (5, .pruned (.multPruned) (.multPruned)), (8, .pruned (.multPruned) (.multPruned)), (10, .pruned (.noClique (.colorBound [8724810250, 68987916304, 689889616000])) (.multPruned)), (20, .pruned (.noCliquePrev) (.multPruned))]),
  (6, none, [(2, .pruned (.multPruned) (.noClique (.colorBound [170, 1280, 43520, 1114112, 11141120, 1090519040, 2852126720, 4294967296, 730144440320]))), (4, .ordinaryDirect [0, 2, 4, 6] [0, 1, 8, 9, 16, 17, 24, 25, 32, 33]), (5, .pruned (.multPruned) (.multPruned)), (8, .pruned (.multPruned) (.multPruned)), (10, .pruned (.noClique (.colorBound [4198404, 17179885584, 68786585664, 275146604544])) (.multPruned)), (20, .pruned (.noCliquePrev) (.multPruned))]),
  (7, (some (10, .colorBound [288, 66560, 16809984, 4296015872, 33554432, 1073741824, 34359738368])), [(2, .pruned (.multPruned) (.noCliqueComp)), (4, .pruned (.multPruned) (.noCliqueComp)), (5, .ordinaryDirect [0, 1, 2, 3, 4] [0, 5, 10, 15, 20, 25, 30, 35]), (8, .pruned (.multPruned) (.multPruned)), (10, .pruned (.noClique (.colorBound [70936168514, 137577500804, 283744935944, 567473095184])) (.multPruned)), (20, .pruned (.noCliquePrev) (.multPruned))]),
  (8, none, [(2, .ordinaryDirect [0, 5] [0, 1, 2, 3, 4, 10, 11, 12, 13, 14, 20, 21, 22, 23, 24, 30, 31, 32, 33, 34]), (4, .pruned (.noClique (.colorBound [34393325600])) (.noAdmissibleLead (.colorBound [34393325600]))), (5, .pruned (.multPruned) (.multPruned)), (8, .pruned (.noCliquePrev) (.multPruned)), (10, .pruned (.noCliquePrev) (.multPruned)), (20, .pruned (.noCliquePrev) (.multPruned))]),
  (9, none, [(2, .ordinaryDirect [0, 1] [0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38]), (4, .pruned (.noClique (.colorBound [733007751850])) (.noAdmissibleLead (.colorBound [733007751850]))), (5, .pruned (.multPruned) (.multPruned)), (8, .pruned (.noCliquePrev) (.multPruned)), (10, .pruned (.noCliquePrev) (.multPruned)), (20, .pruned (.noCliquePrev) (.multPruned))]),
  (10, none, [(2, .pruned (.multPruned) (.noClique (.colorBound [10, 528, 4224, 1280, 10240, 2162688, 655360, 1048576, 276824064, 553648128, 4429185024, 69793218560, 10737418240, 687194767360]))), (4, .pruned (.multPruned) (.noAdmissibleLead (.colorBound [34393325600]))), (5, .pruned (.multPruned) (.multPruned)), (8, .pruned (.multPruned) (.multPruned)), (10, .pruned (.noClique (.colorBound [326522683492])) (.multPruned)), (20, .pruned (.noCliquePrev) (.multPruned))]),
  (11, none, [(2, .pruned (.multPruned) (.noClique (.colorBound [1040, 1073742080, 4096, 65536, 1048576, 16777216, 268435456, 4294967296, 68719476736]))), (4, .ordinaryDirect [0, 1, 2, 3] [0, 4, 8, 12, 16, 20, 24, 28, 32, 36]), (5, .pruned (.multPruned) (.multPruned)), (8, .pruned (.multPruned) (.multPruned)), (10, .pruned (.noClique (.colorBound [146601550370, 292129357892, 586406201480])) (.multPruned)), (20, .pruned (.noCliquePrev) (.multPruned))]),
  (12, none, [(2, .pruned (.multPruned) (.noClique (.colorBound [66, 132, 264, 8704, 17408, 67584, 2228224, 4456448, 8912896, 17825792, 1140850688, 2281701376, 9126805504, 141733920768, 292057776128, 549755813888]))), (4, .pruned (.multPruned) (.noAdmissibleLead (.colorBound [34393325600]))), (5, .pruned (.multPruned) (.multPruned)), (8, .pruned (.multPruned) (.multPruned)), (10, .pruned (.noClique (.colorBound [103381241904])) (.multPruned)), (20, .pruned (.noCliquePrev) (.multPruned))]),
  (13, none, [(2, .pruned (.multPruned) (.noClique (.colorBound [68, 1048832, 17408, 65536, 4456448, 16777216, 1140850688, 4294967296, 292057776128]))), (4, .ordinaryDirect [0, 1, 4, 5] [0, 2, 8, 10, 16, 18, 24, 26, 32, 34]), (5, .pruned (.multPruned) (.multPruned)), (8, .pruned (.multPruned) (.multPruned)), (10, .pruned (.noClique (.colorBound [43118103050, 68987916304, 689889648800])) (.multPruned)), (20, .pruned (.noCliquePrev) (.multPruned))]),
  (14, none, [(2, .pruned (.multPruned) (.noClique (.colorBound [536871050, 1280, 10752, 1114112, 11141120, 1090519040, 10871635968, 141733920768, 549755813888]))), (4, .pruned (.multPruned) (.noPairClique 1 (.colorBound [1280, 2560, 2228224, 17825792, 5368709120, 10737418240]))), (5, .pruned (.multPruned) (.multPruned)), (8, .pruned (.multPruned) (.multPruned)), (10, .pruned (.noClique (.colorBound [34397524004, 17179885584, 68786585664, 275146604544])) (.multPruned)), (20, .pruned (.noCliquePrev) (.multPruned))]),
  (15, (some (10, .colorBound [1280, 1114112, 1090519040, 4294967296])), [(2, .pruned (.multPruned) (.noCliqueComp)), (4, .pruned (.multPruned) (.noCliqueComp)), (5, .pruned (.multPruned) (.multPruned)), (8, .ordinaryDirect [0, 1, 2, 3, 4, 5, 6, 7] [0, 8, 16, 24, 32]), (10, .pruned (.noClique (.colorBound [8623620610, 4198404, 34494482440, 17179885584, 137977929760, 68786585664, 551911719040, 275146604544])) (.multPruned)), (20, .pruned (.noCliquePrev) (.multPruned))]),
  (16, (some (10, .colorBound [8623620610, 17247241220, 34494482440, 68988964880, 137977929760, 275955859520, 551911719040])), [(2, .pruned (.multPruned) (.noCliqueComp)), (4, .pruned (.multPruned) (.noCliqueComp)), (5, .ordinaryDirect [0, 8, 16, 24, 32] [0, 1, 2, 3, 4, 5, 6, 7]), (8, .pruned (.multPruned) (.multPruned)), (10, .pruned (.noClique (.colorBound [256, 65536, 16777216, 4294967296])) (.noAdmissibleLead (.colorBound [256, 65536, 16777216, 4294967296]))), (20, .pruned (.noCliquePrev) (.noAdmissibleLead (.colorBound [256, 65536, 16777216, 4294967296])))]),
  (17, (some (10, .colorBound [17247240228, 68987949072, 274915672128, 1024, 1048576, 1073741824, 34359738368])), [(2, .pruned (.multPruned) (.noCliqueComp)), (4, .pruned (.multPruned) (.noCliqueComp)), (5, .pruned (.multPruned) (.noPairClique 2 (.colorBound [68988964880, 275955859520]))), (8, .pruned (.multPruned) (.multPruned)), (10, .pruned (.noClique (.colorBound [8330, 8598323456, 2149583360, 65536, 550293340160, 16777216, 141868138496])) (.noAdmissibleLead (.colorBound [8330, 8598323456, 2149583360, 65536, 550293340160, 16777216, 141868138496]))), (20, .pruned (.noCliquePrev) (.noAdmissibleLead (.colorBound [8330, 8598323456, 2149583360, 65536, 550293340160, 16777216, 141868138496])))]),
  (18, (some (10, .colorBound [33686026, 68987917328, 538976416, 43084417024, 689350672384, 1048576, 1073741824])), [(2, .pruned (.multPruned) (.noCliqueComp)), (4, .pruned (.multPruned) (.noCliqueComp)), (5, .pruned (.multPruned) (.noPairClique 4 (.colorBound [33686026, 538976416, 43084417024, 689350672384]))), (8, .pruned (.multPruned) (.multPruned)), (10, .pruned (.noClique (.colorBound [68, 274878169344, 17196662784, 67174400, 4299161600])) (.noAdmissibleLead (.colorBound [68, 274878169344, 17196662784, 67174400, 4299161600]))), (20, .pruned (.noCliquePrev) (.noAdmissibleLead (.colorBound [68, 274878169344, 17196662784, 67174400, 4299161600])))]),
  (19, (some (10, .colorBound [68987916336, 1024, 32768, 1048576, 33554432, 1073741824, 34359738368])), [(2, .pruned (.multPruned) (.noCliqueComp)), (4, .pruned (.multPruned) (.noCliqueComp)), (5, .pruned (.multPruned) (.noPairClique 4 (.colorBound []))), (8, .pruned (.multPruned) (.multPruned)), (10, .pruned (.noClique (.colorBound [2216757314, 141872464004, 283476500744, 567489872384])) (.noPairClique 4 (.colorBound []))), (20, .pruned (.noCliquePrev) (.noAdmissibleLead (.colorBound [2216757314, 141872464004, 283476500744, 567489872384])))]),
  (20, (some (10, .colorBound [139810, 279620, 559240, 1048576, 146601410560, 293202821120, 586405642240])), [(2, .pruned (.multPruned) (.noCliqueComp)), (4, .pruned (.multPruned) (.noCliqueComp)), (5, .ordinaryDirect [0, 4, 8, 12, 16] [0, 1, 2, 3, 20, 21, 22, 23]), (8, .pruned (.multPruned) (.multPruned)), (10, .pruned (.noClique (.colorBound [16777232, 268435712, 4294971392, 68719542272])) (.noAdmissibleLead (.colorBound [16777232, 268435712, 4294971392, 68719542272]))), (20, .pruned (.noCliquePrev) (.noAdmissibleLead (.colorBound [16777232, 268435712, 4294971392, 68719542272])))]),
  (21, (some (10, .colorBound [278628, 292129080320, 32768, 1048576, 33554432, 1073741824, 34359738368])), [(2, .pruned (.multPruned) (.noCliqueComp)), (4, .pruned (.multPruned) (.noCliqueComp)), (5, .pruned (.multPruned) (.noPairClique 2 (.colorBound [1048576, 4194304]))), (8, .pruned (.multPruned) (.multPruned)), (10, .pruned (.noClique (.colorBound [10485770, 550309986832, 141868273792, 8858378496, 70867027968])) (.noAdmissibleLead (.colorBound [10485770, 550309986832, 141868273792, 8858378496, 70867027968]))), (20, .pruned (.noCliquePrev) (.noAdmissibleLead (.colorBound [10485770, 550309986832, 141868273792, 8858378496, 70867027968])))]),
  (22, (some (10, .colorBound [682, 1024, 698368, 1048576, 715128832, 1073741824, 732291923968])), [(2, .pruned (.multPruned) (.noCliqueComp)), (4, .pruned (.multPruned) (.noCliqueComp)), (5, .ordinaryDirect [0, 2, 4, 6, 8] [0, 1, 10, 11, 20, 21, 30, 31]), (8, .pruned (.multPruned) (.multPruned)), (10, .pruned (.noClique (.colorBound [4299165700, 17196662800, 68786651200, 275146604800])) (.noAdmissibleLead (.colorBound [4299165700, 17196662800, 68786651200, 275146604800]))), (20, .pruned (.noCliquePrev) (.noAdmissibleLead (.colorBound [4299165700, 17196662800, 68786651200, 275146604800])))]),
  (23, (some (10, .colorBound [32, 1024, 32768, 1048576, 33554432, 1073741824, 34359738368])), [(2, .pruned (.multPruned) (.noCliqueComp)), (4, .pruned (.multPruned) (.noCliqueComp)), (5, .ordinaryDirect [0, 1, 2, 3, 4] [0, 5, 10, 15, 20, 25, 30, 35]), (8, .pruned (.multPruned) (.multPruned)), (10, .pruned (.noClique (.colorBound [70936234050, 141872468100, 283744936200, 567489872400])) (.noAdmissibleLead (.colorBound [70936234050, 141872468100, 283744936200, 567489872400]))), (20, .pruned (.noCliquePrev) (.noAdmissibleLead (.colorBound [70936234050, 141872468100, 283744936200, 567489872400])))]),
  (24, none, [(2, .pruned (.multPruned) (.noClique (.colorBound [66, 132, 134744072, 528, 17247241216, 135168, 137977929728, 275955859456, 68988960768, 551911686144, 8589934592]))), (4, .pruned (.multPruned) (.noPairClique 1 (.colorBound [132, 134744072, 269488144, 17180132352, 137977929728, 275955859456, 551911686144]))), (5, .pruned (.multPruned) (.multPruned)), (8, .pruned (.multPruned) (.multPruned)), (10, .pruned (.noClique (.colorBound [34393325856, 65536, 16777216, 4294967296])) (.multPruned)), (20, .pruned (.noCliquePrev) (.multPruned))]),
  (25, (some (8, .colorBound [17247241220, 68988964880, 275955859520])), [(2, .pruned (.multPruned) (.noCliqueComp)), (4, .pruned (.multPruned) (.noCliqueComp)), (5, .pruned (.multPruned) (.noCliqueComp)), (8, .pruned (.multPruned) (.multPruned)), (10, .ordinaryDirect [0, 1, 8, 9, 16, 17, 24, 25, 32, 33] [0, 2, 4, 6]), (20, .pruned (.noClique (.colorBound [170, 256, 43520, 65536, 11141120, 16777216, 2852126720, 4294967296, 730144440320])) (.noAdmissibleLead (.colorBound [170, 256, 43520, 65536, 11141120, 16777216, 2852126720, 4294967296, 730144440320])))]),
  (26, (some (10, .colorBound [131594, 68987917328, 538976384, 8724678656, 1048576, 689350639616, 1073741824])), [(2, .pruned (.multPruned) (.noCliqueComp)), (4, .pruned (.multPruned) (.noCliqueComp)), (5, .pruned (.multPruned) (.multPruned)), (8, .pruned (.multPruned) (.multPruned)), (10, .pruned (.noClique (.colorBound [34393325668, 274878169344, 17196662784, 67174400, 4299161600])) (.multPruned)), (20, .pruned (.noCliquePrev) (.multPruned))]),
  (27, (some (8, .colorBound [68987917328, 1048576, 1073741824])), [(2, .pruned (.multPruned) (.noCliqueComp)), (4, .pruned (.multPruned) (.noCliqueComp)), (5, .pruned (.multPruned) (.noCliqueComp)), (8, .pruned (.multPruned) (.multPruned)), (10, .residual), (20, .pruned (.noClique (.colorBound [34, 68, 136, 274878169344, 8704, 34816, 17196662784, 67174400, 2228224, 8912896, 4299161600, 570425344, 2281701376, 146028888064, 584115552256])) (.noAdmissibleLead (.colorBound [34, 68, 136, 274878169344, 8704, 34816, 17196662784, 67174400, 2228224, 8912896, 4299161600, 570425344, 2281701376, 146028888064, 584115552256])))]),
  (28, none, [(2, .pruned (.multPruned) (.noClique (.colorBound [66, 132, 134744072, 2236928, 71582720, 1048576, 551911686144, 146565758976, 293131517952]))), (4, .pruned (.multPruned) (.noPairClique 1 (.colorBound [132, 134744072, 4473856, 1048576, 2097152, 551911686144, 293131517952]))), (5, .ordinaryDirect [0, 4, 8, 12, 16] [0, 1, 2, 3, 20, 21, 22, 23]), (8, .pruned (.multPruned) (.multPruned)), (10, .pruned (.noClique (.colorBound [34410102832, 268435712, 4294971392, 68719542272])) (.multPruned)), (20, .pruned (.noCliquePrev) (.multPruned))]),
  (29, (some (8, .colorBound [279620, 1048576, 293202821120])), [(2, .pruned (.multPruned) (.noCliqueComp)), (4, .pruned (.multPruned) (.noCliqueComp)), (5, .pruned (.multPruned) (.noCliqueComp)), (8, .pruned (.multPruned) (.multPruned)), (10, .ordinaryDirect [0, 1, 4, 5, 8, 9, 12, 13, 16, 17] [0, 2, 20, 22]), (20, .pruned (.noClique (.colorBound [10485770, 16777232, 167772320, 268435712, 2684357120, 4294971392, 42949713920, 68719542272, 687195422720])) (.noAdmissibleLead (.colorBound [10485770, 16777232, 167772320, 268435712, 2684357120, 4294971392, 42949713920, 68719542272, 687195422720])))]),
  (30, (some (10, .colorBound [650, 1024, 665600, 1048576, 681574400, 1073741824, 697932185600])), [(2, .pruned (.multPruned) (.noCliqueComp)), (4, .pruned (.multPruned) (.noCliqueComp)), (5, .ordinaryDirect [0, 2, 4, 6, 8] [0, 1, 10, 11, 20, 21, 30, 31]), (8, .pruned (.multPruned) (.multPruned)), (10, .pruned (.noClique (.colorBound [38692491300, 17196662800, 68786651200, 275146604800])) (.multPruned)), (20, .pruned (.noCliquePrev) (.multPruned))]),
  (31, (some (8, .colorBound [1024, 1048576, 1073741824])), [(2, .pruned (.multPruned) (.noCliqueComp)), (4, .pruned (.multPruned) (.noCliqueComp)), (5, .pruned (.multPruned) (.noCliqueComp)), (8, .pruned (.multPruned) (.multPruned)), (10, .ordinaryDirect [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] [0, 10, 20, 30]), (20, .pruned (.noClique (.colorBound [2149582850, 4299165700, 8598331400, 17196662800, 34393325600, 68786651200, 137573302400, 275146604800, 550293209600])) (.noAdmissibleLead (.colorBound [2149582850, 4299165700, 8598331400, 17196662800, 34393325600, 68786651200, 137573302400, 275146604800, 550293209600])))])
]

private theorem cert_n40_s0_ok :
    checkOrderRangeCerts 40 0 32 entries_n40_s0 residuals_n40_s0 = true := by
  decide +kernel

def residuals_n40_s1 : List (Nat × Nat) := [(42, 4), (51, 10)]

noncomputable def entries_n40_s1 : OrderEntries := [
  (32, none, [(2, .ordinaryDirect [0, 10] [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]), (4, .pruned (.noClique (.colorBound [1073742848])) (.noAdmissibleLead (.colorBound [1073742848]))), (5, .pruned (.multPruned) (.multPruned)), (8, .pruned (.noCliquePrev) (.multPruned)), (10, .pruned (.noCliquePrev) (.multPruned)), (20, .pruned (.noCliquePrev) (.multPruned))]),
  (33, none, [(2, .pruned (.multPruned) (.noClique (.colorBound [36900, 34393309200, 65600, 262400, 1048576, 4299161600, 17196646400, 68786585600, 275146342400]))), (4, .ordinaryDirect [0, 1, 10, 11] [0, 2, 4, 6, 8, 20, 22, 24, 26, 28]), (5, .pruned (.multPruned) (.multPruned)), (8, .pruned (.multPruned) (.multPruned)), (10, .pruned (.noClique (.colorBound [681575050, 1073742848, 697932851200])) (.multPruned)), (20, .pruned (.noCliquePrev) (.multPruned))]),
  (34, none, [(2, .ordinaryDirect [0, 2] [0, 1, 4, 5, 8, 9, 12, 13, 16, 17, 20, 21, 24, 25, 28, 29, 32, 33, 36, 37]), (4, .pruned (.noClique (.colorBound [293203100740])) (.noAdmissibleLead (.colorBound [293203100740]))), (5, .pruned (.multPruned) (.multPruned)), (8, .pruned (.noCliquePrev) (.multPruned)), (10, .pruned (.noCliquePrev) (.multPruned)), (20, .pruned (.noCliquePrev) (.multPruned))]),
  (35, none, [(2, .pruned (.multPruned) (.noClique (.colorBound [32816, 34393293056, 4096, 65536, 1048576, 16777216, 268435456, 4294967296, 68719476736]))), (4, .ordinaryDirect [0, 1, 2, 3] [0, 4, 8, 12, 16, 20, 24, 28, 32, 36]), (5, .pruned (.multPruned) (.multPruned)), (8, .pruned (.multPruned) (.multPruned)), (10, .pruned (.noClique (.colorBound [69206082, 138412164, 551912212488, 146565898752, 293131797504])) (.multPruned)), (20, .pruned (.noCliquePrev) (.multPruned))]),
  (36, none, [(2, .pruned (.multPruned) (.noClique (.colorBound [34, 68, 136, 262400, 8704, 34816, 16793600, 1114112, 2228224, 8912896, 71303168, 570425344, 2281701376, 4294967296, 146028888064, 292057776128, 584115552256]))), (4, .pruned (.multPruned) (.noAdmissibleLead (.colorBound [1073742848]))), (5, .pruned (.multPruned) (.multPruned)), (8, .pruned (.multPruned) (.multPruned)), (10, .pruned (.noClique (.colorBound [70061659152])) (.multPruned)), (20, .pruned (.noCliquePrev) (.multPruned))]),
  (37, (some (10, .colorBound [32868, 34393555200, 16793600, 1114112, 71303168, 4294967296, 292057776128])), [(2, .pruned (.multPruned) (.noCliqueComp)), (4, .pruned (.multPruned) (.noCliqueComp)), (5, .pruned (.multPruned) (.multPruned)), (8, .pruned (.multPruned) (.multPruned)), (10, .pruned (.noClique (.colorBound [8520202, 70061659152, 673194112, 8590460928, 689342251008])) (.multPruned)), (20, .pruned (.noCliquePrev) (.multPruned))]),
  (38, none, [(2, .pruned (.multPruned) (.noClique (.colorBound [170, 1048832, 43520, 65536, 11141120, 16777216, 2852126720, 4294967296, 730144440320]))), (4, .ordinaryDirect [0, 2, 4, 6] [0, 1, 8, 9, 16, 17, 24, 25, 32, 33]), (5, .pruned (.multPruned) (.multPruned)), (8, .pruned (.multPruned) (.multPruned)), (10, .pruned (.noClique (.colorBound [17247241220, 68987916304, 275955859520])) (.multPruned)), (20, .pruned (.noCliquePrev) (.multPruned))]),
  (39, (some (10, .colorBound [33056, 1114112, 34410070016, 4294967296])), [(2, .pruned (.multPruned) (.noCliqueComp)), (4, .pruned (.multPruned) (.noCliqueComp)), (5, .pruned (.multPruned) (.multPruned)), (8, .pruned (.multPruned) (.multPruned)), (10, .pruned (.noPairClique 1 (.colorBound [138412164, 526344, 268439568, 17180132352, 137975832576, 275951665152, 551911686144])) (.multPruned)), (20, .pruned (.noClique (.colorBound [69206082, 138412164, 526344, 536871440, 17180132352, 137439088640, 8858378240, 275951665152, 551911686144, 68719476736])) (.multPruned))]),
  (40, none, [(2, .pruned (.noAdmissibleLead (.colorBound [67650, 135300, 270600, 541200, 1048576, 70936166400, 141872332800, 283744665600, 567489331200])) (.noClique (.colorBound [67650, 135300, 270600, 541200, 1048576, 70936166400, 141872332800, 283744665600, 567489331200]))), (4, .ordinaryDirect [0, 5, 10, 15] [0, 1, 2, 3, 4, 20, 21, 22, 23, 24]), (5, .pruned (.multPruned) (.multPruned)), (8, .pruned (.noClique (.colorBound [33554464, 1073742848, 34359771136])) (.multPruned)), (10, .pruned (.noCliquePrev) (.multPruned)), (20, .pruned (.noCliquePrev) (.multPruned))]),
  (41, none, [(2, .pruned (.noAdmissibleLead (.colorBound [4100, 16400, 65600, 262400, 1048576, 4299161600, 17196646400, 68786585600, 275146342400])) (.noClique (.colorBound [4100, 16400, 65600, 262400, 1048576, 4299161600, 17196646400, 68786585600, 275146342400]))), (4, .ordinaryDirect [0, 1, 10, 11] [0, 2, 4, 6, 8, 20, 22, 24, 26, 28]), (5, .pruned (.multPruned) (.multPruned)), (8, .pruned (.noClique (.colorBound [715129514, 1073742848, 732292622336])) (.multPruned)), (10, .pruned (.noCliquePrev) (.multPruned)), (20, .pruned (.noCliquePrev) (.multPruned))]),
  (42, none, [(2, .pruned (.noAdmissibleLead (.colorBound [10, 524816, 135296, 8397056, 2164736, 1048576, 550309462016, 141868138496, 8858370048, 70866960384])) (.noClique (.colorBound [10, 524816, 135296, 8397056, 2164736, 1048576, 550309462016, 141868138496, 8858370048, 70866960384]))), (4, .residual), (5, .pruned (.multPruned) (.multPruned)), (8, .pruned (.noClique (.colorBound [292162912356, 1073742848, 34359771136])) (.multPruned)), (10, .pruned (.noCliquePrev) (.multPruned)), (20, .pruned (.noCliquePrev) (.multPruned))]),
  (43, none, [(2, .pruned (.noAdmissibleLead (.colorBound [16, 256, 4096, 65536, 1048576, 16777216, 268435456, 4294967296, 68719476736])) (.noClique (.colorBound [16, 256, 4096, 65536, 1048576, 16777216, 268435456, 4294967296, 68719476736]))), (4, .ordinaryDirect [0, 1, 2, 3] [0, 4, 8, 12, 16, 20, 24, 28, 32, 36]), (5, .pruned (.multPruned) (.multPruned)), (8, .pruned (.noClique (.colorBound [146601550370, 293203100740, 586406201480])) (.multPruned)), (10, .pruned (.noCliquePrev) (.multPruned)), (20, .pruned (.noCliquePrev) (.multPruned))]),
  (44, none, [(2, .pruned (.multPruned) (.noClique (.colorBound [67650, 4295098500, 270600, 17318400, 1048576, 2216689664, 137577365504, 283476230144, 567472553984]))), (4, .pruned (.multPruned) (.noPairClique 8 (.colorBound [67650, 4295098500, 17318400, 2216689664, 137577365504, 567472553984]))), (5, .pruned (.multPruned) (.multPruned)), (8, .pruned (.multPruned) (.multPruned)), (10, .pruned (.noClique (.colorBound [69021470768, 1073742848, 34359771136])) (.multPruned)), (20, .pruned (.noCliquePrev) (.multPruned))]),
  (45, (some (10, .colorBound [68, 262400, 16793600, 1114112, 71303168, 4294967296, 292057776128])), [(2, .pruned (.multPruned) (.noCliqueComp)), (4, .pruned (.multPruned) (.noCliqueComp)), (5, .pruned (.multPruned) (.multPruned)), (8, .pruned (.multPruned) (.multPruned)), (10, .pruned (.noClique (.colorBound [42074634, 70061659152, 673194144, 42950199296, 689342283776])) (.multPruned)), (20, .pruned (.noCliquePrev) (.multPruned))]),
  (46, (some (10, .colorBound [8330, 1048832, 10488320, 2147549184, 537526272, 549772591104, 141868138496, 8589934592])), [(2, .pruned (.multPruned) (.noCliqueComp)), (4, .pruned (.multPruned) (.noCliqueComp)), (5, .pruned (.multPruned) (.multPruned)), (8, .pruned (.multPruned) (.multPruned)), (10, .pruned (.noClique (.colorBound [17280794660, 103347687440, 275955859520, 1024])) (.multPruned)), (20, .pruned (.noCliquePrev) (.multPruned))]),
  (47, (some (10, .colorBound [1048832, 65536, 16777216, 4294967296])), [(2, .pruned (.multPruned) (.noCliqueComp)), (4, .pruned (.multPruned) (.noCliqueComp)), (5, .pruned (.multPruned) (.multPruned)), (8, .ordinaryDirect [0, 1, 2, 3, 4, 5, 6, 7] [0, 8, 16, 24, 32]), (10, .pruned (.noClique (.colorBound [8623620610, 17247241220, 34494482440, 68987916304, 137977929760, 275955859520, 551911719040])) (.multPruned)), (20, .pruned (.noCliquePrev) (.multPruned))]),
  (48, none, [(2, .pruned (.multPruned) (.noClique (.colorBound [8623620610, 4100, 34494482440, 16400, 137977929760, 274882101312, 551911719040, 17247240192, 68988960768]))), (4, .pruned (.multPruned) (.noPairClique 2 (.colorBound [8623620610, 34494482440, 16400, 137977929760, 274882101312, 551911719040, 68988960768]))), (5, .ordinaryDirect [0, 8, 16, 24, 32] [0, 1, 2, 3, 4, 5, 6, 7]), (8, .pruned (.multPruned) (.multPruned)), (10, .pruned (.noClique (.colorBound [1073743104, 65536, 16777216, 4294967296])) (.multPruned)), (20, .pruned (.noCliquePrev) (.multPruned))]),
  (49, (some (10, .colorBound [36900, 34393309200, 274882101312, 17247240192, 68988960768])), [(2, .pruned (.multPruned) (.noCliqueComp)), (4, .pruned (.multPruned) (.noCliqueComp)), (5, .pruned (.multPruned) (.multPruned)), (8, .pruned (.multPruned) (.multPruned)), (10, .pruned (.noClique (.colorBound [2097290, 1073743104, 2147494400, 65536, 137447997440, 553648128, 4429185024, 558345748480])) (.multPruned)), (20, .pruned (.noCliquePrev) (.multPruned))]),
  (50, (some (8, .colorBound [43118103050, 68988964880, 689889648800])), [(2, .pruned (.multPruned) (.noCliqueComp)), (4, .pruned (.multPruned) (.noCliqueComp)), (5, .pruned (.multPruned) (.noCliqueComp)), (8, .pruned (.multPruned) (.multPruned)), (10, .ordinaryDirect [0, 2, 8, 10, 16, 18, 24, 26, 32, 34] [0, 1, 4, 5]), (20, .pruned (.noClique (.colorBound [68, 256, 17408, 65536, 4456448, 16777216, 1140850688, 4294967296, 292057776128])) (.noAdmissibleLead (.colorBound [68, 256, 17408, 65536, 4456448, 16777216, 1140850688, 4294967296, 292057776128])))]),
  (51, (some (8, .colorBound [68987949104, 1048576, 34393292800])), [(2, .pruned (.multPruned) (.noCliqueComp)), (4, .pruned (.multPruned) (.noCliqueComp)), (5, .pruned (.multPruned) (.noCliqueComp)), (8, .pruned (.multPruned) (.multPruned)), (10, .residual), (20, .pruned (.noClique (.colorBound [69206082, 138412164, 8388872, 8704, 17408, 2147551232, 537001984, 1074003968, 549773115392, 141733920768, 283467841536, 17179869184])) (.noAdmissibleLead (.colorBound [69206082, 138412164, 8388872, 8704, 17408, 2147551232, 537001984, 1074003968, 549773115392, 141733920768, 283467841536, 17179869184])))]),
  (52, (some (10, .colorBound [139810, 278596, 559240, 1048576, 146601410560, 292129079296, 586405642240])), [(2, .pruned (.multPruned) (.noCliqueComp)), (4, .pruned (.multPruned) (.noCliqueComp)), (5, .ordinaryDirect [0, 4, 8, 12, 16] [0, 1, 2, 3, 20, 21, 22, 23]), (8, .pruned (.multPruned) (.multPruned)), (10, .pruned (.noClique (.colorBound [1090520080, 268435712, 4294971392, 68719542272])) (.multPruned)), (20, .pruned (.noCliquePrev) (.multPruned))]),
  (53, (some (10, .colorBound [311396, 1048576, 326522372096])), [(2, .pruned (.multPruned) (.noCliqueComp)), (4, .pruned (.multPruned) (.noCliqueComp)), (5, .pruned (.multPruned) (.multPruned)), (8, .pruned (.multPruned) (.multPruned)), (10, .pruned (.noClique (.colorBound [10485770, 553648656, 4429189248, 1342178560, 10737428480, 68719542272, 687195422720])) (.multPruned)), (20, .pruned (.noCliquePrev) (.multPruned))]),
  (54, (some (8, .colorBound [699050, 1048576, 733007052800])), [(2, .pruned (.multPruned) (.noCliqueComp)), (4, .pruned (.multPruned) (.noCliqueComp)), (5, .pruned (.multPruned) (.noCliqueComp)), (8, .pruned (.multPruned) (.multPruned)), (10, .ordinaryDirect [0, 2, 4, 6, 8, 10, 12, 14, 16, 18] [0, 1, 20, 21]), (20, .pruned (.noClique (.colorBound [4194308, 16777232, 67108928, 268435712, 1073742848, 4294971392, 17179885568, 68719542272, 274878169088])) (.noAdmissibleLead (.colorBound [4194308, 16777232, 67108928, 268435712, 1073742848, 4294971392, 17179885568, 68719542272, 274878169088])))]),
  (55, (some (8, .colorBound [32800, 1048576, 34393292800])), [(2, .pruned (.multPruned) (.noCliqueComp)), (4, .pruned (.multPruned) (.noCliqueComp)), (5, .pruned (.multPruned) (.noCliqueComp)), (8, .pruned (.multPruned) (.multPruned)), (10, .ordinaryDirect [0, 1, 2, 3, 4, 10, 11, 12, 13, 14] [0, 5, 20, 25]), (20, .pruned (.noClique (.colorBound [69206082, 138412164, 276824328, 553648656, 1073742848, 70867027968, 141734055936, 283468111872, 566936223744])) (.noAdmissibleLead (.colorBound [69206082, 138412164, 276824328, 553648656, 1073742848, 70867027968, 141734055936, 283468111872, 566936223744])))]),
  (56, none, [(2, .pruned (.multPruned) (.noClique (.colorBound [68719478850, 135300, 268705800, 541200, 1048576, 2216689664, 137577365504, 283476230144, 567472553984]))), (4, .pruned (.multPruned) (.noPairClique 4 (.colorBound [2114, 131204, 270344, 2216689664, 137577365504, 283476230144]))), (5, .pruned (.multPruned) (.multPruned)), (8, .pruned (.multPruned) (.multPruned)), (10, .pruned (.noClique (.colorBound [33554720, 1073808384, 34376548352, 4294967296])) (.multPruned)), (20, .pruned (.noCliquePrev) (.multPruned))]),
  (57, (some (10, .colorBound [4100, 16400, 274882101312, 17247240192, 68988960768])), [(2, .pruned (.multPruned) (.noCliqueComp)), (4, .pruned (.multPruned) (.noCliqueComp)), (5, .pruned (.multPruned) (.multPruned)), (8, .pruned (.multPruned) (.multPruned)), (10, .ordinaryDirect [0, 1, 8, 9, 16, 17, 24, 25, 32, 33] [0, 2, 4, 6]), (20, .pruned (.noClique (.colorBound [170, 1073743104, 43520, 65536, 11141120, 16777216, 2852126720, 4294967296, 730144440320])) (.multPruned))]),
  (58, (some (10, .colorBound [8724810250, 68988964880, 689889616000])), [(2, .pruned (.multPruned) (.noCliqueComp)), (4, .pruned (.multPruned) (.noCliqueComp)), (5, .pruned (.multPruned) (.multPruned)), (8, .pruned (.multPruned) (.multPruned)), (10, .pruned (.noPairClique 5 (.colorBound [1073742848, 34359771136])) (.multPruned)), (20, .pruned (.noClique (.colorBound [33554532, 34359771392, 17408, 65536, 4456448, 16777216, 1140850688, 4294967296, 292057776128])) (.multPruned))]),
  (59, (some (4, .colorBound [68988964880])), [(2, .pruned (.multPruned) (.noCliqueComp)), (4, .pruned (.multPruned) (.noCliqueComp)), (5, .pruned (.multPruned) (.noCliqueComp)), (8, .pruned (.multPruned) (.multPruned)), (10, .pruned (.noAdmissibleLead (.colorBound [68988964880])) (.noCliqueComp)), (20, .ordinaryDirect [0, 1, 2, 3, 8, 9, 10, 11, 16, 17, 18, 19, 24, 25, 26, 27, 32, 33, 34, 35] [0, 4])]),
  (60, none, [(2, .pruned (.multPruned) (.noClique (.colorBound [2114, 131204, 270344, 541184, 1048576, 2216689664, 137577365504, 283476230144, 567472553984]))), (4, .pruned (.multPruned) (.noPairClique 2 (.colorBound [8706, 526344, 1048576, 9128902656, 4194304, 551911686144]))), (5, .ordinaryDirect [0, 4, 8, 12, 16] [0, 1, 2, 3, 20, 21, 22, 23]), (8, .pruned (.multPruned) (.multPruned)), (10, .pruned (.noClique (.colorBound [50331696, 1342178560, 38654742528, 68719542272])) (.multPruned)), (20, .pruned (.noCliquePrev) (.multPruned))]),
  (61, (some (10, .colorBound [278596, 1048576, 292129079296])), [(2, .pruned (.multPruned) (.noCliqueComp)), (4, .pruned (.multPruned) (.noCliqueComp)), (5, .pruned (.multPruned) (.multPruned)), (8, .pruned (.multPruned) (.multPruned)), (10, .ordinaryDirect [0, 1, 4, 5, 8, 9, 12, 13, 16, 17] [0, 2, 20, 22]), (20, .pruned (.noClique (.colorBound [10485770, 1090520080, 167772320, 268435712, 2684357120, 4294971392, 42949713920, 68719542272, 687195422720])) (.multPruned))]),
  (62, (some (10, .colorBound [666250, 1048576, 698613760000])), [(2, .pruned (.multPruned) (.noCliqueComp)), (4, .pruned (.multPruned) (.noCliqueComp)), (5, .pruned (.multPruned) (.multPruned)), (8, .pruned (.multPruned) (.multPruned)), (10, .ordinaryDirect [0, 2, 4, 6, 8, 10, 12, 14, 16, 18] [0, 1, 20, 21]), (20, .pruned (.noClique (.colorBound [37748772, 34376548368, 67108928, 268435712, 1073742848, 4294971392, 17179885568, 68719542272, 274878169088])) (.multPruned))]),
  (63, (some (4, .colorBound [1048576])), [(2, .pruned (.multPruned) (.noCliqueComp)), (4, .pruned (.multPruned) (.noCliqueComp)), (5, .pruned (.multPruned) (.noCliqueComp)), (8, .pruned (.multPruned) (.multPruned)), (10, .pruned (.noAdmissibleLead (.colorBound [1048576])) (.noCliqueComp)), (20, .ordinaryDirect [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] [0, 20])])
]

private theorem cert_n40_s1_ok :
    checkOrderRangeCerts 40 32 64 entries_n40_s1 residuals_n40_s1 = true := by
  decide +kernel

def residuals_n40 : List (Nat × Nat) :=
  residuals_n40_s0 ++ residuals_n40_s1

theorem order_40_classified {mask p q : Nat} {T : Finset (Nat × Nat)}
    (hle : mask ≤ complementMask 40 mask) (hp : 0 < p) (hq : 0 < q)
    (hreal : RealizesDivisorGraph 40 mask p q T)
    (hprune : PruningHyp 40 mask p q ∨ PruningHyp 40 (complementMask 40 mask) q p) :
    (∀ k, (shortCells k T).card ≤ k) ∨ (mask, p) ∈ residuals_n40 := by
  have hpq : p * q = 40 := hreal.prod_eq
  have hlt_half := mask_lt_half_of_le_complement hle hprune
  have hlt_tot : mask < 64 := by
    have hval : allClassesMask 40 / 2 + 1 = 64 := by decide
    omega
  by_cases hp1 : p = 1
  · subst hp1; have hq40 : q = 40 := by omega
    subst hq40; exact Or.inl (trivial_p_one_triangle_le hreal hprune)
  · by_cases hpn : p = 40
    · subst hpn; have hq1 : q = 1 := by nlinarith
      subst hq1; exact Or.inl (trivial_p_n_triangle_le hreal hprune)
    · have hp_gt : 1 < p := by omega
      have hp_lt : p < 40 := by
        have : p ≤ 40 := by rw [← hpq]; exact Nat.le_mul_of_pos_right p hq
        omega
      by_cases h0 : mask < 32
      · rcases checkOrderRangeCerts_sound cert_n40_s0_ok (Nat.zero_le mask) h0 hp_gt hp_lt hreal hprune with h | hr
        · exact Or.inl h
        · exact Or.inr (by simp [residuals_n40, hr])
      · 
        rcases checkOrderRangeCerts_sound cert_n40_s1_ok (Nat.le_of_not_lt h0) hlt_tot hp_gt hp_lt hreal hprune with h | hr
        · exact Or.inl h
        · exact Or.inr (by simp [residuals_n40, hr])

def residuals_n41 : List (Nat × Nat) := []

noncomputable def entries_n41 : OrderEntries := []

private theorem cert_n41_ok :
    checkOrderCerts 41 entries_n41 residuals_n41 = true := by
  decide +kernel

theorem order_41_classified {mask p q : Nat} {T : Finset (Nat × Nat)}
    (hle : mask ≤ complementMask 41 mask) (hp : 0 < p) (hq : 0 < q)
    (hreal : RealizesDivisorGraph 41 mask p q T)
    (hprune : PruningHyp 41 mask p q ∨ PruningHyp 41 (complementMask 41 mask) q p) :
    (∀ k, (shortCells k T).card ≤ k) ∨ (mask, p) ∈ residuals_n41 :=
  checkOrderCerts_sound cert_n41_ok hle hp hq hreal hprune

def residuals_n42_s0 : List (Nat × Nat) := [(14, 7)]

noncomputable def entries_n42_s0 : OrderEntries := [
  (0, none, [(2, .pruned (.noClique (.colorBound [])) (.multPruned)), (3, .pruned (.noCliquePrev) (.multPruned)), (6, .pruned (.noCliquePrev) (.multPruned)), (7, .pruned (.noCliquePrev) (.multPruned)), (14, .pruned (.noCliquePrev) (.multPruned)), (21, .pruned (.noCliquePrev) (.multPruned))]),
  (1, none, [(2, .ordinaryDirect [0, 1] [0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40]), (3, .pruned (.multPruned) (.multPruned)), (6, .pruned (.multPruned) (.multPruned)), (7, .pruned (.multPruned) (.multPruned)), (14, .pruned (.multPruned) (.multPruned)), (21, .pruned (.multPruned) (.multPruned))]),
  (2, none, [(2, .pruned (.multPruned) (.multPruned)), (3, .ordinaryDirect [0, 2, 4] [0, 1, 6, 7, 12, 13, 18, 19, 24, 25, 30, 31, 36, 37]), (6, .pruned (.multPruned) (.multPruned)), (7, .pruned (.multPruned) (.multPruned)), (14, .pruned (.multPruned) (.multPruned)), (21, .pruned (.noClique (.colorBound [279241031940, 1116695757840])) (.multPruned))]),
  (3, none, [(2, .pruned (.multPruned) (.multPruned)), (3, .ordinaryDirect [0, 1, 2] [0, 3, 6, 9, 12, 15, 18, 21, 24, 27, 30, 33, 36, 39]), (6, .pruned (.multPruned) (.multPruned)), (7, .pruned (.multPruned) (.multPruned)), (14, .pruned (.multPruned) (.multPruned)), (21, .pruned (.noClique (.colorBound [1256316281874, 2478809680164])) (.multPruned))]),
  (4, none, [(2, .ordinaryDirect [0, 3] [0, 1, 2, 6, 7, 8, 12, 13, 14, 18, 19, 20, 24, 25, 26, 30, 31, 32, 36, 37, 38]), (3, .pruned (.multPruned) (.multPruned)), (6, .pruned (.multPruned) (.multPruned)), (7, .pruned (.multPruned) (.multPruned)), (14, .pruned (.noClique (.colorBound [558479999496])) (.multPruned)), (21, .pruned (.multPruned) (.multPruned))]),
  (5, none, [(2, .ordinaryDirect [0, 1] [0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40]), (3, .pruned (.multPruned) (.multPruned)), (6, .pruned (.multPruned) (.multPruned)), (7, .pruned (.multPruned) (.multPruned)), (14, .pruned (.noClique (.colorBound [2897669171754])) (.multPruned)), (21, .pruned (.multPruned) (.multPruned))]),
  (6, none, [(2, .pruned (.multPruned) (.multPruned)), (3, .ordinaryDirect [0, 2, 4] [0, 1, 6, 7, 12, 13, 18, 19, 24, 25, 30, 31, 36, 37]), (6, .pruned (.multPruned) (.multPruned)), (7, .pruned (.multPruned) (.multPruned)), (14, .pruned (.multPruned) (.multPruned)), (21, .pruned (.multPruned) (.multPruned))]),
  (7, none, [(2, .pruned (.multPruned) (.multPruned)), (3, .pruned (.multPruned) (.multPruned)), (6, .ordinaryDirect [0, 1, 2, 3, 4, 5] [0, 6, 12, 18, 24, 30, 36]), (7, .pruned (.multPruned) (.multPruned)), (14, .pruned (.multPruned) (.multPruned)), (21, .pruned (.multPruned) (.multPruned))]),
  (8, none, [(2, .pruned (.multPruned) (.multPruned)), (3, .pruned (.multPruned) (.multPruned)), (6, .pruned (.multPruned) (.multPruned)), (7, .ordinaryDirect [0, 6, 12, 18, 24, 30, 36] [0, 1, 2, 3, 4, 5]), (14, .pruned (.noClique (.colorBound [64, 4096, 262144, 16777216, 1073741824, 68719476736])) (.multPruned)), (21, .pruned (.noCliquePrev) (.multPruned))]),
  (9, none, [(2, .pruned (.multPruned) (.multPruned)), (3, .pruned (.multPruned) (.multPruned)), (6, .pruned (.multPruned) (.multPruned)), (7, .pruned (.multPruned) (.noPairClique 2 (.colorBound [1116964128272, 34359803904]))), (14, .pruned (.multPruned) (.multPruned)), (21, .pruned (.multPruned) (.multPruned))]),
  (10, none, [(2, .pruned (.multPruned) (.multPruned)), (3, .pruned (.multPruned) (.multPruned)), (6, .pruned (.multPruned) (.multPruned)), (7, .ordinaryDirect [0, 2, 4, 6, 8, 10, 12] [0, 1, 14, 15, 28, 29]), (14, .pruned (.noClique (.colorBound [1073807364, 4295229456, 17180917824, 68723671296, 274894685184, 1099578740736])) (.multPruned)), (21, .pruned (.noCliquePrev) (.multPruned))]),
  (11, none, [(2, .pruned (.multPruned) (.multPruned)), (3, .pruned (.multPruned) (.multPruned)), (6, .pruned (.multPruned) (.multPruned)), (7, .pruned (.multPruned) (.noPairClique 3 (.colorBound []))), (14, .pruned (.multPruned) (.multPruned)), (21, .pruned (.noClique (.colorBound [18, 36, 2216204181568, 2304, 277042299904, 1099579265024, 138521149440, 4328783872, 69260541952])) (.multPruned))]),
  (12, none, [(2, .pruned (.multPruned) (.multPruned)), (3, .pruned (.multPruned) (.multPruned)), (6, .pruned (.multPruned) (.multPruned)), (7, .ordinaryDirect [0, 3, 6, 9, 12, 15, 18] [0, 1, 2, 21, 22, 23]), (14, .pruned (.noClique (.colorBound [16777224, 134217792, 1073742336, 8589938688, 68719509504, 549756076032])) (.multPruned)), (21, .pruned (.noCliquePrev) (.multPruned))]),
  (13, none, [(2, .pruned (.multPruned) (.multPruned)), (3, .pruned (.multPruned) (.multPruned)), (6, .pruned (.multPruned) (.multPruned)), (7, .pruned (.multPruned) (.noPairClique 2 (.colorBound [1116964193296]))), (14, .pruned (.noClique (.colorBound [42, 2199157481536, 526848, 8589938688, 33718272, 549756076032, 138521083904, 2164260864, 69256347648])) (.multPruned)), (21, .pruned (.multPruned) (.multPruned))]),
  (14, none, [(2, .pruned (.multPruned) (.multPruned)), (3, .pruned (.multPruned) (.multPruned)), (6, .pruned (.multPruned) (.multPruned)), (7, .residual), (14, .pruned (.noClique (.colorBound [65548, 4294967824, 17315135552, 68723704064, 274894685184, 1108168675328, 549756076032, 1073741824])) (.multPruned)), (21, .pruned (.noCliquePrev) (.multPruned))]),
  (15, none, [(2, .pruned (.multPruned) (.multPruned)), (3, .pruned (.multPruned) (.multPruned)), (6, .pruned (.multPruned) (.multPruned)), (7, .ordinaryDirect [0, 1, 2, 3, 4, 5, 6] [0, 7, 14, 21, 28, 35]), (14, .pruned (.noClique (.colorBound [69260574978, 138521149956, 277042299912, 554084599824, 1108169199648, 2216338399296])) (.multPruned)), (21, .pruned (.noCliquePrev) (.multPruned))]),
  (16, none, [(2, .ordinaryDirect [0, 7] [0, 1, 2, 3, 4, 5, 6, 14, 15, 16, 17, 18, 19, 20, 28, 29, 30, 31, 32, 33, 34]), (3, .pruned (.multPruned) (.multPruned)), (6, .pruned (.noClique (.colorBound [34359738496])) (.multPruned)), (7, .pruned (.multPruned) (.multPruned)), (14, .pruned (.multPruned) (.multPruned)), (21, .pruned (.multPruned) (.multPruned))]),
  (17, none, [(2, .ordinaryDirect [0, 1] [0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40]), (3, .pruned (.multPruned) (.multPruned)), (6, .pruned (.noClique (.colorBound [2373548910754])) (.multPruned)), (7, .pruned (.multPruned) (.multPruned)), (14, .pruned (.multPruned) (.multPruned)), (21, .pruned (.multPruned) (.multPruned))]),
  (18, none, [(2, .pruned (.multPruned) (.multPruned)), (3, .pruned (.multPruned) (.multPruned)), (6, .pruned (.multPruned) (.multPruned)), (7, .pruned (.multPruned) (.multPruned)), (14, .pruned (.multPruned) (.multPruned)), (21, .pruned (.multPruned) (.multPruned))]),
  (19, none, [(2, .pruned (.multPruned) (.multPruned)), (3, .ordinaryDirect [0, 1, 2] [0, 3, 6, 9, 12, 15, 18, 21, 24, 27, 30, 33, 36, 39]), (6, .pruned (.multPruned) (.multPruned)), (7, .pruned (.multPruned) (.multPruned)), (14, .pruned (.multPruned) (.multPruned)), (21, .pruned (.multPruned) (.multPruned))]),
  (20, none, [(2, .pruned (.multPruned) (.multPruned)), (3, .pruned (.multPruned) (.multPruned)), (6, .pruned (.multPruned) (.multPruned)), (7, .pruned (.multPruned) (.multPruned)), (14, .pruned (.multPruned) (.multPruned)), (21, .pruned (.multPruned) (.multPruned))]),
  (21, none, [(2, .ordinaryDirect [0, 1] [0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40]), (3, .pruned (.multPruned) (.multPruned)), (6, .pruned (.multPruned) (.multPruned)), (7, .pruned (.multPruned) (.multPruned)), (14, .pruned (.multPruned) (.multPruned)), (21, .pruned (.multPruned) (.multPruned))]),
  (22, none, [(2, .pruned (.multPruned) (.multPruned)), (3, .pruned (.multPruned) (.multPruned)), (6, .pruned (.multPruned) (.multPruned)), (7, .pruned (.multPruned) (.multPruned)), (14, .pruned (.multPruned) (.multPruned)), (21, .pruned (.multPruned) (.multPruned))]),
  (23, none, [(2, .pruned (.multPruned) (.multPruned)), (3, .pruned (.multPruned) (.multPruned)), (6, .ordinaryDirect [0, 1, 2, 3, 4, 5] [0, 6, 12, 18, 24, 30, 36]), (7, .pruned (.multPruned) (.multPruned)), (14, .pruned (.multPruned) (.multPruned)), (21, .pruned (.multPruned) (.multPruned))]),
  (24, none, [(2, .pruned (.multPruned) (.multPruned)), (3, .pruned (.multPruned) (.multPruned)), (6, .pruned (.multPruned) (.multPruned)), (7, .ordinaryDirect [0, 6, 12, 18, 24, 30, 36] [0, 1, 2, 3, 4, 5]), (14, .pruned (.multPruned) (.multPruned)), (21, .pruned (.multPruned) (.multPruned))]),
  (25, none, [(2, .pruned (.multPruned) (.multPruned)), (3, .pruned (.multPruned) (.multPruned)), (6, .pruned (.multPruned) (.multPruned)), (7, .pruned (.multPruned) (.noClique (.colorBound [837723144972, 1116964193296]))), (14, .ordinaryDirect [0, 1, 6, 7, 12, 13, 18, 19, 24, 25, 30, 31, 36, 37] [0, 2, 4]), (21, .pruned (.multPruned) (.multPruned))]),
  (26, none, [(2, .pruned (.multPruned) (.multPruned)), (3, .pruned (.multPruned) (.multPruned)), (6, .pruned (.multPruned) (.multPruned)), (7, .ordinaryDirect [0, 2, 4, 6, 8, 10, 12] [0, 1, 14, 15, 28, 29]), (14, .pruned (.multPruned) (.multPruned)), (21, .pruned (.multPruned) (.multPruned))]),
  (27, none, [(2, .pruned (.multPruned) (.multPruned)), (3, .pruned (.multPruned) (.multPruned)), (6, .pruned (.multPruned) (.multPruned)), (7, .pruned (.multPruned) (.noClique (.colorBound [558482113032, 268435456]))), (14, .pruned (.multPruned) (.multPruned)), (21, .pruned (.multPruned) (.multPruned))]),
  (28, none, [(2, .pruned (.multPruned) (.multPruned)), (3, .pruned (.multPruned) (.multPruned)), (6, .pruned (.multPruned) (.multPruned)), (7, .ordinaryDirect [0, 3, 6, 9, 12, 15, 18] [0, 1, 2, 21, 22, 23]), (14, .pruned (.multPruned) (.multPruned)), (21, .pruned (.multPruned) (.multPruned))]),
  (29, none, [(2, .pruned (.multPruned) (.multPruned)), (3, .pruned (.multPruned) (.multPruned)), (6, .pruned (.multPruned) (.multPruned)), (7, .pruned (.multPruned) (.noClique (.colorBound [279243145476, 1116964193296]))), (14, .ordinaryDirect [0, 1, 6, 7, 12, 13, 18, 19, 24, 25, 30, 31, 36, 37] [0, 2, 4]), (21, .pruned (.multPruned) (.multPruned))]),
  (30, none, [(2, .pruned (.multPruned) (.multPruned)), (3, .pruned (.multPruned) (.multPruned)), (6, .pruned (.multPruned) (.multPruned)), (7, .pruned (.multPruned) (.multPruned)), (14, .pruned (.multPruned) (.multPruned)), (21, .pruned (.multPruned) (.multPruned))]),
  (31, none, [(2, .pruned (.multPruned) (.multPruned)), (3, .pruned (.multPruned) (.multPruned)), (6, .pruned (.multPruned) (.multPruned)), (7, .pruned (.multPruned) (.noClique (.colorBound [2113536, 268435456]))), (14, .ordinaryDirect [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] [0, 14, 28]), (21, .pruned (.multPruned) (.multPruned))])
]

private theorem cert_n42_s0_ok :
    checkOrderRangeCerts 42 0 32 entries_n42_s0 residuals_n42_s0 = true := by
  decide +kernel

def residuals_n42_s1 : List (Nat × Nat) := [(43, 21), (50, 3)]

noncomputable def entries_n42_s1 : OrderEntries := [
  (32, none, [(2, .pruned (.multPruned) (.multPruned)), (3, .ordinaryDirect [0, 14, 28] [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]), (6, .pruned (.noClique (.colorBound [16384, 268435456])) (.multPruned)), (7, .pruned (.multPruned) (.multPruned)), (14, .pruned (.multPruned) (.multPruned)), (21, .pruned (.noCliquePrev) (.multPruned))]),
  (33, none, [(2, .pruned (.multPruned) (.multPruned)), (3, .pruned (.multPruned) (.noPairClique 2 (.colorBound [4294967824, 17180917824, 68723671296, 34376516608, 1099578740736, 262144, 274877906944]))), (6, .pruned (.multPruned) (.multPruned)), (7, .pruned (.multPruned) (.multPruned)), (14, .pruned (.multPruned) (.multPruned)), (21, .pruned (.multPruned) (.multPruned))]),
  (34, none, [(2, .pruned (.multPruned) (.multPruned)), (3, .ordinaryDirect [0, 2, 4] [0, 1, 6, 7, 12, 13, 18, 19, 24, 25, 30, 31, 36, 37]), (6, .pruned (.noClique (.colorBound [279241048324, 1116964193296])) (.multPruned)), (7, .pruned (.multPruned) (.multPruned)), (14, .pruned (.multPruned) (.multPruned)), (21, .pruned (.noCliquePrev) (.multPruned))]),
  (35, none, [(2, .pruned (.multPruned) (.multPruned)), (3, .ordinaryDirect [0, 1, 2] [0, 3, 6, 9, 12, 15, 18, 21, 24, 27, 30, 33, 36, 39]), (6, .pruned (.multPruned) (.multPruned)), (7, .pruned (.multPruned) (.multPruned)), (14, .pruned (.multPruned) (.multPruned)), (21, .pruned (.noClique (.colorBound [1256584717330, 2478809696548])) (.multPruned))]),
  (36, none, [(2, .pruned (.multPruned) (.multPruned)), (3, .pruned (.multPruned) (.multPruned)), (6, .pruned (.multPruned) (.multPruned)), (7, .pruned (.multPruned) (.multPruned)), (14, .pruned (.multPruned) (.multPruned)), (21, .pruned (.multPruned) (.multPruned))]),
  (37, none, [(2, .pruned (.multPruned) (.multPruned)), (3, .pruned (.multPruned) (.noClique (.colorBound [35435643012, 4295229456, 17180917824, 68723671296, 274894685184, 1099578740736]))), (6, .ordinaryDirect [0, 1, 14, 15, 28, 29] [0, 2, 4, 6, 8, 10, 12]), (7, .pruned (.multPruned) (.multPruned)), (14, .pruned (.multPruned) (.multPruned)), (21, .pruned (.multPruned) (.multPruned))]),
  (38, none, [(2, .pruned (.multPruned) (.multPruned)), (3, .ordinaryDirect [0, 2, 4] [0, 1, 6, 7, 12, 13, 18, 19, 24, 25, 30, 31, 36, 37]), (6, .pruned (.multPruned) (.multPruned)), (7, .pruned (.multPruned) (.multPruned)), (14, .pruned (.multPruned) (.multPruned)), (21, .pruned (.multPruned) (.multPruned))]),
  (39, none, [(2, .pruned (.multPruned) (.multPruned)), (3, .pruned (.multPruned) (.noClique (.colorBound [34361835712, 4096, 262144, 16777216, 1073741824, 68719476736]))), (6, .ordinaryDirect [0, 1, 2, 3, 4, 5] [0, 6, 12, 18, 24, 30, 36]), (7, .pruned (.multPruned) (.multPruned)), (14, .pruned (.multPruned) (.multPruned)), (21, .pruned (.multPruned) (.multPruned))]),
  (40, none, [(2, .pruned (.multPruned) (.multPruned)), (3, .pruned (.multPruned) (.multPruned)), (6, .pruned (.multPruned) (.multPruned)), (7, .ordinaryDirect [0, 6, 12, 18, 24, 30, 36] [0, 1, 2, 3, 4, 5]), (14, .pruned (.multPruned) (.multPruned)), (21, .pruned (.noClique (.colorBound [16448, 268439552, 262144, 16777216, 1073741824, 68719476736])) (.multPruned))]),
  (41, none, [(2, .pruned (.multPruned) (.multPruned)), (3, .pruned (.multPruned) (.multPruned)), (6, .pruned (.multPruned) (.multPruned)), (7, .pruned (.multPruned) (.multPruned)), (14, .pruned (.multPruned) (.multPruned)), (21, .pruned (.multPruned) (.multPruned))]),
  (42, (some (6, .colorBound [2932031007402])), [(2, .pruned (.multPruned) (.multPruned)), (3, .pruned (.multPruned) (.noCliqueComp)), (6, .pruned (.multPruned) (.multPruned)), (7, .pruned (.multPruned) (.noCliqueComp)), (14, .pruned (.multPruned) (.multPruned)), (21, .ordinaryDirect [0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40] [0, 1])]),
  (43, (some (6, .colorBound [592841835144])), [(2, .pruned (.multPruned) (.multPruned)), (3, .pruned (.multPruned) (.noCliqueComp)), (6, .pruned (.multPruned) (.multPruned)), (7, .pruned (.multPruned) (.noCliqueComp)), (14, .pruned (.multPruned) (.multPruned)), (21, .residual)]),
  (44, none, [(2, .pruned (.multPruned) (.multPruned)), (3, .pruned (.multPruned) (.multPruned)), (6, .pruned (.multPruned) (.multPruned)), (7, .ordinaryDirect [0, 3, 6, 9, 12, 15, 18] [0, 1, 2, 21, 22, 23]), (14, .pruned (.multPruned) (.multPruned)), (21, .pruned (.noClique (.colorBound [16793608, 402653248, 1073742336, 8589938688, 68719509504, 549756076032])) (.multPruned))]),
  (45, none, [(2, .pruned (.multPruned) (.multPruned)), (3, .pruned (.multPruned) (.multPruned)), (6, .pruned (.multPruned) (.multPruned)), (7, .pruned (.multPruned) (.multPruned)), (14, .pruned (.multPruned) (.multPruned)), (21, .pruned (.multPruned) (.multPruned))]),
  (46, none, [(2, .pruned (.multPruned) (.multPruned)), (3, .pruned (.multPruned) (.multPruned)), (6, .pruned (.multPruned) (.multPruned)), (7, .pruned (.multPruned) (.noClique (.colorBound [2373551007906]))), (14, .pruned (.multPruned) (.multPruned)), (21, .ordinaryDirect [0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40] [0, 1])]),
  (47, (some (6, .colorBound [34361835648])), [(2, .pruned (.multPruned) (.multPruned)), (3, .pruned (.multPruned) (.noCliqueComp)), (6, .pruned (.multPruned) (.multPruned)), (7, .pruned (.multPruned) (.noCliqueComp)), (14, .pruned (.multPruned) (.multPruned)), (21, .ordinaryDirect [0, 1, 2, 3, 4, 5, 6, 14, 15, 16, 17, 18, 19, 20, 28, 29, 30, 31, 32, 33, 34] [0, 7])]),
  (48, none, [(2, .pruned (.multPruned) (.multPruned)), (3, .ordinaryDirect [0, 7, 14] [0, 1, 2, 3, 4, 5, 6, 21, 22, 23, 24, 25, 26, 27]), (6, .pruned (.noClique (.colorBound [268435584, 34359754752])) (.multPruned)), (7, .pruned (.multPruned) (.multPruned)), (14, .pruned (.multPruned) (.multPruned)), (21, .pruned (.noCliquePrev) (.multPruned))]),
  (49, none, [(2, .pruned (.multPruned) (.multPruned)), (3, .pruned (.multPruned) (.noPairClique 2 (.colorBound [4295229456, 17180917824, 68723671296, 274894685184, 1099578740736]))), (6, .pruned (.noClique (.colorBound [8530082, 2233919881216, 139888951296])) (.multPruned)), (7, .pruned (.multPruned) (.multPruned)), (14, .pruned (.multPruned) (.multPruned)), (21, .pruned (.multPruned) (.multPruned))]),
  (50, none, [(2, .pruned (.multPruned) (.multPruned)), (3, .residual), (6, .pruned (.noClique (.colorBound [279241032068, 1116964193296, 34359754752])) (.multPruned)), (7, .pruned (.multPruned) (.multPruned)), (14, .pruned (.multPruned) (.multPruned)), (21, .pruned (.noCliquePrev) (.multPruned))]),
  (51, none, [(2, .pruned (.multPruned) (.multPruned)), (3, .ordinaryDirect [0, 1, 2] [0, 3, 6, 9, 12, 15, 18, 21, 24, 27, 30, 33, 36, 39]), (6, .pruned (.noClique (.colorBound [1256584717458, 2513169434916])) (.multPruned)), (7, .pruned (.multPruned) (.multPruned)), (14, .pruned (.multPruned) (.multPruned)), (21, .pruned (.noCliquePrev) (.multPruned))]),
  (52, none, [(2, .pruned (.multPruned) (.multPruned)), (3, .pruned (.multPruned) (.multPruned)), (6, .pruned (.multPruned) (.multPruned)), (7, .pruned (.multPruned) (.multPruned)), (14, .pruned (.multPruned) (.multPruned)), (21, .pruned (.multPruned) (.multPruned))]),
  (53, none, [(2, .pruned (.multPruned) (.multPruned)), (3, .pruned (.multPruned) (.noClique (.colorBound [1075904516, 4295229456, 17180917824, 68723671296, 274894685184, 1099578740736]))), (6, .ordinaryDirect [0, 1, 14, 15, 28, 29] [0, 2, 4, 6, 8, 10, 12]), (7, .pruned (.multPruned) (.multPruned)), (14, .pruned (.multPruned) (.multPruned)), (21, .pruned (.multPruned) (.multPruned))]),
  (54, none, [(2, .pruned (.multPruned) (.multPruned)), (3, .pruned (.multPruned) (.multPruned)), (6, .pruned (.multPruned) (.multPruned)), (7, .pruned (.multPruned) (.multPruned)), (14, .pruned (.multPruned) (.multPruned)), (21, .pruned (.multPruned) (.multPruned))]),
  (55, none, [(2, .pruned (.multPruned) (.multPruned)), (3, .pruned (.multPruned) (.noClique (.colorBound [2097216, 4096, 262144, 16777216, 1073741824, 68719476736]))), (6, .ordinaryDirect [0, 1, 2, 3, 4, 5] [0, 6, 12, 18, 24, 30, 36]), (7, .pruned (.multPruned) (.multPruned)), (14, .pruned (.multPruned) (.multPruned)), (21, .pruned (.multPruned) (.multPruned))]),
  (56, none, [(2, .pruned (.multPruned) (.multPruned)), (3, .pruned (.multPruned) (.multPruned)), (6, .pruned (.multPruned) (.multPruned)), (7, .ordinaryDirect [0, 6, 12, 18, 24, 30, 36] [0, 1, 2, 3, 4, 5]), (14, .pruned (.multPruned) (.multPruned)), (21, .pruned (.noClique (.colorBound [268435648, 34359758848, 262144, 16777216, 1073741824, 68719476736])) (.multPruned))]),
  (57, none, [(2, .pruned (.multPruned) (.multPruned)), (3, .pruned (.multPruned) (.multPruned)), (6, .pruned (.multPruned) (.multPruned)), (7, .pruned (.multPruned) (.multPruned)), (14, .ordinaryDirect [0, 1, 6, 7, 12, 13, 18, 19, 24, 25, 30, 31, 36, 37] [0, 2, 4]), (21, .pruned (.multPruned) (.multPruned))]),
  (58, none, [(2, .pruned (.multPruned) (.multPruned)), (3, .pruned (.multPruned) (.noClique (.colorBound [2897671268906]))), (6, .pruned (.multPruned) (.multPruned)), (7, .pruned (.multPruned) (.multPruned)), (14, .pruned (.multPruned) (.multPruned)), (21, .ordinaryDirect [0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40] [0, 1])]),
  (59, (some (6, .colorBound [558482096648])), [(2, .pruned (.multPruned) (.multPruned)), (3, .pruned (.multPruned) (.noCliqueComp)), (6, .pruned (.multPruned) (.multPruned)), (7, .pruned (.multPruned) (.noCliqueComp)), (14, .pruned (.multPruned) (.multPruned)), (21, .ordinaryDirect [0, 1, 2, 6, 7, 8, 12, 13, 14, 18, 19, 20, 24, 25, 26, 30, 31, 32, 36, 37, 38] [0, 3])]),
  (60, none, [(2, .pruned (.multPruned) (.multPruned)), (3, .pruned (.multPruned) (.multPruned)), (6, .pruned (.multPruned) (.multPruned)), (7, .ordinaryDirect [0, 3, 6, 9, 12, 15, 18] [0, 1, 2, 21, 22, 23]), (14, .pruned (.multPruned) (.multPruned)), (21, .pruned (.noClique (.colorBound [285212808, 34493972544, 1073742336, 8589938688, 68719509504, 549756076032])) (.multPruned))]),
  (61, none, [(2, .pruned (.multPruned) (.multPruned)), (3, .pruned (.multPruned) (.multPruned)), (6, .pruned (.multPruned) (.multPruned)), (7, .pruned (.multPruned) (.multPruned)), (14, .ordinaryDirect [0, 1, 6, 7, 12, 13, 18, 19, 24, 25, 30, 31, 36, 37] [0, 2, 4]), (21, .pruned (.multPruned) (.multPruned))]),
  (62, none, [(2, .pruned (.multPruned) (.multPruned)), (3, .pruned (.multPruned) (.multPruned)), (6, .pruned (.multPruned) (.multPruned)), (7, .pruned (.multPruned) (.multPruned)), (14, .pruned (.multPruned) (.multPruned)), (21, .ordinaryDirect [0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40] [0, 1])]),
  (63, (some (6, .colorBound [2097152])), [(2, .pruned (.multPruned) (.multPruned)), (3, .pruned (.multPruned) (.noCliqueComp)), (6, .pruned (.multPruned) (.multPruned)), (7, .pruned (.multPruned) (.noCliqueComp)), (14, .pruned (.multPruned) (.multPruned)), (21, .ordinaryDirect [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20] [0, 21])])
]

private theorem cert_n42_s1_ok :
    checkOrderRangeCerts 42 32 64 entries_n42_s1 residuals_n42_s1 = true := by
  decide +kernel

def residuals_n42 : List (Nat × Nat) :=
  residuals_n42_s0 ++ residuals_n42_s1

theorem order_42_classified {mask p q : Nat} {T : Finset (Nat × Nat)}
    (hle : mask ≤ complementMask 42 mask) (hp : 0 < p) (hq : 0 < q)
    (hreal : RealizesDivisorGraph 42 mask p q T)
    (hprune : PruningHyp 42 mask p q ∨ PruningHyp 42 (complementMask 42 mask) q p) :
    (∀ k, (shortCells k T).card ≤ k) ∨ (mask, p) ∈ residuals_n42 := by
  have hpq : p * q = 42 := hreal.prod_eq
  have hlt_half := mask_lt_half_of_le_complement hle hprune
  have hlt_tot : mask < 64 := by
    have hval : allClassesMask 42 / 2 + 1 = 64 := by decide
    omega
  by_cases hp1 : p = 1
  · subst hp1; have hq42 : q = 42 := by omega
    subst hq42; exact Or.inl (trivial_p_one_triangle_le hreal hprune)
  · by_cases hpn : p = 42
    · subst hpn; have hq1 : q = 1 := by nlinarith
      subst hq1; exact Or.inl (trivial_p_n_triangle_le hreal hprune)
    · have hp_gt : 1 < p := by omega
      have hp_lt : p < 42 := by
        have : p ≤ 42 := by rw [← hpq]; exact Nat.le_mul_of_pos_right p hq
        omega
      by_cases h0 : mask < 32
      · rcases checkOrderRangeCerts_sound cert_n42_s0_ok (Nat.zero_le mask) h0 hp_gt hp_lt hreal hprune with h | hr
        · exact Or.inl h
        · exact Or.inr (by simp [residuals_n42, hr])
      · 
        rcases checkOrderRangeCerts_sound cert_n42_s1_ok (Nat.le_of_not_lt h0) hlt_tot hp_gt hp_lt hreal hprune with h | hr
        · exact Or.inl h
        · exact Or.inr (by simp [residuals_n42, hr])

def residuals_n43 : List (Nat × Nat) := []

noncomputable def entries_n43 : OrderEntries := []

private theorem cert_n43_ok :
    checkOrderCerts 43 entries_n43 residuals_n43 = true := by
  decide +kernel

theorem order_43_classified {mask p q : Nat} {T : Finset (Nat × Nat)}
    (hle : mask ≤ complementMask 43 mask) (hp : 0 < p) (hq : 0 < q)
    (hreal : RealizesDivisorGraph 43 mask p q T)
    (hprune : PruningHyp 43 mask p q ∨ PruningHyp 43 (complementMask 43 mask) q p) :
    (∀ k, (shortCells k T).card ≤ k) ∨ (mask, p) ∈ residuals_n43 :=
  checkOrderCerts_sound cert_n43_ok hle hp hq hreal hprune

def residuals_n44 : List (Nat × Nat) := []

noncomputable def entries_n44 : OrderEntries := [
  (0, none, [(2, .pruned (.noClique (.colorBound [])) (.noAdmissibleLead (.colorBound []))), (4, .pruned (.noCliquePrev) (.multPruned)), (11, .pruned (.noCliquePrev) (.multPruned)), (22, .pruned (.noCliquePrev) (.multPruned))]),
  (1, none, [(2, .ordinaryDirect [0, 1] [0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42]), (4, .pruned (.multPruned) (.multPruned)), (11, .pruned (.multPruned) (.multPruned)), (22, .pruned (.noClique (.colorBound [11719534092970])) (.multPruned))]),
  (2, none, [(2, .ordinaryDirect [0, 2] [0, 1, 4, 5, 8, 9, 12, 13, 16, 17, 20, 21, 24, 25, 28, 29, 32, 33, 36, 37, 40, 41]), (4, .pruned (.multPruned) (.multPruned)), (11, .pruned (.multPruned) (.multPruned)), (22, .pruned (.noClique (.colorBound [4691245417540])) (.multPruned))]),
  (3, none, [(2, .pruned (.multPruned) (.noClique (.colorBound [2064, 4194560, 8589938688, 65536, 1048576, 16777216, 268435456, 4294967296, 68719476736, 1099511627776]))), (4, .ordinaryDirect [0, 1, 2, 3] [0, 4, 8, 12, 16, 20, 24, 28, 32, 36, 40]), (11, .pruned (.multPruned) (.multPruned)), (22, .pruned (.noClique (.colorBound [2337034871330, 4691245417540, 9382499221640])) (.multPruned))]),
  (4, none, [(2, .pruned (.multPruned) (.noClique (.colorBound [2345624805922, 4691249611844, 9382499223688]))), (4, .pruned (.multPruned) (.multPruned)), (11, .ordinaryDirect [0, 4, 8, 12, 16, 20, 24, 28, 32, 36, 40] [0, 1, 2, 3]), (22, .pruned (.noClique (.colorBound [16, 256, 4096, 65536, 1048576, 16777216, 268435456, 4294967296, 68719476736, 1099511627776])) (.noAdmissibleLead (.colorBound [16, 256, 4096, 65536, 1048576, 16777216, 268435456, 4294967296, 68719476736, 1099511627776])))]),
  (5, none, [(2, .pruned (.multPruned) (.noClique (.colorBound [4691245419588, 4194304, 8589934592]))), (4, .pruned (.multPruned) (.multPruned)), (11, .pruned (.multPruned) (.noPairClique 2 (.colorBound []))), (22, .pruned (.noClique (.colorBound [10, 137438986256, 160, 2199023780096, 2148532736, 8392704, 34376523776, 134283264, 550024380416, 8800390086656, 68753031168, 1100048498688])) (.noAdmissibleLead (.colorBound [10, 137438986256, 160, 2199023780096, 2148532736, 8392704, 34376523776, 134283264, 550024380416, 8800390086656, 68753031168, 1100048498688])))]),
  (6, none, [(2, .pruned (.multPruned) (.noClique (.colorBound [2796202, 4194304, 11728121233408]))), (4, .pruned (.multPruned) (.multPruned)), (11, .ordinaryDirect [0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20] [0, 1, 22, 23]), (22, .pruned (.noClique (.colorBound [16777220, 67108880, 268435520, 1073742080, 4294968320, 17179873280, 68719493120, 274877972480, 1099511889920, 4398047559680])) (.noAdmissibleLead (.colorBound [16777220, 67108880, 268435520, 1073742080, 4294968320, 17179873280, 68719493120, 274877972480, 1099511889920, 4398047559680])))]),
  (7, none, [(2, .pruned (.multPruned) (.noClique (.colorBound [2048, 4194304, 8589934592]))), (4, .pruned (.multPruned) (.multPruned)), (11, .ordinaryDirect [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] [0, 11, 22, 33]), (22, .pruned (.noClique (.colorBound [17188261890, 34376523780, 68753047560, 137506095120, 275012190240, 550024380480, 1100048760960, 2200097521920, 4400195043840, 8800390087680])) (.noAdmissibleLead (.colorBound [17188261890, 34376523780, 68753047560, 137506095120, 275012190240, 550024380480, 1100048760960, 2200097521920, 4400195043840, 8800390087680])))]),
  (8, none, [(2, .ordinaryDirect [0, 11] [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32]), (4, .pruned (.noClique (.colorBound [8589936640])) (.multPruned)), (11, .pruned (.multPruned) (.multPruned)), (22, .pruned (.noCliquePrev) (.multPruned))]),
  (9, none, [(2, .ordinaryDirect [0, 1] [0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42]), (4, .pruned (.noClique (.colorBound [11728124029610])) (.multPruned)), (11, .pruned (.multPruned) (.multPruned)), (22, .pruned (.noCliquePrev) (.multPruned))]),
  (10, none, [(2, .pruned (.multPruned) (.noClique (.colorBound [10, 32784, 160, 524544, 1049088, 4198400, 8396800, 134283264, 268566528, 2149580800, 34376515584, 68753031168, 550292684800, 8800387989504, 137438953472, 1099511627776, 2199023255552]))), (4, .pruned (.multPruned) (.multPruned)), (11, .pruned (.multPruned) (.multPruned)), (22, .pruned (.noClique (.colorBound [4699835354180])) (.multPruned))]),
  (11, none, [(2, .pruned (.multPruned) (.noClique (.colorBound [4194320, 256, 4096, 65536, 1048576, 16777216, 268435456, 4294967296, 68719476736, 1099511627776]))), (4, .ordinaryDirect [0, 1, 2, 3] [0, 4, 8, 12, 16, 20, 24, 28, 32, 36, 40]), (11, .pruned (.multPruned) (.multPruned)), (22, .pruned (.noClique (.colorBound [2345624805922, 4691245417540, 9382499223688])) (.multPruned))]),
  (12, none, [(2, .pruned (.multPruned) (.noClique (.colorBound [2337034871330, 4691249611844, 9382499221640]))), (4, .pruned (.multPruned) (.multPruned)), (11, .ordinaryDirect [0, 4, 8, 12, 16, 20, 24, 28, 32, 36, 40] [0, 1, 2, 3]), (22, .pruned (.noClique (.colorBound [8589936656, 256, 4096, 65536, 1048576, 16777216, 268435456, 4294967296, 68719476736, 1099511627776])) (.multPruned))]),
  (13, (some (4, .colorBound [4691249611844])), [(2, .pruned (.multPruned) (.noCliqueComp)), (4, .pruned (.multPruned) (.multPruned)), (11, .pruned (.multPruned) (.noCliqueComp)), (22, .ordinaryDirect [0, 1, 4, 5, 8, 9, 12, 13, 16, 17, 20, 21, 24, 25, 28, 29, 32, 33, 36, 37, 40, 41] [0, 2])]),
  (14, none, [(2, .pruned (.multPruned) (.noClique (.colorBound [2794154, 4194304, 11719531298816]))), (4, .pruned (.multPruned) (.multPruned)), (11, .ordinaryDirect [0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20] [0, 1, 22, 23]), (22, .pruned (.noClique (.colorBound [8606713860, 67108880, 268435520, 1073742080, 4294968320, 17179873280, 68719493120, 274877972480, 1099511889920, 4398047559680])) (.multPruned))]),
  (15, (some (4, .colorBound [4194304])), [(2, .pruned (.multPruned) (.noCliqueComp)), (4, .pruned (.multPruned) (.multPruned)), (11, .pruned (.multPruned) (.noCliqueComp)), (22, .ordinaryDirect [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21] [0, 22])])
]

private theorem cert_n44_ok :
    checkOrderCerts 44 entries_n44 residuals_n44 = true := by
  decide +kernel

theorem order_44_classified {mask p q : Nat} {T : Finset (Nat × Nat)}
    (hle : mask ≤ complementMask 44 mask) (hp : 0 < p) (hq : 0 < q)
    (hreal : RealizesDivisorGraph 44 mask p q T)
    (hprune : PruningHyp 44 mask p q ∨ PruningHyp 44 (complementMask 44 mask) q p) :
    (∀ k, (shortCells k T).card ≤ k) ∨ (mask, p) ∈ residuals_n44 :=
  checkOrderCerts_sound cert_n44_ok hle hp hq hreal hprune

def residuals_n45 : List (Nat × Nat) := []

noncomputable def entries_n45 : OrderEntries := [
  (0, none, [(3, .pruned (.noClique (.colorBound [])) (.noAdmissibleLead (.colorBound []))), (5, .pruned (.noCliquePrev) (.multPruned)), (9, .pruned (.noCliquePrev) (.multPruned)), (15, .pruned (.noCliquePrev) (.multPruned))]),
  (1, none, [(3, .ordinaryDirect [0, 1, 2] [0, 3, 6, 9, 12, 15, 18, 21, 24, 27, 30, 33, 36, 39, 42]), (5, .pruned (.multPruned) (.multPruned)), (9, .pruned (.multPruned) (.multPruned)), (15, .pruned (.noClique (.colorBound [8953132556434, 20070994692356])) (.multPruned))]),
  (2, none, [(3, .ordinaryDirect [0, 3, 6] [0, 1, 2, 9, 10, 11, 18, 19, 20, 27, 28, 29, 36, 37, 38]), (5, .pruned (.multPruned) (.multPruned)), (9, .pruned (.multPruned) (.multPruned)), (15, .pruned (.noClique (.colorBound [549757915144, 4406653222976])) (.multPruned))]),
  (3, none, [(3, .pruned (.multPruned) (.noClique (.colorBound [544, 263168, 134250496, 68720525312, 33554432, 1073741824, 34359738368, 1099511627776]))), (5, .ordinaryDirect [0, 1, 2, 3, 4] [0, 5, 10, 15, 20, 25, 30, 35, 40]), (9, .pruned (.multPruned) (.multPruned)), (15, .pruned (.noClique (.colorBound [2201240012866, 4539784761476, 9079837696264, 18159675916304])) (.multPruned))]),
  (4, none, [(3, .ordinaryDirect [0, 5, 10] [0, 1, 2, 3, 4, 15, 16, 17, 18, 19, 30, 31, 32, 33, 34]), (5, .pruned (.multPruned) (.multPruned)), (9, .pruned (.noClique (.colorBound [34360786976, 1099545183232])) (.multPruned)), (15, .pruned (.noCliquePrev) (.multPruned))]),
  (5, none, [(3, .ordinaryDirect [0, 1, 2] [0, 3, 6, 9, 12, 15, 18, 21, 24, 27, 30, 33, 36, 39, 42]), (5, .pruned (.multPruned) (.multPruned)), (9, .pruned (.noClique (.colorBound [10052677739666, 20105355479332])) (.multPruned)), (15, .pruned (.noCliquePrev) (.multPruned))]),
  (6, none, [(3, .pruned (.multPruned) (.noClique (.colorBound [146, 16644, 33280, 68719544320, 8658944, 138543104, 537395200, 2214592512, 17448304640, 1073741824, 141733920768, 20066087206912, 8796093022208]))), (5, .pruned (.multPruned) (.multPruned)), (9, .pruned (.multPruned) (.multPruned)), (15, .pruned (.noClique (.colorBound [584118702120, 5506198406208])) (.multPruned))]),
  (7, none, [(3, .pruned (.multPruned) (.noClique (.colorBound [33280, 1074003968, 134217728, 68719476736]))), (5, .pruned (.multPruned) (.multPruned)), (9, .ordinaryDirect [0, 1, 2, 3, 4, 5, 6, 7, 8] [0, 9, 18, 27, 36]), (15, .pruned (.noClique (.colorBound [137707914242, 275415828484, 549757915144, 1101663313936, 2203326627872, 4406653222976, 8813306511488, 17626613022976])) (.multPruned))]),
  (8, none, [(3, .pruned (.multPruned) (.noClique (.colorBound [137707914242, 275415828484, 550831656968, 1101663313936, 2203326627872, 4406653255744, 8813306511488, 17626613022976]))), (5, .ordinaryDirect [0, 9, 18, 27, 36] [0, 1, 2, 3, 4, 5, 6, 7, 8]), (9, .pruned (.multPruned) (.multPruned)), (15, .pruned (.noClique (.colorBound [512, 262144, 134217728, 68719476736])) (.noAdmissibleLead (.colorBound [512, 262144, 134217728, 68719476736])))]),
  (9, none, [(3, .pruned (.multPruned) (.noClique (.colorBound [549757915176, 4406653224000, 32768, 1048576, 33554432, 1073741824, 34359738368, 1099511627776]))), (5, .pruned (.multPruned) (.noPairClique 3 (.colorBound [4406653255744]))), (9, .pruned (.multPruned) (.multPruned)), (15, .pruned (.noClique (.colorBound [146, 16644, 17609903309312, 2269957392384, 9071248023552, 141872463872])) (.noAdmissibleLead (.colorBound [146, 16644, 17609903309312, 2269957392384, 9071248023552, 141872463872])))]),
  (10, none, [(3, .pruned (.multPruned) (.noClique (.colorBound [9362, 18724, 32768, 306774016, 613548032, 1073741824, 10052370956288, 20104741912576]))), (5, .ordinaryDirect [0, 3, 6, 9, 12] [0, 1, 2, 15, 16, 17, 30, 31, 32]), (9, .pruned (.multPruned) (.multPruned)), (15, .pruned (.noClique (.colorBound [8590196744, 68721573952, 549772591616, 4398180732928])) (.noAdmissibleLead (.colorBound [8590196744, 68721573952, 549772591616, 4398180732928])))]),
  (11, none, [(3, .pruned (.multPruned) (.noClique (.colorBound [32, 1024, 32768, 1048576, 33554432, 1073741824, 34359738368, 1099511627776]))), (5, .ordinaryDirect [0, 1, 2, 3, 4] [0, 5, 10, 15, 20, 25, 30, 35, 40]), (9, .pruned (.multPruned) (.multPruned)), (15, .pruned (.noClique (.colorBound [2269959489602, 4539918979204, 9079837958408, 18159675916816])) (.noAdmissibleLead (.colorBound [2269959489602, 4539918979204, 9079837958408, 18159675916816])))]),
  (12, none, [(3, .pruned (.multPruned) (.noPairClique 1 (.colorBound [4228, 8456, 16793616, 4406636478464, 8813272956928, 4325376, 4303355904, 275414777856, 550829555712, 2147483648, 17592186044416]))), (5, .pruned (.multPruned) (.multPruned)), (9, .pruned (.multPruned) (.multPruned)), (15, .pruned (.noClique (.colorBound [34360787488, 1099545445376, 134217728, 68719476736])) (.multPruned))]),
  (13, (some (9, .colorBound [550831656968, 4406653255744])), [(3, .pruned (.multPruned) (.noCliqueComp)), (5, .pruned (.multPruned) (.noCliqueComp)), (9, .pruned (.multPruned) (.multPruned)), (15, .ordinaryDirect [0, 1, 2, 9, 10, 11, 18, 19, 20, 27, 28, 29, 36, 37, 38] [0, 3, 6])]),
  (14, none, [(3, .pruned (.multPruned) (.noClique (.colorBound [8338, 18692, 32768, 273219584, 612499456, 1073741824, 8952859328512, 20070382174208]))), (5, .ordinaryDirect [0, 3, 6, 9, 12] [0, 1, 2, 15, 16, 17, 30, 31, 32]), (9, .pruned (.multPruned) (.multPruned)), (15, .pruned (.noClique (.colorBound [42950983720, 1168266757184, 549772591616, 4398180732928])) (.multPruned))]),
  (15, (some (9, .colorBound [32768, 1073741824])), [(3, .pruned (.multPruned) (.noCliqueComp)), (5, .pruned (.multPruned) (.noCliqueComp)), (9, .pruned (.multPruned) (.multPruned)), (15, .ordinaryDirect [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] [0, 15, 30])])
]

private theorem cert_n45_ok :
    checkOrderCerts 45 entries_n45 residuals_n45 = true := by
  decide +kernel

theorem order_45_classified {mask p q : Nat} {T : Finset (Nat × Nat)}
    (hle : mask ≤ complementMask 45 mask) (hp : 0 < p) (hq : 0 < q)
    (hreal : RealizesDivisorGraph 45 mask p q T)
    (hprune : PruningHyp 45 mask p q ∨ PruningHyp 45 (complementMask 45 mask) q p) :
    (∀ k, (shortCells k T).card ≤ k) ∨ (mask, p) ∈ residuals_n45 :=
  checkOrderCerts_sound cert_n45_ok hle hp hq hreal hprune

def residuals_n46 : List (Nat × Nat) := []

noncomputable def entries_n46 : OrderEntries := [
  (0, none, [(2, .pruned (.noClique (.colorBound [])) (.multPruned)), (23, .pruned (.noCliquePrev) (.multPruned))]),
  (1, none, [(2, .ordinaryDirect [0, 1] [0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 44]), (23, .pruned (.multPruned) (.multPruned))]),
  (2, none, [(2, .pruned (.multPruned) (.multPruned)), (23, .ordinaryDirect [0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 44] [0, 1])]),
  (3, none, [(2, .pruned (.multPruned) (.multPruned)), (23, .ordinaryDirect [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22] [0, 23])])
]

private theorem cert_n46_ok :
    checkOrderCerts 46 entries_n46 residuals_n46 = true := by
  decide +kernel

theorem order_46_classified {mask p q : Nat} {T : Finset (Nat × Nat)}
    (hle : mask ≤ complementMask 46 mask) (hp : 0 < p) (hq : 0 < q)
    (hreal : RealizesDivisorGraph 46 mask p q T)
    (hprune : PruningHyp 46 mask p q ∨ PruningHyp 46 (complementMask 46 mask) q p) :
    (∀ k, (shortCells k T).card ≤ k) ∨ (mask, p) ∈ residuals_n46 :=
  checkOrderCerts_sound cert_n46_ok hle hp hq hreal hprune

def residuals_n47 : List (Nat × Nat) := []

noncomputable def entries_n47 : OrderEntries := []

private theorem cert_n47_ok :
    checkOrderCerts 47 entries_n47 residuals_n47 = true := by
  decide +kernel

theorem order_47_classified {mask p q : Nat} {T : Finset (Nat × Nat)}
    (hle : mask ≤ complementMask 47 mask) (hp : 0 < p) (hq : 0 < q)
    (hreal : RealizesDivisorGraph 47 mask p q T)
    (hprune : PruningHyp 47 mask p q ∨ PruningHyp 47 (complementMask 47 mask) q p) :
    (∀ k, (shortCells k T).card ≤ k) ∨ (mask, p) ∈ residuals_n47 :=
  checkOrderCerts_sound cert_n47_ok hle hp hq hreal hprune

end ShorAndStrongTriangle
