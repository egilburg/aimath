module

public import Mathlib.Tactic
public import SharpCubicCodeCompletion.CoreDefs
public import SharpCubicCodeCompletion.IntervalFactorization
public import ShorAndStrongTriangle.Cap4Foundations

/-!
# Cubic Structure Lemma (`lem:structure` and `eq:gap`) (`SharpCubicCodeCompletion`)

This module formalizes the De Felice cubic positivity theorem and structural decomposition
for finite maximal codes `C ⊆ A*` with `nonACount a w ≤ 3`:
1. `nonALayer` and `nonADeg`: stratification of `FPS A ℤ` by `nonACount a`, layer multiplication,
   and bridge lemmas to `ShorAndStrongTriangle.bLayer` / `bDeg` over `AB`.
2. `binary_cap3_balanced_nonneg` & `binary_cap3_nonneg`: De Felice's 7-step positivity proof
   for `(bDeg P, bDeg Q) = (1, 1)` and combined positivity for all binary cap-3 maximal codes.
3. `coeff_in_zero_one_of_nonneg`: `{0, 1}` coefficient bound from `star_identity_of_factorization`.
4. `CubicFactorization`, `lem_structure`, `CubicFactorization.reverse`, and `eq_gap_layers`
   (`C₀, C₁, C₂, C₃` and `eq:gap`): lift from binary to arbitrary `[Fintype A]`.
-/

set_option autoImplicit false

@[expose] public section

namespace SharpCubicCodeCompletion

open BinaryNonfreeFactorization BoundedCodeFactors ReutenauerFactorization ShorAndStrongTriangle

section NonALayerAndDeg

variable {A : Type*} [DecidableEq A]

/-- Layer of `F : FPS A ℤ` supported on words with `nonACount a w = r`. -/
def nonALayer (a : A) (F : FPS A ℤ) (r : ℕ) : FPS A ℤ :=
  ⟨fun w => if nonACount a w = r then F.coeff w else 0⟩

@[simp]
theorem nonALayer_coeff (a : A) (F : FPS A ℤ) (r : ℕ) (w : List A) :
    (nonALayer a F r).coeff w = if nonACount a w = r then F.coeff w else 0 := rfl

/-- Maximum `nonACount a w` in the support of a polynomial `F : FPS A ℤ` (`0` otherwise). -/
noncomputable def nonADeg (a : A) (F : FPS A ℤ) : ℕ :=
  open Classical in if hF : F.IsPoly then hF.toFinset.sup (nonACount a) else 0

theorem nonALayer_isPoly (a : A) {F : FPS A ℤ} (hF : F.IsPoly) (r : ℕ) :
    (nonALayer a F r).IsPoly := by
  refine hF.subset ?_
  intro w hw
  simp only [mem_wsSupport, nonALayer_coeff] at hw ⊢
  split_ifs at hw <;> simp_all

theorem nonADeg_le_of_forall_nonACount_gt (a : A) {F : FPS A ℤ} {N : ℕ}
    (h : ∀ w : List A, N < nonACount a w → F.coeff w = 0) : nonADeg a F ≤ N := by
  classical
  by_cases hF : F.IsPoly
  · rw [nonADeg, dite_eq_left hF]
    refine Finset.sup_le fun w hw => ?_
    by_contra hlt
    exact (hF.mem_toFinset.mp hw) (h w (Nat.lt_of_not_ge hlt))
  · rw [nonADeg, dite_eq_right hF]
    exact Nat.zero_le N

theorem coeff_eq_zero_of_nonADeg_lt (a : A) {F : FPS A ℤ} (hF : F.IsPoly) {w : List A}
    (hw : nonADeg a F < nonACount a w) : F.coeff w = 0 := by
  classical
  by_contra hne
  have hmem : w ∈ hF.toFinset := hF.mem_toFinset.mpr hne
  have hle : nonACount a w ≤ hF.toFinset.sup (nonACount a) := Finset.le_sup hmem
  have hdeg : nonADeg a F = hF.toFinset.sup (nonACount a) := dite_eq_left hF
  omega

theorem nonADeg_le_iff (a : A) {F : FPS A ℤ} (hF : F.IsPoly) (N : ℕ) :
    nonADeg a F ≤ N ↔ ∀ w : List A, N < nonACount a w → F.coeff w = 0 := by
  constructor
  · intro hle w hw
    exact coeff_eq_zero_of_nonADeg_lt a hF (lt_of_le_of_lt hle hw)
  · exact nonADeg_le_of_forall_nonACount_gt a

theorem nonALayer_eq_zero_of_gt (a : A) {F : FPS A ℤ} (hF : F.IsPoly) {r : ℕ}
    (hr : nonADeg a F < r) : nonALayer a F r = 0 := by
  ext w
  simp only [nonALayer_coeff, zero_coeff]
  split_ifs with h
  · exact coeff_eq_zero_of_nonADeg_lt a hF (h ▸ hr)
  · rfl

theorem nonALayer_nonADeg_ne_zero (a : A) {F : FPS A ℤ} (hF : F.IsPoly) (hne : F ≠ 0) :
    nonALayer a F (nonADeg a F) ≠ 0 := by
  classical
  have hsupp : hF.toFinset.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    apply hne
    ext w
    by_contra hw
    have : w ∈ hF.toFinset := hF.mem_toFinset.mpr hw
    rw [hempty] at this
    simp at this
  obtain ⟨w, hw_mem, hw_sup⟩ := hF.toFinset.exists_mem_eq_sup hsupp (nonACount a)
  have hbw : nonACount a w = nonADeg a F := by rw [nonADeg, dite_eq_left hF, hw_sup]
  intro h0
  have := congrArg (fun G : FPS A ℤ => G.coeff w) h0
  simp only [nonALayer_coeff, hbw, ↓reduceIte, zero_coeff] at this
  exact (hF.mem_toFinset.mp hw_mem) this

theorem nonALayer_sum (a : A) {F : FPS A ℤ} (hF : F.IsPoly) :
    F = ∑ r ∈ Finset.range (nonADeg a F + 1), nonALayer a F r := by
  ext w
  rw [sum_coeff]
  by_cases hbw : nonACount a w ≤ nonADeg a F
  · rw [Finset.sum_eq_single (nonACount a w)]
    · simp
    · intro r _ hr
      simp [Ne.symm hr]
    · intro hmem
      simp only [Finset.mem_range] at hmem
      omega
  · have hlt : nonADeg a F < nonACount a w := by omega
    rw [coeff_eq_zero_of_nonADeg_lt a hF hlt, Finset.sum_eq_zero]
    intro r hr
    rw [Finset.mem_range] at hr
    rw [nonALayer_coeff, ite_eq_right (by omega)]

@[simp]
theorem nonALayer_zero (a : A) (r : ℕ) : nonALayer a (0 : FPS A ℤ) r = 0 := by
  ext w; simp

@[simp]
theorem nonALayer_add (a : A) (F G : FPS A ℤ) (r : ℕ) :
    nonALayer a (F + G) r = nonALayer a F r + nonALayer a G r := by
  ext w; by_cases h : nonACount a w = r <;> simp [h]

@[simp]
theorem nonALayer_neg (a : A) (F : FPS A ℤ) (r : ℕ) :
    nonALayer a (-F) r = -nonALayer a F r := by
  ext w; by_cases h : nonACount a w = r <;> simp [h]

@[simp]
theorem nonALayer_sub (a : A) (F G : FPS A ℤ) (r : ℕ) :
    nonALayer a (F - G) r = nonALayer a F r - nonALayer a G r := by
  ext w; by_cases h : nonACount a w = r <;> simp [h]

theorem nonALayer_one_zero (a : A) : nonALayer a (1 : FPS A ℤ) 0 = 1 := by
  ext w
  by_cases hw : w = []
  · subst hw; simp
  · simp [hw]

theorem nonALayer_one_pos (a : A) {r : ℕ} (hr : 0 < r) : nonALayer a (1 : FPS A ℤ) r = 0 := by
  ext w
  by_cases hw : w = []
  · subst hw; simp [show (0 : ℕ) ≠ r by omega]
  · simp [hw]

theorem nonALayer_single_a_zero (a : A) :
    nonALayer a (FPS.single [a] (1 : ℤ)) 0 = FPS.single [a] 1 := by
  ext w
  by_cases hw : w = [a]
  · subst hw; simp
  · simp [hw]

theorem nonALayer_single_a_pos (a : A) {r : ℕ} (hr : 0 < r) :
    nonALayer a (FPS.single [a] (1 : ℤ)) r = 0 := by
  ext w
  by_cases hw : w = [a]
  · subst hw; simp [show (0 : ℕ) ≠ r by omega]
  · simp [hw]

theorem nonALayer_alpha_zero (a : A) :
    nonALayer a (FPS.alpha A : FPS A ℤ) 0 = FPS.single [a] 1 := by
  ext w
  rcases w with _ | ⟨c, _ | ⟨d, u⟩⟩
  · simp
  · by_cases hc : c = a <;> simp [hc]
  · simp

theorem nonALayer_alpha_one (a : A) :
    nonALayer a (FPS.alpha A : FPS A ℤ) 1 = FPS.alpha A - FPS.single [a] 1 := by
  ext w
  rcases w with _ | ⟨c, _ | ⟨d, u⟩⟩
  · simp
  · by_cases hc : c = a <;> simp [hc]
  · simp

theorem nonALayer_alpha_gt_one (a : A) {r : ℕ} (hr : 1 < r) :
    nonALayer a (FPS.alpha A : FPS A ℤ) r = 0 := by
  ext w
  rcases w with _ | ⟨c, _ | ⟨d, u⟩⟩
  · simp [show (0 : ℕ) ≠ r by omega]
  · by_cases hc : c = a <;> simp [hc, show (0 : ℕ) ≠ r by omega, show (1 : ℕ) ≠ r by omega]
  · simp

theorem nonALayer_alpha_sub_one_zero (a : A) :
    nonALayer a (FPS.alpha A - 1 : FPS A ℤ) 0 = FPS.single [a] 1 - 1 := by
  rw [nonALayer_sub, nonALayer_alpha_zero, nonALayer_one_zero]

theorem nonALayer_alpha_sub_one_one (a : A) :
    nonALayer a (FPS.alpha A - 1 : FPS A ℤ) 1 = FPS.alpha A - FPS.single [a] 1 := by
  rw [nonALayer_sub, nonALayer_alpha_one, nonALayer_one_pos a (by decide), sub_zero]

theorem nonALayer_alpha_sub_one_gt_one (a : A) {r : ℕ} (hr : 1 < r) :
    nonALayer a (FPS.alpha A - 1 : FPS A ℤ) r = 0 := by
  rw [nonALayer_sub, nonALayer_alpha_gt_one a hr, nonALayer_one_pos a (by omega), sub_zero]

theorem nonALayer_mul (a : A) (F G : FPS A ℤ) (k : ℕ) :
    nonALayer a (F * G) k = ∑ i ∈ Finset.range (k + 1), nonALayer a F i * nonALayer a G (k - i) := by
  ext w
  rw [nonALayer_coeff, sum_coeff]
  simp only [mul_coeff, nonALayer_coeff]
  by_cases hbw : nonACount a w = k
  · rw [ite_eq_left hbw, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hsplit : nonACount a (w.take j) + nonACount a (w.drop j) = k := by
      rw [← nonACount_append, List.take_append_drop, hbw]
    have hmem : nonACount a (w.take j) ∈ Finset.range (k + 1) := by
      rw [Finset.mem_range]; omega
    rw [Finset.sum_eq_single (nonACount a (w.take j))]
    · have hdrop : nonACount a (w.drop j) = k - nonACount a (w.take j) := by omega
      simp [hdrop]
    · intro i _ hij
      simp [Ne.symm hij]
    · intro hnot
      exact absurd hmem hnot
  · rw [ite_eq_right hbw, Finset.sum_eq_zero]
    intro i hi
    rw [Finset.mem_range] at hi
    rw [Finset.sum_eq_zero]
    intro j _
    have hsplit : nonACount a (w.take j) + nonACount a (w.drop j) = nonACount a w := by
      rw [← nonACount_append, List.take_append_drop]
    split_ifs with h1 h2
    · omega
    · simp
    · simp
    · simp

theorem nonALayer_mul_eq_zero_of_gt (a : A) {F G : FPS A ℤ} (hF : F.IsPoly) (hG : G.IsPoly)
    {d e k : ℕ} (hd : nonADeg a F ≤ d) (he : nonADeg a G ≤ e) (hk : d + e < k) :
    nonALayer a (F * G) k = 0 := by
  rw [nonALayer_mul, Finset.sum_eq_zero]
  intro i hi
  rw [Finset.mem_range] at hi
  by_cases hid : i ≤ d
  · have hGzero : nonALayer a G (k - i) = 0 := nonALayer_eq_zero_of_gt a hG (by omega)
    rw [hGzero, mul_zero]
  · have hFzero : nonALayer a F i = 0 := nonALayer_eq_zero_of_gt a hF (by omega)
    rw [hFzero, zero_mul]

theorem nonADeg_mul_le (a : A) {F G : FPS A ℤ} (hF : F.IsPoly) (hG : G.IsPoly) :
    nonADeg a (F * G) ≤ nonADeg a F + nonADeg a G := by
  refine nonADeg_le_of_forall_nonACount_gt a fun w hw => ?_
  have hzero := congrArg (fun H : FPS A ℤ => H.coeff w)
    (nonALayer_mul_eq_zero_of_gt a hF hG le_rfl le_rfl hw)
  simpa using hzero

theorem nonADeg_alpha_sub_one_le (a : A) :
    nonADeg a (FPS.alpha A - 1 : FPS A ℤ) ≤ 1 := by
  refine nonADeg_le_of_forall_nonACount_gt a fun w hw => ?_
  rcases w with _ | ⟨c, _ | ⟨d, u⟩⟩
  · simp at hw
  · by_cases hc : c = a <;> simp [hc] at hw ⊢
  · simp

@[simp]
theorem nonADeg_zero (a : A) : nonADeg a (0 : FPS A ℤ) = 0 :=
  Nat.eq_zero_of_le_zero (nonADeg_le_of_forall_nonACount_gt a fun _ _ => rfl)

@[simp]
theorem nonADeg_one (a : A) : nonADeg a (1 : FPS A ℤ) = 0 := by
  refine Nat.eq_zero_of_le_zero (nonADeg_le_of_forall_nonACount_gt a fun w hw => ?_)
  cases w with
  | nil => simp at hw
  | cons c u => simp

theorem nonADeg_single_a (a : A) (k : ℕ) (r : ℤ) :
    nonADeg a (FPS.single (List.replicate k a) r) = 0 := by
  refine Nat.eq_zero_of_le_zero (nonADeg_le_of_forall_nonACount_gt a fun w hw => ?_)
  exact FPS.single_coeff_of_ne (fun h => by rw [h] at hw; simp at hw) r

theorem nonADeg_sub_le (a : A) {F G : FPS A ℤ} (hF : F.IsPoly) (hG : G.IsPoly) :
    nonADeg a (F - G) ≤ max (nonADeg a F) (nonADeg a G) := by
  refine nonADeg_le_of_forall_nonACount_gt a fun w hw => ?_
  have hwF : nonADeg a F < nonACount a w := lt_of_le_of_lt (le_max_left _ _) hw
  have hwG : nonADeg a G < nonACount a w := lt_of_le_of_lt (le_max_right _ _) hw
  simp [coeff_eq_zero_of_nonADeg_lt a hF hwF, coeff_eq_zero_of_nonADeg_lt a hG hwG]

theorem nonADeg_nonALayer_le (a : A) (F : FPS A ℤ) (r : ℕ) :
    nonADeg a (nonALayer a F r) ≤ r := by
  refine nonADeg_le_of_forall_nonACount_gt a fun w hw => ?_
  rw [nonALayer_coeff, ite_eq_right (by omega)]

theorem nonACount_AB_eq_bCount (w : List AB) : nonACount AB.a w = bCount w := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    cases c <;> simp [ih]

theorem nonALayer_AB_eq_bLayer (F : FPS AB ℤ) (r : ℕ) :
    nonALayer AB.a F r = bLayer F r := by
  ext w
  simp [nonACount_AB_eq_bCount]

theorem nonADeg_AB_eq_bDeg (F : FPS AB ℤ) :
    nonADeg AB.a F = bDeg F := by
  classical
  by_cases hF : F.IsPoly
  · rw [nonADeg, dite_eq_left hF, bDeg, dite_eq_left hF]
    refine Finset.sup_congr rfl fun w _ => nonACount_AB_eq_bCount w
  · rw [nonADeg, dite_eq_right hF, bDeg, dite_eq_right hF]

omit [DecidableEq A] in
/-- Word-reversal involution on `FPS A ℤ` for an arbitrary alphabet `A`. -/
def fpsReverseGen (F : FPS A ℤ) : FPS A ℤ :=
  ⟨fun w => F.coeff w.reverse⟩

omit [DecidableEq A] in
@[simp]
theorem fpsReverseGen_coeff (F : FPS A ℤ) (w : List A) :
    (fpsReverseGen F).coeff w = F.coeff w.reverse := rfl

omit [DecidableEq A] in
@[simp]
theorem fpsReverseGen_reverse (F : FPS A ℤ) :
    fpsReverseGen (fpsReverseGen F) = F := by
  ext w; simp

omit [DecidableEq A] in
@[simp]
theorem fpsReverseGen_one : fpsReverseGen (1 : FPS A ℤ) = 1 := by
  ext w
  by_cases hw : w = []
  · subst hw; simp
  · have hrev : w.reverse ≠ [] := by simpa using hw
    simp [hw, hrev]

omit [DecidableEq A] in
@[simp]
theorem fpsReverseGen_alpha : fpsReverseGen (FPS.alpha A : FPS A ℤ) = FPS.alpha A := by
  ext w
  simp [FPS.alpha_coeff]

omit [DecidableEq A] in
@[simp]
theorem fpsReverseGen_sub (F G : FPS A ℤ) :
    fpsReverseGen (F - G) = fpsReverseGen F - fpsReverseGen G := by
  ext w; simp

omit [DecidableEq A] in
theorem fpsReverseGen_mul (F G : FPS A ℤ) :
    fpsReverseGen (F * G) = fpsReverseGen G * fpsReverseGen F := by
  ext w
  rw [fpsReverseGen_coeff, mul_coeff, mul_coeff, List.length_reverse]
  refine Finset.sum_nbij' (fun i : Fin (w.length + 1) => i.rev)
    (fun j : Fin (w.length + 1) => j.rev)
    (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _)
    (fun i _ => Fin.rev_rev i) (fun j _ => Fin.rev_rev j) ?_
  intro i _
  have hi : i.val ≤ w.length := Nat.lt_succ_iff.mp i.isLt
  have htake : w.reverse.take i.val = (w.drop (w.length - i.val)).reverse := by
    rw [List.take_reverse]
  have hdrop : w.reverse.drop i.val = (w.take (w.length - i.val)).reverse := by
    rw [List.drop_reverse]
  have hsub : w.length + 1 - (i.val + 1) = w.length - i.val := by omega
  simp only [Fin.val_rev, fpsReverseGen_coeff, htake, hdrop, hsub, mul_comm]

omit [DecidableEq A] in
theorem fpsReverseGen_isPoly {F : FPS A ℤ} (hF : F.IsPoly) : (fpsReverseGen F).IsPoly := by
  refine (hF.preimage List.reverse_injective.injOn).subset ?_
  intro w hw
  exact hw

omit [DecidableEq A] in
theorem fpsReverseGen_char (C : Set (List A)) :
    fpsReverseGen (FPS.char C : FPS A ℤ) = FPS.char (List.reverse '' C) := by
  classical
  ext w
  rw [fpsReverseGen_coeff, FPS.char_coeff, FPS.char_coeff]
  have hiff : w.reverse ∈ C ↔ w ∈ List.reverse '' C := by
    constructor
    · intro h; exact ⟨w.reverse, h, List.reverse_reverse w⟩
    · rintro ⟨x, hx, hrev⟩; rwa [← hrev, List.reverse_reverse]
  by_cases h : w.reverse ∈ C
  · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
  · rw [ite_eq_right h, ite_eq_right (fun hw => h (hiff.mpr hw))]

theorem fpsReverseGen_char_finset (S : Finset (List A)) :
    fpsReverseGen (FPS.char (S : Set (List A)) : FPS A ℤ) =
      FPS.char ((S.image List.reverse : Finset (List A)) : Set (List A)) := by
  rw [fpsReverseGen_char]
  congr 1
  ext w
  simp

theorem nonADeg_fpsReverseGen (a : A) (F : FPS A ℤ) :
    nonADeg a (fpsReverseGen F) = nonADeg a F := by
  classical
  by_cases hF : F.IsPoly
  · have hrev : (fpsReverseGen F).IsPoly := fpsReverseGen_isPoly hF
    rw [nonADeg, dite_eq_left hrev, nonADeg, dite_eq_left hF]
    apply le_antisymm
    · refine Finset.sup_le fun w hw => ?_
      have hw' : w.reverse ∈ hF.toFinset := hF.mem_toFinset.mpr (hrev.mem_toFinset.mp hw)
      have hle := Finset.le_sup (f := nonACount a) hw'
      simpa using hle
    · refine Finset.sup_le fun w hw => ?_
      have hw' : w.reverse ∈ hrev.toFinset :=
        hrev.mem_toFinset.mpr (by simpa using hF.mem_toFinset.mp hw)
      have hle := Finset.le_sup (f := nonACount a) hw'
      simpa using hle
  · have hrev : ¬ (fpsReverseGen F).IsPoly := fun h => by
      have := fpsReverseGen_isPoly h
      rw [fpsReverseGen_reverse] at this
      exact hF this
    rw [nonADeg, dite_eq_right hrev, nonADeg, dite_eq_right hF]

end NonALayerAndDeg

section UnivariateBridge

private theorem wsEvalUnivariate_congr {A : Type*} (a : A) {F G : WordSeries A ℤ}
    (hF : (wsSupport F).Finite) (hG : (wsSupport G).Finite) (h : F = G) :
    wsEvalUnivariate a hF = wsEvalUnivariate a hG := by
  ext k
  rw [wsEvalUnivariate_coeff, wsEvalUnivariate_coeff, h]

private theorem X_sub_one_mul_geom_sum_int (n : ℕ) :
    (Polynomial.X - 1 : Polynomial ℤ) * ∑ k ∈ Finset.range n, Polynomial.X ^ k =
      Polynomial.X ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
    ring

/-- Univariate projection onto pure `a`-powers of any Reutenauer factorization `C - 1 = P (α - 1) Q`. -/
theorem univariate_factorization_of_fps {A : Type*} [Fintype A] (a : A)
    {C : Set (List A)} (hC : IsMaximalCode C) (hCfin : C.Finite)
    {P Q : FPS A ℤ} (hPp : P.IsPoly) (hQp : Q.IsPoly)
    (heq : FPS.char C - 1 = P * (FPS.alpha A - 1) * Q) :
    ∃ n : ℕ, 1 ≤ n ∧ List.replicate n a ∈ C ∧
      wsEvalUnivariate a hPp * wsEvalUnivariate a hQp =
        ∑ k ∈ Finset.range n, Polynomial.X ^ k := by
  obtain ⟨n, ⟨hn1, hnC⟩, huniq⟩ := exists_unique_pure_power hC hCfin a
  refine ⟨n, hn1, hnC, ?_⟩
  have hC_poly : (wsSupport (wsChar C : WordSeries A ℤ)).Finite :=
    FPS.isPoly_char_of_finite hCfin
  have hchar_eval : wsEvalUnivariate a hC_poly = Polynomial.X ^ n := by
    ext k
    rw [wsEvalUnivariate_coeff, Polynomial.coeff_X_pow]
    by_cases hk : k = n
    · subst hk
      simp [wsChar_mem hnC]
    · have hnot : List.replicate k a ∉ C := by
        intro hmem
        rcases Nat.eq_zero_or_pos k with rfl | hkpos
        · exact hC.isCode.ne_nil hmem rfl
        · exact hk (huniq k ⟨hkpos, hmem⟩)
      simp [wsChar_not_mem hnot, hk]
  have hA_sub_one_poly : (wsSupport (wsSub (wsAlpha A) wsOne : WordSeries A ℤ)).Finite :=
    FPS.IsPoly.sub (F := FPS.alpha A) (G := 1) FPS.isPoly_alpha FPS.isPoly_one
  have hAQ_poly : (wsSupport (wsMul (wsSub (wsAlpha A) wsOne) Q.coeff)).Finite :=
    FPS.IsPoly.mul (F := ⟨wsSub (wsAlpha A) wsOne⟩) (G := Q) hA_sub_one_poly hQp
  have hlhs_poly : (wsSupport (wsSub (wsChar C) wsOne : WordSeries A ℤ)).Finite :=
    FPS.IsPoly.sub (F := FPS.char C) (G := 1) hC_poly FPS.isPoly_one
  have hrhs_poly : (wsSupport (wsMul P.coeff (wsMul (wsSub (wsAlpha A) wsOne) Q.coeff))).Finite :=
    FPS.IsPoly.mul (F := P) (G := ⟨wsMul (wsSub (wsAlpha A) wsOne) Q.coeff⟩) hPp hAQ_poly
  have heq_ws : wsSub (wsChar C) wsOne = wsMul P.coeff (wsMul (wsSub (wsAlpha A) wsOne) Q.coeff) := by
    have hcoeff := congrArg FPS.coeff heq
    change wsSub (wsChar C) wsOne =
      wsMul (wsMul P.coeff (wsSub (wsAlpha A) wsOne)) Q.coeff at hcoeff
    rw [wsMul_assoc] at hcoeff
    exact hcoeff
  have heval : Polynomial.X ^ n - 1 =
      wsEvalUnivariate a hPp * ((Polynomial.X - 1) * wsEvalUnivariate a hQp) := by
    calc
      Polynomial.X ^ n - 1
          = wsEvalUnivariate a hC_poly - wsEvalUnivariate a (FPS.isPoly_one (A := A) (R := ℤ)) := by
        rw [hchar_eval, wsEvalUnivariate_one]
      _ = wsEvalUnivariate a hlhs_poly := (wsEvalUnivariate_sub a hC_poly FPS.isPoly_one).symm
      _ = wsEvalUnivariate a hrhs_poly := wsEvalUnivariate_congr a hlhs_poly hrhs_poly heq_ws
      _ = wsEvalUnivariate a hPp * wsEvalUnivariate a hAQ_poly :=
        wsEvalUnivariate_mul a hPp hAQ_poly
      _ = wsEvalUnivariate a hPp *
            (wsEvalUnivariate a (FPS.IsPoly.sub (F := FPS.alpha A) (G := 1)
              FPS.isPoly_alpha FPS.isPoly_one) * wsEvalUnivariate a hQp) := by
        rw [wsEvalUnivariate_mul a hA_sub_one_poly hQp,
          wsEvalUnivariate_congr a hA_sub_one_poly
            (FPS.IsPoly.sub (F := FPS.alpha A) (G := 1) FPS.isPoly_alpha FPS.isPoly_one) rfl]
      _ = wsEvalUnivariate a hPp *
            ((wsEvalUnivariate a (FPS.isPoly_alpha (A := A) (R := ℤ)) -
              wsEvalUnivariate a (FPS.isPoly_one (A := A) (R := ℤ))) *
              wsEvalUnivariate a hQp) := by
        rw [wsEvalUnivariate_sub a (FPS.isPoly_alpha (A := A) (R := ℤ))
          (FPS.isPoly_one (A := A) (R := ℤ))]
      _ = wsEvalUnivariate a hPp * ((Polynomial.X - 1) * wsEvalUnivariate a hQp) := by
        rw [wsEvalUnivariate_alpha, wsEvalUnivariate_one]
  have hmul : (Polynomial.X - 1 : Polynomial ℤ) *
      (wsEvalUnivariate a hPp * wsEvalUnivariate a hQp) =
      (Polynomial.X - 1 : Polynomial ℤ) * ∑ k ∈ Finset.range n, Polynomial.X ^ k := by
    rw [X_sub_one_mul_geom_sum_int]
    calc
      (Polynomial.X - 1 : Polynomial ℤ) * (wsEvalUnivariate a hPp * wsEvalUnivariate a hQp)
          = wsEvalUnivariate a hPp * ((Polynomial.X - 1) * wsEvalUnivariate a hQp) := by ring
      _ = Polynomial.X ^ n - 1 := heval.symm
  have hX1_ne : (Polynomial.X - 1 : Polynomial ℤ) ≠ 0 := by
    intro h0
    have hc := congrArg (fun p : Polynomial ℤ => p.coeff 1) h0
    simp [Polynomial.coeff_one] at hc
  exact mul_left_cancel₀ hX1_ne hmul

private theorem coeff_geom_sum_int (n t : ℕ) :
    (∑ k ∈ Finset.range n, (Polynomial.X : Polynomial ℤ) ^ k).coeff t =
      if t < n then 1 else 0 := by
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_X_pow]
  by_cases ht : t < n
  · rw [ite_eq_left ht, Finset.sum_eq_single t]
    · simp
    · intro k _ hkt; simp [Ne.symm hkt]
    · intro hmem; rw [Finset.mem_range] at hmem; omega
  · rw [ite_eq_right ht, Finset.sum_eq_zero]
    intro k hk
    rw [Finset.mem_range] at hk
    rw [ite_eq_right (by omega)]

private theorem right_coeff_eq_zero_of_ge_order {A : Type*} [Fintype A] (a : A)
    {P Q : FPS A ℤ} (hPp : P.IsPoly) (hQp : Q.IsPoly)
    (hP0 : P.coeff [] = 1) (hQ0 : Q.coeff [] = 1) {n : ℕ} (hn : 1 ≤ n)
    (hmul : wsEvalUnivariate a hPp * wsEvalUnivariate a hQp =
      ∑ k ∈ Finset.range n, Polynomial.X ^ k)
    {z : ℕ} (hz : n ≤ z) : Q.coeff (List.replicate z a) = 0 := by
  let p0 := wsEvalUnivariate a hPp
  let q0 := wsEvalUnivariate a hQp
  let g := ∑ k ∈ Finset.range n, (Polynomial.X : Polynomial ℤ) ^ k
  have hp0_ne : p0 ≠ 0 := by
    intro h0
    have hc := congrArg (fun f : Polynomial ℤ => f.coeff 0) h0
    rw [wsEvalUnivariate_coeff] at hc
    simp [hP0] at hc
  have hq0_ne : q0 ≠ 0 := by
    intro h0
    have hc := congrArg (fun f : Polynomial ℤ => f.coeff 0) h0
    rw [wsEvalUnivariate_coeff] at hc
    simp [hQ0] at hc
  have hdeg_g : g.natDegree ≤ n - 1 := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
    dsimp [g]
    rw [coeff_geom_sum_int]
    split_ifs with hkn
    · omega
    · rfl
  have hdeg_mul : (p0 * q0).natDegree = p0.natDegree + q0.natDegree :=
    Polynomial.natDegree_mul hp0_ne hq0_ne
  have hdeg_q : q0.natDegree < n := by
    have h1 : (p0 * q0).natDegree = g.natDegree := congrArg Polynomial.natDegree hmul
    omega
  have hcz : q0.coeff z = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hdeg_q hz)
  rwa [wsEvalUnivariate_coeff] at hcz

end UnivariateBridge

section BinaryBalancedPositivity

private theorem coeff_bLayer1_mul_bLayer0_at {F G : FPS AB ℤ}
    (x y : ℕ) :
    (bLayer F 1 * bLayer G 0).coeff (List.replicate x AB.a ++ [AB.b] ++ List.replicate y AB.a) =
      ∑ k ∈ Finset.range (y + 1),
        F.coeff (List.replicate x AB.a ++ [AB.b] ++ List.replicate k AB.a) *
          G.coeff (List.replicate (y - k) AB.a) := by
  let w := List.replicate x AB.a ++ [AB.b] ++ List.replicate y AB.a
  have hlen : w.length = x + 1 + y := by dsimp [w]; simp; omega
  rw [mul_coeff, Fin.sum_univ_eq_sum_range
    (fun i => (bLayer F 1).coeff (w.take i) * (bLayer G 0).coeff (w.drop i)), hlen]
  let S : Finset ℕ := (Finset.range (y + 1)).image (fun k => x + 1 + k)
  have hsub : S ⊆ Finset.range (x + 1 + y + 1) := by
    intro i hi
    rcases Finset.mem_image.mp hi with ⟨k, hk, rfl⟩
    rw [Finset.mem_range] at hk ⊢
    omega
  rw [← Finset.sum_subset hsub (fun i hi hnot => by
    rw [Finset.mem_range] at hi
    have hle : i ≤ x := by
      by_contra hgt
      apply hnot
      refine Finset.mem_image.mpr ⟨i - (x + 1), ?_, by omega⟩
      rw [Finset.mem_range]; omega
    have htake : w.take i = List.replicate i AB.a := by
      dsimp [w]
      rw [List.append_assoc, List.take_append_of_le_length (by simp; omega),
        List.take_replicate, Nat.min_eq_left hle]
    have hb0 : bCount (w.take i) = 0 := by rw [htake, bCount_replicate_a]
    rw [bLayer_coeff, ite_eq_right (by omega), zero_mul])]
  rw [Finset.sum_image (fun k₁ _ k₂ _ h => by omega)]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  have hky : k ≤ y := by omega
  have htake : w.take (x + 1 + k) = List.replicate x AB.a ++ [AB.b] ++ List.replicate k AB.a := by
    dsimp [w]
    have h1 : (List.replicate x AB.a ++ [AB.b]).length = x + 1 := by simp
    rw [List.take_append, List.take_of_length_le (by rw [h1]; omega), h1,
      Nat.add_sub_cancel_left, List.take_replicate, Nat.min_eq_left hky]
  have hdrop : w.drop (x + 1 + k) = List.replicate (y - k) AB.a := by
    dsimp [w]
    have h1 : (List.replicate x AB.a ++ [AB.b]).length = x + 1 := by simp
    rw [List.drop_append, List.drop_of_length_le (by rw [h1]; omega), List.nil_append,
      h1, Nat.add_sub_cancel_left, List.drop_replicate]
  have hbt : bCount (w.take (x + 1 + k)) = 1 := by rw [htake]; simp
  have hbd : bCount (w.drop (x + 1 + k)) = 0 := by rw [hdrop, bCount_replicate_a]
  rw [bLayer_coeff, ite_eq_left hbt, bLayer_coeff, ite_eq_left hbd, htake, hdrop]

private theorem coeff_bLayer1_mul_single_a_bLayer0_at {F G : FPS AB ℤ}
    (x y : ℕ) :
    (bLayer F 1 * (FPS.single [AB.a] 1 * bLayer G 0)).coeff
        (List.replicate x AB.a ++ [AB.b] ++ List.replicate y AB.a) =
      ∑ k ∈ Finset.range y,
        F.coeff (List.replicate x AB.a ++ [AB.b] ++ List.replicate k AB.a) *
          G.coeff (List.replicate (y - 1 - k) AB.a) := by
  have hlay : bLayer (FPS.single [AB.a] (1 : ℤ) * bLayer G 0) 0 =
      FPS.single [AB.a] 1 * bLayer G 0 := by
    ext z
    rw [bLayer_coeff]
    split_ifs with hz
    · rfl
    · have hmul_lay : bLayer (FPS.single [AB.a] (1 : ℤ) * bLayer G 0) (bCount z) = 0 := by
        rw [bLayer_mul, Finset.sum_eq_zero]
        intro i hi
        rw [Finset.mem_range] at hi
        by_cases hi0 : i = 0
        · subst hi0
          have hG0 : bLayer (bLayer G 0) (bCount z) = 0 := by
            ext u; rw [bLayer_coeff, bLayer_coeff]
            split_ifs with h1 h2
            · exfalso; exact hz (h1.symm.trans h2)
            · rfl
            · rfl
          rw [Nat.sub_zero, hG0, mul_zero]
        · have hS0 : bLayer (FPS.single [AB.a] (1 : ℤ)) i = 0 := by
            ext u; rw [bLayer_coeff]
            by_cases hu : u = [AB.a]
            · subst hu; simp [show (0 : ℕ) ≠ i by omega]
            · simp [hu]
          rw [hS0, zero_mul]
      have hc := congrArg (fun H : FPS AB ℤ => H.coeff z) hmul_lay
      simp only [bLayer_coeff, ↓reduceIte, zero_coeff] at hc
      exact hc.symm
  rw [← hlay, coeff_bLayer1_mul_bLayer0_at x y, Finset.sum_range_succ]
  have hlast : F.coeff (List.replicate x AB.a ++ [AB.b] ++ List.replicate y AB.a) *
      (FPS.single [AB.a] 1 * bLayer G 0).coeff (List.replicate (y - y) AB.a) = 0 := by
    rw [Nat.sub_self, List.replicate_zero, FPS.single_singleton_mul_nil, mul_zero]
  rw [hlast, add_zero]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  have hsub : y - k = (y - 1 - k) + 1 := by omega
  rw [hsub, List.replicate_succ, FPS.single_singleton_mul_cons]
  simp [bLayer_coeff]

private theorem coeff_bLayer0_mul_bLayer1_at {F G : FPS AB ℤ}
    (x y : ℕ) :
    (bLayer F 0 * bLayer G 1).coeff (List.replicate x AB.a ++ [AB.b] ++ List.replicate y AB.a) =
      ∑ i ∈ Finset.range (x + 1),
        F.coeff (List.replicate i AB.a) *
          G.coeff (List.replicate (x - i) AB.a ++ [AB.b] ++ List.replicate y AB.a) := by
  let w := List.replicate x AB.a ++ [AB.b] ++ List.replicate y AB.a
  have hlen : w.length = x + 1 + y := by dsimp [w]; simp; omega
  rw [mul_coeff, Fin.sum_univ_eq_sum_range
    (fun i => (bLayer F 0).coeff (w.take i) * (bLayer G 1).coeff (w.drop i)), hlen]
  have hsub : Finset.range (x + 1) ⊆ Finset.range (x + 1 + y + 1) := Finset.range_mono (by omega)
  rw [← Finset.sum_subset hsub (fun i hi hnot => by
    rw [Finset.mem_range] at hi hnot
    have hgt : x + 1 ≤ i := by omega
    have hdrop : w.drop i = List.replicate (x + 1 + y - i) AB.a := by
      dsimp [w]
      have h1 : (List.replicate x AB.a ++ [AB.b]).length = x + 1 := by simp
      rw [List.drop_append, List.drop_of_length_le (by rw [h1]; omega), List.nil_append,
        h1, List.drop_replicate]
      congr 1; omega
    have hbd : bCount (w.drop i) = 0 := by rw [hdrop, bCount_replicate_a]
    rw [bLayer_coeff G 1 (w.drop i), ite_eq_right (by omega), mul_zero])]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  have hix : i ≤ x := by omega
  have htake : w.take i = List.replicate i AB.a := by
    dsimp [w]
    rw [List.append_assoc, List.take_append_of_le_length (by simp; omega),
      List.take_replicate, Nat.min_eq_left hix]
  have hdrop : w.drop i = List.replicate (x - i) AB.a ++ [AB.b] ++ List.replicate y AB.a := by
    dsimp [w]
    rw [List.append_assoc, List.drop_append_of_le_length (by simp; omega),
      List.drop_replicate, List.append_assoc]
  have hbt : bCount (w.take i) = 0 := by rw [htake, bCount_replicate_a]
  have hbd : bCount (w.drop i) = 1 := by rw [hdrop]; simp
  rw [bLayer_coeff, ite_eq_left hbt, bLayer_coeff, ite_eq_left hbd, htake, hdrop]

private theorem coeff_bLayer0_mul_single_a_bLayer1_at {F G : FPS AB ℤ}
    (x y : ℕ) :
    (bLayer F 0 * FPS.single [AB.a] 1 * bLayer G 1).coeff
        (List.replicate x AB.a ++ [AB.b] ++ List.replicate y AB.a) =
      ∑ i ∈ Finset.range x,
        F.coeff (List.replicate i AB.a) *
          G.coeff (List.replicate (x - 1 - i) AB.a ++ [AB.b] ++ List.replicate y AB.a) := by
  have hlay : bLayer (bLayer F 0 * FPS.single [AB.a] (1 : ℤ)) 0 =
      bLayer F 0 * FPS.single [AB.a] 1 := by
    ext z
    rw [bLayer_coeff]
    split_ifs with hz
    · rfl
    · have hmul_lay : bLayer (bLayer F 0 * FPS.single [AB.a] (1 : ℤ)) (bCount z) = 0 := by
        rw [bLayer_mul, Finset.sum_eq_zero]
        intro i hi
        rw [Finset.mem_range] at hi
        by_cases hi0 : i = 0
        · subst hi0
          have hS0 : bLayer (FPS.single [AB.a] (1 : ℤ)) (bCount z) = 0 := by
            ext u; rw [bLayer_coeff]
            by_cases hu : u = [AB.a]
            · subst hu; simp [show (0 : ℕ) ≠ bCount z by exact fun h => hz h.symm]
            · simp [hu]
          rw [Nat.sub_zero, hS0, mul_zero]
        · have hF0 : bLayer (bLayer F 0) i = 0 := by
            ext u; rw [bLayer_coeff, bLayer_coeff]
            split_ifs with h1 h2
            · omega
            · rfl
            · rfl
          rw [hF0, zero_mul]
      have hc := congrArg (fun H : FPS AB ℤ => H.coeff z) hmul_lay
      simp only [bLayer_coeff, ↓reduceIte, zero_coeff] at hc
      exact hc.symm
  rw [← hlay, coeff_bLayer0_mul_bLayer1_at x y]
  cases x with
  | zero =>
    simp [Finset.range_one]
  | succ x' =>
    rw [Finset.sum_range_succ']
    have hfirst : (bLayer F 0 * FPS.single [AB.a] (1 : ℤ)).coeff (List.replicate 0 AB.a) *
        G.coeff (List.replicate (x' + 1 - 0) AB.a ++ [AB.b] ++ List.replicate y AB.a) = 0 := by
      rw [List.replicate_zero, FPS.mul_single_coeff, ite_eq_right (by simp), zero_mul]
    rw [hfirst, add_zero]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [List.replicate_succ', FPS.mul_single_append_coeff, bLayer_coeff,
      ite_eq_left (bCount_replicate_a i)]
    simp [show x' + 1 - (i + 1) = x' - i by omega]

private theorem coeff_bLayer1_mul_bLayer1_at {F G : FPS AB ℤ}
    (x k z : ℕ) :
    (bLayer F 1 * bLayer G 1).coeff
        (List.replicate x AB.a ++ [AB.b] ++ List.replicate k AB.a ++ [AB.b] ++ List.replicate z AB.a) =
      ∑ k' ∈ Finset.range (k + 1),
        F.coeff (List.replicate x AB.a ++ [AB.b] ++ List.replicate k' AB.a) *
          G.coeff (List.replicate (k - k') AB.a ++ [AB.b] ++ List.replicate z AB.a) := by
  let w := List.replicate x AB.a ++ [AB.b] ++ List.replicate k AB.a ++ [AB.b] ++ List.replicate z AB.a
  have hlen : w.length = x + 1 + k + 1 + z := by dsimp [w]; simp; omega
  rw [mul_coeff, Fin.sum_univ_eq_sum_range
    (fun i => (bLayer F 1).coeff (w.take i) * (bLayer G 1).coeff (w.drop i)), hlen]
  let S : Finset ℕ := (Finset.range (k + 1)).image (fun k' => x + 1 + k')
  have hsub : S ⊆ Finset.range (x + 1 + k + 1 + z + 1) := by
    intro i hi
    rcases Finset.mem_image.mp hi with ⟨k', hk', rfl⟩
    rw [Finset.mem_range] at hk' ⊢
    omega
  rw [← Finset.sum_subset hsub (fun i hi hnot => by
    rw [Finset.mem_range] at hi
    by_cases hle : i ≤ x
    · have htake : w.take i = List.replicate i AB.a := by
        dsimp [w]
        rw [List.append_assoc, List.append_assoc, List.append_assoc,
          List.take_append_of_le_length (by simp; omega),
          List.take_replicate, Nat.min_eq_left hle]
      have hb0 : bCount (w.take i) = 0 := by rw [htake, bCount_replicate_a]
      rw [bLayer_coeff F 1 (w.take i), ite_eq_right (by omega), zero_mul]
    · have hgt : x + 1 + k < i := by
        by_contra hle2
        apply hnot
        refine Finset.mem_image.mpr ⟨i - (x + 1), ?_, by omega⟩
        rw [Finset.mem_range]; omega
      have hdrop : w.drop i = List.replicate (x + 1 + k + 1 + z - i) AB.a := by
        dsimp [w]
        have h1 : (List.replicate x AB.a ++ [AB.b] ++ List.replicate k AB.a ++ [AB.b]).length =
            x + 1 + k + 1 := by simp; omega
        rw [List.drop_append, List.drop_of_length_le (by rw [h1]; omega), List.nil_append,
          h1, List.drop_replicate]
        congr 1; omega
      have hbd : bCount (w.drop i) = 0 := by rw [hdrop, bCount_replicate_a]
      rw [bLayer_coeff G 1 (w.drop i), ite_eq_right (by omega), mul_zero])]
  rw [Finset.sum_image (fun k₁ _ k₂ _ h => by omega)]
  refine Finset.sum_congr rfl fun k' hk' => ?_
  rw [Finset.mem_range] at hk'
  have hkk : k' ≤ k := by omega
  have htake : w.take (x + 1 + k') = List.replicate x AB.a ++ [AB.b] ++ List.replicate k' AB.a := by
    dsimp [w]
    have h1 : (List.replicate x AB.a ++ [AB.b]).length = x + 1 := by simp
    have h2 : (List.replicate x AB.a ++ [AB.b] ++ List.replicate k AB.a).length =
        x + 1 + k := by simp; omega
    rw [List.append_assoc (List.replicate x AB.a ++ [AB.b] ++ List.replicate k AB.a) [AB.b] _,
      List.take_append_of_le_length (by rw [h2]; omega),
      List.take_append, List.take_of_length_le (by rw [h1]; omega), h1,
      Nat.add_sub_cancel_left, List.take_replicate, Nat.min_eq_left hkk]
  have hdrop : w.drop (x + 1 + k') =
      List.replicate (k - k') AB.a ++ [AB.b] ++ List.replicate z AB.a := by
    dsimp [w]
    have h1 : (List.replicate x AB.a ++ [AB.b]).length = x + 1 := by simp
    rw [List.append_assoc (List.replicate x AB.a ++ [AB.b] ++ List.replicate k AB.a) [AB.b] _,
      List.append_assoc (List.replicate x AB.a ++ [AB.b]) (List.replicate k AB.a) _,
      List.drop_append, List.drop_of_length_le (by rw [h1]; omega), List.nil_append,
      h1, Nat.add_sub_cancel_left, List.drop_append_of_le_length (by simp; omega),
      List.drop_replicate, List.append_assoc]
  have hbt : bCount (w.take (x + 1 + k')) = 1 := by rw [htake]; simp
  have hbd : bCount (w.drop (x + 1 + k')) = 1 := by rw [hdrop]; simp
  rw [bLayer_coeff, ite_eq_left hbt, bLayer_coeff, ite_eq_left hbd, htake, hdrop]

private theorem coeff_bLayer1_mul_single_a_bLayer1_at {F G : FPS AB ℤ}
    (x k z : ℕ) :
    (bLayer F 1 * (FPS.single [AB.a] 1 * bLayer G 1)).coeff
        (List.replicate x AB.a ++ [AB.b] ++ List.replicate k AB.a ++ [AB.b] ++ List.replicate z AB.a) =
      ∑ k' ∈ Finset.range k,
        F.coeff (List.replicate x AB.a ++ [AB.b] ++ List.replicate k' AB.a) *
          G.coeff (List.replicate (k - 1 - k') AB.a ++ [AB.b] ++ List.replicate z AB.a) := by
  have hlay : bLayer (FPS.single [AB.a] (1 : ℤ) * bLayer G 1) 1 =
      FPS.single [AB.a] 1 * bLayer G 1 := by
    ext w
    rw [bLayer_coeff]
    split_ifs with hw
    · rfl
    · have hmul_lay : bLayer (FPS.single [AB.a] (1 : ℤ) * bLayer G 1) (bCount w) = 0 := by
        rw [bLayer_mul, Finset.sum_eq_zero]
        intro i hi
        rw [Finset.mem_range] at hi
        by_cases hi0 : i = 0
        · subst hi0
          have hG0 : bLayer (bLayer G 1) (bCount w) = 0 := by
            ext u; rw [bLayer_coeff, bLayer_coeff]
            split_ifs with h1 h2
            · exfalso; exact hw (h1.symm.trans h2)
            · rfl
            · rfl
          rw [Nat.sub_zero, hG0, mul_zero]
        · have hS0 : bLayer (FPS.single [AB.a] (1 : ℤ)) i = 0 := by
            ext u; rw [bLayer_coeff]
            by_cases hu : u = [AB.a]
            · subst hu; simp [show (0 : ℕ) ≠ i by omega]
            · simp [hu]
          rw [hS0, zero_mul]
      have hc := congrArg (fun H : FPS AB ℤ => H.coeff w) hmul_lay
      simp only [bLayer_coeff, ↓reduceIte, zero_coeff] at hc
      exact hc.symm
  rw [← hlay, coeff_bLayer1_mul_bLayer1_at x k z, Finset.sum_range_succ]
  have hlast : F.coeff (List.replicate x AB.a ++ [AB.b] ++ List.replicate k AB.a) *
      (FPS.single [AB.a] 1 * bLayer G 1).coeff
        (List.replicate (k - k) AB.a ++ [AB.b] ++ List.replicate z AB.a) = 0 := by
    rw [Nat.sub_self, List.replicate_zero, List.nil_append, List.singleton_append,
      FPS.single_singleton_mul_cons]
    simp
  rw [hlast, add_zero]
  refine Finset.sum_congr rfl fun k' hk' => ?_
  rw [Finset.mem_range] at hk'
  have hsub : k - k' = (k - 1 - k') + 1 := by omega
  rw [hsub, List.replicate_succ, List.cons_append, List.cons_append, FPS.single_singleton_mul_cons]
  simp [bLayer_coeff]

private theorem coeff_C1_balanced {C : Set (List AB)}
    {P Q : FPS AB ℤ}
    (heq : FPS.char C - 1 = P * (FPS.alpha AB - 1) * Q)
    (x y : ℕ) :
    (FPS.char C : FPS AB ℤ).coeff (List.replicate x AB.a ++ [AB.b] ++ List.replicate y AB.a) =
      P.coeff (List.replicate x AB.a) * Q.coeff (List.replicate y AB.a) +
      ((∑ k ∈ Finset.range y,
          P.coeff (List.replicate x AB.a ++ [AB.b] ++ List.replicate k AB.a) *
            Q.coeff (List.replicate (y - 1 - k) AB.a)) -
       (∑ k ∈ Finset.range (y + 1),
          P.coeff (List.replicate x AB.a ++ [AB.b] ++ List.replicate k AB.a) *
            Q.coeff (List.replicate (y - k) AB.a))) +
      ((∑ i ∈ Finset.range x,
          P.coeff (List.replicate i AB.a) *
            Q.coeff (List.replicate (x - 1 - i) AB.a ++ [AB.b] ++ List.replicate y AB.a)) -
       (∑ i ∈ Finset.range (x + 1),
          P.coeff (List.replicate i AB.a) *
            Q.coeff (List.replicate (x - i) AB.a ++ [AB.b] ++ List.replicate y AB.a))) := by
  let w := List.replicate x AB.a ++ [AB.b] ++ List.replicate y AB.a
  have hwne : w ≠ [] := by simp [w]
  have hbw : bCount w = 1 := by simp [w]
  have hlhs : (FPS.char C : FPS AB ℤ).coeff w = (bLayer (FPS.char C - 1 : FPS AB ℤ) 1).coeff w := by
    rw [bLayer_coeff, ite_eq_left hbw, sub_coeff, one_coeff, ite_eq_right hwne, sub_zero]
  rw [hlhs, heq]
  have hPA0 : bLayer (P * (FPS.alpha AB - 1)) 0 =
      bLayer P 0 * (FPS.single [AB.a] 1 - 1) := by
    rw [bLayer_mul, Finset.sum_range_one, Nat.sub_zero, bLayer_alpha_sub_one_zero]
  have hPA1 : bLayer (P * (FPS.alpha AB - 1)) 1 =
      bLayer P 0 * FPS.single [AB.b] 1 + bLayer P 1 * (FPS.single [AB.a] 1 - 1) := by
    rw [bLayer_mul, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.sub_zero, Nat.sub_self, bLayer_alpha_sub_one_zero, bLayer_alpha_sub_one_one]
  have hlay1 : bLayer (P * (FPS.alpha AB - 1) * Q) 1 =
      bLayer P 0 * FPS.single [AB.b] 1 * bLayer Q 0 +
      (bLayer P 1 * (FPS.single [AB.a] 1 * bLayer Q 0) - bLayer P 1 * bLayer Q 0) +
      (bLayer P 0 * FPS.single [AB.a] 1 * bLayer Q 1 - bLayer P 0 * bLayer Q 1) := by
    rw [bLayer_mul, Finset.sum_range_succ, Finset.sum_range_one,
      Nat.sub_zero, Nat.sub_self, hPA0, hPA1]
    simp only [add_mul, sub_mul, mul_sub, mul_one, mul_assoc]
    abel
  rw [hlay1, add_coeff, add_coeff, sub_coeff, sub_coeff]
  have h1 : (bLayer P 0 * FPS.single [AB.b] 1 * bLayer Q 0).coeff w =
      P.coeff (List.replicate x AB.a) * Q.coeff (List.replicate y AB.a) :=
    bLayer_top_single_b_mul_coeff P Q 0 0 (bCount_replicate_a x) (bCount_replicate_a y)
  have h2 : (bLayer P 1 * (FPS.single [AB.a] 1 * bLayer Q 0)).coeff w =
      ∑ k ∈ Finset.range y,
        P.coeff (List.replicate x AB.a ++ [AB.b] ++ List.replicate k AB.a) *
          Q.coeff (List.replicate (y - 1 - k) AB.a) :=
    coeff_bLayer1_mul_single_a_bLayer0_at x y
  have h3 : (bLayer P 1 * bLayer Q 0).coeff w =
      ∑ k ∈ Finset.range (y + 1),
        P.coeff (List.replicate x AB.a ++ [AB.b] ++ List.replicate k AB.a) *
          Q.coeff (List.replicate (y - k) AB.a) :=
    coeff_bLayer1_mul_bLayer0_at x y
  have h4 : (bLayer P 0 * FPS.single [AB.a] 1 * bLayer Q 1).coeff w =
      ∑ i ∈ Finset.range x,
        P.coeff (List.replicate i AB.a) *
          Q.coeff (List.replicate (x - 1 - i) AB.a ++ [AB.b] ++ List.replicate y AB.a) :=
    coeff_bLayer0_mul_single_a_bLayer1_at x y
  have h5 : (bLayer P 0 * bLayer Q 1).coeff w =
      ∑ i ∈ Finset.range (x + 1),
        P.coeff (List.replicate i AB.a) *
          Q.coeff (List.replicate (x - i) AB.a ++ [AB.b] ++ List.replicate y AB.a) :=
    coeff_bLayer0_mul_bLayer1_at x y
  rw [h1, h2, h3, h4, h5]

private theorem coeff_C2_balanced {C : Set (List AB)}
    {P Q : FPS AB ℤ} (hPp : P.IsPoly) (hQp : Q.IsPoly)
    (heq : FPS.char C - 1 = P * (FPS.alpha AB - 1) * Q)
    (hd : bDeg P = 1) (he : bDeg Q = 1) (x k z : ℕ) :
    (FPS.char C : FPS AB ℤ).coeff
        (List.replicate x AB.a ++ [AB.b] ++ List.replicate k AB.a ++ [AB.b] ++ List.replicate z AB.a) =
      P.coeff (List.replicate x AB.a ++ [AB.b] ++ List.replicate k AB.a) * Q.coeff (List.replicate z AB.a) +
      P.coeff (List.replicate x AB.a) * Q.coeff (List.replicate k AB.a ++ [AB.b] ++ List.replicate z AB.a) +
      ((∑ k' ∈ Finset.range k,
          P.coeff (List.replicate x AB.a ++ [AB.b] ++ List.replicate k' AB.a) *
            Q.coeff (List.replicate (k - 1 - k') AB.a ++ [AB.b] ++ List.replicate z AB.a)) -
       (∑ k' ∈ Finset.range (k + 1),
          P.coeff (List.replicate x AB.a ++ [AB.b] ++ List.replicate k' AB.a) *
            Q.coeff (List.replicate (k - k') AB.a ++ [AB.b] ++ List.replicate z AB.a))) := by
  let w := List.replicate x AB.a ++ [AB.b] ++ List.replicate k AB.a ++ [AB.b] ++ List.replicate z AB.a
  have hwne : w ≠ [] := by simp [w]
  have hbw : bCount w = 2 := by simp [w]
  have hlhs : (FPS.char C : FPS AB ℤ).coeff w = (bLayer (FPS.char C - 1 : FPS AB ℤ) 2).coeff w := by
    rw [bLayer_coeff, ite_eq_left hbw, sub_coeff, one_coeff, ite_eq_right hwne, sub_zero]
  rw [hlhs, heq]
  have hA2 : bLayer (FPS.alpha AB - 1 : FPS AB ℤ) 2 = 0 := by
    ext u
    rw [bLayer_coeff, zero_coeff]
    split_ifs with hu
    · exact coeff_eq_zero_of_bDeg_lt (FPS.isPoly_alpha.sub FPS.isPoly_one) (lt_of_le_of_lt bDeg_alpha_sub_one (by omega))
    · rfl
  have hP2 : bLayer P 2 = 0 := bLayer_eq_zero_of_bDeg_lt hPp (by omega)
  have hQ2 : bLayer Q 2 = 0 := bLayer_eq_zero_of_bDeg_lt hQp (by omega)
  have hPA1 : bLayer (P * (FPS.alpha AB - 1)) 1 =
      bLayer P 0 * FPS.single [AB.b] 1 + bLayer P 1 * (FPS.single [AB.a] 1 - 1) := by
    rw [bLayer_mul, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.sub_zero, Nat.sub_self, bLayer_alpha_sub_one_zero, bLayer_alpha_sub_one_one]
  have hPA2 : bLayer (P * (FPS.alpha AB - 1)) 2 =
      bLayer P 1 * FPS.single [AB.b] 1 := by
    rw [bLayer_mul, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [show (2 : ℕ) - 0 = 2 by rfl, show (2 : ℕ) - 1 = 1 by rfl, Nat.sub_self,
      hP2, hA2, zero_mul, mul_zero, add_zero, zero_add, bLayer_alpha_sub_one_one]
  have hlay2 : bLayer (P * (FPS.alpha AB - 1) * Q) 2 =
      bLayer P 1 * FPS.single [AB.b] 1 * bLayer Q 0 +
      bLayer P 0 * FPS.single [AB.b] 1 * bLayer Q 1 +
      (bLayer P 1 * (FPS.single [AB.a] 1 * bLayer Q 1) - bLayer P 1 * bLayer Q 1) := by
    rw [bLayer_mul, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      show (2 : ℕ) - 0 = 2 by rfl, show (2 : ℕ) - 1 = 1 by rfl, Nat.sub_self,
      hQ2, mul_zero, zero_add, hPA1, hPA2]
    simp only [add_mul, mul_sub, mul_one, sub_mul, mul_assoc]
    abel
  rw [hlay2, add_coeff, add_coeff, sub_coeff]
  have h1 : (bLayer P 1 * FPS.single [AB.b] 1 * bLayer Q 0).coeff w =
      P.coeff (List.replicate x AB.a ++ [AB.b] ++ List.replicate k AB.a) *
        Q.coeff (List.replicate z AB.a) := by
    have hw1 : w = (List.replicate x AB.a ++ [AB.b] ++ List.replicate k AB.a) ++ [AB.b] ++
        List.replicate z AB.a := rfl
    rw [hw1]
    exact bLayer_top_single_b_mul_coeff P Q 1 0 (by simp) (bCount_replicate_a z)
  have h2 : (bLayer P 0 * FPS.single [AB.b] 1 * bLayer Q 1).coeff w =
      P.coeff (List.replicate x AB.a) *
        Q.coeff (List.replicate k AB.a ++ [AB.b] ++ List.replicate z AB.a) := by
    have hw2 : w = List.replicate x AB.a ++ [AB.b] ++
        (List.replicate k AB.a ++ [AB.b] ++ List.replicate z AB.a) := by
      dsimp [w]; simp [List.append_assoc]
    rw [hw2]
    exact bLayer_top_single_b_mul_coeff P Q 0 1 (bCount_replicate_a x) (by simp)
  have h3 : (bLayer P 1 * (FPS.single [AB.a] 1 * bLayer Q 1)).coeff w =
      ∑ k' ∈ Finset.range k,
        P.coeff (List.replicate x AB.a ++ [AB.b] ++ List.replicate k' AB.a) *
          Q.coeff (List.replicate (k - 1 - k') AB.a ++ [AB.b] ++ List.replicate z AB.a) :=
    coeff_bLayer1_mul_single_a_bLayer1_at x k z
  have h4 : (bLayer P 1 * bLayer Q 1).coeff w =
      ∑ k' ∈ Finset.range (k + 1),
        P.coeff (List.replicate x AB.a ++ [AB.b] ++ List.replicate k' AB.a) *
          Q.coeff (List.replicate (k - k') AB.a ++ [AB.b] ++ List.replicate z AB.a) :=
    coeff_bLayer1_mul_bLayer1_at x k z
  rw [h1, h2, h3, h4]

private theorem poly_coeff_mul_range (p q : Polynomial ℤ) (n : ℕ) :
    (p * q).coeff n = ∑ i ∈ Finset.range (n + 1), p.coeff i * q.coeff (n - i) := by
  rw [Polynomial.coeff_mul]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => p.coeff i * q.coeff j) n

private theorem char_coeff_nonneg_le_one (C : Set (List AB)) (w : List AB) :
    0 ≤ (FPS.char C : FPS AB ℤ).coeff w ∧ (FPS.char C : FPS AB ℤ).coeff w ≤ 1 := by
  classical
  rw [FPS.char_coeff]
  split_ifs <;> omega

private theorem binary_cap3_balanced_right_nonneg_of_left_nonneg
    {C : Set (List AB)} (hC : IsMaximalCode C) (hCfin : C.Finite)
    {P Q : FPS AB ℤ} (hPp : P.IsPoly) (hQp : Q.IsPoly)
    (hP0 : P.coeff [] = 1) (hQ0 : Q.coeff [] = 1)
    (heq : FPS.char C - 1 = P * (FPS.alpha AB - 1) * Q)
    (hd : bDeg P = 1) (he : bDeg Q = 1)
    (hP_zero_nn : ∀ x : ℕ, 0 ≤ P.coeff (List.replicate x AB.a)) :
    (∀ u, 0 ≤ P.coeff u) ∧ (∀ v, 0 ≤ Q.coeff v) := by
  classical
  have htop := top_layer_nonneg hC hCfin hPp hQp hP0 hQ0 heq
  let π : ℕ → ℤ := fun x => P.coeff (List.replicate x AB.a)
  let ρ : ℕ → ℤ := fun z => Q.coeff (List.replicate z AB.a)
  let p : ℕ → ℕ → ℤ := fun x k => P.coeff (List.replicate x AB.a ++ [AB.b] ++ List.replicate k AB.a)
  let q : ℕ → ℕ → ℤ := fun m z => Q.coeff (List.replicate m AB.a ++ [AB.b] ++ List.replicate z AB.a)
  have hp_01 : ∀ x k, p x k = 0 ∨ p x k = 1 := fun x k => by
    have h := htop.1 (List.replicate x AB.a ++ [AB.b] ++ List.replicate k AB.a)
    rw [bLayer_coeff, ite_eq_left (by simp [hd])] at h
    exact h
  have hq_01 : ∀ m z, q m z = 0 ∨ q m z = 1 := fun m z => by
    have h := htop.2 (List.replicate m AB.a ++ [AB.b] ++ List.replicate z AB.a)
    rw [bLayer_coeff, ite_eq_left (by simp [he])] at h
    exact h
  have hP_all_nn : ∀ u, 0 ≤ P.coeff u := by
    intro u
    by_cases h0 : bCount u = 0
    · rw [(bCount_eq_zero_iff u).mp h0]
      exact hP_zero_nn u.length
    · by_cases h1 : bCount u = 1
      · have h := htop.1 u
        rw [bLayer_coeff, ite_eq_left (by omega)] at h
        rcases h with h0' | h1' <;> omega
      · have hlt : bDeg P < bCount u := by omega
        rw [coeff_eq_zero_of_bDeg_lt hPp hlt]
  have hQ_zero_nn : ∀ z : ℕ, 0 ≤ ρ z := by
    by_contra hneg_ex
    push Not at hneg_ex
    let z₀ : ℕ := Nat.find hneg_ex
    have hz₀_neg : ρ z₀ < 0 := Nat.find_spec hneg_ex
    have hz₀_min : ∀ j < z₀, 0 ≤ ρ j := fun j hj => by
      by_contra hlt
      exact Nat.find_min hneg_ex hj (not_le.mp hlt)
    have hz₀_pos : 1 ≤ z₀ := by
      by_contra h0
      have hz0 : z₀ = 0 := by omega
      have hrho0 : ρ 0 = 1 := hQ0
      rw [hz0, hrho0] at hz₀_neg
      omega
    obtain ⟨n, hn1, _, hPQ_univ⟩ := univariate_factorization_of_fps AB.a hC hCfin hPp hQp heq
    have hz₀_lt_n : z₀ < n := by
      by_contra hge
      have h0 := right_coeff_eq_zero_of_ge_order AB.a hPp hQp hP0 hQ0 hn1 hPQ_univ (not_lt.mp hge)
      change ρ z₀ = 0 at h0
      omega
    -- Fact 1: π x = 0 → ∀ k, p x k = 0
    have hfact1 : ∀ x k : ℕ, π x = 0 → p x k = 0 := by
      intro x k hx0
      by_contra hpk_ne
      have hex_k : ∃ k', p x k' = 1 := ⟨k, (hp_01 x k).resolve_left hpk_ne⟩
      let kmin : ℕ := Nat.find hex_k
      have hkmin_1 : p x kmin = 1 := Nat.find_spec hex_k
      have hkmin_0 : ∀ k' < kmin, p x k' = 0 := fun k' hk' =>
        (hp_01 x k').resolve_right (Nat.find_min hex_k hk')
      have hC2 := coeff_C2_balanced hPp hQp heq hd he x kmin z₀
      have hC2_nn := (char_coeff_nonneg_le_one C
        (List.replicate x AB.a ++ [AB.b] ++ List.replicate kmin AB.a ++ [AB.b] ++ List.replicate z₀ AB.a)).1
      change (FPS.char C : FPS AB ℤ).coeff _ =
        p x kmin * ρ z₀ + π x * q kmin z₀ +
        ((∑ k' ∈ Finset.range kmin, p x k' * q (kmin - 1 - k') z₀) -
         (∑ k' ∈ Finset.range (kmin + 1), p x k' * q (kmin - k') z₀)) at hC2
      have hsum1 : ∑ k' ∈ Finset.range kmin, p x k' * q (kmin - 1 - k') z₀ = 0 := by
        refine Finset.sum_eq_zero fun k' hk' => ?_
        rw [Finset.mem_range] at hk'
        rw [hkmin_0 k' hk', zero_mul]
      have hsum2 : ∑ k' ∈ Finset.range (kmin + 1), p x k' * q (kmin - k') z₀ = q 0 z₀ := by
        rw [Finset.sum_range_succ, Finset.sum_eq_zero (fun k' hk' => by
          rw [Finset.mem_range] at hk'
          rw [hkmin_0 k' hk', zero_mul]), zero_add, Nat.sub_self, hkmin_1, one_mul]
      rw [hkmin_1, one_mul, hx0, zero_mul, add_zero, hsum1, hsum2, zero_sub] at hC2
      have hq0_le : q 0 z₀ ≤ 1 := by rcases hq_01 0 z₀ with h | h <;> omega
      have hq0_ge : 0 ≤ q 0 z₀ := by rcases hq_01 0 z₀ with h | h <;> omega
      linarith
    -- Step 4a: p 0 0 = 0
    have hp00 : p 0 0 = 0 := by
      by_contra hne
      have hp00_1 : p 0 0 = 1 := (hp_01 0 0).resolve_left hne
      have hC2 := coeff_C2_balanced hPp hQp heq hd he 0 0 z₀
      have hC2_nn := (char_coeff_nonneg_le_one C
        (List.replicate 0 AB.a ++ [AB.b] ++ List.replicate 0 AB.a ++ [AB.b] ++ List.replicate z₀ AB.a)).1
      change (FPS.char C : FPS AB ℤ).coeff _ =
        p 0 0 * ρ z₀ + π 0 * q 0 z₀ +
        ((∑ k' ∈ Finset.range 0, p 0 k' * q (0 - 1 - k') z₀) -
         (∑ k' ∈ Finset.range 1, p 0 k' * q (0 - k') z₀)) at hC2
      have hpi0 : π 0 = 1 := hP0
      simp only [Finset.range_zero, Finset.sum_empty, Finset.range_one, Finset.sum_singleton,
        Nat.sub_zero, hp00_1, hpi0, one_mul, zero_sub] at hC2
      linarith
    -- Step 4b: ∃ k, p 0 k = 1
    have hex_p0 : ∃ k : ℕ, p 0 k = 1 := by
      by_contra hall
      push Not at hall
      have hp0_zero : ∀ k, p 0 k = 0 := fun k => (hp_01 0 k).resolve_right (hall k)
      have hC1 := coeff_C1_balanced heq 0 z₀
      have hC1_nn := (char_coeff_nonneg_le_one C
        (List.replicate 0 AB.a ++ [AB.b] ++ List.replicate z₀ AB.a)).1
      change (FPS.char C : FPS AB ℤ).coeff _ =
        π 0 * ρ z₀ +
        ((∑ k ∈ Finset.range z₀, p 0 k * ρ (z₀ - 1 - k)) -
         (∑ k ∈ Finset.range (z₀ + 1), p 0 k * ρ (z₀ - k))) +
        ((∑ i ∈ Finset.range 0, π i * q (0 - 1 - i) z₀) -
         (∑ i ∈ Finset.range 1, π i * q (0 - i) z₀)) at hC1
      have hpi0 : π 0 = 1 := hP0
      simp only [hp0_zero, zero_mul, Finset.sum_const_zero, sub_zero, add_zero,
        Finset.range_zero, Finset.sum_empty, Finset.range_one, Finset.sum_singleton,
        Nat.sub_zero, hpi0, one_mul, zero_sub] at hC1
      have hq0_ge : 0 ≤ q 0 z₀ := by rcases hq_01 0 z₀ with h | h <;> omega
      linarith
    let k₀ : ℕ := Nat.find hex_p0
    have hk₀_1 : p 0 k₀ = 1 := Nat.find_spec hex_p0
    have hk₀_0 : ∀ k < k₀, p 0 k = 0 := fun k hk =>
      (hp_01 0 k).resolve_right (Nat.find_min hex_p0 hk)
    have hk₀_pos : 1 ≤ k₀ := by
      by_contra h0
      have hk0 : k₀ = 0 := by omega
      rw [hk0] at hk₀_1
      omega
    -- Step 5: C₂[0][k₀][z₀] ≥ 0 forces ρ z₀ = -1, q k₀ z₀ = 1, q 0 z₀ = 0
    have hC2_k0 := coeff_C2_balanced hPp hQp heq hd he 0 k₀ z₀
    have hC2_k0_nn := (char_coeff_nonneg_le_one C
      (List.replicate 0 AB.a ++ [AB.b] ++ List.replicate k₀ AB.a ++ [AB.b] ++ List.replicate z₀ AB.a)).1
    change (FPS.char C : FPS AB ℤ).coeff _ =
      p 0 k₀ * ρ z₀ + π 0 * q k₀ z₀ +
      ((∑ k' ∈ Finset.range k₀, p 0 k' * q (k₀ - 1 - k') z₀) -
       (∑ k' ∈ Finset.range (k₀ + 1), p 0 k' * q (k₀ - k') z₀)) at hC2_k0
    have hsum1_k0 : ∑ k' ∈ Finset.range k₀, p 0 k' * q (k₀ - 1 - k') z₀ = 0 := by
      refine Finset.sum_eq_zero fun k' hk' => ?_
      rw [Finset.mem_range] at hk'
      rw [hk₀_0 k' hk', zero_mul]
    have hsum2_k0 : ∑ k' ∈ Finset.range (k₀ + 1), p 0 k' * q (k₀ - k') z₀ = q 0 z₀ := by
      rw [Finset.sum_range_succ, Finset.sum_eq_zero (fun k' hk' => by
        rw [Finset.mem_range] at hk'
        rw [hk₀_0 k' hk', zero_mul]), zero_add, Nat.sub_self, hk₀_1, one_mul]
    have hpi0 : π 0 = 1 := hP0
    rw [hk₀_1, one_mul, hpi0, one_mul, hsum1_k0, hsum2_k0, zero_sub] at hC2_k0
    have hqk0_le : q k₀ z₀ ≤ 1 := by rcases hq_01 k₀ z₀ with h | h <;> omega
    have hq0_ge : 0 ≤ q 0 z₀ := by rcases hq_01 0 z₀ with h | h <;> omega
    have hrho_z0_eq : ρ z₀ = -1 := by linarith
    have hqk0_eq : q k₀ z₀ = 1 := by linarith
    have hq0_eq : q 0 z₀ = 0 := by linarith
    -- Step 6: C₁[0][y] ≥ 0 for y ≤ k₀ gives k₀ < z₀ and ρ k₀ ≥ 1
    have hC1_0_y : ∀ y ≤ k₀,
        (FPS.char C : FPS AB ℤ).coeff (List.replicate 0 AB.a ++ [AB.b] ++ List.replicate y AB.a) =
        ρ y - (if y = k₀ then 1 else 0) - q 0 y := by
      intro y hy
      have hC1 := coeff_C1_balanced heq 0 y
      change (FPS.char C : FPS AB ℤ).coeff _ =
        π 0 * ρ y +
        ((∑ k ∈ Finset.range y, p 0 k * ρ (y - 1 - k)) -
         (∑ k ∈ Finset.range (y + 1), p 0 k * ρ (y - k))) +
        ((∑ i ∈ Finset.range 0, π i * q (0 - 1 - i) y) -
         (∑ i ∈ Finset.range 1, π i * q (0 - i) y)) at hC1
      have hs1 : ∑ k ∈ Finset.range y, p 0 k * ρ (y - 1 - k) = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        rw [Finset.mem_range] at hk
        rw [hk₀_0 k (lt_of_lt_of_le hk hy), zero_mul]
      have hs2 : ∑ k ∈ Finset.range (y + 1), p 0 k * ρ (y - k) = if y = k₀ then 1 else 0 := by
        rw [Finset.sum_range_succ, Finset.sum_eq_zero (fun k hk => by
          rw [Finset.mem_range] at hk
          rw [hk₀_0 k (lt_of_lt_of_le hk hy), zero_mul]), zero_add, Nat.sub_self]
        have hrho0 : ρ 0 = 1 := hQ0
        rw [hrho0, mul_one]
        by_cases hyk : y = k₀
        · rw [ite_eq_left hyk, hyk, hk₀_1]
        · rw [ite_eq_right hyk, hk₀_0 y (lt_of_le_of_ne hy hyk)]
      simp only [hpi0, one_mul, hs1, hs2, Finset.range_zero, Finset.sum_empty, Finset.range_one,
        Finset.sum_singleton, Nat.sub_zero, zero_sub] at hC1
      rw [hC1]
      ring
    have hk₀_ne_z₀ : k₀ ≠ z₀ := by
      intro heq_kz
      have hC1 := hC1_0_y z₀ (by omega)
      have hC1_nn := (char_coeff_nonneg_le_one C
        (List.replicate 0 AB.a ++ [AB.b] ++ List.replicate z₀ AB.a)).1
      rw [ite_eq_left heq_kz.symm, hrho_z0_eq, hq0_eq] at hC1
      omega
    have hk₀_lt_z₀ : k₀ < z₀ := by
      by_contra hge
      have hz_lt_k : z₀ < k₀ := lt_of_le_of_ne (not_lt.mp hge) hk₀_ne_z₀.symm
      have hC1 := hC1_0_y z₀ (le_of_lt hz_lt_k)
      have hC1_nn := (char_coeff_nonneg_le_one C
        (List.replicate 0 AB.a ++ [AB.b] ++ List.replicate z₀ AB.a)).1
      rw [ite_eq_right (ne_of_lt hz_lt_k), hrho_z0_eq, hq0_eq] at hC1
      omega
    have hrho_k0_ge : 1 ≤ ρ k₀ := by
      have hC1 := hC1_0_y k₀ le_rfl
      have hC1_nn := (char_coeff_nonneg_le_one C
        (List.replicate 0 AB.a ++ [AB.b] ++ List.replicate k₀ AB.a)).1
      rw [ite_eq_left rfl] at hC1
      have hqk_ge : 0 ≤ q 0 k₀ := by rcases hq_01 0 k₀ with h | h <;> omega
      omega
    have hk₀_lt_n : k₀ < n := lt_trans hk₀_lt_z₀ hz₀_lt_n
    have hPQ_k0 : ∑ i ∈ Finset.range (k₀ + 1), π i * ρ (k₀ - i) = 1 := by
      have hc := congrArg (fun f : Polynomial ℤ => f.coeff k₀) hPQ_univ
      rw [Polynomial.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun i j => (wsEvalUnivariate AB.a hPp).coeff i * (wsEvalUnivariate AB.a hQp).coeff j),
        coeff_geom_sum_int, ite_eq_left hk₀_lt_n] at hc
      convert hc using 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [wsEvalUnivariate_coeff, wsEvalUnivariate_coeff]
    have hterm_nn : ∀ i ∈ Finset.range (k₀ + 1), 0 ≤ π i * ρ (k₀ - i) := fun i hi => by
      rw [Finset.mem_range] at hi
      exact mul_nonneg (hP_zero_nn i) (hz₀_min (k₀ - i) (by omega))
    have hsum_split : ∑ i ∈ Finset.range (k₀ + 1), π i * ρ (k₀ - i) =
        π 0 * ρ k₀ + ∑ i ∈ Finset.range k₀, π (i + 1) * ρ (k₀ - (i + 1)) := by
      rw [Finset.sum_range_succ', Nat.sub_zero, add_comm]
    rw [hsum_split, hpi0, one_mul] at hPQ_k0
    have hrest_nn : 0 ≤ ∑ i ∈ Finset.range k₀, π (i + 1) * ρ (k₀ - (i + 1)) :=
      Finset.sum_nonneg fun i hi => by
        rw [Finset.mem_range] at hi
        exact mul_nonneg (hP_zero_nn (i + 1)) (hz₀_min (k₀ - (i + 1)) (by omega))
    have hrest_zero : ∑ i ∈ Finset.range k₀, π (i + 1) * ρ (k₀ - (i + 1)) = 0 := by linarith
    have hprod_zero : ∀ x, 1 ≤ x → x ≤ k₀ → π x * ρ (k₀ - x) = 0 := by
      intro x hx1 hxk
      have hmem : x - 1 ∈ Finset.range k₀ := Finset.mem_range.mpr (by omega)
      have hle := Finset.single_le_sum (fun i hi => by
        rw [Finset.mem_range] at hi
        exact mul_nonneg (hP_zero_nn (i + 1)) (hz₀_min (k₀ - (i + 1)) (by omega))) hmem
      have hx_eq : x - 1 + 1 = x := by omega
      rw [hx_eq] at hle
      have hnn := mul_nonneg (hP_zero_nn x) (hz₀_min (k₀ - x) (by omega))
      linarith
    -- Step 7: Final telescoping contradiction
    let f : ℕ → ℤ := fun x =>
      (∑ i ∈ Finset.range x, π i * q (x - 1 - i) z₀) -
      (∑ i ∈ Finset.range (x + 1), π i * q (x - i) z₀)
    have hf0 : f 0 = 0 := by
      dsimp [f]
      simp [hq0_eq]
    have hS_nonneg : 0 ≤ ∑ x ∈ Finset.range k₀,
        ρ (k₀ - (x + 1)) *
          (FPS.char C : FPS AB ℤ).coeff (List.replicate (x + 1) AB.a ++ [AB.b] ++ List.replicate z₀ AB.a) := by
      refine Finset.sum_nonneg fun x hx => ?_
      rw [Finset.mem_range] at hx
      exact mul_nonneg (hz₀_min (k₀ - (x + 1)) (by omega))
        (char_coeff_nonneg_le_one C _).1
    have hS_eq_f : ∑ x ∈ Finset.range k₀,
        ρ (k₀ - (x + 1)) *
          (FPS.char C : FPS AB ℤ).coeff (List.replicate (x + 1) AB.a ++ [AB.b] ++ List.replicate z₀ AB.a) =
        ∑ x ∈ Finset.range (k₀ + 1), ρ (k₀ - x) * f x := by
      rw [Finset.sum_range_succ', Nat.sub_zero, hf0, mul_zero, add_zero]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [Finset.mem_range] at hx
      have hC1 := coeff_C1_balanced heq (x + 1) z₀
      change (FPS.char C : FPS AB ℤ).coeff _ =
        π (x + 1) * ρ z₀ +
        ((∑ k ∈ Finset.range z₀, p (x + 1) k * ρ (z₀ - 1 - k)) -
         (∑ k ∈ Finset.range (z₀ + 1), p (x + 1) k * ρ (z₀ - k))) + f (x + 1) at hC1
      rw [hC1]
      by_cases hrho : ρ (k₀ - (x + 1)) = 0
      · simp [hrho]
      · have hpx : π (x + 1) = 0 := by
          have hp := hprod_zero (x + 1) (by omega) (by omega)
          rcases mul_eq_zero.mp hp with h0 | h0
          · exact h0
          · exact absurd h0 hrho
        have hp_zero : ∀ k, p (x + 1) k = 0 := fun k => hfact1 (x + 1) k hpx
        simp [hpx, hp_zero]
    let Q1z0 : Polynomial ℤ := ∑ m ∈ Finset.range (Q.deg + 1),
      Polynomial.C (q m z₀) * Polynomial.X ^ m
    have hQ1z0_coeff : ∀ m, Q1z0.coeff m = q m z₀ := fun m => by
      dsimp [Q1z0]
      rw [Polynomial.finsetSum_coeff]
      simp only [Polynomial.coeff_C_mul_X_pow]
      by_cases hm : m < Q.deg + 1
      · rw [Finset.sum_eq_single m]
        · simp
        · intro j _ hjm; simp [Ne.symm hjm]
        · intro hnot; rw [Finset.mem_range] at hnot; omega
      · have hqm : q m z₀ = 0 := FPS.coeff_eq_zero_of_deg_lt hQp (by
          simp only [List.length_append, List.length_replicate, List.length_singleton]
          omega)
        rw [hqm, Finset.sum_eq_zero]
        intro j hj
        rw [Finset.mem_range] at hj
        rw [ite_eq_right (by omega)]
    have hf_poly : ∀ x, f x = (wsEvalUnivariate AB.a hPp * (Polynomial.X - 1) * Q1z0).coeff x := by
      intro x
      dsimp [f]
      rw [mul_assoc, poly_coeff_mul_range]
      symm
      have hterm : ∀ i ∈ Finset.range (x + 1),
          (wsEvalUnivariate AB.a hPp).coeff i * ((Polynomial.X - 1) * Q1z0).coeff (x - i) =
          (if i < x then π i * q (x - 1 - i) z₀ else 0) - π i * q (x - i) z₀ := by
        intro i hi
        rw [Finset.mem_range] at hi
        rw [wsEvalUnivariate_coeff]
        change π i * ((Polynomial.X - 1) * Q1z0).coeff (x - i) = _
        rw [sub_mul, Polynomial.coeff_sub, one_mul]
        by_cases hix : i < x
        · rw [ite_eq_left hix]
          have hsub1 : x - i = (x - 1 - i) + 1 := by omega
          rw [hsub1, Polynomial.coeff_X_mul, hQ1z0_coeff, hQ1z0_coeff, ← hsub1]
          ring
        · have hxi : x - i = 0 := by omega
          rw [ite_eq_right hix, hxi, Polynomial.coeff_X_mul_zero, hQ1z0_coeff]
          ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_range_succ]
      have hlast : (if x < x then π x * q (x - 1 - x) z₀ else 0) = 0 := by simp
      rw [hlast, add_zero]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      rw [ite_eq_left hi]
    have hS_poly : ∑ x ∈ Finset.range (k₀ + 1), ρ (k₀ - x) * f x =
        (wsEvalUnivariate AB.a hQp * (wsEvalUnivariate AB.a hPp * (Polynomial.X - 1) * Q1z0)).coeff k₀ := by
      rw [poly_coeff_mul_range]
      refine Eq.trans ?_ (Finset.sum_range_reflect
          (fun i => (wsEvalUnivariate AB.a hQp).coeff i *
            (wsEvalUnivariate AB.a hPp * (Polynomial.X - 1) * Q1z0).coeff (k₀ - i)) (k₀ + 1))
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [Finset.mem_range] at hx
      rw [wsEvalUnivariate_coeff, ← hf_poly]
      have hidx1 : k₀ + 1 - 1 - x = k₀ - x := by omega
      have hidx2 : k₀ - (k₀ - x) = x := by omega
      rw [hidx1, hidx2]
    have hprod_alg : wsEvalUnivariate AB.a hQp * (wsEvalUnivariate AB.a hPp * (Polynomial.X - 1) * Q1z0) =
        (Polynomial.X ^ n - 1) * Q1z0 := by
      calc
        wsEvalUnivariate AB.a hQp * (wsEvalUnivariate AB.a hPp * (Polynomial.X - 1) * Q1z0)
            = ((Polynomial.X - 1) * (wsEvalUnivariate AB.a hPp * wsEvalUnivariate AB.a hQp)) * Q1z0 := by ring
        _ = ((Polynomial.X - 1) * ∑ k ∈ Finset.range n, Polynomial.X ^ k) * Q1z0 := by rw [hPQ_univ]
        _ = (Polynomial.X ^ n - 1) * Q1z0 := by rw [X_sub_one_mul_geom_sum_int]
    rw [hS_poly, hprod_alg, sub_mul, Polynomial.coeff_sub, one_mul, hQ1z0_coeff, hqk0_eq] at hS_eq_f
    have hXn_zero : (Polynomial.X ^ n * Q1z0).coeff k₀ = 0 := by
      rw [Polynomial.coeff_X_pow_mul']
      rw [ite_eq_right (by omega)]
    rw [hXn_zero, zero_sub] at hS_eq_f
    linarith
  refine ⟨hP_all_nn, fun v => ?_⟩
  by_cases h0 : bCount v = 0
  · rw [(bCount_eq_zero_iff v).mp h0]
    exact hQ_zero_nn v.length
  · by_cases h1 : bCount v = 1
    · have h := htop.2 v
      rw [bLayer_coeff, ite_eq_left (by omega)] at h
      rcases h with h0' | h1' <;> omega
    · have hlt : bDeg Q < bCount v := by omega
      rw [coeff_eq_zero_of_bDeg_lt hQp hlt]

/-- De Felice cubic positivity for balanced binary cap-3 maximal codes (`bDeg P = 1`, `bDeg Q = 1`). -/
theorem binary_cap3_balanced_nonneg {C : Set (List AB)} (hC : IsMaximalCode C) (hCfin : C.Finite)
    (_hcap : ∀ w ∈ C, bCount w ≤ 3) {P Q : FPS AB ℤ} (hPp : P.IsPoly) (hQp : Q.IsPoly)
    (hP0 : P.coeff [] = 1) (hQ0 : Q.coeff [] = 1)
    (heq : FPS.char C - 1 = P * (FPS.alpha AB - 1) * Q)
    (hd : bDeg P = 1) (he : bDeg Q = 1) :
    (∀ u, 0 ≤ P.coeff u) ∧ (∀ v, 0 ≤ Q.coeff v) := by
  have halt := penultimate_layer_alternative hC hCfin hPp hQp hP0 hQ0 heq (by omega) (by omega)
  rw [hd, he, Nat.sub_self] at halt
  by_cases hP_nn : ∀ x : ℕ, 0 ≤ P.coeff (List.replicate x AB.a)
  · exact binary_cap3_balanced_right_nonneg_of_left_nonneg hC hCfin hPp hQp hP0 hQ0 heq hd he hP_nn
  · have hQ_nn : ∀ z : ℕ, 0 ≤ Q.coeff (List.replicate z AB.a) := by
      intro z
      by_contra hlt
      apply halt
      push Not at hP_nn hlt
      rcases hP_nn with ⟨x, hx⟩
      exact ⟨⟨List.replicate x AB.a, bCount_replicate_a x, hx⟩,
        ⟨List.replicate z AB.a, bCount_replicate_a z, hlt⟩⟩
    let C' : Set (List AB) := List.reverse '' C
    have hC' : IsMaximalCode C' := isMaximalCode_reverse hC
    have hC'fin : C'.Finite := hCfin.image List.reverse
    have hchar_rev : fpsReverse (FPS.char C : FPS AB ℤ) = FPS.char C' := by
      classical
      ext w
      rw [fpsReverse_coeff, FPS.char_coeff, FPS.char_coeff]
      have hiff : w.reverse ∈ C ↔ w ∈ C' := by
        constructor
        · intro h; exact ⟨w.reverse, h, List.reverse_reverse w⟩
        · rintro ⟨x, hx, hrev⟩; rwa [← hrev, List.reverse_reverse]
      by_cases h : w.reverse ∈ C
      · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
      · rw [ite_eq_right h, ite_eq_right (fun hw => h (hiff.mpr hw))]
    have heq' : (FPS.char C' : FPS AB ℤ) - 1 =
        fpsReverse Q * (FPS.alpha AB - 1) * fpsReverse P := by
      calc
        (FPS.char C' : FPS AB ℤ) - 1
            = fpsReverse ((FPS.char C : FPS AB ℤ) - 1) := by
          rw [← hchar_rev, fpsReverse_sub, fpsReverse_one]
        _ = fpsReverse (P * (FPS.alpha AB - 1) * Q) := by rw [heq]
        _ = fpsReverse Q * fpsReverse (P * (FPS.alpha AB - 1)) := fpsReverse_mul _ _
        _ = fpsReverse Q * (fpsReverse (FPS.alpha AB - 1) * fpsReverse P) := by rw [fpsReverse_mul]
        _ = fpsReverse Q * (FPS.alpha AB - 1) * fpsReverse P := by
          rw [fpsReverse_sub, fpsReverse_alpha, fpsReverse_one, mul_assoc]
    have hres := binary_cap3_balanced_right_nonneg_of_left_nonneg hC' hC'fin
      (fpsReverse_isPoly hQp) (fpsReverse_isPoly hPp) (by simpa using hQ0) (by simpa using hP0)
      heq' (by rw [bDeg_fpsReverse, he]) (by rw [bDeg_fpsReverse, hd])
      (fun z => by simpa using hQ_nn z)
    refine ⟨fun u => ?_, fun v => ?_⟩
    · simpa using hres.2 u.reverse
    · simpa using hres.1 v.reverse

/-- Positivity of Reutenauer factors for any finite maximal binary code of cap 3. -/
theorem binary_cap3_nonneg {C : Set (List AB)} (hC : IsMaximalCode C) (hCfin : C.Finite)
    (hcap : ∀ w ∈ C, bCount w ≤ 3) {P Q : FPS AB ℤ} (hPp : P.IsPoly) (hQp : Q.IsPoly)
    (hP0 : P.coeff [] = 1) (hQ0 : Q.coeff [] = 1)
    (heq : FPS.char C - 1 = P * (FPS.alpha AB - 1) * Q) :
    (∀ u, 0 ≤ P.coeff u) ∧ (∀ v, 0 ≤ Q.coeff v) := by
  have hdeg := bDeg_sum_add_one_le hC hCfin hPp hQp hP0 hQ0 heq hcap
  by_cases hd0 : bDeg P = 0
  · exact nonneg_of_bDeg_left_zero hC hCfin hPp hQp hP0 hQ0 heq hd0
  · by_cases he0 : bDeg Q = 0
    · exact nonneg_of_bDeg_right_zero hC hCfin hPp hQp hP0 hQ0 heq he0
    · have hd1 : bDeg P = 1 := by omega
      have he1 : bDeg Q = 1 := by omega
      exact binary_cap3_balanced_nonneg hC hCfin hcap hPp hQp hP0 hQ0 heq hd1 he1

end BinaryBalancedPositivity

section ZeroOneCoefficients

/-- Nonnegative Reutenauer factors with constant term `1` must have all coefficients in `{0, 1}`. -/
theorem coeff_in_zero_one_of_nonneg {A : Type*} [Fintype A] {C : Set (List A)}
    (hC : IsMaximalCode C) (_hCfin : C.Finite) {P Q : FPS A ℤ} (_hPp : P.IsPoly) (_hQp : Q.IsPoly)
    (hP0 : P.coeff [] = 1) (hQ0 : Q.coeff [] = 1)
    (heq : FPS.char C - 1 = P * (FPS.alpha A - 1) * Q)
    (hPnn : ∀ u, 0 ≤ P.coeff u) (hQnn : ∀ v, 0 ≤ Q.coeff v) :
    (∀ u, P.coeff u = 0 ∨ P.coeff u = 1) ∧ (∀ v, Q.coeff v = 0 ∨ Q.coeff v = 1) := by
  have hPQ0 : P.coeff [] * Q.coeff [] = 1 := by rw [hP0, hQ0, mul_one]
  have heq_ws : wsSub (wsChar C) wsOne =
      wsMul P.coeff (wsMul (wsSub (wsAlpha A) wsOne) Q.coeff) := by
    have hcoeff := congrArg FPS.coeff heq
    change wsSub (wsChar C) wsOne =
      wsMul (wsMul P.coeff (wsSub (wsAlpha A) wsOne)) Q.coeff at hcoeff
    rw [wsMul_assoc] at hcoeff
    exact hcoeff
  have hstar := star_identity_of_factorization hC.isCode hPQ0 heq_ws
  have hfps_star : Q * FPS.char (WordMonoid C) * P = FPS.char Set.univ := by
    ext w
    have hw := congrFun hstar w
    change (Q * (FPS.char (WordMonoid C) * P)).coeff w = (FPS.char Set.univ : FPS A ℤ).coeff w at hw
    rwa [mul_assoc]
  have hCstar_nn : ∀ w : List A, 0 ≤ (FPS.char (WordMonoid C) : FPS A ℤ).coeff w := by
    intro w
    classical
    rw [FPS.char_coeff]
    split_ifs <;> norm_num
  have hnil_mem : ([] : List A) ∈ WordMonoid C := ⟨[], by simp, rfl⟩
  have hCP_nn : ∀ w : List A, 0 ≤ (FPS.char (WordMonoid C) * P : FPS A ℤ).coeff w := by
    intro w
    rw [mul_coeff]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hCstar_nn _) (hPnn _)
  have hCP_nil : (FPS.char (WordMonoid C) * P : FPS A ℤ).coeff [] = 1 := by
    rw [mul_coeff_nil, FPS.char_coeff_mem hnil_mem, hP0, mul_one]
  constructor
  · intro u
    have h1 : (Q * (FPS.char (WordMonoid C) * P : FPS A ℤ)).coeff u = 1 := by
      have hc := congrArg (fun F : FPS A ℤ => F.coeff u) hfps_star
      rw [mul_assoc] at hc
      simpa [FPS.char_coeff_mem (Set.mem_univ u)] using hc
    have hle1 : (FPS.char (WordMonoid C) * P : FPS A ℤ).coeff u ≤ 1 := by
      rw [← h1, mul_coeff]
      have h0mem : (0 : Fin (u.length + 1)) ∈ Finset.univ := Finset.mem_univ _
      have hle := Finset.single_le_sum
        (s := Finset.univ)
        (f := fun i : Fin (u.length + 1) =>
          Q.coeff (u.take i) * (FPS.char (WordMonoid C) * P).coeff (u.drop i))
        (fun i _ => mul_nonneg (hQnn (u.take i)) (hCP_nn (u.drop i))) h0mem
      simpa [hQ0] using hle
    have hleP : P.coeff u ≤ (FPS.char (WordMonoid C) * P : FPS A ℤ).coeff u := by
      rw [mul_coeff]
      have h0mem : (0 : Fin (u.length + 1)) ∈ Finset.univ := Finset.mem_univ _
      have hle := Finset.single_le_sum
        (s := Finset.univ)
        (f := fun i : Fin (u.length + 1) =>
          (FPS.char (WordMonoid C) : FPS A ℤ).coeff (u.take i) * P.coeff (u.drop i))
        (fun i _ => mul_nonneg (hCstar_nn (u.take i)) (hPnn (u.drop i))) h0mem
      simpa [FPS.char_coeff_mem hnil_mem] using hle
    have hnn := hPnn u
    omega
  · intro v
    have h1 : (Q * (FPS.char (WordMonoid C) * P : FPS A ℤ)).coeff v = 1 := by
      have hc := congrArg (fun F : FPS A ℤ => F.coeff v) hfps_star
      rw [mul_assoc] at hc
      simpa [FPS.char_coeff_mem (Set.mem_univ v)] using hc
    have hleQ : Q.coeff v ≤ 1 := by
      rw [← h1, mul_coeff]
      have hlast : Fin.last v.length ∈ Finset.univ := Finset.mem_univ _
      have hle := Finset.single_le_sum
        (s := Finset.univ)
        (f := fun i : Fin (v.length + 1) =>
          Q.coeff (v.take i) * (FPS.char (WordMonoid C) * P).coeff (v.drop i))
        (fun i _ => mul_nonneg (hQnn (v.take i)) (hCP_nn (v.drop i))) hlast
      have htake : v.take (Fin.last v.length) = v := by simp
      have hdrop : v.drop (Fin.last v.length) = [] := by simp
      rw [htake, hdrop, hCP_nil, mul_one] at hle
      exact hle
    have hnn := hQnn v
    omega

end ZeroOneCoefficients

section ArbitraryAlphabetStructure

private theorem exists_unique_split_nonACount {A : Type*} [DecidableEq A] (a : A)
    {w : List A} {d e : ℕ} (hw : nonACount a w = d + e + 1) :
    ∃! p : List A × A × List A,
      w = p.1 ++ [p.2.1] ++ p.2.2 ∧ p.2.1 ≠ a ∧ nonACount a p.1 = d ∧ nonACount a p.2.2 = e := by
  induction w generalizing d with
  | nil => simp at hw
  | cons c w ih =>
    by_cases hca : c = a
    · subst hca
      simp only [nonACount_cons_self] at hw
      obtain ⟨⟨u', c', v'⟩, ⟨hw', hc', hu', hv'⟩, huniq⟩ := ih hw
      refine ⟨(c :: u', c', v'), ⟨by simp [hw'], hc', by simp [hu'], hv'⟩, ?_⟩
      rintro ⟨u, c₁, v⟩ ⟨huv, hc₁, hu, hv⟩
      cases u with
      | nil =>
        simp only [List.nil_append, List.singleton_append, List.cons.injEq] at huv
        exact absurd huv.1.symm hc₁
      | cons x u'' =>
        simp only [List.cons_append, List.cons.injEq] at huv
        rcases huv with ⟨rfl, htail⟩
        simp only [nonACount_cons_self] at hu
        have heq := huniq (u'', c₁, v) ⟨htail, hc₁, hu, hv⟩
        injection heq with h1 h2
        injection h2 with h21 h22
        subst h1 h21 h22
        rfl
    · simp only [nonACount_cons_of_ne hca] at hw
      cases d with
      | zero =>
        simp only [Nat.zero_add, Nat.add_right_cancel_iff] at hw
        refine ⟨([], c, w), ⟨by simp, hca, rfl, hw⟩, ?_⟩
        rintro ⟨u, c₁, v⟩ ⟨huv, hc₁, hu, hv⟩
        cases u with
        | nil =>
          simp only [List.nil_append, List.singleton_append, List.cons.injEq] at huv
          rcases huv with ⟨rfl, rfl⟩
          rfl
        | cons x u'' =>
          simp only [List.cons_append, List.cons.injEq] at huv
          rcases huv with ⟨rfl, _⟩
          simp [hca] at hu
      | succ d' =>
        have hw' : nonACount a w = d' + e + 1 := by omega
        obtain ⟨⟨u', c', v'⟩, ⟨hw'', hc', hu', hv'⟩, huniq⟩ := ih hw'
        refine ⟨(c :: u', c', v'), ⟨by simp [hw''], hc', by simp [hu', hca], hv'⟩, ?_⟩
        rintro ⟨u, c₁, v⟩ ⟨huv, hc₁, hu, hv⟩
        cases u with
        | nil =>
          simp only [List.nil_append, List.singleton_append, List.cons.injEq] at huv
          rcases huv with ⟨rfl, _⟩
          simp at hu
        | cons x u'' =>
          simp only [List.cons_append, List.cons.injEq] at huv
          rcases huv with ⟨rfl, htail⟩
          simp only [nonACount_cons_of_ne hca, Nat.add_right_cancel_iff] at hu
          have heq := huniq (u'', c₁, v) ⟨htail, hc₁, hu, hv⟩
          injection heq with h1 h2
          injection h2 with h21 h22
          subst h1 h21 h22
          rfl

private theorem nonALayer_top_single_marker_mul_coeff {A : Type*} [DecidableEq A] (a : A)
    (F G : FPS A ℤ) (d e : ℕ) {β : A} (hβ : β ≠ a) {u v : List A}
    (hu : nonACount a u = d) (hv : nonACount a v = e) :
    (nonALayer a F d * FPS.single [β] 1 * nonALayer a G e).coeff (u ++ [β] ++ v) =
      F.coeff u * G.coeff v := by
  let w := u ++ [β] ++ v
  have hbw : nonACount a w = d + e + 1 := by simp [w, hu, hv, hβ]; omega
  have huniq := exists_unique_split_nonACount a hbw
  rw [mul_coeff]
  let k : Fin (w.length + 1) := ⟨u.length + 1, by simp [w]⟩
  have hsum : (∑ i : Fin (w.length + 1),
      (nonALayer a F d * FPS.single [β] 1).coeff (w.take i) * (nonALayer a G e).coeff (w.drop i)) =
      (nonALayer a F d * FPS.single [β] 1).coeff (w.take k) * (nonALayer a G e).coeff (w.drop k) := by
    refine Finset.sum_eq_single k (fun i _ hi => ?_) (fun h => absurd (Finset.mem_univ _) h)
    rw [FPS.mul_single_coeff]
    split_ifs with hsuf
    · have htake : (w.take i).take ((w.take i).length - 1) ++ [β] = w.take i := by
        rcases hsuf with ⟨p, hp⟩
        rw [← hp]
        simp [List.length_append]
      let u' := (w.take i).take ((w.take i).length - 1)
      let v' := w.drop i
      have hw_split : w = u' ++ [β] ++ v' := by
        calc
          w = w.take i ++ w.drop i := (List.take_append_drop i w).symm
          _ = (u' ++ [β]) ++ v' := by rw [htake]
      by_cases hbu' : nonACount a u' = d
      · by_cases hbv' : nonACount a v' = e
        · exfalso
          have hpair : (u', β, v') = (u, β, v) :=
            huniq.unique ⟨hw_split, hβ, hbu', hbv'⟩ ⟨rfl, hβ, hu, hv⟩
          have hlen_u : u'.length = u.length := congrArg (fun p => p.1.length) hpair
          have htake_len : (w.take i).length = u'.length + 1 := by
            have := congrArg List.length htake
            rw [List.length_append, List.length_singleton] at this
            exact this.symm
          have hi_le : i.val ≤ w.length := Nat.lt_succ_iff.mp i.isLt
          rw [List.length_take_of_le hi_le] at htake_len
          apply hi
          ext
          dsimp [k]
          omega
        · rw [nonALayer_coeff a G e (w.drop i), ite_eq_right hbv', mul_zero]
      · have hne_d : nonACount a ((w.take i).take ((w.take i).length - [β].length)) ≠ d := by
          simpa only [List.length_singleton] using hbu'
        rw [nonALayer_coeff, ite_eq_right hne_d, zero_mul, zero_mul]
    · simp
  rw [hsum]
  have hkval : (k : ℕ) = u.length + 1 := rfl
  have htake_k : w.take k = u ++ [β] := by
    dsimp [w]
    rw [hkval, List.take_append_of_le_length (by simp)]
    exact List.take_of_length_le (by simp)
  have hdrop_k : w.drop k = v := by
    dsimp [w]
    rw [hkval, List.drop_append_of_le_length (by simp)]
    simp
  rw [htake_k, hdrop_k, FPS.mul_single_append_coeff]
  simp [hu, hv]

private theorem nonADeg_sum_add_one_le {A : Type*} [Fintype A] [DecidableEq A] (a : A)
    {C : Set (List A)} (_hCfin : C.Finite)
    {P Q : FPS A ℤ} (hPp : P.IsPoly) (hQp : Q.IsPoly)
    (hP0 : P.coeff [] = 1) (hQ0 : Q.coeff [] = 1)
    (heq : FPS.char C - 1 = P * (FPS.alpha A - 1) * Q)
    (hcap : ∀ w ∈ C, nonACount a w ≤ 3) (hB : ∃ β : A, β ≠ a) :
    nonADeg a P + nonADeg a Q + 1 ≤ 3 := by
  classical
  rcases hB with ⟨β, hβ⟩
  let d := nonADeg a P
  let e := nonADeg a Q
  have hPne : P ≠ 0 := fun h => by
    have := congrArg (fun F : FPS A ℤ => F.coeff []) h
    simp [hP0] at this
  have hQne : Q ≠ 0 := fun h => by
    have := congrArg (fun F : FPS A ℤ => F.coeff []) h
    simp [hQ0] at this
  have hPd_ne : nonALayer a P d ≠ 0 := nonALayer_nonADeg_ne_zero a hPp hPne
  have hQe_ne : nonALayer a Q e ≠ 0 := nonALayer_nonADeg_ne_zero a hQp hQne
  have hPd_p : (nonALayer a P d).IsPoly := nonALayer_isPoly a hPp d
  have hQe_p : (nonALayer a Q e).IsPoly := nonALayer_isPoly a hQp e
  obtain ⟨u, hu_len, hu_c⟩ := FPS.exists_word_length_eq_deg hPd_p hPd_ne
  obtain ⟨v, hv_len, hv_c⟩ := FPS.exists_word_length_eq_deg hQe_p hQe_ne
  have hu_b : nonACount a u = d := by
    by_contra hne
    apply hu_c
    rw [nonALayer_coeff, ite_eq_right hne]
  have hv_b : nonACount a v = e := by
    by_contra hne
    apply hv_c
    rw [nonALayer_coeff, ite_eq_right hne]
  have hu_nz : P.coeff u ≠ 0 := by
    simpa [nonALayer_coeff, hu_b] using hu_c
  have hv_nz : Q.coeff v ≠ 0 := by
    simpa [nonALayer_coeff, hv_b] using hv_c
  have htop_layer : nonALayer a (FPS.char C : FPS A ℤ) (d + e + 1) =
      nonALayer a P d * (FPS.alpha A - FPS.single [a] 1) * nonALayer a Q e := by
    have hA1p : (FPS.alpha A - 1 : FPS A ℤ).IsPoly := FPS.isPoly_alpha.sub FPS.isPoly_one
    have hPA1p : (P * (FPS.alpha A - 1)).IsPoly := hPp.mul hA1p
    have hPA1_deg : nonADeg a (P * (FPS.alpha A - 1)) ≤ d + 1 :=
      (nonADeg_mul_le a hPp hA1p).trans (Nat.add_le_add_left (nonADeg_alpha_sub_one_le a) d)
    have hsub : nonALayer a (FPS.char C : FPS A ℤ) (d + e + 1) =
        nonALayer a (FPS.char C - 1 : FPS A ℤ) (d + e + 1) := by
      rw [nonALayer_sub, nonALayer_one_pos a (by omega), sub_zero]
    rw [hsub, heq]
    have htop_mul : ∀ {F G : FPS A ℤ}, F.IsPoly → G.IsPoly →
        ∀ {d' e' : ℕ}, nonADeg a F ≤ d' → nonADeg a G ≤ e' →
        nonALayer a (F * G) (d' + e') = nonALayer a F d' * nonALayer a G e' := by
      intro F G hFp hGp d' e' hd' he'
      rw [nonALayer_mul, Finset.sum_eq_single d']
      · simp
      · intro i hi hid
        rw [Finset.mem_range] at hi
        rcases lt_or_gt_of_ne hid with hlt | hgt
        · rw [nonALayer_eq_zero_of_gt a hGp (by omega), mul_zero]
        · rw [nonALayer_eq_zero_of_gt a hFp (by omega), zero_mul]
      · intro hnot
        rw [Finset.mem_range] at hnot
        omega
    have hidx : d + e + 1 = (d + 1) + e := by omega
    rw [hidx, htop_mul hPA1p hQp hPA1_deg le_rfl,
      htop_mul hPp hA1p le_rfl (nonADeg_alpha_sub_one_le a),
      nonALayer_alpha_sub_one_one]
  let w := u ++ [β] ++ v
  have hw_b : nonACount a w = d + e + 1 := by simp [w, hu_b, hv_b, hβ]; omega
  have hB_split : nonALayer a P d * (FPS.alpha A - FPS.single [a] 1) * nonALayer a Q e =
      nonALayer a P d * FPS.single [β] 1 * nonALayer a Q e +
      nonALayer a P d * ((FPS.alpha A - FPS.single [a] 1) - FPS.single [β] 1) * nonALayer a Q e := by
    simp only [sub_mul, mul_sub]
    abel
  have hrest_zero :
      (nonALayer a P d * ((FPS.alpha A - FPS.single [a] 1) - FPS.single [β] 1) * nonALayer a Q e).coeff w = 0 := by
    rw [mul_coeff]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [mul_coeff]
    by_cases hG : (nonALayer a Q e).coeff (w.drop i) = 0
    · rw [hG, mul_zero]
    · have hdrop_b : nonACount a (w.drop i) = e := by
        by_contra hne
        apply hG
        rw [nonALayer_coeff, ite_eq_right hne]
      have htake_b : nonACount a (w.take i) = d + 1 := by
        have hsp : nonACount a (w.take i) + nonACount a (w.drop i) = nonACount a w := by
          rw [← nonACount_append, List.take_append_drop]
        omega
      refine mul_eq_zero_of_left ?_ _
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hF : (nonALayer a P d).coeff ((w.take i).take j) = 0
      · rw [hF, zero_mul]
      · have htake_j_b : nonACount a ((w.take i).take j) = d := by
          by_contra hne
          apply hF
          rw [nonALayer_coeff, ite_eq_right hne]
        have hdrop_j_b : nonACount a ((w.take i).drop j) = 1 := by
          have hsp : nonACount a ((w.take i).take j) + nonACount a ((w.take i).drop j) =
              nonACount a (w.take i) := by
            rw [← nonACount_append, List.take_append_drop]
          omega
        refine mul_eq_zero_of_right _ ?_
        rcases em (((w.take i).drop j).length = 1) with hlen1 | hlen_ne1
        · obtain ⟨c, hc⟩ := List.length_eq_one_iff.mp hlen1
          by_cases hcβ : c = β
          · subst hcβ; rw [hc]; simp [hβ]
          · by_cases hca : c = a
            · subst hca; rw [hc] at hdrop_j_b; simp at hdrop_j_b
            · exfalso
              have hw_eq' : w = (w.take i).take j ++ [c] ++ w.drop i := by
                rw [← hc, List.take_append_drop, List.take_append_drop]
              have hu_sp := exists_unique_split_nonACount a hw_b
              have hp1 := hu_sp.unique
                (y₁ := ((w.take i).take j, c, w.drop i)) (y₂ := (u, β, v))
                ⟨hw_eq', hca, htake_j_b, hdrop_b⟩
                ⟨rfl, hβ, hu_b, hv_b⟩
              exact hcβ (congrArg (fun x => x.2.1) hp1)
        · rw [sub_coeff, sub_coeff, FPS.alpha_coeff, ite_eq_right hlen_ne1]
          have hne_a : (w.take i).drop j ≠ [a] := fun h => hlen_ne1 (by rw [h]; simp)
          have hne_β : (w.take i).drop j ≠ [β] := fun h => hlen_ne1 (by rw [h]; simp)
          rw [FPS.single_coeff_of_ne hne_a, FPS.single_coeff_of_ne hne_β]
          norm_num
  have hCw_ne : (FPS.char C : FPS A ℤ).coeff w ≠ 0 := by
    have h1 : (FPS.char C : FPS A ℤ).coeff w = (nonALayer a (FPS.char C : FPS A ℤ) (d + e + 1)).coeff w := by
      rw [nonALayer_coeff, ite_eq_left hw_b]
    rw [h1, htop_layer, hB_split, add_coeff, hrest_zero, add_zero,
      nonALayer_top_single_marker_mul_coeff a P Q d e hβ hu_b hv_b]
    exact mul_ne_zero hu_nz hv_nz
  have hw_mem : w ∈ C := by
    by_contra hnot
    exact hCw_ne (FPS.char_coeff_not_mem hnot)
  rw [← hw_b]
  exact hcap w hw_mem

private theorem exists_marker_of_nonACount_eq_one {A : Type*} [DecidableEq A] (a : A)
    {w : List A} (hw : nonACount a w = 1) :
    ∃ β : A, β ≠ a ∧ ∀ c ∈ w, c = a ∨ c = β := by
  induction w with
  | nil => simp at hw
  | cons x xs ih =>
    by_cases hxa : x = a
    · subst hxa
      simp only [nonACount_cons_self] at hw
      obtain ⟨β, hβ, hall⟩ := ih hw
      refine ⟨β, hβ, fun c hc => ?_⟩
      rcases List.mem_cons.mp hc with rfl | hc
      · exact Or.inl rfl
      · exact hall c hc
    · simp only [nonACount_cons_of_ne hxa] at hw
      have h0 : nonACount a xs = 0 := by omega
      have hxs := (nonACount_eq_zero_iff_forall a xs).mp h0
      refine ⟨x, hxa, fun c hc => ?_⟩
      rcases List.mem_cons.mp hc with rfl | hc
      · exact Or.inr rfl
      · exact Or.inl (hxs c hc)

private theorem lift_map_ab {A : Type*} (a β : A) (w : List A)
    (hw : ∀ c ∈ w, c = a ∨ c = β) :
    ∃ w' : List AB, w'.map (fun x => match x with | AB.a => a | AB.b => β) = w := by
  induction w with
  | nil => exact ⟨[], rfl⟩
  | cons c cs ih =>
    obtain ⟨cs', hcs'⟩ := ih (fun x hx => hw x (by simp [hx]))
    rcases hw c (by simp) with rfl | rfl
    · exact ⟨AB.a :: cs', by simp [hcs']⟩
    · exact ⟨AB.b :: cs', by simp [hcs']⟩

private theorem restrict_binary_coeff_zero_one {A : Type*} [Fintype A] [DecidableEq A] (a : A)
    {C : Set (List A)} (hC : IsMaximalCode C) (_hCfin : C.Finite)
    (hcap : ∀ w ∈ C, nonACount a w ≤ 3)
    {P Q : FPS A ℤ} (hPp : P.IsPoly) (hQp : Q.IsPoly)
    (hP0 : P.coeff [] = 1) (hQ0 : Q.coeff [] = 1)
    (heq : FPS.char C - 1 = P * (FPS.alpha A - 1) * Q)
    {β : A} (hβ : β ≠ a) :
    (∀ u : List AB,
      (FPS.restrictRingHom (fun x : AB => match x with | AB.a => a | AB.b => β) P).coeff u = 0 ∨
      (FPS.restrictRingHom (fun x : AB => match x with | AB.a => a | AB.b => β) P).coeff u = 1) ∧
    (∀ v : List AB,
      (FPS.restrictRingHom (fun x : AB => match x with | AB.a => a | AB.b => β) Q).coeff v = 0 ∨
      (FPS.restrictRingHom (fun x : AB => match x with | AB.a => a | AB.b => β) Q).coeff v = 1) := by
  let ι : AB → A := fun x => match x with | AB.a => a | AB.b => β
  have hι : Function.Injective ι := by
    intro x y hxy
    cases x <;> cases y <;> simp [ι] at hxy
    · rfl
    · exact absurd hxy.symm hβ
    · exact absurd hxy hβ
    · rfl
  let CB : Set (List AB) := List.map ι ⁻¹' C
  let PB : FPS AB ℤ := FPS.restrictRingHom ι P
  let QB : FPS AB ℤ := FPS.restrictRingHom ι Q
  have hPBp : PB.IsPoly := hPp.restrictRingHom hι
  have hQBp : QB.IsPoly := hQp.restrictRingHom hι
  have hPB0 : PB.coeff [] = 1 := by simp [PB, hP0]
  have hQB0 : QB.coeff [] = 1 := by simp [QB, hQ0]
  have hres := congrArg (FPS.restrictRingHom ι) heq
  have hchar_res : FPS.restrictRingHom ι (FPS.char C : FPS A ℤ) = FPS.char CB := by
    classical
    ext w
    rw [FPS.restrictRingHom_coeff, FPS.char_coeff, FPS.char_coeff]
    rfl
  have halpha_res : FPS.restrictRingHom ι (FPS.alpha A : FPS A ℤ) = FPS.alpha AB := by
    ext w
    simp [FPS.restrictRingHom_coeff, FPS.alpha_coeff]
  rw [map_sub, map_one, map_mul, map_mul, map_sub, map_one, hchar_res, halpha_res] at hres
  have hCB0 : ([] : List AB) ∉ CB := fun h => hC.isCode.ne_nil (by simpa [CB] using h) rfl
  have hCB_ws : wsSub (wsChar CB) wsOne = wsMul PB.coeff (wsMul (wsSub (wsAlpha AB) wsOne) QB.coeff) := by
    have hc := congrArg FPS.coeff hres
    change wsSub (wsChar CB) wsOne = wsMul (wsMul PB.coeff (wsSub (wsAlpha AB) wsOne)) QB.coeff at hc
    rw [wsMul_assoc] at hc
    exact hc
  obtain ⟨hCBfin, hCBmax, _⟩ := reutenauer_converse_char hCB0 hPBp hQBp hCB_ws
  have hCBcap : ∀ w ∈ CB, bCount w ≤ 3 := by
    intro w hw
    have hwC : w.map ι ∈ C := hw
    have hbc_all : ∀ w' : List AB, bCount w' = nonACount a (w'.map ι) := by
      intro w'
      induction w' with
      | nil => simp
      | cons c cs ih =>
        cases c with
        | a => simp [ι, bCount_cons_a, List.map_cons, ih]
        | b => simp [ι, bCount_cons_b, List.map_cons, nonACount_cons_of_ne hβ, ih]
    rw [hbc_all w]
    exact hcap _ hwC
  obtain ⟨hPBnn, hQBnn⟩ := binary_cap3_nonneg hCBmax hCBfin hCBcap hPBp hQBp hPB0 hQB0 hres
  exact coeff_in_zero_one_of_nonneg hCBmax hCBfin hPBp hQBp hPB0 hQB0 hres hPBnn hQBnn

private theorem coeff_append_marker_of_nonADeg_right_zero {A : Type*} [Fintype A] [DecidableEq A]
    (a : A) {C : Set (List A)} {P Q : FPS A ℤ} (hQp : Q.IsPoly) (hQ0 : Q.coeff [] = 1)
    (heq : FPS.char C - 1 = P * (FPS.alpha A - 1) * Q) (he0 : nonADeg a Q = 0)
    (hd2 : nonADeg a P ≤ 2) (hPp : P.IsPoly)
    {u : List A} (hu : nonACount a u = 2) {β : A} (hβ : β ≠ a) :
    P.coeff u = (FPS.char C : FPS A ℤ).coeff (u ++ [β]) := by
  let w := u ++ [β]
  have hwne : w ≠ [] := by simp [w]
  have hw_b : nonACount a w = 3 := by simp [w, hu, hβ]
  have hQ_rep : ∀ v, Q.coeff v ≠ 0 → ∃ m : ℕ, v = List.replicate m a := fun v hv => by
    have h0 : nonACount a v = 0 := by
      by_contra hpos
      exact hv (coeff_eq_zero_of_nonADeg_lt a hQp (by omega))
    exact (nonACount_eq_zero_iff_exists_replicate a v).mp h0
  have hQ_drop_nil : ∀ i : Fin (w.length + 1), Q.coeff (w.drop i) ≠ 0 → i.val = w.length := by
    intro i hQi
    obtain ⟨m, hm⟩ := hQ_rep (w.drop i) hQi
    cases m with
    | zero =>
      have hlen : (w.drop i).length = 0 := by rw [hm, List.length_replicate]
      rw [List.length_drop] at hlen
      have hi_le : i.val ≤ w.length := Nat.lt_succ_iff.mp i.isLt
      omega
    | succ m' =>
      exfalso
      have hi_lt : i.val < w.length := by
        have := congrArg List.length hm
        rw [List.length_drop, List.length_replicate] at this
        omega
      have hlast1 : (w.drop i).getLast? = some β := by
        have hdrop_eq : w.drop i = u.drop i ++ [β] := by
          dsimp [w]
          rw [List.drop_append_of_le_length (by dsimp [w] at hi_lt; simp at hi_lt; omega)]
        rw [hdrop_eq, List.getLast?_append_of_ne_nil _ (by simp)]
        simp
      have hlast2 : (w.drop i).getLast? = some a := by
        rw [hm, List.replicate_succ', List.getLast?_append_of_ne_nil _ (by simp)]
        simp
      rw [hlast1] at hlast2
      exact hβ (Option.some.inj hlast2)
  have hPQ_zero : (P * Q).coeff w = 0 := by
    rw [mul_coeff]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hQ : Q.coeff (w.drop i) = 0
    · simp [hQ]
    · have hi := hQ_drop_nil i hQ
      have htake : w.take i = w := List.take_of_length_le (by omega)
      have hP0' : P.coeff w = 0 := coeff_eq_zero_of_nonADeg_lt a hPp (by omega)
      rw [htake, hP0', zero_mul]
  have hPAQ : (P * FPS.alpha A * Q).coeff w = P.coeff u := by
    rw [mul_coeff, Finset.sum_eq_single (Fin.last w.length)]
    · have htake : w.take (Fin.last w.length) = w := by simp
      have hdrop : w.drop (Fin.last w.length) = [] := by simp
      rw [htake, hdrop, hQ0, mul_one, FPS.mul_alpha_coeff, ite_eq_right hwne]
      dsimp [w]
      simp
    · intro i _ hi
      by_cases hQ : Q.coeff (w.drop i) = 0
      · simp [hQ]
      · exfalso
        apply hi
        ext
        exact hQ_drop_nil i hQ
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  have hc : (FPS.char C : FPS A ℤ).coeff w = (P * (FPS.alpha A - 1) * Q).coeff w := by
    have h := congrArg (fun F : FPS A ℤ => F.coeff w) heq
    simpa [hwne] using h
  rw [mul_sub, mul_one, sub_mul, sub_coeff, hPAQ, hPQ_zero, sub_zero] at hc
  exact hc.symm

/-- Structural factorization of any finite maximal code `C ⊆ A*` with `nonACount a w ≤ 3`. -/
structure CubicFactorization (A : Type*) [Fintype A] [DecidableEq A]
    (a : A) (C : Set (List A)) where
  order : ℕ
  horder_pos : 1 ≤ order
  pure_mem : List.replicate order a ∈ C
  P : Finset (List A)
  Q : Finset (List A)
  hP0 : [] ∈ P
  hQ0 : [] ∈ Q
  factor_eq : (FPS.char C : FPS A ℤ) - 1 =
    (FPS.char (P : Set (List A)) : FPS A ℤ) * (FPS.alpha A - 1) *
      FPS.char (Q : Set (List A))
  deg_sum_le : nonADeg a (FPS.char (P : Set (List A))) +
    nonADeg a (FPS.char (Q : Set (List A))) ≤ 2
  P₀ : Finset ℕ
  Q₀ : Finset ℕ
  hP₀_iff : ∀ i : ℕ, i ∈ P₀ ↔ List.replicate i a ∈ P
  hQ₀_iff : ∀ j : ℕ, j ∈ Q₀ ↔ List.replicate j a ∈ Q
  interval_fact : IsIntervalFact order P₀ Q₀

theorem lem_structure {A : Type*} [Fintype A] [DecidableEq A] (a : A) {C : Set (List A)}
    (hC : IsMaximalCode C) (hCfin : C.Finite) (hcap : ∀ w ∈ C, nonACount a w ≤ 3) :
    Nonempty (CubicFactorization A a C) := by
  classical
  by_cases hsub : Subsingleton A
  · obtain ⟨n, ⟨hn1, hnC⟩, huniq⟩ := exists_unique_pure_power hC hCfin a
    let P_set : Finset (List A) := {[]}
    let Q_set : Finset (List A) := (Finset.range n).image (fun k => List.replicate k a)
    have hC_eq : C = {List.replicate n a} := by
      ext w
      constructor
      · intro hw
        have hw_ne : w ≠ [] := hC.isCode.ne_nil hw
        have hw_len : 1 ≤ w.length := List.length_pos_iff.mpr hw_ne
        have hw_rep : w = List.replicate w.length a :=
          List.eq_replicate_iff.mpr ⟨rfl, fun c _ => Subsingleton.elim c a⟩
        have hwm : List.replicate w.length a ∈ C := by rwa [← hw_rep]
        have hlen_eq : w.length = n := huniq w.length ⟨hw_len, hwm⟩
        rw [hw_rep, hlen_eq]
        exact Set.mem_singleton _
      · intro hw
        rw [Set.mem_singleton_iff] at hw
        rwa [hw]
    have halpha : (FPS.alpha A : FPS A ℤ) = FPS.single [a] 1 := by
      ext w
      rcases w with _ | ⟨c, _ | ⟨d, u⟩⟩
      · simp
      · have hca : c = a := Subsingleton.elim c a
        subst hca; simp
      · simp
    have hP_char : (FPS.char (P_set : Set (List A)) : FPS A ℤ) = 1 := by
      ext w
      by_cases hw : w = []
      · subst hw; simp [P_set]
      · simp [P_set, hw]
    have hQ_char : (FPS.char (Q_set : Set (List A)) : FPS A ℤ) =
        ∑ k ∈ Finset.range n, FPS.single (List.replicate k a) 1 := by
      ext w
      rw [sum_coeff, FPS.char_coeff]
      by_cases hw : w ∈ (Q_set : Set (List A))
      · rw [ite_eq_left hw]
        simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_range, Q_set] at hw
        rcases hw with ⟨k, hk, rfl⟩
        rw [Finset.sum_eq_single k]
        · simp
        · intro j _ hjk
          exact FPS.single_coeff_of_ne (fun h => by
            have := congrArg List.length h
            simp at this
            exact hjk this.symm) 1
        · intro hnot; exact absurd (Finset.mem_range.mpr hk) hnot
      · rw [ite_eq_right hw, Finset.sum_eq_zero]
        intro k hk
        rw [Finset.mem_range] at hk
        exact FPS.single_coeff_of_ne (fun h => by
          apply hw
          simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_range, Q_set]
          exact ⟨k, hk, h.symm⟩) 1
    have hC_char : (FPS.char C : FPS A ℤ) = FPS.single (List.replicate n a) 1 := by
      ext w
      rw [FPS.char_coeff, hC_eq]
      by_cases hw : w = List.replicate n a
      · subst hw; simp
      · simp [hw]
    have hfactor : (FPS.char C : FPS A ℤ) - 1 =
        (FPS.char (P_set : Set (List A)) : FPS A ℤ) * (FPS.alpha A - 1) *
          FPS.char (Q_set : Set (List A)) := by
      rw [hC_char, hP_char, one_mul, halpha, hQ_char, Finset.mul_sum]
      simp_rw [sub_mul, one_mul, FPS.single_mul_single, List.singleton_append, ← List.replicate_succ,
        mul_one]
      rw [Finset.sum_sub_distrib]
      clear hC_eq hC_char hP_char hQ_char
      have htele : ∀ k : ℕ,
          (∑ x ∈ Finset.range k, FPS.single (List.replicate (x + 1) a) (1 : ℤ)) -
            (∑ x ∈ Finset.range k, FPS.single (List.replicate x a) (1 : ℤ)) =
          FPS.single (List.replicate k a) 1 - 1 := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [Finset.sum_range_succ, Finset.sum_range_succ, ← sub_add_sub_comm, ih]
          abel
      exact (htele n).symm
    have hPdeg : nonADeg a (FPS.char (P_set : Set (List A)) : FPS A ℤ) = 0 := by
      rw [hP_char, nonADeg_one]
    have hQdeg : nonADeg a (FPS.char (Q_set : Set (List A)) : FPS A ℤ) = 0 := by
      refine Nat.eq_zero_of_le_zero (nonADeg_le_of_forall_nonACount_gt a fun w hw => ?_)
      have h0 : nonACount a w = 0 := by
        rw [nonACount_eq_zero_iff_forall]
        intro c _
        exact Subsingleton.elim c a
      omega
    refine ⟨{
      order := n
      horder_pos := hn1
      pure_mem := hnC
      P := P_set
      Q := Q_set
      hP0 := Finset.mem_singleton_self []
      hQ0 := Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩
      factor_eq := hfactor
      deg_sum_le := by rw [hPdeg, hQdeg]; omega
      P₀ := {0}
      Q₀ := Finset.range n
      hP₀_iff := fun i => by
        simp only [Finset.mem_singleton, P_set]
        constructor
        · rintro rfl; rfl
        · intro hi
          have := congrArg List.length hi
          simpa using this
      hQ₀_iff := fun j => by
        simp only [Finset.mem_range, Finset.mem_image, Q_set]
        constructor
        · intro hj; exact ⟨j, hj, rfl⟩
        · rintro ⟨k, hk, hkj⟩
          have := congrArg List.length hkj
          simp only [List.length_replicate] at this
          omega
      interval_fact := IsIntervalFact.trivial_left n
    }⟩
  · have hB : ∃ β : A, β ≠ a := by
      by_contra hall
      push Not at hall
      apply hsub
      exact ⟨fun x y => (hall x).trans (hall y).symm⟩
    obtain ⟨β₀, hβ₀⟩ := hB
    obtain ⟨P, Q, hPp, hQp, hP0, hQ0, heq⟩ := reutenauer_factorization_fps hC hCfin
    have hdeg_le := nonADeg_sum_add_one_le a hCfin hPp hQp hP0 hQ0 heq hcap ⟨β₀, hβ₀⟩
    have hPQ01 : (∀ u, P.coeff u = 0 ∨ P.coeff u = 1) ∧ (∀ v, Q.coeff v = 0 ∨ Q.coeff v = 1) := by
      have hsub1 : ∀ u : List A, nonACount a u ≤ 1 → P.coeff u = 0 ∨ P.coeff u = 1 := by
        intro u hu
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hu with h0 | h1
        · have hall : ∀ c ∈ u, c = a ∨ c = β₀ := fun c hc =>
            Or.inl ((nonACount_eq_zero_iff_forall a u).mp h0 c hc)
          obtain ⟨u', hu'⟩ := lift_map_ab a β₀ u hall
          have h01 := (restrict_binary_coeff_zero_one a hC hCfin hcap hPp hQp hP0 hQ0 heq hβ₀).1 u'
          simpa [FPS.restrictRingHom_coeff, hu'] using h01
        · obtain ⟨β, hβ, hall⟩ := exists_marker_of_nonACount_eq_one a h1
          obtain ⟨u', hu'⟩ := lift_map_ab a β u hall
          have h01 := (restrict_binary_coeff_zero_one a hC hCfin hcap hPp hQp hP0 hQ0 heq hβ).1 u'
          simpa [FPS.restrictRingHom_coeff, hu'] using h01
      have hsub1Q : ∀ v : List A, nonACount a v ≤ 1 → Q.coeff v = 0 ∨ Q.coeff v = 1 := by
        intro v hv
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hv with h0 | h1
        · have hall : ∀ c ∈ v, c = a ∨ c = β₀ := fun c hc =>
            Or.inl ((nonACount_eq_zero_iff_forall a v).mp h0 c hc)
          obtain ⟨v', hv'⟩ := lift_map_ab a β₀ v hall
          have h01 := (restrict_binary_coeff_zero_one a hC hCfin hcap hPp hQp hP0 hQ0 heq hβ₀).2 v'
          simpa [FPS.restrictRingHom_coeff, hv'] using h01
        · obtain ⟨β, hβ, hall⟩ := exists_marker_of_nonACount_eq_one a h1
          obtain ⟨v', hv'⟩ := lift_map_ab a β v hall
          have h01 := (restrict_binary_coeff_zero_one a hC hCfin hcap hPp hQp hP0 hQ0 heq hβ).2 v'
          simpa [FPS.restrictRingHom_coeff, hv'] using h01
      constructor
      · intro u
        rcases lt_trichotomy (nonACount a u) 2 with hlt | heq2 | hgt
        · exact hsub1 u (by omega)
        · by_cases he0 : nonADeg a Q = 0
          · have hPc := coeff_append_marker_of_nonADeg_right_zero a hQp hQ0 heq he0
              (by omega) hPp heq2 hβ₀
            rw [hPc, FPS.char_coeff]
            split_ifs <;> simp
          · have hlt_deg : nonADeg a P < nonACount a u := by omega
            exact Or.inl (coeff_eq_zero_of_nonADeg_lt a hPp hlt_deg)
        · exact Or.inl (coeff_eq_zero_of_nonADeg_lt a hPp (by omega))
      · intro v
        rcases lt_trichotomy (nonACount a v) 2 with hlt | heq2 | hgt
        · exact hsub1Q v (by omega)
        · by_cases hd0 : nonADeg a P = 0
          · let C' : Set (List A) := List.reverse '' C
            have heq' : (FPS.char C' : FPS A ℤ) - 1 =
                fpsReverseGen Q * (FPS.alpha A - 1) * fpsReverseGen P := by
              calc
                (FPS.char C' : FPS A ℤ) - 1
                    = fpsReverseGen ((FPS.char C : FPS A ℤ) - 1) := by
                  rw [← fpsReverseGen_char C, fpsReverseGen_sub, fpsReverseGen_one]
                _ = fpsReverseGen (P * (FPS.alpha A - 1) * Q) := by rw [heq]
                _ = fpsReverseGen Q * fpsReverseGen (P * (FPS.alpha A - 1)) := fpsReverseGen_mul _ _
                _ = fpsReverseGen Q * (fpsReverseGen (FPS.alpha A - 1) * fpsReverseGen P) := by
                  rw [fpsReverseGen_mul]
                _ = fpsReverseGen Q * (FPS.alpha A - 1) * fpsReverseGen P := by
                  rw [fpsReverseGen_sub, fpsReverseGen_alpha, fpsReverseGen_one, mul_assoc]
            have heq2_rev : nonACount a v.reverse = 2 := by simpa using heq2
            have hQc := coeff_append_marker_of_nonADeg_right_zero a (fpsReverseGen_isPoly hPp)
              (by simpa using hP0) heq' (by rw [nonADeg_fpsReverseGen, hd0])
              (by rw [nonADeg_fpsReverseGen]; omega) (fpsReverseGen_isPoly hQp)
              (u := v.reverse) heq2_rev hβ₀
            have hQc' : Q.coeff v = (FPS.char C' : FPS A ℤ).coeff (v.reverse ++ [β₀]) := by
              simpa using hQc
            rw [hQc', FPS.char_coeff]
            split_ifs <;> simp
          · have hlt_deg : nonADeg a Q < nonACount a v := by omega
            exact Or.inl (coeff_eq_zero_of_nonADeg_lt a hQp hlt_deg)
        · exact Or.inl (coeff_eq_zero_of_nonADeg_lt a hQp (by omega))
    let P_fin : Finset (List A) := FPS.suppFinset hPp
    let Q_fin : Finset (List A) := FPS.suppFinset hQp
    have hP_char : (FPS.char (P_fin : Set (List A)) : FPS A ℤ) = P := by
      ext u
      by_cases hu : u ∈ P_fin
      · have hne : P.coeff u ≠ 0 := (FPS.mem_suppFinset hPp).mp hu
        have h1 : P.coeff u = 1 := (hPQ01.1 u).resolve_left hne
        rw [FPS.char_coeff_mem (Finset.mem_coe.mpr hu), h1]
      · have h0 : P.coeff u = 0 := by
          by_contra hne
          exact hu ((FPS.mem_suppFinset hPp).mpr hne)
        rw [FPS.char_coeff_not_mem (Finset.mem_coe.not.mpr hu), h0]
    have hQ_char : (FPS.char (Q_fin : Set (List A)) : FPS A ℤ) = Q := by
      ext v
      by_cases hv : v ∈ Q_fin
      · have hne : Q.coeff v ≠ 0 := (FPS.mem_suppFinset hQp).mp hv
        have h1 : Q.coeff v = 1 := (hPQ01.2 v).resolve_left hne
        rw [FPS.char_coeff_mem (Finset.mem_coe.mpr hv), h1]
      · have h0 : Q.coeff v = 0 := by
          by_contra hne
          exact hv ((FPS.mem_suppFinset hQp).mpr hne)
        rw [FPS.char_coeff_not_mem (Finset.mem_coe.not.mpr hv), h0]
    obtain ⟨n, hn1, hnC, hPQ_univ⟩ := univariate_factorization_of_fps a hC hCfin hPp hQp heq
    let P₀ : Finset ℕ := (Finset.range (P.deg + 1)).filter (fun i => List.replicate i a ∈ P_fin)
    let Q₀ : Finset ℕ := (Finset.range (Q.deg + 1)).filter (fun j => List.replicate j a ∈ Q_fin)
    have hP₀_iff : ∀ i : ℕ, i ∈ P₀ ↔ List.replicate i a ∈ P_fin := fun i => by
      simp only [P₀, Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
      intro hi
      have hne : P.coeff (List.replicate i a) ≠ 0 := (FPS.mem_suppFinset hPp).mp hi
      by_contra hge
      have hlt : P.deg < (List.replicate i a).length := by simp; omega
      exact hne (FPS.coeff_eq_zero_of_deg_lt hPp hlt)
    have hQ₀_iff : ∀ j : ℕ, j ∈ Q₀ ↔ List.replicate j a ∈ Q_fin := fun j => by
      simp only [Q₀, Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
      intro hj
      have hne : Q.coeff (List.replicate j a) ≠ 0 := (FPS.mem_suppFinset hQp).mp hj
      by_contra hge
      have hlt : Q.deg < (List.replicate j a).length := by simp; omega
      exact hne (FPS.coeff_eq_zero_of_deg_lt hQp hlt)
    have hP₀_poly : (P₀.sum fun i => (Polynomial.X : Polynomial ℤ) ^ i) = wsEvalUnivariate a hPp := by
      ext i
      rw [Polynomial.finsetSum_coeff, wsEvalUnivariate_coeff]
      simp only [Polynomial.coeff_X_pow]
      by_cases hi : i ∈ P₀
      · rw [Finset.sum_eq_single i]
        · rw [ite_eq_left rfl]
          have hmem : List.replicate i a ∈ P_fin := (hP₀_iff i).mp hi
          have hne : P.coeff (List.replicate i a) ≠ 0 := (FPS.mem_suppFinset hPp).mp hmem
          exact ((hPQ01.1 (List.replicate i a)).resolve_left hne).symm
        · intro k _ hki; simp [Ne.symm hki]
        · intro hnot; exact absurd hi hnot
      · have hnot_mem : List.replicate i a ∉ P_fin := fun hm => hi ((hP₀_iff i).mpr hm)
        have h0 : P.coeff (List.replicate i a) = 0 := by
          by_contra hne
          exact hnot_mem ((FPS.mem_suppFinset hPp).mpr hne)
        rw [h0, Finset.sum_eq_zero]
        intro k hk
        have hne : k ≠ i := fun h => hi (h ▸ hk)
        simp [Ne.symm hne]
    have hQ₀_poly : (Q₀.sum fun j => (Polynomial.X : Polynomial ℤ) ^ j) = wsEvalUnivariate a hQp := by
      ext j
      rw [Polynomial.finsetSum_coeff, wsEvalUnivariate_coeff]
      simp only [Polynomial.coeff_X_pow]
      by_cases hj : j ∈ Q₀
      · rw [Finset.sum_eq_single j]
        · rw [ite_eq_left rfl]
          have hmem : List.replicate j a ∈ Q_fin := (hQ₀_iff j).mp hj
          have hne : Q.coeff (List.replicate j a) ≠ 0 := (FPS.mem_suppFinset hQp).mp hmem
          exact ((hPQ01.2 (List.replicate j a)).resolve_left hne).symm
        · intro k _ hkj; simp [Ne.symm hkj]
        · intro hnot; exact absurd hj hnot
      · have hnot_mem : List.replicate j a ∉ Q_fin := fun hm => hj ((hQ₀_iff j).mpr hm)
        have h0 : Q.coeff (List.replicate j a) = 0 := by
          by_contra hne
          exact hnot_mem ((FPS.mem_suppFinset hQp).mpr hne)
        rw [h0, Finset.sum_eq_zero]
        intro k hk
        have hne : k ≠ j := fun h => hj (h ▸ hk)
        simp [Ne.symm hne]
    have hIF : IsIntervalFact n P₀ Q₀ := by
      unfold IsIntervalFact
      rw [hP₀_poly, hQ₀_poly, hPQ_univ]
    refine ⟨{
      order := n
      horder_pos := hn1
      pure_mem := hnC
      P := P_fin
      Q := Q_fin
      hP0 := (FPS.mem_suppFinset hPp).mpr (by simp [hP0])
      hQ0 := (FPS.mem_suppFinset hQp).mpr (by simp [hQ0])
      factor_eq := by rw [hP_char, hQ_char]; exact heq
      deg_sum_le := by rw [hP_char, hQ_char]; omega
      P₀ := P₀
      Q₀ := Q₀
      hP₀_iff := hP₀_iff
      hQ₀_iff := hQ₀_iff
      interval_fact := hIF
    }⟩

end ArbitraryAlphabetStructure

section CubicFactorizationProperties

variable {A : Type*} [Fintype A] [DecidableEq A] {a : A} {C : Set (List A)}

theorem CubicFactorization.isPoly_P (cf : CubicFactorization A a C) :
    (FPS.char (cf.P : Set (List A)) : FPS A ℤ).IsPoly :=
  FPS.isPoly_char_of_finite cf.P.finite_toSet

theorem CubicFactorization.isPoly_Q (cf : CubicFactorization A a C) :
    (FPS.char (cf.Q : Set (List A)) : FPS A ℤ).IsPoly :=
  FPS.isPoly_char_of_finite cf.Q.finite_toSet

theorem CubicFactorization.mem_C_iff (cf : CubicFactorization A a C) (w : List A) :
    w ∈ C ↔
      (1 + (FPS.char (cf.P : Set (List A)) : FPS A ℤ) * (FPS.alpha A - 1) *
        FPS.char (cf.Q : Set (List A))).coeff w = 1 := by
  have hc := congrArg (fun F : FPS A ℤ => F.coeff w) cf.factor_eq
  rw [sub_coeff, one_coeff, FPS.char_coeff] at hc
  by_cases hw0 : w = []
  · subst hw0
    have hPnil : (FPS.char (cf.P : Set (List A)) : FPS A ℤ).coeff [] = 1 :=
      FPS.char_coeff_mem (Finset.mem_coe.mpr cf.hP0)
    have hQnil : (FPS.char (cf.Q : Set (List A)) : FPS A ℤ).coeff [] = 1 :=
      FPS.char_coeff_mem (Finset.mem_coe.mpr cf.hQ0)
    rw [add_coeff, one_coeff_nil]
    simp only [↓reduceIte, mul_coeff_nil, sub_coeff, FPS.alpha_coeff_nil, one_coeff_nil, zero_sub,
      hPnil, hQnil, mul_neg, mul_one] at hc ⊢
    split_ifs at hc with hmem
    · omega
    · simp only [hmem, false_iff]
      omega
  · simp only [ite_eq_right hw0, sub_zero] at hc
    rw [add_coeff, one_coeff, ite_eq_right hw0, zero_add, ← hc]
    split_ifs with hmem <;> simp [hmem]

theorem CubicFactorization.finite_and_isMaximalCode (cf : CubicFactorization A a C) :
    C.Finite ∧ IsMaximalCode C := by
  have h01 : ∀ w,
      (1 + (FPS.char (cf.P : Set (List A)) : FPS A ℤ) * (FPS.alpha A - 1) *
        FPS.char (cf.Q : Set (List A))).coeff w = 0 ∨
      (1 + (FPS.char (cf.P : Set (List A)) : FPS A ℤ) * (FPS.alpha A - 1) *
        FPS.char (cf.Q : Set (List A))).coeff w = 1 := by
    intro w
    by_cases hw : w ∈ C
    · exact Or.inr ((cf.mem_C_iff w).mp hw)
    · have hc := congrArg (fun F : FPS A ℤ => F.coeff w) cf.factor_eq
      rw [sub_coeff, one_coeff, FPS.char_coeff_not_mem hw] at hc
      by_cases hw0 : w = []
      · subst hw0
        have hPnil : (FPS.char (cf.P : Set (List A)) : FPS A ℤ).coeff [] = 1 :=
          FPS.char_coeff_mem (Finset.mem_coe.mpr cf.hP0)
        have hQnil : (FPS.char (cf.Q : Set (List A)) : FPS A ℤ).coeff [] = 1 :=
          FPS.char_coeff_mem (Finset.mem_coe.mpr cf.hQ0)
        left
        rw [add_coeff, one_coeff_nil, mul_coeff_nil, mul_coeff_nil, sub_coeff,
          FPS.alpha_coeff_nil, one_coeff_nil, hPnil, hQnil]
        ring
      · rw [add_coeff, one_coeff, ite_eq_right hw0, zero_add, ← hc, ite_eq_right hw0, zero_sub, neg_zero]
        exact Or.inl rfl
  obtain ⟨hfin, hmax, _⟩ := char_maximalCode_of_factorization cf.P cf.Q cf.hP0 cf.hQ0 h01
  have hCeq : C = {w | (1 + (FPS.char (cf.P : Set (List A)) : FPS A ℤ) * (FPS.alpha A - 1) *
      FPS.char (cf.Q : Set (List A))).coeff w = 1} := by
    ext w
    exact cf.mem_C_iff w
  rw [hCeq]
  exact ⟨hfin, hmax⟩

theorem CubicFactorization.finite (cf : CubicFactorization A a C) : C.Finite :=
  cf.finite_and_isMaximalCode.1

theorem CubicFactorization.isMaximalCode (cf : CubicFactorization A a C) : IsMaximalCode C :=
  cf.finite_and_isMaximalCode.2

theorem CubicFactorization.nonACount_le_three (cf : CubicFactorization A a C) {w : List A}
    (hw : w ∈ C) : nonACount a w ≤ 3 := by
  have hw_coeff : (FPS.char C : FPS A ℤ).coeff w = 1 := FPS.char_coeff_mem hw
  have hwne : w ≠ [] := cf.isMaximalCode.isCode.ne_nil hw
  have hdeg : nonADeg a ((FPS.char (cf.P : Set (List A)) : FPS A ℤ) * (FPS.alpha A - 1) *
      FPS.char (cf.Q : Set (List A))) ≤ 3 := by
    have h1 := nonADeg_mul_le a (cf.isPoly_P.mul (FPS.isPoly_alpha.sub FPS.isPoly_one)) cf.isPoly_Q
    have h2 := nonADeg_mul_le a cf.isPoly_P (FPS.isPoly_alpha.sub FPS.isPoly_one)
    have h3 := nonADeg_alpha_sub_one_le a
    have h4 := cf.deg_sum_le
    omega
  by_contra hlt
  have hzero := coeff_eq_zero_of_nonADeg_lt a
    ((cf.isPoly_P.mul (FPS.isPoly_alpha.sub FPS.isPoly_one)).mul cf.isPoly_Q)
    (w := w) (by omega)
  have hc := congrArg (fun F : FPS A ℤ => F.coeff w) cf.factor_eq
  rw [sub_coeff, one_coeff, ite_eq_right hwne, sub_zero, hw_coeff, hzero] at hc
  omega

theorem CubicFactorization.pure_mem_iff (cf : CubicFactorization A a C) (k : ℕ) :
    List.replicate k a ∈ C ↔ k = cf.order := by
  constructor
  · intro hk
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · exact absurd hk (fun h => cf.isMaximalCode.isCode.ne_nil h rfl)
    · obtain ⟨n, _, huniq⟩ := exists_unique_pure_power cf.isMaximalCode cf.finite a
      exact (huniq k ⟨hk_pos, hk⟩).trans (huniq cf.order ⟨cf.horder_pos, cf.pure_mem⟩).symm
  · rintro rfl
    exact cf.pure_mem

/-- Reversing all words exchanges `(P, Q)` to `(Q.reverse, P.reverse)`, swaps `P₀ ↔ Q₀`,
and preserves `order` and `IsIntervalFact`. -/
def CubicFactorization.reverse (cf : CubicFactorization A a C) :
    CubicFactorization A a (List.reverse '' C) where
  order := cf.order
  horder_pos := cf.horder_pos
  pure_mem := ⟨List.replicate cf.order a, cf.pure_mem, List.reverse_replicate⟩
  P := cf.Q.image List.reverse
  Q := cf.P.image List.reverse
  hP0 := Finset.mem_image.mpr ⟨[], cf.hQ0, List.reverse_nil⟩
  hQ0 := Finset.mem_image.mpr ⟨[], cf.hP0, List.reverse_nil⟩
  factor_eq := by
    rw [← fpsReverseGen_char C, ← fpsReverseGen_char_finset cf.Q,
      ← fpsReverseGen_char_finset cf.P]
    calc
      fpsReverseGen (FPS.char C : FPS A ℤ) - 1
          = fpsReverseGen ((FPS.char C : FPS A ℤ) - 1) := by
        rw [fpsReverseGen_sub, fpsReverseGen_one]
      _ = fpsReverseGen ((FPS.char (cf.P : Set (List A)) : FPS A ℤ) *
            (FPS.alpha A - 1) * FPS.char (cf.Q : Set (List A))) := by
        rw [cf.factor_eq]
      _ = fpsReverseGen (FPS.char (cf.Q : Set (List A)) : FPS A ℤ) *
            fpsReverseGen ((FPS.char (cf.P : Set (List A)) : FPS A ℤ) * (FPS.alpha A - 1)) :=
        fpsReverseGen_mul _ _
      _ = fpsReverseGen (FPS.char (cf.Q : Set (List A)) : FPS A ℤ) *
            (fpsReverseGen (FPS.alpha A - 1) *
              fpsReverseGen (FPS.char (cf.P : Set (List A)) : FPS A ℤ)) := by
        rw [fpsReverseGen_mul]
      _ = fpsReverseGen (FPS.char (cf.Q : Set (List A)) : FPS A ℤ) *
            (FPS.alpha A - 1) * fpsReverseGen (FPS.char (cf.P : Set (List A)) : FPS A ℤ) := by
        rw [fpsReverseGen_sub, fpsReverseGen_alpha, fpsReverseGen_one, mul_assoc]
  deg_sum_le := by
    rw [← fpsReverseGen_char_finset cf.Q, ← fpsReverseGen_char_finset cf.P,
      nonADeg_fpsReverseGen, nonADeg_fpsReverseGen, add_comm]
    exact cf.deg_sum_le
  P₀ := cf.Q₀
  Q₀ := cf.P₀
  hP₀_iff := fun i => by
    rw [cf.hQ₀_iff, Finset.mem_image]
    constructor
    · intro hi
      exact ⟨List.replicate i a, hi, List.reverse_replicate⟩
    · rintro ⟨w, hw, hrev⟩
      have hw' : w = List.replicate i a := by
        have := congrArg List.reverse hrev
        simpa [List.reverse_replicate] using this
      rwa [← hw']
  hQ₀_iff := fun j => by
    rw [cf.hP₀_iff, Finset.mem_image]
    constructor
    · intro hj
      exact ⟨List.replicate j a, hj, List.reverse_replicate⟩
    · rintro ⟨w, hw, hrev⟩
      have hw' : w = List.replicate j a := by
        have := congrArg List.reverse hrev
        simpa [List.reverse_replicate] using this
      rwa [← hw']
  interval_fact := cf.interval_fact.comm

theorem CubicFactorization.nonADeg_reverse_P (cf : CubicFactorization A a C) :
    nonADeg a (FPS.char (cf.reverse.P : Set (List A)) : FPS A ℤ) =
      nonADeg a (FPS.char (cf.Q : Set (List A)) : FPS A ℤ) := by
  change nonADeg a (FPS.char ((cf.Q.image List.reverse : Finset (List A)) : Set (List A)) : FPS A ℤ) = _
  rw [← fpsReverseGen_char_finset, nonADeg_fpsReverseGen]

theorem CubicFactorization.nonADeg_reverse_Q (cf : CubicFactorization A a C) :
    nonADeg a (FPS.char (cf.reverse.Q : Set (List A)) : FPS A ℤ) =
      nonADeg a (FPS.char (cf.P : Set (List A)) : FPS A ℤ) := by
  change nonADeg a (FPS.char ((cf.P.image List.reverse : Finset (List A)) : Set (List A)) : FPS A ℤ) = _
  rw [← fpsReverseGen_char_finset, nonADeg_fpsReverseGen]

/-! ### Layer Decomposition (`C₀, C₁, C₂, C₃`) and `eq:gap` -/

theorem CubicFactorization.nonALayer_char_0 (cf : CubicFactorization A a C) :
    nonALayer a (FPS.char C : FPS A ℤ) 0 = FPS.single (List.replicate cf.order a) 1 := by
  ext w
  rw [nonALayer_coeff]
  by_cases hw : nonACount a w = 0
  · rw [ite_eq_left hw]
    obtain ⟨k, rfl⟩ := (nonACount_eq_zero_iff_exists_replicate a w).mp hw
    by_cases hk : k = cf.order
    · subst hk
      rw [FPS.char_coeff_mem cf.pure_mem, FPS.single_coeff_self]
    · have hnot : List.replicate k a ∉ C := fun hm => hk ((cf.pure_mem_iff k).mp hm)
      have hne : List.replicate k a ≠ List.replicate cf.order a := fun h => by
        have := congrArg List.length h
        simp at this
        exact hk this
      rw [FPS.char_coeff_not_mem hnot, FPS.single_coeff_of_ne hne]
  · rw [ite_eq_right hw]
    have hne : w ≠ List.replicate cf.order a := fun h => by rw [h] at hw; simp at hw
    rw [FPS.single_coeff_of_ne hne]

theorem CubicFactorization.nonALayer_char_1 (cf : CubicFactorization A a C) :
    let P_fps : FPS A ℤ := FPS.char (cf.P : Set (List A))
    let Q_fps : FPS A ℤ := FPS.char (cf.Q : Set (List A))
    nonALayer a (FPS.char C : FPS A ℤ) 1 =
      nonALayer a P_fps 0 * (FPS.alpha A - FPS.single [a] 1) * nonALayer a Q_fps 0 +
      nonALayer a P_fps 1 * (FPS.single [a] 1 - 1) * nonALayer a Q_fps 0 +
      nonALayer a P_fps 0 * (FPS.single [a] 1 - 1) * nonALayer a Q_fps 1 := by
  intro P_fps Q_fps
  have hl : nonALayer a (FPS.char C - 1 : FPS A ℤ) 1 = nonALayer a (FPS.char C : FPS A ℤ) 1 := by
    rw [nonALayer_sub, nonALayer_one_pos a (by decide), sub_zero]
  have hPA0 : nonALayer a (P_fps * (FPS.alpha A - 1)) 0 =
      nonALayer a P_fps 0 * (FPS.single [a] 1 - 1) := by
    rw [nonALayer_mul, Finset.sum_range_one, Nat.sub_zero, nonALayer_alpha_sub_one_zero]
  have hPA1 : nonALayer a (P_fps * (FPS.alpha A - 1)) 1 =
      nonALayer a P_fps 0 * (FPS.alpha A - FPS.single [a] 1) +
      nonALayer a P_fps 1 * (FPS.single [a] 1 - 1) := by
    rw [nonALayer_mul, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.sub_zero, Nat.sub_self, nonALayer_alpha_sub_one_zero, nonALayer_alpha_sub_one_one]
  rw [← hl, cf.factor_eq]
  change nonALayer a (P_fps * (FPS.alpha A - 1) * Q_fps) 1 = _
  rw [nonALayer_mul, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.sub_zero, Nat.sub_self, hPA0, hPA1, add_mul]
  abel

theorem CubicFactorization.nonALayer_char_2 (cf : CubicFactorization A a C) :
    let P_fps : FPS A ℤ := FPS.char (cf.P : Set (List A))
    let Q_fps : FPS A ℤ := FPS.char (cf.Q : Set (List A))
    nonALayer a (FPS.char C : FPS A ℤ) 2 =
      nonALayer a P_fps 1 * (FPS.alpha A - FPS.single [a] 1) * nonALayer a Q_fps 0 +
      nonALayer a P_fps 0 * (FPS.alpha A - FPS.single [a] 1) * nonALayer a Q_fps 1 +
      nonALayer a P_fps 1 * (FPS.single [a] 1 - 1) * nonALayer a Q_fps 1 +
      nonALayer a P_fps 2 * (FPS.single [a] 1 - 1) * nonALayer a Q_fps 0 +
      nonALayer a P_fps 0 * (FPS.single [a] 1 - 1) * nonALayer a Q_fps 2 := by
  intro P_fps Q_fps
  have hl : nonALayer a (FPS.char C - 1 : FPS A ℤ) 2 = nonALayer a (FPS.char C : FPS A ℤ) 2 := by
    rw [nonALayer_sub, nonALayer_one_pos a (by decide), sub_zero]
  have hPA0 : nonALayer a (P_fps * (FPS.alpha A - 1)) 0 =
      nonALayer a P_fps 0 * (FPS.single [a] 1 - 1) := by
    rw [nonALayer_mul, Finset.sum_range_one, Nat.sub_zero, nonALayer_alpha_sub_one_zero]
  have hPA1 : nonALayer a (P_fps * (FPS.alpha A - 1)) 1 =
      nonALayer a P_fps 0 * (FPS.alpha A - FPS.single [a] 1) +
      nonALayer a P_fps 1 * (FPS.single [a] 1 - 1) := by
    rw [nonALayer_mul, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.sub_zero, Nat.sub_self, nonALayer_alpha_sub_one_zero, nonALayer_alpha_sub_one_one]
  have hPA2 : nonALayer a (P_fps * (FPS.alpha A - 1)) 2 =
      nonALayer a P_fps 1 * (FPS.alpha A - FPS.single [a] 1) +
      nonALayer a P_fps 2 * (FPS.single [a] 1 - 1) := by
    rw [nonALayer_mul, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [show (2 : ℕ) - 0 = 2 by rfl, show (2 : ℕ) - 1 = 1 by rfl, Nat.sub_self,
      nonALayer_alpha_sub_one_zero, nonALayer_alpha_sub_one_one,
      nonALayer_alpha_sub_one_gt_one a (by decide : 1 < 2), mul_zero, zero_add]
  rw [← hl, cf.factor_eq]
  change nonALayer a (P_fps * (FPS.alpha A - 1) * Q_fps) 2 = _
  rw [nonALayer_mul, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [show (2 : ℕ) - 0 = 2 by rfl, show (2 : ℕ) - 1 = 1 by rfl, Nat.sub_self,
    hPA0, hPA1, hPA2, add_mul]
  abel

theorem CubicFactorization.nonALayer_char_3 (cf : CubicFactorization A a C) :
    let P_fps : FPS A ℤ := FPS.char (cf.P : Set (List A))
    let Q_fps : FPS A ℤ := FPS.char (cf.Q : Set (List A))
    nonALayer a (FPS.char C : FPS A ℤ) 3 =
      nonALayer a P_fps 1 * (FPS.alpha A - FPS.single [a] 1) * nonALayer a Q_fps 1 +
      nonALayer a P_fps 2 * (FPS.alpha A - FPS.single [a] 1) * nonALayer a Q_fps 0 +
      nonALayer a P_fps 0 * (FPS.alpha A - FPS.single [a] 1) * nonALayer a Q_fps 2 := by
  intro P_fps Q_fps
  have hdeg_sum_raw :
      nonADeg a (FPS.char (cf.P : Set (List A)) : FPS A ℤ) +
        nonADeg a (FPS.char (cf.Q : Set (List A)) : FPS A ℤ) ≤ 2 := cf.deg_sum_le
  have hdeg_sum : nonADeg a P_fps + nonADeg a Q_fps ≤ 2 := cf.deg_sum_le
  have hl : nonALayer a (FPS.char C - 1 : FPS A ℤ) 3 = nonALayer a (FPS.char C : FPS A ℤ) 3 := by
    rw [nonALayer_sub, nonALayer_one_pos a (by decide), sub_zero]
  have hP3 : nonALayer a P_fps 3 = 0 :=
    nonALayer_eq_zero_of_gt a cf.isPoly_P (by omega)
  have hQ3 : nonALayer a Q_fps 3 = 0 :=
    nonALayer_eq_zero_of_gt a cf.isPoly_Q (by omega)
  have hP2Q1 : nonALayer a P_fps 2 * (FPS.single [a] 1 - 1) * nonALayer a Q_fps 1 = 0 := by
    by_cases hQ1 : nonADeg a Q_fps < 1
    · rw [nonALayer_eq_zero_of_gt a cf.isPoly_Q hQ1, mul_zero]
    · have hP2 : nonADeg a P_fps < 2 := by omega
      rw [nonALayer_eq_zero_of_gt a cf.isPoly_P hP2, zero_mul, zero_mul]
  have hP1Q2 : nonALayer a P_fps 1 * (FPS.single [a] 1 - 1) * nonALayer a Q_fps 2 = 0 := by
    by_cases hP1 : nonADeg a P_fps < 1
    · rw [nonALayer_eq_zero_of_gt a cf.isPoly_P hP1, zero_mul, zero_mul]
    · have hQ2 : nonADeg a Q_fps < 2 := by omega
      rw [nonALayer_eq_zero_of_gt a cf.isPoly_Q hQ2, mul_zero]
  have hPA0 : nonALayer a (P_fps * (FPS.alpha A - 1)) 0 =
      nonALayer a P_fps 0 * (FPS.single [a] 1 - 1) := by
    rw [nonALayer_mul, Finset.sum_range_one, Nat.sub_zero, nonALayer_alpha_sub_one_zero]
  have hPA1 : nonALayer a (P_fps * (FPS.alpha A - 1)) 1 =
      nonALayer a P_fps 0 * (FPS.alpha A - FPS.single [a] 1) +
      nonALayer a P_fps 1 * (FPS.single [a] 1 - 1) := by
    rw [nonALayer_mul, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.sub_zero, Nat.sub_self, nonALayer_alpha_sub_one_zero, nonALayer_alpha_sub_one_one]
  have hPA2 : nonALayer a (P_fps * (FPS.alpha A - 1)) 2 =
      nonALayer a P_fps 1 * (FPS.alpha A - FPS.single [a] 1) +
      nonALayer a P_fps 2 * (FPS.single [a] 1 - 1) := by
    rw [nonALayer_mul, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [show (2 : ℕ) - 0 = 2 by rfl, show (2 : ℕ) - 1 = 1 by rfl, Nat.sub_self,
      nonALayer_alpha_sub_one_zero, nonALayer_alpha_sub_one_one,
      nonALayer_alpha_sub_one_gt_one a (by decide : 1 < 2), mul_zero, zero_add]
  have hPA3 : nonALayer a (P_fps * (FPS.alpha A - 1)) 3 =
      nonALayer a P_fps 2 * (FPS.alpha A - FPS.single [a] 1) := by
    rw [nonALayer_mul, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    simp only [show (3 : ℕ) - 0 = 3 by rfl, show (3 : ℕ) - 1 = 2 by rfl,
      show (3 : ℕ) - 2 = 1 by rfl, Nat.sub_self, hP3, zero_mul, add_zero, zero_add,
      nonALayer_alpha_sub_one_zero, nonALayer_alpha_sub_one_one,
      nonALayer_alpha_sub_one_gt_one a (by decide : 1 < 2),
      nonALayer_alpha_sub_one_gt_one a (by decide : 1 < 3), mul_zero]
  rw [← hl, cf.factor_eq]
  change nonALayer a (P_fps * (FPS.alpha A - 1) * Q_fps) 3 = _
  rw [nonALayer_mul, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  simp only [show (3 : ℕ) - 0 = 3 by rfl, show (3 : ℕ) - 1 = 2 by rfl,
    show (3 : ℕ) - 2 = 1 by rfl, Nat.sub_self, hQ3, mul_zero, zero_add,
    hPA0, hPA1, hPA2, hPA3, add_mul]
  rw [hP2Q1, hP1Q2]
  abel

theorem CubicFactorization.nonALayer_char_gt_three (cf : CubicFactorization A a C) {r : ℕ}
    (hr : 3 < r) : nonALayer a (FPS.char C : FPS A ℤ) r = 0 := by
  ext w
  rw [nonALayer_coeff, zero_coeff]
  split_ifs with h
  · by_cases hwC : w ∈ C
    · have hle := cf.nonACount_le_three hwC
      omega
    · exact FPS.char_coeff_not_mem hwC
  · rfl

/-- Left row polynomial `L_{β, i}(z) = ∑_k P[a^i β a^k] z^k`. -/
noncomputable def CubicFactorization.leftRowPoly (cf : CubicFactorization A a C) (β : A) (i : ℕ) :
    Polynomial ℤ :=
  ∑ k ∈ Finset.range (FPS.deg (FPS.char (cf.P : Set (List A)) : FPS A ℤ) + 1),
    if List.replicate i a ++ [β] ++ List.replicate k a ∈ cf.P then Polynomial.X ^ k else 0

/-- Right column polynomial `M_{γ, j}(z) = ∑_k Q[a^k γ a^j] z^k`. -/
noncomputable def CubicFactorization.rightColPoly (cf : CubicFactorization A a C) (γ : A) (j : ℕ) :
    Polynomial ℤ :=
  ∑ k ∈ Finset.range (FPS.deg (FPS.char (cf.Q : Set (List A)) : FPS A ℤ) + 1),
    if List.replicate k a ++ [γ] ++ List.replicate j a ∈ cf.Q then Polynomial.X ^ k else 0

/-- Output gap polynomial `Out_{β, γ, i, j}(z) = ∑_k C[a^i β a^k γ a^j] z^k`. -/
noncomputable def CubicFactorization.gapRowPoly (_cf : CubicFactorization A a C) (β γ : A)
    (i j : ℕ) : Polynomial ℤ :=
  open Classical in
  ∑ k ∈ Finset.range (FPS.deg (FPS.char C : FPS A ℤ) + 1),
    if List.replicate i a ++ [β] ++ List.replicate k a ++ [γ] ++ List.replicate j a ∈ C
    then Polynomial.X ^ k else 0

theorem CubicFactorization.leftRowPoly_coeff (cf : CubicFactorization A a C) (β : A) (i k : ℕ) :
    (cf.leftRowPoly β i).coeff k =
      if List.replicate i a ++ [β] ++ List.replicate k a ∈ cf.P then 1 else 0 := by
  rw [CubicFactorization.leftRowPoly, Polynomial.finsetSum_coeff]
  by_cases hk : k < FPS.deg (FPS.char (cf.P : Set (List A)) : FPS A ℤ) + 1
  · rw [Finset.sum_eq_single k]
    · split_ifs <;> simp
    · intro m _ hmk
      split_ifs <;> simp [Ne.symm hmk]
    · intro hnot
      rw [Finset.mem_range] at hnot
      omega
  · have hnot_mem : List.replicate i a ++ [β] ++ List.replicate k a ∉ cf.P := by
      intro hmem
      have hne : (FPS.char (cf.P : Set (List A)) : FPS A ℤ).coeff
          (List.replicate i a ++ [β] ++ List.replicate k a) ≠ 0 := by
        rw [FPS.char_coeff_mem (Finset.mem_coe.mpr hmem)]
        exact one_ne_zero
      have hdeg : FPS.deg (FPS.char (cf.P : Set (List A)) : FPS A ℤ) <
          (List.replicate i a ++ [β] ++ List.replicate k a).length := by
        simp; omega
      exact hne (FPS.coeff_eq_zero_of_deg_lt cf.isPoly_P hdeg)
    rw [ite_eq_right hnot_mem, Finset.sum_eq_zero]
    intro m hm
    rw [Finset.mem_range] at hm
    split_ifs <;> simp [show k ≠ m by omega]

theorem CubicFactorization.rightColPoly_coeff (cf : CubicFactorization A a C) (γ : A) (j k : ℕ) :
    (cf.rightColPoly γ j).coeff k =
      if List.replicate k a ++ [γ] ++ List.replicate j a ∈ cf.Q then 1 else 0 := by
  rw [CubicFactorization.rightColPoly, Polynomial.finsetSum_coeff]
  by_cases hk : k < FPS.deg (FPS.char (cf.Q : Set (List A)) : FPS A ℤ) + 1
  · rw [Finset.sum_eq_single k]
    · split_ifs <;> simp
    · intro m _ hmk
      split_ifs <;> simp [Ne.symm hmk]
    · intro hnot
      rw [Finset.mem_range] at hnot
      omega
  · have hnot_mem : List.replicate k a ++ [γ] ++ List.replicate j a ∉ cf.Q := by
      intro hmem
      have hne : (FPS.char (cf.Q : Set (List A)) : FPS A ℤ).coeff
          (List.replicate k a ++ [γ] ++ List.replicate j a) ≠ 0 := by
        rw [FPS.char_coeff_mem (Finset.mem_coe.mpr hmem)]
        exact one_ne_zero
      have hdeg : FPS.deg (FPS.char (cf.Q : Set (List A)) : FPS A ℤ) <
          (List.replicate k a ++ [γ] ++ List.replicate j a).length := by
        simp; omega
      exact hne (FPS.coeff_eq_zero_of_deg_lt cf.isPoly_Q hdeg)
    rw [ite_eq_right hnot_mem, Finset.sum_eq_zero]
    intro m hm
    rw [Finset.mem_range] at hm
    split_ifs <;> simp [show k ≠ m by omega]

theorem CubicFactorization.gapRowPoly_coeff (cf : CubicFactorization A a C) (β γ : A) (i j k : ℕ) :
    (cf.gapRowPoly β γ i j).coeff k =
      open Classical in
      if List.replicate i a ++ [β] ++ List.replicate k a ++ [γ] ++ List.replicate j a ∈ C
      then 1 else 0 := by
  classical
  rw [CubicFactorization.gapRowPoly, Polynomial.finsetSum_coeff]
  by_cases hk : k < FPS.deg (FPS.char C : FPS A ℤ) + 1
  · rw [Finset.sum_eq_single k]
    · split_ifs <;> simp
    · intro m _ hmk
      split_ifs <;> simp [Ne.symm hmk]
    · intro hnot
      rw [Finset.mem_range] at hnot
      omega
  · have hnot_mem : List.replicate i a ++ [β] ++ List.replicate k a ++ [γ] ++ List.replicate j a ∉ C := by
      intro hmem
      have hne : (FPS.char C : FPS A ℤ).coeff
          (List.replicate i a ++ [β] ++ List.replicate k a ++ [γ] ++ List.replicate j a) ≠ 0 := by
        rw [FPS.char_coeff_mem hmem]
        exact one_ne_zero
      have hdeg : FPS.deg (FPS.char C : FPS A ℤ) <
          (List.replicate i a ++ [β] ++ List.replicate k a ++ [γ] ++ List.replicate j a).length := by
        simp; omega
      exact hne (FPS.coeff_eq_zero_of_deg_lt (FPS.isPoly_char_of_finite cf.finite) hdeg)
    rw [ite_eq_right hnot_mem, Finset.sum_eq_zero]
    intro m hm
    rw [Finset.mem_range] at hm
    split_ifs <;> simp [show k ≠ m by omega]

omit [Fintype A] in
private theorem nonALayer1_mul_B_mul_nonALayer0_gap {P_fps Q_fps : FPS A ℤ}
    {β γ : A} (hβ : β ≠ a) (hγ : γ ≠ a) (i k j : ℕ) :
    (nonALayer a P_fps 1 * (FPS.alpha A - FPS.single [a] 1) * nonALayer a Q_fps 0).coeff
        (List.replicate i a ++ [β] ++ List.replicate k a ++ [γ] ++ List.replicate j a) =
      P_fps.coeff (List.replicate i a ++ [β] ++ List.replicate k a) *
        Q_fps.coeff (List.replicate j a) := by
  let w := List.replicate i a ++ [β] ++ List.replicate k a ++ [γ] ++ List.replicate j a
  have hP_top : (nonALayer a P_fps 1 * FPS.single [γ] 1 * nonALayer a Q_fps 0).coeff w =
      P_fps.coeff (List.replicate i a ++ [β] ++ List.replicate k a) * Q_fps.coeff (List.replicate j a) := by
    have hw : w = (List.replicate i a ++ [β] ++ List.replicate k a) ++ [γ] ++ List.replicate j a := rfl
    rw [hw]
    exact nonALayer_top_single_marker_mul_coeff a P_fps Q_fps 1 0 hγ (by simp [hβ])
      (nonACount_replicate_self a j)
  rw [← hP_top]
  have hsplit : (nonALayer a P_fps 1 * (FPS.alpha A - FPS.single [a] 1) * nonALayer a Q_fps 0).coeff w =
      (nonALayer a P_fps 1 * FPS.single [γ] 1 * nonALayer a Q_fps 0).coeff w +
      (nonALayer a P_fps 1 * ((FPS.alpha A - FPS.single [a] 1) - FPS.single [γ] 1) *
        nonALayer a Q_fps 0).coeff w := by
    rw [← add_coeff, ← add_mul, ← mul_add, add_sub_cancel]
  rw [hsplit]
  suffices hzero : (nonALayer a P_fps 1 * ((FPS.alpha A - FPS.single [a] 1) - FPS.single [γ] 1) *
      nonALayer a Q_fps 0).coeff w = 0 by
    rw [hzero, add_zero]
  rw [mul_coeff]
  refine Finset.sum_eq_zero fun p _ => ?_
  by_cases hQ : (nonALayer a Q_fps 0).coeff (w.drop p) = 0
  · rw [hQ, mul_zero]
  · have hQ_b : nonACount a (w.drop p) = 0 := by
      by_contra hne; apply hQ; rw [nonALayer_coeff, ite_eq_right hne]
    refine mul_eq_zero_of_left ?_ _
    rw [mul_coeff]
    refine Finset.sum_eq_zero fun q _ => ?_
    by_cases hP : (nonALayer a P_fps 1).coeff ((w.take p).take q) = 0
    · rw [hP, zero_mul]
    · have hP_b : nonACount a ((w.take p).take q) = 1 := by
        by_contra hne; apply hP; rw [nonALayer_coeff, ite_eq_right hne]
      have hw_b : nonACount a w = 2 := by simp [w, hβ, hγ]
      have hdrop_b : nonACount a ((w.take p).drop q) = 1 := by
        have h1 : nonACount a (w.take p) + nonACount a (w.drop p) = nonACount a w := by
          rw [← nonACount_append, List.take_append_drop]
        have h2 : nonACount a ((w.take p).take q) + nonACount a ((w.take p).drop q) =
            nonACount a (w.take p) := by
          rw [← nonACount_append, List.take_append_drop]
        omega
      refine mul_eq_zero_of_right _ ?_
      have hlen_mid : ((w.take p).drop q).length = 1 ∨ ((w.take p).drop q).length ≠ 1 :=
        em _
      rcases hlen_mid with hlen1 | hlen_ne1
      · obtain ⟨c, hc⟩ := List.length_eq_one_iff.mp hlen1
        by_cases hcγ : c = γ
        · subst hcγ; rw [hc]; simp [hγ]
        · by_cases hca : c = a
          · subst hca; rw [hc] at hdrop_b; simp at hdrop_b
          · exfalso
            have hw_eq : w = (w.take p).take q ++ [c] ++ w.drop p := by
              rw [← hc, List.take_append_drop, List.take_append_drop]
            have hu := exists_unique_split_nonACount a (d := 1) (e := 0) hw_b
            have hp1 := hu.unique
              (y₁ := ((w.take p).take q, c, w.drop p))
              (y₂ := (List.replicate i a ++ [β] ++ List.replicate k a, γ, List.replicate j a))
              ⟨hw_eq, hca, hP_b, hQ_b⟩
              ⟨rfl, hγ, by simp [hβ], nonACount_replicate_self a j⟩
            exact hcγ (congrArg (fun x => x.2.1) hp1)
      · rw [sub_coeff, sub_coeff, FPS.alpha_coeff, ite_eq_right hlen_ne1]
        have hne_a : (w.take p).drop q ≠ [a] := fun h => hlen_ne1 (by rw [h]; simp)
        have hne_γ : (w.take p).drop q ≠ [γ] := fun h => hlen_ne1 (by rw [h]; simp)
        rw [FPS.single_coeff_of_ne hne_a, FPS.single_coeff_of_ne hne_γ]
        norm_num

omit [Fintype A] in
private theorem nonALayer0_mul_B_mul_nonALayer1_gap {P_fps Q_fps : FPS A ℤ}
    {β γ : A} (hβ : β ≠ a) (hγ : γ ≠ a) (i k j : ℕ) :
    (nonALayer a P_fps 0 * (FPS.alpha A - FPS.single [a] 1) * nonALayer a Q_fps 1).coeff
        (List.replicate i a ++ [β] ++ List.replicate k a ++ [γ] ++ List.replicate j a) =
      P_fps.coeff (List.replicate i a) *
        Q_fps.coeff (List.replicate k a ++ [γ] ++ List.replicate j a) := by
  let w := List.replicate i a ++ [β] ++ List.replicate k a ++ [γ] ++ List.replicate j a
  have hQ_top : (nonALayer a P_fps 0 * FPS.single [β] 1 * nonALayer a Q_fps 1).coeff w =
      P_fps.coeff (List.replicate i a) * Q_fps.coeff (List.replicate k a ++ [γ] ++ List.replicate j a) := by
    have hw : w = List.replicate i a ++ [β] ++ (List.replicate k a ++ [γ] ++ List.replicate j a) := by
      dsimp [w]; simp [List.append_assoc]
    rw [hw]
    exact nonALayer_top_single_marker_mul_coeff a P_fps Q_fps 0 1 hβ (nonACount_replicate_self a i)
      (by simp [hγ])
  rw [← hQ_top]
  have hsplit : (nonALayer a P_fps 0 * (FPS.alpha A - FPS.single [a] 1) * nonALayer a Q_fps 1).coeff w =
      (nonALayer a P_fps 0 * FPS.single [β] 1 * nonALayer a Q_fps 1).coeff w +
      (nonALayer a P_fps 0 * ((FPS.alpha A - FPS.single [a] 1) - FPS.single [β] 1) *
        nonALayer a Q_fps 1).coeff w := by
    rw [← add_coeff, ← add_mul, ← mul_add, add_sub_cancel]
  rw [hsplit]
  suffices hzero : (nonALayer a P_fps 0 * ((FPS.alpha A - FPS.single [a] 1) - FPS.single [β] 1) *
      nonALayer a Q_fps 1).coeff w = 0 by
    rw [hzero, add_zero]
  rw [mul_coeff]
  refine Finset.sum_eq_zero fun p _ => ?_
  by_cases hQ : (nonALayer a Q_fps 1).coeff (w.drop p) = 0
  · rw [hQ, mul_zero]
  · have hQ_b : nonACount a (w.drop p) = 1 := by
      by_contra hne; apply hQ; rw [nonALayer_coeff, ite_eq_right hne]
    refine mul_eq_zero_of_left ?_ _
    rw [mul_coeff]
    refine Finset.sum_eq_zero fun q _ => ?_
    by_cases hP : (nonALayer a P_fps 0).coeff ((w.take p).take q) = 0
    · rw [hP, zero_mul]
    · have hP_b : nonACount a ((w.take p).take q) = 0 := by
        by_contra hne; apply hP; rw [nonALayer_coeff, ite_eq_right hne]
      have hw_b : nonACount a w = 2 := by simp [w, hβ, hγ]
      have hdrop_b : nonACount a ((w.take p).drop q) = 1 := by
        have h1 : nonACount a (w.take p) + nonACount a (w.drop p) = nonACount a w := by
          rw [← nonACount_append, List.take_append_drop]
        have h2 : nonACount a ((w.take p).take q) + nonACount a ((w.take p).drop q) =
            nonACount a (w.take p) := by
          rw [← nonACount_append, List.take_append_drop]
        omega
      refine mul_eq_zero_of_right _ ?_
      have hlen_mid : ((w.take p).drop q).length = 1 ∨ ((w.take p).drop q).length ≠ 1 :=
        em _
      rcases hlen_mid with hlen1 | hlen_ne1
      · obtain ⟨c, hc⟩ := List.length_eq_one_iff.mp hlen1
        by_cases hcβ : c = β
        · subst hcβ; rw [hc]; simp [hβ]
        · by_cases hca : c = a
          · subst hca; rw [hc] at hdrop_b; simp at hdrop_b
          · exfalso
            have hw_eq : w = (w.take p).take q ++ [c] ++ w.drop p := by
              rw [← hc, List.take_append_drop, List.take_append_drop]
            have hu := exists_unique_split_nonACount a (d := 0) (e := 1) hw_b
            have hp1 := hu.unique
              (y₁ := ((w.take p).take q, c, w.drop p))
              (y₂ := (List.replicate i a, β, List.replicate k a ++ [γ] ++ List.replicate j a))
              ⟨hw_eq, hca, hP_b, hQ_b⟩
              ⟨by dsimp [w]; simp [List.append_assoc], hβ, nonACount_replicate_self a i, by simp [hγ]⟩
            exact hcβ (congrArg (fun x => x.2.1) hp1)
      · rw [sub_coeff, sub_coeff, FPS.alpha_coeff, ite_eq_right hlen_ne1]
        have hne_a : (w.take p).drop q ≠ [a] := fun h => hlen_ne1 (by rw [h]; simp)
        have hne_β : (w.take p).drop q ≠ [β] := fun h => hlen_ne1 (by rw [h]; simp)
        rw [FPS.single_coeff_of_ne hne_a, FPS.single_coeff_of_ne hne_β]
        norm_num

omit [Fintype A] in
private theorem nonALayer1_mul_nonALayer1_gap {P_fps Q_fps : FPS A ℤ}
    {β γ : A} (hβ : β ≠ a) (hγ : γ ≠ a) (i k j : ℕ) :
    (nonALayer a P_fps 1 * nonALayer a Q_fps 1).coeff
        (List.replicate i a ++ [β] ++ List.replicate k a ++ [γ] ++ List.replicate j a) =
      ∑ k' ∈ Finset.range (k + 1),
        P_fps.coeff (List.replicate i a ++ [β] ++ List.replicate k' a) *
          Q_fps.coeff (List.replicate (k - k') a ++ [γ] ++ List.replicate j a) := by
  let w := List.replicate i a ++ [β] ++ List.replicate k a ++ [γ] ++ List.replicate j a
  have hlen : w.length = i + 1 + k + 1 + j := by dsimp [w]; simp; omega
  rw [mul_coeff, Fin.sum_univ_eq_sum_range
    (fun p => (nonALayer a P_fps 1).coeff (w.take p) * (nonALayer a Q_fps 1).coeff (w.drop p)), hlen]
  let S : Finset ℕ := (Finset.range (k + 1)).image (fun k' => i + 1 + k')
  have hsub : S ⊆ Finset.range (i + 1 + k + 1 + j + 1) := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨k', hk', rfl⟩
    rw [Finset.mem_range] at hk' ⊢
    omega
  rw [← Finset.sum_subset hsub (fun p hp hnot => by
    rw [Finset.mem_range] at hp
    by_cases hle : p ≤ i
    · have htake : w.take p = List.replicate p a := by
        dsimp [w]
        rw [List.append_assoc, List.append_assoc, List.append_assoc,
          List.take_append_of_le_length (by simp; omega),
          List.take_replicate, Nat.min_eq_left hle]
      have hb0 : nonACount a (w.take p) = 0 := by rw [htake, nonACount_replicate_self]
      rw [nonALayer_coeff, ite_eq_right (by omega), zero_mul]
    · have hgt : i + 1 + k < p := by
        by_contra hle2
        apply hnot
        refine Finset.mem_image.mpr ⟨p - (i + 1), ?_, by omega⟩
        rw [Finset.mem_range]; omega
      have hdrop : w.drop p = List.replicate (i + 1 + k + 1 + j - p) a := by
        dsimp [w]
        have h1 : (List.replicate i a ++ [β] ++ List.replicate k a ++ [γ]).length =
            i + 1 + k + 1 := by simp; omega
        rw [List.drop_append, List.drop_of_length_le (by rw [h1]; omega), List.nil_append,
          h1, List.drop_replicate]
        congr 1; omega
      have hbd : nonACount a (w.drop p) = 0 := by rw [hdrop, nonACount_replicate_self]
      rw [nonALayer_coeff a Q_fps 1 (w.drop p), ite_eq_right (by omega), mul_zero])]
  rw [Finset.sum_image (fun k₁ _ k₂ _ h => by omega)]
  refine Finset.sum_congr rfl fun k' hk' => ?_
  rw [Finset.mem_range] at hk'
  have hkk : k' ≤ k := by omega
  have htake : w.take (i + 1 + k') = List.replicate i a ++ [β] ++ List.replicate k' a := by
    dsimp [w]
    have h1 : (List.replicate i a ++ [β]).length = i + 1 := by simp
    have h2 : (List.replicate i a ++ [β] ++ List.replicate k a).length = i + 1 + k := by simp; omega
    rw [List.append_assoc (List.replicate i a ++ [β] ++ List.replicate k a) [γ] _,
      List.take_append_of_le_length (by rw [h2]; omega),
      List.take_append, List.take_of_length_le (by rw [h1]; omega), h1,
      Nat.add_sub_cancel_left, List.take_replicate, Nat.min_eq_left hkk]
  have hdrop : w.drop (i + 1 + k') =
      List.replicate (k - k') a ++ [γ] ++ List.replicate j a := by
    dsimp [w]
    have h1 : (List.replicate i a ++ [β]).length = i + 1 := by simp
    rw [List.append_assoc (List.replicate i a ++ [β] ++ List.replicate k a) [γ] _,
      List.append_assoc (List.replicate i a ++ [β]) (List.replicate k a) _,
      List.drop_append, List.drop_of_length_le (by rw [h1]; omega), List.nil_append,
      h1, Nat.add_sub_cancel_left, List.drop_append_of_le_length (by simp; omega),
      List.drop_replicate, List.append_assoc]
  have hbt : nonACount a (w.take (i + 1 + k')) = 1 := by rw [htake]; simp [hβ]
  have hbd : nonACount a (w.drop (i + 1 + k')) = 1 := by rw [hdrop]; simp [hγ]
  rw [nonALayer_coeff, ite_eq_left hbt, nonALayer_coeff, ite_eq_left hbd, htake, hdrop]

omit [Fintype A] in
private theorem nonALayer1_mul_single_a_nonALayer1_gap {P_fps Q_fps : FPS A ℤ}
    {β γ : A} (hβ : β ≠ a) (hγ : γ ≠ a) (i k j : ℕ) :
    (nonALayer a P_fps 1 * (FPS.single [a] 1 * nonALayer a Q_fps 1)).coeff
        (List.replicate i a ++ [β] ++ List.replicate k a ++ [γ] ++ List.replicate j a) =
      ∑ k' ∈ Finset.range k,
        P_fps.coeff (List.replicate i a ++ [β] ++ List.replicate k' a) *
          Q_fps.coeff (List.replicate (k - 1 - k') a ++ [γ] ++ List.replicate j a) := by
  have hlay : nonALayer a (FPS.single [a] (1 : ℤ) * nonALayer a Q_fps 1) 1 =
      FPS.single [a] 1 * nonALayer a Q_fps 1 := by
    ext w
    rw [nonALayer_coeff]
    split_ifs with hw
    · rfl
    · have hmul_lay : nonALayer a (FPS.single [a] (1 : ℤ) * nonALayer a Q_fps 1) (nonACount a w) = 0 := by
        rw [nonALayer_mul, Finset.sum_eq_zero]
        intro p hp
        rw [Finset.mem_range] at hp
        by_cases hp0 : p = 0
        · subst hp0
          have hQ0 : nonALayer a (nonALayer a Q_fps 1) (nonACount a w) = 0 := by
            ext u; rw [nonALayer_coeff, nonALayer_coeff]
            split_ifs with h1 h2
            · exfalso; exact hw (h1.symm.trans h2)
            · rfl
            · rfl
          rw [Nat.sub_zero, hQ0, mul_zero]
        · have hS0 : nonALayer a (FPS.single [a] (1 : ℤ)) p = 0 := by
            ext u; rw [nonALayer_coeff]
            by_cases hu : u = [a]
            · subst hu; simp [show (0 : ℕ) ≠ p by omega]
            · simp [hu]
          rw [hS0, zero_mul]
      have hc := congrArg (fun H : FPS A ℤ => H.coeff w) hmul_lay
      simp only [nonALayer_coeff, ↓reduceIte, zero_coeff] at hc
      exact hc.symm
  rw [← hlay, nonALayer1_mul_nonALayer1_gap hβ hγ i k j, Finset.sum_range_succ]
  have hlast : P_fps.coeff (List.replicate i a ++ [β] ++ List.replicate k a) *
      (FPS.single [a] 1 * nonALayer a Q_fps 1).coeff
        (List.replicate (k - k) a ++ [γ] ++ List.replicate j a) = 0 := by
    rw [Nat.sub_self, List.replicate_zero, List.nil_append, List.singleton_append,
      FPS.single_singleton_mul_cons]
    simp [hγ.symm]
  rw [hlast, add_zero]
  refine Finset.sum_congr rfl fun k' hk' => ?_
  rw [Finset.mem_range] at hk'
  have hsub : k - k' = (k - 1 - k') + 1 := by omega
  rw [hsub, List.replicate_succ, List.cons_append, List.cons_append, FPS.single_singleton_mul_cons]
  simp [nonALayer_coeff, hγ]

/-- Equation `(eq:gap)` in the balanced case (`nonADeg P ≤ 1`, `nonADeg Q ≤ 1`):
`Out_{β,γ,i,j}(z) = I[i] M_{γ,j}(z) + J[j] L_{β,i}(z) + (z - 1) L_{β,i}(z) M_{γ,j}(z)`. -/
theorem CubicFactorization.eq_gap_balanced (cf : CubicFactorization A a C)
    (hd : nonADeg a (FPS.char (cf.P : Set (List A))) ≤ 1)
    (he : nonADeg a (FPS.char (cf.Q : Set (List A))) ≤ 1)
    {β γ : A} (hβ : β ≠ a) (hγ : γ ≠ a) (i j : ℕ) :
    cf.gapRowPoly β γ i j =
      (if i ∈ cf.P₀ then cf.rightColPoly γ j else 0) +
      (if j ∈ cf.Q₀ then cf.leftRowPoly β i else 0) +
      (Polynomial.X - 1) * cf.leftRowPoly β i * cf.rightColPoly γ j := by
  classical
  ext k
  rw [cf.gapRowPoly_coeff, Polynomial.coeff_add, Polynomial.coeff_add]
  let P_fps : FPS A ℤ := FPS.char (cf.P : Set (List A))
  let Q_fps : FPS A ℤ := FPS.char (cf.Q : Set (List A))
  let w := List.replicate i a ++ [β] ++ List.replicate k a ++ [γ] ++ List.replicate j a
  have hbw : nonACount a w = 2 := by simp [w, hβ, hγ]
  have hCw : (if w ∈ C then (1 : ℤ) else 0) = (nonALayer a (FPS.char C : FPS A ℤ) 2).coeff w := by
    rw [nonALayer_coeff, ite_eq_left hbw, FPS.char_coeff]
  have hP2 : nonALayer a P_fps 2 = 0 := nonALayer_eq_zero_of_gt a cf.isPoly_P (by omega)
  have hQ2 : nonALayer a Q_fps 2 = 0 := nonALayer_eq_zero_of_gt a cf.isPoly_Q (by omega)
  have hlay2 := cf.nonALayer_char_2
  change nonALayer a (FPS.char C : FPS A ℤ) 2 =
    nonALayer a P_fps 1 * (FPS.alpha A - FPS.single [a] 1) * nonALayer a Q_fps 0 +
    nonALayer a P_fps 0 * (FPS.alpha A - FPS.single [a] 1) * nonALayer a Q_fps 1 +
    nonALayer a P_fps 1 * (FPS.single [a] 1 - 1) * nonALayer a Q_fps 1 +
    nonALayer a P_fps 2 * (FPS.single [a] 1 - 1) * nonALayer a Q_fps 0 +
    nonALayer a P_fps 0 * (FPS.single [a] 1 - 1) * nonALayer a Q_fps 2 at hlay2
  rw [hP2, hQ2, zero_mul, zero_mul, mul_zero, add_zero, add_zero] at hlay2
  rw [hCw, hlay2, add_coeff, add_coeff]
  have h1 : (nonALayer a P_fps 1 * (FPS.alpha A - FPS.single [a] 1) * nonALayer a Q_fps 0).coeff w =
      (if j ∈ cf.Q₀ then (cf.leftRowPoly β i).coeff k else 0) := by
    rw [nonALayer1_mul_B_mul_nonALayer0_gap hβ hγ i k j, cf.leftRowPoly_coeff]
    dsimp [P_fps, Q_fps]
    rw [FPS.char_coeff, FPS.char_coeff]
    simp only [Finset.mem_coe]
    have hj_iff : List.replicate j a ∈ cf.Q ↔ j ∈ cf.Q₀ := (cf.hQ₀_iff j).symm
    by_cases hj : j ∈ cf.Q₀
    · rw [ite_eq_left hj, ite_eq_left (hj_iff.mpr hj), mul_one]
    · rw [ite_eq_right hj, ite_eq_right (fun hm => hj (hj_iff.mp hm)), mul_zero]
  have h2 : (nonALayer a P_fps 0 * (FPS.alpha A - FPS.single [a] 1) * nonALayer a Q_fps 1).coeff w =
      (if i ∈ cf.P₀ then (cf.rightColPoly γ j).coeff k else 0) := by
    rw [nonALayer0_mul_B_mul_nonALayer1_gap hβ hγ i k j, cf.rightColPoly_coeff]
    dsimp [P_fps, Q_fps]
    rw [FPS.char_coeff, FPS.char_coeff]
    simp only [Finset.mem_coe]
    have hi_iff : List.replicate i a ∈ cf.P ↔ i ∈ cf.P₀ := (cf.hP₀_iff i).symm
    by_cases hi : i ∈ cf.P₀
    · rw [ite_eq_left hi, ite_eq_left (hi_iff.mpr hi), one_mul]
    · rw [ite_eq_right hi, ite_eq_right (fun hm => hi (hi_iff.mp hm)), zero_mul]
  have h3 : (nonALayer a P_fps 1 * (FPS.single [a] 1 - 1) * nonALayer a Q_fps 1).coeff w =
      ((Polynomial.X - 1) * cf.leftRowPoly β i * cf.rightColPoly γ j).coeff k := by
    have hsplit : nonALayer a P_fps 1 * (FPS.single [a] 1 - 1) * nonALayer a Q_fps 1 =
        nonALayer a P_fps 1 * (FPS.single [a] 1 * nonALayer a Q_fps 1) -
        nonALayer a P_fps 1 * nonALayer a Q_fps 1 := by
      rw [mul_sub, mul_one, sub_mul, mul_assoc]
    rw [hsplit, sub_coeff, nonALayer1_mul_single_a_nonALayer1_gap hβ hγ i k j,
      nonALayer1_mul_nonALayer1_gap hβ hγ i k j]
    have hmul_comm : (Polynomial.X - 1) * cf.leftRowPoly β i * cf.rightColPoly γ j =
        cf.leftRowPoly β i * ((Polynomial.X - 1) * cf.rightColPoly γ j) := by ring
    rw [hmul_comm, poly_coeff_mul_range]
    have hQ_eq : ∀ m, (if List.replicate m a ++ [γ] ++ List.replicate j a ∈ cf.Q then (1 : ℤ) else 0) =
        Q_fps.coeff (List.replicate m a ++ [γ] ++ List.replicate j a) := fun m => by
      dsimp [Q_fps]; rw [FPS.char_coeff]; simp
    have hterm : ∀ k' ∈ Finset.range (k + 1),
        (cf.leftRowPoly β i).coeff k' * ((Polynomial.X - 1) * cf.rightColPoly γ j).coeff (k - k') =
        (if k' < k then
          P_fps.coeff (List.replicate i a ++ [β] ++ List.replicate k' a) *
            Q_fps.coeff (List.replicate (k - 1 - k') a ++ [γ] ++ List.replicate j a)
        else 0) -
        P_fps.coeff (List.replicate i a ++ [β] ++ List.replicate k' a) *
          Q_fps.coeff (List.replicate (k - k') a ++ [γ] ++ List.replicate j a) := by
      intro k' hk'
      rw [Finset.mem_range] at hk'
      rw [cf.leftRowPoly_coeff, sub_mul, Polynomial.coeff_sub, one_mul]
      have hP_eq : (if List.replicate i a ++ [β] ++ List.replicate k' a ∈ cf.P then (1 : ℤ) else 0) =
          P_fps.coeff (List.replicate i a ++ [β] ++ List.replicate k' a) := by
        dsimp [P_fps]; rw [FPS.char_coeff]; simp
      rw [hP_eq]
      by_cases hk'k : k' < k
      · rw [ite_eq_left hk'k]
        have hsub : k - k' = (k - 1 - k') + 1 := by omega
        rw [hsub, Polynomial.coeff_X_mul, cf.rightColPoly_coeff, cf.rightColPoly_coeff,
          hQ_eq, hQ_eq, ← hsub]
        ring
      · have hkk' : k - k' = 0 := by omega
        rw [ite_eq_right hk'k, hkk', Polynomial.coeff_X_mul_zero, cf.rightColPoly_coeff, hQ_eq]
        ring
    have hsum_ite : (∑ k' ∈ Finset.range (k + 1),
        if k' < k then
          P_fps.coeff (List.replicate i a ++ [β] ++ List.replicate k' a) *
            Q_fps.coeff (List.replicate (k - 1 - k') a ++ [γ] ++ List.replicate j a)
        else 0) =
        ∑ k' ∈ Finset.range k,
          P_fps.coeff (List.replicate i a ++ [β] ++ List.replicate k' a) *
            Q_fps.coeff (List.replicate (k - 1 - k') a ++ [γ] ++ List.replicate j a) := by
      rw [Finset.sum_range_succ, ite_eq_right (lt_irrefl k), add_zero]
      exact Finset.sum_congr rfl fun k' hk' => ite_eq_left (Finset.mem_range.mp hk')
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, hsum_ite]
  have h1' : (if i ∈ cf.P₀ then cf.rightColPoly γ j else 0).coeff k =
      if i ∈ cf.P₀ then (cf.rightColPoly γ j).coeff k else 0 := by
    split_ifs <;> simp
  have h2' : (if j ∈ cf.Q₀ then cf.leftRowPoly β i else 0).coeff k =
      if j ∈ cf.Q₀ then (cf.leftRowPoly β i).coeff k else 0 := by
    split_ifs <;> simp
  rw [h1, h2, h3, h1', h2']
  ring

/-- Bundled layer-0..3 and `(eq:gap)` summary for a `CubicFactorization`. -/
theorem eq_gap_layers (cf : CubicFactorization A a C) :
    (nonALayer a (FPS.char C : FPS A ℤ) 0 = FPS.single (List.replicate cf.order a) 1) ∧
    (∀ r, 3 < r → nonALayer a (FPS.char C : FPS A ℤ) r = 0) ∧
    (nonADeg a (FPS.char (cf.P : Set (List A))) ≤ 1 →
      nonADeg a (FPS.char (cf.Q : Set (List A))) ≤ 1 →
      ∀ {β γ : A}, β ≠ a → γ ≠ a → ∀ i j : ℕ,
        cf.gapRowPoly β γ i j =
          (if i ∈ cf.P₀ then cf.rightColPoly γ j else 0) +
          (if j ∈ cf.Q₀ then cf.leftRowPoly β i else 0) +
          (Polynomial.X - 1) * cf.leftRowPoly β i * cf.rightColPoly γ j) :=
  ⟨cf.nonALayer_char_0, fun _ hr => cf.nonALayer_char_gt_three hr,
    fun hd he _ _ hβ hγ i j => cf.eq_gap_balanced hd he hβ hγ i j⟩

/-- Balanced `C₃` layer characterization: `a^i β a^k γ a^m δ a^j ∈ C ↔ a^i β a^k ∈ P ∧ a^m δ a^j ∈ Q`. -/
theorem CubicFactorization.eq_C3_balanced_iff (cf : CubicFactorization A a C)
    (hd : nonADeg a (FPS.char (cf.P : Set (List A))) ≤ 1)
    (he : nonADeg a (FPS.char (cf.Q : Set (List A))) ≤ 1)
    {β γ δ : A} (hβ : β ≠ a) (hγ : γ ≠ a) (hδ : δ ≠ a) (i k m j : ℕ) :
    List.replicate i a ++ [β] ++ List.replicate k a ++ [γ] ++
      List.replicate m a ++ [δ] ++ List.replicate j a ∈ C ↔
      (List.replicate i a ++ [β] ++ List.replicate k a ∈ cf.P ∧
       List.replicate m a ++ [δ] ++ List.replicate j a ∈ cf.Q) := by
  let P_fps : FPS A ℤ := FPS.char (cf.P : Set (List A))
  let Q_fps : FPS A ℤ := FPS.char (cf.Q : Set (List A))
  let u := List.replicate i a ++ [β] ++ List.replicate k a
  let v := List.replicate m a ++ [δ] ++ List.replicate j a
  let w := u ++ [γ] ++ v
  have hw_eq : List.replicate i a ++ [β] ++ List.replicate k a ++ [γ] ++
      List.replicate m a ++ [δ] ++ List.replicate j a = w := by
    dsimp [w, u, v]; simp [List.append_assoc]
  rw [hw_eq]
  have hbw : nonACount a w = 3 := by simp [w, u, v, hβ, hγ, hδ]
  have hlay3 := cf.nonALayer_char_3
  change nonALayer a (FPS.char C : FPS A ℤ) 3 =
    nonALayer a P_fps 1 * (FPS.alpha A - FPS.single [a] 1) * nonALayer a Q_fps 1 +
    nonALayer a P_fps 2 * (FPS.alpha A - FPS.single [a] 1) * nonALayer a Q_fps 0 +
    nonALayer a P_fps 0 * (FPS.alpha A - FPS.single [a] 1) * nonALayer a Q_fps 2 at hlay3
  have hP2 : nonALayer a P_fps 2 = 0 := nonALayer_eq_zero_of_gt a cf.isPoly_P (by omega)
  have hQ2 : nonALayer a Q_fps 2 = 0 := nonALayer_eq_zero_of_gt a cf.isPoly_Q (by omega)
  rw [hP2, hQ2, zero_mul, zero_mul, mul_zero, add_zero, add_zero] at hlay3
  have hcoeff := congrArg (fun F : FPS A ℤ => F.coeff w) hlay3
  rw [nonALayer_coeff, ite_eq_left hbw] at hcoeff
  have hsplit : (nonALayer a P_fps 1 * (FPS.alpha A - FPS.single [a] 1) * nonALayer a Q_fps 1).coeff w =
      (nonALayer a P_fps 1 * FPS.single [γ] 1 * nonALayer a Q_fps 1).coeff w +
      (nonALayer a P_fps 1 * ((FPS.alpha A - FPS.single [a] 1) - FPS.single [γ] 1) *
        nonALayer a Q_fps 1).coeff w := by
    rw [← add_coeff, ← add_mul, ← mul_add, add_sub_cancel]
  have hrest_zero :
      (nonALayer a P_fps 1 * ((FPS.alpha A - FPS.single [a] 1) - FPS.single [γ] 1) *
        nonALayer a Q_fps 1).coeff w = 0 := by
    rw [mul_coeff]
    refine Finset.sum_eq_zero fun p _ => ?_
    by_cases hQ : (nonALayer a Q_fps 1).coeff (w.drop p) = 0
    · rw [hQ, mul_zero]
    · have hQ_b : nonACount a (w.drop p) = 1 := by
        by_contra hne; apply hQ; rw [nonALayer_coeff, ite_eq_right hne]
      refine mul_eq_zero_of_left ?_ _
      rw [mul_coeff]
      refine Finset.sum_eq_zero fun q _ => ?_
      by_cases hP : (nonALayer a P_fps 1).coeff ((w.take p).take q) = 0
      · rw [hP, zero_mul]
      · have hP_b : nonACount a ((w.take p).take q) = 1 := by
          by_contra hne; apply hP; rw [nonALayer_coeff, ite_eq_right hne]
        have hdrop_b : nonACount a ((w.take p).drop q) = 1 := by
          have h1 : nonACount a (w.take p) + nonACount a (w.drop p) = nonACount a w := by
            rw [← nonACount_append, List.take_append_drop]
          have h2 : nonACount a ((w.take p).take q) + nonACount a ((w.take p).drop q) =
              nonACount a (w.take p) := by
            rw [← nonACount_append, List.take_append_drop]
          omega
        refine mul_eq_zero_of_right _ ?_
        rcases em (((w.take p).drop q).length = 1) with hlen1 | hlen_ne1
        · obtain ⟨c, hc⟩ := List.length_eq_one_iff.mp hlen1
          by_cases hcγ : c = γ
          · subst hcγ; rw [hc]; simp [hγ]
          · by_cases hca : c = a
            · subst hca; rw [hc] at hdrop_b; simp at hdrop_b
            · exfalso
              have hw_eq' : w = (w.take p).take q ++ [c] ++ w.drop p := by
                rw [← hc, List.take_append_drop, List.take_append_drop]
              have hu_split := exists_unique_split_nonACount a (d := 1) (e := 1) hbw
              have hp1 := hu_split.unique
                (y₁ := ((w.take p).take q, c, w.drop p)) (y₂ := (u, γ, v))
                ⟨hw_eq', hca, hP_b, hQ_b⟩
                ⟨rfl, hγ, by simp [u, hβ], by simp [v, hδ]⟩
              exact hcγ (congrArg (fun x => x.2.1) hp1)
        · rw [sub_coeff, sub_coeff, FPS.alpha_coeff, ite_eq_right hlen_ne1]
          have hne_a : (w.take p).drop q ≠ [a] := fun h => hlen_ne1 (by rw [h]; simp)
          have hne_γ : (w.take p).drop q ≠ [γ] := fun h => hlen_ne1 (by rw [h]; simp)
          rw [FPS.single_coeff_of_ne hne_a, FPS.single_coeff_of_ne hne_γ]
          norm_num
  rw [hsplit, hrest_zero, add_zero,
    nonALayer_top_single_marker_mul_coeff a P_fps Q_fps 1 1 hγ (by simp [u, hβ]) (by simp [v, hδ])]
    at hcoeff
  classical
  dsimp [P_fps, Q_fps] at hcoeff
  rw [FPS.char_coeff, FPS.char_coeff, FPS.char_coeff] at hcoeff
  simp only [Finset.mem_coe] at hcoeff
  change (if w ∈ C then (1 : ℤ) else 0) =
      (if u ∈ cf.P then (1 : ℤ) else 0) * (if v ∈ cf.Q then (1 : ℤ) else 0) at hcoeff
  constructor
  · intro hwC
    rw [ite_eq_left hwC] at hcoeff
    by_cases huP : u ∈ cf.P <;> by_cases hvQ : v ∈ cf.Q
    · exact ⟨huP, hvQ⟩
    · simp [huP, hvQ] at hcoeff
    · simp [huP, hvQ] at hcoeff
    · simp [huP, hvQ] at hcoeff
  · rintro ⟨huP, hvQ⟩
    change u ∈ cf.P at huP
    change v ∈ cf.Q at hvQ
    by_contra hwC
    simp [hwC, huP, hvQ] at hcoeff

end CubicFactorizationProperties

end SharpCubicCodeCompletion
