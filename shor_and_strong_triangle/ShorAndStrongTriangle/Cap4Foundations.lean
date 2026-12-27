module

public import Mathlib.Tactic
public import BinaryNonfreeFactorization.Binary
public import ReutenauerFactorization.Corollaries
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Foundations for Binary Cap-4 Maximal Codes (`ShorAndStrongTriangle`)

This module develops the general Reutenauer-factorization and `b`-degree layer
machinery over the binary alphabet `AB = {a, b}` needed for Theorem 8 (cap-4 exclusion):
1. **`b`-degree layers (`bLayer`, `bDeg`) and polynomial evaluations (`evalA`, `evalB`)**:
   stratification of `FPS AB ℤ` by `bCount`, layer multiplication formulas, and ring-homomorphic
   specializations `a ↦ X, b ↦ 0` (`evalA`) and `a ↦ 1, b ↦ X` (`evalB`) into `Polynomial ℝ`.
2. **Top-layer structure and positive sign (`bLayer_top_eq`, `top_layer_nonneg`, `bDeg_sum_add_one_le`)**:
   unique splitting at the `(d + 1)`-st `b` forces `bLayer (char C) (d + e + 1) = P_d * b * Q_e`,
   so top-layer coefficients match `char C` up to a common sign `σ ∈ {±1}`, and IVT on
   `evalA` then `evalB` forces `σ = +1` (so `P_d, Q_e ≥ 0` with entries in `{0, 1}`).
3. **Elimination of `d = 0 ∨ e = 0` and short-word triangle bound**:
   telescoping along `a^k b w` forces `P, Q ≥ 0` when `d = 0` (`nonneg_of_bDeg_left_zero`) or
   `e = 0` (`nonneg_of_bDeg_right_zero`), and nonnegative factors satisfy the `bCount = 1`
   triangle bound `|{w ∈ C : bCount w = 1 ∧ |w| ≤ k}| ≤ k` (`triangle_bound_of_nonneg`).
4. **De Felice penultimate-layer alternative (`penultimate_layer_alternative`)**:
   when `d ≥ 1` and `e ≥ 1`, `P_{d-1}` and `Q_{e-1}` cannot both contain negative coefficients.
5. **Computable literal UD collision witness checker (`verifyUDFail`)**.
-/

set_option autoImplicit false

@[expose] public section

namespace ShorAndStrongTriangle

open BinaryNonfreeFactorization BoundedCodeFactors ReutenauerFactorization

section BCountAndBLayer

/-- Number of `b` letters in a binary word. -/
def bCount (w : List AB) : ℕ := w.count AB.b

/-- Number of `a` letters in a binary word. -/
def aCount (w : List AB) : ℕ := w.count AB.a

@[simp]
theorem bCount_nil : bCount [] = 0 := rfl

@[simp]
theorem aCount_nil : aCount [] = 0 := rfl

@[simp]
theorem bCount_cons_a (w : List AB) : bCount (AB.a :: w) = bCount w := by
  simp [bCount]

@[simp]
theorem bCount_cons_b (w : List AB) : bCount (AB.b :: w) = bCount w + 1 := by
  simp [bCount]

@[simp]
theorem aCount_cons_a (w : List AB) : aCount (AB.a :: w) = aCount w + 1 := by
  simp [aCount]

@[simp]
theorem aCount_cons_b (w : List AB) : aCount (AB.b :: w) = aCount w := by
  simp [aCount]

@[simp]
theorem bCount_singleton_a : bCount [AB.a] = 0 := by simp

@[simp]
theorem bCount_singleton_b : bCount [AB.b] = 1 := by simp

@[simp]
theorem bCount_append (u v : List AB) : bCount (u ++ v) = bCount u + bCount v := by
  simp [bCount, List.count_append]

@[simp]
theorem aCount_append (u v : List AB) : aCount (u ++ v) = aCount u + aCount v := by
  simp [aCount, List.count_append]

@[simp]
theorem bCount_reverse (w : List AB) : bCount w.reverse = bCount w := by
  simp [bCount, List.count_reverse]

@[simp]
theorem bCount_replicate_a (k : ℕ) : bCount (List.replicate k AB.a) = 0 := by
  induction k with
  | zero => simp
  | succ k ih => simp [List.replicate_succ, ih]

@[simp]
theorem bCount_replicate_b (k : ℕ) : bCount (List.replicate k AB.b) = k := by
  induction k with
  | zero => simp
  | succ k ih => simp [List.replicate_succ, ih]

theorem bCount_le_length (w : List AB) : bCount w ≤ w.length := by
  simp [bCount, List.count_le_length]

theorem bCount_eq_zero_iff (w : List AB) :
    bCount w = 0 ↔ w = List.replicate w.length AB.a := by
  constructor
  · intro h
    induction w with
    | nil => rfl
    | cons c w ih =>
      cases c with
      | a =>
        simp only [bCount_cons_a] at h
        rw [List.length_cons, List.replicate_succ, ← ih h]
      | b =>
        simp at h
  · intro h
    rw [h, bCount_replicate_a]

theorem bCount_eq_zero_iff_exists_replicate (w : List AB) :
    bCount w = 0 ↔ ∃ k : ℕ, w = List.replicate k AB.a :=
  ⟨fun h => ⟨w.length, (bCount_eq_zero_iff w).mp h⟩,
   fun ⟨k, hk⟩ => by rw [hk, bCount_replicate_a]⟩

theorem exists_split_first_b_of_bCount_pos {w : List AB} (hw : 0 < bCount w) :
    ∃ (k : ℕ) (v : List AB), w = List.replicate k AB.a ++ [AB.b] ++ v ∧ bCount v = bCount w - 1 := by
  induction w with
  | nil => simp at hw
  | cons c w ih =>
    cases c with
    | a =>
      simp only [bCount_cons_a] at hw ⊢
      obtain ⟨k, v, hkv, hbv⟩ := ih hw
      refine ⟨k + 1, v, ?_, hbv⟩
      rw [List.replicate_succ, List.cons_append, List.cons_append, ← hkv]
    | b =>
      refine ⟨0, w, by simp, by simp⟩

theorem exists_unique_split_bCount {w : List AB} {d e : ℕ} (hw : bCount w = d + e + 1) :
    ∃! p : List AB × List AB, w = p.1 ++ [AB.b] ++ p.2 ∧ bCount p.1 = d ∧ bCount p.2 = e := by
  induction w generalizing d with
  | nil =>
    simp at hw
  | cons c w ih =>
    cases c with
    | a =>
      simp only [bCount_cons_a] at hw
      obtain ⟨⟨u', v'⟩, ⟨hw', hu', hv'⟩, huniq⟩ := ih hw
      refine ⟨(AB.a :: u', v'), ⟨by simp [hw'], by simp [hu'], hv'⟩, ?_⟩
      rintro ⟨u, v⟩ ⟨huv, hu, hv⟩
      cases u with
      | nil =>
        simp at huv
      | cons c' u'' =>
        simp only [List.cons_append, List.cons.injEq] at huv
        rcases huv with ⟨rfl, htail⟩
        simp only [bCount_cons_a] at hu
        have heq := huniq (u'', v) ⟨htail, hu, hv⟩
        injection heq with h1 h2
        subst h1 h2
        rfl
    | b =>
      cases d with
      | zero =>
        simp only [Nat.zero_add, bCount_cons_b, Nat.add_right_cancel_iff] at hw
        refine ⟨([], w), ⟨by simp, rfl, hw⟩, ?_⟩
        rintro ⟨u, v⟩ ⟨huv, hu, hv⟩
        cases u with
        | nil =>
          simp only [List.nil_append, List.singleton_append, List.cons.injEq] at huv
          rw [huv.2]
        | cons c' u'' =>
          simp only [List.cons_append, List.cons.injEq] at huv
          rcases huv with ⟨rfl, _⟩
          simp at hu
      | succ d' =>
        simp only [bCount_cons_b] at hw
        have hw' : bCount w = d' + e + 1 := by omega
        obtain ⟨⟨u', v'⟩, ⟨hw'', hu', hv'⟩, huniq⟩ := ih hw'
        refine ⟨(AB.b :: u', v'), ⟨by simp [hw''], by simp [hu'], hv'⟩, ?_⟩
        rintro ⟨u, v⟩ ⟨huv, hu, hv⟩
        cases u with
        | nil =>
          simp at hu
        | cons c' u'' =>
          simp only [List.cons_append, List.cons.injEq] at huv
          rcases huv with ⟨rfl, htail⟩
          simp only [bCount_cons_b, Nat.add_right_cancel_iff] at hu
          have heq := huniq (u'', v) ⟨htail, hu, hv⟩
          injection heq with h1 h2
          subst h1 h2
          rfl

/-- `b`-homogeneous layer of `F` at `b`-count `r`. -/
def bLayer (F : FPS AB ℤ) (r : ℕ) : FPS AB ℤ :=
  ⟨fun w => if bCount w = r then F.coeff w else 0⟩

@[simp]
theorem bLayer_coeff (F : FPS AB ℤ) (r : ℕ) (w : List AB) :
    (bLayer F r).coeff w = if bCount w = r then F.coeff w else 0 := rfl

/-- `b`-degree of a polynomial `F : FPS AB ℤ` (maximum `bCount` in support, `0` otherwise). -/
noncomputable def bDeg (F : FPS AB ℤ) : ℕ :=
  open Classical in if hF : F.IsPoly then hF.toFinset.sup bCount else 0

theorem bLayer_isPoly {F : FPS AB ℤ} (hF : F.IsPoly) (r : ℕ) :
    (bLayer F r).IsPoly := by
  refine hF.subset ?_
  intro w hw
  simp only [mem_wsSupport, bLayer_coeff] at hw ⊢
  split_ifs at hw <;> simp_all

theorem bLayer_eq_zero_of_bDeg_lt {F : FPS AB ℤ} (hF : F.IsPoly) {r : ℕ}
    (hr : bDeg F < r) : bLayer F r = 0 := by
  classical
  ext w
  simp only [bLayer_coeff, zero_coeff]
  split_ifs with h
  · by_contra hne
    have hmem : w ∈ hF.toFinset := hF.mem_toFinset.mpr hne
    have hle : bCount w ≤ hF.toFinset.sup bCount := Finset.le_sup hmem
    have hdeg : bDeg F = hF.toFinset.sup bCount := dite_eq_left hF
    omega
  · rfl

theorem coeff_eq_zero_of_bDeg_lt {F : FPS AB ℤ} (hF : F.IsPoly) {w : List AB}
    (hw : bDeg F < bCount w) : F.coeff w = 0 := by
  have h := congrArg (fun G : FPS AB ℤ => G.coeff w) (bLayer_eq_zero_of_bDeg_lt hF hw)
  simpa using h

theorem bLayer_bDeg_ne_zero {F : FPS AB ℤ} (hF : F.IsPoly) (hne : F ≠ 0) :
    bLayer F (bDeg F) ≠ 0 := by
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
  obtain ⟨w, hw_mem, hw_sup⟩ := hF.toFinset.exists_mem_eq_sup hsupp bCount
  have hbw : bCount w = bDeg F := by rw [bDeg, dite_eq_left hF, hw_sup]
  intro h0
  have := congrArg (fun G : FPS AB ℤ => G.coeff w) h0
  simp only [bLayer_coeff, hbw, ↓reduceIte, zero_coeff] at this
  exact (hF.mem_toFinset.mp hw_mem) this

theorem sum_bLayer_eq {F : FPS AB ℤ} (hF : F.IsPoly) :
    F = ∑ r ∈ Finset.range (bDeg F + 1), bLayer F r := by
  ext w
  rw [sum_coeff]
  by_cases hbw : bCount w ≤ bDeg F
  · rw [Finset.sum_eq_single (bCount w)]
    · simp
    · intro r _ hr
      simp [Ne.symm hr]
    · intro hmem
      simp [Finset.mem_range] at hmem
      omega
  · have hlt : bDeg F < bCount w := by omega
    rw [coeff_eq_zero_of_bDeg_lt hF hlt, Finset.sum_eq_zero]
    intro r hr
    rw [Finset.mem_range] at hr
    simp [show bCount w ≠ r by omega]

@[simp]
theorem bLayer_zero (r : ℕ) : bLayer (0 : FPS AB ℤ) r = 0 := by
  ext w; simp

@[simp]
theorem bLayer_add (F G : FPS AB ℤ) (r : ℕ) :
    bLayer (F + G) r = bLayer F r + bLayer G r := by
  ext w; by_cases h : bCount w = r <;> simp [h]

@[simp]
theorem bLayer_neg (F : FPS AB ℤ) (r : ℕ) :
    bLayer (-F) r = -bLayer F r := by
  ext w; by_cases h : bCount w = r <;> simp [h]

@[simp]
theorem bLayer_sub (F G : FPS AB ℤ) (r : ℕ) :
    bLayer (F - G) r = bLayer F r - bLayer G r := by
  ext w; by_cases h : bCount w = r <;> simp [h]

theorem bLayer_one_zero : bLayer (1 : FPS AB ℤ) 0 = 1 := by
  ext w
  by_cases hw : w = []
  · subst hw; simp
  · simp [hw]

theorem bLayer_one_pos {r : ℕ} (hr : 0 < r) : bLayer (1 : FPS AB ℤ) r = 0 := by
  ext w
  by_cases hw : w = []
  · subst hw; simp [show (0 : ℕ) ≠ r by omega]
  · simp [hw]

theorem bLayer_alpha_zero :
    bLayer (FPS.alpha AB : FPS AB ℤ) 0 = FPS.single [AB.a] 1 := by
  ext w
  rcases w with _ | ⟨c, _ | ⟨d, u⟩⟩
  · simp
  · cases c <;> simp
  · simp

theorem bLayer_alpha_one :
    bLayer (FPS.alpha AB : FPS AB ℤ) 1 = FPS.single [AB.b] 1 := by
  ext w
  rcases w with _ | ⟨c, _ | ⟨d, u⟩⟩
  · simp
  · cases c <;> simp
  · simp

theorem bLayer_alpha_gt_one {r : ℕ} (hr : 1 < r) :
    bLayer (FPS.alpha AB : FPS AB ℤ) r = 0 := by
  ext w
  rcases w with _ | ⟨c, _ | ⟨d, u⟩⟩
  · simp [show (0 : ℕ) ≠ r by omega]
  · cases c <;> simp [show (0 : ℕ) ≠ r by omega, show (1 : ℕ) ≠ r by omega]
  · simp

theorem alpha_sub_one_eq :
    (FPS.alpha AB - 1 : FPS AB ℤ) = FPS.single [AB.a] 1 + FPS.single [AB.b] 1 - 1 := by
  ext w
  rcases w with _ | ⟨c, _ | ⟨d, u⟩⟩
  · simp
  · cases c <;> simp
  · simp

theorem bLayer_mul (F G : FPS AB ℤ) (k : ℕ) :
    bLayer (F * G) k = ∑ i ∈ Finset.range (k + 1), bLayer F i * bLayer G (k - i) := by
  ext w
  rw [bLayer_coeff, sum_coeff]
  simp only [mul_coeff, bLayer_coeff]
  by_cases hbw : bCount w = k
  · rw [ite_eq_left hbw]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hsplit : bCount (w.take j) + bCount (w.drop j) = k := by
      rw [← bCount_append, List.take_append_drop, hbw]
    have hmem : bCount (w.take j) ∈ Finset.range (k + 1) := by
      rw [Finset.mem_range]; omega
    rw [Finset.sum_eq_single (bCount (w.take j))]
    · have hdrop : bCount (w.drop j) = k - bCount (w.take j) := by omega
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
    have hsplit : bCount (w.take j) + bCount (w.drop j) = bCount w := by
      rw [← bCount_append, List.take_append_drop]
    split_ifs with h1 h2
    · omega
    · simp
    · simp
    · simp

theorem bLayer_top_mul {F G : FPS AB ℤ} (hF : F.IsPoly) (hG : G.IsPoly)
    {d e : ℕ} (hd : bDeg F ≤ d) (he : bDeg G ≤ e) :
    bLayer (F * G) (d + e) = bLayer F d * bLayer G e := by
  rw [bLayer_mul]
  rw [Finset.sum_eq_single d]
  · simp
  · intro i hi hid
    rw [Finset.mem_range] at hi
    rcases lt_or_gt_of_ne hid with hlt | hgt
    · have hGzero : bLayer G (d + e - i) = 0 :=
        bLayer_eq_zero_of_bDeg_lt hG (by omega)
      rw [hGzero, mul_zero]
    · have hFzero : bLayer F i = 0 :=
        bLayer_eq_zero_of_bDeg_lt hF (by omega)
      rw [hFzero, zero_mul]
  · intro hd_mem
    simp [Finset.mem_range] at hd_mem

theorem bLayer_mul_eq_zero_of_gt {F G : FPS AB ℤ} (hF : F.IsPoly) (hG : G.IsPoly)
    {d e k : ℕ} (hd : bDeg F ≤ d) (he : bDeg G ≤ e) (hk : d + e < k) :
    bLayer (F * G) k = 0 := by
  rw [bLayer_mul, Finset.sum_eq_zero]
  intro i hi
  rw [Finset.mem_range] at hi
  by_cases hid : i ≤ d
  · have hGzero : bLayer G (k - i) = 0 := bLayer_eq_zero_of_bDeg_lt hG (by omega)
    rw [hGzero, mul_zero]
  · have hFzero : bLayer F i = 0 := bLayer_eq_zero_of_bDeg_lt hF (by omega)
    rw [hFzero, zero_mul]

theorem bDeg_le_of_forall_bCount_gt {F : FPS AB ℤ} {N : ℕ}
    (h : ∀ w : List AB, N < bCount w → F.coeff w = 0) : bDeg F ≤ N := by
  classical
  by_cases hF : F.IsPoly
  · rw [bDeg, dite_eq_left hF]
    refine Finset.sup_le fun w hw => ?_
    by_contra hlt
    exact (hF.mem_toFinset.mp hw) (h w (Nat.lt_of_not_ge hlt))
  · rw [bDeg, dite_eq_right hF]
    exact Nat.zero_le N

theorem bDeg_mul_le {F G : FPS AB ℤ} (hF : F.IsPoly) (hG : G.IsPoly) :
    bDeg (F * G) ≤ bDeg F + bDeg G := by
  refine bDeg_le_of_forall_bCount_gt fun w hw => ?_
  have hzero := congrArg (fun H : FPS AB ℤ => H.coeff w)
    (bLayer_mul_eq_zero_of_gt hF hG le_rfl le_rfl hw)
  simpa using hzero

theorem bDeg_alpha_sub_one :
    bDeg (FPS.alpha AB - 1 : FPS AB ℤ) ≤ 1 := by
  refine bDeg_le_of_forall_bCount_gt fun w hw => ?_
  rcases w with _ | ⟨c, _ | ⟨d, u⟩⟩
  · simp at hw
  · cases c <;> simp at hw ⊢
  · simp

theorem bLayer_alpha_sub_one_zero :
    bLayer (FPS.alpha AB - 1 : FPS AB ℤ) 0 = FPS.single [AB.a] 1 - 1 := by
  rw [bLayer_sub, bLayer_alpha_zero, bLayer_one_zero]

theorem bLayer_alpha_sub_one_one :
    bLayer (FPS.alpha AB - 1 : FPS AB ℤ) 1 = FPS.single [AB.b] 1 := by
  rw [bLayer_sub, bLayer_alpha_one, bLayer_one_pos (by decide), sub_zero]

theorem bLayer_top_single_b_mul_coeff (F G : FPS AB ℤ) (d e : ℕ)
    {u v : List AB} (hu : bCount u = d) (hv : bCount v = e) :
    (bLayer F d * FPS.single [AB.b] 1 * bLayer G e).coeff (u ++ [AB.b] ++ v) =
      F.coeff u * G.coeff v := by
  let w := u ++ [AB.b] ++ v
  have hbw : bCount w = d + e + 1 := by
    simp [w, hu, hv]; omega
  have huniq := exists_unique_split_bCount hbw
  rw [mul_coeff]
  let k : Fin (w.length + 1) := ⟨u.length + 1, by simp [w]⟩
  have hsum : (∑ i : Fin (w.length + 1),
      (bLayer F d * FPS.single [AB.b] 1).coeff (w.take i) * (bLayer G e).coeff (w.drop i)) =
      (bLayer F d * FPS.single [AB.b] 1).coeff (w.take k) * (bLayer G e).coeff (w.drop k) := by
    refine Finset.sum_eq_single k (fun i _ hi => ?_) (fun h => absurd (Finset.mem_univ _) h)
    rw [FPS.mul_single_coeff]
    split_ifs with hsuf
    · have htake : (w.take i).take ((w.take i).length - 1) ++ [AB.b] = w.take i := by
        rcases hsuf with ⟨p, hp⟩
        rw [← hp]
        simp [List.length_append]
      let u' := (w.take i).take ((w.take i).length - 1)
      let v' := w.drop i
      have hw_split : w = u' ++ [AB.b] ++ v' := by
        calc
          w = w.take i ++ w.drop i := (List.take_append_drop i w).symm
          _ = (u' ++ [AB.b]) ++ v' := by rw [htake]
      by_cases hbu' : bCount u' = d
      · by_cases hbv' : bCount v' = e
        · exfalso
          have hpair : (u', v') = (u, v) :=
            huniq.unique ⟨hw_split, hbu', hbv'⟩ ⟨rfl, hu, hv⟩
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
        · have hbv'' : bCount (w.drop i) ≠ e := hbv'
          rw [bLayer_coeff G e (w.drop i), ite_eq_right hbv'', mul_zero]
      · have hb_ne : bCount ((w.take i).take ((w.take i).length - [AB.b].length)) ≠ d := by
          simpa only [List.length_singleton] using hbu'
        rw [bLayer_coeff, ite_eq_right hb_ne, zero_mul, zero_mul]
    · simp
  rw [hsum]
  have hkval : (k : ℕ) = u.length + 1 := rfl
  have htake_k : w.take k = u ++ [AB.b] := by
    dsimp [w]
    rw [hkval, List.take_append_of_le_length (by simp)]
    exact List.take_of_length_le (by simp)
  have hdrop_k : w.drop k = v := by
    dsimp [w]
    rw [hkval, List.drop_append_of_le_length (by simp)]
    simp
  rw [htake_k, hdrop_k, FPS.mul_single_append_coeff]
  simp [hu, hv]

end BCountAndBLayer

section Evaluations

/-- Specialization `AB.a ↦ X, AB.b ↦ 0` of a polynomial `F : FPS AB ℤ` into `Polynomial ℝ`. -/
noncomputable def evalA {F : FPS AB ℤ} (hF : F.IsPoly) : Polynomial ℝ :=
  ∑ w ∈ FPS.suppFinset hF,
    if bCount w = 0 then Polynomial.C (F.coeff w : ℝ) * Polynomial.X ^ w.length else 0

theorem evalA_coeff {F : FPS AB ℤ} (hF : F.IsPoly) (k : ℕ) :
    (evalA hF).coeff k = (F.coeff (List.replicate k AB.a) : ℝ) := by
  rw [evalA, Polynomial.finsetSum_coeff]
  by_cases hk : List.replicate k AB.a ∈ FPS.suppFinset hF
  · rw [Finset.sum_eq_single (List.replicate k AB.a)]
    · simp
    · intro w _ hw_ne
      split_ifs with hb
      · rw [Polynomial.coeff_C_mul_X_pow]
        split_ifs with hlen
        · exfalso
          apply hw_ne
          rw [(bCount_eq_zero_iff w).mp hb, hlen]
        · rfl
      · simp
    · intro hmem; exact absurd hk hmem
  · have hzero : F.coeff (List.replicate k AB.a) = 0 := by
      by_contra hne
      exact hk ((FPS.mem_suppFinset hF).mpr hne)
    rw [hzero, Int.cast_zero, Finset.sum_eq_zero]
    intro w hw
    split_ifs with hb
    · rw [Polynomial.coeff_C_mul_X_pow]
      split_ifs with hlen
      · exfalso
        apply hk
        rwa [hlen, ← (bCount_eq_zero_iff w).mp hb]
      · rfl
    · simp

theorem evalA_congr {F G : FPS AB ℤ} (hF : F.IsPoly) (hG : G.IsPoly) (h : F = G) :
    evalA hF = evalA hG := by
  ext k
  rw [evalA_coeff, evalA_coeff, h]

@[simp]
theorem evalA_zero : evalA (FPS.isPoly_zero (A := AB) (R := ℤ)) = 0 := by
  ext k; simp [evalA_coeff]

@[simp]
theorem evalA_one : evalA (FPS.isPoly_one (A := AB) (R := ℤ)) = 1 := by
  ext k
  rw [evalA_coeff]
  cases k with
  | zero => simp
  | succ k => simp [Polynomial.coeff_one]

@[simp]
theorem evalA_alpha : evalA (FPS.isPoly_alpha (A := AB) (R := ℤ)) = Polynomial.X := by
  ext k
  rw [evalA_coeff, FPS.alpha_coeff, List.length_replicate, Polynomial.coeff_X]
  by_cases hk : k = 1 <;> simp [hk]

theorem evalA_add {F G : FPS AB ℤ} (hF : F.IsPoly) (hG : G.IsPoly) :
    evalA (hF.add hG) = evalA hF + evalA hG := by
  ext k
  simp [evalA_coeff]

theorem evalA_sub {F G : FPS AB ℤ} (hF : F.IsPoly) (hG : G.IsPoly) :
    evalA (hF.sub hG) = evalA hF - evalA hG := by
  ext k
  simp [evalA_coeff]

theorem evalA_mul {F G : FPS AB ℤ} (hF : F.IsPoly) (hG : G.IsPoly) :
    evalA (hF.mul hG) = evalA hF * evalA hG := by
  ext k
  rw [evalA_coeff, Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => (evalA hF).coeff i * (evalA hG).coeff j),
    mul_coeff,
    Fin.sum_univ_eq_sum_range
      (fun i => F.coeff ((List.replicate k AB.a).take i) *
        G.coeff ((List.replicate k AB.a).drop i))]
  simp only [List.length_replicate, Int.cast_sum, Int.cast_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [List.take_replicate, List.drop_replicate, Nat.min_eq_left hik,
    evalA_coeff, evalA_coeff]

theorem evalA_eval_zero {F : FPS AB ℤ} (hF : F.IsPoly) :
    (evalA hF).eval 0 = (F.coeff [] : ℝ) := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, evalA_coeff]
  rfl

theorem evalA_char_eq {C : Set (List AB)} (hC : IsMaximalCode C) (hCfin : C.Finite) :
    ∃ n : ℕ, 1 ≤ n ∧ List.replicate n AB.a ∈ C ∧
      evalA (FPS.isPoly_char_of_finite (R := ℤ) hCfin) = Polynomial.X ^ n := by
  obtain ⟨n, ⟨hn1, hnC⟩, huniq⟩ := exists_unique_pure_power hC hCfin AB.a
  refine ⟨n, hn1, hnC, ?_⟩
  ext k
  rw [evalA_coeff, Polynomial.coeff_X_pow]
  by_cases hk : k = n
  · subst hk
    simp [FPS.char_coeff_mem hnC]
  · have hnot : List.replicate k AB.a ∉ C := by
      intro hmem
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · exact hC.isCode.ne_nil hmem rfl
      · exact hk (huniq k ⟨hkpos, hmem⟩)
    simp [FPS.char_coeff_not_mem hnot, hk]

/-- Specialization `AB.a ↦ 1, AB.b ↦ X` of a polynomial `F : FPS AB ℤ` into `Polynomial ℝ`. -/
noncomputable def evalB {F : FPS AB ℤ} (hF : F.IsPoly) : Polynomial ℝ :=
  ∑ w ∈ FPS.suppFinset hF, Polynomial.C (F.coeff w : ℝ) * Polynomial.X ^ bCount w

theorem evalB_eq_sum_of_subset {F : FPS AB ℤ} (hF : F.IsPoly) {S : Finset (List AB)}
    (hsub : FPS.suppFinset hF ⊆ S) :
    evalB hF = ∑ w ∈ S, Polynomial.C (F.coeff w : ℝ) * Polynomial.X ^ bCount w := by
  rw [evalB]
  refine Finset.sum_subset hsub fun w _ hw => ?_
  have hzero : F.coeff w = 0 := by
    by_contra hne
    exact hw ((FPS.mem_suppFinset hF).mpr hne)
  simp [hzero]

theorem evalB_congr {F G : FPS AB ℤ} (hF : F.IsPoly) (hG : G.IsPoly) (h : F = G) :
    evalB hF = evalB hG := by
  have hsub : FPS.suppFinset hF ⊆ FPS.suppFinset hF ∪ FPS.suppFinset hG := Finset.subset_union_left
  have hsub' : FPS.suppFinset hG ⊆ FPS.suppFinset hF ∪ FPS.suppFinset hG := Finset.subset_union_right
  rw [evalB_eq_sum_of_subset hF hsub, evalB_eq_sum_of_subset hG hsub']
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [h]

theorem evalB_coeff {F : FPS AB ℤ} (hF : F.IsPoly) (k : ℕ) :
    (evalB hF).coeff k =
      ∑ w ∈ (FPS.suppFinset hF).filter (fun w => bCount w = k), (F.coeff w : ℝ) := by
  rw [evalB, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases h : bCount w = k
  · simp [h]
  · simp [h, Ne.symm h]

theorem evalB_coeff_eq_zero_of_bDeg_lt {F : FPS AB ℤ} (hF : F.IsPoly) {k : ℕ}
    (hk : bDeg F < k) : (evalB hF).coeff k = 0 := by
  rw [evalB_coeff]
  refine Finset.sum_eq_zero fun w hw => ?_
  rw [Finset.mem_filter] at hw
  have hzero : F.coeff w = 0 := coeff_eq_zero_of_bDeg_lt hF (by omega)
  simp [hzero]

@[simp]
theorem evalB_zero : evalB (FPS.isPoly_zero (A := AB) (R := ℤ)) = 0 := by
  rw [evalB]
  have hempty : FPS.suppFinset (FPS.isPoly_zero (A := AB) (R := ℤ)) = ∅ := by
    ext w; simp
  simp [hempty]

@[simp]
theorem evalB_one : evalB (FPS.isPoly_one (A := AB) (R := ℤ)) = 1 := by
  rw [evalB_eq_sum_of_subset (FPS.isPoly_one (A := AB) (R := ℤ))
    (S := {[]}) (fun w hw => by
      rw [FPS.mem_suppFinset] at hw
      by_contra hne
      simp only [Finset.mem_singleton] at hne
      simp [hne] at hw)]
  simp

@[simp]
theorem evalB_alpha : evalB (FPS.isPoly_alpha (A := AB) (R := ℤ)) = 1 + Polynomial.X := by
  have hsub : FPS.suppFinset (FPS.isPoly_alpha (A := AB) (R := ℤ)) ⊆ {[AB.a], [AB.b]} := by
    intro w hw
    rw [FPS.mem_suppFinset] at hw
    rcases w with _ | ⟨c, _ | ⟨d, u⟩⟩
    · simp at hw
    · cases c <;> simp
    · simp at hw
  rw [evalB_eq_sum_of_subset (FPS.isPoly_alpha (A := AB) (R := ℤ)) hsub]
  rw [Finset.sum_pair (by decide)]
  simp

theorem evalB_add {F G : FPS AB ℤ} (hF : F.IsPoly) (hG : G.IsPoly) :
    evalB (hF.add hG) = evalB hF + evalB hG := by
  let S := FPS.suppFinset hF ∪ FPS.suppFinset hG
  have hsubFG : FPS.suppFinset (hF.add hG) ⊆ S := by
    intro w hw
    rw [FPS.mem_suppFinset, add_coeff] at hw
    rw [Finset.mem_union, FPS.mem_suppFinset, FPS.mem_suppFinset]
    by_contra hnot
    push Not at hnot
    exact hw (by simp [hnot.1, hnot.2])
  rw [evalB_eq_sum_of_subset (hF.add hG) hsubFG,
    evalB_eq_sum_of_subset hF Finset.subset_union_left,
    evalB_eq_sum_of_subset hG Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [add_coeff, Int.cast_add, map_add, add_mul]

theorem evalB_sub {F G : FPS AB ℤ} (hF : F.IsPoly) (hG : G.IsPoly) :
    evalB (hF.sub hG) = evalB hF - evalB hG := by
  let S := FPS.suppFinset hF ∪ FPS.suppFinset hG
  have hsubFG : FPS.suppFinset (hF.sub hG) ⊆ S := by
    intro w hw
    rw [FPS.mem_suppFinset, sub_coeff] at hw
    rw [Finset.mem_union, FPS.mem_suppFinset, FPS.mem_suppFinset]
    by_contra hnot
    push Not at hnot
    exact hw (by simp [hnot.1, hnot.2])
  rw [evalB_eq_sum_of_subset (hF.sub hG) hsubFG,
    evalB_eq_sum_of_subset hF Finset.subset_union_left,
    evalB_eq_sum_of_subset hG Finset.subset_union_right,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [sub_coeff, Int.cast_sub, map_sub, sub_mul]

theorem evalB_mul {F G : FPS AB ℤ} (hF : F.IsPoly) (hG : G.IsPoly) :
    evalB (hF.mul hG) = evalB hF * evalB hG := by
  let S := (FPS.suppFinset hF ×ˢ FPS.suppFinset hG).image (fun p => p.1 ++ p.2)
  have hsub : FPS.suppFinset (hF.mul hG) ⊆ S := by
    intro w hw
    rw [FPS.mem_suppFinset, mul_coeff] at hw
    have hex : ∃ i : Fin (w.length + 1),
        F.coeff (w.take i) * G.coeff (w.drop i) ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hw (Finset.sum_eq_zero fun i _ => hall i)
    rcases hex with ⟨i, hi⟩
    have hFi : w.take i ∈ FPS.suppFinset hF :=
      (FPS.mem_suppFinset hF).mpr (left_ne_zero_of_mul hi)
    have hGi : w.drop i ∈ FPS.suppFinset hG :=
      (FPS.mem_suppFinset hG).mpr (right_ne_zero_of_mul hi)
    exact Finset.mem_image.mpr ⟨(w.take i, w.drop i), Finset.mem_product.mpr ⟨hFi, hGi⟩,
      List.take_append_drop i w⟩
  rw [evalB_eq_sum_of_subset (hF.mul hG) hsub]
  rw [evalB, evalB, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_product']
  have hprod : (∑ x ∈ FPS.suppFinset hF ×ˢ FPS.suppFinset hG,
      Polynomial.C (F.coeff x.1 : ℝ) * Polynomial.X ^ bCount x.1 *
        (Polynomial.C (G.coeff x.2 : ℝ) * Polynomial.X ^ bCount x.2)) =
      ∑ w ∈ S, ∑ x ∈ (FPS.suppFinset hF ×ˢ FPS.suppFinset hG).filter (fun p => p.1 ++ p.2 = w),
        Polynomial.C ((F.coeff x.1 * G.coeff x.2 : ℤ) : ℝ) * Polynomial.X ^ bCount w := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : List AB × List AB => p.1 ++ p.2)
      (fun p hp => Finset.mem_image.mpr ⟨p, hp, rfl⟩)]
    refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.mem_filter] at hp
    rw [← hp.2, bCount_append, pow_add, Int.cast_mul, map_mul]
    ring
  rw [hprod]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← Finset.sum_mul]
  congr 1
  have hsum_coeff : (F * G).coeff w =
      ∑ p ∈ (FPS.suppFinset hF ×ˢ FPS.suppFinset hG).filter (fun p => p.1 ++ p.2 = w),
        F.coeff p.1 * G.coeff p.2 := by
    rw [mul_coeff]
    have hfilt : (∑ i : Fin (w.length + 1), F.coeff (w.take i) * G.coeff (w.drop i)) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin (w.length + 1) =>
          w.take i ∈ FPS.suppFinset hF ∧ w.drop i ∈ FPS.suppFinset hG),
          F.coeff (w.take i) * G.coeff (w.drop i) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs with h
      · rfl
      · rw [FPS.mem_suppFinset, FPS.mem_suppFinset] at h
        push Not at h
        by_cases h1 : F.coeff (w.take i) = 0
        · simp [h1]
        · simp [h h1]
    rw [hfilt]
    refine Finset.sum_bij
      (fun i _ => (w.take i, w.drop i))
      (fun i hi => by
        rw [Finset.mem_filter] at hi ⊢
        exact ⟨Finset.mem_product.mpr hi.2, List.take_append_drop i w⟩)
      (fun i₁ _ i₂ _ heq => by
        have h1 : (w.take i₁).length = (w.take i₂).length := congrArg (fun p => p.1.length) heq
        rw [List.length_take_of_le (Nat.lt_succ_iff.mp i₁.isLt),
          List.length_take_of_le (Nat.lt_succ_iff.mp i₂.isLt)] at h1
        exact Fin.ext h1)
      (fun p hp => by
        rw [Finset.mem_filter, Finset.mem_product] at hp
        rcases hp with ⟨⟨hp1, hp2⟩, hp_app⟩
        have hlen : p.1.length ≤ w.length := by
          have := congrArg List.length hp_app
          rw [List.length_append] at this
          omega
        refine ⟨⟨p.1.length, Nat.lt_succ_of_le hlen⟩, ?_, ?_⟩
        · rw [Finset.mem_filter]
          have htake : w.take p.1.length = p.1 := by rw [← hp_app, List.take_left]
          have hdrop : w.drop p.1.length = p.2 := by rw [← hp_app, List.drop_left]
          rw [htake, hdrop]
          exact ⟨Finset.mem_univ _, hp1, hp2⟩
        · ext <;> simp [← hp_app])
      (fun _ _ => rfl)
  rw [hsum_coeff, Int.cast_sum, map_sum]

theorem evalB_eval_zero {F : FPS AB ℤ} (hF : F.IsPoly) :
    (evalB hF).eval 0 = (evalA hF).eval 1 := by
  rw [evalB, evalA, Polynomial.eval_finsetSum, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases hb : bCount w = 0
  · simp [hb]
  · simp [hb]

theorem evalB_char_coeff_nonneg {C : Set (List AB)} (hCfin : C.Finite) (k : ℕ) :
    0 ≤ (evalB (FPS.isPoly_char_of_finite (R := ℤ) hCfin)).coeff k := by
  rw [evalB_coeff]
  refine Finset.sum_nonneg fun w _ => ?_
  rw [FPS.char_coeff]
  split_ifs <;> norm_num

theorem evalB_char_coeff_zero {C : Set (List AB)} (hC : IsMaximalCode C) (hCfin : C.Finite) :
    ∃ n : ℕ, 1 ≤ n ∧ List.replicate n AB.a ∈ C ∧
      (evalB (FPS.isPoly_char_of_finite (R := ℤ) hCfin)).coeff 0 = 1 := by
  obtain ⟨n, ⟨hn1, hnC⟩, huniq⟩ := exists_unique_pure_power hC hCfin AB.a
  refine ⟨n, hn1, hnC, ?_⟩
  rw [evalB_coeff]
  have hmem : List.replicate n AB.a ∈
      (FPS.suppFinset (FPS.isPoly_char_of_finite (R := ℤ) hCfin)).filter (fun w => bCount w = 0) := by
    rw [Finset.mem_filter, FPS.mem_suppFinset, FPS.char_coeff_mem hnC, bCount_replicate_a]
    exact ⟨one_ne_zero, rfl⟩
  rw [Finset.sum_eq_single (List.replicate n AB.a)]
  · simp [FPS.char_coeff_mem hnC]
  · intro w hw hne
    rw [Finset.mem_filter, FPS.mem_suppFinset] at hw
    by_cases hwC : w ∈ C
    · have hw_rep := (bCount_eq_zero_iff w).mp hw.2
      rw [hw_rep] at hwC
      rcases Nat.eq_zero_or_pos w.length with h0 | hpos
      · rw [h0] at hwC
        exact absurd hwC (fun h => hC.isCode.ne_nil h rfl)
      · exfalso
        apply hne
        rw [hw_rep, huniq w.length ⟨hpos, hwC⟩]
    · simp [FPS.char_coeff_not_mem hwC]
  · intro hnot
    exact absurd hmem hnot

theorem evalB_char_eval_ge {C : Set (List AB)} (hC : IsMaximalCode C) (hCfin : C.Finite)
    {y : ℝ} (hy : 0 < y) :
    ∃ m : ℕ, 1 ≤ m ∧ List.replicate m AB.b ∈ C ∧
      1 + y ^ m ≤ (evalB (FPS.isPoly_char_of_finite (R := ℤ) hCfin)).eval y := by
  obtain ⟨n, ⟨hn1, hnC⟩, _⟩ := exists_unique_pure_power hC hCfin AB.a
  obtain ⟨m, ⟨hm1, hmC⟩, _⟩ := exists_unique_pure_power hC hCfin AB.b
  refine ⟨m, hm1, hmC, ?_⟩
  let hCp := FPS.isPoly_char_of_finite (R := ℤ) hCfin
  have hmem_a : List.replicate n AB.a ∈ FPS.suppFinset hCp :=
    (FPS.mem_suppFinset hCp).mpr (by simp [FPS.char_coeff_mem hnC])
  have hmem_b : List.replicate m AB.b ∈ FPS.suppFinset hCp :=
    (FPS.mem_suppFinset hCp).mpr (by simp [FPS.char_coeff_mem hmC])
  have hne_ab : List.replicate n AB.a ≠ List.replicate m AB.b := by
    intro h
    have := congrArg List.head? h
    cases n with
    | zero => omega
    | succ n' =>
      cases m with
      | zero => omega
      | succ m' => simp [List.replicate_succ] at this
  rw [evalB, Polynomial.eval_finsetSum]
  have hsplit : (∑ w ∈ FPS.suppFinset hCp,
      (Polynomial.C ((FPS.char C : FPS AB ℤ).coeff w : ℝ) * Polynomial.X ^ bCount w).eval y) ≥
      (Polynomial.C ((FPS.char C : FPS AB ℤ).coeff (List.replicate n AB.a) : ℝ) *
        Polynomial.X ^ bCount (List.replicate n AB.a)).eval y +
      (Polynomial.C ((FPS.char C : FPS AB ℤ).coeff (List.replicate m AB.b) : ℝ) *
        Polynomial.X ^ bCount (List.replicate m AB.b)).eval y := by
    have hnonneg : ∀ w ∈ FPS.suppFinset hCp,
        0 ≤ (Polynomial.C ((FPS.char C : FPS AB ℤ).coeff w : ℝ) * Polynomial.X ^ bCount w).eval y := by
      intro w _
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      refine mul_nonneg ?_ (pow_nonneg (le_of_lt hy) _)
      rw [FPS.char_coeff]
      split_ifs <;> norm_num
    have hle := Finset.sum_le_sum_of_subset_of_nonneg
      (show {List.replicate n AB.a, List.replicate m AB.b} ⊆ FPS.suppFinset hCp by
        intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl <;> assumption)
      (fun w hw _ => hnonneg w hw)
    rw [Finset.sum_pair hne_ab] at hle
    exact hle
  simp only [FPS.char_coeff_mem hnC, FPS.char_coeff_mem hmC, Int.cast_one, map_one, one_mul,
    bCount_replicate_a, pow_zero, bCount_replicate_b, Polynomial.eval_one,
    Polynomial.eval_pow, Polynomial.eval_X] at hsplit
  exact hsplit

end Evaluations

section TopLayer

private theorem polynomial_continuous (p : Polynomial ℝ) : Continuous (fun x : ℝ => p.eval x) := by
  have h : (fun x : ℝ => p.eval x) =
      fun x : ℝ => ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * x ^ i := by
    funext x
    exact Polynomial.eval_eq_sum_range x
  rw [h]
  exact continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_pow i)

private theorem exists_pos_eval_neg_of_coeff_neg {p : Polynomial ℝ} {d : ℕ}
    (hdeg : ∀ k, d < k → p.coeff k = 0) (hcoeff : p.coeff d < 0) :
    ∃ y : ℝ, 0 < y ∧ p.eval y < 0 := by
  have hsum : ∀ y : ℝ, p.eval y = (∑ k ∈ Finset.range d, p.coeff k * y ^ k) + p.coeff d * y ^ d := by
    intro y
    rw [Polynomial.eval_eq_sum_range]
    have hle : p.natDegree ≤ d :=
      Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => hdeg k hk
    have hsub : Finset.range (p.natDegree + 1) ⊆ Finset.range (d + 1) :=
      Finset.range_mono (Nat.succ_le_succ hle)
    rw [Finset.sum_subset hsub (fun k _ hk => by
      have hk_gt : p.natDegree < k := by
        rw [Finset.mem_range] at hk
        omega
      simp [Polynomial.coeff_eq_zero_of_natDegree_lt hk_gt])]
    rw [Finset.sum_range_succ]
  cases d with
  | zero =>
    refine ⟨1, zero_lt_one, ?_⟩
    simpa [hsum] using hcoeff
  | succ d' =>
    let M : ℝ := ∑ k ∈ Finset.range (d' + 1), |p.coeff k|
    have hM_nonneg : 0 ≤ M := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hneg_pos : 0 < -p.coeff (d' + 1) := neg_pos.mpr hcoeff
    let y : ℝ := 1 + M / (-p.coeff (d' + 1))
    have hy_ge_one : 1 ≤ y :=
      le_add_of_nonneg_right (div_nonneg hM_nonneg (le_of_lt hneg_pos))
    have hy_pos : 0 < y := lt_of_lt_of_le zero_lt_one hy_ge_one
    refine ⟨y, hy_pos, ?_⟩
    rw [hsum y]
    have hbound : ∑ k ∈ Finset.range (d' + 1), p.coeff k * y ^ k ≤ M * y ^ d' := by
      calc
        ∑ k ∈ Finset.range (d' + 1), p.coeff k * y ^ k
            ≤ ∑ k ∈ Finset.range (d' + 1), |p.coeff k| * y ^ d' := by
          refine Finset.sum_le_sum fun k hk => ?_
          rw [Finset.mem_range] at hk
          have hk_le : k ≤ d' := by omega
          calc
            p.coeff k * y ^ k ≤ |p.coeff k| * y ^ k :=
              mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg (le_of_lt hy_pos) _)
            _ ≤ |p.coeff k| * y ^ d' :=
              mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hy_ge_one hk_le) (abs_nonneg _)
        _ = M * y ^ d' := by rw [← Finset.sum_mul]
    have hM_lt : M < y * (-p.coeff (d' + 1)) := by
      have hMeq : M = (y - 1) * (-p.coeff (d' + 1)) := by
        dsimp [y]
        rw [add_sub_cancel_left, div_mul_cancel₀ _ (ne_of_gt hneg_pos)]
      have hy_gt : y - 1 < y := by linarith
      nlinarith
    have hpow_pos : 0 < y ^ d' := pow_pos hy_pos d'
    have hmul_lt : M * y ^ d' < y * (-p.coeff (d' + 1)) * y ^ d' :=
      mul_lt_mul_of_pos_right hM_lt hpow_pos
    have hpow_succ : y * (-p.coeff (d' + 1)) * y ^ d' = -(p.coeff (d' + 1) * y ^ (d' + 1)) := by
      rw [pow_succ']
      ring
    linarith

theorem bLayer_top_eq {C : Set (List AB)} (_hCfin : C.Finite)
    {P Q : FPS AB ℤ} (hPp : P.IsPoly) (hQp : Q.IsPoly)
    (heq : FPS.char C - 1 = P * (FPS.alpha AB - 1) * Q) :
    bLayer (FPS.char C) (bDeg P + bDeg Q + 1) =
      bLayer P (bDeg P) * FPS.single [AB.b] 1 * bLayer Q (bDeg Q) ∧
    ∀ k : ℕ, bDeg P + bDeg Q + 1 < k → bLayer (FPS.char C) k = 0 := by
  have hA1p : (FPS.alpha AB - 1 : FPS AB ℤ).IsPoly :=
    FPS.isPoly_alpha.sub FPS.isPoly_one
  have hPA1p : (P * (FPS.alpha AB - 1)).IsPoly := hPp.mul hA1p
  have hPA1_deg : bDeg (P * (FPS.alpha AB - 1)) ≤ bDeg P + 1 :=
    (bDeg_mul_le hPp hA1p).trans (Nat.add_le_add_left bDeg_alpha_sub_one _)
  constructor
  · have hpos : 0 < bDeg P + bDeg Q + 1 := by omega
    have hsub : bLayer (FPS.char C) (bDeg P + bDeg Q + 1) =
        bLayer (FPS.char C - 1) (bDeg P + bDeg Q + 1) := by
      rw [bLayer_sub, bLayer_one_pos hpos, sub_zero]
    rw [hsub, heq]
    have hidx : bDeg P + bDeg Q + 1 = (bDeg P + 1) + bDeg Q := by omega
    rw [hidx, bLayer_top_mul hPA1p hQp hPA1_deg le_rfl,
      bLayer_top_mul hPp hA1p le_rfl bDeg_alpha_sub_one,
      bLayer_alpha_sub_one_one]
  · intro k hk
    have hpos : 0 < k := by omega
    have hsub : bLayer (FPS.char C) k = bLayer (FPS.char C - 1) k := by
      rw [bLayer_sub, bLayer_one_pos hpos, sub_zero]
    rw [hsub, heq]
    exact bLayer_mul_eq_zero_of_gt hPA1p hQp hPA1_deg le_rfl (by omega)

theorem top_layer_nonneg {C : Set (List AB)} (hC : IsMaximalCode C) (hCfin : C.Finite)
    {P Q : FPS AB ℤ} (hPp : P.IsPoly) (hQp : Q.IsPoly)
    (hP0 : P.coeff [] = 1) (hQ0 : Q.coeff [] = 1)
    (heq : FPS.char C - 1 = P * (FPS.alpha AB - 1) * Q) :
    (∀ u : List AB, (bLayer P (bDeg P)).coeff u = 0 ∨ (bLayer P (bDeg P)).coeff u = 1) ∧
    (∀ v : List AB, (bLayer Q (bDeg Q)).coeff v = 0 ∨ (bLayer Q (bDeg Q)).coeff v = 1) := by
  have hPne : P ≠ 0 := fun h => by
    have := congrArg (fun F : FPS AB ℤ => F.coeff []) h
    simp [hP0] at this
  have hQne : Q ≠ 0 := fun h => by
    have := congrArg (fun F : FPS AB ℤ => F.coeff []) h
    simp [hQ0] at this
  have hPtop_ne : bLayer P (bDeg P) ≠ 0 := bLayer_bDeg_ne_zero hPp hPne
  have hQtop_ne : bLayer Q (bDeg Q) ≠ 0 := bLayer_bDeg_ne_zero hQp hQne
  have hex_u : ∃ u₀ : List AB, bCount u₀ = bDeg P ∧ P.coeff u₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hPtop_ne
    ext u
    rw [bLayer_coeff, zero_coeff]
    split_ifs with hu
    · exact hall u hu
    · rfl
  have hex_v : ∃ v₀ : List AB, bCount v₀ = bDeg Q ∧ Q.coeff v₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hQtop_ne
    ext v
    rw [bLayer_coeff, zero_coeff]
    split_ifs with hv
    · exact hall v hv
    · rfl
  rcases hex_u with ⟨u₀, hu₀_b, hu₀_c⟩
  rcases hex_v with ⟨v₀, hv₀_b, hv₀_c⟩
  have htop_eq := (bLayer_top_eq hCfin hPp hQp heq).1
  have hprod_char : ∀ u v : List AB, bCount u = bDeg P → bCount v = bDeg Q →
      P.coeff u * Q.coeff v = (FPS.char C : FPS AB ℤ).coeff (u ++ [AB.b] ++ v) := by
    intro u v hu hv
    rw [← bLayer_top_single_b_mul_coeff P Q (bDeg P) (bDeg Q) hu hv, ← htop_eq, bLayer_coeff]
    have hbw : bCount (u ++ [AB.b] ++ v) = bDeg P + bDeg Q + 1 := by simp [hu, hv]; omega
    rw [ite_eq_left hbw]
  have hprod_01 : ∀ u v : List AB, bCount u = bDeg P → bCount v = bDeg Q →
      P.coeff u * Q.coeff v = 0 ∨ P.coeff u * Q.coeff v = 1 := by
    intro u v hu hv
    rw [hprod_char u v hu hv, FPS.char_coeff]
    split_ifs <;> simp
  have h0_eq_1 : P.coeff u₀ * Q.coeff v₀ = 1 := by
    rcases hprod_01 u₀ v₀ hu₀_b hv₀_b with h0 | h1
    · exact absurd h0 (mul_ne_zero hu₀_c hv₀_c)
    · exact h1
  let σ : ℤ := P.coeff u₀
  have hσ_pm : σ = 1 ∨ σ = -1 := by
    have hsq : P.coeff u₀ = 1 ∧ Q.coeff v₀ = 1 ∨ P.coeff u₀ = -1 ∧ Q.coeff v₀ = -1 :=
      Int.mul_eq_one_iff_eq_one_or_neg_one.mp h0_eq_1
    rcases hsq with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact Or.inl h1
    · exact Or.inr h1
  have hQv0 : Q.coeff v₀ = σ := by
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp h0_eq_1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · dsimp [σ]; rw [h1, h2]
    · dsimp [σ]; rw [h1, h2]
  have hP_0σ : ∀ u : List AB, bCount u = bDeg P → P.coeff u = 0 ∨ P.coeff u = σ := by
    intro u hu
    rcases hprod_01 u v₀ hu hv₀_b with h0 | h1
    · rw [hQv0] at h0
      have hσ_ne : σ ≠ 0 := by rcases hσ_pm with h | h <;> simp [h]
      exact Or.inl (eq_zero_of_ne_zero_of_mul_right_eq_zero hσ_ne h0)
    · rw [hQv0] at h1
      rcases hσ_pm with hσ | hσ <;> rw [hσ] at h1 ⊢ <;> omega
  have hQ_0σ : ∀ v : List AB, bCount v = bDeg Q → Q.coeff v = 0 ∨ Q.coeff v = σ := by
    intro v hv
    rcases hprod_01 u₀ v hu₀_b hv with h0 | h1
    · have hσ_ne : σ ≠ 0 := by rcases hσ_pm with h | h <;> simp [h]
      exact Or.inl (eq_zero_of_ne_zero_of_mul_left_eq_zero hσ_ne h0)
    · change σ * Q.coeff v = 1 at h1
      rcases hσ_pm with hσ | hσ <;> rw [hσ] at h1 ⊢ <;> omega
  have hA_eq : ∀ x : ℝ, 0 ≤ x →
      (evalA hPp).eval x * (evalA hQp).eval x > 0 := by
    obtain ⟨n, hn1, _, hcharA⟩ := evalA_char_eq hC hCfin
    have hCp := FPS.isPoly_char_of_finite (R := ℤ) hCfin
    have hA1p : (FPS.alpha AB - 1 : FPS AB ℤ).IsPoly := FPS.isPoly_alpha.sub FPS.isPoly_one
    have hevalA_poly : Polynomial.X ^ n - 1 =
        evalA hPp * ((Polynomial.X - 1) * evalA hQp) := by
      calc
        Polynomial.X ^ n - 1
            = evalA hCp - evalA (FPS.isPoly_one (A := AB) (R := ℤ)) := by rw [hcharA, evalA_one]
        _ = evalA (hCp.sub FPS.isPoly_one) := (evalA_sub hCp FPS.isPoly_one).symm
        _ = evalA ((hPp.mul hA1p).mul hQp) := evalA_congr _ _ heq
        _ = evalA (hPp.mul hA1p) * evalA hQp := evalA_mul _ _
        _ = (evalA hPp * evalA hA1p) * evalA hQp := by rw [evalA_mul]
        _ = evalA hPp * ((evalA FPS.isPoly_alpha - evalA FPS.isPoly_one) * evalA hQp) := by
          rw [evalA_sub, mul_assoc]
        _ = evalA hPp * ((Polynomial.X - 1) * evalA hQp) := by rw [evalA_alpha, evalA_one]
    have hgeom : (Polynomial.X - 1 : Polynomial ℝ) * (evalA hPp * evalA hQp) =
        (Polynomial.X - 1 : Polynomial ℝ) * ∑ k ∈ Finset.range n, Polynomial.X ^ k := by
      have hX : ∀ m : ℕ, (Polynomial.X - 1 : Polynomial ℝ) * ∑ k ∈ Finset.range m, Polynomial.X ^ k =
          Polynomial.X ^ m - 1 := by
        intro m
        induction m with
        | zero => simp
        | succ m ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring
      rw [hX n, hevalA_poly]
      ring
    have hX1_ne : (Polynomial.X - 1 : Polynomial ℝ) ≠ 0 := by
      intro h0
      have := congrArg (fun p : Polynomial ℝ => p.coeff 1) h0
      simp [Polynomial.coeff_one] at this
    have hPQ_A : evalA hPp * evalA hQp = ∑ k ∈ Finset.range n, Polynomial.X ^ k :=
      mul_left_cancel₀ hX1_ne hgeom
    intro x hx
    have heval := congrArg (Polynomial.eval x) hPQ_A
    simp only [Polynomial.eval_mul, Polynomial.eval_finsetSum, Polynomial.eval_pow,
      Polynomial.eval_X] at heval
    rw [heval]
    have h0mem : 0 ∈ Finset.range n := Finset.mem_range.mpr (by omega)
    have hle : x ^ 0 ≤ ∑ k ∈ Finset.range n, x ^ k :=
      Finset.single_le_sum (fun k _ => pow_nonneg hx k) h0mem
    linarith [pow_zero x]
  have hPA_pos : ∀ x : ℝ, 0 ≤ x → 0 < (evalA hPp).eval x := by
    intro x hx
    by_contra hle
    push Not at hle
    have h0 : (evalA hPp).eval 0 = 1 := by rw [evalA_eval_zero, hP0]; norm_num
    have hmem : (0 : ℝ) ∈ Set.Icc ((evalA hPp).eval x) ((evalA hPp).eval 0) :=
      ⟨hle, by linarith⟩
    obtain ⟨c, hc, hce⟩ := intermediate_value_Icc' hx (polynomial_continuous (evalA hPp)).continuousOn hmem
    have hprod := hA_eq c hc.1
    dsimp only at hce
    rw [hce, zero_mul] at hprod
    exact lt_irrefl 0 hprod
  have hPB0_pos : 0 < (evalB hPp).eval 0 := by
    rw [evalB_eval_zero]
    exact hPA_pos 1 zero_le_one
  have hPB_pos : ∀ y : ℝ, 0 ≤ y → 0 < (evalB hPp).eval y := by
    have hCp := FPS.isPoly_char_of_finite (R := ℤ) hCfin
    have hA1p : (FPS.alpha AB - 1 : FPS AB ℤ).IsPoly := FPS.isPoly_alpha.sub FPS.isPoly_one
    have hevalB_poly : evalB hCp - 1 = evalB hPp * Polynomial.X * evalB hQp := by
      calc
        evalB hCp - 1
            = evalB hCp - evalB (FPS.isPoly_one (A := AB) (R := ℤ)) := by rw [evalB_one]
        _ = evalB (hCp.sub FPS.isPoly_one) := (evalB_sub hCp FPS.isPoly_one).symm
        _ = evalB ((hPp.mul hA1p).mul hQp) := evalB_congr _ _ heq
        _ = evalB (hPp.mul hA1p) * evalB hQp := evalB_mul _ _
        _ = (evalB hPp * evalB hA1p) * evalB hQp := by rw [evalB_mul]
        _ = evalB hPp * (evalB FPS.isPoly_alpha - evalB FPS.isPoly_one) * evalB hQp := by
          rw [evalB_sub]
        _ = evalB hPp * Polynomial.X * evalB hQp := by
          rw [evalB_alpha, evalB_one]; ring
    have hB_prod_pos : ∀ y : ℝ, 0 < y → (evalB hPp).eval y * (evalB hQp).eval y > 0 := by
      intro y hy
      obtain ⟨m, hm1, _, hcharB⟩ := evalB_char_eval_ge hC hCfin hy
      have heval := congrArg (Polynomial.eval y) hevalB_poly
      simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_X] at heval
      have hym : 0 < y ^ m := pow_pos hy m
      have hpos_prod : 0 < (evalB hPp).eval y * y * (evalB hQp).eval y := by linarith
      have hmul_pos : 0 < y * ((evalB hPp).eval y * (evalB hQp).eval y) := by linarith
      exact (pos_iff_pos_of_mul_pos hmul_pos).mp hy
    intro y hy
    by_contra hle
    push Not at hle
    have hmem : (0 : ℝ) ∈ Set.Icc ((evalB hPp).eval y) ((evalB hPp).eval 0) :=
      ⟨hle, le_of_lt hPB0_pos⟩
    obtain ⟨c, hc, hce⟩ := intermediate_value_Icc' hy (polynomial_continuous (evalB hPp)).continuousOn hmem
    rcases eq_or_lt_of_le hc.1 with rfl | hc_pos
    · linarith
    · have hprod := hB_prod_pos c hc_pos
      dsimp only at hce
      rw [hce, zero_mul] at hprod
      exact lt_irrefl 0 hprod
  have hσ_eq_one : σ = 1 := by
    rcases hσ_pm with h1 | hm1
    · exact h1
    · exfalso
      have hcoeff_neg : (evalB hPp).coeff (bDeg P) < 0 := by
        rw [evalB_coeff]
        have hu0_mem : u₀ ∈ (FPS.suppFinset hPp).filter (fun w => bCount w = bDeg P) := by
          rw [Finset.mem_filter, FPS.mem_suppFinset]
          exact ⟨hu₀_c, hu₀_b⟩
        have hnonpos : ∀ w ∈ (FPS.suppFinset hPp).filter (fun w => bCount w = bDeg P),
            (P.coeff w : ℝ) ≤ 0 := by
          intro w hw
          rw [Finset.mem_filter] at hw
          rcases hP_0σ w hw.2 with h0 | hσ
          · simp [h0]
          · rw [hσ, hm1]; norm_num
        have hle_single : -(P.coeff u₀ : ℝ) ≤
            ∑ w ∈ (FPS.suppFinset hPp).filter (fun w => bCount w = bDeg P), -(P.coeff w : ℝ) :=
          Finset.single_le_sum (fun w hw => neg_nonneg.mpr (hnonpos w hw)) hu0_mem
        rw [Finset.sum_neg_distrib] at hle_single
        have hu0_neg : (P.coeff u₀ : ℝ) = -1 := by
          have : P.coeff u₀ = -1 := by dsimp [σ] at hm1; exact hm1
          rw [this]; norm_num
        linarith
      obtain ⟨y, hy_pos, hy_neg⟩ :=
        exists_pos_eval_neg_of_coeff_neg (fun k hk => evalB_coeff_eq_zero_of_bDeg_lt hPp hk) hcoeff_neg
      linarith [hPB_pos y (le_of_lt hy_pos)]
  constructor
  · intro u
    rw [bLayer_coeff]
    split_ifs with hu
    · simpa [hσ_eq_one] using hP_0σ u hu
    · exact Or.inl rfl
  · intro v
    rw [bLayer_coeff]
    split_ifs with hv
    · simpa [hσ_eq_one] using hQ_0σ v hv
    · exact Or.inl rfl

theorem bDeg_sum_add_one_le {C : Set (List AB)} (_hC : IsMaximalCode C) (hCfin : C.Finite)
    {P Q : FPS AB ℤ} (hPp : P.IsPoly) (hQp : Q.IsPoly)
    (hP0 : P.coeff [] = 1) (hQ0 : Q.coeff [] = 1)
    (heq : FPS.char C - 1 = P * (FPS.alpha AB - 1) * Q)
    {cap : ℕ} (hcap : ∀ w ∈ C, bCount w ≤ cap) :
    bDeg P + bDeg Q + 1 ≤ cap := by
  have hPne : P ≠ 0 := fun h => by
    have := congrArg (fun F : FPS AB ℤ => F.coeff []) h
    simp [hP0] at this
  have hQne : Q ≠ 0 := fun h => by
    have := congrArg (fun F : FPS AB ℤ => F.coeff []) h
    simp [hQ0] at this
  have htop_eq := (bLayer_top_eq hCfin hPp hQp heq).1
  have hPtop : bLayer P (bDeg P) ≠ 0 := bLayer_bDeg_ne_zero hPp hPne
  have hQtop : bLayer Q (bDeg Q) ≠ 0 := bLayer_bDeg_ne_zero hQp hQne
  have hex_u : ∃ u : List AB, bCount u = bDeg P ∧ P.coeff u ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hPtop
    ext u
    rw [bLayer_coeff, zero_coeff]
    split_ifs with hu
    · exact hall u hu
    · rfl
  have hex_v : ∃ v : List AB, bCount v = bDeg Q ∧ Q.coeff v ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hQtop
    ext v
    rw [bLayer_coeff, zero_coeff]
    split_ifs with hv
    · exact hall v hv
    · rfl
  rcases hex_u with ⟨u, hu, huc⟩
  rcases hex_v with ⟨v, hv, hvc⟩
  have hmul_ne : (bLayer P (bDeg P) * FPS.single [AB.b] 1 * bLayer Q (bDeg Q)).coeff
      (u ++ [AB.b] ++ v) ≠ 0 := by
    rw [bLayer_top_single_b_mul_coeff P Q (bDeg P) (bDeg Q) hu hv]
    exact mul_ne_zero huc hvc
  rw [← htop_eq, bLayer_coeff] at hmul_ne
  have hbw : bCount (u ++ [AB.b] ++ v) = bDeg P + bDeg Q + 1 := by simp [hu, hv]; omega
  rw [ite_eq_left hbw] at hmul_ne
  have hmem : u ++ [AB.b] ++ v ∈ C := by
    by_contra hnot
    exact hmul_ne (FPS.char_coeff_not_mem hnot)
  rw [← hbw]
  exact hcap _ hmem

end TopLayer

section ZeroLayerAndTriangle

private theorem coeff_mul_replicate_b_of_bDeg_zero {P Q : FPS AB ℤ}
    (hPp : P.IsPoly) (hd0 : bDeg P = 0) (w : List AB) (k : ℕ) :
    (P * Q).coeff (List.replicate k AB.a ++ [AB.b] ++ w) =
      ∑ j ∈ Finset.range (k + 1),
        P.coeff (List.replicate j AB.a) * Q.coeff (List.replicate (k - j) AB.a ++ [AB.b] ++ w) := by
  let z := List.replicate k AB.a ++ [AB.b] ++ w
  rw [mul_coeff, Fin.sum_univ_eq_sum_range (fun i => P.coeff (z.take i) * Q.coeff (z.drop i))]
  have hlen : z.length = k + 1 + w.length := by dsimp [z]; simp; omega
  rw [hlen]
  have hsub : Finset.range (k + 1) ⊆ Finset.range (k + 1 + w.length + 1) :=
    Finset.range_mono (by omega)
  rw [← Finset.sum_subset hsub (fun j hj hnot => by
    rw [Finset.mem_range] at hj hnot
    have htake : bDeg P < bCount (z.take j) := by
      rw [hd0]
      have htake_pref : List.replicate k AB.a ++ [AB.b] <+: z.take j := by
        refine ⟨w.take (j - (k + 1)), ?_⟩
        dsimp [z]
        have hlen1 : (List.replicate k AB.a ++ [AB.b]).length = k + 1 := by simp
        have htake1 : (List.replicate k AB.a ++ [AB.b]).take j = List.replicate k AB.a ++ [AB.b] :=
          List.take_of_length_le (by rw [hlen1]; omega)
        rw [List.take_append, htake1, hlen1]
      rcases htake_pref with ⟨s, hs⟩
      rw [← hs]
      simp
    rw [coeff_eq_zero_of_bDeg_lt hPp htake, zero_mul])]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  have hjk : j ≤ k := by omega
  have htake : z.take j = List.replicate j AB.a := by
    dsimp [z]
    rw [List.append_assoc, List.take_append_of_le_length (by simp; omega),
      List.take_replicate, Nat.min_eq_left hjk]
  have hdrop : z.drop j = List.replicate (k - j) AB.a ++ [AB.b] ++ w := by
    dsimp [z]
    rw [List.append_assoc, List.drop_append_of_le_length (by simp; omega),
      List.drop_replicate, List.append_assoc]
  rw [htake, hdrop]

private theorem coeff_mul_single_a_mul_of_bDeg_zero {P Q : FPS AB ℤ}
    (hPp : P.IsPoly) (hd0 : bDeg P = 0) (w : List AB) (k : ℕ) :
    (P * (FPS.single [AB.a] 1 * Q)).coeff (List.replicate k AB.a ++ [AB.b] ++ w) =
      ∑ j ∈ Finset.range k,
        P.coeff (List.replicate j AB.a) * Q.coeff (List.replicate (k - 1 - j) AB.a ++ [AB.b] ++ w) := by
  rw [coeff_mul_replicate_b_of_bDeg_zero hPp hd0 w k]
  rw [Finset.sum_range_succ]
  have hlast : P.coeff (List.replicate k AB.a) *
      (FPS.single [AB.a] 1 * Q).coeff (List.replicate (k - k) AB.a ++ [AB.b] ++ w) = 0 := by
    rw [Nat.sub_self, List.replicate_zero, List.nil_append, List.singleton_append,
      FPS.single_singleton_mul_cons]
    simp
  rw [hlast, add_zero]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  have hksub : k - j = (k - 1 - j) + 1 := by omega
  rw [hksub, List.replicate_succ, List.cons_append, List.cons_append, FPS.single_singleton_mul_cons]
  simp

private theorem coeff_mul_single_b_mul_of_bDeg_zero {P Q : FPS AB ℤ}
    (hPp : P.IsPoly) (hd0 : bDeg P = 0) (w : List AB) (k : ℕ) :
    (P * (FPS.single [AB.b] 1 * Q)).coeff (List.replicate k AB.a ++ [AB.b] ++ w) =
      P.coeff (List.replicate k AB.a) * Q.coeff w := by
  rw [coeff_mul_replicate_b_of_bDeg_zero hPp hd0 w k]
  rw [Finset.sum_range_succ]
  have hinit : ∑ j ∈ Finset.range k,
      P.coeff (List.replicate j AB.a) *
        (FPS.single [AB.b] 1 * Q).coeff (List.replicate (k - j) AB.a ++ [AB.b] ++ w) = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [Finset.mem_range] at hj
    have hksub : k - j = (k - 1 - j) + 1 := by omega
    rw [hksub, List.replicate_succ, List.cons_append, List.cons_append, FPS.single_singleton_mul_cons]
    simp
  rw [hinit, zero_add, Nat.sub_self, List.replicate_zero, List.nil_append, List.singleton_append,
    FPS.single_singleton_mul_cons]
  simp

theorem nonneg_of_bDeg_left_zero {C : Set (List AB)} (hC : IsMaximalCode C) (hCfin : C.Finite)
    {P Q : FPS AB ℤ} (hPp : P.IsPoly) (hQp : Q.IsPoly)
    (hP0 : P.coeff [] = 1) (hQ0 : Q.coeff [] = 1)
    (heq : FPS.char C - 1 = P * (FPS.alpha AB - 1) * Q)
    (hd0 : bDeg P = 0) :
    (∀ u : List AB, 0 ≤ P.coeff u) ∧ (∀ w : List AB, 0 ≤ Q.coeff w) := by
  have htop := (top_layer_nonneg hC hCfin hPp hQp hP0 hQ0 heq).1
  have hPeq : P = bLayer P 0 := by
    have hs := sum_bLayer_eq hPp
    rw [hd0, Finset.sum_range_one] at hs
    exact hs
  have hPnn : ∀ u : List AB, 0 ≤ P.coeff u := by
    intro u
    have hu := htop u
    rw [hd0] at hu
    have hcoeff : P.coeff u = (bLayer P 0).coeff u := congrArg (fun F : FPS AB ℤ => F.coeff u) hPeq
    rw [hcoeff]
    rcases hu with h0 | h1 <;> linarith
  refine ⟨hPnn, fun w => ?_⟩
  let M : ℕ := P.deg + Q.deg + 1
  let p : ℕ → ℤ := fun j => P.coeff (List.replicate j AB.a)
  let q : ℕ → ℤ := fun m => Q.coeff (List.replicate m AB.a ++ [AB.b] ++ w)
  have hstep : ∀ k : ℕ,
      (FPS.char C : FPS AB ℤ).coeff (List.replicate k AB.a ++ [AB.b] ++ w) =
        (∑ j ∈ Finset.range k, p j * q (k - 1 - j)) + p k * Q.coeff w -
          ∑ j ∈ Finset.range (k + 1), p j * q (k - j) := by
    intro k
    let z := List.replicate k AB.a ++ [AB.b] ++ w
    have hzne : z ≠ [] := by simp [z]
    have hlhs : (FPS.char C : FPS AB ℤ).coeff z = (FPS.char C - 1 : FPS AB ℤ).coeff z := by
      simp [hzne]
    rw [hlhs, heq, alpha_sub_one_eq, mul_sub, mul_one, mul_add, sub_mul, add_mul,
      sub_coeff, add_coeff]
    have h1 : (P * FPS.single [AB.a] 1 * Q).coeff z =
        ∑ j ∈ Finset.range k, p j * q (k - 1 - j) := by
      rw [mul_assoc]
      exact coeff_mul_single_a_mul_of_bDeg_zero hPp hd0 w k
    have h2 : (P * FPS.single [AB.b] 1 * Q).coeff z = p k * Q.coeff w := by
      rw [mul_assoc]
      exact coeff_mul_single_b_mul_of_bDeg_zero hPp hd0 w k
    have h3 : (P * Q).coeff z = ∑ j ∈ Finset.range (k + 1), p j * q (k - j) :=
      coeff_mul_replicate_b_of_bDeg_zero hPp hd0 w k
    rw [h1, h2, h3]
  have hsum : ∑ k ∈ Finset.range (M + 1),
      (FPS.char C : FPS AB ℤ).coeff (List.replicate k AB.a ++ [AB.b] ++ w) =
      (∑ k ∈ Finset.range (M + 1), p k) * Q.coeff w -
        ∑ j ∈ Finset.range (M + 1), p j * q (M - j) := by
    simp_rw [hstep]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have htele1 : ∑ k ∈ Finset.range (M + 1), ∑ j ∈ Finset.range k, p j * q (k - 1 - j) =
        ∑ k ∈ Finset.range M, ∑ j ∈ Finset.range (k + 1), p j * q (k - j) := by
      rw [Finset.sum_range_succ']
      simp
    have htele2 : ∑ k ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (k + 1), p j * q (k - j) =
        (∑ k ∈ Finset.range M, ∑ j ∈ Finset.range (k + 1), p j * q (k - j)) +
          ∑ j ∈ Finset.range (M + 1), p j * q (M - j) :=
      Finset.sum_range_succ _ M
    rw [htele1, htele2, ← Finset.sum_mul]
    ring
  have htail : ∑ j ∈ Finset.range (M + 1), p j * q (M - j) = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [Finset.mem_range] at hj
    by_cases hjP : P.deg < j
    · have hp0 : p j = 0 := FPS.coeff_eq_zero_of_deg_lt hPp (by simpa using hjP)
      simp [hp0]
    · have hqdeg : Q.deg < (List.replicate (M - j) AB.a ++ [AB.b] ++ w).length := by
        simp only [List.length_append, List.length_replicate, List.length_singleton]
        omega
      have hq0 : q (M - j) = 0 := FPS.coeff_eq_zero_of_deg_lt hQp hqdeg
      simp [hq0]
  rw [htail, sub_zero] at hsum
  have hlhs_nonneg : 0 ≤ ∑ k ∈ Finset.range (M + 1),
      (FPS.char C : FPS AB ℤ).coeff (List.replicate k AB.a ++ [AB.b] ++ w) := by
    refine Finset.sum_nonneg fun k _ => ?_
    rw [FPS.char_coeff]
    split_ifs <;> norm_num
  have hpsum_ge : 1 ≤ ∑ k ∈ Finset.range (M + 1), p k := by
    have h0mem : 0 ∈ Finset.range (M + 1) := Finset.mem_range.mpr (by omega)
    have hle := Finset.single_le_sum (fun k _ => hPnn (List.replicate k AB.a)) h0mem
    simpa [p, hP0] using hle
  rw [hsum] at hlhs_nonneg
  nlinarith

/-- Word-reversal involution on `FPS AB ℤ`. -/
def fpsReverse (F : FPS AB ℤ) : FPS AB ℤ :=
  ⟨fun w => F.coeff w.reverse⟩

@[simp]
theorem fpsReverse_coeff (F : FPS AB ℤ) (w : List AB) :
    (fpsReverse F).coeff w = F.coeff w.reverse := rfl

@[simp]
theorem fpsReverse_reverse (F : FPS AB ℤ) : fpsReverse (fpsReverse F) = F := by
  ext w; simp

@[simp]
theorem fpsReverse_one : fpsReverse (1 : FPS AB ℤ) = 1 := by
  ext w
  by_cases hw : w = []
  · subst hw; simp
  · have hrev : w.reverse ≠ [] := by simpa using hw
    simp [hw, hrev]

@[simp]
theorem fpsReverse_alpha : fpsReverse (FPS.alpha AB : FPS AB ℤ) = FPS.alpha AB := by
  ext w
  simp [FPS.alpha_coeff]

@[simp]
theorem fpsReverse_sub (F G : FPS AB ℤ) :
    fpsReverse (F - G) = fpsReverse F - fpsReverse G := by
  ext w; simp

theorem fpsReverse_mul (F G : FPS AB ℤ) :
    fpsReverse (F * G) = fpsReverse G * fpsReverse F := by
  ext w
  rw [fpsReverse_coeff, mul_coeff, mul_coeff]
  rw [List.length_reverse]
  refine Finset.sum_nbij' (fun i : Fin (w.length + 1) => i.rev) (fun j : Fin (w.length + 1) => j.rev)
    (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _)
    (fun i _ => Fin.rev_rev i) (fun j _ => Fin.rev_rev j) ?_
  intro i _
  have hi : i.val ≤ w.length := Nat.lt_succ_iff.mp i.isLt
  have htake : w.reverse.take i.val = (w.drop (w.length - i.val)).reverse := by
    rw [List.take_reverse]
  have hdrop : w.reverse.drop i.val = (w.take (w.length - i.val)).reverse := by
    rw [List.drop_reverse]
  have hsub : w.length + 1 - (i.val + 1) = w.length - i.val := by omega
  simp only [Fin.val_rev, fpsReverse_coeff, htake, hdrop, hsub, mul_comm]

theorem fpsReverse_isPoly {F : FPS AB ℤ} (hF : F.IsPoly) : (fpsReverse F).IsPoly := by
  refine (hF.preimage List.reverse_injective.injOn).subset ?_
  intro w hw
  exact hw

theorem bDeg_fpsReverse (F : FPS AB ℤ) : bDeg (fpsReverse F) = bDeg F := by
  classical
  by_cases hF : F.IsPoly
  · have hrev : (fpsReverse F).IsPoly := fpsReverse_isPoly hF
    rw [bDeg, dite_eq_left hrev, bDeg, dite_eq_left hF]
    apply le_antisymm
    · refine Finset.sup_le fun w hw => ?_
      have hw' : w.reverse ∈ hF.toFinset := hF.mem_toFinset.mpr (hrev.mem_toFinset.mp hw)
      have hle := Finset.le_sup (f := bCount) hw'
      simpa using hle
    · refine Finset.sup_le fun w hw => ?_
      have hw' : w.reverse ∈ hrev.toFinset := hrev.mem_toFinset.mpr (by simpa using hF.mem_toFinset.mp hw)
      have hle := Finset.le_sup (f := bCount) hw'
      simpa using hle
  · have hrev : ¬ (fpsReverse F).IsPoly := fun h => by
      have := fpsReverse_isPoly h
      rw [fpsReverse_reverse] at this
      exact hF this
    rw [bDeg, dite_eq_right hrev, bDeg, dite_eq_right hF]

private theorem flatten_reverse_map_reverse (ws : List (List AB)) :
    (ws.reverse.map List.reverse).flatten = ws.flatten.reverse := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
    rw [List.reverse_cons, List.map_append, List.flatten_append, ih]
    simp

private theorem isMaximalCode_reverse_preimage {C : Set (List AB)} (hC : IsMaximalCode C) :
    IsMaximalCode (List.reverse ⁻¹' C) := by
  have hcode : IsCode (List.reverse ⁻¹' C) := by
    refine ⟨fun x hx hnil => hC.isCode.ne_nil (by simpa [hnil] using hx) rfl, ?_⟩
    intro ws₁ ws₂ h₁ h₂ heq
    have hflat : (ws₁.reverse.map List.reverse).flatten =
        (ws₂.reverse.map List.reverse).flatten := by
      rw [flatten_reverse_map_reverse, flatten_reverse_map_reverse, heq]
    have h1' : ∀ x ∈ ws₁.reverse.map List.reverse, x ∈ C := by
      intro x hx
      rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
      exact h₁ y (List.mem_reverse.mp hy)
    have h2' : ∀ x ∈ ws₂.reverse.map List.reverse, x ∈ C := by
      intro x hx
      rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
      exact h₂ y (List.mem_reverse.mp hy)
    have hmap := hC.isCode.unique h1' h2' hflat
    have hrev_eq : ws₁.reverse = ws₂.reverse :=
      List.map_injective_iff.mpr List.reverse_injective hmap
    exact List.reverse_injective hrev_eq
  refine ⟨hcode, fun D hD hsub => ?_⟩
  have hD_rev : IsCode (List.reverse ⁻¹' D) := by
    refine ⟨fun x hx hnil => hD.ne_nil (by simpa [hnil] using hx) rfl, ?_⟩
    intro ws₁ ws₂ h₁ h₂ heq
    have hflat : (ws₁.reverse.map List.reverse).flatten =
        (ws₂.reverse.map List.reverse).flatten := by
      rw [flatten_reverse_map_reverse, flatten_reverse_map_reverse, heq]
    have h1' : ∀ x ∈ ws₁.reverse.map List.reverse, x ∈ D := by
      intro x hx
      rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
      exact h₁ y (List.mem_reverse.mp hy)
    have h2' : ∀ x ∈ ws₂.reverse.map List.reverse, x ∈ D := by
      intro x hx
      rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
      exact h₂ y (List.mem_reverse.mp hy)
    have hmap := hD.unique h1' h2' hflat
    exact List.reverse_injective (List.map_injective_iff.mpr List.reverse_injective hmap)
  have hC_sub : C ⊆ List.reverse ⁻¹' D := fun x hx => hsub (by simpa using hx)
  have hEq : List.reverse ⁻¹' D = C := hC.2 _ hD_rev hC_sub
  ext w
  have := congrArg (fun S : Set (List AB) => w.reverse ∈ S) hEq
  simpa using this

theorem nonneg_of_bDeg_right_zero {C : Set (List AB)} (hC : IsMaximalCode C) (hCfin : C.Finite)
    {P Q : FPS AB ℤ} (hPp : P.IsPoly) (hQp : Q.IsPoly)
    (hP0 : P.coeff [] = 1) (hQ0 : Q.coeff [] = 1)
    (heq : FPS.char C - 1 = P * (FPS.alpha AB - 1) * Q)
    (he0 : bDeg Q = 0) :
    (∀ u : List AB, 0 ≤ P.coeff u) ∧ (∀ w : List AB, 0 ≤ Q.coeff w) := by
  let C' : Set (List AB) := List.reverse ⁻¹' C
  have hC' : IsMaximalCode C' := isMaximalCode_reverse_preimage hC
  have hC'fin : C'.Finite := hCfin.preimage List.reverse_injective.injOn
  have hchar_rev : fpsReverse (FPS.char C : FPS AB ℤ) = FPS.char C' := by
    classical
    ext w
    rw [fpsReverse_coeff, FPS.char_coeff, FPS.char_coeff]
    rfl
  have heq' : (FPS.char C' : FPS AB ℤ) - 1 =
      fpsReverse Q * (FPS.alpha AB - 1) * fpsReverse P := by
    calc
      (FPS.char C' : FPS AB ℤ) - 1
          = fpsReverse ((FPS.char C : FPS AB ℤ) - 1) := by rw [← hchar_rev, fpsReverse_sub, fpsReverse_one]
      _ = fpsReverse (P * (FPS.alpha AB - 1) * Q) := by rw [heq]
      _ = fpsReverse Q * fpsReverse (P * (FPS.alpha AB - 1)) := fpsReverse_mul _ _
      _ = fpsReverse Q * (fpsReverse (FPS.alpha AB - 1) * fpsReverse P) := by rw [fpsReverse_mul]
      _ = fpsReverse Q * (FPS.alpha AB - 1) * fpsReverse P := by
        rw [fpsReverse_sub, fpsReverse_alpha, fpsReverse_one, mul_assoc]
  have hres := nonneg_of_bDeg_left_zero hC' hC'fin (fpsReverse_isPoly hQp) (fpsReverse_isPoly hPp)
    (by simpa using hQ0) (by simpa using hP0) heq' (by rw [bDeg_fpsReverse, he0])
  refine ⟨fun u => ?_, fun w => ?_⟩
  · simpa using hres.2 u.reverse
  · simpa using hres.1 w.reverse

/-- Length-specialization `AB.a ↦ X, AB.b ↦ X` into `Polynomial ℤ`. -/
noncomputable def lenPoly {F : FPS AB ℤ} (hF : F.IsPoly) : Polynomial ℤ :=
  ∑ w ∈ FPS.suppFinset hF, Polynomial.C (F.coeff w) * Polynomial.X ^ w.length

theorem lenPoly_eq_sum_of_subset {F : FPS AB ℤ} (hF : F.IsPoly) {S : Finset (List AB)}
    (hsub : FPS.suppFinset hF ⊆ S) :
    lenPoly hF = ∑ w ∈ S, Polynomial.C (F.coeff w) * Polynomial.X ^ w.length := by
  rw [lenPoly]
  refine Finset.sum_subset hsub fun w _ hw => ?_
  have hzero : F.coeff w = 0 := by
    by_contra hne
    exact hw ((FPS.mem_suppFinset hF).mpr hne)
  simp [hzero]

theorem lenPoly_congr {F G : FPS AB ℤ} (hF : F.IsPoly) (hG : G.IsPoly) (h : F = G) :
    lenPoly hF = lenPoly hG := by
  rw [lenPoly_eq_sum_of_subset hF Finset.subset_union_left,
    lenPoly_eq_sum_of_subset hG Finset.subset_union_right]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [h]

theorem lenPoly_coeff {F : FPS AB ℤ} (hF : F.IsPoly) (ℓ : ℕ) :
    (lenPoly hF).coeff ℓ =
      ∑ w ∈ (FPS.suppFinset hF).filter (fun w => w.length = ℓ), F.coeff w := by
  rw [lenPoly, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases h : w.length = ℓ
  · simp [h]
  · simp [h, Ne.symm h]

@[simp]
theorem lenPoly_one : lenPoly (FPS.isPoly_one (A := AB) (R := ℤ)) = 1 := by
  rw [lenPoly_eq_sum_of_subset (FPS.isPoly_one (A := AB) (R := ℤ)) (S := {[]})
    (fun w hw => by
      rw [FPS.mem_suppFinset] at hw
      by_contra hne
      simp only [Finset.mem_singleton] at hne
      simp [hne] at hw)]
  simp

@[simp]
theorem lenPoly_single_one (w : List AB) :
    lenPoly (FPS.isPoly_single w (1 : ℤ)) = Polynomial.X ^ w.length := by
  rw [lenPoly_eq_sum_of_subset (FPS.isPoly_single w (1 : ℤ)) (S := {w})
    (fun u hu => by
      rw [FPS.mem_suppFinset] at hu
      by_contra hne
      simp only [Finset.mem_singleton] at hne
      exact hu (FPS.single_coeff_of_ne hne 1))]
  simp

theorem lenPoly_add {F G : FPS AB ℤ} (hF : F.IsPoly) (hG : G.IsPoly) :
    lenPoly (hF.add hG) = lenPoly hF + lenPoly hG := by
  let S := FPS.suppFinset hF ∪ FPS.suppFinset hG
  have hsubFG : FPS.suppFinset (hF.add hG) ⊆ S := by
    intro w hw
    rw [FPS.mem_suppFinset, add_coeff] at hw
    rw [Finset.mem_union, FPS.mem_suppFinset, FPS.mem_suppFinset]
    by_contra hnot
    push Not at hnot
    exact hw (by simp [hnot.1, hnot.2])
  rw [lenPoly_eq_sum_of_subset (hF.add hG) hsubFG,
    lenPoly_eq_sum_of_subset hF Finset.subset_union_left,
    lenPoly_eq_sum_of_subset hG Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [add_coeff, map_add, add_mul]

theorem lenPoly_sub {F G : FPS AB ℤ} (hF : F.IsPoly) (hG : G.IsPoly) :
    lenPoly (hF.sub hG) = lenPoly hF - lenPoly hG := by
  let S := FPS.suppFinset hF ∪ FPS.suppFinset hG
  have hsubFG : FPS.suppFinset (hF.sub hG) ⊆ S := by
    intro w hw
    rw [FPS.mem_suppFinset, sub_coeff] at hw
    rw [Finset.mem_union, FPS.mem_suppFinset, FPS.mem_suppFinset]
    by_contra hnot
    push Not at hnot
    exact hw (by simp [hnot.1, hnot.2])
  rw [lenPoly_eq_sum_of_subset (hF.sub hG) hsubFG,
    lenPoly_eq_sum_of_subset hF Finset.subset_union_left,
    lenPoly_eq_sum_of_subset hG Finset.subset_union_right,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [sub_coeff, map_sub, sub_mul]

theorem lenPoly_mul {F G : FPS AB ℤ} (hF : F.IsPoly) (hG : G.IsPoly) :
    lenPoly (hF.mul hG) = lenPoly hF * lenPoly hG := by
  let S := (FPS.suppFinset hF ×ˢ FPS.suppFinset hG).image (fun p => p.1 ++ p.2)
  have hsub : FPS.suppFinset (hF.mul hG) ⊆ S := by
    intro w hw
    rw [FPS.mem_suppFinset, mul_coeff] at hw
    have hex : ∃ i : Fin (w.length + 1),
        F.coeff (w.take i) * G.coeff (w.drop i) ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hw (Finset.sum_eq_zero fun i _ => hall i)
    rcases hex with ⟨i, hi⟩
    have hFi : w.take i ∈ FPS.suppFinset hF :=
      (FPS.mem_suppFinset hF).mpr (left_ne_zero_of_mul hi)
    have hGi : w.drop i ∈ FPS.suppFinset hG :=
      (FPS.mem_suppFinset hG).mpr (right_ne_zero_of_mul hi)
    exact Finset.mem_image.mpr ⟨(w.take i, w.drop i), Finset.mem_product.mpr ⟨hFi, hGi⟩,
      List.take_append_drop i w⟩
  rw [lenPoly_eq_sum_of_subset (hF.mul hG) hsub, lenPoly, lenPoly, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_product']
  have hprod : (∑ x ∈ FPS.suppFinset hF ×ˢ FPS.suppFinset hG,
      Polynomial.C (F.coeff x.1) * Polynomial.X ^ x.1.length *
        (Polynomial.C (G.coeff x.2) * Polynomial.X ^ x.2.length)) =
      ∑ w ∈ S, ∑ x ∈ (FPS.suppFinset hF ×ˢ FPS.suppFinset hG).filter (fun p => p.1 ++ p.2 = w),
        Polynomial.C (F.coeff x.1 * G.coeff x.2) * Polynomial.X ^ w.length := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : List AB × List AB => p.1 ++ p.2)
      (fun p hp => Finset.mem_image.mpr ⟨p, hp, rfl⟩)]
    refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.mem_filter] at hp
    rw [← hp.2, List.length_append, pow_add, map_mul]
    ring
  rw [hprod]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← Finset.sum_mul]
  congr 1
  have hsum_coeff : (F * G).coeff w =
      ∑ p ∈ (FPS.suppFinset hF ×ˢ FPS.suppFinset hG).filter (fun p => p.1 ++ p.2 = w),
        F.coeff p.1 * G.coeff p.2 := by
    rw [mul_coeff]
    have hfilt : (∑ i : Fin (w.length + 1), F.coeff (w.take i) * G.coeff (w.drop i)) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin (w.length + 1) =>
          w.take i ∈ FPS.suppFinset hF ∧ w.drop i ∈ FPS.suppFinset hG),
          F.coeff (w.take i) * G.coeff (w.drop i) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs with h
      · rfl
      · rw [FPS.mem_suppFinset, FPS.mem_suppFinset] at h
        push Not at h
        by_cases h1 : F.coeff (w.take i) = 0
        · simp [h1]
        · simp [h h1]
    rw [hfilt]
    refine Finset.sum_bij
      (fun i _ => (w.take i, w.drop i))
      (fun i hi => by
        rw [Finset.mem_filter] at hi ⊢
        exact ⟨Finset.mem_product.mpr hi.2, List.take_append_drop i w⟩)
      (fun i₁ _ i₂ _ heq => by
        have h1 : (w.take i₁).length = (w.take i₂).length := congrArg (fun p => p.1.length) heq
        rw [List.length_take_of_le (Nat.lt_succ_iff.mp i₁.isLt),
          List.length_take_of_le (Nat.lt_succ_iff.mp i₂.isLt)] at h1
        exact Fin.ext h1)
      (fun p hp => by
        rw [Finset.mem_filter, Finset.mem_product] at hp
        rcases hp with ⟨⟨hp1, hp2⟩, hp_app⟩
        have hlen : p.1.length ≤ w.length := by
          have := congrArg List.length hp_app
          rw [List.length_append] at this
          omega
        refine ⟨⟨p.1.length, Nat.lt_succ_of_le hlen⟩, ?_, ?_⟩
        · rw [Finset.mem_filter]
          have htake : w.take p.1.length = p.1 := by rw [← hp_app, List.take_left]
          have hdrop : w.drop p.1.length = p.2 := by rw [← hp_app, List.drop_left]
          rw [htake, hdrop]
          exact ⟨Finset.mem_univ _, hp1, hp2⟩
        · ext <;> simp [← hp_app])
      (fun _ _ => rfl)
  rw [hsum_coeff, map_sum]

private theorem lenPoly_coeff_nonneg {F : FPS AB ℤ} (hF : F.IsPoly)
    (hnn : ∀ w : List AB, 0 ≤ F.coeff w) (ℓ : ℕ) : 0 ≤ (lenPoly hF).coeff ℓ := by
  rw [lenPoly_coeff]
  exact Finset.sum_nonneg fun w _ => hnn w

private theorem sum_range_succ_X_sub_one_mul (R : Polynomial ℤ) (k : ℕ) :
    ∑ ℓ ∈ Finset.range (k + 1), ((Polynomial.X - 1) * R).coeff ℓ = -R.coeff k := by
  induction k with
  | zero =>
    simp [sub_mul]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul]
    ring

private theorem sum_range_succ_X_mul_geom_le (n k : ℕ) :
    ∑ ℓ ∈ Finset.range (k + 1),
      (Polynomial.X * ∑ j ∈ Finset.range n, Polynomial.X ^ j).coeff ℓ ≤ (k : ℤ) := by
  rw [Finset.sum_range_succ']
  simp only [Polynomial.coeff_X_mul_zero, add_zero]
  calc
    ∑ ℓ ∈ Finset.range k,
        (Polynomial.X * ∑ j ∈ Finset.range n, Polynomial.X ^ j).coeff (ℓ + 1)
        ≤ ∑ _ℓ ∈ Finset.range k, (1 : ℤ) := by
      refine Finset.sum_le_sum fun ℓ _ => ?_
      rw [Polynomial.coeff_X_mul, Polynomial.finsetSum_coeff]
      simp only [Polynomial.coeff_X_pow]
      by_cases hℓ : ℓ ∈ Finset.range n
      · rw [Finset.sum_eq_single ℓ]
        · simp
        · intro j _ hne; simp [Ne.symm hne]
        · intro hnot; exact absurd hℓ hnot
      · rw [Finset.sum_eq_zero]
        · norm_num
        · intro j hj
          have hne : j ≠ ℓ := fun h => hℓ (h ▸ hj)
          simp [Ne.symm hne]
    _ = (k : ℤ) := by simp

theorem triangle_bound_of_nonneg {C : Set (List AB)} (hC : IsMaximalCode C) (hCfin : C.Finite)
    {P Q : FPS AB ℤ} (hPp : P.IsPoly) (hQp : Q.IsPoly)
    (heq : FPS.char C - 1 = P * (FPS.alpha AB - 1) * Q)
    (hPnn : ∀ w : List AB, 0 ≤ P.coeff w) (hQnn : ∀ w : List AB, 0 ≤ Q.coeff w)
    (k : ℕ) :
    (Finset.filter (fun w => bCount w = 1 ∧ w.length ≤ k) hCfin.toFinset).card ≤ k := by
  have hCp := FPS.isPoly_char_of_finite (R := ℤ) hCfin
  have hP0p := bLayer_isPoly hPp 0
  have hP1p := bLayer_isPoly hPp 1
  have hQ0p := bLayer_isPoly hQp 0
  have hQ1p := bLayer_isPoly hQp 1
  have hC0p := bLayer_isPoly hCp 0
  have hC1p := bLayer_isPoly hCp 1
  have hSa1p : (FPS.single [AB.a] (1 : ℤ)).IsPoly := FPS.isPoly_single _ _
  have hSb1p : (FPS.single [AB.b] (1 : ℤ)).IsPoly := FPS.isPoly_single _ _
  have hA0p : (FPS.single [AB.a] (1 : ℤ) - 1).IsPoly := hSa1p.sub FPS.isPoly_one
  have hlay0 : bLayer (FPS.char C : FPS AB ℤ) 0 - 1 =
      bLayer P 0 * (FPS.single [AB.a] 1 - 1) * bLayer Q 0 := by
    have hl : bLayer (FPS.char C - 1 : FPS AB ℤ) 0 = bLayer (FPS.char C : FPS AB ℤ) 0 - 1 := by
      rw [bLayer_sub, bLayer_one_zero]
    rw [← hl, heq, bLayer_mul, Finset.sum_range_one, Nat.sub_zero,
      bLayer_mul, Finset.sum_range_one, Nat.sub_zero, bLayer_alpha_sub_one_zero]
  have hlay1 : bLayer (FPS.char C : FPS AB ℤ) 1 =
      bLayer P 0 * FPS.single [AB.b] 1 * bLayer Q 0 +
      (bLayer P 1 * (FPS.single [AB.a] 1 - 1) * bLayer Q 0 +
       bLayer P 0 * (FPS.single [AB.a] 1 - 1) * bLayer Q 1) := by
    have hl : bLayer (FPS.char C - 1 : FPS AB ℤ) 1 = bLayer (FPS.char C : FPS AB ℤ) 1 := by
      rw [bLayer_sub, bLayer_one_pos (by decide), sub_zero]
    rw [← hl, heq, bLayer_mul, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.sub_zero, Nat.sub_self]
    rw [bLayer_mul, Finset.sum_range_one, Nat.sub_zero, bLayer_mul, Finset.sum_range_succ,
      Finset.sum_range_one]
    simp only [Nat.sub_zero, Nat.sub_self]
    rw [bLayer_alpha_sub_one_zero, bLayer_alpha_sub_one_one]
    simp only [add_mul]
    abel
  obtain ⟨n, ⟨hn1, hnC⟩, huniq⟩ := exists_unique_pure_power hC hCfin AB.a
  have hC0_len : lenPoly hC0p = Polynomial.X ^ n := by
    have hC0_eq : bLayer (FPS.char C : FPS AB ℤ) 0 = FPS.single (List.replicate n AB.a) 1 := by
      ext w
      rw [bLayer_coeff]
      by_cases hw : bCount w = 0
      · rw [ite_eq_left hw]
        by_cases hwn : w = List.replicate n AB.a
        · subst hwn; simp [FPS.char_coeff_mem hnC]
        · have hw_rep := (bCount_eq_zero_iff w).mp hw
          have hnotC : w ∉ C := by
            intro hmem
            rw [hw_rep] at hmem
            rcases Nat.eq_zero_or_pos w.length with h0 | hpos
            · rw [h0] at hmem; exact hC.isCode.ne_nil hmem rfl
            · exact hwn (hw_rep.trans (congrArg (fun m => List.replicate m AB.a) (huniq w.length ⟨hpos, hmem⟩)))
          rw [FPS.char_coeff_not_mem hnotC, FPS.single_coeff_of_ne hwn]
      · rw [ite_eq_right hw]
        have hwn : w ≠ List.replicate n AB.a := fun h => by rw [h, bCount_replicate_a] at hw; exact hw rfl
        rw [FPS.single_coeff_of_ne hwn]
    rw [lenPoly_congr hC0p (FPS.isPoly_single _ _) hC0_eq, lenPoly_single_one]
    simp
  have hA0_len : lenPoly hA0p = Polynomial.X - 1 := by
    rw [lenPoly_sub hSa1p FPS.isPoly_one, lenPoly_single_one, lenPoly_one]
    simp
  have hB1_len : lenPoly hSb1p = Polynomial.X := by
    rw [lenPoly_single_one]
    simp
  have hp0q0 : lenPoly hP0p * lenPoly hQ0p = ∑ j ∈ Finset.range n, Polynomial.X ^ j := by
    have hpoly0 := lenPoly_congr (hC0p.sub FPS.isPoly_one) ((hP0p.mul hA0p).mul hQ0p) hlay0
    rw [lenPoly_sub hC0p FPS.isPoly_one, hC0_len, lenPoly_one,
      lenPoly_mul (hP0p.mul hA0p) hQ0p, lenPoly_mul hP0p hA0p, hA0_len] at hpoly0
    have hX : (Polynomial.X - 1 : Polynomial ℤ) * (lenPoly hP0p * lenPoly hQ0p) =
        (Polynomial.X - 1 : Polynomial ℤ) * ∑ j ∈ Finset.range n, Polynomial.X ^ j := by
      have hgeom : ∀ m : ℕ, (Polynomial.X - 1 : Polynomial ℤ) * ∑ j ∈ Finset.range m, Polynomial.X ^ j =
          Polynomial.X ^ m - 1 := by
        intro m
        induction m with
        | zero => simp
        | succ m ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring
      rw [hgeom n, hpoly0]
      ring
    have hX1_ne : (Polynomial.X - 1 : Polynomial ℤ) ≠ 0 := by
      intro h0
      have := congrArg (fun p : Polynomial ℤ => p.coeff 1) h0
      simp [Polynomial.coeff_one] at this
    exact mul_left_cancel₀ hX1_ne hX
  let R : Polynomial ℤ := lenPoly hP1p * lenPoly hQ0p + lenPoly hP0p * lenPoly hQ1p
  have hpoly1 : lenPoly hC1p =
      Polynomial.X * (∑ j ∈ Finset.range n, Polynomial.X ^ j) + (Polynomial.X - 1) * R := by
    have h1 := lenPoly_congr hC1p
      (((hP0p.mul hSb1p).mul hQ0p).add (((hP1p.mul hA0p).mul hQ0p).add ((hP0p.mul hA0p).mul hQ1p)))
      hlay1
    rw [lenPoly_add ((hP0p.mul hSb1p).mul hQ0p) (((hP1p.mul hA0p).mul hQ0p).add ((hP0p.mul hA0p).mul hQ1p)),
      lenPoly_add ((hP1p.mul hA0p).mul hQ0p) ((hP0p.mul hA0p).mul hQ1p),
      lenPoly_mul (hP0p.mul hSb1p) hQ0p, lenPoly_mul hP0p hSb1p,
      lenPoly_mul (hP1p.mul hA0p) hQ0p, lenPoly_mul hP1p hA0p,
      lenPoly_mul (hP0p.mul hA0p) hQ1p, lenPoly_mul hP0p hA0p,
      hB1_len, hA0_len] at h1
    rw [h1]
    have hpq : lenPoly hP0p * Polynomial.X * lenPoly hQ0p =
        Polynomial.X * ∑ j ∈ Finset.range n, Polynomial.X ^ j := by
      calc
        lenPoly hP0p * Polynomial.X * lenPoly hQ0p
            = Polynomial.X * (lenPoly hP0p * lenPoly hQ0p) := by ring
        _ = Polynomial.X * ∑ j ∈ Finset.range n, Polynomial.X ^ j := by rw [hp0q0]
    rw [hpq]
    dsimp [R]
    ring
  have hR_nonneg : 0 ≤ R.coeff k := by
    change 0 ≤ (lenPoly hP1p * lenPoly hQ0p + lenPoly hP0p * lenPoly hQ1p).coeff k
    rw [Polynomial.coeff_add]
    refine add_nonneg ?_ ?_
    · rw [Polynomial.coeff_mul]
      refine Finset.sum_nonneg fun p _ => mul_nonneg
        (lenPoly_coeff_nonneg hP1p (fun w => by
          rw [bLayer_coeff]; split_ifs; exact hPnn w; exact le_refl 0) _)
        (lenPoly_coeff_nonneg hQ0p (fun w => by
          rw [bLayer_coeff]; split_ifs; exact hQnn w; exact le_refl 0) _)
    · rw [Polynomial.coeff_mul]
      refine Finset.sum_nonneg fun p _ => mul_nonneg
        (lenPoly_coeff_nonneg hP0p (fun w => by
          rw [bLayer_coeff]; split_ifs; exact hPnn w; exact le_refl 0) _)
        (lenPoly_coeff_nonneg hQ1p (fun w => by
          rw [bLayer_coeff]; split_ifs; exact hQnn w; exact le_refl 0) _)
  have hsum_eq : ∑ ℓ ∈ Finset.range (k + 1), (lenPoly hC1p).coeff ℓ =
      ((Finset.filter (fun w => bCount w = 1 ∧ w.length ≤ k) hCfin.toFinset).card : ℤ) := by
    simp_rw [lenPoly_coeff]
    have hset : (Finset.filter (fun w => bCount w = 1 ∧ w.length ≤ k) hCfin.toFinset) =
        (Finset.range (k + 1)).biUnion fun ℓ =>
          (FPS.suppFinset hC1p).filter (fun w => w.length = ℓ) := by
      ext w
      simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Finset.mem_biUnion,
        Finset.mem_range, FPS.mem_suppFinset, bLayer_coeff]
      constructor
      · rintro ⟨hwC, hb1, hlen⟩
        refine ⟨w.length, by omega, ?_, rfl⟩
        simp [hb1, FPS.char_coeff_mem hwC]
      · rintro ⟨ℓ, hℓ, hne, rfl⟩
        split_ifs at hne with hb1
        · have hwC : w ∈ C := by
            by_contra hnot
            exact hne (FPS.char_coeff_not_mem hnot)
          exact ⟨hwC, hb1, by omega⟩
        · exact absurd rfl hne
    rw [hset, Finset.card_biUnion]
    · simp only [Nat.cast_sum]
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      rw [Finset.card_eq_sum_ones, Nat.cast_sum]
      refine Finset.sum_congr rfl fun w hw => ?_
      rw [Finset.mem_filter, FPS.mem_suppFinset, bLayer_coeff] at hw
      split_ifs at hw with hb1
      · have hwC : w ∈ C := by
          by_contra hnot
          exact hw.1 (FPS.char_coeff_not_mem hnot)
        simp [hb1, FPS.char_coeff_mem hwC]
      · exact absurd rfl hw.1
    · intro ℓ₁ _ ℓ₂ _ hne s hs₁ hs₂ w hw
      have h1 := (Finset.mem_filter.mp (hs₁ hw)).2
      have h2 := (Finset.mem_filter.mp (hs₂ hw)).2
      exact absurd (h1.symm.trans h2) hne
  have hsum_le : ∑ ℓ ∈ Finset.range (k + 1), (lenPoly hC1p).coeff ℓ ≤ (k : ℤ) := by
    rw [hpoly1]
    simp_rw [Polynomial.coeff_add]
    rw [Finset.sum_add_distrib, sum_range_succ_X_sub_one_mul]
    have hgeom := sum_range_succ_X_mul_geom_le n k
    linarith
  rw [hsum_eq] at hsum_le
  exact Int.ofNat_le.mp hsum_le

end ZeroLayerAndTriangle

section PenultimateLayer

private theorem penultimate_mul_coeff_of_bDeg_le {P Q' : FPS AB ℤ} (hPp : P.IsPoly) (hQp : Q'.IsPoly)
    {d e : ℕ} (hdP : bDeg P ≤ d) (heQ : bDeg Q' ≤ e)
    {u v : List AB} (hu : bCount u = d - 1) (hv : bCount v = e - 1)
    (hd : 1 ≤ d) (he : 1 ≤ e) (z : ℕ) :
    (P * Q').coeff (u ++ [AB.b] ++ List.replicate z AB.a ++ [AB.b] ++ v) =
      ∑ j ∈ Finset.range (z + 1),
        P.coeff (u ++ [AB.b] ++ List.replicate j AB.a) *
          Q'.coeff (List.replicate (z - j) AB.a ++ [AB.b] ++ v) := by
  let w := u ++ [AB.b] ++ List.replicate z AB.a ++ [AB.b] ++ v
  have hlen_w : w.length = u.length + 1 + z + 1 + v.length := by
    dsimp [w]; simp; omega
  rw [mul_coeff, Fin.sum_univ_eq_sum_range (fun i => P.coeff (w.take i) * Q'.coeff (w.drop i)), hlen_w]
  let f : ℕ → ℤ := fun i => P.coeff (w.take i) * Q'.coeff (w.drop i)
  have hzero_left : ∀ i : ℕ, i ≤ u.length → f i = 0 := by
    intro i hi
    dsimp [f]
    have hdrop_b : bDeg Q' < bCount (w.drop i) := by
      have hdrop_eq : w.drop i = u.drop i ++ [AB.b] ++ List.replicate z AB.a ++ [AB.b] ++ v := by
        dsimp [w]
        simp only [List.append_assoc]
        rw [List.drop_append_of_le_length hi]
      rw [hdrop_eq]
      simp [hv]
      omega
    rw [coeff_eq_zero_of_bDeg_lt hQp hdrop_b, mul_zero]
  have hzero_right : ∀ i : ℕ, u.length + 1 + z < i → f i = 0 := by
    intro i hi
    dsimp [f]
    have htake_b : bDeg P < bCount (w.take i) := by
      have hpref : u ++ [AB.b] ++ List.replicate z AB.a ++ [AB.b] <+: w.take i := by
        refine ⟨v.take (i - (u.length + 1 + z + 1)), ?_⟩
        dsimp [w]
        have hlen1 : (u ++ [AB.b] ++ List.replicate z AB.a ++ [AB.b]).length =
            u.length + 1 + z + 1 := by simp; omega
        have htake1 : (u ++ [AB.b] ++ List.replicate z AB.a ++ [AB.b]).take i =
            u ++ [AB.b] ++ List.replicate z AB.a ++ [AB.b] :=
          List.take_of_length_le (by rw [hlen1]; omega)
        rw [List.take_append, htake1, hlen1]
      rcases hpref with ⟨s, hs⟩
      rw [← hs]
      simp [hu]
      omega
    rw [coeff_eq_zero_of_bDeg_lt hPp htake_b, zero_mul]
  let S : Finset ℕ := (Finset.range (z + 1)).image (fun j => u.length + 1 + j)
  have hsub : S ⊆ Finset.range (u.length + 1 + z + 1 + v.length + 1) := by
    intro i hi
    rcases Finset.mem_image.mp hi with ⟨j, hj, rfl⟩
    rw [Finset.mem_range] at hj ⊢
    omega
  rw [← Finset.sum_subset hsub (fun i hi hnot => by
    rw [Finset.mem_range] at hi
    by_cases hle : i ≤ u.length
    · exact hzero_left i hle
    · have hgt : u.length + 1 + z < i := by
        by_contra hle2
        apply hnot
        refine Finset.mem_image.mpr ⟨i - (u.length + 1), ?_, by omega⟩
        rw [Finset.mem_range]; omega
      exact hzero_right i hgt)]
  rw [Finset.sum_image (fun j₁ _ j₂ _ h => by omega)]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  have hjz : j ≤ z := by omega
  have htake : w.take (u.length + 1 + j) = u ++ [AB.b] ++ List.replicate j AB.a := by
    dsimp [w]
    have hlen_pre : (u ++ [AB.b] ++ List.replicate z AB.a).length = u.length + 1 + z := by simp; omega
    have hlen_ub : (u ++ [AB.b]).length = u.length + 1 := by simp
    rw [List.append_assoc (u ++ [AB.b] ++ List.replicate z AB.a) [AB.b] v,
      List.take_append_of_le_length (by rw [hlen_pre]; omega),
      List.take_append,
      List.take_of_length_le (by rw [hlen_ub]; omega),
      hlen_ub]
    simp only [Nat.add_sub_cancel_left]
    rw [List.take_replicate, Nat.min_eq_left hjz]
  have hdrop : w.drop (u.length + 1 + j) = List.replicate (z - j) AB.a ++ [AB.b] ++ v := by
    dsimp [w]
    have hlen_ub : (u ++ [AB.b]).length = u.length + 1 := by simp
    have hle_ub : (u ++ [AB.b]).length ≤ u.length + 1 + j := by rw [hlen_ub]; omega
    have hj_rep : j ≤ (List.replicate z AB.a).length := by simp; omega
    rw [List.append_assoc (u ++ [AB.b] ++ List.replicate z AB.a) [AB.b] v,
      List.append_assoc (u ++ [AB.b]) (List.replicate z AB.a) ([AB.b] ++ v),
      List.drop_append,
      List.drop_of_length_le hle_ub,
      List.nil_append,
      hlen_ub]
    simp only [Nat.add_sub_cancel_left]
    rw [List.drop_append_of_le_length hj_rep, List.drop_replicate, List.append_assoc]
  rw [htake, hdrop]

private theorem penultimate_mul_single_a_coeff {P Q : FPS AB ℤ} (hPp : P.IsPoly) (hQp : Q.IsPoly)
    {u v : List AB} (hu : bCount u = bDeg P - 1) (hv : bCount v = bDeg Q - 1)
    (hd : 1 ≤ bDeg P) (he : 1 ≤ bDeg Q) (z : ℕ) :
    (P * (FPS.single [AB.a] 1 * Q)).coeff (u ++ [AB.b] ++ List.replicate z AB.a ++ [AB.b] ++ v) =
      ∑ j ∈ Finset.range z,
        P.coeff (u ++ [AB.b] ++ List.replicate j AB.a) *
          Q.coeff (List.replicate (z - 1 - j) AB.a ++ [AB.b] ++ v) := by
  have hsing_poly : (FPS.single [AB.a] (1 : ℤ) * Q).IsPoly :=
    (FPS.isPoly_single _ _).mul hQp
  have hsing_deg : bDeg (FPS.single [AB.a] (1 : ℤ) * Q) ≤ bDeg Q := by
    refine (bDeg_mul_le (FPS.isPoly_single _ _) hQp).trans ?_
    have h0 : bDeg (FPS.single [AB.a] (1 : ℤ)) = 0 := by
      refine Nat.eq_zero_of_le_zero (bDeg_le_of_forall_bCount_gt fun x hx => ?_)
      exact FPS.single_coeff_of_ne (fun h => by rw [h] at hx; simp at hx) 1
    rw [h0, zero_add]
  rw [penultimate_mul_coeff_of_bDeg_le hPp hsing_poly le_rfl hsing_deg hu hv hd he z]
  rw [Finset.sum_range_succ]
  have hlast : P.coeff (u ++ [AB.b] ++ List.replicate z AB.a) *
      (FPS.single [AB.a] 1 * Q).coeff (List.replicate (z - z) AB.a ++ [AB.b] ++ v) = 0 := by
    rw [Nat.sub_self, List.replicate_zero, List.nil_append, List.singleton_append,
      FPS.single_singleton_mul_cons]
    simp
  rw [hlast, add_zero]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  have hzsub : z - j = (z - 1 - j) + 1 := by omega
  rw [hzsub, List.replicate_succ, List.cons_append, List.cons_append, FPS.single_singleton_mul_cons]
  simp

theorem penultimate_layer_alternative
    {C : Set (List AB)} (hC : IsMaximalCode C) (hCfin : C.Finite)
    {P Q : FPS AB ℤ} (hPp : P.IsPoly) (hQp : Q.IsPoly)
    (hP0 : P.coeff [] = 1) (hQ0 : Q.coeff [] = 1)
    (heq : FPS.char C - 1 = P * (FPS.alpha AB - 1) * Q)
    (hd : 1 ≤ bDeg P) (he : 1 ≤ bDeg Q) :
    ¬ ((∃ u, bCount u = bDeg P - 1 ∧ P.coeff u < 0) ∧
       (∃ v, bCount v = bDeg Q - 1 ∧ Q.coeff v < 0)) := by
  rintro ⟨⟨u, hu_b, hu_neg⟩, ⟨v, hv_b, hv_neg⟩⟩
  have htop := top_layer_nonneg hC hCfin hPp hQp hP0 hQ0 heq
  have hPtop_nn : ∀ x : List AB, bCount x = bDeg P → 0 ≤ P.coeff x := fun x hx => by
    have := htop.1 x
    rw [bLayer_coeff, ite_eq_left hx] at this
    rcases this with h0 | h1 <;> omega
  have hQtop_nn : ∀ y : List AB, bCount y = bDeg Q → 0 ≤ Q.coeff y := fun y hy => by
    have := htop.2 y
    rw [bLayer_coeff, ite_eq_left hy] at this
    rcases this with h0 | h1 <;> omega
  let M : ℕ := P.deg + Q.deg + 1
  have htele_id : ∀ (u' v' : List AB), bCount u' = bDeg P - 1 → bCount v' = bDeg Q - 1 →
      0 ≤ P.coeff u' * (∑ z ∈ Finset.range (M + 1), Q.coeff (List.replicate z AB.a ++ [AB.b] ++ v')) +
        (∑ z ∈ Finset.range (M + 1), P.coeff (u' ++ [AB.b] ++ List.replicate z AB.a)) * Q.coeff v' := by
    intro u' v' hu' hv'
    let p : ℕ → ℤ := fun j => P.coeff (u' ++ [AB.b] ++ List.replicate j AB.a)
    let q : ℕ → ℤ := fun m => Q.coeff (List.replicate m AB.a ++ [AB.b] ++ v')
    have hstep : ∀ z : ℕ,
        (FPS.char C : FPS AB ℤ).coeff (u' ++ [AB.b] ++ List.replicate z AB.a ++ [AB.b] ++ v') =
          (∑ j ∈ Finset.range z, p j * q (z - 1 - j)) +
          (P.coeff u' * q z + p z * Q.coeff v') -
          ∑ j ∈ Finset.range (z + 1), p j * q (z - j) := by
      intro z
      let w := u' ++ [AB.b] ++ List.replicate z AB.a ++ [AB.b] ++ v'
      have hwne : w ≠ [] := by
        dsimp [w]
        intro hnil
        have := congrArg bCount hnil
        simp [hu', hv'] at this
      have hlhs : (FPS.char C : FPS AB ℤ).coeff w = (FPS.char C - 1 : FPS AB ℤ).coeff w := by
        simp [hwne]
      rw [hlhs, heq, alpha_sub_one_eq, mul_sub, mul_one, mul_add, sub_mul, add_mul,
        sub_coeff, add_coeff]
      have h1 : (P * FPS.single [AB.a] 1 * Q).coeff w =
          ∑ j ∈ Finset.range z, p j * q (z - 1 - j) := by
        rw [mul_assoc]
        exact penultimate_mul_single_a_coeff hPp hQp hu' hv' hd he z
      have h2 : (P * FPS.single [AB.b] 1 * Q).coeff w = P.coeff u' * q z + p z * Q.coeff v' := by
        have hbw : bCount w = bDeg P + bDeg Q := by
          dsimp [w]; simp [hu', hv']; omega
        have hlayer : (P * FPS.single [AB.b] 1 * Q).coeff w =
            (bLayer (P * FPS.single [AB.b] 1 * Q) (bDeg P + bDeg Q)).coeff w := by
          rw [bLayer_coeff, ite_eq_left hbw]
        rw [hlayer]
        have hPb_deg : bDeg (P * FPS.single [AB.b] 1) ≤ bDeg P + 1 := by
          refine (bDeg_mul_le hPp (FPS.isPoly_single _ _)).trans ?_
          have hsing : bDeg (FPS.single [AB.b] (1 : ℤ)) ≤ 1 := by
            refine bDeg_le_of_forall_bCount_gt fun x hx => ?_
            exact FPS.single_coeff_of_ne (fun h => by rw [h] at hx; simp at hx) 1
          exact Nat.add_le_add_left hsing _
        rw [bLayer_mul]
        have hsplit_sum : (∑ i ∈ Finset.range (bDeg P + bDeg Q + 1),
            bLayer (P * FPS.single [AB.b] 1) i * bLayer Q (bDeg P + bDeg Q - i)) =
            bLayer (P * FPS.single [AB.b] 1) (bDeg P) * bLayer Q (bDeg Q) +
            bLayer (P * FPS.single [AB.b] 1) (bDeg P + 1) * bLayer Q (bDeg Q - 1) := by
          have hsub : {bDeg P, bDeg P + 1} ⊆ Finset.range (bDeg P + bDeg Q + 1) := by
            intro i hi
            simp only [Finset.mem_insert, Finset.mem_singleton] at hi
            rw [Finset.mem_range]
            rcases hi with rfl | rfl <;> omega
          rw [← Finset.sum_subset hsub (fun i hi hnot => by
            rw [Finset.mem_range] at hi
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
            by_cases hlt : i < bDeg P
            · have hQ0' : bLayer Q (bDeg P + bDeg Q - i) = 0 :=
                bLayer_eq_zero_of_bDeg_lt hQp (by omega)
              rw [hQ0', mul_zero]
            · have hPb0' : bLayer (P * FPS.single [AB.b] 1) i = 0 :=
                bLayer_eq_zero_of_bDeg_lt (hPp.mul (FPS.isPoly_single _ _)) (by omega)
              rw [hPb0', zero_mul])]
          rw [Finset.sum_pair (by omega)]
          have hsub1 : bDeg P + bDeg Q - bDeg P = bDeg Q := by omega
          have hsub2 : bDeg P + bDeg Q - (bDeg P + 1) = bDeg Q - 1 := by omega
          rw [hsub1, hsub2]
        rw [hsplit_sum]
        have hPb_d : bLayer (P * FPS.single [AB.b] 1) (bDeg P) =
            bLayer P (bDeg P - 1) * FPS.single [AB.b] 1 := by
          have h1' : bDeg P = (bDeg P - 1) + 1 := by omega
          rw [h1', bLayer_mul]
          rw [Finset.sum_eq_single (bDeg P - 1)]
          · have hsing1 : bLayer (FPS.single [AB.b] (1 : ℤ)) 1 = FPS.single [AB.b] 1 := by
              ext x; rw [bLayer_coeff]; by_cases hx : x = [AB.b] <;> simp [hx]
            simp [hsing1]
          · intro i hi hne
            rw [Finset.mem_range] at hi
            have hb_ne : bDeg P - 1 + 1 - i ≠ 1 := by omega
            have hsing0 : bLayer (FPS.single [AB.b] (1 : ℤ)) (bDeg P - 1 + 1 - i) = 0 := by
              ext x; rw [bLayer_coeff, zero_coeff]
              by_cases hx : x = [AB.b]
              · subst hx; simp [hb_ne.symm]
              · simp [hx]
            rw [hsing0, mul_zero]
          · intro hnot
            rw [Finset.mem_range] at hnot; omega
        have hPb_d1 : bLayer (P * FPS.single [AB.b] 1) (bDeg P + 1) =
            bLayer P (bDeg P) * FPS.single [AB.b] 1 := by
          rw [bLayer_mul, Finset.sum_eq_single (bDeg P)]
          · have hsing1 : bLayer (FPS.single [AB.b] (1 : ℤ)) 1 = FPS.single [AB.b] 1 := by
              ext x; rw [bLayer_coeff]; by_cases hx : x = [AB.b] <;> simp [hx]
            simp [hsing1]
          · intro i hi hne
            rw [Finset.mem_range] at hi
            have hb_ne : bDeg P + 1 - i ≠ 1 := by omega
            have hsing0 : bLayer (FPS.single [AB.b] (1 : ℤ)) (bDeg P + 1 - i) = 0 := by
              ext x; rw [bLayer_coeff, zero_coeff]
              by_cases hx : x = [AB.b]
              · subst hx; simp [hb_ne.symm]
              · simp [hx]
            rw [hsing0, mul_zero]
          · intro hnot
            rw [Finset.mem_range] at hnot; omega
        rw [hPb_d, hPb_d1, add_coeff]
        have hw1 : w = u' ++ [AB.b] ++ (List.replicate z AB.a ++ [AB.b] ++ v') := by
          dsimp [w]; simp [List.append_assoc]
        have hw2 : w = (u' ++ [AB.b] ++ List.replicate z AB.a) ++ [AB.b] ++ v' := rfl
        have hb_right : bCount (List.replicate z AB.a ++ [AB.b] ++ v') = bDeg Q := by
          simp [hv']; omega
        have hb_left : bCount (u' ++ [AB.b] ++ List.replicate z AB.a) = bDeg P := by
          simp [hu']; omega
        rw [hw1, bLayer_top_single_b_mul_coeff P Q (bDeg P - 1) (bDeg Q) hu' hb_right, ← hw1]
        rw [hw2, bLayer_top_single_b_mul_coeff P Q (bDeg P) (bDeg Q - 1) hb_left hv']
      have h3 : (P * Q).coeff w = ∑ j ∈ Finset.range (z + 1), p j * q (z - j) :=
        penultimate_mul_coeff_of_bDeg_le hPp hQp le_rfl le_rfl hu' hv' hd he z
      rw [h1, h2, h3]
    have hsum_nonneg : 0 ≤ ∑ z ∈ Finset.range (M + 1),
        (FPS.char C : FPS AB ℤ).coeff (u' ++ [AB.b] ++ List.replicate z AB.a ++ [AB.b] ++ v') := by
      refine Finset.sum_nonneg fun z _ => ?_
      rw [FPS.char_coeff]
      split_ifs <;> norm_num
    have hsum_eq : ∑ z ∈ Finset.range (M + 1),
        (FPS.char C : FPS AB ℤ).coeff (u' ++ [AB.b] ++ List.replicate z AB.a ++ [AB.b] ++ v') =
        P.coeff u' * (∑ z ∈ Finset.range (M + 1), q z) +
          (∑ z ∈ Finset.range (M + 1), p z) * Q.coeff v' -
          ∑ j ∈ Finset.range (M + 1), p j * q (M - j) := by
      simp_rw [hstep]
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
      have htele1 : ∑ z ∈ Finset.range (M + 1), ∑ j ∈ Finset.range z, p j * q (z - 1 - j) =
          ∑ z ∈ Finset.range M, ∑ j ∈ Finset.range (z + 1), p j * q (z - j) := by
        rw [Finset.sum_range_succ']
        simp
      have htele2 : ∑ z ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (z + 1), p j * q (z - j) =
          (∑ z ∈ Finset.range M, ∑ j ∈ Finset.range (z + 1), p j * q (z - j)) +
            ∑ j ∈ Finset.range (M + 1), p j * q (M - j) :=
        Finset.sum_range_succ _ M
      rw [htele1, htele2, ← Finset.mul_sum, ← Finset.sum_mul]
      ring
    have htail : ∑ j ∈ Finset.range (M + 1), p j * q (M - j) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [Finset.mem_range] at hj
      by_cases hjP : P.deg < j
      · have hp0 : p j = 0 := by
          apply FPS.coeff_eq_zero_of_deg_lt hPp
          simp; omega
        simp [hp0]
      · have hq0 : q (M - j) = 0 := by
          apply FPS.coeff_eq_zero_of_deg_lt hQp
          simp; omega
        simp [hq0]
    rw [htail, sub_zero] at hsum_eq
    linarith
  have h1 := htele_id u v hu_b hv_b
  have hq_sum_nn : 0 ≤ ∑ z ∈ Finset.range (M + 1), Q.coeff (List.replicate z AB.a ++ [AB.b] ++ v) := by
    refine Finset.sum_nonneg fun z _ => hQtop_nn _ (by simp [hv_b]; omega)
  have hp_sum_nn : 0 ≤ ∑ z ∈ Finset.range (M + 1), P.coeff (u ++ [AB.b] ++ List.replicate z AB.a) := by
    refine Finset.sum_nonneg fun z _ => hPtop_nn _ (by simp [hu_b]; omega)
  have hp_sum_zero : ∑ z ∈ Finset.range (M + 1), P.coeff (u ++ [AB.b] ++ List.replicate z AB.a) = 0 := by
    have hprod1 : P.coeff u * ∑ z ∈ Finset.range (M + 1), Q.coeff (List.replicate z AB.a ++ [AB.b] ++ v) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (le_of_lt hu_neg) hq_sum_nn
    have hprod2 : (∑ z ∈ Finset.range (M + 1), P.coeff (u ++ [AB.b] ++ List.replicate z AB.a)) * Q.coeff v ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hp_sum_nn (le_of_lt hv_neg)
    have hprod2_eq : (∑ z ∈ Finset.range (M + 1), P.coeff (u ++ [AB.b] ++ List.replicate z AB.a)) * Q.coeff v = 0 := by
      linarith
    rcases mul_eq_zero.mp hprod2_eq with h0 | hQ0'
    · exact h0
    · exact absurd hQ0' (ne_of_lt hv_neg)
  have hQne : Q ≠ 0 := fun h => by
    have := congrArg (fun F : FPS AB ℤ => F.coeff []) h
    simp [hQ0] at this
  have hQtop_ne : bLayer Q (bDeg Q) ≠ 0 := bLayer_bDeg_ne_zero hQp hQne
  have hex_w0 : ∃ w₀ : List AB, bCount w₀ = bDeg Q ∧ 1 ≤ Q.coeff w₀ := by
    by_contra hall
    push Not at hall
    apply hQtop_ne
    ext w
    rw [bLayer_coeff, zero_coeff]
    split_ifs with hw
    · have := hall w hw
      have := hQtop_nn w hw
      omega
    · rfl
  rcases hex_w0 with ⟨w₀, hw₀_b, hw₀_pos⟩
  obtain ⟨z₀, v', hw₀_split, hv'_b⟩ := exists_split_first_b_of_bCount_pos (by omega : 0 < bCount w₀)
  rw [hw₀_b] at hv'_b
  have hz₀_lt : z₀ < M + 1 := by
    have hlen : w₀.length ≤ Q.deg := by
      by_contra hgt
      have := FPS.coeff_eq_zero_of_deg_lt hQp (Nat.lt_of_not_ge hgt)
      omega
    have hlen_split : z₀ + 1 + v'.length = w₀.length := by
      rw [hw₀_split]; simp; omega
    omega
  have h2 := htele_id u v' hu_b hv'_b
  rw [hp_sum_zero, zero_mul, add_zero] at h2
  have hq'_ge : 1 ≤ ∑ z ∈ Finset.range (M + 1), Q.coeff (List.replicate z AB.a ++ [AB.b] ++ v') := by
    have hmem : z₀ ∈ Finset.range (M + 1) := Finset.mem_range.mpr hz₀_lt
    have hle := Finset.single_le_sum
      (fun z _ => hQtop_nn (List.replicate z AB.a ++ [AB.b] ++ v') (by simp [hv'_b]; omega)) hmem
    rw [← hw₀_split] at hle
    exact hw₀_pos.trans hle
  have hneg : P.coeff u * ∑ z ∈ Finset.range (M + 1), Q.coeff (List.replicate z AB.a ++ [AB.b] ++ v') < 0 :=
    mul_neg_of_neg_of_pos hu_neg (by omega)
  linarith

end PenultimateLayer

section UDWitness

/-- Computable literal unique-decipherability collision witness checker.
Returns `true` iff `xs` and `ys` are valid in-bounds index lists whose mapped codeword
sequences are distinct yet flatten to the same word. -/
def verifyUDFail (dict : List (List AB)) (xs ys : List ℕ) : Bool :=
  decide (xs.all (· < dict.length) ∧
    ys.all (· < dict.length) ∧
    xs.map (dict.getD · []) ≠ ys.map (dict.getD · []) ∧
    (xs.map (dict.getD · [])).flatten = (ys.map (dict.getD · [])).flatten)

theorem not_isCode_of_verifyUDFail {dict : List (List AB)} {xs ys : List ℕ}
    (h : verifyUDFail dict xs ys = true) : ¬ IsCode {w | w ∈ dict} := by
  rw [verifyUDFail, decide_eq_true_eq] at h
  rcases h with ⟨hxs, hys, hne, hflat⟩
  intro hcode
  have hmem₁ : ∀ w ∈ xs.map (dict.getD · []), w ∈ ({w | w ∈ dict} : Set (List AB)) := by
    intro w hw
    rcases List.mem_map.mp hw with ⟨i, hi, rfl⟩
    have hi_lt : i < dict.length := (List.all_eq_true.mp hxs i hi) |> of_decide_eq_true
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_lt, List.getElem_mem hi_lt]
  have hmem₂ : ∀ w ∈ ys.map (dict.getD · []), w ∈ ({w | w ∈ dict} : Set (List AB)) := by
    intro w hw
    rcases List.mem_map.mp hw with ⟨i, hi, rfl⟩
    have hi_lt : i < dict.length := (List.all_eq_true.mp hys i hi) |> of_decide_eq_true
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_lt, List.getElem_mem hi_lt]
  exact hne (hcode.unique hmem₁ hmem₂ hflat)

theorem not_isCode_of_nodup_witness {dict : List (List AB)} (hnodup : dict.Nodup)
    {xs ys : List ℕ} (hxs : ∀ i ∈ xs, i < dict.length) (hys : ∀ i ∈ ys, i < dict.length)
    (hne : xs ≠ ys)
    (hflat : (xs.map (dict.getD · [])).flatten = (ys.map (dict.getD · [])).flatten) :
    ¬ IsCode {w | w ∈ dict} := by
  apply not_isCode_of_verifyUDFail (dict := dict) (xs := xs) (ys := ys)
  rw [verifyUDFail, decide_eq_true_eq]
  refine ⟨List.all_eq_true.mpr (fun i hi => decide_eq_true (hxs i hi)),
    List.all_eq_true.mpr (fun i hi => decide_eq_true (hys i hi)), ?_, hflat⟩
  intro hmap
  apply hne
  clear hflat hne
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons _ _ => simp at hmap
  | cons x xs ih =>
    cases ys with
    | nil => simp at hmap
    | cons y ys =>
      simp only [List.map_cons, List.cons.injEq] at hmap
      have hx : x < dict.length := hxs x (by simp)
      have hy : y < dict.length := hys y (by simp)
      have hxy_get : dict[x] = dict[y] := by
        simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hx,
          List.getElem?_eq_getElem hy] using hmap.1
      have hxy : x = y :=
        congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnodup) (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) hxy_get)
      subst hxy
      rw [ih (fun i hi => hxs i (by simp [hi])) (fun i hi => hys i (by simp [hi])) hmap.2]

end UDWitness

end ShorAndStrongTriangle
